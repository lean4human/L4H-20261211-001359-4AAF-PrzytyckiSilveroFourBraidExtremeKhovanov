import Mathlib

/-- A signed Artin word on four strands. The generator index is zero based. -/
abbrev PSFourBraid := List (Bool × Fin 3)

abbrev PSBoundary := Bool × Fin 4
abbrev PSDart := Nat × PSBoundary
abbrev PSCircles := List (Nat × Nat)
abbrev PSEnhanced := Nat × Nat
abbrev PSRawColumns := Array (List (Nat × Int))
abbrev PSFree (n : Nat) := Fin n →₀ Int

def psMark (mask v : Nat) : Nat := mask ||| (1 <<< v)

def psVertexCount (w : PSFourBraid) : Nat := 4 * w.length

def psVertex (w : PSFourBraid) (k : Nat) (x : PSBoundary) : Nat :=
  (4 * (if x.1 then k + 1 else k) + x.2.val) % psVertexCount w

def psCupCap (j : Nat) (hj : j + 1 < 4) (x : PSBoundary) : PSBoundary :=
  if x.2.val = j then (x.1, ⟨j + 1, hj⟩)
  else if x.2.val = j + 1 then (x.1, ⟨j, by omega⟩)
  else (!x.1, x.2)

/-- A one-smoothing is cup-cap at a positive generator and vertical at a negative generator. -/
def psMatching (w : PSFourBraid) (s k : Nat) (x : PSBoundary) : PSBoundary :=
  let (positive, j) := w[k]!
  if s.testBit k == positive then psCupCap j.val (by have := j.isLt; omega) x
  else (!x.1, x.2)

/-- Glue bottom to top on the same strand, including the last seam to the first. -/
def psNextDart (w : PSFourBraid) (s : Nat) (dart : PSDart) : PSDart :=
  let y := psMatching w s dart.1 dart.2
  if y.1 then ((dart.1 + 1) % w.length, false, y.2)
  else ((dart.1 + w.length - 1) % w.length, true, y.2)

def psWalk (w : PSFourBraid) (s : Nat) : Nat → PSDart → Nat → Nat
  | 0, _, visited => visited
  | fuel + 1, dart, visited =>
    let v := psVertex w dart.1 dart.2
    if visited.testBit v then visited
    else psWalk w s fuel (psNextDart w s dart) (psMark visited v)

/-- A resolution circle is recorded by its least vertex and its vertex bit mask. -/
def psCollect (w : PSFourBraid) (s : Nat) (seen : Nat) : List Nat → PSCircles
  | [] => []
  | v :: vs =>
    if seen.testBit v then psCollect w s seen vs
    else
      let circle := psWalk w s (psVertexCount w) (v / 4, false, Fin.ofNat 4 v) 0
      (v, circle) :: psCollect w s (seen ||| circle) vs

def psResolve (w : PSFourBraid) (s : Nat) : PSCircles :=
  if w.isEmpty then [(0, 1), (1, 2), (2, 4), (3, 8)]
  else psCollect w s 0 (List.range (psVertexCount w))

def psCircles (parts : PSCircles) : List Nat := parts.map Prod.fst

def psRepresentative (parts : PSCircles) (v : Nat) : Nat :=
  ((parts.find? fun p => p.2.testBit v).getD (v, 0)).1

def psWeight (w : PSFourBraid) (s : Nat) : Nat :=
  ((List.range w.length).filter s.testBit).length

def psLabelMasks : Nat → List Nat → List Nat
  | 0, _ => [0]
  | _ + 1, [] => []
  | n + 1, v :: vs =>
    psLabelMasks (n + 1) vs ++ (psLabelMasks n vs).map (fun mask => psMark mask v)

/-- The internal quantum index is number of one-smoothings plus five plus the
number of circles labeled one minus the number labeled X. Relative to
Remark 2.1 this reverses the framed quantum order and translates it by a
diagram-dependent amount. -/
def psLabels (w : PSFourBraid) (j : Int) (s : Nat) (roots : PSCircles) :
    List PSEnhanced :=
  let reps := psCircles roots
  let upper := psWeight w s + 5 + reps.length
  match j with
  | .ofNat q =>
    if q ≤ upper && (upper - q) % 2 == 0 then
      (psLabelMasks ((upper - q) / 2) reps).map (s, ·)
    else []
  | .negSucc q =>
    let deficit := upper + (q + 1)
    if deficit % 2 == 0 then (psLabelMasks (deficit / 2) reps).map (s, ·)
    else []

def psBasis (w : PSFourBraid) (roots : Nat → PSCircles) (j : Int) (k : Nat) :
    List PSEnhanced :=
  (List.range (2 ^ w.length)).flatMap fun s =>
    if psWeight w s == k then psLabels w j s (roots s) else []

def psTransfer (source : PSCircles) (mask : Nat) (targetCircles : List Nat) : Nat :=
  targetCircles.foldl
    (fun acc v => if mask.testBit (psRepresentative source v) then psMark acc v else acc) 0

/-- Multiplication and comultiplication of the unreduced integral Frobenius
algebra with labels one and X and X squared equal to zero. -/
def psSaddle (source target : PSCircles) (mask : Nat) : List Nat :=
  let before := psCircles source
  let after := psCircles target
  if before.length == after.length + 1 then
    let marked := before.filter (fun v => mask.testBit v)
    let output := marked.foldl (fun acc v => psMark acc (psRepresentative target v)) 0
    if (after.filter output.testBit).length == marked.length then [output] else []
  else if after.length == before.length + 1 then
    let output := psTransfer source mask after
    let split := after.filter fun v =>
      (after.filter fun u => psRepresentative source u == psRepresentative source v).length == 2
    match split with
    | [a, b] => if mask.testBit (psRepresentative source a) then [output]
      else [psMark output a, psMark output b]
    | _ => []
  else []

def psDifferential (w : PSFourBraid) (roots : Nat → PSCircles)
    (x : PSEnhanced) : List (PSEnhanced × Int) :=
  (List.range w.length).flatMap fun k =>
    if x.1.testBit k then []
    else
      let t := psMark x.1 k
      let sign : Int :=
        if ((List.range k).filter x.1.testBit).length % 2 == 0 then 1 else -1
      (psSaddle (roots x.1) (roots t) x.2).map fun label => ((t, label), sign)

def psReadColumn (dest : Array PSEnhanced)
    (terms : List (PSEnhanced × Int)) : Option (List (Nat × Int)) :=
  terms.mapM fun (x, c) => (dest.toList.findIdx? (· == x)).map (·, c)

def psCalculateMatrix (w : PSFourBraid) (roots : Nat → PSCircles)
    (source dest : Array PSEnhanced) : Option PSRawColumns :=
  (source.toList.mapM fun x => psReadColumn dest (psDifferential w roots x)).map List.toArray

/-- Stage zero is empty. Stage k+1 is the group at k one-smoothings. -/
def psStageBasis (w : PSFourBraid) (j : Int) : Nat → Array PSEnhanced
  | 0 => Array.empty
  | k + 1 => if k < w.length + 1 then (psBasis w (psResolve w) j k).toArray else Array.empty

def psStageMatrix (w : PSFourBraid) (j : Int) (t : Nat) : Option PSRawColumns :=
  psCalculateMatrix w (psResolve w) (psStageBasis w j t) (psStageBasis w j (t + 1))

def psDecode (n m : Nat) (data : PSRawColumns) : Fin n → List (Fin m × Int) :=
  fun i => (data[i.val]?.getD []).filterMap fun (r, a) =>
    if h : r < m then some (⟨r, h⟩, a) else none

noncomputable def psSparseVector {m : Nat} : List (Fin m × Int) → PSFree m
  | [] => 0
  | (i, a) :: xs => Finsupp.single i a + psSparseVector xs

noncomputable def psSparseLinear {n m : Nat} (c : Fin n → List (Fin m × Int)) :
    PSFree n →ₗ[Int] PSFree m :=
  Finsupp.linearCombination Int (fun i => psSparseVector (c i))

noncomputable def psD (w : PSFourBraid) (j : Int) (t : Nat) :
    PSFree (psStageBasis w j t).size →ₗ[Int] PSFree (psStageBasis w j (t + 1)).size :=
  psSparseLinear (psDecode _ _ ((psStageMatrix w j t).getD Array.empty))

noncomputable def psBoundary {a n b : Nat} (e : PSFree a →ₗ[Int] PSFree n)
    (d : PSFree n →ₗ[Int] PSFree b) (sq : d.comp e = 0) :
    PSFree a →ₗ[Int] LinearMap.ker d :=
  e.codRestrict _ (fun x => DFunLike.congr_fun sq x)

abbrev PSKh (w : PSFourBraid) (j : Int) (k : Nat)
    (sq : (psD w j (k + 1)).comp (psD w j k) = 0) :=
  LinearMap.ker (psD w j (k + 1)) ⧸
    LinearMap.range (psBoundary (psD w j k) (psD w j (k + 1)) sq)

def psRowMatricesDefined (w : PSFourBraid) (j : Int) : Prop :=
  ∀ t, (psStageMatrix w j t).isSome = true

def psRowHasRanks (w : PSFourBraid) (j : Int) (rank : Nat → Nat) : Prop :=
  psRowMatricesDefined w j ∧
    ∀ k, ∃ sq : (psD w j (k + 1)).comp (psD w j k) = 0,
      Nonempty (PSKh w j k sq ≃ₗ[Int] PSFree (rank k))

def psRowNonzero (w : PSFourBraid) (j : Int) : Prop :=
  psRowMatricesDefined w j ∧
    ∃ (k : Nat) (sq : (psD w j (k + 1)).comp (psD w j k) = 0),
      ∃ x y : PSKh w j k sq, x ≠ y

def psRowVanishes (w : PSFourBraid) (j : Int) : Prop :=
  (∀ t, psStageBasis w j t = Array.empty) ∨ psRowHasRanks w j (fun _ => 0)

/-- Framed homological degree is word length minus twice the number of
one-smoothings. Thus the larger framed degree has the smaller stage index. -/
def psAllowedExtreme (w : PSFourBraid) (j : Int) : Prop :=
  psRowHasRanks w j (fun _ => 0) ∨
  (∃ a : Nat, psRowHasRanks w j (fun k => if k = a then 1 else 0)) ∨
  (∃ (a b r : Nat), a ≤ b ∧ 1 ≤ r ∧ r ≤ 3 ∧
    psRowHasRanks w j (fun k => (if k = a then 1 else 0) + (if k = b then r else 0)))

/-- A braid index of at most four is equivalent to admitting a four-strand
presentation by stabilization. A shift by the writhe in each grading does
not change which row is extreme or the order of its homological degrees. -/
def wishpool_target_prop : Prop :=
  ∀ (w : PSFourBraid) (j : Int), psRowNonzero w j →
    (∀ j' > j, psRowVanishes w j') → psAllowedExtreme w j
