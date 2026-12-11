-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Topology.FourBraidKhovanovCounterexample

/- Trureturing revision 5f1bb01d92f79c036c93b564d2a7931573620ef4.
   The fixed cube certificate is fourBraid_integral_extreme_counterexample.
   The associated upstream refutation is gradedExtremeClaim_refuted. -/

open D5.S3.Topology.FourBraidKhovanovCube

private theorem transferRanks (q : Nat) (rank : Nat → Nat)
    (h : (integralRow q).Computes rank) : psRowHasRanks braid (.ofNat q) rank := by
  refine ⟨h.defined, ?_⟩
  intro k
  exact ⟨h.square k, h.homology k⟩

private theorem transferEmpty (q : Nat) (h : ∀ t, stageBasis q t = Array.empty) :
    ∀ t, psStageBasis braid (.ofNat q) t = Array.empty := by
  intro t
  exact h t

private theorem freeRankUnique {a b : Nat} (e : PSFree a ≃ₗ[Int] PSFree b) :
    a = b := by
  first
  | simpa using e.finrank_eq
  | simpa [Module.finrank_finsupp] using e.finrank_eq
  | let u : Module.Basis (Fin a) Int (PSFree b) := Finsupp.basisSingleOne.map e
    let v : Module.Basis (Fin b) Int (PSFree b) := Finsupp.basisSingleOne
    simpa using Fintype.card_congr (u.indexEquiv v)
  | let u : Basis (Fin a) Int (PSFree b) := Finsupp.basisSingleOne.map e
    let v : Basis (Fin b) Int (PSFree b) := Finsupp.basisSingleOne
    simpa using Fintype.card_congr (u.indexEquiv v)

private theorem rowRanksUnique {w : PSFourBraid} {q : Int} {a b : Nat → Nat}
    (ha : psRowHasRanks w q a) (hb : psRowHasRanks w q b) (k : Nat) :
    a k = b k := by
  obtain ⟨_, ⟨ea⟩⟩ := ha.2 k
  obtain ⟨_, ⟨eb⟩⟩ := hb.2 k
  exact freeRankUnique (ea.symm.trans eb)

private theorem witnessNonzero (h :
    psRowHasRanks braid 17 (fun k => if k = 7 then 2 else if k = 8 then 1 else 0)) :
    psRowNonzero braid 17 := by
  obtain ⟨sq, ⟨e⟩⟩ := h.2 7
  have e' : PSKh braid 17 7 sq ≃ₗ[Int] PSFree 2 := e
  refine ⟨h.1, 7, sq, e'.symm (Finsupp.single 0 1), e'.symm 0, ?_⟩
  intro he
  have hv := congrArg (fun f : PSFree 2 => f (0 : Fin 2)) (e'.symm.injective he)
  simpa using hv

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  obtain ⟨empty, vanishes21, vanishes19, _, _, _⟩ :=
    fourBraid_integral_extreme_counterexample
  have ranks := transferRanks 17 _ quantum17_integral
  have higher (q : Int) (hq : q > 17) : psRowVanishes braid q := by
    cases q with
    | negSucc q => omega
    | ofNat q =>
      have hq' : q > 17 := by omega
      rcases eq_or_ne q 19 with h19 | h19
      · subst q
        exact Or.inr (transferRanks 19 _ vanishes19)
      rcases eq_or_ne q 21 with h21 | h21
      · subst q
        exact Or.inr (transferRanks 21 _ vanishes21)
      exact Or.inl (transferEmpty q (empty q hq' h19 h21))
  rcases claim braid 17 (witnessNonzero ranks) higher with zero | one | many
  · have h := rowRanksUnique ranks zero 7
    norm_num at h
  · obtain ⟨a, ha⟩ := one
    have h := rowRanksUnique ranks ha 7
    change (2 : Nat) = (if 7 = a then 1 else 0) at h
    split_ifs at h <;> omega
  · obtain ⟨a, b, r, order, lower, upper, hr⟩ := many
    have h7 := rowRanksUnique ranks hr 7
    have h8 := rowRanksUnique ranks hr 8
    change (2 : Nat) = (if 7 = a then 1 else 0) + (if 7 = b then r else 0) at h7
    change (1 : Nat) = (if 8 = a then 1 else 0) + (if 8 = b then r else 0) at h8
    split_ifs at h7 h8 <;> omega
