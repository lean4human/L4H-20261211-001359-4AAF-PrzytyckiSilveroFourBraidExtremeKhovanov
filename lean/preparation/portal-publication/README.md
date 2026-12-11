# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Przytycki and Silvero’s conjecture on the extreme Khovanov homology of four-braid closures

## Original statement

    Let $L$ be a link, and let $j_{\mathrm{act}}$ be the least quantum grading with $\operatorname{Kh}^{*,j_{\mathrm{act}}}(L;\mathbb Z)\ne 0$ in the paper’s framed grading convention. Suppose this row, as a homologically graded abelian group, is not isomorphic to any of
    $$
    0,\qquad \mathbb Z[k],\qquad
    \mathbb Z[k]\oplus\mathbb Z^{r}[i]
    \quad (k,i\in\mathbb Z,\ k\ge i,\ 1\le r\le 3).
    $$
    Then the braid index of $L$ is greater than four.

## Source or original work

    Józef H. Przytycki and Marithania Silvero, Khovanov homology, wedges of spheres and complexity. The conjecture is the opening paragraph of Section 9.1 on page 36 of arXiv:2305.18648v1 (29 May 2023). The graded list is in Corollary 1.6 on page 3 and the conventions are in Section 2 and Remarks 2.1–2.2 on pages 4–5. The journal version appeared in 2024, DOI 10.1007/s13398-024-01594-z.

## Definitions and assumptions

    Use unreduced Khovanov homology with integral coefficients. The brackets in $\mathbb Z[k]$ and $\mathbb Z^r[i]$ put the indicated groups in the stated homological degrees. The list includes zero as in Corollary 1.6. The row picked by $j_{\mathrm{act}}$ is nonzero by definition.
    
    Equivalently, every word on four strands must have an allowed lowest nonzero row on its closure. Every link of braid index at most four admits a four-strand presentation by braid stabilization. Diagram-dependent translations of the gradings preserve the graded list. In the Lean cube, if $c$ is the number of crossings, $m$ the number of one-smoothings, and $u,v$ count circles labeled $1,X$ respectively, the framed homological degree is $c-2m$. The internal quantum index $q=m+5+u-v$ is related to the framed quantum degree by $j_{\mathrm{fr}}=c+10-2q$. The target therefore selects the largest $q$ with nonzero homology and retains the stated homological ordering.
