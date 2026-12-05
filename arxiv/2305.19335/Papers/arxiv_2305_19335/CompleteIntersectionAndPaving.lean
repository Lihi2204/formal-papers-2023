/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Cummings, Sergio Da Silva, Megumi
   Harada, Jenna Rajchgot, "Gröbner geometry for regular nilpotent Hessenberg Schubert cells",
   arXiv:2305.19335, https://arxiv.org/abs/2305.19335, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107648. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19335.GroebnerBasis

/-!
# Complete Intersection Property and Affine Pavings for Regular Nilpotent Hessenberg Varieties

Formalization of Sections 5.1–5.2 of Cummings--Da Silva--Harada--Rajchgot (`arXiv:2305.19335`):
complete intersection, minimal generation, regular-sequence, triangular complete intersection,
and polynomial-quotient properties of regular nilpotent Hessenberg Schubert cell ideals $J_{w, h}$,
Zariski affine-space isomorphism for general triangular complete intersections and for Hessenberg
Schubert cells $\mathrm{Hess}(\mathsf{N}, h) \cap X^w_\circ$, and the induced affine paving
of $\mathrm{Hess}(\mathsf{N}, h)$ along any linear extension of strong Bruhat order.

## Main declarations

- `cellIdealHeight_le_length`, `isCompleteIntersectionOfHeight_hessCellIdeal`,
  `notMem_span_ne_cellSeqPoly`, `notMem_span_ne_cellPoly_nonzeroGenIdx`,
  `notMem_span_ne_cellPoly_of_nonzero`, `cellPoly_nonzeroGenIdx_injective`,
  `isTriangularCompleteIntersection_hessCellIdeal`, `isRegular_cellSeqPoly`,
  `hessCellQuotientEquivMvPolynomialFin`, `quotient_hessCellIdeal_algEquiv_fin`,
  `thm_complete_intersection`, `thm_complete_intersection_of_mem_sFixedPoints`: Theorem 5.3
  (`complete intersection`) and regular-sequence / coordinate-ring consequences.
- `cor_CItoAffine_finite`, `cor_CItoAffine`: Corollary 5.4 (`cor:CItoAffine`).
- `hessSchubertCellHomeomorphZeroLocus`, `hessSchubertCell_zariskiHomeomorph_fin`,
  `hessSchubertCell_zariskiHomeomorph_fin_of_mem_sFixedPoints`: Proposition 5.5
  (`cor:PavingByAffines`).
- `isAffinePaving_regNilpotentHess`, `isAffinePaving_regNilpotentHess_sFixedPoints`,
  `isClosed_flagZariski_biUnion_hessSchubertCell`, `exists_isAffinePaving_regNilpotentHess`,
  `exists_isAffinePaving_regNilpotentHess_sFixedPoints`: Theorem 5.6 (Affine Paving Theorem).
- `tridiagonal_four_cell_witness`, `tridiagonal_three_affinePaving_witness`: concrete
  non-vacuity and intended-domain witnesses over `ℚ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.19335`, Sections 5.1–5.2):
`\label{thm: complete intersection}` (Theorem 5.3), `\label{cor:CItoAffine}` (Corollary 5.4),
`\label{cor:PavingByAffines}` (Proposition 5.5), and Theorem 5.6.

## Formalization Notes

None in Sections 5.1–5.2 (assuming the surviving generator convention `NonzeroGenIdx w h`
and height $\Lambda_{w, h}$ established in Section 4).
-/

@[expose] public section

open AlgebraicGeometry Module Module.CompleteFlag
open scoped MonomialOrder

namespace Papers.arxiv_2305_19335

/-! ### 1. Complete intersections and minimal regular generators (Section 5.1) -/

section CompleteIntersection

private lemma cellSeqPoly_apply (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (h : Fin n → Fin n) (i : Fin (cellIdealHeight w h)) :
    cellSeqPoly R w h i = cellPoly R w (cellGenEquiv w h i).1.1 (cellGenEquiv w h i).1.2 :=
  rfl

private lemma cellSeqPivot_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n)
    (hw : IsHessPerm h w) (i : Fin (cellIdealHeight w h)) :
    cellSeqPivot w h hw i =
      cellPivot w hw (cellGenEquiv w h i).1.1 (cellGenEquiv w h i).1.2
        (cellGenEquiv w h i).2.1.le (cellGenEquiv w h i).2.2 :=
  rfl

/-- Number of non-pivot Schubert cell coordinates remaining after triangular elimination. -/
theorem card_compl_range_cellSeqPivot {n : ℕ} {w : Equiv.Perm (Fin n)} {h : Fin n → Fin n}
    (hw : IsHessPerm h w) :
    Fintype.card {s : CellIdx w // s ∉ Set.range (cellSeqPivot w h hw)} =
      (TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h := by
  classical
  have hinj : Function.Injective (cellSeqPivot w h hw) := by
    intro i j hij
    have hkl := cellPivot_injective (cellGenEquiv w h i).2.2 (cellGenEquiv w h j).2.2
      ((cellSeqPivot_apply w h hw i).symm.trans (hij.trans (cellSeqPivot_apply w h hw j)))
    exact (cellGenEquiv w h).injective (Subtype.ext (Prod.ext hkl.1 hkl.2))
  let eRange : Fin (cellIdealHeight w h) ≃ {s : CellIdx w // s ∈ Set.range (cellSeqPivot w h hw)} :=
    Equiv.ofBijective (fun i ↦ ⟨cellSeqPivot w h hw i, i, rfl⟩)
      ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab), fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩⟩
  rw [Fintype.card_subtype_compl, card_cellIdx w, ← Fintype.card_congr eRange, Fintype.card_fin]

/-- Under `IsHessPerm h w`, the ideal height $\Lambda_{w, h}$ is at most the Coxeter length
$\ell(w)$ (the ambient dimension of $X^w_\circ$). -/
theorem cellIdealHeight_le_length {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)}
    (hw : IsHessPerm h w) : cellIdealHeight w h ≤ (TauCeti.permCoxeterSystem n).length w := by
  rw [cellIdealHeight_def, ← card_cellIdx w]
  exact Fintype.card_le_of_injective
    (fun q : NonzeroGenIdx w h ↦ cellPivot w hw q.1.1 q.1.2 q.2.1.le q.2.2)
    (cellPivot_nonzeroGenIdx_injective hw)

/-- Over any field $K$ and any $w$ with `IsHessPerm h w`, the Hessenberg Schubert cell ideal
$J_{w, h}$ is a complete intersection ideal of height $\Lambda_{w, h}$. -/
theorem isCompleteIntersectionOfHeight_hessCellIdeal (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (hessCellIdeal K w h).IsCompleteIntersectionOfHeight (cellIdealHeight w h) :=
  span_range_cellSeqPoly K hw ▸ (isTriangularSeq_cellSeqPoly K hw).isCompleteIntersectionOfHeight

/-- Minimality of the ordered nonzero generating sequence `cellSeqPoly R w h`: over any nontrivial
commutative ring $R$, no entry lies in the ideal generated by the remaining entries. -/
theorem notMem_span_ne_cellSeqPoly (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w)
    (i : Fin (cellIdealHeight w h)) :
    cellSeqPoly R w h i ∉ Ideal.span {cellSeqPoly R w h j | j ≠ i} := by
  have himg : {cellSeqPoly R w h j | j ≠ i} = cellSeqPoly R w h '' {j | j ≠ i} := by
    ext p; simp [Set.mem_image]
  rw [himg]
  exact (isTriangularSeq_cellSeqPoly R hw).notMem_span_ne i

/-- Minimality of the surviving generators indexed by `NonzeroGenIdx w h`. -/
theorem notMem_span_ne_cellPoly_nonzeroGenIdx (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) (q : NonzeroGenIdx w h) :
    cellPoly R w q.1.1 q.1.2 ∉
      Ideal.span {p | ∃ q' : NonzeroGenIdx w h, q' ≠ q ∧ p = cellPoly R w q'.1.1 q'.1.2} := by
  let i : Fin (cellIdealHeight w h) := (cellGenEquiv w h).symm q
  have hq : cellPoly R w q.1.1 q.1.2 = cellSeqPoly R w h i := by
    rw [cellSeqPoly_apply]; simp [i]
  have hset : {p | ∃ q' : NonzeroGenIdx w h, q' ≠ q ∧ p = cellPoly R w q'.1.1 q'.1.2} =
      {cellSeqPoly R w h j | j ≠ i} := by
    ext p; simp only [Set.mem_ofPred_eq, ne_eq]
    constructor
    · rintro ⟨q', hq'q, rfl⟩
      refine ⟨(cellGenEquiv w h).symm q', fun hji ↦ hq'q ((cellGenEquiv w h).symm.injective hji),
        ?_⟩
      rw [cellSeqPoly_apply]; simp
    · rintro ⟨j, hji, rfl⟩
      refine ⟨cellGenEquiv w h j, fun heq ↦ hji (by simp [i, ← heq]), ?_⟩
      rw [cellSeqPoly_apply]
  rw [hq, hset]
  exact notMem_span_ne_cellSeqPoly R hw i

/-- Removing any surviving nonzero generator $g^w_{k,\ell}$ from the full generating set of
$J_{w, h}$ fails to contain $g^w_{k,\ell}$. -/
theorem notMem_span_ne_cellPoly_of_nonzero (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n}
    (hkl : h l < k) (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    cellPoly R w k l ∉ Ideal.span
      {p | ∃ k' l' : Fin n, h l' < k' ∧ (k', l') ≠ (k, l) ∧ p = cellPoly R w k' l'} := by
  let q : NonzeroGenIdx w h := ⟨(k, l), hkl, hv⟩
  have hle : Ideal.span
      {p | ∃ k' l' : Fin n, h l' < k' ∧ (k', l') ≠ (k, l) ∧ p = cellPoly R w k' l'} ≤
      Ideal.span {p | ∃ q' : NonzeroGenIdx w h, q' ≠ q ∧ p = cellPoly R w q'.1.1 q'.1.2} := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k', l', hk'l', hne, rfl⟩
    by_cases hv' : (vPerm w l').val + 1 < (vPerm w k').val
    · exact Ideal.subset_span ⟨⟨(k', l'), hk'l', hv'⟩,
        fun heq ↦ hne (congrArg Subtype.val heq), rfl⟩
    · rw [cellPoly_eq_zero_of_not_nonzeroGenIdx R hw hk'l' hv']; exact Submodule.zero_mem _
  exact fun hmem ↦ notMem_span_ne_cellPoly_nonzeroGenIdx R hw q (hle hmem)

/-- Distinct pairs in `NonzeroGenIdx w h` yield distinct cell polynomials over any nontrivial
commutative ring $R$. -/
theorem cellPoly_nonzeroGenIdx_injective (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    Function.Injective (fun q : NonzeroGenIdx w h ↦ cellPoly R w q.1.1 q.1.2) := by
  intro q₁ q₂ heq
  have hlt := congrArg (cellMonomialOrder w).leadingTerm heq
  rw [leadingTerm_cellPoly_nonzeroGenIdx R hw q₁, leadingTerm_cellPoly_nonzeroGenIdx R hw q₂] at hlt
  exact cellPivot_nonzeroGenIdx_injective hw (MvPolynomial.X_injective (neg_inj.mp hlt))

/-- Under `IsHessPerm h w`, $J_{w, h}$ is a `<_n^w`-triangular complete intersection of height
$\Lambda_{w, h}$ over any field $K$. -/
theorem isTriangularCompleteIntersection_hessCellIdeal (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (cellMonomialOrder w).IsTriangularCompleteIntersection (cellIdealHeight w h)
      (hessCellIdeal K w h) :=
  span_range_cellSeqPoly K hw ▸ (isTriangularSeq_cellSeqPoly K hw).isTriangularCompleteIntersection

/-- Over any integral domain $R$, the ordered sequence `cellSeqPoly R w h` is a regular sequence
in $R[\mathbf{z}_w]$. -/
theorem isRegular_cellSeqPoly (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    RingTheory.Sequence.IsRegular (MvPolynomial (CellIdx w) R)
      (List.ofFn (cellSeqPoly R w h)) :=
  (isTriangularSeq_cellSeqPoly R hw).isRegular

/-- Explicit $R$-algebra isomorphism
`R[z_w] ⧸ J_{w, h} ≃ₐ[R] R[y_1, ..., y_{ℓ(w) - Λ_{w,h}}]` via triangular elimination over any
nontrivial commutative ring $R$. -/
noncomputable def hessCellQuotientEquivMvPolynomialFin (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (MvPolynomial (CellIdx w) R ⧸ hessCellIdeal R w h) ≃ₐ[R]
      MvPolynomial (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h)) R := by
  let htri := isTriangularSeq_cellSeqPoly R hw
  let eIdx : {s : CellIdx w // s ∉ Set.range (cellSeqPivot w h hw)} ≃
      Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h) :=
    (Fintype.equivFin _).trans (finCongr (card_compl_range_cellSeqPivot hw))
  let eQuot : (MvPolynomial (CellIdx w) R ⧸ hessCellIdeal R w h) ≃ₐ[R]
      (MvPolynomial (CellIdx w) R ⧸ Ideal.span (Set.range (cellSeqPoly R w h))) :=
    { Ideal.quotEquivOfEq (span_range_cellSeqPoly R hw).symm with commutes' := fun _ ↦ rfl }
  exact (eQuot.trans htri.quotientEquivMvPolynomial).trans (MvPolynomial.renameEquiv R eIdx)

/-- Existence form of the polynomial-quotient isomorphism for $R[\mathbf{z}_w] / J_{w, h}$ over
any nontrivial commutative ring $R$. -/
theorem quotient_hessCellIdeal_algEquiv_fin (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    Nonempty ((MvPolynomial (CellIdx w) R ⧸ hessCellIdeal R w h) ≃ₐ[R]
      MvPolynomial (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h)) R) :=
  ⟨hessCellQuotientEquivMvPolynomialFin R hw⟩

/-- Over any field $K$, for any permutation $w$ satisfying `IsHessPerm h w`, $J_{w, h}$ is a
complete intersection ideal of height $\Lambda_{w, h}$, the nonzero generators $g^w_{k,\ell}$ form
a minimal generating set, and $J_{w, h}$ is a `<_n^w`-triangular complete intersection. -/
theorem thm_complete_intersection (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (hessCellIdeal K w h).IsCompleteIntersectionOfHeight (cellIdealHeight w h) ∧
      Ideal.span (Set.range (cellSeqPoly K w h)) = hessCellIdeal K w h ∧
      (∀ i : Fin (cellIdealHeight w h),
        cellSeqPoly K w h i ∉ Ideal.span {cellSeqPoly K w h j | j ≠ i}) ∧
      (cellMonomialOrder w).IsTriangularCompleteIntersection (cellIdealHeight w h)
        (hessCellIdeal K w h) :=
  ⟨isCompleteIntersectionOfHeight_hessCellIdeal K hw, span_range_cellSeqPoly K hw,
    notMem_span_ne_cellSeqPoly K hw, isTriangularCompleteIntersection_hessCellIdeal K hw⟩

/-- Over any field $K$, for any indecomposable Hessenberg function $h$ and $w$ with
$P_w \cdot F^{\mathrm{std}}_\bullet \in \mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}}$, $J_{w, h}$ is a
complete intersection of height $\Lambda_{w, h}$, minimally generated by `cellSeqPoly K w h`, and a
`<_n^w`-triangular complete intersection. -/
theorem thm_complete_intersection_of_mem_sFixedPoints (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hh : IsIndecomposableHessenberg h)
    (hw : permFlag K w ∈ sFixedPoints K h) :
    (hessCellIdeal K w h).IsCompleteIntersectionOfHeight (cellIdealHeight w h) ∧
      Ideal.span (Set.range (cellSeqPoly K w h)) = hessCellIdeal K w h ∧
      (∀ i : Fin (cellIdealHeight w h),
        cellSeqPoly K w h i ∉ Ideal.span {cellSeqPoly K w h j | j ≠ i}) ∧
      (cellMonomialOrder w).IsTriangularCompleteIntersection (cellIdealHeight w h)
        (hessCellIdeal K w h) :=
  thm_complete_intersection K ((permFlag_mem_sFixedPoints_iff hh.mono w).mp hw)

/-- Over any field $K$ and finite variable set $\sigma$, every $m$-triangular complete intersection
ideal $I \subseteq K[x_\sigma]$ of height $r$ is prime, has quotient $K$-algebra isomorphic to
$K[y_1, \dots, y_{|\sigma| - r}]$, and has Zariski zero locus homeomorphic to
$\mathbb{A}^{|\sigma| - r}(K)$. -/
theorem cor_CItoAffine_finite {σ K : Type*} [Field K] [Finite σ] {m : MonomialOrder σ} {r : ℕ}
    {I : Ideal (MvPolynomial σ K)} (hI : m.IsTriangularCompleteIntersection r I) :
    I.IsPrime ∧
      Nonempty ((MvPolynomial σ K ⧸ I) ≃ₐ[K] MvPolynomial (Fin (Nat.card σ - r)) K) ∧
      Nonempty (@Homeomorph ↑(MvPolynomial.zeroLocus K I) (Fin (Nat.card σ - r) → K)
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
        (affineZariskiTopology K (Fin (Nat.card σ - r)))) :=
  ⟨hI.isPrime, hI.nonempty_quotientEquivMvPolynomialFin, hI.nonempty_zeroLocusZariskiHomeomorphFin⟩

/-- Over any field $K$, every $m$-triangular complete intersection ideal
$I \subseteq K[x_1, \dots, x_n]$ of height $r$ is prime, has quotient isomorphic to
$K[y_1, \dots, y_{n - r}]$, and has Zariski zero locus homeomorphic to $\mathbb{A}^{n - r}(K)$. -/
theorem cor_CItoAffine {K : Type*} [Field K] {n : ℕ} (m : MonomialOrder (Fin n)) (r : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : m.IsTriangularCompleteIntersection r I) :
    I.IsPrime ∧
      Nonempty ((MvPolynomial (Fin n) K ⧸ I) ≃ₐ[K] MvPolynomial (Fin (n - r)) K) ∧
      Nonempty (@Homeomorph ↑(MvPolynomial.zeroLocus K I) (Fin (n - r) → K)
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n)))
        (affineZariskiTopology K (Fin (n - r)))) := by
  have hfin := cor_CItoAffine_finite hI
  rw [Nat.card_fin] at hfin
  exact hfin

end CompleteIntersection

/-! ### 2. Affine spaces for Hessenberg Schubert cells and affine pavings (Section 5.2) -/

section AffinePavingSection

private lemma isAffinePaving_of_orderIso {K X I J : Type*} [Field K] [TopologicalSpace X]
    [LinearOrder I] [LinearOrder J] {C : I → Set X} (hC : IsAffinePaving K C) (e : J ≃o I) :
    IsAffinePaving K (C ∘ e) := by
  refine ⟨have := hC.finite_index; Finite.of_equiv I e.symm.toEquiv,
    fun j₁ j₂ hne ↦ hC.pairwise_disjoint (e.injective.ne hne), ?_,
    fun j ↦ hC.exists_homeomorph (e j), fun r ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, Function.comp_apply, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC.iUnion_eq_univ ▸ Set.mem_univ x)
    exact ⟨e.symm i, by simpa using hi⟩
  · dsimp only [Function.comp_apply]
    have heq : (⋃ (j : J) (_ : j ≤ r), C (e j)) = ⋃ (i : I) (_ : i ≤ e r), C i := by
      ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨j, hjr, hx⟩ ↦ ⟨e j, e.map_rel_iff.mpr hjr, hx⟩,
        fun ⟨i, hir, hx⟩ ↦ ⟨e.symm i, e.symm_apply_le.mpr hir, by simpa using hx⟩⟩
    rw [heq]; exact hC.isClosed_biUnion_le (e r)

/-- For any monotone $h : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ and permutation $w$, the Schubert
cell chart `cellChartZariskiHomeomorph K w` restricts to a Zariski homeomorphism between the
Hessenberg Schubert cell $\mathrm{Hess}(\mathsf{N}, h) \cap C_w$ and $\mathbb{V}(J_{w, h})$. -/
noncomputable def hessSchubertCellHomeomorphZeroLocus (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : Monotone h) (w : Equiv.Perm (Fin n)) :
    @Homeomorph ↑(regNilpotentHess K h ∩ bruhatCell K w)
      ↑(MvPolynomial.zeroLocus K (hessCellIdeal K w h))
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (CellIdx w))) :=
  let _ : TopologicalSpace (CompleteFlag K n (Fin n → K)) := flagZariskiTopology K n
  let _ : TopologicalSpace (CellIdx w → K) := affineZariskiTopology K (CellIdx w)
  let eCell := cellChartZariskiHomeomorph K w
  { toFun := fun F ↦ ⟨eCell.symm ⟨F.1, F.2.2⟩, by
      rw [mem_zeroLocus_hessCellIdeal_iff w hh]
      have hflag : omegaGL w (eCell.symm ⟨F.1, F.2.2⟩) • stdCompleteFlag K n = F.1 := by
        rw [← coe_cellChartZariskiHomeomorph_apply]
        exact congrArg Subtype.val (eCell.apply_symm_apply ⟨F.1, F.2.2⟩)
      rw [hflag]; exact F.2.1⟩
    invFun := fun z ↦ ⟨(eCell z.1 : CompleteFlag K n (Fin n → K)),
      by
        rw [coe_cellChartZariskiHomeomorph_apply]
        exact (mem_zeroLocus_hessCellIdeal_iff w hh z.1).mp z.2,
      (eCell z.1).2⟩
    left_inv := fun F ↦ Subtype.ext
      (congrArg (Subtype.val : bruhatCell K w → _) (eCell.apply_symm_apply ⟨F.1, F.2.2⟩))
    right_inv := fun z ↦ Subtype.ext (eCell.symm_apply_apply z.1)
    continuous_toFun :=
      (eCell.continuous_symm.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun :=
      (continuous_subtype_val.comp (eCell.continuous.comp continuous_subtype_val)).subtype_mk _ }

/-- Over any field $K$, for any indecomposable Hessenberg function $h$ and $w$ with
`IsHessPerm h w`, the Hessenberg Schubert cell $\mathrm{Hess}(\mathsf{N}, h) \cap C_w$ is
Zariski-homeomorphic to $\mathbb{A}^{\ell(w) - \Lambda_{w, h}}(K)$. -/
theorem hessSchubertCell_zariskiHomeomorph_fin (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hh : IsIndecomposableHessenberg h) (hw : IsHessPerm h w) :
    Nonempty (@Homeomorph ↑(regNilpotentHess K h ∩ bruhatCell K w)
      (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h) → K)
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (affineZariskiTopology K
        (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h)))) := by
  let _ : TopologicalSpace (CompleteFlag K n (Fin n → K)) := flagZariskiTopology K n
  let _ : TopologicalSpace (CellIdx w → K) := affineZariskiTopology K (CellIdx w)
  let _ : TopologicalSpace
      (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h) → K) :=
    affineZariskiTopology K (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h))
  have hzero : Nonempty (@Homeomorph ↑(MvPolynomial.zeroLocus K (hessCellIdeal K w h))
      (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h) → K)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (CellIdx w)))
      (affineZariskiTopology K
        (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h)))) := by
    rw [← span_range_cellSeqPoly K hw, ← card_cellIdx w, ← Nat.card_eq_fintype_card]
    exact (isTriangularSeq_cellSeqPoly K hw).nonempty_zeroLocusZariskiHomeomorphFin
  obtain ⟨hAff⟩ := hzero
  exact ⟨(hessSchubertCellHomeomorphZeroLocus K hh.mono w).trans hAff⟩

/-- Over any field $K$, for any indecomposable Hessenberg function $h$ and $w$ with
$P_w \cdot F^{\mathrm{std}}_\bullet \in \mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}}$, the Hessenberg
Schubert cell $\mathrm{Hess}(\mathsf{N}, h) \cap C_w$ is Zariski-homeomorphic to
$\mathbb{A}^{\ell(w) - \Lambda_{w, h}}(K)$. -/
theorem hessSchubertCell_zariskiHomeomorph_fin_of_mem_sFixedPoints (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hh : IsIndecomposableHessenberg h)
    (hw : permFlag K w ∈ sFixedPoints K h) :
    Nonempty (@Homeomorph ↑(regNilpotentHess K h ∩ bruhatCell K w)
      (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h) → K)
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (affineZariskiTopology K
        (Fin ((TauCeti.permCoxeterSystem n).length w - cellIdealHeight w h)))) :=
  hessSchubertCell_zariskiHomeomorph_fin K hh ((permFlag_mem_sFixedPoints_iff hh.mono w).mp hw)

/-- Over any field $K$, for any indecomposable Hessenberg function $h$, the regular nilpotent
Hessenberg variety $\mathrm{Hess}(\mathsf{N}, h)$ admits an affine paving by the Hessenberg
Schubert cells $\{\mathrm{Hess}(\mathsf{N}, h) \cap C_w : \mathrm{IsHessPerm}\,h\,w\}$, ordered by
any linear order on $\mathfrak{S}_n$ extending strong Bruhat order. -/
theorem isAffinePaving_regNilpotentHess (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) (inst : LinearOrder (Equiv.Perm (Fin n)))
    (hbr : ∀ u v : Equiv.Perm (Fin n),
      (TauCeti.permCoxeterSystem n).BruhatLE u v → inst.le u v) :
    @IsAffinePaving K _ ↑(regNilpotentHess K h) {w : Equiv.Perm (Fin n) // IsHessPerm h w}
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (@Subtype.instLinearOrder _ inst _)
      (fun w ↦ {F : ↑(regNilpotentHess K h) | F.1 ∈ bruhatCell K w.1}) := by
  let _ : LinearOrder (Equiv.Perm (Fin n)) := inst
  let _ : TopologicalSpace (CompleteFlag K n (Fin n → K)) := flagZariskiTopology K n
  have hBruhat : IsAffinePaving K (bruhatCell K) :=
    isAffinePaving_bruhatCell K (fun _ _ huv ↦ hbr _ _ huv)
  have hSub := hBruhat.subtype (regNilpotentHess K h) fun w ↦
    ⟨(TauCeti.permCoxeterSystem n).length w.1 - cellIdealHeight w.1 h,
      hessSchubertCell_zariskiHomeomorph_fin K hh
        ((nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono w.1).mp w.2)⟩
  let e : {w : Equiv.Perm (Fin n) // IsHessPerm h w} ≃o
      {w : Equiv.Perm (Fin n) // (regNilpotentHess K h ∩ bruhatCell K w).Nonempty} :=
    { toFun := fun w ↦
        ⟨w.1, (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono w.1).mpr w.2⟩
      invFun := fun w ↦
        ⟨w.1, (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono w.1).mp w.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact isAffinePaving_of_orderIso hSub e

/-- Affine paving of $\mathrm{Hess}(\mathsf{N}, h)$ indexed directly by permutations $w$ with
$P_w \cdot F^{\mathrm{std}}_\bullet \in \mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}}$. -/
theorem isAffinePaving_regNilpotentHess_sFixedPoints (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h)
    (inst : LinearOrder (Equiv.Perm (Fin n)))
    (hbr : ∀ u v : Equiv.Perm (Fin n),
      (TauCeti.permCoxeterSystem n).BruhatLE u v → inst.le u v) :
    @IsAffinePaving K _ ↑(regNilpotentHess K h)
      {w : Equiv.Perm (Fin n) // permFlag K w ∈ sFixedPoints K h}
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (@Subtype.instLinearOrder _ inst _)
      (fun w ↦ {F : ↑(regNilpotentHess K h) | F.1 ∈ bruhatCell K w.1}) := by
  let _ : LinearOrder (Equiv.Perm (Fin n)) := inst
  let _ : TopologicalSpace (CompleteFlag K n (Fin n → K)) := flagZariskiTopology K n
  let e : {w : Equiv.Perm (Fin n) // permFlag K w ∈ sFixedPoints K h} ≃o
      {w : Equiv.Perm (Fin n) // IsHessPerm h w} :=
    { toFun := fun w ↦ ⟨w.1, (permFlag_mem_sFixedPoints_iff hh.mono w.1).mp w.2⟩
      invFun := fun w ↦ ⟨w.1, (permFlag_mem_sFixedPoints_iff hh.mono w.1).mpr w.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact isAffinePaving_of_orderIso (isAffinePaving_regNilpotentHess K hh inst hbr) e

/-- Every initial union of Hessenberg Schubert cells along a linear extension of strong Bruhat
order is Zariski closed inside the ambient flag variety $\mathrm{Fl}_n(K^n)$. -/
theorem isClosed_flagZariski_biUnion_hessSchubertCell (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h)
    (inst : LinearOrder (Equiv.Perm (Fin n)))
    (hbr : ∀ u v : Equiv.Perm (Fin n),
      (TauCeti.permCoxeterSystem n).BruhatLE u v → inst.le u v)
    (r : {w : Equiv.Perm (Fin n) // IsHessPerm h w}) :
    @IsClosed (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n)
      (⋃ (j : {w : Equiv.Perm (Fin n) // IsHessPerm h w})
        (_ : @LE.le _ (@Subtype.instLinearOrder _ inst _).toLE j r),
        regNilpotentHess K h ∩ bruhatCell K j.1) := by
  let _ : LinearOrder (Equiv.Perm (Fin n)) := inst
  let _ : TopologicalSpace (CompleteFlag K n (Fin n → K)) := flagZariskiTopology K n
  have hBruhat : IsAffinePaving K (bruhatCell K) :=
    isAffinePaving_bruhatCell K (fun _ _ huv ↦ hbr _ _ huv)
  have hClosed := hBruhat.isClosed_biUnion_inter_of_isClosed
    (isClosed_flagZariski_regNilpotentHess hh.mono)
    ⟨r.1, (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono r.1).mpr r.2⟩
  have heq : (⋃ (j : {w : Equiv.Perm (Fin n) // IsHessPerm h w}) (_ : j ≤ r),
        regNilpotentHess K h ∩ bruhatCell K j.1) =
      ⋃ (j : {w : Equiv.Perm (Fin n) // (regNilpotentHess K h ∩ bruhatCell K w).Nonempty})
        (_ : j ≤ ⟨r.1, (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono r.1).mpr
          r.2⟩),
        regNilpotentHess K h ∩ bruhatCell K j.1 := by
    ext F; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hjr, hF⟩ ↦ ⟨⟨j.1,
        (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono j.1).mpr j.2⟩,
        hjr, hF⟩,
      fun ⟨j, hjr, hF⟩ ↦ ⟨⟨j.1,
        (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono j.1).mp j.2⟩,
        hjr, hF⟩⟩
  rw [heq]; exact hClosed

/-- Unconditional existence of an affine paving of $\mathrm{Hess}(\mathsf{N}, h)$ along a
linear extension of strong Bruhat order over any field $K$. -/
theorem exists_isAffinePaving_regNilpotentHess (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) :
    ∃ inst : LinearOrder (Equiv.Perm (Fin n)),
      (∀ u v : Equiv.Perm (Fin n),
        (TauCeti.permCoxeterSystem n).BruhatLE u v → inst.le u v) ∧
      @IsAffinePaving K _ ↑(regNilpotentHess K h) {w : Equiv.Perm (Fin n) // IsHessPerm h w}
        (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
        (@Subtype.instLinearOrder _ inst _)
        (fun w ↦ {F : ↑(regNilpotentHess K h) | F.1 ∈ bruhatCell K w.1}) :=
  let ⟨lo, hlo⟩ := exists_linearExtension_bruhatLE n
  ⟨lo, fun _ _ huv ↦ hlo huv, isAffinePaving_regNilpotentHess K hh lo (fun _ _ huv ↦ hlo huv)⟩

/-- Unconditional existence of an affine paving of $\mathrm{Hess}(\mathsf{N}, h)$ indexed by
$w \in \mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}}$. -/
theorem exists_isAffinePaving_regNilpotentHess_sFixedPoints (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    ∃ inst : LinearOrder (Equiv.Perm (Fin n)),
      (∀ u v : Equiv.Perm (Fin n),
        (TauCeti.permCoxeterSystem n).BruhatLE u v → inst.le u v) ∧
      @IsAffinePaving K _ ↑(regNilpotentHess K h)
        {w : Equiv.Perm (Fin n) // permFlag K w ∈ sFixedPoints K h}
        (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
        (@Subtype.instLinearOrder _ inst _)
        (fun w ↦ {F : ↑(regNilpotentHess K h) | F.1 ∈ bruhatCell K w.1}) :=
  let ⟨lo, hlo⟩ := exists_linearExtension_bruhatLE n
  ⟨lo, fun _ _ huv ↦ hlo huv,
    isAffinePaving_regNilpotentHess_sFixedPoints K hh lo (fun _ _ huv ↦ hlo huv)⟩

end AffinePavingSection

/-! ### 3. Joint intended-domain non-vacuity witnesses on $\mathbb{Q}$ -/

section Witnesses

/-- Concrete non-degenerate witness on $\mathrm{Fl}_4(\mathbb{Q}^4)$ for the tridiagonal
Hessenberg function $h = (2, 3, 4, 4)$ and $w = 3214 \in \mathfrak{S}_4$: `hessCellIdeal ℚ w h`
is a height-$1$ triangular complete intersection in a $3$-dimensional Schubert cell, with
regular minimal generator sequence and $2$-dimensional Hessenberg Schubert cell homeomorphic
to $\mathbb{A}^2(\mathbb{Q})$. -/
theorem tridiagonal_four_cell_witness :
    let h : Fin 4 → Fin 4 := Matrix.tridiagonalHessenberg 4
    let w : Equiv.Perm (Fin 4) := ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
    IsIndecomposableHessenberg h ∧ IsHessPerm h w ∧
      cellIdealHeight w h = 1 ∧ (TauCeti.permCoxeterSystem 4).length w = 3 ∧
      (hessCellIdeal ℚ w h).IsCompleteIntersectionOfHeight 1 ∧
      (cellMonomialOrder w).IsTriangularCompleteIntersection 1 (hessCellIdeal ℚ w h) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial (CellIdx w) ℚ)
        (List.ofFn (cellSeqPoly ℚ w h)) ∧
      Nonempty ((MvPolynomial (CellIdx w) ℚ ⧸ hessCellIdeal ℚ w h) ≃ₐ[ℚ]
        MvPolynomial (Fin 2) ℚ) ∧
      Nonempty (@Homeomorph ↑(regNilpotentHess ℚ h ∩ bruhatCell ℚ w) (Fin 2 → ℚ)
        (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology ℚ 4))
        (affineZariskiTopology ℚ (Fin 2))) := by
  intro h w
  have hh : IsIndecomposableHessenberg h :=
    ⟨Matrix.isHessenbergFunction_tridiagonalHessenberg 4,
      Matrix.isIrreducibleHessenberg_tridiagonalHessenberg 4⟩
  have hw : IsHessPerm h w := by decide
  have hht : cellIdealHeight w h = 1 := by rw [cellIdealHeight_def, Fintype.card_subtype]; decide
  have hlen : (TauCeti.permCoxeterSystem 4).length w = 3 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]; decide
  have hci := hht ▸ isCompleteIntersectionOfHeight_hessCellIdeal ℚ hw
  have htci := hht ▸ isTriangularCompleteIntersection_hessCellIdeal ℚ hw
  have hreg := isRegular_cellSeqPoly ℚ hw
  have halg : Nonempty ((MvPolynomial (CellIdx w) ℚ ⧸ hessCellIdeal ℚ w h) ≃ₐ[ℚ]
      MvPolynomial (Fin 2) ℚ) := by
    have hq := quotient_hessCellIdeal_algEquiv_fin ℚ hw
    rwa [hlen, hht] at hq
  have hhom : Nonempty (@Homeomorph ↑(regNilpotentHess ℚ h ∩ bruhatCell ℚ w) (Fin 2 → ℚ)
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology ℚ 4))
      (affineZariskiTopology ℚ (Fin 2))) := by
    have hz := hessSchubertCell_zariskiHomeomorph_fin ℚ hh hw
    rwa [hlen, hht] at hz
  exact ⟨hh, hw, hht, hlen, hci, htci, hreg, halg, hhom⟩

/-- Concrete affine-paving witness for the $n = 3$ tridiagonal Hessenberg variety over $\mathbb{Q}$:
out of the $6$ Schubert cells in $\mathrm{Fl}_3(\mathbb{Q}^3)$, exactly $4$ intersect
$\mathrm{Hess}(\mathsf{N}, (2, 3, 3))$, yielding an explicit $4$-cell affine paving. -/
theorem tridiagonal_three_affinePaving_witness :
    let h : Fin 3 → Fin 3 := Matrix.tridiagonalHessenberg 3
    IsIndecomposableHessenberg h ∧
      Fintype.card {w : Equiv.Perm (Fin 3) // IsHessPerm h w} = 4 ∧
      ∃ inst : LinearOrder (Equiv.Perm (Fin 3)),
        (∀ u v : Equiv.Perm (Fin 3),
          (TauCeti.permCoxeterSystem 3).BruhatLE u v → inst.le u v) ∧
        @IsAffinePaving ℚ _ ↑(regNilpotentHess ℚ h) {w : Equiv.Perm (Fin 3) // IsHessPerm h w}
          (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology ℚ 3))
          (@Subtype.instLinearOrder _ inst _)
          (fun w ↦ {F : ↑(regNilpotentHess ℚ h) | F.1 ∈ bruhatCell ℚ w.1}) := by
  intro h
  have hh : IsIndecomposableHessenberg h :=
    ⟨Matrix.isHessenbergFunction_tridiagonalHessenberg 3,
      Matrix.isIrreducibleHessenberg_tridiagonalHessenberg 3⟩
  have hcard : Fintype.card {w : Equiv.Perm (Fin 3) // IsHessPerm h w} = 4 := by
    rw [Fintype.card_subtype]; decide
  exact ⟨hh, hcard, exists_isAffinePaving_regNilpotentHess ℚ hh⟩

end Witnesses

end Papers.arxiv_2305_19335
