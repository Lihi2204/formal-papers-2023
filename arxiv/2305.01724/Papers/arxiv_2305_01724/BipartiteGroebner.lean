/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.ChainCriterion
public import Papers.arxiv_2305_01724.AdjacencyTransplant
public import Papers.arxiv_2305_01724.ViolationLeadingTerm

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Gröbner Bases and Radicality for Bipartite Determinantal Ideals

This module completes the proof of the main theorem of Illian–Li (`arXiv:2305.01724v3`,
Sections 1, 2.1, 2.8, and 2.9): for any bipartite quiver `Q`, dimension vector `m`, rank vector
`u`, commutative ring `K`, and consistent lexicographic variable order `ord`, the natural
generators `naturalGenerators Q m K u = ⋃_γ D_{u_γ + 1}(A_γ)` form a Gröbner basis of the
bipartite determinantal ideal `bipartiteDeterminantalIdeal Q m K u`.

0. **Möller's S-polynomial chain criterion (Proposition ):** Public recalls
   `isGroebnerBasis_iff_hasSPolynomialChain` (over a field) and
   `isGroebnerBasis_iff_hasSPolynomialChain_of_isUnit` (over any commutative ring for generators
   with unit leading coefficients) from `PaperLib.RingTheory.Groebner.ChainCriterion`.

1. **Single-matrix S-polynomial bridge:** Embedding the `R × C` coordinate grid of any vertex
   matrix `A_γ` into the single-arrow auxiliary quiver `singleArrowQuiver` transports the
   bipartite violation criterion
   (`MinorPair.hasSufficientlySmallLeadingTerms_of_not_hasStrictViolation`) back to a single
   vertex matrix, yielding one-step S-polynomial expansions whenever
   `¬ HasSingleStrictViolation` or `¬ IsDefective` (Lemma , part 2).

2. **Single-matrix S-polynomial chains:** Strong induction on `minorDistance` combined with
   `not_isDefective_of_isAAdjacentInL` constructs an S-polynomial chain in `D_u^L(A_γ)` between
   any two minors `M, N ∈ D_u(A_γ)` (Proposition ).

3. **Bipartite S-polynomial chains:** Minimizing `minorDistance` over the finite product
   `D_u^L(A_{γ₁}) × D_v^L(A_{γ₂})` produces an `(A, B)`-adjacent (or equal) pair `(M', N')`
   whose S-polynomial expands with strictly smaller leading terms (Proposition
   (a)), and splicing single-matrix chains `M → M'` and `N' → N` through `(M', N')` yields an
   S-polynomial chain from `M` to `N` in `D_u^L(A_{γ₁}) ∪ D_v^L(A_{γ₂})`
   (Proposition  (b)).

4. **Main theorem, radicality, and 4-vertex example:** Combining the single-matrix, sink-source,
   and disjoint-support same-parity cases via Möller's chain criterion
   (`MonomialOrder.isGroebnerBasis_span_of_hasSPolynomialChain`) establishes
   `isGroebnerBasis_bipartiteDeterminantalIdeal` (Theorem )
   over any commutative ring `K`. Because the diagonal leading monomials of strict minors are
   squarefree and monic, both the initial ideal and `bipartiteDeterminantalIdeal` are radical over
   any reduced commutative ring `K`. The theorem and radicality are instantiated on the 4-vertex,
   8-arrow quiver `fourVertexQuiver` from Section 1.

## Main declarations

* `Papers.arxiv_2305_01724.isGroebnerBasis_iff_hasSPolynomialChain`
* `Papers.arxiv_2305_01724.isGroebnerBasis_iff_hasSPolynomialChain_of_isUnit`
* `Papers.arxiv_2305_01724.exists_sPolynomial_eq_sum_single_of_not_hasSingleStrictViolation`
* `Papers.arxiv_2305_01724.hasSPolynomialChain_single_of_not_hasSingleStrictViolation`
* `Papers.arxiv_2305_01724.exists_sPolynomial_eq_sum_single_of_not_isDefective`
* `Papers.arxiv_2305_01724.hasSPolynomialChain_single_of_not_isDefective`
* `Papers.arxiv_2305_01724.exists_sPolynomialChain_single`
* `Papers.arxiv_2305_01724.exists_min_distance_pair_sPolynomial_eq_sum`
* `Papers.arxiv_2305_01724.exists_min_distance_pair_sPolynomialChain`
* `Papers.arxiv_2305_01724.exists_sPolynomialChain_bipartite`
* `Papers.arxiv_2305_01724.disjoint_minorVars_of_same_parity`
* `Papers.arxiv_2305_01724.isGroebnerBasis_bipartiteDeterminantalIdeal`
* `Papers.arxiv_2305_01724.isRadical_initialIdeal_bipartiteDeterminantalIdeal`
* `Papers.arxiv_2305_01724.isRadical_bipartiteDeterminantalIdeal`
* `Papers.arxiv_2305_01724.isGroebnerBasis_fourVertex`
* `Papers.arxiv_2305_01724.isGroebnerBasis_fourVertex_canonical`
* `Papers.arxiv_2305_01724.isRadical_fourVertex`

## Source correspondence

Corresponds to `arXiv:2305.01724v3` (`main.tex`), Sections 1, 2.1,
2.8, and 2.9:
* Proposition  → `isGroebnerBasis_iff_hasSPolynomialChain`,
  `isGroebnerBasis_iff_hasSPolynomialChain_of_isUnit`.
* Theorem  → `isGroebnerBasis_bipartiteDeterminantalIdeal`,
  `isRadical_initialIdeal_bipartiteDeterminantalIdeal`, `isRadical_bipartiteDeterminantalIdeal`.
* Section 1 4-vertex example → `isGroebnerBasis_fourVertex`,
  `isGroebnerBasis_fourVertex_canonical`, `isRadical_fourVertex`.
* Lemma  (part 2) → `exists_sPolynomial_eq_sum_single_of_not_isDefective`,
  `hasSPolynomialChain_single_of_not_isDefective`.
* Proposition  → `exists_sPolynomialChain_single`.
* Proposition  (a) → `exists_min_distance_pair_sPolynomial_eq_sum`,
  `exists_min_distance_pair_sPolynomialChain`.
* Proposition  (b) → `exists_sPolynomialChain_bipartite`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset
open scoped MonomialOrder

/-! ### Proposition : Möller's S-polynomial chain criterion -/

section ChainCriterion

/-- **Proposition  (Möller's chain criterion over a field):** A subset `G` of
polynomials over a field `K` is a Gröbner basis of `Ideal.span G` with respect to `m` if and only
if every pair of nonzero elements `f, g ∈ G` is connected by an S-polynomial chain in `G` whose
intermediate polynomials have leading monomials dividing `lcm(LM(f), LM(g))`. -/
theorem isGroebnerBasis_iff_hasSPolynomialChain
    {σ K : Type*} [Field K] (m : MonomialOrder σ) (G : Set (MvPolynomial σ K)) :
    m.IsGroebnerBasis G (Ideal.span G) ↔
      ∀ f ∈ G, f ≠ 0 → ∀ g ∈ G, g ≠ 0 → m.HasSPolynomialChain G f g :=
  m.isGroebnerBasis_span_iff_hasSPolynomialChain_field

/-- **Proposition  (unit-leading-coefficient generalization):** Over any commutative
ring `K`, a subset `G` whose nonzero elements have unit leading coefficients is a Gröbner basis of
`Ideal.span G` if and only if every pair of nonzero elements `f, g ∈ G` is connected by an
S-polynomial chain in `G`. -/
theorem isGroebnerBasis_iff_hasSPolynomialChain_of_isUnit
    {σ K : Type*} [CommRing K] (m : MonomialOrder σ) {G : Set (MvPolynomial σ K)}
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    m.IsGroebnerBasis G (Ideal.span G) ↔
      ∀ f ∈ G, f ≠ 0 → ∀ g ∈ G, g ≠ 0 → m.HasSPolynomialChain G f g :=
  m.isGroebnerBasis_span_iff_hasSPolynomialChain hG

end ChainCriterion

/-! ### Section 1: Single-matrix S-polynomial bridge via 1-arrow auxiliary quiver -/

section SingleMatrixBridge

private abbrev rectDim (R C : ℕ) : Fin singleArrowQuiver.numVertices → ℕ
  | ⟨0, _⟩ => R
  | ⟨1, _⟩ => C

private abbrev singleSinkV : Fin singleArrowQuiver.numVertices := ⟨0, by decide⟩
private abbrev singleSrcV : Fin singleArrowQuiver.numVertices := ⟨1, by decide⟩

private def singleSinkColIso (R C : ℕ) :
    Fin C ≃o ColIdx singleArrowQuiver (rectDim R C) singleSinkV where
  toFun j := ⟨⟨0, by decide⟩, j⟩
  invFun c := c.col
  left_inv _ := rfl
  right_inv c := by
    have hcard : inArrowsCard singleArrowQuiver singleSinkV = 1 := by decide
    exact SinkColIdx.ext_val (Fin.ext (by have := c.arrowIdx.isLt; omega)) rfl
  map_rel_iff' {a b} := by
    change (⟨⟨0, by decide⟩, a⟩ : SinkColIdx singleArrowQuiver (rectDim R C) singleSinkV) ≤
      ⟨⟨0, by decide⟩, b⟩ ↔ a ≤ b
    rw [← not_lt, ← not_lt, SinkColIdx.lt_iff]
    simp only [lt_irrefl, false_or, true_and]
    exact Iff.rfl

private def singleSrcRowIso (R C : ℕ) :
    Fin R ≃o RowIdx singleArrowQuiver (rectDim R C) singleSrcV where
  toFun i := ⟨⟨0, by decide⟩, i⟩
  invFun r := r.row
  left_inv _ := rfl
  right_inv r := by
    have hcard : outArrowsCard singleArrowQuiver singleSrcV = 1 := by decide
    exact SourceRowIdx.ext_val (Fin.ext (by have := r.arrowIdx.isLt; omega)) rfl
  map_rel_iff' {a b} := by
    change (⟨⟨0, by decide⟩, a⟩ : SourceRowIdx singleArrowQuiver (rectDim R C) singleSrcV) ≤
      ⟨⟨0, by decide⟩, b⟩ ↔ a ≤ b
    rw [← not_lt, ← not_lt, SourceRowIdx.lt_iff]
    simp only [lt_irrefl, false_or, true_and]
    exact Iff.rfl

private theorem phi_singleSink (R C : ℕ)
    (r : RowIdx singleArrowQuiver (rectDim R C) singleSinkV)
    (c : ColIdx singleArrowQuiver (rectDim R C) singleSinkV) :
    phi singleArrowQuiver (rectDim R C) singleSinkV (r, c) =
      ⟨⟨0, by decide⟩, r, (singleSinkColIso R C).symm c⟩ := by
  have h0 : singleArrowQuiver.isSink singleSinkV = true := rfl
  refine LatticePoint.ext_val (Fin.ext ?_) ?_ ?_
  · have hlt : (phi singleArrowQuiver (rectDim R C) singleSinkV (r, c)).page.val < 1 :=
      (phi singleArrowQuiver (rectDim R C) singleSinkV (r, c)).page.isLt
    dsimp; omega
  · exact row_val_phiSink h0 r c
  · exact col_val_phiSink h0 r c

private theorem phi_singleSrc (R C : ℕ)
    (r : RowIdx singleArrowQuiver (rectDim R C) singleSrcV)
    (c : ColIdx singleArrowQuiver (rectDim R C) singleSrcV) :
    phi singleArrowQuiver (rectDim R C) singleSrcV (r, c) =
      ⟨⟨0, by decide⟩, (singleSrcRowIso R C).symm r, c⟩ := by
  have h1 : singleArrowQuiver.isSink singleSrcV = false := rfl
  refine LatticePoint.ext_val (Fin.ext ?_) ?_ ?_
  · have hlt : (phi singleArrowQuiver (rectDim R C) singleSrcV (r, c)).page.val < 1 :=
      (phi singleArrowQuiver (rectDim R C) singleSrcV (r, c)).page.isLt
    dsimp; omega
  · exact row_val_phiSource h1 r c
  · exact col_val_phiSource h1 r c

private theorem mapDomain_apply_of_injective {α β : Type*}
    {f : α → β} (hf : Function.Injective f) (a : α →₀ ℕ) (x : α) :
    Finsupp.mapDomain f a (f x) = a x := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hx : x ∈ a.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hne; exact Finsupp.single_eq_of_ne (hf.ne hne.symm)
    · intro h; exact (h hx).elim
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hx]
    intro y hy
    exact Finsupp.single_eq_of_ne (hf.ne fun h : x = y ↦ hx (h ▸ hy))

private theorem mapDomain_apply_of_notMem_range {α β : Type*}
    {f : α → β} (a : α →₀ ℕ) {z : β} (hz : z ∉ Set.range f) :
    Finsupp.mapDomain f a z = 0 := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun y _ ↦ Finsupp.single_eq_of_ne fun h ↦ hz ⟨y, h.symm⟩

private theorem mapDomain_sup {α β : Type*}
    {f : α → β} (hf : Function.Injective f) (a b : α →₀ ℕ) :
    Finsupp.mapDomain f (a ⊔ b) = Finsupp.mapDomain f a ⊔ Finsupp.mapDomain f b := by
  classical
  ext z
  rw [Finsupp.sup_apply]
  by_cases hz : z ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hz
    rw [mapDomain_apply_of_injective hf, mapDomain_apply_of_injective hf,
      mapDomain_apply_of_injective hf, Finsupp.sup_apply]
  · rw [mapDomain_apply_of_notMem_range _ hz, mapDomain_apply_of_notMem_range _ hz,
      mapDomain_apply_of_notMem_range _ hz, max_self]

private theorem mapDomain_tsub {α β : Type*}
    {f : α → β} (hf : Function.Injective f) (a b : α →₀ ℕ) :
    Finsupp.mapDomain f (a - b) = Finsupp.mapDomain f a - Finsupp.mapDomain f b := by
  classical
  ext z
  rw [Finsupp.tsub_apply]
  by_cases hz : z ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hz
    rw [mapDomain_apply_of_injective hf, mapDomain_apply_of_injective hf,
      mapDomain_apply_of_injective hf, Finsupp.tsub_apply]
  · rw [mapDomain_apply_of_notMem_range _ hz, mapDomain_apply_of_notMem_range _ hz,
      mapDomain_apply_of_notMem_range _ hz, Nat.sub_self]

private theorem mapDomain_lexOrder_lt_iff
    {Q₀ Q : BipartiteQuiver} {m₀ : Fin Q₀.numVertices → ℕ} {m : Fin Q.numVertices → ℕ}
    {ord : LinearOrder (LatticePoint Q m)} {emb : LatticePoint Q₀ m₀ → LatticePoint Q m}
    (hemb : Function.Injective emb) {a b : LatticePoint Q₀ m₀ →₀ ℕ} :
    let _ := ord
    let ord₀ : LinearOrder (LatticePoint Q₀ m₀) := LinearOrder.lift' emb hemb
    a ≺[lexOrder ord₀] b ↔
      Finsupp.mapDomain emb a ≺[lexOrder ord] Finsupp.mapDomain emb b := by
  let _ := ord
  let ord₀ : LinearOrder (LatticePoint Q₀ m₀) := LinearOrder.lift' emb hemb
  change a ≺[lexOrder ord₀] b ↔ _
  rw [lexOrder_lt_iff, lexOrder_lt_iff]
  constructor
  · rintro ⟨x, hlt, hx⟩
    refine ⟨emb x, fun w hw ↦ ?_, ?_⟩
    · by_cases hwr : w ∈ Set.range emb
      · obtain ⟨y, rfl⟩ := hwr
        rw [mapDomain_apply_of_injective hemb, mapDomain_apply_of_injective hemb]
        exact hlt y hw
      · rw [mapDomain_apply_of_notMem_range _ hwr, mapDomain_apply_of_notMem_range _ hwr]
    · rw [mapDomain_apply_of_injective hemb, mapDomain_apply_of_injective hemb]
      exact hx
  · rintro ⟨z, hlt, hz⟩
    have hzr : z ∈ Set.range emb := by
      by_contra hnot
      rw [mapDomain_apply_of_notMem_range _ hnot, mapDomain_apply_of_notMem_range _ hnot] at hz
      exact lt_irrefl _ hz
    obtain ⟨x, rfl⟩ := hzr
    refine ⟨x, fun y hy ↦ ?_, ?_⟩
    · have := hlt (emb y) hy
      rwa [mapDomain_apply_of_injective hemb, mapDomain_apply_of_injective hemb] at this
    · rwa [mapDomain_apply_of_injective hemb, mapDomain_apply_of_injective hemb] at hz

private theorem coeff_rename_mapDomain {σ₀ σ K : Type*}
    [CommRing K] {f : σ₀ → σ} (hf : Function.Injective f) (p : MvPolynomial σ₀ K)
    (a : σ₀ →₀ ℕ) :
    (MvPolynomial.rename f p).coeff (Finsupp.mapDomain f a) = p.coeff a := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
  by_cases ha : a ∈ p.support
  · rw [Finset.sum_eq_single a]
    · rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro d _ hne
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right ((Finsupp.mapDomain_injective hf).ne hne)]
    · intro h; exact (h ha).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp ha]
    intro d hd
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial,
      ite_eq_right ((Finsupp.mapDomain_injective hf).ne fun h : d = a ↦ ha (h ▸ hd))]

private theorem support_rename_subset_image {σ₀ σ K : Type*}
    [CommRing K] {f : σ₀ → σ} (p : MvPolynomial σ₀ K)
    {e : σ →₀ ℕ} (he : e ∈ (MvPolynomial.rename f p).support) :
    ∃ a ∈ p.support, Finsupp.mapDomain f a = e := by
  classical
  rw [MvPolynomial.mem_support_iff, p.as_sum, map_sum, MvPolynomial.coeff_sum] at he
  obtain ⟨a, ha, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial] at ha_ne
  refine ⟨a, ha, ?_⟩
  by_contra hne
  exact ha_ne (ite_eq_right hne)

private theorem degree_rename_eq_mapDomain
    {Q₀ Q : BipartiteQuiver} {m₀ : Fin Q₀.numVertices → ℕ} {m : Fin Q.numVertices → ℕ}
    {K : Type*} [CommRing K] {ord : LinearOrder (LatticePoint Q m)}
    {emb : LatticePoint Q₀ m₀ → LatticePoint Q m} (hemb : Function.Injective emb)
    (p : MvPolynomial (LatticePoint Q₀ m₀) K) :
    let _ := ord
    let ord₀ : LinearOrder (LatticePoint Q₀ m₀) := LinearOrder.lift' emb hemb
    (lexOrder ord).degree (MvPolynomial.rename emb p) =
      Finsupp.mapDomain emb ((lexOrder ord₀).degree p) := by
  let _ := ord
  let ord₀ : LinearOrder (LatticePoint Q₀ m₀) := LinearOrder.lift' emb hemb
  change (lexOrder ord).degree (MvPolynomial.rename emb p) =
    Finsupp.mapDomain emb ((lexOrder ord₀).degree p)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · apply (lexOrder ord).toSyn.injective
    apply le_antisymm
    · refine (lexOrder ord).degree_le_iff.mpr fun e he ↦ ?_
      obtain ⟨a, ha, rfl⟩ := support_rename_subset_image p he
      have hle : a ≼[lexOrder ord₀] (lexOrder ord₀).degree p := (lexOrder ord₀).le_degree ha
      rcases eq_or_lt_of_le hle with hEq | hLt
      · rw [(lexOrder ord₀).toSyn.injective hEq]
      · exact le_of_lt ((mapDomain_lexOrder_lt_iff hemb).mp hLt)
    · refine (lexOrder ord).le_degree ?_
      rw [MvPolynomial.mem_support_iff, coeff_rename_mapDomain hemb]
      exact (lexOrder ord₀).coeff_degree_ne_zero_iff.mpr hp0

private theorem leadingCoeff_rename_eq
    {Q₀ Q : BipartiteQuiver} {m₀ : Fin Q₀.numVertices → ℕ} {m : Fin Q.numVertices → ℕ}
    {K : Type*} [CommRing K] {ord : LinearOrder (LatticePoint Q m)}
    {emb : LatticePoint Q₀ m₀ → LatticePoint Q m} (hemb : Function.Injective emb)
    (p : MvPolynomial (LatticePoint Q₀ m₀) K) :
    let _ := ord
    let ord₀ : LinearOrder (LatticePoint Q₀ m₀) := LinearOrder.lift' emb hemb
    (lexOrder ord).leadingCoeff (MvPolynomial.rename emb p) =
      (lexOrder ord₀).leadingCoeff p := by
  let _ := ord
  let ord₀ : LinearOrder (LatticePoint Q₀ m₀) := LinearOrder.lift' emb hemb
  change (lexOrder ord).leadingCoeff (MvPolynomial.rename emb p) =
    (lexOrder ord₀).leadingCoeff p
  rw [MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff,
    degree_rename_eq_mapDomain hemb p, coeff_rename_mapDomain hemb]

private theorem sPolynomial_rename_eq
    {Q₀ Q : BipartiteQuiver} {m₀ : Fin Q₀.numVertices → ℕ} {m : Fin Q.numVertices → ℕ}
    {K : Type*} [CommRing K] {ord : LinearOrder (LatticePoint Q m)}
    {emb : LatticePoint Q₀ m₀ → LatticePoint Q m} (hemb : Function.Injective emb)
    (f g : MvPolynomial (LatticePoint Q₀ m₀) K) :
    let _ := ord
    let ord₀ : LinearOrder (LatticePoint Q₀ m₀) := LinearOrder.lift' emb hemb
    MvPolynomial.rename emb ((lexOrder ord₀).sPolynomial f g) =
      (lexOrder ord).sPolynomial (MvPolynomial.rename emb f) (MvPolynomial.rename emb g) := by
  let _ := ord
  let ord₀ : LinearOrder (LatticePoint Q₀ m₀) := LinearOrder.lift' emb hemb
  change MvPolynomial.rename emb ((lexOrder ord₀).sPolynomial f g) = _
  rw [MonomialOrder.sPolynomial_def, MonomialOrder.sPolynomial_def,
    map_sub, map_mul, map_mul, MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
    mapDomain_tsub hemb, mapDomain_tsub hemb, mapDomain_sup hemb,
    degree_rename_eq_mapDomain hemb f, degree_rename_eq_mapDomain hemb g,
    leadingCoeff_rename_eq hemb f, leadingCoeff_rename_eq hemb g]

private theorem exists_sPolynomial_eq_sum_of_hasSufficientlySmallLeadingTerms
    (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K]
    (hsmall : mp.HasSufficientlySmallLeadingTerms K) :
    ∃ (n : ℕ) (c : Fin n → K) (α : Fin n → LatticePoint mp.Q mp.m →₀ ℕ)
      (P : Fin n → MvPolynomial (LatticePoint mp.Q mp.m) K),
      (lexOrder mp.ord).sPolynomial (mp.minorM K) (mp.minorN K) =
        ∑ j, MvPolynomial.monomial (α j) (c j) * P j ∧
      ∀ j, P j ∈ minorSet mp.Q mp.m K mp.γ₁ mp.u ∪ minorSet mp.Q mp.m K mp.γ₂ mp.v ∧
        MvPolynomial.monomial (α j) (c j) * P j ≠ 0 ∧
        (lexOrder mp.ord).degree (MvPolynomial.monomial (α j) (c j) * P j) ≺[lexOrder mp.ord]
          (lexOrder mp.ord).degree (mp.minorM K) ⊔ (lexOrder mp.ord).degree (mp.minorN K) := by
  classical
  let G := minorSet mp.Q mp.m K mp.γ₁ mp.u ∪ minorSet mp.Q mp.m K mp.γ₂ mp.v
  let ι := (mp.symM ⧸ mp.incidSubgroupM) ⊕ (mp.symN ⧸ mp.incidSubgroupN)
  let f : ι → MvPolynomial (LatticePoint mp.Q mp.m) K := Sum.elim
    (fun c ↦ if c = QuotientGroup.mk 1 then 0 else mp.P_rowQuot K c)
    (fun c ↦ -(if c = QuotientGroup.mk 1 then 0 else mp.P_colQuot K c))
  have hf_dec : ∀ x : ι, ∃ (α : LatticePoint mp.Q mp.m →₀ ℕ) (c : K)
      (P : MvPolynomial (LatticePoint mp.Q mp.m) K), P ∈ G ∧ f x = monomial α c * P := by
    rintro (x | x)
    · by_cases hx : x = QuotientGroup.mk 1
      · exact ⟨0, 0, mp.minorN K, Or.inr (mp.minorN_mem_minorSet K), by simp [f, hx]⟩
      · rcases mp.P_rowQuot_eq_zero_or_monomial_mul_minor K x with h0 | ⟨α, ε, P, hP, hEq⟩
        · exact ⟨0, 0, mp.minorN K, Or.inr (mp.minorN_mem_minorSet K), by simp [f, hx, h0]⟩
        · exact ⟨α, (ε : K), P, Or.inr hP, by simp [f, hx, hEq]⟩
    · by_cases hx : x = QuotientGroup.mk 1
      · exact ⟨0, 0, mp.minorM K, Or.inl (mp.minorM_mem_minorSet K), by simp [f, hx]⟩
      · rcases mp.P_colQuot_eq_zero_or_monomial_mul_minor K x with h0 | ⟨α, ε, P, hP, hEq⟩
        · exact ⟨0, 0, mp.minorM K, Or.inl (mp.minorM_mem_minorSet K), by simp [f, hx, h0]⟩
        · refine ⟨α, ((-ε : ℤˣ) : K), P, Or.inl hP, ?_⟩
          simp only [f, Sum.elim_inr, ite_eq_right hx, hEq, ← neg_mul, Units.val_neg]
          simp [map_neg]
  let α₀ : ι → LatticePoint mp.Q mp.m →₀ ℕ := fun x ↦ (hf_dec x).choose
  let c₀ : ι → K := fun x ↦ (hf_dec x).choose_spec.choose
  let P₀ : ι → MvPolynomial (LatticePoint mp.Q mp.m) K :=
    fun x ↦ (hf_dec x).choose_spec.choose_spec.choose
  have hP₀_mem : ∀ x, P₀ x ∈ G := fun x ↦ (hf_dec x).choose_spec.choose_spec.choose_spec.1
  have hP₀_eq : ∀ x, f x = monomial (α₀ x) (c₀ x) * P₀ x :=
    fun x ↦ (hf_dec x).choose_spec.choose_spec.choose_spec.2
  let s : Finset ι := Finset.univ.filter fun x ↦ monomial (α₀ x) (c₀ x) * P₀ x ≠ 0
  let e : s ≃ Fin s.card := s.equivFin
  refine ⟨s.card, fun j ↦ c₀ (e.symm j).1, fun j ↦ α₀ (e.symm j).1, fun j ↦ P₀ (e.symm j).1,
    ?_, fun j ↦ ?_⟩
  · have hSsum : (lexOrder mp.ord).sPolynomial (mp.minorM K) (mp.minorN K) =
        ∑ x : ι, monomial (α₀ x) (c₀ x) * P₀ x := by
      rw [mp.sPolynomial_minorM_minorN_eq_P_MN K]
      change (∑ c : mp.symM ⧸ mp.incidSubgroupM,
          if c = QuotientGroup.mk 1 then 0 else mp.P_rowQuot K c) -
        (∑ c : mp.symN ⧸ mp.incidSubgroupN,
          if c = QuotientGroup.mk 1 then 0 else mp.P_colQuot K c) = _
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun x _ ↦ hP₀_eq (Sum.inl x)
      · exact Finset.sum_congr rfl fun x _ ↦ hP₀_eq (Sum.inr x)
    rw [hSsum, ← Finset.sum_filter_ne_zero (s := Finset.univ)
      (f := fun x ↦ monomial (α₀ x) (c₀ x) * P₀ x), ← Finset.sum_attach s]
    exact Fintype.sum_equiv e _ _ fun _ ↦ by simp
  · obtain ⟨_, hne⟩ := Finset.mem_filter.mp (e.symm j).2
    refine ⟨hP₀_mem _, hne, ?_⟩
    set x := (e.symm j).1
    have hfx_ne : f x ≠ 0 := by rwa [hP₀_eq x]
    rw [← hP₀_eq x, mp.degree_minorM_sup_degree_minorN K]
    rcases x with c | c
    · by_cases hc : c = QuotientGroup.mk 1
      · simp [f, hc] at hfx_ne
      · simp only [f, Sum.elim_inl, ite_eq_right hc] at hfx_ne ⊢
        exact hsmall.1 c hc hfx_ne
    · by_cases hc : c = QuotientGroup.mk 1
      · simp [f, hc] at hfx_ne
      · simp only [f, Sum.elim_inr, ite_eq_right hc] at hfx_ne ⊢
        rw [MonomialOrder.degree_neg]
        exact hsmall.2 c hc (neg_ne_zero.mp hfx_ne)

private theorem hasSingleViolation_of_hasSingleStrictViolation
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommSemiring K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (h : HasSingleStrictViolation Q m K ord γ M N) :
    HasSingleViolation Q m K ord γ M N := by
  rcases h with ⟨p, hp, q, hq, t, ht, htri⟩
  exact ⟨p, hp, q, hq, t, ht, htri.toViolation⟩

/-- Single-matrix S-polynomial expansion when `(M, N)` has no strict single-matrix violation:
embedding `A_γ` into the single-arrow quiver yields a finite sum expansion of `S(M, N)` over
`D_u(A_γ)` with all summands strictly below `lcm(LM(M), LM(N))`. -/
theorem exists_sPolynomial_eq_sum_single_of_not_hasSingleStrictViolation
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u) (hN : N ∈ minorSet Q m K γ u)
    (hno : ¬ HasSingleStrictViolation Q m K ord γ M N) :
    ∃ (n : ℕ) (c : Fin n → K) (α : Fin n → LatticePoint Q m →₀ ℕ)
      (P : Fin n → MvPolynomial (LatticePoint Q m) K),
      (lexOrder ord).sPolynomial M N = ∑ j, MvPolynomial.monomial (α j) (c j) * P j ∧
      ∀ j, P j ∈ minorSet Q m K γ u ∧
        MvPolynomial.monomial (α j) (c j) * P j ≠ 0 ∧
        (lexOrder ord).degree (MvPolynomial.monomial (α j) (c j) * P j) ≺[lexOrder ord]
          (lexOrder ord).degree M ⊔ (lexOrder ord).degree N := by
  rcases hM with ⟨rM, cM, hrM, hcM, rfl⟩
  rcases hN with ⟨rN, cN, hrN, hcN, rfl⟩
  let R := Fintype.card (RowIdx Q m γ)
  let C := Fintype.card (ColIdx Q m γ)
  let eRow : Fin R ≃o RowIdx Q m γ := Fintype.orderIsoFinOfCardEq (RowIdx Q m γ) rfl
  let eCol : Fin C ≃o ColIdx Q m γ := Fintype.orderIsoFinOfCardEq (ColIdx Q m γ) rfl
  let m₀ := rectDim R C
  let emb : LatticePoint singleArrowQuiver m₀ → LatticePoint Q m :=
    fun p ↦ phi Q m γ (eRow p.row, eCol p.col)
  have hemb : Function.Injective emb := by
    intro p q hpq
    have hpair := phi_injective Q m γ hpq
    have hr := eRow.injective (Prod.ext_iff.mp hpair).1
    have hc := eCol.injective (Prod.ext_iff.mp hpair).2
    have hpg : p.page = q.page := by
      have hp : p.page.val < 1 := p.page.isLt
      have hq : q.page.val < 1 := q.page.isLt
      exact Fin.ext (by omega)
    exact LatticePoint.ext_val hpg (congrArg Fin.val hr) (congrArg Fin.val hc)
  let _ := ord
  let ord₀ : LinearOrder (LatticePoint singleArrowQuiver m₀) := LinearOrder.lift' emb hemb
  have hord₀ : IsConsistentOrder singleArrowQuiver m₀ ord₀ := by
    intro v
    match v with
    | ⟨0, _⟩ =>
      constructor
      · intro p q q' hq
        change ord.lt (emb (phi singleArrowQuiver (rectDim R C) singleSinkV (p, q)))
          (emb (phi singleArrowQuiver (rectDim R C) singleSinkV (p, q')))
        rw [phi_singleSink, phi_singleSink]
        exact hord.1 (eRow p) (eCol ((singleSinkColIso R C).symm q))
          (eCol ((singleSinkColIso R C).symm q'))
          (eCol.strictMono ((singleSinkColIso R C).symm.strictMono hq))
      · intro p p' q hp
        change ord.lt (emb (phi singleArrowQuiver (rectDim R C) singleSinkV (p, q)))
          (emb (phi singleArrowQuiver (rectDim R C) singleSinkV (p', q)))
        rw [phi_singleSink, phi_singleSink]
        exact hord.2 (eRow p) (eRow p') (eCol ((singleSinkColIso R C).symm q)) (eRow.strictMono hp)
    | ⟨1, _⟩ =>
      constructor
      · intro p q q' hq
        change ord.lt (emb (phi singleArrowQuiver (rectDim R C) singleSrcV (p, q)))
          (emb (phi singleArrowQuiver (rectDim R C) singleSrcV (p, q')))
        rw [phi_singleSrc, phi_singleSrc]
        exact hord.1 (eRow ((singleSrcRowIso R C).symm p)) (eCol q) (eCol q') (eCol.strictMono hq)
      · intro p p' q hp
        change ord.lt (emb (phi singleArrowQuiver (rectDim R C) singleSrcV (p, q)))
          (emb (phi singleArrowQuiver (rectDim R C) singleSrcV (p', q)))
        rw [phi_singleSrc, phi_singleSrc]
        exact hord.2 (eRow ((singleSrcRowIso R C).symm p)) (eRow ((singleSrcRowIso R C).symm p'))
          (eCol q) (eRow.strictMono ((singleSrcRowIso R C).symm.strictMono hp))
  let mp : MinorPair :=
    { Q := singleArrowQuiver, m := m₀, ord := ord₀, hord := hord₀,
      γ₁ := singleSinkV, hγ₁ := rfl, γ₂ := singleSrcV, hγ₂ := rfl,
      u := u, rowsM := eRow.symm ∘ rM, hrowsM := eRow.symm.strictMono.comp hrM,
      colsM := singleSinkColIso R C ∘ eCol.symm ∘ cM,
      hcolsM := (singleSinkColIso R C).strictMono.comp (eCol.symm.strictMono.comp hcM),
      v := u, rowsN := singleSrcRowIso R C ∘ eRow.symm ∘ rN,
      hrowsN := (singleSrcRowIso R C).strictMono.comp (eRow.symm.strictMono.comp hrN),
      colsN := eCol.symm ∘ cN, hcolsN := eCol.symm.strictMono.comp hcN }
  have hren_sink : ∀ (r₀ : Fin u → RowIdx singleArrowQuiver m₀ singleSinkV)
      (c₀ : Fin u → ColIdx singleArrowQuiver m₀ singleSinkV),
      MvPolynomial.rename emb (pseudoMinor singleArrowQuiver m₀ K singleSinkV r₀ c₀) =
        pseudoMinor Q m K γ (eRow ∘ r₀) (eCol ∘ (singleSinkColIso R C).symm ∘ c₀) := by
    intro r₀ c₀
    change MvPolynomial.rename emb (pseudoSubmatrix singleArrowQuiver m₀ K singleSinkV r₀ c₀).det =
      (pseudoSubmatrix Q m K γ (eRow ∘ r₀) (eCol ∘ (singleSinkColIso R C).symm ∘ c₀)).det
    rw [AlgHom.map_det]
    congr 1
    apply Matrix.ext; intro i j
    change MvPolynomial.rename emb (MvPolynomial.X
      (phi singleArrowQuiver (rectDim R C) singleSinkV (r₀ i, c₀ j))) =
      MvPolynomial.X (phi Q m γ (eRow (r₀ i), eCol ((singleSinkColIso R C).symm (c₀ j))))
    rw [MvPolynomial.rename_X, phi_singleSink]
  have hren_src : ∀ (r₀ : Fin u → RowIdx singleArrowQuiver m₀ singleSrcV)
      (c₀ : Fin u → ColIdx singleArrowQuiver m₀ singleSrcV),
      MvPolynomial.rename emb (pseudoMinor singleArrowQuiver m₀ K singleSrcV r₀ c₀) =
        pseudoMinor Q m K γ (eRow ∘ (singleSrcRowIso R C).symm ∘ r₀) (eCol ∘ c₀) := by
    intro r₀ c₀
    change MvPolynomial.rename emb (pseudoSubmatrix singleArrowQuiver m₀ K singleSrcV r₀ c₀).det =
      (pseudoSubmatrix Q m K γ (eRow ∘ (singleSrcRowIso R C).symm ∘ r₀) (eCol ∘ c₀)).det
    rw [AlgHom.map_det]
    congr 1
    apply Matrix.ext; intro i j
    change MvPolynomial.rename emb (MvPolynomial.X
      (phi singleArrowQuiver (rectDim R C) singleSrcV (r₀ i, c₀ j))) =
      MvPolynomial.X (phi Q m γ (eRow ((singleSrcRowIso R C).symm (r₀ i)), eCol (c₀ j)))
    rw [MvPolynomial.rename_X, phi_singleSrc]
  have hren_M : MvPolynomial.rename emb (mp.minorM K) = pseudoMinor Q m K γ rM cM := by
    change MvPolynomial.rename emb (pseudoMinor singleArrowQuiver m₀ K singleSinkV
      (eRow.symm ∘ rM) (singleSinkColIso R C ∘ eCol.symm ∘ cM)) = _
    rw [hren_sink]
    congr 1
    · ext i; exact eRow.apply_symm_apply (rM i)
    · ext i
      change eCol ((singleSinkColIso R C).symm (singleSinkColIso R C (eCol.symm (cM i)))) = cM i
      rw [(singleSinkColIso R C).symm_apply_apply, eCol.apply_symm_apply]
  have hren_N : MvPolynomial.rename emb (mp.minorN K) = pseudoMinor Q m K γ rN cN := by
    change MvPolynomial.rename emb (pseudoMinor singleArrowQuiver m₀ K singleSrcV
      (singleSrcRowIso R C ∘ eRow.symm ∘ rN) (eCol.symm ∘ cN)) = _
    rw [hren_src]
    congr 1
    · ext i
      change eRow ((singleSrcRowIso R C).symm (singleSrcRowIso R C (eRow.symm (rN i)))) = rN i
      rw [(singleSrcRowIso R C).symm_apply_apply, eRow.apply_symm_apply]
    · ext i; exact eCol.apply_symm_apply (cN i)
  have hren_G : ∀ P₀ ∈ minorSet singleArrowQuiver m₀ K singleSinkV u ∪
      minorSet singleArrowQuiver m₀ K singleSrcV u,
      MvPolynomial.rename emb P₀ ∈ minorSet Q m K γ u := by
    rintro P₀ (⟨r₀, c₀, hr₀, hc₀, rfl⟩ | ⟨r₀, c₀, hr₀, hc₀, rfl⟩)
    · rw [hren_sink]
      exact ⟨_, _, eRow.strictMono.comp hr₀,
        eCol.strictMono.comp ((singleSinkColIso R C).symm.strictMono.comp hc₀), rfl⟩
    · rw [hren_src]
      exact ⟨_, _, eRow.strictMono.comp ((singleSrcRowIso R C).symm.strictMono.comp hr₀),
        eCol.strictMono.comp hc₀, rfl⟩
  have hno_mp : ¬ HasStrictPointViolation mp.ptsM mp.ptsN := by
    rintro ⟨p_i, hiM, p_j, hjN, p_k, hkMN, -, -, hr_ij, hr_jk, hc_ji, hc_ik⟩
    have hmemM : ∀ p ∈ mp.ptsM, (eRow p.row, eCol p.col) ∈
        minorCoords Q m K ord γ (pseudoMinor Q m K γ rM cM) := by
      intro p hp
      rw [MinorPair.ptsM_def] at hp
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
      rw [minorCoords_pseudoMinor hord hrM hcM]
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
      have hpt := phi_singleSink R C (mp.rowsM t) (mp.colsM t)
      change (rM t, cM t) = (eRow (phi singleArrowQuiver (rectDim R C) singleSinkV
          (mp.rowsM t, mp.colsM t)).row,
        eCol (phi singleArrowQuiver (rectDim R C) singleSinkV (mp.rowsM t, mp.colsM t)).col)
      rw [hpt]; dsimp only
      change (rM t, cM t) = (eRow (eRow.symm (rM t)),
        eCol ((singleSinkColIso R C).symm (singleSinkColIso R C (eCol.symm (cM t)))))
      rw [(singleSinkColIso R C).symm_apply_apply, eRow.apply_symm_apply, eCol.apply_symm_apply]
    have hmemN : ∀ p ∈ mp.ptsN, (eRow p.row, eCol p.col) ∈
        minorCoords Q m K ord γ (pseudoMinor Q m K γ rN cN) := by
      intro p hp
      rw [MinorPair.ptsN_def] at hp
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
      rw [minorCoords_pseudoMinor hord hrN hcN]
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
      have hpt := phi_singleSrc R C (mp.rowsN t) (mp.colsN t)
      change (rN t, cN t) = (eRow (phi singleArrowQuiver (rectDim R C) singleSrcV
          (mp.rowsN t, mp.colsN t)).row,
        eCol (phi singleArrowQuiver (rectDim R C) singleSrcV (mp.rowsN t, mp.colsN t)).col)
      rw [hpt]; dsimp only
      change (rN t, cN t) = (eRow ((singleSrcRowIso R C).symm
          (singleSrcRowIso R C (eRow.symm (rN t)))),
        eCol (eCol.symm (cN t)))
      rw [(singleSrcRowIso R C).symm_apply_apply, eRow.apply_symm_apply, eCol.apply_symm_apply]
    exact hno ⟨(eRow p_i.row, eCol p_i.col), hmemM p_i hiM,
      (eRow p_j.row, eCol p_j.col), hmemN p_j hjN,
      (eRow p_k.row, eCol p_k.col), Finset.mem_inter.mpr
        ⟨hmemM p_k (Finset.mem_inter.mp hkMN).1, hmemN p_k (Finset.mem_inter.mp hkMN).2⟩,
      eRow.strictMono (Fin.lt_def.mpr hr_ij), eRow.strictMono (Fin.lt_def.mpr hr_jk),
      eCol.strictMono (Fin.lt_def.mpr hc_ji), eCol.strictMono (Fin.lt_def.mpr hc_ik)⟩
  obtain ⟨n, c, α, P, hsum, hP⟩ :=
    exists_sPolynomial_eq_sum_of_hasSufficientlySmallLeadingTerms mp K
      (mp.hasSufficientlySmallLeadingTerms_of_not_hasStrictViolation K hno_mp)
  refine ⟨n, c, fun j ↦ Finsupp.mapDomain emb (α j), fun j ↦ MvPolynomial.rename emb (P j),
    ?_, fun j ↦ ?_⟩
  · have hS := congrArg (MvPolynomial.rename emb) hsum
    rw [sPolynomial_rename_eq hemb, hren_M, hren_N, map_sum] at hS
    rw [hS]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, MvPolynomial.rename_monomial]
  · obtain ⟨hPj_G, hPj_ne, hPj_lt⟩ := hP j
    have hprod_eq : MvPolynomial.monomial (Finsupp.mapDomain emb (α j)) (c j) *
        MvPolynomial.rename emb (P j) =
        MvPolynomial.rename emb (MvPolynomial.monomial (α j) (c j) * P j) := by
      rw [map_mul, MvPolynomial.rename_monomial]
    refine ⟨hren_G (P j) hPj_G, ?_, ?_⟩
    · rw [hprod_eq]
      exact fun h0 ↦ hPj_ne (MvPolynomial.rename_injective emb hemb (by simpa using h0))
    · rw [hprod_eq, degree_rename_eq_mapDomain hemb, ← hren_M, ← hren_N,
        degree_rename_eq_mapDomain hemb, degree_rename_eq_mapDomain hemb, ← mapDomain_sup hemb]
      exact (mapDomain_lexOrder_lt_iff hemb).mp hPj_lt

/-- Single-matrix one-step S-polynomial chain whenever `(M, N)` has no strict single-matrix
violation. -/
theorem hasSPolynomialChain_single_of_not_hasSingleStrictViolation
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u) (hN : N ∈ minorSet Q m K γ u)
    (hno : ¬ HasSingleStrictViolation Q m K ord γ M N) :
    (lexOrder ord).HasSPolynomialChain (minorSet Q m K γ u) M N := by
  obtain ⟨rM, cM, hrM, hcM, rfl⟩ := hM
  obtain ⟨rN, cN, hrN, hcN, rfl⟩ := hN
  obtain ⟨n, c, α, P, hsum, hP⟩ :=
    exists_sPolynomial_eq_sum_single_of_not_hasSingleStrictViolation hord
      ⟨rM, cM, hrM, hcM, rfl⟩ ⟨rN, cN, hrN, hcN, rfl⟩ hno
  exact MonomialOrder.HasSPolynomialChain.of_sPolynomial_eq_sum
    ⟨rM, cM, hrM, hcM, rfl⟩ (pseudoMinor_ne_zero K hrM hcM)
    ⟨rN, cN, hrN, hcN, rfl⟩ (pseudoMinor_ne_zero K hrN hcN)
    Finset.univ c α P hsum (fun j _ ↦ (hP j).1) (fun j _ _ ↦ (hP j).2.2)

end SingleMatrixBridge

/-! ### Section 2: Lemma  and Proposition  -/

section SingleMatrixChain

/-- If two strict `u`-minors `M, N ∈ D_u(A_γ)` are not defective, then their S-polynomial
`S(M, N)` expands as a finite sum over `D_u(A_γ)` with all summands strictly below
`lcm(LM(M), LM(N))` (Lemma , part 2). -/
theorem exists_sPolynomial_eq_sum_single_of_not_isDefective
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u) (hN : N ∈ minorSet Q m K γ u)
    (hndef : ¬ IsDefective Q m K ord γ M N) :
    ∃ (n : ℕ) (c : Fin n → K) (α : Fin n → LatticePoint Q m →₀ ℕ)
      (P : Fin n → MvPolynomial (LatticePoint Q m) K),
      (lexOrder ord).sPolynomial M N = ∑ j, MvPolynomial.monomial (α j) (c j) * P j ∧
      ∀ j, P j ∈ minorSet Q m K γ u ∧
        MvPolynomial.monomial (α j) (c j) * P j ≠ 0 ∧
        (lexOrder ord).degree (MvPolynomial.monomial (α j) (c j) * P j) ≺[lexOrder ord]
          (lexOrder ord).degree M ⊔ (lexOrder ord).degree N := by
  rw [isDefective_iff_violations hord hM hN, not_and_or] at hndef
  rcases hndef with hnoMN | hnoNM
  · exact exists_sPolynomial_eq_sum_single_of_not_hasSingleStrictViolation hord hM hN
      (fun hs ↦ hnoMN (hasSingleViolation_of_hasSingleStrictViolation hs))
  · obtain ⟨n, c, α, P, hsum, hP⟩ :=
      exists_sPolynomial_eq_sum_single_of_not_hasSingleStrictViolation hord hN hM
        (fun hs ↦ hnoNM (hasSingleViolation_of_hasSingleStrictViolation hs))
    refine ⟨n, fun j ↦ -c j, α, P, ?_, fun j ↦ ?_⟩
    · rw [(lexOrder ord).sPolynomial_antisymm, hsum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_neg]
    · obtain ⟨hPj, hne, hlt⟩ := hP j
      have hneg : MvPolynomial.monomial (α j) (-c j) * P j =
          -(MvPolynomial.monomial (α j) (c j) * P j) := by simp [map_neg]
      rw [hneg]
      exact ⟨hPj, neg_ne_zero.mpr hne, by simpa [sup_comm] using hlt⟩

/-- If `M, N ∈ D_u(A_γ)` are not defective, then they are connected by a one-step S-polynomial
chain in `D_u(A_γ)`. -/
theorem hasSPolynomialChain_single_of_not_isDefective
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u) (hN : N ∈ minorSet Q m K γ u)
    (hndef : ¬ IsDefective Q m K ord γ M N) :
    (lexOrder ord).HasSPolynomialChain (minorSet Q m K γ u) M N := by
  rw [isDefective_iff_violations hord hM hN, not_and_or] at hndef
  rcases hndef with hnoMN | hnoNM
  · exact hasSPolynomialChain_single_of_not_hasSingleStrictViolation hord hM hN
      (fun hs ↦ hnoMN (hasSingleViolation_of_hasSingleStrictViolation hs))
  · exact (hasSPolynomialChain_single_of_not_hasSingleStrictViolation hord hN hM
      (fun hs ↦ hnoNM (hasSingleViolation_of_hasSingleStrictViolation hs))).symm

/-- **Proposition :** Any two strict `u`-minors `M, N ∈ D_u(A_γ)`
under a variable order consistent with `A_γ` are connected by an S-polynomial chain in `D_u(A_γ)`
(with all intermediate minors in `D_u^L(A_γ)` for `L = lcm(LM(M), LM(N))`). -/
theorem exists_sPolynomialChain_single
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u) (hN : N ∈ minorSet Q m K γ u) :
    (lexOrder ord).HasSPolynomialChain (minorSet Q m K γ u) M N := by
  suffices h : ∀ d : ℕ, ∀ M N, M ∈ minorSet Q m K γ u → N ∈ minorSet Q m K γ u →
      minorDistance ord M N = d →
      (lexOrder ord).HasSPolynomialChain (minorSet Q m K γ u) M N from
    h _ M N hM hN rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M N hM hN hd
    by_cases heq : M = N
    · subst heq
      obtain ⟨r, c, hr, hc, rfl⟩ := hM
      exact MonomialOrder.HasSPolynomialChain.refl ⟨r, c, hr, hc, rfl⟩
        (pseudoMinor_ne_zero K hr hc)
    · by_cases hadj : IsAAdjacentInL Q m K ord γ u M N
      · exact hasSPolynomialChain_single_of_not_isDefective hord hM hN
          (not_isDefective_of_isAAdjacentInL hord hM hN hadj)
      · change ¬ (M ≠ N ∧ ∀ P ∈ divMinorSet Q m K ord γ u
          ((lexOrder ord).degree M ⊔ (lexOrder ord).degree N),
            ¬ (minorDistance ord M P < minorDistance ord M N ∧
                minorDistance ord P N < minorDistance ord M N)) at hadj
        push Not at hadj
        obtain ⟨P, hPdiv, hMP, hPN⟩ := hadj heq
        have h1 := ih (minorDistance ord M P) (hd ▸ hMP) M P hM hPdiv.1 rfl
        have h2 := ih (minorDistance ord P N) (hd ▸ hPN) P N hPdiv.1 hN rfl
        exact h1.trans_of_degree_le h2 hPdiv.2

end SingleMatrixChain

/-! ### Section 3: Proposition  (a) and (b) -/

section BipartiteChain

private theorem hasSPolynomialChain_splice_step
    {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {G : Set (MvPolynomial σ R)}
    {f M' N' g : MvPolynomial σ R}
    (h1 : m.HasSPolynomialChain G f M') (h2 : m.HasSPolynomialChain G N' g)
    (hdM' : m.degree M' ≤ m.degree f ⊔ m.degree g)
    (hdN' : m.degree N' ≤ m.degree f ⊔ m.degree g)
    (hstep_mid : ∃ (n : ℕ) (c : Fin n → R) (α : Fin n → σ →₀ ℕ) (P : Fin n → MvPolynomial σ R),
      m.sPolynomial M' N' = ∑ j, MvPolynomial.monomial (α j) (c j) * P j ∧
      ∀ j, P j ∈ G ∧ MvPolynomial.monomial (α j) (c j) * P j ≠ 0 ∧
        m.degree (MvPolynomial.monomial (α j) (c j) * P j) ≺[m] m.degree M' ⊔ m.degree N') :
    m.HasSPolynomialChain G f g := by
  obtain ⟨k₁, M₁, hM₁0, hM₁k, hM₁, hstep₁⟩ := h1
  obtain ⟨k₂, M₂, hM₂0, hM₂k, hM₂, hstep₂⟩ := h2
  let M : Fin (k₁ + 1 + k₂ + 1) → MvPolynomial σ R := fun i ↦
    if hi : (i : ℕ) ≤ k₁ then M₁ ⟨i, Nat.lt_succ_of_le hi⟩
    else M₂ ⟨(i : ℕ) - (k₁ + 1), by omega⟩
  have hM_left (i : Fin (k₁ + 1 + k₂ + 1)) (hi : (i : ℕ) ≤ k₁) :
      M i = M₁ ⟨i, Nat.lt_succ_of_le hi⟩ := dite_eq_left hi
  have hM_right (i : Fin (k₁ + 1 + k₂ + 1)) (hi : k₁ + 1 ≤ (i : ℕ)) :
      M i = M₂ ⟨(i : ℕ) - (k₁ + 1), by omega⟩ := dite_eq_right (by omega)
  refine ⟨k₁ + 1 + k₂, M, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [M] using hM₁0
  · rw [hM_right (Fin.last (k₁ + 1 + k₂)) (by simp)]
    have heq : (⟨(Fin.last (k₁ + 1 + k₂) : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) =
        Fin.last k₂ := Fin.ext (by simp)
    rw [heq]; exact hM₂k
  · by_cases hi : (i : ℕ) ≤ k₁
    · rw [hM_left i hi]
      obtain ⟨hGi, h0i, hdi⟩ := hM₁ ⟨i, Nat.lt_succ_of_le hi⟩
      exact ⟨hGi, h0i, hdi.trans (sup_le le_sup_left hdM')⟩
    · rw [hM_right i (by omega)]
      obtain ⟨hGi, h0i, hdi⟩ := hM₂ ⟨(i : ℕ) - (k₁ + 1), by omega⟩
      exact ⟨hGi, h0i, hdi.trans (sup_le hdN' le_sup_right)⟩
  · by_cases hi : (i : ℕ) < k₁
    · let i₁ : Fin k₁ := ⟨i, hi⟩
      rw [hM_left i.castSucc (le_of_lt hi), hM_left i.succ hi]
      exact hstep₁ i₁
    · by_cases hieq : (i : ℕ) = k₁
      · rw [hM_left i.castSucc (by simp [hieq]), hM_right i.succ (by simp [hieq])]
        have hc : (⟨(i.castSucc : ℕ), by simp [hieq]⟩ : Fin (k₁ + 1)) = Fin.last k₁ :=
          Fin.ext (by simp [hieq])
        have hs : (⟨(i.succ : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 :=
          Fin.ext (by simp [hieq])
        rw [hc, hM₁k, hs, hM₂0]
        exact hstep_mid
      · have hge : k₁ + 1 ≤ (i : ℕ) := by omega
        let i₂ : Fin k₂ := ⟨(i : ℕ) - (k₁ + 1), by omega⟩
        rw [hM_right i.castSucc hge, hM_right i.succ (Nat.le_succ_of_le hge)]
        have hs : (⟨(i.succ : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = i₂.succ :=
          Fin.ext (by dsimp [i₂]; omega)
        rw [hs]
        exact hstep₂ i₂

/-- **Proposition  (a):** For a sink minor `M ∈ D_u(A_{γ₁})` and a source minor
`N ∈ D_v(A_{γ₂})`, there exist `M' ∈ D_u^L(A_{γ₁})` and `N' ∈ D_v^L(A_{γ₂})`
(`L = lcm(LM(M), LM(N))`) whose S-polynomial `S(M', N')` expands as a finite sum over
`D_u(A_{γ₁}) ∪ D_v(A_{γ₂})` with every summand strictly below `lcm(LM(M'), LM(N'))`. -/
theorem exists_min_distance_pair_sPolynomial_eq_sum
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentOrder Q m ord)
    {γ₁ γ₂ : Fin Q.numVertices} (hγ₁ : Q.isSink γ₁ = true) (hγ₂ : Q.isSink γ₂ = false)
    {u v : ℕ} {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ₁ u) (hN : N ∈ minorSet Q m K γ₂ v) :
    let L := (lexOrder ord).degree M ⊔ (lexOrder ord).degree N
    ∃ M' ∈ divMinorSet Q m K ord γ₁ u L, ∃ N' ∈ divMinorSet Q m K ord γ₂ v L,
      ∃ (n : ℕ) (c : Fin n → K) (α : Fin n → LatticePoint Q m →₀ ℕ)
        (P : Fin n → MvPolynomial (LatticePoint Q m) K),
        (lexOrder ord).sPolynomial M' N' = ∑ j, MvPolynomial.monomial (α j) (c j) * P j ∧
        ∀ j, P j ∈ minorSet Q m K γ₁ u ∪ minorSet Q m K γ₂ v ∧
          MvPolynomial.monomial (α j) (c j) * P j ≠ 0 ∧
          (lexOrder ord).degree (MvPolynomial.monomial (α j) (c j) * P j) ≺[lexOrder ord]
            (lexOrder ord).degree M' ⊔ (lexOrder ord).degree N' := by
  classical
  let L := (lexOrder ord).degree M ⊔ (lexOrder ord).degree N
  let F₁ : Finset (MvPolynomial (LatticePoint Q m) K) :=
    (minorSet_div_finite ord γ₁ u L).toFinset
  let F₂ : Finset (MvPolynomial (LatticePoint Q m) K) :=
    (minorSet_div_finite ord γ₂ v L).toFinset
  have hM_F₁ : M ∈ F₁ := (Set.Finite.mem_toFinset _).mpr ⟨hM, le_sup_left⟩
  have hN_F₂ : N ∈ F₂ := (Set.Finite.mem_toFinset _).mpr ⟨hN, le_sup_right⟩
  obtain ⟨⟨M', N'⟩, hmem, hmin⟩ := Finset.exists_min_image (F₁ ×ˢ F₂)
    (fun p ↦ minorDistance ord p.1 p.2) ⟨(M, N), Finset.mem_product.mpr ⟨hM_F₁, hN_F₂⟩⟩
  rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hmem
  rcases hmem with ⟨hM'_div, hN'_div⟩
  refine ⟨M', hM'_div, N', hN'_div, ?_⟩
  by_cases hEq : M' = N'
  · subst hEq
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp [MonomialOrder.sPolynomial_self],
      fun j ↦ Fin.elim0 j⟩
  · have hadj : IsABAdjacent Q m K ord γ₁ γ₂ u v M' N' := by
      have hL'_le : (lexOrder ord).degree M' ⊔ (lexOrder ord).degree N' ≤ L :=
        sup_le hM'_div.2 hN'_div.2
      refine ⟨hEq, fun P hP hlt ↦ ?_, fun Q' hQ' hlt ↦ ?_⟩
      · have hP_F₁ : P ∈ F₁ :=
          (Set.Finite.mem_toFinset _).mpr ⟨hP.1, hP.2.trans hL'_le⟩
        have hN'_F₂ : N' ∈ F₂ := (Set.Finite.mem_toFinset _).mpr hN'_div
        have hle := hmin (P, N') (Finset.mem_product.mpr ⟨hP_F₁, hN'_F₂⟩)
        exact not_lt_of_ge hle hlt
      · have hM'_F₁ : M' ∈ F₁ := (Set.Finite.mem_toFinset _).mpr hM'_div
        have hQ'_F₂ : Q' ∈ F₂ :=
          (Set.Finite.mem_toFinset _).mpr ⟨hQ'.1, hQ'.2.trans hL'_le⟩
        have hle := hmin (M', Q') (Finset.mem_product.mpr ⟨hM'_F₁, hQ'_F₂⟩)
        exact not_lt_of_ge hle hlt
    have hno_viol : ¬ HasViolation ord M' N' :=
      not_hasViolation_of_isABAdjacent hγ₁ hγ₂ (hord γ₁) (hord γ₂) hM'_div.1 hN'_div.1 hadj
    obtain ⟨rM', cM', hrM', hcM', rfl⟩ := hM'_div.1
    obtain ⟨rN', cN', hrN', hcN', rfl⟩ := hN'_div.1
    let mp : MinorPair :=
      { Q := Q, m := m, ord := ord, hord := hord,
        γ₁ := γ₁, hγ₁ := hγ₁, γ₂ := γ₂, hγ₂ := hγ₂,
        u := u, rowsM := rM', hrowsM := hrM', colsM := cM', hcolsM := hcM',
        v := v, rowsN := rN', hrowsN := hrN', colsN := cN', hcolsN := hcN' }
    have hno_pts : ¬ HasStrictPointViolation mp.ptsM mp.ptsN := by
      intro hs
      refine hno_viol (hasViolation_of_hasStrictViolation ?_)
      change HasStrictPointViolation (minorVars ord (pseudoMinor Q m K γ₁ rM' cM'))
        (minorVars ord (pseudoMinor Q m K γ₂ rN' cN'))
      rw [minorVars_pseudoMinor (hord γ₁) hrM' hcM', minorVars_pseudoMinor (hord γ₂) hrN' hcN']
      exact hs
    exact exists_sPolynomial_eq_sum_of_hasSufficientlySmallLeadingTerms mp K
      (mp.hasSufficientlySmallLeadingTerms_of_not_hasStrictViolation K hno_pts)

/-- **Proposition  (a) (chain form):** There exist `M' ∈ D_u^L(A_{γ₁})` and
`N' ∈ D_v^L(A_{γ₂})` connected by an S-polynomial chain in `D_u(A_{γ₁}) ∪ D_v(A_{γ₂})`. -/
theorem exists_min_distance_pair_sPolynomialChain
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentOrder Q m ord)
    {γ₁ γ₂ : Fin Q.numVertices} (hγ₁ : Q.isSink γ₁ = true) (hγ₂ : Q.isSink γ₂ = false)
    {u v : ℕ} {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ₁ u) (hN : N ∈ minorSet Q m K γ₂ v) :
    let L := (lexOrder ord).degree M ⊔ (lexOrder ord).degree N
    ∃ M' ∈ divMinorSet Q m K ord γ₁ u L, ∃ N' ∈ divMinorSet Q m K ord γ₂ v L,
      (lexOrder ord).HasSPolynomialChain (minorSet Q m K γ₁ u ∪ minorSet Q m K γ₂ v) M' N' := by
  obtain ⟨M', hM', N', hN', n, c, α, P, hsum, hP⟩ :=
    exists_min_distance_pair_sPolynomial_eq_sum hord hγ₁ hγ₂ hM hN
  obtain ⟨rM', cM', hrM', hcM', rfl⟩ := hM'.1
  obtain ⟨rN', cN', hrN', hcN', rfl⟩ := hN'.1
  refine ⟨_, hM', _, hN', MonomialOrder.HasSPolynomialChain.of_sPolynomial_eq_sum
    (Or.inl ⟨rM', cM', hrM', hcM', rfl⟩) (pseudoMinor_ne_zero K hrM' hcM')
    (Or.inr ⟨rN', cN', hrN', hcN', rfl⟩) (pseudoMinor_ne_zero K hrN' hcN')
    Finset.univ c α P hsum (fun j _ ↦ (hP j).1) (fun j _ _ ↦ (hP j).2.2)⟩

/-- **Proposition  (b):** Any sink minor `M ∈ D_u(A_{γ₁})` and source minor
`N ∈ D_v(A_{γ₂})` are connected by an S-polynomial chain in `D_u(A_{γ₁}) ∪ D_v(A_{γ₂})`
(with all intermediate minors dividing `lcm(LM(M), LM(N))`). -/
theorem exists_sPolynomialChain_bipartite
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentOrder Q m ord)
    {γ₁ γ₂ : Fin Q.numVertices} (hγ₁ : Q.isSink γ₁ = true) (hγ₂ : Q.isSink γ₂ = false)
    {u v : ℕ} {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ₁ u) (hN : N ∈ minorSet Q m K γ₂ v) :
    (lexOrder ord).HasSPolynomialChain (minorSet Q m K γ₁ u ∪ minorSet Q m K γ₂ v) M N := by
  obtain ⟨M', hM', N', hN', hstep_mid⟩ :=
    exists_min_distance_pair_sPolynomial_eq_sum hord hγ₁ hγ₂ hM hN
  have h1 := (exists_sPolynomialChain_single (hord γ₁) hM hM'.1).mono
    (Set.subset_union_left (t := minorSet Q m K γ₂ v))
  have h2 := (exists_sPolynomialChain_single (hord γ₂) hN'.1 hN).mono
    (Set.subset_union_right (s := minorSet Q m K γ₁ u))
  exact hasSPolynomialChain_splice_step h1 h2 hM'.2 hN'.2 hstep_mid

end BipartiteChain

/-! ### Section 4: Disjoint-vertex lemma, Main Theorem, Radicality, and 4-vertex Example -/

section MainTheorem

/-- Leading-monomial supports of minors attached to distinct vertices of the same parity
(both sinks or both sources) are disjoint. -/
theorem disjoint_minorVars_of_same_parity
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*} [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ₁ γ₂ : Fin Q.numVertices}
    (hord₁ : IsConsistentWith Q m ord γ₁) (hord₂ : IsConsistentWith Q m ord γ₂)
    (hne : γ₁ ≠ γ₂) (hpar : Q.isSink γ₁ = Q.isSink γ₂)
    {u v : ℕ} {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ₁ u) (hN : N ∈ minorSet Q m K γ₂ v) :
    Disjoint ((lexOrder ord).degree M).support ((lexOrder ord).degree N).support := by
  rw [Finset.disjoint_left]
  intro p hpM hpN
  have hr₁ := (mem_range_phi_iff Q m γ₁ p).mp (mem_range_phi_of_mem_minorVars hord₁ hM hpM)
  have hr₂ := (mem_range_phi_iff Q m γ₂ p).mp (mem_range_phi_of_mem_minorVars hord₂ hN hpN)
  cases h1 : Q.isSink γ₁
  · have h2 : Q.isSink γ₂ = false := hpar.symm.trans h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr₁
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr₂
    exact hne (hr₁.symm.trans hr₂)
  · have h2 : Q.isSink γ₂ = true := hpar.symm.trans h1
    simp only [h1, ↓reduceIte] at hr₁
    simp only [h2, ↓reduceIte] at hr₂
    exact hne (hr₁.symm.trans hr₂)

/-- **Main Theorem:** Over any commutative ring `K`,
the natural generators `⋃_γ D_{u_γ + 1}(A_γ)` of the bipartite determinantal ideal
`I_{Q, m, u}` form a Gröbner basis with respect to every consistent lexicographic monomial order
`lexOrder ord`. -/
theorem isGroebnerBasis_bipartiteDeterminantalIdeal
    (Q : BipartiteQuiver) (m u : Fin Q.numVertices → ℕ)
    (K : Type*) [CommRing K]
    (ord : LinearOrder (LatticePoint Q m)) (hord : IsConsistentOrder Q m ord) :
    (lexOrder ord).IsGroebnerBasis (naturalGenerators Q m K u)
      (bipartiteDeterminantalIdeal Q m K u) := by
  change (lexOrder ord).IsGroebnerBasis (naturalGenerators Q m K u)
    (Ideal.span (naturalGenerators Q m K u))
  have hunit : ∀ g ∈ naturalGenerators Q m K u,
      IsUnit ((lexOrder ord).leadingCoeff g) := by
    intro g hg
    obtain ⟨γ, r, c, hr, hc, rfl⟩ := Set.mem_iUnion.mp hg
    rw [leadingCoeff_pseudoMinor K (hord γ) hr hc]
    exact isUnit_one
  refine (lexOrder ord).isGroebnerBasis_span_of_hasSPolynomialChain
    (fun g hg _ ↦ hunit g hg) fun f hf hf0 g hg hg0 ↦ ?_
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · exact absurd (Subsingleton.elim f 0) hf0
  · obtain ⟨γ₁, hf₁⟩ := Set.mem_iUnion.mp hf
    obtain ⟨γ₂, hg₂⟩ := Set.mem_iUnion.mp hg
    have hsub_gen (γ : Fin Q.numVertices) :
        minorSet Q m K γ (u γ + 1) ⊆ naturalGenerators Q m K u :=
      Set.subset_iUnion (fun v ↦ minorSet Q m K v (u v + 1)) γ
    rcases eq_or_ne γ₁ γ₂ with rfl | hne
    · exact (exists_sPolynomialChain_single (hord γ₁) hf₁ hg₂).mono (hsub_gen γ₁)
    · cases h1 : Q.isSink γ₁ <;> cases h2 : Q.isSink γ₂
      · exact MonomialOrder.HasSPolynomialChain.of_disjoint_support hf hf0 hg hg0
          (hunit f hf) (hunit g hg)
          (disjoint_minorVars_of_same_parity (hord γ₁) (hord γ₂) hne (by rw [h1, h2]) hf₁ hg₂)
      · exact ((exists_sPolynomialChain_bipartite hord h2 h1 hg₂ hf₁).mono
          (Set.union_subset (hsub_gen γ₂) (hsub_gen γ₁))).symm
      · exact (exists_sPolynomialChain_bipartite hord h1 h2 hf₁ hg₂).mono
          (Set.union_subset (hsub_gen γ₁) (hsub_gen γ₂))
      · exact MonomialOrder.HasSPolynomialChain.of_disjoint_support hf hf0 hg hg0
          (hunit f hf) (hunit g hg)
          (disjoint_minorVars_of_same_parity (hord γ₁) (hord γ₂) hne (by rw [h1, h2]) hf₁ hg₂)

/-- Over any reduced commutative ring `K` and any consistent lexicographic order `ord`, the
initial ideal of a bipartite determinantal ideal is generated by squarefree monomials and is
therefore radical. -/
theorem isRadical_initialIdeal_bipartiteDeterminantalIdeal
    (Q : BipartiteQuiver) (m u : Fin Q.numVertices → ℕ)
    (K : Type*) [CommRing K] [IsReduced K]
    (ord : LinearOrder (LatticePoint Q m)) (hord : IsConsistentOrder Q m ord) :
    ((lexOrder ord).initialIdeal (bipartiteDeterminantalIdeal Q m K u)).IsRadical := by
  refine (isGroebnerBasis_bipartiteDeterminantalIdeal Q m u K ord hord
    ).isRadical_initialIdeal_of_squarefree ?_ ?_
  · intro g hg _
    obtain ⟨γ, r, c, hr, hc, rfl⟩ := Set.mem_iUnion.mp hg
    rw [leadingCoeff_pseudoMinor K (hord γ) hr hc]
    exact isUnit_one
  · intro g hg _ x
    obtain ⟨γ, hgγ⟩ := Set.mem_iUnion.mp hg
    exact degree_apply_le_one_of_mem_minorSet (hord γ) hgγ x

/-- Over any reduced commutative ring `K` (in particular any field), every bipartite
determinantal ideal `I_{Q, m, u}` is radical. -/
theorem isRadical_bipartiteDeterminantalIdeal
    (Q : BipartiteQuiver) (m u : Fin Q.numVertices → ℕ)
    (K : Type*) [CommRing K] [IsReduced K] :
    (bipartiteDeterminantalIdeal Q m K u).IsRadical :=
  (lexOrder (canonicalOrder Q m)).isRadical_of_initialIdeal
    (isRadical_initialIdeal_bipartiteDeterminantalIdeal Q m u K
      (canonicalOrder Q m) (isConsistentOrder_canonicalOrder Q m))

/-- Instantiation of Theorem  on the 4-vertex, 8-arrow
bipartite quiver from Section 1: all `2 × 2` minors of `A_1, ..., A_4`
form a Gröbner basis with respect to every consistent lexicographic variable order. -/
theorem isGroebnerBasis_fourVertex (K : Type*) [CommRing K]
    (ord : LinearOrder (LatticePoint fourVertexQuiver fourVertexDim))
    (hord : IsConsistentOrder fourVertexQuiver fourVertexDim ord) :
    (lexOrder ord).IsGroebnerBasis
      (naturalGenerators fourVertexQuiver fourVertexDim K fourVertexRank)
      (bipartiteDeterminantalIdeal fourVertexQuiver fourVertexDim K fourVertexRank) :=
  isGroebnerBasis_bipartiteDeterminantalIdeal fourVertexQuiver fourVertexDim fourVertexRank
    K ord hord

/-- Specialization of `isGroebnerBasis_fourVertex` to the canonical page-reading variable
order `canonicalOrder fourVertexQuiver fourVertexDim`. -/
theorem isGroebnerBasis_fourVertex_canonical (K : Type*) [CommRing K] :
    (lexOrder (canonicalOrder fourVertexQuiver fourVertexDim)).IsGroebnerBasis
      (naturalGenerators fourVertexQuiver fourVertexDim K fourVertexRank)
      (bipartiteDeterminantalIdeal fourVertexQuiver fourVertexDim K fourVertexRank) :=
  isGroebnerBasis_fourVertex K (canonicalOrder fourVertexQuiver fourVertexDim)
    (isConsistentOrder_canonicalOrder fourVertexQuiver fourVertexDim)

/-- The 4-vertex, 8-arrow bipartite determinantal ideal from Section 1
is radical over any reduced commutative ring `K`. -/
theorem isRadical_fourVertex (K : Type*) [CommRing K] [IsReduced K] :
    (bipartiteDeterminantalIdeal fourVertexQuiver fourVertexDim K fourVertexRank).IsRadical :=
  isRadical_bipartiteDeterminantalIdeal fourVertexQuiver fourVertexDim fourVertexRank K

end MainTheorem

end Papers.arxiv_2305_01724
