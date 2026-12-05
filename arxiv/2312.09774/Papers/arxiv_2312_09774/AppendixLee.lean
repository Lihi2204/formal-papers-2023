module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mordant, "A note on the
   semistability of singular projective hypersurfaces", arXiv:2312.09774,
   https://arxiv.org/abs/2312.09774, DOI: https://doi.org/10.1007/s00209-024-03472-1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09774.HilbertMumfordCriterion
public import Papers.arxiv_2312_09774.LocalBounds

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB

/-!
# Appendix: Lee's Local Weight Invariant and Degree Comparisons

This module formalizes Section 5.1 (`\label{HM weight Lee}`, Proposition 5.1 `\label{HM weights}`)
and the numerical comparisons in Section 5.4 of Thomas Mordant, *A note on the semistability of
singular projective hypersurfaces* (`arXiv:2312.09774`). The expository background in Sections
5.2–5.3 on log canonical thresholds of pairs and Tian's analytic $K$-energy criterion is outside
scope.

## Main declarations

* `Papers.arxiv_2312_09774.weightedMult`,
  `Papers.arxiv_2312_09774.weightedMult_le_of_coeff_ne_zero`,
  `Papers.arxiv_2312_09774.exists_coeff_ne_zero_weightedMult_eq`,
  `Papers.arxiv_2312_09774.weightedMult_eq_zero_iff_coeff_zero_ne_zero`,
  `Papers.arxiv_2312_09774.weightedMult_smul_pos`.
* `Papers.arxiv_2312_09774.mul_alphaDeg_eq_sub_weightedMult`,
  `Papers.arxiv_2312_09774.alphaDeg_eq_sub_weightedMult_real`,
  `Papers.arxiv_2312_09774.alphaOfAffineWeights`.
* `Papers.arxiv_2312_09774.leeLocalInvariant`,
  `Papers.arxiv_2312_09774.leeGlobalInvariant`,
  `Papers.arxiv_2312_09774.isGITSemistable_iff_leeGlobalInvariant_ge`,
  `Papers.arxiv_2312_09774.isGITStable_iff_leeGlobalInvariant_gt`.
* `Papers.arxiv_2312_09774.lee_criterion_forces_deg_ge_succ`,
  `Papers.arxiv_2312_09774.lee_criterion_strict_forces_deg_gt_succ`,
  `Papers.arxiv_2312_09774.surface_projection_p3_bounds`,
  `Papers.arxiv_2312_09774.lee_semiHomogeneous_bound_iff`,
  `Papers.arxiv_2312_09774.isolated_semihomogeneous_incomparability`.

## Source correspondence

* `main.tex` (`arXiv:2312.09774`), Section `\label{LeeLC}`:
  * `\label{HM weight Lee}`: `weightedMult`, `mul_alphaDeg_eq_sub_weightedMult`,
    `leeLocalInvariant`, `leeGlobalInvariant`.
  * `\label{HM weights}` (Proposition 5.1): `isGITSemistable_iff_leeGlobalInvariant_ge`,
    `isGITStable_iff_leeGlobalInvariant_gt`.
  * Subsection 5.4 (`Comparison of Theorem \ref{MainThm} with Lee's results`):
    `lee_criterion_forces_deg_ge_succ`, `surface_projection_p3_bounds`,
    `lee_semiHomogeneous_bound_iff`, `isolated_semihomogeneous_incomparability`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09774

open MvPolynomial
open scoped BigOperators Matrix

/-! ### 1. Weighted Multiplicity of Affine Polynomials -/

section WeightedMultiplicity

variable {N : ℕ}

/-- The weighted multiplicity $\mathrm{mult}_w(f) = \min_{\lambda_m \ne 0} \sum_{i=0}^{N-1} m_i w_i$
of a polynomial `f : MvPolynomial (Fin N) k` with respect to integer weights `w : Fin N → ℤ`
(and `0` when `f = 0`). -/
def weightedMult {k : Type*} [CommSemiring k] (w : Fin N → ℤ)
    (f : MvPolynomial (Fin N) k) : ℤ :=
  if h : f.support.Nonempty then
    (f.support.image fun m : Fin N →₀ ℕ ↦ ∑ i : Fin N, (m i : ℤ) * w i).min' (h.image _)
  else 0

@[simp]
theorem weightedMult_zero {k : Type*} [CommSemiring k] (w : Fin N → ℤ) :
    weightedMult w (0 : MvPolynomial (Fin N) k) = 0 := by
  simp [weightedMult]

/-- Every monomial appearing in `f` with nonzero coefficient has weighted degree at least
`weightedMult w f`. -/
theorem weightedMult_le_of_coeff_ne_zero {k : Type*} [CommSemiring k] (w : Fin N → ℤ)
    {f : MvPolynomial (Fin N) k} {m : Fin N →₀ ℕ} (hm : f.coeff m ≠ 0) :
    weightedMult w f ≤ ∑ i : Fin N, (m i : ℤ) * w i := by
  have hsupp : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
  have hne : f.support.Nonempty := ⟨m, hsupp⟩
  simp only [weightedMult, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hsupp)

/-- Every nonzero polynomial admits a monomial with nonzero coefficient attaining
`weightedMult w f`. -/
theorem exists_coeff_ne_zero_weightedMult_eq {k : Type*} [CommSemiring k] (w : Fin N → ℤ)
    {f : MvPolynomial (Fin N) k} (hf : f ≠ 0) :
    ∃ m : Fin N →₀ ℕ, f.coeff m ≠ 0 ∧ weightedMult w f = ∑ i : Fin N, (m i : ℤ) * w i := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m, hm, hval⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (hne.image (fun m : Fin N →₀ ℕ ↦ ∑ i : Fin N, (m i : ℤ) * w i)))
  refine ⟨m, MvPolynomial.mem_support_iff.mp hm, ?_⟩
  simp only [weightedMult, hne, ↓reduceDIte]
  exact hval.symm

/-- For nonnegative weights `w`, `weightedMult w f` is always nonnegative. -/
theorem weightedMult_nonneg {k : Type*} [CommSemiring k] {w : Fin N → ℤ}
    (hw : ∀ i, 0 ≤ w i) (f : MvPolynomial (Fin N) k) :
    0 ≤ weightedMult w f := by
  by_cases hf : f = 0
  · subst hf; simp
  · obtain ⟨m, _, heq⟩ := exists_coeff_ne_zero_weightedMult_eq w hf
    rw [heq]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw i)

/-- For strictly positive weights `w` and a nonzero polynomial `f`, `weightedMult w f = 0` holds
if and only if `f` has nonzero constant term. -/
theorem weightedMult_eq_zero_iff_coeff_zero_ne_zero {k : Type*} [CommSemiring k]
    {w : Fin N → ℤ} (hw : ∀ i, 0 < w i) {f : MvPolynomial (Fin N) k} (hf : f ≠ 0) :
    weightedMult w f = 0 ↔ f.coeff 0 ≠ 0 := by
  constructor
  · intro h0
    obtain ⟨m, hm, heq⟩ := exists_coeff_ne_zero_weightedMult_eq w hf
    rw [h0] at heq
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hw i).le).mp heq.symm
    have hm0 : m = 0 := by
      ext i
      have hi := hterms i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with hmi | hwi
      · exact Nat.cast_eq_zero.mp hmi
      · exact absurd hwi (hw i).ne'
    rwa [hm0] at hm
  · intro hc0
    refine le_antisymm ?_ (weightedMult_nonneg (fun i ↦ (hw i).le) f)
    have hle := weightedMult_le_of_coeff_ne_zero w hc0
    simpa using hle

/-- Scaling weights by a positive integer `c` scales `weightedMult` by `c`. -/
theorem weightedMult_smul_pos {k : Type*} [CommSemiring k] (c : ℕ) (_hc : 0 < c)
    (w : Fin N → ℤ) (f : MvPolynomial (Fin N) k) :
    weightedMult (fun i ↦ (c : ℤ) * w i) f = (c : ℤ) * weightedMult w f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hc_nonneg : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c
    refine le_antisymm ?_ ?_
    · obtain ⟨m, hm, heq⟩ := exists_coeff_ne_zero_weightedMult_eq w hf
      calc weightedMult (fun i ↦ (c : ℤ) * w i) f
          ≤ ∑ i : Fin N, (m i : ℤ) * ((c : ℤ) * w i) :=
            weightedMult_le_of_coeff_ne_zero _ hm
        _ = (c : ℤ) * ∑ i : Fin N, (m i : ℤ) * w i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (c : ℤ) * weightedMult w f := by rw [← heq]
    · obtain ⟨m, hm, heq⟩ := exists_coeff_ne_zero_weightedMult_eq (fun i ↦ (c : ℤ) * w i) hf
      calc (c : ℤ) * weightedMult w f
          ≤ (c : ℤ) * ∑ i : Fin N, (m i : ℤ) * w i :=
            mul_le_mul_of_nonneg_left (weightedMult_le_of_coeff_ne_zero w hm) hc_nonneg
        _ = ∑ i : Fin N, (m i : ℤ) * ((c : ℤ) * w i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = weightedMult (fun i ↦ (c : ℤ) * w i) f := heq.symm

end WeightedMultiplicity

/-! ### 2. Bridge Identity Between $\alpha$-Degree and Weighted Multiplicity -/

section BridgeIdentity

variable {N d : ℕ}

private theorem chartPolyAt_ne_zero_of_isHomogeneous {k : Type*} [CommRing k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) : chartPolyAt g F ≠ 0 := by
  intro h0
  apply linearSubst_ne_zero g hF0
  exact TauCeti.dehomogenize_injOn (Fin.last N) d (hF.linearSubst g.val)
    (MvPolynomial.isHomogeneous_zero _ k d) (h0.trans (map_zero _).symm)

private theorem totalDegree_chartPolyAt_le_of_isHomogeneous {k : Type*} [CommRing k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    (g : GL (Fin (N + 1)) k) : (chartPolyAt g F).totalDegree ≤ d :=
  (TauCeti.totalDegree_dehomogenize_le _ _).trans (hF.linearSubst g.val).totalDegree_le

private lemma alphaMonomialDeg_eq_sub_weighted {α : Fin (N + 1) → ℤ}
    {m : Fin (N + 1) →₀ ℕ} (hm_deg : m.degree = d) :
    alphaMonomialDeg α m =
      (d : ℤ) * α (Fin.last N) -
        ∑ i : Fin N, (m i.castSucc : ℤ) * (α (Fin.last N) - α i.castSucc) := by
  have hdeg_sum : (m (Fin.last N) : ℤ) + ∑ i : Fin N, (m i.castSucc : ℤ) = (d : ℤ) := by
    have h1 : m.degree = ∑ j : Fin (N + 1), m j := Finsupp.degree_eq_sum m
    rw [hm_deg, Fin.sum_univ_succAbove _ (Fin.last N)] at h1
    simp only [Fin.succAbove_last] at h1
    exact_mod_cast h1.symm
  rw [alphaMonomialDeg_def, Fin.sum_univ_succAbove _ (Fin.last N)]
  simp only [Fin.succAbove_last, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linear_combination α (Fin.last N) * hdeg_sum

private lemma sum_affineWeights_eq_mul_last {α : Fin (N + 1) → ℤ} (hsum : ∑ j, α j = 0) :
    ∑ i : Fin N, (α (Fin.last N) - α i.castSucc) = ((N : ℤ) + 1) * α (Fin.last N) := by
  have hsplit : α (Fin.last N) + ∑ i : Fin N, α i.castSucc = 0 := by
    have h1 := Fin.sum_univ_succAbove α (Fin.last N)
    simp only [Fin.succAbove_last] at h1
    linarith
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  linarith

/-- **Cleared-denominator bridge identity (`main.tex:1171-1172`)**: for `F` homogeneous of degree
`d`, `g : GL (Fin (N + 1)) k`, `α : Fin (N + 1) → ℤ` with `∑ j, α j = 0`, and
`w i = α (Fin.last N) - α i.castSucc`, we have
`(N + 1) * alphaDeg α (F ∘ g) = d * ∑ i, w i - (N + 1) * weightedMult w (chartPolyAt g F)`. -/
theorem mul_alphaDeg_eq_sub_weightedMult {k : Type*} [CommRing k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ) (hsum : ∑ j, α j = 0)
    (hgF : MvPolynomial.linearSubst g.val F ≠ 0 := linearSubst_ne_zero g hF0) :
    ((N : ℤ) + 1) * alphaDeg α (MvPolynomial.linearSubst g.val F) hgF =
      (d : ℤ) * (∑ i : Fin N, (α (Fin.last N) - α i.castSucc)) -
        ((N : ℤ) + 1) *
          weightedMult (fun i ↦ α (Fin.last N) - α i.castSucc) (chartPolyAt g F) := by
  classical
  let w : Fin N → ℤ := fun i ↦ α (Fin.last N) - α i.castSucc
  have hN1_pos : (0 : ℤ) < (N : ℤ) + 1 := by positivity
  have hw_sum : ∑ i : Fin N, w i = ((N : ℤ) + 1) * α (Fin.last N) :=
    sum_affineWeights_eq_mul_last hsum
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm_coeff, hdeg_eq⟩ :=
      exists_coeff_ne_zero_alphaDeg_eq α (MvPolynomial.linearSubst g.val F) hgF
    have hm_deg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact (hF.linearSubst g.val) hm_coeff
    let s : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (m ∘ (Fin.last N).succAbove)
    have hs_coeff : (chartPolyAt g F).coeff s ≠ 0 := by
      rw [chartPolyAt_def,
        TauCeti.coeff_dehomogenize_of_isHomogeneous (hF.linearSubst g.val) (Fin.last N) hm_deg]
      exact hm_coeff
    have hw_le : weightedMult w (chartPolyAt g F) ≤ ∑ i : Fin N, (m i.castSucc : ℤ) * w i := by
      simpa [s, Fin.succAbove_last] using weightedMult_le_of_coeff_ne_zero w hs_coeff
    rw [hdeg_eq, alphaMonomialDeg_eq_sub_weighted hm_deg, hw_sum]
    have hmul := mul_le_mul_of_nonneg_left hw_le hN1_pos.le
    linarith
  · obtain ⟨s, hs_coeff, hw_eq⟩ :=
      exists_coeff_ne_zero_weightedMult_eq w (chartPolyAt_ne_zero_of_isHomogeneous hF hF0 g)
    have hs_deg : s.degree ≤ d :=
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs_coeff)).trans
        (totalDegree_chartPolyAt_le_of_isHomogeneous hF g)
    let m : Fin (N + 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm ((Fin.last N).insertNth (d - s.degree) s)
    have hm_deg : m.degree = d := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ (Fin.last N)]
      simp only [m, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, ← Finsupp.degree_eq_sum]
      omega
    have hm_coeff : (MvPolynomial.linearSubst g.val F).coeff m ≠ 0 := by
      have hdehom := TauCeti.coeff_dehomogenize_of_isHomogeneous
        (hF.linearSubst g.val) (Fin.last N) hm_deg
      have hcomp : Finsupp.equivFunOnFinite.symm (m ∘ (Fin.last N).succAbove) = s := by
        ext j; simp [m]
      rw [hcomp, ← chartPolyAt_def] at hdehom
      rwa [← hdehom]
    have hle := le_alphaDeg_of_coeff_ne_zero α hgF hm_coeff
    rw [alphaMonomialDeg_eq_sub_weighted hm_deg] at hle
    have hsum_m : ∑ i : Fin N, (m i.castSucc : ℤ) * w i = ∑ i : Fin N, (s i : ℤ) * w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : m i.castSucc = s i := by simp [m]
      rw [hi]
    rw [hw_eq, ← hsum_m, hw_sum]
    have hmul := mul_le_mul_of_nonneg_left hle hN1_pos.le
    linarith

/-- **Real bridge identity (`main.tex:1172`)**:
`deg_α(F ∘ g) = (d / (N + 1)) * ∑ i, w i - weightedMult w (chartPolyAt g F)`. -/
theorem alphaDeg_eq_sub_weightedMult_real {k : Type*} [CommRing k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ) (hsum : ∑ j, α j = 0)
    (hgF : MvPolynomial.linearSubst g.val F ≠ 0 := linearSubst_ne_zero g hF0) :
    (alphaDeg α (MvPolynomial.linearSubst g.val F) hgF : ℝ) =
      ((d : ℝ) / ((N : ℝ) + 1)) *
        (∑ i : Fin N, ((α (Fin.last N) - α i.castSucc : ℤ) : ℝ)) -
        (weightedMult (fun i ↦ α (Fin.last N) - α i.castSucc) (chartPolyAt g F) : ℝ) := by
  have hint := mul_alphaDeg_eq_sub_weightedMult hF hF0 g α hsum hgF
  have hreal : (((N : ℤ) + 1) * alphaDeg α (MvPolynomial.linearSubst g.val F) hgF : ℝ) =
      ((d : ℤ) * (∑ i : Fin N, (α (Fin.last N) - α i.castSucc)) -
        ((N : ℤ) + 1) *
          weightedMult (fun i ↦ α (Fin.last N) - α i.castSucc) (chartPolyAt g F) : ℝ) := by
    exact_mod_cast hint
  push_cast at hreal
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hN1]
  push_cast
  linarith [show (alphaDeg α (MvPolynomial.linearSubst g.val F) hgF : ℝ) * ((N : ℝ) + 1) =
    ((N : ℝ) + 1) * (alphaDeg α (MvPolynomial.linearSubst g.val F) hgF : ℝ) by ring]

/-- Canonical zero-sum weight vector $\alpha \in \mathbb{Z}^{N+1}$ associated to affine weights
$w \in \mathbb{Z}^N$, given by $\alpha_N = \sum_{j=0}^{N-1} w_j$ and
$\alpha_i = \sum_{j=0}^{N-1} w_j - (N + 1) w_i$ for $0 \le i < N$. -/
def alphaOfAffineWeights (w : Fin N → ℤ) : Fin (N + 1) → ℤ :=
  (Fin.last N).insertNth (∑ j : Fin N, w j)
    (fun i ↦ (∑ j : Fin N, w j) - ((N : ℤ) + 1) * w i)

@[simp]
theorem alphaOfAffineWeights_last (w : Fin N → ℤ) :
    alphaOfAffineWeights w (Fin.last N) = ∑ j : Fin N, w j := by
  simp [alphaOfAffineWeights]

@[simp]
theorem alphaOfAffineWeights_castSucc (w : Fin N → ℤ) (i : Fin N) :
    alphaOfAffineWeights w i.castSucc = (∑ j : Fin N, w j) - ((N : ℤ) + 1) * w i := by
  rw [← Fin.succAbove_last]
  simp [alphaOfAffineWeights]

theorem sum_alphaOfAffineWeights (w : Fin N → ℤ) :
    ∑ j : Fin (N + 1), alphaOfAffineWeights w j = 0 := by
  rw [Fin.sum_univ_succAbove _ (Fin.last N)]
  simp only [Fin.succAbove_last, alphaOfAffineWeights_last, alphaOfAffineWeights_castSucc,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem alphaOfAffineWeights_ne_zero {w : Fin N → ℤ} (hw : w ≠ 0) :
    alphaOfAffineWeights w ≠ 0 := by
  intro h0
  apply hw
  ext i
  have hlast : alphaOfAffineWeights w (Fin.last N) = 0 := congrFun h0 (Fin.last N)
  have hi : alphaOfAffineWeights w i.castSucc = 0 := congrFun h0 i.castSucc
  rw [alphaOfAffineWeights_last] at hlast
  rw [alphaOfAffineWeights_castSucc, hlast] at hi
  simp only [Pi.zero_apply]
  have hN1 : ((N : ℤ) + 1) ≠ 0 := by positivity
  exact mul_left_cancel₀ hN1 (by linarith)

theorem alphaDeg_alphaOfAffineWeights {k : Type*} [CommRing k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (w : Fin N → ℤ)
    (hgF : MvPolynomial.linearSubst g.val F ≠ 0 := linearSubst_ne_zero g hF0) :
    alphaDeg (alphaOfAffineWeights w) (MvPolynomial.linearSubst g.val F) hgF =
      (d : ℤ) * (∑ i : Fin N, w i) - ((N : ℤ) + 1) * weightedMult w (chartPolyAt g F) := by
  have hbridge := mul_alphaDeg_eq_sub_weightedMult hF hF0 g (alphaOfAffineWeights w)
    (sum_alphaOfAffineWeights w) hgF
  have hdiff : (fun i : Fin N ↦
      alphaOfAffineWeights w (Fin.last N) - alphaOfAffineWeights w i.castSucc) =
      fun i ↦ ((N + 1 : ℕ) : ℤ) * w i := by
    ext i
    simp only [alphaOfAffineWeights_last, alphaOfAffineWeights_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, weightedMult_smul_pos (N + 1) (Nat.succ_pos N)] at hbridge
  have hsum_w : ∑ i : Fin N, ((N + 1 : ℕ) : ℤ) * w i = ((N : ℤ) + 1) * ∑ i : Fin N, w i := by
    rw [← Finset.mul_sum]; push_cast; rfl
  rw [hsum_w] at hbridge
  push_cast at hbridge
  have hN1 : ((N : ℤ) + 1) ≠ 0 := by positivity
  have heq : ((N : ℤ) + 1) *
      alphaDeg (alphaOfAffineWeights w) (MvPolynomial.linearSubst g.val F) hgF =
      ((N : ℤ) + 1) *
        ((d : ℤ) * (∑ i : Fin N, w i) - ((N : ℤ) + 1) * weightedMult w (chartPolyAt g F)) := by
    linarith
  exact mul_left_cancel₀ hN1 heq

end BridgeIdentity

/-! ### 3. Lee's Weight Invariants and Proposition 5.1 -/

section LeeCriterion

variable {N d : ℕ}

/-- Lee's local weight invariant $I_P(\mathbb{P}^N_k, H) = \inf_{g, w}
\frac{\sum_{i=0}^{N-1} w_i}{\mathrm{mult}_w((F \circ g)(x_0, \dots, x_{N-1}, 1))}$ at a point
$P \in \mathbb{P}^N_k$, where $g \in \mathrm{GL}_{N+1}(k)$ satisfies $g([0:\dots:0:1]) = P$ and
$w \in \mathbb{Z}_{>0}^N$. -/
noncomputable def leeLocalInvariant {k : Type*} [Field k]
    (P : Projectivization k (Fin (N + 1) → k)) (F : MvPolynomial (Fin (N + 1)) k) : ℝ :=
  sInf { r : ℝ | ∃ (g : GL (Fin (N + 1)) k) (w : Fin N → ℕ),
    pointOfLastCoord g = P ∧ (∀ i, 0 < w i) ∧
    r = (∑ i : Fin N, (w i : ℝ)) /
      (weightedMult (fun i ↦ (w i : ℤ)) (chartPolyAt g F) : ℝ) }

/-- Lee's global weight invariant $I(\mathbb{P}^N_k, H) = \inf_{P \in H(k)} I_P(\mathbb{P}^N_k, H)$.
-/
noncomputable def leeGlobalInvariant {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) : ℝ :=
  sInf (Set.range fun P : F.projectiveZeroSet k ↦ leeLocalInvariant P.1 F)

private lemma leeLocalSet_nonempty {k : Type*} [Field k]
    (P : Projectivization k (Fin (N + 1) → k)) (F : MvPolynomial (Fin (N + 1)) k) :
    { r : ℝ | ∃ (g : GL (Fin (N + 1)) k) (w : Fin N → ℕ),
      pointOfLastCoord g = P ∧ (∀ i, 0 < w i) ∧
      r = (∑ i : Fin N, (w i : ℝ)) /
        (weightedMult (fun i ↦ (w i : ℤ)) (chartPolyAt g F) : ℝ) }.Nonempty := by
  obtain ⟨g, hg⟩ := exists_gl_pointOfLastCoord_eq P
  exact ⟨_, g, fun _ ↦ 1, hg, fun _ ↦ Nat.one_pos, rfl⟩

private lemma leeLocalSet_bddBelow {k : Type*} [Field k]
    (P : Projectivization k (Fin (N + 1) → k)) (F : MvPolynomial (Fin (N + 1)) k) :
    BddBelow { r : ℝ | ∃ (g : GL (Fin (N + 1)) k) (w : Fin N → ℕ),
      pointOfLastCoord g = P ∧ (∀ i, 0 < w i) ∧
      r = (∑ i : Fin N, (w i : ℝ)) /
        (weightedMult (fun i ↦ (w i : ℤ)) (chartPolyAt g F) : ℝ) } := by
  refine ⟨0, ?_⟩
  rintro r ⟨g, w, _, _, rfl⟩
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _) ?_
  exact_mod_cast weightedMult_nonneg (fun i ↦ Int.natCast_nonneg (w i)) (chartPolyAt g F)

private lemma leeGlobalSet_bddBelow {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) :
    BddBelow (Set.range fun P : F.projectiveZeroSet k ↦ leeLocalInvariant P.1 F) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, rfl⟩
  refine le_csInf (leeLocalSet_nonempty P.1 F) ?_
  rintro r ⟨g, w, _, _, rfl⟩
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _) ?_
  exact_mod_cast weightedMult_nonneg (fun i ↦ Int.natCast_nonneg (w i)) (chartPolyAt g F)

private lemma weightedMult_chartPolyAt_pos_of_mem {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {g : GL (Fin (N + 1)) k} (hP : pointOfLastCoord g ∈ F.projectiveZeroSet k)
    {w : Fin N → ℕ} (hw : ∀ i, 0 < w i) :
    0 < weightedMult (fun i ↦ (w i : ℤ)) (chartPolyAt g F) := by
  have hf_ne : chartPolyAt g F ≠ 0 := chartPolyAt_ne_zero_of_isHomogeneous hF hF0 g
  have hmult0 : multiplicityAt F (pointOfLastCoord g) ≠ 0 :=
    mt (multiplicityAt_eq_zero_iff_notMem hF hF0 _).mp (not_not.mpr hP)
  rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl] at hmult0
  have hc0 : (chartPolyAt g F).coeff 0 = 0 := by
    by_contra hne
    exact hmult0 ((polyOrderAtZero_eq_zero_iff _).mpr (Or.inr hne))
  have hw_pos : ∀ i, 0 < (w i : ℤ) := fun i ↦ Int.natCast_pos.mpr (hw i)
  have hne0 : weightedMult (fun i ↦ (w i : ℤ)) (chartPolyAt g F) ≠ 0 :=
    mt (weightedMult_eq_zero_iff_coeff_zero_ne_zero hw_pos hf_ne).mp (not_not.mpr hc0)
  have hnn := weightedMult_nonneg (fun i ↦ (hw_pos i).le) (chartPolyAt g F)
  omega

/-- Fourier–Motzkin elimination over `ℚ`: any finite system of rational linear inequalities
admitting a real solution also admits a rational solution. -/
private theorem exists_rat_of_real_linear_ineqs :
    ∀ {n : ℕ} {κ : Type*} [Finite κ] (A : κ → Fin n → ℚ) (b : κ → ℚ),
      (∃ x : Fin n → ℝ, ∀ j : κ, (b j : ℝ) ≤ ∑ i : Fin n, (A j i : ℝ) * x i) →
      ∃ q : Fin n → ℚ, ∀ j : κ, b j ≤ ∑ i : Fin n, A j i * q i := by
  intro n
  induction n with
  | zero =>
    intro κ _ A b ⟨x, hx⟩
    refine ⟨Fin.elim0, fun j ↦ ?_⟩
    have h := hx j
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h ⊢
    exact_mod_cast h
  | succ n ih =>
    intro κ _ A b ⟨x, hx⟩
    classical
    let _ : Fintype κ := Fintype.ofFinite κ
    let P : Finset κ := Finset.univ.filter fun j ↦ 0 < A j (Fin.last n)
    let M : Finset κ := Finset.univ.filter fun j ↦ A j (Fin.last n) < 0
    let Z : Finset κ := Finset.univ.filter fun j ↦ A j (Fin.last n) = 0
    let κ' := { j : κ // j ∈ Z } ⊕ ({ p : κ // p ∈ P } × { m : κ // m ∈ M })
    let A' : κ' → Fin n → ℚ
      | Sum.inl ⟨j, _⟩ => fun i ↦ A j i.castSucc
      | Sum.inr (⟨p, _⟩, ⟨m, _⟩) => fun i ↦
          A p i.castSucc / A p (Fin.last n) - A m i.castSucc / A m (Fin.last n)
    let b' : κ' → ℚ
      | Sum.inl ⟨j, _⟩ => b j
      | Sum.inr (⟨p, _⟩, ⟨m, _⟩) =>
          b p / A p (Fin.last n) - b m / A m (Fin.last n)
    let x' : Fin n → ℝ := fun i ↦ x i.castSucc
    have hx' : ∀ j' : κ', (b' j' : ℝ) ≤ ∑ i : Fin n, (A' j' i : ℝ) * x' i := by
      rintro (⟨j, hjZ⟩ | ⟨⟨p, hpP⟩, ⟨m, hmM⟩⟩)
      · have hj0 : A j (Fin.last n) = 0 := (Finset.mem_filter.mp hjZ).2
        have h := hx j
        rw [Fin.sum_univ_succAbove _ (Fin.last n)] at h
        simp only [Fin.succAbove_last, hj0, Rat.cast_zero, zero_mul, zero_add] at h
        exact h
      · have hp0 : (0 : ℝ) < (A p (Fin.last n) : ℝ) :=
          Rat.cast_pos.mpr (Finset.mem_filter.mp hpP).2
        have hm0 : (A m (Fin.last n) : ℝ) < 0 :=
          Rat.cast_lt_zero.mpr (Finset.mem_filter.mp hmM).2
        have hp := hx p
        have hm := hx m
        rw [Fin.sum_univ_succAbove _ (Fin.last n)] at hp hm
        simp only [Fin.succAbove_last] at hp hm
        have hxp : ((b p : ℝ) - ∑ i : Fin n, (A p i.castSucc : ℝ) * x' i) /
            (A p (Fin.last n) : ℝ) ≤ x (Fin.last n) := by
          rw [div_le_iff₀ hp0]; linarith
        have hxm : x (Fin.last n) ≤
            ((b m : ℝ) - ∑ i : Fin n, (A m i.castSucc : ℝ) * x' i) /
            (A m (Fin.last n) : ℝ) := by
          rw [le_div_iff_of_neg hm0]; linarith
        have hcomb := hxp.trans hxm
        simp only [b', A', Rat.cast_sub, Rat.cast_div, sub_mul, Finset.sum_sub_distrib,
          Finset.sum_div, sub_div] at hcomb ⊢
        linarith [show (∑ i : Fin n, (A p i.castSucc : ℝ) * x' i / (A p (Fin.last n) : ℝ)) =
          ∑ i : Fin n, (A p i.castSucc : ℝ) / (A p (Fin.last n) : ℝ) * x' i from
          Finset.sum_congr rfl fun i _ ↦ by ring,
          show (∑ i : Fin n, (A m i.castSucc : ℝ) * x' i / (A m (Fin.last n) : ℝ)) =
          ∑ i : Fin n, (A m i.castSucc : ℝ) / (A m (Fin.last n) : ℝ) * x' i from
          Finset.sum_congr rfl fun i _ ↦ by ring]
    obtain ⟨q', hq'⟩ := ih A' b' ⟨x', hx'⟩
    let L : κ → ℚ := fun j ↦ (b j - ∑ i : Fin n, A j i.castSucc * q' i) / A j (Fin.last n)
    have hL_pm : ∀ p ∈ P, ∀ m ∈ M, L p ≤ L m := by
      intro p hp m hm
      have h := hq' (Sum.inr (⟨p, hp⟩, ⟨m, hm⟩))
      simp only [b', A', sub_mul, Finset.sum_sub_distrib, Finset.sum_div, sub_div, L] at h ⊢
      linarith [show (∑ i : Fin n, A p i.castSucc * q' i / A p (Fin.last n)) =
        ∑ i : Fin n, A p i.castSucc / A p (Fin.last n) * q' i from
        Finset.sum_congr rfl fun i _ ↦ by ring,
        show (∑ i : Fin n, A m i.castSucc * q' i / A m (Fin.last n)) =
        ∑ i : Fin n, A m i.castSucc / A m (Fin.last n) * q' i from
        Finset.sum_congr rfl fun i _ ↦ by ring]
    let lo : ℚ :=
      if hP : P.Nonempty then P.sup' hP L
      else if hM : M.Nonempty then M.inf' hM L
      else 0
    have hlo_P : ∀ p ∈ P, L p ≤ lo := by
      intro p hp
      have hP : P.Nonempty := ⟨p, hp⟩
      simp only [lo, hP, ↓reduceDIte]
      exact Finset.le_sup' L hp
    have hlo_M : ∀ m ∈ M, lo ≤ L m := by
      intro m hm
      have hM : M.Nonempty := ⟨m, hm⟩
      by_cases hP : P.Nonempty
      · simp only [lo, hP, ↓reduceDIte]
        exact Finset.sup'_le hP L fun p hp ↦ hL_pm p hp m hm
      · simp only [lo, hP, hM, ↓reduceDIte]
        exact Finset.inf'_le L hm
    refine ⟨(Fin.last n).insertNth lo q', fun j ↦ ?_⟩
    rw [Fin.sum_univ_succAbove _ (Fin.last n)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp only [Fin.succAbove_last]
    rcases lt_trichotomy (A j (Fin.last n)) 0 with hneg | hzero | hpos
    · have hjM : j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
      have h1 : lo ≤ (b j - ∑ i : Fin n, A j i.castSucc * q' i) / A j (Fin.last n) :=
        hlo_M j hjM
      rw [le_div_iff_of_neg hneg] at h1
      linarith
    · have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzero⟩
      have h1 := hq' (Sum.inl ⟨j, hjZ⟩)
      simp only [b', A', hzero, zero_mul, zero_add] at h1 ⊢
      exact h1
    · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
      have h1 : (b j - ∑ i : Fin n, A j i.castSucc * q' i) / A j (Fin.last n) ≤ lo :=
        hlo_P j hjP
      rw [div_le_iff₀ hpos] at h1
      linarith

private noncomputable def univMonomials (N d : ℕ) : Finset (Fin N →₀ ℕ) :=
  (Finset.univ : Finset (Fin N → Fin (d + 1))).image fun f ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ (f i : ℕ)

private lemma mem_univMonomials_of_degree_le {s : Fin N →₀ ℕ} (hs : s.degree ≤ d) :
    s ∈ univMonomials N d := by
  classical
  refine Finset.mem_image.mpr ⟨fun i ↦ ⟨s i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
  · have hle : s i ≤ ∑ j : Fin N, s j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [← Finsupp.degree_eq_sum] at hle
    exact hle.trans hs
  · ext i; simp

private lemma exists_uniform_gap_of_support (hN : 1 ≤ N) (hd : 1 ≤ d)
    (S : Finset (Fin N →₀ ℕ)) (hS : S.Nonempty) (hS_deg : ∀ s ∈ S, 1 ≤ s.degree ∧ s.degree ≤ d)
    (hpos_int : ∀ u : Fin N → ℕ, u ≠ 0 →
      ((N : ℤ) + 1) * (S.inf' hS fun s ↦ ∑ i : Fin N, (s i : ℤ) * (u i : ℤ)) <
        (d : ℤ) * ∑ i : Fin N, (u i : ℤ)) :
    ∃ ε > 0, ∀ w : Fin N → ℕ, (∀ i, 0 < w i) →
      ((N : ℝ) + 1) / (d : ℝ) + ε ≤
        (∑ i : Fin N, (w i : ℝ)) /
          (S.inf' hS fun s ↦ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ)) := by
  classical
  have hcont_sum : Continuous fun x : Fin N → ℝ ↦ ∑ i : Fin N, x i := by
    suffices ∀ s : Finset (Fin N), Continuous fun x : Fin N → ℝ ↦ ∑ i ∈ s, x i from this _
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  have hcont_wsum : ∀ s : Fin N →₀ ℕ,
      Continuous fun x : Fin N → ℝ ↦ ∑ i : Fin N, (s i : ℝ) * x i := by
    intro s
    suffices ∀ t : Finset (Fin N), Continuous fun x : Fin N → ℝ ↦ ∑ i ∈ t, (s i : ℝ) * x i from
      this _
    intro t; induction t using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_apply a)).add ih
  let Δ : Set (Fin N → ℝ) := { x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = 1 }
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { x : Fin N → ℝ | ∀ i, 0 ≤ x i } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { x : Fin N → ℝ | ∑ i : Fin N, x i = 1 } :=
      isClosed_eq hcont_sum continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.Icc 0 1 := by
    intro x ⟨hx0, hx1⟩
    refine ⟨fun i ↦ hx0 i, fun i ↦ ?_⟩
    simp only [Pi.one_apply]
    have hle : x i ≤ ∑ j : Fin N, x j :=
      Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ i)
    linarith
  have hΔ_compact : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := by
    refine ⟨fun _ ↦ 1 / (N : ℝ), fun _ ↦ by positivity, ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    field_simp [hN0]
  let m : (Fin N → ℝ) → ℝ := fun x ↦ S.inf' hS fun s ↦ ∑ i : Fin N, (s i : ℝ) * x i
  let f : (Fin N → ℝ) → ℝ := fun x ↦ (d : ℝ) * (∑ i : Fin N, x i) - ((N : ℝ) + 1) * m x
  have hm_cont : Continuous m := by
    suffices ∀ (T : Finset (Fin N →₀ ℕ)) (hT : T.Nonempty),
        Continuous fun x : Fin N → ℝ ↦ T.inf' hT fun s ↦ ∑ i : Fin N, (s i : ℝ) * x i from
      this S hS
    intro T; induction T using Finset.induction_on with
    | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
    | insert a T ha ih =>
      intro _
      by_cases hT : T.Nonempty
      · have heq : (fun x : Fin N → ℝ ↦ (insert a T).inf' ⟨a, Finset.mem_insert_self a T⟩
            fun s ↦ ∑ i : Fin N, (s i : ℝ) * x i) =
            fun x ↦ min (∑ i : Fin N, (a i : ℝ) * x i)
              (T.inf' hT fun s ↦ ∑ i : Fin N, (s i : ℝ) * x i) := by
          ext x
          exact Finset.inf'_insert (f := fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℝ) * x i) hT
        rw [heq]; exact (hcont_wsum a).min (ih hT)
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        simpa using hcont_wsum a
  have hf_cont : Continuous f :=
    (continuous_const.mul hcont_sum).sub (continuous_const.mul hm_cont)
  have hf_nonneg_Δ : ∀ x ∈ Δ, 0 ≤ f x := by
    intro x ⟨hx0, hx1⟩
    by_contra hlt; push Not at hlt
    let η : ℝ := -f x
    have hη : 0 < η := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (((d : ℝ) * (N : ℝ) + ((N : ℝ) + 1) * (d : ℝ)) / η)
    let k : ℕ := K + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    let w : Fin N → ℕ := fun i ↦ ⌊(k : ℝ) * x i⌋₊ + 1
    have hw_ne : w ≠ 0 := by
      intro h0
      have h00 := congrFun h0 ⟨0, by omega⟩
      simp [w] at h00
    have hint_lt := hpos_int w hw_ne
    have hm_cast : (m (fun i ↦ (w i : ℝ))) =
        Int.cast (R := ℝ) (S.inf' hS fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℤ) * (w i : ℤ)) := by
      have hinf_eq : (S.inf' hS fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ)) =
          Int.cast (R := ℝ)
            (S.inf' hS fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℤ) * (w i : ℤ)) := by
        refine le_antisymm ?_ ?_
        · obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_inf' hS
            (fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℤ) * (w i : ℤ))
          rw [hseq]
          push_cast
          exact Finset.inf'_le (fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ)) hs
        · obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_inf' hS
            (fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ))
          rw [hseq]
          have hle := Finset.inf'_le (fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℤ) * (w i : ℤ)) hs
          have hle_real : Int.cast (R := ℝ)
              (S.inf' hS fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℤ) * (w i : ℤ)) ≤
              Int.cast (R := ℝ) (∑ i : Fin N, (s i : ℤ) * (w i : ℤ)) :=
            (Int.cast_le (R := ℝ)).mpr hle
          push_cast at hle_real
          exact hle_real
      exact hinf_eq
    have hw_bounds : ∀ i : Fin N, (k : ℝ) * x i ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ (k : ℝ) * x i + 1 := by
      intro i
      have hfl1 : ((⌊(k : ℝ) * x i⌋₊ : ℕ) : ℝ) ≤ (k : ℝ) * x i :=
        Nat.floor_le (mul_nonneg hk_pos.le (hx0 i))
      have hfl2 : (k : ℝ) * x i < ((⌊(k : ℝ) * x i⌋₊ : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      simp only [w, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith, by linarith⟩
    have hw_sum_le : ∑ i : Fin N, (w i : ℝ) ≤ (k : ℝ) + (N : ℝ) := by
      calc ∑ i : Fin N, (w i : ℝ)
          ≤ ∑ i : Fin N, ((k : ℝ) * x i + 1) := Finset.sum_le_sum fun i _ ↦ (hw_bounds i).2
        _ = (k : ℝ) * (∑ i : Fin N, x i) + (N : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ = (k : ℝ) + (N : ℝ) := by rw [hx1, mul_one]
    have hm_w_ge : (k : ℝ) * m x ≤ m (fun i ↦ (w i : ℝ)) := by
      rw [Finset.le_inf'_iff]; intro s hs
      calc (k : ℝ) * m x
          ≤ (k : ℝ) * ∑ i : Fin N, (s i : ℝ) * x i :=
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ hs) hk_pos.le
        _ = ∑ i : Fin N, (s i : ℝ) * ((k : ℝ) * x i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hw_bounds i).1 (Nat.cast_nonneg _)
    have hreal_lt : ((N : ℝ) + 1) * m (fun i ↦ (w i : ℝ)) < (d : ℝ) * ∑ i : Fin N, (w i : ℝ) := by
      have hreal_int : Int.cast (R := ℝ) (((N : ℤ) + 1) *
            (S.inf' hS fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℤ) * (w i : ℤ))) <
          Int.cast (R := ℝ) ((d : ℤ) * ∑ i : Fin N, (w i : ℤ)) :=
        (Int.cast_lt (R := ℝ)).mpr hint_lt
      push_cast at hreal_int
      rwa [← hm_cast] at hreal_int
    have hk_f : (k : ℝ) * η ≤ (d : ℝ) * (N : ℝ) := by
      have h1 : (k : ℝ) * f x = (k : ℝ) * (d : ℝ) - ((N : ℝ) + 1) * ((k : ℝ) * m x) := by
        simp only [f, hx1, mul_one]; ring
      nlinarith [show (0 : ℝ) < (d : ℝ) by positivity, show (0 : ℝ) < (N : ℝ) + 1 by positivity]
    have hK_lt : (d : ℝ) * (N : ℝ) < (k : ℝ) * η := by
      have h1 := (div_lt_iff₀ hη).mp hK
      have hk_gt : (K : ℝ) < (k : ℝ) := by simp [k]
      nlinarith [show (0 : ℝ) ≤ ((N : ℝ) + 1) * (d : ℝ) by positivity]
    linarith
  obtain ⟨x_star, hx_star_mem, hx_star_min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hf_cont.continuousOn
  have hf_star_pos : 0 < f x_star := by
    rcases (hf_nonneg_Δ x_star hx_star_mem).lt_or_eq with hgt | heq0
    · exact hgt
    · exfalso
      have hm_star : m x_star = (d : ℝ) / ((N : ℝ) + 1) := by
        have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
        have h1 : f x_star = 0 := heq0.symm
        dsimp only [f] at h1
        rw [hx_star_mem.2, mul_one] at h1
        field_simp [hN1] at h1 ⊢; linarith
      let y_star : Fin N → ℝ := fun i ↦ (((N : ℝ) + 1) / (d : ℝ)) * x_star i
      let κ := Fin N ⊕ { s : Fin N →₀ ℕ // s ∈ S } ⊕ Unit
      let A : κ → Fin N → ℚ
        | Sum.inl i => fun j ↦ if j = i then 1 else 0
        | Sum.inr (Sum.inl s) => fun j ↦ (s.1 j : ℚ)
        | Sum.inr (Sum.inr ()) => fun _ ↦ -1
      let b : κ → ℚ
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr ()) => -(((N : ℚ) + 1) / (d : ℚ))
      have hy_real : ∀ j : κ, (b j : ℝ) ≤ ∑ i : Fin N, (A j i : ℝ) * y_star i := by
        rintro (i | ⟨⟨s, hs⟩ | ⟨⟩⟩)
        · simp only [b, A, Rat.cast_zero, apply_ite, Rat.cast_one, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, y_star]
          exact mul_nonneg (by positivity) (hx_star_mem.1 i)
        · simp only [b, A, Rat.cast_one, Rat.cast_natCast, y_star]
          have hrew : ∑ i : Fin N, (s i : ℝ) * ((((N : ℝ) + 1) / (d : ℝ)) * x_star i) =
              (((N : ℝ) + 1) / (d : ℝ)) * ∑ i : Fin N, (s i : ℝ) * x_star i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hrew]
          have hs_ge : (d : ℝ) / ((N : ℝ) + 1) ≤ ∑ i : Fin N, (s i : ℝ) * x_star i :=
            hm_star ▸ Finset.inf'_le _ hs
          have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
          have hd0 : (d : ℝ) ≠ 0 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hs_ge
            (show (0 : ℝ) ≤ ((N : ℝ) + 1) / (d : ℝ) by positivity)
          have hid : (((N : ℝ) + 1) / (d : ℝ)) * ((d : ℝ) / ((N : ℝ) + 1)) = 1 := by
            field_simp [hN1, hd0]
          linarith
        · simp only [b, A, Rat.cast_neg, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
            Rat.cast_one, y_star, neg_one_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
            hx_star_mem.2, mul_one, le_refl]
      obtain ⟨yQ, hyQ⟩ := exists_rat_of_real_linear_ineqs A b ⟨y_star, hy_real⟩
      let D : ℕ := ∏ i : Fin N, (yQ i).den
      have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (yQ i).pos
      let u : Fin N → ℕ := fun i ↦ ((yQ i).num * ((D / (yQ i).den : ℕ) : ℤ)).toNat
      have hu_cast : ∀ i : Fin N, ((u i : ℕ) : ℚ) = (D : ℚ) * yQ i := by
        intro i
        have hy_nn : 0 ≤ yQ i := by
          have h := hyQ (Sum.inl i)
          simpa [b, A] using h
        have hnn : 0 ≤ (yQ i).num * ((D / (yQ i).den : ℕ) : ℤ) :=
          mul_nonneg (Rat.num_nonneg.mpr hy_nn) (Int.natCast_nonneg _)
        have hdvd : (yQ i).den ∣ D :=
          Finset.dvd_prod_of_mem (fun j ↦ (yQ j).den) (Finset.mem_univ i)
        have hden_pos : (0 : ℚ) < ((yQ i).den : ℚ) := Nat.cast_pos.mpr (yQ i).pos
        have hD_eq : ((D / (yQ i).den : ℕ) : ℚ) * ((yQ i).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        rw [← Int.cast_natCast (R := ℚ), Int.toNat_of_nonneg hnn]
        push_cast
        conv_rhs => rw [← Rat.num_div_den (yQ i)]
        field_simp [hden_pos.ne']
        calc ((yQ i).num : ℚ) * ((D / (yQ i).den : ℕ) : ℚ) * ((yQ i).den : ℚ)
            = ((yQ i).num : ℚ) * (((D / (yQ i).den : ℕ) : ℚ) * ((yQ i).den : ℚ)) := by ring
          _ = ((yQ i).num : ℚ) * (D : ℚ) := by rw [hD_eq]
      have hu_ne : u ≠ 0 := by
        intro hu0
        obtain ⟨s₀, hs₀⟩ := hS
        have h1 := hyQ (Sum.inr (Sum.inl ⟨s₀, hs₀⟩))
        simp only [b, A] at h1
        have hq0 : ∑ i : Fin N, (s₀ i : ℚ) * yQ i = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hiu : ((u i : ℕ) : ℚ) = 0 := by simp [hu0]
          rw [hu_cast i] at hiu
          have hy0 : yQ i = 0 := (mul_eq_zero.mp hiu).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
          simp [hy0]
        linarith
      have hinf_ge : (D : ℤ) ≤ S.inf' hS fun s ↦ ∑ i : Fin N, (s i : ℤ) * (u i : ℤ) := by
        rw [Finset.le_inf'_iff]; intro s hs
        have h1 := hyQ (Sum.inr (Sum.inl ⟨s, hs⟩))
        simp only [b, A] at h1
        have hq_mul : (D : ℚ) ≤ ∑ i : Fin N, (s i : ℚ) * ((u i : ℕ) : ℚ) := by
          calc (D : ℚ) = (D : ℚ) * 1 := (mul_one _).symm
            _ ≤ (D : ℚ) * ∑ i : Fin N, (s i : ℚ) * yQ i :=
                mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
            _ = ∑ i : Fin N, (s i : ℚ) * ((u i : ℕ) : ℚ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hu_cast i]; ring
        exact_mod_cast hq_mul
      have hsum_le : (d : ℤ) * ∑ i : Fin N, (u i : ℤ) ≤ ((N : ℤ) + 1) * (D : ℤ) := by
        have h1 := hyQ (Sum.inr (Sum.inr ()))
        simp only [b, A, neg_one_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h1
        have hd0 : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hd)
        have h2 : (d : ℚ) * ∑ i : Fin N, yQ i ≤ (N : ℚ) + 1 := by
          have hmul := mul_le_mul_of_nonneg_left h1 hd0.le
          have hcancel : (d : ℚ) * (((N : ℚ) + 1) / (d : ℚ)) = (N : ℚ) + 1 := by
            field_simp [hd0.ne']
          linarith
        have h3 : (d : ℚ) * ∑ i : Fin N, ((u i : ℕ) : ℚ) ≤ ((N : ℚ) + 1) * (D : ℚ) := by
          have hsum_eq : ∑ i : Fin N, ((u i : ℕ) : ℚ) = (D : ℚ) * ∑ i : Fin N, yQ i := by
            simp_rw [hu_cast, ← Finset.mul_sum]
          rw [hsum_eq]; nlinarith [show (0 : ℚ) ≤ (D : ℚ) by positivity]
        exact_mod_cast h3
      have hN1 : (0 : ℤ) < (N : ℤ) + 1 := by positivity
      have hcontra := hpos_int u hu_ne
      nlinarith
  refine ⟨f x_star / (d : ℝ) ^ 2, div_pos hf_star_pos (by positivity), fun w hw ↦ ?_⟩
  let W : ℝ := ∑ i : Fin N, (w i : ℝ)
  have hW_pos : 0 < W := by
    refine Finset.sum_pos (fun i _ ↦ Nat.cast_pos.mpr (hw i)) ?_
    exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  let x_w : Fin N → ℝ := fun i ↦ (w i : ℝ) / W
  have hx_w_mem : x_w ∈ Δ := by
    refine ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) hW_pos.le, ?_⟩
    simp only [x_w, ← Finset.sum_div, W, div_self hW_pos.ne']
  have hf_w : f x_star ≤ f x_w := hx_star_min hx_w_mem
  have hm_w_eq : W * m x_w = S.inf' hS fun s ↦ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ) := by
    obtain ⟨s, hs, hseq⟩ :=
      Finset.exists_mem_eq_inf' hS (fun s ↦ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ))
    refine le_antisymm ?_ ?_
    · rw [hseq]
      calc W * m x_w ≤ W * ∑ i : Fin N, (s i : ℝ) * x_w i :=
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ hs) hW_pos.le
        _ = ∑ i : Fin N, (s i : ℝ) * (w i : ℝ) := by
            simp only [x_w, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hW_pos.ne']
    · obtain ⟨s', hs', hseq'⟩ := Finset.exists_mem_eq_inf' hS
        (fun s ↦ ∑ i : Fin N, (s i : ℝ) * x_w i)
      dsimp only [m]
      rw [hseq']
      calc (S.inf' hS fun s ↦ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ))
          ≤ ∑ i : Fin N, (s' i : ℝ) * (w i : ℝ) := Finset.inf'_le _ hs'
        _ = W * ∑ i : Fin N, (s' i : ℝ) * x_w i := by
            simp only [x_w, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hW_pos.ne']
  have hm_w_pos : 0 < m x_w := by
    rw [Finset.lt_inf'_iff]; intro s hs
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, 1 ≤ s i := by
      by_contra hnone; push Not at hnone
      have h0 : s.degree = 0 := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hnone i)
      have := (hS_deg s hs).1; omega
    have hle_single : (s i₀ : ℝ) * x_w i₀ ≤ ∑ i : Fin N, (s i : ℝ) * x_w i :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx_w_mem.1 i))
        (Finset.mem_univ i₀)
    have hx_i₀ : 0 < x_w i₀ := div_pos (Nat.cast_pos.mpr (hw i₀)) hW_pos
    have hs_i₀ : (0 : ℝ) < (s i₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (mul_pos hs_i₀ hx_i₀) hle_single
  have hm_w_le_d : m x_w ≤ (d : ℝ) := by
    obtain ⟨s₀, hs₀⟩ := hS
    calc m x_w ≤ ∑ i : Fin N, (s₀ i : ℝ) * x_w i := Finset.inf'_le _ hs₀
      _ ≤ ∑ i : Fin N, (d : ℝ) * x_w i := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hx_w_mem.1 i)
          have hle : s₀ i ≤ s₀.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          exact_mod_cast hle.trans (hS_deg s₀ hs₀).2
      _ = (d : ℝ) := by rw [← Finset.mul_sum, hx_w_mem.2, mul_one]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hd)
  rw [← hm_w_eq]
  have hratio : W / (W * m x_w) = 1 / m x_w := by field_simp [hW_pos.ne', hm_w_pos.ne']
  rw [hratio]
  have hf_rew : f x_w = (d : ℝ) - ((N : ℝ) + 1) * m x_w := by simp [f, hx_w_mem.2]
  rw [hf_rew] at hf_w
  have hsum_eq : ((N : ℝ) + 1) / (d : ℝ) + f x_star / (d : ℝ) ^ 2 =
      (((N : ℝ) + 1) * (d : ℝ) + f x_star) / (d : ℝ) ^ 2 := by
    field_simp [hd_pos.ne']
  rw [hsum_eq, div_le_div_iff₀ (pow_pos hd_pos 2) hm_w_pos]
  have h1 : f x_star * m x_w ≤ ((d : ℝ) - ((N : ℝ) + 1) * m x_w) * (d : ℝ) :=
    mul_le_mul hf_w hm_w_le_d hm_w_pos.le (by linarith)
  nlinarith [sq_nonneg (d : ℝ), show (0 : ℝ) < (d : ℝ) ^ 2 by positivity]

/-- **Proposition 5.1 (`\label{HM weights}`, semistability)**: for `1 ≤ N`, `2 ≤ d`, and a nonzero
homogeneous polynomial `F` of degree `d` over an algebraically closed field `k`, `F` is GIT
semistable under $\mathrm{SL}_{N+1}(k)$ if and only if $I(\mathbb{P}^N_k, H) \ge \frac{N+1}{d}$.
-/
theorem isGITSemistable_iff_leeGlobalInvariant_ge {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    IsGITSemistable d F ↔ ((N : ℝ) + 1) / (d : ℝ) ≤ leeGlobalInvariant F := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  constructor
  · intro hss
    have hne_zero : (F.projectiveZeroSet k).Nonempty :=
      projectiveZeroSet_nonempty_of_isAlgClosed hN (by omega) hF
    have hne_range : (Set.range fun P : F.projectiveZeroSet k ↦ leeLocalInvariant P.1 F).Nonempty :=
      ⟨leeLocalInvariant hne_zero.some F, ⟨⟨hne_zero.some, hne_zero.some_mem⟩, rfl⟩⟩
    refine le_csInf hne_range ?_
    rintro _ ⟨P, rfl⟩
    refine le_csInf (leeLocalSet_nonempty P.1 F) ?_
    rintro _ ⟨g, w, hgP, hw, rfl⟩
    let wZ : Fin N → ℤ := fun i ↦ (w i : ℤ)
    have hwZ_ne : wZ ≠ 0 := by
      intro h0
      have h00 := congrFun h0 ⟨0, by omega⟩
      have := hw ⟨0, by omega⟩
      simp [wZ] at h00; omega
    have hdeg_nonneg := hss.forall_alphaDeg_nonneg g (alphaOfAffineWeights wZ)
      (alphaOfAffineWeights_ne_zero hwZ_ne) (sum_alphaOfAffineWeights wZ)
    rw [alphaDeg_alphaOfAffineWeights hF hF0 g wZ] at hdeg_nonneg
    have hm_pos : (0 : ℝ) < (weightedMult wZ (chartPolyAt g F) : ℝ) :=
      Int.cast_pos.mpr (weightedMult_chartPolyAt_pos_of_mem hF hF0 (hgP ▸ P.2) hw)
    have hle_int : ((N : ℤ) + 1) * weightedMult wZ (chartPolyAt g F) ≤
        (d : ℤ) * ∑ i : Fin N, wZ i := by linarith
    have hreal : ((N : ℝ) + 1) * (weightedMult wZ (chartPolyAt g F) : ℝ) ≤
        (d : ℝ) * ∑ i : Fin N, (wZ i : ℝ) := by exact_mod_cast hle_int
    rw [div_le_div_iff₀ hd_pos hm_pos]
    simp only [wZ, Int.cast_natCast] at hreal
    linarith
  · intro hlee
    rw [isGITSemistable_iff_forall_monotone_alphaDeg_nonneg hF hF0]
    intro g α hmono hα hsum
    by_cases hP : pointOfLastCoord g ∈ F.projectiveZeroSet k
    · let w : Fin N → ℤ := fun i ↦ α (Fin.last N) - α i.castSucc
      have hw_nn : ∀ i : Fin N, 0 ≤ w i := fun i ↦
        sub_nonneg.mpr (hmono (Fin.le_last i.castSucc))
      let w₀ : Fin N → ℕ := fun i ↦ (w i).toNat
      have hw₀_cast : ∀ i : Fin N, (w₀ i : ℤ) = w i := fun i ↦ Int.toNat_of_nonneg (hw_nn i)
      have hw₀_real : ∀ i : Fin N, (w₀ i : ℝ) = (w i : ℝ) := fun i ↦ by
        exact_mod_cast hw₀_cast i
      suffices hnonneg_real : (0 : ℝ) ≤
          (alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) : ℝ) by
        exact_mod_cast hnonneg_real
      rw [alphaDeg_eq_sub_weightedMult_real hF hF0 g α hsum]
      suffices hpert : ∀ c : ℕ, 1 ≤ c →
          (c : ℝ) * (((N : ℝ) + 1) * (weightedMult w (chartPolyAt g F) : ℝ) -
            (d : ℝ) * (∑ i : Fin N, (w i : ℝ))) ≤ (N : ℝ) * (d : ℝ) by
        by_contra hlt; push Not at hlt
        set gap : ℝ := ((N : ℝ) + 1) * (weightedMult w (chartPolyAt g F) : ℝ) -
          (d : ℝ) * (∑ i : Fin N, (w i : ℝ))
        have hgap_pos : 0 < gap := by
          have : ((d : ℝ) / ((N : ℝ) + 1)) * (∑ i : Fin N, (w i : ℝ)) -
              (weightedMult w (chartPolyAt g F) : ℝ) < 0 := hlt
          rw [div_mul_eq_mul_div, sub_lt_zero, div_lt_iff₀ hN1_pos] at this
          dsimp only [gap]; linarith
        obtain ⟨K, hK⟩ := exists_nat_gt (((N : ℝ) * (d : ℝ)) / gap)
        have hc_ge : 1 ≤ K + 1 := by omega
        have h1 : ((K + 1 : ℕ) : ℝ) * gap ≤ (N : ℝ) * (d : ℝ) := hpert (K + 1) hc_ge
        have h2 : (N : ℝ) * (d : ℝ) < ((K + 1 : ℕ) : ℝ) * gap := by
          have hdiv := (div_lt_iff₀ hgap_pos).mp hK
          push_cast; nlinarith
        linarith
      intro c hc
      let wc : Fin N → ℕ := fun i ↦ c * w₀ i + 1
      have hwc_pos : ∀ i, 0 < wc i := fun _ ↦ Nat.succ_pos _
      have hlocal_le : leeGlobalInvariant F ≤ leeLocalInvariant (pointOfLastCoord g) F :=
        csInf_le (leeGlobalSet_bddBelow F) ⟨⟨pointOfLastCoord g, hP⟩, rfl⟩
      have hratio_le : leeLocalInvariant (pointOfLastCoord g) F ≤
          (∑ i : Fin N, (wc i : ℝ)) /
            (weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) : ℝ) :=
        csInf_le (leeLocalSet_bddBelow _ F) ⟨g, wc, rfl, hwc_pos, rfl⟩
      have hwc_chain : ((N : ℝ) + 1) / (d : ℝ) ≤
          (∑ i : Fin N, (wc i : ℝ)) /
            (weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) : ℝ) :=
        hlee.trans (hlocal_le.trans hratio_le)
      have hmc_pos : (0 : ℝ) < (weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) : ℝ) :=
        Int.cast_pos.mpr (weightedMult_chartPolyAt_pos_of_mem hF hF0 hP hwc_pos)
      rw [div_le_div_iff₀ hd_pos hmc_pos] at hwc_chain
      have hmc_ge : (c : ℤ) * weightedMult w (chartPolyAt g F) ≤
          weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) := by
        obtain ⟨s, hs_coeff, hmc_eq⟩ := exists_coeff_ne_zero_weightedMult_eq
          (fun i ↦ (wc i : ℤ)) (chartPolyAt_ne_zero_of_isHomogeneous hF hF0 g)
        rw [hmc_eq]
        calc (c : ℤ) * weightedMult w (chartPolyAt g F)
            ≤ (c : ℤ) * ∑ i : Fin N, (s i : ℤ) * w i :=
              mul_le_mul_of_nonneg_left (weightedMult_le_of_coeff_ne_zero w hs_coeff)
                (Nat.cast_nonneg c)
          _ ≤ ∑ i : Fin N, (s i : ℤ) * (wc i : ℤ) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
              simp only [wc, Nat.cast_add, Nat.cast_mul, hw₀_cast, Nat.cast_one]
              nlinarith [show (0 : ℤ) ≤ (s i : ℤ) from Nat.cast_nonneg _]
      have hmc_ge_real : (c : ℝ) * (weightedMult w (chartPolyAt g F) : ℝ) ≤
          (weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) : ℝ) := by exact_mod_cast hmc_ge
      have hsum_wc : ∑ i : Fin N, (wc i : ℝ) = (c : ℝ) * (∑ i : Fin N, (w i : ℝ)) + (N : ℝ) := by
        simp only [wc, Nat.cast_add, Nat.cast_mul, hw₀_real, Nat.cast_one, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      rw [hsum_wc] at hwc_chain
      have hmul_mc : ((N : ℝ) + 1) * ((c : ℝ) * (weightedMult w (chartPolyAt g F) : ℝ)) ≤
          ((N : ℝ) + 1) * (weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) : ℝ) :=
        mul_le_mul_of_nonneg_left hmc_ge_real (by positivity)
      ring_nf at hwc_chain hmul_mc
      linarith
    · have hnotMem :=
        alphaDeg_ge_of_notMem_projectiveZeroSet (by omega) hF hF0 g hP α hα hmono hsum
      exact hnotMem.2.le.trans hnotMem.1

/-- **Proposition 5.1 (`\label{HM weights}`, stability)**: for `1 ≤ N`, `2 ≤ d`, and a nonzero
homogeneous polynomial `F` of degree `d` over an algebraically closed field `k`, `F` is GIT
stable under $\mathrm{SL}_{N+1}(k)$ if and only if $I(\mathbb{P}^N_k, H) > \frac{N+1}{d}$. -/
theorem isGITStable_iff_leeGlobalInvariant_gt {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    IsGITStable d F ↔ ((N : ℝ) + 1) / (d : ℝ) < leeGlobalInvariant F := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  constructor
  · intro hst
    classical
    let U : Finset (Finset (Fin N →₀ ℕ)) := (univMonomials N d).powerset
    let valid : Finset (Finset (Fin N →₀ ℕ)) :=
      U.filter fun S ↦ ∃ (hS : S.Nonempty),
        (∀ s ∈ S, 1 ≤ s.degree ∧ s.degree ≤ d) ∧
        ∀ u : Fin N → ℕ, u ≠ 0 →
          ((N : ℤ) + 1) * (S.inf' hS fun s ↦ ∑ i : Fin N, (s i : ℤ) * (u i : ℤ)) <
            (d : ℤ) * ∑ i : Fin N, (u i : ℤ)
    have hvalid_mem : ∀ (P : F.projectiveZeroSet k) (g : GL (Fin (N + 1)) k),
        pointOfLastCoord g = P.1 → (chartPolyAt g F).support ∈ valid := by
      intro P g hgP
      have hf_ne : chartPolyAt g F ≠ 0 := chartPolyAt_ne_zero_of_isHomogeneous hF hF0 g
      have hS_ne : (chartPolyAt g F).support.Nonempty := MvPolynomial.support_nonempty.mpr hf_ne
      have hmult0 : multiplicityAt F (pointOfLastCoord g) ≠ 0 :=
        mt (multiplicityAt_eq_zero_iff_notMem hF hF0 _).mp (not_not.mpr (hgP ▸ P.2))
      rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl] at hmult0
      have hc0 : (chartPolyAt g F).coeff 0 = 0 := by
        by_contra hne
        exact hmult0 ((polyOrderAtZero_eq_zero_iff _).mpr (Or.inr hne))
      have hS_deg : ∀ s ∈ (chartPolyAt g F).support, 1 ≤ s.degree ∧ s.degree ≤ d := by
        intro s hs
        refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          have hs0 : s = 0 := by
            ext i
            rw [Finsupp.degree_eq_sum] at hlt
            have hi0 : s i = 0 := Nat.eq_zero_of_le_zero
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
                (by omega))
            simp [hi0]
          rw [hs0] at hs
          exact MvPolynomial.mem_support_iff.mp hs hc0
        · exact (MvPolynomial.le_totalDegree hs).trans
            (totalDegree_chartPolyAt_le_of_isHomogeneous hF g)
      have hS_U : (chartPolyAt g F).support ∈ U :=
        Finset.mem_powerset.mpr fun s hs ↦ mem_univMonomials_of_degree_le (hS_deg s hs).2
      refine Finset.mem_filter.mpr ⟨hS_U, hS_ne, hS_deg, fun u hu ↦ ?_⟩
      let uZ : Fin N → ℤ := fun i ↦ (u i : ℤ)
      have huZ_ne : uZ ≠ 0 := fun h0 ↦ hu (funext fun i ↦ Nat.cast_eq_zero.mp (congrFun h0 i))
      have hpos := hst.forall_alphaDeg_pos g (alphaOfAffineWeights uZ)
        (alphaOfAffineWeights_ne_zero huZ_ne) (sum_alphaOfAffineWeights uZ)
      rw [alphaDeg_alphaOfAffineWeights hF hF0 g uZ] at hpos
      have hwm_eq : weightedMult uZ (chartPolyAt g F) =
          (chartPolyAt g F).support.inf' hS_ne fun s ↦ ∑ i : Fin N, (s i : ℤ) * (u i : ℤ) := by
        obtain ⟨s, hs, hseq⟩ := exists_coeff_ne_zero_weightedMult_eq uZ hf_ne
        refine le_antisymm ?_ ?_
        · rw [Finset.le_inf'_iff]; intro s' hs'
          exact weightedMult_le_of_coeff_ne_zero uZ (MvPolynomial.mem_support_iff.mp hs')
        · rw [hseq]
          exact Finset.inf'_le (fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℤ) * (u i : ℤ))
            (MvPolynomial.mem_support_iff.mpr hs)
      rw [← hwm_eq]; linarith
    have hvalid_ne : valid.Nonempty := by
      obtain ⟨P₀, hP₀⟩ := projectiveZeroSet_nonempty_of_isAlgClosed hN (by omega) hF
      obtain ⟨g₀, hg₀⟩ := exists_gl_pointOfLastCoord_eq P₀
      exact ⟨(chartPolyAt g₀ F).support, hvalid_mem ⟨P₀, hP₀⟩ g₀ hg₀⟩
    let gapOf : Finset (Fin N →₀ ℕ) → ℝ := fun S ↦
      if h : S ∈ valid then
        Classical.choose (exists_uniform_gap_of_support hN (by omega) S
          (Finset.mem_filter.mp h).2.choose
          (Finset.mem_filter.mp h).2.choose_spec.1
          (Finset.mem_filter.mp h).2.choose_spec.2)
      else 1
    have hgapOf_pos : ∀ S ∈ valid, 0 < gapOf S := by
      intro S hS
      simp only [gapOf, dite_eq_left hS]
      exact (Classical.choose_spec (exists_uniform_gap_of_support hN (by omega) S
        (Finset.mem_filter.mp hS).2.choose
        (Finset.mem_filter.mp hS).2.choose_spec.1
        (Finset.mem_filter.mp hS).2.choose_spec.2)).1
    let ε : ℝ := valid.inf' hvalid_ne gapOf
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]; exact hgapOf_pos
    have hne_zero : (F.projectiveZeroSet k).Nonempty :=
      projectiveZeroSet_nonempty_of_isAlgClosed hN (by omega) hF
    have hne_range : (Set.range fun P : F.projectiveZeroSet k ↦ leeLocalInvariant P.1 F).Nonempty :=
      ⟨leeLocalInvariant hne_zero.some F, ⟨⟨hne_zero.some, hne_zero.some_mem⟩, rfl⟩⟩
    have hglob_ge : ((N : ℝ) + 1) / (d : ℝ) + ε ≤ leeGlobalInvariant F := by
      refine le_csInf hne_range ?_
      rintro _ ⟨P, rfl⟩
      refine le_csInf (leeLocalSet_nonempty P.1 F) ?_
      rintro _ ⟨g, w, hgP, hw, rfl⟩
      have hS_val := hvalid_mem P g hgP
      have hspec := (Classical.choose_spec (exists_uniform_gap_of_support hN (by omega)
        (chartPolyAt g F).support
        (Finset.mem_filter.mp hS_val).2.choose
        (Finset.mem_filter.mp hS_val).2.choose_spec.1
        (Finset.mem_filter.mp hS_val).2.choose_spec.2)).2 w hw
      have hε_le : ε ≤ gapOf (chartPolyAt g F).support := Finset.inf'_le _ hS_val
      simp only [gapOf, dite_eq_left hS_val] at hε_le
      have hf_ne : chartPolyAt g F ≠ 0 := chartPolyAt_ne_zero_of_isHomogeneous hF hF0 g
      have hS_ne : (chartPolyAt g F).support.Nonempty := MvPolynomial.support_nonempty.mpr hf_ne
      have hwm_eq : Int.cast (R := ℝ) (weightedMult (fun i ↦ (w i : ℤ)) (chartPolyAt g F)) =
          (chartPolyAt g F).support.inf' hS_ne fun s : Fin N →₀ ℕ ↦
            ∑ i : Fin N, (s i : ℝ) * (w i : ℝ) := by
        obtain ⟨s, hs, hseq⟩ := exists_coeff_ne_zero_weightedMult_eq (fun i ↦ (w i : ℤ)) hf_ne
        refine le_antisymm ?_ ?_
        · rw [Finset.le_inf'_iff]; intro s' hs'
          have hle := weightedMult_le_of_coeff_ne_zero (fun i ↦ (w i : ℤ))
            (MvPolynomial.mem_support_iff.mp hs')
          have hle_real : Int.cast (R := ℝ) (weightedMult (fun i ↦ (w i : ℤ)) (chartPolyAt g F)) ≤
              Int.cast (R := ℝ) (∑ i : Fin N, (s' i : ℤ) * (w i : ℤ)) :=
            (Int.cast_le (R := ℝ)).mpr hle
          push_cast at hle_real
          exact hle_real
        · rw [hseq]
          push_cast
          exact Finset.inf'_le (fun s : Fin N →₀ ℕ ↦ ∑ i : Fin N, (s i : ℝ) * (w i : ℝ))
            (MvPolynomial.mem_support_iff.mpr hs)
      rw [hwm_eq]
      linarith
    linarith
  · intro hlee
    rw [isGITStable_iff_forall_monotone_alphaDeg_pos hF hF0]
    intro g α hmono hα hsum
    by_cases hP : pointOfLastCoord g ∈ F.projectiveZeroSet k
    · by_contra hle; push Not at hle
      let w : Fin N → ℤ := fun i ↦ α (Fin.last N) - α i.castSucc
      have hw_nn : ∀ i : Fin N, 0 ≤ w i := fun i ↦
        sub_nonneg.mpr (hmono (Fin.le_last i.castSucc))
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hall_eq : ∀ j : Fin (N + 1), α j = α (Fin.last N) := by
          intro j
          refine Fin.lastCases rfl (fun i ↦ ?_) j
          have hi := congrFun hw0 i
          simp only [w, Pi.zero_apply] at hi
          linarith
        have hsum_last : ((N : ℤ) + 1) * α (Fin.last N) = 0 := by
          calc ((N : ℤ) + 1) * α (Fin.last N)
              = ∑ j : Fin (N + 1), α (Fin.last N) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            _ = ∑ j : Fin (N + 1), α j := Finset.sum_congr rfl fun j _ ↦ (hall_eq j).symm
            _ = 0 := hsum
        have hlast0 : α (Fin.last N) = 0 := (mul_eq_zero.mp hsum_last).resolve_left (by positivity)
        exact hα (funext fun j ↦ (hall_eq j).trans hlast0)
      have hw_sum_pos : 0 < ∑ i : Fin N, w i := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
        have hi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw_nn i₀) (Ne.symm hi₀)
        exact Finset.sum_pos' (fun i _ ↦ hw_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
      have hbridge := mul_alphaDeg_eq_sub_weightedMult hF hF0 g α hsum
      have hwm_ge : (d : ℤ) * (∑ i : Fin N, w i) ≤
          ((N : ℤ) + 1) * weightedMult w (chartPolyAt g F) := by
        have h1 : ((N : ℤ) + 1) *
            alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
        change ((N : ℤ) + 1) * _ = (d : ℤ) * (∑ i : Fin N, w i) -
          ((N : ℤ) + 1) * weightedMult w (chartPolyAt g F) at hbridge
        linarith
      have hwm_pos : 0 < weightedMult w (chartPolyAt g F) := by
        have hprod_pos : (0 : ℤ) < (d : ℤ) * (∑ i : Fin N, w i) :=
          mul_pos (by positivity) hw_sum_pos
        nlinarith [show (0 : ℤ) < (N : ℤ) + 1 by positivity]
      have hratio_w : (∑ i : Fin N, (w i : ℝ)) / (weightedMult w (chartPolyAt g F) : ℝ) ≤
          ((N : ℝ) + 1) / (d : ℝ) := by
        have hreal : ((d : ℤ) * (∑ i : Fin N, w i) : ℝ) ≤
            (((N : ℤ) + 1) * weightedMult w (chartPolyAt g F) : ℝ) := by exact_mod_cast hwm_ge
        push_cast at hreal
        rw [div_le_div_iff₀ (Int.cast_pos.mpr hwm_pos) hd_pos]
        linarith
      set ε : ℝ := leeGlobalInvariant F - ((N : ℝ) + 1) / (d : ℝ)
      have hε_pos : 0 < ε := sub_pos.mpr hlee
      obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) / (ε * (weightedMult w (chartPolyAt g F) : ℝ)))
      let c : ℕ := K + 1
      have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
      let w₀ : Fin N → ℕ := fun i ↦ (w i).toNat
      have hw₀_cast : ∀ i : Fin N, (w₀ i : ℤ) = w i := fun i ↦ Int.toNat_of_nonneg (hw_nn i)
      have hw₀_real : ∀ i : Fin N, (w₀ i : ℝ) = (w i : ℝ) := fun i ↦ by
        exact_mod_cast hw₀_cast i
      let wc : Fin N → ℕ := fun i ↦ c * w₀ i + 1
      have hwc_pos : ∀ i, 0 < wc i := fun _ ↦ Nat.succ_pos _
      have hmc_ge : (c : ℤ) * weightedMult w (chartPolyAt g F) ≤
          weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) := by
        obtain ⟨s, hs_coeff, hmc_eq⟩ := exists_coeff_ne_zero_weightedMult_eq
          (fun i ↦ (wc i : ℤ)) (chartPolyAt_ne_zero_of_isHomogeneous hF hF0 g)
        rw [hmc_eq]
        calc (c : ℤ) * weightedMult w (chartPolyAt g F)
            ≤ (c : ℤ) * ∑ i : Fin N, (s i : ℤ) * w i :=
              mul_le_mul_of_nonneg_left (weightedMult_le_of_coeff_ne_zero w hs_coeff)
                (Nat.cast_nonneg c)
          _ ≤ ∑ i : Fin N, (s i : ℤ) * (wc i : ℤ) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
              simp only [wc, Nat.cast_add, Nat.cast_mul, hw₀_cast, Nat.cast_one]
              nlinarith [show (0 : ℤ) ≤ (s i : ℤ) from Nat.cast_nonneg _]
      have hmc_ge_real : (c : ℝ) * (weightedMult w (chartPolyAt g F) : ℝ) ≤
          (weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) : ℝ) := by exact_mod_cast hmc_ge
      have hsum_wc : ∑ i : Fin N, (wc i : ℝ) = (c : ℝ) * (∑ i : Fin N, (w i : ℝ)) + (N : ℝ) := by
        simp only [wc, Nat.cast_add, Nat.cast_mul, hw₀_real, Nat.cast_one, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      have hlocal_le : leeGlobalInvariant F ≤ leeLocalInvariant (pointOfLastCoord g) F :=
        csInf_le (leeGlobalSet_bddBelow F) ⟨⟨pointOfLastCoord g, hP⟩, rfl⟩
      have hratio_le : leeLocalInvariant (pointOfLastCoord g) F ≤
          (∑ i : Fin N, (wc i : ℝ)) /
            (weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) : ℝ) :=
        csInf_le (leeLocalSet_bddBelow _ F) ⟨g, wc, rfl, hwc_pos, rfl⟩
      have hwm_real_pos : (0 : ℝ) < (weightedMult w (chartPolyAt g F) : ℝ) :=
        Int.cast_pos.mpr hwm_pos
      have hupper : (∑ i : Fin N, (wc i : ℝ)) /
          (weightedMult (fun i ↦ (wc i : ℤ)) (chartPolyAt g F) : ℝ) ≤
          ((c : ℝ) * (∑ i : Fin N, (w i : ℝ)) + (N : ℝ)) /
            ((c : ℝ) * (weightedMult w (chartPolyAt g F) : ℝ)) := by
        rw [hsum_wc]
        exact div_le_div_of_nonneg_left
          (by nlinarith [show (0 : ℝ) ≤ ∑ i : Fin N, (w i : ℝ) from
            Finset.sum_nonneg fun i _ ↦ Int.cast_nonneg (hw_nn i)])
          (mul_pos hc_pos hwm_real_pos) hmc_ge_real
      have hsplit : ((c : ℝ) * (∑ i : Fin N, (w i : ℝ)) + (N : ℝ)) /
          ((c : ℝ) * (weightedMult w (chartPolyAt g F) : ℝ)) =
          (∑ i : Fin N, (w i : ℝ)) / (weightedMult w (chartPolyAt g F) : ℝ) +
            (N : ℝ) / ((c : ℝ) * (weightedMult w (chartPolyAt g F) : ℝ)) := by
        field_simp [hc_pos.ne', hwm_real_pos.ne']
      have herr_lt : (N : ℝ) / ((c : ℝ) * (weightedMult w (chartPolyAt g F) : ℝ)) < ε := by
        rw [div_lt_iff₀ (mul_pos hc_pos hwm_real_pos)]
        have h1 := (div_lt_iff₀ (mul_pos hε_pos hwm_real_pos)).mp hK
        have hc_gt : (K : ℝ) < (c : ℝ) := by simp [c]
        nlinarith [mul_pos hε_pos hwm_real_pos]
      have htot := hlocal_le.trans (hratio_le.trans hupper)
      rw [hsplit] at htot
      linarith
    · have hnot := alphaDeg_ge_of_notMem_projectiveZeroSet (by omega) hF hF0 g hP α hα hmono hsum
      exact lt_of_lt_of_le hnot.2 hnot.1

end LeeCriterion

/-! ### 4. Numerical Comparisons Between Theorem 1.1 and Lee's Criterion (Section 5.4) -/

section NumericalComparisons

/-- Because the log canonical threshold of a nonempty effective Cartier divisor satisfies
$\mathrm{lct}_P \le 1$, Lee's semistability inequality $\mathrm{lct}_P \ge \frac{N+1}{d}$ forces
$d \ge N + 1$ (`main.tex:1242, 1269, 1316`). -/
theorem lee_criterion_forces_deg_ge_succ {N d : ℕ} {lct : ℝ}
    (hd : 1 ≤ d) (hlct_le : lct ≤ 1) (hcrit : ((N : ℝ) + 1) / (d : ℝ) ≤ lct) :
    N + 1 ≤ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1 : (N : ℝ) + 1 ≤ (d : ℝ) := by
    have hmul := (div_le_iff₀ hd_pos).mp hcrit
    nlinarith
  exact_mod_cast h1

/-- Strict version of `lee_criterion_forces_deg_ge_succ`: if $\mathrm{lct}_P \le 1$ and
$\mathrm{lct}_P > \frac{N+1}{d}$, then $d > N + 1$ (`main.tex:1269`). -/
theorem lee_criterion_strict_forces_deg_gt_succ {N d : ℕ} {lct : ℝ}
    (hd : 1 ≤ d) (hlct_le : lct ≤ 1) (hcrit : ((N : ℝ) + 1) / (d : ℝ) < lct) :
    N + 1 < d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1 : (N : ℝ) + 1 < (d : ℝ) := by
    have hmul := (div_lt_iff₀ hd_pos).mp hcrit
    nlinarith
  exact_mod_cast h1

/-- Degree thresholds for generic projections of smooth surfaces into $\mathbb{P}^3_k$
($N = 3$, `main.tex:1339-1359`): for $s \in \{0, 1\}$, both $\delta \cdot \min(4, s + 3)$ with
$\delta = 2$ and $(\delta - 1) \cdot \min(4, s + 3)$ with $\delta = 3$ give $d \ge 8$ when $s = 1$
(and $d \ge 6$ when $s = 0$), while Variant 4.2.1 ($\delta = 2$, $s' = 0$) gives $d \ge 6$, all
strictly stronger than Lee's $d \ge 4$. -/
theorem surface_projection_p3_bounds :
    (∀ s ∈ ({0, 1} : Finset ℕ),
      2 * min (3 + 1) (s + 3) = (3 - 1) * min (3 + 1) (s + 3)) ∧
    2 * min (3 + 1) (1 + 3) = 8 ∧
    (3 - 1) * min (3 + 1) (1 + 3) = 8 ∧
    2 * min (3 + 1) (0 + 3) = 6 ∧
    4 < 6 ∧ 6 < 8 := by
  decide

/-- Equivalence of Lee's log-canonical-threshold bound $\min(1, N / \delta) \ge (N + 1) / d$ with
the integer inequalities $d \ge N + 1$ and $N d \ge (N + 1) \delta$ (`main.tex:1371`). -/
theorem lee_semiHomogeneous_bound_iff {N δ d : ℕ} (hδ : 1 ≤ δ) (hd : 1 ≤ d) :
    ((N : ℝ) + 1) / (d : ℝ) ≤ min (1 : ℝ) ((N : ℝ) / (δ : ℝ)) ↔
      N + 1 ≤ d ∧ (N + 1) * δ ≤ N * d := by
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [le_min_iff, div_le_one hd_pos, div_le_div_iff₀ hd_pos hδ_pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Mutual incomparability of Lee's condition ($d \ge N + 1$ and $N d \ge (N + 1)\delta$) and
Mordant's condition ($d \ge 3(\delta - 1)$ for $N \ge 2$) on hypersurfaces with isolated
semi-homogeneous singularities of maximal multiplicity $\delta \ge 2$ (`main.tex:1371-1380`):
$(N, \delta, d) = (3, 2, 3)$ satisfies Mordant's bound but fails Lee's, while
$(N, \delta, d) = (2, 4, 6)$ satisfies Lee's bound but fails Mordant's. -/
theorem isolated_semihomogeneous_incomparability :
    (∃ N δ d : ℕ, 2 ≤ N ∧ 2 ≤ δ ∧ 3 * (δ - 1) ≤ d ∧
      ¬ (N + 1 ≤ d ∧ (N + 1) * δ ≤ N * d)) ∧
    (∃ N δ d : ℕ, 2 ≤ N ∧ 2 ≤ δ ∧ N + 1 ≤ d ∧ (N + 1) * δ ≤ N * d ∧
      ¬ (3 * (δ - 1) ≤ d)) := by
  exact ⟨⟨3, 2, 3, by omega⟩, ⟨2, 4, 6, by omega⟩⟩

end NumericalComparisons

end Papers.arxiv_2312_09774
