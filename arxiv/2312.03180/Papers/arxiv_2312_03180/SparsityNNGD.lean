module
/- Source paper attribution (adapted work):
Title: Image reconstructions using sparse dictionary representations and implicit, non-negative
mappings
Authors: Elizabeth Newman, Jack Michael Solomon, Matthias Chung
Source: arXiv:2312.03180 (v1), https://arxiv.org/abs/2312.03180
Copyright: Copyright (c) 2023 Elizabeth Newman, Jack Michael Solomon, Matthias Chung
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Optimization.Conic.MRNSD
public import Papers.arxiv_2312_03180.DictionaryModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sparsity-Promoting Non-Negative Mapping (spNNGD) and Implicit Reparameterizations

This module formalizes Section 3.2 ("Sparsity-Promoting Non-negative Mapping"), Figure 3's
comparative $2 \times 2$ toy problem, and Section 5's quadratic implicit mapping of *Image
reconstructions using sparse dictionary representations and implicit, non-negative mappings* by
Elizabeth Newman, Jack Michael Solomon, and Matthias Chung (`arXiv:2312.03180v1`):

1. **General pointwise non-negative reparameterizations**: `pointwiseMap`, `reparamNnlsObj`,
   exact chain-rule gradient formula `hasGradientAt_reparamNnlsObj`, and unconstrained-to-NNLS
   infimum equivalence `sInf_range_reparamNnlsObj_eq` for continuous surjective maps onto
   $\mathbb{R}_{\ge 0}$.
2. **The smooth sparsity-promoting non-negative mapping $w_{a,c}(z)$**:
   $w_{a,c}(z) = e^{a(z-c)} - a(z-c) - 1$ for $z > c$ and $0$ for $z \le c$ (`spNonnegMap`,
   `spNonnegMapDeriv`), proving non-negativity (`spNonnegMap_nonneg`), exact zero-set
   characterization $w_{a,c}(z) = 0 \iff z \le c$ (`spNonnegMap_eq_zero_iff`), shared zero
   pattern $w'_{a,c}(z) = 0 \iff w_{a,c}(z) = 0$
   (`spNonnegMapDeriv_eq_zero_iff_spNonnegMap_eq_zero`), continuous differentiability ($C^1$)
   everywhere (`hasDerivAt_spNonnegMap`, `continuous_spNonnegMapDeriv`, `contDiff_spNonnegMap`),
   monotonicity, quadratic lower growth, and surjectivity onto $[0, \infty)$ for $a > 0$.
3. **Algorithm 3 (`spNNGD`: Gradient Descent with Sparsity-Promoting Non-negative Mapping)**:
   vectorized mapping `spNonnegVec`, reparameterized objective `spNngdObj`, search direction
   `spNngdDir`, exact Fréchet gradient `hasGradientAt_spNngdObj`, guaranteed descent in $z$-space
   (`inner_spNngdDir_gradient`), unconstrained ray line search (`spNngdLineObj`,
   `IsSpNngdOptimalStep`, unconditional attainment
   `exists_isSpNngdOptimalStep_of_trivial_nonneg_ker` under trivial nonnegative kernel),
   step/trajectory operators (`spNngdStepSize`, `spNngdStep`, `spNngdIter`), monotone objective
   decrease (`antitone_spNngdObj_spNngdIter`), and **support permanence**
   (`spNngdStep_apply_eq_of_spNonnegVec_eq_zero`,
   `spNngdIter_apply_eq_of_spNonnegVec_eq_zero`, `antitone_nnzVec_spNonnegVec_spNngdIter`): once
   $(w_{a,c}(z))_k = 0$, the search direction coordinate vanishes and $z_k$ remains frozen at
   zero output throughout all subsequent iterations.
4. **Concrete $2 \times 2$ toy witness and quadratic implicit mapping**: exact unconstrained
   minimizer $x^* = (-1/5, 6/5)$ and constrained NNLS minimizer $\hat{x} = (0, 94/85)$ for Figure 3,
   exact attainability of $\hat{x}$ in the range of $w_{1,0}$ (in contrast to $e^z$), and the
   implicit quadratic mapping $x = z^2$ (`quadImplicitMap`, `hasGradientAt_quadImplicitObj`).

## Main declarations

- General reparameterizations: `Papers.arxiv_2312_03180.pointwiseMap`,
  `Papers.arxiv_2312_03180.reparamNnlsObj`,
  `Papers.arxiv_2312_03180.hasGradientAt_reparamNnlsObj`,
  `Papers.arxiv_2312_03180.sInf_range_reparamNnlsObj_eq`.
- Scalar sparsity-promoting mapping $w_{a,c}$: `Papers.arxiv_2312_03180.spNonnegMap`,
  `Papers.arxiv_2312_03180.spNonnegMapDeriv`,
  `Papers.arxiv_2312_03180.spNonnegMap_nonneg`,
  `Papers.arxiv_2312_03180.spNonnegMap_eq_zero_iff`,
  `Papers.arxiv_2312_03180.spNonnegMap_pos_iff`,
  `Papers.arxiv_2312_03180.spNonnegMapDeriv_eq_zero_iff_spNonnegMap_eq_zero`,
  `Papers.arxiv_2312_03180.hasDerivAt_spNonnegMap`,
  `Papers.arxiv_2312_03180.continuous_spNonnegMapDeriv`,
  `Papers.arxiv_2312_03180.contDiff_spNonnegMap`,
  `Papers.arxiv_2312_03180.range_spNonnegMap`.
- Algorithm 3 (`spNNGD`) & support permanence: `Papers.arxiv_2312_03180.spNonnegVec`,
  `Papers.arxiv_2312_03180.spNngdObj`,
  `Papers.arxiv_2312_03180.sInf_range_spNngdObj_eq`,
  `Papers.arxiv_2312_03180.spNngdDir`,
  `Papers.arxiv_2312_03180.hasGradientAt_spNngdObj`,
  `Papers.arxiv_2312_03180.gradient_spNngdObj`,
  `Papers.arxiv_2312_03180.inner_spNngdDir_gradient`,
  `Papers.arxiv_2312_03180.spNngdLineObj`,
  `Papers.arxiv_2312_03180.IsSpNngdOptimalStep`,
  `Papers.arxiv_2312_03180.exists_isSpNngdOptimalStep_of_trivial_nonneg_ker`,
  `Papers.arxiv_2312_03180.spNngdStepSize`, `Papers.arxiv_2312_03180.spNngdStep`,
  `Papers.arxiv_2312_03180.spNngdIter`,
  `Papers.arxiv_2312_03180.spNngdObj_spNngdStep_le`,
  `Papers.arxiv_2312_03180.antitone_spNngdObj_spNngdIter`,
  `Papers.arxiv_2312_03180.spNngdStep_apply_eq_of_spNonnegVec_eq_zero`,
  `Papers.arxiv_2312_03180.spNngdIter_apply_eq_of_spNonnegVec_eq_zero`,
  `Papers.arxiv_2312_03180.antitone_nnzVec_spNonnegVec_spNngdIter`.
- Figure 3 witness & quadratic mapping: `Papers.arxiv_2312_03180.fig3ToyA`,
  `Papers.arxiv_2312_03180.fig3ToyB`,
  `Papers.arxiv_2312_03180.fig3UnconstrainedMin`,
  `Papers.arxiv_2312_03180.fig3ConstrainedMin`,
  `Papers.arxiv_2312_03180.fig3UnconstrainedMin_solves`,
  `Papers.arxiv_2312_03180.fig3ConstrainedMin_isPrimalOptimal`,
  `Papers.arxiv_2312_03180.fig3ConstrainedMin_mem_range_spNonnegVec`,
  `Papers.arxiv_2312_03180.quadImplicitMap`,
  `Papers.arxiv_2312_03180.hasGradientAt_quadImplicitObj`.

## Source correspondence

- Section 3.2 (lines 253–258): `pointwiseMap`, `reparamNnlsObj`, `hasGradientAt_reparamNnlsObj`,
  `sInf_range_reparamNnlsObj_eq`.
- Section 3.2 (lines 259–266): `spNonnegMap`, `spNonnegMapDeriv`,
  `spNonnegMap_nonneg`, `spNonnegMap_eq_zero_iff`, `spNonnegMap_pos_iff`,
  `hasDerivAt_spNonnegMap`, `continuous_spNonnegMapDeriv`, `contDiff_spNonnegMap`,
  `range_spNonnegMap`.
- Section 3.2 (Figure 3, lines 267–288): `fig3ToyA`, `fig3ToyB`,
  `fig3UnconstrainedMin`, `fig3ConstrainedMin`, `fig3UnconstrainedMin_solves`,
  `fig3ConstrainedMin_isPrimalOptimal`, `fig3ConstrainedMin_mem_range_spNonnegVec`.
- Section 3.2 (Algorithm 3, lines 290–307): `spNonnegVec`, `spNngdObj`,
  `sInf_range_spNngdObj_eq`, `spNngdDir`, `hasGradientAt_spNngdObj`, `gradient_spNngdObj`,
  `inner_spNngdDir_gradient`, `spNngdLineObj`, `IsSpNngdOptimalStep`,
  `exists_isSpNngdOptimalStep_of_trivial_nonneg_ker`, `spNngdStepSize`, `spNngdStep`,
  `spNngdIter`, `spNngdObj_spNngdStep_le`, `antitone_spNngdObj_spNngdIter`,
  `spNngdStep_apply_eq_of_spNonnegVec_eq_zero`,
  `spNngdIter_apply_eq_of_spNonnegVec_eq_zero`,
  `antitone_nnzVec_spNonnegVec_spNngdIter`.
- Section 5 (line 967): `quadImplicitMap`, `hasGradientAt_quadImplicitObj`.

## Formalization Notes

None.
-/

public section

open scoped Gradient Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03180

/-! ### 1. General pointwise non-negative reparameterizations -/

section GeneralPointwiseMap

variable {m K : Type*}

/-- Coordinatewise application `z ↦ (φ (z_k))_k` of a scalar map `φ : ℝ → ℝ` on
`EuclideanSpace ℝ K`. -/
def pointwiseMap (φ : ℝ → ℝ) (z : EuclideanSpace ℝ K) : EuclideanSpace ℝ K :=
  WithLp.toLp 2 (fun k ↦ φ (z.ofLp k))

lemma pointwiseMap_def (φ : ℝ → ℝ) (z : EuclideanSpace ℝ K) :
    pointwiseMap φ z = WithLp.toLp 2 (fun k ↦ φ (z.ofLp k)) := by rfl

@[simp, grind =]
lemma pointwiseMap_apply (φ : ℝ → ℝ) (z : EuclideanSpace ℝ K) (k : K) :
    (pointwiseMap φ z).ofLp k = φ (z.ofLp k) := by rfl

/-- If `φ` maps `ℝ` into `[0, ∞)`, then `pointwiseMap φ z` belongs to the nonnegative orthant
`ProperCone.nonnegOrthant K`. -/
theorem pointwiseMap_mem_nonnegOrthant {φ : ℝ → ℝ} (hφ : ∀ t : ℝ, 0 ≤ φ t)
    (z : EuclideanSpace ℝ K) :
    pointwiseMap φ z ∈ ProperCone.nonnegOrthant K :=
  fun k ↦ hφ (z.ofLp k)

/-- Unconstrained NNLS objective `z ↦ (1/2) ‖A (pointwiseMap φ z) - b‖₂²` reparameterized by
a scalar map `φ : ℝ → ℝ`. -/
noncomputable def reparamNnlsObj [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ K) : ℝ :=
  NNLS.primalObj A b (pointwiseMap φ z)

lemma reparamNnlsObj_def [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ K) :
    reparamNnlsObj A b φ z = NNLS.primalObj A b (pointwiseMap φ z) := by rfl

lemma reparamNnlsObj_nonneg [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ K) :
    0 ≤ reparamNnlsObj A b φ z :=
  NNLS.primalObj_nonneg A b (pointwiseMap φ z)

/-- Exact Euclidean gradient chain rule for a coordinatewise reparameterized NNLS objective:
`∇_z (1/2 ‖A φ(z) - b‖₂²) = diag(φ'(z)) Aᵀ (A φ(z) - b)`. -/
theorem hasGradientAt_reparamNnlsObj [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) {φ : ℝ → ℝ} {φ' : K → ℝ} {z : EuclideanSpace ℝ K}
    (hφ : ∀ k : K, HasDerivAt φ (φ' k) (z.ofLp k)) :
    HasGradientAt (reparamNnlsObj A b φ)
      (WithLp.toLp 2 (fun k ↦ φ' k * (NNLS.primalGrad A b (pointwiseMap φ z)).ofLp k)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (NNLS.primalObj A b)
      (innerSL ℝ (NNLS.primalGrad A b (pointwiseMap φ z))) (pointwiseMap φ z) :=
    NNLS.hasFDerivAt_primalObj A b (pointwiseMap φ z)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : K ↦ ℝ)
  let projK : K → ((K → ℝ) →L[ℝ] ℝ) := fun k ↦ ContinuousLinearMap.proj k
  let dPi : (K → ℝ) →L[ℝ] (K → ℝ) :=
    ContinuousLinearMap.pi fun k : K ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (φ' k)).comp (projK k)
  have hpi : HasFDerivAt (fun (u : K → ℝ) (k : K) ↦ φ (u k)) dPi z.ofLp := by
    rw [hasFDerivAt_pi]
    intro k
    have hk : HasDerivAt φ (φ' k) (projK k z.ofLp) := hφ k
    exact hk.hasFDerivAt.comp z.ofLp (projK k).hasFDerivAt
  have hmap : HasFDerivAt (pointwiseMap φ)
      (e.symm.toContinuousLinearMap.comp (dPi.comp e.toContinuousLinearMap)) z :=
    e.symm.hasFDerivAt.comp z (hpi.comp z e.hasFDerivAt)
  refine (hf.comp z hmap).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoord :
      ((e.symm : (K → ℝ) →L[ℝ] EuclideanSpace ℝ K)
        (dPi ((e : EuclideanSpace ℝ K →L[ℝ] (K → ℝ)) h))).ofLp k =
        φ' k * h.ofLp k := by
    simp [e, dPi, projK, mul_comm]
  rw [hcoord, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  ring

/-- When `φ : ℝ → ℝ` maps onto `[0, ∞)`, the unconstrained infimum of `reparamNnlsObj A b φ`
coincides with the constrained NNLS infimum over `ProperCone.nonnegOrthant K`. -/
theorem sInf_range_reparamNnlsObj_eq [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) {φ : ℝ → ℝ} (hφ : Set.range φ = Set.Ici (0 : ℝ)) :
    sInf (Set.range (reparamNnlsObj A b φ)) =
      sInf (NNLS.primalObj A b '' (ProperCone.nonnegOrthant K : Set (EuclideanSpace ℝ K))) := by
  have hrange : Set.range (pointwiseMap (K := K) φ) =
      (ProperCone.nonnegOrthant K : Set (EuclideanSpace ℝ K)) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨z, rfl⟩ k
      have hk : φ (z.ofLp k) ∈ Set.Ici (0 : ℝ) := hφ ▸ Set.mem_range_self (z.ofLp k)
      exact hk
    · have hpre : ∀ k : K, ∃ t : ℝ, φ t = x.ofLp k := fun k ↦ by
        have hk : x.ofLp k ∈ Set.range φ := hφ.symm ▸ hx k
        exact hk
      choose z hz using hpre
      refine ⟨WithLp.toLp 2 z, ?_⟩
      ext k
      exact hz k
  have himg : Set.range (reparamNnlsObj A b φ) =
      NNLS.primalObj A b '' (ProperCone.nonnegOrthant K : Set (EuclideanSpace ℝ K)) := by
    rw [← hrange]
    ext y
    simp [reparamNnlsObj_def]
  rw [himg]

end GeneralPointwiseMap

/-! ### 2. Smooth sparsity-promoting non-negative mapping `w_{a,c}(z)` -/

section SparsityNonnegMap

/-- Smooth sparsity-promoting non-negative scalar mapping
`w_{a,c}(z) = exp(a * (z - c)) - a * (z - c) - 1` for `z > c` and `0` for `z ≤ c`. -/
noncomputable def spNonnegMap (a c z : ℝ) : ℝ :=
  if c < z then Real.exp (a * (z - c)) - a * (z - c) - 1 else 0

/-- Derivative `w'_{a,c}(z) = a * (exp(a * (z - c)) - 1)` for `z > c` and `0` for `z ≤ c`. -/
noncomputable def spNonnegMapDeriv (a c z : ℝ) : ℝ :=
  if c < z then a * (Real.exp (a * (z - c)) - 1) else 0

lemma spNonnegMap_def (a c z : ℝ) :
    spNonnegMap a c z = if c < z then Real.exp (a * (z - c)) - a * (z - c) - 1 else 0 := by rfl

lemma spNonnegMapDeriv_def (a c z : ℝ) :
    spNonnegMapDeriv a c z = if c < z then a * (Real.exp (a * (z - c)) - 1) else 0 := by rfl

lemma spNonnegMap_of_gt {a c z : ℝ} (hz : c < z) :
    spNonnegMap a c z = Real.exp (a * (z - c)) - a * (z - c) - 1 := by
  simp [spNonnegMap_def, hz]

lemma spNonnegMap_of_le {a c z : ℝ} (hz : z ≤ c) :
    spNonnegMap a c z = 0 := by
  simp [spNonnegMap_def, not_lt.mpr hz]

@[simp, grind =]
lemma spNonnegMap_self (a c : ℝ) : spNonnegMap a c c = 0 :=
  spNonnegMap_of_le le_rfl

lemma spNonnegMapDeriv_of_gt {a c z : ℝ} (hz : c < z) :
    spNonnegMapDeriv a c z = a * (Real.exp (a * (z - c)) - 1) := by
  simp [spNonnegMapDeriv_def, hz]

lemma spNonnegMapDeriv_of_le {a c z : ℝ} (hz : z ≤ c) :
    spNonnegMapDeriv a c z = 0 := by
  simp [spNonnegMapDeriv_def, not_lt.mpr hz]

@[simp, grind =]
lemma spNonnegMapDeriv_self (a c : ℝ) : spNonnegMapDeriv a c c = 0 :=
  spNonnegMapDeriv_of_le le_rfl

/-- `spNonnegMap a c z` is globally non-negative for all `a, c, z ∈ ℝ`. -/
theorem spNonnegMap_nonneg (a c z : ℝ) : 0 ≤ spNonnegMap a c z := by
  rw [spNonnegMap_def]
  split_ifs with hz
  · have h := Real.add_one_le_exp (a * (z - c))
    linarith
  · exact le_rfl

/-- For `a > 0`, `spNonnegMap a c z = 0` if and only if `z ≤ c`. -/
theorem spNonnegMap_eq_zero_iff {a c z : ℝ} (ha : 0 < a) :
    spNonnegMap a c z = 0 ↔ z ≤ c := by
  refine ⟨fun h0 ↦ ?_, fun hle ↦ spNonnegMap_of_le hle⟩
  by_contra hlt
  push Not at hlt
  rw [spNonnegMap_of_gt hlt] at h0
  have hu : a * (z - c) ≠ 0 := mul_ne_zero ha.ne' (sub_ne_zero.mpr hlt.ne')
  have h := Real.add_one_lt_exp hu
  linarith

/-- For `a > 0`, `spNonnegMap a c z > 0` if and only if `c < z`. -/
theorem spNonnegMap_pos_iff {a c z : ℝ} (ha : 0 < a) :
    0 < spNonnegMap a c z ↔ c < z := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hle
    push Not at hle
    rw [spNonnegMap_of_le hle] at hpos
    exact lt_irrefl 0 hpos
  · exact lt_of_le_of_ne (spNonnegMap_nonneg a c z)
      (Ne.symm (mt (spNonnegMap_eq_zero_iff ha).mp (not_le.mpr hlt)))

/-- For `a ≥ 0`, `spNonnegMapDeriv a c z` is non-negative everywhere. -/
theorem spNonnegMapDeriv_nonneg {a c z : ℝ} (ha : 0 ≤ a) :
    0 ≤ spNonnegMapDeriv a c z := by
  rw [spNonnegMapDeriv_def]
  split_ifs with hz
  · have hexp : 1 ≤ Real.exp (a * (z - c)) :=
      Real.one_le_exp (mul_nonneg ha (sub_nonneg.mpr hz.le))
    exact mul_nonneg ha (sub_nonneg.mpr hexp)
  · exact le_rfl

/-- For `a > 0`, `spNonnegMapDeriv a c z = 0` if and only if `z ≤ c`. -/
theorem spNonnegMapDeriv_eq_zero_iff {a c z : ℝ} (ha : 0 < a) :
    spNonnegMapDeriv a c z = 0 ↔ z ≤ c := by
  refine ⟨fun h0 ↦ ?_, fun hle ↦ spNonnegMapDeriv_of_le hle⟩
  by_contra hlt
  push Not at hlt
  rw [spNonnegMapDeriv_of_gt hlt, mul_eq_zero] at h0
  rcases h0 with rfl | hsub
  · exact lt_irrefl 0 ha
  · have hexp : 1 < Real.exp (a * (z - c)) :=
      Real.one_lt_exp_iff.mpr (mul_pos ha (sub_pos.mpr hlt))
    linarith

/-- Shared zero-pattern theorem: for `a > 0`, `w'_{a,c}(z) = 0` if and only if `w_{a,c}(z) = 0`. -/
theorem spNonnegMapDeriv_eq_zero_iff_spNonnegMap_eq_zero {a c z : ℝ} (ha : 0 < a) :
    spNonnegMapDeriv a c z = 0 ↔ spNonnegMap a c z = 0 := by
  rw [spNonnegMapDeriv_eq_zero_iff ha, spNonnegMap_eq_zero_iff ha]

/-- `spNonnegMap a c` is differentiable everywhere with derivative `spNonnegMapDeriv a c`. -/
theorem hasDerivAt_spNonnegMap (a c z : ℝ) :
    HasDerivAt (spNonnegMap a c) (spNonnegMapDeriv a c z) z := by
  rcases lt_trichotomy z c with hlt | rfl | hgt
  · rw [spNonnegMapDeriv_of_le hlt.le]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    exact spNonnegMap_of_le (le_of_lt ht)
  · have hsplit : (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
      rw [← nhdsWithin_union, Set.Iio_union_Ioi]
    rw [spNonnegMapDeriv_self, hasDerivAt_iff_tendsto_slope_zero, spNonnegMap_self, hsplit]
    refine Filter.Tendsto.sup ?_ ?_
    · have hev : (fun t : ℝ ↦ t⁻¹ • (spNonnegMap a z (z + t) - 0)) =ᶠ[𝓝[<] 0] 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hle : z + t ≤ z := by linarith [show t < 0 from ht]
        simp [spNonnegMap_of_le hle]
      exact tendsto_const_nhds.congr' hev.symm
    · by_cases ha : a = 0
      · subst ha
        have hev : (fun t : ℝ ↦ t⁻¹ • (spNonnegMap 0 z (z + t) - 0)) =ᶠ[𝓝[>] 0] 0 := by
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [spNonnegMap_def]
        exact tendsto_const_nhds.congr' hev.symm
      · have hexp_lim :
            Filter.Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
          have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
          simpa [smul_eq_mul, div_eq_inv_mul] using hd
        have hlin : Filter.Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hmul : Filter.Tendsto (fun t : ℝ ↦ a * t) (𝓝 0) (𝓝 0) := by
              simpa only [id_eq, mul_zero] using
                (tendsto_const_nhds (x := a)).mul (continuous_id.tendsto 0)
            exact hmul.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact mul_ne_zero ha (ne_of_gt ht)
        have hcomp : Filter.Tendsto (fun t : ℝ ↦ a * ((Real.exp (a * t) - 1) / (a * t) - 1))
            (𝓝[>] 0) (𝓝 0) := by
          have hsub := (hexp_lim.comp hlin).sub_const (1 : ℝ)
          simpa using hsub.const_mul a
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hgt' : z < z + t := by linarith [show 0 < t from ht]
        rw [spNonnegMap_of_gt hgt']
        simp only [add_sub_cancel_left, sub_zero, smul_eq_mul]
        field_simp [ha, ne_of_gt ht]
        ring
  · rw [spNonnegMapDeriv_of_gt hgt]
    have hlin : HasDerivAt (fun t : ℝ ↦ a * (t - c)) a z := by
      simpa using ((hasDerivAt_id z).sub_const c).const_mul a
    have hg : HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t - c)) - a * (t - c) - 1)
        (a * (Real.exp (a * (z - c)) - 1)) z := by
      convert (hlin.exp.sub hlin).sub_const 1 using 1
      ring
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    exact spNonnegMap_of_gt ht

/-- `spNonnegMapDeriv a c` is continuous everywhere on `ℝ`. -/
theorem continuous_spNonnegMapDeriv (a c : ℝ) : Continuous (spNonnegMapDeriv a c) := by
  have h1 : Continuous (fun z : ℝ ↦ a * (Real.exp (a * (z - c)) - 1)) :=
    continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).sub continuous_const)
  refine Continuous.if (fun z hz ↦ ?_) h1 continuous_const
  rw [show ({x : ℝ | c < x} : Set ℝ) = Set.Ioi c from rfl, frontier_Ioi,
    Set.mem_singleton_iff] at hz
  subst hz
  simp

/-- `spNonnegMap a c` is continuously differentiable (`ContDiff ℝ 1`) on `ℝ`. -/
theorem contDiff_spNonnegMap (a c : ℝ) : ContDiff ℝ 1 (spNonnegMap a c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_spNonnegMap a c z).differentiableAt, ?_⟩
  have hderiv : deriv (spNonnegMap a c) = spNonnegMapDeriv a c := by
    ext z
    exact (hasDerivAt_spNonnegMap a c z).deriv
  rw [hderiv]
  exact continuous_spNonnegMapDeriv a c

/-- `spNonnegMap a c` is continuous everywhere on `ℝ`. -/
theorem continuous_spNonnegMap (a c : ℝ) : Continuous (spNonnegMap a c) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_spNonnegMap a c z).continuousAt

/-- For `a ≥ 0`, `spNonnegMap a c` is monotone nondecreasing on `ℝ`. -/
theorem monotone_spNonnegMap {a c : ℝ} (ha : 0 ≤ a) : Monotone (spNonnegMap a c) :=
  monotone_of_deriv_nonneg (fun z ↦ (hasDerivAt_spNonnegMap a c z).differentiableAt) fun z ↦ by
    rw [(hasDerivAt_spNonnegMap a c z).deriv]
    exact spNonnegMapDeriv_nonneg ha

/-- Quadratic lower bound `a ^ 2 * (z - c) ^ 2 / 4 ≤ spNonnegMap a c z` for `a ≥ 0` and `z ≥ c`. -/
theorem quad_le_spNonnegMap {a c z : ℝ} (ha : 0 ≤ a) (hz : c ≤ z) :
    a ^ 2 * (z - c) ^ 2 / 4 ≤ spNonnegMap a c z := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp
  · rw [spNonnegMap_of_gt hlt]
    set u := a * (z - c)
    have hu_nonneg : 0 ≤ u := mul_nonneg ha (sub_nonneg.mpr hz)
    have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
    have hnonneg : 0 ≤ u / 2 + 1 := by linarith
    have hsq : (u / 2 + 1) ^ 2 ≤ Real.exp u := by
      calc
        (u / 2 + 1) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by nlinarith
        _ = Real.exp (2 * (u / 2)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp u := by ring_nf
    have hquad : u ^ 2 / 4 ≤ Real.exp u - u - 1 := by nlinarith
    calc
      a ^ 2 * (z - c) ^ 2 / 4 = u ^ 2 / 4 := by simp [u]; ring
      _ ≤ Real.exp u - u - 1 := hquad

/-- For `a > 0`, the image of `ℝ` under `spNonnegMap a c` is the entire nonnegative half-line
`Set.Ici 0`. -/
theorem range_spNonnegMap {a c : ℝ} (ha : 0 < a) :
    Set.range (spNonnegMap a c) = Set.Ici (0 : ℝ) := by
  ext y
  simp only [Set.mem_range, Set.mem_Ici]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    exact spNonnegMap_nonneg a c z
  · let zHi := c + (2 * Real.sqrt y + 1) / a
    have hle : c ≤ zHi := by
      have : 0 ≤ (2 * Real.sqrt y + 1) / a := by positivity
      linarith
    have hy_le : y ≤ spNonnegMap a c zHi := by
      have hq := quad_le_spNonnegMap ha.le hle
      have hdiff : zHi - c = (2 * Real.sqrt y + 1) / a := by ring
      rw [hdiff] at hq
      have hsimp : a ^ 2 * ((2 * Real.sqrt y + 1) / a) ^ 2 / 4 =
          y + Real.sqrt y + 1 / 4 := by
        field_simp [ha.ne']
        nlinarith [Real.sq_sqrt hy]
      linarith [Real.sqrt_nonneg y]
    have hivt := intermediate_value_Icc hle (continuous_spNonnegMap a c).continuousOn
    rw [spNonnegMap_self] at hivt
    obtain ⟨z, _, hz⟩ := hivt ⟨hy, hy_le⟩
    exact ⟨z, hz⟩

end SparsityNonnegMap

/-! ### 3. Algorithm 3 (`spNNGD`) and support permanence -/

section SpNngdAlgorithm

variable {m K : Type*}

/-- Coordinatewise application `z ↦ (w_{a,c}(z_k))_k` on `EuclideanSpace ℝ K`. -/
noncomputable def spNonnegVec (a c : ℝ) (z : EuclideanSpace ℝ K) : EuclideanSpace ℝ K :=
  pointwiseMap (spNonnegMap a c) z

lemma spNonnegVec_def (a c : ℝ) (z : EuclideanSpace ℝ K) :
    spNonnegVec a c z = pointwiseMap (spNonnegMap a c) z := by rfl

@[simp, grind =]
lemma spNonnegVec_apply (a c : ℝ) (z : EuclideanSpace ℝ K) (k : K) :
    (spNonnegVec a c z).ofLp k = spNonnegMap a c (z.ofLp k) := by rfl

/-- `spNonnegVec a c z` always belongs to `ProperCone.nonnegOrthant K`. -/
theorem spNonnegVec_mem_nonnegOrthant (a c : ℝ) (z : EuclideanSpace ℝ K) :
    spNonnegVec a c z ∈ ProperCone.nonnegOrthant K :=
  pointwiseMap_mem_nonnegOrthant (spNonnegMap_nonneg a c) z

/-- Reparameterized NNLS objective `z ↦ (1/2) ‖A w_{a,c}(z) - b‖₂²` minimized by `spNNGD`. -/
noncomputable def spNngdObj [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) : ℝ :=
  reparamNnlsObj A b (spNonnegMap a c) z

lemma spNngdObj_def [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    spNngdObj A b a c z = NNLS.primalObj A b (spNonnegVec a c z) := by rfl

lemma spNngdObj_nonneg [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    0 ≤ spNngdObj A b a c z :=
  reparamNnlsObj_nonneg A b (spNonnegMap a c) z

/-- For `a > 0`, the unconstrained infimum of `spNngdObj A b a c` equals the constrained NNLS
infimum over `ProperCone.nonnegOrthant K`. -/
theorem sInf_range_spNngdObj_eq [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    sInf (Set.range (spNngdObj A b a c)) =
      sInf (NNLS.primalObj A b '' (ProperCone.nonnegOrthant K : Set (EuclideanSpace ℝ K))) :=
  sInf_range_reparamNnlsObj_eq A b (range_spNonnegMap ha)

/-- The `spNNGD` search direction `s = -diag(w'_{a,c}(z)) Aᵀ (A w_{a,c}(z) - b)` in `z`-space. -/
noncomputable def spNngdDir [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) : EuclideanSpace ℝ K :=
  WithLp.toLp 2 (fun k ↦
    -spNonnegMapDeriv a c (z.ofLp k) * (NNLS.primalGrad A b (spNonnegVec a c z)).ofLp k)

lemma spNngdDir_def [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    spNngdDir A b a c z = WithLp.toLp 2 (fun k ↦
      -spNonnegMapDeriv a c (z.ofLp k) * (NNLS.primalGrad A b (spNonnegVec a c z)).ofLp k) := by rfl

@[simp, grind =]
lemma spNngdDir_apply [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) (k : K) :
    (spNngdDir A b a c z).ofLp k =
      -spNonnegMapDeriv a c (z.ofLp k) * (NNLS.primalGrad A b (spNonnegVec a c z)).ofLp k := by rfl

/-- Exact Euclidean gradient of `spNngdObj A b a c`:
`HasGradientAt (spNngdObj A b a c) (-spNngdDir A b a c z) z`. -/
theorem hasGradientAt_spNngdObj [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    HasGradientAt (spNngdObj A b a c) (-spNngdDir A b a c z) z := by
  have h := hasGradientAt_reparamNnlsObj A b (fun k : K ↦ hasDerivAt_spNonnegMap a c (z.ofLp k))
  have hgrad :
      -spNngdDir A b a c z =
        WithLp.toLp 2 (fun k ↦
          spNonnegMapDeriv a c (z.ofLp k) *
            (NNLS.primalGrad A b (pointwiseMap (spNonnegMap a c) z)).ofLp k) := by
    ext k
    rw [WithLp.ofLp_neg, Pi.neg_apply, spNngdDir_apply, neg_mul, neg_neg, spNonnegVec_def]
  exact hgrad ▸ h

/-- Closed-form gradient `∇ (spNngdObj A b a c) z = -spNngdDir A b a c z`. -/
theorem gradient_spNngdObj [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    ∇ (spNngdObj A b a c) z = -spNngdDir A b a c z :=
  (hasGradientAt_spNngdObj A b a c z).gradient

/-- `spNngdDir` is always a steepest descent direction for `spNngdObj` in `z`-space:
`⟪spNngdDir A b a c z, ∇ (spNngdObj A b a c) z⟫ = -‖spNngdDir A b a c z‖ ^ 2 ≤ 0`. -/
theorem inner_spNngdDir_gradient [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    ⟪spNngdDir A b a c z, ∇ (spNngdObj A b a c) z⟫ = -‖spNngdDir A b a c z‖ ^ 2 := by
  rw [gradient_spNngdObj, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Scalar line-search objective `α ↦ spNngdObj A b a c (z + α • spNngdDir A b a c z)`. -/
noncomputable def spNngdLineObj [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) (α : ℝ) : ℝ :=
  spNngdObj A b a c (z + α • spNngdDir A b a c z)

lemma spNngdLineObj_def [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) (α : ℝ) :
    spNngdLineObj A b a c z α = spNngdObj A b a c (z + α • spNngdDir A b a c z) := by rfl

lemma spNngdLineObj_zero [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    spNngdLineObj A b a c z 0 = spNngdObj A b a c z := by
  rw [spNngdLineObj_def, zero_smul, add_zero]

/-- Continuity of the `spNNGD` scalar line-search objective in `α`. -/
theorem continuous_spNngdLineObj [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    Continuous (spNngdLineObj A b a c z) := by
  have hray : Continuous (fun α : ℝ ↦ z + α • spNngdDir A b a c z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hobj : Continuous (spNngdObj A b a c) :=
    continuous_iff_continuousAt.mpr fun w ↦ (hasGradientAt_spNngdObj A b a c w).continuousAt
  exact hobj.comp hray

/-- Predicate stating that `α ≥ 0` minimizes `spNngdLineObj A b a c z` over `[0, ∞)`. -/
def IsSpNngdOptimalStep [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ β : ℝ, 0 ≤ β → spNngdLineObj A b a c z α ≤ spNngdLineObj A b a c z β

lemma isSpNngdOptimalStep_def [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) (α : ℝ) :
    IsSpNngdOptimalStep A b a c z α ↔
      0 ≤ α ∧ ∀ β : ℝ, 0 ≤ β → spNngdLineObj A b a c z α ≤ spNngdLineObj A b a c z β := by rfl

/-- Coercivity of `spNngdLineObj` at `+∞` guarantees the existence of a global minimizer on
`[0, ∞)`. -/
theorem exists_isSpNngdOptimalStep_of_tendsto_atTop [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K)
    (htend : Filter.Tendsto (spNngdLineObj A b a c z) Filter.atTop Filter.atTop) :
    ∃ α : ℝ, IsSpNngdOptimalStep A b a c z α := by
  have hev : ∀ᶠ α : ℝ in Filter.atTop, spNngdLineObj A b a c z 0 ≤ spNngdLineObj A b a c z α :=
    htend.eventually_ge_atTop (spNngdLineObj A b a c z 0)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  let R := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  obtain ⟨α, hα_mem, hα_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hR_nonneg) (continuous_spNngdLineObj A b a c z).continuousOn
  refine ⟨α, hα_mem.1, fun β hβ ↦ ?_⟩
  by_cases hβR : β ≤ R
  · exact hα_min ⟨hβ, hβR⟩
  · push Not at hβR
    have h0_le : spNngdLineObj A b a c z α ≤ spNngdLineObj A b a c z 0 :=
      hα_min ⟨le_rfl, hR_nonneg⟩
    have hβ_ge : spNngdLineObj A b a c z 0 ≤ spNngdLineObj A b a c z β :=
      hR₀ β ((le_max_left R₀ 0).trans hβR.le)
    exact h0_le.trans hβ_ge

private lemma exists_pos_norm_mulVec_le_of_trivial_nonneg_ker [Fintype m] [Fintype K]
    (A : Matrix m K ℝ)
    (hker : ∀ v ∈ ProperCone.nonnegOrthant K, A *ᵥ v.ofLp = 0 → v = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v ∈ ProperCone.nonnegOrthant K,
      c₀ * ‖v‖ ≤ ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ := by
  let S : Set (EuclideanSpace ℝ K) :=
    (ProperCone.nonnegOrthant K : Set (EuclideanSpace ℝ K)) ∩ Metric.sphere 0 1
  by_cases hS : S.Nonempty
  · have hclosed : IsClosed (ProperCone.nonnegOrthant K : Set (EuclideanSpace ℝ K)) := by
      have heq : (ProperCone.nonnegOrthant K : Set (EuclideanSpace ℝ K)) =
          ⋂ k : K, {v : EuclideanSpace ℝ K | 0 ≤ v.ofLp k} := by
        ext v; simp [ProperCone.mem_nonnegOrthant_iff]
      rw [heq]
      refine isClosed_iInter fun k ↦ isClosed_le continuous_const ?_
      exact (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : K ↦ ℝ))
    have hcomp : IsCompact S := (isCompact_sphere (0 : EuclideanSpace ℝ K) 1).inter_left hclosed
    let g : EuclideanSpace ℝ K → ℝ := fun v ↦ ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖
    have hg_cont : Continuous g := by
      classical
      refine continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp ?_)
      rw [continuous_pi_iff]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      have hsum : ∀ s : Finset K,
          Continuous (fun v : EuclideanSpace ℝ K ↦ ∑ k ∈ s, A i k * v.ofLp k) := by
        intro s
        refine Finset.induction_on s continuous_const fun k s hk ih ↦ ?_
        simp only [Finset.sum_insert hk]
        exact (continuous_const.mul
          ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : K ↦ ℝ)))).add ih
      exact hsum Finset.univ
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := hcomp.exists_isMinOn hS hg_cont.continuousOn
    have hv₀_pos : 0 < g v₀ := by
      by_contra hle
      push Not at hle
      have hzero : WithLp.toLp 2 (A *ᵥ v₀.ofLp) = 0 := norm_le_zero_iff.mp hle
      have hv₀_eq : v₀ = 0 := hker v₀ hv₀S.1 (congrArg WithLp.ofLp hzero)
      have hnorm1 : ‖v₀‖ = 1 := by simpa using hv₀S.2
      rw [hv₀_eq, norm_zero] at hnorm1
      norm_num at hnorm1
    refine ⟨g v₀, hv₀_pos, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : EuclideanSpace ℝ K := (‖v‖⁻¹) • v
      have hu_mem : u ∈ ProperCone.nonnegOrthant K := fun k ↦
        mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hv k)
      have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ K) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hmin : g v₀ ≤ g u := hv₀_min ⟨hu_mem, hu_sphere⟩
      have hgu : g u = ‖v‖⁻¹ * g v := by
        have hlin : WithLp.toLp 2 (A *ᵥ u.ofLp) = (‖v‖⁻¹) • WithLp.toLp 2 (A *ᵥ v.ofLp) := by
          ext i
          simp only [u, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        simp [g, hlin, norm_smul]
      rw [hgu] at hmin
      have hmul : ‖v‖ * g v₀ ≤ g v := (le_inv_mul_iff₀ hnorm_pos).mp hmin
      linarith [mul_comm (g v₀) ‖v‖]
  · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · exfalso
      have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      refine hS ⟨(‖v‖⁻¹) • v, ?_, ?_⟩
      · intro k; exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hv k)
      · simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']

/-- Whenever `a > 0` and `A` has trivial nonnegative kernel (`A v = 0, v ≥ 0 ⟹ v = 0`),
`spNngdLineObj A b a c z` always attains a global minimizer over `[0, ∞)`. -/
theorem exists_isSpNngdOptimalStep_of_trivial_nonneg_ker [Fintype m] [Fintype K]
    (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) {a : ℝ} (ha : 0 < a) (c : ℝ)
    (z : EuclideanSpace ℝ K)
    (hker : ∀ v ∈ ProperCone.nonnegOrthant K, A *ᵥ v.ofLp = 0 → v = 0) :
    ∃ α : ℝ, IsSpNngdOptimalStep A b a c z α := by
  let s := spNngdDir A b a c z
  by_cases hpos_dir : ∃ k₀ : K, 0 < s.ofLp k₀
  · obtain ⟨k₀, hk₀⟩ := hpos_dir
    obtain ⟨c₀, hc₀, hbound⟩ := exists_pos_norm_mulVec_le_of_trivial_nonneg_ker A hker
    refine exists_isSpNngdOptimalStep_of_tendsto_atTop A b a c z ?_
    have hgrow_coord : Filter.Tendsto (fun α : ℝ ↦ spNonnegMap a c (z.ofLp k₀ + α * s.ofLp k₀))
        Filter.atTop Filter.atTop := by
      have harg : Filter.Tendsto (fun α : ℝ ↦ z.ofLp k₀ + α * s.ofLp k₀)
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop (z.ofLp k₀)
          (Filter.Tendsto.atTop_mul_const hk₀ Filter.tendsto_id)
      have hquad : Filter.Tendsto (fun t : ℝ ↦ a ^ 2 * (t - c) ^ 2 / 4)
          Filter.atTop Filter.atTop := by
        have hsub : Filter.Tendsto (fun t : ℝ ↦ t - c) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (-c) Filter.tendsto_id
        have hsq : Filter.Tendsto (fun t : ℝ ↦ (t - c) ^ 2) Filter.atTop Filter.atTop :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
        exact (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos ha) hsq).atTop_div_const
          (by norm_num : (0 : ℝ) < 4)
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (hquad.comp harg)
      filter_upwards [harg.eventually_ge_atTop c] with α hα
      exact quad_le_spNonnegMap ha.le hα
    have hgrow_norm : Filter.Tendsto
        (fun α : ℝ ↦ ‖spNonnegVec a c (z + α • s)‖) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun α ↦ ?_) hgrow_coord
      have hle := PiLp.norm_apply_le (spNonnegVec a c (z + α • s)) k₀
      rw [spNonnegVec_apply, Real.norm_of_nonneg (spNonnegMap_nonneg a c _)] at hle
      exact hle
    have hgrow_res : Filter.Tendsto
        (fun α : ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ (spNonnegVec a c (z + α • s)).ofLp) - b‖)
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto
          (fun α : ℝ ↦ c₀ * ‖spNonnegVec a c (z + α • s)‖ - ‖b‖) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-‖b‖)
          (Filter.Tendsto.const_mul_atTop hc₀ hgrow_norm)
      refine Filter.tendsto_atTop_mono (fun α ↦ ?_) h1
      have htri := norm_sub_norm_le (WithLp.toLp 2 (A *ᵥ (spNonnegVec a c (z + α • s)).ofLp)) b
      have hAx := hbound (spNonnegVec a c (z + α • s)) (spNonnegVec_mem_nonnegOrthant a c _)
      linarith
    have hsq := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hgrow_res
    have hhalf := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hsq
    refine hhalf.congr fun α ↦ ?_
    simp [spNngdLineObj_def, spNngdObj_def, NNLS.primalObj_def, s]
  · push Not at hpos_dir
    classical
    let B : Finset ℝ := Finset.univ.image fun k : K ↦
      if s.ofLp k < 0 then max 0 ((z.ofLp k - c) / (-s.ofLp k)) else 0
    let R : ℝ := (insert 0 B).max' (Finset.insert_nonempty 0 B)
    have hR_nonneg : 0 ≤ R := Finset.le_max' _ 0 (Finset.mem_insert_self 0 B)
    have hconst : ∀ β : ℝ, R ≤ β →
        spNonnegVec a c (z + β • s) = spNonnegVec a c (z + R • s) := by
      intro β hβ
      ext k
      simp only [spNonnegVec_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le (hpos_dir k) with hsk | hsk
      · have hkB : max 0 ((z.ofLp k - c) / (-s.ofLp k)) ∈ insert 0 B := by
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩)
          simp [hsk]
        have hkR : (z.ofLp k - c) / (-s.ofLp k) ≤ R :=
          (le_max_right 0 _).trans (Finset.le_max' _ _ hkB)
        have hneg_pos : 0 < -s.ofLp k := neg_pos.mpr hsk
        have hleR : z.ofLp k + R * s.ofLp k ≤ c := by
          have := (div_le_iff₀ hneg_pos).mp hkR
          linarith
        have hleβ : z.ofLp k + β * s.ofLp k ≤ c := by nlinarith
        rw [spNonnegMap_of_le hleβ, spNonnegMap_of_le hleR]
      · simp [hsk]
    obtain ⟨α, hα_mem, hα_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hR_nonneg) (continuous_spNngdLineObj A b a c z).continuousOn
    refine ⟨α, hα_mem.1, fun β hβ ↦ ?_⟩
    by_cases hβR : β ≤ R
    · exact hα_min ⟨hβ, hβR⟩
    · push Not at hβR
      have hR_ge := hα_min ⟨hR_nonneg, le_rfl⟩
      have hβ_eq : spNngdLineObj A b a c z β = spNngdLineObj A b a c z R := by
        simp only [spNngdLineObj_def, spNngdObj_def]
        change NNLS.primalObj A b (spNonnegVec a c (z + β • s)) =
          NNLS.primalObj A b (spNonnegVec a c (z + R • s))
        rw [hconst β hβR.le]
      rw [hβ_eq]
      exact hR_ge

/-- Canonical step size for Algorithm 3 (`spNNGD`): selects a global minimizer of
`spNngdLineObj A b a c z` over `[0, ∞)` whenever one exists, and `0` otherwise. -/
noncomputable def spNngdStepSize [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) : ℝ := by
  classical
  exact if h : ∃ α : ℝ, IsSpNngdOptimalStep A b a c z α then Classical.choose h else 0

lemma spNngdStepSize_def [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    spNngdStepSize A b a c z = by
      classical
      exact if h : ∃ α : ℝ, IsSpNngdOptimalStep A b a c z α then Classical.choose h else 0 := by
  rfl

lemma spNngdStepSize_nonneg [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    0 ≤ spNngdStepSize A b a c z := by
  classical
  unfold spNngdStepSize
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

theorem isSpNngdOptimalStep_spNngdStepSize [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K)
    (hex : ∃ α : ℝ, IsSpNngdOptimalStep A b a c z α) :
    IsSpNngdOptimalStep A b a c z (spNngdStepSize A b a c z) := by
  classical
  unfold spNngdStepSize
  split_ifs
  exact Classical.choose_spec hex

/-- Single-step update `z ↦ z + α* s` of Algorithm 3 (`spNNGD`). -/
noncomputable def spNngdStep [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) : EuclideanSpace ℝ K :=
  z + spNngdStepSize A b a c z • spNngdDir A b a c z

lemma spNngdStep_def [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    spNngdStep A b a c z = z + spNngdStepSize A b a c z • spNngdDir A b a c z := by rfl

/-- `n`-step trajectory `z^(n)` of Algorithm 3 (`spNNGD`) initialized at `z₀`. -/
noncomputable def spNngdIter [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z₀ : EuclideanSpace ℝ K) : ℕ → EuclideanSpace ℝ K
  | 0 => z₀
  | n + 1 => spNngdStep A b a c (spNngdIter A b a c z₀ n)

@[simp, grind =]
lemma spNngdIter_zero [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z₀ : EuclideanSpace ℝ K) :
    spNngdIter A b a c z₀ 0 = z₀ := by rfl

@[simp, grind =]
lemma spNngdIter_succ [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z₀ : EuclideanSpace ℝ K) (n : ℕ) :
    spNngdIter A b a c z₀ (n + 1) = spNngdStep A b a c (spNngdIter A b a c z₀ n) := by rfl

/-- Every `spNNGD` iterate maps into the nonnegative orthant under `spNonnegVec a c`. -/
theorem spNonnegVec_spNngdIter_mem_nonnegOrthant [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z₀ : EuclideanSpace ℝ K) (n : ℕ) :
    spNonnegVec a c (spNngdIter A b a c z₀ n) ∈ ProperCone.nonnegOrthant K :=
  spNonnegVec_mem_nonnegOrthant a c _

/-- Unconditional single-step monotone objective decrease for `spNngdStep`. -/
theorem spNngdObj_spNngdStep_le [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z : EuclideanSpace ℝ K) :
    spNngdObj A b a c (spNngdStep A b a c z) ≤ spNngdObj A b a c z := by
  classical
  have heq : spNngdObj A b a c (spNngdStep A b a c z) =
      spNngdLineObj A b a c z (spNngdStepSize A b a c z) := by rfl
  rw [heq, ← spNngdLineObj_zero A b a c z]
  unfold spNngdStepSize
  split_ifs with hex
  · exact (Classical.choose_spec hex).2 0 le_rfl
  · exact le_rfl

/-- Monotone nonincreasing objective values along any `spNNGD` trajectory. -/
theorem antitone_spNngdObj_spNngdIter [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (a c : ℝ) (z₀ : EuclideanSpace ℝ K) :
    Antitone (fun n : ℕ ↦ spNngdObj A b a c (spNngdIter A b a c z₀ n)) :=
  antitone_nat_of_succ_le fun n ↦ spNngdObj_spNngdStep_le A b a c (spNngdIter A b a c z₀ n)

/-- Support permanence (single-step coordinate lock): for `a > 0`, if `(w_{a,c}(z))_k = 0`, then
the `spNNGD` search direction vanishes at `k`, `z_k` is unchanged by the update, and
`(w_{a,c}(z + α* s))_k = 0`. -/
theorem spNngdStep_apply_eq_of_spNonnegVec_eq_zero [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) {a : ℝ} (ha : 0 < a) (c : ℝ) (z : EuclideanSpace ℝ K) {k : K}
    (hk : (spNonnegVec a c z).ofLp k = 0) :
    (spNngdDir A b a c z).ofLp k = 0 ∧
      (spNngdStep A b a c z).ofLp k = z.ofLp k ∧
      (spNonnegVec a c (spNngdStep A b a c z)).ofLp k = 0 := by
  have hd : spNonnegMapDeriv a c (z.ofLp k) = 0 :=
    (spNonnegMapDeriv_eq_zero_iff_spNonnegMap_eq_zero ha).mpr hk
  have hs : (spNngdDir A b a c z).ofLp k = 0 := by
    rw [spNngdDir_apply, hd, neg_zero, zero_mul]
  have hz_eq : (spNngdStep A b a c z).ofLp k = z.ofLp k := by
    rw [spNngdStep_def, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, hs, mul_zero, add_zero]
  refine ⟨hs, hz_eq, ?_⟩
  rw [spNonnegVec_apply, hz_eq]
  exact hk

/-- Support permanence along the entire `spNNGD` trajectory: once `(w_{a,c}(z^(0)))_k = 0`,
`z^(n)_k = z^(0)_k` and `(w_{a,c}(z^(n)))_k = 0` for all `n ∈ ℕ`. -/
theorem spNngdIter_apply_eq_of_spNonnegVec_eq_zero [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) {a : ℝ} (ha : 0 < a) (c : ℝ) (z₀ : EuclideanSpace ℝ K) {k : K}
    (hk : (spNonnegVec a c z₀).ofLp k = 0) (n : ℕ) :
    (spNngdIter A b a c z₀ n).ofLp k = z₀.ofLp k ∧
      (spNonnegVec a c (spNngdIter A b a c z₀ n)).ofLp k = 0 := by
  induction n with
  | zero => exact ⟨rfl, hk⟩
  | succ n ih =>
    obtain ⟨hz_ih, hw_ih⟩ := ih
    obtain ⟨_, hz_step, hw_step⟩ :=
      spNngdStep_apply_eq_of_spNonnegVec_eq_zero A b ha c (spNngdIter A b a c z₀ n) hw_ih
    exact ⟨hz_step.trans hz_ih, hw_step⟩

/-- Monotonicity of active support size: `nnzVec (w_{a,c}(z^(n)))` is antitone in `n` for
`a > 0`. -/
theorem antitone_nnzVec_spNonnegVec_spNngdIter [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) {a : ℝ} (ha : 0 < a) (c : ℝ) (z₀ : EuclideanSpace ℝ K) :
    Antitone (fun n : ℕ ↦ nnzVec (spNonnegVec a c (spNngdIter A b a c z₀ n)).ofLp) := by
  refine antitone_nat_of_succ_le fun n ↦ nnzVec_mono_support fun k hk hzero ↦ ?_
  obtain ⟨_, _, hnext⟩ :=
    spNngdStep_apply_eq_of_spNonnegVec_eq_zero A b ha c (spNngdIter A b a c z₀ n) hzero
  exact hk hnext

end SpNngdAlgorithm

/-! ### 4. Figure 3 `2 × 2` toy witness and quadratic implicit mapping -/

section Fig3AndQuadraticMap

/-- Matrix `A = [[20, 5], [5, 20]]` from the Figure 3 comparative toy problem. -/
def fig3ToyA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 20 else 5

lemma fig3ToyA_def :
    fig3ToyA = Matrix.of (fun i j : Fin 2 ↦ if i = j then 20 else 5) := by rfl

/-- Right-hand side `b = (2, 23)` from the Figure 3 comparative toy problem. -/
noncomputable def fig3ToyB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 23

lemma fig3ToyB_def :
    fig3ToyB = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 else 23) := by rfl

/-- Unconstrained least-squares solution `x* = (-1/5, 6/5)` of `fig3ToyA * x = fig3ToyB`. -/
noncomputable def fig3UnconstrainedMin : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (-1 / 5 : ℝ) else 6 / 5

lemma fig3UnconstrainedMin_def :
    fig3UnconstrainedMin =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-1 / 5 : ℝ) else 6 / 5) := by rfl

/-- Exact non-negative constrained NNLS minimizer `x̂ = (0, 94/85)` (`94/85 ≈ 1.1059`) of
Figure 3. -/
noncomputable def fig3ConstrainedMin : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 94 / 85

lemma fig3ConstrainedMin_def :
    fig3ConstrainedMin =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 94 / 85) := by rfl

/-- `fig3UnconstrainedMin` solves `A x* = b` exactly, with negative first entry `x*₀ = -1/5 < 0`. -/
theorem fig3UnconstrainedMin_solves :
    fig3ToyA *ᵥ fig3UnconstrainedMin.ofLp = fig3ToyB.ofLp ∧
      fig3UnconstrainedMin.ofLp 0 = -1 / 5 ∧
      fig3UnconstrainedMin.ofLp 1 = 6 / 5 := by
  refine ⟨?_, rfl, rfl⟩
  ext i
  fin_cases i <;> simp [fig3ToyA, fig3ToyB, fig3UnconstrainedMin, Matrix.mulVec, dotProduct] <;>
    norm_num

/-- `fig3ConstrainedMin = (0, 94/85)` is primal optimal for the Figure 3 NNLS problem
`min_{x ≥ 0} (1/2) ‖A x - b‖₂²`. -/
theorem fig3ConstrainedMin_isPrimalOptimal :
    NNLS.IsPrimalOptimal fig3ToyA fig3ToyB fig3ConstrainedMin := by
  rw [NNLS.isPrimalOptimal_iff_isKKT_residual, NNLS.isKKT_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, rfl, fun i ↦ ?_⟩
  · fin_cases i <;> simp [fig3ConstrainedMin] ; norm_num
  · fin_cases i
    · simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, fig3ToyA, fig3ToyB,
        fig3ConstrainedMin, Matrix.mulVec, dotProduct]
      norm_num
    · simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, fig3ToyA, fig3ToyB,
        fig3ConstrainedMin, Matrix.mulVec, dotProduct]
      norm_num
  · fin_cases i
    · simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, fig3ToyA, fig3ToyB,
        fig3ConstrainedMin, Matrix.mulVec, dotProduct]
    · simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, fig3ToyA, fig3ToyB,
        fig3ConstrainedMin, Matrix.mulVec, dotProduct]
      norm_num

/-- Unlike `NNLS.expMap`, the sparsity-promoting mapping `spNonnegVec 1 0` hits the exact
boundary-sparse Figure 3 minimizer `fig3ConstrainedMin = (0, 94/85)` in its image. -/
theorem fig3ConstrainedMin_mem_range_spNonnegVec :
    fig3ConstrainedMin ∈ Set.range (spNonnegVec (K := Fin 2) 1 0) := by
  have h1 : (94 / 85 : ℝ) ∈ Set.range (spNonnegMap 1 0) :=
    range_spNonnegMap zero_lt_one ▸ (by norm_num : (0 : ℝ) ≤ 94 / 85)
  obtain ⟨z₁, hz₁⟩ := h1
  refine ⟨WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else z₁, ?_⟩
  ext i
  fin_cases i
  · simp [spNonnegVec_apply, fig3ConstrainedMin]
  · simp [spNonnegVec_apply, fig3ConstrainedMin, hz₁]

/-- Coordinatewise quadratic implicit non-negativity mapping `z ↦ (z_k^2)_k` from Sections 3.2
and 5. -/
def quadImplicitMap {K : Type*} (z : EuclideanSpace ℝ K) : EuclideanSpace ℝ K :=
  pointwiseMap (fun t : ℝ ↦ t ^ 2) z

lemma quadImplicitMap_def {K : Type*} (z : EuclideanSpace ℝ K) :
    quadImplicitMap z = pointwiseMap (fun t : ℝ ↦ t ^ 2) z := by rfl

@[simp, grind =]
lemma quadImplicitMap_apply {K : Type*} (z : EuclideanSpace ℝ K) (k : K) :
    (quadImplicitMap z).ofLp k = z.ofLp k ^ 2 := by rfl

/-- Exact gradient of the quadratically reparameterized NNLS objective
`z ↦ (1/2) ‖A (z^2) - b‖₂²`: `∇_z f(z^2) = diag(2 z) ∇_x f(z^2)`. -/
theorem hasGradientAt_quadImplicitObj {m K : Type*} [Fintype m] [Fintype K]
    (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ K) :
    HasGradientAt (reparamNnlsObj A b (fun t : ℝ ↦ t ^ 2))
      (WithLp.toLp 2 (fun k ↦ 2 * z.ofLp k *
        (NNLS.primalGrad A b (quadImplicitMap z)).ofLp k)) z := by
  have h := hasGradientAt_reparamNnlsObj A b (fun k : K ↦ by
    simpa using (hasDerivAt_pow 2 (z.ofLp k)))
  exact h

end Fig3AndQuadraticMap

end Papers.arxiv_2312_03180
