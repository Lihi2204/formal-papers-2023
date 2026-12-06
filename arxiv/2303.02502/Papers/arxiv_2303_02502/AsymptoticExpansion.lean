module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.AsymptoticSupercubic
public import Papers.arxiv_2303_02502.AsymptoticSubcubic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Quadratic Case, Exterior Bridges, One-Dimensional Quadratic Order, and Main Theorems

Completion of the asymptotic mean-value expansion theory of del Teso, Medina, and Ochoa
(`arXiv:2303.02502v1`):
1. Exact `O(r^2)` / `O(r^{2 + 2(1-s)})` convergence in the linear `p = 2` case without `R < 1` or
   gradient non-vanishing hypotheses.
2. Exterior integrability of `(B_r)^c` for bounded measurable functions when `0 < s < 1` and
   `1 < p`, together with the Step-4 nonlocal bridge bounding
   `|negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x|`.
3. One-dimensional non-critical radius `noncritRadius1D`, 1D identity for `classicalPLaplacian`,
   and quadratic `O(r^2)` / `O(r^{2 + p(1-s)})` convergence in dimension `1` for every `1 < p`
   away from critical points.
4. Main uniform theorem (Theorem 2.1 with exponent `unifConvOrder p`) and main
   non-critical theorem (Theorem 2.3 with exponent predicate `IsNoncritConvOrder p γ`),
   followed by `[Nontrivial]` positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `abs_symmSecondDiffPLap_two_sub_hessian_le`,
  `exists_pv_integral_ball_sub_classicalPLaplacian_le_two`,
  `exists_asympExpPLap_sub_classicalPLaplacian_le_two`: exact `p = 2` quadratic
  pointwise, PV, and local bounds.
* `integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove`,
  `exists_negFracPLaplacianPV_sub_asympExpFracPLap_of_pv_and_local`: exterior
  integrability and Step-4 nonlocal assembly bridge.
* `noncritRadius1D`, `abs_inner_eq_norm_mul_norm_of_finrank_eq_one`,
  `hessian_term_eq_classicalPLaplacian_of_finrank_eq_one`,
  `classicalPLaplacian_real_eq`,
  `exists_abs_symmSecondDiffPLap_sub_classicalPLaplacian_le_of_finrank_eq_one`,
  `exists_abs_symmSecondDiffPLap_sub_real_le`,
  `exists_asympExpPLap_sub_classicalPLaplacian_le_of_finrank_eq_one`,
  `exists_negFracPLaplacianPV_sub_asympExpFracPLap_le_of_finrank_eq_one`,
  `asympExp_one_dim_convergence`: complete 1D quadratic theory for all `1 < p`.
* `unifConvOrder`, `exists_asympExpPLap_sub_classicalPLaplacian_unif`,
  `exists_negFracPLaplacianPV_sub_asympExpFracPLap_unif`,
  `asympExp_uniform_convergence`: Theorem 2.1.
* `IsNoncritConvOrder`,
  `exists_asympExpPLap_sub_classicalPLaplacian_noncrit`,
  `exists_negFracPLaplacianPV_sub_asympExpFracPLap_noncrit`,
  `asympExp_noncrit_convergence`: Theorem 2.3.
* `isBoundedContDiffOn_of_contDiff_of_isBounded`,
  `witness_isNoncritConvOrder_subquadratic`,
  `witness_not_isNoncritConvOrder`,
  `witness_sin_proj_euclideanFinTwo`,
  `witness_gradInfNorm_eq_zero_cos_proj`: `[Nontrivial]` witnesses.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  * Theorem 2.1, Eqs. (2.3)–(2.5) (lines 379–396):
    `unifConvOrder`, `exists_asympExpPLap_sub_classicalPLaplacian_unif`,
    `exists_negFracPLaplacianPV_sub_asympExpFracPLap_unif`,
    `asympExp_uniform_convergence`.
  * Theorem 2.3, Eqs. (2.6)–(2.9) (lines 416–437):
    `IsNoncritConvOrder`,
    `exists_asympExpPLap_sub_classicalPLaplacian_noncrit`,
    `exists_negFracPLaplacianPV_sub_asympExpFracPLap_noncrit`,
    `asympExp_noncrit_convergence`.
  * Theorem 2.5, Eq. (2.10), Lemma 3.13 (lines 464–477, 1123–1148):
    `noncritRadius1D`,
    `exists_abs_symmSecondDiffPLap_sub_classicalPLaplacian_le_of_finrank_eq_one`,
    `exists_abs_symmSecondDiffPLap_sub_real_le`,
    `asympExp_one_dim_convergence`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal Gradient InnerProductSpace Real Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Exact Quadratic Case `p = 2` -/

section QuadraticCase

/-- Pointwise fourth-order Taylor bound on `symmSecondDiffPLap 2 φ x y` (`p = 2`), yielding exact
`O(‖y‖ ^ 2)` error without `R < 1` or gradient non-vanishing hypotheses. -/
theorem abs_symmSecondDiffPLap_two_sub_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (hy : y ∈ Metric.ball (0 : E) (R / 2) \ {0}) :
    |symmSecondDiffPLap 2 φ x y -
        ((2 : ℝ) - 1) * |⟪∇ φ x, y⟫_ℝ| ^ ((2 : ℝ) - 2) *
          ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ (2 : ℝ)| ≤
      ((1 / 12 : ℝ) * iteratedFDerivSupNorm 4 (Metric.ball x₀ R) φ) * ‖y‖ ^ 2 := by
  have hy_lt : ‖y‖ < R / 2 := by simpa [mem_ball_zero_iff] using hy.1
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
  have h4 := abs_symmSecondDiff_sub_hessian_le hφ hx hy_lt
  rw [symmSecondDiffPLap_def, pLaplaceVec_two, pLaplaceVec_two, sub_self, Real.rpow_zero,
    mul_one, show (2 : ℝ) - 1 = 1 by ring, one_mul, Real.rpow_two, ← sub_div,
    show (φ (x + y) - φ x + (φ (x - y) - φ x)) = φ (x + y) + φ (x - y) - 2 * φ x by ring,
    abs_div, abs_of_nonneg (sq_nonneg ‖y‖)]
  exact (div_le_div_of_nonneg_right h4 (sq_nonneg ‖y‖)).trans_eq
    (by field_simp [hy_pos.ne'])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma volume_real_ball_one_pos (hd : 1 ≤ Module.finrank ℝ E) :
    0 < (Module.finrank ℝ E : ℝ) ∧
      0 < (volume : Measure E).real (Metric.ball (0 : E) 1) := by
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
  refine ⟨hd_pos, ?_⟩
  rw [volume_real_ball_eq_toSphere_mul_rpow hd one_pos]
  exact mul_pos (div_pos (by positivity) hd_pos) (toSphere_real_univ_pos hd)

/-- Nonlocal principal-value expansion for `p = 2` (`s < 1`), converging at order
`O(r ^ (2 + 2 * (1 - s)))` uniformly on `ball x₀ (R / 2)`. -/
theorem exists_pv_integral_ball_sub_classicalPLaplacian_le_two
    (hd : 1 ≤ Module.finrank ℝ E) {s : ℝ} (hs₁ : s < 1) {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      IntegrableOn (fun y : E ↦
          symmSecondDiffPLap 2 φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * 2))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec 2 (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * 2))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap 2 φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * 2))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap 2 φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * 2)) -
            (2 * asympExpFracPLapConst s 2 E)⁻¹ * classicalPLaplacian 2 φ x *
              r ^ (2 * (1 - s))| ≤ C * r ^ (2 + 2 * (1 - s)) := by
  let B : ℝ := (1 / 12 : ℝ) * iteratedFDerivSupNorm 4 (Metric.ball x₀ R) φ + 1
  have hB_pos : 0 < B := by
    have := iteratedFDerivSupNorm_nonneg 4 (Metric.ball x₀ R) φ; dsimp [B]; positivity
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  obtain ⟨hd_pos, hv1_pos⟩ := volume_real_ball_one_pos (E := E) hd
  refine ⟨(((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1)) /
      (2 * (2 + 2 * (1 - s)))) * B, by positivity, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  refine integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise (B := B) hd hs₁ one_lt_two
    (by linarith) (hφ.of_le (by norm_num)) hx hr0 hrR (fun hlt ↦ absurd hlt (lt_irrefl 2))
    fun y hy ↦ ?_
  have hbase := abs_symmSecondDiffPLap_two_sub_hessian_le hφ hx
    ⟨Metric.ball_subset_ball hrR.le hy.1, hy.2⟩
  conv_rhs => rw [Real.rpow_two]
  exact hbase.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg ‖y‖))

/-- Local sphere and ball expansions for `p = 2`, converging at order `O(r ^ 2)` uniformly on
`ball x₀ (R / 2)`. -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_le_two
    (hd : 1 ≤ Module.finrank ℝ E) {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere 2 φ r x - classicalPLaplacian 2 φ x| ≤ C * r ^ 2 ∧
        |asympExpPLapBall 2 φ r x - classicalPLaplacian 2 φ x| ≤ C * r ^ 2 := by
  let B : ℝ := (1 / 12 : ℝ) * iteratedFDerivSupNorm 4 (Metric.ball x₀ R) φ + 1
  have hB_pos : 0 < B := by
    have := iteratedFDerivSupNorm_nonneg 4 (Metric.ball x₀ R) φ; dsimp [B]; positivity
  have ha_pos : 0 < asympExpPLapConst 2 E := asympExpPLapConst_pos hd (by norm_num)
  let C₁ : ℝ := asympExpPLapConst 2 E * B
  let C₂ : ℝ := (((2 + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst 2 E) /
      ((Module.finrank ℝ E : ℝ) + 2 + 2)) * B
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {r} hr0 hrR {x} hx ↦ ?_⟩
  obtain ⟨hsph, hball⟩ := asympExpPLap_sub_classicalPLaplacian_le_of_pointwise
    (p := 2) (γ := 2) (B := B) hd one_lt_two (by linarith) (hφ.of_le (by norm_num)) hx hr0 hrR
    (fun hlt ↦ absurd hlt (lt_irrefl 2)) fun y hy ↦ by
      have hy_lt : ‖y‖ < R / 2 := (mem_closedBall_zero_iff.mp hy.1).trans_lt hrR
      have hbase := abs_symmSecondDiffPLap_two_sub_hessian_le hφ hx
        ⟨by simpa [mem_ball_zero_iff] using hy_lt, hy.2⟩
      conv_rhs => rw [Real.rpow_two]
      exact hbase.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg ‖y‖))
  rw [Real.rpow_two] at hsph hball
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r))⟩

end QuadraticCase

/-! ### Section 2: Exterior Integrability and Step-4 Nonlocal Assembly Bridge -/

section ExteriorAndNonlocalBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `1 ≤ dim E`, `0 < s`, `1 < p`, `0 < r`, and any globally bounded `AEStronglyMeasurable`
function `φ : E → ℝ`, the fractional `p`-Laplace difference integrand is integrable on the
exterior `(ball 0 r)ᶜ`. -/
theorem integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₀ : 0 < s) (hp : 1 < p) {r : ℝ} (hr : 0 < r)
    (x : E) {φ : E → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    IntegrableOn (fun y : E ↦
        pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball (0 : E) r)ᶜ volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  obtain ⟨L, hL⟩ := hbdd
  have hL_ge : ∀ z : E, |φ z| ≤ L := fun z ↦ hL ⟨z, Set.mem_univ z, rfl⟩
  have hL0 : 0 ≤ L := (abs_nonneg (φ x)).trans (hL_ge x)
  have hsp_pos : 0 < s * p := mul_pos hs₀ (zero_lt_one.trans hp)
  have hrpow : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + s * p)))
      (Metric.ball (0 : E) r)ᶜ volume := by
    refine ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume)
      (half_pos hr)).mpr (by linarith)).mono_set fun y hy ↦ ?_
    simp only [mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right, not_lt, not_le] at hy ⊢
    linarith
  have hshift : AEStronglyMeasurable (fun y : E ↦ φ (x + y) - φ x) volume :=
    (hφ_meas.comp_measurePreserving (measurePreserving_add_left volume x)).sub
      aestronglyMeasurable_const
  have hJ_asm : AEStronglyMeasurable (fun y : E ↦
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) volume :=
    (((continuous_pLaplaceVec hp).comp_aestronglyMeasurable hshift).mul
      (measurable_norm.pow_const _).inv.aestronglyMeasurable).congr
      (ae_of_all _ fun y ↦ (div_eq_mul_inv _ _).symm)
  refine (hrpow.const_mul ((2 * L) ^ (p - 1))).mono' hJ_asm.restrict (ae_of_all _ fun y ↦ ?_)
  rw [div_eq_mul_inv, norm_mul, norm_pLaplaceVec hp, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)),
    ← Real.rpow_neg (norm_nonneg y)]
  have hdiff_le : |φ (x + y) - φ x| ≤ 2 * L :=
    (abs_sub _ _).trans (by linarith [hL_ge (x + y), hL_ge x])
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hdiff_le (by linarith))
    (Real.rpow_nonneg (norm_nonneg y) _)

/-- Step-4 nonlocal assembly bridge: combines a principal-value ball error bound of order
`O(r ^ (γ + p * (1 - s)))` with a local `asympExpPLapBall` error bound of order `O(r ^ γ)` and
exterior integrability to bound `|negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x|`. -/
theorem exists_negFracPLaplacianPV_sub_asympExpFracPLap_of_pv_and_local
    (hd : 1 ≤ Module.finrank ℝ E) {s p γ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p)
    {x₀ : E} {R R_max : ℝ} (hR_max : R_max ≤ R / 2) {φ : E → ℝ}
    (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hpv : ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R_max → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      IntegrableOn (fun y : E ↦
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (γ + p * (1 - s)))
    (hloc : ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R_max → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ γ ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ γ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R_max → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
        C * r ^ (γ + p * (1 - s)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hpv
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hloc
  have ha_pos : 0 < asympExpFracPLapConst s p E :=
    asympExpFracPLapConst_pos hd hs₁ (zero_lt_one.trans hp)
  let C : ℝ := C₁ + (2 * asympExpFracPLapConst s p E)⁻¹ * C₂
  refine ⟨C, by dsimp [C]; positivity, fun {r} hr0 hr_max {x} hx ↦ ?_⟩
  have hrR : r < R / 2 := hr_max.trans_le hR_max
  obtain ⟨hint_symm, _, hpv_err⟩ := hC₁ hr0 hr_max hx
  obtain ⟨_, hball_err⟩ := hC₂ hr0 hr_max hx
  have hint_compl :=
    integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove hd hs₀ hp hr0 x hφ_meas hbdd
  have hint_J := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hrR
  rw [negFracPLaplacianPV_sub_asympExpFracPLap_eq_asympExpPLapBall hd hs₁.ne
    (zero_lt_one.trans hp).ne' (by linarith) hr0 x hint_compl hint_symm hint_J]
  set I_pv := (1 / 2 : ℝ) * ∫ y in Metric.ball (0 : E) r,
    symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)
  set κ := (2 * asympExpFracPLapConst s p E)⁻¹
  have hκ_nn : 0 ≤ κ := inv_nonneg.mpr (by positivity)
  rw [show I_pv - κ * asympExpPLapBall p φ r x * r ^ (p * (1 - s)) =
      (I_pv - κ * classicalPLaplacian p φ x * r ^ (p * (1 - s))) -
        κ * (asympExpPLapBall p φ r x - classicalPLaplacian p φ x) * r ^ (p * (1 - s)) by ring]
  calc |(I_pv - κ * classicalPLaplacian p φ x * r ^ (p * (1 - s))) -
          κ * (asympExpPLapBall p φ r x - classicalPLaplacian p φ x) * r ^ (p * (1 - s))|
      ≤ |I_pv - κ * classicalPLaplacian p φ x * r ^ (p * (1 - s))| +
          |κ * (asympExpPLapBall p φ r x - classicalPLaplacian p φ x) * r ^ (p * (1 - s))| :=
        abs_sub _ _
    _ = |I_pv - κ * classicalPLaplacian p φ x * r ^ (p * (1 - s))| +
          κ * |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| * r ^ (p * (1 - s)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hκ_nn,
          abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    _ ≤ C₁ * r ^ (γ + p * (1 - s)) + κ * (C₂ * r ^ γ) * r ^ (p * (1 - s)) :=
        add_le_add hpv_err (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hball_err hκ_nn) (Real.rpow_nonneg hr0.le _))
    _ = C * r ^ (γ + p * (1 - s)) := by
        dsimp only [C, κ]
        rw [show C₁ * r ^ (γ + p * (1 - s)) +
              (2 * asympExpFracPLapConst s p E)⁻¹ * (C₂ * r ^ γ) * r ^ (p * (1 - s)) =
            C₁ * r ^ (γ + p * (1 - s)) +
              (2 * asympExpFracPLapConst s p E)⁻¹ * C₂ * (r ^ γ * r ^ (p * (1 - s))) by ring,
          ← Real.rpow_add hr0]
        ring

end ExteriorAndNonlocalBridge

/-! ### Section 3: One-Dimensional Quadratic Convergence for All `1 < p` -/

section OneDimTheory

/-- One-dimensional non-critical radius `min (inf |∇φ| / ‖D²φ‖) (R / 2)` (defaulting to `R / 2`
when `iteratedFDerivSupNorm 2 (ball x R) φ = 0`). -/
def noncritRadius1D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (x : E) (R : ℝ) (φ : E → ℝ) : ℝ :=
  if iteratedFDerivSupNorm 2 (Metric.ball x R) φ = 0 then R / 2
  else min (gradInfNorm (Metric.ball x R) φ / iteratedFDerivSupNorm 2 (Metric.ball x R) φ) (R / 2)

/-- Unfolding lemma for `noncritRadius1D`. -/
theorem noncritRadius1D_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) (R : ℝ) (φ : E → ℝ) :
    noncritRadius1D x R φ =
      if iteratedFDerivSupNorm 2 (Metric.ball x R) φ = 0 then R / 2
      else min (gradInfNorm (Metric.ball x R) φ / iteratedFDerivSupNorm 2 (Metric.ball x R) φ)
        (R / 2) := by rfl

/-- Positivity of `noncritRadius1D` when `0 < R` and `0 < gradInfNorm (ball x R) φ`. -/
theorem noncritRadius1D_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : E} {R : ℝ} (hR : 0 < R) {φ : E → ℝ}
    (hgrad : 0 < gradInfNorm (Metric.ball x R) φ) : 0 < noncritRadius1D x R φ := by
  rw [noncritRadius1D_def]; split_ifs with h0
  · linarith
  · have hM2 : 0 < iteratedFDerivSupNorm 2 (Metric.ball x R) φ :=
      lt_of_le_of_ne (iteratedFDerivSupNorm_nonneg _ _ _) (Ne.symm h0)
    exact lt_min (div_pos hgrad hM2) (by linarith)

/-- `noncritRadius1D x R φ` never exceeds `R / 2`. -/
theorem noncritRadius1D_le_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) (R : ℝ) (φ : E → ℝ) : noncritRadius1D x R φ ≤ R / 2 := by
  rw [noncritRadius1D_def]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]

/-- `noncritRadius x R φ` never exceeds `noncritRadius1D x R φ`. -/
theorem noncritRadius_le_noncritRadius1D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) (R : ℝ) (φ : E → ℝ) :
    noncritRadius x R φ ≤ noncritRadius1D x R φ := by
  rw [noncritRadius_def, noncritRadius1D_def]; split_ifs with h0
  · exact le_rfl
  · refine min_le_min ?_ le_rfl
    have hM2 : 0 < iteratedFDerivSupNorm 2 (Metric.ball x R) φ :=
      lt_of_le_of_ne (iteratedFDerivSupNorm_nonneg _ _ _) (Ne.symm h0)
    have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_div_of_nonneg_left (gradInfNorm_nonneg _ _) hM2
      (le_mul_of_one_le_left hM2.le h1_le)

private lemma half_supNorm_two_mul_sq_le_half_norm_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x₀ : E} {R : ℝ} {φ : E → ℝ} {z y : E}
    (hz : z ∈ Metric.ball x₀ R) (hy : ‖y‖ < noncritRadius1D x₀ R φ) :
    (1 / 2 : ℝ) * iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ * ‖y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖∇ φ z‖ * ‖y‖ := by
  set M₂ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ
  by_cases hM2 : M₂ = 0
  · simp only [hM2, mul_zero, zero_mul]; positivity
  · have hM2_pos : 0 < M₂ := lt_of_le_of_ne (iteratedFDerivSupNorm_nonneg _ _ _) (Ne.symm hM2)
    have hrad : ‖y‖ ≤ gradInfNorm (Metric.ball x₀ R) φ / M₂ := by
      rw [noncritRadius1D_def] at hy; split_ifs at hy with h0
      · exact False.elim (hM2 h0)
      · exact hy.le.trans (min_le_left _ _)
    have h1 : M₂ * ‖y‖ ≤ ‖∇ φ z‖ :=
      ((mul_le_mul_of_nonneg_left hrad hM2_pos.le).trans_eq (by field_simp)).trans
        (gradInfNorm_le hz)
    calc (1 / 2 : ℝ) * M₂ * ‖y‖ ^ 2 = (1 / 2 : ℝ) * (M₂ * ‖y‖) * ‖y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖∇ φ z‖ * ‖y‖ := by gcongr

/-- In dimension `1`, Cauchy–Schwarz holds with equality: `|⟪v, y⟫_ℝ| = ‖v‖ * ‖y‖`. -/
theorem abs_inner_eq_norm_mul_norm_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd1 : Module.finrank ℝ E = 1) (v y : E) :
    |⟪v, y⟫_ℝ| = ‖v‖ * ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let e : E := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hyn.ne']
  have hy_eq : y = ‖y‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hyn.ne']
  let u : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hvn.ne']⟩
  have hv_eq : v = ‖v‖ • (u : E) := by simp [u, smul_smul, mul_inv_cancel₀ hvn.ne']
  rcases sphere_eq_pair_of_finrank_eq_one hd1 he u with hu | hu <;>
    conv_lhs => rw [hv_eq, hy_eq, hu]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
      mul_one, abs_mul, abs_of_pos hvn, abs_of_pos hyn]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_neg_left, real_inner_self_eq_norm_sq,
      he, one_pow, mul_neg, mul_one, abs_mul, abs_neg, abs_of_pos hvn, abs_of_pos hyn]

/-- In dimension `1`, the directional Hessian `p`-Laplace ratio equals `classicalPLaplacian p φ x`
along every nonzero increment `y ≠ 0`. -/
theorem hessian_term_eq_classicalPLaplacian_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd1 : Module.finrank ℝ E = 1)
    {p : ℝ} (hp : 1 < p) (φ : E → ℝ) (x : E) {y : E} (hy0 : y ≠ 0)
    (hgrad : p < 2 → ∇ φ x ≠ 0) :
    (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p =
      classicalPLaplacian p φ x := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hd : 1 ≤ Module.finrank ℝ E := by omega
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let e : E := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hr.ne']
  have hre : ‖y‖ • e = y := by simp [e, smul_smul, mul_inv_cancel₀ hr.ne']
  have hmain := asympExpPLapConst_mul_sphere_hessian_div_eq_classicalPLaplacian hd hp φ x hgrad hr
  rw [asympExpPLapConst_eq_one_of_finrank_eq_one hd1 p, one_mul,
    integral_uniformSphereMeasure_of_finrank_eq_one hd1 he] at hmain
  simpa [smul_neg, hre, inner_neg_right, abs_neg, map_neg, inner_neg_left, neg_neg, norm_neg]
    using hmain

/-- On `ℝ`, for `1 < p` and `(p < 2 → deriv φ x ≠ 0)`, `classicalPLaplacian p φ x` equals
`(p - 1) * |deriv φ x| ^ (p - 2) * iteratedDeriv 2 φ x`. -/
theorem classicalPLaplacian_real_eq {p : ℝ} (hp : 1 < p) (φ : ℝ → ℝ) (x : ℝ)
    (hgrad : p < 2 → deriv φ x ≠ 0) :
    classicalPLaplacian p φ x = (p - 1) * |deriv φ x| ^ (p - 2) * iteratedDeriv 2 φ x := by
  have h1 := hessian_term_eq_classicalPLaplacian_of_finrank_eq_one (Module.finrank_self ℝ) hp φ x
    (one_ne_zero : (1 : ℝ) ≠ 0) (by rwa [gradient_eq_deriv'])
  have hgrad_fn : ∇ φ = deriv φ := funext fun z ↦ gradient_eq_deriv'
  have hhess : ⟪hessianOperator φ x 1, (1 : ℝ)⟫_ℝ = iteratedDeriv 2 φ x := by
    change (1 : ℝ) * hessianOperator φ x 1 = iteratedDeriv 2 φ x
    rw [one_mul, ← TauCeti.fderiv_gradient, hgrad_fn, fderiv_apply_one_eq_deriv,
      iteratedDeriv_succ, iteratedDeriv_one]
  rw [← h1, hhess, gradient_eq_deriv']
  have hinner : ⟪deriv φ x, (1 : ℝ)⟫_ℝ = deriv φ x := by simp
  rw [hinner, norm_one, Real.one_rpow, div_one]

/-- One-dimensional quadratic Taylor expansion for all `1 < p`: away from critical
points (`0 < gradInfNorm (ball x₀ R) φ`), `symmSecondDiffPLap p φ x y` approximates
`classicalPLaplacian p φ x` within `C * ((gradInfNorm (ball x₀ R) φ) ^ (p - 4) + 1) * ‖y‖ ^ 2`
for all `0 < ‖y‖ < noncritRadius1D x₀ R φ`. -/
theorem exists_abs_symmSecondDiffPLap_sub_classicalPLaplacian_le_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd1 : Module.finrank ℝ E = 1) {p : ℝ} (hp : 1 < p) {x₀ : E} {R : ℝ} (hR : R < 1)
    {φ : E → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ≠ 0 → ‖y‖ < noncritRadius1D x₀ R φ →
      |symmSecondDiffPLap p φ x y - classicalPLaplacian p φ x| ≤
        C * ((gradInfNorm (Metric.ball x₀ R) φ) ^ (p - 4) + 1) * ‖y‖ ^ 2 := by
  set m : ℝ := gradInfNorm (Metric.ball x₀ R) φ
  by_cases hp4 : 4 ≤ p
  · obtain ⟨C₄, hC₄_pos, hC₄⟩ :=
      exists_abs_symmSecondDiffPLap_sub_hessian_le_of_four_le hp4 hR hφ
    refine ⟨C₄, hC₄_pos, fun {x y} hx hy0 hy_nc ↦ ?_⟩
    have hy_lt : ‖y‖ < R / 2 := hy_nc.trans_le (noncritRadius1D_le_half x₀ R φ)
    have hbase := hC₄ hx ⟨by simpa [mem_ball_zero_iff] using hy_lt, hy0⟩
    rw [hessian_term_eq_classicalPLaplacian_of_finrank_eq_one hd1 hp φ x hy0
      (fun hlt ↦ absurd hlt (by linarith only [hp4]))] at hbase
    have hm1 : 1 ≤ m ^ (p - 4) + 1 := le_add_of_nonneg_left (Real.rpow_nonneg hgrad.le _)
    exact hbase.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm1 hC₄_pos.le) (sq_nonneg ‖y‖)))
  · push Not at hp4
    obtain ⟨C_c, hCc_pos, hcone⟩ := abs_pLaplaceVec_cone_secondTaylor_le hp
    let M₁ : ℝ := max (boundedContDiffNorm 4 (Metric.ball x₀ R) φ) 1
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
    let C : ℝ := ((p - 1) / 12 + (p - 1) * |p - 2| + 2 * C_c) * M₁ ^ 3 + 1
    have hC_pos : 0 < C := by have : 0 < p - 1 := sub_pos.mpr hp; dsimp [C]; positivity
    refine ⟨C, hC_pos, fun {x y} hx hy0 hy_nc ↦ ?_⟩
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_lt : ‖y‖ < R / 2 := hy_nc.trans_le (noncritRadius1D_le_half x₀ R φ)
    have hxR : x ∈ Metric.ball x₀ R :=
      Metric.ball_subset_ball (by linarith only [hy_pos, hy_lt]) hx
    have hmv : m ≤ ‖∇ φ x‖ := gradInfNorm_le hxR
    have hv_pos : 0 < ‖∇ φ x‖ := hgrad.trans_le hmv
    have hv0 : ∇ φ x ≠ 0 := norm_pos_iff.mp hv_pos
    have hv_le : ‖∇ φ x‖ ≤ M₁ :=
      (norm_gradient_le_iteratedFDerivSupNorm hφ (by norm_num) hxR).trans
        ((iteratedFDerivSupNorm_le_boundedContDiffNorm (Metric.ball x₀ R) φ (by norm_num)).trans
          (le_max_left _ _))
    rw [← hessian_term_eq_classicalPLaplacian_of_finrank_eq_one hd1 hp φ x hy0 (fun _ ↦ hv0)]
    obtain ⟨hpos_eq, hneg_eq, _, _, _, he_sum, h2B, h2c, hBce1, hBce2⟩ :=
      fourthOrderTaylor_bounds hR hφ (le_max_left _ _) hx hy_lt
    set a := ⟪∇ φ x, y⟫_ℝ
    set B := (1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ
    set c := cubicTerm φ x y
    set e₁ := φ (x + y) - φ x - a - B - c
    set e₂ := φ (x - y) - φ x - (-a) - B - (-c)
    set d₁ := B + c + e₁
    set d₂ := B - c + e₂
    have ha_eq : |a| = ‖∇ φ x‖ * ‖y‖ :=
      abs_inner_eq_norm_mul_norm_of_finrank_eq_one hd1 (∇ φ x) y
    have ha_pos : 0 < |a| := by rw [ha_eq]; positivity
    have ha_ne : a ≠ 0 := abs_pos.mp ha_pos
    have hd1_half : |d₁| ≤ |a| / 2 := by
      have ht1 := abs_sub_firstOrderTaylor_le (hφ.of_le (by norm_num)) hx hy_lt
      rw [show φ (x + y) - φ x - ⟪∇ φ x, y⟫_ℝ = d₁ by rw [hpos_eq]; ring] at ht1
      exact (ht1.trans (half_supNorm_two_mul_sq_le_half_norm_grad hxR hy_nc)).trans_eq
        (by rw [ha_eq]; ring)
    have hd2_half : |d₂| ≤ |-a| / 2 := by
      have ht1 := abs_sub_firstOrderTaylor_le (hφ.of_le (by norm_num)) hx
        (y := -y) (by simpa [norm_neg] using hy_lt)
      simp only [← sub_eq_add_neg, inner_neg_right, norm_neg] at ht1
      rw [show φ (x - y) - φ x - -⟪∇ φ x, y⟫_ℝ = d₂ by rw [hneg_eq]; ring] at ht1
      exact (ht1.trans (half_supNorm_two_mul_sq_le_half_norm_grad hxR hy_nc)).trans_eq
        (by rw [abs_neg, ha_eq]; ring)
    have hrem1 := hcone a d₁ ha_ne hd1_half
    have hrem2 := hcone (-a) d₂ (neg_ne_zero.mpr ha_ne) hd2_half
    rw [pLaplaceVec_neg, abs_neg, ← hneg_eq] at hrem2
    rw [← hpos_eq] at hrem1
    set R₁ := pLaplaceVec p (φ (x + y) - φ x) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * d₁ -
      ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * d₁ ^ 2
    set R₂ := pLaplaceVec p (φ (x - y) - φ x) - -pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * d₂ -
      ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * (-a) * d₂ ^ 2
    have hident : pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
        (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ =
        (p - 1) * |a| ^ (p - 2) * (e₁ + e₂) +
          ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
            ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂)) + (R₁ + R₂) := by
      dsimp only [R₁, R₂, d₁, d₂, B]; ring
    have hv_p4 : ‖∇ φ x‖ ^ (p - 4) ≤ m ^ (p - 4) :=
      Real.rpow_le_rpow_of_nonpos hgrad hmv (by linarith only [hp4])
    have ha_rpow : ∀ q : ℝ, |a| ^ q = ‖∇ φ x‖ ^ q * ‖y‖ ^ q := fun q ↦ by
      rw [ha_eq, Real.mul_rpow hv_pos.le hy_pos.le]
    have hy_pow_add : ∀ (q : ℝ) (k : ℕ), ‖y‖ ^ q * ‖y‖ ^ k = ‖y‖ ^ (q + (k : ℝ)) := fun q k ↦ by
      rw [← Real.rpow_natCast ‖y‖ k, ← Real.rpow_add hy_pos]
    have ht1 : |(p - 1) * |a| ^ (p - 2) * (e₁ + e₂)| ≤
        (((p - 1) / 12) * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) := by
      have hp1_nn : 0 ≤ p - 1 := (sub_pos.mpr hp).le
      rw [abs_mul, abs_mul, abs_of_nonneg hp1_nn,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _), ha_rpow (p - 2)]
      have hv_split : ‖∇ φ x‖ ^ (p - 2) ≤ M₁ ^ 2 * m ^ (p - 4) := by
        rw [show p - 2 = (2 : ℕ) + (p - 4) by push_cast; ring, Real.rpow_add hv_pos,
          Real.rpow_natCast]
        exact mul_le_mul (pow_le_pow_left₀ hv_pos.le hv_le 2) hv_p4 (by positivity)
          (by positivity)
      have he12 : |e₁ + e₂| ≤ (1 / 12) * M₁ * ‖y‖ ^ 4 := (abs_add_le _ _).trans he_sum
      calc (p - 1) * (‖∇ φ x‖ ^ (p - 2) * ‖y‖ ^ (p - 2)) * |e₁ + e₂|
          ≤ (p - 1) * ((M₁ ^ 2 * m ^ (p - 4)) * ‖y‖ ^ (p - 2)) * ((1 / 12) * M₁ * ‖y‖ ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hv_split (Real.rpow_nonneg hy_pos.le _)) hp1_nn)
              he12 (abs_nonneg _) (by positivity)
        _ = (((p - 1) / 12) * M₁ ^ 3) * m ^ (p - 4) * (‖y‖ ^ (p - 2) * ‖y‖ ^ 4) := by ring
        _ = (((p - 1) / 12) * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) := by
            rw [hy_pow_add, show p - 2 + (4 : ℕ) = p + 2 by push_cast; ring]
    have ht2 : |((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
          ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂))| ≤
        ((p - 1) * |p - 2| * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) := by
      have hp1_nn : 0 ≤ p - 1 := (sub_pos.mpr hp).le
      have hcoef : |(p - 1) * (p - 2) / 2| = (p - 1) * |p - 2| / 2 := by
        rw [abs_div, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg hp1_nn]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, hcoef,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
      have ha41 : |a| ^ (p - 4) * |a| = ‖∇ φ x‖ ^ (p - 3) * ‖y‖ ^ (p - 3) := by
        rw [← Real.rpow_add_one ha_pos.ne', show p - 4 + 1 = p - 3 by ring, ha_rpow]
      have hv_split : ‖∇ φ x‖ ^ (p - 3) ≤ M₁ * m ^ (p - 4) := by
        rw [show p - 3 = 1 + (p - 4) by ring, Real.rpow_add hv_pos, Real.rpow_one]
        exact mul_le_mul hv_le hv_p4 (by positivity) hM₁_pos.le
      have hprod : |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| ≤ (2 * M₁ * ‖y‖ ^ 2) * (M₁ * ‖y‖ ^ 3) :=
        mul_le_mul h2B h2c (abs_nonneg _) (by positivity)
      calc ((p - 1) * |p - 2| / 2) * |a| ^ (p - 4) * |a| *
              (|2 * B + e₁ + e₂| * |2 * c + e₁ - e₂|)
          = ((p - 1) * |p - 2| / 2) * (‖∇ φ x‖ ^ (p - 3) * ‖y‖ ^ (p - 3)) *
              (|2 * B + e₁ + e₂| * |2 * c + e₁ - e₂|) := by
            rw [mul_assoc ((p - 1) * |p - 2| / 2), ha41]
        _ ≤ ((p - 1) * |p - 2| / 2) * ((M₁ * m ^ (p - 4)) * ‖y‖ ^ (p - 3)) *
              ((2 * M₁ * ‖y‖ ^ 2) * (M₁ * ‖y‖ ^ 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hv_split (Real.rpow_nonneg hy_pos.le _))
                (by positivity))
              hprod (by positivity) (by positivity)
        _ = ((p - 1) * |p - 2| * M₁ ^ 3) * m ^ (p - 4) * (‖y‖ ^ (p - 3) * ‖y‖ ^ 5) := by ring
        _ = ((p - 1) * |p - 2| * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) := by
            rw [hy_pow_add, show p - 3 + (5 : ℕ) = p + 2 by push_cast; ring]
    have ht3 : |R₁ + R₂| ≤ (2 * C_c * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) := by
      have hd1_3 : |d₁| ^ 3 ≤ M₁ ^ 3 * ‖y‖ ^ 6 :=
        (pow_le_pow_left₀ (abs_nonneg d₁) hBce1 3).trans_eq (by ring)
      have hd2_3 : |d₂| ^ 3 ≤ M₁ ^ 3 * ‖y‖ ^ 6 :=
        (pow_le_pow_left₀ (abs_nonneg d₂) hBce2 3).trans_eq (by ring)
      calc |R₁ + R₂| ≤ |R₁| + |R₂| := abs_add_le _ _
        _ ≤ C_c * |a| ^ (p - 4) * |d₁| ^ 3 + C_c * |a| ^ (p - 4) * |d₂| ^ 3 :=
            add_le_add hrem1 hrem2
        _ = C_c * (‖∇ φ x‖ ^ (p - 4) * ‖y‖ ^ (p - 4)) * (|d₁| ^ 3 + |d₂| ^ 3) := by
            rw [ha_rpow (p - 4)]; ring
        _ ≤ C_c * (m ^ (p - 4) * ‖y‖ ^ (p - 4)) * (M₁ ^ 3 * ‖y‖ ^ 6 + M₁ ^ 3 * ‖y‖ ^ 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hv_p4 (Real.rpow_nonneg hy_pos.le _)) hCc_pos.le)
              (add_le_add hd1_3 hd2_3) (by positivity) (by positivity)
        _ = (2 * C_c * M₁ ^ 3) * m ^ (p - 4) * (‖y‖ ^ (p - 4) * ‖y‖ ^ 6) := by ring
        _ = (2 * C_c * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) := by
            rw [hy_pow_add, show p - 4 + (6 : ℕ) = p + 2 by push_cast; ring]
    have hnum : |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
          (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| ≤
        C * (m ^ (p - 4) + 1) * ‖y‖ ^ (p + 2) := by
      rw [hident]
      have hsum := ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
        (add_le_add (add_le_add ht1 ht2) ht3)
      have hlin : (((p - 1) / 12) * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) +
            ((p - 1) * |p - 2| * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) +
            (2 * C_c * M₁ ^ 3) * m ^ (p - 4) * ‖y‖ ^ (p + 2) =
          (((p - 1) / 12 + (p - 1) * |p - 2| + 2 * C_c) * M₁ ^ 3) *
            m ^ (p - 4) * ‖y‖ ^ (p + 2) := by ring
      have hC_ge : ((p - 1) / 12 + (p - 1) * |p - 2| + 2 * C_c) * M₁ ^ 3 ≤ C :=
        le_add_of_nonneg_right zero_le_one
      have hm_le : m ^ (p - 4) ≤ m ^ (p - 4) + 1 := le_add_of_nonneg_right zero_le_one
      exact (hsum.trans_eq hlin).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hC_ge hm_le (Real.rpow_nonneg hgrad.le _) hC_pos.le)
        (Real.rpow_nonneg hy_pos.le _))
    rw [symmSecondDiffPLap_def, ← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
    exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy_pos.le _)).trans_eq
      (by rw [mul_div_assoc, ← Real.rpow_sub hy_pos, show p + 2 - p = 2 by ring, Real.rpow_two])

/-- Real-line specialization (Lemma 3.13 and Eq. (2.10), `2023-03-04-OrdersMVP.tex:464,1123-1148`)
of the 1D quadratic Taylor approximation for all `1 < p`. -/
theorem exists_abs_symmSecondDiffPLap_sub_real_le {p : ℝ} (hp : 1 < p) {x₀ R : ℝ} (hR : R < 1)
    {φ : ℝ → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {x r : ℝ}, x ∈ Metric.ball x₀ (R / 2) → 0 < r → r < noncritRadius1D x₀ R φ →
      |symmSecondDiffPLap p φ x r - (p - 1) * |deriv φ x| ^ (p - 2) * iteratedDeriv 2 φ x| ≤
        C * ((gradInfNorm (Metric.ball x₀ R) φ) ^ (p - 4) + 1) * r ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_classicalPLaplacian_le_of_finrank_eq_one
      (Module.finrank_self ℝ) hp hR hφ hgrad
  refine ⟨C, hC_pos, fun {x r} hx hr0 hr_nc ↦ ?_⟩
  have hmv : gradInfNorm (Metric.ball x₀ R) φ ≤ ‖∇ φ x‖ :=
    gradInfNorm_le (Metric.ball_subset_ball (by linarith [noncritRadius1D_le_half x₀ R φ]) hx)
  have hderiv_ne : deriv φ x ≠ 0 := by
    rw [← gradient_eq_deriv']; exact norm_pos_iff.mp (hgrad.trans_le hmv)
  have hbase := hC hx hr0.ne' (by simpa [Real.norm_of_nonneg hr0.le] using hr_nc)
  rwa [classicalPLaplacian_real_eq hp φ x (fun _ ↦ hderiv_ne), Real.norm_of_nonneg hr0.le] at hbase

section OneDimOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma exists_pv_integral_ball_sub_classicalPLaplacian_le_of_finrank_eq_one
    (hd1 : Module.finrank ℝ E = 1) {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius1D x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        IntegrableOn (fun y : E ↦
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
          (Metric.ball (0 : E) r) volume ∧
          Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
              pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
            (𝓝[>] 0)
            (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
          |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
                symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
              (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
                r ^ (p * (1 - s))| ≤ C * r ^ (2 + p * (1 - s)) := by
  have hd : 1 ≤ Module.finrank ℝ E := by omega
  obtain ⟨B₀, hB₀_pos, hB₀⟩ :=
    exists_abs_symmSecondDiffPLap_sub_classicalPLaplacian_le_of_finrank_eq_one hd1 hp hR hφ hgrad
  let B : ℝ := B₀ * ((gradInfNorm (Metric.ball x₀ R) φ) ^ (p - 4) + 1)
  have hB_pos : 0 < B := mul_pos hB₀_pos
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hgrad.le _) one_pos)
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hden : 0 < 2 + p * (1 - s) := by nlinarith
  obtain ⟨hd_pos, hv1_pos⟩ := volume_real_ball_one_pos (E := E) hd
  refine ⟨(((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1)) /
      (2 * (2 + p * (1 - s)))) * B, by positivity, fun {r} hr0 hr_nc {x} hx ↦ ?_⟩
  have hrR : r < R / 2 := hr_nc.trans_le (noncritRadius1D_le_half x₀ R φ)
  have hmv : gradInfNorm (Metric.ball x₀ R) φ ≤ ‖∇ φ x‖ :=
    gradInfNorm_le (Metric.ball_subset_ball (by linarith) hx)
  have hv0 : ∇ φ x ≠ 0 := norm_pos_iff.mp (hgrad.trans_le hmv)
  refine integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise hd hs₁ hp (by nlinarith)
    (hφ.of_le (by norm_num)) hx hr0 hrR (fun _ ↦ hv0) fun y hy ↦ ?_
  rw [hessian_term_eq_classicalPLaplacian_of_finrank_eq_one hd1 hp φ x hy.2 (fun _ ↦ hv0),
    Real.rpow_two]
  exact hB₀ hx hy.2 ((by simpa [mem_ball_zero_iff] using hy.1 : ‖y‖ < r).trans hr_nc)

/-- One-dimensional local quadratic expansion (Theorem 2.5, local part, Eq. (2.11),
`2023-03-04-OrdersMVP.tex:468-477`) for all `1 < p` away from critical points
(`0 < r < noncritRadius1D x₀ R φ`). -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_le_of_finrank_eq_one
    (hd1 : Module.finrank ℝ E = 1) {p : ℝ} (hp : 1 < p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius1D x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 ∧
          |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 := by
  have hd : 1 ≤ Module.finrank ℝ E := by omega
  obtain ⟨B₀, hB₀_pos, hB₀⟩ :=
    exists_abs_symmSecondDiffPLap_sub_classicalPLaplacian_le_of_finrank_eq_one hd1 hp hR hφ hgrad
  let B : ℝ := B₀ * ((gradInfNorm (Metric.ball x₀ R) φ) ^ (p - 4) + 1)
  have hB_pos : 0 < B := mul_pos hB₀_pos
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hgrad.le _) one_pos)
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  let C₁ : ℝ := asympExpPLapConst p E * B
  let C₂ : ℝ := (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
      ((Module.finrank ℝ E : ℝ) + p + 2)) * B
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {r} hr0 hr_nc {x} hx ↦ ?_⟩
  have hrR : r < R / 2 := hr_nc.trans_le (noncritRadius1D_le_half x₀ R φ)
  have hmv : gradInfNorm (Metric.ball x₀ R) φ ≤ ‖∇ φ x‖ :=
    gradInfNorm_le (Metric.ball_subset_ball (by linarith) hx)
  have hv0 : ∇ φ x ≠ 0 := norm_pos_iff.mp (hgrad.trans_le hmv)
  obtain ⟨hsph, hball⟩ := asympExpPLap_sub_classicalPLaplacian_le_of_pointwise (p := p) (γ := 2)
    hd hp (by linarith) (hφ.of_le (by norm_num)) hx hr0 hrR (fun _ ↦ hv0) fun y hy ↦ by
      rw [hessian_term_eq_classicalPLaplacian_of_finrank_eq_one hd1 hp φ x hy.2 (fun _ ↦ hv0),
        Real.rpow_two]
      exact hB₀ hx hy.2 ((mem_closedBall_zero_iff.mp hy.1).trans_lt hr_nc)
  rw [Real.rpow_two] at hsph hball
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r))⟩

/-- One-dimensional nonlocal fractional expansion (Theorem 2.5, nonlocal part,
`2023-03-04-OrdersMVP.tex:468-477`) of order `O(r ^ (2 + p * (1 - s)))` for all `1 < p` and
`0 < s < 1` away from critical points. -/
theorem exists_negFracPLaplacianPV_sub_asympExpFracPLap_le_of_finrank_eq_one
    (hd1 : Module.finrank ℝ E = 1) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius1D x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
          C * r ^ (2 + p * (1 - s)) :=
  exists_negFracPLaplacianPV_sub_asympExpFracPLap_of_pv_and_local (by omega) hs₀ hs₁ hp
    (noncritRadius1D_le_half x₀ R φ) (hφ.of_le (by norm_num)) hφ_meas hbdd
    (exists_pv_integral_ball_sub_classicalPLaplacian_le_of_finrank_eq_one hd1 hs₁ hp hR hφ hgrad)
    (exists_asympExpPLap_sub_classicalPLaplacian_le_of_finrank_eq_one hd1 hp hR hφ hgrad |>.imp
      fun C ⟨hC_pos, hC⟩ ↦ ⟨hC_pos, fun {_} hr0 hr_nc {_} hx ↦ by
        rw [Real.rpow_two]; exact hC hr0 hr_nc hx⟩)

/-- Full Theorem 2.5 (`2023-03-04-OrdersMVP.tex:468-477`) in dimension `1`: quadratic convergence
of both local and nonlocal asymptotic expansions uniformly on `ball x₀ (R / 2)` for every `1 < p`
and `0 < s < 1` when `∇ φ` is non-vanishing on `closure (ball x₀ R)`. -/
theorem asympExp_one_dim_convergence (hd1 : Module.finrank ℝ E = 1)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p)
    {x₀ : E} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hcont : ContinuousOn (∇ φ) (closure (Metric.ball x₀ R)))
    (hne : ∀ z ∈ closure (Metric.ball x₀ R), ∇ φ z ≠ 0) :
    0 < noncritRadius1D x₀ R φ ∧
      ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius1D x₀ R φ →
        ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
          |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 ∧
            |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ 2 ∧
            |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
              C * r ^ (2 + p * (1 - s)) := by
  have hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ :=
    gradInfNorm_pos_of_continuousOn_closure Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hR0) hcont hne
  have hR_nc : 0 < noncritRadius1D x₀ R φ := noncritRadius1D_pos hR0 hgrad
  obtain ⟨C₁, hC₁_pos, hloc⟩ :=
    exists_asympExpPLap_sub_classicalPLaplacian_le_of_finrank_eq_one hd1 hp hR1 hφ hgrad
  obtain ⟨C₂, _, hnl⟩ :=
    exists_negFracPLaplacianPV_sub_asympExpFracPLap_le_of_finrank_eq_one
      hd1 hs₀ hs₁ hp hR1 hφ hφ_meas hbdd hgrad
  refine ⟨hR_nc, max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun {r} hr0 hr_nc {x} hx ↦ ?_⟩
  obtain ⟨hsph, hball⟩ := hloc hr0 hr_nc hx
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)),
    (hnl hr0 hr_nc hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))⟩

end OneDimOperators
end OneDimTheory

/-! ### Section 4: Main Uniform and Non-Critical Asymptotic Expansion Theorems -/

section MainTheorems

/-- Uniform convergence order `\nu(p)` from Eq. (2.3) (`2023-03-04-OrdersMVP.tex:379-385`): equals
`2` when `p = 2` or `4 ≤ p`, and `p - 2` when `2 < p < 4`. -/
def unifConvOrder (p : ℝ) : ℝ := if p = 2 ∨ 4 ≤ p then 2 else p - 2

/-- Unfolding lemma for `unifConvOrder`. -/
theorem unifConvOrder_def (p : ℝ) :
    unifConvOrder p = if p = 2 ∨ 4 ≤ p then 2 else p - 2 := by rfl

/-- Evaluation of `unifConvOrder` at `p = 2`. -/
@[simp, grind =]
theorem unifConvOrder_two : unifConvOrder 2 = 2 := by simp [unifConvOrder_def]

/-- Evaluation of `unifConvOrder` for `4 ≤ p`. -/
theorem unifConvOrder_of_four_le {p : ℝ} (hp : 4 ≤ p) : unifConvOrder p = 2 := by
  rw [unifConvOrder_def]; split_ifs with h
  · rfl
  · exact False.elim (h (Or.inr hp))

/-- Evaluation of `unifConvOrder` for `2 < p < 4`. -/
theorem unifConvOrder_of_two_lt_lt_four {p : ℝ} (hp2 : 2 < p) (hp4 : p < 4) :
    unifConvOrder p = p - 2 := by
  rw [unifConvOrder_def]; split_ifs with h
  · rcases h with rfl | h4 <;> linarith
  · rfl

/-- Positivity of `unifConvOrder p` for `2 ≤ p`. -/
theorem unifConvOrder_pos {p : ℝ} (hp : 2 ≤ p) : 0 < unifConvOrder p := by
  rw [unifConvOrder_def]; split_ifs with h
  · exact two_pos
  · push Not at h; have := lt_of_le_of_ne hp h.1.symm; linarith

/-- Non-critical convergence exponent predicate `\gamma` from Eq. (2.6)
(`2023-03-04-OrdersMVP.tex:416-422`): `\gamma = 2` when `p = 2` or `3 \le p`,
`\gamma \in (1, p - 1)` when `2 < p < 3`, and `\gamma \in (0, p - 1)` when `1 < p < 2`. -/
def IsNoncritConvOrder (p γ : ℝ) : Prop :=
  ((p = 2 ∨ 3 ≤ p) ∧ γ = 2) ∨
    (2 < p ∧ p < 3 ∧ 1 < γ ∧ γ < p - 1) ∨
    (1 < p ∧ p < 2 ∧ 0 < γ ∧ γ < p - 1)

/-- Definitional unfolding of `IsNoncritConvOrder`. -/
theorem isNoncritConvOrder_def (p γ : ℝ) :
    IsNoncritConvOrder p γ =
      (((p = 2 ∨ 3 ≤ p) ∧ γ = 2) ∨
        (2 < p ∧ p < 3 ∧ 1 < γ ∧ γ < p - 1) ∨
        (1 < p ∧ p < 2 ∧ 0 < γ ∧ γ < p - 1)) := by rfl

/-- Characterization equivalence for `IsNoncritConvOrder`. -/
@[grind =]
theorem isNoncritConvOrder_iff {p γ : ℝ} :
    IsNoncritConvOrder p γ ↔
      ((p = 2 ∨ 3 ≤ p) ∧ γ = 2) ∨
        (2 < p ∧ p < 3 ∧ 1 < γ ∧ γ < p - 1) ∨
        (1 < p ∧ p < 2 ∧ 0 < γ ∧ γ < p - 1) := by rfl

/-- Every `(p, γ)` satisfying `IsNoncritConvOrder p γ` has `1 < p` and `0 < γ`. -/
theorem IsNoncritConvOrder.one_lt_and_pos {p γ : ℝ} (h : IsNoncritConvOrder p γ) :
    1 < p ∧ 0 < γ := by
  rcases h with ⟨rfl | hp3, rfl⟩ | ⟨hp2, _, hγ1, _⟩ | ⟨hp1, _, hγ0, _⟩ <;>
    exact ⟨by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma exists_pv_unif_three_le_four (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp3 : 3 ≤ p) (hp4 : p ≤ 4)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      IntegrableOn (fun y : E ↦
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (p - 2 + p * (1 - s)) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four hp3 hp4 hR hφ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hden : 0 < p - 2 + p * (1 - s) := by nlinarith
  obtain ⟨hd_pos, hv1_pos⟩ := volume_real_ball_one_pos (E := E) hd
  refine ⟨(((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1)) /
      (2 * (p - 2 + p * (1 - s)))) * B, by positivity, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  exact integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise hd hs₁ (by linarith)
    (by nlinarith) (hφ.of_le (by norm_num)) hx hr0 hrR (fun hlt ↦ absurd hlt (by linarith))
    fun y hy ↦ hB hx ⟨Metric.ball_subset_ball hrR.le hy.1, hy.2⟩

private lemma exists_local_unif_three_le_four (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 4) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (p - 2) ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (p - 2) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_three_le_four hp3 hp4 hR hφ
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  let C₁ : ℝ := asympExpPLapConst p E * B
  let C₂ : ℝ := (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
      ((Module.finrank ℝ E : ℝ) + p + (p - 2))) * B
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {r} hr0 hrR {x} hx ↦ ?_⟩
  obtain ⟨hsph, hball⟩ := asympExpPLap_sub_classicalPLaplacian_le_of_pointwise
    (p := p) (γ := p - 2) hd (by linarith) (by linarith) (hφ.of_le (by norm_num)) hx hr0 hrR
    (fun hlt ↦ absurd hlt (by linarith)) fun y hy ↦ by
      have hy_lt : ‖y‖ < R / 2 := (mem_closedBall_zero_iff.mp hy.1).trans_lt hrR
      exact hB hx ⟨by simpa [mem_ball_zero_iff] using hy_lt, hy.2⟩
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))⟩

private lemma exists_pv_unif (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp : 2 ≤ p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      IntegrableOn (fun y : E ↦
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (unifConvOrder p + p * (1 - s)) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [unifConvOrder_two]
    exact exists_pv_integral_ball_sub_classicalPLaplacian_le_two hd hs₁ hφ
  · rcases le_or_gt 4 p with hp4 | hp4
    · rw [unifConvOrder_of_four_le hp4]
      exact exists_pv_integral_ball_sub_classicalPLaplacian_le_of_four_le hd hs₁ hp4 hR hφ
    · rw [unifConvOrder_of_two_lt_lt_four hp2 hp4]
      rcases le_or_gt p 3 with hp3 | hp3
      · exact exists_pv_integral_ball_sub_classicalPLaplacian_le_of_two_le_three
          hd hs₁ hp2.le hp3 hR hφ
      · exact exists_pv_unif_three_le_four hd hs₁ hp3.le hp4.le hR hφ

/-- Uniform local sphere and ball asymptotic expansion (Theorem 2.1, Eq. (2.4),
`2023-03-04-OrdersMVP.tex:387-391`) for all `2 ≤ p` without gradient non-vanishing hypotheses. -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_unif (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 2 ≤ p) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ unifConvOrder p ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ unifConvOrder p := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [unifConvOrder_two]
    exact (exists_asympExpPLap_sub_classicalPLaplacian_le_two hd hφ).imp
      fun C ⟨hpos, hC⟩ ↦ ⟨hpos, fun {_} hr0 hrR {_} hx ↦ by rw [Real.rpow_two]; exact hC hr0 hrR hx⟩
  · rcases le_or_gt 4 p with hp4 | hp4
    · rw [unifConvOrder_of_four_le hp4]
      exact (exists_asympExpPLap_sub_classicalPLaplacian_le_of_four_le hd hp4 hR hφ).imp
        fun C ⟨hpos, hC⟩ ↦ ⟨hpos, fun {_} hr0 hrR {_} hx ↦ by
          rw [Real.rpow_two]; exact hC hr0 hrR hx⟩
    · rw [unifConvOrder_of_two_lt_lt_four hp2 hp4]
      rcases le_or_gt p 3 with hp3 | hp3
      · exact exists_asympExpPLap_sub_classicalPLaplacian_le_of_two_le_three hd hp2.le hp3 hR hφ
      · exact exists_local_unif_three_le_four hd hp3.le hp4.le hR hφ

/-- Uniform nonlocal fractional asymptotic expansion (Theorem 2.1, Eq. (2.5),
`2023-03-04-OrdersMVP.tex:387-396`) for all `2 ≤ p` and `0 < s < 1` without gradient non-vanishing
hypotheses. -/
theorem exists_negFracPLaplacianPV_sub_asympExpFracPLap_unif (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
        C * r ^ (unifConvOrder p + p * (1 - s)) :=
  exists_negFracPLaplacianPV_sub_asympExpFracPLap_of_pv_and_local hd hs₀ hs₁ (by linarith) le_rfl
    (hφ.of_le (by norm_num)) hφ_meas hbdd (exists_pv_unif hd hs₁ hp hR hφ)
    (exists_asympExpPLap_sub_classicalPLaplacian_unif hd hp hR hφ)

/-- Combined Theorem 2.1 (`2023-03-04-OrdersMVP.tex:387-396`) packaging uniform local (Eq. (2.4))
and nonlocal (Eq. (2.5)) convergence for all `2 ≤ p` and `0 < s < 1`. -/
theorem asympExp_uniform_convergence (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ unifConvOrder p ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ unifConvOrder p ∧
        |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
          C * r ^ (unifConvOrder p + p * (1 - s)) := by
  obtain ⟨C₁, hC₁_pos, hloc⟩ := exists_asympExpPLap_sub_classicalPLaplacian_unif hd hp hR hφ
  obtain ⟨C₂, _, hnl⟩ :=
    exists_negFracPLaplacianPV_sub_asympExpFracPLap_unif hd hs₀ hs₁ hp hR hφ hφ_meas hbdd
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  obtain ⟨hsph, hball⟩ := hloc hr0 hrR hx
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    (hnl hr0 hrR hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))⟩

private lemma exists_pv_noncrit (hd : 1 ≤ Module.finrank ℝ E) {s p γ : ℝ} (hs₁ : s < 1)
    (hγ : IsNoncritConvOrder p γ) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        IntegrableOn (fun y : E ↦
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
          (Metric.ball (0 : E) r) volume ∧
          Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
              pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
            (𝓝[>] 0)
            (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
          |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
                symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
              (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
                r ^ (p * (1 - s))| ≤ C * r ^ (γ + p * (1 - s)) := by
  have hhalf := noncritRadius_le_half x₀ R φ
  rcases hγ with ⟨rfl | hp3, rfl⟩ | ⟨hp2, hp3, hγ1, hγp⟩ | ⟨hp1, hp2, hγ0, hγp⟩
  · obtain ⟨C, hC_pos, hC⟩ := exists_pv_integral_ball_sub_classicalPLaplacian_le_two hd hs₁ hφ
    exact ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ hC hr0 (hr_nc.trans_le hhalf) hx⟩
  · rcases le_or_gt 4 p with hp4 | hp4
    · obtain ⟨C, hC_pos, hC⟩ :=
        exists_pv_integral_ball_sub_classicalPLaplacian_le_of_four_le hd hs₁ hp4 hR hφ
      exact ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ hC hr0 (hr_nc.trans_le hhalf) hx⟩
    · exact exists_pv_integral_ball_sub_classicalPLaplacian_le_of_three_lt_four
        hd hs₁ hp3 hp4 hR hφ hgrad
  · obtain ⟨C, hC_pos, hC⟩ := exists_pv_integral_ball_sub_classicalPLaplacian_le_of_two_lt_three
      (β := γ - 1) hd hs₁ hp2 hp3 (by linarith) (by linarith) hR hφ hgrad
    refine ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ ?_⟩
    simpa [show 1 + (γ - 1) + p * (1 - s) = γ + p * (1 - s) by ring] using
      hC hr0 (hr_nc.trans_le hhalf) hx
  · obtain ⟨C, hC_pos, hC⟩ := exists_pv_integral_ball_sub_classicalPLaplacian_le_of_one_lt_two
      (β := γ) hd hs₁ hp1 hp2 hγ0 hγp hR hφ hgrad
    exact ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ hC hr0 (hr_nc.trans_le hhalf) hx⟩

/-- Non-critical local sphere and ball asymptotic expansion (Theorem 2.3, Eq. (2.8),
`2023-03-04-OrdersMVP.tex:424-432`) for all `(p, γ)` satisfying `IsNoncritConvOrder p γ`. -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_noncrit (hd : 1 ≤ Module.finrank ℝ E)
    {p γ : ℝ} (hγ : IsNoncritConvOrder p γ) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ γ ∧
          |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ γ := by
  have hhalf := noncritRadius_le_half x₀ R φ
  rcases hγ with ⟨rfl | hp3, rfl⟩ | ⟨hp2, hp3, hγ1, hγp⟩ | ⟨hp1, hp2, hγ0, hγp⟩
  · obtain ⟨C, hC_pos, hC⟩ := exists_asympExpPLap_sub_classicalPLaplacian_le_two hd hφ
    exact ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ by
      rw [Real.rpow_two]; exact hC hr0 (hr_nc.trans_le hhalf) hx⟩
  · rcases le_or_gt 4 p with hp4 | hp4
    · obtain ⟨C, hC_pos, hC⟩ :=
        exists_asympExpPLap_sub_classicalPLaplacian_le_of_four_le hd hp4 hR hφ
      exact ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ by
        rw [Real.rpow_two]; exact hC hr0 (hr_nc.trans_le hhalf) hx⟩
    · obtain ⟨C, hC_pos, hC⟩ :=
        exists_asympExpPLap_sub_classicalPLaplacian_le_of_three_lt_four hd hp3 hp4 hR hφ hgrad
      exact ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ by rw [Real.rpow_two]; exact hC hr0 hr_nc hx⟩
  · obtain ⟨C, hC_pos, hC⟩ := exists_asympExpPLap_sub_classicalPLaplacian_le_of_two_lt_three
      (β := γ - 1) hd hp2 hp3 (by linarith) (by linarith) hR hφ hgrad
    refine ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ ?_⟩
    simpa [show 1 + (γ - 1) = γ by ring] using hC hr0 (hr_nc.trans_le hhalf) hx
  · obtain ⟨C, hC_pos, hC⟩ := exists_asympExpPLap_sub_classicalPLaplacian_le_of_one_lt_two
      (β := γ) hd hp1 hp2 hγ0 hγp hR hφ hgrad
    exact ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦ hC hr0 (hr_nc.trans_le hhalf) hx⟩

/-- Non-critical nonlocal fractional asymptotic expansion (Theorem 2.3, Eq. (2.9),
`2023-03-04-OrdersMVP.tex:424-437`) for all `(p, γ)` satisfying `IsNoncritConvOrder p γ` and
`0 < s < 1`. -/
theorem exists_negFracPLaplacianPV_sub_asympExpFracPLap_noncrit (hd : 1 ≤ Module.finrank ℝ E)
    {s p γ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : IsNoncritConvOrder p γ)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
          C * r ^ (γ + p * (1 - s)) :=
  exists_negFracPLaplacianPV_sub_asympExpFracPLap_of_pv_and_local hd hs₀ hs₁
    hγ.one_lt_and_pos.1 (noncritRadius_le_half x₀ R φ) (hφ.of_le (by norm_num)) hφ_meas hbdd
    (exists_pv_noncrit hd hs₁ hγ hR hφ hgrad)
    (exists_asympExpPLap_sub_classicalPLaplacian_noncrit hd hγ hR hφ hgrad)

/-- Full Theorem 2.3 (`2023-03-04-OrdersMVP.tex:424-437`) away from critical points (`2 ≤ dim E`,
`∇ φ ≠ 0` on `closure (ball x₀ R)`): proves `0 < noncritRadius x₀ R φ` and establishes both
Eq. (2.8) and Eq. (2.9) on `ball x₀ (noncritRadius x₀ R φ / 2)` for every
`0 < r < noncritRadius x₀ R φ`. -/
theorem asympExp_noncrit_convergence (hd : 2 ≤ Module.finrank ℝ E)
    {s p γ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hγ : IsNoncritConvOrder p γ)
    {x₀ : E} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hcont : ContinuousOn (∇ φ) (closure (Metric.ball x₀ R)))
    (hne : ∀ z ∈ closure (Metric.ball x₀ R), ∇ φ z ≠ 0) :
    0 < noncritRadius x₀ R φ ∧
      ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
        ∀ {x : E}, x ∈ Metric.ball x₀ (noncritRadius x₀ R φ / 2) →
          |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ γ ∧
            |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ γ ∧
            |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤
              C * r ^ (γ + p * (1 - s)) := by
  have hd1 : 1 ≤ Module.finrank ℝ E := Nat.one_le_of_lt hd
  have hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ :=
    gradInfNorm_pos_of_continuousOn_closure Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hR0) hcont hne
  have hR_nc : 0 < noncritRadius x₀ R φ := noncritRadius_pos hR0 hgrad
  obtain ⟨C₁, hC₁_pos, hloc⟩ :=
    exists_asympExpPLap_sub_classicalPLaplacian_noncrit hd1 hγ hR1 hφ hgrad
  obtain ⟨C₂, _, hnl⟩ :=
    exists_negFracPLaplacianPV_sub_asympExpFracPLap_noncrit
      hd1 hs₀ hs₁ hγ hR1 hφ hφ_meas hbdd hgrad
  refine ⟨hR_nc, max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun {r} hr0 hr_nc {x} hx ↦ ?_⟩
  have hxR2 : x ∈ Metric.ball x₀ (R / 2) :=
    Metric.ball_subset_ball (by linarith [noncritRadius_le_half x₀ R φ]) hx
  obtain ⟨hsph, hball⟩ := hloc hr0 hr_nc hxR2
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    (hnl hr0 hr_nc hxR2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))⟩

end MainTheorems

/-! ### Section 5: Non-Vacuity `[Nontrivial]` Witnesses -/

section Witnesses

/-- In finite dimension, every globally `C^k` function belongs to `IsBoundedContDiffOn k Ω` on any
bounded set `Ω`. -/
theorem isBoundedContDiffOn_of_contDiff_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) {φ : E → ℝ} (hφ : ContDiff ℝ k φ) :
    IsBoundedContDiffOn k Ω φ := by
  refine isBoundedContDiffOn_iff.mpr ⟨hφ.contDiffOn, fun j hj ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩ
  exact ((isCompact_closedBall (0 : E) R).bddAbove_image
    ((hφ.continuous_iteratedFDeriv (Nat.cast_le.mpr hj)).norm.continuousOn)).mono
    (Set.image_mono hR)

/-- Positive `[Nontrivial]` witness for `IsNoncritConvOrder` in the singular subquadratic regime
`p = 3 / 2`, `γ = 1 / 4`. -/
theorem witness_isNoncritConvOrder_subquadratic : IsNoncritConvOrder (3 / 2) (1 / 4) := by
  rw [isNoncritConvOrder_iff]; right; right; norm_num

/-- Negative `[Nontrivial]` witness for `IsNoncritConvOrder`: `γ = 1` is inadmissible at
`p = 3 / 2`. -/
theorem witness_not_isNoncritConvOrder : ¬ IsNoncritConvOrder (3 / 2) 1 := by
  rw [isNoncritConvOrder_iff]; norm_num

/-- Joint concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: `φ(z) = sin(z_0)` on
`ball 0 (1 / 2)` satisfies all hypotheses of both `asympExp_uniform_convergence` (`p = 3`) and
`asympExp_noncrit_convergence` (`p = 3 / 2`, `γ = 1 / 4`) at `s = 1 / 2`. -/
theorem witness_sin_proj_euclideanFinTwo :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let φ : E₂ → ℝ := fun z ↦ Real.sin (z 0)
    IsBoundedContDiffOn 4 (Metric.ball (0 : E₂) (1 / 2)) φ ∧
      0 < noncritRadius (0 : E₂) (1 / 2) φ ∧
      (∃ C > 0, ∀ {r : ℝ}, 0 < r → r < (1 / 2 : ℝ) / 2 →
        ∀ {x : E₂}, x ∈ Metric.ball (0 : E₂) ((1 / 2 : ℝ) / 2) →
          |asympExpPLapSphere 3 φ r x - classicalPLaplacian 3 φ x| ≤ C * r ^ (1 : ℝ) ∧
            |negFracPLaplacianPV (1 / 2) 3 φ x - asympExpFracPLap (1 / 2) 3 φ r x| ≤
              C * r ^ (5 / 2 : ℝ)) ∧
      (∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius (0 : E₂) (1 / 2) φ →
        ∀ {x : E₂}, x ∈ Metric.ball (0 : E₂) (noncritRadius (0 : E₂) (1 / 2) φ / 2) →
          |asympExpPLapSphere (3 / 2) φ r x - classicalPLaplacian (3 / 2) φ x| ≤
            C * r ^ (1 / 4 : ℝ) ∧
            |negFracPLaplacianPV (1 / 2) (3 / 2) φ x -
                asympExpFracPLap (1 / 2) (3 / 2) φ r x| ≤ C * r ^ (1 : ℝ)) := by
  intro E₂ φ
  have hd : 2 ≤ Module.finrank ℝ E₂ := by simp [E₂]
  let L : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hsmooth : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n φ := Real.contDiff_sin.comp L.contDiff
  have hφ4 : IsBoundedContDiffOn 4 (Metric.ball (0 : E₂) (1 / 2)) φ :=
    isBoundedContDiffOn_of_contDiff_of_isBounded Metric.isBounded_ball hsmooth
  have hmeas : AEStronglyMeasurable φ volume :=
    (hsmooth (n := (0 : ℕ))).continuous.aestronglyMeasurable
  have hbdd : BddAbove ((fun z : E₂ ↦ |φ z|) '' Set.univ) :=
    ⟨1, by rintro _ ⟨z, _, rfl⟩; exact Real.abs_sin_le_one (z 0)⟩
  have hcont : ContinuousOn (∇ φ) (closure (Metric.ball (0 : E₂) (1 / 2))) :=
    ((hsmooth (n := (2 : ℕ))).continuous_gradient (by norm_num)).continuousOn
  have hne : ∀ z ∈ closure (Metric.ball (0 : E₂) (1 / 2)), ∇ φ z ≠ 0 := by
    intro z hz
    have hz_cb := closure_ball_subset_closedBall hz
    have hz0 : |z 0| ≤ 1 / 2 := (PiLp.norm_apply_le z 0).trans (mem_closedBall_zero_iff.mp hz_cb)
    let e₀ : E₂ := EuclideanSpace.single 0 1
    have hfderiv : fderiv ℝ φ z e₀ = Real.cos (z 0) := by
      change fderiv ℝ (Real.sin ∘ L) z e₀ = Real.cos (z 0)
      rw [((Real.hasDerivAt_sin (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv]
      simp [L, e₀, EuclideanSpace.coe_proj ℝ]
    have hcos_pos : 0 < Real.cos (z 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi, (abs_le.mp hz0).1],
        by linarith [Real.two_le_pi, (abs_le.mp hz0).2]⟩
    intro h0
    rw [TauCeti.gradient_eq_zero_iff] at h0
    rw [h0, zero_apply] at hfderiv; linarith
  obtain ⟨C_u, hCu_pos, hCu⟩ := asympExp_uniform_convergence (Nat.one_le_of_lt hd)
    (s := 1 / 2) (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ4 hmeas hbdd
  obtain ⟨hnc_pos, C_n, hCn_pos, hCn⟩ := asympExp_noncrit_convergence hd
    (s := 1 / 2) (by norm_num) (by norm_num) witness_isNoncritConvOrder_subquadratic
    (by norm_num) (by norm_num) hφ4 hmeas hbdd hcont hne
  have hnu3 : unifConvOrder 3 = 1 := by
    rw [unifConvOrder_of_two_lt_lt_four (by norm_num) (by norm_num)]; norm_num
  refine ⟨hφ4, hnc_pos, ⟨C_u, hCu_pos, fun {_} hr0 hrR {_} hx ↦ ?_⟩,
    ⟨C_n, hCn_pos, fun {_} hr0 hr_nc {_} hx ↦ ?_⟩⟩
  · obtain ⟨hs, _, hnl⟩ := hCu hr0 hrR hx
    rw [hnu3] at hs hnl
    rw [show (1 : ℝ) + 3 * (1 - 1 / 2) = 5 / 2 by norm_num] at hnl
    exact ⟨hs, hnl⟩
  · obtain ⟨hs, _, hnl⟩ := hCn hr0 hr_nc hx
    rw [show (1 / 4 : ℝ) + (3 / 2) * (1 - 1 / 2) = 1 by norm_num] at hnl
    exact ⟨hs, hnl⟩

/-- Negative gradient witness on `EuclideanSpace ℝ (Fin 2)`: `φ₀(z) = cos(z_0)` belongs to
`IsBoundedContDiffOn 4 (ball 0 (1 / 2))` (so `asympExp_uniform_convergence` applies for `2 ≤ p`),
yet `gradInfNorm (ball 0 (1 / 2)) φ₀ = 0` due to its critical point at `0`. -/
theorem witness_gradInfNorm_eq_zero_cos_proj :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let φ₀ : E₂ → ℝ := fun z ↦ Real.cos (z 0)
    IsBoundedContDiffOn 4 (Metric.ball (0 : E₂) (1 / 2)) φ₀ ∧
      gradInfNorm (Metric.ball (0 : E₂) (1 / 2)) φ₀ = 0 := by
  intro E₂ φ₀
  let L : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  refine ⟨isBoundedContDiffOn_of_contDiff_of_isBounded Metric.isBounded_ball
    (Real.contDiff_cos.comp L.contDiff), ?_⟩
  have hgrad0 : ∇ φ₀ 0 = 0 := by
    rw [TauCeti.gradient_eq_zero_iff]
    change fderiv ℝ (Real.cos ∘ L) 0 = 0
    rw [((Real.hasDerivAt_cos (L 0)).hasFDerivAt.comp (0 : E₂) L.hasFDerivAt).fderiv]
    ext v; simp [L]
  refine le_antisymm ?_ (gradInfNorm_nonneg _ _)
  have hle := gradInfNorm_le (φ := φ₀)
    (Metric.mem_ball_self (x := (0 : E₂)) (by norm_num : (0 : ℝ) < 1 / 2))
  rwa [hgrad0, norm_zero] at hle

end Witnesses

end Papers.arxiv_2303_02502
end
