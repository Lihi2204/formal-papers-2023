module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Hoan Nguyen, Werner Zellinger, Sergei
   V. Pereverzyev, "On regularized Radon-Nikodym differentiation", arXiv:2308.07887,
   https://arxiv.org/abs/2308.07887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2308_07887.SpectralFilters

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source Discrepancy Counterexamples for `arXiv:2308.07887v1`

This module constructs concrete, compiling counterexamples on genuine RKHS and Hilbert-space
carriers for statement discrepancies identified in `arXiv:2308.07887v1` (*On regularized
Radon-Nikodym differentiation*, Nguyen, Zellinger, and Pereverzyev):

1. **Lemma 2.1 (`sec_2_assum.tex:80` vs `sec_2_assum.tex:97`)**:
   `lemma2_1_linear_b0_counterexample` disproves the un-squared `b_0 / n` bound on `twoPointRKHS`
   (`b_0 = 200`, `n = m = 1`, `δ = 1 / 400`).
2. **Proposition 4.1(1) (`sec_4_error_es.tex:34-35`) & bounded `[0, c]` operator monotonicity**:
   `prop4_1_missing_qualification_counterexample` shows that `Proposition 4.1(1)` fails for the
   convergent regularization filter `g_λ(t) = (√λ + t)⁻¹` (`IsRegularizationFilter 1 1 1 1 g`,
   qualification `1 / 2 < 1`) when qualification `s ≥ 1` is omitted;
   `bounded_opMonotone_not_coversIndexFun` shows `φ(t) = (2 - t)⁻¹ - 1 / 2` is operator monotone
   on `[0, 1]` yet fails `CoversIndexFun 1 1 φ`.
3. **Class `F(0, c)` Lipschitz regularity & `ψ(κ_0)` vs `ψ(κ_0^2)` (`sec_3_gen_reg.tex:52`,
   `sec_4_error_es.tex:37`, `sec_5_pointwise.tex:22, 105`)**:
   `scalar_lipschitz_not_operator_lipschitz` proves `ϑ(t) = max 0 (t - 1 / 2)` is monotone,
   `ϑ(0) = 0`, and scalar `1`-Lipschitz yet violates operator `1`-Lipschitzness on
   `EuclideanSpace ℝ (Fin 2)`; `prop4_1_psi_kappa0_counterexample` shows on a canonical
   `RKHS.OfKernel` space with `κ_0 = 3` (`‖T_p‖ = κ_0^2 = 9`) that `ψ(κ_0)` fails.

## Main declarations

* `Papers.arxiv_2308_07887.twoPointRKHS`: canonical `RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ`
  instance with Kronecker delta kernel.
* `Papers.arxiv_2308_07887.lemma2_1_linear_b0_counterexample`
* `Papers.arxiv_2308_07887.prop4_1_missing_qualification_counterexample`
* `Papers.arxiv_2308_07887.bounded_opMonotone_not_coversIndexFun`
* `Papers.arxiv_2308_07887.scalar_lipschitz_not_operator_lipschitz`
* `Papers.arxiv_2308_07887.prop4_1_psi_kappa0_counterexample`

## Source correspondence

* `sec_2_assum.tex` (`\label{lem1}`, lines 77–99):
  `lemma2_1_linear_b0_counterexample`.
* `sec_3_gen_reg.tex` (line 52) & `sec_5_pointwise.tex` (line 105):
  `scalar_lipschitz_not_operator_lipschitz`.
* `sec_4_error_es.tex` (`\label{prop:appro_bound}`, lines 34–37):
  `prop4_1_missing_qualification_counterexample`, `bounded_opMonotone_not_coversIndexFun`,
  `prop4_1_psi_kappa0_counterexample`.

## Formalization Notes

See `Papers/arxiv_2308_07887/README.md` (§ Formalization Notes).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2308_07887

/-! ### 1. Genuine 2-Point RKHS Carrier and Orthonormal Projection Helpers -/

/-- Canonical coordinate-evaluation `RKHS` instance on `EuclideanSpace ℝ (Fin 2)` over `Fin 2`. -/
scoped instance twoPointRKHS : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ where
  coeCLM := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  coeCLM_injective := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).injective

lemma twoPointRKHS_kerFun_one (i : Fin 2) :
    RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) i (1 : ℝ) = EuclideanSpace.single i (1 : ℝ) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [RKHS.kerFun_inner, EuclideanSpace.inner_single_left]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, mul_one]
  rfl

private lemma twoPoint_kerFun_mul (i : Fin 2) (r : ℝ) :
    RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) i r = r • EuclideanSpace.single i (1 : ℝ) := by
  have hsm := map_smul (RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) i) r (1 : ℝ)
  simpa [smul_eq_mul, mul_one, twoPointRKHS_kerFun_one] using hsm

private lemma twoPoint_withDensity_eq (w₀ w₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (f : Fin 2 → ℝ) :
    ((ENNReal.ofReal w₀) • Measure.dirac (0 : Fin 2) +
      (ENNReal.ofReal w₁) • Measure.dirac (1 : Fin 2)).withDensity (fun i ↦ ENNReal.ofReal (f i)) =
      (ENNReal.ofReal (w₀ * f 0)) • Measure.dirac (0 : Fin 2) +
        (ENNReal.ofReal (w₁ * f 1)) • Measure.dirac (1 : Fin 2) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
    simp [add_apply, smul_apply, h0, h1, smul_eq_mul, ← ENNReal.ofReal_mul hw₀,
      ← ENNReal.ofReal_mul hw₁]

private lemma twoPointHalf_popCovOp :
    let H := EuclideanSpace ℝ (Fin 2)
    let p : Measure (Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    IsProbabilityMeasure p ∧ popCovOp H p = (1 / 2 : ℝ) • (1 : H →L[ℝ] H) := by
  intro H p
  have hp_eq : p = (ENNReal.ofReal (1 / 2)) • Measure.dirac (0 : Fin 2) +
      (ENNReal.ofReal (1 / 2)) • Measure.dirac (1 : Fin 2) := by
    dsimp only [p]; norm_num [ENNReal.ofReal_div_of_pos]
  have hp_prob : IsProbabilityMeasure p := by
    refine ⟨?_⟩; rw [hp_eq]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  refine ⟨hp_prob, ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_⟩
  have hint_p : Integrable (fun x : Fin 2 ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) p :=
    Integrable.of_finite
  let μ₀ : Measure (Fin 2) := (ENNReal.ofReal (1 / 2)) • Measure.dirac (0 : Fin 2)
  let μ₁ : Measure (Fin 2) := (ENNReal.ofReal (1 / 2)) • Measure.dirac (1 : Fin 2)
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  rw [popCovOp_def, RKHS.inner_covOp_eq_integral H hint_p u v, hp_eq]
  change ∫ x, ⟪u x, v x⟫_ℝ ∂(μ₀ + μ₁) = ⟪(1 / 2 : ℝ) • u, v⟫_ℝ
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [μ₀, μ₁, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    RCLike.inner_apply, conj_trivial, smul_eq_mul, real_inner_smul_left]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  change (1 / 2 : ℝ) * (v.ofLp 0 * u.ofLp 0) + (1 / 2 : ℝ) * (v.ofLp 1 * u.ofLp 1) =
    (1 / 2 : ℝ) * (v.ofLp 0 * u.ofLp 0 + v.ofLp 1 * u.ofLp 1)
  ring

private lemma twoPoint_empCovOp_all (i₀ : Fin 2) {n : ℕ} (hn : 0 < n) :
    let H := EuclideanSpace ℝ (Fin 2)
    let x : Fin n → Fin 2 := fun _ ↦ i₀
    empCovOp H x = (innerSL ℝ (EuclideanSpace.single i₀ (1 : ℝ))).smulRight
      (EuclideanSpace.single i₀ (1 : ℝ)) := by
  intro H x
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hRHS (v : H) : ⟪EuclideanSpace.single i₀ (1 : ℝ), v⟫_ℝ = v.ofLp i₀ := by
    rw [EuclideanSpace.inner_single_left]; simp
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [empCovOp_apply, smulRight_apply, innerSL_apply_apply, hRHS v]
  dsimp only [H, x]; simp only [twoPoint_kerFun_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, inv_mul_cancel₀ hn_ne, one_mul]
  simp only [real_inner_smul_left]; rfl

private lemma twoPoint_empCovOp_zero_one :
    let H := EuclideanSpace ℝ (Fin 2)
    empCovOp H ![0, 1] = (1 / 2 : ℝ) • (1 : H →L[ℝ] H) := by
  intro H
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [empCovOp_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [twoPoint_kerFun_mul 0, twoPoint_kerFun_mul 1, real_inner_smul_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, smul_apply, one_apply_eq_self, real_inner_smul_left,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, one_mul]
  change (2 : ℝ)⁻¹ * (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1) =
    (1 / 2 : ℝ) * (w.ofLp 0 * v.ofLp 0 + w.ofLp 1 * v.ofLp 1)
  ring

private lemma rankOneProj_mul_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) :
    ((innerSL ℝ u).smulRight u) * ((innerSL ℝ v).smulRight v) =
      ⟪u, v⟫_ℝ • ((innerSL ℝ v).smulRight u) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [mul_apply_eq_comp, smulRight_apply, smulRight_apply, innerSL_apply_apply,
    innerSL_apply_apply, inner_smul_right, smul_apply, smulRight_apply, innerSL_apply_apply,
    smul_smul]
  congr 1; ring

private lemma twoPoint_orthonormal_basis :
    let H := EuclideanSpace ℝ (Fin 2)
    let e₀ : H := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : H := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let P₀ : H →L[ℝ] H := (innerSL ℝ e₀).smulRight e₀
    let P₁ : H →L[ℝ] H := (innerSL ℝ e₁).smulRight e₁
    ⟪e₀, e₀⟫_ℝ = 1 ∧ ⟪e₁, e₁⟫_ℝ = 1 ∧ ⟪e₀, e₁⟫_ℝ = 0 ∧ P₀ + P₁ = 1 := by
  intro H e₀ e₁ P₀ P₁
  refine ⟨?_, ?_, ?_, ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_⟩
  · dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp
  · dsimp only [e₁]; rw [EuclideanSpace.inner_single_left]; simp
  · rw [EuclideanSpace.inner_single_left]; simp [e₁]
  · simp only [add_apply, one_apply_eq_self, P₀, P₁, smulRight_apply, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left]
    dsimp only [e₀, e₁]
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]; ring

private lemma twoOrthonormal_proj_props {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {e₀ e₁ : H}
    (he₀ : ⟪e₀, e₀⟫_ℝ = 1) (he₁ : ⟪e₁, e₁⟫_ℝ = 1) (h01 : ⟪e₀, e₁⟫_ℝ = 0) :
    let P₀ : H →L[ℝ] H := (innerSL ℝ e₀).smulRight e₀
    let P₁ : H →L[ℝ] H := (innerSL ℝ e₁).smulRight e₁
    IsSelfAdjoint P₀ ∧ IsSelfAdjoint P₁ ∧
      P₀ * P₀ = P₀ ∧ P₁ * P₁ = P₁ ∧ P₀ * P₁ = 0 ∧ P₁ * P₀ = 0 := by
  intro P₀ P₁
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := real_inner_comm e₁ e₀ ▸ h01
  have hsa : ∀ u : H, IsSelfAdjoint ((innerSL ℝ u).smulRight u) := fun u ↦
    isSelfAdjoint_iff_isSymmetric.mpr fun a b ↦ by
      change ⟪((innerSL ℝ u).smulRight u) a, b⟫_ℝ = ⟪a, ((innerSL ℝ u).smulRight u) b⟫_ℝ
      simp only [smulRight_apply, innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
      ring
  refine ⟨hsa e₀, hsa e₁, ?_, ?_, ?_, ?_⟩
  · rw [rankOneProj_mul_eq, he₀, one_smul]
  · rw [rankOneProj_mul_eq, he₁, one_smul]
  · rw [rankOneProj_mul_eq, h01, zero_smul]
  · rw [rankOneProj_mul_eq, h10, zero_smul]

private lemma twoOrthonormal_opNorm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₀ e₁ : H}
    (he₀ : ⟪e₀, e₀⟫_ℝ = 1) (he₁ : ⟪e₁, e₁⟫_ℝ = 1) (h01 : ⟪e₀, e₁⟫_ℝ = 0)
    (hsum : (innerSL ℝ e₀).smulRight e₀ + (innerSL ℝ e₁).smulRight e₁ = 1) (d₀ d₁ : ℝ) :
    ‖d₀ • ((innerSL ℝ e₀).smulRight e₀) + d₁ • ((innerSL ℝ e₁).smulRight e₁)‖ ≤
      max |d₀| |d₁| := by
  set P₀ : H →L[ℝ] H := (innerSL ℝ e₀).smulRight e₀
  set P₁ : H →L[ℝ] H := (innerSL ℝ e₁).smulRight e₁
  set M : ℝ := max |d₀| |d₁|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg d₀)
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := real_inner_comm e₁ e₀ ▸ h01
  refine opNorm_le_bound _ hM fun v ↦ ?_
  set c₀ : ℝ := ⟪e₀, v⟫_ℝ; set c₁ : ℝ := ⟪e₁, v⟫_ℝ
  have hv_eq : v = c₀ • e₀ + c₁ • e₁ := by
    simpa [P₀, P₁, c₀, c₁] using (congrArg (fun op : H →L[ℝ] H ↦ op v) hsum).symm
  have hv_sq : ‖v‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀, he₁, h01, h10]; ring
  have hTv_eq : (d₀ • P₀ + d₁ • P₁) v = (d₀ * c₀) • e₀ + (d₁ * c₁) • e₁ := by
    simp only [add_apply, smul_apply, P₀, P₁, smulRight_apply, innerSL_apply_apply, c₀, c₁,
      smul_smul]
  have hTv_sq : ‖(d₀ • P₀ + d₁ • P₁) v‖ ^ 2 = (d₀ * c₀) ^ 2 + (d₁ * c₁) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hTv_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀, he₁, h01, h10]; ring
  have hd0 : d₀ ^ 2 ≤ M ^ 2 :=
    sq_abs d₀ ▸ pow_le_pow_left₀ (abs_nonneg d₀) (le_max_left _ _) 2
  have hd1 : d₁ ^ 2 ≤ M ^ 2 :=
    sq_abs d₁ ▸ pow_le_pow_left₀ (abs_nonneg d₁) (le_max_right _ _) 2
  have hsq : ‖(d₀ • P₀ + d₁ • P₁) v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [hTv_sq, mul_pow M ‖v‖ 2, hv_sq, mul_pow, mul_pow]
    nlinarith [sq_nonneg c₀, sq_nonneg c₁]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg v))).mp hsq

private lemma twoOrthonormal_opNorm_eq_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₀ e₁ : H}
    (he₀ : ⟪e₀, e₀⟫_ℝ = 1) (he₁ : ⟪e₁, e₁⟫_ℝ = 1) (h01 : ⟪e₀, e₁⟫_ℝ = 0)
    (hsum : (innerSL ℝ e₀).smulRight e₀ + (innerSL ℝ e₁).smulRight e₁ = 1)
    {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : |d₁| ≤ d₀) :
    ‖d₀ • ((innerSL ℝ e₀).smulRight e₀) + d₁ • ((innerSL ℝ e₁).smulRight e₁)‖ = d₀ := by
  have hmax : max |d₀| |d₁| = d₀ := by rw [abs_of_nonneg hd₀]; exact max_eq_left hd₁
  refine le_antisymm ((twoOrthonormal_opNorm_le he₀ he₁ h01 hsum d₀ d₁).trans_eq hmax) ?_
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₀), ← real_inner_self_eq_norm_sq, he₀, Real.sqrt_one]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := real_inner_comm e₁ e₀ ▸ h01
  have h := (d₀ • ((innerSL ℝ e₀).smulRight e₀) + d₁ • ((innerSL ℝ e₁).smulRight e₁)).le_opNorm e₀
  have happ : (d₀ • ((innerSL ℝ e₀).smulRight e₀) +
      d₁ • ((innerSL ℝ e₁).smulRight e₁)) e₀ = d₀ • e₀ := by simp [h10, he₀_norm]
  rwa [happ, norm_smul, Real.norm_of_nonneg hd₀, he₀_norm, mul_one, mul_one] at h

private lemma twoProjOp_spectrum_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P₀ P₁ : H →L[ℝ] H}
    (hsum : P₀ + P₁ = 1) (h00 : P₀ * P₀ = P₀) (h11 : P₁ * P₁ = P₁)
    (h01 : P₀ * P₁ = 0) (h10 : P₁ * P₀ = 0) (d₀ d₁ : ℝ) :
    spectrum ℝ (d₀ • P₀ + d₁ • P₁) ⊆ ({d₀, d₁} : Set ℝ) := by
  intro t ht; by_contra hnot
  have ht0 : t - d₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hnot (by simp [h])
  have ht1 : t - d₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hnot (by simp [h])
  let A : H →L[ℝ] H := d₀ • P₀ + d₁ • P₁
  let M : H →L[ℝ] H := algebraMap ℝ (H →L[ℝ] H) t - A
  let R : H →L[ℝ] H := (t - d₀)⁻¹ • P₀ + (t - d₁)⁻¹ • P₁
  have hM : M = (t - d₀) • P₀ + (t - d₁) • P₁ := by
    dsimp only [M, A]
    rw [Algebra.algebraMap_eq_smul_one, ← hsum, smul_add, sub_smul, sub_smul]; abel
  have hRM : R * M = 1 := by
    dsimp only [R]; rw [hM, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, h00, h01, h10, h11, inv_mul_cancel₀ ht0,
      inv_mul_cancel₀ ht1]
    simp [hsum]
  have hMR : M * R = 1 := by
    dsimp only [R]; rw [hM, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, h00, h01, h10, h11, mul_inv_cancel₀ ht0,
      mul_inv_cancel₀ ht1]
    simp [hsum]
  exact ht (isUnit_iff_exists.mpr ⟨R, hMR, hRM⟩)

private lemma twoProjOp_cfc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P₀ P₁ : H →L[ℝ] H}
    (hsum : P₀ + P₁ = 1) (h00 : P₀ * P₀ = P₀) (h11 : P₁ * P₁ = P₁)
    (h01 : P₀ * P₁ = 0) (h10 : P₁ * P₀ = 0)
    (hP₀ : IsSelfAdjoint P₀) (hP₁ : IsSelfAdjoint P₁)
    {d₀ d₁ : ℝ} (hne : d₀ ≠ d₁) (f : ℝ → ℝ) :
    cfc f (d₀ • P₀ + d₁ • P₁) = f d₀ • P₀ + f d₁ • P₁ := by
  let A : H →L[ℝ] H := d₀ • P₀ + d₁ • P₁
  have hA_sa : IsSelfAdjoint A :=
    (IsSelfAdjoint.smul (star_trivial d₀) hP₀).add (IsSelfAdjoint.smul (star_trivial d₁) hP₁)
  have hspec := twoProjOp_spectrum_subset hsum h00 h11 h01 h10 d₀ d₁
  let a : ℝ := (f d₁ - f d₀) / (d₁ - d₀); let b : ℝ := f d₀ - a * d₀
  have hlin0 : a * d₀ + b = f d₀ := by dsimp only [b]; ring
  have hlin1 : a * d₁ + b = f d₁ := by
    dsimp only [a, b]; field_simp [sub_ne_zero.mpr hne.symm]; ring
  have hcong : ∀ t ∈ spectrum ℝ A, f t = a * t + b := fun t ht ↦ by
    rcases hspec ht with rfl | rfl
    · exact hlin0.symm
    · exact hlin1.symm
  rw [show cfc f A = cfc (fun t : ℝ ↦ a * t + b) A from cfc_congr hcong,
    cfc_add A (fun t ↦ a * t) (fun _ ↦ b) (continuous_const.mul continuous_id).continuousOn
      continuousOn_const,
    cfc_const_mul a (fun t ↦ t) A continuousOn_id,
    cfc_id' ℝ A, cfc_const b A hA_sa, Algebra.algebraMap_eq_smul_one, ← hsum]
  dsimp only [A]; rw [smul_add, smul_add, smul_smul, smul_smul]
  calc ((a * d₀) • P₀ + (a * d₁) • P₁) + (b • P₀ + b • P₁)
      = (a * d₀ + b) • P₀ + (a * d₁ + b) • P₁ := by rw [add_smul, add_smul]; abel
    _ = f d₀ • P₀ + f d₁ • P₁ := by rw [hlin0, hlin1]

/-! ### 2. Counterexample to the Un-Squared `b_0 / n` Bound in Lemma 2.1 -/

/-- On the 2-point RKHS `EuclideanSpace ℝ (Fin 2)` with `p = (1/200) δ_0 + (199/200) δ_1`,
`q = p.withDensity (ENNReal.ofReal ∘ β) = δ_0`, `β(0) = 200`, `β(1) = 0` (`b_0 = 200`),
`κ_0 = 1`, `n = m = 1`, `λ = 1`, and `δ = 1/400`, all standing hypotheses of `Lemma 2.1` hold,
and the event where `‖(λ I + T_p)^{-1/2} (S_{X_p}^* S_{X_p} β - S_{X_q}^* S_{X_q} 1)‖` exceeds
`(1 + √(2 log(2/δ))) √(N_∞(λ)) √(b_0 / n + 1 / m)` has probability at least `1/200 > δ`. -/
theorem lemma2_1_linear_b0_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let p : Measure (Fin 2) :=
      (1 / 200 : ℝ≥0∞) • Measure.dirac 0 + (199 / 200 : ℝ≥0∞) • Measure.dirac 1
    let β : H := EuclideanSpace.single (0 : Fin 2) (200 : ℝ)
    let q : Measure (Fin 2) := p.withDensity (fun x ↦ ENNReal.ofReal (β x))
    let b₀ : ℝ := 200
    let κ₀ : ℝ := 1
    let lam : ℝ := 1
    let δ : ℝ := 1 / 400
    ∃ (hTp : (popCovOp H p).IsPositive) (hlam : 0 < lam),
      IsProbabilityMeasure p ∧
      IsProbabilityMeasure q ∧
      (∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) ∧
      (∀ x, 0 ≤ β x ∧ |β x| ≤ b₀) ∧
      0 < δ ∧ δ ≤ 2 ∧
      q = Measure.dirac 0 ∧
      δ < (Measure.pi (Sum.elim (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ q))).real
        {z : Fin 1 ⊕ Fin 1 → Fin 2 |
          (1 + Real.sqrt (2 * Real.log (2 / δ))) *
            Real.sqrt (supChristoffelFun H p hTp hlam) *
            Real.sqrt (b₀ / 1 + 1 / 1) <
          ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))
            (empCovOp H (fun i ↦ z (Sum.inl i)) β -
              empRHS H (fun j ↦ z (Sum.inr j)))‖} := by
  intro H p β q b₀ κ₀ lam δ
  have hp_eq : p = (ENNReal.ofReal (1 / 200)) • Measure.dirac (0 : Fin 2) +
      (ENNReal.ofReal (199 / 200)) • Measure.dirac (1 : Fin 2) := by
    dsimp only [p]; norm_num [ENNReal.ofReal_div_of_pos]
  have hp_prob : IsProbabilityMeasure p := by
    refine ⟨?_⟩; rw [hp_eq]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hβ0 : β 0 = 200 := by change (EuclideanSpace.single (0 : Fin 2) (200 : ℝ)) 0 = 200; simp
  have hβ1 : β 1 = 0 := by change (EuclideanSpace.single (0 : Fin 2) (200 : ℝ)) 1 = 0; simp
  have hq_eq : q = Measure.dirac 0 := by
    dsimp only [q]; rw [hp_eq, twoPoint_withDensity_eq (1 / 200) (199 / 200) (by norm_num)
      (by norm_num)]
    rw [show (1 / 200 : ℝ) * β 0 = 1 by rw [hβ0]; norm_num,
      show (199 / 200 : ℝ) * β 1 = 0 by rw [hβ1]; norm_num]
    simp
  have hq_prob : IsProbabilityMeasure q := hq_eq ▸ inferInstance
  have hκ : ∀ x : Fin 2, ‖RKHS.kerFun H x 1‖ ≤ κ₀ := fun x ↦ by
    rw [twoPointRKHS_kerFun_one, PiLp.norm_single]; norm_num [κ₀]
  have hint_p : Integrable (fun x : Fin 2 ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) p :=
    Integrable.of_finite
  have hTp : (popCovOp H p).IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff' _).mpr
      ⟨isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ ?_, fun v ↦ ?_⟩
    · change ⟪popCovOp H p u, v⟫_ℝ = ⟪u, popCovOp H p v⟫_ℝ
      rw [popCovOp_def, RKHS.inner_covOp_eq_integral H hint_p u v]
      conv_rhs => rw [real_inner_comm, RKHS.inner_covOp_eq_integral H hint_p v u]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm (v x) (u x))
    · change 0 ≤ ⟪popCovOp H p v, v⟫_ℝ
      rw [popCovOp_def, RKHS.inner_covOp_eq_integral H hint_p v v]
      refine integral_nonneg fun x ↦ ?_
      change (0 : ℝ) ≤ ⟪v x, v x⟫_ℝ
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_self_nonneg _
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  refine ⟨hTp, hlam, hp_prob, hq_prob, hκ, fun x ↦ ?_, by norm_num [δ], by norm_num [δ], hq_eq, ?_⟩
  · fin_cases x <;> dsimp only <;> constructor <;> norm_num [hβ0, hβ1, b₀]
  have he₀_0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have he₀_1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  let e₀ : H := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [PiLp.norm_single]; norm_num
  let A : H →L[ℝ] H := popCovOp H p + lam • (1 : H →L[ℝ] H)
  have hT0 : 0 ≤ popCovOp H p := nonneg_iff_isPositive.mpr hTp
  have hA_sp : IsStrictlyPositive A := isStrictlyPositive_add_smul_one hT0 hlam
  let A_half : H →L[ℝ] H := A ^ (1 / 2 : ℝ)
  let W : H →L[ℝ] H := A ^ (-(1 / 2 : ℝ))
  have hAh_sa : IsSelfAdjoint A_half := (CFC.rpow_nonneg (a := A) (y := (1 / 2 : ℝ))).isSelfAdjoint
  have hAh_sq : A_half * A_half = A := by
    rw [← CFC.rpow_add hA_sp.isUnit, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num,
      CFC.rpow_one A hA_sp.nonneg]
  have hAh_W : A_half * W = 1 := rpow_half_comp_rpow_neg_half hA_sp
  have hTp_e₀ : ⟪popCovOp H p e₀, e₀⟫_ℝ = 1 / 200 := by
    let μ₀ : Measure (Fin 2) := (ENNReal.ofReal (1 / 200)) • Measure.dirac (0 : Fin 2)
    let μ₁ : Measure (Fin 2) := (ENNReal.ofReal (199 / 200)) • Measure.dirac (1 : Fin 2)
    have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
    have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
    rw [popCovOp_def, RKHS.inner_covOp_eq_integral H hint_p e₀ e₀, hp_eq]
    change ∫ x, ⟪e₀ x, e₀ x⟫_ℝ ∂(μ₀ + μ₁) = 1 / 200
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp only [μ₀, μ₁, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 200),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 199 / 200),
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    change (1 / 200 : ℝ) * (e₀ 0 * e₀ 0) + (199 / 200 : ℝ) * (e₀ 1 * e₀ 1) = 1 / 200
    rw [show e₀ 0 = 1 from he₀_0, show e₀ 1 = 0 from he₀_1]; norm_num
  have hAe₀_inner : ⟪e₀, A e₀⟫_ℝ = 201 / 200 := by
    dsimp only [A, lam]
    rw [add_apply, one_smul, one_apply_eq_self, inner_add_right, real_inner_comm,
      hTp_e₀, real_inner_self_eq_norm_sq, he₀_norm]; norm_num
  have hAh_e₀_sq : ‖A_half e₀‖ ^ 2 = 201 / 200 := by
    calc ‖A_half e₀‖ ^ 2 = ⟪A_half e₀, A_half e₀⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪e₀, (A_half * A_half) e₀⟫_ℝ := hAh_sa.isSymmetric e₀ (A_half e₀)
      _ = 201 / 200 := by rw [hAh_sq, hAe₀_inner]
  have hCS : 1 ≤ ‖A_half e₀‖ * ‖W e₀‖ := by
    have h1 : (1 : ℝ) = ⟪A_half e₀, W e₀⟫_ℝ := by
      calc (1 : ℝ) = ‖e₀‖ ^ 2 := by rw [he₀_norm, one_pow]
        _ = ⟪e₀, e₀⟫_ℝ := (real_inner_self_eq_norm_sq e₀).symm
        _ = ⟪e₀, (A_half * W) e₀⟫_ℝ := by rw [hAh_W]; rfl
        _ = ⟪A_half e₀, W e₀⟫_ℝ := (hAh_sa.isSymmetric e₀ (W e₀)).symm
    exact h1 ▸ real_inner_le_norm (A_half e₀) (W e₀)
  have hWe₀_gt : 132 < 199 * ‖W e₀‖ := by
    have hsq : 1 ≤ ‖A_half e₀‖ ^ 2 * ‖W e₀‖ ^ 2 :=
      (one_pow 2).symm.trans_le ((pow_le_pow_left₀ zero_le_one hCS 2).trans_eq (mul_pow _ _ 2))
    rw [hAh_e₀_sq] at hsq
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp (by nlinarith)
  have hN_le : supChristoffelFun H p hTp hlam ≤ 1 := by
    rw [supChristoffelFun_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    calc christoffelFun H p hTp hlam x
        ≤ ‖RKHS.kerFun H x 1‖ ^ 2 / lam := christoffelFun_le_div_lam H p hTp hlam x
      _ ≤ κ₀ ^ 2 / lam := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hκ x) 2) hlam.le
      _ = 1 := by norm_num [κ₀, lam]
  have hrhs_lt : (1 + Real.sqrt (2 * Real.log (2 / δ))) *
      Real.sqrt (supChristoffelFun H p hTp hlam) * Real.sqrt (b₀ / 1 + 1 / 1) < 132 := by
    have hlog_lt : Real.log (2 / δ) < 8 := by
      rw [show 2 / δ = (800 : ℝ) by norm_num [δ], Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp8 : (5 / 2 : ℝ) ^ 8 < Real.exp 8 :=
        (pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num)
          (by norm_num)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
      linarith
    have hsqrt_log : Real.sqrt (2 * Real.log (2 / δ)) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hsqrt_N : Real.sqrt (supChristoffelFun H p hTp hlam) ≤ 1 :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt hN_le
    have hsqrt_b : Real.sqrt (b₀ / 1 + 1 / 1) < 15 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num [b₀]
    calc (1 + Real.sqrt (2 * Real.log (2 / δ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam) * Real.sqrt (b₀ / 1 + 1 / 1)
        ≤ (1 + 4) * 1 * 15 := by gcongr
      _ < 132 := by norm_num
  let z₀ : Fin 1 ⊕ Fin 1 → Fin 2 := fun _ ↦ 0
  let μ : Fin 1 ⊕ Fin 1 → Measure (Fin 2) := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
  let S : Set (Fin 1 ⊕ Fin 1 → Fin 2) :=
    {z | (1 + Real.sqrt (2 * Real.log (2 / δ))) *
        Real.sqrt (supChristoffelFun H p hTp hlam) * Real.sqrt (b₀ / 1 + 1 / 1) <
      ‖W (empCovOp H (fun i ↦ z (Sum.inl i)) β - empRHS H (fun j ↦ z (Sum.inr j)))‖}
  have hz₀_mem : z₀ ∈ S := by
    change (1 + Real.sqrt (2 * Real.log (2 / δ))) *
        Real.sqrt (supChristoffelFun H p hTp hlam) * Real.sqrt (b₀ / 1 + 1 / 1) <
      ‖W (empCovOp H (fun i ↦ z₀ (Sum.inl i)) β - empRHS H (fun j ↦ z₀ (Sum.inr j)))‖
    have hdiff : empCovOp H (fun i ↦ z₀ (Sum.inl i)) β -
        empRHS H (fun j ↦ z₀ (Sum.inr j)) = (199 : ℝ) • e₀ := by
      rw [empCovOp_apply, empRHS_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
        inv_one, one_smul, z₀]
      change (RKHS.kerFun H 0) (β 0) - (RKHS.kerFun H 0) 1 = 199 • e₀
      rw [hβ0, twoPoint_kerFun_mul 0 200, twoPointRKHS_kerFun_one]
      change (200 : ℝ) • e₀ - e₀ = (199 : ℝ) • e₀; module
    rw [hdiff, map_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact hrhs_lt.trans hWe₀_gt
  have hsing_pi : ({z₀} : Set (Fin 1 ⊕ Fin 1 → Fin 2)) =
      Set.univ.pi fun _ ↦ ({0} : Set (Fin 2)) := by ext z; simp [funext_iff, z₀]
  have hp0 : p {0} = 1 / 200 := by
    dsimp only [p]; simp
  have hq0 : q {0} = 1 := by
    rw [hq_eq, Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
  have hpi_meas : Measure.pi μ {z₀} = (1 / 200 : ℝ≥0∞) := by
    rw [hsing_pi, Measure.pi_pi]
    simp only [Fintype.prod_sum_type, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one, μ, Sum.elim_inl, Sum.elim_inr, hp0, hq0, mul_one]
  have hpi_real : (Measure.pi μ).real {z₀} = 1 / 200 := by
    rw [Measure.real, hpi_meas, ENNReal.toReal_div, ENNReal.toReal_one]; norm_num
  have hle_S : (1 / 200 : ℝ) ≤ (Measure.pi μ).real S :=
    hpi_real ▸ measureReal_mono (Set.singleton_subset_iff.mpr hz₀_mem) (measure_ne_top _ _)
  exact (by norm_num [δ] : δ < 1 / 200).trans_le hle_S

/-! ### 3. Proposition 4.1(1) Missing Qualification and Bounded Operator-Monotonicity -/

/-- Counterexample showing `Proposition 4.1(1)` (`sec_4_error_es.tex:34-35`) fails if qualification
`s ≥ 1` is omitted: on `twoPointRKHS` (`p = (1/2) δ_0 + (1/2) δ_1`, `q = δ_0`, `φ = id`), the
convergent regularization filter `g_λ(t) = (√λ + t)⁻¹` (`0 < λ ≤ 1`) satisfies
`IsRegularizationFilter 1 1 1 1 g` (having qualification `1/2 < 1`), yet for every `C > 0` there
is `λ ∈ (0, 1]` violating `C (γ_0 + γ_{-1}) Ξ φ(λ) ‖ν_q‖ ≥ ‖β - β̄^λ‖`. -/
theorem prop4_1_missing_qualification_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let p : Measure (Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let q : Measure (Fin 2) := Measure.dirac 0
    let φ : ℝ → ℝ := id
    let g : ℝ → ℝ → ℝ := fun lam t ↦ if lam ≤ 1 then (Real.sqrt lam + t)⁻¹ else (lam + t)⁻¹
    let ν_q : H := EuclideanSpace.single (0 : Fin 2) (4 : ℝ)
    let β : H := cfc φ (popCovOp H p) ν_q
    let x : Fin 2 → Fin 2 := ![0, 1]
    (popCovOp H p).IsPositive ∧
      IsProbabilityMeasure p ∧
      IsProbabilityMeasure q ∧
      q = p.withDensity (fun i ↦ ENNReal.ofReal (β i)) ∧
      (∀ i, ‖RKHS.kerFun H i 1‖ ≤ (1 : ℝ)) ∧
      (∀ M > 0, IsOperatorMonotoneOn.{0} M φ) ∧
      φ 0 = 0 ∧
      CoversIndexFun 1 1 φ ∧
      IsRegularizationFilter 1 1 1 1 g ∧
      (∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 1)) ∧
      (∀ C > 0, ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
        ∀ hlam : 0 < lam,
          C * (1 + 1) * xiRatioOpNorm H p x hlam * φ lam * ‖ν_q‖ <
            ‖β - approxBar H x g lam β‖) := by
  intro H p q φ g ν_q β x
  obtain ⟨hp_prob, hTp_eq⟩ := twoPointHalf_popCovOp
  have hTx_eq : empCovOp H x = (1 / 2 : ℝ) • (1 : H →L[ℝ] H) := twoPoint_empCovOp_zero_one
  have hTp : (popCovOp H p).IsPositive := by
    rw [← nonneg_iff_isPositive, hTp_eq]; exact smul_nonneg (by norm_num) zero_le_one
  have hq_prob : IsProbabilityMeasure q := inferInstance
  have hβ_eq : β = EuclideanSpace.single (0 : Fin 2) (2 : ℝ) := by
    dsimp only [β, φ]
    rw [show cfc id (popCovOp H p) = cfc (fun t : ℝ ↦ t) (popCovOp H p) from rfl,
      cfc_id' ℝ (popCovOp H p), hTp_eq, smul_apply, one_apply_eq_self]
    dsimp only [H]
    ext i; fin_cases i <;> simp [ν_q]; norm_num
  have hq_dens : q = p.withDensity (fun i ↦ ENNReal.ofReal (β i)) := by
    have hp_eq : p = (ENNReal.ofReal (1 / 2)) • Measure.dirac (0 : Fin 2) +
        (ENNReal.ofReal (1 / 2)) • Measure.dirac (1 : Fin 2) := by
      dsimp only [p]; norm_num [ENNReal.ofReal_div_of_pos]
    have hβ0 : β 0 = 2 := by rw [hβ_eq]; simp
    have hβ1 : β 1 = 0 := by rw [hβ_eq]; simp
    rw [hp_eq, twoPoint_withDensity_eq (1 / 2) (1 / 2) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) * β 0 = 1 by rw [hβ0]; norm_num,
      show (1 / 2 : ℝ) * β 1 = 0 by rw [hβ1]; norm_num]
    simp [q]
  have hκ : ∀ i : Fin 2, ‖RKHS.kerFun H i 1‖ ≤ (1 : ℝ) := fun i ↦ by
    rw [twoPointRKHS_kerFun_one, PiLp.norm_single]; norm_num
  have hφ_op : ∀ M > 0, IsOperatorMonotoneOn.{0} M φ := fun M _ ↦ by
    rw [isOperatorMonotoneOn_iff.{0}]
    refine ⟨continuous_id.continuousOn, fun K _ _ _ U V hU hV _ _ hUV ↦ ?_⟩
    dsimp only [φ]
    rw [show cfc id U = cfc (fun t : ℝ ↦ t) U from rfl,
      show cfc id V = cfc (fun t : ℝ ↦ t) V from rfl, cfc_id' ℝ U, cfc_id' ℝ V]
    exact hUV
  have hcov : CoversIndexFun 1 1 φ := by
    rw [coversIndexFun_iff]
    refine ⟨fun t ht ↦ ht.1, fun a ha b hb _ ↦ ?_⟩
    simp only [φ, id_eq, Real.rpow_one, div_self ha.1.ne', div_self hb.1.ne', le_rfl]
  have hg : IsRegularizationFilter 1 1 1 1 g := by
    refine ⟨⟨one_pos, one_pos, one_pos⟩, ?_, ?_, ?_⟩
    · intro lam t hlam ht
      dsimp only [g]; split_ifs with h1
      · have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
        have hden : 0 < Real.sqrt lam + t := add_pos hs ht.1
        rw [show 1 - t * (Real.sqrt lam + t)⁻¹ = Real.sqrt lam / (Real.sqrt lam + t) by
          field_simp [hden.ne']; ring, abs_of_nonneg (div_nonneg hs.le hden.le)]
        exact (div_le_one hden).mpr (by linarith [ht.1])
      · exact (isRegularizationFilter_lavrentievFilter (c := 1)).residual_bound hlam ht
    · intro lam t hlam ht
      dsimp only [g]; split_ifs with h1
      · have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
        have hden : 0 < Real.sqrt lam + t := add_pos hs ht.1
        rw [abs_of_nonneg (inv_nonneg.mpr hden.le), ← one_div, mul_one_div,
          div_le_div_iff₀ hden hs]
        have hsqt : Real.sqrt t ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt ht.2
        have hmul : Real.sqrt t * Real.sqrt lam ≤ 1 * Real.sqrt lam :=
          mul_le_mul_of_nonneg_right hsqt hs.le
        linarith [ht.1]
      · exact (isRegularizationFilter_lavrentievFilter (c := 1)).sqrt_filter_bound hlam ht
    · intro lam t hlam ht
      dsimp only [g]; split_ifs with h1
      · have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
        have hden : 0 < Real.sqrt lam + t := add_pos hs ht.1
        rw [abs_of_nonneg (inv_nonneg.mpr hden.le), ← one_div]
        have hlam_sq : lam ≤ Real.sqrt lam := by
          conv_lhs => rw [← Real.sqrt_sq hlam.le]
          exact Real.sqrt_le_sqrt (by nlinarith [h1])
        exact one_div_le_one_div_of_le hlam (hlam_sq.trans (by linarith [ht.1]))
      · exact (isRegularizationFilter_lavrentievFilter (c := 1)).filter_bound hlam ht
  have hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 1) := fun hlam ↦ by
    dsimp only [g]; split_ifs with h1
    · exact (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
        simp only [Pi.add_apply, id_eq]; linarith [Real.sqrt_pos.mpr hlam, ht.1]
    · exact (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
        simp only [Pi.add_apply, id_eq]; linarith [ht.1]
  refine ⟨hTp, hp_prob, hq_prob, hq_dens, hκ, hφ_op, rfl, hcov, hg, hg_cont, fun C hC ↦ ?_⟩
  let lam : ℝ := min (1 / 2) (1 / (7 * (C + 1)) ^ 2)
  have hlam : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_half : lam ≤ 1 / 2 := min_le_left _ _
  have hlam1 : lam ≤ 1 := hlam_half.trans (by norm_num)
  refine ⟨lam, hlam, hlam1, fun hlam' ↦ ?_⟩
  have hxi : xiRatioOpNorm H p x hlam' = 1 := by
    rw [xiRatioOpNorm_def]
    have hcomp_id : (popCovOp H p + lam • (1 : H →L[ℝ] H)).comp
        (RKHS.empiricalResolvent H x hlam').symm.toContinuousLinearMap = (1 : H →L[ℝ] H) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [comp_apply, ContinuousLinearEquiv.coe_coe, one_apply_eq_self]
      have happ := (RKHS.empiricalResolvent H x hlam').apply_symm_apply v
      rwa [RKHS.empiricalResolvent_apply, ← empCovOp_def, hTx_eq, ← hTp_eq] at happ
    rw [hcomp_id, norm_one]
  have hν_norm : ‖ν_q‖ = 4 := by dsimp only [ν_q]; rw [PiLp.norm_single]; norm_num
  have hβ_norm : ‖β‖ = 2 := by rw [hβ_eq, PiLp.norm_single]; norm_num
  have happ_eq : approxBar H x g lam β = (g lam (1 / 2) * (1 / 2)) • β := by
    rw [approxBar_def, hTx_eq, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap]
    simp_rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, smul_smul]
  have hres_eq : β - approxBar H x g lam β =
      (Real.sqrt lam / (Real.sqrt lam + 1 / 2)) • β := by
    rw [happ_eq, show β - (g lam (1 / 2) * (1 / 2)) • β =
        (1 - g lam (1 / 2) * (1 / 2)) • β by rw [sub_smul, one_smul]]
    congr 1
    dsimp only [g]; simp only [hlam1, ↓reduceIte]
    have hden : (0 : ℝ) < Real.sqrt lam + 1 / 2 := by positivity
    field_simp [hden.ne']; ring
  have hs_lt : Real.sqrt lam < 1 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt hlam.le (hlam_half.trans_lt (by norm_num))
  have hs_le_inv : Real.sqrt lam ≤ 1 / (7 * (C + 1)) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
      (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)])
  have hdiff_gt : (4 / 3 : ℝ) * Real.sqrt lam < ‖β - approxBar H x g lam β‖ := by
    rw [hres_eq, norm_smul, Real.norm_of_nonneg (by positivity), hβ_norm]
    rw [show (Real.sqrt lam / (Real.sqrt lam + 1 / 2)) * 2 =
        2 * Real.sqrt lam / (Real.sqrt lam + 1 / 2) by ring, lt_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_pos.mpr hlam, hs_lt]
  have hlhs_lt : C * (1 + 1) * xiRatioOpNorm H p x hlam' * φ lam * ‖ν_q‖ <
      (4 / 3 : ℝ) * Real.sqrt lam := by
    rw [hxi, hν_norm]; dsimp only [φ, id_eq]
    have hfrac : 8 * C / (7 * (C + 1)) < 4 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc C * (1 + 1) * 1 * lam * 4 = 8 * C * lam := by ring
      _ = 8 * C * (Real.sqrt lam * Real.sqrt lam) := by rw [Real.mul_self_sqrt hlam.le]
      _ = 8 * C * Real.sqrt lam * Real.sqrt lam := by ring
      _ ≤ 8 * C * (1 / (7 * (C + 1))) * Real.sqrt lam := by gcongr
      _ = (8 * C / (7 * (C + 1))) * Real.sqrt lam := by ring
      _ < (4 / 3 : ℝ) * Real.sqrt lam := mul_lt_mul_of_pos_right hfrac (Real.sqrt_pos.mpr hlam)
  exact hlhs_lt.trans hdiff_gt

/-- Bounded operator monotonicity on `[0, 1]` does not imply `CoversIndexFun 1 1 φ`:
`φ(t) = (2 - t)⁻¹ - 1 / 2` satisfies `IsOperatorMonotoneOn.{0} 1 φ`, `φ 0 = 0`, and
`∀ t ∈ (0, 1], 0 < φ t`, yet `t / φ t` decreases from `3` at `t = 1/2` to `2` at `t = 1`. -/
theorem bounded_opMonotone_not_coversIndexFun :
    let φ : ℝ → ℝ := fun t ↦ (2 - t)⁻¹ - 1 / 2
    IsOperatorMonotoneOn.{0} 1 φ ∧
      φ 0 = 0 ∧
      (∀ t ∈ Set.Ioc 0 1, 0 < φ t) ∧
      ¬ CoversIndexFun 1 1 φ := by
  intro φ
  refine ⟨?_, by norm_num [φ], ?_, ?_⟩
  · rw [isOperatorMonotoneOn_iff.{0}]
    refine ⟨?_, fun H _ _ _ U V hU hV hUspec hVspec hUV ↦ ?_⟩
    · refine ((continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ ?_).sub
        continuousOn_const
      simp only [Pi.sub_apply, id_eq]; linarith [ht.2]
    · have hcont_inv : ∀ W : H →L[ℝ] H, spectrum ℝ W ⊆ Set.Icc 0 1 →
          ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (spectrum ℝ W) := fun W hW ↦
        (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ by
          simp only [Pi.sub_apply, id_eq]; linarith [(hW ht).2]
      have hsub_eq : ∀ W : H →L[ℝ] H, IsSelfAdjoint W → spectrum ℝ W ⊆ Set.Icc 0 1 →
          cfc φ W = cfc (fun t : ℝ ↦ (2 - t)⁻¹) W - (1 / 2 : ℝ) • (1 : H →L[ℝ] H) :=
        fun W hW hWs ↦ by
          dsimp only [φ]
          rw [cfc_sub (fun t ↦ (2 - t)⁻¹) (fun _ ↦ 1 / 2) W (hcont_inv W hWs)
            continuousOn_const, cfc_const (1 / 2 : ℝ) W hW, Algebra.algebraMap_eq_smul_one]
      rw [hsub_eq U hU hUspec, hsub_eq V hV hVspec]
      refine sub_le_sub_right ?_ _
      have hU_sa : IsSelfAdjoint (cfc (fun t : ℝ ↦ (2 - t)⁻¹) U) := cfc_predicate _ _
      have hV_sa : IsSelfAdjoint (cfc (fun t : ℝ ↦ (2 - t)⁻¹) V) := cfc_predicate _ _
      rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_iff']
      refine ⟨hV_sa.sub hU_sa, fun x ↦ ?_⟩
      let Hc := WithLp 2 (TauCeti.Complexification H)
      have hU_c := complexifyL2_cfc (fun t : ℝ ↦ (2 - t)⁻¹) U
      have hV_c := complexifyL2_cfc (fun t : ℝ ↦ (2 - t)⁻¹) V
      let Uc : Hc →L[ℂ] Hc := U.complexifyL2
      let Vc : Hc →L[ℂ] Hc := V.complexifyL2
      have hUcs : IsSelfAdjoint Uc := by
        dsimp [Uc]; rw [← complexifyL2StarAlgHom_apply U, IsSelfAdjoint, ← map_star, hU.star_eq]
      have hVcs : IsSelfAdjoint Vc := by
        dsimp [Vc]; rw [← complexifyL2StarAlgHom_apply V, IsSelfAdjoint, ← map_star, hV.star_eq]
      have hUc_spec : spectrum ℝ Uc ⊆ Set.Icc 0 1 := by
        rwa [← spectrum_complexifyL2 hU] at hUspec
      have hVc_spec : spectrum ℝ Vc ⊆ Set.Icc 0 1 := by
        rwa [← spectrum_complexifyL2 hV] at hVspec
      let AU : Hc →L[ℂ] Hc := (2 : ℝ) • (1 : Hc →L[ℂ] Hc) - Uc
      let AV : Hc →L[ℂ] Hc := (2 : ℝ) • (1 : Hc →L[ℂ] Hc) - Vc
      have hUVc : Uc ≤ Vc := by
        rw [← sub_nonneg, show Vc - Uc = (V - U).complexifyL2 from by
          simpa only [complexifyL2StarAlgHom_apply] using
            (map_sub (complexifyL2StarAlgHom H) V U).symm]
        simpa only [complexifyL2StarAlgHom_apply] using
          map_nonneg (complexifyL2StarAlgHom H) (sub_nonneg.mpr hUV)
      have hAV_AU : AV ≤ AU := sub_le_sub_left hUVc _
      have hW_sub : ∀ W : Hc →L[ℂ] Hc, IsSelfAdjoint W →
          (2 : ℝ) • (1 : Hc →L[ℂ] Hc) - W = cfc (fun t : ℝ ↦ 2 - t) W := fun W hW ↦ by
        rw [cfc_sub (fun _ ↦ (2 : ℝ)) (fun t ↦ t) W continuousOn_const continuousOn_id,
          cfc_const (2 : ℝ) W hW, cfc_id' ℝ W, Algebra.algebraMap_eq_smul_one]
      have h1_le : ∀ W : Hc →L[ℂ] Hc, IsSelfAdjoint W → spectrum ℝ W ⊆ Set.Icc 0 1 →
          (1 : Hc →L[ℂ] Hc) ≤ (2 : ℝ) • (1 : Hc →L[ℂ] Hc) - W := fun W hW hWs ↦ by
        rw [hW_sub W hW, show (1 : Hc →L[ℂ] Hc) = cfc (fun _ : ℝ ↦ (1 : ℝ)) W from by
          rw [cfc_const 1 W hW, map_one]]
        exact cfc_mono fun t ht ↦ by linarith [(hWs ht).2]
      have hAV_sp : IsStrictlyPositive AV := isStrictlyPositive_one.of_le (h1_le Vc hVcs hVc_spec)
      have hinv_eq : ∀ W : Hc →L[ℂ] Hc, IsSelfAdjoint W → spectrum ℝ W ⊆ Set.Icc 0 1 →
          cfc (fun t : ℝ ↦ (2 - t)⁻¹) W = ((2 : ℝ) • (1 : Hc →L[ℂ] Hc) - W) ^ (-1 : ℝ) := by
        intro W hW hWs
        have hW_pos : 0 ≤ (2 : ℝ) • (1 : Hc →L[ℂ] Hc) - W :=
          hW_sub W hW ▸ cfc_nonneg fun t ht ↦ by linarith [(hWs ht).2]
        rw [CFC.rpow_eq_cfc_real hW_pos, hW_sub W hW,
          ← cfc_comp (fun u : ℝ ↦ u ^ (-1 : ℝ)) (fun t : ℝ ↦ 2 - t) W hW
            (continuousOn_id.rpow_const fun u ⟨t, ht, htu⟩ ↦ Or.inl (by
              subst htu; simp only [id_eq]; linarith [(hWs ht).2]))
            (continuousOn_const.sub continuousOn_id)]
        exact cfc_congr fun t _ ↦ (Real.rpow_neg_one _).symm
      have hle_c := CStarAlgebra.rpow_neg_one_le_rpow_neg_one hAV_AU hAV_sp
      rw [← hinv_eq Uc hUcs hUc_spec, ← hinv_eq Vc hVcs hVc_spec, ← hU_c, ← hV_c] at hle_c
      have hsub_c : 0 ≤ (cfc (fun t : ℝ ↦ (2 - t)⁻¹) V -
          cfc (fun t : ℝ ↦ (2 - t)⁻¹) U).complexifyL2 := by
        rw [show (cfc (fun t : ℝ ↦ (2 - t)⁻¹) V -
            cfc (fun t : ℝ ↦ (2 - t)⁻¹) U).complexifyL2 =
            (cfc (fun t : ℝ ↦ (2 - t)⁻¹) V).complexifyL2 -
              (cfc (fun t : ℝ ↦ (2 - t)⁻¹) U).complexifyL2 from by
          simpa only [complexifyL2StarAlgHom_apply] using
            map_sub (complexifyL2StarAlgHom H) _ _]
        exact sub_nonneg.mpr hle_c
      simpa using (nonneg_iff_isPositive.mp hsub_c).re_inner_nonneg_left
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))
  · intro t ht
    dsimp only [φ]; rw [sub_pos, ← one_div, lt_div_iff₀ (by linarith [ht.2])]; linarith [ht.1]
  · intro hcov
    rw [coversIndexFun_iff] at hcov
    have hstep := @hcov.2 (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ (by norm_num)
    dsimp only [φ] at hstep; norm_num at hstep

/-! ### 4. Class `F(0, c)` Lipschitz Counterexample & `ψ(κ_0)` vs `ψ(κ_0^2)` -/

/-- Counterexample showing monotone scalar `1`-Lipschitzness does not imply operator
`1`-Lipschitzness (`sec_3_gen_reg.tex:52` vs `sec_5_pointwise.tex:105`):
`ϑ(t) = max 0 (t - 1/2)` is monotone, `ϑ(0) = 0`, and scalar `1`-Lipschitz, yet on
`EuclideanSpace ℝ (Fin 2)` there exist self-adjoint operators `A, B` with spectra in `[0, 1]`
satisfying `‖B - A‖ ≤ 1 / 4` and `‖cfc ϑ B - cfc ϑ A‖ > ‖B - A‖`. -/
theorem scalar_lipschitz_not_operator_lipschitz :
    let ϑ : ℝ → ℝ := fun t ↦ max 0 (t - 1 / 2)
    Monotone ϑ ∧ ϑ 0 = 0 ∧ LipschitzWith 1 ϑ ∧ ¬ IsOperatorLipschitzOn.{0} 1 1 ϑ := by
  intro ϑ
  refine ⟨fun a b hab ↦ max_le_max_left 0 (by linarith), by norm_num [ϑ], ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ϑ]
    rcases le_total a (1 / 2) with ha | ha <;> rcases le_total b (1 / 2) with hb | hb
    · rw [max_eq_left (sub_nonpos.mpr ha), max_eq_left (sub_nonpos.mpr hb), sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left (sub_nonpos.mpr ha), max_eq_right (sub_nonneg.mpr hb), abs_le]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [max_eq_right (sub_nonneg.mpr ha), max_eq_left (sub_nonpos.mpr hb), abs_le]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [max_eq_right (sub_nonneg.mpr ha), max_eq_right (sub_nonneg.mpr hb)]
      simp only [sub_sub_sub_cancel_right, le_rfl]
  · intro hLip
    rw [isOperatorLipschitzOn_iff.{0}] at hLip
    let H := EuclideanSpace ℝ (Fin 2)
    let e₀ : H := !₂[1, 0]
    let e₁ : H := !₂[0, 1]
    let u₀ : H := !₂[4 / 5, 3 / 5]
    let u₁ : H := !₂[-3 / 5, 4 / 5]
    let P : H → H →L[ℝ] H := fun u ↦ (innerSL ℝ u).smulRight u
    have he00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
    have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
    have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
    have hu00 : ⟪u₀, u₀⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀]; norm_num
    have hu11 : ⟪u₁, u₁⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₁]; norm_num
    have hu01 : ⟪u₀, u₁⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀, u₁]; norm_num
    obtain ⟨hPe0_sa, hPe1_sa, hPe_00, hPe_11, hPe_01, hPe_10⟩ :=
      twoOrthonormal_proj_props he00 he11 he01
    obtain ⟨hPu0_sa, hPu1_sa, hPu_00, hPu_11, hPu_01, hPu_10⟩ :=
      twoOrthonormal_proj_props hu00 hu11 hu01
    have he_sum : P e₀ + P e₁ = 1 := ContinuousLinearMap.ext fun v ↦ by
      ext i; fin_cases i <;>
        { simp only [add_apply, one_apply_eq_self, P, smulRight_apply, innerSL_apply_apply]
          dsimp only [H]
          simp_rw [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [e₀, e₁] }
    have hu_sum : P u₀ + P u₁ = 1 := ContinuousLinearMap.ext fun v ↦ by
      ext i; fin_cases i <;>
        { simp only [add_apply, one_apply_eq_self, P, smulRight_apply, innerSL_apply_apply]
          dsimp only [H]
          simp_rw [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [u₀, u₁]; ring }
    let A : H →L[ℝ] H := (1 / 2 : ℝ) • P e₀ + (3 / 4 : ℝ) • P e₁
    let B : H →L[ℝ] H := (3 / 8 : ℝ) • P u₀ + (7 / 8 : ℝ) • P u₁
    have hA_sa : IsSelfAdjoint A :=
      (IsSelfAdjoint.smul (star_trivial _) hPe0_sa).add
        (IsSelfAdjoint.smul (star_trivial _) hPe1_sa)
    have hB_sa : IsSelfAdjoint B :=
      (IsSelfAdjoint.smul (star_trivial _) hPu0_sa).add
        (IsSelfAdjoint.smul (star_trivial _) hPu1_sa)
    have hA_spec : spectrum ℝ A ⊆ Set.Icc 0 1 :=
      (twoProjOp_spectrum_subset he_sum hPe_00 hPe_11 hPe_01 hPe_10 (1 / 2) (3 / 4)).trans
        fun t ht ↦ by rcases ht with rfl | rfl <;> constructor <;> norm_num
    have hB_spec : spectrum ℝ B ⊆ Set.Icc 0 1 :=
      (twoProjOp_spectrum_subset hu_sum hPu_00 hPu_11 hPu_01 hPu_10 (3 / 8) (7 / 8)).trans
        fun t ht ↦ by rcases ht with rfl | rfl <;> constructor <;> norm_num
    have hBA_apply : ∀ v : H,
        ((B - A) v) 0 = (11 / 200 : ℝ) * v 0 - (48 / 200 : ℝ) * v 1 ∧
        ((B - A) v) 1 = (-48 / 200 : ℝ) * v 0 - (11 / 200 : ℝ) * v 1 := fun v ↦ by
      constructor <;>
        { simp only [B, A, P, sub_apply, add_apply, smul_apply, smulRight_apply,
            innerSL_apply_apply]
          dsimp only [H]
          simp_rw [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
            Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [e₀, e₁, u₀, u₁]; ring }
    have hBA_norm : ‖B - A‖ ≤ 1 / 4 := by
      refine opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hsq : ‖(B - A) v‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [(hBA_apply v).1, (hBA_apply v).2]
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hcfc_A : cfc ϑ A = (1 / 4 : ℝ) • P e₁ := by
      rw [twoProjOp_cfc he_sum hPe_00 hPe_11 hPe_01 hPe_10 hPe0_sa hPe1_sa (by norm_num)]
      have h0 : ϑ (1 / 2) = 0 := by norm_num [ϑ]
      have h1 : ϑ (3 / 4) = 1 / 4 := by norm_num [ϑ]
      rw [h0, h1, zero_smul, zero_add]
    have hcfc_B : cfc ϑ B = (3 / 8 : ℝ) • P u₁ := by
      rw [twoProjOp_cfc hu_sum hPu_00 hPu_11 hPu_01 hPu_10 hPu0_sa hPu1_sa (by norm_num)]
      have h0 : ϑ (3 / 8) = 0 := by norm_num [ϑ]
      have h1 : ϑ (7 / 8) = 3 / 8 := by norm_num [ϑ]
      rw [h0, h1, zero_smul, zero_add]
    let w : H := !₂[3, -2]
    have hw_sq : ‖w‖ ^ 2 = 13 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w]; norm_num
    have hDw_eq : ((cfc ϑ B - cfc ϑ A) w) 0 = 153 / 200 ∧
        ((cfc ϑ B - cfc ϑ A) w) 1 = -(13 / 25) := by
      rw [hcfc_B, hcfc_A]
      constructor <;>
        { simp only [P, w, u₁, e₁, sub_apply, smul_apply, smulRight_apply, innerSL_apply_apply]
          dsimp only [H]
          simp_rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
          simp; norm_num }
    have hDw_sq : ‖(cfc ϑ B - cfc ϑ A) w‖ ^ 2 = 1369 / 1600 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hDw_eq.1, hDw_eq.2]; norm_num
    have hle := hLip.2.2 H B A hB_sa hA_sa hB_spec hA_spec
    have hle_w := ((cfc ϑ B - cfc ϑ A).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hle.trans (mul_le_mul_of_nonneg_left hBA_norm zero_le_one))
        (norm_nonneg w))
    rw [one_mul] at hle_w
    have hsq_lt : (‖(cfc ϑ B - cfc ϑ A) w‖) ^ 2 ≤ ((1 / 4 : ℝ) * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_w 2
    rw [hDw_sq, mul_pow, hw_sq] at hsq_lt
    linarith

/-- Counterexample showing Proposition 4.1(2) (`sec_4_error_es.tex:37`) cannot use `ψ(κ_0)` under
the standing bound `‖K(·, x)‖ ≤ κ_0` (`‖T_p‖ ≤ κ_0^2`) when `κ_0 > 1`: on the canonical
`RKHS.OfKernel` space with diagonal kernel `K(i, j) = 9 δ_{i, j}` on `Fin 2` (`κ_0 = 3`,
`p = q = δ_0`, `x ≡ 1`, `‖T_p‖ = ‖T_p - T_x‖ = 9`, `φ(t) = t^2` with `ϑ = ψ = id`,
`g = iteratedLavrentievFilter 3`), every `C > 0` admits `λ ∈ (0, 1]` violating
`C Ξ φ(λ) ‖ν_q‖ + L_ϑ ψ(κ_0) γ_0 ‖T_p - T_x‖ ‖ν_q‖ ≥ ‖β - β̄^λ‖`. -/
theorem prop4_1_psi_kappa0_counterexample :
    let K : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) :=
      RKHS.outerKernel ℝ (Pi.single 0 (3 : ℝ)) + RKHS.outerKernel ℝ (Pi.single 1 (3 : ℝ))
    have : Fact K.PosSemidef :=
      ⟨(RKHS.posSemidef_outerKernel ℝ _).add (RKHS.posSemidef_outerKernel ℝ _)⟩
    let H := RKHS.OfKernel K
    let p : Measure (Fin 2) := Measure.dirac 0
    let q : Measure (Fin 2) := Measure.dirac 0
    let c : ℝ := 9
    let κ₀ : ℝ := 3
    let ϑ : ℝ → ℝ := id
    let ψ : ℝ → ℝ := id
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    let g := iteratedLavrentievFilter 3
    let ν_q : H := (1 / 729 : ℝ) • RKHS.kerFun H 0 1
    let β : H := cfc φ (popCovOp H p) ν_q
    let x : Fin 1 → Fin 2 := fun _ ↦ 1
    (popCovOp H p).IsPositive ∧
      IsProbabilityMeasure p ∧
      IsProbabilityMeasure q ∧
      q = p.withDensity (fun i ↦ ENNReal.ofReal (β i)) ∧
      (∀ i, ‖RKHS.kerFun H i 1‖ ≤ κ₀) ∧
      ClassFIndexFun.{0} c 1 φ ϑ ψ ∧
      IsRegularizationFilter c 1 (Real.sqrt 3) 3 g ∧
      HasQualification c 3 1 g ∧
      CoversIndexFun c 3 (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)) ∧
      CoversIndexFun c 1 ψ ∧
      ‖popCovOp H p‖ = κ₀ ^ 2 ∧
      ‖empCovOp H x‖ ≤ c ∧
      (∀ C > 0, ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
        ∀ hlam : 0 < lam,
          C * xiRatioOpNorm H p x hlam * φ lam * ‖ν_q‖ +
            1 * ψ κ₀ * 1 * ‖popCovOp H p - empCovOp H x‖ * ‖ν_q‖ <
            ‖β - approxBar H x g lam β‖) := by
  intro K _ H p q c κ₀ ϑ ψ φ g ν_q β x
  have hker_eval (i j : Fin 2) : (RKHS.kerFun H j 1) i = if i = j then 9 else 0 := by
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
    dsimp only [K]
    change ((RKHS.outerKernel ℝ (Pi.single 0 (3 : ℝ)) i j +
      RKHS.outerKernel ℝ (Pi.single 1 (3 : ℝ)) i j) 1) = _
    rw [add_apply, RKHS.outerKernel_apply, RKHS.outerKernel_apply,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Pi.single_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have hker_inner (i j : Fin 2) :
      ⟪RKHS.kerFun H i 1, RKHS.kerFun H j 1⟫_ℝ = if i = j then 9 else 0 := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, hker_eval i j]
  let e₀ : H := (1 / 3 : ℝ) • RKHS.kerFun H 0 1
  let e₁ : H := (1 / 3 : ℝ) • RKHS.kerFun H 1 1
  have he00 : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, hker_inner]; norm_num
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, hker_inner]; norm_num
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hker_inner]; norm_num
  have hκ : ∀ i : Fin 2, ‖RKHS.kerFun H i 1‖ ≤ κ₀ := fun i ↦ by
    have hsq : ‖RKHS.kerFun H i 1‖ ^ 2 = 9 := by
      rw [← real_inner_self_eq_norm_sq, hker_inner]; simp
    have hnorm : ‖RKHS.kerFun H i 1‖ = 3 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq]
      norm_num
    linarith
  have hint_p : Integrable (fun i : Fin 2 ↦ (RKHS.kerFun H i).comp (RKHS.eval H i)) p :=
    Integrable.of_finite
  let P₀ : H →L[ℝ] H := (innerSL ℝ e₀).smulRight e₀
  let P₁ : H →L[ℝ] H := (innerSL ℝ e₁).smulRight e₁
  obtain ⟨hP0_sa, hP1_sa, he_00, he_11, he_01, he_10⟩ :=
    twoOrthonormal_proj_props he00 he11 he01
  have he_sum : P₀ + P₁ = 1 := ContinuousLinearMap.ext fun v ↦ by
    refine RKHS.ext fun i ↦ ?_
    simp only [add_apply, one_apply_eq_self, RKHS.coe_add, Pi.add_apply, P₀, P₁, smulRight_apply,
      innerSL_apply_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, e₀, e₁, real_inner_smul_left,
      RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, hker_eval]
    fin_cases i <;> simp <;> ring
  have hTp_eq : popCovOp H p = (9 : ℝ) • P₀ + (0 : ℝ) • P₁ := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [popCovOp_def, RKHS.inner_covOp_eq_integral H hint_p v w, zero_smul, add_zero]
    dsimp only [p]; rw [integral_dirac]
    simp only [RCLike.inner_apply, conj_trivial, P₀, smul_apply, smulRight_apply,
      innerSL_apply_apply, real_inner_smul_left, e₀, RKHS.kerFun_inner]
    ring
  have hTx_eq : empCovOp H x = (0 : ℝ) • P₀ + (9 : ℝ) • P₁ := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [empCovOp_apply, zero_smul, zero_add]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      inv_one, one_smul, x]
    have hker : RKHS.kerFun H 1 (v 1) = v 1 • ((3 : ℝ) • e₁) := by
      have hsm := map_smul (RKHS.kerFun H 1) (v 1) (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at hsm
      rw [hsm]; congr 1; dsimp [e₁]; rw [smul_smul]; norm_num
    rw [hker, real_inner_smul_left, real_inner_smul_left]
    dsimp only [P₁, e₁]
    simp only [smul_apply, smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
      RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial]
    ring
  have hTp : (popCovOp H p).IsPositive := by
    rw [← nonneg_iff_isPositive, hTp_eq, zero_smul, add_zero]
    exact smul_nonneg (by norm_num) (nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.isPositive_iff' _).mpr ⟨hP0_sa, fun v ↦ by
        dsimp only [P₀]
        rw [smulRight_apply, innerSL_apply_apply, real_inner_smul_left, real_inner_comm]
        exact mul_self_nonneg _⟩))
  have hcfc_phi : cfc φ (popCovOp H p) = (81 : ℝ) • P₀ := by
    rw [hTp_eq, twoProjOp_cfc he_sum he_00 he_11 he_01 he_10 hP0_sa hP1_sa (by norm_num)]
    norm_num [φ]
  have hP0_e0 : P₀ e₀ = e₀ := by
    dsimp only [P₀]; rw [smulRight_apply, innerSL_apply_apply, he00, one_smul]
  have hβ_eq : β = (1 / 3 : ℝ) • e₀ := by
    dsimp only [β, ν_q]
    have hν_eq : (1 / 729 : ℝ) • RKHS.kerFun H 0 1 = (1 / 243 : ℝ) • e₀ := by
      dsimp [e₀]; rw [smul_smul]; norm_num
    rw [hν_eq, hcfc_phi, smul_apply, map_smul, hP0_e0, smul_smul]; norm_num
  have hq_dens : q = p.withDensity (fun i ↦ ENNReal.ofReal (β i)) := by
    have hβ0 : β 0 = 1 := by
      rw [hβ_eq, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
      dsimp [e₀]; rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hker_eval]; norm_num
    refine Measure.ext fun s hs ↦ ?_
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_dirac]
    simp only [q, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : Fin 2) ∈ s
    · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h0, hβ0, Pi.one_apply, ENNReal.ofReal_one]
    · simp [Set.indicator_of_notMem h0]
  have hF : ClassFIndexFun.{0} c 1 φ ϑ ψ := by
    refine ⟨fun t ↦ by dsimp [φ, ϑ, ψ]; ring, rfl, fun a _ b _ hab ↦ hab, ?_, rfl, ?_⟩
    · rw [isOperatorLipschitzOn_iff.{0}]
      refine ⟨one_pos.le, continuous_id.continuousOn, fun K _ _ _ U V _ _ _ _ ↦ ?_⟩
      dsimp only [ϑ]
      rw [show cfc id U = cfc (fun t : ℝ ↦ t) U from rfl,
        show cfc id V = cfc (fun t : ℝ ↦ t) V from rfl, cfc_id' ℝ U, cfc_id' ℝ V, one_mul]
    · rw [isOperatorMonotoneOn_iff.{0}]
      refine ⟨continuous_id.continuousOn, fun K _ _ _ U V _ _ _ _ hUV ↦ ?_⟩
      dsimp only [ψ]
      rw [show cfc id U = cfc (fun t : ℝ ↦ t) U from rfl,
        show cfc id V = cfc (fun t : ℝ ↦ t) V from rfl, cfc_id' ℝ U, cfc_id' ℝ V]
      exact hUV
  have hcov32 : CoversIndexFun c 3 (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)) := by
    rw [coversIndexFun_iff]
    refine ⟨fun t ht ↦ mul_pos ht.1 (Real.rpow_pos_of_pos ht.1 _), fun t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩
    have hrew : ∀ t : ℝ, 0 < t →
        t ^ (3 : ℝ) / (ϑ t * t ^ (3 / 2 : ℝ)) = Real.sqrt t := fun t ht ↦ by
      rw [show ϑ t = t ^ (1 : ℝ) by dsimp [ϑ]; rw [Real.rpow_one],
        ← Real.rpow_add ht, ← Real.rpow_sub ht, Real.sqrt_eq_rpow]; norm_num
    dsimp only; rw [hrew t₁ ht₁.1, hrew t₂ ht₂.1]; exact Real.sqrt_le_sqrt hle
  have hcov1 : CoversIndexFun c 1 ψ := by
    rw [coversIndexFun_iff]
    refine ⟨fun t ht ↦ ht.1, fun t₁ ht₁ t₂ ht₂ _ ↦ ?_⟩
    simp only [ψ, id_eq, Real.rpow_one, div_self ht₁.1.ne', div_self ht₂.1.ne', le_rfl]
  have hTp_norm : ‖popCovOp H p‖ = κ₀ ^ 2 := by
    rw [hTp_eq, twoOrthonormal_opNorm_eq_left he00 he11 he01 he_sum (by norm_num) (by norm_num)]
    norm_num [κ₀]
  have hTx_norm : ‖empCovOp H x‖ ≤ c :=
    hTx_eq ▸ (twoOrthonormal_opNorm_le he00 he11 he01 he_sum 0 9).trans (by norm_num [c])
  refine ⟨hTp, inferInstance, inferInstance, hq_dens, hκ, hF,
    isRegularizationFilter_iteratedLavrentievFilter (by norm_num),
    hasQualification_iteratedLavrentievFilter (by norm_num),
    hcov32, hcov1, hTp_norm, hTx_norm, fun C hC ↦ ?_⟩
  let lam : ℝ := min 1 (1 / (C + 1))
  have hlam : 0 < lam := lt_min one_pos (by positivity)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  refine ⟨lam, hlam, hlam1, fun hlam' ↦ ?_⟩
  have hR_x : (RKHS.empiricalResolvent H x hlam').symm.toContinuousLinearMap =
      lam⁻¹ • P₀ + (lam + 9)⁻¹ • P₁ := by
    refine ContinuousLinearMap.ext fun v ↦ (RKHS.empiricalResolvent H x hlam').injective ?_
    rw [ContinuousLinearEquiv.coe_coe, (RKHS.empiricalResolvent H x hlam').apply_symm_apply,
      RKHS.empiricalResolvent_apply, ← empCovOp_def, hTx_eq, zero_smul, zero_add]
    have hP0_c : P₁ (P₀ v) = 0 := by rw [← mul_apply_eq_comp, he_10, zero_apply]
    have hP1_c : P₁ (P₁ v) = P₁ v := by rw [← mul_apply_eq_comp, he_11]
    have hcoef : (9 : ℝ) * (lam + 9)⁻¹ + lam * (lam + 9)⁻¹ = 1 := by
      field_simp [(by linarith : lam + 9 ≠ 0)]; ring
    have hsum_v : P₀ v + P₁ v = v := congrArg (fun op : H →L[ℝ] H ↦ op v) he_sum
    have hrhs : (9 * (lam + 9)⁻¹ + lam * (lam + 9)⁻¹) • P₁ v + (lam * lam⁻¹) • P₀ v =
        P₀ v + P₁ v := by rw [hcoef, mul_inv_cancel₀ hlam.ne', one_smul, one_smul, add_comm]
    simp only [add_apply, smul_apply, map_add, map_smul, hP0_c, hP1_c,
      smul_zero, zero_add, smul_add, smul_smul]
    conv_lhs => rw [← hsum_v, ← hrhs]
    module
  have hcomp_xi : (popCovOp H p + lam • (1 : H →L[ℝ] H)).comp
      (RKHS.empiricalResolvent H x hlam').symm.toContinuousLinearMap =
      ((lam + 9) / lam) • P₀ + (lam / (lam + 9)) • P₁ := by
    rw [hTp_eq, zero_smul, add_zero, hR_x]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h00v : P₀ (P₀ v) = P₀ v := by rw [← mul_apply_eq_comp, he_00]
    have h01v : P₀ (P₁ v) = 0 := by rw [← mul_apply_eq_comp, he_01, zero_apply]
    simp only [comp_apply, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
      h00v, h01v, smul_zero, zero_add, smul_add, smul_smul]
    rw [← add_smul, show lam⁻¹ * 9 + lam⁻¹ * lam = (lam + 9) / lam by
          field_simp [hlam.ne']; ring,
      show (lam + 9)⁻¹ * lam = lam / (lam + 9) by ring]
  have hxi_le : xiRatioOpNorm H p x hlam' ≤ (lam + 9) / lam := by
    rw [xiRatioOpNorm_def, hcomp_xi]
    refine (twoOrthonormal_opNorm_le he00 he11 he01 he_sum ((lam + 9) / lam)
      (lam / (lam + 9))).trans ?_
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact max_le le_rfl (((div_le_one (by linarith)).mpr (by linarith)).trans
      ((one_le_div hlam).mpr (by linarith)))
  have hdiff_norm : ‖popCovOp H p - empCovOp H x‖ = 9 := by
    rw [hTp_eq, hTx_eq, zero_smul, add_zero, zero_smul, zero_add,
      show (9 : ℝ) • P₀ - (9 : ℝ) • P₁ = (9 : ℝ) • P₀ + (-9 : ℝ) • P₁ by
        rw [sub_eq_add_neg, neg_smul]]
    exact twoOrthonormal_opNorm_eq_left he00 he11 he01 he_sum (by norm_num) (by norm_num)
  have happ_zero : approxBar H x g lam β = 0 := by
    rw [approxBar_def]
    have hTxβ : empCovOp H x β = 0 := by
      have h10 : ⟪e₁, e₀⟫_ℝ = 0 := real_inner_comm e₁ e₀ ▸ he01
      rw [hTx_eq, zero_smul, zero_add, smul_apply]
      dsimp only [P₁]
      rw [smulRight_apply, innerSL_apply_apply, hβ_eq, real_inner_smul_right, h10]; simp
    rw [hTxβ, map_zero]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₀), ← real_inner_self_eq_norm_sq, he00, Real.sqrt_one]
  have hβ_norm : ‖β‖ = 1 / 3 := by
    rw [hβ_eq, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hν_norm : ‖ν_q‖ = 1 / 243 := by
    have hν_eq : ν_q = (1 / 243 : ℝ) • e₀ := by dsimp [ν_q, e₀]; rw [smul_smul]; norm_num
    rw [hν_eq, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hC_lam : C * lam < 1 := by
    calc C * lam ≤ C * (1 / (C + 1)) := by gcongr; exact min_le_right _ _
      _ = C / (C + 1) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [happ_zero, sub_zero, hβ_norm, hdiff_norm, hν_norm]
  dsimp only [φ, ψ, id_eq]
  calc C * xiRatioOpNorm H p x hlam' * lam ^ 2 * (1 / 243) + 1 * κ₀ * 1 * 9 * (1 / 243)
      ≤ C * ((lam + 9) / lam) * lam ^ 2 * (1 / 243) + 3 * 9 * (1 / 243) := by
        gcongr; norm_num [κ₀]
    _ = (C * lam) * (lam + 9) / 243 + 1 / 9 := by field_simp [hlam.ne']; ring
    _ < 1 * (1 + 9) / 243 + 1 / 9 := by nlinarith [hC_lam, hlam, hlam1]
    _ < 1 / 3 := by norm_num

end Papers.arxiv_2308_07887

end
