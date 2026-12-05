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

public import Papers.arxiv_2308_07887.SpectralFilters
public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Concentration.VectorBernstein
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Concentration Inequalities and Resolvent Perturbation Bounds

Formalization of the population covariance identity, two-sample and empirical operator
concentration inequalities, and deterministic resolvent perturbation bounds for
`arXiv:2308.07887v1` (*On regularized Radon-Nikodym differentiation*, Nguyen, Zellinger, and
Pereverzyev):

1. **Population covariance identity (`eq2.1`, `sec_2_assum.tex:35-37`)**:
   `popCovOp_beta_eq_popCovOp_one` proving `T_p β = T_q 1` when `dq = β dp`.
2. **Two-sample RKHS concentration (`lemma4_huang06`, `lem1`, `sec_2_assum.tex:77-99`)**:
   `huang_two_sample_concentration` (Huang et al. 2006 Lemma 4) and
   `resolvent_empirical_residual_concentration` (Lemma 2.1 with repaired `b₀^2 / n + 1 / m`
   variance term).
3. **Deterministic resolvent ratio bounds (`def:Xi`, `eq:1/2Xi`,
   `sec_4_error_es.tex:23, 50-53`)**:
   `opNorm_half_resolvent_ratio_le_sqrt_xi`, `opNorm_empiricalResolvent_symm_comp_pop_eq_xi`,
   `opNorm_half_empiricalResolvent_comp_pop_le_sqrt_xi`, and
   `xiRatioOpNorm_le_of_weighted_diff_le`.
4. **Empirical covariance concentration (`1st_bound_of_3`, `2nd_bound_of_3`,
   `sec_4_error_es.tex:20-24`)**:
   `empCovOp_concentration` and `weighted_empCovOp_concentration` via Hilbert-Schmidt column
   representation, effective dimension trace comparison, and Pinelis-Gross vector Bernstein
   for all `0 < δ ≤ 1`.

## Main declarations

* `Papers.arxiv_2308_07887.popCovOp_beta_eq_popCovOp_one`
* `Papers.arxiv_2308_07887.christoffelFun_le_sq_div_lam`,
  `Papers.arxiv_2308_07887.christoffelFun_le_supChristoffelFun`
* `Papers.arxiv_2308_07887.opNorm_popCovOp_le_sq`,
  `Papers.arxiv_2308_07887.opNorm_empCovOp_le_sq`
* `Papers.arxiv_2308_07887.huang_two_sample_concentration`
* `Papers.arxiv_2308_07887.resolvent_empirical_residual_concentration`
* `Papers.arxiv_2308_07887.opNorm_half_resolvent_ratio_le_sqrt_xi`
* `Papers.arxiv_2308_07887.xiRatioOpNorm_le_of_weighted_diff_le`
* `Papers.arxiv_2308_07887.integral_christoffelFun_le_effectiveDim`
* `Papers.arxiv_2308_07887.empCovOp_concentration`
* `Papers.arxiv_2308_07887.weighted_empCovOp_concentration`

## Source correspondence

`arXiv:2308.07887`:
* Section 2 (`sec_2_assum.tex`): `popCovOp_beta_eq_popCovOp_one`,
  `huang_two_sample_concentration`, `resolvent_empirical_residual_concentration`,
  `integral_christoffelFun_le_effectiveDim`.
* Section 4 (`sec_4_error_es.tex`): `empCovOp_concentration`,
  `weighted_empCovOp_concentration`, `xiRatioOpNorm_le_of_weighted_diff_le`,
  `opNorm_half_resolvent_ratio_le_sqrt_xi`.

## Formalization Notes

See `README.md#formalization-notes` for the `Lemma 2.1` variance-exponent note (`b_0 / n`
vs `b_0^2 / n` in `resolvent_empirical_residual_concentration`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2308_07887

/-! ### 1. Population Covariance Identity and Christoffel Function Properties -/

section PopulationAndChristoffel

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

private lemma measurable_apply_of_measurable_kerFun
    [MeasurableSpace H] [BorelSpace H]
    (hker : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) (f : H) :
    Measurable (fun x : X ↦ f x) := by
  have heq : (fun x : X ↦ f x) = fun x ↦ ⟪RKHS.kerFun H x 1, f⟫_ℝ := by
    ext x; rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [heq]; exact (continuous_id.inner continuous_const).measurable.comp hker

omit [MeasurableSpace X] in
private lemma rankOne_op_eq_smulRight_kerFun (y : X) :
    (RKHS.kerFun H y).comp (RKHS.eval H y) =
      (innerSL ℝ (RKHS.kerFun H y 1)).smulRight (RKHS.kerFun H y 1) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [comp_apply, RKHS.eval_apply, smulRight_apply, innerSL_apply_apply,
    RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial]
  simpa [smul_eq_mul, mul_one] using map_smul (RKHS.kerFun H y) (f y) (1 : ℝ)

theorem continuous_smulRight_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun v : E ↦ (innerSL ℝ v).smulRight v) := by
  rw [Metric.continuous_iff]
  intro v₀ ε hε
  let M : ℝ := ‖v₀‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (3 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), fun v hv ↦ ?_⟩
  rw [lt_min_iff, dist_eq_norm] at hv
  rw [dist_eq_norm]
  have hv_le : ‖v‖ ≤ M := by
    have h1 : ‖v‖ ≤ ‖v₀‖ + ‖v - v₀‖ := by simpa [dist_eq_norm] using norm_le_insert' v v₀
    linarith
  have hdiff : (innerSL ℝ v).smulRight v - (innerSL ℝ v₀).smulRight v₀ =
      (innerSL ℝ (v - v₀)).smulRight v + (innerSL ℝ v₀).smulRight (v - v₀) := by
    ext f
    simp only [sub_apply, add_apply, smulRight_apply, innerSL_apply_apply,
      inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hdiff]
  have h1 : ‖(innerSL ℝ (v - v₀)).smulRight v + (innerSL ℝ v₀).smulRight (v - v₀)‖ ≤
      (ε / (3 * M)) * M + M * (ε / (3 * M)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smulRight_apply, innerSL_apply_norm]
      exact mul_le_mul hv.2.le hv_le (norm_nonneg _) (by positivity)
    · rw [norm_smulRight_apply, innerSL_apply_norm]
      exact mul_le_mul (by linarith) hv.2.le (norm_nonneg _) hM.le
  have h2 : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by field_simp [hM.ne']; ring
  linarith

omit [MeasurableSpace X] in
/-- Rank-one RKHS operator norm bound `‖K(·, y) ⊗ e_y‖ ≤ κ_0^2` when `‖K(·, y)‖ ≤ κ_0`. -/
theorem opNorm_kerFun_comp_eval_le_sq (x : X) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hκ : ‖RKHS.kerFun H x 1‖ ≤ κ₀) :
    ‖(RKHS.kerFun H x).comp (RKHS.eval H x)‖ ≤ κ₀ ^ 2 := by
  have hker_norm : ‖RKHS.kerFun H x‖ ≤ κ₀ := by
    refine opNorm_le_bound _ hκ₀ fun r ↦ ?_
    have hr : RKHS.kerFun H x r = r • RKHS.kerFun H x 1 := by
      simpa [smul_eq_mul, mul_one] using map_smul (RKHS.kerFun H x) r (1 : ℝ)
    rw [hr, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hκ (abs_nonneg r)
  have heval_norm : ‖RKHS.eval H x‖ ≤ κ₀ := by
    rw [← LinearIsometryEquiv.norm_map adjoint (RKHS.eval H x), ← RKHS.kerFun_eq_adjoint_eval]
    exact hker_norm
  calc ‖(RKHS.kerFun H x).comp (RKHS.eval H x)‖
      ≤ ‖RKHS.kerFun H x‖ * ‖RKHS.eval H x‖ := opNorm_comp_le _ _
    _ ≤ κ₀ * κ₀ := mul_le_mul hker_norm heval_norm (norm_nonneg _) hκ₀
    _ = κ₀ ^ 2 := (sq κ₀).symm

/-- Bochner integrability of the rank-one kernel covariance integrand under bounded measurable
kernel sections. -/
theorem integrable_rankOne_kerFun_eval
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure X) [IsFiniteMeasure μ]
    (hker : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {κ₀ : ℝ} (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) :
    Integrable (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) μ := by
  have hsm : StronglyMeasurable (fun x : X ↦ (RKHS.kerFun H x).comp (RKHS.eval H x)) := by
    simp_rw [rankOne_op_eq_smulRight_kerFun]
    exact continuous_smulRight_self.comp_stronglyMeasurable hker.stronglyMeasurable
  exact Integrable.of_bound hsm.aestronglyMeasurable (max (κ₀ ^ 2) 0)
    (Eventually.of_forall fun x ↦
      (opNorm_kerFun_comp_eval_le_sq x ((norm_nonneg _).trans (hκ x)) (hκ x)).trans
        (le_max_left _ _))

/-- Operator-norm bound `‖T_p‖ ≤ κ_0^2` for a probability measure `p` when `‖K(·, x)‖ ≤ κ_0`. -/
theorem opNorm_popCovOp_le_sq
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (p : Measure X) [IsProbabilityMeasure p]
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) :
    ‖popCovOp H p‖ ≤ κ₀ ^ 2 := by
  have hint := integrable_rankOne_kerFun_eval p hker_meas hκ
  rw [popCovOp_def, RKHS.covOp_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖(RKHS.kerFun H x).comp (RKHS.eval H x)‖ ∂p
      ≤ ∫ _ : X, κ₀ ^ 2 ∂p :=
        integral_mono hint.norm (integrable_const (κ₀ ^ 2)) fun x ↦
          opNorm_kerFun_comp_eval_le_sq x hκ₀ (hκ x)
    _ = κ₀ ^ 2 := by simp

omit [MeasurableSpace X] in
/-- Operator-norm bound `‖T_{X_p}‖ ≤ κ_0^2` when `‖K(·, x)‖ ≤ κ_0`. -/
theorem opNorm_empCovOp_le_sq {n : ℕ} (x : Fin n → X)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (hκ : ∀ y, ‖RKHS.kerFun H y 1‖ ≤ κ₀) :
    ‖empCovOp H x‖ ≤ κ₀ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [empCovOp_def, RKHS.empiricalCovOp_def, sq_nonneg]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [empCovOp_def, RKHS.empiricalCovOp_def, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg hn_pos.le]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (RKHS.kerFun H (x i)).comp (RKHS.eval H (x i))‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(RKHS.kerFun H (x i)).comp (RKHS.eval H (x i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, κ₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            opNorm_kerFun_comp_eval_le_sq (x i) hκ₀ (hκ (x i))) (inv_nonneg.mpr hn_pos.le)
      _ = κ₀ ^ 2 := by simp [← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

/-- **Population covariance equation `(2.1)`** (`sec_2_assum.tex:35-37`): if `q = β dp` with
`0 ≤ β(x)` and `oneH(x) = 1` for all `x`, then `T_p β = T_q 1` in `H`. -/
theorem popCovOp_beta_eq_popCovOp_one
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {β oneH : H} (hq : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hone : ∀ x, oneH x = 1)
    {κ₀ : ℝ} (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) :
    popCovOp H p β = popCovOp H q oneH := by
  have hint_p := integrable_rankOne_kerFun_eval p hker_meas hκ
  have hint_q := integrable_rankOne_kerFun_eval q hker_meas hκ
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [popCovOp_def, popCovOp_def,
    RKHS.inner_covOp_eq_integral H hint_p β g,
    RKHS.inner_covOp_eq_integral H hint_q oneH g, hq]
  have hβ_meas : Measurable (fun x : X ↦ ENNReal.ofReal (β x)) :=
    ENNReal.measurable_ofReal.comp (measurable_apply_of_measurable_kerFun hker_meas β)
  have hlt_top : ∀ᵐ x ∂p, ENNReal.ofReal (β x) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hβ_meas hlt_top]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hβ_nonneg x), hone x]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_one]
  exact mul_comm (g x) (β x)

/-- Pointwise bound `C_λ(x) ≤ κ_0^2 / λ` when `‖K(·, x)‖ ≤ κ_0`. -/
theorem christoffelFun_le_sq_div_lam (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam κ₀ : ℝ} (hlam : 0 < lam) (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) (x : X) :
    christoffelFun H p hTp hlam x ≤ κ₀ ^ 2 / lam := by
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x)
  rw [christoffelFun_def]
  have hR := opNorm_posAddSmulEquiv_symm_le (popCovOp H p) hTp hlam
  have h1 := ((posAddSmulEquiv (popCovOp H p) hTp hlam).symm.toContinuousLinearMap.le_opNorm
    (RKHS.kerFun H x 1)).trans (mul_le_mul hR (hκ x) (norm_nonneg _) (inv_nonneg.mpr hlam.le))
  calc ⟪RKHS.kerFun H x 1, (posAddSmulEquiv (popCovOp H p) hTp hlam).symm (RKHS.kerFun H x 1)⟫_ℝ
      ≤ ‖RKHS.kerFun H x 1‖ *
          ‖(posAddSmulEquiv (popCovOp H p) hTp hlam).symm (RKHS.kerFun H x 1)‖ :=
        real_inner_le_norm _ _
    _ ≤ κ₀ * (lam⁻¹ * κ₀) := mul_le_mul (hκ x) h1 (norm_nonneg _) hκ₀
    _ = κ₀ ^ 2 / lam := by ring

/-- Uniform bound `C_λ(x) ≤ N_∞(λ)` when `‖K(·, x)‖ ≤ κ_0`. -/
theorem christoffelFun_le_supChristoffelFun (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam κ₀ : ℝ} (hlam : 0 < lam) (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) (x : X) :
    christoffelFun H p hTp hlam x ≤ supChristoffelFun H p hTp hlam := by
  rw [supChristoffelFun_def]
  exact le_csSup ⟨κ₀ ^ 2 / lam,
    by rintro _ ⟨y, rfl⟩; exact christoffelFun_le_sq_div_lam p hTp hlam hκ y⟩
    (Set.mem_range_self x)

private lemma integrable_christoffelFun [MeasurableSpace H] [BorelSpace H]
    {p : Measure X} [IsFiniteMeasure p]
    (hTp : (popCovOp H p).IsPositive) {lam κ₀ : ℝ} (hlam : 0 < lam)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) :
    Integrable (christoffelFun H p hTp hlam) p := by
  have hmeas : Measurable (christoffelFun H p hTp hlam) := by
    rw [show christoffelFun H p hTp hlam = fun x ↦
      ⟪RKHS.kerFun H x 1, (posAddSmulEquiv (popCovOp H p) hTp hlam).symm (RKHS.kerFun H x 1)⟫_ℝ
      from funext fun x ↦ christoffelFun_def H p hTp hlam x]
    exact (continuous_id.inner
      (posAddSmulEquiv (popCovOp H p) hTp hlam).symm.continuous).measurable.comp hker_meas
  exact Integrable.of_bound hmeas.aestronglyMeasurable (κ₀ ^ 2 / lam)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (christoffelFun_nonneg H p hTp hlam x)]
      exact christoffelFun_le_sq_div_lam p hTp hlam hκ x)

end PopulationAndChristoffel

/-! ### 2. Huang et al. (2006) Lemma 4 and Lemma 2.1 -/

section TwoSampleConcentration

variable {X : Type*} [MeasurableSpace X]

/-- **Huang et al. (2006) Lemma 4** (`lemma4_huang06`, `sec_2_assum.tex:85-88`): two-sample
importance-weighted empirical mean concentration in a separable real Hilbert space `H`. -/
theorem huang_two_sample_concentration
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {β : X → ℝ} (hβ_meas : Measurable β)
    (hq : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) {b₀ : ℝ} (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    {φ : X → H} (hφ_meas : Measurable φ) {R : ℝ} (hR : 0 < R) (hφ_le : ∀ x, ‖φ x‖ ≤ R)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ ≤ 2) :
    (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
        {z | (1 + Real.sqrt (2 * Real.log (2 / δ))) * R *
            Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) <
          ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ (z (Sum.inr j)) -
            (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i))‖} ≤ δ := by
  let μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by
    cases k <;> dsimp [μ] <;> infer_instance
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let V : (Fin n ⊕ Fin m → X) → H := fun z ↦
    (m : ℝ)⁻¹ • ∑ j : Fin m, φ (z (Sum.inr j)) -
      (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i))
  let f : (Fin n ⊕ Fin m → X) → ℝ := fun z ↦ ‖V z‖
  have hV_meas : Measurable V := by
    have hq_sum : Measurable (fun z : Fin n ⊕ Fin m → X ↦
        (m : ℝ)⁻¹ • ∑ j : Fin m, φ (z (Sum.inr j))) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        hφ_meas.comp (measurable_pi_apply (Sum.inr j))).const_smul _
    have hp_sum : Measurable (fun z : Fin n ⊕ Fin m → X ↦
        (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i))) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.smul (hβ_meas.comp (measurable_pi_apply (Sum.inl i)))
          (hφ_meas.comp (measurable_pi_apply (Sum.inl i)))).const_smul _
    exact hq_sum.sub hp_sum
  have hf_meas : Measurable f := continuous_norm.measurable.comp hV_meas
  let c : Fin n ⊕ Fin m → ℝ :=
    Sum.elim (fun _ ↦ 2 * b₀ * R / (n : ℝ)) (fun _ ↦ 2 * R / (m : ℝ))
  have hβφ_le : ∀ x, ‖β x • φ x‖ ≤ b₀ * R := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hβ_le x) (hφ_le x) (norm_nonneg _) hb₀.le
  have hbd : HasBoundedDifferences f c := by
    rw [hasBoundedDifferences_iff]
    intro k z z' hzz'
    refine (abs_norm_sub_norm_le (V z) (V z')).trans ?_
    cases k with
    | inl i =>
      have hq_eq : ∑ j : Fin m, φ (z (Sum.inr j)) = ∑ j : Fin m, φ (z' (Sum.inr j)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hzz' (Sum.inr j) (by simp)]
      have hdiff_p : ∑ i' : Fin n, β (z (Sum.inl i')) • φ (z (Sum.inl i')) -
          ∑ i' : Fin n, β (z' (Sum.inl i')) • φ (z' (Sum.inl i')) =
          β (z (Sum.inl i)) • φ (z (Sum.inl i)) -
            β (z' (Sum.inl i)) • φ (z' (Sum.inl i)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · intro i' _ hi'; rw [hzz' (Sum.inl i') (by simp [hi']), sub_self]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hV_sub : V z - V z' =
          -((n : ℝ)⁻¹ • (β (z (Sum.inl i)) • φ (z (Sum.inl i)) -
            β (z' (Sum.inl i)) • φ (z' (Sum.inl i)))) := by
        simp only [V, hq_eq, sub_sub_sub_cancel_left, ← smul_sub]
        rw [← neg_sub, hdiff_p, smul_neg]
      rw [hV_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hn_pos.le]
      have h3 : ‖β (z (Sum.inl i)) • φ (z (Sum.inl i)) -
          β (z' (Sum.inl i)) • φ (z' (Sum.inl i))‖ ≤ 2 * b₀ * R := by
        linarith [norm_sub_le (β (z (Sum.inl i)) • φ (z (Sum.inl i)))
          (β (z' (Sum.inl i)) • φ (z' (Sum.inl i))),
          hβφ_le (z (Sum.inl i)), hβφ_le (z' (Sum.inl i))]
      calc (n : ℝ)⁻¹ * ‖β (z (Sum.inl i)) • φ (z (Sum.inl i)) -
              β (z' (Sum.inl i)) • φ (z' (Sum.inl i))‖
          ≤ (n : ℝ)⁻¹ * (2 * b₀ * R) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hn_pos.le)
        _ = c (Sum.inl i) := by simp [c, div_eq_inv_mul, mul_comm, mul_left_comm]
    | inr j =>
      have hp_eq : ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i)) =
          ∑ i : Fin n, β (z' (Sum.inl i)) • φ (z' (Sum.inl i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hzz' (Sum.inl i) (by simp)]
      have hdiff_q : ∑ j' : Fin m, φ (z (Sum.inr j')) - ∑ j' : Fin m, φ (z' (Sum.inr j')) =
          φ (z (Sum.inr j)) - φ (z' (Sum.inr j)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · intro j' _ hj'; rw [hzz' (Sum.inr j') (by simp [hj']), sub_self]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hV_sub : V z - V z' = (m : ℝ)⁻¹ • (φ (z (Sum.inr j)) - φ (z' (Sum.inr j))) := by
        simp only [V, hp_eq, sub_sub_sub_cancel_right, ← smul_sub, hdiff_q]
      rw [hV_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hm_pos.le]
      have h3 : ‖φ (z (Sum.inr j)) - φ (z' (Sum.inr j))‖ ≤ 2 * R := by
        linarith [norm_sub_le (φ (z (Sum.inr j))) (φ (z' (Sum.inr j))),
          hφ_le (z (Sum.inr j)), hφ_le (z' (Sum.inr j))]
      calc (m : ℝ)⁻¹ * ‖φ (z (Sum.inr j)) - φ (z' (Sum.inr j))‖
          ≤ (m : ℝ)⁻¹ * (2 * R) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hm_pos.le)
        _ = c (Sum.inr j) := by simp [c, div_eq_inv_mul, mul_comm]
  have hc_sum : ∑ k : Fin n ⊕ Fin m, c k ^ 2 = 4 * R ^ 2 * (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hm_pos.ne']; ring
  let m₀ : H := ∫ x, φ x ∂q
  have hm₀_eq_p : ∫ x, β x • φ x ∂p = m₀ := by
    have hq' : q = p.withDensity (ENNReal.ofReal ∘ β) := hq
    dsimp [m₀]
    rw [hq', integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hβ_meas)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hβ_nonneg x)]
  have hφ_int_q : Integrable φ q :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable R (Eventually.of_forall hφ_le)
  have hβφ_int_p : Integrable (fun x ↦ β x • φ x) p :=
    Integrable.of_bound (hβ_meas.smul hφ_meas).aestronglyMeasurable (b₀ * R)
      (Eventually.of_forall hβφ_le)
  have hm₀_norm : ‖m₀‖ ≤ R := by
    calc ‖∫ x, φ x ∂q‖ ≤ ∫ x, ‖φ x‖ ∂q := norm_integral_le_integral_norm φ
      _ ≤ ∫ _ : X, R ∂q := integral_mono hφ_int_q.norm (integrable_const R) hφ_le
      _ = R := by simp
  let g : ∀ k : Fin n ⊕ Fin m, X → H := Sum.elim
    (fun _ x ↦ (-(n : ℝ)⁻¹) • (β x • φ x - m₀)) (fun _ x ↦ (m : ℝ)⁻¹ • (φ x - m₀))
  let Y : (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m → X) → H := fun k z ↦ g k (z k)
  have hV_eq_sum : ∀ z, V z = ∑ k : Fin n ⊕ Fin m, Y k z := fun z ↦ by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin n, Y (Sum.inl i) z =
        -((n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i))) + m₀ := by
      simp only [Y, g, Sum.elim_inl, Finset.sum_sub_distrib, ← Finset.smul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hn_pos.ne', neg_one_smul, neg_smul,
        sub_neg_eq_add]
    have h2 : ∑ j : Fin m, Y (Sum.inr j) z = (m : ℝ)⁻¹ • ∑ j : Fin m, φ (z (Sum.inr j)) - m₀ := by
      simp only [Y, g, Sum.elim_inr, Finset.sum_sub_distrib, ← Finset.smul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    rw [h1, h2]; dsimp [V]; abel
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    cases k with
    | inl _ => exact ((hβ_meas.smul hφ_meas).sub measurable_const).const_smul _
    | inr _ => exact (hφ_meas.sub measurable_const).const_smul _
  have hY_indep : iIndepFun Y (Measure.pi μ) := iIndepFun_pi fun k ↦ (hg_meas k).aemeasurable
  have hY_meas : ∀ k, AEMeasurable (Y k) (Measure.pi μ) := fun k ↦
    ((hg_meas k).comp (measurable_pi_apply k)).aemeasurable
  have hY_mean : ∀ k, ∫ z, Y k z ∂Measure.pi μ = 0 := fun k ↦ by
    have h_eval : ∫ z, g k (z k) ∂Measure.pi μ = ∫ y, g k y ∂μ k := by
      rw [← (measurePreserving_eval μ k).map_eq,
        integral_map (measurable_pi_apply k).aemeasurable (hg_meas k).aestronglyMeasurable]
    change ∫ z, g k (z k) ∂Measure.pi μ = 0
    rw [h_eval]
    cases k with
    | inl _ =>
      simp only [g, μ, Sum.elim_inl, integral_smul,
        integral_sub hβφ_int_p (integrable_const m₀), hm₀_eq_p, integral_const,
        probReal_univ, one_smul, sub_self, smul_zero]
    | inr _ =>
      have hq_sub : ∫ x, φ x ∂q - m₀ = 0 := sub_self m₀
      simp only [g, μ, Sum.elim_inr, integral_smul,
        integral_sub hφ_int_q (integrable_const m₀), integral_const,
        probReal_univ, one_smul, hq_sub, smul_zero]
  let M_Y : ℝ := max ((b₀ + 1) * R / (n : ℝ)) (2 * R / (m : ℝ))
  have hY_bound : ∀ k ∈ (Finset.univ : Finset (Fin n ⊕ Fin m)),
      ∀ᵐ z ∂Measure.pi μ, ‖Y k z‖ ≤ M_Y := fun k _ ↦ Eventually.of_forall fun z ↦ by
    cases k with
    | inl i =>
      refine le_trans ?_ (le_max_left _ _)
      simp only [Y, g, Sum.elim_inl, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
        abs_of_nonneg hn_pos.le]
      calc (n : ℝ)⁻¹ * ‖β (z (Sum.inl i)) • φ (z (Sum.inl i)) - m₀‖
          ≤ (n : ℝ)⁻¹ * (‖β (z (Sum.inl i)) • φ (z (Sum.inl i))‖ + ‖m₀‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * (b₀ * R + R) :=
            mul_le_mul_of_nonneg_left (add_le_add (hβφ_le _) hm₀_norm) (inv_nonneg.mpr hn_pos.le)
        _ = (b₀ + 1) * R / (n : ℝ) := by ring
    | inr j =>
      refine le_trans ?_ (le_max_right _ _)
      simp only [Y, g, Sum.elim_inr, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hm_pos.le]
      calc (m : ℝ)⁻¹ * ‖φ (z (Sum.inr j)) - m₀‖
          ≤ (m : ℝ)⁻¹ * (‖φ (z (Sum.inr j))‖ + ‖m₀‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hm_pos.le)
        _ ≤ (m : ℝ)⁻¹ * (R + R) :=
            mul_le_mul_of_nonneg_left (add_le_add (hφ_le _) hm₀_norm) (inv_nonneg.mpr hm_pos.le)
        _ = 2 * R / (m : ℝ) := by ring
  have h_center_sq : ∀ {ν : Measure X} [IsProbabilityMeasure ν] {ψ : X → H},
      Integrable ψ ν → ∫ x, ψ x ∂ν = m₀ →
      ∀ {B : ℝ}, (∀ x, ‖ψ x‖ ≤ B) → ∫ x, ‖ψ x - m₀‖ ^ 2 ∂ν ≤ B ^ 2 := by
    intro ν _ ψ hψ_int hψ_mean B hψ_le
    have hB : 0 ≤ B := (norm_nonneg _).trans (hψ_le x₀)
    simp_rw [norm_sub_sq_real]
    have hsq_int : Integrable (fun x ↦ ‖ψ x‖ ^ 2) ν :=
      Integrable.of_bound (hψ_int.aestronglyMeasurable.norm.pow 2) (B ^ 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hψ_le x) 2)
    have hinn_int : Integrable (fun x ↦ 2 * ⟪ψ x, m₀⟫_ℝ) ν := by
      have h1 : Integrable (fun x ↦ ⟪m₀, ψ x⟫_ℝ) ν := (innerSL ℝ m₀).integrable_comp hψ_int
      exact (h1.congr (Eventually.of_forall fun x ↦ real_inner_comm (ψ x) m₀)).const_mul 2
    have hsub_int : Integrable (fun x ↦ ‖ψ x‖ ^ 2 - 2 * ⟪ψ x, m₀⟫_ℝ) ν := hsq_int.sub hinn_int
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hsq_int hinn_int, integral_const_mul]
    have hinn_eq : ∫ x, ⟪ψ x, m₀⟫_ℝ ∂ν = ‖m₀‖ ^ 2 := by
      have hcomm : ∫ x, ⟪m₀, ψ x⟫_ℝ ∂ν = ⟪m₀, ∫ x, ψ x ∂ν⟫_ℝ :=
        (innerSL ℝ m₀).integral_comp_comm hψ_int
      rw [← integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm (ψ x) m₀),
        hcomm, hψ_mean, real_inner_self_eq_norm_sq]
    rw [hinn_eq, integral_const, probReal_univ, one_smul]
    have hsq_le : ∫ x, ‖ψ x‖ ^ 2 ∂ν ≤ B ^ 2 :=
      (integral_mono hsq_int (integrable_const (B ^ 2)) fun x ↦
        pow_le_pow_left₀ (norm_nonneg _) (hψ_le x) 2).trans_eq (by simp)
    nlinarith [sq_nonneg ‖m₀‖]
  have hY_sq_inl : ∀ i : Fin n,
      ∫ z, ‖Y (Sum.inl i) z‖ ^ 2 ∂Measure.pi μ ≤ (n : ℝ)⁻¹ ^ 2 * (b₀ ^ 2 * R ^ 2) := by
    intro i
    have hm_sq : Measurable (fun x ↦ ‖g (Sum.inl i) x‖ ^ 2) :=
      ((hg_meas (Sum.inl i)).norm).pow_const 2
    have h_eval : ∫ z, ‖g (Sum.inl i) (z (Sum.inl i))‖ ^ 2 ∂Measure.pi μ =
        ∫ x, ‖g (Sum.inl i) x‖ ^ 2 ∂μ (Sum.inl i) := by
      rw [← (measurePreserving_eval μ (Sum.inl i)).map_eq,
        integral_map (measurable_pi_apply (Sum.inl i)).aemeasurable hm_sq.aestronglyMeasurable]
    change ∫ z, ‖g (Sum.inl i) (z (Sum.inl i))‖ ^ 2 ∂Measure.pi μ ≤ _
    rw [h_eval]
    simp only [g, μ, Sum.elim_inl, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
      abs_of_nonneg hn_pos.le, mul_pow, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ∫ x, ‖β x • φ x - m₀‖ ^ 2 ∂p ≤ (b₀ * R) ^ 2 :=
          h_center_sq hβφ_int_p hm₀_eq_p hβφ_le
      _ = b₀ ^ 2 * R ^ 2 := by ring
  have hY_sq_inr : ∀ j : Fin m,
      ∫ z, ‖Y (Sum.inr j) z‖ ^ 2 ∂Measure.pi μ ≤ (m : ℝ)⁻¹ ^ 2 * R ^ 2 := by
    intro j
    have hm_sq : Measurable (fun x ↦ ‖g (Sum.inr j) x‖ ^ 2) :=
      ((hg_meas (Sum.inr j)).norm).pow_const 2
    have h_eval : ∫ z, ‖g (Sum.inr j) (z (Sum.inr j))‖ ^ 2 ∂Measure.pi μ =
        ∫ x, ‖g (Sum.inr j) x‖ ^ 2 ∂μ (Sum.inr j) := by
      rw [← (measurePreserving_eval μ (Sum.inr j)).map_eq,
        integral_map (measurable_pi_apply (Sum.inr j)).aemeasurable hm_sq.aestronglyMeasurable]
    change ∫ z, ‖g (Sum.inr j) (z (Sum.inr j))‖ ^ 2 ∂Measure.pi μ ≤ _
    rw [h_eval]
    simp only [g, μ, Sum.elim_inr, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg hm_pos.le, mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h_center_sq hφ_int_q rfl hφ_le) (sq_nonneg _)
  let S : ℝ := R * Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ))
  have hf_int_le : ∫ z, f z ∂Measure.pi μ ≤ S := by
    have h1 : ∫ z, f z ∂Measure.pi μ = ∫ z, ‖∑ k, Y k z‖ ∂Measure.pi μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [f, hV_eq_sum z])
    rw [h1]
    refine (PaperLib.ProbabilityTheory.integral_norm_sum_le_sqrt_integral_norm_sum_sq
      (fun k _ ↦ (hY_meas k).aestronglyMeasurable) hY_bound).trans ?_
    rw [PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_eq
      hY_indep hY_meas (fun k _ ↦ hY_mean k) hY_bound, Fintype.sum_sum_type]
    have hsum_le : ∑ i : Fin n, ∫ z, ‖Y (Sum.inl i) z‖ ^ 2 ∂Measure.pi μ +
        ∑ j : Fin m, ∫ z, ‖Y (Sum.inr j) z‖ ^ 2 ∂Measure.pi μ ≤
        R ^ 2 * (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) := by
      have h1 := add_le_add
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ hY_sq_inl i)
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ ↦ hY_sq_inr j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      refine h1.trans_eq ?_
      field_simp [hn_pos.ne', hm_pos.ne']
    calc Real.sqrt (∑ i : Fin n, ∫ z, ‖Y (Sum.inl i) z‖ ^ 2 ∂Measure.pi μ +
            ∑ j : Fin m, ∫ z, ‖Y (Sum.inr j) z‖ ^ 2 ∂Measure.pi μ)
        ≤ Real.sqrt (R ^ 2 * (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ))) := Real.sqrt_le_sqrt hsum_le
      _ = S := by rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  let ε : ℝ := Real.sqrt (2 * Real.log (2 / δ)) * S
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr hδ₂)
  have hS_pos : 0 < S := mul_pos hR (Real.sqrt_pos.mpr (by positivity))
  have hε_nonneg : 0 ≤ ε := mul_nonneg (Real.sqrt_nonneg _) hS_pos.le
  have hsub : {z : Fin n ⊕ Fin m → X | (1 + Real.sqrt (2 * Real.log (2 / δ))) * S < f z} ⊆
      {z : Fin n ⊕ Fin m → X | ε ≤ f z - ∫ y, f y ∂Measure.pi μ} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hexp : (1 + Real.sqrt (2 * Real.log (2 / δ))) * S = S + ε := by dsimp [ε]; ring
    linarith
  have hmcd := hbd.measureReal_sub_integral_ge_le μ hf_meas hε_nonneg
  have hexp_eq : -2 * ε ^ 2 / ∑ k : Fin n ⊕ Fin m, c k ^ 2 = -Real.log (2 / δ) := by
    rw [hc_sum]
    have hε_sq : ε ^ 2 = 2 * Real.log (2 / δ) * (R ^ 2 * (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ))) := by
      dsimp [ε, S]
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    rw [hε_sq]
    have hden_ne : R ^ 2 * (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) ≠ 0 := by positivity
    field_simp [hden_ne]; ring
  have hgoal_eq : (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
      {z | (1 + Real.sqrt (2 * Real.log (2 / δ))) * R *
          Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) <
        ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ (z (Sum.inr j)) -
          (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i))‖} =
      (Measure.pi μ).real {z | (1 + Real.sqrt (2 * Real.log (2 / δ))) * S < f z} := by
    dsimp [μ, S, f, V]; congr 1; ext z; simp only [Set.mem_ofPred_eq, mul_assoc]
  rw [hgoal_eq]
  calc (Measure.pi μ).real {z | (1 + Real.sqrt (2 * Real.log (2 / δ))) * S < f z}
      ≤ (Measure.pi μ).real {z | ε ≤ f z - ∫ y, f y ∂Measure.pi μ} := measureReal_mono hsub
    _ ≤ Real.exp (-2 * ε ^ 2 / ∑ k : Fin n ⊕ Fin m, c k ^ 2) := hmcd
    _ = Real.exp (-Real.log (2 / δ)) := by rw [hexp_eq]
    _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ₀), inv_div]
    _ ≤ δ := by linarith

/-- **Lemma 2.1** (`lem1`, `sec_2_assum.tex:77-82`, repaired `b₀^2 / n + 1 / m` form):
two-sample concentration of `(λ I + T_p)^{-1/2} (S_{X_p}^* S_{X_p} β - S_{X_q}^* S_{X_q} 1)`
in `H`. -/
theorem resolvent_empirical_residual_concentration
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive) {lam : ℝ} (hlam : 0 < lam)
    {β : H} (hq : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) {b₀ : ℝ} (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    {κ₀ : ℝ} (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₂ : δ ≤ 2) :
    (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
        {z | (1 + Real.sqrt (2 * Real.log (2 / δ))) *
            Real.sqrt (supChristoffelFun H p hTp hlam) *
            Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) <
          ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))
            (empCovOp H (fun i ↦ z (Sum.inl i)) β -
              empRHS H (fun j ↦ z (Sum.inr j)))‖} ≤ δ := by
  let L : H →L[ℝ] H := (popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))
  let φ : X → H := fun x ↦ L (RKHS.kerFun H x 1)
  have hφ_meas : Measurable φ := L.continuous.measurable.comp hker_meas
  have hβ_meas : Measurable (fun x : X ↦ β x) :=
    measurable_apply_of_measurable_kerFun hker_meas β
  have hvec_eq : ∀ z : Fin n ⊕ Fin m → X,
      ‖L (empCovOp H (fun i ↦ z (Sum.inl i)) β - empRHS H (fun j ↦ z (Sum.inr j)))‖ =
        ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ (z (Sum.inr j)) -
          (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i))‖ := fun z ↦ by
    have hcov : L (empCovOp H (fun i ↦ z (Sum.inl i)) β) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i)) := by
      rw [empCovOp_apply, map_smul, map_sum]
      refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hker_smul : RKHS.kerFun H (z (Sum.inl i)) (β (z (Sum.inl i))) =
          β (z (Sum.inl i)) • RKHS.kerFun H (z (Sum.inl i)) 1 := by
        simpa [smul_eq_mul, mul_one] using
          map_smul (RKHS.kerFun H (z (Sum.inl i))) (β (z (Sum.inl i))) (1 : ℝ)
      rw [hker_smul, map_smul]
    have hrhs : L (empRHS H (fun j ↦ z (Sum.inr j))) =
        (m : ℝ)⁻¹ • ∑ j : Fin m, φ (z (Sum.inr j)) := by rw [empRHS_def, map_smul, map_sum]
    rw [map_sub, hcov, hrhs, norm_sub_rev]
  dsimp [L] at hvec_eq
  simp_rw [hvec_eq]
  have hN_nonneg : 0 ≤ supChristoffelFun H p hTp hlam := by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
    exact (christoffelFun_nonneg H p hTp hlam x₀).trans
      (christoffelFun_le_supChristoffelFun p hTp hlam hκ x₀)
  rcases eq_or_lt_of_le hN_nonneg with hN0 | hN_pos
  · have hφ0 : ∀ x, φ x = 0 := fun x ↦ by
      have hsq : ‖φ x‖ ^ 2 = 0 := le_antisymm
        ((christoffelFun_eq_norm_rpow_sq H p hTp hlam x).symm.trans_le
          ((christoffelFun_le_supChristoffelFun p hTp hlam hκ x).trans_eq hN0.symm))
        (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hempty : {z : Fin n ⊕ Fin m → X |
        (1 + Real.sqrt (2 * Real.log (2 / δ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam) *
          Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) <
        ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ (z (Sum.inr j)) -
          (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • φ (z (Sum.inl i))‖} = ∅ := by
      ext z; simp [hφ0, ← hN0]
    rw [hempty, measureReal_empty]; exact hδ₀.le
  · have hφ_le : ∀ x, ‖φ x‖ ≤ Real.sqrt (supChristoffelFun H p hTp hlam) := fun x ↦
      Real.le_sqrt_of_sq_le ((christoffelFun_eq_norm_rpow_sq H p hTp hlam x).symm.trans_le
        (christoffelFun_le_supChristoffelFun p hTp hlam hκ x))
    exact huang_two_sample_concentration hβ_meas hq hβ_nonneg hb₀ hβ_le hφ_meas
      (Real.sqrt_pos.mpr hN_pos) hφ_le hn hm hδ₀ hδ₂

end TwoSampleConcentration

/-! ### 3. Real Hilbert-Space Cordes Inequality and Resolvent Ratio Bounds -/

section ResolventBounds

/-- `(empCovOp H x + λ • 1) ^ (-1)` coincides with `(RKHS.empiricalResolvent H x hlam).symm`. -/
theorem rpow_neg_one_eq_empiricalResolvent_symm {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    (empCovOp H x + lam • (1 : H →L[ℝ] H)) ^ (-1 : ℝ) =
      (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap := by
  have hsp := isStrictlyPositive_add_smul_one (nonneg_empCovOp H x) hlam
  set B₀ := empCovOp H x + lam • (1 : H →L[ℝ] H)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  apply (RKHS.empiricalResolvent H x hlam).injective
  rw [ContinuousLinearEquiv.coe_coe,
    (RKHS.empiricalResolvent H x hlam).apply_symm_apply,
    RKHS.empiricalResolvent_apply, ← empCovOp_def]
  have hB₀v : empCovOp H x ((B₀ ^ (-1 : ℝ)) v) + lam • ((B₀ ^ (-1 : ℝ)) v) =
      B₀ ((B₀ ^ (-1 : ℝ)) v) := rfl
  rw [hB₀v, ← comp_apply, ← mul_def,
    show B₀ * B₀ ^ (-1 : ℝ) = 1 by
      simpa only [CFC.rpow_one B₀] using CFC.rpow_mul_rpow_neg 1 hsp]
  rfl

/-- Self-adjointness of `(RKHS.empiricalResolvent H x hlam).symm`. -/
theorem isSelfAdjoint_empiricalResolvent_symm {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    IsSelfAdjoint (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro u v
  set R := RKHS.empiricalResolvent H x hlam
  have hsym_op : ∀ a b : H, ⟪empCovOp H x a, b⟫_ℝ = ⟪a, empCovOp H x b⟫_ℝ :=
    (isSelfAdjoint_empCovOp H x).isSymmetric
  have hsym : ∀ a b : H, ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ := fun a b ↦ by
    simp only [R, RKHS.empiricalResolvent_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, ← empCovOp_def]
    rw [hsym_op a b]
  have h := hsym (R.symm u) (R.symm v)
  rw [R.apply_symm_apply, R.apply_symm_apply] at h
  exact h.symm

/-- **Half-power resolvent ratio bound (`eq:1/2Xi`, `sec_4_error_es.tex:50-53`)**:
`‖(λ I + T_p)^{1/2} (λ I + S_{X_p}^* S_{X_p})^{-1/2}‖ ≤ Ξ^{1/2}`. -/
theorem opNorm_half_resolvent_ratio_le_sqrt_xi {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {n : ℕ}
    (p : Measure X) (hTp : (popCovOp H p).IsPositive) (x : Fin n → X)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (1 / 2 : ℝ)) ∘L
        ((empCovOp H x + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))‖ ≤
      Real.sqrt (xiRatioOpNorm H p x hlam) := by
  set A := popCovOp H p + lam • (1 : H →L[ℝ] H)
  set B₀ := empCovOp H x + lam • (1 : H →L[ℝ] H)
  have hA_sp := isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hTp) hlam
  have hB₀_sp := isStrictlyPositive_add_smul_one (nonneg_empCovOp H x) hlam
  set B := B₀ ^ (-1 : ℝ)
  have hB_half : B ^ (1 / 2 : ℝ) = B₀ ^ (-(1 / 2 : ℝ)) := by
    rw [show B = B₀ ^ (-1 : ℝ) from rfl, CFC.rpow_rpow B₀ (-1) (1 / 2 : ℝ) hB₀_sp]
    congr 1; norm_num
  rw [← hB_half, Real.sqrt_eq_rpow, xiRatioOpNorm_def,
    ← rpow_neg_one_eq_empiricalResolvent_symm x hlam]
  exact norm_rpow_comp_rpow_le_real hA_sp.nonneg CFC.rpow_nonneg ⟨by norm_num, by norm_num⟩

/-- Adjoint identity `‖(λ I + T_{X_p})^{-1} (λ I + T_p)‖ = Ξ`. -/
theorem opNorm_empiricalResolvent_symm_comp_pop_eq_xi {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {n : ℕ} (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    ‖(RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap.comp
        (popCovOp H p + lam • (1 : H →L[ℝ] H))‖ = xiRatioOpNorm H p x hlam := by
  set A := popCovOp H p + lam • (1 : H →L[ℝ] H)
  have hA_sa : IsSelfAdjoint A :=
    (isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hTp) hlam).nonneg.isSelfAdjoint
  rw [xiRatioOpNorm_def, ← LinearIsometryEquiv.norm_map adjoint, adjoint_comp,
    (isSelfAdjoint_empiricalResolvent_symm x hlam).adjoint_eq, hA_sa.adjoint_eq]

/-- Adjoint half-power resolvent ratio bound
`‖(λ I + T_{X_p})^{-1/2} (λ I + T_p)^{1/2}‖ ≤ Ξ^{1/2}`. -/
theorem opNorm_half_empiricalResolvent_comp_pop_le_sqrt_xi {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {n : ℕ} (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    ‖((empCovOp H x + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))).comp
        ((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (1 / 2 : ℝ))‖ ≤
      Real.sqrt (xiRatioOpNorm H p x hlam) := by
  rw [← LinearIsometryEquiv.norm_map adjoint, adjoint_comp,
    (CFC.rpow_nonneg (a := empCovOp H x + lam • (1 : H →L[ℝ] H))
      (y := -(1 / 2 : ℝ))).isSelfAdjoint.adjoint_eq,
    (CFC.rpow_nonneg (a := popCovOp H p + lam • (1 : H →L[ℝ] H))
      (y := (1 / 2 : ℝ))).isSelfAdjoint.adjoint_eq]
  exact opNorm_half_resolvent_ratio_le_sqrt_xi p hTp x hlam

/-- **Deterministic resolvent ratio bound (`def:Xi`, `sec_4_error_es.tex:23`)**:
if `‖(λ I + T_p)^{-1/2} (T_p - S_{X_p}^* S_{X_p})‖ ≤ α`, then `Ξ ≤ 2 ((α / √λ)^2 + 1)`. -/
theorem xiRatioOpNorm_le_of_weighted_diff_le {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {n : ℕ}
    (p : Measure X) (hTp : (popCovOp H p).IsPositive) (x : Fin n → X)
    {lam α : ℝ} (hlam : 0 < lam)
    (hα : ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H x)‖ ≤ α) :
    xiRatioOpNorm H p x hlam ≤ 2 * ((α / Real.sqrt lam) ^ 2 + 1) := by
  set T := popCovOp H p
  set Tx := empCovOp H x
  set A := T + lam • (1 : H →L[ℝ] H)
  set B₀ := Tx + lam • (1 : H →L[ℝ] H)
  have hA_sp := isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hTp) hlam
  have hB₀_sp := isStrictlyPositive_add_smul_one (nonneg_empCovOp H x) hlam
  set R_B : H →L[ℝ] H := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
  have hR_B_eq : R_B = B₀ ^ (-1 : ℝ) := (rpow_neg_one_eq_empiricalResolvent_symm x hlam).symm
  have hB_half_sq : (B₀ ^ (-(1 / 2 : ℝ))) ∘L (B₀ ^ (-(1 / 2 : ℝ))) = R_B := by
    rw [hR_B_eq, ← mul_def, ← CFC.rpow_add hB₀_sp.isUnit]; congr 1; norm_num
  have hA_half_sq : (A ^ (1 / 2 : ℝ)) ∘L (A ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [← mul_def, ← CFC.rpow_add hA_sp.isUnit]
    have h0 : (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 := by norm_num
    rw [h0, CFC.rpow_zero A hA_sp.nonneg]
  have hB₀_inv : R_B ∘L B₀ = 1 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [comp_apply, one_apply_eq_self]
    have hB₀v : B₀ v = RKHS.empiricalResolvent H x hlam v := by
      simp [B₀, Tx, empCovOp_def, RKHS.empiricalCovOp_def, RKHS.empiricalResolvent_apply]
    rw [hB₀v]
    exact (RKHS.empiricalResolvent H x hlam).symm_apply_apply v
  have hident : R_B ∘L A =
      1 + (B₀ ^ (-(1 / 2 : ℝ))) ∘L
        (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L
          ((A ^ (-(1 / 2 : ℝ))) ∘L (T - Tx))) := by
    have hA_split : A = B₀ + (T - Tx) := by dsimp [A, B₀]; abel
    have h1 : R_B ∘L (T - Tx) = R_B ∘L ((1 : H →L[ℝ] H) ∘L (T - Tx)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_; simp
    calc R_B ∘L A = R_B ∘L (B₀ + (T - Tx)) := by rw [hA_split]
      _ = R_B ∘L B₀ + R_B ∘L (T - Tx) := comp_add _ _ _
      _ = 1 + R_B ∘L ((1 : H →L[ℝ] H) ∘L (T - Tx)) := by rw [hB₀_inv, h1]
      _ = 1 + ((B₀ ^ (-(1 / 2 : ℝ))) ∘L (B₀ ^ (-(1 / 2 : ℝ)))) ∘L
            (((A ^ (1 / 2 : ℝ)) ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L (T - Tx)) := by
          rw [hB_half_sq, hA_half_sq]
      _ = 1 + (B₀ ^ (-(1 / 2 : ℝ))) ∘L
            (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L
              ((A ^ (-(1 / 2 : ℝ))) ∘L (T - Tx))) := by simp only [comp_assoc]
  have hB_half_norm : ‖B₀ ^ (-(1 / 2 : ℝ))‖ ≤ (Real.sqrt lam)⁻¹ := by
    by_cases hH : Nontrivial H
    · have := hH
      have h1 : B₀ ^ (-(1 / 2 : ℝ)) = (B₀ ^ (-1 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [CFC.rpow_rpow B₀ (-1) (1 / 2 : ℝ) hB₀_sp]; congr 1; norm_num
      have hB1_nn : 0 ≤ B₀ ^ (-1 : ℝ) := CFC.rpow_nonneg
      have hR_norm : ‖B₀ ^ (-1 : ℝ)‖ ≤ lam⁻¹ := by
        rw [← hR_B_eq]; exact RKHS.opNorm_empiricalResolvent_symm_le H x hlam
      rw [h1, CFC.rpow_eq_cfc_real hB1_nn]
      refine norm_cfc_le (inv_nonneg.mpr (Real.sqrt_nonneg lam)) fun r hr ↦ ?_
      have hr_nn : 0 ≤ r := spectrum_nonneg_of_nonneg (x := r) hB1_nn hr
      have hr_le : r ≤ lam⁻¹ := by
        have hle := spectrum.norm_le_norm_of_mem hr
        rw [Real.norm_of_nonneg hr_nn] at hle; exact hle.trans hR_norm
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr_nn _), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hr_le
    · rw [not_nontrivial_iff_subsingleton] at hH
      rw [Subsingleton.elim (B₀ ^ (-(1 / 2 : ℝ))) 0, norm_zero]; positivity
  have hadj_half : ‖(B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))‖ ≤
      Real.sqrt (xiRatioOpNorm H p x hlam) :=
    opNorm_half_empiricalResolvent_comp_pop_le_sqrt_xi p hTp x hlam
  set ξ := xiRatioOpNorm H p x hlam
  have hξ_eq : ξ = ‖R_B ∘L A‖ :=
    (opNorm_empiricalResolvent_symm_comp_pop_eq_xi p hTp x hlam).symm
  have hξ_nonneg : 0 ≤ ξ := by rw [hξ_eq]; exact norm_nonneg _
  have hα_nonneg : 0 ≤ α := (norm_nonneg _).trans hα
  have hξ_quad : ξ ≤ 1 + (α / Real.sqrt lam) * Real.sqrt ξ := by
    conv_lhs => rw [hξ_eq, hident]
    have hone_le : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v ↦ by simp
    calc ‖1 + (B₀ ^ (-(1 / 2 : ℝ))) ∘L
            (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L
              ((A ^ (-(1 / 2 : ℝ))) ∘L (T - Tx)))‖
        ≤ ‖(1 : H →L[ℝ] H)‖ +
            ‖(B₀ ^ (-(1 / 2 : ℝ))) ∘L
              (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L
                ((A ^ (-(1 / 2 : ℝ))) ∘L (T - Tx)))‖ := norm_add_le _ _
      _ ≤ 1 + (Real.sqrt lam)⁻¹ * (Real.sqrt ξ * α) :=
          add_le_add hone_le
            (((opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))).trans
              (mul_le_mul hB_half_norm
                (mul_le_mul hadj_half hα (norm_nonneg _) (Real.sqrt_nonneg _))
                (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))))
      _ = 1 + (α / Real.sqrt lam) * Real.sqrt ξ := by ring
  set r : ℝ := α / Real.sqrt lam
  have hr_nonneg : 0 ≤ r := div_nonneg hα_nonneg (Real.sqrt_nonneg _)
  have h_amgm : 2 * (r * Real.sqrt ξ) ≤ r ^ 2 + ξ := by
    have hsq : 0 ≤ (r - Real.sqrt ξ) ^ 2 := sq_nonneg _; have hrt : Real.sqrt ξ ^ 2 = ξ :=
      Real.sq_sqrt hξ_nonneg; nlinarith
  nlinarith [sq_nonneg r]

end ResolventBounds

/-! ### 4. Empirical Covariance Concentration Bounds -/

section OperatorConcentration

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]

private lemma countable_of_orthonormal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ Metric.nonempty_ball.mpr (by norm_num))
  rw [dist_eq_norm]
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; norm_num
  have h1 : (1 : ℝ) ≤ ‖v i - v j‖ := by nlinarith [norm_nonneg (v i - v j)]
  linarith

private def rankOneL2 {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (b : HilbertBasis ι ℝ S) (u v : S) : lp (fun _ : ι ↦ S) 2 :=
  ⟨fun i ↦ (b.repr u i) • v, by
    change Memℓp (fun i ↦ (b.repr u i) • v) 2
    have hu : Memℓp (b.repr u) 2 := (b.repr u).2
    rw [memℓp_gen_iff (by norm_num)] at hu ⊢
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs, sq_abs,
      mul_pow] at hu ⊢
    exact hu.mul_right (‖v‖ ^ 2)⟩

private lemma norm_rankOneL2 {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (b : HilbertBasis ι ℝ S) (u v : S) :
    ‖rankOneL2 b u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖rankOneL2 b u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by norm_num
    rw [← Real.rpow_two ‖rankOneL2 b u v‖, h2, lp.norm_rpow_eq_tsum (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, rankOneL2, norm_smul, Real.norm_eq_abs,
      sq_abs, mul_pow, tsum_mul_right]
    have hu : ∑' i : ι, (b.repr u i) ^ 2 = ‖u‖ ^ 2 := by
      simpa only [HilbertBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        HilbertBasis.tsum_norm_sq_inner b u
    rw [hu]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1

private lemma columnOperator_rankOneL2 {ι S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [CompleteSpace S] (b : HilbertBasis ι ℝ S) (u v : S) :
    b.columnOperator (rankOneL2 b u v) = (innerSL ℝ u).smulRight v := by
  rw [b.columnOperator_eq_iff]; intro i
  simp [rankOneL2, HilbertBasis.repr_apply_apply, real_inner_comm]

private lemma continuous_rankOneL2 {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (b : HilbertBasis ι ℝ S) :
    Continuous (fun p : S × S ↦ rankOneL2 b p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨u₀, v₀⟩ ε hε
  let M : ℝ := max (‖u₀‖ + 1) (‖v₀‖ + 1)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (3 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), fun ⟨u, v⟩ huv ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at huv
  have hdiff : rankOneL2 b u v - rankOneL2 b u₀ v₀ =
      rankOneL2 b (u - u₀) v + rankOneL2 b u₀ (v - v₀) := by
    ext i
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, rankOneL2, map_sub,
      sub_smul, smul_sub]; abel
  have hv_le : ‖v‖ ≤ M := by
    have h1 : ‖v‖ ≤ ‖v₀‖ + dist v v₀ := by simpa [dist_eq_norm] using norm_le_insert' v v₀
    linarith [le_max_right (‖u₀‖ + 1) (‖v₀‖ + 1)]
  have hu₀_le : ‖u₀‖ ≤ M := by linarith [le_max_left (‖u₀‖ + 1) (‖v₀‖ + 1)]
  rw [dist_eq_norm, hdiff]
  have h1 : ‖rankOneL2 b (u - u₀) v + rankOneL2 b u₀ (v - v₀)‖ ≤
      (ε / (3 * M)) * M + M * (ε / (3 * M)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_rankOneL2, norm_rankOneL2, ← dist_eq_norm u u₀, ← dist_eq_norm v v₀]
    exact add_le_add (mul_le_mul huv.1.2.le hv_le (norm_nonneg _) (by positivity))
      (mul_le_mul hu₀_le huv.2.2.le dist_nonneg hM.le)
  have h2 : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by field_simp [hM.ne']; ring
  linarith

omit [RKHS ℝ H X ℝ] in
private lemma rankOne_operator_concentration
    {p : Measure X} [IsProbabilityMeasure p]
    {ψ φ : X → H} (hψ_meas : Measurable ψ) (hφ_meas : Measurable φ)
    {μ_op σ_op : ℝ} (hμ_op : ∀ y, ‖ψ y‖ * ‖φ y‖ ≤ μ_op / 2)
    (hσ_pos : 0 < σ_op) (hσ_sq : ∫ y, (‖ψ y‖ * ‖φ y‖) ^ 2 ∂p ≤ σ_op ^ 2)
    {n : ℕ} (hn : 0 < n) {u' : ℝ} (hu'₀ : 0 ≤ u') :
    (Measure.pi (fun _ : Fin n ↦ p)).real
        {x | (Real.sqrt ((n : ℝ) * σ_op ^ 2) + u') / (n : ℝ) <
          ‖(∫ y, (innerSL ℝ (φ y)).smulRight (ψ y) ∂p) -
            (n : ℝ)⁻¹ • ∑ i : Fin n, (innerSL ℝ (φ (x i))).smulRight (ψ (x i))‖} ≤
      Real.exp (-(u' ^ 2) / (2 * ((n : ℝ) * σ_op ^ 2 + μ_op * u' / 3))) := by
  let K_op : X → (H →L[ℝ] H) := fun y ↦ (innerSL ℝ (φ y)).smulRight (ψ y)
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure p
  have hμ_nonneg : 0 ≤ μ_op := by
    linarith [mul_nonneg (norm_nonneg (ψ y₀)) (norm_nonneg (φ y₀)), hμ_op y₀]
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  have := countable_of_orthonormal b.orthonormal
  let : MeasurableSpace (lp (fun _ : w ↦ H) 2) := borel _
  have : BorelSpace (lp (fun _ : w ↦ H) 2) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : w ↦ H) 2) := lp.separableSpace (by norm_num)
  let Z : X → lp (fun _ : w ↦ H) 2 := fun y ↦ rankOneL2 b (φ y) (ψ y)
  have hZ_meas : Measurable Z :=
    (continuous_rankOneL2 b).measurable.comp (hφ_meas.prodMk hψ_meas)
  have hZ_norm_le : ∀ y, ‖Z y‖ ≤ μ_op / 2 := fun y ↦ by
    dsimp [Z]; rw [norm_rankOneL2, mul_comm]; exact hμ_op y
  have hZ_int : Integrable Z p :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable (μ_op / 2) (Eventually.of_forall hZ_norm_le)
  let Φ : lp (fun _ : w ↦ H) 2 →L[ℝ] (H →L[ℝ] H) := b.columnOperator
  have hΦ_Z : ∀ y, Φ (Z y) = K_op y := fun y ↦ columnOperator_rankOneL2 b (φ y) (ψ y)
  have hΦ_mean : Φ (∫ y, Z y ∂p) = ∫ y, K_op y ∂p := by
    rw [← Φ.integral_comp_comm hZ_int]; simp_rw [hΦ_Z]
  let μ_Z : lp (fun _ : w ↦ H) 2 := ∫ y, Z y ∂p
  have hμZ_norm : ‖μ_Z‖ ≤ μ_op / 2 :=
    (norm_integral_le_integral_norm Z).trans
      ((integral_mono hZ_int.norm (integrable_const _) hZ_norm_le).trans_eq (by simp))
  have hΦ_norm : ∀ v : lp (fun _ : w ↦ H) 2, ‖Φ v‖ ≤ ‖v‖ := fun v ↦ by
    have h_hs : ‖b.columnOperator v‖ ≤ (b.columnOperator v).hilbertSchmidtNorm := by
      refine norm_le_hilbertSchmidtNorm _ b ?_
      rw [b.hilbertSchmidtEnergy_columnOperator v]; exact ENNReal.coe_ne_top
    exact h_hs.trans_eq (b.hilbertSchmidtNorm_columnOperator v)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_op_le : ∀ x : Fin n → X,
      ‖(∫ y, K_op y ∂p) - (n : ℝ)⁻¹ • ∑ i : Fin n, K_op (x i)‖ ≤
        (n : ℝ)⁻¹ * ‖∑ i : Fin n, (Z (x i) - μ_Z)‖ := fun x ↦ by
    have hsum_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, K_op (x i) =
        Φ ((n : ℝ)⁻¹ • ∑ i : Fin n, Z (x i)) := by
      simp_rw [← hΦ_Z]; rw [map_smul, map_sum]
    have hdiff_eq : μ_Z - (n : ℝ)⁻¹ • ∑ i : Fin n, Z (x i) =
        -(n : ℝ)⁻¹ • ∑ i : Fin n, (Z (x i) - μ_Z) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, neg_mul, inv_mul_cancel₀ hn_pos.ne', neg_one_smul,
        neg_smul]
      abel
    rw [← hΦ_mean, hsum_eq, ← map_sub]
    calc ‖Φ (μ_Z - (n : ℝ)⁻¹ • ∑ i : Fin n, Z (x i))‖
        ≤ ‖μ_Z - (n : ℝ)⁻¹ • ∑ i : Fin n, Z (x i)‖ := hΦ_norm _
      _ = ‖-(n : ℝ)⁻¹ • ∑ i : Fin n, (Z (x i) - μ_Z)‖ := by rw [hdiff_eq]
      _ = (n : ℝ)⁻¹ * ‖∑ i : Fin n, (Z (x i) - μ_Z)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_nonneg hn_pos.le]
  let π := Measure.pi (fun _ : Fin n ↦ p)
  let W : Fin n → (Fin n → X) → lp (fun _ : w ↦ H) 2 := fun i x ↦ Z (x i) - μ_Z
  have hW_indep : iIndepFun W π :=
    iIndepFun_pi fun i ↦ (hZ_meas.sub measurable_const).aemeasurable
  have hW_meas : ∀ i, AEMeasurable (W i) π := fun i ↦
    ((hZ_meas.sub measurable_const).comp (measurable_pi_apply i)).aemeasurable
  have hW_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ x, W i x ∂π = 0 := fun i _ ↦ by
    have hm_w : Measurable (fun y ↦ Z y - μ_Z) := hZ_meas.sub measurable_const
    have h_eval : ∫ x, Z (x i) - μ_Z ∂π = ∫ y, Z y - μ_Z ∂p := by
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ p) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable hm_w.aestronglyMeasurable]
    change ∫ x, Z (x i) - μ_Z ∂π = 0
    rw [h_eval, integral_sub hZ_int (integrable_const μ_Z), integral_const, probReal_univ,
      one_smul, sub_self]
  have hW_bound : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ x ∂π, ‖W i x‖ ≤ μ_op := fun i _ ↦
    Eventually.of_forall fun x ↦ by
      dsimp [W]; linarith [norm_sub_le (Z (x i)) μ_Z, hZ_norm_le (x i), hμZ_norm]
  have hW_sq : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ x, ‖W i x‖ ^ 2 ∂π ≤ σ_op ^ 2 := by
    intro i _
    have hm_wsq : Measurable (fun y ↦ ‖Z y - μ_Z‖ ^ 2) :=
      ((hZ_meas.sub measurable_const).norm).pow_const 2
    have h_eval : ∫ x, ‖Z (x i) - μ_Z‖ ^ 2 ∂π = ∫ y, ‖Z y - μ_Z‖ ^ 2 ∂p := by
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ p) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable hm_wsq.aestronglyMeasurable]
    change ∫ x, ‖Z (x i) - μ_Z‖ ^ 2 ∂π ≤ σ_op ^ 2
    rw [h_eval]
    simp_rw [norm_sub_sq_real]
    have hsq_int : Integrable (fun y ↦ ‖Z y‖ ^ 2) p :=
      Integrable.of_bound (hZ_meas.norm.pow_const 2).aestronglyMeasurable ((μ_op / 2) ^ 2)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hZ_norm_le y) 2)
    have hinn_int : Integrable (fun y ↦ 2 * ⟪Z y, μ_Z⟫_ℝ) p := by
      have h1 : Integrable (fun y ↦ ⟪μ_Z, Z y⟫_ℝ) p := (innerSL ℝ μ_Z).integrable_comp hZ_int
      exact (h1.congr (Eventually.of_forall fun y ↦ real_inner_comm (Z y) μ_Z)).const_mul 2
    have hsub_int : Integrable (fun y ↦ ‖Z y‖ ^ 2 - 2 * ⟪Z y, μ_Z⟫_ℝ) p := hsq_int.sub hinn_int
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hsq_int hinn_int, integral_const_mul]
    have hinn_eq : ∫ y, ⟪Z y, μ_Z⟫_ℝ ∂p = ‖μ_Z‖ ^ 2 := by
      have hcomm : ∫ y, ⟪μ_Z, Z y⟫_ℝ ∂p = ⟪μ_Z, ∫ y, Z y ∂p⟫_ℝ :=
        (innerSL ℝ μ_Z).integral_comp_comm hZ_int
      rw [← integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_comm (Z y) μ_Z),
        hcomm, real_inner_self_eq_norm_sq]
    rw [hinn_eq, integral_const, probReal_univ, one_smul]
    have hZ_sq_eq : (fun y ↦ ‖Z y‖ ^ 2) = fun y ↦ (‖ψ y‖ * ‖φ y‖) ^ 2 :=
      funext fun y ↦ by dsimp [Z]; rw [norm_rankOneL2, mul_comm]
    rw [hZ_sq_eq]; nlinarith [sq_nonneg ‖μ_Z‖]
  have hsub : {x : Fin n → X |
        (Real.sqrt ((n : ℝ) * σ_op ^ 2) + u') / (n : ℝ) <
          ‖(∫ y, K_op y ∂p) - (n : ℝ)⁻¹ • ∑ i : Fin n, K_op (x i)‖} ⊆
      {x : Fin n → X | Real.sqrt ((n : ℝ) * σ_op ^ 2) + u' ≤ ‖∑ i : Fin n, W i x‖} := fun x hx ↦ by
    have h1 := hx.trans_le (h_op_le x)
    rw [div_lt_iff₀ hn_pos, inv_mul_eq_div, div_mul_cancel₀ _ hn_pos.ne'] at h1; exact h1.le
  have hV : 0 < ((Finset.univ : Finset (Fin n)).card : ℝ) * σ_op ^ 2 := by
    simp only [Finset.card_univ, Fintype.card_fin]; positivity
  have hbern := PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le_bernstein
    hW_indep hW_meas hW_mean hW_bound hW_sq hV hu'₀
  simp only [Finset.card_univ, Fintype.card_fin] at hbern
  exact (measureReal_mono hsub).trans hbern

/-- Strict lower bound `5 / 8 < log 2`. -/
theorem five_eighths_lt_log_two : (5 / 8 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  refine lt_of_pow_lt_pow_left₀ 8 (by norm_num) ?_
  have hexp5 : (Real.exp (5 / 8 : ℝ)) ^ 8 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul, show (8 : ℕ) * (5 / 8 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (Real.exp (5 / 8 : ℝ)) ^ 8 = (Real.exp 1) ^ 5 := hexp5
    _ < (3 : ℝ) ^ 5 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    _ < (2 : ℝ) ^ 8 := by norm_num

private lemma log_two_le_log_two_div {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Real.log 2 ≤ Real.log (2 / δ) :=
  Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith))

/-- Upper bound `log (6 / δ) ≤ 3 * log (2 / δ)` for `0 < δ ≤ 1`. -/
theorem log_six_div_le_three_mul {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Real.log (6 / δ) ≤ 3 * Real.log (2 / δ) := by
  have hlog2 : Real.log 2 ≤ Real.log (2 / δ) := log_two_le_log_two_div hδ₀ hδ₁
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    calc Real.log 3 ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  rw [show (6 / δ : ℝ) = 3 * (2 / δ) by ring, Real.log_mul (by norm_num) (div_pos two_pos hδ₀).ne']
  linarith

private lemma bernstein_log_tail_le {V μ L δ : ℝ}
    (hV : 0 < V) (hμ : 0 ≤ μ) (hL : Real.log 2 ≤ L) (hδ₀ : 0 < δ)
    (hL_eq : L = Real.log (2 / δ)) :
    let u' := Real.sqrt V * (2 * L - 1) + μ * L
    0 ≤ u' ∧ Real.exp (-(u' ^ 2) / (2 * (V + μ * u' / 3))) ≤ δ := by
  intro u'
  have hk : (5 / 8 : ℝ) < Real.log 2 := five_eighths_lt_log_two
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) hL
  have h2L1 : 0 ≤ 2 * L - 1 := by linarith
  have hu'₀ : 0 ≤ u' := by dsimp [u']; positivity
  refine ⟨hu'₀, ?_⟩
  have hD_pos : 0 < 2 * (V + μ * u' / 3) := by positivity
  have hexp_le : L - Real.log 2 ≤ u' ^ 2 / (2 * (V + μ * u' / 3)) := by
    rw [le_div_iff₀ hD_pos]
    have hV_sq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
    have h_id : u' ^ 2 - 2 * (V + μ * u' / 3) * (L - Real.log 2) =
        V * ((2 * L - 3 / 2) ^ 2 + (2 * Real.log 2 - 5 / 4)) +
          (2 / 3 : ℝ) * Real.sqrt V * μ * (2 * L - 1) * (2 * L + Real.log 2) +
          (1 / 3 : ℝ) * μ ^ 2 * L * (L + 2 * Real.log 2) := by
      dsimp [u']; rw [add_sq, mul_pow, hV_sq]; ring
    have h_rem_nn : 0 ≤ V * ((2 * L - 3 / 2) ^ 2 + (2 * Real.log 2 - 5 / 4)) +
        (2 / 3 : ℝ) * Real.sqrt V * μ * (2 * L - 1) * (2 * L + Real.log 2) +
        (1 / 3 : ℝ) * μ ^ 2 * L * (L + 2 * Real.log 2) := by
      have hlog_pos : 0 ≤ 2 * Real.log 2 - 5 / 4 := by linarith
      have hL2 : 0 ≤ 2 * L + Real.log 2 := by linarith
      have hL3 : 0 ≤ L + 2 * Real.log 2 := by linarith
      positivity
    linarith
  calc Real.exp (-(u' ^ 2) / (2 * (V + μ * u' / 3)))
      ≤ Real.exp (-(L - Real.log 2)) :=
        Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hexp_le)
    _ = Real.exp (Real.log 2) * Real.exp (-L) := by rw [← Real.exp_add]; congr 1; ring
    _ = 2 * Real.exp (-L) := by rw [Real.exp_log two_pos]
    _ = δ := by rw [hL_eq, Real.exp_neg, Real.exp_log (div_pos two_pos hδ₀), inv_div]; ring

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma popCovOp_sub_empCovOp_eq_zero_of_ker_le_zero (p : Measure X)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ 0) {n : ℕ} (x : Fin n → X) :
    popCovOp H p - empCovOp H x = 0 := by
  have hker0 : ∀ y : X, RKHS.kerFun H y = 0 := fun y ↦ by
    refine ContinuousLinearMap.ext fun r ↦ ?_
    have h1 : RKHS.kerFun H y 1 = 0 := norm_le_zero_iff.mp (hκ y)
    have h2 : RKHS.kerFun H y r = r • RKHS.kerFun H y 1 := by
      simpa [smul_eq_mul, mul_one] using map_smul (RKHS.kerFun H y) r (1 : ℝ)
    rw [h2, h1, smul_zero, zero_apply]
  simp [popCovOp_def, RKHS.covOp_def, empCovOp_def, RKHS.empiricalCovOp_def, hker0]

/-- **Effective dimension expectation bound (`sec_2_assum.tex:61`)**:
`∫ x, C_λ(x) dp(x) ≤ N(λ) = effectiveDim(T_p, λ)`. -/
theorem integral_christoffelFun_le_effectiveDim
    {p : Measure X} [IsProbabilityMeasure p]
    (hTp : (popCovOp H p).IsPositive) {lam : ℝ} (hlam : 0 < lam)
    {κ₀ : ℝ} (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) :
    ∫ x, christoffelFun H p hTp hlam x ∂p ≤
      ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam := by
  set T := popCovOp H p
  have hint_p := integrable_rankOne_kerFun_eval p hker_meas hκ
  set R_lam : H →L[ℝ] H := (posAddSmulEquiv T hTp hlam).symm.toContinuousLinearMap
  have hR_eq : R_lam = (T + lam • (1 : H →L[ℝ] H)) ^ (-1 : ℝ) :=
    (rpow_neg_one_eq_posAddSmulEquiv_symm hTp hlam).symm
  have hR_nonneg : 0 ≤ R_lam := by rw [hR_eq]; exact CFC.rpow_nonneg
  have hR_unit : IsUnit R_lam := by
    rw [hR_eq]
    exact (IsStrictlyPositive.rpow _ (-1)
      (isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hTp) hlam)).isUnit
  set R_half : H →L[ℝ] H := R_lam ^ (1 / 2 : ℝ)
  have hRh_sa : IsSelfAdjoint R_half :=
    (CFC.rpow_nonneg (a := R_lam) (y := (1 / 2 : ℝ))).isSelfAdjoint
  have hRh_sq : R_half * R_half = R_lam := by
    rw [← CFC.rpow_add hR_unit, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, CFC.rpow_one R_lam]
  have hcomm_R : Commute T R_lam := comp_posAddSmulEquiv_symm_comm T hTp hlam
  have hcomm_Rh : Commute T R_half := by
    have hstar : Commute (star R_lam) T := by
      rw [ContinuousLinearMap.star_eq_adjoint, hR_nonneg.isSelfAdjoint.adjoint_eq]
      exact hcomm_R.symm
    dsimp [R_half]; rw [CFC.rpow_eq_cfc_real hR_nonneg]; exact (hcomm_R.symm.cfc hstar _).symm
  have hTR_factor : T.comp R_lam = R_half.comp (T.comp R_half) := by
    change T * R_lam = R_half * (T * R_half)
    conv_lhs => rw [← hRh_sq, ← mul_assoc, hcomm_Rh.eq, mul_assoc]
  have hquad_eq : ∀ v : H,
      ⟪v, (T.comp R_lam) v⟫_ℝ = ∫ x, ⟪v, R_half (RKHS.kerFun H x 1)⟫_ℝ ^ 2 ∂p := fun v ↦ by
    rw [hTR_factor, comp_apply, comp_apply, ← adjoint_inner_left, hRh_sa.adjoint_eq]
    have hsym : ⟪R_half v, T (R_half v)⟫_ℝ = ⟪T (R_half v), R_half v⟫_ℝ := real_inner_comm _ _
    rw [hsym]; change ⟪popCovOp H p (R_half v), R_half v⟫_ℝ = _
    rw [popCovOp_def, RKHS.inner_covOp_eq_integral H hint_p (R_half v) (R_half v)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hev : R_half v x = ⟪v, R_half (RKHS.kerFun H x 1)⟫_ℝ := by
      calc R_half v x = ⟪R_half v, RKHS.kerFun H x 1⟫_ℝ := by
            rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
        _ = ⟪v, adjoint R_half (RKHS.kerFun H x 1)⟫_ℝ := (adjoint_inner_right _ _ _).symm
        _ = ⟪v, R_half (RKHS.kerFun H x 1)⟫_ℝ := by rw [hRh_sa.adjoint_eq]
    rw [hev, RCLike.inner_apply, conj_trivial, sq]
  let ψ : X → H := fun x ↦ R_half (RKHS.kerFun H x 1)
  have hψ_meas : Measurable ψ := R_half.continuous.measurable.comp hker_meas
  have hC_eq_ψ : ∀ x, christoffelFun H p hTp hlam x = ‖ψ x‖ ^ 2 := fun x ↦ by
    rw [christoffelFun_def]; change ⟪RKHS.kerFun H x 1, R_lam (RKHS.kerFun H x 1)⟫_ℝ = ‖ψ x‖ ^ 2
    rw [← hRh_sq, mul_def, comp_apply, ← adjoint_inner_left, hRh_sa.adjoint_eq,
      real_inner_self_eq_norm_sq]
  have hC_int := integrable_christoffelFun hTp hlam hκ hker_meas
  have hTR_pos : (T.comp R_lam).IsPositive := isPositive_comp_posAddSmulEquiv_symm T hTp hlam
  have h_inner_int : ∀ u : H, ‖u‖ = 1 → Integrable (fun x ↦ ⟪u, ψ x⟫_ℝ ^ 2) p := fun u hu ↦ by
    refine Integrable.of_bound
      ((continuous_const.inner continuous_id).measurable.comp hψ_meas |>.pow_const 2
        |>.aestronglyMeasurable) (κ₀ ^ 2 / lam) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hcs : |⟪u, ψ x⟫_ℝ| ≤ ‖u‖ * ‖ψ x‖ := abs_real_inner_le_norm _ _
    rw [hu, one_mul] at hcs
    calc |⟪u, ψ x⟫_ℝ| ^ 2 ≤ ‖ψ x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = christoffelFun H p hTp hlam x := (hC_eq_ψ x).symm
      _ ≤ κ₀ ^ 2 / lam := christoffelFun_le_sq_div_lam p hTp hlam hκ x
  have h_fin_bound : ∀ {m : ℕ} (v : Fin m → H), Orthonormal ℝ v →
      ∑ k : Fin m, ⟪v k, (T.comp R_lam) (v k)⟫_ℝ ≤ ∫ x, christoffelFun H p hTp hlam x ∂p := by
    intro m v hv; simp_rw [hquad_eq]
    have hsum_int : ∀ s : Finset (Fin m), Integrable (fun x ↦ ∑ k ∈ s, ⟪v k, ψ x⟫_ℝ ^ 2) p ∧
        ∑ k ∈ s, ∫ x, ⟪v k, ψ x⟫_ℝ ^ 2 ∂p = ∫ x, ∑ k ∈ s, ⟪v k, ψ x⟫_ℝ ^ 2 ∂p := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(h_inner_int (v a) (hv.1 a)).add ih.1,
          by rw [integral_add (h_inner_int (v a) (hv.1 a)) ih.1, ih.2]⟩
    rw [(hsum_int Finset.univ).2]
    refine integral_mono (hsum_int Finset.univ).1 hC_int fun x ↦ ?_
    rw [hC_eq_ψ x]; simpa only [Real.norm_eq_abs, sq_abs] using hv.sum_inner_products_le (ψ x)
  have h_nuc_ne_top : (T.comp R_lam).nuclearENorm ≠ ⊤ := by
    rw [nuclearENorm_eq_iSup_kyFanGauge]
    have hle : (⨆ k : ℕ, ((T.comp R_lam).kyFanGauge k : ℝ≥0∞)) ≤
        ENNReal.ofReal (κ₀ ^ 2 / lam) := by
      refine iSup_le fun k ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ContinuousLinearMap.IsPositive.kyFanGauge_le_iff hTR_pos]; intro m _ v hv
      simpa only [RCLike.re_to_real] using
        (h_fin_bound v hv).trans ((integral_mono hC_int (integrable_const (κ₀ ^ 2 / lam))
          (christoffelFun_le_sq_div_lam p hTp hlam hκ)).trans_eq (by simp))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  have := countable_of_orthonormal b.orthonormal
  let g : w → X → ℝ := fun i x ↦ ⟪b i, ψ x⟫_ℝ ^ 2
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    ((continuous_const.inner continuous_id).measurable.comp hψ_meas).pow_const 2
  have hg_nonneg : ∀ i x, 0 ≤ g i x := fun _ _ ↦ sq_nonneg _
  have hg_tsum : ∀ x, ∑' i : w, g i x = christoffelFun H p hTp hlam x := fun x ↦ by
    rw [hC_eq_ψ x]
    simpa only [g, HilbertBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      HilbertBasis.tsum_norm_sq_inner b (ψ x)
  have h_sum_finite : ∀ s : Finset w,
      ∑ i ∈ s, ∫ x, g i x ∂p ≤ ContinuousLinearMap.effectiveDim T hTp hlam := by
    intro s
    let e : s ≃ Fin s.card := s.equivFin
    let v : Fin s.card → H := fun k ↦ b (e.symm k)
    have hv : Orthonormal ℝ v := ⟨fun k ↦ b.orthonormal.1 (e.symm k),
      fun k₁ k₂ hk ↦ b.orthonormal.2 (fun h ↦ hk (e.symm.injective (Subtype.ext h)))⟩
    have hsum_eq : ∑ i ∈ s, ∫ x, g i x ∂p = ∑ k : Fin s.card, ⟪v k, (T.comp R_lam) (v k)⟫_ℝ := by
      rw [← Finset.sum_coe_sort s (fun i ↦ ∫ x, g i x ∂p),
        ← e.symm.sum_comp (fun i : s ↦ ∫ x, g i x ∂p)]
      exact Finset.sum_congr rfl fun k _ ↦ (hquad_eq (b (e.symm k))).symm
    rw [hsum_eq, effectiveDim_def]
    have hky : ∑ k : Fin s.card, ⟪v k, (T.comp R_lam) (v k)⟫_ℝ ≤
        ((T.comp R_lam).kyFanGauge s.card : ℝ) := by
      have h1 := (ContinuousLinearMap.IsPositive.kyFanGauge_le_iff hTR_pos (k := s.card)
        (c := ((T.comp R_lam).kyFanGauge s.card : ℝ))).mp le_rfl s.card le_rfl v hv
      simpa only [RCLike.re_to_real] using h1
    exact hky.trans
      (ENNReal.toReal_mono h_nuc_ne_top ((T.comp R_lam).kyFanGauge_le_nuclearENorm s.card))
  have h_summable : Summable (fun i : w ↦ ∫ x, g i x ∂p) :=
    summable_of_sum_le (fun i ↦ integral_nonneg (hg_nonneg i)) h_sum_finite
  have h_tsum_le : ∑' i : w, ∫ x, g i x ∂p ≤ ContinuousLinearMap.effectiveDim T hTp hlam :=
    h_summable.tsum_le_of_sum_le h_sum_finite
  have h_int_tsum : ∫ x, ∑' i : w, g i x ∂p = ∑' i : w, ∫ x, g i x ∂p := by
    refine integral_tsum (fun i ↦ (hg_meas i).aestronglyMeasurable) ?_
    have h_enorm : ∀ i : w, (∫⁻ x, ‖g i x‖ₑ ∂p) = ENNReal.ofReal (∫ x, g i x ∂p) := fun i ↦ by
      simp_rw [Real.eNorm_eq_ofReal (hg_nonneg i _)]
      exact (ofReal_integral_eq_lintegral_ofReal (h_inner_int (b i) (b.orthonormal.1 i))
        (Eventually.of_forall (hg_nonneg i))).symm
    simp_rw [h_enorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg (hg_nonneg i)) h_summable]
    exact ENNReal.ofReal_ne_top
  simp_rw [hg_tsum] at h_int_tsum; rw [h_int_tsum]; exact h_tsum_le

/-- **Equation `(4.5)`** (`1st_bound_of_3`, `sec_4_error_es.tex:21`): operator-norm concentration
of `T_p - S_{X_p}^* S_{X_p}` at rate `(4 κ_0^2 / √n) log(2 / δ)` for `0 < δ ≤ 1`. -/
theorem empCovOp_concentration
    {p : Measure X} [IsProbabilityMeasure p]
    {κ₀ : ℝ} (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (Measure.pi (fun _ : Fin n ↦ p)).real
        {x | (4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * Real.log (2 / δ) <
          ‖popCovOp H p - empCovOp H x‖} ≤ δ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ_nonneg : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  rcases eq_or_lt_of_le hκ_nonneg with rfl | hκ_pos
  · have hempty : {x : Fin n → X |
        (4 * (0 : ℝ) ^ 2 / Real.sqrt (n : ℝ)) * Real.log (2 / δ) <
          ‖popCovOp H p - empCovOp H x‖} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [popCovOp_sub_empCovOp_eq_zero_of_ker_le_zero p hκ x, norm_zero]; simp
    rw [hempty, measureReal_empty]; exact hδ₀.le
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set L : ℝ := Real.log (2 / δ)
    set t : ℝ := (4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * L
    set V : ℝ := (n : ℝ) * (κ₀ ^ 2) ^ 2
    set μ : ℝ := 2 * κ₀ ^ 2
    obtain ⟨hu'₀, htail⟩ := bernstein_log_tail_le (V := V) (μ := μ) (L := L)
      (by positivity) (by positivity) (log_two_le_log_two_div hδ₀ hδ₁) hδ₀ rfl
    set u' : ℝ := Real.sqrt V * (2 * L - 1) + μ * L
    have hpt : ∀ y, (‖RKHS.kerFun H y 1‖ * ‖RKHS.kerFun H y 1‖) ^ 2 ≤ (κ₀ ^ 2) ^ 2 := fun y ↦
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by nlinarith [norm_nonneg (RKHS.kerFun H y 1), hκ y]) 2
    have hconc := rankOne_operator_concentration (p := p) hker_meas hker_meas
      (μ_op := μ) (σ_op := κ₀ ^ 2)
      (fun y ↦ by
        nlinarith [norm_nonneg (RKHS.kerFun H y 1), hκ y, show μ / 2 = κ₀ ^ 2 by dsimp [μ]; ring])
      (by positivity)
      ((integral_mono (Integrable.of_bound
          ((hker_meas.norm.mul hker_meas.norm).pow_const 2).aestronglyMeasurable
          ((κ₀ ^ 2) ^ 2) (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y))
        (integrable_const ((κ₀ ^ 2) ^ 2)) hpt).trans_eq (by simp)) hn hu'₀
    have h_op_eq : ∀ x : Fin n → X,
        (∫ y, (innerSL ℝ (RKHS.kerFun H y 1)).smulRight (RKHS.kerFun H y 1) ∂p) -
          (n : ℝ)⁻¹ • ∑ i : Fin n,
            (innerSL ℝ (RKHS.kerFun H (x i) 1)).smulRight (RKHS.kerFun H (x i) 1) =
        popCovOp H p - empCovOp H x := fun x ↦ by
      simp_rw [← rankOne_op_eq_smulRight_kerFun]
      rw [popCovOp_def, RKHS.covOp_def, empCovOp_def, RKHS.empiricalCovOp_def]
    simp_rw [h_op_eq] at hconc
    have hthr_le : (Real.sqrt V + u') / (n : ℝ) ≤ t := by
      rw [div_le_iff₀ hn_pos]
      have hV_eq : Real.sqrt V = Real.sqrt (n : ℝ) * κ₀ ^ 2 := by
        dsimp [V]; rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq (sq_nonneg κ₀)]
      have hnt_eq : t * (n : ℝ) = 4 * Real.sqrt (n : ℝ) * κ₀ ^ 2 * L := by
        have h1 : (4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = 4 * κ₀ ^ 2 :=
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne'
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc t * (n : ℝ) = (4 * κ₀ ^ 2 / Real.sqrt (n : ℝ) * L) *
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by dsimp [t]; rw [hsqn]
          _ = ((4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) * L := by
              ring
          _ = 4 * Real.sqrt (n : ℝ) * κ₀ ^ 2 * L := by rw [h1]; ring
      dsimp [u', μ]; rw [hV_eq, hnt_eq]
      have hsqn_ge : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hδ₀).mpr (hδ₁.trans one_le_two))
      have hKL_nn : 0 ≤ κ₀ ^ 2 * L := mul_nonneg (sq_nonneg κ₀) hL_nn
      nlinarith [sq_nonneg κ₀, Real.sqrt_nonneg (n : ℝ)]
    exact (measureReal_mono fun x hx ↦ hthr_le.trans_lt hx).trans (hconc.trans htail)

/-- **Equation `(4.6)`** (`2nd_bound_of_3`, `sec_4_error_es.tex:22`): effective-dimension
concentration of `(λ I + T_p)^{-1/2} (T_p - S_{X_p}^* S_{X_p})` at rate
`B_{n, λ} log(2 / δ)` for `0 < δ ≤ 1`. -/
theorem weighted_empCovOp_concentration
    {p : Measure X} [IsProbabilityMeasure p]
    (hTp : (popCovOp H p).IsPositive) {lam : ℝ} (hlam : 0 < lam)
    {κ₀ : ℝ} (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (Measure.pi (fun _ : Fin n ↦ p)).real
        {x | bnAux κ₀ n lam (ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam) *
            Real.log (2 / δ) <
          ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
            (popCovOp H p - empCovOp H x)‖} ≤ δ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ_nonneg : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  set effDim := ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam
  have heff_nonneg : 0 ≤ effDim := effectiveDim_nonneg (popCovOp H p) hTp hlam
  let W_half : H →L[ℝ] H := (popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))
  let ψ : X → H := fun y ↦ W_half (RKHS.kerFun H y 1)
  have hψ_meas : Measurable ψ := W_half.continuous.measurable.comp hker_meas
  have hψ_sq : ∀ y, ‖ψ y‖ ^ 2 = christoffelFun H p hTp hlam y := fun y ↦
    (christoffelFun_eq_norm_rpow_sq H p hTp hlam y).symm
  have hψ_norm_le : ∀ y, ‖ψ y‖ ≤ κ₀ / Real.sqrt lam := fun y ↦ by
    have hsq : ‖ψ y‖ ^ 2 ≤ (κ₀ / Real.sqrt lam) ^ 2 := by
      rw [hψ_sq y, div_pow, Real.sq_sqrt hlam.le]
      exact christoffelFun_le_sq_div_lam p hTp hlam hκ y
    exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hκ_nonneg (Real.sqrt_nonneg _))).mp hsq
  have hint_p := integrable_rankOne_kerFun_eval p hker_meas hκ
  have h_op_eq : ∀ x : Fin n → X,
      (∫ y, (innerSL ℝ (RKHS.kerFun H y 1)).smulRight (ψ y) ∂p) -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          (innerSL ℝ (RKHS.kerFun H (x i) 1)).smulRight (ψ (x i)) =
      W_half ∘L (popCovOp H p - empCovOp H x) := by
    intro x
    have h_rank : ∀ y, (innerSL ℝ (RKHS.kerFun H y 1)).smulRight (ψ y) =
        W_half.comp ((RKHS.kerFun H y).comp (RKHS.eval H y)) := fun y ↦ by
      rw [rankOne_op_eq_smulRight_kerFun]
      refine ContinuousLinearMap.ext fun f ↦ ?_
      simp [ψ, smulRight_apply, innerSL_apply_apply, comp_apply]
    simp_rw [h_rank]
    have h_pop : ∫ y, W_half.comp ((RKHS.kerFun H y).comp (RKHS.eval H y)) ∂p =
        W_half.comp (popCovOp H p) := by
      rw [popCovOp_def, RKHS.covOp_def]
      exact ((ContinuousLinearMap.compL ℝ H H H) W_half).integral_comp_comm hint_p
    have h_emp : (n : ℝ)⁻¹ • ∑ i : Fin n,
          W_half.comp ((RKHS.kerFun H (x i)).comp (RKHS.eval H (x i))) =
        W_half.comp (empCovOp H x) := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [smul_apply, FunLike.coe_sum, Finset.sum_apply, comp_apply,
        empCovOp_apply, map_smul, map_sum]
      simp only [comp_apply, RKHS.eval_apply]
    rw [h_pop, h_emp, ← comp_sub]
  rcases eq_or_lt_of_le hκ_nonneg with rfl | hκ_pos
  · have hempty : {x : Fin n → X |
        bnAux 0 n lam effDim * Real.log (2 / δ) <
          ‖W_half ∘L (popCovOp H p - empCovOp H x)‖} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [popCovOp_sub_empCovOp_eq_zero_of_ker_le_zero p hκ x, comp_zero, norm_zero]
      simp [bnAux_def]
    rw [hempty, measureReal_empty]; exact hδ₀.le
  have hC_int := integrable_christoffelFun hTp hlam hκ hker_meas
  rcases eq_or_lt_of_le heff_nonneg with heff0 | heff_pos
  · have hC_int_zero : ∫ y, christoffelFun H p hTp hlam y ∂p = 0 :=
      le_antisymm ((integral_christoffelFun_le_effectiveDim hTp hlam hκ hker_meas).trans_eq
        heff0.symm) (integral_nonneg (christoffelFun_nonneg H p hTp hlam))
    have hψ_ae_zero : ∀ᵐ y ∂p, ψ y = 0 := by
      have h_ae := (integral_eq_zero_iff_of_nonneg (christoffelFun_nonneg H p hTp hlam) hC_int).mp
        hC_int_zero
      filter_upwards [h_ae] with y hy
      have hy' : christoffelFun H p hTp hlam y = 0 := hy
      rwa [← hψ_sq y, sq_eq_zero_iff, norm_eq_zero] at hy'
    let π := Measure.pi (fun _ : Fin n ↦ p)
    have h_ae_prod : ∀ᵐ x ∂π, ∀ i : Fin n, ψ (x i) = 0 := ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ p) i).quasiMeasurePreserving.ae hψ_ae_zero
    have h_null : π {x | bnAux κ₀ n lam effDim * Real.log (2 / δ) <
        ‖W_half ∘L (popCovOp H p - empCovOp H x)‖} ≤ π ∅ := by
      refine measure_mono_ae ?_
      filter_upwards [h_ae_prod] with x hx hlt
      rw [← h_op_eq x] at hlt
      have h_pop0 : ∫ y, (innerSL ℝ (RKHS.kerFun H y 1)).smulRight (ψ y) ∂p = 0 :=
        integral_eq_zero_of_ae (hψ_ae_zero.mono fun y hy ↦ by simp [hy])
      have h_emp0 : (n : ℝ)⁻¹ • ∑ i : Fin n,
          (innerSL ℝ (RKHS.kerFun H (x i) 1)).smulRight (ψ (x i)) = 0 := by simp [hx]
      rw [h_pop0, h_emp0, sub_self, norm_zero] at hlt
      have hbn_nn : 0 ≤ bnAux κ₀ n lam effDim * Real.log (2 / δ) :=
        mul_nonneg (by rw [bnAux_def]; positivity)
          (Real.log_nonneg ((one_le_div hδ₀).mpr (hδ₁.trans one_le_two)))
      linarith
    exact (by simpa [measureReal_def, W_half] using
      ENNReal.toReal_mono (measure_ne_top π _) h_null : π.real _ ≤ 0).trans hδ₀.le
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set L : ℝ := Real.log (2 / δ)
    set t : ℝ := bnAux κ₀ n lam effDim * L
    set μ : ℝ := 2 * κ₀ ^ 2 / Real.sqrt lam
    set σ : ℝ := κ₀ * Real.sqrt effDim
    set V : ℝ := (n : ℝ) * σ ^ 2
    obtain ⟨hu'₀, htail⟩ := bernstein_log_tail_le (V := V) (μ := μ) (L := L)
      (by positivity) (by positivity) (log_two_le_log_two_div hδ₀ hδ₁) hδ₀ rfl
    set u' : ℝ := Real.sqrt V * (2 * L - 1) + μ * L
    have hpt : ∀ y, (‖ψ y‖ * ‖RKHS.kerFun H y 1‖) ^ 2 ≤
        κ₀ ^ 2 * christoffelFun H p hTp hlam y := fun y ↦ by
      rw [mul_pow, hψ_sq y, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hκ y) 2)
        (christoffelFun_nonneg H p hTp hlam y)
    have hconc := rankOne_operator_concentration (p := p) hψ_meas hker_meas
      (μ_op := μ) (σ_op := σ)
      (fun y ↦ by
        have h1 := mul_le_mul (hψ_norm_le y) (hκ y) (norm_nonneg _) (by positivity)
        have h2 : μ / 2 = (κ₀ / Real.sqrt lam) * κ₀ := by dsimp [μ]; ring
        linarith)
      (by positivity)
      (by
        have h_lhs_int : Integrable (fun y ↦ (‖ψ y‖ * ‖RKHS.kerFun H y 1‖) ^ 2) p :=
          (hC_int.const_mul (κ₀ ^ 2)).mono'
            ((hψ_meas.norm.mul hker_meas.norm).pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
        calc ∫ y, (‖ψ y‖ * ‖RKHS.kerFun H y 1‖) ^ 2 ∂p
            ≤ ∫ y, κ₀ ^ 2 * christoffelFun H p hTp hlam y ∂p :=
              integral_mono h_lhs_int (hC_int.const_mul (κ₀ ^ 2)) hpt
          _ = κ₀ ^ 2 * ∫ y, christoffelFun H p hTp hlam y ∂p := integral_const_mul _ _
          _ ≤ κ₀ ^ 2 * effDim := mul_le_mul_of_nonneg_left
              (integral_christoffelFun_le_effectiveDim hTp hlam hκ hker_meas) (sq_nonneg κ₀)
          _ = σ ^ 2 := by dsimp [σ]; rw [mul_pow, Real.sq_sqrt heff_nonneg]) hn hu'₀
    simp_rw [h_op_eq] at hconc
    have hthr_le : (Real.sqrt V + u') / (n : ℝ) ≤ t := by
      rw [div_le_iff₀ hn_pos]
      have hV_eq : Real.sqrt V = Real.sqrt (n : ℝ) * κ₀ * Real.sqrt effDim := by
        dsimp [V, σ]; rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq (by positivity), mul_assoc]
      have hnt_eq : t * (n : ℝ) = 2 * Real.sqrt (n : ℝ) * κ₀ * Real.sqrt effDim * L + μ * L := by
        have hn_ne := (Real.sqrt_pos.mpr hn_pos).ne'
        have hlam_ne := (Real.sqrt_pos.mpr hlam).ne'
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have h1 : 2 * κ₀ / Real.sqrt (n : ℝ) *
            (κ₀ / (Real.sqrt (n : ℝ) * Real.sqrt lam) + Real.sqrt effDim) *
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) =
            2 * Real.sqrt (n : ℝ) * κ₀ * Real.sqrt effDim + 2 * κ₀ ^ 2 / Real.sqrt lam := by
          field_simp [hn_ne, hlam_ne]; ring
        calc t * (n : ℝ) = (2 * κ₀ / Real.sqrt (n : ℝ) *
              (κ₀ / (Real.sqrt (n : ℝ) * Real.sqrt lam) + Real.sqrt effDim) *
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) * L := by
              dsimp [t]; rw [bnAux_def, Real.sqrt_mul hn_pos.le lam, hsqn]; ring
          _ = 2 * Real.sqrt (n : ℝ) * κ₀ * Real.sqrt effDim * L +
                2 * κ₀ ^ 2 / Real.sqrt lam * L := by rw [h1]; ring
      dsimp [u']; rw [hV_eq, hnt_eq]; linarith
    exact (measureReal_mono fun x hx ↦ hthr_le.trans_lt hx).trans (hconc.trans htail)
end OperatorConcentration
end Papers.arxiv_2308_07887
end
