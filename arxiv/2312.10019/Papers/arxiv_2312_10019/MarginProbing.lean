module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwanghee Choi, Jee-weon Jung, Shinji
   Watanabe, "Understanding Probe Behaviors through Variational Bounds of Mutual Information",
   arXiv:2312.10019 (v1), https://arxiv.org/abs/2312.10019v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10019.VariationalProbing

/-!
# Margin Bounds for Variational Mutual Information Probing

This module formalizes Section 3.4 of Choi–Jung–Watanabe
(`arXiv:2312.10019v1`), analyzing the relationship between linear separability margin and MINE
mutual-information estimation error:

* **Linear margin probe**: `marginProbeLayer`, `linearProbeCritic_marginProbeLayer_zero`,
  `linearProbeCritic_marginProbeLayer_one`.
* **Exact identity and Jensen-corrected bound**: `mi_vs_margin_exact_identity`,
  `mi_vs_margin_jensen_bound`, and `mi_vs_margin_lt_exp_neg_of_ae_const` (recovering `< e^{-d}`
  under `P`-a.e.-constant on-class linear probe scores).
* **ReLU MLP repair**: `reluMarginProbeL1`, `reluMarginProbeL2`, `reluMarginProbeCritic`,
  `reluMarginProbeCritic_mem_reluMLPFamily`, and `reluMLP_mi_vs_margin_lt_exp_neg` (a 2-unit
  1-hidden-layer ReLU MLP probe achieving `|I(Y; X) - Î(Y; X)| < exp (-d)` unconditionally for
  every balanced linearly separable binary task).
* **Linear-probe counterexample**: `erratum_mi_vs_margin_counterexample` constructs a 3-point
  balanced linearly separable binary task with unit-norm margin `d = 9` on which every linear
  probe incurs MINE estimation error strictly greater than `exp (-9)`.

## Source correspondence

* `sections/3_method.tex`:
  * `\label{eq:probe_separable}`: `marginProbeLayer`, `linearProbeCritic_marginProbeLayer_zero`,
    `linearProbeCritic_marginProbeLayer_one`.
  * `\label{thm:mi_vs_margin}`, `\label{eq:separability_proof_intermediate}`:
    `mi_vs_margin_exact_identity`, `mi_vs_margin_jensen_bound`,
    `mi_vs_margin_lt_exp_neg_of_ae_const`, `reluMLP_mi_vs_margin_lt_exp_neg`,
    `erratum_mi_vs_margin_counterexample`.

## Formalization Notes

* `sections/3_method.tex` (`\label{thm:mi_vs_margin}`, Eq. `(16)` in `arXiv:2312.10019v1`):
  the proof bounds
  $\mathbb{E}_{\mathbb{Q}}[e^{T_\theta}] / e^{\mathbb{E}_{\mathbb{Q}}[T_\theta]}$ above by
  $1$, reversing Jensen's inequality ($\ge 1$); `erratum_mi_vs_margin_counterexample` shows that
  **every** linear probe fails $|I - \hat{I}| < e^{-d}$ on a 3-point linearly separable dataset
  of margin $9$. Repaired via `mi_vs_margin_jensen_bound`, `mi_vs_margin_lt_exp_neg_of_ae_const`,
  and `reluMLP_mi_vs_margin_lt_exp_neg`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter NeuralNetwork
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2312_10019

section MarginVsMutualInformation

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma fin2_cases (y : Fin 2) : y = 0 ∨ y = 1 := by
  fin_cases y <;> simp

/-- Affine layer `d → 2` for a binary linear probe with weights `w`, bias `b`, and parameter
`margin`: row `0` computes $w \cdot x + b$ and row `1` computes
$-(w \cdot x + b) - \mathrm{margin}$. -/
def marginProbeLayer {d : ℕ} (w : Fin d → ℝ) (b margin : ℝ) : AffineLayer d 2 :=
  ⟨Matrix.of ![w, -w], ![b, -b - margin]⟩

/-- Definitional unfolding of `marginProbeLayer`. -/
lemma marginProbeLayer_def {d : ℕ} (w : Fin d → ℝ) (b margin : ℝ) :
    marginProbeLayer w b margin = ⟨Matrix.of ![w, -w], ![b, -b - margin]⟩ := rfl

/-- Evaluation of `linearProbeCritic (marginProbeLayer w b margin)` on class `0`. -/
theorem linearProbeCritic_marginProbeLayer_zero {d : ℕ} (w : Fin d → ℝ)
    (b margin : ℝ) (x : Fin d → ℝ) :
    linearProbeCritic (marginProbeLayer w b margin) 0 x = (∑ j : Fin d, w j * x j) + b := by
  simp [linearProbeCritic_eq_eval, marginProbeLayer_def, AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct]

/-- Evaluation of `linearProbeCritic (marginProbeLayer w b margin)` on class `1`. -/
theorem linearProbeCritic_marginProbeLayer_one {d : ℕ} (w : Fin d → ℝ)
    (b margin : ℝ) (x : Fin d → ℝ) :
    linearProbeCritic (marginProbeLayer w b margin) 1 x =
      -((∑ j : Fin d, w j * x j) + b) - margin := by
  simp [linearProbeCritic_eq_eval, marginProbeLayer_def, AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct, neg_mul, Finset.sum_neg_distrib]
  ring

/-- First affine layer of the 2-unit 1-hidden-layer ReLU MLP probe clamping a binary separator
`(w, b)` with margin `margin`. -/
def reluMarginProbeL1 {d : ℕ} (w : Fin d → ℝ) (b margin : ℝ) : AffineLayer d 2 :=
  ⟨Matrix.of ![-w, w], ![-b, b + margin]⟩

/-- Second affine layer of the 2-unit 1-hidden-layer ReLU MLP probe. -/
def reluMarginProbeL2 : AffineLayer 2 2 :=
  ⟨Matrix.of ![![-1, 0], ![0, -1]], ![0, 0]⟩

/-- 1-hidden-layer ReLU MLP critic `T(y, x) = onehot(y) · [-ReLU(-(w·x+b)), -ReLU((w·x+b)+d)]`
realizing an exact constant `0` on the joint support and `< -d` off the joint support. -/
def reluMarginProbeCritic {d : ℕ} (w : Fin d → ℝ) (b margin : ℝ) (y : Fin 2)
    (x : Fin d → ℝ) : ℝ :=
  linearProbeCritic reluMarginProbeL2 y
    (multidimAct relu ((reluMarginProbeL1 w b margin).eval x))

/-- `Function.uncurry (reluMarginProbeCritic w b margin)` belongs to `reluMLPFamily d 2 2`. -/
theorem reluMarginProbeCritic_mem_reluMLPFamily {d : ℕ} (w : Fin d → ℝ) (b margin : ℝ) :
    Function.uncurry (reluMarginProbeCritic w b margin) ∈ reluMLPFamily d 2 2 :=
  ⟨reluMarginProbeL1 w b margin, reluMarginProbeL2, rfl⟩

/-- Class-`0` evaluation of `reluMarginProbeCritic`. -/
@[simp, grind =] theorem reluMarginProbeCritic_zero {d : ℕ} (w : Fin d → ℝ) (b margin : ℝ)
    (x : Fin d → ℝ) :
    reluMarginProbeCritic w b margin 0 x = -relu (-((∑ j : Fin d, w j * x j) + b)) := by
  simp only [reluMarginProbeCritic, linearProbeCritic_eq_eval, reluMarginProbeL2,
    AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul, zero_mul, add_zero,
    multidimAct_apply, reluMarginProbeL1, Pi.neg_apply, neg_add_rev]
  congr 2; simp only [Finset.sum_neg_distrib]; ring

/-- Class-`1` evaluation of `reluMarginProbeCritic`. -/
@[simp, grind =] theorem reluMarginProbeCritic_one {d : ℕ} (w : Fin d → ℝ) (b margin : ℝ)
    (x : Fin d → ℝ) :
    reluMarginProbeCritic w b margin 1 x = -relu (((∑ j : Fin d, w j * x j) + b) + margin) := by
  simp only [reluMarginProbeCritic, linearProbeCritic_eq_eval, reluMarginProbeL2,
    AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul, zero_mul, zero_add,
    add_zero, multidimAct_apply, reluMarginProbeL1]
  congr 2; ring

private lemma balanced_binary_prod_integral {dim : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin 2} {X : Ω → (Fin dim → ℝ)} (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    (hbal0 : (P.map Y).real {0} = 2⁻¹) (hbal1 : (P.map Y).real {1} = 2⁻¹)
    {φ : Fin 2 × (Fin dim → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable φ ((P.map Y).prod (P.map X))) :
    ∫ z, φ z ∂((P.map Y).prod (P.map X)) =
      2⁻¹ * ∫ ω, φ (Y ω, X ω) ∂P + 2⁻¹ * ∫ ω, φ (1 - Y ω, X ω) ∂P := by
  have hae := hφ_int.prod_right_ae
  have hy_int : ∀ y : Fin 2, (P.map Y).real {y} = 2⁻¹ →
      Integrable (fun ω ↦ φ (y, X ω)) P := fun y hy ↦ by
    have hpx : Integrable (fun x ↦ φ (y, x)) (P.map X) := by
      by_contra hnot
      have h0 : (P.map Y) {y} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hae)
      have h0r : (P.map Y).real {y} = 0 := by simp [Measure.real, h0]
      linarith
    exact (integrable_map_measure
      (hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hX).1 hpx
  have h0P : Integrable (fun ω ↦ φ (0, X ω)) P := hy_int 0 hbal0
  have h1P : Integrable (fun ω ↦ φ (1, X ω)) P := hy_int 1 hbal1
  have hbd_on : ∀ ω, ‖φ (Y ω, X ω)‖ ≤ ‖φ (0, X ω)‖ + ‖φ (1, X ω)‖ := fun ω ↦ by
    rcases fin2_cases (Y ω) with h | h <;> simp [h]
  have hbd_off : ∀ ω, ‖φ (1 - Y ω, X ω)‖ ≤ ‖φ (0, X ω)‖ + ‖φ (1, X ω)‖ := fun ω ↦ by
    rcases fin2_cases (Y ω) with h | h <;> simp [h]
  have hYon : Integrable (fun ω ↦ φ (Y ω, X ω)) P :=
    (h0P.norm.add h1P.norm).mono'
      (hφ_meas.comp_aemeasurable (hY.prodMk hX)).aestronglyMeasurable (ae_of_all _ hbd_on)
  have hflip : Measurable (fun y : Fin 2 ↦ (1 : Fin 2) - y) := Measurable.of_discrete
  have hYoff : Integrable (fun ω ↦ φ (1 - Y ω, X ω)) P :=
    (h0P.norm.add h1P.norm).mono'
      (hφ_meas.comp_aemeasurable ((hflip.comp_aemeasurable hY).prodMk hX)).aestronglyMeasurable
      (ae_of_all _ hbd_off)
  rw [integral_prod _ hφ_int]
  have hinner : ∀ y : Fin 2, ∫ x, φ (y, x) ∂(P.map X) = ∫ ω, φ (y, X ω) ∂P := fun y ↦
    integral_map hX (hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  change ∫ y : Fin 2, (∫ x, φ (y, x) ∂P.map X) ∂P.map Y = _
  simp_rw [hinner]
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul,
    hbal0, hbal1, ← mul_add, ← integral_add h0P h1P]
  have hpt : (fun ω ↦ φ (0, X ω) + φ (1, X ω)) = fun ω ↦ φ (Y ω, X ω) + φ (1 - Y ω, X ω) :=
    funext fun ω ↦ by rcases fin2_cases (Y ω) with h | h <;> simp [h, add_comm]
  rw [hpt, integral_add hYon hYoff, mul_add]

private lemma ae_prod_norm_le_of_ae {dim : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin 2} {X : Ω → (Fin dim → ℝ)} (hX : AEMeasurable X P) {R : ℝ}
    (hbd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R) :
    ∀ᵐ z ∂((P.map Y).prod (P.map X)), ‖z.2‖ ≤ R := by
  have hX_null : (P.map X) {x : Fin dim → ℝ | ¬ ‖x‖ ≤ R} = 0 := by
    rw [show {x : Fin dim → ℝ | ¬ ‖x‖ ≤ R} = {x : Fin dim → ℝ | ‖x‖ ≤ R}ᶜ from rfl]
    have hm : MeasurableSet ({x : Fin dim → ℝ | ‖x‖ ≤ R}ᶜ) :=
      (measurableSet_le measurable_norm measurable_const).compl
    rw [Measure.map_apply_of_aemeasurable hX hm]
    exact ae_iff.1 hbd
  rw [ae_iff, show {z : Fin 2 × (Fin dim → ℝ) | ¬ ‖z.2‖ ≤ R} =
      Set.univ ×ˢ {x : Fin dim → ℝ | ¬ ‖x‖ ≤ R} by ext z; simp,
    Measure.prod_prod, hX_null, mul_zero]

private lemma continuous_affineScore {dim : ℕ} (w : Fin dim → ℝ) (b : ℝ) :
    Continuous fun x : Fin dim → ℝ ↦ (∑ j : Fin dim, w j * x j) + b := by
  let L : AffineLayer dim 1 := ⟨Matrix.of ![w], ![b]⟩
  have hcont : Continuous fun x : Fin dim → ℝ ↦ L.eval x 0 :=
    (continuous_apply 0).comp L.continuous_eval
  have heq : (fun x : Fin dim → ℝ ↦ (∑ j : Fin dim, w j * x j) + b) = fun x ↦ L.eval x 0 := by
    ext x; simp [L, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  rw [heq]; exact hcont

private lemma balanced_sep_mutualInfo_eq_log_two {dim : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin 2} {X : Ω → (Fin dim → ℝ)} (hX : AEMeasurable X P)
    (hbal0 : (P.map Y).real {0} = 2⁻¹) (hbal1 : (P.map Y).real {1} = 2⁻¹)
    (w : Fin dim → ℝ) (b d : ℝ) (hd : 0 ≤ d)
    (hsep0 : ∀ᵐ ω ∂P, Y ω = 0 → 0 < (∑ j : Fin dim, w j * X ω j) + b)
    (hsep1 : ∀ᵐ ω ∂P, Y ω = 1 → (∑ j : Fin dim, w j * X ω j) + b < -d) :
    mutualInfoRV Y X P = ENNReal.ofReal (Real.log 2) := by
  let g_sep : (Fin dim → ℝ) → Fin 2 :=
    fun x ↦ if 0 < (∑ j : Fin dim, w j * x j) + b then 0 else 1
  have hg_cont : Continuous fun x : Fin dim → ℝ ↦ (∑ j : Fin dim, w j * x j) + b :=
    continuous_affineScore w b
  have hg_meas : Measurable g_sep :=
    Measurable.ite (measurableSet_lt measurable_const hg_cont.measurable)
      measurable_const measurable_const
  have hdet : Y =ᵐ[P] g_sep ∘ X := by
    filter_upwards [hsep0, hsep1] with ω h0 h1
    rcases fin2_cases (Y ω) with hy | hy
    · have hp := h0 hy; simp [g_sep, hp, hy]
    · have hn : (∑ j : Fin dim, w j * X ω j) + b < -d := h1 hy
      have hnot : ¬ (0 < (∑ j : Fin dim, w j * X ω j) + b) := by linarith
      simp [g_sep, hnot, hy]
  rw [ann_label_information_path_det hX hg_meas hdet, shannonEntropyRV_def,
    shannonEntropy_eq_ofReal_shannonEntropyReal, ← shannonEntropyRVReal_def]
  simp only [shannonEntropyRVReal_def, shannonEntropyReal_def, Fin.sum_univ_two, hbal0, hbal1,
    Real.negMulLog, Real.log_inv]
  congr 1; ring

/-- **Margin-vs-MI exact identity**: for a.e.-measurable `(Y, X)` on a probability space `(Ω, P)`
defining a balanced binary task (`P(Y = 0) = P(Y = 1) = 1/2`) that is `P`-a.e. linearly
separable by `(w, b)` with margin `d ≥ 0` and satisfies `‖X‖ ≤ R` `P`-a.e., the MINE critic
`T := Function.uncurry (linearProbeCritic (marginProbeLayer w b d))` has exact estimation error
$I_P(Y; X) - \hat{I}_T(Y; X) = \log\left(\frac{\mathbb{E}_P[e^{T(Y, X)}] +
\mathbb{E}_P[e^{T(1 - Y, X)}]}{e^{\mathbb{E}_P[T(Y, X)]}}\right)$. -/
theorem mi_vs_margin_exact_identity {dim : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin 2} {X : Ω → (Fin dim → ℝ)} (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    (hbal0 : (P.map Y).real {0} = 2⁻¹) (hbal1 : (P.map Y).real {1} = 2⁻¹)
    {w : Fin dim → ℝ} {b d : ℝ} (hd : 0 ≤ d)
    (hsep0 : ∀ᵐ ω ∂P, Y ω = 0 → 0 < (∑ j : Fin dim, w j * X ω j) + b)
    (hsep1 : ∀ᵐ ω ∂P, Y ω = 1 → (∑ j : Fin dim, w j * X ω j) + b < -d)
    {R : ℝ} (hbd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R) :
    let T := Function.uncurry (linearProbeCritic (marginProbeLayer w b d))
    (mutualInfoRV Y X P).toReal - mineObjectiveRV Y X P T =
      Real.log ((∫ ω, Real.exp (T (Y ω, X ω)) ∂P +
          ∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P) /
        Real.exp (∫ ω, T (Y ω, X ω) ∂P)) := by
  intro T
  have hmi : (mutualInfoRV Y X P).toReal = Real.log 2 := by
    rw [balanced_sep_mutualInfo_eq_log_two hX hbal0 hbal1 w b d hd hsep0 hsep1,
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hT_meas : Measurable T := measurable_linearProbeCritic_uncurry _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin dim → ℝ) R).exists_bound_of_continuousOn
    (marginProbeLayer w b d).continuous_eval.continuousOn
  have hT_bd : ∀ y : Fin 2, ∀ x : Fin dim → ℝ, ‖x‖ ≤ R → |T (y, x)| ≤ M := fun y x hx ↦ by
    dsimp only [T]; rw [Function.uncurry_apply_pair, linearProbeCritic_eq_eval]
    calc |(marginProbeLayer w b d).eval x y|
        = ‖(marginProbeLayer w b d).eval x y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(marginProbeLayer w b d).eval x‖ := norm_le_pi_norm _ y
      _ ≤ M := hM x (mem_closedBall_zero_iff.2 hx)
  have hT_intP : Integrable (fun ω ↦ T (Y ω, X ω)) P :=
    .of_bound (hT_meas.comp_aemeasurable (hY.prodMk hX)).aestronglyMeasurable M
      (by filter_upwards [hbd] with ω hω; simpa [Real.norm_eq_abs] using hT_bd (Y ω) (X ω) hω)
  have heT_on : Integrable (fun ω ↦ Real.exp (T (Y ω, X ω))) P :=
    .of_bound (hT_meas.exp.comp_aemeasurable (hY.prodMk hX)).aestronglyMeasurable (Real.exp M)
      (by filter_upwards [hbd] with ω hω
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact le_of_abs_le (hT_bd (Y ω) (X ω) hω))
  have heT_off : Integrable (fun ω ↦ Real.exp (T (1 - Y ω, X ω))) P :=
    .of_bound (hT_meas.exp.comp_aemeasurable
      ((measurable_const.sub measurable_id).comp_aemeasurable hY |>.prodMk hX)).aestronglyMeasurable
      (Real.exp M)
      (by filter_upwards [hbd] with ω hω
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact le_of_abs_le (hT_bd (1 - Y ω) (X ω) hω))
  have heT_prod : Integrable (fun z ↦ Real.exp (T z)) ((P.map Y).prod (P.map X)) :=
    .of_bound hT_meas.exp.aestronglyMeasurable (Real.exp M)
      (by filter_upwards [ae_prod_norm_le_of_ae hX hbd] with z hz
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact le_of_abs_le (hT_bd z.1 z.2 hz))
  have hprod_eq := balanced_binary_prod_integral hY hX hbal0 hbal1 hT_meas.exp heT_prod
  have hE1 : ∫ z, T z ∂(P.map fun ω ↦ (Y ω, X ω)) = ∫ ω, T (Y ω, X ω) ∂P :=
    integral_map (hY.prodMk hX) hT_meas.aestronglyMeasurable
  have hS_pos : 0 < ∫ ω, Real.exp (T (Y ω, X ω)) ∂P +
      ∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P := by
    have h1 : 0 < ∫ ω, Real.exp (T (Y ω, X ω)) ∂P :=
      (integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) heT_on).2
        (by simp [Function.support, (Real.exp_pos _).ne'])
    have h2 : 0 ≤ ∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P :=
      integral_nonneg fun ω ↦ (Real.exp_pos _).le
    linarith
  rw [hmi, mineObjectiveRV_eq hY hX, hE1, hprod_eq, ← mul_add,
    Real.log_mul (by norm_num) hS_pos.ne', Real.log_inv,
    Real.log_div hS_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **Jensen-corrected margin bound for linear probes**: for a.e.-measurable `(Y, X)` on a
probability space `(Ω, P)` defining a balanced binary task that is `P`-a.e. linearly separable by
`(w, b)` with margin `d ≥ 0` and satisfies `‖X‖ ≤ R` `P`-a.e., let
`T := Function.uncurry (linearProbeCritic (marginProbeLayer w b d))` and
$\gamma := \mathbb{E}_P[e^{T(Y, X)}] / e^{\mathbb{E}_P[T(Y, X)]}$. Then
$|I_P(Y; X) - \hat{I}_T(Y; X)| < \log(\gamma + e^{-d})$. -/
theorem mi_vs_margin_jensen_bound {dim : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin 2} {X : Ω → (Fin dim → ℝ)} (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    (hbal0 : (P.map Y).real {0} = 2⁻¹) (hbal1 : (P.map Y).real {1} = 2⁻¹)
    {w : Fin dim → ℝ} {b d : ℝ} (hd : 0 ≤ d)
    (hsep0 : ∀ᵐ ω ∂P, Y ω = 0 → 0 < (∑ j : Fin dim, w j * X ω j) + b)
    (hsep1 : ∀ᵐ ω ∂P, Y ω = 1 → (∑ j : Fin dim, w j * X ω j) + b < -d)
    {R : ℝ} (hbd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R) :
    let T := Function.uncurry (linearProbeCritic (marginProbeLayer w b d))
    let gamma := (∫ ω, Real.exp (T (Y ω, X ω)) ∂P) / Real.exp (∫ ω, T (Y ω, X ω) ∂P)
    |(mutualInfoRV Y X P).toReal - mineObjectiveRV Y X P T| <
      Real.log (gamma + Real.exp (-d)) := by
  intro T gamma
  have hid := mi_vs_margin_exact_identity hY hX hbal0 hbal1 hd hsep0 hsep1 hbd
  have hT_meas : Measurable T := measurable_linearProbeCritic_uncurry _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin dim → ℝ) R).exists_bound_of_continuousOn
    (marginProbeLayer w b d).continuous_eval.continuousOn
  have hT_bd : ∀ y : Fin 2, ∀ x : Fin dim → ℝ, ‖x‖ ≤ R → |T (y, x)| ≤ M := fun y x hx ↦ by
    dsimp only [T]; rw [Function.uncurry_apply_pair, linearProbeCritic_eq_eval]
    calc |(marginProbeLayer w b d).eval x y|
        = ‖(marginProbeLayer w b d).eval x y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(marginProbeLayer w b d).eval x‖ := norm_le_pi_norm _ y
      _ ≤ M := hM x (mem_closedBall_zero_iff.2 hx)
  have hT_intP : Integrable (fun ω ↦ T (Y ω, X ω)) P :=
    .of_bound (hT_meas.comp_aemeasurable (hY.prodMk hX)).aestronglyMeasurable M
      (by filter_upwards [hbd] with ω hω; simpa [Real.norm_eq_abs] using hT_bd (Y ω) (X ω) hω)
  have heT_on : Integrable (fun ω ↦ Real.exp (T (Y ω, X ω))) P :=
    .of_bound (hT_meas.exp.comp_aemeasurable (hY.prodMk hX)).aestronglyMeasurable (Real.exp M)
      (by filter_upwards [hbd] with ω hω
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact le_of_abs_le (hT_bd (Y ω) (X ω) hω))
  have heT_off : Integrable (fun ω ↦ Real.exp (T (1 - Y ω, X ω))) P :=
    .of_bound (hT_meas.exp.comp_aemeasurable
      ((measurable_const.sub measurable_id).comp_aemeasurable hY |>.prodMk hX)).aestronglyMeasurable
      (Real.exp M)
      (by filter_upwards [hbd] with ω hω
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          exact le_of_abs_le (hT_bd (1 - Y ω) (X ω) hω))
  have hTon_pos : ∀ᵐ ω ∂P, 0 < T (Y ω, X ω) := by
    filter_upwards [hsep0, hsep1] with ω h0 h1
    rcases fin2_cases (Y ω) with hy | hy
    · dsimp only [T]; rw [hy, Function.uncurry_apply_pair, linearProbeCritic_marginProbeLayer_zero]
      exact h0 hy
    · dsimp only [T]; rw [hy, Function.uncurry_apply_pair, linearProbeCritic_marginProbeLayer_one]
      linarith [h1 hy]
  have hToff_lt : ∀ᵐ ω ∂P, T (1 - Y ω, X ω) < -d := by
    filter_upwards [hsep0, hsep1] with ω h0 h1
    rcases fin2_cases (Y ω) with hy | hy
    · dsimp only [T]; rw [hy, sub_zero, Function.uncurry_apply_pair,
        linearProbeCritic_marginProbeLayer_one]
      linarith [h0 hy]
    · dsimp only [T]; rw [hy, sub_self, Function.uncurry_apply_pair,
        linearProbeCritic_marginProbeLayer_zero]
      exact h1 hy
  have hE_on_pos : 0 < ∫ ω, T (Y ω, X ω) ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (hTon_pos.mono fun _ h ↦ h.le) hT_intP).2
      (by have hset : {ω | T (Y ω, X ω) ≠ 0} =ᵐ[P] (Set.univ : Set Ω) :=
            hTon_pos.mono fun ω hω ↦ by simp [hω.ne']
          change 0 < P {ω | T (Y ω, X ω) ≠ 0}
          rw [measure_congr hset, measure_univ]; exact zero_lt_one)
  have h1_lt_expE : 1 < Real.exp (∫ ω, T (Y ω, X ω) ∂P) := by
    rwa [Real.one_lt_exp_iff]
  have hgap_lt : ∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P < Real.exp (-d) := by
    have hdiff_pos : 0 < ∫ ω, (Real.exp (-d) - Real.exp (T (1 - Y ω, X ω))) ∂P := by
      refine (integral_pos_iff_support_of_nonneg_ae ?_ ((integrable_const _).sub heT_off)).2 ?_
      · filter_upwards [hToff_lt] with ω hω
        exact sub_nonneg.2 (Real.exp_le_exp.2 hω.le)
      · have hset : {ω | Real.exp (-d) - Real.exp (T (1 - Y ω, X ω)) ≠ 0} =ᵐ[P]
            (Set.univ : Set Ω) := hToff_lt.mono fun ω hω ↦ by
          simp [sub_ne_zero.2 (Real.exp_lt_exp.2 hω).ne']
        change 0 < P {ω | Real.exp (-d) - Real.exp (T (1 - Y ω, X ω)) ≠ 0}
        rw [measure_congr hset, measure_univ]; exact zero_lt_one
    rw [integral_sub (integrable_const _) heT_off, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hdiff_pos
    linarith
  have he_off_pos : 0 < ∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P :=
    (integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) heT_off).2
      (by simp [Function.support, (Real.exp_pos _).ne'])
  have hjensen : 1 ≤ gamma := by
    have hle : Real.exp (∫ ω, T (Y ω, X ω) ∂P) ≤ ∫ ω, Real.exp (T (Y ω, X ω)) ∂P := by
      have hpt : ∀ ω, T (Y ω, X ω) - ∫ u, T (Y u, X u) ∂P ≤
          Real.exp (T (Y ω, X ω)) / Real.exp (∫ u, T (Y u, X u) ∂P) - 1 := fun ω ↦ by
        rw [← Real.exp_sub]
        linarith [Real.add_one_le_exp (T (Y ω, X ω) - ∫ u, T (Y u, X u) ∂P)]
      have hi := integral_mono (hT_intP.sub (integrable_const _))
        ((heT_on.div_const _).sub (integrable_const _)) hpt
      change ∫ ω, (T (Y ω, X ω) - ∫ u, T (Y u, X u) ∂P) ∂P ≤
        ∫ ω, (Real.exp (T (Y ω, X ω)) / Real.exp (∫ u, T (Y u, X u) ∂P) - 1) ∂P at hi
      rw [integral_sub hT_intP (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self, integral_sub (heT_on.div_const _) (integrable_const _), integral_div,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
      exact (one_le_div (Real.exp_pos _)).1 (by linarith)
    exact (one_le_div (Real.exp_pos _)).2 hle
  have hratio_lt :
      (∫ ω, Real.exp (T (Y ω, X ω)) ∂P + ∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P) /
        Real.exp (∫ ω, T (Y ω, X ω) ∂P) < gamma + Real.exp (-d) := by
    rw [add_div]
    change gamma + (∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P) / Real.exp (∫ ω, T (Y ω, X ω) ∂P) <
      gamma + Real.exp (-d)
    gcongr
    exact (div_lt_iff₀ (Real.exp_pos _)).2 (hgap_lt.trans (lt_mul_of_one_lt_right (Real.exp_pos _)
      h1_lt_expE))
  have hratio_ge1 : 1 ≤
      (∫ ω, Real.exp (T (Y ω, X ω)) ∂P + ∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P) /
        Real.exp (∫ ω, T (Y ω, X ω) ∂P) := by
    rw [add_div]
    linarith [div_pos he_off_pos (Real.exp_pos (∫ ω, T (Y ω, X ω) ∂P))]
  have hnonneg : 0 ≤ (mutualInfoRV Y X P).toReal - mineObjectiveRV Y X P T := by
    rw [hid]; exact Real.log_nonneg hratio_ge1
  rw [abs_of_nonneg hnonneg, hid]
  exact Real.log_lt_log (by positivity) hratio_lt

/-- **Constant-score linear-probe margin bound**: if the linear probe score
`T := Function.uncurry (linearProbeCritic (marginProbeLayer w b d))` is `P`-a.e. constant on
$(Y, X)$, then the Jensen factor $\gamma = 1$ and the paper's bound
$|I_P(Y; X) - \hat{I}_T(Y; X)| < e^{-d}$ holds for `marginProbeLayer w b d`. -/
theorem mi_vs_margin_lt_exp_neg_of_ae_const {dim : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin 2} {X : Ω → (Fin dim → ℝ)} (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    (hbal0 : (P.map Y).real {0} = 2⁻¹) (hbal1 : (P.map Y).real {1} = 2⁻¹)
    {w : Fin dim → ℝ} {b d : ℝ} (hd : 0 ≤ d)
    (hsep0 : ∀ᵐ ω ∂P, Y ω = 0 → 0 < (∑ j : Fin dim, w j * X ω j) + b)
    (hsep1 : ∀ᵐ ω ∂P, Y ω = 1 → (∑ j : Fin dim, w j * X ω j) + b < -d)
    {R : ℝ} (hbd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R) {c : ℝ}
    (hconst : ∀ᵐ ω ∂P, linearProbeCritic (marginProbeLayer w b d) (Y ω) (X ω) = c) :
    let T := Function.uncurry (linearProbeCritic (marginProbeLayer w b d))
    |(mutualInfoRV Y X P).toReal - mineObjectiveRV Y X P T| < Real.exp (-d) := by
  intro T
  have hjb := mi_vs_margin_jensen_bound hY hX hbal0 hbal1 hd hsep0 hsep1 hbd
  have hE1 : ∫ ω, T (Y ω, X ω) ∂P = c := by
    change ∫ ω, linearProbeCritic (marginProbeLayer w b d) (Y ω) (X ω) ∂P = c
    rw [integral_congr_ae hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hE2 : ∫ ω, Real.exp (T (Y ω, X ω)) ∂P = Real.exp c := by
    have he : (fun ω ↦ Real.exp (T (Y ω, X ω))) =ᵐ[P] fun _ ↦ Real.exp c :=
      hconst.mono fun ω hω ↦ congrArg Real.exp hω
    rw [integral_congr_ae he, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hgamma : (∫ ω, Real.exp (T (Y ω, X ω)) ∂P) / Real.exp (∫ ω, T (Y ω, X ω) ∂P) = 1 := by
    rw [hE1, hE2, div_self (Real.exp_pos c).ne']
  have hlog : Real.log (1 + Real.exp (-d)) < Real.exp (-d) := by
    calc Real.log (1 + Real.exp (-d))
        < Real.log (Real.exp (Real.exp (-d))) :=
          Real.log_lt_log (by positivity)
            (by linarith [Real.add_one_lt_exp (Real.exp_pos (-d)).ne'])
      _ = Real.exp (-d) := Real.log_exp _
  dsimp only at hjb
  rw [hgamma] at hjb
  exact hjb.trans hlog

/-- **Unconditional `< e^{-d}` bound via 2-unit ReLU MLP probe**: for a.e.-measurable `(Y, X)` on
a probability space `(Ω, P)` defining a balanced binary task that is `P`-a.e. linearly separable by
`(w, b)` with margin `d ≥ 0` (without requiring bounded `X`), the 2-unit 1-hidden-layer ReLU MLP
critic `T := Function.uncurry (reluMarginProbeCritic w b d)` satisfies
$|I_P(Y; X) - \hat{I}_T(Y; X)| < e^{-d}$. -/
theorem reluMLP_mi_vs_margin_lt_exp_neg {dim : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin 2} {X : Ω → (Fin dim → ℝ)} (hY : AEMeasurable Y P) (hX : AEMeasurable X P)
    (hbal0 : (P.map Y).real {0} = 2⁻¹) (hbal1 : (P.map Y).real {1} = 2⁻¹)
    {w : Fin dim → ℝ} {b d : ℝ} (hd : 0 ≤ d)
    (hsep0 : ∀ᵐ ω ∂P, Y ω = 0 → 0 < (∑ j : Fin dim, w j * X ω j) + b)
    (hsep1 : ∀ᵐ ω ∂P, Y ω = 1 → (∑ j : Fin dim, w j * X ω j) + b < -d) :
    let T := Function.uncurry (reluMarginProbeCritic w b d)
    |(mutualInfoRV Y X P).toReal - mineObjectiveRV Y X P T| < Real.exp (-d) := by
  intro T
  have hmi : (mutualInfoRV Y X P).toReal = Real.log 2 := by
    rw [balanced_sep_mutualInfo_eq_log_two hX hbal0 hbal1 w b d hd hsep0 hsep1,
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hT_cont0 : Continuous (reluMarginProbeCritic w b d 0) := by
    have heq : reluMarginProbeCritic w b d 0 =
        fun x ↦ -relu (-((∑ j : Fin dim, w j * x j) + b)) :=
      funext (reluMarginProbeCritic_zero w b d)
    rw [heq]
    exact continuous_neg.comp (continuous_relu.comp (continuous_neg.comp
      (continuous_affineScore w b)))
  have hT_cont1 : Continuous (reluMarginProbeCritic w b d 1) := by
    have heq : reluMarginProbeCritic w b d 1 =
        fun x ↦ -relu (((∑ j : Fin dim, w j * x j) + b) + d) :=
      funext (reluMarginProbeCritic_one w b d)
    rw [heq]
    exact continuous_neg.comp (continuous_relu.comp
      ((continuous_affineScore w b).add continuous_const))
  have hT_meas : Measurable T := by
    intro s hs
    have heq : T ⁻¹' s =
        (({0} : Set (Fin 2)) ×ˢ (reluMarginProbeCritic w b d 0 ⁻¹' s)) ∪
        (({1} : Set (Fin 2)) ×ˢ (reluMarginProbeCritic w b d 1 ⁻¹' s)) := by
      ext ⟨y, x⟩; fin_cases y <;> simp [T]
    rw [heq]
    exact ((measurableSet_singleton 0).prod (hT_cont0.measurable hs)).union
      ((measurableSet_singleton 1).prod (hT_cont1.measurable hs))
  have hT_nonpos : ∀ y x, T (y, x) ≤ 0 := fun y x ↦ by
    rcases fin2_cases y with rfl | rfl
    · dsimp only [T]; rw [Function.uncurry_apply_pair, reluMarginProbeCritic_zero]
      exact neg_nonpos.2 (le_max_right _ _)
    · dsimp only [T]; rw [Function.uncurry_apply_pair, reluMarginProbeCritic_one]
      exact neg_nonpos.2 (le_max_right _ _)
  have hTon_zero : ∀ᵐ ω ∂P, T (Y ω, X ω) = 0 := by
    filter_upwards [hsep0, hsep1] with ω h0 h1
    rcases fin2_cases (Y ω) with hy | hy
    · dsimp only [T]; rw [hy, Function.uncurry_apply_pair, reluMarginProbeCritic_zero]
      have hp : -((∑ j : Fin dim, w j * X ω j) + b) ≤ 0 := by linarith [h0 hy]
      rw [relu_def, max_eq_right hp, neg_zero]
    · dsimp only [T]; rw [hy, Function.uncurry_apply_pair, reluMarginProbeCritic_one]
      have hn : ((∑ j : Fin dim, w j * X ω j) + b) + d ≤ 0 := by linarith [h1 hy]
      rw [relu_def, max_eq_right hn, neg_zero]
  have hToff_lt : ∀ᵐ ω ∂P, T (1 - Y ω, X ω) < -d := by
    filter_upwards [hsep0, hsep1] with ω h0 h1
    rcases fin2_cases (Y ω) with hy | hy
    · dsimp only [T]; rw [hy, sub_zero, Function.uncurry_apply_pair, reluMarginProbeCritic_one]
      have hp : 0 < ((∑ j : Fin dim, w j * X ω j) + b) + d := by linarith [h0 hy]
      rw [relu_def, max_eq_left hp.le]; linarith [h0 hy]
    · dsimp only [T]; rw [hy, sub_self, Function.uncurry_apply_pair, reluMarginProbeCritic_zero]
      have hn : d < -((∑ j : Fin dim, w j * X ω j) + b) := by linarith [h1 hy]
      rw [relu_def, max_eq_left (hd.trans hn.le)]; linarith
  have heT_prod : Integrable (fun z ↦ Real.exp (T z)) ((P.map Y).prod (P.map X)) :=
    .of_bound hT_meas.exp.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact hT_nonpos z.1 z.2)
  have hflip : Measurable (fun y : Fin 2 ↦ (1 : Fin 2) - y) := Measurable.of_discrete
  have heT_off : Integrable (fun ω ↦ Real.exp (T (1 - Y ω, X ω))) P :=
    .of_bound (hT_meas.exp.comp_aemeasurable
      ((hflip.comp_aemeasurable hY).prodMk hX)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact hT_nonpos (1 - Y ω) (X ω))
  have hE1 : ∫ z, T z ∂(P.map fun ω ↦ (Y ω, X ω)) = 0 := by
    rw [integral_map (hY.prodMk hX) hT_meas.aestronglyMeasurable,
      integral_congr_ae hTon_zero, integral_zero]
  have heT_on_eq : ∫ ω, Real.exp (T (Y ω, X ω)) ∂P = 1 := by
    have h1 : (fun ω ↦ Real.exp (T (Y ω, X ω))) =ᵐ[P] fun _ ↦ 1 :=
      hTon_zero.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hprod_eq := balanced_binary_prod_integral hY hX hbal0 hbal1 hT_meas.exp heT_prod
  rw [heT_on_eq] at hprod_eq
  let offInt := ∫ ω, Real.exp (T (1 - Y ω, X ω)) ∂P
  have hoff_pos : 0 < offInt :=
    (integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) heT_off).2
      (by simp [Function.support, (Real.exp_pos _).ne'])
  have hoff_lt : offInt < Real.exp (-d) := by
    have hdiff_pos : 0 < ∫ ω, (Real.exp (-d) - Real.exp (T (1 - Y ω, X ω))) ∂P := by
      refine (integral_pos_iff_support_of_nonneg_ae ?_ ((integrable_const _).sub heT_off)).2 ?_
      · filter_upwards [hToff_lt] with ω hω
        exact sub_nonneg.2 (Real.exp_le_exp.2 hω.le)
      · have hset : {ω | Real.exp (-d) - Real.exp (T (1 - Y ω, X ω)) ≠ 0} =ᵐ[P]
            (Set.univ : Set Ω) := hToff_lt.mono fun ω hω ↦ by
          simp [sub_ne_zero.2 (Real.exp_lt_exp.2 hω).ne']
        change 0 < P {ω | Real.exp (-d) - Real.exp (T (1 - Y ω, X ω)) ≠ 0}
        rw [measure_congr hset, measure_univ]; exact zero_lt_one
    rw [integral_sub (integrable_const _) heT_off, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hdiff_pos
    dsimp only [offInt]; linarith
  have hmine : mineObjectiveRV Y X P T = Real.log 2 - Real.log (1 + offInt) := by
    rw [mineObjectiveRV_eq hY hX, hE1, hprod_eq, ← mul_add,
      Real.log_mul (by norm_num) (by positivity), Real.log_inv]
    ring
  rw [hmi, hmine]
  have hsub : Real.log 2 - (Real.log 2 - Real.log (1 + offInt)) = Real.log (1 + offInt) := by ring
  rw [hsub, abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hlog_lt : Real.log (1 + offInt) < offInt :=
    calc Real.log (1 + offInt)
        < Real.log (Real.exp offInt) :=
          Real.log_lt_log (by positivity) (by linarith [Real.add_one_lt_exp hoff_pos.ne'])
      _ = offInt := Real.log_exp offInt
  exact hlog_lt.trans hoff_lt

private noncomputable def marginWitnessProb : Measure (Fin 3) :=
  (4 : ℝ≥0)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + (2 : ℝ≥0) • Measure.dirac 2)

private lemma marginWitnessProb_isProb : IsProbabilityMeasure marginWitnessProb := ⟨by
  simp only [marginWitnessProb, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, ENNReal.smul_def, smul_eq_mul]
  norm_cast; norm_num⟩

private lemma marginWitnessProb_real0 : marginWitnessProb.real {0} = 4⁻¹ := by
  simp [marginWitnessProb, Measure.real]

private lemma marginWitnessProb_real1 : marginWitnessProb.real {1} = 4⁻¹ := by
  simp [marginWitnessProb, Measure.real]

private lemma marginWitnessProb_real2 : marginWitnessProb.real {2} = 2⁻¹ := by
  simp [marginWitnessProb, Measure.real, ENNReal.smul_def]; norm_num

private def marginWitnessX : Fin 3 → (Fin 1 → ℝ) := fun k _ ↦
  match k with
  | 0 => 10
  | 1 => 1000
  | 2 => -10

private def marginWitnessY : Fin 3 → Fin 2 := fun k ↦
  match k with
  | 0 => 0
  | 1 => 0
  | 2 => 1

private lemma marginWitnessProb_map0 :
    (marginWitnessProb.map marginWitnessY).real {0} = 2⁻¹ := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre : marginWitnessY ⁻¹' {0} = {0, 1} := by
    ext k; fin_cases k <;> simp [marginWitnessY]
  rw [hpre]
  simp only [marginWitnessProb, smul_apply, add_apply, Measure.dirac_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff, Fin.isValue, true_or, Set.indicator_of_mem, Pi.one_apply,
    ENNReal.smul_def, smul_eq_mul]
  norm_num [marginWitnessY]

private lemma marginWitnessProb_map1 :
    (marginWitnessProb.map marginWitnessY).real {1} = 2⁻¹ := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1)]
  have hpre : marginWitnessY ⁻¹' {1} = {2} := by
    ext k; fin_cases k <;> simp [marginWitnessY]
  rw [hpre]
  simp only [marginWitnessProb, smul_apply, add_apply, Measure.dirac_apply, Set.mem_singleton_iff,
    Fin.isValue, Set.indicator_of_mem, Pi.one_apply, ENNReal.smul_def, smul_eq_mul]
  norm_num [marginWitnessY]

private lemma marginWitness_exp_sum_bound (w0 : ℝ) :
    252.5 * w0 -
      Real.log (8⁻¹ * Real.exp (10 * w0) + 8⁻¹ * Real.exp (1000 * w0) +
        4⁻¹ * Real.exp (-10 * w0)) / 2 ≤ Real.log 2 - 0.01 := by
  let A : ℝ := 8⁻¹ * Real.exp (10 * w0) + 8⁻¹ * Real.exp (1000 * w0) + 4⁻¹ * Real.exp (-10 * w0)
  have hA_pos : 0 < A := by positivity
  have hlog2_lt : Real.log 2 < 0.7 := by
    have h07 : (2 : ℝ) < Real.exp 0.7 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h
      linarith
    rw [← Real.log_exp 0.7]; exact Real.log_lt_log (by norm_num) h07
  by_cases hw_neg : w0 ≤ -0.0001
  · have hA_ge : 4⁻¹ * Real.exp (-10 * w0) ≤ A := by
      dsimp [A]; linarith [Real.exp_pos (10 * w0), Real.exp_pos (1000 * w0)]
    have hlog_ge := Real.log_le_log (by positivity) hA_ge
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog_ge
    change 252.5 * w0 - Real.log A / 2 ≤ Real.log 2 - 0.01
    linarith
  · push Not at hw_neg
    by_cases hw0 : w0 ≤ 0
    · have ht1 : 1 + 10 * w0 ≤ Real.exp (10 * w0) := by linarith [Real.add_one_le_exp (10 * w0)]
      have ht2 : 1 + 1000 * w0 ≤ Real.exp (1000 * w0) := by
        linarith [Real.add_one_le_exp (1000 * w0)]
      have ht3 : 1 - 10 * w0 ≤ Real.exp (-10 * w0) := by
        linarith [Real.add_one_le_exp (-10 * w0)]
      have hA_ge : (0.487 : ℝ) ≤ A := by dsimp [A]; linarith
      have hexp073 : (1 / 0.487 : ℝ) < Real.exp 0.73 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.73) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h
        linarith
      have h0487 : Real.exp (-0.73) < 0.487 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 0.73) (by norm_num)]
        simpa [one_div] using hexp073
      have hlog_ge : -0.73 < Real.log A := by
        rw [← Real.log_exp (-0.73)]; exact Real.log_lt_log (Real.exp_pos _) (h0487.trans_le hA_ge)
      have hlog2_ge : 0.375 < Real.log 2 := by
        have h0375 : Real.exp 0.375 < 2 := by
          have hm := Real.add_one_le_exp (-0.375 / 2 : ℝ)
          rw [show (-0.375 / 2 : ℝ) = -(0.375 / 2) by ring, Real.exp_neg] at hm
          have hp : 0 < Real.exp (0.375 / 2) := Real.exp_pos _
          have hmul : (1 - 0.375 / 2 : ℝ) * Real.exp (0.375 / 2) ≤ 1 := by
            have hle : (1 - 0.375 / 2 : ℝ) ≤ (Real.exp (0.375 / 2))⁻¹ := by linarith
            calc (1 - 0.375 / 2 : ℝ) * Real.exp (0.375 / 2)
                ≤ (Real.exp (0.375 / 2))⁻¹ * Real.exp (0.375 / 2) :=
                  mul_le_mul_of_nonneg_right hle hp.le
              _ = 1 := inv_mul_cancel₀ hp.ne'
          have hsq : ((1 - 0.375 / 2 : ℝ) * Real.exp (0.375 / 2)) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
          rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (0.375 / 2 : ℝ) = 0.375 by norm_num,
            one_pow] at hsq
          have hc : (0.65 : ℝ) < (1 - 0.375 / 2) ^ 2 := by norm_num
          nlinarith [Real.exp_pos 0.375]
        rw [← Real.log_exp 0.375]; exact Real.log_lt_log (Real.exp_pos _) h0375
      change 252.5 * w0 - Real.log A / 2 ≤ Real.log 2 - 0.01
      linarith
    · push Not at hw0
      by_cases hw2 : 0.002 ≤ w0
      · have hA_ge : 8⁻¹ * Real.exp (1000 * w0) ≤ A := by
          dsimp [A]; linarith [Real.exp_pos (10 * w0), Real.exp_pos (-10 * w0)]
        have hlog_ge := Real.log_le_log (by positivity) hA_ge
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog_ge
        change 252.5 * w0 - Real.log A / 2 ≤ Real.log 2 - 0.01
        linarith
      · push Not at hw2
        let t : ℝ := 1000 * w0
        have ht0 : 0 < t := by dsimp [t]; linarith
        have ht2 : t < 2 := by dsimp [t]; linarith
        have h1 : 1 + 0.01 * t ≤ Real.exp (10 * w0) := by
          have : 10 * w0 = 0.01 * t := by dsimp [t]; ring
          rw [this]; linarith [Real.add_one_le_exp (0.01 * t)]
        have h2 : 1 + t + t ^ 2 / 2 ≤ Real.exp (1000 * w0) := by
          have hsum := Real.sum_le_exp_of_nonneg ht0.le 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at hsum
          simpa [t] using hsum
        have h3 : 1 - 0.01 * t ≤ Real.exp (-10 * w0) := by
          have : -10 * w0 = -0.01 * t := by dsimp [t]; ring
          rw [this]; linarith [Real.add_one_le_exp (-0.01 * t)]
        have hA4_ge : 2 + 0.495 * t + 0.25 * t ^ 2 ≤ 4 * A := by
          dsimp [A]; linarith
        let u : ℝ := (0.505 * t + 0.02) / 3
        have hu0 : 0 < u := by dsimp [u]; linarith
        have hu1 : u < 1 := by dsimp [u]; linarith
        have hexp_u : Real.exp (0.505 * t + 0.02) < 2 + 0.495 * t + 0.25 * t ^ 2 := by
          have hm : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
          rw [Real.exp_neg] at hm
          have hmul : (1 - u) * Real.exp u ≤ 1 := by
            have hp := Real.exp_pos u
            calc (1 - u) * Real.exp u
                ≤ (Real.exp u)⁻¹ * Real.exp u := mul_le_mul_of_nonneg_right hm hp.le
              _ = 1 := inv_mul_cancel₀ hp.ne'
          have hcub : ((1 - u) * Real.exp u) ^ 3 ≤ 1 ^ 3 :=
            pow_le_pow_left₀ (by positivity) hmul 3
          rw [mul_pow, ← Real.exp_nat_mul, show (3 : ℕ) * u = 0.505 * t + 0.02 by dsimp [u]; ring,
            one_pow] at hcub
          have hpoly : 1 < (1 - u) ^ 3 * (2 + 0.495 * t + 0.25 * t ^ 2) := by
            by_cases h10 : t ≤ 1
            · have ha : (0.825 : ℝ) ≤ 1 - u := by dsimp [u]; linarith
              have hb : (2 : ℝ) ≤ 2 + 0.495 * t + 0.25 * t ^ 2 := by nlinarith
              have hc : (0.825 : ℝ) ^ 3 ≤ (1 - u) ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
              nlinarith
            · push Not at h10
              by_cases h15 : t ≤ 1.5
              · have ha : (1 - (0.505 * 1.5 + 0.02) / 3 : ℝ) ≤ 1 - u := by dsimp [u]; linarith
                have hb : (2 + 0.495 * 1 + 0.25 * 1 ^ 2 : ℝ) ≤ 2 + 0.495 * t + 0.25 * t ^ 2 := by
                  nlinarith
                have hc : (1 - (0.505 * 1.5 + 0.02) / 3 : ℝ) ^ 3 ≤ (1 - u) ^ 3 :=
                  pow_le_pow_left₀ (by norm_num) ha 3
                nlinarith
              · push Not at h15
                by_cases h18 : t ≤ 1.8
                · have ha : (1 - (0.505 * 1.8 + 0.02) / 3 : ℝ) ≤ 1 - u := by dsimp [u]; linarith
                  have hb : (2 + 0.495 * 1.5 + 0.25 * 1.5 ^ 2 : ℝ) ≤
                      2 + 0.495 * t + 0.25 * t ^ 2 := by nlinarith
                  have hc : (1 - (0.505 * 1.8 + 0.02) / 3 : ℝ) ^ 3 ≤ (1 - u) ^ 3 :=
                    pow_le_pow_left₀ (by norm_num) ha 3
                  nlinarith
                · push Not at h18
                  have ha : (1 - (0.505 * 2 + 0.02) / 3 : ℝ) ≤ 1 - u := by dsimp [u]; linarith
                  have hb : (2 + 0.495 * 1.8 + 0.25 * 1.8 ^ 2 : ℝ) ≤
                      2 + 0.495 * t + 0.25 * t ^ 2 := by nlinarith
                  have hc : (1 - (0.505 * 2 + 0.02) / 3 : ℝ) ^ 3 ≤ (1 - u) ^ 3 :=
                    pow_le_pow_left₀ (by norm_num) ha 3
                  nlinarith
          have hc_pos : 0 < (1 - u) ^ 3 := pow_pos (by linarith) 3
          nlinarith [Real.exp_pos (0.505 * t + 0.02)]
        have hlt_4A : Real.exp (0.505 * t + 0.02) < 4 * A := hexp_u.trans_le hA4_ge
        have hlog_lt := Real.log_lt_log (Real.exp_pos _) hlt_4A
        rw [Real.log_exp, Real.log_mul (by norm_num) hA_pos.ne',
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog_lt
        have htw : 0.505 * t = 505 * w0 := by dsimp [t]; ring
        change 252.5 * w0 - Real.log A / 2 ≤ Real.log 2 - 0.01
        linarith

/-- **Linear-probe margin bound counterexample**: there exist a probability measure `P` on
`Fin 3`, inputs `X : Fin 3 → (Fin 1 → ℝ)`, labels `Y : Fin 3 → Fin 2`, and a unit-norm linear
separator `(w, b)` (`‖w‖ = 1` and $\sum_j w_j^2 = 1$) with strictly positive margin `d > 0`
forming a balanced linearly separable binary task with $I_P(Y; X) = \log 2$ such that **every**
linear probe `fc : AffineLayer 1 2` incurs MINE estimation error strictly greater than $e^{-d}$:
$e^{-d} < |I_P(Y; X) - \hat{I}_{fc}(Y; X)|$. -/
theorem erratum_mi_vs_margin_counterexample :
    ∃ (P : Measure (Fin 3)) (_ : IsProbabilityMeasure P)
      (X : Fin 3 → (Fin 1 → ℝ)) (Y : Fin 3 → Fin 2)
      (w : Fin 1 → ℝ) (b d : ℝ),
      0 < d ∧ ‖w‖ = 1 ∧ (∑ j : Fin 1, w j ^ 2) = 1 ∧
      (P.map Y).real {0} = 2⁻¹ ∧ (P.map Y).real {1} = 2⁻¹ ∧
      (∀ k : Fin 3, Y k = 0 → 0 < (∑ j : Fin 1, w j * X k j) + b) ∧
      (∀ k : Fin 3, Y k = 1 → (∑ j : Fin 1, w j * X k j) + b < -d) ∧
      (mutualInfoRV Y X P).toReal = Real.log 2 ∧
      ∀ fc : AffineLayer 1 2,
        Real.exp (-d) < |(mutualInfoRV Y X P).toReal -
          mineObjectiveRV Y X P (Function.uncurry (linearProbeCritic fc))| := by
  let _ := marginWitnessProb_isProb
  let w : Fin 1 → ℝ := ![1]
  have hw_norm : ‖w‖ = 1 := by rw [Pi.norm_def]; simp [w]
  have hw_l2 : (∑ j : Fin 1, w j ^ 2) = 1 := by simp [w]
  have hsep0_w : ∀ k : Fin 3, marginWitnessY k = 0 →
      0 < (∑ j : Fin 1, w j * marginWitnessX k j) + 0 := fun k hk ↦
    match k with
    | 0 => by simp [marginWitnessX, w]
    | 1 => by simp [marginWitnessX, w]
    | 2 => by simp [marginWitnessY] at hk
  have hsep1_w : ∀ k : Fin 3, marginWitnessY k = 1 →
      (∑ j : Fin 1, w j * marginWitnessX k j) + 0 < -9 := fun k hk ↦
    match k with
    | 0 => by simp [marginWitnessY] at hk
    | 1 => by simp [marginWitnessY] at hk
    | 2 => by simp [marginWitnessX, w]; norm_num
  have hmi :
      (mutualInfoRV marginWitnessY marginWitnessX marginWitnessProb).toReal = Real.log 2 := by
    rw [balanced_sep_mutualInfo_eq_log_two Measurable.of_discrete.aemeasurable
      marginWitnessProb_map0 marginWitnessProb_map1 w 0 9 (by norm_num)
      (ae_of_all _ hsep0_w) (ae_of_all _ hsep1_w),
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  refine ⟨marginWitnessProb, marginWitnessProb_isProb, marginWitnessX, marginWitnessY,
    w, 0, 9, by norm_num, hw_norm, hw_l2, marginWitnessProb_map0, marginWitnessProb_map1,
    hsep0_w, hsep1_w, hmi, ?_⟩
  · intro fc
    rw [hmi]
    have hT_meas : Measurable (Function.uncurry (linearProbeCritic fc)) :=
      measurable_linearProbeCritic_uncurry fc
    have hE1 : ∫ z, Function.uncurry (linearProbeCritic fc) z
        ∂(marginWitnessProb.map fun k ↦ (marginWitnessY k, marginWitnessX k)) =
        4⁻¹ * (10 * fc.weight 0 0 + fc.bias 0) +
          4⁻¹ * (1000 * fc.weight 0 0 + fc.bias 0) +
          2⁻¹ * (-10 * fc.weight 1 0 + fc.bias 1) := by
      rw [integral_map Measurable.of_discrete.aemeasurable hT_meas.aestronglyMeasurable]
      change ∫ k : Fin 3, linearProbeCritic fc (marginWitnessY k) (marginWitnessX k)
        ∂marginWitnessProb = _
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, marginWitnessProb_real0, marginWitnessProb_real1, marginWitnessProb_real2]
      simp [marginWitnessY, marginWitnessX, linearProbeCritic_eq_eval, AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct]
      ring
    let u0 := 10 * fc.weight 0 0 + fc.bias 0
    let u1 := 1000 * fc.weight 0 0 + fc.bias 0
    let u2 := -10 * fc.weight 0 0 + fc.bias 0
    let v2 := -10 * fc.weight 1 0 + fc.bias 1
    have heT_prod : Integrable (fun z ↦ Real.exp (Function.uncurry (linearProbeCritic fc) z))
        ((marginWitnessProb.map marginWitnessY).prod (marginWitnessProb.map marginWitnessX)) := by
      have hbd : ∀ k : Fin 3, ‖marginWitnessX k‖ ≤ 1000 := fun k ↦ by
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro j; fin_cases j; fin_cases k <;> simp [marginWitnessX] <;> norm_num
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 1 → ℝ) 1000).exists_bound_of_continuousOn
        fc.continuous_eval.continuousOn
      refine .of_bound hT_meas.exp.aestronglyMeasurable (Real.exp M) ?_
      filter_upwards [ae_prod_norm_le_of_ae Measurable.of_discrete.aemeasurable
        (ae_of_all _ hbd)] with z hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      rw [Function.uncurry_apply_pair, linearProbeCritic_eq_eval]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (fc.eval z.2) z.1).trans
        (hM z.2 (mem_closedBall_zero_iff.2 hz)))
    have hE2_ge :
        2⁻¹ * (4⁻¹ * Real.exp u0 + 4⁻¹ * Real.exp u1 + 2⁻¹ * Real.exp u2) +
          2⁻¹ * (2⁻¹ * Real.exp v2) ≤
        ∫ z, Real.exp (Function.uncurry (linearProbeCritic fc) z)
          ∂((marginWitnessProb.map marginWitnessY).prod
            (marginWitnessProb.map marginWitnessX)) := by
      rw [balanced_binary_prod_integral Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable marginWitnessProb_map0 marginWitnessProb_map1
        hT_meas.exp heT_prod]
      have ha : ∫ k, Real.exp (Function.uncurry (linearProbeCritic fc)
            (marginWitnessY k, marginWitnessX k)) ∂marginWitnessProb =
          4⁻¹ * Real.exp u0 + 4⁻¹ * Real.exp u1 + 2⁻¹ * Real.exp v2 := by
        rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, marginWitnessProb_real0, marginWitnessProb_real1, marginWitnessProb_real2]
        simp only [Fin.isValue, Function.uncurry_apply_pair, linearProbeCritic_eq_eval,
          AffineLayer.eval_apply, marginWitnessY, marginWitnessX, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one]
        have hu0 : fc.weight 0 0 * 10 + fc.bias 0 = u0 := by dsimp [u0]; ring
        have hu1 : fc.weight 0 0 * 1000 + fc.bias 0 = u1 := by dsimp [u1]; ring
        have hv2 : fc.weight 1 0 * -10 + fc.bias 1 = v2 := by dsimp [v2]; ring
        rw [hu0, hu1, hv2]
      have hb : 2⁻¹ * Real.exp u2 ≤
          ∫ k, Real.exp (Function.uncurry (linearProbeCritic fc)
            (1 - marginWitnessY k, marginWitnessX k)) ∂marginWitnessProb := by
        rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, marginWitnessProb_real0, marginWitnessProb_real1, marginWitnessProb_real2]
        simp only [marginWitnessY, sub_zero, sub_self, Function.uncurry_apply_pair,
          linearProbeCritic_eq_eval, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, Fin.isValue, marginWitnessX]
        have he1 : 0 ≤ Real.exp (fc.weight 1 0 * 10 + fc.bias 1) := (Real.exp_pos _).le
        have he2 : 0 ≤ Real.exp (fc.weight 1 0 * 1000 + fc.bias 1) := (Real.exp_pos _).le
        have hu2eq : fc.weight 0 0 * -10 + fc.bias 0 = u2 := by dsimp [u2]; ring
        rw [hu2eq]; linarith
      rw [ha]; linarith
    let A0 := 8⁻¹ * Real.exp u0 + 8⁻¹ * Real.exp u1 + 4⁻¹ * Real.exp u2
    let B0 := 4⁻¹ * Real.exp v2
    have hA0_pos : 0 < A0 := by positivity
    have hB0_pos : 0 < B0 := by positivity
    have hAMGM : 2 * Real.sqrt (A0 * B0) ≤ A0 + B0 := by
      have hsq : 0 ≤ (Real.sqrt A0 - Real.sqrt B0) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hA0_pos.le, Real.sq_sqrt hB0_pos.le, mul_assoc 2,
        ← Real.sqrt_mul hA0_pos.le] at hsq
      linarith
    have hE2_ge_AMGM : 2 * Real.sqrt (A0 * B0) ≤
        ∫ z, Real.exp (Function.uncurry (linearProbeCritic fc) z)
          ∂((marginWitnessProb.map marginWitnessY).prod
            (marginWitnessProb.map marginWitnessX)) := by
      have heq : A0 + B0 =
          2⁻¹ * (4⁻¹ * Real.exp u0 + 4⁻¹ * Real.exp u1 + 2⁻¹ * Real.exp u2) +
            2⁻¹ * (2⁻¹ * Real.exp v2) := by dsimp [A0, B0]; ring
      linarith [heq ▸ hE2_ge]
    have hlog_ge : v2 / 2 + Real.log A0 / 2 ≤
        Real.log (∫ z, Real.exp (Function.uncurry (linearProbeCritic fc) z)
          ∂((marginWitnessProb.map marginWitnessY).prod
            (marginWitnessProb.map marginWitnessX))) := by
      have hl := Real.log_le_log (by positivity) hE2_ge_AMGM
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.2 (mul_pos hA0_pos hB0_pos)).ne',
        Real.log_sqrt (mul_pos hA0_pos hB0_pos).le,
        Real.log_mul hA0_pos.ne' hB0_pos.ne',
        show B0 = 4⁻¹ * Real.exp v2 from rfl,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hl
      linarith
    have hA0_factor : A0 = Real.exp (fc.bias 0) *
        (8⁻¹ * Real.exp (10 * fc.weight 0 0) + 8⁻¹ * Real.exp (1000 * fc.weight 0 0) +
          4⁻¹ * Real.exp (-10 * fc.weight 0 0)) := by
      dsimp [A0, u0, u1, u2]
      rw [add_comm (10 * fc.weight 0 0), Real.exp_add,
        add_comm (1000 * fc.weight 0 0), Real.exp_add,
        add_comm (-10 * fc.weight 0 0), Real.exp_add]
      ring
    have hlogA0 : Real.log A0 = fc.bias 0 + Real.log
        (8⁻¹ * Real.exp (10 * fc.weight 0 0) + 8⁻¹ * Real.exp (1000 * fc.weight 0 0) +
          4⁻¹ * Real.exp (-10 * fc.weight 0 0)) := by
      rw [hA0_factor, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have hmine_le : mineObjectiveRV marginWitnessY marginWitnessX marginWitnessProb
          (Function.uncurry (linearProbeCritic fc)) ≤
        Real.log 2 - 0.01 := by
      rw [mineObjectiveRV_eq Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable, hE1]
      have hbound := marginWitness_exp_sum_bound (fc.weight 0 0)
      rw [hlogA0] at hlog_ge
      have he1_eq : 4⁻¹ * (10 * fc.weight 0 0 + fc.bias 0) +
            4⁻¹ * (1000 * fc.weight 0 0 + fc.bias 0) +
            2⁻¹ * (-10 * fc.weight 1 0 + fc.bias 1) - (v2 / 2 + fc.bias 0 / 2) =
          252.5 * fc.weight 0 0 := by dsimp [v2]; ring
      linarith
    have hexp9_lt : Real.exp (-9) < 0.01 := by
      have h9 : (172 : ℝ) ≤ Real.exp 9 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h
        linarith
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 9) (by norm_num)]
      linarith
    have hgap_pos : 0.01 ≤ Real.log 2 -
        mineObjectiveRV marginWitnessY marginWitnessX marginWitnessProb
          (Function.uncurry (linearProbeCritic fc)) := by linarith
    calc Real.exp (-9) < 0.01 := hexp9_lt
      _ ≤ Real.log 2 - mineObjectiveRV marginWitnessY marginWitnessX marginWitnessProb
            (Function.uncurry (linearProbeCritic fc)) := hgap_pos
      _ ≤ |Real.log 2 - mineObjectiveRV marginWitnessY marginWitnessX marginWitnessProb
            (Function.uncurry (linearProbeCritic fc))| := le_abs_self _

end MarginVsMutualInformation

end Papers.arxiv_2312_10019
