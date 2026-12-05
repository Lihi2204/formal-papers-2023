module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_13750.DynamicProgramming
public import Papers.arxiv_2307_13750.KernelAveraging
import PaperLib.Probability.GraphicalModel.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Source-Discrepancy Counterexamples (`arXiv:2307.13750v1`)

Concrete counterexamples on canonical carriers documenting every discrepancy found between the
verbatim compiled statements in `arXiv:2307.13750v1` (`main_arXiv.tex`) and the repaired theorems.

## Main declarations

- `counterexample_thm_constrained_smooth_gamma`, `counterexample_thm_constrained_nonstrict_signal`:
  counterexamples to $0 < \gamma < 1 / (1 + D)$ and non-strict signal separation in Theorem 2.
- `counterexample_alg_greedy_strict_lt`, `counterexample_prop_beta1_raw_truncation`,
  `counterexample_lem_interpolation_left_endpoint`: counterexamples for Algorithm 1, Proposition 2,
  and Lemma 6.
- `counterexample_lem_back_dev_missing_prefactor`, `counterexample_l_Sigma_uninverted_variance`,
  `counterexample_lem_error_lip_missing_nu_bound`, `counterexample_lem_yang_small_diag`,
  `counterexample_lem_bound_gmrf_constants`: counterexamples for Proposition 3 and GMRF Lemmas 7–10.
- `counterexample_thm_dmrf_half_bias`, `counterexample_prop_dmrf_ker_half_bias`: counterexamples
  to $\Delta_t \le \bar\theta_t / 2$ and $\Delta_t \le \theta^{\min}_t / 2$ in Theorem 4 and
  Proposition 6.
- `counterexample_lem_ker_exp_verbatim`, `counterexample_lem_ker_dev_heavy_tail`: counterexamples
  for kernel bias (Lemma 14) and finite-range sub-gamma kernel concentration (Lemma 15).

## Source correspondence

- Theorem `thm_constrained` (`main_arXiv.tex:414,418`) ->
  `counterexample_thm_constrained_smooth_gamma`, `counterexample_thm_constrained_nonstrict_signal`.
- Algorithm `alg_greedy`, Proposition `prop_beta1`, Lemma `lem:interpolation`
  (`main_arXiv.tex:626,645,668-670`) -> `counterexample_alg_greedy_strict_lt`,
  `counterexample_prop_beta1_raw_truncation`, `counterexample_lem_interpolation_left_endpoint`.
- Proposition `lem_back_dev`, Lemmas `l_Sigma`, `lem_error_lip`, `lem_yang`, `lem_bound_gmrf`
  (`main_arXiv.tex:744,771,802,811,853,862`) -> `counterexample_lem_back_dev_missing_prefactor`,
  `counterexample_l_Sigma_uninverted_variance`, `counterexample_lem_error_lip_missing_nu_bound`,
  `counterexample_lem_yang_small_diag`, `counterexample_lem_bound_gmrf_constants`.
- Theorem `thm_dmrf_sample`, Proposition `prop_dmrf_sample_ker`
  (`main_arXiv.tex:993,997,1208,1212`) -> `counterexample_thm_dmrf_half_bias`,
  `counterexample_prop_dmrf_ker_half_bias`.
- Lemmas `lem_ker_exp`, `lem_ker_dev` (`main_arXiv.tex:1048,1080`) ->
  `counterexample_lem_ker_exp_verbatim`, `counterexample_lem_ker_dev_heavy_tail`.
-/
@[expose] public section
namespace Papers.arxiv_2307_13750
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal ENNReal

@[simp] private lemma uncurry_mat {n : Type*} (M : Matrix n n ℝ) (p : n × n) :
    Function.uncurry M p = M p.1 p.2 := rfl
private lemma subproblemObjF_eq {T : ℕ} (q : ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) :
    subproblemObjF q a b θ = if h : a < b ∧ b ≤ T + 1 then
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
          temporalPenalty q (θ s.succ - θ s.castSucc)) +
        (if 0 < a then temporalPenalty q (θ ⟨a, by omega⟩) else 0) +
        (if b < T + 1 then temporalPenalty q (θ ⟨b - 1, by omega⟩) else 0) else 0 := rfl
private lemma subproblemValueF_eq {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) :
    subproblemValueF q ℓ u a b = if b ≤ T + 1 then
      sInf (subproblemObjF q a b '' {θ | IsSubintervalFeasible ℓ u a b θ}) else 0 := rfl
private lemma subproblemObjF_nonneg_local {T : ℕ} {q : ℝ} (hq : 0 ≤ q) (a b : ℕ)
    (θ : Fin (T + 1) → ℝ) : 0 ≤ subproblemObjF q a b θ := by
  rw [subproblemObjF_eq]; by_cases h : a < b ∧ b ≤ T + 1 <;> [simp only [h]; simp [h]]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg hq _)
    (by split_ifs <;> simp [temporalPenalty_nonneg hq]))
    (by split_ifs <;> simp [temporalPenalty_nonneg hq])
private lemma subproblemValueF_eq_of_achieved {T : ℕ} {q : ℝ} {ℓ u : Fin (T + 1) → ℝ} {a b : ℕ}
    (hb : b ≤ T + 1) (θ₀ : Fin (T + 1) → ℝ) {v : ℝ} (hfeas₀ : IsSubintervalFeasible ℓ u a b θ₀)
    (hobj₀ : subproblemObjF q a b θ₀ = v)
    (hlow : ∀ θ, IsSubintervalFeasible ℓ u a b θ → v ≤ subproblemObjF q a b θ) :
    subproblemValueF q ℓ u a b = v := by
  rw [subproblemValueF_eq]; simp only [hb, ↓reduceIte]
  exact IsGLB.csInf_eq ⟨(by rintro _ ⟨θ, hθ, rfl⟩; exact hlow θ hθ),
    fun x hx ↦ hobj₀ ▸ hx ⟨θ₀, hfeas₀, rfl⟩⟩ ⟨_, θ₀, hfeas₀, rfl⟩
private lemma log_two_bounds : (1 / 2 : ℝ) ≤ log 2 ∧ log 2 < 1 :=
  ⟨(le_log_iff_exp_le zero_lt_two).mpr (by
      have hp : exp (-1 / 2 : ℝ) * exp (1 / 2 : ℝ) = 1 := by rw [← exp_add]; norm_num
      nlinarith [add_one_le_exp (-1 / 2 : ℝ), exp_pos (1 / 2 : ℝ)]),
    (log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])⟩
private lemma gaussianReal_Icc_lower {v : ℝ≥0} (hv : v ≠ 0) {a b S R : ℝ} (hab : a ≤ b) (hS : 0 < S)
    (hpi : 2 * Real.pi * (v : ℝ) ≤ S ^ 2) (hR : R < 1)
    (hsq : ∀ x ∈ Icc a b, x ^ 2 / (2 * (v : ℝ)) ≤ R) :
    ((1 - R) / S) * (b - a) ≤ (gaussianReal 0 v).real (Icc a b) := by
  have hc_pos : 0 ≤ (1 - R) / S := div_nonneg (by linarith) hS.le
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc (x : ℝ) (hx : x ∈ Icc a b) : (1 - R) / S ≤ gaussianPDFReal 0 v x := by
    rw [congr_fun (gaussianPDFReal_def 0 v) x, sub_zero, neg_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul (inv_anti₀ (sqrt_pos.mpr (by positivity)) (sqrt_sq hS.le ▸ sqrt_le_sqrt hpi))
      ((by ring : 1 - R = -R + 1).trans_le ((add_one_le_exp (-R)).trans
        (exp_le_exp.mpr (neg_le_neg (hsq x hx))))) (by linarith) (inv_nonneg.mpr (sqrt_nonneg _))
  rw [measureReal_def, gaussianReal_apply 0 hv]
  have hle : (∫⁻ _x in Icc a b, ENNReal.ofReal ((1 - R) / S)) ≤
      ∫⁻ x in Icc a b, gaussianPDF 0 v x := setLIntegral_mono' measurableSet_Icc fun x hx ↦
    (by simpa [gaussianPDF] using ENNReal.ofReal_le_ofReal (hc x hx))
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hc_pos] at hle
  exact ENNReal.toReal_ofReal (mul_nonneg hc_pos (sub_nonneg.mpr hab)) ▸
    ENNReal.toReal_mono (gaussianReal_apply 0 hv (Icc a b) ▸ measure_ne_top _ _) hle
private lemma iIndepFun_fin_one {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin 1 → Ω → α) : iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S _ _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨j, hj⟩ <;> [simp [measure_univ]; fin_cases j]
  rw [show S = {0} by ext i; fin_cases i; simpa using hj]; simp
private lemma linfty_opNorm_le {n : Type*} [Fintype n] {M : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : n, (∑ j : n, |M i j|) ≤ C) : ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]; refine (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦
    NNReal.coe_le_coe.mp ?_)).trans_eq (NNReal.coe_mk C hC)
  rw [NNReal.coe_mk, NNReal.coe_sum]; simpa [coe_nnNorm, norm_eq_abs] using hrow i
private lemma isUnit_and_inv_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M B : Matrix n n ℝ} (hMB : M * B = 1) : IsUnit M ∧ M⁻¹ = B := by
  have hd := congr_arg Matrix.det hMB; rw [Matrix.det_mul, Matrix.det_one] at hd
  exact ⟨(Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_exists_inv.mpr ⟨B.det, hd⟩),
    Matrix.inv_eq_right_inv hMB⟩
private noncomputable def unifMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count
private instance instProbUnifMeasure (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : IsProbabilityMeasure (unifMeasure α) := ⟨by
  rw [unifMeasure, smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]⟩
private lemma unifMeasure_pi_fin2 (m : ℕ) :
    unifMeasure (Fin m → Fin 2) = Measure.pi (fun _ : Fin m ↦ unifMeasure (Fin 2)) := by
  refine Measure.ext_of_singleton fun ω ↦ ?_; rw [Measure.pi_singleton]
  simp_rw [show ∀ s : Fin m, unifMeasure (Fin 2) {ω s} = (2 : ℝ≥0∞)⁻¹ from
    fun _ ↦ by simp [unifMeasure, smul_apply]]; simp [unifMeasure, smul_apply, ENNReal.inv_pow]
private lemma rademacher_mean_zero (M : ℝ) :
    ∫ u : Fin 2, (![M, -M] : Fin 2 → ℝ) u ∂unifMeasure (Fin 2) = 0 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  change (unifMeasure (Fin 2)).real {0} • M + (unifMeasure (Fin 2)).real {1} • (-M) = 0
  simp [measureReal_def, unifMeasure, smul_apply]
private lemma rademacher_coord_mean_zero (m : ℕ) (M : ℝ) (i : Fin m) :
    ∫ ω : Fin m → Fin 2, (![M, -M] : Fin 2 → ℝ) (ω i) ∂unifMeasure (Fin m → Fin 2) = 0 := by
  have h := integral_map_of_stronglyMeasurable (μ := unifMeasure (Fin m → Fin 2))
    (measurable_pi_apply i) Measurable.of_discrete.stronglyMeasurable (f := ![M, -M])
  rw [unifMeasure_pi_fin2 m, (measurePreserving_eval _ i).map_eq] at h
  exact (unifMeasure_pi_fin2 m).symm ▸ h.symm.trans (rademacher_mean_zero M)
private lemma prob_hasExpTailBound_of_one_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (hexp : 1 ≤ c' * exp (-c))
    (Y : Ω → ι → ℝ) : HasExpTailBound P 1 Y 0 c c' 1 :=
  hasExpTailBound_iff.mpr ⟨hc, hc', zero_lt_one, fun _ δ _ hδ1 ↦
    ((measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ).trans <|
      hexp.trans <| mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by push_cast; nlinarith [show δ ^ 2 ≤ 1 by nlinarith])) hc'.le⟩
/-- Counterexample to $0 < \gamma < 1 / (1 + D)$ in Theorem 2 (`main_arXiv.tex:414`). -/
theorem counterexample_thm_constrained_smooth_gamma :
    ∃ (c : Fin 2 → Fin 1 → ℝ) (lam : Fin 2 → ℝ) (θ₀ : Fin 2 → Fin 1 → ℝ),
      let γ : ℝ := 1 / 4; let q : ℝ := 1; let D : ℝ := 1
      0 < γ ∧ γ < 1 / (1 + D) ∧ 1 ≤ q ∧ 0 ≤ D ∧ IsProxGLFeasible c lam θ₀ ∧
      IsSmoothlyChanging q D θ₀ ∧ (∀ t, ∀ i ∈ Function.support (θ₀ t), 2 * lam t < |θ₀ t i|) ∧
      (∃ θ₁, IsProxGLOptimal γ q c lam θ₁) ∧ ∀ θ, IsProxGLOptimal γ q c lam θ →
        Function.support (θ 1) ≠ Function.support (θ₀ 1) := by
  let c : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 1 / 4
  let lam : Fin 2 → ℝ := fun _ ↦ 1 / 4; have hlam (t : Fin 2) : 0 ≤ lam t := (by norm_num [lam])
  let θ₀ : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0
  let θ₁ : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 3 / 4 else 1 / 2
  have hObj (θ : Fin 2 → Fin 1 → ℝ) : proxGLObjective (1 / 4) 1 θ = (1 / 4) *
      (temporalPenalty 0 (θ 0 0) + temporalPenalty 0 (θ 1 0)) + (3 / 4) * |θ 1 0 - θ 0 0| := by
    rw [proxGLObjective_eq_sum_coordProxGLObjective, Fin.sum_univ_one, coordProxGLObjective_def,
      Fin.sum_univ_two, Fin.sum_univ_one]; simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero,
      temporalPenalty_of_pos zero_lt_one, rpow_one]; ring
  have hv : proxGLObjective (1 / 4) 1 θ₁ = 11 / 16 := by
    rw [hObj]; simp [θ₁, temporalPenalty_zero_left_of_ne_zero]; norm_num
  have hLower (θ : Fin 2 → Fin 1 → ℝ) (hθ : IsProxGLFeasible c lam θ) :
      (11 / 16 : ℝ) ≤ proxGLObjective (1 / 4) 1 θ ∧
        (θ 1 0 = 0 → (13 / 16 : ℝ) ≤ proxGLObjective (1 / 4) 1 θ) := by
    have h0 := abs_le.mp (hθ.abs_sub_le 0 0); have h1 := abs_le.mp (hθ.abs_sub_le 1 0)
    norm_num [c, lam] at h0 h1; rw [hObj, temporalPenalty_zero_left_of_ne_zero (by linarith)]
    by_cases hz : θ 1 0 = 0
    · rw [hz, temporalPenalty_zero_left_zero, zero_sub, abs_neg, abs_of_pos (by linarith)]
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [temporalPenalty_zero_left_of_ne_zero hz, abs_sub_comm, abs_of_pos (by linarith)]
      exact ⟨by linarith, fun h0_eq ↦ absurd h0_eq hz⟩
  have hOpt : IsProxGLOptimal (1 / 4) 1 c lam θ₁ := isProxGLOptimal_iff.mpr
    ⟨(isProxGLFeasible_iff_forall_coord hlam).mpr fun i t ↦ (by
      fin_cases i; fin_cases t <;> norm_num [θ₁, c, lam]), fun _ hθ ↦ hv.trans_le (hLower _ hθ).1⟩
  refine ⟨c, lam, θ₀, by norm_num, by norm_num, le_rfl, zero_le_one,
    (isProxGLFeasible_iff_forall_coord hlam).mpr fun i t ↦ (by
      fin_cases i; fin_cases t <;> norm_num [c, lam, θ₀]),
    isSmoothlyChanging_iff.mpr ⟨zero_le_one, fun i ↦ (by fin_cases i; simp [θ₀])⟩,
    fun t i hi ↦ (by fin_cases i; fin_cases t <;> [norm_num [lam, θ₀]; simp [θ₀] at hi]),
    ⟨θ₁, hOpt⟩, fun θ hHat hSuppEq ↦ ?_⟩
  have hnot : (0 : Fin 1) ∉ Function.support (θ 1) := hSuppEq ▸ (by simp [θ₀])
  linarith [(hHat.2 θ₁ hOpt.1).trans_eq hv, (hLower θ hHat.1).2 (by simpa using hnot)]
/-- Counterexample to weak signal bounds in Theorem 2 (`main_arXiv.tex:414,418`). -/
theorem counterexample_thm_constrained_nonstrict_signal :
    ∃ (c : Fin 2 → Fin 1 → ℝ) (lam : Fin 2 → ℝ) (θ₀ : Fin 2 → Fin 1 → ℝ),
      IsProxGLFeasible c lam θ₀ ∧ IsSmoothlyChanging 1 0 θ₀ ∧ IsSparselyChanging 0 θ₀ ∧
      (∀ t, ∀ i ∈ Function.support (θ₀ t), 2 * lam t ≤ |θ₀ t i|) ∧
      (∀ s : Fin 1, ∀ i ∈ Function.support (θ₀ s.succ - θ₀ s.castSucc),
        2 * lam s.succ + 2 * lam s.castSucc < |θ₀ s.succ i - θ₀ s.castSucc i|) ∧
      ∀ γ q : ℝ, 0 < γ → γ ≤ 1 → 0 ≤ q → (∀ θ, IsProxGLOptimal γ q c lam θ ↔ θ = 0) ∧
        Function.support ((0 : Fin 2 → Fin 1 → ℝ) 0) ≠ Function.support (θ₀ 0) := by
  let c : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2; let lam : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θ₀ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1; have hlam (t : Fin 2) : 0 ≤ lam t := by norm_num [lam]
  have hFeas0 : IsProxGLFeasible c lam 0 :=
    (isProxGLFeasible_iff_forall_coord hlam).mpr fun _ _ ↦ (by norm_num [c, lam])
  refine ⟨c, lam, θ₀, (isProxGLFeasible_iff_forall_coord hlam).mpr fun _ _ ↦ (by
      norm_num [c, lam, θ₀]), isSmoothlyChanging_iff.mpr ⟨le_rfl, fun _ ↦ (by simp [θ₀])⟩,
    isSparselyChanging_iff.mpr ⟨le_rfl, fun s ↦ (by fin_cases s; simp [θ₀])⟩,
    fun _ _ _ ↦ (by norm_num [lam, θ₀]), fun s _ hi ↦ (by fin_cases s; simp [θ₀] at hi),
    fun γ q hγ₀ hγ₁ hq ↦ ?_⟩
  have hCoord (θ : Fin 2 → Fin 1 → ℝ) : proxGLObjective γ q θ = γ * (temporalPenalty 0 (θ 0 0) +
      temporalPenalty 0 (θ 1 0)) + (1 - γ) * temporalPenalty q (θ 1 0 - θ 0 0) := by
    rw [proxGLObjective_eq_sum_coordProxGLObjective, Fin.sum_univ_one, coordProxGLObjective_def,
      Fin.sum_univ_two, Fin.sum_univ_one]; rfl
  have hObj0 : proxGLObjective γ q (0 : Fin 2 → Fin 1 → ℝ) = 0 := by
    rw [hCoord]; simp [temporalPenalty_zero_right hq]
  have hZeroOpt : IsProxGLOptimal γ q c lam 0 := isProxGLOptimal_iff.mpr ⟨hFeas0, fun θ _ ↦ by
    rw [hObj0, proxGLObjective_def]; exact add_nonneg (mul_nonneg hγ₀.le (absRegularizer_nonneg θ))
      (mul_nonneg (sub_nonneg.mpr hγ₁) (temporalRegularizer_nonneg hq θ))⟩
  refine ⟨fun θ ↦ ⟨fun hOpt ↦ ?_, fun hEq ↦ hEq ▸ hZeroOpt⟩, fun hSupp ↦ absurd
    (by simp [θ₀] : (0 : Fin 1) ∈ Function.support (θ₀ 0)) (by rw [← hSupp]; simp)⟩
  have hle : proxGLObjective γ q θ ≤ 0 := (hOpt.2 0 hFeas0).trans_eq hObj0; rw [hCoord] at hle
  have ht := mul_nonneg (sub_nonneg.mpr hγ₁) (temporalPenalty_nonneg hq (θ 1 0 - θ 0 0))
  have hz {a b : ℝ} (h : γ * (temporalPenalty 0 a + temporalPenalty 0 b) ≤ 0) : a = 0 := by
    by_contra hne; rw [temporalPenalty_zero_left_of_ne_zero hne] at h
    nlinarith [temporalPenalty_nonneg le_rfl b]
  ext t i; rw [Subsingleton.elim i 0]; fin_cases t
  · change θ 0 0 = 0; exact hz (b := θ 1 0) (by linarith)
  · change θ 1 0 = 0; exact hz (b := θ 0 0) (by linarith)
/-- Verbatim objective accumulator of Algorithm 1 (`main_arXiv.tex:596,622-640`) with strict `<`. -/
noncomputable def algGreedyStrictObj {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) : ℕ :=
  let ℓExt : ℕ → ℝ := fun t ↦ if h : a ≤ t ∧ t < b ∧ t < T + 1 then ℓ ⟨t, h.2.2⟩ else 0
  let uExt : ℕ → ℝ := fun t ↦ if h : a ≤ t ∧ t < b ∧ t < T + 1 then u ⟨t, h.2.2⟩ else 0
  ((List.range' a (b + 1 - a)).foldl (fun (st : ℕ × ℝ × ℝ) t ↦
      if max (ℓExt t) st.2.1 < min (uExt t) st.2.2 then
        (st.1, max (ℓExt t) st.2.1, min (uExt t) st.2.2) else (st.1 + 1, ℓExt t, uExt t))
    (0, ℓExt (a - 1), uExt (a - 1))).1
/-- Counterexample to strict `<` in Algorithm 1 (`main_arXiv.tex:626,645`). -/
theorem counterexample_alg_greedy_strict_lt :
    ∃ ℓ u : Fin 3 → ℝ, (∀ t, ℓ t < u t) ∧ ¬ (max (ℓ 1) 0 < min (u 1) 0) ∧
      ¬ (max 0 (ℓ 1) < min 0 (u 1)) ∧ algGreedyStrictObj ℓ u 1 2 = 2 ∧
      subproblemValueF 0 ℓ u 1 2 = 0 ∧ subproblemValueF 0 ℓ u 1 2 < algGreedyStrictObj ℓ u 1 2 := by
  let ℓ : Fin 3 → ℝ := fun _ ↦ -1; let u : Fin 3 → ℝ := fun _ ↦ 1
  have hf0 : subproblemValueF 0 ℓ u 1 2 = 0 := subproblemValueF_eq_of_achieved (by omega) 0
    (isSubintervalFeasible_iff.mpr fun _ _ _ ↦ (by norm_num [ℓ, u]))
    (by rw [subproblemObjF_eq]; simp) (fun θ _ ↦ subproblemObjF_nonneg_local le_rfl 1 2 θ)
  have halg : algGreedyStrictObj ℓ u 1 2 = 2 := by
    dsimp [algGreedyStrictObj]; norm_num [List.range', ℓ, u]
  exact ⟨ℓ, u, fun _ ↦ (by norm_num [ℓ, u]), by norm_num [ℓ, u], by norm_num [ℓ, u], halg, hf0,
    by rw [hf0, halg]; norm_num⟩
/-- Counterexample to raw prefix truncation in Proposition 2 (`main_arXiv.tex:645`). -/
theorem counterexample_prop_beta1_raw_truncation :
    ∃ ℓ u θ : Fin 3 → ℝ, (∀ t, ℓ t < u t) ∧ θ = (fun _ ↦
        (Finset.univ.sup' Finset.univ_nonempty ℓ + Finset.univ.inf' Finset.univ_nonempty u) / 2) ∧
      IsIntervalFeasible ℓ u θ ∧ IsSubintervalFeasible ℓ u 0 3 θ ∧ subproblemObjF 0 0 3 θ = 0 ∧
      subproblemValueF 0 ℓ u 0 3 = 0 ∧ IsSubintervalFeasible ℓ u 0 2 θ ∧
      subproblemObjF 0 0 2 θ = 1 ∧ subproblemValueF 0 ℓ u 0 2 = 0 ∧
      subproblemValueF 0 ℓ u 0 2 < subproblemObjF 0 0 2 θ := by
  let ℓ : Fin 3 → ℝ := fun t ↦ if (t : ℕ) = 2 then 1 / 2 else -1
  let u : Fin 3 → ℝ := fun _ ↦ 1; let θ : Fin 3 → ℝ := fun _ ↦ 3 / 4
  have hsup : Finset.univ.sup' Finset.univ_nonempty ℓ = 1 / 2 := le_antisymm
    (Finset.sup'_le _ _ fun t _ ↦ (by fin_cases t <;> norm_num [ℓ]))
    (le_trans (by norm_num [ℓ]) (Finset.le_sup' ℓ (Finset.mem_univ (2 : Fin 3))))
  have hinf : Finset.univ.inf' Finset.univ_nonempty u = 1 := le_antisymm
    (le_trans (Finset.inf'_le u (Finset.mem_univ (0 : Fin 3))) (by norm_num [u]))
    (Finset.le_inf' _ _ fun _ _ ↦ (by norm_num [u]))
  have hInt : IsIntervalFeasible ℓ u θ :=
    isIntervalFeasible_iff.mpr fun t ↦ (by fin_cases t <;> norm_num [ℓ, u, θ])
  have hSub (b : ℕ) : IsSubintervalFeasible ℓ u 0 b θ :=
    isSubintervalFeasible_iff.mpr fun t _ _ ↦ (isIntervalFeasible_iff.mp hInt) t
  have hObj2 : subproblemObjF 0 0 2 θ = 1 := by
    rw [subproblemObjF_eq]; simp [θ, temporalPenalty_zero_left_of_ne_zero]
  have hVal2 : subproblemValueF 0 ℓ u 0 2 = 0 := subproblemValueF_eq_of_achieved (by omega) 0
    (isSubintervalFeasible_iff.mpr fun t _ hlt ↦ (by fin_cases t <;> simp [ℓ, u] at hlt ⊢))
    (by rw [subproblemObjF_eq]; simp) (fun φ _ ↦ subproblemObjF_nonneg_local le_rfl 0 2 φ)
  exact ⟨ℓ, u, θ, fun t ↦ (by fin_cases t <;> norm_num [ℓ, u]),
    (by ext; rw [hsup, hinf]; norm_num [θ]), hInt, hSub 3, by rw [subproblemObjF_eq]; simp [θ],
    subproblemValueF_eq_of_achieved le_rfl θ (hSub 3) (by rw [subproblemObjF_eq]; simp [θ])
      (fun φ _ ↦ subproblemObjF_nonneg_local le_rfl 0 3 φ), hSub 2, hObj2, hVal2, by linarith⟩
/-- Counterexample to Lemma 6 (`main_arXiv.tex:668-670`). -/
theorem counterexample_lem_interpolation_left_endpoint :
    ∃ ℓ u : Fin 4 → ℝ, (∀ t, ℓ t < u t) ∧ (∃ θ₀, IsSubintervalFeasible ℓ u 1 3 θ₀ ∧
        subproblemObjF 2 1 3 θ₀ = 27 / 2) ∧ subproblemValueF 2 ℓ u 1 3 = 27 / 2 ∧
      ∀ θ, IsSubintervalFeasible ℓ u 1 3 θ → subproblemObjF 2 1 3 θ ≤ subproblemValueF 2 ℓ u 1 3 →
        θ 1 = 3 / 2 ∧ θ 2 = 3 ∧ ¬ (θ 1 = θ 2 ∨ θ 1 = ℓ 1 ∨ θ 1 = u 1) := by
  let ℓ : Fin 4 → ℝ := fun t ↦ if (t : ℕ) = 2 then 3 else -10; let u : Fin 4 → ℝ := fun _ ↦ 10
  let θ₀ : Fin 4 → ℝ := fun t ↦ if (t : ℕ) = 1 then 3 / 2 else if (t : ℕ) = 2 then 3 else 0
  have hObj (θ : Fin 4 → ℝ) : subproblemObjF 2 1 3 θ = (θ 2 - θ 1) ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 := by
    have hf : (Finset.univ.filter fun s : Fin 3 ↦ 1 ≤ (s : ℕ) ∧ (s : ℕ) + 1 < 3) = {1} := by decide
    rw [subproblemObjF_eq]; simp only [show 1 < 3 ∧ 3 ≤ 4 by omega, hf, Finset.sum_singleton,
      Nat.zero_lt_one, ↓reduceIte, show 3 < 4 by omega, temporalPenalty_of_pos zero_lt_two,
      rpow_two, sq_abs]; rfl
  have h2 (θ : Fin 4 → ℝ) (hθ : IsSubintervalFeasible ℓ u 1 3 θ) : 3 ≤ θ 2 :=
    (by simpa [ℓ] using ((isSubintervalFeasible_iff.mp hθ) 2 (by decide) (by decide)).1)
  have hFeas : IsSubintervalFeasible ℓ u 1 3 θ₀ :=
    isSubintervalFeasible_iff.mpr fun t _ _ ↦ (by fin_cases t <;> norm_num [ℓ, u, θ₀])
  have hVal : subproblemValueF 2 ℓ u 1 3 = 27 / 2 := subproblemValueF_eq_of_achieved (by omega) θ₀
    hFeas (by rw [hObj]; norm_num [θ₀]) fun θ hθ ↦
      (by rw [hObj]; nlinarith [h2 θ hθ, sq_nonneg (θ 1 - θ 2 / 2), sq_nonneg (θ 2 - 3)])
  refine ⟨ℓ, u, fun t ↦ (by fin_cases t <;> norm_num [ℓ, u]), ⟨θ₀, hFeas, by
      rw [hObj]; norm_num [θ₀]⟩, hVal, fun θ hθ hle ↦ ?_⟩; rw [hObj, hVal] at hle
  have heq2 : θ 2 = 3 := (by nlinarith [h2 θ hθ, sq_nonneg (θ 1 - θ 2 / 2), sq_nonneg (θ 2 - 3)])
  have heq1 : θ 1 = 3 / 2 := (by nlinarith [sq_nonneg (θ 1 - 3 / 2), heq2])
  exact ⟨heq1, heq2, by norm_num [heq1, heq2, ℓ, u]⟩
/-- Counterexample to omitting $c'$ in Proposition 3 (`main_arXiv.tex:744`). -/
theorem counterexample_lem_back_dev_missing_prefactor :
    let P : Measure (Fin 2 → Fin 2) := (1 / 4 : ℝ≥0∞) • Measure.count; let g : Fin 2 → ℝ := ![2, -2]
    let ϕ (ω : Fin 2 → Fin 2) (i : Fin 2) := g (ω i); let μ₀ := meanParam P ϕ; let v : ℝ := 1
    let μHat : (Fin 2 → Fin 2) → Fin 2 → ℝ := fun ω ↦ empiricalMean ϕ (fun _ : Fin 1 ↦ ω)
    let c : ℝ := 2 * log 2; let c' : ℝ := 4; let L : ℝ := 1; let α : ℝ := 1; let τ : ℝ := 1
    IsProbabilityMeasure P ∧ (∀ ω, expFamilyDensity ϕ (fun _ ↦ log 4) 0 ω = 1 / 4) ∧ μ₀ = 0 ∧
    HasExpTailBound P 1 μHat μ₀ c c' v ∧ IsLocallyLipschitzBackMap univ μ₀ L α id ∧
    (1 + τ) / (c * min (v ^ 2) (α ^ 2)) * log (Fintype.card (Fin 2)) ≤ (1 : ℝ) ∧
    P.real {ω | ‖(0 : Fin 2 → ℝ) - id (μHat ω)‖ ≤ backwardApproxBias 0 id μ₀ +
        sqrt (((1 + τ) * L ^ 2 / c) * (log (Fintype.card (Fin 2)) / (1 : ℝ)))} <
      1 - (Fintype.card (Fin 2) : ℝ) ^ (-τ) := by
  intro P g ϕ μ₀ v μHat c c' L α τ; have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hP : P = unifMeasure _ := by simp [P, unifMeasure, Fintype.card_pi, Fintype.card_fin]
  let instP : IsProbabilityMeasure P := hP ▸ inferInstance
  have hMean : μ₀ = 0 := funext fun i ↦
    (by simpa [μ₀, meanParam_apply, ϕ, hP, g] using rademacher_coord_mean_zero 2 2 i)
  have hthr : backwardApproxBias 0 id μ₀ +
      sqrt (((1 + τ) * L ^ 2 / c) * (log (Fintype.card (Fin 2)) / (1 : ℝ))) = 1 := by
    rw [backwardApproxBias_def, hMean]; simp only [id_eq, sub_self, norm_zero, zero_add,
      Fintype.card_fin, Nat.cast_ofNat, τ, L, c]
    rw [show ((1 + (1 : ℝ)) * 1 ^ 2 / (2 * log 2)) * (log 2 / 1) = 1 by
      field_simp [hlog2.ne']; ring, sqrt_one]
  have hev : {ω : Fin 2 → Fin 2 | ‖(0 : Fin 2 → ℝ) - id (μHat ω)‖ ≤ 1} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      have h0 := (norm_le_pi_norm (μHat ω) 0).trans (by simpa using hω)
      simp only [Real.norm_eq_abs, μHat, empiricalMean_apply, Fin.sum_univ_one, Nat.cast_one,
        inv_one] at h0; generalize h : ω 0 = u; fin_cases u <;> simp [ϕ, g, h] at h0
  refine ⟨instP, fun ω ↦ (by
      rw [expFamilyDensity_def]; simp [exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]),
    hMean, ?_, isLocallyLipschitzBackMap_iff.mpr ⟨by norm_num [L], by norm_num [α],
      fun _ _ _ _ _ _ ↦ (by simp [L])⟩, (by
      simp only [Fintype.card_fin, Nat.cast_ofNat, τ, v, α, c]; field_simp [hlog2.ne']; norm_num),
    ?_⟩
  · rw [hMean]; refine prob_hasExpTailBound_of_one_le (by positivity) (by norm_num [c']) ?_ μHat
    dsimp [c, c']; rw [show -(2 * log 2) = -(((2 : ℕ) : ℝ) * log 2) by norm_num, exp_neg,
      exp_nat_mul, exp_log zero_lt_two]; norm_num
  · rw [hthr, hev, measureReal_empty]; norm_num [Fintype.card_fin, τ, rpow_neg_one]
/-- Counterexample to Lemma 7 (`main_arXiv.tex:771`) with uninverted diagonal variance. -/
theorem counterexample_l_Sigma_uninverted_variance :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1; let P := multivariateGaussian 0 S
    let X : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    S.PosDef ∧ iIndepFun X P ∧ (∀ s : Fin 1, HasLaw (X s) (multivariateGaussian 0 S) P) ∧
    gmrfMaxDiag S = 1 ∧ 4 * exp (-(3200 * gmrfMaxDiag S ^ 2) * (1 : ℝ) * (1 / 2) ^ 2) <
      P.real {ω | 1 / 2 ≤ |Function.uncurry (gmrfSampleCov (fun s ↦ X s ω)) (0, 0) -
        Function.uncurry S (0, 0)|} ∧
    ¬ HasExpTailBound P 1 (fun ω ↦ Function.uncurry (gmrfSampleCov (fun s ↦ X s ω)))
        (Function.uncurry S) (3200 * gmrfMaxDiag S ^ 2) 4 (40 * gmrfMaxDiag S) := by
  intro S P X; have hPos : S.PosDef := Matrix.PosDef.one
  have hMax : gmrfMaxDiag S = 1 := gmrfMaxDiag_def S ▸ le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ (by fin_cases i; simp [S]))
    (le_trans (by simp [S]) (Finset.le_sup' (fun i : Fin 1 ↦ S i i) (Finset.mem_univ 0)))
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
    hPos.posSemidef (i := (0 : Fin 1))
  let Ev : Set (EuclideanSpace ℝ (Fin 1)) := {ω | 1 / 2 ≤
    |Function.uncurry (gmrfSampleCov (fun s ↦ X s ω)) (0, 0) - Function.uncurry S (0, 0)|}
  have hsub : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Ev := by
    intro ω hω; simp only [mem_preimage, mem_Icc] at hω; simp only [Ev, mem_ofPred_eq, uncurry_mat,
      gmrfSampleCov_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, X, S,
      Matrix.one_apply_eq]; rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; nlinarith
  have hp_ge : (7 / 24 : ℝ) ≤ P.real Ev := by
    have hg : (7 / 24 : ℝ) ≤ (gaussianReal 0 1).real (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      linarith [gaussianReal_Icc_lower (v := 1) one_ne_zero (a := -1 / 2) (b := 1 / 2) (S := 3)
        (R := 1 / 8) (by norm_num) (by norm_num) (by norm_num; linarith [Real.pi_lt_four])
        (by norm_num) (fun x hx ↦ (by norm_num; nlinarith [hx.1, hx.2]))]
    refine (hg.trans_eq ?_).trans (measureReal_mono hsub (measure_ne_top P _))
    rw [measureReal_def, measureReal_def, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
      show (S 0 0).toNNReal = (1 : ℝ≥0) by ext; simp [S], PiLp.zero_apply]
  have hexp_lt : 4 * exp (-(3200 * gmrfMaxDiag S ^ 2) * (1 : ℝ) * (1 / 2) ^ 2) < 7 / 24 := by
    rw [hMax, show (-(3200 * (1 : ℝ) ^ 2) * 1 * (1 / 2) ^ 2 : ℝ) = -800 by norm_num, exp_neg]
    linarith [show (exp 800)⁻¹ ≤ 1 / 801 from
      one_div (801 : ℝ) ▸ inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (800 : ℝ)])]
  refine ⟨hPos, iIndepFun_fin_one X, fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩, hMax,
    hexp_lt.trans_le hp_ge, fun hTail ↦ ?_⟩
  have htb := (hasExpTailBound_iff.mp hTail).2.2.2 (0, 0) (1 / 2) (by norm_num) (by norm_num [hMax])
  push_cast at htb; linarith [hexp_lt.trans_le hp_ge]
/-- Counterexample to Lemma 8 (`main_arXiv.tex:802`) without the $\nu$ upper bound. -/
theorem counterexample_lem_error_lip_missing_nu_bound :
    ∃ Θ S : Matrix (Fin 3) (Fin 3) ℝ,
      let κ₁ : ℝ := 19; let κ₂ : ℝ := 1 / 19; let κ₃ : ℝ := 15; let s : ℝ := 3; let r : ℝ := 0
      let ν : ℝ := 9999 / 10000; 0 < ν ∧ HasGMRFBoundedNorm κ₁ κ₂ κ₃ Θ S ∧ IsWeaklySparse s r S ∧
      IsUnit (matrixSoftThreshold ν S) ∧
      (2 * κ₁ / κ₂) * ν < ‖Function.uncurry (Θ - gmrfApproxBackward ν S)‖ := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 1 then 15 else 6 / 5) else if (i : ℕ) + j = 2 then 1 else 4
  let Θ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 1 then 11 / 5 else 10) else if (i : ℕ) + j = 2 then 5 else -4
  let ν : ℝ := 9999 / 10000; let a : ℝ := 6 / 5; let b : ℝ := 4 - ν; let c : ℝ := 1 - ν
  let d : ℝ := 15; let Δ₂ : ℝ := d * (a + c) - 2 * b ^ 2
  have hmul : Θ * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Θ, S, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hop : ‖Θ‖ ≤ 19 := linfty_opNorm_le (by norm_num) fun i ↦
    (by fin_cases i <;> simp [Fin.sum_univ_three, Θ] <;> norm_num)
  let BInv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 1 then (a + c) / Δ₂ else ((d / Δ₂) + (1 / (a - c))) / 2)
    else if (i : ℕ) + j = 2 then ((d / Δ₂) - (1 / (a - c))) / 2 else -b / Δ₂
  obtain ⟨hUnit, hInv⟩ := isUnit_and_inv_of_mul_eq_one (M := matrixSoftThreshold ν S) (B := BInv)
    (by have h4 : softThreshold ν 4 = b := softThreshold_of_ge (by norm_num [ν]) (by norm_num [ν])
        have h1 : softThreshold ν 1 = c := softThreshold_of_ge (by norm_num [ν]) (by norm_num [ν])
        ext i j; fin_cases i <;> fin_cases j <;> simp [BInv, matrixSoftThreshold_apply, S,
          Matrix.mul_apply, Fin.sum_univ_three, h4, h1, a, b, c, d, Δ₂, ν] <;> norm_num)
  have h11 : (2 * (19 : ℝ) / (1 / 19)) * ν <
      |Function.uncurry (Θ - gmrfApproxBackward ν S) (1, 1)| := by
    rw [gmrfApproxBackward_def, hInv]; simp [Θ, BInv, a, b, c, d, Δ₂, ν]; norm_num
  refine ⟨Θ, S, by norm_num [ν], hasGMRFBoundedNorm_iff.mpr ⟨Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [Θ],
        fun x hx ↦ ?_⟩, (Matrix.inv_eq_right_inv hmul).symm, by norm_num, by norm_num,
      by norm_num, by norm_num, hop, fun w ↦ ?_, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
        fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> simp [S] <;> norm_num⟩,
    isWeaklySparse_iff.mpr ⟨by norm_num, le_rfl, zero_lt_one, fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_three, S, temporalPenalty_zero_left_of_ne_zero] <;>
        norm_num⟩, hUnit, h11.trans_le ((Real.norm_eq_abs _).symm.trans_le
          (norm_le_pi_norm _ ((1 : Fin 3), (1 : Fin 3))))⟩
  · rw [show star x ⬝ᵥ (Θ *ᵥ x) = (5 / 2) * (x 0 - x 2) ^ 2 +
        (15 / 2) * (x 0 + x 2 - (8 / 15) * x 1) ^ 2 + (1 / 15) * (x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Θ]; ring]; by_contra hle
    have s1 := sq_nonneg (x 0 - x 2); have s2 := sq_nonneg (x 0 + x 2 - (8 / 15) * x 1)
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
    have hxz1 : x 0 - x 2 = 0 := (by nlinarith); have hxz2 : x 0 + x 2 = 0 := (by nlinarith)
    exact hx (funext fun i ↦ (by fin_cases i <;> simp <;> linarith))
  · have hle := (Matrix.linfty_opNorm_mulVec Θ (S *ᵥ w)).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at hle; linarith
/-- Counterexample to Lemma 9 (`main_arXiv.tex:811`) without $1 \le s \nu^{-r}$. -/
theorem counterexample_lem_yang_small_diag :
    ∃ S₀ S : Matrix (Fin 1) (Fin 1) ℝ,
      let s : ℝ := 1 / 100; let r : ℝ := 1 / 2; let ν : ℝ := 1; let α : ℝ := 1 / 2
      S₀.PosDef ∧ S.PosDef ∧ IsWeaklySparse s r S₀ ∧ 0 < ν ∧ 0 < α ∧ α ≤ ν / 2 ∧
      ‖Function.uncurry (S - S₀)‖ ≤ α ∧
      5 * s * ν ^ (1 - r) + 3 * s * ν ^ (-r) * α < ‖matrixSoftThreshold ν S - S₀‖ := by
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10000 : ℝ) • 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10000 + 1 / 2 : ℝ) • 1
  refine ⟨S₀, S, Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10000),
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10000 + 1 / 2),
    isWeaklySparse_iff.mpr ⟨by norm_num, by norm_num, by norm_num, fun i ↦ by
      rw [Subsingleton.elim i 0, Fin.sum_univ_one, show S₀ 0 0 = 1 / 10000 by simp [S₀],
        temporalPenalty_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num),
        show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
      norm_num⟩, zero_lt_one, by norm_num, by norm_num,
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨i, j⟩ ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [S, S₀],
    by rw [show ‖matrixSoftThreshold 1 S - S₀‖ = 1 / 2 by
      rw [Matrix.linfty_opNorm_def]
      simp [Finset.univ_unique, matrixSoftThreshold_apply, S, S₀, nnNorm, norm_eq_abs]]; norm_num⟩
/-- Counterexample to the verbatim constants in Lemma 10 (`main_arXiv.tex:853,862`). -/
theorem counterexample_lem_bound_gmrf_constants :
    let S : Matrix (Fin 2) (Fin 2) ℝ := (100 : ℝ) • 1; let P := multivariateGaussian 0 S
    let Θ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    let Sh (ω : EuclideanSpace ℝ (Fin 2)) := gmrfSampleCov (fun k ↦ X k ω)
    let Ng : ℝ := (4 * (1 : ℝ) / (100 * 1)) ^ (2 / (1 - (0 : ℝ)))
    let Eg : ℝ := (10 * (1 : ℝ) + 2 * (100 : ℝ)⁻¹) / (5 * 1 ^ 2)
    let ν : ℝ := sqrt (log (Fintype.card (Fin 2)) / (1 : ℝ))
    2 ≤ Fintype.card (Fin 2) ∧ HasGMRFBoundedNorm 1 1 100 Θ S ∧ IsWeaklySparse 1 0 S ∧
    iIndepFun X P ∧ (∀ k : Fin 1, HasLaw (X k) (multivariateGaussian 0 S) P) ∧
    Ng * log (Fintype.card (Fin 2)) ≤ (1 : ℝ) ∧
    (∃ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A ∧
      4 * (Fintype.card (Fin 2) : ℝ) ^ (-15 : ℝ) < P.real A ∧
      ∀ ω ∈ A, IsUnit (matrixSoftThreshold ν (Sh ω)) ∧
        Eg * ν < ‖Function.uncurry (Θ - gmrfApproxBackward ν (Sh ω))‖) ∧
    P.real {ω | ‖Function.uncurry (Θ - gmrfApproxBackward ν (Sh ω))‖ ≤ Eg * ν} <
      1 - 4 * (Fintype.card (Fin 2) : ℝ) ^ (-15 : ℝ) := by
  intro S P Θ X Sh Ng Eg ν; have hlog2 := log_two_bounds
  have hPosS : S.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 100)
  have hmul : Θ * S = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Θ, S, Matrix.mul_apply]
  let I : Set ℝ := Icc (1 / 10 : ℝ) (1 / 2)
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' I) ∩ ((fun x ↦ x 1) ⁻¹' I)
  have hMeasA : MeasurableSet A := ((EuclideanSpace.proj 0).continuous.measurable
    measurableSet_Icc).inter ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Icc)
  have hPA_gt : 4 * (Fintype.card (Fin 2) : ℝ) ^ (-15 : ℝ) < P.real A := by
    have hind : IndepFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (fun x ↦ x 1) P :=
      (indepFun_eval_multivariateGaussian_iff_cov_eq_zero 0 hPosS.posSemidef 0 1).mpr (by simp [S])
    have hmp (i : Fin 2) := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) hPosS.posSemidef (i := i)
    have h1d : (19 / 1450 : ℝ) ≤ (gaussianReal 0 100).real I := by
      linarith [gaussianReal_Icc_lower (v := 100) (by norm_num) (a := 1 / 10) (b := 1 / 2) (S := 29)
        (R := 1 / 20) (by norm_num) (by norm_num) (by norm_num; linarith [Real.pi_lt_four])
        (by norm_num) (fun x hx ↦ (by norm_num; nlinarith [hx.1, hx.2]))]
    rw [show P.real A = ((gaussianReal 0 100).real I) ^ 2 by
        rw [measureReal_def, show A = _ from rfl, (indepFun_iff_measure_inter_preimage_eq_mul.mp
          hind) I I measurableSet_Icc measurableSet_Icc, ENNReal.toReal_mul,
          (hmp 0).measure_preimage measurableSet_Icc.nullMeasurableSet,
          (hmp 1).measure_preimage measurableSet_Icc.nullMeasurableSet,
        show (S 0 0).toNNReal = 100 by ext; simp [S], show (S 1 1).toNNReal = 100 by ext; simp [S]]
        simp [measureReal_def, sq, I],
      show 4 * (Fintype.card (Fin 2) : ℝ) ^ (-15 : ℝ) = 1 / 8192 by
        simp only [Fintype.card_fin, Nat.cast_ofNat]; rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by
          norm_num, rpow_neg zero_le_two, rpow_natCast]; norm_num]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 1450) h1d 2,
      show (1 / 8192 : ℝ) < (19 / 1450 : ℝ) ^ 2 by norm_num]
  have hν : 1 / 4 < ν ∧ ν < 1 := by
    simp only [ν, Fintype.card_fin, Nat.cast_ofNat, div_one]
    exact ⟨sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4) ▸ sqrt_lt_sqrt (by norm_num) (by linarith),
      sqrt_one ▸ sqrt_lt_sqrt (by linarith) hlog2.2⟩
  have hOnA (ω : EuclideanSpace ℝ (Fin 2)) (hω : ω ∈ A) : IsUnit (matrixSoftThreshold ν (Sh ω)) ∧
      Eg * ν < ‖Function.uncurry (Θ - gmrfApproxBackward ν (Sh ω))‖ := by
    rcases hω with ⟨hω0, hω1⟩; simp only [mem_preimage, I, mem_Icc] at hω0 hω1
    let MInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ (ω i * ω i)⁻¹
    have hp : |ω 0 * ω 1| ≤ ν := (by rw [abs_of_pos (by nlinarith)]; nlinarith [hν.1])
    have hne (i : Fin 2) : ω i * ω i ≠ 0 := by fin_cases i <;> dsimp at * <;> nlinarith
    have hST : matrixSoftThreshold ν (Sh ω) = Matrix.diagonal fun i ↦ ω i * ω i := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sh, Matrix.diagonal, matrixSoftThreshold_apply,
        gmrfSampleCov_apply, X, softThreshold_of_abs_le hp,
        softThreshold_of_abs_le (mul_comm (ω 1) (ω 0) ▸ hp)]
    obtain ⟨hUnit, hInv⟩ := isUnit_and_inv_of_mul_eq_one (M := matrixSoftThreshold ν (Sh ω))
      (B := MInv) (by
        rw [hST, Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
        · subst h; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact mul_inv_cancel₀ (hne i)
        · simp [Matrix.diagonal, h])
    have h00 : Eg * ν < |Function.uncurry (Θ - gmrfApproxBackward ν (Sh ω)) (0, 0)| := by
      rw [gmrfApproxBackward_def, hInv, uncurry_mat, Matrix.sub_apply]
      have hinv4 : (4 : ℝ) ≤ (ω 0 * ω 0)⁻¹ :=
        (by norm_num : (4 : ℝ) = (1 / 4 : ℝ)⁻¹).trans_le (inv_anti₀ (by nlinarith) (by nlinarith))
      have hEg_lt : Eg * ν < 3 := (by rw [show Eg = 501 / 250 by norm_num [Eg]]; linarith [hν.2])
      rw [show Θ 0 0 - MInv 0 0 = 1 / 100 - (ω 0 * ω 0)⁻¹ by simp [Θ, MInv], abs_sub_comm,
        abs_of_nonneg (by linarith)]; linarith
    exact ⟨hUnit, h00.trans_le ((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm _ ((0 : Fin 2), (0 : Fin 2))))⟩
  have hPG_le : P.real {ω | ‖Function.uncurry (Θ - gmrfApproxBackward ν (Sh ω))‖ ≤ Eg * ν} ≤
      1 - P.real A := (measureReal_mono (show _ ⊆ Aᶜ from fun ω hωG hωA ↦
    not_lt_of_ge hωG (hOnA ω hωA).2) (measure_ne_top P _)).trans_eq
    (by rw [measureReal_compl₀ hMeasA.nullMeasurableSet, probReal_univ])
  refine ⟨by decide, hasGMRFBoundedNorm_iff.mpr ⟨Matrix.PosDef.one.smul (by norm_num),
      (Matrix.inv_eq_right_inv hmul).symm, le_rfl, zero_lt_one, le_rfl, by norm_num,
      linfty_opNorm_le zero_le_one fun i ↦ by
        fin_cases i <;> simp [Fin.sum_univ_two, Θ] <;> norm_num, fun w ↦ by
        simp only [S, Matrix.smul_mulVec, Matrix.one_mulVec, norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by norm_num)]; linarith [norm_nonneg w],
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨i, j⟩ ↦ by
        fin_cases i <;> fin_cases j <;> simp [S]⟩,
    isWeaklySparse_iff.mpr ⟨zero_le_one, le_rfl, zero_lt_one, fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_two, S, temporalPenalty_zero_left_of_ne_zero]⟩,
    iIndepFun_fin_one X, fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩, ?_,
    ⟨A, hMeasA, hPA_gt, hOnA⟩, lt_of_le_of_lt hPG_le (by linarith)⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat, Ng]; rw [show ((4 * (1 : ℝ) / (100 * 1)) ^
    (2 / (1 - (0 : ℝ))) : ℝ) = 1 / 625 by norm_num]; linarith [hlog2.2]
/-- Counterexamples to Lemma 14 (`main_arXiv.tex:1048`). -/
theorem counterexample_lem_ker_exp_verbatim :
    (let K : ℝ → ℝ := fun _ ↦ 1 / 2; let μ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
     let Γ₀ : ℝ := 1; let Γ₁ : ℝ := 0; let Γ₂ : ℝ := 0; let Kl : ℝ := 1 / 2; let Ku : ℝ := 1 / 2
     let K₁ : ℝ := 0; let K₂ : ℝ := 0; let T : ℕ := 4; let h : ℝ := 1 / 4
     ContDiff ℝ ⊤ K ∧ ContDiff ℝ ⊤ μ ∧ (∀ u : ℝ, 0 ≤ K u ∧ K (-u) = K u) ∧
     (∫ u in (-1 : ℝ)..1, K u) = 1 ∧ (∀ h' : ℝ, 0 < h' → h' ≤ 1 → ∀ x : ℝ, -h' ≤ x → x ≤ h' →
       0 < Kl ∧ Kl ≤ K (x / h') ∧ K (x / h') ≤ Ku ∧
         |deriv K (x / h')| ≤ K₁ * h'⁻¹ ∧ |deriv (deriv K) (x / h')| ≤ K₂ * (h' ^ 2)⁻¹) ∧
     (∀ x ∈ Icc (0 : ℝ) 1, ‖μ x‖ ≤ Γ₀ ∧ ‖deriv μ x‖ ≤ Γ₁ ∧ ‖deriv (deriv μ) x‖ ≤ Γ₂) ∧
     (Γ₂ / 4) * h ^ 2 + Γ₁ * h + (Γ₂ * Ku / (24 * (T : ℝ) ^ 2)) * h⁻¹ +
       (Γ₁ * K₁ / (12 * (T : ℝ) ^ 2)) * (h ^ 3)⁻¹ +
       (Γ₀ * K₂ / (24 * (T : ℝ) ^ 2)) * (h ^ 5)⁻¹ = 0 ∧
     ‖μ (0 / (T : ℝ)) - ∑ s : Fin (T + 1),
       ((1 / ((T : ℝ) * h)) * K (((s : ℝ) - 0) / ((T : ℝ) * h))) • μ ((s : ℝ) / (T : ℝ))‖ = 3 / 2) ∧
    ∀ K : ℝ → ℝ, (∀ a b : ℝ, IntervalIntegrable K volume a b) → (∀ u : ℝ, K (-u) = K u) →
      (∀ u : ℝ, 1 < |u| → K u = 0) → (∫ u in (-1 : ℝ)..1, K u) = 1 → ∀ h : ℝ, 0 < h → h ≤ 1 →
        |(1 : ℝ) - ∫ x in (0 : ℝ)..1, (1 / h) * K (x / h) * 1| = 1 / 2 := by
  refine ⟨?_, fun K hInt hSymm hSupp hNorm h hh₀ hh₁ ↦ ?_⟩
  · dsimp only; refine ⟨contDiff_const, contDiff_const, fun _ ↦ ⟨by norm_num, rfl⟩, by norm_num,
      fun _ _ _ _ _ _ ↦ ⟨by norm_num, le_rfl, le_rfl, by simp, by simp⟩, fun _ _ ↦ ?_,
      by norm_num, ?_⟩
    · rw [show deriv (fun _ : ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ))) = 0 by ext y i; simp]
      exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ (by norm_num), by simp, by simp⟩
    · refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
        (le_trans (by norm_num [Fin.sum_univ_five]) (norm_le_pi_norm _ (0 : Fin 1)))
      fin_cases i; norm_num [Fin.sum_univ_five]
  · have hchg : (∫ x in (0 : ℝ)..1, (1 / h) * K (x / h) * 1) = ∫ u in (0 : ℝ)..(1 / h), K u := by
      simp only [mul_one, one_div, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.inv_mul_integral_comp_div, zero_div, one_div]
    rw [hchg, ← intervalIntegral.integral_add_adjacent_intervals (hInt 0 1) (hInt 1 (1 / h)),
      show (∫ u in (1 : ℝ)..(1 / h), K u) = 0 by
        rw [intervalIntegral.integral_of_le (one_le_one_div hh₀ hh₁)]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
          hSupp u ((mem_Ioc.mp hu).1.trans_le (le_abs_self u)), add_zero,
      show (∫ u in (0 : ℝ)..1, K u) = 1 / 2 by
        have hneg : (∫ u in (-1 : ℝ)..0, K u) = ∫ u in (0 : ℝ)..1, K u := (by
          simpa [hSymm] using (intervalIntegral.integral_comp_neg (f := K) (a := 0) (b := 1)).symm)
        linarith [hNorm, hneg, intervalIntegral.integral_add_adjacent_intervals (hInt (-1) 0)
          (hInt 0 1)]]; norm_num
/-- Counterexample to Lemma 15 (`main_arXiv.tex:1080`) under Assumption 1 (`HasExpTailBound`). -/
theorem counterexample_lem_ker_dev_heavy_tail :
    let P : Measure (Fin 3 → Fin 2) := (1 / 8 : ℝ≥0∞) • Measure.count; let μ : ℝ → Fin 2 → ℝ := 0
    let X : Fin 3 → (Fin 3 → Fin 2) → Fin 2 := fun s ω ↦ ω s; let g : Fin 2 → ℝ := ![100, -100]
    let ϕ : Fin 2 → Fin 2 → ℝ := fun u _ ↦ g u; let K := indicator (Icc (-1 : ℝ) 1) (fun _ ↦ 1 / 2)
    let Kl : ℝ := 1 / 2; let Ku : ℝ := 1 / 2; let c : ℝ := log 2 / 2; let c' : ℝ := 3 / 2
    let v : ℝ := 1; let h : ℝ := 1 / 2; let τ : ℝ := 1
    let μHat : (Fin 3 → Fin 2) → Fin 2 → ℝ := fun ω ↦
      ∑ s : Fin 3, ((1 / ((2 : ℝ) * h)) * K (((s : ℝ) - 1) / ((2 : ℝ) * h))) • ϕ (X s ω)
    let μBar : Fin 2 → ℝ := fun i ↦ ∫ ω, μHat ω i ∂P
    IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∫ u in (-1 : ℝ)..1, K u) = 1 ∧
    (∀ h' : ℝ, 0 < h' → h' ≤ 1 → ∀ x : ℝ, -h' ≤ x → x ≤ h' →
      0 < Kl ∧ Kl ≤ K (x / h') ∧ K (x / h') ≤ Ku ∧ derivWithin K (Icc (-1 : ℝ) 1) (x / h') = 0) ∧
    (∀ s : Fin 3, meanParam (P.map (X s)) ϕ = μ ((s : ℝ) / 2)) ∧
    (∀ s : Fin 3, HasExpTailBound P 1 (fun ω ↦ ϕ (X s ω)) (μ ((s : ℝ) / 2)) c c' v) ∧
    (τ + 1) * (Ku / Kl) ^ (4 : ℕ) * log (Fintype.card (Fin 2)) ≤ (2 : ℝ) ∧
    P.real {ω | ‖μHat ω - μBar‖ ≤
      sqrt (((τ + 1) * Ku ^ 2 * log (Fintype.card (Fin 2))) / (c * (2 : ℝ) * h ^ 2))} <
      1 - c' * (Fintype.card (Fin 2) : ℝ) ^ (-τ) := by
  intro P μ X g ϕ K Kl Ku c c' v h τ μHat μBar
  have hP : P = unifMeasure _ := by simp [P, unifMeasure, Fintype.card_pi, Fintype.card_fin]
  let instP : IsProbabilityMeasure P := hP ▸ inferInstance
  have hP_pi : P = Measure.pi fun _ ↦ unifMeasure (Fin 2) := hP.trans (unifMeasure_pi_fin2 3)
  have hlog2 := log_two_bounds; have hc_pos : 0 < log 2 := log_pos one_lt_two
  have hKerEq (ω : Fin 3 → Fin 2) (i : Fin 2) :
      μHat ω i = (1 / 2 : ℝ) * ∑ s : Fin 3, g (ω s) := by
    have hw (s : Fin 3) : (1 / ((2 : ℝ) * h)) * K (((s : ℝ) - 1) / ((2 : ℝ) * h)) = 1 / 2 := by
      have hm : ((s : ℝ) - 1) / ((2 : ℝ) * h) ∈ Icc (-1 : ℝ) 1 := (by fin_cases s <;> norm_num [h])
      rw [show K (((s : ℝ) - 1) / ((2 : ℝ) * h)) = 1 / 2 from indicator_of_mem hm _]; norm_num [h]
    simp only [μHat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw, ϕ, X, ← Finset.mul_sum]
  have hKerMean : μBar = 0 := funext fun i ↦ by
    simp_rw [μBar, Pi.zero_apply, hKerEq _ i]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    simp_rw [g, hP, rademacher_coord_mean_zero 3 100]; simp
  have hthr : sqrt (((τ + 1) * Ku ^ 2 * log (Fintype.card (Fin 2))) /
      (c * (2 : ℝ) * h ^ 2)) ≤ 2 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, τ, Ku, c, h]
    rw [show ((1 + 1) * (1 / 2 : ℝ) ^ 2 * log 2) / ((log 2 / 2) * 2 * (1 / 2) ^ 2) = 2 by
      field_simp [hc_pos.ne']; ring]; exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hev : {ω | ‖μHat ω - μBar‖ ≤
      sqrt (((τ + 1) * Ku ^ 2 * log (Fintype.card (Fin 2))) / (c * (2 : ℝ) * h ^ 2))} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      have hle := ((norm_le_pi_norm (μHat ω - μBar) 0).trans hω).trans hthr
      rw [Pi.sub_apply, hKerMean, Pi.zero_apply, sub_zero, Real.norm_eq_abs, hKerEq] at hle
      generalize h0' : ω 0 = u₀; generalize h1' : ω 1 = u₁; generalize h2' : ω 2 = u₂
      fin_cases u₀ <;> fin_cases u₁ <;> fin_cases u₂ <;>
        norm_num [Fin.sum_univ_three, g, h0', h1', h2'] at hle
  refine ⟨instP, hP_pi ▸ iIndepFun_pi fun _ ↦ aemeasurable_id, ?_, fun h' hh' _ x hx₁ hx₂ ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_,
    (by simp only [Fintype.card_fin, Nat.cast_ofNat, τ, Ku, Kl]; linarith [hlog2.2]), ?_⟩
  · rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_fun measurableSet_Ioc
      (fun _ hu ↦ indicator_of_mem (Ioc_subset_Icc_self hu) _)]; norm_num [Real.volume_Ioc]
  · have hm : x / h' ∈ Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hh').mpr (by linarith), (div_le_iff₀ hh').mpr (by linarith)⟩
    have hv : K (x / h') = 1 / 2 := indicator_of_mem hm _
    exact ⟨by norm_num [Kl], hv.symm.le, hv.le, ((hasDerivWithinAt_const _ _ _).congr
      (fun _ hy ↦ indicator_of_mem hy _) hv).derivWithin (uniqueDiffOn_Icc (by norm_num) _ hm)⟩
  · have hmp := MeasureTheory.measurePreserving_eval (μ := fun _ : Fin 3 ↦ unifMeasure (Fin 2)) s
    rw [hP_pi, show X s = Function.eval s from rfl, hmp.map_eq]; ext i
    simpa [meanParam_apply, μ, ϕ, g] using rademacher_mean_zero 100
  · rw [show μ ((s : ℝ) / 2) = 0 from rfl]
    refine prob_hasExpTailBound_of_one_le (by positivity) (by norm_num [c']) ?_ (fun ω ↦ ϕ (X s ω))
    have hsq : 1 ≤ (c' * exp (-c)) ^ 2 := by
      dsimp [c, c']; rw [mul_pow, ← exp_nat_mul, show ((2 : ℕ) : ℝ) * -(log 2 / 2) = -log 2 by
        push_cast; ring, exp_neg, exp_log zero_lt_two]; norm_num
    by_contra! hlt
    have hpos : 0 < c' * exp (-c) := by positivity
    nlinarith
  · rw [hev, measureReal_empty]; norm_num [Fintype.card_fin, c', τ, rpow_neg_one]

private noncomputable def halfBiasDMRFParam : DMRFIndex (Fin 2) Bool → ℝ
  | Sum.inl _ => -2 * log 2
  | Sum.inr _ => 0

private lemma dmrfMeasure_halfBiasDMRFParam :
    dmrfMeasure halfBiasDMRFParam = dmrfMeasure uniformDMRFParam := by
  have hsum_unif (x : Fin 2 → Bool) :
      (∑ ϕ : DMRFIndex (Fin 2) Bool, uniformDMRFParam ϕ * dmrfStat x ϕ) = log (1 / 4) := by
    have hinr : (∑ ekl : DMRFEdge (Fin 2) × Bool × Bool,
        uniformDMRFParam (Sum.inr ekl) * dmrfStat x (Sum.inr ekl)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [Fintype.sum_sum_type, hinr, add_zero, Fintype.sum_prod_type]
    have hnode (i : Fin 2) : (∑ k : Bool,
        uniformDMRFParam (Sum.inl (i, k)) * dmrfStat x (Sum.inl (i, k))) = log (1 / 2) := by
      rw [Fintype.sum_bool]; cases hxi : x i <;> simp [dmrfStat_def, hxi]
    simp_rw [hnode, Fin.sum_univ_two]; rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have hsum_half (x : Fin 2 → Bool) :
      (∑ ϕ : DMRFIndex (Fin 2) Bool, halfBiasDMRFParam ϕ * dmrfStat x ϕ) = -4 * log 2 := by
    have hinr : (∑ ekl : DMRFEdge (Fin 2) × Bool × Bool,
        halfBiasDMRFParam (Sum.inr ekl) * dmrfStat x (Sum.inr ekl)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [halfBiasDMRFParam]
    rw [Fintype.sum_sum_type, hinr, add_zero, Fintype.sum_prod_type]
    have hnode (i : Fin 2) : (∑ k : Bool,
        halfBiasDMRFParam (Sum.inl (i, k)) * dmrfStat x (Sum.inl (i, k))) = -2 * log 2 := by
      rw [Fintype.sum_bool]; cases hxi : x i <;> simp [halfBiasDMRFParam, dmrfStat_def, hxi]
    simp_rw [hnode, Fin.sum_univ_two]; ring
  have hlog_half : dmrfLogPartition halfBiasDMRFParam = log 4 - 4 * log 2 := by
    have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [dmrfLogPartition_def]
    simp_rw [hsum_half, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; push_cast; ring
  have hpmf : dmrfPMF halfBiasDMRFParam = dmrfPMF uniformDMRFParam := by
    ext x; rw [dmrfPMF_apply, dmrfPMF_apply]; congr 1
    rw [expFamilyDensity_def, expFamilyDensity_def, hsum_half, hlog_half, hsum_unif,
      dmrfLogPartition_uniformDMRFParam, sub_zero, show (-4 * log 2) - (log 4 - 4 * log 2) = -log 4
      by ring, exp_neg, exp_log (by norm_num), exp_log (by norm_num)]
    norm_num
  rw [dmrfMeasure_def, dmrfMeasure_def, hpmf]

private lemma halfBiasDMRFParam_properties :
    let θH := halfBiasDMRFParam
    let ρ : DMRFEdge (Fin 2) → ℝ := fun _ ↦ 1
    let μStar := meanParam (dmrfMeasure θH) dmrfStat
    let μRef := dmrfTRWBackward ρ μStar
    (Function.support θH).Nonempty ∧ HasDMRFMarginalLowerBound (1 / 4) μStar ∧
    ‖(0 : DMRFIndex (Fin 2) Bool → ℝ) - μRef‖ = log 2 ∧
    backwardApproxBias θH (dmrfTRWBackward ρ) μStar = log 2 ∧
    minNonzeroMag θH = ENNReal.ofReal (2 * log 2) ∧
    (∀ t : Fin 2, minSparsistencySignal (fun _ : Fin 2 ↦ θH) t = ENNReal.ofReal (2 * log 2)) := by
  intro θH ρ μStar μRef
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  have hm_inl (i : Fin 2) (k : Bool) : μStar (Sum.inl (i, k)) = 1 / 2 := by
    dsimp [μStar, θH]; rw [dmrfMeasure_halfBiasDMRFParam]; exact uniformDMRFParam_marginals.1 i k
  have hm_inr (e : DMRFEdge (Fin 2)) (k l : Bool) : μStar (Sum.inr (e, k, l)) = 1 / 4 := by
    dsimp [μStar, θH]; rw [dmrfMeasure_halfBiasDMRFParam]; exact uniformDMRFParam_marginals.2 e k l
  have hRef : ∀ ϕ, μRef ϕ = match ϕ with | Sum.inl _ => -log 2 | Sum.inr _ => 0 := by
    rintro (⟨i, k⟩ | ⟨e, k, l⟩)
    · simp [μRef, dmrfTRWBackward_inl, hm_inl i k]
    · dsimp [μRef]; rw [hm_inr e k l, hm_inl, hm_inl]; norm_num [ρ]
  have hLB : HasDMRFMarginalLowerBound (1 / 4) μStar := by
    refine hasDMRFMarginalLowerBound_iff.mpr ⟨by norm_num, fun ϕ ↦ ?_⟩
    rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩
    · rw [hm_inl i k]; norm_num
    · rw [hm_inr e k l]
  have hnorm0 : ‖(0 : DMRFIndex (Fin 2) Bool → ℝ) - μRef‖ = log 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hlog2_pos.le).mpr fun ϕ ↦ ?_) ?_
    · rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩ <;> simp [hRef, abs_of_pos hlog2_pos, hlog2_pos.le]
    · have h0 := Real.norm_eq_abs _ ▸ norm_le_pi_norm ((0 : DMRFIndex (Fin 2) Bool → ℝ) - μRef)
        (Sum.inl ((0 : Fin 2), true))
      simpa [hRef, abs_of_pos hlog2_pos] using h0
  have hbias : backwardApproxBias θH (dmrfTRWBackward ρ) μStar = log 2 := by
    rw [backwardApproxBias_def]
    change ‖θH - μRef‖ = log 2
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hlog2_pos.le).mpr fun ϕ ↦ ?_) ?_
    · rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩
      · rw [Pi.sub_apply, hRef, Real.norm_eq_abs]; dsimp [θH, halfBiasDMRFParam]
        rw [show (-2 * log 2) - (-log 2) = -log 2 by ring, abs_neg, abs_of_pos hlog2_pos]
      · rw [Pi.sub_apply, hRef, Real.norm_eq_abs]; dsimp [θH, halfBiasDMRFParam]
        simp [hlog2_pos.le]
    · have h0 := Real.norm_eq_abs _ ▸ norm_le_pi_norm (θH - μRef) (Sum.inl ((0 : Fin 2), true))
      rw [Pi.sub_apply, hRef] at h0; dsimp [θH, halfBiasDMRFParam] at h0
      rw [show (-2 * log 2) - (-log 2) = -log 2 by ring, abs_neg, abs_of_pos hlog2_pos] at h0
      exact h0
  have hin : Sum.inl ((0 : Fin 2), true) ∈ Function.support θH := by
    rw [Function.mem_support]; dsimp [θH, halfBiasDMRFParam]
    exact mul_ne_zero (by norm_num) hlog2_pos.ne'
  have hmag : minNonzeroMag θH = ENNReal.ofReal (2 * log 2) := by
    refine le_antisymm ((iInf₂_le (Sum.inl ((0 : Fin 2), true)) hin).trans_eq ?_)
      (le_iInf₂ fun ϕ hϕ ↦ ?_)
    · dsimp [θH, halfBiasDMRFParam]
      rw [show (-2 : ℝ) * log 2 = -(2 * log 2) by ring, abs_neg, abs_of_pos (by linarith)]
    · rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩
      · dsimp [θH, halfBiasDMRFParam]
        rw [show (-2 : ℝ) * log 2 = -(2 * log 2) by ring, abs_neg, abs_of_pos (by linarith)]
      · dsimp [θH, halfBiasDMRFParam] at hϕ; exact absurd rfl hϕ
  have hsig : ∀ t : Fin 2, minSparsistencySignal (fun _ : Fin 2 ↦ θH) t =
      ENNReal.ofReal (2 * log 2) := fun t ↦ by
    have hm0 : minNonzeroMag (0 : DMRFIndex (Fin 2) Bool → ℝ) = ⊤ := by
      rw [minNonzeroMag_def]; simp
    simp only [minSparsistencySignal_def, sub_self, hm0, hmag, ENNReal.top_div_of_ne_top
      ENNReal.ofNat_ne_top, iInf_top, min_self, min_top_right]
  exact ⟨⟨Sum.inl (0, true), hin⟩, hLB, hnorm0, hbias, hmag, hsig⟩

private lemma zero_feasible_forces_collapse {T : ℕ} {ι : Type*} [Fintype ι] {γ q : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hq : 0 ≤ q) {center : Fin (T + 1) → ι → ℝ}
    {lam : Fin (T + 1) → ℝ} {θHat θStar : Fin (T + 1) → ι → ℝ}
    (h0 : IsProxGLFeasible center lam 0) (hOpt : IsProxGLOptimal γ q center lam θHat)
    (t₀ : Fin (T + 1)) (hSupp : (Function.support (θStar t₀)).Nonempty) :
    ¬ ∀ t, Function.support (θHat t) = Function.support (θStar t) := by
  have hObj0 : proxGLObjective γ q (0 : Fin (T + 1) → ι → ℝ) = 0 := by
    rw [proxGLObjective_def, absRegularizer_def, temporalRegularizer_def]
    simp [temporalPenalty_zero_right hq]
  have hle : proxGLObjective γ q θHat ≤ 0 := (hOpt.2 0 h0).trans_eq hObj0
  rw [proxGLObjective_def] at hle
  have ht := mul_nonneg (sub_nonneg.mpr hγ₁) (temporalRegularizer_nonneg hq θHat)
  have habs0 : absRegularizer θHat ≤ 0 := by nlinarith [absRegularizer_nonneg θHat]
  have hnc : (Set.ncard (Function.support (θHat t₀)) : ℝ) ≤ absRegularizer θHat := by
    rw [absRegularizer_def]
    exact Finset.single_le_sum (f := fun t ↦ (Set.ncard (Function.support (θHat t)) : ℝ))
      (fun t _ ↦ Nat.cast_nonneg _) (Finset.mem_univ t₀)
  have hcard0 : Set.ncard (Function.support (θHat t₀)) = 0 := by
    exact_mod_cast le_antisymm (hnc.trans habs0) (Nat.cast_nonneg _)
  have hempty : Function.support (θHat t₀) = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp hcard0
  intro hEq
  obtain ⟨ϕ, hϕ⟩ := hSupp
  rw [← hEq t₀, hempty] at hϕ
  exact Set.notMem_empty ϕ hϕ

private lemma measurable_dmrfTRWBackward_empirical {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (X : Fin N → Ω → (Fin 2 → Bool)) (hX : ∀ s, Measurable (X s))
    (ρ : DMRFEdge (Fin 2) → ℝ) (ϕ : DMRFIndex (Fin 2) Bool) :
    Measurable fun ω ↦ dmrfTRWBackward ρ (empiricalMean dmrfStat (fun s ↦ X s ω)) ϕ := by
  have hm (ψ : DMRFIndex (Fin 2) Bool) :
      Measurable fun ω ↦ empiricalMean dmrfStat (fun s ↦ X s ω) ψ := by
    simp_rw [empiricalMean_apply]
    exact (Finset.measurable_sum Finset.univ fun s _ ↦
      (measurable_of_finite (dmrfStat · ψ)).comp (hX s)).const_mul _
  rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩
  · simp_rw [dmrfTRWBackward_inl]; exact Real.measurable_log.comp (hm (Sum.inl (i, k)))
  · simp only [dmrfTRWBackward_inr]
    exact measurable_const.mul (Real.measurable_log.comp
      ((hm (Sum.inr (e, k, l))).div ((hm (Sum.inl (e.1.1, k))).mul (hm (Sum.inl (e.1.2, l))))))

private lemma measureReal_inter_compl_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₀ E₁ S : Set Ω} (hE₀ : MeasurableSet E₀)
    (hE₁ : MeasurableSet E₁) (hp₀ : 1 - 2 * (12 : ℝ) ^ (-8 : ℝ) ≤ P.real E₀)
    (hp₁ : 1 - 2 * (12 : ℝ) ^ (-8 : ℝ) ≤ P.real E₁) (hsub : S ⊆ (E₀ ∩ E₁)ᶜ) :
    P.real S ≤ 4 * (12 : ℝ) ^ (-8 : ℝ) := by
  have hc (E : Set Ω) (hE : MeasurableSet E) : P.real Eᶜ = 1 - P.real E := by
    rw [measureReal_compl hE, probReal_univ]
  calc P.real S ≤ P.real ((E₀ ∩ E₁)ᶜ) := measureReal_mono hsub (measure_ne_top P _)
    _ = P.real (E₀ᶜ ∪ E₁ᶜ) := by rw [Set.compl_inter]
    _ ≤ P.real E₀ᶜ + P.real E₁ᶜ := measureReal_union_le _ _
    _ = (1 - P.real E₀) + (1 - P.real E₁) := by rw [hc E₀ hE₀, hc E₁ hE₁]
    _ ≤ 4 * (12 : ℝ) ^ (-8 : ℝ) := by linarith

/-- Counterexample to $\Delta_t \le \bar\theta_t / 2$ and $\Delta_t \le \theta^{\min}_t / 2$ in
Theorem 4 (`thm_dmrf_sample`, `main_arXiv.tex:993,997`): with $\theta^\star_{t;ik} = -2 \log 2$
and $\theta^\star_{t;ijkl} = 0$ on `Fin 2` and `Bool` ($p = 12$) and $\rho \equiv 1$, we have
$\Delta_t = \log 2 = \bar\theta_t / 2 = \theta^{\min}_t / 2$, yet for every sample size
$N_0 \ge (16 / \mu_{\min}^2) \log p$, every $\gamma \in (0, 1]$, and every $q \ge 0$, every
`(ProxGL)` minimizer collapses to $0$ on the high-probability good event, failing support
recovery with probability $\ge 1 - 4 p^{-8}$. -/
theorem counterexample_thm_dmrf_half_bias :
    let p := Fintype.card (DMRFIndex (Fin 2) Bool)
    let θStar : Fin 2 → DMRFIndex (Fin 2) Bool → ℝ := fun _ ϕ ↦
      match ϕ with | Sum.inl _ => -2 * log 2 | Sum.inr _ => 0
    let ρ : Fin 2 → DMRFEdge (Fin 2) → ℝ := fun _ _ ↦ 1
    2 ≤ p ∧ (∀ t, (Function.support (θStar t)).Nonempty) ∧
    (∀ t, HasDMRFMarginalLowerBound (1 / 4) (meanParam (dmrfMeasure (θStar t)) dmrfStat)) ∧
    (∀ q : ℝ, 1 ≤ q → IsSmoothlyChanging q 0 θStar) ∧ IsSparselyChanging 0 θStar ∧
    (∀ t, ENNReal.ofReal (backwardApproxBias (θStar t) (dmrfTRWBackward (ρ t))
      (meanParam (dmrfMeasure (θStar t)) dmrfStat)) = minNonzeroMag (θStar t) / 2) ∧
    (∀ t, ENNReal.ofReal (backwardApproxBias (θStar t) (dmrfTRWBackward (ρ t))
      (meanParam (dmrfMeasure (θStar t)) dmrfStat)) = minSparsistencySignal θStar t / 2) ∧
    ∀ (N₀ : ℕ), (16 / (1 / 4 : ℝ) ^ 2) * log p ≤ (N₀ : ℝ) →
      let Ω := (Fin 2 × Fin N₀) → (Fin 2 → Bool)
      let P : Measure Ω := Measure.pi fun _ : Fin 2 × Fin N₀ ↦ dmrfMeasure (θStar 0)
      let X : Fin 2 → Fin N₀ → Ω → (Fin 2 → Bool) := fun t s ω ↦ ω (t, s)
      let center := fun ω t ↦ dmrfTRWBackward (ρ t) (empiricalMean dmrfStat (fun s ↦ X t s ω))
      let lam := fun t ↦ dmrfRadius (θStar t) (ρ t) (1 / 4) N₀
      IsProbabilityMeasure P ∧ (∀ t, iIndepFun (X t) P) ∧
      (∀ t s, HasLaw (X t s) (dmrfMeasure (θStar t)) P) ∧
      ∀ (γ q : ℝ), 0 < γ → γ ≤ 1 → 0 ≤ q →
        ∀ (θHat : Ω → Fin 2 → DMRFIndex (Fin 2) Bool → ℝ),
          (∀ ω, IsProxGLOptimal γ q (center ω) lam (θHat ω)) →
          P.real {ω | ∀ t, Function.support (θHat ω t) = Function.support (θStar t)} ≤
            4 * (p : ℝ) ^ (-8 : ℝ) := by
  intro p θStar ρ
  obtain ⟨hSupp, hLB, hnorm0, hbias, hmag, hsig⟩ := halfBiasDMRFParam_properties
  have hθH : ∀ t : Fin 2, θStar t = halfBiasDMRFParam := fun _ ↦ funext fun
    | Sum.inl _ => rfl | Sum.inr _ => rfl
  have hp12 : p = 12 := card_dmrfIndex_fin2_bool
  have hhalf : ENNReal.ofReal (log 2) = ENNReal.ofReal (2 * log 2) / 2 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos two_pos]; ring_nf
  refine ⟨by rw [hp12]; decide, fun t ↦ by rw [hθH t]; exact hSupp,
    fun t ↦ by rw [hθH t]; exact hLB,
    fun q hq ↦ isSmoothlyChanging_iff.mpr ⟨le_rfl, fun _ ↦ by simp [θStar, show q ≠ 0 by linarith]⟩,
    isSparselyChanging_iff.mpr ⟨le_rfl, fun _ ↦ by simp [θStar]⟩,
    fun t ↦ by rw [hθH t]; simpa [ρ, hbias, hmag] using hhalf,
    fun t ↦ by
      have hs : θStar = fun _ : Fin 2 ↦ halfBiasDMRFParam := funext hθH
      rw [hs]; simpa [ρ, hbias, hsig t] using hhalf,
    fun N₀ hN₀ ↦ ?_⟩
  intro Ω P X center lam
  have hIndep : ∀ t, iIndepFun (X t) P := fun t ↦
    (iIndepFun_pi (μ := fun _ : Fin 2 × Fin N₀ ↦ dmrfMeasure (θStar 0))
      (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)).precomp
      fun _ _ h ↦ (Prod.mk.inj h).2
  have hLaw : ∀ t s, HasLaw (X t s) (dmrfMeasure (θStar t)) P := fun t s ↦ by
    rw [hθH t, ← hθH 0]
    exact (measurePreserving_eval (fun _ : Fin 2 × Fin N₀ ↦ dmrfMeasure (θStar 0)) (t, s)).hasLaw
  refine ⟨inferInstance, hIndep, hLaw, fun γ q hγ₀ hγ₁ hq θHat hOpt ↦ ?_⟩
  set μRef := dmrfTRWBackward (fun _ ↦ 1) (meanParam (dmrfMeasure halfBiasDMRFParam) dmrfStat)
  let r : ℝ := (12 / (1 / 4 : ℝ)) * sqrt (log p / (N₀ : ℝ))
  let G (t : Fin 2) : Set Ω := {ω |
    (∀ ϕ, 0 < empiricalMean dmrfStat (fun s ↦ X t s ω) ϕ) ∧ ‖μRef - center ω t‖ ≤ r}
  have hGm (t : Fin 2) : MeasurableSet (G t) := by
    have hX : ∀ s, Measurable (X t s) := fun s ↦ measurable_pi_apply (t, s)
    have h1 : MeasurableSet {ω : Ω | ∀ ϕ, 0 < empiricalMean dmrfStat (fun s ↦ X t s ω) ϕ} := by
      rw [show {ω : Ω | ∀ ϕ, 0 < empiricalMean dmrfStat (fun s ↦ X t s ω) ϕ} =
          ⋂ ϕ, {ω : Ω | 0 < empiricalMean dmrfStat (fun s ↦ X t s ω) ϕ} by ext; simp]
      refine MeasurableSet.iInter fun ϕ ↦ measurableSet_lt measurable_const ?_
      simp_rw [empiricalMean_apply]
      exact (Finset.measurable_sum Finset.univ fun s _ ↦
        (measurable_of_finite (dmrfStat · ϕ)).comp (hX s)).const_mul _
    have h2 : MeasurableSet {ω : Ω | ‖μRef - center ω t‖ ≤ r} := by
      rw [show {ω : Ω | ‖μRef - center ω t‖ ≤ r} =
          ⋂ ϕ, {ω : Ω | |μRef ϕ - center ω t ϕ| ≤ r} by
        ext ω; simp [pi_norm_le_iff_of_nonneg (show 0 ≤ r by positivity)]]
      exact MeasurableSet.iInter fun ϕ ↦ measurableSet_le
        (measurable_const.sub (measurable_dmrfTRWBackward_empirical (X t) hX (ρ t) ϕ)).norm
        measurable_const
    exact h1.inter h2
  have hGp (t : Fin 2) : 1 - 2 * (12 : ℝ) ^ (-8 : ℝ) ≤ P.real (G t) := by
    have hLBt : HasDMRFMarginalLowerBound (1 / 4) (meanParam (dmrfMeasure (θStar t)) dmrfStat) := by
      rw [hθH t]; exact hLB
    have hdev := dmrf_backward_mapping_deviation (θStar := μRef) (ρ := ρ t)
      (by rw [card_dmrfIndex_fin2_bool]; decide) (hIndep t) (hLaw t) hLBt
      (fun _ ↦ by norm_num) hN₀
    have hzb : backwardApproxBias μRef (dmrfTRWBackward (ρ t))
        (meanParam (dmrfMeasure (θStar t)) dmrfStat) = 0 := by
      rw [backwardApproxBias_def, show ρ t = fun _ ↦ 1 from rfl, hθH t, sub_self, norm_zero]
    rw [card_dmrfIndex_fin2_bool, hzb, zero_add] at hdev
    simpa only [G, r, hp12, center, Nat.cast_ofNat] using hdev
  have hsub : {ω | ∀ t, Function.support (θHat ω t) = Function.support (θStar t)} ⊆
      (G 0 ∩ G 1)ᶜ := fun ω hω hG ↦ by
    have hFeas0 : IsProxGLFeasible (center ω) lam 0 := isProxGLFeasible_iff.mpr fun t ↦ by
      have ht : ω ∈ G t := by fin_cases t <;> [exact hG.1; exact hG.2]
      calc ‖(0 : DMRFIndex (Fin 2) Bool → ℝ) - center ω t‖
          = ‖((0 : DMRFIndex (Fin 2) Bool → ℝ) - μRef) + (μRef - center ω t)‖ := by abel_nf
        _ ≤ ‖(0 : DMRFIndex (Fin 2) Bool → ℝ) - μRef‖ + ‖μRef - center ω t‖ := norm_add_le _ _
        _ ≤ log 2 + r := add_le_add hnorm0.le ht.2
        _ = lam t := by
            dsimp [lam, ρ, r]; rw [dmrfRadius_def, hθH t, hbias]
    exact zero_feasible_forces_collapse hγ₀ hγ₁ hq hFeas0 (hOpt ω) 0 (by rw [hθH 0]; exact hSupp)
      hω
  exact (measureReal_inter_compl_ge (hGm 0) (hGm 1) (hGp 0) (hGp 1) hsub).trans_eq
    (by rw [hp12]; norm_num)

/-- Counterexample to $\Delta_t \le \bar\theta_t / 2$ and $\Delta_t \le \theta^{\min}_t / 2$ in
Proposition 6 (`prop_dmrf_sample_ker`, `main_arXiv.tex:1208,1212`) with kernel averaging on
arbitrarily large interior sub-horizons. -/
theorem counterexample_prop_dmrf_ker_half_bias :
    let p := Fintype.card (DMRFIndex (Fin 2) Bool)
    let meanC := dmrfKernelMeanConst 1 0 0 (35 / 32) (105 / 16) (105 / 4) p
    (∀ B : ℝ, ∃ T t₀ : ℕ, B < (T : ℝ) ∧ 1 ≤ T ∧ t₀ + 1 ≤ T ∧
      (T : ℝ) ^ (-1 / 4 : ℝ) ≤ (t₀ : ℝ) / T ∧
      ((t₀ + 1 : ℕ) : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ) ∧
      (2 * meanC / (1 / 4 : ℝ)) ^ 4 ≤ (T : ℝ)) ∧
    ∀ (T t₀ : ℕ), 1 ≤ T → (htM : t₀ + 1 ≤ T) → (T : ℝ) ^ (-1 / 4 : ℝ) ≤ (t₀ : ℝ) / T →
      ((t₀ + 1 : ℕ) : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ) →
      (2 * meanC / (1 / 4 : ℝ)) ^ 4 ≤ (T : ℝ) →
      let idx : Fin 2 → Fin (T + 1) := fun j ↦ ⟨t₀ + j.1, by omega⟩
      let θStar : Fin (T + 1) → DMRFIndex (Fin 2) Bool → ℝ := fun _ ϕ ↦
        match ϕ with | Sum.inl _ => -2 * log 2 | Sum.inr _ => 0
      let θSub : Fin 2 → DMRFIndex (Fin 2) Bool → ℝ := fun j ↦ θStar (idx j)
      let ρ : Fin (T + 1) → DMRFEdge (Fin 2) → ℝ := fun _ _ ↦ 1
      let P : Measure (Fin (T + 1) → (Fin 2 → Bool)) :=
        Measure.pi fun _ ↦ dmrfMeasure (θStar 0)
      let X : Fin (T + 1) → (Fin (T + 1) → (Fin 2 → Bool)) → (Fin 2 → Bool) := fun s ω ↦ ω s
      let h := (T : ℝ) ^ (-1 / 4 : ℝ)
      let center := fun ω j ↦ dmrfTRWBackward (ρ (idx j))
        (kernelEmpiricalMean triweightKernel h dmrfStat (fun s ↦ X s ω) (idx j))
      let lam : Fin 2 → ℝ := fun j ↦
        dmrfKernelRadius (θSub j) (ρ (idx j)) (1 / 4) 1 0 0 (35 / 32) (105 / 16) (105 / 4) T
      ∀ (γ q : ℝ), 0 < γ → γ ≤ 1 → 0 ≤ q →
        ∀ (θHat : (Fin (T + 1) → (Fin 2 → Bool)) → Fin 2 → DMRFIndex (Fin 2) Bool → ℝ),
          (∀ ω, IsProxGLOptimal γ q (center ω) lam (θHat ω)) →
          P.real {ω | ∀ j, Function.support (θHat ω j) = Function.support (θSub j)} ≤
            4 * (p : ℝ) ^ (-8 : ℝ) := by
  intro p meanC
  obtain ⟨hSupp, hLB, hnorm0, hbias, _, _⟩ := halfBiasDMRFParam_properties
  have hp12 : p = 12 := card_dmrfIndex_fin2_bool
  refine ⟨fun B ↦ ?_, fun T t₀ hT htM hh_lo hh_hi hT_lip ↦ ?_⟩
  · let B' := max B ((2 * meanC / (1 / 4 : ℝ)) ^ 4)
    let k : ℕ := max 128 (Nat.ceil B' + 1)
    let T : ℕ := 2 * k
    have hk : (128 : ℝ) ≤ k := by exact_mod_cast le_max_left 128 (Nat.ceil B' + 1)
    have hTR : (T : ℝ) = 2 * k := by dsimp [T]; push_cast; ring
    have h4 : (4 : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
      (by positivity) (by rw [← rpow_natCast ((T : ℝ) ^ (1 / 4 : ℝ)) 4, ← rpow_mul (by linarith),
        show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, rpow_one]; linarith)
    have hh : (T : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 4 := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, rpow_neg (by linarith)]
      exact (inv_anti₀ (by norm_num) h4).trans_eq (by norm_num)
    have hBk : B' < k := lt_of_lt_of_le (by push_cast; linarith [Nat.le_ceil B'])
      (Nat.cast_le.mpr (le_max_right _ _))
    have hkT : ((T / 2 : ℕ) : ℝ) = k := by exact_mod_cast (show T / 2 = k by omega)
    have hkT1 : ((T / 2 + 1 : ℕ) : ℝ) = k + 1 := by exact_mod_cast (show T / 2 + 1 = k + 1 by omega)
    exact ⟨T, T / 2, (le_max_left _ _).trans_lt (show B' < (T : ℝ) by linarith), by omega,
      by omega, (le_div_iff₀ (by linarith)).mpr (by nlinarith),
      (div_le_iff₀ (by linarith)).mpr (by nlinarith),
      (le_max_right _ _).trans (show B' ≤ (T : ℝ) by linarith)⟩
  · intro idx θStar θSub ρ P X h center lam γ q hγ₀ hγ₁ hq θHat hOpt
    have hθSub : ∀ j, θSub j = halfBiasDMRFParam := fun _ ↦ funext fun
      | Sum.inl _ => rfl | Sum.inr _ => rfl
    set μStar := meanParam (dmrfMeasure halfBiasDMRFParam) dmrfStat
    set μRef := dmrfTRWBackward (fun _ ↦ 1) μStar
    have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hDer : HasBoundedMeanDerivatives (fun _ ↦ μStar) 0 0 1 0 0 :=
      hasBoundedMeanDerivatives_iff.mpr ⟨zero_le_one, le_rfl, le_rfl, fun _ ↦ continuousOn_const,
        fun x _ ↦ ⟨fun i ↦ ⟨hasDerivAt_const x _, hasDerivAt_const x 0⟩,
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ϕ ↦ by
            have h0 : (dmrfMeasure halfBiasDMRFParam).real (dmrfEvent ϕ) ≤ 1 :=
              (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
            change |meanParam (dmrfMeasure halfBiasDMRFParam) dmrfStat ϕ| ≤ 1
            rw [meanParam_dmrfStat_eq, abs_of_nonneg measureReal_nonneg]
            exact h0,
          by simp, by simp⟩⟩
    have hIndep : iIndepFun X P :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable
    have hϕ : ∀ ϕ : DMRFIndex (Fin 2) Bool, Measurable (fun z : Fin 2 → Bool ↦ dmrfStat z ϕ) :=
      fun ϕ ↦ measurable_of_finite (dmrfStat · ϕ)
    have hSub : ∀ (s : Fin (T + 1)) (ϕ : DMRFIndex (Fin 2) Bool),
        HasTwoSidedSubGammaMGF (fun ω ↦ dmrfStat (X s ω) ϕ - μStar ϕ) (1 / 4 : ℝ≥0) 0 P :=
      fun s ϕ ↦ by
        have hLaw : HasLaw (X s) (dmrfMeasure halfBiasDMRFParam) P :=
          (measurePreserving_eval (fun _ : Fin (T + 1) ↦ dmrfMeasure halfBiasDMRFParam) s).hasLaw
        have hexp : ∫ ω, dmrfStat (X s ω) ϕ ∂P = μStar ϕ := by
          simpa [μStar, meanParam_apply, Function.comp_def] using
            hLaw.integral_comp (hϕ ϕ).aestronglyMeasurable
        have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
        have hsg : HasSubgaussianMGF (fun ω ↦ dmrfStat (X s ω) ϕ - μStar ϕ) (1 / 4 : ℝ≥0) P := by
          simpa only [Function.comp_apply, hexp, hc] using hasSubgaussianMGF_of_mem_Icc (μ := P)
            (a := 0) (b := 1) ((hϕ ϕ).comp_aemeasurable hLaw.aemeasurable)
            (ae_of_all P fun ω ↦ dmrfStat_mem_Icc (X s ω) ϕ)
        exact hsg.hasTwoSidedSubGammaMGF
    have hAd_eq : kernelMeanBiasConst 1 0 0 (35 / 32) (105 / 16) (105 / 4) +
        kernelDevConst ((1 / 4 : ℝ≥0) : ℝ) * (35 / 32) * sqrt (((8 : ℝ) + 1) * log p) = meanC := by
      dsimp [meanC]; rw [kernelDevConst_def, dmrfKernelMeanConst_def]
      congr 2; · congr 1; norm_num
      · congr 1; ring
    have hstep (j : Fin 2) : ∃ E : Set (Fin (T + 1) → (Fin 2 → Bool)),
        MeasurableSet E ∧ 1 - 2 * (12 : ℝ) ^ (-8 : ℝ) ≤ P.real E ∧
        E ⊆ {ω | ‖μRef - center ω j‖ ≤ (6 / (1 / 4 : ℝ)) * meanC / (T : ℝ) ^ (1 / 4 : ℝ)} := by
      have ht_lo : h ≤ ((idx j : ℕ) : ℝ) / T := hh_lo.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right t₀ j.1) hTp.le)
      have ht_hi : ((idx j : ℕ) : ℝ) / T ≤ 1 - h := (div_le_div_of_nonneg_right
        (by exact_mod_cast (show t₀ + j.1 ≤ t₀ + 1 by omega)) hTp.le).trans hh_hi
      have hTl : ((kernelMeanBiasConst 1 0 0 (35 / 32) (105 / 16) (105 / 4) +
          kernelDevConst ((1 / 4 : ℝ≥0) : ℝ) * (35 / 32) * sqrt (((8 : ℝ) + 1) * log p)) /
          ((1 / 4 : ℝ) / 2)) ^ 4 ≤ (T : ℝ) := by
        rw [hAd_eq, show meanC / ((1 / 4 : ℝ) / 2) = 2 * meanC / (1 / 4 : ℝ) by ring]; exact hT_lip
      obtain ⟨E, _, hEp, hEs⟩ := kernel_back_step (θStar := μRef)
        (FStarTilde := dmrfTRWBackward (ρ (idx j)))
        (by rw [card_dmrfIndex_fin2_bool]; decide) hDer triweightKernel_isSmoothingKernel hT
        (idx j) ht_lo ht_hi hϕ hIndep (by norm_num : (0 : ℝ≥0) < 1 / 4) hSub
        (dmrfTRWBackward_isLocallyLipschitz hLB (fun _ ↦ by norm_num)) (mem_univ _)
        (.of_forall fun _ ↦ mem_univ _) (by norm_num : (0 : ℝ) ≤ 8) (by simp) hTl
      have hEp' : 1 - 2 * (12 : ℝ) ^ (-8 : ℝ) ≤ P.real E := by
        rw [card_dmrfIndex_fin2_bool] at hEp; norm_num at hEp ⊢; exact hEp
      refine ⟨E, MeasurableSet.of_discrete, hEp', fun ω hω ↦ ?_⟩
      have hbk := (hEs hω).2.2
      have hzb : backwardApproxBias μRef (dmrfTRWBackward (ρ (idx j))) μStar = 0 := by
        rw [backwardApproxBias_def, show ρ (idx j) = fun _ ↦ 1 from rfl, sub_self, norm_zero]
      rw [hAd_eq, hzb, zero_add] at hbk
      exact hbk
    obtain ⟨E₀, hE₀m, hE₀p, hE₀s⟩ := hstep 0
    obtain ⟨E₁, hE₁m, hE₁p, hE₁s⟩ := hstep 1
    have hsub : {ω | ∀ j, Function.support (θHat ω j) = Function.support (θSub j)} ⊆
        (E₀ ∩ E₁)ᶜ := fun ω hω hE ↦ by
      have hFeas0 : IsProxGLFeasible (center ω) lam 0 := isProxGLFeasible_iff.mpr fun j ↦ by
        have hj : ‖μRef - center ω j‖ ≤ (6 / (1 / 4 : ℝ)) * meanC / (T : ℝ) ^ (1 / 4 : ℝ) := by
          fin_cases j <;> [exact hE₀s hE.1; exact hE₁s hE.2]
        calc ‖(0 : DMRFIndex (Fin 2) Bool → ℝ) - center ω j‖
            = ‖((0 : DMRFIndex (Fin 2) Bool → ℝ) - μRef) + (μRef - center ω j)‖ := by abel_nf
          _ ≤ ‖(0 : DMRFIndex (Fin 2) Bool → ℝ) - μRef‖ + ‖μRef - center ω j‖ := norm_add_le _ _
          _ ≤ log 2 + (6 / (1 / 4 : ℝ)) * meanC / (T : ℝ) ^ (1 / 4 : ℝ) := add_le_add hnorm0.le hj
          _ = lam j := by
              dsimp [lam, ρ, meanC, p]; rw [dmrfKernelRadius_def, hθSub j, hbias]
      exact zero_feasible_forces_collapse hγ₀ hγ₁ hq hFeas0 (hOpt ω) 0 hSupp hω
    exact (measureReal_inter_compl_ge hE₀m hE₁m hE₀p hE₁p hsub).trans_eq (by rw [hp12]; norm_num)
end Papers.arxiv_2307_13750
end
