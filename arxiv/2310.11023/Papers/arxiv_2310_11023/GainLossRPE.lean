module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Xin-Yu Wang, "Robust
   Trading in a Generalized Lattice Market", arXiv:2310.11023 (v1),
   https://arxiv.org/abs/2310.11023v1, DOI: https://doi.org/10.1016/j.jedc.2025.105083. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11023.ConvexAuxiliary
public import Papers.arxiv_2310_11023.Policies

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Worst-Case Gain-Loss Bounds and Robust Positive Expectation

Formalization under standard Lean axioms of Sections 3.2--3.5 of Chung-Han Hsieh and Xin-Yu
Wang, *Robust Trading in a Generalized Lattice Market* (`arXiv:2310.11023v1`).

## Main declarations

- Section 3.2 (worst-case bounds & special cases): `Papers.arxiv_2310_11023.betaFactor`,
  `Papers.arxiv_2310_11023.gammaFactor`, `Papers.arxiv_2310_11023.worstExpectedGainLoss`,
  `Papers.arxiv_2310_11023.upCount`,
  `Papers.arxiv_2310_11023.integral_upCount_eq_expectedUpCount`,
  `Papers.arxiv_2310_11023.theorem_worst_expected_gain_loss_le`,
  `Papers.arxiv_2310_11023.theorem_worst_expected_gain_loss_lt_iff`,
  `Papers.arxiv_2310_11023.theorem_worst_expected_gain_loss_lt_of_strictCondProb`,
  `Papers.arxiv_2310_11023.theorem_worst_expected_gain_loss_lt_of_non_nat_expectedUpCount`,
  `Papers.arxiv_2310_11023.counterexample_thm_worst_expected_gain_loss_strict`,
  `Papers.arxiv_2310_11023.one_add_pow_add_one_sub_pow_gt_two`,
  `Papers.arxiv_2310_11023.betaFactor_ge_zero_rf`,
  `Papers.arxiv_2310_11023.corollary_some_special_cases_i`,
  `Papers.arxiv_2310_11023.corollary_some_special_cases_ii`.
- Section 3.3 (positive expected profits under trends):
  `Papers.arxiv_2310_11023.theorem_positive_expected_profits_threshold_i`,
  `Papers.arxiv_2310_11023.theorem_positive_expected_profits_i`,
  `Papers.arxiv_2310_11023.theorem_positive_expected_profits_i_foc`,
  `Papers.arxiv_2310_11023.theorem_positive_expected_profits_threshold_ii`,
  `Papers.arxiv_2310_11023.theorem_positive_expected_profits_ii`,
  `Papers.arxiv_2310_11023.theorem_positive_expected_profits_ii_foc`.
- Section 3.4 (symmetric lattice limitations & RPE):
  `Papers.arxiv_2310_11023.corollary_symmetric_limitations_i`,
  `Papers.arxiv_2310_11023.corollary_symmetric_limitations_ii_le`,
  `Papers.arxiv_2310_11023.corollary_symmetric_limitations_ii_lt_of_strictCondProb`,
  `Papers.arxiv_2310_11023.corollary_symmetric_limitations_ii_lt_iff`,
  `Papers.arxiv_2310_11023.counterexample_corollary_symmetric_limitations_ii_strict`,
  `Papers.arxiv_2310_11023.symmThreshold_mem_Ioo`,
  `Papers.arxiv_2310_11023.theorem_rpe_symmetric_lattice`,
  `Papers.arxiv_2310_11023.nontrivialSymmetricConfig`,
  `Papers.arxiv_2310_11023.nontrivialSymmetricPolicy`,
  `Papers.arxiv_2310_11023.exists_nontrivialSymmetric_rpe`.

## Source correspondence

- Section 3.2: Theorem 3.1
  and Corollary 3.1 (`theorem_worst_expected_gain_loss_le`,
  `theorem_worst_expected_gain_loss_lt_iff`,
  `theorem_worst_expected_gain_loss_lt_of_strictCondProb`, `corollary_some_special_cases_i`,
  `corollary_some_special_cases_ii`).
- Section 3.3 (Theorem 3.2): `theorem_positive_expected_profits_threshold_i`,
  `theorem_positive_expected_profits_i`, `theorem_positive_expected_profits_i_foc`,
  `theorem_positive_expected_profits_threshold_ii`, `theorem_positive_expected_profits_ii`,
  `theorem_positive_expected_profits_ii_foc`.
- Section 3.4: Corollary 3.2 and Theorem 3.3
  (`corollary_symmetric_limitations_i`, `corollary_symmetric_limitations_ii_le`,
  `corollary_symmetric_limitations_ii_lt_of_strictCondProb`, `theorem_rpe_symmetric_lattice`,
  `exists_nontrivialSymmetric_rpe`).

## Formalization Notes

- In `arXiv:2310.11023v1`, Theorem 3.1 and Corollary 3.2(ii) state strict inequalities (`>`)
  over all
  admissible generalized lattice processes. Because `HasBoundedCondProb` permits boundary
  probabilities in `\{0, 1\}`, a process can deterministically alternate between `u_i` and `d_i`
  so `H_i(k)` is almost surely constant (`n = 1, m = 1`, `u_1 = 1/2`, `d_1 = -1/2`,
  `\Phi_{1,0} = 1/2`, `\Phi_{1,1} = -1`, `\Gamma = 0`, `x_1(-1) = -1/2`, `w_1 = 1/2`,
  `\alpha = 1/2`, `r_f = 0`, `k = 2`), yielding equality `\overline{\mathcal{G}}(2) = -1 / 16`
  (`counterexample_thm_worst_expected_gain_loss_strict`,
  `counterexample_corollary_symmetric_limitations_ii_strict`). Non-strict inequality (`\ge`)
  holds unconditionally (`theorem_worst_expected_gain_loss_le`,
  `corollary_symmetric_limitations_ii_le`), and strict inequality (`>`) holds iff `H_i(k)` is
  non-constant a.s. for some asset with `v_i > 0` (`theorem_worst_expected_gain_loss_lt_iff`,
  `corollary_symmetric_limitations_ii_lt_iff`), e.g. under strict conditional probabilities in
  `(0, 1)` for `1 \le k \le m + 1` (`theorem_worst_expected_gain_loss_lt_of_strictCondProb`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2310_11023

section WorstCaseGainLoss

/-- Worst-case long-position growth factor $\beta_i(k)$ for asset $i$ up to stage $k$. -/
noncomputable def betaFactor {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n)
    (k : ℕ) : ℝ :=
  ((1 + pol.rf) + pol.w i * (cfg.u i - pol.rf)) ^ expectedUpCount cfg μ X i k *
    ((1 + pol.rf) + pol.w i * (cfg.d i - pol.rf)) ^ ((k : ℝ) - expectedUpCount cfg μ X i k)

/-- Unfolding identity for `betaFactor`. -/
theorem betaFactor_def {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) :
    betaFactor cfg μ pol X i k =
      ((1 + pol.rf) + pol.w i * (cfg.u i - pol.rf)) ^ expectedUpCount cfg μ X i k *
        ((1 + pol.rf) + pol.w i * (cfg.d i - pol.rf)) ^
          ((k : ℝ) - expectedUpCount cfg μ X i k) := rfl

/-- Strict positivity $\beta_i(k) > 0$ under movement bounds, $w_i \in [0, 1]$, and $r_f \ge 0$. -/
theorem betaFactor_pos {n m : ℕ} {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {pol : DoubleLinearPolicy n}
    (X : Fin n → ℕ → Ω → ℝ) {i : Fin n} (hw : pol.w i ∈ Set.Icc 0 1) (hrf : 0 ≤ pol.rf)
    (k : ℕ) : 0 < betaFactor cfg μ pol X i k :=
  mul_pos (Real.rpow_pos_of_pos (longStepFactor_pos_of_mem_Icc hbounds hw hrf).1 _)
    (Real.rpow_pos_of_pos (longStepFactor_pos_of_mem_Icc hbounds hw hrf).2 _)

/-- Worst-case short-position growth factor $\gamma_i(k)$ for asset $i$ up to stage $k$. -/
noncomputable def gammaFactor {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n)
    (k : ℕ) : ℝ :=
  (1 - pol.w i * cfg.u i) ^ expectedUpCount cfg μ X i k *
    (1 - pol.w i * cfg.d i) ^ ((k : ℝ) - expectedUpCount cfg μ X i k)

/-- Unfolding identity for `gammaFactor`. -/
theorem gammaFactor_def {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) :
    gammaFactor cfg μ pol X i k =
      (1 - pol.w i * cfg.u i) ^ expectedUpCount cfg μ X i k *
        (1 - pol.w i * cfg.d i) ^ ((k : ℝ) - expectedUpCount cfg μ X i k) := rfl

/-- Strict positivity $\gamma_i(k) > 0$ under movement bounds and $w_i \in [0, 1]$. -/
theorem gammaFactor_pos {n m : ℕ} {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {pol : DoubleLinearPolicy n}
    (X : Fin n → ℕ → Ω → ℝ) {i : Fin n} (hw : pol.w i ∈ Set.Icc 0 1) (k : ℕ) :
    0 < gammaFactor cfg μ pol X i k :=
  mul_pos (Real.rpow_pos_of_pos (shortStepFactor_pos_of_mem_Icc hbounds hw).1 _)
    (Real.rpow_pos_of_pos (shortStepFactor_pos_of_mem_Icc hbounds hw).2 _)

/-- Worst-case expected cumulative gain-loss bound
$\sum_{i=1}^n V_{i,0} (\alpha (\beta_i(k) - 1) + (1 - \alpha)(\gamma_i(k) - 1))$ at stage $k$. -/
noncomputable def worstExpectedGainLoss {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (pol : DoubleLinearPolicy n)
    (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, assetInitValue pol i *
    (pol.α * (betaFactor cfg μ pol X i k - 1) + (1 - pol.α) * (gammaFactor cfg μ pol X i k - 1))

/-- Unfolding identity for `worstExpectedGainLoss`. -/
theorem worstExpectedGainLoss_def {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ)
    (k : ℕ) :
    worstExpectedGainLoss cfg μ pol X k =
      ∑ i : Fin n, assetInitValue pol i *
        (pol.α * (betaFactor cfg μ pol X i k - 1) +
          (1 - pol.α) * (gammaFactor cfg μ pol X i k - 1)) := rfl

/-- Realized number of upward returns $H_i(k) = \sum_{j=0}^{k-1} \mathbf{1}_{\{X_i(j) = u_i\}}$
for asset $i$ up to stage $k$. -/
noncomputable def upCount {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, if X i j ω = cfg.u i then (1 : ℝ) else 0

/-- Unfolding identity for `upCount`. -/
theorem upCount_def {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    upCount cfg X i k ω = ∑ j ∈ Finset.range k, if X i j ω = cfg.u i then (1 : ℝ) else 0 := rfl

@[simp]
theorem upCount_zero {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) : upCount cfg X i 0 ω = 0 := by simp [upCount]

@[simp]
theorem upCount_succ {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    upCount cfg X i (k + 1) ω =
      upCount cfg X i k ω + if X i k ω = cfg.u i then (1 : ℝ) else 0 := by
  rw [upCount_def, upCount_def, Finset.sum_range_succ]

private lemma upCount_nonneg {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : 0 ≤ upCount cfg X i k ω :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma upCount_le {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : upCount cfg X i k ω ≤ (k : ℝ) := by
  have hle : upCount cfg X i k ω ≤ ∑ _ ∈ Finset.range k, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
  simpa using hle

private lemma measurable_upCount {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (i : Fin n) (k : ℕ) : Measurable (upCount cfg X i k) :=
  Finset.measurable_sum _ fun j _ ↦
    Measurable.ite ((hmeas i j) (measurableSet_singleton _)) measurable_const measurable_const

private lemma integrable_upCount {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hmeas : ∀ i k, Measurable (X i k)) (i : Fin n) (k : ℕ) : Integrable (upCount cfg X i k) μ := by
  refine Integrable.of_bound (measurable_upCount cfg hmeas i k).aestronglyMeasurable
    (k : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (upCount_nonneg cfg X i k ω)]; exact upCount_le cfg X i k ω

/-- Agreement of the expected realized upward return count $\int H_i(k) \, d\mu$ with
`expectedUpCount cfg μ X i k`. -/
theorem integral_upCount_eq_expectedUpCount {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hmeas : ∀ i k, Measurable (X i k)) (i : Fin n) (k : ℕ) :
    ∫ ω, upCount cfg X i k ω ∂μ = expectedUpCount cfg μ X i k := by
  induction k with
  | zero => simp [upCount_zero]
  | succ k ih =>
    have hstep : Integrable (fun ω ↦ if X i k ω = cfg.u i then (1 : ℝ) else 0) μ :=
      Integrable.of_bound (Measurable.ite ((hmeas i k) (measurableSet_singleton (cfg.u i)))
        measurable_const measurable_const).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    simp_rw [upCount_succ]
    rw [integral_add (integrable_upCount cfg μ hmeas i k) hstep, ih, expectedUpCount_succ]
    congr 1
    let A : Set Ω := {ω | X i k ω = cfg.u i}
    have hA : MeasurableSet A := (hmeas i k) (measurableSet_singleton (cfg.u i))
    have hind : (fun ω ↦ if X i k ω = cfg.u i then (1 : ℝ) else 0) = A.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hmem : ω ∈ A
      · have heq : X i k ω = cfg.u i := hmem; simp [heq, Set.indicator_of_mem hmem]
      · have hne : X i k ω ≠ cfg.u i := hmem; simp [hne, Set.indicator_of_notMem hmem]
    rw [hind, integral_indicator hA, upProb_ofNat]; simp [A, Measure.real]

private lemma prod_step_eq_rpow_upCount {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    {X : Fin n → ℕ → Ω → ℝ} (g : ℝ → ℝ) {i : Fin n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hgu : g (cfg.u i) = a) (hgd : g (cfg.d i) = b) (hud : cfg.u i ≠ cfg.d i)
    {k : ℕ} {ω : Ω} (hbin : ∀ j < k, X i j ω = cfg.u i ∨ X i j ω = cfg.d i) :
    (∏ j ∈ Finset.range k, g (X i j ω)) =
      a ^ upCount cfg X i k ω * b ^ ((k : ℝ) - upCount cfg X i k ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih fun j hj ↦ hbin j (Nat.lt_succ_of_lt hj), upCount_succ]
    rcases hbin k (Nat.lt_succ_self k) with hu | hd
    · rw [show (if X i k ω = cfg.u i then (1 : ℝ) else 0) = 1 by simp [hu], hu, hgu,
        Nat.cast_succ, add_sub_add_right_eq_sub, Real.rpow_add ha, Real.rpow_one]; ring
    · rw [show (if X i k ω = cfg.u i then (1 : ℝ) else 0) = 0 by simp [hd, hud.symm], hd, hgd,
        add_zero, show ((k + 1 : ℕ) : ℝ) - upCount cfg X i k ω =
          ((k : ℝ) - upCount cfg X i k ω) + 1 by rw [Nat.cast_succ]; ring,
        Real.rpow_add hb, Real.rpow_one]; ring

private lemma rpow_mul_rpow_eq_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    a ^ x * b ^ y = Real.exp (x * Real.log a + y * Real.log b) := by
  rw [Real.exp_add, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, mul_comm x, mul_comm y]

private lemma jensen_rpow_upCount_le_and_lt_iff {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k)) (i : Fin n) (k : ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {F : Ω → ℝ} (hF_int : Integrable F μ)
    (hF_ae : F =ᵐ[μ] fun ω ↦ a ^ upCount cfg X i k ω * b ^ ((k : ℝ) - upCount cfg X i k ω)) :
    a ^ expectedUpCount cfg μ X i k * b ^ ((k : ℝ) - expectedUpCount cfg μ X i k) ≤
      ∫ ω, F ω ∂μ ∧
      (a ≠ b →
        (a ^ expectedUpCount cfg μ X i k * b ^ ((k : ℝ) - expectedUpCount cfg μ X i k) <
          ∫ ω, F ω ∂μ ↔ ¬ (∃ c : ℝ, upCount cfg X i k =ᵐ[μ] fun _ ↦ c))) := by
  let Z : Ω → ℝ := fun ω ↦
    upCount cfg X i k ω * Real.log a + ((k : ℝ) - upCount cfg X i k ω) * Real.log b
  have hup_int := integrable_upCount cfg μ hmeas i k
  have hsub_int : Integrable (fun ω ↦ (k : ℝ) - upCount cfg X i k ω) μ :=
    (integrable_const (k : ℝ)).sub hup_int
  have hZ_int : Integrable Z μ :=
    (hup_int.mul_const (Real.log a)).add (hsub_int.mul_const (Real.log b))
  have hZ_int_eq : ∫ ω, Z ω ∂μ = expectedUpCount cfg μ X i k * Real.log a +
      ((k : ℝ) - expectedUpCount cfg μ X i k) * Real.log b := by
    rw [integral_add (hup_int.mul_const _) (hsub_int.mul_const _), integral_mul_const,
      integral_mul_const, integral_sub (integrable_const _) hup_int, integral_const,
      probReal_univ, one_smul, integral_upCount_eq_expectedUpCount cfg μ hmeas i k]
  have hexpZ_ae : (Real.exp ∘ Z) =ᵐ[μ] F := Filter.EventuallyEq.trans
    (Filter.Eventually.of_forall fun ω ↦ (rpow_mul_rpow_eq_exp ha hb _ _).symm) hF_ae.symm
  have hbase_eq : a ^ expectedUpCount cfg μ X i k * b ^ ((k : ℝ) - expectedUpCount cfg μ X i k) =
      Real.exp (∫ ω, Z ω ∂μ) := by rw [hZ_int_eq, rpow_mul_rpow_eq_exp ha hb]
  have hint_eq : ∫ ω, Real.exp (Z ω) ∂μ = ∫ ω, F ω ∂μ := integral_congr_ae hexpZ_ae
  refine ⟨?_, fun hab ↦ ?_⟩
  · rw [hbase_eq, ← hint_eq]
    exact ConvexOn.map_integral_le strictConvexOn_exp.convexOn Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hZ_int
      (hF_int.congr hexpZ_ae.symm)
  · have hconst_iff : Z =ᵐ[μ] Function.const Ω (⨍ ω, Z ω ∂μ) ↔
        ∃ c : ℝ, upCount cfg X i k =ᵐ[μ] fun _ ↦ c := by
      refine ⟨fun hZ_const ↦ ⟨(⨍ ω, Z ω ∂μ - (k : ℝ) * Real.log b) / (Real.log a - Real.log b), ?_⟩,
        fun ⟨c, hc⟩ ↦ ?_⟩
      · filter_upwards [hZ_const] with ω hω
        dsimp only [Z, Function.const_apply] at hω
        rw [eq_div_iff (fun hzero ↦ hab (Real.log_injOn_pos ha hb (sub_eq_zero.mp hzero)))]
        linarith
      · have hZ_c : Z =ᵐ[μ] fun _ ↦ c * Real.log a + ((k : ℝ) - c) * Real.log b :=
          hc.mono fun ω hω ↦ by simp [Z, hω]
        have havg : ⨍ ω, Z ω ∂μ = c * Real.log a + ((k : ℝ) - c) * Real.log b := by
          rw [average_eq_integral, integral_congr_ae hZ_c, integral_const, probReal_univ, one_smul]
        filter_upwards [hZ_c] with ω hω; rw [havg]; exact hω
    refine ⟨fun hlt ⟨c, hc⟩ ↦ ?_, fun hnot ↦ ?_⟩
    · have hcomp : (Real.exp ∘ Z) =ᵐ[μ] fun _ ↦ Real.exp (⨍ ω, Z ω ∂μ) :=
        (hconst_iff.mpr ⟨c, hc⟩).mono fun ω hω ↦ by simp [Function.comp_apply, hω]
      have heq : ∫ ω, F ω ∂μ = Real.exp (∫ ω, Z ω ∂μ) := by
        rw [← hint_eq]; change ∫ ω, (Real.exp ∘ Z) ω ∂μ = Real.exp (∫ ω, Z ω ∂μ)
        rw [← average_eq_integral (μ := μ) (Real.exp ∘ Z), average_congr hcomp,
          average_eq_integral, integral_const, probReal_univ, one_smul, average_eq_integral]
      linarith [hbase_eq, heq, hlt]
    · rcases StrictConvexOn.ae_eq_const_or_map_average_lt strictConvexOn_exp
        Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hZ_int
        (hF_int.congr hexpZ_ae.symm) with hZ_const | hlt
      · exact absurd (hconst_iff.mp hZ_const) hnot
      · rwa [average_eq_integral, average_eq_integral, ← hbase_eq, hint_eq] at hlt

private lemma beta_gamma_jensen_props {n m : ℕ} [NeZero m] {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) (i : Fin n) (k : ℕ) :
    (betaFactor cfg μ pol X i k ≤ ∫ ω, longFactor pol X i k ω ∂μ) ∧
    (gammaFactor cfg μ pol X i k ≤ ∫ ω, shortFactor pol X i k ω ∂μ) ∧
    (0 < pol.w i →
      ((betaFactor cfg μ pol X i k < ∫ ω, longFactor pol X i k ω ∂μ) ↔
        ¬ (∃ c : ℝ, upCount cfg X i k =ᵐ[μ] fun _ ↦ c)) ∧
      ((gammaFactor cfg μ pol X i k < ∫ ω, shortFactor pol X i k ω ∂μ) ↔
        ¬ (∃ c : ℝ, upCount cfg X i k =ᵐ[μ] fun _ ↦ c))) := by
  have hl_pos := longStepFactor_pos_of_mem_Icc hbounds (hpol.2.1 i) hpol.2.2.2.2.2
  have hs_pos := shortStepFactor_pos_of_mem_Icc hbounds (hpol.2.1 i)
  have hl := jensen_rpow_upCount_le_and_lt_iff cfg μ hproc.1 i k hl_pos.1 hl_pos.2
    (integrable_longFactor cfg pol μ hproc.1 hproc.2.1 i k)
    ((ae_all_iff.mpr (hproc.2.1 i)).mono fun ω hω ↦ prod_step_eq_rpow_upCount cfg
      (fun x ↦ (1 + pol.rf) + pol.w i * (x - pol.rf)) hl_pos.1 hl_pos.2 rfl rfl
      (hbounds.u_ne_d i) (fun j _ ↦ hω j))
  have hs := jensen_rpow_upCount_le_and_lt_iff cfg μ hproc.1 i k hs_pos.1 hs_pos.2
    (integrable_shortFactor cfg pol μ hproc.1 hproc.2.1 i k)
    ((ae_all_iff.mpr (hproc.2.1 i)).mono fun ω hω ↦ prod_step_eq_rpow_upCount cfg
      (fun x ↦ 1 - pol.w i * x) hs_pos.1 hs_pos.2 rfl rfl (hbounds.u_ne_d i) (fun j _ ↦ hω j))
  have hne : 0 < pol.w i → pol.w i * (cfg.u i - cfg.d i) ≠ 0 := fun hw_pos hmul ↦ by
    rcases mul_eq_zero.mp hmul with hw0 | hud0
    · linarith
    · exact hbounds.u_ne_d i (sub_eq_zero.mp hud0)
  exact ⟨hl.1, hs.1, fun hw_pos ↦ ⟨hl.2 fun heq ↦ hne hw_pos (by linarith),
    hs.2 fun heq ↦ hne hw_pos (by linarith)⟩⟩

private lemma expectedGainLoss_sub_worstExpectedGainLoss {n m : ℕ} [NeZero m]
    (cfg : LatticeConfig n m) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) (k : ℕ) :
    expectedGainLoss μ pol X k - worstExpectedGainLoss cfg μ pol X k =
      ∑ i : Fin n, assetInitValue pol i *
        (pol.α * ((∫ ω, longFactor pol X i k ω ∂μ) - betaFactor cfg μ pol X i k) +
          (1 - pol.α) * ((∫ ω, shortFactor pol X i k ω ∂μ) - gammaFactor cfg μ pol X i k)) := by
  have hint_l := fun i ↦ integrable_longFactor cfg pol μ hproc.1 hproc.2.1 i k
  have hint_s := fun i ↦ integrable_shortFactor cfg pol μ hproc.1 hproc.2.1 i k
  let f : Fin n → Ω → ℝ := fun i ω ↦ assetInitValue pol i *
    (pol.α * longFactor pol X i k ω + (1 - pol.α) * shortFactor pol X i k ω - 1)
  have hint_f : ∀ i ∈ Finset.univ, Integrable (f i) μ := fun i _ ↦
    ((((hint_l i).const_mul pol.α).add ((hint_s i).const_mul (1 - pol.α))).sub
      (integrable_const 1)).const_mul (assetInitValue pol i)
  rw [expectedGainLoss_eq_integral_cumGainLoss μ pol k
      (integrable_totalAccount cfg pol μ hproc.1 hproc.2.1 k),
    show (∫ ω, cumGainLoss pol X k ω ∂μ) = ∫ ω, ∑ i : Fin n, f i ω ∂μ from
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        cumGainLoss_eq_sum_factors hpol X k ω),
    integral_finsetSum Finset.univ hint_f, worstExpectedGainLoss_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [f]
  rw [integral_const_mul,
    integral_sub (f := fun ω ↦ pol.α * longFactor pol X i k ω +
        (1 - pol.α) * shortFactor pol X i k ω) (g := fun _ ↦ 1)
      (((hint_l i).const_mul _).add ((hint_s i).const_mul _)) (integrable_const 1),
    integral_add (f := fun ω ↦ pol.α * longFactor pol X i k ω)
      (g := fun ω ↦ (1 - pol.α) * shortFactor pol X i k ω)
      ((hint_l i).const_mul _) ((hint_s i).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- Non-strict worst-case expected gain-loss bound: for any admissible multi-double linear policy
and generalized lattice process, $\overline{\mathcal{G}}(k)$ is bounded below by
`worstExpectedGainLoss cfg μ pol X k`. -/
theorem theorem_worst_expected_gain_loss_le {n m : ℕ} [NeZero m] {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) (k : ℕ) :
    worstExpectedGainLoss cfg μ pol X k ≤ expectedGainLoss μ pol X k := by
  suffices h : 0 ≤ expectedGainLoss μ pol X k - worstExpectedGainLoss cfg μ pol X k by linarith
  rw [expectedGainLoss_sub_worstExpectedGainLoss cfg μ hproc hpol k]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  obtain ⟨hl, hs, _⟩ := beta_gamma_jensen_props hbounds μ hproc hpol i k
  exact mul_nonneg (mul_nonneg (hpol.2.2.1 i).1 hpol.2.2.2.2.1.le)
    (add_nonneg (mul_nonneg hpol.1.1 (sub_nonneg.mpr hl))
      (mul_nonneg (sub_nonneg.mpr hpol.1.2) (sub_nonneg.mpr hs)))

/-- Exact necessary and sufficient condition for strict inequality in the worst-case expected
gain-loss bound for an interior multi-double linear policy: strict inequality holds if and only
if at least one asset with positive initial capital weight $v_i > 0$ has a non-degenerate
upward return count $H_i(k)$ (not almost surely constant). -/
theorem theorem_worst_expected_gain_loss_lt_iff {n m : ℕ} [NeZero m] {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (k : ℕ) :
    worstExpectedGainLoss cfg μ pol X k < expectedGainLoss μ pol X k ↔
      ∃ i : Fin n, 0 < pol.v i ∧ ¬ (∃ c : ℝ, upCount cfg X i k =ᵐ[μ] fun _ ↦ c) := by
  have hadm := hpol.isAdmissiblePolicy
  rw [← sub_pos, expectedGainLoss_sub_worstExpectedGainLoss cfg μ hproc hadm k,
    Finset.sum_pos_iff_of_nonneg fun i _ ↦ by
      obtain ⟨hl, hs, _⟩ := beta_gamma_jensen_props hbounds μ hproc hadm i k
      exact mul_nonneg (mul_nonneg (hadm.2.2.1 i).1 hadm.2.2.2.2.1.le)
        (add_nonneg (mul_nonneg hadm.1.1 (sub_nonneg.mpr hl))
          (mul_nonneg (sub_nonneg.mpr hadm.1.2) (sub_nonneg.mpr hs)))]
  refine ⟨fun ⟨i, _, hpos⟩ ↦ ?_, fun ⟨i, hv_pos, hnot⟩ ↦ ?_⟩
  · obtain ⟨hl_iff, hs_iff⟩ := (beta_gamma_jensen_props hbounds μ hproc hadm i k).2.2 (hpol.2.1 i).1
    have hv_pos : 0 < pol.v i := (hadm.2.2.1 i).1.lt_of_ne' fun hv0 ↦ by
      have h0 : assetInitValue pol i = 0 := show pol.v i * pol.v₀ = 0 by rw [hv0, zero_mul]
      rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hinner : 0 < pol.α * ((∫ ω, longFactor pol X i k ω ∂μ) - betaFactor cfg μ pol X i k) +
        (1 - pol.α) * ((∫ ω, shortFactor pol X i k ω ∂μ) - gammaFactor cfg μ pol X i k) := by
      by_contra! hle
      have h0 : assetInitValue pol i *
          (pol.α * ((∫ ω, longFactor pol X i k ω ∂μ) - betaFactor cfg μ pol X i k) +
            (1 - pol.α) * ((∫ ω, shortFactor pol X i k ω ∂μ) - gammaFactor cfg μ pol X i k)) ≤
          0 := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ assetInitValue pol i from mul_nonneg (hadm.2.2.1 i).1 hadm.2.2.2.2.1.le) hle
      linarith
    rcases (by by_contra! hboth; linarith [mul_nonpos_of_nonneg_of_nonpos hadm.1.1 hboth.1,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hadm.1.2) hboth.2] :
      0 < (∫ ω, longFactor pol X i k ω ∂μ) - betaFactor cfg μ pol X i k ∨
        0 < (∫ ω, shortFactor pol X i k ω ∂μ) - gammaFactor cfg μ pol X i k) with hl_gt | hs_gt
    · exact ⟨i, hv_pos, hl_iff.mp (sub_pos.mp hl_gt)⟩
    · exact ⟨i, hv_pos, hs_iff.mp (sub_pos.mp hs_gt)⟩
  · obtain ⟨hl_iff, hs_iff⟩ := (beta_gamma_jensen_props hbounds μ hproc hadm i k).2.2 (hpol.2.1 i).1
    exact ⟨i, Finset.mem_univ i, mul_pos (mul_pos hv_pos hadm.2.2.2.2.1)
      (add_pos (mul_pos hpol.1.1 (sub_pos.mpr (hl_iff.mpr hnot)))
        (mul_pos (sub_pos.mpr hpol.1.2) (sub_pos.mpr (hs_iff.mpr hnot))))⟩

/-- Strict inequality in the worst-case expected gain-loss bound whenever conditional upward
return probabilities lie strictly in `(0, 1)` on binary histories and $1 \le k \le m + 1$. -/
theorem theorem_worst_expected_gain_loss_lt_of_strictCondProb {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hcfg : IsAdmissibleLatticeConfig cfg)
    (hstrict : HasStrictCondProb cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    worstExpectedGainLoss cfg μ pol X k < expectedGainLoss μ pol X k := by
  rw [theorem_worst_expected_gain_loss_lt_iff hcfg.1 μ hproc hpol k]
  obtain ⟨i, hv_pos⟩ := hpol.isAdmissiblePolicy.exists_v_pos
  refine ⟨i, hv_pos, ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m); have hsm : s ≤ m := by omega
  rintro ⟨c, hc⟩
  let A : Set Ω := {ω | X i s ω = cfg.u i}; let ind : Ω → ℝ := A.indicator 1
  have hind_ae : ind =ᵐ[μ] fun ω ↦ c - upCount cfg X i s ω := by
    filter_upwards [hc] with ω hω
    have heq_if : ind ω = if X i s ω = cfg.u i then (1 : ℝ) else 0 := by
      by_cases hmem : ω ∈ A
      · have hx : X i s ω = cfg.u i := hmem; simp [ind, Set.indicator_of_mem hmem, hx]
      · have hx : X i s ω ≠ cfg.u i := hmem; simp [ind, Set.indicator_of_notMem hmem, hx]
    rw [upCount_succ] at hω; linarith
  let G : (Fin n → Fin m → ℝ) → ℝ := fun h ↦ ∑ j ∈ Finset.range s,
    if h i ⟨min (s - j - 1) (m - 1), by omega⟩ = cfg.u i then (1 : ℝ) else 0
  have hG_meas : Measurable G := Finset.measurable_sum (Finset.range s) fun j _ ↦ by
    have hcoord : Measurable
        (fun h : Fin n → Fin m → ℝ ↦ h i ⟨min (s - j - 1) (m - 1), by omega⟩) :=
      (measurable_pi_apply _).comp (measurable_pi_apply i)
    exact Measurable.ite (hcoord (measurableSet_singleton (cfg.u i)))
      measurable_const measurable_const
  have hup_eq : upCount cfg X i s = fun ω ↦ G (pastHistory cfg X s ω) := by
    ext ω; simp only [upCount_def, G]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < s := Finset.mem_range.mp hj
    have hmin : min (s - j - 1) (m - 1) = s - j - 1 := Nat.min_eq_left (by omega)
    rw [pastHistory_apply, show ((s : ℤ) - ((⟨min (s - j - 1) (m - 1), by omega⟩ : Fin m).val +
      1 : ℤ)) = (j : ℤ) by dsimp only; omega, extendedReturn_ofNat]
  have hg_meas : Measurable[historySigma cfg X s] (fun ω ↦ c - upCount cfg X i s ω) := by
    rw [show (fun ω ↦ c - upCount cfg X i s ω) = (fun h ↦ c - G h) ∘ pastHistory cfg X s by
      ext ω; simp [hup_eq]]
    exact (measurable_const.sub hG_meas).comp (Measurable.of_comap_le le_rfl)
  have hcond_eq : ind =ᵐ[μ] fun ω ↦ condUpProb cfg (pastHistory cfg X s ω) i := by
    have h1 := condExp_congr_ae (m := historySigma cfg X s) hind_ae
    rw [condExp_of_stronglyMeasurable (historySigma_le cfg hproc.1 s) hg_meas.stronglyMeasurable
      ((integrable_const c).sub (integrable_upCount cfg μ hproc.1 i s))] at h1
    exact hind_ae.trans (h1.symm.trans (hproc.2.2 i s))
  obtain ⟨_, h⟩ := (by
    filter_upwards [hcond_eq, ae_all_iff.mpr fun r ↦ ae_all_iff.mpr (hproc.2.1 r)] with ω hω hbin
    have hhist : IsBinaryHistory cfg (pastHistory cfg X s ω) := fun r j ↦ by
      by_cases h0 : 0 ≤ (s : ℤ) - (j.val + 1 : ℤ)
      · rw [pastHistory_apply, show (s : ℤ) - (j.val + 1 : ℤ) = ((s - j.val - 1 : ℕ) : ℤ) by
          omega, extendedReturn_ofNat]; exact hbin r _
      · have hlt : j.val - s < m := by omega
        rw [pastHistory_apply, show (s : ℤ) - (j.val + 1 : ℤ) =
          -((⟨j.val - s, hlt⟩ : Fin m).val + 1 : ℤ) by dsimp only; omega, extendedReturn_neg_succ]
        exact hcfg.2.1 r _
    have hstrict_ω := hstrict _ hhist i; rw [← hω] at hstrict_ω
    by_cases hmem : ω ∈ A
    · simp [ind, Set.indicator_of_mem hmem] at hstrict_ω
    · simp [ind, Set.indicator_of_notMem hmem] at hstrict_ω : ∀ᵐ ω ∂μ, False).exists
  exact h

/-- Strict inequality in the worst-case expected gain-loss bound whenever at least one asset with
positive initial capital weight $v_i > 0$ has non-integer expected upward return count
$\mathbb{E}[H_i(k)] \notin \mathbb{N}$. -/
theorem theorem_worst_expected_gain_loss_lt_of_non_nat_expectedUpCount {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (k : ℕ)
    (hnon_nat : ∃ i : Fin n, 0 < pol.v i ∧ ∀ r : ℕ, expectedUpCount cfg μ X i k ≠ (r : ℝ)) :
    worstExpectedGainLoss cfg μ pol X k < expectedGainLoss μ pol X k := by
  rw [theorem_worst_expected_gain_loss_lt_iff hbounds μ hproc hpol k]
  obtain ⟨i, hv_pos, hne⟩ := hnon_nat
  refine ⟨i, hv_pos, fun ⟨c, hc⟩ ↦ ?_⟩; obtain ⟨ω₀, hω₀⟩ := hc.exists
  obtain ⟨r, hr⟩ : ∃ r : ℕ, upCount cfg X i k ω₀ = (r : ℝ) := by
    classical
    refine ⟨(Finset.filter (fun j ↦ X i j ω₀ = cfg.u i) (Finset.range k)).card, ?_⟩
    rw [upCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> norm_num
  exact hne r ((by rw [← integral_upCount_eq_expectedUpCount cfg μ hproc.1 i k,
    integral_congr_ae hc, integral_const, probReal_univ, one_smul] :
      expectedUpCount cfg μ X i k = c).trans (hω₀.symm.trans hr))

/-- Deterministic alternating binary lattice configuration (`n = 1, m = 1`) with boundary
conditional probabilities in `{0, 1}` used to witness equality in the worst-case expected
gain-loss bound. -/
noncomputable def counterexampleConfig : LatticeConfig 1 1 where
  u := ![(1 : ℝ) / 2]; d := ![-(1 : ℝ) / 2]
  Φ := ![![(1 : ℝ) / 2, -1]]; Γ := ![![0]]; xInit := ![![-(1 : ℝ) / 2]]

/-- Deterministic alternating binary return process $X_0(k) = (-1)^k / 2$ on `Unit`. -/
noncomputable def counterexampleProcess : Fin 1 → ℕ → Unit → ℝ :=
  fun _ k _ ↦ if k % 2 = 0 then (1 : ℝ) / 2 else -(1 : ℝ) / 2

/-- Interior symmetric double linear policy with $w_0 = 1/2$, $\alpha = 1/2$, $V_0 = 1$, and
$r_f = 0$. -/
noncomputable def counterexamplePolicy : DoubleLinearPolicy 1 where
  α := 1 / 2; w := ![(1 : ℝ) / 2]; v := ![1]; v₀ := 1; rf := 0

private lemma counterexampleConfig_admissible :
    IsAdmissibleLatticeConfig counterexampleConfig := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun h hh i ↦ ?_⟩
  · fin_cases i; dsimp [counterexampleConfig]; norm_num
  · fin_cases i; fin_cases j; right; simp [counterexampleConfig]
  · fin_cases i; rw [condUpProb_def]
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one]
    dsimp [counterexampleConfig]
    rcases hh 0 0 with hu | hd
    · simp only [counterexampleConfig, Matrix.cons_val_zero] at hu; rw [hu]; norm_num
    · simp only [counterexampleConfig, Matrix.cons_val_zero] at hd; rw [hd]; norm_num

private lemma counterexampleProcess_isGeneralized :
    IsGeneralizedLatticeProcess counterexampleConfig (Measure.dirac ()) counterexampleProcess := by
  refine ⟨fun _ _ ↦ Measurable.of_discrete, fun i k ↦ Filter.Eventually.of_forall fun _ ↦ ?_,
    fun i k ↦ ?_⟩
  · fin_cases i; by_cases hk : k % 2 = 0
    · left; simp [counterexampleProcess, counterexampleConfig, hk]
    · right; simp [counterexampleProcess, counterexampleConfig, hk]
  · fin_cases i; dsimp only
    let f : Unit → ℝ :=
      Set.indicator {ω : Unit | counterexampleProcess 0 k ω = counterexampleConfig.u 0} 1
    have hsm : StronglyMeasurable[historySigma counterexampleConfig counterexampleProcess k] f := by
      have hmeas : @Measurable Unit ℝ
          (historySigma counterexampleConfig counterexampleProcess k) _ f := by
        intro s _; by_cases hmem : f () ∈ s
        · rw [show f ⁻¹' s = Set.univ by ext ω; cases ω; simp [hmem]]
          exact @MeasurableSet.univ _ (historySigma counterexampleConfig counterexampleProcess k)
        · rw [show f ⁻¹' s = ∅ by ext ω; cases ω; simp [hmem]]
          exact @MeasurableSet.empty _ (historySigma counterexampleConfig counterexampleProcess k)
      exact hmeas.stronglyMeasurable
    change (Measure.dirac ())[f | historySigma counterexampleConfig counterexampleProcess k] =ᵐ[_] _
    rw [condExp_of_stronglyMeasurable
      (historySigma_le counterexampleConfig (fun _ _ ↦ Measurable.of_discrete) k) hsm
      ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete)]
    refine Filter.Eventually.of_forall fun ω ↦ ?_; cases ω; dsimp only
    cases k with
    | zero =>
      rw [condUpProb_def]
      simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, pastHistory_apply]; norm_num
      rw [show extendedReturn counterexampleConfig counterexampleProcess 0 (-1) () = -(1 : ℝ) / 2
        by simpa [counterexampleConfig] using
          extendedReturn_neg_succ counterexampleConfig counterexampleProcess 0 (0 : Fin 1) ()]
      dsimp only [f]
      rw [Set.indicator_of_mem (by simp [counterexampleProcess, counterexampleConfig]),
        Pi.one_apply]
      dsimp [counterexampleConfig]; norm_num
    | succ s =>
      rw [condUpProb_def]
      simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, pastHistory_apply,
        show ((s + 1 : ℕ) : ℤ) - ((0 : Fin 1).val + 1 : ℤ) = (s : ℤ) by simp,
        extendedReturn_ofNat]
      by_cases hmod : (s + 1) % 2 = 0
      · have hs_mod : ¬ (s % 2 = 0) := by omega
        dsimp only [f]
        rw [Set.indicator_of_mem (by simp [counterexampleProcess, counterexampleConfig, hmod]),
          Pi.one_apply]
        simp only [counterexampleProcess, hs_mod, ↓reduceIte]
        dsimp [counterexampleConfig]; norm_num
      · have hs_mod : s % 2 = 0 := by omega
        dsimp only [f]
        rw [Set.indicator_of_notMem (by
          dsimp [counterexampleProcess, counterexampleConfig]; rw [ite_eq_right hmod]; norm_num)]
        simp only [counterexampleProcess, hs_mod, ↓reduceIte]
        dsimp [counterexampleConfig]; norm_num

private lemma counterexamplePolicy_interior : IsInteriorPolicy counterexamplePolicy :=
  ⟨by dsimp [counterexamplePolicy]; norm_num,
    fun i ↦ by fin_cases i; dsimp [counterexamplePolicy]; norm_num,
    fun i ↦ by fin_cases i; dsimp [counterexamplePolicy]; norm_num,
    by simp [counterexamplePolicy], by dsimp [counterexamplePolicy]; norm_num,
    by dsimp [counterexamplePolicy]; norm_num⟩

private lemma counterexample_expectedUpCount :
    expectedUpCount counterexampleConfig (Measure.dirac ()) counterexampleProcess 0 2 =
      (2 : ℝ) / 2 := by
  rw [expectedUpCount_succ, expectedUpCount_succ, expectedUpCount_zero, upProb_ofNat, upProb_ofNat,
    show {ω : Unit | counterexampleProcess 0 0 ω = counterexampleConfig.u 0} = Set.univ by
      ext ω; simp [counterexampleProcess, counterexampleConfig],
    show {ω : Unit | counterexampleProcess 0 1 ω = counterexampleConfig.u 0} = ∅ by
      ext ω; dsimp [counterexampleProcess, counterexampleConfig]; norm_num]
  simp [Measure.real]

private lemma counterexample_expectedGainLoss_val :
    expectedGainLoss (Measure.dirac ()) counterexamplePolicy counterexampleProcess 2 =
      -(1 : ℝ) / 16 := by
  rw [expectedGainLoss_eq_integral_cumGainLoss _ _ 2 (integrable_totalAccount
      counterexampleConfig counterexamplePolicy _ counterexampleProcess_isGeneralized.1
      counterexampleProcess_isGeneralized.2.1 2), integral_dirac,
    cumGainLoss_eq_sum_factors counterexamplePolicy_interior.isAdmissiblePolicy]
  simp only [Fin.sum_univ_one]
  rw [longFactor_succ, longFactor_succ, longFactor_zero,
    shortFactor_succ, shortFactor_succ, shortFactor_zero,
    show assetInitValue counterexamplePolicy 0 = 1 from by change (1 : ℝ) * 1 = 1; norm_num]
  dsimp [counterexampleProcess, counterexamplePolicy]; norm_num

private lemma counterexample_worstExpectedGainLoss_val :
    worstExpectedGainLoss counterexampleConfig (Measure.dirac ()) counterexamplePolicy
      counterexampleProcess 2 = -(1 : ℝ) / 16 := by
  rw [worstExpectedGainLoss_def, Fin.sum_univ_one,
    show assetInitValue counterexamplePolicy 0 = 1 from by change (1 : ℝ) * 1 = 1; norm_num,
    betaFactor_def, gammaFactor_def, counterexample_expectedUpCount]
  dsimp [counterexamplePolicy, counterexampleConfig]; norm_num

/-- Counterexample showing that strict inequality in the worst-case expected gain-loss bound
can fail when conditional upward probabilities take boundary values in `{0, 1}`: on the
deterministic alternating process `counterexampleProcess`, equality holds with
$\overline{\mathcal{G}}(2) = -1 / 16$. -/
theorem counterexample_thm_worst_expected_gain_loss_strict :
    IsAdmissibleLatticeConfig counterexampleConfig ∧
    IsGeneralizedLatticeProcess counterexampleConfig (Measure.dirac ()) counterexampleProcess ∧
    IsInteriorPolicy counterexamplePolicy ∧
    expectedGainLoss (Measure.dirac ()) counterexamplePolicy counterexampleProcess 2 =
      worstExpectedGainLoss counterexampleConfig (Measure.dirac ()) counterexamplePolicy
        counterexampleProcess 2 ∧
    expectedGainLoss (Measure.dirac ()) counterexamplePolicy counterexampleProcess 2 =
      -(1 : ℝ) / 16 :=
  ⟨counterexampleConfig_admissible, counterexampleProcess_isGeneralized,
    counterexamplePolicy_interior,
    counterexample_expectedGainLoss_val.trans counterexample_worstExpectedGainLoss_val.symm,
    counterexample_expectedGainLoss_val⟩

end WorstCaseGainLoss

section SpecialCasesCorollary

/-- Elementary two-sided binomial-type lower bound $(1 + z)^k + (1 - z)^k > 2$ for $z \ne 0$,
$|z| < 1$, and $k > 1$. -/
theorem one_add_pow_add_one_sub_pow_gt_two {z : ℝ} (hz0 : z ≠ 0) (hz1 : |z| < 1) {k : ℕ}
    (hk : 1 < k) : 2 < (1 + z) ^ k + (1 - z) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, show (1 + z) ^ 2 + (1 - z) ^ 2 = 2 + 2 * z ^ 2 by ring]
    linarith [sq_pos_of_ne_zero hz0]
  | succ m ih =>
    have hz_abs := abs_lt.mp hz1
    rw [show (1 + z) ^ (m + 2 + 1) + (1 - z) ^ (m + 2 + 1) =
      ((1 + z) ^ (m + 2) + (1 - z) ^ (m + 2)) + z * ((1 + z) ^ (m + 2) - (1 - z) ^ (m + 2)) by
        rw [pow_succ', pow_succ']; ring]
    linarith [ih (by omega), (by
      rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
      · rw [show z * ((1 + z) ^ (m + 2) - (1 - z) ^ (m + 2)) =
          (-z) * ((1 - z) ^ (m + 2) - (1 + z) ^ (m + 2)) by ring]
        exact mul_pos (neg_pos.mpr hz_neg) (sub_pos.mpr
          (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega : m + 2 ≠ 0)))
      · exact absurd rfl hz0
      · exact mul_pos hz_pos (sub_pos.mpr
          (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega : m + 2 ≠ 0))) :
      0 < z * ((1 + z) ^ (m + 2) - (1 - z) ^ (m + 2)))]

private lemma betaFactor_ge_zero_rf_of_mem_Icc {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {pol : DoubleLinearPolicy n} (X : Fin n → ℕ → Ω → ℝ) {i : Fin n}
    (hw : pol.w i ∈ Set.Icc 0 1) (hrf : 0 ≤ pol.rf) (k : ℕ)
    (hE : expectedUpCount cfg μ X i k ∈ Set.Icc 0 (k : ℝ)) :
    (1 + pol.w i * cfg.u i) ^ expectedUpCount cfg μ X i k *
      (1 + pol.w i * cfg.d i) ^ ((k : ℝ) - expectedUpCount cfg μ X i k) ≤
      betaFactor cfg μ pol X i k := by
  have hpos0 : 0 < 1 + pol.w i * cfg.u i ∧ 0 < 1 + pol.w i * cfg.d i := by
    simpa using longStepFactor_pos_of_mem_Icc hbounds (pol := { pol with rf := 0 }) hw le_rfl
  have hu_le : 1 + pol.w i * cfg.u i ≤ (1 + pol.rf) + pol.w i * (cfg.u i - pol.rf) := by
    linarith [mul_nonneg (sub_nonneg.mpr hw.2) hrf, show ((1 + pol.rf) +
      pol.w i * (cfg.u i - pol.rf)) - (1 + pol.w i * cfg.u i) = (1 - pol.w i) * pol.rf by ring]
  have hd_le : 1 + pol.w i * cfg.d i ≤ (1 + pol.rf) + pol.w i * (cfg.d i - pol.rf) := by
    linarith [mul_nonneg (sub_nonneg.mpr hw.2) hrf, show ((1 + pol.rf) +
      pol.w i * (cfg.d i - pol.rf)) - (1 + pol.w i * cfg.d i) = (1 - pol.w i) * pol.rf by ring]
  rw [betaFactor_def]
  exact mul_le_mul (Real.rpow_le_rpow hpos0.1.le hu_le hE.1)
    (Real.rpow_le_rpow hpos0.2.le hd_le (sub_nonneg.mpr hE.2))
    (Real.rpow_nonneg hpos0.2.le _) (Real.rpow_nonneg (hpos0.1.le.trans hu_le) _)

/-- Monotonicity of $\beta_i(k)$ with respect to a nonnegative risk-free rate $r_f \ge 0$. -/
theorem betaFactor_ge_zero_rf {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {pol : DoubleLinearPolicy n} (X : Fin n → ℕ → Ω → ℝ)
    {i : Fin n} (hw : pol.w i ∈ Set.Icc 0 1) (hrf : 0 ≤ pol.rf) (k : ℕ) :
    (1 + pol.w i * cfg.u i) ^ expectedUpCount cfg μ X i k *
      (1 + pol.w i * cfg.d i) ^ ((k : ℝ) - expectedUpCount cfg μ X i k) ≤
      betaFactor cfg μ pol X i k :=
  betaFactor_ge_zero_rf_of_mem_Icc hbounds μ X hw hrf k
    ⟨expectedUpCount_nonneg cfg μ X i k, expectedUpCount_le cfg μ X i k⟩

private lemma pos_expectedGainLoss_of_sum_gt_two {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (k : ℕ)
    (hgt : ∀ i : Fin n, 2 < betaFactor cfg μ pol X i k + gammaFactor cfg μ pol X i k) :
    0 < expectedGainLoss μ pol X k := by
  have hadm := hpol.isAdmissiblePolicy
  have hterm : ∀ i : Fin n, pol.α * (betaFactor cfg μ pol X i k - 1) +
      (1 - pol.α) * (gammaFactor cfg μ pol X i k - 1) =
      (betaFactor cfg μ pol X i k + gammaFactor cfg μ pol X i k - 2) / 2 := fun i ↦ by
    rw [hα]; ring
  obtain ⟨i₀, hv₀⟩ := hadm.exists_v_pos
  exact (by
    rw [worstExpectedGainLoss_def, Finset.sum_pos_iff_of_nonneg fun i _ ↦ by
      rw [hterm i]
      exact mul_nonneg (mul_nonneg (hadm.2.2.1 i).1 hadm.2.2.2.2.1.le) (by linarith [hgt i])]
    exact ⟨i₀, Finset.mem_univ i₀, by
      rw [hterm i₀]; exact mul_pos (mul_pos hv₀ hadm.2.2.2.2.1) (by linarith [hgt i₀])⟩ :
    0 < worstExpectedGainLoss cfg μ pol X k).trans_le
    (theorem_worst_expected_gain_loss_le hbounds μ hproc hadm k)

/-- Special case of positive expected profit: for an interior policy with $\alpha = 1 / 2$ and
$k > 1$, if $\mathbb{E}[H_i(k)] \in \{0, k\}$ for every asset $i$, then
$\overline{\mathcal{G}}(k) > 0$. -/
theorem corollary_some_special_cases_i {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) {k : ℕ} (hk : 1 < k)
    (hE : ∀ i, expectedUpCount cfg μ X i k = 0 ∨ expectedUpCount cfg μ X i k = k) :
    0 < expectedGainLoss μ pol X k := by
  refine pos_expectedGainLoss_of_sum_gt_two hbounds μ hproc hpol hα k fun i ↦ ?_
  have hw := hpol.2.1 i; have hi := hbounds i
  have hbeta := betaFactor_ge_zero_rf hbounds μ X (Set.Ioo_subset_Icc_self hw) hpol.2.2.2.2.2 k
  rcases hE i with h0 | hk_eq
  · rw [h0, Real.rpow_zero, one_mul, sub_zero, Real.rpow_natCast] at hbeta
    rw [gammaFactor_def, h0, Real.rpow_zero, one_mul, sub_zero, Real.rpow_natCast]
    linarith [one_add_pow_add_one_sub_pow_gt_two (mul_ne_zero hw.1.ne' hi.2.1.ne)
      (by rw [abs_mul, abs_of_pos hw.1, abs_of_neg hi.2.1]; nlinarith [hw.2, hi.1]) hk]
  · rw [hk_eq, sub_self, Real.rpow_zero, mul_one, Real.rpow_natCast] at hbeta
    rw [gammaFactor_def, hk_eq, sub_self, Real.rpow_zero, mul_one, Real.rpow_natCast]
    linarith [one_add_pow_add_one_sub_pow_gt_two (mul_ne_zero hw.1.ne' hi.2.2.1.ne')
      (by rw [abs_mul, abs_of_pos hw.1, abs_of_pos hi.2.2.1]; nlinarith [hw.2, hi.2.2.2]) hk]

/-- Special case of positive expected profit: for an interior policy with $\alpha = 1 / 2$ and
$k > 1$, if $\mathbb{E}[H_i(k)] \in (0, k)$ and the zero-rate growth sum exceeds $2$ for every
asset $i$, then $\overline{\mathcal{G}}(k) > 0$. -/
theorem corollary_some_special_cases_ii {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) {k : ℕ}
    (hE : ∀ i, expectedUpCount cfg μ X i k ∈ Set.Ioo (0 : ℝ) (k : ℝ))
    (hgt : ∀ i, 2 <
      (1 + pol.w i * cfg.u i) ^ expectedUpCount cfg μ X i k *
        (1 + pol.w i * cfg.d i) ^ ((k : ℝ) - expectedUpCount cfg μ X i k) +
      (1 - pol.w i * cfg.u i) ^ expectedUpCount cfg μ X i k *
        (1 - pol.w i * cfg.d i) ^ ((k : ℝ) - expectedUpCount cfg μ X i k)) :
    0 < expectedGainLoss μ pol X k := by
  refine pos_expectedGainLoss_of_sum_gt_two hbounds μ hproc hpol hα k fun i ↦ ?_
  have hbeta := betaFactor_ge_zero_rf_of_mem_Icc hbounds μ X
    (Set.Ioo_subset_Icc_self (hpol.2.1 i)) hpol.2.2.2.2.2 k (Set.Ioo_subset_Icc_self (hE i))
  rw [gammaFactor_def]; linarith [hgt i, hbeta]

end SpecialCasesCorollary

section PositiveExpectedProfits

private lemma rpow_add_mul_rpow_sub {p q m ε : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p ^ (m + ε) * q ^ (m - ε) = (p * q) ^ m * (p / q) ^ ε := by
  rw [Real.rpow_add hp, Real.rpow_sub hq, Real.mul_rpow hp.le hq.le, Real.div_rpow hp.le hq.le]
  ring

private lemma rpow_sub_mul_rpow_add {p q m ε : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p ^ (m - ε) * q ^ (m + ε) = (p * q) ^ m * (q / p) ^ ε := by
  rw [mul_comm (p ^ (m - ε)), rpow_add_mul_rpow_sub hq hp, mul_comm q p]

private lemma sum_beta_gamma_gt_two_of_expSumInv_lt {n m : ℕ} {cfg : LatticeConfig n m}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {pol : DoubleLinearPolicy n}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) {a b B ε : ℝ}
    (hopp : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hB_pos : 0 < B) (hy_ge : 2 ≤ 2 / B ^ ((k : ℝ) / 2))
    (hε : expSumInv a b (2 / B ^ ((k : ℝ) / 2)) < ε)
    (hbeta : B ^ ((k : ℝ) / 2) * a ^ ε ≤ betaFactor cfg μ pol X i k)
    (hgamma : B ^ ((k : ℝ) / 2) * b ^ ε ≤ gammaFactor cfg μ pol X i k) :
    2 < betaFactor cfg μ pol X i k + gammaFactor cfg μ pol X i k := by
  have hB_pow : 0 < B ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hB_pos _
  calc (2 : ℝ) = B ^ ((k : ℝ) / 2) * (2 / B ^ ((k : ℝ) / 2)) := (mul_div_cancel₀ 2 hB_pow.ne').symm
    _ < B ^ ((k : ℝ) / 2) * expSum a b ε := mul_lt_mul_of_pos_left
        (((expSumInv_lt_iff hopp ((expSum_min_le_two hopp).trans hy_ge)).mp hε).2) hB_pow
    _ = B ^ ((k : ℝ) / 2) * a ^ ε + B ^ ((k : ℝ) / 2) * b ^ ε := by rw [expSum_apply, mul_add]
    _ ≤ betaFactor cfg μ pol X i k + gammaFactor cfg μ pol X i k := add_le_add hbeta hgamma

private lemma pos_profits_i_params {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} (hpol : IsInteriorPolicy pol)
    {k : ℕ} (hk : 1 < k) {i : Fin n} (hu : -cfg.d i < cfg.u i) :
    let δ := cfg.u i + cfg.d i
    let a := (1 - pol.w i * cfg.d i + pol.w i * δ) / (1 + pol.w i * cfg.d i)
    let b := (1 + pol.w i * cfg.d i - pol.w i * δ) / (1 - pol.w i * cfg.d i)
    let bS := 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ + (pol.w i) ^ 2 * δ * cfg.d i
    let y := 2 / bS ^ ((k : ℝ) / 2)
    ((1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) ∧ a * b < 1 ∧ 0 < bS ∧ 2 ≤ y ∧
      bS ≤ 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 + pol.w i * δ + (pol.w i) ^ 2 * δ * cfg.d i := by
  intro δ a b bS y
  have hi := hbounds i; have hw := hpol.2.1 i
  have hpos0 : 0 < 1 + pol.w i * cfg.u i ∧ 0 < 1 + pol.w i * cfg.d i := by
    simpa using longStepFactor_pos_of_mem_Icc hbounds
      (pol := { pol with rf := 0 }) (Set.Ioo_subset_Icc_self hw) le_rfl
  have hs0 := shortStepFactor_pos_of_mem_Icc hbounds (Set.Ioo_subset_Icc_self hw)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have ha_eq : a = (1 + pol.w i * cfg.u i) / (1 + pol.w i * cfg.d i) := by dsimp [a, δ]; ring_nf
  have hb_eq : b = (1 - pol.w i * cfg.u i) / (1 - pol.w i * cfg.d i) := by dsimp [b, δ]; ring_nf
  have hab : a * b < 1 := by
    rw [ha_eq, hb_eq, div_mul_div_comm, div_lt_one (mul_pos hpos0.2 hs0.2)]
    linarith [mul_pos (sq_pos_of_pos hw.1) (mul_pos hδ (hbounds.u_sub_d_pos i)),
      show (1 + pol.w i * cfg.d i) * (1 - pol.w i * cfg.d i) -
        (1 + pol.w i * cfg.u i) * (1 - pol.w i * cfg.u i) =
        (pol.w i) ^ 2 * (δ * (cfg.u i - cfg.d i)) by dsimp only [δ]; ring]
  have hbS_pos : 0 < bS := by
    rw [show bS = (1 - pol.w i * cfg.u i) * (1 - pol.w i * cfg.d i) by dsimp [bS, δ]; ring]
    exact mul_pos hs0.1 hs0.2
  have hbS_lt_one : bS < 1 := by
    linarith [mul_pos (sq_pos_of_pos hw.1) (sq_pos_of_neg hi.2.1), mul_pos (mul_pos hw.1 hδ) hs0.2,
      show 1 - bS = (pol.w i) ^ 2 * (cfg.d i) ^ 2 + pol.w i * δ * (1 - pol.w i * cfg.d i) by
        dsimp only [bS, δ]; ring]
  have hpow_pos := Real.rpow_pos_of_pos hbS_pos ((k : ℝ) / 2)
  have hpow_lt := Real.rpow_lt_one hbS_pos.le hbS_lt_one
    (by have : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr hk; linarith : 0 < (k : ℝ) / 2)
  exact ⟨Or.inl ⟨by rw [ha_eq, one_lt_div hpos0.2]; nlinarith [hw.1, hi.2.1, hi.2.2.1],
      by rw [hb_eq]; exact div_pos hs0.1 hs0.2,
      by rw [hb_eq, div_lt_one hs0.2]; nlinarith [hw.1, hi.2.1, hi.2.2.1]⟩,
    hab, hbS_pos, by dsimp only [y]; rw [le_div_iff₀ hpow_pos]; linarith,
    by dsimp only [bS, δ]; nlinarith [hw.1]⟩

private lemma pos_profits_of_factors {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (k : ℕ)
    (hstep : ∀ i : Fin n, ∃ (a b B ε : ℝ),
      ((1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) ∧ 0 < B ∧
        2 ≤ 2 / B ^ ((k : ℝ) / 2) ∧ expSumInv a b (2 / B ^ ((k : ℝ) / 2)) < ε ∧
        B ^ ((k : ℝ) / 2) * a ^ ε ≤ betaFactor cfg μ pol X i k ∧
        B ^ ((k : ℝ) / 2) * b ^ ε ≤ gammaFactor cfg μ pol X i k) :
    0 < expectedGainLoss μ pol X k := by
  refine pos_expectedGainLoss_of_sum_gt_two hbounds μ hproc hpol hα k fun i ↦ ?_
  obtain ⟨a, b, B, ε, hopp, hB_pos, hy_ge, hε, hbeta, hgamma⟩ := hstep i
  exact sum_beta_gamma_gt_two_of_expSumInv_lt μ X i k hopp hB_pos hy_ge hε hbeta hgamma

/-- Positivity and strict ordering $\varepsilon_i^* > 0$ and $\varepsilon_i^* < \theta^{-1}(y_i)$
for the upward-trend threshold parameters ($u_i > -d_i$). -/
theorem theorem_positive_expected_profits_threshold_i {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} (hpol : IsInteriorPolicy pol)
    {k : ℕ} (hk : 1 < k) (i : Fin n) (hu : -cfg.d i < cfg.u i) :
    let δ := cfg.u i + cfg.d i
    let a := (1 - pol.w i * cfg.d i + pol.w i * δ) / (1 + pol.w i * cfg.d i)
    let b := (1 + pol.w i * cfg.d i - pol.w i * δ) / (1 - pol.w i * cfg.d i)
    let y := 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ +
      (pol.w i) ^ 2 * δ * cfg.d i) ^ ((k : ℝ) / 2)
    0 < expSumMinPt a b ∧ expSumMinPt a b < expSumInv a b y := by
  obtain ⟨hopp, hab, _, hy_ge, _⟩ := pos_profits_i_params hbounds hpol hk hu
  exact ⟨(expSumMinPt_pos_iff hopp).mpr hab, expSumMinPt_lt_expSumInv_of_two_le hopp hab hy_ge⟩

/-- Positive expected profit under a clear upward trend: if $u_i > -d_i$ and
$\mathbb{E}[H_i(k)] = k / 2 + \varepsilon_i$ with $\varepsilon_i > \theta^{-1}(y_i)$ for all $i$,
then $\overline{\mathcal{G}}(k) > 0$. -/
theorem theorem_positive_expected_profits_i {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (k : ℕ) (hk : 1 < k)
    (hu : ∀ i, -cfg.d i < cfg.u i) (ε : Fin n → ℝ)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2 + ε i)
    (hε : ∀ i,
      let δ := cfg.u i + cfg.d i
      let a := (1 - pol.w i * cfg.d i + pol.w i * δ) / (1 + pol.w i * cfg.d i)
      let b := (1 + pol.w i * cfg.d i - pol.w i * δ) / (1 - pol.w i * cfg.d i)
      let y := 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ +
        (pol.w i) ^ 2 * δ * cfg.d i) ^ ((k : ℝ) / 2)
      expSumInv a b y < ε i) :
    0 < expectedGainLoss μ pol X k := by
  refine pos_profits_of_factors hbounds μ hproc hpol hα k fun i ↦ ?_
  set δ := cfg.u i + cfg.d i
  set a := (1 - pol.w i * cfg.d i + pol.w i * δ) / (1 + pol.w i * cfg.d i)
  set b := (1 + pol.w i * cfg.d i - pol.w i * δ) / (1 - pol.w i * cfg.d i)
  set bS := 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ + (pol.w i) ^ 2 * δ * cfg.d i
  obtain ⟨hopp, _, hbS_pos, hy_ge, hb_le⟩ := pos_profits_i_params hbounds hpol hk (hu i)
  have hpos0 : 0 < 1 + pol.w i * cfg.u i ∧ 0 < 1 + pol.w i * cfg.d i := by
    simpa using longStepFactor_pos_of_mem_Icc hbounds
      (pol := { pol with rf := 0 }) (Set.Ioo_subset_Icc_self (hpol.2.1 i)) le_rfl
  have hs0 := shortStepFactor_pos_of_mem_Icc hbounds (Set.Ioo_subset_Icc_self (hpol.2.1 i))
  have hk_sub : (k : ℝ) - expectedUpCount cfg μ X i k = (k : ℝ) / 2 - ε i := by rw [hE i]; ring
  have ha_eq : (1 + pol.w i * cfg.u i) / (1 + pol.w i * cfg.d i) = a := by dsimp [a, δ]; ring_nf
  have hbeta_ge := betaFactor_ge_zero_rf hbounds μ X (Set.Ioo_subset_Icc_self (hpol.2.1 i))
    hpol.2.2.2.2.2 k
  rw [hk_sub, hE i, rpow_add_mul_rpow_sub hpos0.1 hpos0.2, ha_eq,
    show (1 + pol.w i * cfg.u i) * (1 + pol.w i * cfg.d i) = 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 +
      pol.w i * δ + (pol.w i) ^ 2 * δ * cfg.d i by dsimp only [δ]; ring] at hbeta_ge
  exact ⟨a, b, bS, ε i, hopp, hbS_pos, hy_ge, hε i,
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbS_pos.le hb_le (by positivity))
      (Real.rpow_nonneg (ha_eq ▸ div_pos hpos0.1 hpos0.2).le _)).trans hbeta_ge,
    by rw [gammaFactor_def, hk_sub, hE i, rpow_add_mul_rpow_sub hs0.1 hs0.2,
      show (1 - pol.w i * cfg.u i) / (1 - pol.w i * cfg.d i) = b by dsimp [b, δ]; ring_nf,
      show (1 - pol.w i * cfg.u i) * (1 - pol.w i * cfg.d i) = bS by dsimp only [bS, δ]; ring]⟩

/-- First-order optimality variant of the upward-trend positive expected profit theorem,
taking an explicit stationary point $\varepsilon_i^*$ satisfying the first-order condition. -/
theorem theorem_positive_expected_profits_i_foc {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (k : ℕ) (hk : 1 < k)
    (hu : ∀ i, -cfg.d i < cfg.u i) (ε εStar : Fin n → ℝ)
    (hfoc : ∀ i,
      let δ := cfg.u i + cfg.d i
      let a := (1 - pol.w i * cfg.d i + pol.w i * δ) / (1 + pol.w i * cfg.d i)
      let b := (1 + pol.w i * cfg.d i - pol.w i * δ) / (1 - pol.w i * cfg.d i)
      a ^ εStar i * Real.log a + b ^ εStar i * Real.log b = 0)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2 + ε i)
    (hε : ∀ i,
      let δ := cfg.u i + cfg.d i
      let a := (1 - pol.w i * cfg.d i + pol.w i * δ) / (1 + pol.w i * cfg.d i)
      let b := (1 + pol.w i * cfg.d i - pol.w i * δ) / (1 - pol.w i * cfg.d i)
      let y := 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ +
        (pol.w i) ^ 2 * δ * cfg.d i) ^ ((k : ℝ) / 2)
      expSumInv a b y < ε i) :
    (∀ i,
      let δ := cfg.u i + cfg.d i
      let a := (1 - pol.w i * cfg.d i + pol.w i * δ) / (1 + pol.w i * cfg.d i)
      let b := (1 + pol.w i * cfg.d i - pol.w i * δ) / (1 - pol.w i * cfg.d i)
      let y := 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ +
        (pol.w i) ^ 2 * δ * cfg.d i) ^ ((k : ℝ) / 2)
      0 < εStar i ∧ εStar i < expSumInv a b y) ∧
      0 < expectedGainLoss μ pol X k := by
  refine ⟨fun i ↦ ?_, theorem_positive_expected_profits_i hbounds μ hproc hpol hα k hk hu ε hE hε⟩
  obtain ⟨hopp, hab, _, hy_ge, _⟩ := pos_profits_i_params hbounds hpol hk (hu i)
  rw [(expSum_foc_unique hopp (εStar i)).mp (hfoc i)]
  exact ⟨(expSumMinPt_pos_iff hopp).mpr hab, expSumMinPt_lt_expSumInv_of_two_le hopp hab hy_ge⟩

private lemma pos_profits_ii_params {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} (hpol : IsInteriorPolicy pol)
    {k : ℕ} (hk : 1 < k) {i : Fin n} (hu : cfg.u i < -cfg.d i) :
    let δ := -cfg.d i - cfg.u i
    let η := (1 + pol.w i * cfg.d i) / (1 - pol.w i * cfg.d i - pol.w i * δ)
    let ζ := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i + pol.w i * δ)
    let bL := 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ - (pol.w i) ^ 2 * δ * cfg.d i
    let y := 2 / bL ^ ((k : ℝ) / 2)
    ((1 < η ∧ 0 < ζ ∧ ζ < 1) ∨ (0 < η ∧ η < 1 ∧ 1 < ζ)) ∧ η * ζ < 1 ∧ 0 < bL ∧ 2 ≤ y ∧
      bL ≤ 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 + pol.w i * δ - (pol.w i) ^ 2 * δ * cfg.d i := by
  intro δ η ζ bL y
  have hi := hbounds i; have hw := hpol.2.1 i
  have hpos0 : 0 < 1 + pol.w i * cfg.u i ∧ 0 < 1 + pol.w i * cfg.d i := by
    simpa using longStepFactor_pos_of_mem_Icc hbounds
      (pol := { pol with rf := 0 }) (Set.Ioo_subset_Icc_self hw) le_rfl
  have hs0 := shortStepFactor_pos_of_mem_Icc hbounds (Set.Ioo_subset_Icc_self hw)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hη_eq : η = (1 + pol.w i * cfg.d i) / (1 + pol.w i * cfg.u i) := by dsimp [η, δ]; ring_nf
  have hζ_eq : ζ = (1 - pol.w i * cfg.d i) / (1 - pol.w i * cfg.u i) := by dsimp [ζ, δ]; ring_nf
  have hbL_pos : 0 < bL := (mul_pos hpos0.1 hpos0.2).trans_eq (by dsimp [bL, δ]; ring)
  have hpow_pos := Real.rpow_pos_of_pos hbL_pos ((k : ℝ) / 2)
  have hpow_lt := Real.rpow_lt_one hbL_pos.le
    (by linarith [mul_pos (sq_pos_of_pos hw.1) (sq_pos_of_neg hi.2.1),
      mul_pos (mul_pos hw.1 hδ) hpos0.2,
      show 1 - bL = (pol.w i) ^ 2 * (cfg.d i) ^ 2 + pol.w i * δ * (1 + pol.w i * cfg.d i) from
        (by dsimp only [bL, δ]; ring)] : bL < 1)
    (by have : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr hk; linarith : 0 < (k : ℝ) / 2)
  exact ⟨Or.inr ⟨by rw [hη_eq]; exact div_pos hpos0.2 hpos0.1,
      by rw [hη_eq, div_lt_one hpos0.1]; nlinarith [hw.1, hi.2.1, hi.2.2.1],
      by rw [hζ_eq, one_lt_div hs0.1]; nlinarith [hw.1, hi.2.1, hi.2.2.1]⟩,
    by rw [hη_eq, hζ_eq, div_mul_div_comm, div_lt_one (mul_pos hpos0.1 hs0.1)]
       linarith [mul_pos (sq_pos_of_pos hw.1) (mul_pos hδ (hbounds.u_sub_d_pos i)),
         show (1 + pol.w i * cfg.u i) * (1 - pol.w i * cfg.u i) -
           (1 + pol.w i * cfg.d i) * (1 - pol.w i * cfg.d i) =
           (pol.w i) ^ 2 * (δ * (cfg.u i - cfg.d i)) from (by dsimp only [δ]; ring)],
    hbL_pos, by dsimp only [y]; rw [le_div_iff₀ hpow_pos]; linarith,
    by dsimp only [bL, δ]; nlinarith [hw.1]⟩

/-- Positivity and strict ordering $\varepsilon_i^* > 0$ and $\varepsilon_i^* < \vartheta^{-1}(y_i)$
for the downward-trend threshold parameters ($u_i < -d_i$). -/
theorem theorem_positive_expected_profits_threshold_ii {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} (hpol : IsInteriorPolicy pol)
    {k : ℕ} (hk : 1 < k) (i : Fin n) (hu : cfg.u i < -cfg.d i) :
    let δ := -cfg.d i - cfg.u i
    let η := (1 + pol.w i * cfg.d i) / (1 - pol.w i * cfg.d i - pol.w i * δ)
    let ζ := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i + pol.w i * δ)
    let y := 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ -
      (pol.w i) ^ 2 * δ * cfg.d i) ^ ((k : ℝ) / 2)
    0 < expSumMinPt η ζ ∧ expSumMinPt η ζ < expSumInv η ζ y := by
  obtain ⟨hopp, hmul, _, hy_ge, _⟩ := pos_profits_ii_params hbounds hpol hk hu
  exact ⟨(expSumMinPt_pos_iff hopp).mpr hmul, expSumMinPt_lt_expSumInv_of_two_le hopp hmul hy_ge⟩

/-- Positive expected profit under a clear downward trend: if $u_i < -d_i$ and
$\mathbb{E}[H_i(k)] = k / 2 - \varepsilon_i$ with $\varepsilon_i > \vartheta^{-1}(y_i)$ for all
$i$, then $\overline{\mathcal{G}}(k) > 0$. -/
theorem theorem_positive_expected_profits_ii {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (k : ℕ) (hk : 1 < k)
    (hu : ∀ i, cfg.u i < -cfg.d i) (ε : Fin n → ℝ)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2 - ε i)
    (hε : ∀ i,
      let δ := -cfg.d i - cfg.u i
      let η := (1 + pol.w i * cfg.d i) / (1 - pol.w i * cfg.d i - pol.w i * δ)
      let ζ := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i + pol.w i * δ)
      let y := 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ -
        (pol.w i) ^ 2 * δ * cfg.d i) ^ ((k : ℝ) / 2)
      expSumInv η ζ y < ε i) :
    0 < expectedGainLoss μ pol X k := by
  refine pos_profits_of_factors hbounds μ hproc hpol hα k fun i ↦ ?_
  set δ := -cfg.d i - cfg.u i
  set η := (1 + pol.w i * cfg.d i) / (1 - pol.w i * cfg.d i - pol.w i * δ)
  set ζ := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i + pol.w i * δ)
  set bL := 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ - (pol.w i) ^ 2 * δ * cfg.d i
  obtain ⟨hopp, _, hbL_pos, hy_ge, hb_le⟩ := pos_profits_ii_params hbounds hpol hk (hu i)
  have hpos0 : 0 < 1 + pol.w i * cfg.u i ∧ 0 < 1 + pol.w i * cfg.d i := by
    simpa using longStepFactor_pos_of_mem_Icc hbounds
      (pol := { pol with rf := 0 }) (Set.Ioo_subset_Icc_self (hpol.2.1 i)) le_rfl
  have hs0 := shortStepFactor_pos_of_mem_Icc hbounds (Set.Ioo_subset_Icc_self (hpol.2.1 i))
  have hk_sub : (k : ℝ) - expectedUpCount cfg μ X i k = (k : ℝ) / 2 + ε i := by rw [hE i]; ring
  have hζ_eq : (1 - pol.w i * cfg.d i) / (1 - pol.w i * cfg.u i) = ζ := by dsimp [ζ, δ]; ring_nf
  have hbeta_ge := betaFactor_ge_zero_rf hbounds μ X (Set.Ioo_subset_Icc_self (hpol.2.1 i))
    hpol.2.2.2.2.2 k
  rw [hk_sub, hE i, rpow_sub_mul_rpow_add hpos0.1 hpos0.2,
    show (1 + pol.w i * cfg.d i) / (1 + pol.w i * cfg.u i) = η by dsimp [η, δ]; ring_nf,
    show (1 + pol.w i * cfg.u i) * (1 + pol.w i * cfg.d i) = bL by dsimp only [bL, δ]; ring]
    at hbeta_ge
  exact ⟨η, ζ, bL, ε i, hopp, hbL_pos, hy_ge, hε i, hbeta_ge, by
    rw [gammaFactor_def, hk_sub, hE i, rpow_sub_mul_rpow_add hs0.1 hs0.2, hζ_eq,
      show (1 - pol.w i * cfg.u i) * (1 - pol.w i * cfg.d i) = 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 +
        pol.w i * δ - (pol.w i) ^ 2 * δ * cfg.d i by dsimp only [δ]; ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbL_pos.le hb_le (by positivity))
      (Real.rpow_nonneg (hζ_eq ▸ div_pos hs0.2 hs0.1).le _)⟩

/-- First-order optimality variant of the downward-trend positive expected profit theorem,
taking an explicit stationary point $\varepsilon_i^*$ satisfying the first-order condition. -/
theorem theorem_positive_expected_profits_ii_foc {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (k : ℕ) (hk : 1 < k)
    (hu : ∀ i, cfg.u i < -cfg.d i) (ε εStar : Fin n → ℝ)
    (hfoc : ∀ i,
      let δ := -cfg.d i - cfg.u i
      let η := (1 + pol.w i * cfg.d i) / (1 - pol.w i * cfg.d i - pol.w i * δ)
      let ζ := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i + pol.w i * δ)
      η ^ εStar i * Real.log η + ζ ^ εStar i * Real.log ζ = 0)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2 - ε i)
    (hε : ∀ i,
      let δ := -cfg.d i - cfg.u i
      let η := (1 + pol.w i * cfg.d i) / (1 - pol.w i * cfg.d i - pol.w i * δ)
      let ζ := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i + pol.w i * δ)
      let y := 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ -
        (pol.w i) ^ 2 * δ * cfg.d i) ^ ((k : ℝ) / 2)
      expSumInv η ζ y < ε i) :
    (∀ i,
      let δ := -cfg.d i - cfg.u i
      let η := (1 + pol.w i * cfg.d i) / (1 - pol.w i * cfg.d i - pol.w i * δ)
      let ζ := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i + pol.w i * δ)
      let y := 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 - pol.w i * δ -
        (pol.w i) ^ 2 * δ * cfg.d i) ^ ((k : ℝ) / 2)
      0 < εStar i ∧ εStar i < expSumInv η ζ y) ∧
      0 < expectedGainLoss μ pol X k := by
  refine ⟨fun i ↦ ?_,
    theorem_positive_expected_profits_ii hbounds μ hproc hpol hα k hk hu ε hE hε⟩
  obtain ⟨hopp, hmul, _, hy_ge, _⟩ := pos_profits_ii_params hbounds hpol hk (hu i)
  rw [(expSum_foc_unique hopp (εStar i)).mp (hfoc i)]
  exact ⟨(expSumMinPt_pos_iff hopp).mpr hmul, expSumMinPt_lt_expSumInv_of_two_le hopp hmul hy_ge⟩

end PositiveExpectedProfits

section SymmetricLatticeMarket

private lemma symm_beta_add_gamma {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {pol : DoubleLinearPolicy n} (hw : ∀ i, pol.w i ∈ Set.Icc 0 1) (hrf : pol.rf = 0)
    (hsymm : ∀ i, cfg.u i = -cfg.d i) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) :
    betaFactor cfg μ pol X i k + gammaFactor cfg μ pol X i k =
      (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) *
        symmExpSum ((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i))
          (expectedUpCount cfg μ X i k - (k : ℝ) / 2) := by
  have hpos0 : 0 < 1 + pol.w i * cfg.u i ∧ 0 < 1 + pol.w i * cfg.d i := by
    simpa using longStepFactor_pos_of_mem_Icc hbounds (pol := { pol with rf := 0 }) (hw i) le_rfl
  have hp : 0 < 1 - pol.w i * cfg.d i := by
    linarith [hpos0.1, show 1 + pol.w i * cfg.u i = 1 - pol.w i * cfg.d i by rw [hsymm i]; ring]
  have hq : 0 < 1 + pol.w i * cfg.d i := hpos0.2
  set e := expectedUpCount cfg μ X i k - (k : ℝ) / 2
  set z := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)
  set b := 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2
  have hE : expectedUpCount cfg μ X i k = (k : ℝ) / 2 + e := by simp [e]
  have hk_sub : (k : ℝ) - expectedUpCount cfg μ X i k = (k : ℝ) / 2 - e := by simp [e]; ring
  have hprod : (1 - pol.w i * cfg.d i) * (1 + pol.w i * cfg.d i) = b := by dsimp [b]; ring
  rw [betaFactor_def, gammaFactor_def,
    show (1 + pol.rf) + pol.w i * (cfg.u i - pol.rf) = 1 - pol.w i * cfg.d i by
      rw [hrf, hsymm i]; ring,
    show (1 + pol.rf) + pol.w i * (cfg.d i - pol.rf) = 1 + pol.w i * cfg.d i by rw [hrf]; ring,
    show 1 - pol.w i * cfg.u i = 1 + pol.w i * cfg.d i by rw [hsymm i]; ring,
    hk_sub, hE, rpow_add_mul_rpow_sub hp hq, rpow_add_mul_rpow_sub hq hp,
    mul_comm (1 + pol.w i * cfg.d i), hprod,
    show (1 + pol.w i * cfg.d i) / (1 - pol.w i * cfg.d i) = z⁻¹ from (inv_div _ _).symm,
    Real.inv_rpow (div_nonneg hp.le hq.le), ← Real.rpow_neg (div_nonneg hp.le hq.le),
    symmExpSum_apply, mul_add]

private lemma symm_params_props {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} (hpol : IsInteriorPolicy pol)
    {k : ℕ} (hk : 1 < k) (i : Fin n) :
    1 < (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i) ∧
      0 < 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2 ∧
      2 < 2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) := by
  have hi := hbounds i; have hw := hpol.2.1 i
  have hq : 0 < 1 + pol.w i * cfg.d i := by nlinarith [hw.2, hi.1]
  have hp : 0 < 1 - pol.w i * cfg.d i := by nlinarith [hw.1, hi.2.1]
  set b := 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2
  have hb0 : 0 < b := (mul_pos hp hq).trans_eq (by dsimp [b]; ring)
  have hpow_pos := Real.rpow_pos_of_pos hb0 ((k : ℝ) / 2)
  have hpow_lt := Real.rpow_lt_one hb0.le
    (by dsimp [b]; linarith [mul_pos (sq_pos_of_pos hw.1) (sq_pos_of_neg hi.2.1)] : b < 1)
    (by have : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr hk; linarith : 0 < (k : ℝ) / 2)
  exact ⟨by rw [one_lt_div hq]; nlinarith [hw.1, hi.2.1], hb0,
    by rw [lt_div_iff₀ hpow_pos]; linarith⟩

/-- Strict lower bound in a symmetric lattice market ($r_f = 0$, $u_i = -d_i$) when
$\mathbb{E}[H_i(k)] \ne k / 2$ for every asset $i$. -/
theorem corollary_symmetric_limitations_i {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (hrf : pol.rf = 0)
    (hsymm : ∀ i, cfg.u i = -cfg.d i) {k : ℕ} (hk : 1 < k)
    (hne : ∀ i, expectedUpCount cfg μ X i k ≠ (k : ℝ) / 2) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i ∈ Set.Ioo 0 ((k : ℝ) / 2)) ∧
      ∑ i : Fin n, (assetInitValue pol i / 2) *
        ((1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) *
          (((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)) ^ (ε i) +
            ((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)) ^ (-(ε i))) - 2) <
        expectedGainLoss μ pol X k := by
  let ε : Fin n → ℝ := fun i ↦ |expectedUpCount cfg μ X i k - (k : ℝ) / 2| / 2
  have hadm := hpol.isAdmissiblePolicy
  have hε_mem : ∀ i, ε i ∈ Set.Ioo 0 ((k : ℝ) / 2) := fun i ↦ by
    have habs_pos := abs_pos.mpr (sub_ne_zero.mpr (hne i))
    exact ⟨half_pos habs_pos, (half_lt_self habs_pos).trans_le (abs_le.mpr
      ⟨by linarith [expectedUpCount_nonneg cfg μ X i k],
        by linarith [expectedUpCount_le cfg μ X i k]⟩)⟩
  refine ⟨ε, hε_mem, ?_⟩
  have hterm_lt : ∀ i : Fin n,
      (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) *
        (((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)) ^ (ε i) +
          ((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)) ^ (-(ε i))) <
        betaFactor cfg μ pol X i k + gammaFactor cfg μ pol X i k := fun i ↦ by
    set z := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)
    obtain ⟨hz1, hb0, _⟩ := symm_params_props hbounds hpol hk i
    rw [symm_beta_add_gamma hbounds μ hadm.2.1 hrf hsymm X i k,
      show symmExpSum z (expectedUpCount cfg μ X i k - (k : ℝ) / 2) =
        symmExpSum z |expectedUpCount cfg μ X i k - (k : ℝ) / 2| by
          rcases le_total 0 (expectedUpCount cfg μ X i k - (k : ℝ) / 2) with hge | hle
          · rw [abs_of_nonneg hge]
          · rw [abs_of_nonpos hle, symmExpSum_apply, symmExpSum_apply, neg_neg, add_comm],
      ← symmExpSum_apply]
    exact mul_lt_mul_of_pos_left
      (strictMonoOn_symmExpSum_Ici (zero_lt_one.trans hz1) hz1.ne' (hε_mem i).1.le
        (abs_nonneg _) (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr (hne i)))))
      (Real.rpow_pos_of_pos hb0 _)
  have hworst_eq : worstExpectedGainLoss cfg μ pol X k = ∑ i : Fin n, (assetInitValue pol i / 2) *
      (betaFactor cfg μ pol X i k + gammaFactor cfg μ pol X i k - 2) := by
    rw [worstExpectedGainLoss_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hα]; ring
  obtain ⟨i₀, hv₀⟩ := hadm.exists_v_pos
  exact (by
    rw [hworst_eq]
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (by linarith [hterm_lt i])
        (div_nonneg (mul_nonneg (hadm.2.2.1 i).1 hadm.2.2.2.2.1.le) zero_le_two))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (by linarith [hterm_lt i₀])
        (div_pos (mul_pos hv₀ hadm.2.2.2.2.1) zero_lt_two)⟩ :
    ∑ i : Fin n, (assetInitValue pol i / 2) *
      ((1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) *
        (((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)) ^ (ε i) +
          ((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)) ^ (-(ε i))) - 2) <
      worstExpectedGainLoss cfg μ pol X k).trans_le
    (theorem_worst_expected_gain_loss_le hbounds μ hproc hadm k)

private lemma symm_half_worstExpectedGainLoss_eq {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {pol : DoubleLinearPolicy n} (hpol : IsAdmissiblePolicy pol) (hα : pol.α = 1 / 2)
    (hrf : pol.rf = 0) (hsymm : ∀ i, cfg.u i = -cfg.d i) (X : Fin n → ℕ → Ω → ℝ) (k : ℕ)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2) :
    worstExpectedGainLoss cfg μ pol X k =
      ∑ i : Fin n, assetInitValue pol i *
        ((1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) - 1) := by
  rw [worstExpectedGainLoss_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbg := symm_beta_add_gamma hbounds μ hpol.2.1 hrf hsymm X i k
  rw [hE i, sub_self, symmExpSum_zero] at hbg
  rw [show pol.α * (betaFactor cfg μ pol X i k - 1) +
    (1 - pol.α) * (gammaFactor cfg μ pol X i k - 1) =
    (betaFactor cfg μ pol X i k + gammaFactor cfg μ pol X i k) / 2 - 1 by rw [hα]; ring, hbg]
  ring

/-- Non-strict lower bound in an exact symmetric lattice market ($\mathbb{E}[H_i(k)] = k / 2$):
$\sum_{i=1}^n V_{i,0} ((1 - w_i^2 d_i^2)^{k / 2} - 1) \le \overline{\mathcal{G}}(k)$. -/
theorem corollary_symmetric_limitations_ii_le {n m : ℕ} [NeZero m] {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) (hα : pol.α = 1 / 2) (hrf : pol.rf = 0)
    (hsymm : ∀ i, cfg.u i = -cfg.d i) (k : ℕ)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2) :
    ∑ i : Fin n, assetInitValue pol i *
        ((1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) - 1) ≤
      expectedGainLoss μ pol X k := by
  rw [← symm_half_worstExpectedGainLoss_eq hbounds μ hpol hα hrf hsymm X k hE]
  exact theorem_worst_expected_gain_loss_le hbounds μ hproc hpol k

/-- Strict lower bound in an exact symmetric lattice market ($\mathbb{E}[H_i(k)] = k / 2$)
under strict conditional probabilities $p_i \in (0, 1)$ and $1 \le k \le m + 1$. -/
theorem corollary_symmetric_limitations_ii_lt_of_strictCondProb {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hcfg : IsAdmissibleLatticeConfig cfg)
    (hstrict : HasStrictCondProb cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (hrf : pol.rf = 0)
    (hsymm : ∀ i, cfg.u i = -cfg.d i) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2) :
    ∑ i : Fin n, assetInitValue pol i *
        ((1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) - 1) <
      expectedGainLoss μ pol X k := by
  rw [← symm_half_worstExpectedGainLoss_eq hcfg.1 μ hpol.isAdmissiblePolicy hα hrf hsymm X k hE]
  exact theorem_worst_expected_gain_loss_lt_of_strictCondProb hcfg hstrict μ hproc hpol hk1 hkm

/-- Exact necessary and sufficient condition for strict inequality in the symmetric market
lower bound when $\mathbb{E}[H_i(k)] = k / 2$. -/
theorem corollary_symmetric_limitations_ii_lt_iff {n m : ℕ} [NeZero m] {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (hrf : pol.rf = 0)
    (hsymm : ∀ i, cfg.u i = -cfg.d i) (k : ℕ)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2) :
    ∑ i : Fin n, assetInitValue pol i *
        ((1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2) - 1) <
      expectedGainLoss μ pol X k ↔
      ∃ i : Fin n, 0 < pol.v i ∧ ¬ (∃ c : ℝ, upCount cfg X i k =ᵐ[μ] fun _ ↦ c) := by
  rw [← symm_half_worstExpectedGainLoss_eq hbounds μ hpol.isAdmissiblePolicy hα hrf hsymm X k hE]
  exact theorem_worst_expected_gain_loss_lt_iff hbounds μ hproc hpol k

/-- Counterexample showing that strict inequality in the symmetric market lower bound when
$\mathbb{E}[H_i(k)] = k / 2$ fails on deterministic alternating binary processes: both sides
equal $-1 / 16$ at $k = 2$. -/
theorem counterexample_corollary_symmetric_limitations_ii_strict :
    IsAdmissibleLatticeConfig counterexampleConfig ∧
    IsGeneralizedLatticeProcess counterexampleConfig (Measure.dirac ()) counterexampleProcess ∧
    IsInteriorPolicy counterexamplePolicy ∧
    counterexamplePolicy.α = 1 / 2 ∧
    counterexamplePolicy.rf = 0 ∧
    (∀ i, counterexampleConfig.u i = -counterexampleConfig.d i) ∧
    expectedUpCount counterexampleConfig (Measure.dirac ()) counterexampleProcess 0 2 =
      (2 : ℝ) / 2 ∧
    expectedGainLoss (Measure.dirac ()) counterexamplePolicy counterexampleProcess 2 =
      ∑ i : Fin 1, assetInitValue counterexamplePolicy i *
        ((1 - (counterexamplePolicy.w i) ^ 2 * (counterexampleConfig.d i) ^ 2) ^ ((2 : ℝ) / 2) -
          1) ∧
    expectedGainLoss (Measure.dirac ()) counterexamplePolicy counterexampleProcess 2 =
      -(1 : ℝ) / 16 := by
  have hsymm : ∀ i, counterexampleConfig.u i = -counterexampleConfig.d i :=
    fun i ↦ by fin_cases i; dsimp [counterexampleConfig]; norm_num
  have hE : ∀ i, expectedUpCount counterexampleConfig (Measure.dirac ()) counterexampleProcess i 2 =
      (2 : ℝ) / 2 := fun i ↦ by fin_cases i; exact counterexample_expectedUpCount
  exact ⟨counterexampleConfig_admissible, counterexampleProcess_isGeneralized,
    counterexamplePolicy_interior, rfl, rfl, hsymm, counterexample_expectedUpCount, by
      rw [counterexample_expectedGainLoss_val, ← counterexample_worstExpectedGainLoss_val,
        symm_half_worstExpectedGainLoss_eq counterexampleConfig_admissible.1 (Measure.dirac ())
          counterexamplePolicy_interior.isAdmissiblePolicy rfl rfl hsymm counterexampleProcess 2 hE]
      simp only [Nat.cast_ofNat],
    counterexample_expectedGainLoss_val⟩

/-- Membership of the symmetric RPE deviation threshold in $(0, k / 2)$ for any interior policy
and $k > 1$. -/
theorem symmThreshold_mem_Ioo {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} (hpol : IsInteriorPolicy pol)
    {k : ℕ} (hk : 1 < k) (i : Fin n) :
    symmExpSumInv ((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i))
        (2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2)) ∈
      Set.Ioo 0 ((k : ℝ) / 2) := by
  set z := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)
  set b := 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2
  obtain ⟨hz1, hb0, hy2⟩ := symm_params_props hbounds hpol hk i
  have hi := hbounds i; have hw := hpol.2.1 i
  refine ⟨symmExpSumInv_pos hz1 hy2, ?_⟩
  rw [symmExpSumInv_lt_iff hz1 hy2.le (by positivity),
    div_lt_iff₀ (Real.rpow_pos_of_pos hb0 ((k : ℝ) / 2))]
  have hp : 0 < 1 - pol.w i * cfg.d i := by nlinarith [hw.1, hi.2.1]
  have hq : 0 < 1 + pol.w i * cfg.d i := by nlinarith [hw.2, hi.1]
  have hz_nn : 0 ≤ z := div_nonneg hp.le hq.le
  rw [symmExpSum_apply, add_mul,
    show z ^ ((k : ℝ) / 2) * b ^ ((k : ℝ) / 2) = (1 - pol.w i * cfg.d i) ^ k by
      rw [← Real.mul_rpow hz_nn hb0.le,
        show z * b = (1 - pol.w i * cfg.d i) ^ 2 by dsimp [z, b]; field_simp [hq.ne']; ring,
        ← Real.rpow_natCast, ← Real.rpow_mul hp.le, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        Real.rpow_natCast],
    show z ^ (-((k : ℝ) / 2)) * b ^ ((k : ℝ) / 2) = (1 + pol.w i * cfg.d i) ^ k by
      rw [Real.rpow_neg hz_nn, ← Real.inv_rpow hz_nn,
        ← Real.mul_rpow (inv_nonneg.mpr hz_nn) hb0.le,
        show z⁻¹ * b = (1 + pol.w i * cfg.d i) ^ 2 by
          dsimp [z, b]; rw [inv_div]; field_simp [hp.ne']; ring,
        ← Real.rpow_natCast, ← Real.rpow_mul hq.le, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        Real.rpow_natCast], add_comm]
  exact one_add_pow_add_one_sub_pow_gt_two (mul_ne_zero hw.1.ne' hi.2.1.ne)
    (by rw [abs_mul, abs_of_pos hw.1, abs_of_neg hi.2.1]; nlinarith [hw.2, hi.1]) hk

/-- Robust positive expectation (RPE) in a symmetric lattice market ($r_f = 0$, $u_i = -d_i$):
for $k > 1$ and an interior policy with $\alpha = 1 / 2$, if
$\mathbb{E}[H_i(k)] = k / 2 \pm \varepsilon_i$ with $\varepsilon_i \in (\phi_i^{-1}(y_i), k / 2)$
for every asset $i$, then $\overline{\mathcal{G}}(k) > 0$. -/
theorem theorem_rpe_symmetric_lattice {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hbounds : InMovementBounds cfg) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) (hα : pol.α = 1 / 2) (hrf : pol.rf = 0)
    (hsymm : ∀ i, cfg.u i = -cfg.d i) (k : ℕ) (hk : 1 < k) (ε : Fin n → ℝ)
    (hE : ∀ i, expectedUpCount cfg μ X i k = (k : ℝ) / 2 + ε i ∨
      expectedUpCount cfg μ X i k = (k : ℝ) / 2 - ε i)
    (hε : ∀ i, ε i ∈ Set.Ioo
      (symmExpSumInv ((1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i))
        (2 / (1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2) ^ ((k : ℝ) / 2)))
      ((k : ℝ) / 2)) :
    0 < expectedGainLoss μ pol X k := by
  refine pos_expectedGainLoss_of_sum_gt_two hbounds μ hproc hpol hα k fun i ↦ ?_
  set z := (1 - pol.w i * cfg.d i) / (1 + pol.w i * cfg.d i)
  set b := 1 - (pol.w i) ^ 2 * (cfg.d i) ^ 2
  obtain ⟨hz1, hb0, hy2⟩ := symm_params_props hbounds hpol hk i
  have hpow_pos := Real.rpow_pos_of_pos hb0 ((k : ℝ) / 2)
  rw [symm_beta_add_gamma hbounds μ hpol.isAdmissiblePolicy.2.1 hrf hsymm X i k,
    show symmExpSum z (expectedUpCount cfg μ X i k - (k : ℝ) / 2) = symmExpSum z (ε i) by
      rcases hE i with hplus | hminus
      · rw [show expectedUpCount cfg μ X i k - (k : ℝ) / 2 = ε i by linarith]
      · rw [show expectedUpCount cfg μ X i k - (k : ℝ) / 2 = -(ε i) by linarith,
          symmExpSum_apply, symmExpSum_apply, neg_neg, add_comm]]
  calc (2 : ℝ) = b ^ ((k : ℝ) / 2) * (2 / b ^ ((k : ℝ) / 2)) :=
      (mul_div_cancel₀ 2 hpow_pos.ne').symm
    _ < b ^ ((k : ℝ) / 2) * symmExpSum z (ε i) := mul_lt_mul_of_pos_left
        ((symmExpSumInv_lt_iff hz1 hy2.le
          ((symmThreshold_mem_Ioo hbounds hpol hk i).1.le.trans (hε i).1.le)).mp (hε i).1) hpow_pos

/-- Concrete non-degenerate 2-asset, 1-lag symmetric generalized lattice configuration with
$u = (1/2, 1/2)$, $d = (-1/2, -1/2)$, nonzero serial and cross-asset correlations, and upward
initial history $x(-1) = (1/2, 1/2)$. -/
noncomputable def nontrivialSymmetricConfig : LatticeConfig 2 1 where
  u := ![(1 : ℝ) / 2, 1 / 2]; d := ![-(1 : ℝ) / 2, -(1 : ℝ) / 2]
  Φ := ![![(3 : ℝ) / 4, 1 / 4], ![(3 : ℝ) / 4, 1 / 4]]
  Γ := ![![0, (1 : ℝ) / 8], ![(1 : ℝ) / 8, 0]]; xInit := ![![(1 : ℝ) / 2], ![(1 : ℝ) / 2]]

/-- Concrete symmetric interior policy for `nontrivialSymmetricConfig` with $\alpha = 1/2$,
$w = (1/2, 1/2)$, $v = (1/2, 1/2)$, $V_0 = 1$, and $r_f = 0$. -/
noncomputable def nontrivialSymmetricPolicy : DoubleLinearPolicy 2 where
  α := 1 / 2; w := ![(1 : ℝ) / 2, 1 / 2]; v := ![(1 : ℝ) / 2, 1 / 2]; v₀ := 1; rf := 0

/-- Strict conditional upward probabilities $p_i \in (0, 1)$ on all binary histories for
`nontrivialSymmetricConfig`. -/
theorem nontrivialSymmetricConfig_strictCondProb : HasStrictCondProb nontrivialSymmetricConfig := by
  intro h hh i
  have habs : ∀ r : Fin 2, |h r 0| ≤ 1 / 2 := fun r ↦ by
    rcases hh r 0 with hval | hval <;>
      (rw [hval]; fin_cases r <;> dsimp [nontrivialSymmetricConfig] <;> norm_num)
  have h0 := abs_le.mp (habs 0); have h1 := abs_le.mp (habs 1)
  rw [condUpProb_def]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.succ_zero_eq_one]
  fin_cases i <;> dsimp [nontrivialSymmetricConfig] <;> exact ⟨by linarith, by linarith⟩

/-- Admissibility of the 2-asset symmetric benchmark configuration `nontrivialSymmetricConfig`. -/
theorem nontrivialSymmetricConfig_admissible :
    IsAdmissibleLatticeConfig nontrivialSymmetricConfig :=
  ⟨fun i ↦ by fin_cases i <;> dsimp [nontrivialSymmetricConfig] <;> norm_num,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> left <;> simp [nontrivialSymmetricConfig],
    nontrivialSymmetricConfig_strictCondProb.hasBoundedCondProb⟩

/-- Interiority of the 2-asset symmetric benchmark policy `nontrivialSymmetricPolicy`. -/
theorem nontrivialSymmetricPolicy_interior : IsInteriorPolicy nontrivialSymmetricPolicy :=
  ⟨by dsimp [nontrivialSymmetricPolicy]; norm_num,
    fun i ↦ by fin_cases i <;> dsimp [nontrivialSymmetricPolicy] <;> norm_num,
    fun i ↦ by fin_cases i <;> dsimp [nontrivialSymmetricPolicy] <;> norm_num,
    by simp [nontrivialSymmetricPolicy, Fin.sum_univ_two]; norm_num,
    by dsimp [nontrivialSymmetricPolicy]; norm_num,
    by dsimp [nontrivialSymmetricPolicy]; norm_num⟩

private lemma nontrivialSymmetric_upProb_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin 2 → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess nontrivialSymmetricConfig μ X) (k : ℕ) {p : ℝ}
    (hp : ∀ r : Fin 2, upProb nontrivialSymmetricConfig μ X r ((k : ℤ) - 1) = p) (r : Fin 2) :
    upProb nontrivialSymmetricConfig μ X r k = 3 / 4 + (3 / 8) * (p - 1 / 2) := by
  have hrec := lemma_prob_recursion nontrivialSymmetricConfig μ X
    nontrivialSymmetricConfig_admissible.1 hproc r k
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.val_zero,
    Nat.cast_zero, zero_add, hp r, hp 0, hp 1] at hrec
  fin_cases r <;> (rw [hrec]; dsimp [nontrivialSymmetricConfig]; ring)

/-- Exact expected upward return count $\mathbb{E}[H_i(2)] = 2 / 2 + 109 / 128$ for any
generalized lattice process realizing `nontrivialSymmetricConfig`. -/
theorem nontrivialSymmetric_expectedUpCount {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Fin 2 → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess nontrivialSymmetricConfig μ X) (i : Fin 2) :
    expectedUpCount nontrivialSymmetricConfig μ X i 2 = (2 : ℝ) / 2 + 109 / 128 := by
  have hp_neg : ∀ r : Fin 2, upProb nontrivialSymmetricConfig μ X r ((0 : ℕ) - 1) = 1 := by
    intro r
    have hneg := upProb_neg_succ nontrivialSymmetricConfig μ X r (0 : Fin 1)
    norm_num at hneg; simp only [Nat.cast_zero, zero_sub]; rw [hneg]
    fin_cases r <;> change ((1 : ℝ) / 2 - -(1 : ℝ) / 2) / ((1 : ℝ) / 2 - -(1 : ℝ) / 2) = 1 <;>
      norm_num
  have hp0 : ∀ r : Fin 2, upProb nontrivialSymmetricConfig μ X r 0 = 15 / 16 := fun r ↦
    (nontrivialSymmetric_upProb_eq μ hproc 0 hp_neg r).trans (by norm_num)
  rw [expectedUpCount_succ, expectedUpCount_succ, expectedUpCount_zero, zero_add, Nat.cast_zero,
    hp0 i, show upProb nontrivialSymmetricConfig μ X i ((1 : ℕ) : ℤ) = 117 / 128 from
      (nontrivialSymmetric_upProb_eq μ hproc 1 (p := 15 / 16)
        (fun r' ↦ by simp only [Nat.cast_one, sub_self]; exact hp0 r') i).trans (by norm_num)]
  norm_num

/-- Verification that the deviation $\varepsilon = 109 / 128$ lies strictly inside the symmetric
RPE threshold interval $(\phi^{-1}(32 / 15), 2 / 2)$ for $z = 5 / 3$. -/
theorem nontrivialSymmetric_threshold_mem_Ioo :
    (109 : ℝ) / 128 ∈ Set.Ioo (symmExpSumInv (5 / 3) (32 / 15)) ((2 : ℝ) / 2) := by
  refine ⟨?_, by norm_num⟩
  rw [symmExpSumInv_lt_iff (by norm_num) (by norm_num) (by norm_num)]
  have hpow1 : ((67 : ℝ) / 59) ^ 3 < ((5 : ℝ) / 3) ^ ((3 : ℝ) / 4) := by
    rw [show ((67 : ℝ) / 59) ^ 3 = (((67 : ℝ) / 59) ^ (12 : ℝ)) ^ ((1 : ℝ) / 4) by
        rw [← Real.rpow_mul (by norm_num)]; norm_num,
      show ((5 : ℝ) / 3) ^ ((3 : ℝ) / 4) = (((5 : ℝ) / 3) ^ (3 : ℝ)) ^ ((1 : ℝ) / 4) by
        rw [← Real.rpow_mul (by norm_num), mul_one_div]]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  have hpow2 : ((50 : ℝ) / 57) ^ 3 < ((5 : ℝ) / 3) ^ (-((3 : ℝ) / 4)) := by
    rw [show ((5 : ℝ) / 3) ^ (-((3 : ℝ) / 4)) = ((((5 : ℝ) / 3) ^ (3 : ℝ)) ^ ((1 : ℝ) / 4))⁻¹ by
        rw [Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num), mul_one_div],
      show ((50 : ℝ) / 57) ^ 3 = ((((57 : ℝ) / 50) ^ (12 : ℝ)) ^ ((1 : ℝ) / 4))⁻¹ by
        rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact inv_strictAnti₀ (by positivity)
      (Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num))
  exact (by rw [symmExpSum_apply]; linarith [show (32 : ℝ) / 15 < (67 / 59) ^ 3 +
      (50 / 57) ^ 3 by norm_num] : (32 : ℝ) / 15 < symmExpSum (5 / 3) (3 / 4)).trans
    (strictMonoOn_symmExpSum_Ici (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))

/-- Joint intended-domain witness realizing `nontrivialSymmetricConfig` and
`nontrivialSymmetricPolicy` on an infinite-horizon 2-asset, 1-lag symmetric generalized lattice
process, verifying $\mathbb{E}[H_i(2)] = 2 / 2 + 109 / 128$ and $\overline{\mathcal{G}}(2) > 0$. -/
theorem exists_nontrivialSymmetric_rpe :
    ∃ (μ : Measure (ℕ → (Fin 2 → Bool))),
      IsProbabilityMeasure μ ∧
      ∃ (X : Fin 2 → ℕ → (ℕ → (Fin 2 → Bool)) → ℝ),
        IsGeneralizedLatticeProcess nontrivialSymmetricConfig μ X ∧
        (∀ i, expectedUpCount nontrivialSymmetricConfig μ X i 2 = (2 : ℝ) / 2 + 109 / 128) ∧
        0 < expectedGainLoss μ nontrivialSymmetricPolicy X 2 := by
  obtain ⟨μ, hμ, X, hproc⟩ :=
    exists_generalizedLatticeProcess nontrivialSymmetricConfig nontrivialSymmetricConfig_admissible
  exact ⟨μ, hμ, X, hproc, nontrivialSymmetric_expectedUpCount μ hproc,
    theorem_rpe_symmetric_lattice nontrivialSymmetricConfig_admissible.1 μ hproc
      nontrivialSymmetricPolicy_interior rfl rfl
      (fun i ↦ by fin_cases i <;> dsimp [nontrivialSymmetricConfig] <;> norm_num) 2 (by norm_num)
      (fun _ ↦ 109 / 128) (fun i ↦ Or.inl (nontrivialSymmetric_expectedUpCount μ hproc i))
      fun i ↦ by
        fin_cases i <;> dsimp [nontrivialSymmetricPolicy, nontrivialSymmetricConfig] <;>
          norm_num <;> exact nontrivialSymmetric_threshold_mem_Ioo.1⟩

end SymmetricLatticeMarket

end Papers.arxiv_2310_11023
