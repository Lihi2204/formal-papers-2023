module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12176.SequentialTestingAchievability
public import Papers.arxiv_2311_12176.SequentialTestingConverseII

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.Process.StoppedValue

/-!
# GLR Converse Tightness, Table 1 Perturbation, and Minimax Optimality for (P1)

This module proves converse tightness for `glrPolicy` under `hdist` (without `hkl_pos`),
records Table 1's active-arm KL violation (`erratum_table1_hkl_pos_violation`), and defines
`bernoulliTable1Perturbed` realizing exact `(P1)` minimax optimality with `bernoulliTable2`:

* `Papers.«arxiv-2311.12176».glrPolicy_exponentP1_le`,
  `Papers.«arxiv-2311.12176».glrPolicy_exponentP1_le_opt` (`\label{thm:main_result1}`,
  `\label{thm:main_result2}`).
* `Papers.«arxiv-2311.12176».bernoulliTable1_table2_glr_tight`,
  `Papers.«arxiv-2311.12176».erratum_table1_hkl_pos_violation`,
  `Papers.«arxiv-2311.12176».bernoulliTable1Perturbed`,
  `Papers.«arxiv-2311.12176».bernoulliTable1Perturbed_table2_minimax` (`\label{sec:model}`,
  `\label{table:1}`, `\label{table:2}`).
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section GLRPolicyTightness

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]

private lemma glrArmDist_real_singleton_ne' (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (η₀ : ℝ) (n : ℕ) (θ : Θ) {x : Fin (K + 1)} (hx : x ≠ 0) :
    (glrArmDist q w η₀ n θ).real {x} = (glrAlpha q w η₀ n θ : ℝ) * (w θ x : ℝ) := by
  rw [Measure.real_def, glrArmDist_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_sum,
    Finset.sum_apply, ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
    Measure.dirac_apply' 0 (measurableSet_singleton x),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx.symm), mul_zero, zero_add,
    Finset.sum_eq_single x]
  · rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem rfl,
      mul_one, ENNReal.coe_toReal, NNReal.coe_mul]
  · intro y _ hy; rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply' y (measurableSet_singleton x),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy), mul_zero]
  · intro hx'; exact absurd (Finset.mem_univ x) hx'

private lemma glrArmDist_nonnull_sum_eq_alpha' (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) {θ : Θ} (hw : IsNonNullWeights (w θ)) (η₀ : ℝ) (n : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0), (glrArmDist q w η₀ n θ).real {x} =
      (glrAlpha q w η₀ n θ : ℝ) := by
  have hwsum : ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0), (w θ x : ℝ) = 1 := by
    have hfull : ∑ x : Fin (K + 1), (w θ x : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw.2
    rw [← hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ≠ 0),
      show Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} from by ext x; simp,
      Finset.sum_singleton, hw.1, NNReal.coe_zero, add_zero]
  rw [Finset.sum_congr rfl fun x hx ↦
    glrArmDist_real_singleton_ne' q w η₀ n θ (Finset.mem_filter.mp hx).2,
    ← Finset.mul_sum, hwsum, mul_one]

private lemma eventually_rpow_le_rpow' {p q C : ℝ} (hpq : p < q) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ p ≤ (n : ℝ) ^ q := by
  have hlim := ((tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_ge_atTop C] with n _ hge
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hn_pos.le p)).trans_eq
    (by dsimp only [Function.comp_def]; rw [← Real.rpow_add hn_pos, sub_add_cancel])

private lemma trajLaw_real_couple_le_stopIdx' {Dec : Type*} [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {t : ℕ} {P : (Iic t → StepCoord K 𝒴 𝒵) → Prop} (hPm : MeasurableSet {h | P h}) :
    (trajLaw π ν q).real {ω | (t : WithTop ℕ) ≤ π.stopIdx ω ∧ P (frestrictLe t ω)} =
      (trajLaw π.dummyPolicy ν q).real
        {ω | (t : WithTop ℕ) ≤ π.stopIdx ω ∧ P (frestrictLe t ω)} := by
  have hpre : {ω : ℕ → StepCoord K 𝒴 𝒵 | (t : WithTop ℕ) ≤ π.stopIdx ω ∧ P (frestrictLe t ω)} =
      frestrictLe t ⁻¹' ({h | π.notStoppedBefore t h} ∩ {h | P h}) := by
    ext ω; simp [← π.notStoppedBefore_frestrictLe_iff t ω]
  rw [hpre, Measure.real_def, Measure.real_def, trajLaw_eq_dummyPolicy_of_le_stopIdx π ν q
    ((π.measurableSet_notStoppedBefore t).inter hPm) fun _ hh ↦ hh.1]

private lemma glrPolicy_mlWrong_tendsto' [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (hw_pos : ∀ θ x, x ≠ 0 → 0 < w θ x) {η₀ : ℝ} (hη₀ : 0 < η₀) (ζ₁ : ℝ) (θ : Θ) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy
        (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ})
      atTop (𝓝 0) := by
  classical
  obtain ⟨c_lo, _, _, hc_lo, _, _, _, hα_bd, _⟩ := glrAlpha_bounds hK q hχ hno w hw hη₀
  let alt := Finset.univ.filter (fun θ' ↦ θ' ≠ θ)
  let kl_min := (Finset.univ ×ˢ alt).inf' (Finset.univ_nonempty.product (alt_nonempty hΘ θ))
    fun p ↦ klMixRate ν θ p.2 (w p.1)
  have hkl_min_pos : 0 < kl_min := glr_pair_klMixRate_pos hkl_fin hdist hw_pos θ
    (alt_nonempty hΘ θ) fun _ h ↦ (Finset.mem_filter.mp h).2
  have : ∀ n θ'', IsProbabilityMeasure (glrArmDist q w η₀ n θ'') :=
    fun n θ'' ↦ isProbabilityMeasure_glrArmDist q w (hw θ'') η₀ n
  refine lem1_mlWrong_tail_bound (α := 1 / 2) (glrPolicy ν q w hw η₀ ζ₁) ν q (glrArmDist q w η₀)
    (fun n ↦ glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n) hkl_fin hM_pos hM_bdd θ
    (mul_pos hc_lo hkl_min_pos) (fun n θ'' θ' hθ' ↦ ?_) (by norm_num : (0 : ℝ) < 1 / 8) β
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), div_zero]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg
  · exact (show c_lo * kl_min / (n : ℝ) ^ (1 / 2 : ℝ) = (c_lo / Real.sqrt n) * kl_min by
      rw [Real.sqrt_eq_rpow]; ring).trans_le (glrArmDist_klDrift_ge q ν w η₀ n θ θ'' θ'
        hkl_min_pos.le (hα_bd n θ'' (Nat.pos_of_ne_zero hn0)).1 (Finset.inf'_le
          (s := Finset.univ ×ˢ alt) (b := (θ'', θ')) (fun p : Θ × Θ ↦ klMixRate ν θ p.2 (w p.1))
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hθ'⟩⟩)))

private lemma glrPolicy_activeCount_eventually_le [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (hK : 1 ≤ K) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    {η₀ : ℝ} (hη₀ : 0 < η₀) (ζ₁ : ℝ) (θ : Θ) :
    ∀ᶠ n : ℕ in atTop, (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy (ν θ) (q θ)).real
      {ω | (n : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.range (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))),
        if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0} ≤
      Real.exp (-(3 / 32 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  obtain ⟨_, c_hi, _, _, hc_hi, _, _, hα_bd, _⟩ := glrAlpha_bounds hK q hχ hno w hw hη₀
  let f_act : Fin (K + 1) × 𝒴 → ℝ := fun s ↦ if s.1 ≠ 0 then (-1 : ℝ) else 0
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_rpow_le_rpow' (p := 1 / 8) (q := 1 / 4) (C := 4 * c_hi) (by norm_num),
    eventually_rpow_le_rpow' (p := 0) (q := 1 / 4) (C := 4 * (c_hi + 1)) (by norm_num)] with
    n hn h_8 h_0
  have hn_pos : (0 : ℝ) < n := by positivity
  let πn := glrPolicy ν q w hw η₀ ζ₁ n; let R₀ := Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))
  have hact_ctrl : ∀ k a, ∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k a).real {x} *
      (if x ≠ 0 then (1 : ℝ) else 0) ≤ c_hi / Real.sqrt n := fun k a ↦ by
    rw [Policy.effectiveCtrl_dummyPolicy, (IsMLControlPolicy_def _ _ _).mp
      (glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n)]
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [glrArmDist_nonnull_sum_eq_alpha' q w (hw _) η₀ n]; exact (hα_bd n _ hn).2
  have hsum_ub : (R₀ : ℝ) * (c_hi / Real.sqrt n) ≤ (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hdiv : (n : ℝ) ^ (5 / 8 : ℝ) / Real.sqrt n = (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]; norm_num
    have h1sn : 1 / Real.sqrt n ≤ 1 := div_le_one_of_le₀
      (by simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)) (by positivity)
    rw [Real.rpow_zero, mul_one] at h_0
    calc (R₀ : ℝ) * (c_hi / Real.sqrt n) ≤ ((n : ℝ) ^ (5 / 8 : ℝ) + 1) * (c_hi / Real.sqrt n) :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)
      _ = c_hi * ((n : ℝ) ^ (5 / 8 : ℝ) / Real.sqrt n) + c_hi * (1 / Real.sqrt n) := by ring
      _ ≤ c_hi * (n : ℝ) ^ (1 / 8 : ℝ) + c_hi * 1 := by rw [hdiv]; gcongr
      _ ≤ (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hfr := gatedStep_freedman_ge_le πn.dummyPolicy (ν θ) (q θ) f_act
    (measurable_fin_apply (fun x _ ↦ if x ≠ 0 then (-1 : ℝ) else 0) fun _ ↦ measurable_const)
    zero_le_one (fun x ↦ ae_of_all _ fun _ ↦ by dsimp [f_act]; split_ifs <;> norm_num)
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) R₀
    (S := {ω | (n : ℝ) ^ (1 / 4 : ℝ) ≤
      ∑ k ∈ Finset.range R₀, if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0})
    (v := (n : ℝ) ^ (1 / 4 : ℝ)) (δ := (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ))
    (by positivity) (Real.rpow_pos_of_pos hn_pos _) (fun ω ↦ by
      simp_rw [one_mul, show ∀ x, ∫ y, f_act (x, y) ^ 2 ∂(ν θ x) = if x ≠ 0 then 1 else 0 from
        fun x ↦ by dsimp only [f_act]; by_cases hx : x = 0 <;> simp [hx]]
      exact ((Finset.sum_le_sum fun k _ ↦ hact_ctrl k (aliceHist k ω)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans
        (hsum_ub.trans (mul_le_of_le_one_left (by positivity) (by norm_num))))
    (ae_of_all _ fun ω (hω : (n : ℝ) ^ (1 / 4 : ℝ) ≤ _) ↦ by
      have hE₀ : ∀ k, -(∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real
          {x} * ∫ y, f_act (x, y) ∂(ν θ x)) ≤ c_hi / Real.sqrt n := fun k ↦ by
        rw [← Finset.sum_neg_distrib]; exact (Finset.sum_congr rfl fun x _ ↦ by
          dsimp [f_act]; by_cases hx : x = 0 <;> simp [hx]).trans_le (hact_ctrl k (aliceHist k ω))
      have hterm : ∑ k ∈ Finset.range R₀, (1 : ℝ) * ((∑ x : Fin (K + 1),
          (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, f_act (x, y) ∂(ν θ x)) - f_act ((ω (k + 1)).1, (ω (k + 1)).2.1)) =
          (∑ k ∈ Finset.range R₀, if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) -
            ∑ k ∈ Finset.range R₀, -(∑ x : Fin (K + 1),
              (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
                ∫ y, f_act (x, y) ∂(ν θ x)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [f_act]; by_cases hx : (ω (k + 1)).1 = 0 <;> simp [hx]; ring
      have hEsum := ((Finset.sum_le_sum fun k _ ↦ hE₀ k).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans hsum_ub
      rw [hterm]; linarith)
  refine hfr.trans (Real.exp_le_exp.mpr ?_)
  have hr_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)
  have hsq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := sq _
  rw [mul_pow, hsq]
  linarith [show -((1 / 2 : ℝ) ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) /
    (2 * ((n : ℝ) ^ (1 / 4 : ℝ) + 2 * 1 * (1 / 2 * (n : ℝ) ^ (1 / 4 : ℝ)) / 3)) =
    -(3 / 32) * (n : ℝ) ^ (1 / 4 : ℝ) by field_simp [hr_pos.ne']; ring]

private lemma glrPolicy_stopIdx_lt_tendsto [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (hw_pos : ∀ θ x, x ≠ 0 → 0 < w θ x) {η₀ ζ₁ : ℝ} (hη₀ : 0 < η₀)
    {γ τ κ c_rat : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : (γ : EReal) < exponentP1 (glrPolicy ν q w hw η₀ ζ₁) ν q)
    (hτ_pos : 0 < τ) (hτ_lt : τ < κ) (hκ_lt : κ < 1) (_hc_rat : 0 < c_rat)
    (θ₀ θ' : Θ) (hθ' : θ' ≠ θ₀)
    (hm_eq : ∀ᶠ n : ℕ in atTop, (Nat.floor (τ * γ * Real.sqrt n /
      ((glrAlpha q w η₀ n θ₀ : ℝ) * klMixRate ν θ₀ θ' (w θ₀))) : ℝ) ≤ c_rat * n) :
    let m (n : ℕ) : ℕ := Nat.floor (τ * γ * Real.sqrt n /
      ((glrAlpha q w η₀ n θ₀ : ℝ) * klMixRate ν θ₀ θ' (w θ₀)))
    Tendsto (fun n : ℕ ↦ (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n) (ν θ₀) (q θ₀)).real
      {ω | (glrPolicy ν q w hw η₀ ζ₁ n).stopIdx ω < (m n : WithTop ℕ)}) atTop (𝓝 0) := by
  classical
  intro m
  let π := glrPolicy ν q w hw η₀ ζ₁; let K_kl := klMixRate ν θ₀ θ' (w θ₀)
  have hK_pos : 0 < K_kl := klMixRate_pos_of_dist hkl_fin hdist (hw_pos θ₀) hθ'.symm
  obtain ⟨c_lo, _, _, hc_lo, _, _, _, hα_bd, _⟩ := glrAlpha_bounds hK q hχ hno w hw hη₀
  let c_δ : ℝ := (κ - τ) * γ / 2; let c_v : ℝ := τ * γ * M ^ 2 / K_kl + 1
  let c_exp : ℝ := c_δ ^ 2 / (2 * (c_v + 2 * M * c_δ / 3))
  have hc_δ_pos : 0 < c_δ := by dsimp [c_δ]; nlinarith
  have hc_exp_pos : 0 < c_exp := by dsimp [c_exp, c_v]; positivity
  let g_ub : ℕ → ℝ := fun n ↦
    (1 - (trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
      κ * γ * Real.sqrt n ≤ pathLLR ν θ₀ θ' r (aliceHist r ω)}) +
    c_rat * ((n : ℝ) ^ (1 : ℝ) * (trajLaw (π n).dummyPolicy (ν θ₀) (q θ₀)).real
      {ω | ∃ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ₀}) +
    c_rat * ((n : ℝ) ^ (1 : ℝ) * Real.exp (-(3 / 32 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) +
    c_rat * ((n : ℝ) ^ (1 : ℝ) * Real.exp (-c_exp * (n : ℝ) ^ (1 / 2 : ℝ)))
  have hg_lim : Tendsto g_ub atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (llr_lower_bound_of_lt_exponentP1 π ν q hkl_fin hγ_pos hγ_lt hκ_lt θ₀ θ' hθ')
    have h2 := (glrPolicy_mlWrong_tendsto' hK hΘ ν q hkl_fin hdist hM_pos hM_bdd hχ hno w hw
      hw_pos hη₀ ζ₁ θ₀ 1).const_mul c_rat
    have h3 := (tendsto_rpow_mul_exp_neg_rpow (γ := 1) (by norm_num : (0 : ℝ) < 3 / 32)
      (by norm_num : (0 : ℝ) < 1 / 4)).const_mul c_rat
    have h4 := (tendsto_rpow_mul_exp_neg_rpow (γ := 1) hc_exp_pos
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul c_rat
    simpa [g_ub] using ((h1.add h2).add h3).add h4
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hg_lim
  filter_upwards [eventually_ge_atTop (1 : ℕ), hm_eq,
    glrPolicy_activeCount_eventually_le hK ν q hχ hno w hw hη₀ ζ₁ θ₀,
    eventually_rpow_le_rpow' (p := 1 / 4) (q := 1 / 2) (C := M / (c_δ / 2)) (by norm_num),
    eventually_rpow_le_rpow' (p := 0) (q := 1 / 2) (C := M / (c_δ / 2)) (by norm_num)] with
    n hn hm_ub hact_n h_14 h_0
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hα_pos : 0 < (glrAlpha q w η₀ n θ₀ : ℝ) := lt_of_lt_of_le (by positivity) (hα_bd n θ₀ hn).1
  let πn := π n; let μ := trajLaw πn (ν θ₀) (q θ₀)
  let μ_dum := trajLaw πn.dummyPolicy (ν θ₀) (q θ₀)
  let R₀ := Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))
  let E_llr : Set (ℕ → StepCoord K 𝒴 𝒵) := {ω | ∃ r : ℕ,
    πn.stopIdx ω = (r : WithTop ℕ) ∧ κ * γ * Real.sqrt n ≤ pathLLR ν θ₀ θ' r (aliceHist r ω)}
  have hE_llr_meas : MeasurableSet E_llr := by
    rw [show E_llr = ⋃ r : ℕ, {ω | πn.stopIdx ω = (r : WithTop ℕ)} ∩
        ((fun ω ↦ pathLLR ν θ₀ θ' r (aliceHist r ω)) ⁻¹' Set.Ici (κ * γ * Real.sqrt n)) from by
      ext ω; simp [E_llr]]
    exact MeasurableSet.iUnion fun r ↦
      (πn.isStoppingTime_stopIdx.measurable' (measurableSet_singleton _)).inter
        (((measurable_pathLLR ν θ₀ θ' r).comp (measurable_aliceHist r)) measurableSet_Ici)
  let E_ml : Set (ℕ → StepCoord K 𝒴 𝒵) := {ω | ∃ r : ℕ,
    (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ₀}
  let E_act : Set (ℕ → StepCoord K 𝒴 𝒵) := {ω | (n : ℝ) ^ (1 / 4 : ℝ) ≤
    ∑ k ∈ Finset.range R₀, if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0}
  let A_t : ℕ → Set (ℕ → StepCoord K 𝒴 𝒵) := fun t ↦
    {ω | (t : WithTop ℕ) ≤ πn.stopIdx ω ∧ κ * γ * Real.sqrt n ≤ pathLLR ν θ₀ θ' t (aliceHist t ω)}
  have hlt_sub : {ω | πn.stopIdx ω < (m n : WithTop ℕ)} ⊆
      E_llrᶜ ∪ ⋃ t ∈ Finset.range (m n), A_t t := fun ω hlt ↦ by
    by_cases hllr : ω ∈ E_llr
    · obtain ⟨t, ht, hge⟩ := hllr
      change πn.stopIdx ω < (m n : WithTop ℕ) at hlt; rw [ht, Nat.cast_lt] at hlt
      exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hlt) ⟨ht.symm.le, hge⟩)
    · exact Or.inl hllr
  have hlt_bd : μ.real {ω | πn.stopIdx ω < (m n : WithTop ℕ)} ≤
      (1 - μ.real E_llr) + ∑ t ∈ Finset.range (m n), μ.real (A_t t) :=
    (measureReal_mono hlt_sub).trans ((measureReal_union_le _ _).trans (add_le_add
      (by rw [measureReal_compl hE_llr_meas, probReal_univ]) (measureReal_biUnion_finset_le _ _)))
  let g_step : Fin (K + 1) × 𝒴 → ℝ := fun s ↦ -stepLLR ν θ₀ θ' s
  have hg_meas : Measurable g_step := (measurable_stepLLR ν θ₀ θ').neg
  have hg_bdd : ∀ x : Fin (K + 1), ∀ᵐ y ∂(ν θ₀ x), |g_step (x, y)| ≤ M := fun x ↦
    (hM_bdd θ₀ θ' x).mono fun _ hy ↦ by dsimp only [g_step]; rw [stepLLR_def, abs_neg]; exact hy
  let gate : (k : ℕ) → (Iic k → Fin (K + 1) × 𝒴) → ℝ := fun k h ↦
    if R₀ ≤ k ∧ mlEst ν k h = θ₀ then 1 else 0
  have hgate_meas : ∀ k, Measurable (gate k) := fun k ↦ by
    dsimp only [gate]; by_cases h1 : R₀ ≤ k
    · simpa [h1] using Measurable.ite (measurableSet_mlEst_eq ν k θ₀)
        measurable_const measurable_const
    · simp [h1, measurable_const]
  have h0_llr : ∀ᵐ y ∂(ν θ₀ 0), llr (ν θ₀ 0) (ν θ' 0) y = 0 := by
    rw [klDiv_eq_zero_iff.mp (hkl_null θ₀ θ')]; exact llr_self _
  have h0_int : ∫ y, g_step (0, y) ∂(ν θ₀ 0) = 0 := by
    simp_rw [g_step, stepLLR_def, integral_neg]
    rw [integral_congr_ae h0_llr, integral_zero, neg_zero]
  have h0_sq : ∫ y, g_step (0, y) ^ 2 ∂(ν θ₀ 0) = 0 := by
    simp_rw [g_step, stepLLR_def]
    rw [integral_congr_ae (h0_llr.mono fun _ h ↦ by rw [h, neg_zero, sq, mul_zero]), integral_zero]
  have hsq_le : ∀ x, ∫ y, g_step (x, y) ^ 2 ∂(ν θ₀ x) ≤ M ^ 2 := fun x ↦ by
    have h2 : ∀ᵐ y ∂(ν θ₀ x), g_step (x, y) ^ 2 ≤ M ^ 2 := (hg_bdd x).mono fun y hy ↦ by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (g_step (x, y))]) hy
    exact (integral_mono_ae (Integrable.of_bound ((hg_meas.comp
      (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable (M ^ 2)
      (h2.mono fun _ hy ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])) (integrable_const _)
      h2).trans_eq (by simp)
  have hE₀_θ : ∀ k h, mlEst ν k h = θ₀ → ∑ x : Fin (K + 1),
      (πn.dummyPolicy.effectiveCtrl k h).real {x} * ∫ y, g_step (x, y) ∂(ν θ₀ x) =
      -(glrAlpha q w η₀ n θ₀ : ℝ) * K_kl := fun k h hest ↦ by
    rw [Policy.effectiveCtrl_dummyPolicy, (IsMLControlPolicy_def _ _ _).mp
        (glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n), hest,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ≠ 0),
      show Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} from by ext x; simp,
      Finset.sum_singleton, h0_int, mul_zero, add_zero]
    dsimp only [K_kl]; rw [klMixRate_def, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [glrArmDist_real_singleton_ne' q w η₀ n θ₀ (Finset.mem_filter.mp hx).2]
    simp_rw [g_step, stepLLR_def]
    rw [integral_neg, ← (toReal_klDiv_eq_integral_llr_and_le (hkl_fin θ₀ θ' x)
      (hM_bdd θ₀ θ' x)).2.1]; ring
  have hm_n_le : (m n : ℝ) * ((glrAlpha q w η₀ n θ₀ : ℝ) * K_kl) ≤ τ * γ * Real.sqrt n :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (mul_pos hα_pos hK_pos).ne')
  have hnull_ae : ∀ᵐ ω ∂μ_dum, ∀ i : ℕ, (ω i).1 = 0 →
      stepLLR ν θ₀ θ' ((ω i).1, (ω i).2.1) = 0 :=
    (trajLaw_ae_step_y πn.dummyPolicy (ν θ₀) (q θ₀) (fun x y ↦ x = 0 → llr (ν θ₀ 0) (ν θ' 0) y = 0)
      (fun x ↦ by
        by_cases hx : x = 0
        · simpa [hx] using measurableSet_eq_fun (measurable_llr _ _) measurable_const
        · simp [hx])
      (fun x ↦ by
        by_cases hx : x = 0
        · subst hx; exact h0_llr.mono fun _ hy _ ↦ hy
        · exact ae_of_all _ fun _ h0 ↦ absurd h0 hx)).mono fun ω hω i hi ↦ by
      rw [stepLLR_def, hi]; exact hω i hi
  have hL_ae := trajLaw_ae_step_y πn.dummyPolicy (ν θ₀) (q θ₀)
    (fun x y ↦ |llr (ν θ₀ x) (ν θ' x) y| ≤ M)
    (fun _ ↦ measurableSet_le
      (continuous_abs.measurable.comp (measurable_llr _ _)) measurable_const)
    (hM_bdd θ₀ θ')
  have hAt_bd : ∀ t ∈ Finset.range (m n), μ.real (A_t t) ≤
      μ_dum.real E_ml + μ_dum.real E_act + Real.exp (-c_exp * Real.sqrt n) := fun t ht ↦ by
    let P_t (h : Iic t → StepCoord K 𝒴 𝒵) : Prop :=
      κ * γ * Real.sqrt n ≤ pathLLR ν θ₀ θ' t (alicePrefix t h)
    have hPm : MeasurableSet {h | P_t h} := measurableSet_le measurable_const
      ((measurable_pathLLR ν θ₀ θ' t).comp (measurable_alicePrefix t))
    have heq : A_t t = {ω | (t : WithTop ℕ) ≤ πn.stopIdx ω ∧ P_t (frestrictLe t ω)} := rfl
    rw [heq, trajLaw_real_couple_le_stopIdx' πn (ν θ₀) (q θ₀) hPm]
    let B_clean : Set (ℕ → StepCoord K 𝒴 𝒵) :=
      {ω | κ * γ * Real.sqrt n ≤ pathLLR ν θ₀ θ' t (aliceHist t ω) ∧
        (∀ s : ℕ, (n : ℝ) ^ (5 / 8 : ℝ) ≤ (s : ℝ) → mlEst ν s (aliceHist s ω) = θ₀) ∧
        (∑ k ∈ Finset.range R₀, if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (1 / 4 : ℝ)}
    have hsub : {ω | (t : WithTop ℕ) ≤ πn.stopIdx ω ∧ P_t (frestrictLe t ω)} ⊆
        (E_ml ∪ E_act) ∪ B_clean := fun ω hω ↦ by
      by_cases h1 : ω ∈ E_ml
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ω ∈ E_act
        · exact Or.inl (Or.inr h2)
        · refine Or.inr ⟨hω.2, fun s hs ↦ ?_, le_of_not_ge h2⟩
          by_contra hne; exact h1 ⟨s, by rwa [show (1 / 2 + 1 / 8 : ℝ) = 5 / 8 by norm_num], hne⟩
    have hclean_bd : μ_dum.real B_clean ≤ Real.exp (-c_exp * Real.sqrt n) := by
      let v_fr := c_v * Real.sqrt n; let δ_fr := c_δ * Real.sqrt n
      have hqv_bd : ∀ ω : ℕ → StepCoord K 𝒴 𝒵,
          (∑ k ∈ Finset.range t, gate k (aliceHist k ω) *
            ∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
              ∫ y, g_step (x, y) ^ 2 ∂(ν θ₀ x)) ≤ v_fr := fun ω ↦ by
        have hterm : ∀ k ∈ Finset.range t, gate k (aliceHist k ω) * ∑ x : Fin (K + 1),
            (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
              ∫ y, g_step (x, y) ^ 2 ∂(ν θ₀ x) ≤ (glrAlpha q w η₀ n θ₀ : ℝ) * M ^ 2 := fun k _ ↦ by
          dsimp only [gate]; split_ifs with hg
          · rw [one_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ≠ 0),
              show Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} from by ext x; simp,
              Finset.sum_singleton, h0_sq, mul_zero, add_zero, Policy.effectiveCtrl_dummyPolicy,
              (IsMLControlPolicy_def _ _ _).mp (glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n),
              hg.2]
            exact (Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hsq_le x) measureReal_nonneg).trans_eq (by
                rw [← Finset.sum_mul, glrArmDist_nonnull_sum_eq_alpha' q w (hw θ₀) η₀ n])
          · rw [zero_mul]; positivity
        calc _ ≤ (t : ℝ) * ((glrAlpha q w η₀ n θ₀ : ℝ) * M ^ 2) :=
              (Finset.sum_le_sum hterm).trans_eq
                (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
          _ ≤ (m n : ℝ) * ((glrAlpha q w η₀ n θ₀ : ℝ) * M ^ 2) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.mem_range.mp ht).le) (by positivity)
          _ = ((m n : ℝ) * ((glrAlpha q w η₀ n θ₀ : ℝ) * K_kl)) * (M ^ 2 / K_kl) := by
              field_simp [hK_pos.ne']
          _ ≤ (τ * γ * Real.sqrt n) * (M ^ 2 / K_kl) :=
              mul_le_mul_of_nonneg_right hm_n_le (by positivity)
          _ = (τ * γ * M ^ 2 / K_kl) * Real.sqrt n := by ring
          _ ≤ v_fr := mul_le_mul_of_nonneg_right (by dsimp [c_v]; linarith) hsn_pos.le
      have hS_cond : ∀ᵐ ω ∂μ_dum, ω ∈ B_clean →
          δ_fr ≤ ∑ k ∈ Finset.range t, gate k (aliceHist k ω) *
            ((∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
              ∫ y, g_step (x, y) ∂(ν θ₀ x)) - g_step ((ω (k + 1)).1, (ω (k + 1)).2.1)) := by
        filter_upwards [hnull_ae, hL_ae] with ω hnull hLb ⟨hllr, hml, hact⟩
        let t₀ := min t R₀
        let f : ℕ → ℝ := fun k ↦ -(glrAlpha q w η₀ n θ₀ : ℝ) * K_kl +
          stepLLR ν θ₀ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1)
        have hcg : ∀ k ∈ Finset.range t, gate k (aliceHist k ω) *
            ((∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
              ∫ y, g_step (x, y) ∂(ν θ₀ x)) - g_step ((ω (k + 1)).1, (ω (k + 1)).2.1)) =
            if t₀ ≤ k then f k else 0 := fun k hk ↦ by
          have hk_lt : k < t := Finset.mem_range.mp hk
          dsimp only [gate]; by_cases hRk : R₀ ≤ k
          · have hml_k := hml k ((Nat.le_ceil _).trans (by exact_mod_cast hRk))
            have ht0_k : t₀ ≤ k := (min_le_right t R₀).trans hRk
            simp only [hRk, hml_k, and_self, ↓reduceIte, ht0_k, one_mul, hE₀_θ k _ hml_k]
            dsimp [f, g_step]; ring
          · have hnt0 : ¬ t₀ ≤ k := by omega
            simp [hRk, hnt0]
        have hpart : (∑ k ∈ Finset.range t, if t₀ ≤ k then f k else 0) =
            (∑ k ∈ Finset.range t, f k) - ∑ k ∈ Finset.range t₀, f k := by
          have hs : (Finset.range t).filter (t₀ ≤ ·) = Finset.range t \ Finset.range t₀ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]; omega
          rw [← Finset.sum_filter, hs, eq_sub_iff_add_eq,
            Finset.sum_sdiff (Finset.range_mono (min_le_left t R₀))]
        have hsum_gate : ∑ k ∈ Finset.range t, gate k (aliceHist k ω) *
            ((∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
              ∫ y, g_step (x, y) ∂(ν θ₀ x)) - g_step ((ω (k + 1)).1, (ω (k + 1)).2.1)) =
            pathLLR ν θ₀ θ' t (aliceHist t ω) - stepLLR ν θ₀ θ' ((ω 0).1, (ω 0).2.1) -
              (∑ k ∈ Finset.range t₀, stepLLR ν θ₀ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1)) -
              ((t : ℝ) - t₀) * ((glrAlpha q w η₀ n θ₀ : ℝ) * K_kl) := by
          rw [Finset.sum_congr rfl hcg, hpart]
          simp only [f, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [show ∑ k ∈ Finset.range t, stepLLR ν θ₀ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) =
            pathLLR ν θ₀ θ' t (aliceHist t ω) - stepLLR ν θ₀ θ' ((ω 0).1, (ω 0).2.1) from
              eq_sub_iff_add_eq'.mpr (pathLLR_eq_step_add_sum ν θ₀ θ' t ω).symm]
          ring
        have hL0 : stepLLR ν θ₀ θ' ((ω 0).1, (ω 0).2.1) ≤ M := by
          rw [stepLLR_def]; exact (abs_le.mp (hLb 0)).2
        have hLR₀ : ∑ k ∈ Finset.range t₀, stepLLR ν θ₀ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) ≤
            M * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have hpt : ∀ k ∈ Finset.range t₀, stepLLR ν θ₀ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) ≤
              M * (if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) := fun k _ ↦ by
            by_cases hx : (ω (k + 1)).1 = 0
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd hx h, mul_zero]; exact (hnull _ hx).le
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, mul_one, stepLLR_def]
              exact (abs_le.mp (hLb (k + 1))).2
          exact (Finset.sum_le_sum hpt).trans ((Finset.mul_sum _ _ _).symm.le.trans
            (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (min_le_right t R₀)) fun _ _ _ ↦ by
                split_ifs <;> positivity).trans hact) hM_pos.le))
        have hdrift_ub : ((t : ℝ) - t₀) * ((glrAlpha q w η₀ n θ₀ : ℝ) * K_kl) ≤
            τ * γ * Real.sqrt n :=
          (mul_le_mul_of_nonneg_right ((sub_le_self (t : ℝ) (Nat.cast_nonneg t₀)).trans
            (by exact_mod_cast (Finset.mem_range.mp ht).le)) (by positivity)).trans hm_n_le
        have he1 : M * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (c_δ / 2) * Real.sqrt n := by
          have hmul := mul_le_mul_of_nonneg_left h_14 (half_pos hc_δ_pos).le
          rw [← mul_assoc, mul_div_cancel₀ _ (half_pos hc_δ_pos).ne'] at hmul
          rw [Real.sqrt_eq_rpow]
          linarith
        have he2 : M ≤ (c_δ / 2) * Real.sqrt n := by
          have hmul := mul_le_mul_of_nonneg_left h_0 (half_pos hc_δ_pos).le
          rw [Real.rpow_zero, mul_one, mul_div_cancel₀ _ (half_pos hc_δ_pos).ne'] at hmul
          rw [Real.sqrt_eq_rpow]
          linarith
        rw [hsum_gate]; dsimp only [δ_fr, c_δ] at he1 he2 ⊢; linarith
      have hfr := gatedStep_freedman_ge_le πn.dummyPolicy (ν θ₀) (q θ₀) g_step hg_meas hM_pos.le
        hg_bdd gate hgate_meas (fun k h ↦ by dsimp only [gate]; split_ifs <;> norm_num) t
        (v := v_fr) (δ := δ_fr) (by dsimp [δ_fr]; positivity) (by dsimp [v_fr]; positivity)
        hqv_bd hS_cond
      refine hfr.trans (Real.exp_le_exp.mpr ?_)
      have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      dsimp only [δ_fr, v_fr, c_exp]; rw [mul_pow, Real.sq_sqrt hn_pos.le,
        show c_δ ^ 2 * (n : ℝ) = c_δ ^ 2 * (Real.sqrt n * Real.sqrt n) from by rw [← hn_eq]]
      exact le_of_eq (by field_simp [hsn_pos.ne'])
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) hclean_bd))
  have hsum_At : ∑ t ∈ Finset.range (m n), μ.real (A_t t) ≤
      c_rat * ((n : ℝ) ^ (1 : ℝ) * μ_dum.real E_ml) +
      c_rat * ((n : ℝ) ^ (1 : ℝ) * Real.exp (-(3 / 32 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) +
      c_rat * ((n : ℝ) ^ (1 : ℝ) * Real.exp (-c_exp * (n : ℝ) ^ (1 / 2 : ℝ))) := by
    refine (Finset.sum_le_sum hAt_bd).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_one, Real.sqrt_eq_rpow]
    have h1 := (mul_le_mul_of_nonneg_right hm_ub (measureReal_nonneg (μ := μ_dum) (s := E_ml))
      ).trans_eq (mul_assoc _ _ _)
    have h2 := ((mul_le_mul_of_nonneg_left hact_n (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hm_ub (Real.exp_nonneg _))).trans_eq (mul_assoc _ _ _)
    have h3 := (mul_le_mul_of_nonneg_right hm_ub
      (Real.exp_nonneg (-c_exp * (n : ℝ) ^ (1 / 2 : ℝ)))).trans_eq (mul_assoc _ _ _)
    linarith
  dsimp only [g_ub, m, μ, μ_dum, πn, π, E_llr, E_ml] at hsum_At hlt_bd ⊢; linarith

/-- Converse tightness for `glrPolicy` without requiring `hkl_pos`: the achieved error exponent
never exceeds `√(2 * η₀) * inf_θ thetaWeightVal ν q θ (w θ)`. -/
theorem glrPolicy_exponentP1_le [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (hw_pos : ∀ θ x, x ≠ 0 → 0 < w θ x) {η₀ ζ₁ : ℝ} (hη₀ : 0 < η₀) (hζ₁ : 0 < ζ₁) :
    exponentP1 (glrPolicy ν q w hw η₀ ζ₁) ν q ≤
      ((Real.sqrt (2 * η₀) * Finset.univ.inf' Finset.univ_nonempty
        (fun θ ↦ thetaWeightVal ν q θ (w θ)) : ℝ) : EReal) := by
  classical
  let opt : ℝ := Finset.univ.inf' Finset.univ_nonempty fun θ ↦ thetaWeightVal ν q θ (w θ)
  have hopt_pos : 0 < opt := by
    rw [Finset.lt_inf'_iff]; intro θ _
    obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ) (hno θ)
    have hχ_pos : 0 < (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal :=
      lt_of_lt_of_le hc₀_pos (hc₀_le (w θ) (hw θ))
    have halt := alt_nonempty hΘ θ
    have hinf_le : (Finset.univ.filter (· ≠ θ)).inf' halt (fun t ↦ pairRatio ν q θ (w θ) t) ≤
        thetaWeightVal ν q θ (w θ) :=
      (le_thetaWeightVal_iff ν q θ (w θ)
        ⟨halt.choose, (Finset.mem_filter.mp halt.choose_spec).2⟩).mpr fun θ' hθ' ↦
          Finset.inf'_le (fun t ↦ pairRatio ν q θ (w θ) t)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ θ', hθ'⟩)
    refine hinf_le.trans_lt' ?_
    rw [Finset.lt_inf'_iff]; intro θ' hθ'
    rw [pairRatio_of_ne_top _ _ _ _ _ (chiSqDiv_nonNullMix_ne_top (hχ θ) (w θ))]
    exact div_pos (klMixRate_pos_of_dist hkl_fin hdist (hw_pos θ)
      (Finset.mem_filter.mp hθ').2.symm) (Real.sqrt_pos.mpr hχ_pos)
  by_contra! hlt
  obtain ⟨γ, hr_lt_γ, hγ_lt⟩ : ∃ γ : ℝ, Real.sqrt (2 * η₀) * opt < γ ∧
      (γ : EReal) < exponentP1 (glrPolicy ν q w hw η₀ ζ₁) ν q := by
    cases hx : exponentP1 (glrPolicy ν q w hw η₀ ζ₁) ν q with
    | bot => rw [hx] at hlt; exact absurd hlt (not_lt_of_ge bot_le)
    | top => exact ⟨Real.sqrt (2 * η₀) * opt + 1, by linarith, EReal.coe_lt_top _⟩
    | coe e => rw [hx, EReal.coe_lt_coe_iff] at hlt
               exact ⟨(Real.sqrt (2 * η₀) * opt + e) / 2, by linarith,
                 EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hsn₀_pos : 0 < Real.sqrt (2 * η₀) := Real.sqrt_pos.mpr (by positivity)
  have hγ_pos : 0 < γ := (mul_pos hsn₀_pos hopt_pos).trans hr_lt_γ
  obtain ⟨θ₀, _, hθ₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun θ ↦ thetaWeightVal ν q θ (w θ))
  obtain ⟨θ', hθ'_mem, hθ'_eq⟩ := Finset.exists_mem_eq_inf' (alt_nonempty hΘ θ₀)
    (pairRatio ν q θ₀ (w θ₀))
  have hθ' : θ' ≠ θ₀ := (Finset.mem_filter.mp hθ'_mem).2
  have hpr_eq : pairRatio ν q θ₀ (w θ₀) θ' = opt := by
    have htw : thetaWeightVal ν q θ₀ (w θ₀) = pairRatio ν q θ₀ (w θ₀) θ' := by
      rw [← hθ'_eq, thetaWeightVal_def]
      exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨t, _, rfl⟩; exact pairRatio_nonneg _ _ _ _ _⟩
          ⟨θ', hθ', hθ'_eq ▸ rfl⟩)
        (le_csInf ⟨_, θ', hθ', rfl⟩ fun _ ⟨t, ht, hr⟩ ↦
          hr ▸ Finset.inf'_le (pairRatio ν q θ₀ (w θ₀))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩))
    exact htw.symm.trans hθ₀_eq.symm
  let τ : ℝ := (1 + Real.sqrt (2 * η₀) * opt / γ) / 2
  have hrat_lt : Real.sqrt (2 * η₀) * opt / γ < 1 := (div_lt_one hγ_pos).mpr hr_lt_γ
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hτγ_gt : Real.sqrt (2 * η₀) * opt < τ * γ := by
    dsimp [τ]; field_simp [hγ_pos.ne']; linarith
  let κ : ℝ := (1 + τ) / 2; let c_rat : ℝ := τ * γ / (Real.sqrt (2 * η₀) * opt)
  have hc_rat_gt1 : 1 < c_rat := (one_lt_div (mul_pos hsn₀_pos hopt_pos)).mpr hτγ_gt
  let K_kl := klMixRate ν θ₀ θ' (w θ₀)
  have hK_pos : 0 < K_kl := klMixRate_pos_of_dist hkl_fin hdist (hw_pos θ₀) hθ'.symm
  obtain ⟨_, _, _, _, _, _, _, _, hα_eq⟩ := glrAlpha_bounds hK q hχ hno w hw hη₀
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ₀) (hno θ₀)
  let χ₀ := (chiSqDiv (nonNullMix (w θ₀) (q θ₀)) (q θ₀ 0)).toReal
  have hχ₀_pos : 0 < χ₀ := lt_of_lt_of_le hc₀_pos (hc₀_le (w θ₀) (hw θ₀))
  have hopt_val : opt = K_kl / Real.sqrt χ₀ := by
    rw [← hpr_eq, pairRatio_of_ne_top _ _ _ _ _ (chiSqDiv_nonNullMix_ne_top (hχ θ₀) (w θ₀))]
  let m (n : ℕ) : ℕ := Nat.floor (τ * γ * Real.sqrt n / ((glrAlpha q w η₀ n θ₀ : ℝ) * K_kl))
  have hX_eq : ∀ᶠ n : ℕ in atTop,
      τ * γ * Real.sqrt n / ((glrAlpha q w η₀ n θ₀ : ℝ) * K_kl) = c_rat * n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hα_eq] with n hn hαn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    rw [hαn θ₀]; dsimp [c_rat]; rw [hopt_val]
    field_simp [hsn₀_pos.ne', hK_pos.ne', (Real.sqrt_pos.mpr hχ₀_pos).ne', hsn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]; ring
  have hm_eq : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ c_rat * n :=
    hX_eq.mono fun _ hXn ↦ (Nat.floor_le (by positivity)).trans_eq hXn
  have hm_ge_n : ∀ᶠ n : ℕ in atTop, n ≤ m n := by
    have hbig := (tendsto_natCast_atTop_atTop.const_mul_atTop
      (sub_pos.mpr hc_rat_gt1)).eventually_ge_atTop 1
    filter_upwards [hX_eq, hbig] with n hXn h1
    dsimp only [m]; rw [hXn]
    have hfl := Nat.lt_floor_add_one (c_rat * (n : ℝ))
    have hlt : (n : ℝ) < (Nat.floor (c_rat * (n : ℝ)) : ℝ) + 1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  have hm_lim := glrPolicy_stopIdx_lt_tendsto (κ := κ) hK hΘ ν q hkl_fin hkl_null hdist hM_pos
    hM_bdd hχ hno w hw hw_pos hη₀ hγ_pos hγ_lt hτ_pos (by dsimp [κ, τ]; linarith)
    (by dsimp [κ, τ]; linarith) (zero_lt_one.trans hc_rat_gt1) θ₀ θ' hθ' hm_eq
  have h1_lim : Tendsto (fun n : ℕ ↦ 1 - (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n) (ν θ₀)
      (q θ₀)).real {ω | (n : WithTop ℕ) < (glrPolicy ν q w hw η₀ ζ₁ n).stopTime ω})
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((timeBudgetOk_def _ _ _).mp (glrPolicy_timeBudgetOk hK hΘ ν q hkl_fin hkl_null hdist
        hM_pos hM_bdd hχ hno w hw hw_pos hη₀ hζ₁) θ₀)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      1 - (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n) (ν θ₀) (q θ₀)).real
        {ω | (n : WithTop ℕ) < (glrPolicy ν q w hw η₀ ζ₁ n).stopTime ω} ≤
      (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n) (ν θ₀) (q θ₀)).real
        {ω | (glrPolicy ν q w hw η₀ ζ₁ n).stopIdx ω < (m n : WithTop ℕ)} := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hm_ge_n] with n hn hnm
    let πn := glrPolicy ν q w hw η₀ ζ₁ n
    have hlt_meas : MeasurableSet {ω : ℕ → StepCoord K 𝒴 𝒵 | πn.stopIdx ω < (n : WithTop ℕ)} := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      have heq : {ω : ℕ → StepCoord K 𝒴 𝒵 | πn.stopIdx ω < ((k + 1 : ℕ) : WithTop ℕ)} =
          {ω | πn.stopIdx ω ≤ (k : WithTop ℕ)} := by
        ext ω; simp only [Set.mem_ofPred_eq]; cases πn.stopIdx ω with
        | top => simp
        | coe r => change (r : WithTop ℕ) < ((k + 1 : ℕ) : WithTop ℕ) ↔
            (r : WithTop ℕ) ≤ (k : WithTop ℕ); rw [Nat.cast_lt, Nat.cast_le]; omega
      rw [heq]; exact Filtration.piLE.le k _ (πn.isStoppingTime_stopIdx k)
    have hcompl : {ω : ℕ → StepCoord K 𝒴 𝒵 | (n : WithTop ℕ) < πn.stopTime ω} =
        {ω | πn.stopIdx ω < (n : WithTop ℕ)}ᶜ := by
      ext ω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, πn.stopTime_gt_iff, not_lt]
    rw [hcompl, probReal_compl_eq_one_sub hlt_meas, sub_sub_cancel]
    exact measureReal_mono fun ω (hω : πn.stopIdx ω < (n : WithTop ℕ)) ↦
      lt_of_lt_of_le hω (WithTop.coe_le_coe.mpr hnm)
  exact absurd (le_of_tendsto_of_tendsto h1_lim hm_lim hle_ev) (by norm_num)

/-- Optimal-value converse tightness for `glrPolicy` without requiring `hkl_pos`:
`exponentP1 (glrPolicy ν q w hw η₀ ζ₁) ν q ≤ √(2 * η₀) * p1OptValue ν q`. -/
theorem glrPolicy_exponentP1_le_opt [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (hw_pos : ∀ θ x, x ≠ 0 → 0 < w θ x) {η₀ ζ₁ : ℝ} (hη₀ : 0 < η₀) (hζ₁ : 0 < ζ₁) :
    exponentP1 (glrPolicy ν q w hw η₀ ζ₁) ν q ≤
      ((Real.sqrt (2 * η₀) * p1OptValue ν q : ℝ) : EReal) := by
  refine (glrPolicy_exponentP1_le hK hΘ ν q hkl_fin hkl_null hdist hM_pos hM_bdd hχ hno w hw
    hw_pos hη₀ hζ₁).trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left ?_
    (Real.sqrt_nonneg _)))
  rw [p1OptValue_def, Finset.le_inf'_iff]; intro θ _
  exact (Finset.inf'_le (fun t ↦ thetaWeightVal ν q t (w t)) (Finset.mem_univ θ)).trans
    (thetaWeightVal_le_thetaOptVal hK hΘ ν q hχ hno θ (hw θ))

end GLRPolicyTightness

section TablesAndPerturbation

private lemma binaryKL_pos_of_val_ne' {p q : unitInterval} (h : (p : ℝ) ≠ (q : ℝ)) :
    0 < klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by
  rw [← binaryKL_def, pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
  exact fun heq ↦ h (congrArg Subtype.val heq)

private lemma bernoulliTable2_hχ (q₀ : unitInterval) (hq₀_pos : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 3 / 5) :
    ∀ θ x : Fin 3, x ≠ 0 →
      chiSqDiv (bernoulliTable2 q₀ θ x) (bernoulliTable2 q₀ θ 0) ≠ ∞ := fun θ x hx ↦ by
  have hq₀_lt1 : (q₀ : ℝ) < 1 := hq₀_lt.trans (by norm_num)
  fin_cases x
  · exact absurd rfl hx
  · simp [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one _ hq₀_pos hq₀_lt1]
  · simp [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one _ hq₀_pos hq₀_lt1]

private lemma bernoulliTable2_hno (q₀ : unitInterval) (hq₀_lt : (q₀ : ℝ) < 3 / 5) :
    ∀ θ : Fin 3, ¬ ∃ w : Fin 3 → ℝ≥0,
      IsNonNullWeights w ∧ nonNullMix w (bernoulliTable2 q₀ θ) = bernoulliTable2 q₀ θ 0 := by
  rintro θ ⟨w, hw, heq⟩
  refine bernoulliTable2_no_mixture_eq q₀ hq₀_lt θ ⟨fun i ↦ w i.succ, ?_, ?_⟩
  · rw [Fin.sum_univ_two]; have hs := hw.2; rw [Fin.sum_univ_three, hw.1, zero_add] at hs; exact hs
  · rw [nonNullMix_def, Fin.sum_univ_three, hw.1, zero_smul, zero_add] at heq; exact heq

private lemma bernoulliTable1_hkl_fin :
    ∀ θ₁ θ₂ x : Fin 3, klDiv (bernoulliTable1 θ₁ x) (bernoulliTable1 θ₂ x) ≠ ∞ := by
  intro θ₁ θ₂ x
  fin_cases θ₁ <;> fin_cases θ₂ <;> fin_cases x <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      bernoulliTable1_0_0, bernoulliTable1_0_1, bernoulliTable1_0_2,
      bernoulliTable1_1_0, bernoulliTable1_1_1, bernoulliTable1_1_2,
      bernoulliTable1_2_0, bernoulliTable1_2_1, bernoulliTable1_2_2,
      klDiv_self, ne_eq, ENNReal.zero_ne_top, not_false_eq_true] <;>
    exact (binaryKL_def _ _).symm ▸ binaryKL_ne_top_of_pos_of_lt_one _ (by norm_num) (by norm_num)

private lemma bernoulliTable1_hdist : ∀ θ₁ θ₂ : Fin 3, θ₁ ≠ θ₂ →
    ∃ x ≠ 0, 0 < klDiv (bernoulliTable1 θ₁ x) (bernoulliTable1 θ₂ x) := by
  intro θ₁ θ₂ hne; fin_cases θ₁ <;> fin_cases θ₂
  · exact absurd rfl hne
  · exact ⟨2, by decide, binaryKL_pos_of_val_ne' (by norm_num)⟩
  · exact ⟨1, by decide, binaryKL_pos_of_val_ne' (by norm_num)⟩
  · exact ⟨2, by decide, binaryKL_pos_of_val_ne' (by norm_num)⟩
  · exact absurd rfl hne
  · exact ⟨1, by decide, binaryKL_pos_of_val_ne' (by norm_num)⟩
  · exact ⟨1, by decide, binaryKL_pos_of_val_ne' (by norm_num)⟩
  · exact ⟨1, by decide, binaryKL_pos_of_val_ne' (by norm_num)⟩
  · exact absurd rfl hne

/-- Converse tightness on Tables 1–2: any mixed GLR policy on
`(bernoulliTable1, bernoulliTable2 q₀)` with strictly positive `w`, `η₀`, `ζ₁` satisfies
`exponentP1 ≤ √(2 * η₀) * p1OptValue`. -/
theorem bernoulliTable1_table2_glr_tight (q₀ : unitInterval) (hq₀_pos : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 3 / 5) (w : Fin 3 → Fin 3 → ℝ≥0)
    (hw : ∀ θ, IsNonNullWeights (w θ)) (hw_pos : ∀ θ x, x ≠ 0 → 0 < w θ x)
    {η₀ ζ₁ : ℝ} (hη₀ : 0 < η₀) (hζ₁ : 0 < ζ₁) :
    exponentP1 (glrPolicy bernoulliTable1 (bernoulliTable2 q₀) w hw η₀ ζ₁)
      bernoulliTable1 (bernoulliTable2 q₀) ≤
      ((Real.sqrt (2 * η₀) * p1OptValue bernoulliTable1 (bernoulliTable2 q₀) : ℝ) : EReal) := by
  obtain ⟨_, hM_pos, hM_bdd⟩ := exists_llr_bound_of_fintype bernoulliTable1 bernoulliTable1_hkl_fin
  exact glrPolicy_exponentP1_le_opt (by decide) (by decide) bernoulliTable1 (bernoulliTable2 q₀)
    bernoulliTable1_hkl_fin bernoulliTable1_null_klDiv bernoulliTable1_hdist hM_pos hM_bdd
    (bernoulliTable2_hχ q₀ hq₀_pos hq₀_lt) (bernoulliTable2_hno q₀ hq₀_lt) w hw hw_pos hη₀ hζ₁

/-- Table 1 violates strict KL positivity across every active arm: `bernoulliTable1 0 1` agrees
with `bernoulliTable1 1 1` and `bernoulliTable1 1 2` agrees with `bernoulliTable1 2 2`. -/
theorem erratum_table1_hkl_pos_violation :
    klDiv (bernoulliTable1 0 1) (bernoulliTable1 1 1) = 0 ∧
      klDiv (bernoulliTable1 1 2) (bernoulliTable1 2 2) = 0 := by
  simp [bernoulliTable1_0_1, bernoulliTable1_1_1, bernoulliTable1_1_2, bernoulliTable1_2_2]

/-- Perturbed Table 1 Bernoulli observation family: shifts `(0, 1)` and `(2, 2)` from `9 / 10` to
`9 / 10 - ε` (`0 < ε < 1 / 10`), preserving null-arm equality `ν_θ^0 = Bern(0)` while making all
active arms distinguish every pair of hypotheses. -/
noncomputable def bernoulliTable1Perturbed (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    Fin 3 → Fin 3 → Measure Bool
  | 0, 0 => bernoulliMeasure true false 0
  | 0, 1 => bernoulliMeasure true false ⟨9 / 10 - ε, by linarith, by linarith⟩
  | 0, 2 => bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩
  | 1, 0 => bernoulliMeasure true false 0
  | 1, 1 => bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩
  | 1, 2 => bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩
  | 2, 0 => bernoulliMeasure true false 0
  | 2, 1 => bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩
  | 2, 2 => bernoulliMeasure true false ⟨9 / 10 - ε, by linarith, by linarith⟩

section PerturbedTable1

variable (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 10)

instance instIsProbabilityMeasureBernoulliTable1Perturbed (θ x : Fin 3) :
    IsProbabilityMeasure (bernoulliTable1Perturbed ε hε0 hε1 θ x) := by
  fin_cases θ <;> fin_cases x <;> dsimp [bernoulliTable1Perturbed] <;> infer_instance

@[simp] lemma bernoulliTable1Perturbed_0_0 :
    bernoulliTable1Perturbed ε hε0 hε1 0 0 = bernoulliMeasure true false 0 := by rfl
@[simp] lemma bernoulliTable1Perturbed_0_1 : bernoulliTable1Perturbed ε hε0 hε1 0 1 =
    bernoulliMeasure true false ⟨9 / 10 - ε, by linarith, by linarith⟩ := by rfl
@[simp] lemma bernoulliTable1Perturbed_0_2 : bernoulliTable1Perturbed ε hε0 hε1 0 2 =
    bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩ := by rfl
@[simp] lemma bernoulliTable1Perturbed_1_0 :
    bernoulliTable1Perturbed ε hε0 hε1 1 0 = bernoulliMeasure true false 0 := by rfl
@[simp] lemma bernoulliTable1Perturbed_1_1 : bernoulliTable1Perturbed ε hε0 hε1 1 1 =
    bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩ := by rfl
@[simp] lemma bernoulliTable1Perturbed_1_2 : bernoulliTable1Perturbed ε hε0 hε1 1 2 =
    bernoulliMeasure true false ⟨9 / 10, by norm_num, by norm_num⟩ := by rfl
@[simp] lemma bernoulliTable1Perturbed_2_0 :
    bernoulliTable1Perturbed ε hε0 hε1 2 0 = bernoulliMeasure true false 0 := by rfl
@[simp] lemma bernoulliTable1Perturbed_2_1 : bernoulliTable1Perturbed ε hε0 hε1 2 1 =
    bernoulliMeasure true false ⟨3 / 5, by norm_num, by norm_num⟩ := by rfl
@[simp] lemma bernoulliTable1Perturbed_2_2 : bernoulliTable1Perturbed ε hε0 hε1 2 2 =
    bernoulliMeasure true false ⟨9 / 10 - ε, by linarith, by linarith⟩ := by rfl

/-- Null action `0` gives zero KL divergence between all parameter pairs in
`bernoulliTable1Perturbed`. -/
lemma bernoulliTable1Perturbed_null_klDiv (θ θ' : Fin 3) :
    klDiv (bernoulliTable1Perturbed ε hε0 hε1 θ 0)
      (bernoulliTable1Perturbed ε hε0 hε1 θ' 0) = 0 := by
  fin_cases θ <;> fin_cases θ' <;> simp

/-- All pairwise KL divergences in `bernoulliTable1Perturbed` are finite. -/
lemma bernoulliTable1Perturbed_hkl_fin : ∀ θ₁ θ₂ x : Fin 3,
    klDiv (bernoulliTable1Perturbed ε hε0 hε1 θ₁ x)
      (bernoulliTable1Perturbed ε hε0 hε1 θ₂ x) ≠ ∞ := by
  intro θ₁ θ₂ x
  fin_cases θ₁ <;> fin_cases θ₂ <;> fin_cases x <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      bernoulliTable1Perturbed_0_0, bernoulliTable1Perturbed_0_1, bernoulliTable1Perturbed_0_2,
      bernoulliTable1Perturbed_1_0, bernoulliTable1Perturbed_1_1, bernoulliTable1Perturbed_1_2,
      bernoulliTable1Perturbed_2_0, bernoulliTable1Perturbed_2_1, bernoulliTable1Perturbed_2_2,
      klDiv_self, ne_eq, ENNReal.zero_ne_top, not_false_eq_true] <;>
    exact (binaryKL_def _ _).symm ▸ binaryKL_ne_top_of_pos_of_lt_one _
      (by linarith) (by linarith)

/-- Every distinct pair `θ₁ ≠ θ₂` has strictly positive KL divergence on every active arm `x ≠ 0`
in `bernoulliTable1Perturbed`. -/
lemma bernoulliTable1Perturbed_hkl_pos : ∀ θ₁ θ₂ : Fin 3, θ₁ ≠ θ₂ → ∀ x ≠ 0,
    0 < klDiv (bernoulliTable1Perturbed ε hε0 hε1 θ₁ x)
      (bernoulliTable1Perturbed ε hε0 hε1 θ₂ x) := by
  intro θ₁ θ₂ hne x hx
  fin_cases θ₁ <;> fin_cases θ₂ <;> fin_cases x <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      bernoulliTable1Perturbed_0_1, bernoulliTable1Perturbed_0_2,
      bernoulliTable1Perturbed_1_1, bernoulliTable1Perturbed_1_2,
      bernoulliTable1Perturbed_2_1, bernoulliTable1Perturbed_2_2,
      ne_eq, not_true_eq_false] at hne hx ⊢ <;>
    exact binaryKL_pos_of_val_ne' (by intro h; linarith)

end PerturbedTable1

private lemma exists_glr_achievableP1_of_lt {K : ℕ} {Θ 𝒴 𝒵 : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    {η r : ℝ} (hη : 0 < η) (hr : r < Real.sqrt (2 * η) * p1OptValue ν q) :
    ∃ π : ℕ → Policy K 𝒴 Θ, AdmPolicyP1 ν q η π ∧
      (∀ n, ∃ P_X : Θ → Measure (Fin (K + 1)),
        (∀ θ, IsProbabilityMeasure (P_X θ)) ∧ IsMLControlPolicy (π n) ν P_X) ∧
      (r : EReal) < exponentP1 π ν q := by
  classical
  have hopt_pos : 0 < p1OptValue ν q := p1OptValue_pos hK hΘ ν q hkl_fin hdist hχ hno
  have hsn_pos : 0 < Real.sqrt (2 * η) := Real.sqrt_pos.mpr (by linarith)
  let r₀ := max 0 r; let r' := (r₀ + Real.sqrt (2 * η) * p1OptValue ν q) / 2
  have hr₀_lt : r₀ < Real.sqrt (2 * η) * p1OptValue ν q :=
    max_lt (mul_pos hsn_pos hopt_pos) hr
  have hr_lt' : r < r' := (le_max_right 0 r).trans_lt (by dsimp [r']; linarith)
  have hr'_pos : 0 < r' := by
    have h0 : 0 ≤ r₀ := le_max_left 0 r
    have hprod : 0 < Real.sqrt (2 * η) * p1OptValue ν q := mul_pos hsn_pos hopt_pos
    dsimp [r']; linarith
  let s₀ := (r' + Real.sqrt (2 * η) * p1OptValue ν q) / (2 * p1OptValue ν q)
  have hs₀_pos : 0 < s₀ := div_pos (by positivity) (by positivity)
  have hs₀_eq : s₀ * p1OptValue ν q = (r' + Real.sqrt (2 * η) * p1OptValue ν q) / 2 := by
    dsimp [s₀]; field_simp [hopt_pos.ne']
  let η₀ := s₀ ^ 2 / 2; have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_le : η₀ ≤ η := by
    have hs₀_lt : s₀ < Real.sqrt (2 * η) :=
      lt_of_mul_lt_mul_right (by rw [hs₀_eq]; dsimp [r']; linarith) hopt_pos.le
    have hsq := mul_self_lt_mul_self hs₀_pos.le hs₀_lt
    rw [Real.mul_self_sqrt (by linarith)] at hsq; dsimp [η₀]; linarith
  have hsn₀_eq : Real.sqrt (2 * η₀) = s₀ := by
    rw [show 2 * η₀ = s₀ ^ 2 by dsimp [η₀]; ring, Real.sqrt_sq hs₀_pos.le]
  have hη₀_gt : r' < Real.sqrt (2 * η₀) * p1OptValue ν q := by
    rw [hsn₀_eq, hs₀_eq]; dsimp [r']; linarith
  have hsn₀_pos : 0 < Real.sqrt (2 * η₀) := hsn₀_eq ▸ hs₀_pos
  let δ := (Real.sqrt (2 * η₀) * p1OptValue ν q - r') / (2 * Real.sqrt (2 * η₀))
  obtain ⟨w, hw, hw_pos, hw_ge⟩ := exists_glr_weights_ge hK hΘ ν q hχ hno (δ := δ)
    (div_pos (sub_pos.mpr hη₀_gt) (by positivity))
  choose c_lo _ c_χ hc_lo _ hc_χ_pos hc_χ_le _ hα_eq using
    glrAlpha_bounds hK q hχ hno w hw hη₀_pos
  let kl_min := Finset.univ.inf' Finset.univ_nonempty fun θ : Θ ↦
    (Finset.univ.filter (· ≠ θ)).inf' (alt_nonempty hΘ θ) fun θ' ↦ klMixRate ν θ θ' (w θ)
  have hkl_pos : 0 < kl_min := (Finset.lt_inf'_iff _).mpr fun θ _ ↦
    (Finset.lt_inf'_iff _).mpr fun θ' hθ' ↦
      klMixRate_pos_of_dist hkl_fin hdist (hw_pos θ) (Finset.mem_filter.mp hθ').2.symm
  let ζ₁ := min (kl_min / 2)
    ((Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 4 * Real.sqrt c_χ / Real.sqrt (2 * η₀))
  have hζ₁_pos : 0 < ζ₁ := lt_min (half_pos hkl_pos)
    (div_pos (mul_pos (div_pos (sub_pos.mpr hη₀_gt) (by norm_num))
      (Real.sqrt_pos.mpr hc_χ_pos)) hsn₀_pos)
  have hζ_lt : ∀ θ₀ θ' : Θ, θ' ≠ θ₀ → ζ₁ < klMixRate ν θ₀ θ' (w θ₀) := fun θ₀ θ' hne ↦ by
    have h1 := (Finset.inf'_le (fun t ↦ (Finset.univ.filter (· ≠ t)).inf' (alt_nonempty hΘ t)
      fun t' ↦ klMixRate ν t t' (w t)) (Finset.mem_univ θ₀)).trans
        (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ θ', hne⟩))
    linarith [min_le_left (kl_min / 2) ((Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 4 *
      Real.sqrt c_χ / Real.sqrt (2 * η₀))]
  let π := glrPolicy ν q w hw η₀ ζ₁
  refine ⟨π, ⟨glrPolicy_timeBudgetOk hK hΘ ν q hkl_fin hkl_null hdist hM_pos hM_bdd hχ hno
      w hw hw_pos hη₀_pos hζ₁_pos, glrPolicy_covertnessP1 hK hΘ ν q hkl_fin hdist hM_pos
      hM_bdd hχ hno w hw hw_pos hη₀_pos hη₀_le ζ₁⟩,
    fun n ↦ ⟨glrArmDist q w η₀ n, fun θ ↦ isProbabilityMeasure_glrArmDist q w (hw θ) η₀ n,
      glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n⟩, ?_⟩
  refine lt_of_lt_of_le (b := (((r + r') / 2 : ℝ) : EReal))
    (EReal.coe_lt_coe_iff.mpr (by linarith)) (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  have hlog_ev := (tendsto_const_div_sqrt (Real.log (Fintype.card Θ : ℝ))).eventually_le_const
    (by linarith : (0 : ℝ) < (r' - r) / 2)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hα_eq, hlog_ev] with n hn hαn hlogn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  split_ifs with h0
  · exact le_top
  · rw [EReal.coe_le_coe_iff]
    have herr_pos : 0 < errProbP1 π ν q n :=
      lt_of_le_of_ne (errProbP1_nonneg π ν q n) (Ne.symm h0)
    have herr_le := glrPolicy_errProbP1_le hK hΘ ν q hkl_fin hdist hM_pos hM_bdd hχ hno w hw
      hw_pos hη₀_pos hζ_lt hn
    let Γ_min := Finset.univ.inf' Finset.univ_nonempty fun θ : Θ ↦
      (Finset.univ.filter (· ≠ θ)).inf' (alt_nonempty hΘ θ) fun θ' ↦
        glrThreshold ν q w η₀ ζ₁ n θ' θ
    have hlog_le : -Real.log (errProbP1 π ν q n) ≥ Γ_min - Real.log (Fintype.card Θ : ℝ) := by
      have hpos_rhs : 0 < (Fintype.card Θ : ℝ) * Real.exp (-Γ_min) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _)
      have hl := Real.log_le_log herr_pos herr_le
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl; linarith
    have hΓ_ge : Γ_min / Real.sqrt n ≥ r' := by
      rw [ge_iff_le, le_div_iff₀ hsn_pos, Finset.le_inf'_iff]; intro θ _
      rw [Finset.le_inf'_iff]; intro θ' hθ'; rw [← le_div_iff₀ hsn_pos]
      have hne : θ' ≠ θ := (Finset.mem_filter.mp hθ').2
      have hχ_pos := lt_of_lt_of_le hc_χ_pos (hc_χ_le θ')
      have hpr_ge : p1OptValue ν q - δ ≤ klMixRate ν θ' θ (w θ') /
          Real.sqrt (chiSqDiv (nonNullMix (w θ') (q θ')) (q θ' 0)).toReal := by
        rw [← pairRatio_of_ne_top ν q θ' (w θ') θ (chiSqDiv_nonNullMix_ne_top (hχ θ') (w θ'))]
        exact (hw_ge θ').trans (thetaWeightVal_le_pairRatio ν q θ' (w θ') hne.symm)
      have hrat_eq (c : ℝ) : (n : ℝ) * (Real.sqrt (2 * η₀) / (Real.sqrt n *
          Real.sqrt (chiSqDiv (nonNullMix (w θ') (q θ')) (q θ' 0)).toReal)) * c /
          Real.sqrt n = Real.sqrt (2 * η₀) * c /
            Real.sqrt (chiSqDiv (nonNullMix (w θ') (q θ')) (q θ' 0)).toReal := by
        field_simp [hn_pos.ne', hsn_pos.ne', (Real.sqrt_pos.mpr hχ_pos).ne']
        rw [Real.sq_sqrt hn_pos.le]
      have h1 : Real.sqrt (2 * η₀) * (p1OptValue ν q - δ) ≤
          (n : ℝ) * (glrAlpha q w η₀ n θ' : ℝ) * klMixRate ν θ' θ (w θ') / Real.sqrt n := by
        rw [hαn θ', hrat_eq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hpr_ge hsn₀_pos.le
      have h2 : (n : ℝ) * (glrAlpha q w η₀ n θ' : ℝ) * ζ₁ / Real.sqrt n ≤
          (Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 4 := by
        rw [hαn θ', hrat_eq, div_le_iff₀ (Real.sqrt_pos.mpr hχ_pos)]
        exact ((mul_le_mul_of_nonneg_left (min_le_right _ _) hsn₀_pos.le).trans_eq
          (by field_simp [hsn₀_pos.ne'])).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hc_χ_le θ')) (by positivity))
      rw [glrThreshold_def, mul_sub, sub_div]
      have hδ_eq : Real.sqrt (2 * η₀) * δ = (Real.sqrt (2 * η₀) * p1OptValue ν q - r') / 2 := by
        dsimp [δ]; field_simp [hsn₀_pos.ne']
      linarith
    have hdiv_ge : -Real.log (errProbP1 π ν q n) / Real.sqrt n ≥
        Γ_min / Real.sqrt n - Real.log (Fintype.card Θ : ℝ) / Real.sqrt n := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hlog_le hsn_pos.le
    linarith

/-- Exact `(P1)` minimax theorem on `(bernoulliTable1Perturbed ε, bernoulliTable2 q₀)`: for
`0 < ε < 1 / 10`, `0 < q₀ < 3 / 5`, and `0 < η`, `p1OptValue` is strictly positive, every
admissible ML-guided control policy satisfies `exponentP1 ≤ √(2η) * p1OptValue`, and the
supremum over admissible ML-guided control policies equals `√(2η) * p1OptValue`. -/
theorem bernoulliTable1Perturbed_table2_minimax (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (q₀ : unitInterval) (hq₀_pos : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 3 / 5)
    {η : ℝ} (hη : 0 < η) :
    let ν_ε := bernoulliTable1Perturbed ε hε0 hε1
    0 < p1OptValue ν_ε (bernoulliTable2 q₀) ∧
      (∀ (π : ℕ → Policy 2 Bool (Fin 3)) (P_X : ℕ → Fin 3 → Measure (Fin 3)),
        (∀ n θ, IsProbabilityMeasure (P_X n θ)) →
        (∀ n, IsMLControlPolicy (π n) ν_ε (P_X n)) →
        AdmPolicyP1 ν_ε (bernoulliTable2 q₀) η π →
        exponentP1 π ν_ε (bernoulliTable2 q₀) ≤
          ((Real.sqrt (2 * η) * p1OptValue ν_ε (bernoulliTable2 q₀) : ℝ) : EReal)) ∧
      (⨆ (π : ℕ → Policy 2 Bool (Fin 3))
        (_ : AdmPolicyP1 ν_ε (bernoulliTable2 q₀) η π ∧
          ∀ n, ∃ P_X : Fin 3 → Measure (Fin 3),
            (∀ θ, IsProbabilityMeasure (P_X θ)) ∧ IsMLControlPolicy (π n) ν_ε P_X),
        exponentP1 π ν_ε (bernoulliTable2 q₀)) =
        ((Real.sqrt (2 * η) * p1OptValue ν_ε (bernoulliTable2 q₀) : ℝ) : EReal) := by
  dsimp only
  let ν_ε := bernoulliTable1Perturbed ε hε0 hε1
  have hkl_fin := bernoulliTable1Perturbed_hkl_fin ε hε0 hε1
  have hkl_pos := bernoulliTable1Perturbed_hkl_pos ε hε0 hε1
  have hkl_null := bernoulliTable1Perturbed_null_klDiv ε hε0 hε1
  have hdist : ∀ θ₁ θ₂ : Fin 3, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν_ε θ₁ x) (ν_ε θ₂ x) :=
    fun θ₁ θ₂ hne ↦ ⟨1, by decide, hkl_pos θ₁ θ₂ hne 1 (by decide)⟩
  have hχ := bernoulliTable2_hχ q₀ hq₀_pos hq₀_lt
  have hno := bernoulliTable2_hno q₀ hq₀_lt
  have hopt_pos : 0 < p1OptValue ν_ε (bernoulliTable2 q₀) :=
    p1OptValue_pos (by decide) (by decide) ν_ε (bernoulliTable2 q₀) hkl_fin hdist hχ hno
  have hub : ∀ (π : ℕ → Policy 2 Bool (Fin 3)) (P_X : ℕ → Fin 3 → Measure (Fin 3)),
      (∀ n θ, IsProbabilityMeasure (P_X n θ)) →
      (∀ n, IsMLControlPolicy (π n) ν_ε (P_X n)) →
      AdmPolicyP1 ν_ε (bernoulliTable2 q₀) η π →
      exponentP1 π ν_ε (bernoulliTable2 q₀) ≤
        ((Real.sqrt (2 * η) * p1OptValue ν_ε (bernoulliTable2 q₀) : ℝ) : EReal) := by
    intro π P_X hPX hML hAdm
    let _ : ∀ n θ, IsProbabilityMeasure (P_X n θ) := hPX
    exact thm_main_result2_fintype (by decide) (by decide) π ν_ε (bernoulliTable2 q₀) P_X hML
      hη.le hAdm hkl_fin hkl_pos hkl_null hχ hno
  refine ⟨hopt_pos, hub, le_antisymm ?_ ?_⟩
  · refine iSup₂_le fun π ⟨hAdm, hML_ex⟩ ↦ ?_
    choose P_X hPX hML using hML_ex
    exact hub π P_X hPX hML hAdm
  · obtain ⟨_, hM_pos, hM_bdd⟩ := exists_llr_bound_of_fintype ν_ε hkl_fin
    rw [← EReal.ge_of_forall_gt_iff_ge]; intro r hr
    obtain ⟨π, hAdm, hML_ex, hπ_gt⟩ := exists_glr_achievableP1_of_lt (by decide) (by decide)
      ν_ε (bernoulliTable2 q₀) hkl_fin hkl_null hdist hM_pos hM_bdd hχ hno hη
      (EReal.coe_lt_coe_iff.mp hr)
    exact hπ_gt.le.trans (le_iSup₂_of_le π ⟨hAdm, hML_ex⟩ le_rfl)

/-- Explicit non-vacuity witness for `thm_main_result2`: on `(bernoulliTable1Perturbed ε,
bernoulliTable2 q₀)`, all hypotheses of Theorem 2 (`AdmPolicyP1`, `IsMLControlPolicy`, and
the standing KL / χ² assumptions) are jointly inhabited. -/
theorem thm_main_result2_nonvacuity (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (q₀ : unitInterval) (hq₀_pos : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 3 / 5)
    {η : ℝ} (hη : 0 < η) :
    let ν_ε := bernoulliTable1Perturbed ε hε0 hε1
    ∃ (π : ℕ → Policy 2 Bool (Fin 3)) (P_X : ℕ → Fin 3 → Measure (Fin 3)),
      (∀ n θ, IsProbabilityMeasure (P_X n θ)) ∧
      (∀ n, IsMLControlPolicy (π n) ν_ε (P_X n)) ∧
      AdmPolicyP1 ν_ε (bernoulliTable2 q₀) η π := by
  dsimp only
  let ν_ε := bernoulliTable1Perturbed ε hε0 hε1
  have hkl_fin := bernoulliTable1Perturbed_hkl_fin ε hε0 hε1
  have hkl_pos := bernoulliTable1Perturbed_hkl_pos ε hε0 hε1
  have hkl_null := bernoulliTable1Perturbed_null_klDiv ε hε0 hε1
  have hdist : ∀ θ₁ θ₂ : Fin 3, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν_ε θ₁ x) (ν_ε θ₂ x) :=
    fun θ₁ θ₂ hne ↦ ⟨1, by decide, hkl_pos θ₁ θ₂ hne 1 (by decide)⟩
  have hχ := bernoulliTable2_hχ q₀ hq₀_pos hq₀_lt
  have hno := bernoulliTable2_hno q₀ hq₀_lt
  obtain ⟨_, hM_pos, hM_bdd⟩ := exists_llr_bound_of_fintype ν_ε hkl_fin
  obtain ⟨π, hAdm, hML_ex, _⟩ := exists_glr_achievableP1_of_lt (by decide) (by decide)
    ν_ε (bernoulliTable2 q₀) hkl_fin hkl_null hdist hM_pos hM_bdd hχ hno hη (r := 0)
    (mul_pos (Real.sqrt_pos.mpr (by linarith))
      (p1OptValue_pos (by decide) (by decide) ν_ε (bernoulliTable2 q₀) hkl_fin hdist hχ hno))
  choose P_X hPX hML using hML_ex
  exact ⟨π, P_X, hPX, hML, hAdm⟩

end TablesAndPerturbation

end Papers.arxiv_2311_12176
