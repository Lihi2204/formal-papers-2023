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
public import Papers.arxiv_2311_12176.SequentialTestingConverse

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Covert Active Sequential Hypothesis Testing Converse II (Lemma 3, Theorem 2, Tightness)

This module completes the `(P1)` covert active sequential hypothesis testing converse of
Section 4.1, Section 7, and Appendix C of Chang–Bloch (`arXiv:2311.12176v1`) under standard Lean
axioms, and proves tightness of the GLR policy on Tables 1–2 as well as minimax optimality under
a strictly positive-KL perturbation of Table 1:

* `Papers.«arxiv-2311.12176».lem3_actionProb_le`: Lemma 3 `O(n^{-1/2})` active-arm upper
  bound proved directly on `avgMarginal (zLaw ...)` without relying on the invalid step `(863)`.
* `Papers.«arxiv-2311.12176».thm_main_result2` and
  `Papers.«arxiv-2311.12176».thm_main_result2_fintype`: Theorem 2 converse upper bound
  `exponentP1 π ν q ≤ √(2η) * p1OptValue ν q` for ML-guided control policies.
* `Papers.«arxiv-2311.12176».glrPolicy_exponentP1_le` and
  `Papers.«arxiv-2311.12176».glrPolicy_exponentP1_le_opt`: exact converse tightness for `glrPolicy`
  under `hdist`, including `(bernoulliTable1, bernoulliTable2 q₀)`.
* `Papers.«arxiv-2311.12176».bernoulliTable1Perturbed` and
  `Papers.«arxiv-2311.12176».bernoulliTable1Perturbed_table2_minimax`: perturbed Table 1 family
  satisfying `hkl_pos` on all active arms and realizing the Theorem 1 + Theorem 2 minimax bound.

## Source correspondence

* `\label{lem:3}` (`(867)–(870)`, `Appendix C`): `lem3_actionProb_le`.
* `\label{sec:prof_thm2}` (`(766)–(908)`) and `\label{thm:main_result2}` (`(352)–(358)`):
  `thm_main_result2`, `thm_main_result2_fintype`.
* `\label{table:1}` and `\label{table:2}` (`(299)–(323)`): `glrPolicy_exponentP1_le`,
  `glrPolicy_exponentP1_le_opt`, `bernoulliTable1_table2_glr_tight`, `bernoulliTable1Perturbed`,
  `bernoulliTable1Perturbed_table2_minimax`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section AvgMarginalAndTailHelpers

variable {K : ℕ} {Θ 𝒴 𝒵 Dec : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
  [MeasurableSpace Dec]

private noncomputable def avgActionMarginal (π₀ : Policy K 𝒴 Dec)
    (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)]
    (m : ℕ) (x : Fin (K + 1)) : ℝ≥0 :=
  (m : ℝ≥0)⁻¹ * ∑ j : Fin m, ((trajLaw π₀ ν₀ q₀) {ω | (ω j.1).1 = x}).toNNReal

private noncomputable def avgNonNullAlpha (π₀ : Policy K 𝒴 Dec)
    (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)] (m : ℕ) : ℝ≥0 :=
  ∑ x ∈ Finset.univ.filter (· ≠ 0), avgActionMarginal π₀ ν₀ q₀ m x

private noncomputable def avgNonNullWeights (π₀ : Policy K 𝒴 Dec)
    (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)] (m : ℕ) :
    Fin (K + 1) → ℝ≥0 :=
  if avgNonNullAlpha π₀ ν₀ q₀ m = 0 then unifNonNullWeights K
  else fun x ↦ if x = 0 then 0 else avgActionMarginal π₀ ν₀ q₀ m x / avgNonNullAlpha π₀ ν₀ q₀ m

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec] in
private lemma tendsto_rpow_add_one_div_rpow {p q : ℝ} (hpq : p < q) (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ p + 1) / (n : ℝ) ^ q) atTop (𝓝 0) := by
  refine (((tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop).add
    ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop)).congr' ?_ |>.trans (by simp)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  have hn : (0 : ℝ) < n := by positivity
  simp only [Function.comp_apply]
  rw [add_div, one_div, ← Real.rpow_sub hn, ← Real.rpow_neg hn.le, show -(q - p) = p - q by ring]

omit [MeasurableSpace 𝒵] [MeasurableSpace Dec] in
private lemma klDrift_le_mul_actionSum' (P : Measure (Fin (K + 1)))
    (ν₀ ν₁ : Fin (K + 1) → Measure 𝒴) {d_max : ℝ}
    (hmax : ∀ x ≠ 0, (klDiv (ν₀ x) (ν₁ x)).toReal ≤ d_max) :
    klDrift P ν₀ ν₁ ≤ d_max * ∑ x ∈ Finset.univ.filter (· ≠ 0), P.real {x} := by
  rw [klDrift_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx ↦ (mul_le_mul_of_nonneg_left
    (hmax x (Finset.mem_filter.mp hx).2) measureReal_nonneg).trans_eq (mul_comm _ _)

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec] in
private lemma sum_measureReal_eq_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → Fin (K + 1)} (hf : Measurable f) :
    ∑ x : Fin (K + 1), μ.real {a | f a = x} = 1 :=
  (measureReal_biUnion_finset (s := Finset.univ) (f := fun x ↦ {a | f a = x})
    (fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ (h1 : _ = _) (h2 : _ = _) ↦ h (h1.symm.trans h2))
    fun x _ ↦ hf (measurableSet_singleton x)).symm.trans (by
      rw [show (⋃ x ∈ Finset.univ, {a | f a = x}) = Set.univ from by ext; simp, probReal_univ])

omit [MeasurableSpace Dec] in
private lemma measureReal_act_ne_zero (μ : Measure (ℕ → StepCoord K 𝒴 𝒵)) [IsFiniteMeasure μ]
    (j : ℕ) : μ.real {ω | (ω j).1 ≠ 0} =
      ∑ x ∈ Finset.univ.filter (· ≠ (0 : Fin (K + 1))), μ.real {ω | (ω j).1 = x} := by
  rw [← show (⋃ x ∈ Finset.univ.filter (· ≠ (0 : Fin (K + 1))),
      {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω j).1 = x}) = {ω | (ω j).1 ≠ 0} from by ext; simp]
  exact measureReal_biUnion_finset (f := fun x ↦ {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω j).1 = x})
    (fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ (h1 : _ = _) (h2 : _ = _) ↦ h (h1.symm.trans h2))
    fun x _ ↦ (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton x)

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec] in
private lemma eventually_nat_ceil_rpow_le {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {p : ℝ} (hp1 : p < 1) : ∀ᶠ k : ℕ in atTop, Nat.ceil ((↑(φ k) : ℝ) ^ p) ≤ φ k := by
  filter_upwards [hφ.eventually (eventually_ge_atTop (1 : ℕ)), ((tendsto_rpow_add_one_div_rpow hp1
    one_pos).comp hφ).eventually (gt_mem_nhds one_pos)] with k hk1 hk
  have hpk : (0 : ℝ) < φ k := by exact_mod_cast hk1
  rw [Function.comp_apply, Real.rpow_one] at hk
  exact_mod_cast (Nat.ceil_lt_add_one (by positivity)).le.trans ((div_lt_one hpk).mp hk).le

omit [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec] in
private lemma isNonNullWeights_of_nnreal (hK : 1 ≤ K) (p : Fin (K + 1) → ℝ≥0) {α : ℝ≥0}
    (hα : ∑ x ∈ Finset.univ.filter (· ≠ 0), p x = α) :
    IsNonNullWeights (if α = 0 then unifNonNullWeights K
      else fun x ↦ if x = 0 then 0 else p x / α) := by
  by_cases h0 : α = 0
  · simp only [h0, ↓reduceIte]; exact unifNonNullWeights_isNonNullWeights hK
  · simp only [h0, ↓reduceIte]; refine ⟨by simp, ?_⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ (0 : Fin (K + 1))),
      show Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} from by ext; simp,
      Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero,
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_filter.mp hx).2, ← Finset.sum_div, hα, div_self h0]

private lemma stepLLR_zero_eq_of_klDiv_null_zero (π : Policy K 𝒴 Dec)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (θ θ' : Θ) (hkl_null : klDiv (ν θ 0) (ν θ' 0) = 0) :
    ∀ᵐ ω ∂(trajLaw π (ν θ) (q θ)), ∀ i : ℕ, (ω i).1 = 0 →
      stepLLR ν θ θ' ((ω i).1, (ω i).2.1) = 0 :=
  trajLaw_ae_step_y π (ν θ) (q θ) (fun x y ↦ x = 0 → llr (ν θ x) (ν θ' x) y = 0)
    (fun x ↦ by by_cases hx : x = 0 <;> simp [hx, measurableSet_eq_fun (measurable_llr _ _)
      measurable_const])
    fun x ↦ by
      by_cases hx : x = 0
      · subst hx; rw [klDiv_eq_zero_iff.mp hkl_null]; exact (llr_self _).mono fun _ hy _ ↦ hy
      · exact ae_of_all _ fun _ h ↦ absurd h hx

private lemma trajLaw_real_couple_le_stopIdx (π : Policy K 𝒴 Dec)
    (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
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

private lemma lem1_mlWrong_tail_bound_eventually_of_actionProb_ge [Fintype Θ] [Nonempty Θ]
    (π : ℕ → Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x)) {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (θ : Θ) {c_lo : ℝ} (hc_pos : 0 < c_lo)
    (hev : ∀ᶠ n : ℕ in atTop, ∀ θ'' : Θ,
      c_lo / Real.sqrt n ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X n θ'').real {x})
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (trajLaw (π n).dummyPolicy (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, (n : ℝ) ^ (1 / 2 + ε : ℝ) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ})
      atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev; let N := max N₀ 1
  have hact' (k : ℕ) (θ'' : Θ) : c_lo / Real.sqrt (N + 1) / (k : ℝ) ^ (1 / 2 : ℝ) ≤
      ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X (k + N) θ'').real {x} := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), div_zero]
      exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hsq : Real.sqrt ((k + N : ℕ) : ℝ) ≤ Real.sqrt (N + 1) * Real.sqrt k :=
        (Real.sqrt_le_sqrt (by push_cast; nlinarith [show (0 : ℝ) ≤ N by positivity])).trans_eq
          (Real.sqrt_mul (by positivity) _)
      refine le_trans ?_ (hN₀ (k + N) (le_trans (le_max_left _ _) (Nat.le_add_left N k)) θ'')
      rw [← Real.sqrt_eq_rpow, div_div]
      exact div_le_div_of_nonneg_left hc_pos.le (Real.sqrt_pos.mpr (by positivity)) hsq
  have hlim := lem1_mlWrong_tail_bound_of_actionProb_ge (fun k ↦ π (k + N)) ν q
    (fun k ↦ P_X (k + N)) (fun k ↦ hML (k + N)) hkl_fin hkl_pos hM_pos hM_bdd θ
    (by positivity : 0 < c_lo / Real.sqrt (N + 1)) hact' hε 0
  simp only [Real.rpow_zero, one_mul] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hlim.comp (tendsto_sub_atTop_nat N))
  filter_upwards [eventually_ge_atTop N] with n hn
  dsimp only [Function.comp_apply]; rw [Nat.sub_add_cancel hn]
  exact measureReal_mono fun ω ⟨r, hr, hml⟩ ↦ ⟨r, le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.sub_le n N) (by positivity)) hr, hml⟩

private lemma integrable_and_integral_activePulls (π₀ : Policy K 𝒴 Dec)
    (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)] (m : ℕ) :
    Integrable (fun ω ↦ (activePulls m ω : ℝ)) (trajLaw π₀ ν₀ q₀) ∧
      ∫ ω, (activePulls m ω : ℝ) ∂(trajLaw π₀ ν₀ q₀) =
        ∑ j : Fin m, (trajLaw π₀ ν₀ q₀).real {ω | (ω j.1).1 ≠ 0} := by
  have hm i : MeasurableSet {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω i).1 ≠ 0} :=
    (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton 0).compl
  have hcast : (fun ω ↦ (activePulls m ω : ℝ)) = fun ω ↦ ∑ i ∈ Finset.range m,
      ({ω' : ℕ → StepCoord K 𝒴 𝒵 | (ω' i).1 ≠ 0}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [activePulls_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : (ω i).1 ≠ 0 <;> simp [hi]
  rw [hcast]; refine ⟨integrable_finsetSum _ fun i _ ↦ (integrable_const 1).indicator (hm i), ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (integrable_const 1).indicator (hm i),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_indicator (hm i), setIntegral_const, smul_eq_mul, mul_one]

private lemma avgMarginal_zLaw_eq_mix (hK : 1 ≤ K) (π₀ : Policy K 𝒴 Dec)
    (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)] {m : ℕ} (hm : 0 < m) :
    avgNonNullAlpha π₀ ν₀ q₀ m ≤ 1 ∧ IsNonNullWeights (avgNonNullWeights π₀ ν₀ q₀ m) ∧
      avgMarginal (zLaw π₀ ν₀ q₀ m) = (1 - avgNonNullAlpha π₀ ν₀ q₀ m) • q₀ 0 +
        avgNonNullAlpha π₀ ν₀ q₀ m • nonNullMix (avgNonNullWeights π₀ ν₀ q₀ m) q₀ ∧
      (m : ℝ) * (avgNonNullAlpha π₀ ν₀ q₀ m : ℝ) =
        ∑ j : Fin m, (trajLaw π₀ ν₀ q₀).real {ω | (ω j.1).1 ≠ 0} := by
  let p_bar := avgActionMarginal π₀ ν₀ q₀ m
  set α_bar := avgNonNullAlpha π₀ ν₀ q₀ m; set w_bar := avgNonNullWeights π₀ ν₀ q₀ m
  have hcoe s : (((trajLaw π₀ ν₀ q₀) s).toNNReal : ℝ) = (trajLaw π₀ ν₀ q₀).real s := rfl
  have hsum_j (j : Fin m) :
      ∑ x : Fin (K + 1), ((trajLaw π₀ ν₀ q₀) {ω | (ω j.1).1 = x}).toNNReal = 1 :=
    NNReal.coe_injective <| by
      simpa only [NNReal.coe_sum, NNReal.coe_one, hcoe, Function.comp_apply] using
        sum_measureReal_eq_one (trajLaw π₀ ν₀ q₀) (measurable_fst.comp (measurable_pi_apply j.1))
  have hp_sum : ∑ x : Fin (K + 1), p_bar x = 1 := by
    dsimp only [p_bar, avgActionMarginal]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hsum_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ≥0).mpr hm.ne')
  have hfilt0 : Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} := by ext; simp
  have hsplit : p_bar 0 + α_bar = 1 := by
    rw [← hp_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ (0 : Fin (K + 1))),
      hfilt0, Finset.sum_singleton, add_comm]; rfl
  have hw_valid : IsNonNullWeights w_bar := isNonNullWeights_of_nnreal hK p_bar rfl
  refine ⟨hsplit ▸ le_add_self, hw_valid, ?_, ?_⟩
  · have havg : avgMarginal (zLaw π₀ ν₀ q₀ m) = ∑ x : Fin (K + 1), p_bar x • q₀ x := by
      rw [avgMarginal_def, Fintype.card_fin]; simp_rw [zLaw_eval_eq_sum_action_prob π₀ ν₀ q₀]
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; rfl
    rw [havg, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ (0 : Fin (K + 1))),
      hfilt0, Finset.sum_singleton, (tsub_eq_of_eq_add hsplit.symm).symm, add_comm]
    congr 1; by_cases h0 : α_bar = 0
    · rw [h0, zero_smul]; exact Finset.sum_eq_zero fun x hx ↦ by
        rw [le_antisymm ((Finset.single_le_sum (f := p_bar) (fun _ _ ↦ bot_le) hx).trans_eq h0)
          bot_le, zero_smul]
    · rw [nonNullMix_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ (0 : Fin (K + 1))),
        hfilt0, Finset.sum_singleton, hw_valid.1, zero_smul, add_zero, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [smul_smul]; congr 1
        have hwb : w_bar x = p_bar x / α_bar := by
          dsimp only [w_bar, avgNonNullWeights]
          rw [ite_eq_right_iff.mpr (absurd · h0),
            ite_eq_right_iff.mpr (absurd · (Finset.mem_filter.mp hx).2)]
        rw [hwb, mul_div_cancel₀ _ h0]
  · have hα_r : (α_bar : ℝ) =
        (m : ℝ)⁻¹ * ∑ j : Fin m, (trajLaw π₀ ν₀ q₀).real {ω | (ω j.1).1 ≠ 0} := by
      dsimp only [α_bar, avgNonNullAlpha, p_bar, avgActionMarginal]
      simp_rw [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_sum,
        hcoe, ← Finset.mul_sum]; rw [Finset.sum_comm]
      exact congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦
        (measureReal_act_ne_zero (trajLaw π₀ ν₀ q₀) j.1).symm)
    rw [hα_r, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

private lemma integrable_effectiveCtrl_real (π₀ : Policy K 𝒴 Dec)
    (μ : Measure (ℕ → StepCoord K 𝒴 𝒵)) [IsProbabilityMeasure μ] (r : ℕ) (x : Fin (K + 1)) :
    Integrable (fun h : Iic r → StepCoord K 𝒴 𝒵 ↦
      (π₀.effectiveCtrl r (alicePrefix r h)).real {x}) (μ.map (frestrictLe r)) :=
  have : IsProbabilityMeasure (μ.map (frestrictLe r)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe r).aemeasurable).mpr inferInstance
  Integrable.of_bound (((Kernel.measurable_coe (π₀.effectiveCtrl r) (measurableSet_singleton
    x)).comp (measurable_alicePrefix r)).ennreal_toReal).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma trajLaw_action_prob_succ_eq_integral (π₀ : Policy K 𝒴 Dec)
    (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)]
    (r : ℕ) (x : Fin (K + 1)) :
    (trajLaw π₀ ν₀ q₀).real {ω | (ω (r + 1)).1 = x} =
      ∫ h, (π₀.effectiveCtrl r (alicePrefix r h)).real {x}
        ∂((trajLaw π₀ ν₀ q₀).map (frestrictLe r)) := by
  let μ := trajLaw π₀ ν₀ q₀
  have hof : ENNReal.ofReal (∫ h, (π₀.effectiveCtrl r (alicePrefix r h)).real {x}
      ∂(μ.map (frestrictLe r))) = μ {ω | (ω (r + 1)).1 = x} := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_effectiveCtrl_real π₀ μ r x)
        (ae_of_all _ fun _ ↦ measureReal_nonneg), trajLaw_action_prob_eq_step π₀ ν₀ q₀ r x,
      show {p : (Iic r → StepCoord K 𝒴 𝒵) × Fin (K + 1) | p.2 = x} = Prod.snd ⁻¹' {x} from rfl,
      Measure.compProd_apply (measurable_snd (measurableSet_singleton x))]
    exact lintegral_congr_ae (ae_of_all _ fun h ↦ by
      dsimp only; rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl)
  rw [Measure.real_def, ← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma trajLaw_action_prob_succ_ge [Fintype Θ] [Nonempty Θ]
    (π₀ : Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ x, IsProbabilityMeasure (q₀ x)]
    (P_X₀ : Θ → Measure (Fin (K + 1))) (hML : IsMLControlPolicy π₀ ν P_X₀)
    (θ₀ θ : Θ) (r : ℕ) (x : Fin (K + 1)) :
    (P_X₀ θ).real {x} * (trajLaw π₀ (ν θ₀) q₀).real
        {ω | (r : WithTop ℕ) < π₀.stopIdx ω ∧ mlEst ν r (aliceHist r ω) = θ} ≤
      (trajLaw π₀ (ν θ₀) q₀).real {ω | (ω (r + 1)).1 = x} := by
  let μ := trajLaw π₀ (ν θ₀) q₀
  let G : Set (Iic r → StepCoord K 𝒴 𝒵) :=
    {h | π₀.hasStopped r (alicePrefix r h) = false ∧ mlEst ν r (alicePrefix r h) = θ}
  have hGm : MeasurableSet G := ((π₀.measurable_hasStopped r).comp (measurable_alicePrefix r)
    (measurableSet_singleton false)).inter ((measurableSet_mlEst_eq ν r θ).preimage
      (measurable_alicePrefix r))
  have hpre : frestrictLe r ⁻¹' G =
      {ω | (r : WithTop ℕ) < π₀.stopIdx ω ∧ mlEst ν r (aliceHist r ω) = θ} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, ← aliceHist_def, ← not_le,
      π₀.stopIdx_le_iff_hasStopped, Bool.not_eq_true]
  have hint := integral_mono ((integrable_const ((P_X₀ θ).real {x})).indicator hGm)
    (integrable_effectiveCtrl_real π₀ μ r x) fun h ↦ by
      by_cases hh : h ∈ G
      · rw [Set.indicator_of_mem hh, π₀.effectiveCtrl_apply_of_not_hasStopped hh.1,
          (IsMLControlPolicy_def _ _ _).mp hML r _, hh.2]
      · rw [Set.indicator_of_notMem hh]; exact measureReal_nonneg
  rwa [integral_indicator hGm, setIntegral_const, smul_eq_mul, mul_comm,
    Measure.real_def (μ := μ.map _), Measure.map_apply (measurable_frestrictLe r) hGm, hpre,
    ← Measure.real_def, ← trajLaw_action_prob_succ_eq_integral] at hint

private lemma trajLaw_action_prob_succ_sub_sum_le [Fintype Θ] [Nonempty Θ]
    (π₀ : Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ x, IsProbabilityMeasure (q₀ x)]
    (P_X₀ : Θ → Measure (Fin (K + 1)))
    (hML : IsMLControlPolicy π₀ ν P_X₀) {c_act : ℝ}
    (hc_act : ∀ θ'' : Θ, ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X₀ θ'').real {x} ≤ c_act)
    (θ₀ θ : Θ) (r : ℕ) :
    ∑ x ∈ Finset.univ.filter (· ≠ 0),
        |(trajLaw π₀ (ν θ) q₀).real {ω | (ω (r + 1)).1 = x} - (P_X₀ θ₀).real {x}| ≤
      (2 * c_act) * (trajLaw π₀ (ν θ) q₀).real
        {ω | π₀.stopIdx ω ≤ (r : WithTop ℕ) ∨ mlEst ν r (aliceHist r ω) ≠ θ₀} := by
  let nonNullActs := Finset.univ.filter (· ≠ (0 : Fin (K + 1)))
  let μ := trajLaw π₀ (ν θ) q₀; let μr := μ.map (frestrictLe r)
  have : IsProbabilityMeasure μr :=
    (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe r).aemeasurable).mpr inferInstance
  let G : Set (Iic r → StepCoord K 𝒴 𝒵) :=
    {h | π₀.hasStopped r (alicePrefix r h) = false ∧ mlEst ν r (alicePrefix r h) = θ₀}
  have hGm : MeasurableSet G := ((π₀.measurable_hasStopped r).comp (measurable_alicePrefix r)
    (measurableSet_singleton false)).inter ((measurableSet_mlEst_eq ν r θ₀).preimage
      (measurable_alicePrefix r))
  have hpre_c : frestrictLe r ⁻¹' Gᶜ =
      {ω | π₀.stopIdx ω ≤ (r : WithTop ℕ) ∨ mlEst ν r (aliceHist r ω) ≠ θ₀} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, G,
      ← aliceHist_def, π₀.stopIdx_le_iff_hasStopped]
    cases π₀.hasStopped r (aliceHist r ω) <;> simp
  have hpt h : ∑ x ∈ nonNullActs,
      |(π₀.effectiveCtrl r (alicePrefix r h)).real {x} - (P_X₀ θ₀).real {x}| ≤
      Gᶜ.indicator (fun _ ↦ 2 * c_act) h := by
    by_cases hh : h ∈ G
    · rw [Set.indicator_of_notMem (not_not.mpr hh : h ∉ Gᶜ)]
      exact le_of_eq (Finset.sum_eq_zero fun x _ ↦ by
        rw [π₀.effectiveCtrl_apply_of_not_hasStopped hh.1,
          (IsMLControlPolicy_def _ _ _).mp hML r _, hh.2, sub_self, abs_zero])
    · rw [Set.indicator_of_mem (hh : h ∈ Gᶜ)]
      have h1 : ∑ x ∈ nonNullActs, (π₀.effectiveCtrl r (alicePrefix r h)).real {x} ≤ c_act := by
        by_cases hst : π₀.hasStopped r (alicePrefix r h) = true
        · rw [Finset.sum_eq_zero fun x hx ↦ by simp [π₀.effectiveCtrl_apply_of_hasStopped hst,
            Measure.real_def, (Finset.mem_filter.mp hx).2.symm]]
          exact (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg).trans (hc_act θ₀)
        · rw [π₀.effectiveCtrl_apply_of_not_hasStopped (Bool.eq_false_iff.mpr hst),
            (IsMLControlPolicy_def _ _ _).mp hML r _]; exact hc_act _
      refine (Finset.sum_le_sum fun x _ ↦ abs_sub_le _ 0 _).trans ?_
      rw [Finset.sum_add_distrib]
      simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg,
        ← two_mul] using add_le_add h1 (hc_act θ₀)
  have hf_int x : Integrable (fun h : Iic r → StepCoord K 𝒴 𝒵 ↦
      (π₀.effectiveCtrl r (alicePrefix r h)).real {x} - (P_X₀ θ₀).real {x}) μr :=
    (integrable_effectiveCtrl_real π₀ μ r x).sub (integrable_const ((P_X₀ θ₀).real {x}))
  have hint_ub := integral_mono (integrable_finsetSum _ fun x _ ↦ (hf_int x).abs)
    ((integrable_const (2 * c_act)).indicator hGm.compl) hpt
  rw [integral_indicator hGm.compl, setIntegral_const, smul_eq_mul, mul_comm,
    Measure.real_def (μ := μ.map _), Measure.map_apply (measurable_frestrictLe r) hGm.compl,
    hpre_c, ← Measure.real_def] at hint_ub
  refine (Finset.sum_le_sum fun x _ ↦ ?_).trans
    ((integral_finsetSum nonNullActs fun x _ ↦ (hf_int x).abs).symm.trans_le hint_ub)
  rw [trajLaw_action_prob_succ_eq_integral]
  nth_rw 1 [show (P_X₀ θ₀).real {x} = ∫ _ : Iic r → StepCoord K 𝒴 𝒵,
    (P_X₀ θ₀).real {x} ∂μr by simp]
  rw [← integral_sub (integrable_effectiveCtrl_real π₀ μ r x) (integrable_const _)]
  exact abs_integral_le_integral_abs

private lemma badPrefix_prob_le_stop_add_ml [Fintype Θ] [Nonempty Θ]
    (π₀ : Policy K 𝒴 Dec) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ x, IsProbabilityMeasure (q₀ x)] (θ θ₀ : Θ)
    {m r : ℕ} (hr_lt : r < m) (cut : ℝ) (hcut : cut ≤ (r : ℝ)) :
    (trajLaw π₀ (ν θ) q₀).real
        {ω | π₀.stopIdx ω ≤ (r : WithTop ℕ) ∨ mlEst ν r (aliceHist r ω) ≠ θ₀} ≤
      (trajLaw π₀ (ν θ) q₀).real {ω | π₀.stopIdx ω < (m : WithTop ℕ)} +
        (trajLaw π₀.dummyPolicy (ν θ) q₀).real
          {ω | ∃ s : ℕ, cut ≤ (s : ℝ) ∧ mlEst ν s (aliceHist s ω) ≠ θ₀} := by
  have hsub : {ω : ℕ → StepCoord K 𝒴 𝒵 |
      π₀.stopIdx ω ≤ (r : WithTop ℕ) ∨ mlEst ν r (aliceHist r ω) ≠ θ₀} ⊆
      {ω | π₀.stopIdx ω < (m : WithTop ℕ)} ∪
        {ω | (r : WithTop ℕ) ≤ π₀.stopIdx ω ∧ mlEst ν r (aliceHist r ω) ≠ θ₀} := by
    rintro ω (hle | hml)
    · exact Or.inl (lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr hr_lt))
    · exact (lt_or_ge (π₀.stopIdx ω) (r : WithTop ℕ)).elim
        (fun hlt ↦ Or.inl (lt_trans hlt (WithTop.coe_lt_coe.mpr hr_lt))) (Or.inr ⟨·, hml⟩)
  have hEr := trajLaw_real_couple_le_stopIdx π₀ (ν θ) q₀
    (P := fun h ↦ mlEst ν r (alicePrefix r h) ≠ θ₀)
    ((measurableSet_mlEst_eq ν r θ₀).preimage (measurable_alicePrefix r)).compl
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl (hEr.trans_le (measureReal_mono fun _ hω ↦ ⟨r, hcut, hω.2⟩)))

private lemma toReal_klDiv_avgMarginal_le (π₀ : Policy K 𝒴 Dec) (ν₀ : Fin (K + 1) → Measure 𝒴)
    (q₀ : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν₀ x)]
    [∀ x, IsProbabilityMeasure (q₀ x)] {n m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ n)
    {η' : ℝ} (hη' : 0 ≤ η')
    (hcov : klDiv (zLaw π₀ ν₀ q₀ n) (nullProdZ (q₀ 0) n) < ENNReal.ofReal η') :
    (m : ℝ) * (klDiv (avgMarginal (zLaw π₀ ν₀ q₀ m)) (q₀ 0)).toReal ≤ η' := by
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη'] using ENNReal.toReal_mono
    ENNReal.ofReal_ne_top ((card_mul_klDiv_avgMarginal_zLaw_le π₀ ν₀ q₀ hm_pos).trans
      ((klDiv_zLaw_le_of_le π₀ ν₀ q₀ hm_le).trans hcov.le))

private lemma avgMarginal_alpha_sq_le_of_klDiv_lt (hK : 1 ≤ K) (π₀ : Policy K 𝒴 Dec)
    (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)]
    {n m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ n) {η' c₀ c_hi_b : ℝ} {δ : ℝ≥0}
    (hη' : 0 ≤ η') (hc₀_pos : 0 < c₀) (hkl_lt : (η' / m : ℝ) < c_hi_b)
    (hcov : klDiv (zLaw π₀ ν₀ q₀ n) (nullProdZ (q₀ 0) n) < ENNReal.ofReal η')
    (hc₀_le : ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      c₀ ≤ (chiSqDiv (nonNullMix w q₀) (q₀ 0)).toReal)
    (hbl_lo : ∀ α : ℝ≥0, α ≤ δ → ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      (1 - (1 / 2 : ℝ)) * ((α : ℝ) ^ 2 / 2) * (chiSqDiv (nonNullMix w q₀) (q₀ 0)).toReal ≤
        (klDiv ((1 - α) • q₀ 0 + α • nonNullMix w q₀) (q₀ 0)).toReal)
    (hbl_hi : ∀ α : ℝ≥0, δ ≤ α → α ≤ 1 → ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      c_hi_b ≤ (klDiv ((1 - α) • q₀ 0 + α • nonNullMix w q₀) (q₀ 0)).toReal) :
    (m : ℝ) * (avgNonNullAlpha π₀ ν₀ q₀ m : ℝ) ^ 2 ≤ 4 * η' / c₀ := by
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  obtain ⟨hα_le1, hw_valid, havg_eq, _⟩ := avgMarginal_zLaw_eq_mix hK π₀ ν₀ q₀ hm_pos
  have hkl_real := toReal_klDiv_avgMarginal_le π₀ ν₀ q₀ hm_pos hm_le hη' hcov
  have hα_lt_δ : avgNonNullAlpha π₀ ν₀ q₀ m < δ := by
    by_contra! hge
    linarith [(mul_le_mul_of_nonneg_left (havg_eq ▸ hbl_hi _ hge hα_le1 _ hw_valid) hm_r.le).trans
      hkl_real, (div_lt_iff₀ hm_r).mp hkl_lt]
  have hc4 : (1 / 4 : ℝ) * c₀ * (avgNonNullAlpha π₀ ν₀ q₀ m : ℝ) ^ 2 ≤
      (klDiv (avgMarginal (zLaw π₀ ν₀ q₀ m)) (q₀ 0)).toReal := by
    have hmul := mul_le_mul_of_nonneg_left (hc₀_le _ hw_valid)
      (by positivity : 0 ≤ (1 - (1 / 2 : ℝ)) * ((avgNonNullAlpha π₀ ν₀ q₀ m : ℝ) ^ 2 / 2))
    linarith [havg_eq ▸ hbl_lo _ hα_lt_δ.le _ hw_valid, hmul]
  rw [le_div_iff₀ hc₀_pos]
  linarith [(mul_le_mul_of_nonneg_left hc4 hm_r.le).trans hkl_real]

private lemma avgActionMarginal_relError_tendsto [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1)))
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    (θ₀ : Θ) {c_lo c_hi c_m : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (hc_m : 0 < c_m)
    (hlo_ev : ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
      c_lo / Real.sqrt n ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X n θ).real {x})
    (hhi_ev : ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
      ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X n θ).real {x} ≤ c_hi / Real.sqrt n)
    (m : ℕ → ℕ) (hm_ge : ∀ᶠ n : ℕ in atTop, c_m * n ≤ (m n : ℝ))
    (hstop : Tendsto (fun n : ℕ ↦ (trajLaw (π n) (ν θ₀) (q θ₀)).real
      {ω | (π n).stopIdx ω < (m n : WithTop ℕ)}) atTop (𝓝 0))
    (hml : Tendsto (fun n : ℕ ↦ (trajLaw (π n).dummyPolicy (ν θ₀) (q θ₀)).real
      {ω | ∃ s : ℕ, (n : ℝ) ^ (9 / 16 : ℝ) ≤ (s : ℝ) ∧ mlEst ν s (aliceHist s ω) ≠ θ₀})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ x ∈ Finset.univ.filter (· ≠ 0),
        |(avgActionMarginal (π n) (ν θ₀) (q θ₀) (m n) x : ℝ) - (P_X n θ₀).real {x}|) /
      (∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X n θ₀).real {x})) atTop (𝓝 0) := by
  let nonNullActs : Finset (Fin (K + 1)) := Finset.univ.filter (· ≠ 0)
  let R₀ n := Nat.ceil ((n : ℝ) ^ (9 / 16 : ℝ))
  have hdiv_m {p : ℝ} (hp : p < 1) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ p + 1) / (m n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hm_ge] with n _ hcm
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hcm).trans_eq
        (by rw [mul_comm c_m, ← div_div, div_eq_mul_inv]))
      (by simpa only [zero_mul] using (((tendsto_rpow_add_one_div_rpow hp one_pos).congr fun _ ↦
        by rw [Real.rpow_one]).mul_const c_m⁻¹))
  have hsq_m : Tendsto (fun n : ℕ ↦ Real.sqrt n / (m n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (eventually_ge_atTop (1 : ℕ)
      |>.mono fun n _ ↦ div_le_div_of_nonneg_right (by rw [Real.sqrt_eq_rpow]; linarith)
        (Nat.cast_nonneg _)) (hdiv_m (p := 1 / 2) (by norm_num))
  have hR0_m : Tendsto (fun n : ℕ ↦ (R₀ n : ℝ) / (m n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (Nat.cast_nonneg _))
      (hdiv_m (p := 9 / 16) (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ (by
    simpa only [mul_zero, add_zero, zero_div] using (((hsq_m.const_mul (1 + c_hi)).add
      (hR0_m.const_mul (2 * c_hi))).add ((hstop.add hml).const_mul (2 * c_hi))).div_const c_lo)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlo_ev, hhi_ev, hm_ge] with n hn hlo hhi hcm
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hm_pos : 0 < m n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hcm : (0 : ℝ) < m n)
  have hm_r_pos : (0 : ℝ) < m n := by exact_mod_cast hm_pos
  have hα_pos : 0 < ∑ x ∈ nonNullActs, (P_X n θ₀).real {x} :=
    lt_of_lt_of_le (by positivity) (hlo θ₀)
  let errS : ℝ := (trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (π n).stopIdx ω < (m n : WithTop ℕ)} +
    (trajLaw (π n).dummyPolicy (ν θ₀) (q θ₀)).real
      {ω | ∃ s : ℕ, (n : ℝ) ^ (9 / 16 : ℝ) ≤ (s : ℝ) ∧ mlEst ν s (aliceHist s ω) ≠ θ₀}
  have hsum_j : ∑ j : Fin (m n), ∑ x ∈ nonNullActs,
      |(trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (ω j.1).1 = x} - (P_X n θ₀).real {x}| ≤
      (1 + c_hi) + (R₀ n : ℝ) * (2 * c_hi / Real.sqrt n) +
        (m n : ℝ) * (2 * c_hi / Real.sqrt n * errS) := by
    have hterm (j : Fin (m n)) : ∑ x ∈ nonNullActs,
        |(trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (ω j.1).1 = x} - (P_X n θ₀).real {x}| ≤
        (if j.1 = 0 then 1 + c_hi else 0) +
          (if 1 ≤ j.1 ∧ j.1 ≤ R₀ n then 2 * c_hi / Real.sqrt n else 0) +
          2 * c_hi / Real.sqrt n * errS := by
      by_cases hj0 : j.1 = 0
      · have h1 : ∑ x ∈ nonNullActs, (trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (ω j.1).1 = x} ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            measureReal_nonneg).trans_eq (sum_measureReal_eq_one _
              (measurable_fst.comp (measurable_pi_apply j.1) :
                Measurable fun ω : ℕ → StepCoord K 𝒴 𝒵 ↦ (ω j.1).1))
        have h2 := (hhi θ₀).trans
          (div_le_self hc_hi.le (Real.one_le_sqrt.mpr (by exact_mod_cast hn)))
        rw [ite_eq_left_iff.mpr (absurd hj0 ·)]
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ((Finset.sum_le_sum fun _ _ ↦
          (abs_sub _ _).trans (add_le_add (abs_of_nonneg measureReal_nonneg).le
            (abs_of_nonneg measureReal_nonneg).le)).trans ((Finset.sum_add_distrib
              (s := nonNullActs)).trans_le (add_le_add h1 h2))) (by positivity)) (by positivity)
      · have hstep := trajLaw_action_prob_succ_sub_sum_le (π n) ν (q θ₀) (P_X n) (hML n)
          hhi θ₀ θ₀ (j.1 - 1)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0),
          show 2 * (c_hi / Real.sqrt n) = 2 * c_hi / Real.sqrt n by ring] at hstep
        by_cases hj_le : j.1 ≤ R₀ n
        · rw [ite_eq_right_iff.mpr (absurd · hj0),
            ite_eq_left_iff.mpr (absurd ⟨Nat.pos_of_ne_zero hj0, hj_le⟩ ·), zero_add]
          exact hstep.trans ((mul_le_of_le_one_right (by positivity) measureReal_le_one).trans
            (le_add_of_nonneg_right (by positivity)))
        · have hbad := badPrefix_prob_le_stop_add_ml (π n) ν (q θ₀) θ₀ θ₀
            ((Nat.lt_of_lt_of_eq (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos) (by omega)).trans
              j.2) ((n : ℝ) ^ (9 / 16 : ℝ))
            ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_sub_one_of_lt (not_le.mp hj_le)))
          exact (hstep.trans (mul_le_mul_of_nonneg_left hbad (by positivity))).trans
            (le_add_of_nonneg_left (by positivity))
    have hs0 : ∑ j : Fin (m n), (if j.1 = 0 then (1 + c_hi : ℝ) else 0) = 1 + c_hi :=
      (Finset.sum_eq_single ⟨0, hm_pos⟩ (fun j _ hj ↦ ite_eq_right_iff.mpr fun hv ↦
        absurd (Fin.ext hv) hj) (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
    have hs1 : ∑ j : Fin (m n), (if 1 ≤ j.1 ∧ j.1 ≤ R₀ n then 2 * c_hi / Real.sqrt n else 0) ≤
        (R₀ n : ℝ) * (2 * c_hi / Real.sqrt n) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card_of_injOn
        (t := Finset.Icc 1 (R₀ n)) Fin.val (fun _ h ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp h).2)
        fun _ _ _ _ h ↦ Fin.ext h).trans_eq (by simp)) (by positivity)
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact add_le_add (add_le_add hs0.le hs1) le_rfl
  have hnum_le : ∑ x ∈ nonNullActs,
      |(avgActionMarginal (π n) (ν θ₀) (q θ₀) (m n) x : ℝ) - (P_X n θ₀).real {x}| ≤
      (1 + c_hi) / (m n : ℝ) + 2 * c_hi / Real.sqrt n * ((R₀ n : ℝ) / (m n : ℝ) + errS) := by
    have hterm_x x : |(avgActionMarginal (π n) (ν θ₀) (q θ₀) (m n) x : ℝ) -
        (P_X n θ₀).real {x}| ≤ (m n : ℝ)⁻¹ * ∑ j : Fin (m n),
        |(trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (ω j.1).1 = x} - (P_X n θ₀).real {x}| := by
      have havg : (avgActionMarginal (π n) (ν θ₀) (q θ₀) (m n) x : ℝ) - (P_X n θ₀).real {x} =
          (m n : ℝ)⁻¹ * ∑ j : Fin (m n),
            ((trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (ω j.1).1 = x} - (P_X n θ₀).real {x}) := by
        dsimp only [avgActionMarginal]
        rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_sum]
        change (m n : ℝ)⁻¹ * ∑ j : Fin (m n),
          (trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (ω j.1).1 = x} - _ = _
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hm_r_pos.ne', one_mul, Finset.mul_sum]
      rw [havg, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    calc ∑ x ∈ nonNullActs,
          |(avgActionMarginal (π n) (ν θ₀) (q θ₀) (m n) x : ℝ) - (P_X n θ₀).real {x}|
        ≤ (m n : ℝ)⁻¹ * ∑ x ∈ nonNullActs, ∑ j : Fin (m n),
            |(trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (ω j.1).1 = x} - (P_X n θ₀).real {x}| := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ hterm_x x
      _ = (m n : ℝ)⁻¹ * ∑ j : Fin (m n), ∑ x ∈ nonNullActs,
            |(trajLaw (π n) (ν θ₀) (q θ₀)).real {ω | (ω j.1).1 = x} - (P_X n θ₀).real {x}| := by
          rw [Finset.sum_comm]
      _ ≤ (m n : ℝ)⁻¹ * ((1 + c_hi) + (R₀ n : ℝ) * (2 * c_hi / Real.sqrt n) +
            (m n : ℝ) * (2 * c_hi / Real.sqrt n * errS)) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
      _ = _ := by field_simp [hm_r_pos.ne']; ring
  calc _ ≤ (Real.sqrt n * ∑ x ∈ nonNullActs,
        |(avgActionMarginal (π n) (ν θ₀) (q θ₀) (m n) x : ℝ) - (P_X n θ₀).real {x}|) / c_lo := by
        rw [div_le_div_iff₀ hα_pos hc_lo]
        exact (mul_le_mul_of_nonneg_left ((div_le_iff₀' hsn_pos).mp (hlo θ₀))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (by ring)
    _ ≤ (Real.sqrt n * ((1 + c_hi) / (m n : ℝ) +
          2 * c_hi / Real.sqrt n * ((R₀ n : ℝ) / (m n : ℝ) + errS))) / c_lo :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le hsn_pos.le) hc_lo.le
    _ = ((1 + c_hi) * (Real.sqrt n / (m n : ℝ)) + (2 * c_hi) * ((R₀ n : ℝ) / (m n : ℝ)) +
          (2 * c_hi) * errS) / c_lo := by field_simp [hsn_pos.ne', hm_r_pos.ne']; ring

private lemma avgNonNullWeights_l1_sub_le (π₀ : Policy K 𝒴 Dec) (ν₀ : Fin (K + 1) → Measure 𝒴)
    (q₀ : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν₀ x)]
    [∀ x, IsProbabilityMeasure (q₀ x)] (P₀ : Measure (Fin (K + 1))) (m : ℕ)
    {τ : ℝ} (hτ : 0 < τ) (hα_pos : 0 < ∑ x ∈ Finset.univ.filter (· ≠ 0), P₀.real {x})
    (hΔ : (∑ x ∈ Finset.univ.filter (· ≠ 0),
        |(avgActionMarginal π₀ ν₀ q₀ m x : ℝ) - P₀.real {x}|) /
      (∑ x ∈ Finset.univ.filter (· ≠ 0), P₀.real {x}) ≤ 1 - τ) :
    let α := ∑ x ∈ Finset.univ.filter (· ≠ 0), P₀.real {x}
    let w₀ : Fin (K + 1) → ℝ≥0 := fun x ↦ if x = 0 then 0 else (P₀.real {x} / α).toNNReal
    τ * α ≤ (avgNonNullAlpha π₀ ν₀ q₀ m : ℝ) ∧
      ∑ x : Fin (K + 1), |(avgNonNullWeights π₀ ν₀ q₀ m x : ℝ) - (w₀ x : ℝ)| ≤
        2 * ((∑ x ∈ Finset.univ.filter (· ≠ 0),
          |(avgActionMarginal π₀ ν₀ q₀ m x : ℝ) - P₀.real {x}|) / α) := by
  intro α w₀; let nonNullActs := Finset.univ.filter (· ≠ (0 : Fin (K + 1)))
  let p_bar := avgActionMarginal π₀ ν₀ q₀ m; let α_bar := avgNonNullAlpha π₀ ν₀ q₀ m
  let w_bar := avgNonNullWeights π₀ ν₀ q₀ m
  have hα_diff : |(α_bar : ℝ) - α| ≤ ∑ x ∈ nonNullActs, |(p_bar x : ℝ) - P₀.real {x}| := by
    rw [show (α_bar : ℝ) - α = ∑ x ∈ nonNullActs, ((p_bar x : ℝ) - P₀.real {x}) by
      dsimp only [α_bar, avgNonNullAlpha, α]; rw [NNReal.coe_sum, Finset.sum_sub_distrib]]
    exact Finset.abs_sum_le_sum_abs _ _
  have hαbar_ge : τ * α ≤ (α_bar : ℝ) := by
    have := mul_le_mul_of_nonneg_left hΔ hα_pos.le
    rw [mul_div_cancel₀ _ hα_pos.ne'] at this; linarith [(abs_sub_le_iff.mp hα_diff).2]
  have hαbar_pos : 0 < (α_bar : ℝ) := lt_of_lt_of_le (mul_pos hτ hα_pos) hαbar_ge
  have hαbar_ne : α_bar ≠ 0 := fun h ↦ by simp [h] at hαbar_pos
  refine ⟨hαbar_ge, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ (0 : Fin (K + 1))),
    show Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} from by ext; simp,
    Finset.sum_singleton, show (w_bar 0 : ℝ) = 0 from by
      dsimp only [w_bar, avgNonNullWeights]
      rw [ite_eq_right_iff.mpr (absurd · hαbar_ne), ite_eq_left_iff.mpr (absurd rfl ·),
        NNReal.coe_zero], show (w₀ 0 : ℝ) = 0 from by simp [w₀], sub_zero, abs_zero, add_zero]
  have hpt x (hx : x ∈ nonNullActs) : |(w_bar x : ℝ) - (w₀ x : ℝ)| ≤
      |(p_bar x : ℝ) - P₀.real {x}| / α +
        ((p_bar x : ℝ) / (α_bar : ℝ)) * (|(α_bar : ℝ) - α| / α) := by
    have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hwb : (w_bar x : ℝ) = (p_bar x : ℝ) / (α_bar : ℝ) := by
      dsimp only [w_bar, avgNonNullWeights]
      rw [ite_eq_right_iff.mpr (absurd · hαbar_ne), ite_eq_right_iff.mpr (absurd · hx0),
        NNReal.coe_div]
    have hwn : (w₀ x : ℝ) = P₀.real {x} / α := by
      dsimp only [w₀]; rw [ite_eq_right_iff.mpr (absurd · hx0),
        Real.coe_toNNReal _ (div_nonneg measureReal_nonneg hα_pos.le)]
    have hα_ne : α ≠ 0 := hα_pos.ne'; have hαb_ne : (α_bar : ℝ) ≠ 0 := hαbar_pos.ne'
    rw [show (w_bar x : ℝ) - (w₀ x : ℝ) = ((p_bar x : ℝ) - P₀.real {x}) / α +
      ((p_bar x : ℝ) / (α_bar : ℝ)) * ((α - (α_bar : ℝ)) / α) by rw [hwb, hwn]; field_simp; ring]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_div, abs_of_pos hα_pos])
      (by rw [abs_mul, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hαbar_pos.le),
        abs_div, abs_of_pos hα_pos, abs_sub_comm]))
  have hsum_p : ∑ x ∈ nonNullActs, (p_bar x : ℝ) = (α_bar : ℝ) :=
    by dsimp [α_bar, avgNonNullAlpha]; rw [NNReal.coe_sum]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
    hsum_p, div_self hαbar_pos.ne', one_mul]
  linarith [div_le_div_of_nonneg_right hα_diff hα_pos.le]

omit [MeasurableSpace 𝒵] in
private lemma pathLLR_le_mul_activePulls (ν : Θ → Fin (K + 1) → Measure 𝒴) (θ θ' : Θ)
    {M : ℝ} (hM_nn : 0 ≤ M) {r m : ℕ} (hrm : r < m) {ω : ℕ → StepCoord K 𝒴 𝒵}
    (hL : ∀ i : ℕ, |llr (ν θ (ω i).1) (ν θ' (ω i).1) (ω i).2.1| ≤ M)
    (h0 : ∀ i : ℕ, (ω i).1 = 0 → stepLLR ν θ θ' ((ω i).1, (ω i).2.1) = 0) :
    pathLLR ν θ θ' r (aliceHist r ω) ≤ M * (activePulls m ω : ℝ) := by
  rw [pathLLR_def, activePulls_def, Nat.cast_sum, Finset.mul_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine (Finset.sum_le_sum fun (i : Iic r) _ ↦ ?_).trans ((Finset.sum_coe_sort (Finset.Iic r)
      fun i ↦ M * (if (ω i).1 ≠ 0 then (1 : ℝ) else 0)).symm ▸
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_range.mpr
      ((Finset.mem_Iic.mp hi).trans_lt hrm)) fun _ _ _ ↦ by split_ifs <;> positivity)
  change stepLLR ν θ θ' ((ω i.1).1, (ω i.1).2.1) ≤ _
  by_cases hx0 : (ω i.1).1 = 0
  · rw [h0 i.1 hx0, hx0]; simp
  · simp only [hx0, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]; exact (abs_le.mp (hL i.1)).2

private lemma exists_gt_lt_exponentP1 [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    {r : ℝ} (hlt : (r : EReal) < exponentP1 π ν q) :
    ∃ γ : ℝ, r < γ ∧ (γ : EReal) < exponentP1 π ν q := by
  cases hx : exponentP1 π ν q with
  | bot => rw [hx] at hlt; exact absurd hlt (not_lt_of_ge bot_le)
  | top => exact ⟨r + 1, by linarith, EReal.coe_lt_top _⟩
  | coe e => rw [hx, EReal.coe_lt_coe_iff] at hlt; exact ⟨(r + e) / 2, by linarith,
      EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma exists_pairRatio_le_p1OptValue [Fintype Θ] [Nonempty Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵) [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (θ : Θ) (hθ : thetaOptVal ν q θ = p1OptValue ν q)
    {w : Fin (K + 1) → ℝ≥0} (hw : IsNonNullWeights w) :
    ∃ θ' : Θ, θ' ≠ θ ∧ pairRatio ν q θ w θ' ≤ p1OptValue ν q := by
  classical
  obtain ⟨θ', hmem, hmin⟩ := Finset.exists_mem_eq_inf' (alt_nonempty hΘ θ) (pairRatio ν q θ w)
  refine ⟨θ', (Finset.mem_filter.mp hmem).2, le_trans ?_
    ((thetaWeightVal_le_thetaOptVal hK hΘ ν q hχ hno θ hw).trans_eq hθ)⟩
  rw [← hmin, thetaWeightVal_def]
  exact le_csInf ⟨_, ⟨θ', (Finset.mem_filter.mp hmem).2, rfl⟩⟩
    fun _ ⟨t, hne, hr⟩ ↦ hr ▸ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)

end AvgMarginalAndTailHelpers

section Lemma3ActionUpperBound

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [Fintype Θ] [Nonempty Θ]
  [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Θ]

private lemma lem3_stopIdx_lt_rpow58_tendsto [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ) (π : ℕ → Policy K 𝒴 Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    {η : ℝ} (hη : 0 ≤ η) (hcov : covertnessP1 π ν q η)
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0) {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : (γ : EReal) < exponentP1 π ν q) (θ : Θ) :
    Tendsto (fun n : ℕ ↦ (trajLaw (π n) (ν θ) (q θ)).real
      {ω | (π n).stopIdx ω < ((Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ)) : ℕ) : WithTop ℕ)})
      atTop (𝓝 0) := by
  classical
  let θ' := (alt_nonempty hΘ θ).choose
  have hθ' : θ' ≠ θ := (Finset.mem_filter.mp (alt_nonempty hΘ θ).choose_spec).2
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ) (hno θ)
  obtain ⟨δ, c_hi_b, _, _, hc_hi_pos, hbl_lo, hbl_hi⟩ :=
    bloch_lemma1_lower_uniform hK (hχ θ) (hno θ) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hllr_lim := llr_lower_bound_of_lt_exponentP1 π ν q hkl_fin hγ_pos hγ_lt
    (by norm_num : (1 / 2 : ℝ) < 1) θ θ' hθ'
  have hev_cov := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt (hcov θ)
    ((ENNReal.ofReal_lt_ofReal_iff (q := η + 1) (by linarith)).mpr (by linarith)))
  have hev_kl_lt : ∀ᶠ n : ℕ in atTop, (η + 1) / (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ)) : ℝ) < c_hi_b :=
    ((tendsto_const_nhds (x := η + 1)).div_atTop (tendsto_atTop_mono (fun n ↦ Nat.le_ceil _)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp
        tendsto_natCast_atTop_atTop))).eventually (gt_mem_nhds hc_hi_pos)
  have hev_thr : ∀ᶠ n : ℕ in atTop, M * (n : ℝ) ^ (3 / 8 : ℝ) < (1 / 2 : ℝ) * γ * Real.sqrt n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), ((tendsto_rpow_neg_atTop (by norm_num :
      (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by positivity :
        0 < γ / (2 * M)))] with n _ hlt
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.sqrt_eq_rpow]
    have h1 : (n : ℝ) ^ (3 / 8 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) < γ / (2 * M) := by
      rwa [← Real.rpow_sub hn_pos, show (3 / 8 - 1 / 2 : ℝ) = -(1 / 8 : ℝ) by norm_num]
    linarith [(div_lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (by positivity : 0 < 2 * M)).mp h1]
  let C_mk : ℝ := Real.sqrt (4 * (η + 1) / c₀) * Real.sqrt 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [sub_self, add_zero, mul_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      hllr_lim).add (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
        tendsto_natCast_atTop_atTop).const_mul C_mk))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev_cov,
    eventually_nat_ceil_rpow_le tendsto_id (p := (5 / 8 : ℝ)) (by norm_num), hev_kl_lt,
    hev_thr] with n hn hcov_n hm1_n hkl_lt hthr
  let m₁ := Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ)); let μ := trajLaw (π n) (ν θ) (q θ)
  have hm1_pos : 0 < m₁ := Nat.ceil_pos.mpr (by positivity)
  have hm1_r_pos : (0 : ℝ) < m₁ := by exact_mod_cast hm1_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  have hα_sq_le := avgMarginal_alpha_sq_le_of_klDiv_lt hK (π n) (ν θ) (q θ) hm1_pos hm1_n
    (by linarith) hc₀_pos hkl_lt hcov_n hc₀_le hbl_lo hbl_hi
  have hE_pull_le : ∫ ω, (activePulls m₁ ω : ℝ) ∂μ ≤
      Real.sqrt (4 * (η + 1) / c₀) * Real.sqrt m₁ := by
    rw [(integrable_and_integral_activePulls (π n) (ν θ) (q θ) m₁).2,
      ← (avgMarginal_zLaw_eq_mix hK (π n) (ν θ) (q θ) hm1_pos).2.2.2,
      ← Real.sqrt_sq (mul_nonneg hm1_r_pos.le (NNReal.coe_nonneg (avgNonNullAlpha _ _ _ _))),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [hα_sq_le])
  have hmarkov : μ.real {ω | (n : ℝ) ^ (3 / 8 : ℝ) ≤ (activePulls m₁ ω : ℝ)} ≤
      C_mk * (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (3 / 8 : ℝ) := by positivity
    have hmk := (le_div_iff₀' hpow_pos).mpr (mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ω ↦ (Nat.cast_nonneg _ : 0 ≤ (activePulls m₁ ω : ℝ)))
      (integrable_and_integral_activePulls (π n) (ν θ) (q θ) m₁).1 ((n : ℝ) ^ (3 / 8 : ℝ)))
    have hsq_m1 : Real.sqrt m₁ ≤ Real.sqrt 2 * (n : ℝ) ^ (5 / 16 : ℝ) := by
      have := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 5 / 8)
      have hm1_ub : (m₁ : ℝ) ≤ 2 * (n : ℝ) ^ (5 / 8 : ℝ) :=
        by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (5 / 8 : ℝ))]
      exact ((Real.sqrt_le_sqrt hm1_ub).trans_eq (Real.sqrt_mul (by norm_num) _)).trans_eq
        (by congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num)
    refine hmk.trans ((div_le_div_of_nonneg_right (hE_pull_le.trans
      (mul_le_mul_of_nonneg_left hsq_m1 (Real.sqrt_nonneg _))) hpow_pos.le).trans_eq ?_)
    rw [show (Real.sqrt (4 * (η + 1) / c₀) * (Real.sqrt 2 * (n : ℝ) ^ (5 / 16 : ℝ))) /
        (n : ℝ) ^ (3 / 8 : ℝ) = C_mk * ((n : ℝ) ^ (5 / 16 : ℝ) / (n : ℝ) ^ (3 / 8 : ℝ)) by
      dsimp [C_mk]; ring, ← Real.rpow_sub hn_pos]; congr 2; norm_num
  let E_llr : Set (ℕ → StepCoord K 𝒴 𝒵) := {ω | ∃ r : ℕ, (π n).stopIdx ω = (r : WithTop ℕ) ∧
    (1 / 2 : ℝ) * γ * Real.sqrt n ≤ pathLLR ν θ θ' r (aliceHist r ω)}
  have hE_llr_meas : MeasurableSet E_llr := by
    rw [show E_llr = ⋃ r : ℕ, {ω | (π n).stopIdx ω = (r : WithTop ℕ)} ∩
        ((fun ω ↦ pathLLR ν θ θ' r (aliceHist r ω)) ⁻¹' Set.Ici ((1 / 2 : ℝ) * γ * Real.sqrt n))
      from by ext; simp [E_llr]]
    exact MeasurableSet.iUnion fun r ↦ ((π n).isStoppingTime_stopIdx.measurable'
      (measurableSet_singleton _)).inter (((measurable_pathLLR ν θ θ' r).comp
        (measurable_aliceHist r)) measurableSet_Ici)
  have hae_sub : {ω : ℕ → StepCoord K 𝒴 𝒵 | (π n).stopIdx ω < (m₁ : WithTop ℕ)} ≤ᵐ[μ]
      (E_llrᶜ ∪ {ω | (n : ℝ) ^ (3 / 8 : ℝ) ≤ (activePulls m₁ ω : ℝ)} : Set _) := by
    filter_upwards [trajLaw_ae_step_y (π n) (ν θ) (q θ) (fun x y ↦ |llr (ν θ x) (ν θ' x) y| ≤ M)
      (fun _ ↦ measurableSet_le (continuous_abs.measurable.comp (measurable_llr _ _))
        measurable_const) (hM_bdd θ θ'),
      stepLLR_zero_eq_of_klDiv_null_zero (π n) ν q θ θ' (hkl_null θ θ')] with ω hL h0 hlt
    by_cases hllr : ω ∈ E_llr
    · obtain ⟨r, hr, _⟩ := hllr; rw [hr, Nat.cast_lt] at hlt
      refine Or.inr (le_of_not_gt fun hact_lt : (activePulls m₁ ω : ℝ) < (n : ℝ) ^ (3 / 8 : ℝ) ↦ ?_)
      linarith [(pathLLR_le_mul_activePulls ν θ θ' hM_pos.le hlt hL h0).trans_lt
        (mul_lt_mul_of_pos_left hact_lt hM_pos)]
    · exact Or.inl hllr
  have h1 : μ.real {ω | (π n).stopIdx ω < (m₁ : WithTop ℕ)} ≤
      (1 - μ.real E_llr) + μ.real {ω | (n : ℝ) ^ (3 / 8 : ℝ) ≤ (activePulls m₁ ω : ℝ)} := by
    rw [← probReal_univ (μ := μ), ← measureReal_compl hE_llr_meas, Measure.real_def,
      Measure.real_def, Measure.real_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono_ae hae_sub).trans (measure_union_le _ _))
  dsimp only [Function.comp_apply]; linarith [h1, hmarkov]

private lemma lem3_actionProb_le_of_theta [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ) (π : ℕ → Policy K 𝒴 Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n)) {η : ℝ} (hη : 0 ≤ η) (hAdm : AdmPolicyP1 ν q η π)
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0) {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : (γ : EReal) < exponentP1 π ν q) (θ : Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.sqrt n * ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X n θ).real {x} ≤ C := by
  classical
  by_contra! hnot
  let nonNullActs : Finset (Fin (K + 1)) := Finset.univ.filter (· ≠ 0)
  let α_n (n : ℕ) : ℝ := ∑ x ∈ nonNullActs, (P_X n θ).real {x}
  have hfreq (M₀ N₀ : ℕ) : ∃ n : ℕ, N₀ ≤ n ∧ (M₀ : ℝ) < Real.sqrt n * α_n n := by
    obtain ⟨n, hn, hgt⟩ := (Filter.frequently_atTop.mp (hnot (max (M₀ : ℝ) 1) (by positivity))) N₀
    exact ⟨n, hn, (le_max_left (M₀ : ℝ) 1).trans_lt hgt⟩
  let nextN (p : ℕ × ℕ) := (hfreq p.1 p.2).choose
  let φ : ℕ → ℕ := Nat.rec (nextN (1, 1)) fun k prev ↦ nextN (k + 2, prev + 1)
  have hφ_prop (k : ℕ) : (k + 1 : ℝ) < Real.sqrt (Nat.cast (φ k) : ℝ) * α_n (φ k) := by
    cases k with
    | zero => simpa [φ, nextN] using (hfreq 1 1).choose_spec.2
    | succ k => exact_mod_cast (hfreq (k + 2) (φ k + 1)).choose_spec.2
  have hφ_ge1 k : 1 ≤ φ k := by
    induction k with
    | zero => exact (hfreq 1 1).choose_spec.1
    | succ k ih => exact ih.trans ((hfreq (k + 2) (φ k + 1)).choose_spec.1.trans' (by omega))
  have hφ_top : Tendsto φ atTop atTop :=
    (strictMono_nat_of_lt_succ fun k ↦ (hfreq (k + 2) (φ k + 1)).choose_spec.1).tendsto_atTop
  have hα_pos k : 0 < α_n (φ k) := by
    by_contra! hle
    linarith [hφ_prop k, mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (Nat.cast (φ k) : ℝ)) hle,
      show (0 : ℝ) < k + 1 by positivity]
  have hα_le1 k : α_n (φ k) ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ ↦ measureReal_nonneg).trans_eq
    (sum_measureReal_eq_one _ measurable_id)
  let θ' := (alt_nonempty hΘ θ).choose
  have hθ' : θ' ≠ θ := (Finset.mem_filter.mp (alt_nonempty hΘ θ).choose_spec).2
  have hact_ne : nonNullActs.Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ne_of_val_ne (by simp)⟩⟩
  let d_max := nonNullActs.sup' hact_ne fun x ↦ (klDiv (ν θ x) (ν θ' x)).toReal
  have hd_pos : 0 < d_max := (ENNReal.toReal_pos (hkl_pos θ θ' hθ'.symm hact_ne.choose
    (Finset.mem_filter.mp hact_ne.choose_spec).2).ne' (hkl_fin θ θ' _)).trans_le
    (Finset.le_sup' (fun x ↦ (klDiv (ν θ x) (ν θ' x)).toReal) hact_ne.choose_spec)
  have hd_le : ∀ x ≠ 0, (klDiv (ν θ x) (ν θ' x)).toReal ≤ d_max := fun x hx ↦
    Finset.le_sup' (fun y ↦ (klDiv (ν θ y) (ν θ' y)).toReal)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  obtain ⟨c_lo, hc_lo_pos, hc_lo_ev⟩ := actionProb_ge_of_lt_exponentP1 hK hΘ π ν q P_X hML
    hAdm.1 hkl_fin hkl_pos hkl_null hM_pos hM_bdd hγ_pos hγ_lt
  have hml_lim := lem1_mlWrong_tail_bound_eventually_of_actionProb_ge π ν q P_X hML hkl_fin
    hkl_pos hM_pos hM_bdd θ hc_lo_pos hc_lo_ev (by norm_num : (0 : ℝ) < 1 / 16)
  have hlem2 := lem2_stopTime_ge hK π ν q P_X hML hAdm.1 hkl_fin hkl_pos hkl_null hM_pos hM_bdd
    hγ_pos hγ_lt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) θ θ' hθ'
  have hstep1 := lem3_stopIdx_lt_rpow58_tendsto hK hΘ π ν q hη hAdm.2 hkl_fin hkl_null hM_pos
    hM_bdd hχ hno hγ_pos hγ_lt θ
  have hev_cov := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt (hAdm.2 θ)
    ((ENNReal.ofReal_lt_ofReal_iff (q := η + 1) (by linarith)).mpr (by linarith)))
  let m₀ k := Nat.ceil ((Nat.cast (φ k) : ℝ) ^ (9 / 16 : ℝ))
  let m₁ k := Nat.ceil ((Nat.cast (φ k) : ℝ) ^ (5 / 8 : ℝ))
  let L k := Nat.floor ((1 / 2 : ℝ) * γ * Real.sqrt (Nat.cast (φ k) : ℝ) / (d_max * α_n (φ k)))
  let T k := max (m₁ k) (L k)
  have hev_L_big : ∀ᶠ k : ℕ in atTop,
      (1 / 4 : ℝ) * γ * Real.sqrt (Nat.cast (φ k) : ℝ) / (d_max * α_n (φ k)) ≤ (L k : ℝ) := by
    filter_upwards [((((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
      hφ_top).const_mul_atTop (by positivity : 0 < (1 / 2 : ℝ) * γ)).atTop_div_const
        hd_pos).eventually_ge_atTop 2] with k hk
    let X := (1 / 2 : ℝ) * γ * Real.sqrt (Nat.cast (φ k) : ℝ) / (d_max * α_n (φ k))
    have hge2 : 2 ≤ X := (by simpa only [Function.comp_apply, mul_div_assoc] using hk :
        2 ≤ (1 / 2 : ℝ) * γ * Real.sqrt (Nat.cast (φ k) : ℝ) / d_max).trans (by
      dsimp only [X]; rw [mul_div_assoc, mul_div_assoc ((1 / 2 : ℝ) * γ)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (mul_pos hd_pos (hα_pos k)) (mul_le_of_le_one_right hd_pos.le (hα_le1 k))) (by positivity))
    linarith only [Nat.lt_floor_add_one X, hge2, show
      (1 / 4 : ℝ) * γ * Real.sqrt (Nat.cast (φ k) : ℝ) / (d_max * α_n (φ k)) = X / 2 by
        dsimp [X]; ring]
  have hev_T_top := tendsto_atTop_mono (fun k ↦ le_max_left (m₁ k) (L k))
    (tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp
      (tendsto_natCast_atTop_atTop.comp hφ_top)))
  have hm0p1 : Tendsto (fun k : ℕ ↦ ((m₀ k : ℝ) + 1) / (T k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun k ↦ ?_) (by simpa only [add_zero] using
        (((tendsto_rpow_add_one_div_rpow (p := (9 / 16 : ℝ)) (q := (5 / 8 : ℝ)) (by norm_num)
          (by norm_num)).comp hφ_top).add ((tendsto_rpow_neg_atTop (by norm_num :
            (0 : ℝ) < 5 / 8)).comp (tendsto_natCast_atTop_atTop.comp hφ_top))))
    have hfk : (0 : ℝ) < (Nat.cast (φ k) : ℝ) := by exact_mod_cast hφ_ge1 k
    have hdiv := div_le_div₀ (by positivity)
      (by linarith [Nat.ceil_lt_add_one (by positivity :
        0 ≤ (Nat.cast (φ k) : ℝ) ^ (9 / 16 : ℝ))] :
        (m₀ k : ℝ) + 1 ≤ ((Nat.cast (φ k) : ℝ) ^ (9 / 16 : ℝ) + 1) + 1)
      (by positivity) ((Nat.le_ceil _).trans (by exact_mod_cast le_max_left (m₁ k) (L k)) :
        (Nat.cast (φ k) : ℝ) ^ (5 / 8 : ℝ) ≤ T k)
    simp only [Function.comp_apply, Real.rpow_neg hfk.le, ← one_div]; rwa [← add_div]
  have hstop_T_lim : Tendsto (fun k : ℕ ↦ (trajLaw (π (φ k)) (ν θ) (q θ)).real
      {ω | (π (φ k)).stopIdx ω < (T k : WithTop ℕ)}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using (hstep1.comp hφ_top).add (hlem2.2.comp hφ_top))
    filter_upwards [hφ_top.eventually hlem2.1] with k ⟨hkd_pos, _⟩
    have hL_le : L k ≤ Nat.floor ((1 / 2 : ℝ) * γ * Real.sqrt (Nat.cast (φ k) : ℝ) /
        klDrift (P_X (φ k) θ) (ν θ) (ν θ')) := Nat.floor_mono
      (div_le_div_of_nonneg_left (by positivity) hkd_pos (klDrift_le_mul_actionSum' _ _ _ hd_le))
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hle : m₁ k ≤ L k
    · exact Or.inr (lt_of_lt_of_le hω (WithTop.coe_le_coe.mpr ((max_eq_right hle).trans_le hL_le)))
    · exact Or.inl (lt_of_lt_of_le hω (WithTop.coe_le_coe.mpr (max_eq_left (not_le.mp hle).le).le))
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ) (hno θ)
  obtain ⟨δ, c_hi_b, _, _, hc_hi_pos, hbl_lo, hbl_hi⟩ :=
    bloch_lemma1_lower_uniform hK (hχ θ) (hno θ) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have herr_lim : Tendsto (fun k ↦ (trajLaw (π (φ k)) (ν θ) (q θ)).real
      {ω | (π (φ k)).stopIdx ω < (T k : WithTop ℕ)} +
      (trajLaw (π (φ k)).dummyPolicy (ν θ) (q θ)).real
        {ω | ∃ r : ℕ, (Nat.cast (φ k) : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) ≤ (r : ℝ) ∧
          mlEst ν r (aliceHist r ω) ≠ θ}) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using hstop_T_lim.add (hml_lim.comp hφ_top)
  have hlt14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hev_kl := ((tendsto_const_nhds (x := η + 1)).div_atTop
    (tendsto_natCast_atTop_atTop.comp hev_T_top)).eventually (gt_mem_nhds hc_hi_pos)
  have hev_big := ((tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
      (by positivity : 0 < (1 / 4 : ℝ) * γ / d_max)).eventually_gt_atTop (16 * (η + 1) / c₀)
  obtain ⟨k, hm1_phi, ⟨hkd_pos, hlem2_n⟩, hcov_k, hkl_c, hL_big, hm0_lt, herr_lt, hbig⟩ :=
    ((eventually_nat_ceil_rpow_le hφ_top (p := (5 / 8 : ℝ)) (by norm_num)).and
      ((hφ_top.eventually hlem2.1).and ((hφ_top.eventually hev_cov).and (hev_kl.and
        (hev_L_big.and ((hm0p1.eventually (gt_mem_nhds hlt14)).and
          ((herr_lim.eventually (gt_mem_nhds hlt14)).and hev_big))))))).exists
  have herr_bd : (trajLaw (π (φ k)) (ν θ) (q θ)).real
      {ω | (π (φ k)).stopIdx ω < (T k : WithTop ℕ)} +
      (trajLaw (π (φ k)).dummyPolicy (ν θ) (q θ)).real
        {ω | ∃ r : ℕ, (Nat.cast (φ k) : ℝ) ^ (9 / 16 : ℝ) ≤ (r : ℝ) ∧
          mlEst ν r (aliceHist r ω) ≠ θ} ≤ 1 / 4 := by
    rw [show (1 / 2 + 1 / 16 : ℝ) = 9 / 16 by norm_num] at herr_lt; exact herr_lt.le
  have hL_le_phi : L k ≤ φ k := by
    exact_mod_cast ((Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_left (by positivity)
      hkd_pos (klDrift_le_mul_actionSum' _ _ _ hd_le))).trans hlem2_n
  have hfk_pos : (0 : ℝ) < (Nat.cast (φ k) : ℝ) := by exact_mod_cast hφ_ge1 k
  have hT_pos : 0 < T k := lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) (le_max_left _ _)
  have hT_r_pos : (0 : ℝ) < T k := by exact_mod_cast hT_pos
  have hT_αbar_sq := avgMarginal_alpha_sq_le_of_klDiv_lt hK (π (φ k)) (ν θ) (q θ) hT_pos
    (max_le hm1_phi hL_le_phi) (by linarith) hc₀_pos hkl_c hcov_k hc₀_le hbl_lo hbl_hi
  let μ := trajLaw (π (φ k)) (ν θ) (q θ)
  have hstep_ge r (hr_m0 : m₀ k ≤ r) (hr_T : r + 1 < T k) :
      (3 / 4 : ℝ) * α_n (φ k) ≤ μ.real {ω | (ω (r + 1)).1 ≠ 0} := by
    let G_ev : Set (ℕ → StepCoord K 𝒴 𝒵) :=
      {ω | (r : WithTop ℕ) < (π (φ k)).stopIdx ω ∧ mlEst ν r (aliceHist r ω) = θ}
    have hGm : MeasurableSet G_ev := by
      rw [show G_ev = {ω | (π (φ k)).stopIdx ω ≤ (r : WithTop ℕ)}ᶜ ∩
          ((aliceHist r) ⁻¹' {h | mlEst ν r h = θ}) from by ext; simp [G_ev, not_le]]
      exact (Filtration.piLE.le r _ ((π (φ k)).isStoppingTime_stopIdx r)).compl.inter
        ((measurableSet_mlEst_eq ν r θ).preimage (measurable_aliceHist r))
    have hprob_ge : (3 / 4 : ℝ) ≤ μ.real G_ev := by
      have hcompl : 1 - μ.real G_ev ≤ 1 / 4 := by
        nth_rw 1 [← probReal_univ (μ := μ)]
        rw [← measureReal_compl hGm, show G_evᶜ =
          {ω | (π (φ k)).stopIdx ω ≤ (r : WithTop ℕ) ∨ mlEst ν r (aliceHist r ω) ≠ θ} from by
          ext; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G_ev, not_and, not_not,
            imp_iff_not_or, ← not_le]]
        exact (badPrefix_prob_le_stop_add_ml (π (φ k)) ν (q θ) θ θ (lt_trans (Nat.lt_succ_self r)
          hr_T) ((Nat.cast (φ k) : ℝ) ^ (9 / 16 : ℝ)) ((Nat.le_ceil _).trans
            (by exact_mod_cast hr_m0))).trans herr_bd
      linarith
    have hsum_act : α_n (φ k) * μ.real G_ev ≤ μ.real {ω | (ω (r + 1)).1 ≠ 0} := by
      rw [measureReal_act_ne_zero μ (r + 1)]; dsimp only [α_n]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ ↦
        trajLaw_action_prob_succ_ge (π (φ k)) ν (q θ) (P_X (φ k)) (hML (φ k)) θ θ r x
    exact (mul_comm _ _).le.trans
      ((mul_le_mul_of_nonneg_left hprob_ge (hα_pos k).le).trans hsum_act)
  have hαbar_ge : (1 / 2 : ℝ) * α_n (φ k) ≤
      (avgNonNullAlpha (π (φ k)) (ν θ) (q θ) (T k) : ℝ) := by
    have hm0_lt_r : (m₀ k : ℝ) + 1 < (1 / 4 : ℝ) * (T k : ℝ) := (div_lt_iff₀ hT_r_pos).mp hm0_lt
    have hm0_le_T : m₀ k + 1 ≤ T k :=
      by exact_mod_cast (show ((m₀ k + 1 : ℕ) : ℝ) ≤ T k by push_cast; linarith only [hm0_lt_r])
    let S_good := Finset.Ico (m₀ k + 1) (T k)
    have hcard_r : (3 / 4 : ℝ) * (T k : ℝ) ≤ (S_good.card : ℝ) := by
      rw [Nat.card_Ico, Nat.cast_sub hm0_le_T, Nat.cast_add_one]; linarith only [hm0_lt_r]
    have hsum_ge : (S_good.card : ℝ) * ((3 / 4 : ℝ) * α_n (φ k)) ≤
        ∑ j : Fin (T k), μ.real {ω | (ω j.1).1 ≠ 0} := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ μ.real {ω | (ω j).1 ≠ 0}), ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine (Finset.sum_le_sum (s := S_good) fun j hj ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_iff.mpr fun _ h ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp h).2) fun _ _ _ ↦ measureReal_nonneg)
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have hres := hstep_ge (j - 1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at hres
    have hmul_ge : (1 / 2 : ℝ) * (T k : ℝ) * α_n (φ k) ≤
        (T k : ℝ) * (avgNonNullAlpha (π (φ k)) (ν θ) (q θ) (T k) : ℝ) := by
      rw [(avgMarginal_zLaw_eq_mix hK (π (φ k)) (ν θ) (q θ) hT_pos).2.2.2]
      exact le_trans (by nlinarith [hα_pos k, hcard_r]) hsum_ge
    exact le_of_mul_le_mul_left (by linarith only [hmul_ge]) hT_r_pos
  have hT_α_sq : (T k : ℝ) * α_n (φ k) ^ 2 ≤ 16 * (η + 1) / c₀ := by
    have h1 := (mul_le_mul_of_nonneg_left ((show (1 / 4 : ℝ) * α_n (φ k) ^ 2 =
      ((1 / 2 : ℝ) * α_n (φ k)) ^ 2 by ring).trans_le (pow_le_pow_left₀ (by positivity)
        hαbar_ge 2)) hT_r_pos.le).trans hT_αbar_sq
    linarith only [h1, show (1 / 4 : ℝ) * ((T k : ℝ) * α_n (φ k) ^ 2) =
      (T k : ℝ) * ((1 / 4 : ℝ) * α_n (φ k) ^ 2) by ring,
      show 16 * (η + 1) / c₀ = 4 * (4 * (η + 1) / c₀) by ring]
  have hT_lower : ((1 / 4 : ℝ) * γ / d_max) * ((k : ℝ) + 1) ≤ (T k : ℝ) * α_n (φ k) ^ 2 :=
    ((mul_le_mul_of_nonneg_left (hφ_prop k).le (by positivity)).trans_eq
      (by field_simp [hd_pos.ne', (hα_pos k).ne'])).trans (mul_le_mul_of_nonneg_right
        (hL_big.trans (by exact_mod_cast le_max_right (m₁ k) (L k))) (sq_nonneg _))
  linarith only [hbig, hT_α_sq, hT_lower]

/-- Active-arm sampling upper bound (`O(n^{-1/2})`): under `IsMLControlPolicy`,
`AdmPolicyP1 ν q η π` (`0 ≤ η`), and `(γ : EReal) < exponentP1 π ν q` (`0 < γ`), the total
active-arm action probability satisfies `∑ x ≠ 0, (P_X n θ).real {x} ≤ c_hi / √n` eventually
uniformly in `θ`. -/
theorem lem3_actionProb_le [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ) (π : ℕ → Policy K 𝒴 Θ)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    {η : ℝ} (hη : 0 ≤ η) (hAdm : AdmPolicyP1 ν q η π)
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : (γ : EReal) < exponentP1 π ν q) :
    ∃ c_hi : ℝ, 0 < c_hi ∧ ∀ᶠ n : ℕ in atTop, ∀ θ : Θ,
      ∑ x ∈ Finset.univ.filter (· ≠ 0), (P_X n θ).real {x} ≤ c_hi / Real.sqrt n := by
  classical
  choose C hC_pos hC_ev using fun θ ↦ lem3_actionProb_le_of_theta hK hΘ π ν q P_X hML hη hAdm
    hkl_fin hkl_pos hkl_null hM_pos hM_bdd hχ hno hγ_pos hγ_lt θ
  let c_hi := Finset.univ.sup' Finset.univ_nonempty C
  refine ⟨c_hi, lt_of_lt_of_le (hC_pos (Classical.arbitrary Θ))
    (Finset.le_sup' C (Finset.mem_univ _)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_all.mpr hC_ev] with n _ hall θ
  exact (le_div_iff₀' (Real.sqrt_pos.mpr (by positivity))).mpr
    ((hall θ).trans (Finset.le_sup' C (Finset.mem_univ θ)))

end Lemma3ActionUpperBound

section Theorem2Converse

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝒴]
  [MeasurableSpace 𝒵] [MeasurableSpace Θ]

private lemma chiSqDiv_nonNullMix_lipschitz (q₀ : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q₀ x)] (hχ : ∀ x ≠ 0, chiSqDiv (q₀ x) (q₀ 0) ≠ ∞) :
    ∃ C_χ : ℝ, 0 ≤ C_χ ∧ ∀ w₁ w₂ : Fin (K + 1) → ℝ≥0, IsNonNullWeights w₁ → IsNonNullWeights w₂ →
      |(chiSqDiv (nonNullMix w₁ q₀) (q₀ 0)).toReal -
        (chiSqDiv (nonNullMix w₂ q₀) (q₀ 0)).toReal| ≤
        C_χ * ∑ x : Fin (K + 1), |(w₁ x : ℝ) - (w₂ x : ℝ)| := by
  let a (x y : Fin (K + 1)) :=
    ∫ z, (((∂q₀ x/∂q₀ 0) z).toReal - 1) * (((∂q₀ y/∂q₀ 0) z).toReal - 1) ∂q₀ 0
  refine ⟨2 * ∑ x, ∑ y, |a x y|, by positivity, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  let S : ℝ := ∑ u : Fin (K + 1), |(w₁ u : ℝ) - (w₂ u : ℝ)|
  have hw_le (w : Fin (K + 1) → ℝ≥0) (hw : IsNonNullWeights w) x : (w x : ℝ) ≤ 1 := by
    simpa [← NNReal.coe_sum, hw.2] using
      Finset.single_le_sum (f := fun u ↦ (w u : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _) (mem_univ x)
  have hdiff x y : |(w₁ x : ℝ) * (w₁ y : ℝ) - (w₂ x : ℝ) * (w₂ y : ℝ)| ≤ 2 * S := by
    have hleS u : |(w₁ u : ℝ) - (w₂ u : ℝ)| ≤ S :=
      Finset.single_le_sum (f := fun v ↦ |(w₁ v : ℝ) - (w₂ v : ℝ)|) (fun _ _ ↦ abs_nonneg _)
        (mem_univ u)
    rw [show (w₁ x : ℝ) * (w₁ y : ℝ) - (w₂ x : ℝ) * (w₂ y : ℝ) =
      (w₁ x : ℝ) * ((w₁ y : ℝ) - (w₂ y : ℝ)) + ((w₁ x : ℝ) - (w₂ x : ℝ)) * (w₂ y : ℝ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (w₁ x).coe_nonneg, abs_of_nonneg (w₂ y).coe_nonneg]
    linarith [mul_le_mul (hw_le w₁ hw₁ x) (hleS y) (abs_nonneg _) zero_le_one,
      mul_le_mul (hleS x) (hw_le w₂ hw₂ y) (w₂ y).coe_nonneg (by positivity)]
  calc |(chiSqDiv (nonNullMix w₁ q₀) (q₀ 0)).toReal - (chiSqDiv (nonNullMix w₂ q₀) (q₀ 0)).toReal|
      = |∑ x, ∑ y, ((w₁ x : ℝ) * (w₁ y : ℝ) - (w₂ x : ℝ) * (w₂ y : ℝ)) * a x y| := by
        rw [toReal_chiSqDiv_nonNullMix_eq hχ hw₁.2, toReal_chiSqDiv_nonNullMix_eq hχ hw₂.2,
          ← sum_sub_distrib]
        congr 1; exact sum_congr rfl fun _ _ ↦ by rw [← sum_sub_distrib]; simp_rw [← sub_mul]; rfl
    _ ≤ ∑ x, ∑ y, (2 * S) * |a x y| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ (abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right (hdiff x y) (abs_nonneg _))))
    _ = (2 * ∑ x, ∑ y, |a x y|) * S := by simp_rw [← mul_sum]; ring

/-- Covert testing converse for ML-guided control policies: under `(P1)` covertness and time
budget constraints with parameter `η ≥ 0`, `exponentP1 π ν q ≤ √(2η) * p1OptValue ν q`. -/
theorem thm_main_result2 [MeasurableSingletonClass Θ]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    {η : ℝ} (hη : 0 ≤ η) (hAdm : AdmPolicyP1 ν q η π)
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0) :
    exponentP1 π ν q ≤ ((Real.sqrt (2 * η) * p1OptValue ν q : ℝ) : EReal) := by
  classical
  have hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x) := fun θ₁ θ₂ hne ↦
    ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by simp), hkl_pos θ₁ θ₂ hne _ (Fin.ne_of_val_ne (by simp))⟩
  have hopt_pos : 0 < p1OptValue ν q := p1OptValue_pos hK hΘ ν q hkl_fin hdist hχ hno
  by_contra! hlt
  have hr_nn : 0 ≤ Real.sqrt (2 * η) * p1OptValue ν q := mul_nonneg (Real.sqrt_nonneg _) hopt_pos.le
  obtain ⟨γ, hr_lt_γ, hγ_lt⟩ := exists_gt_lt_exponentP1 π ν q hlt
  have hγ_pos : 0 < γ := lt_of_le_of_lt hr_nn hr_lt_γ
  have hsq_lt : 2 * η * p1OptValue ν q ^ 2 < γ ^ 2 := by
    have := mul_self_lt_mul_self hr_nn hr_lt_γ; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2 * η)]
  let η' := η + (γ ^ 2 - 2 * η * p1OptValue ν q ^ 2) / (4 * p1OptValue ν q ^ 2)
  have hη_lt : η < η' := lt_add_of_pos_right η (by positivity)
  have hη'_pos : 0 < η' := lt_of_le_of_lt hη hη_lt
  have hη'_lt : 2 * η' * p1OptValue ν q ^ 2 < γ ^ 2 := by
    dsimp only [η']; field_simp [hopt_pos.ne']; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ t ^ 7 * γ ^ 2) 1)
    (γ ^ 2 - 2 * η' * p1OptValue ν q ^ 2) (by linarith)
  let τ := max (1 / 2 : ℝ) (1 - δ₁ / 2)
  have hτ_pos : 0 < τ := by linarith [le_max_left (1 / 2 : ℝ) (1 - δ₁ / 2)]
  have hτ_lt1 : τ < 1 := max_lt (by norm_num) (by linarith)
  have hτ_lt : 2 * η' * p1OptValue ν q ^ 2 < τ ^ 7 * γ ^ 2 := by
    have hd := hδ₁ (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;>
      linarith [hτ_lt1, hδ₁_pos, le_max_right (1 / 2 : ℝ) (1 - δ₁ / 2)])
    rw [Real.dist_eq, one_pow, one_mul, abs_sub_lt_iff] at hd; linarith
  obtain ⟨θ₀, _, hθ₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (thetaOptVal ν q)
  rw [← p1OptValue_def] at hθ₀_eq
  let nonNullActs : Finset (Fin (K + 1)) := Finset.univ.filter (· ≠ 0)
  have hact_ne : nonNullActs.Nonempty :=
    ⟨⟨1, by omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.ne_of_val_ne (by simp)⟩⟩
  let alt₀ : Finset Θ := Finset.univ.filter (· ≠ θ₀); have halt₀ := alt_nonempty hΘ θ₀
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ₀) (hno θ₀)
  obtain ⟨δ_b, c_hi_b, _, _, hc_hi_b_pos, hbl_lo, hbl_hi⟩ := bloch_lemma1_lower_uniform hK
    (hχ θ₀) (hno θ₀) (by linarith : 0 < 1 - τ) (by linarith : 1 - τ < 1)
  obtain ⟨C_χ, hC_χ_nn, hLip⟩ := chiSqDiv_nonNullMix_lipschitz (q θ₀) (hχ θ₀)
  obtain ⟨c_lo, hc_lo_pos, hc_lo_ev⟩ := actionProb_ge_of_lt_exponentP1 hK hΘ π ν q P_X hML
    hAdm.1 hkl_fin hkl_pos hkl_null hM_pos hM_bdd hγ_pos hγ_lt
  obtain ⟨c_hi, hc_hi_pos, hc_hi_ev⟩ := lem3_actionProb_le hK hΘ π ν q P_X hML hη hAdm hkl_fin
    hkl_pos hkl_null hM_pos hM_bdd hχ hno hγ_pos hγ_lt
  let p_n n (x : Fin (K + 1)) := ((P_X n θ₀) {x}).toNNReal
  let α_nn n := ∑ x ∈ nonNullActs, p_n n x; let α_n n := ∑ x ∈ nonNullActs, (P_X n θ₀).real {x}
  let w_n n : Fin (K + 1) → ℝ≥0 :=
    if α_nn n = 0 then unifNonNullWeights K else fun x ↦ if x = 0 then 0 else p_n n x / α_nn n
  have hw_n n : IsNonNullWeights (w_n n) := isNonNullWeights_of_nnreal hK (p_n n) rfl
  let hpr n := exists_pairRatio_le_p1OptValue hK hΘ ν q hχ hno θ₀ hθ₀_eq.symm (hw_n n)
  let θ'_n (n : ℕ) : Θ := (hpr n).choose
  have hθ'_mem (n : ℕ) : θ'_n n ∈ alt₀ := mem_filter.mpr ⟨mem_univ _, (hpr n).choose_spec.1⟩
  let X_n (n : ℕ) : ℝ := τ * γ * Real.sqrt n / klDrift (P_X n θ₀) (ν θ₀) (ν (θ'_n n))
  let m (n : ℕ) : ℕ := Nat.floor (X_n n)
  let d_max : ℝ :=
    alt₀.sup' halt₀ fun θ' ↦ nonNullActs.sup' hact_ne fun x ↦ (klDiv (ν θ₀ x) (ν θ' x)).toReal
  have hd_max_pos : 0 < d_max :=
    (ENNReal.toReal_pos (hkl_pos θ₀ halt₀.choose (mem_filter.mp halt₀.choose_spec).2.symm
      hact_ne.choose (mem_filter.mp hact_ne.choose_spec).2).ne' (hkl_fin θ₀ _ _)).trans_le
      ((le_sup' _ hact_ne.choose_spec).trans (le_sup' (fun t ↦
        nonNullActs.sup' hact_ne fun x ↦ (klDiv (ν θ₀ x) (ν t x)).toReal) halt₀.choose_spec))
  have hd_le θ' (hθ' : θ' ∈ alt₀) x (hx : x ≠ 0) : (klDiv (ν θ₀ x) (ν θ' x)).toReal ≤ d_max :=
    (le_sup' _ (mem_filter.mpr ⟨mem_univ x, hx⟩)).trans
      (le_sup' (fun t ↦ nonNullActs.sup' hact_ne fun x ↦ (klDiv (ν θ₀ x) (ν t x)).toReal) hθ')
  let f_st (θ' : Θ) (n : ℕ) : ℝ := if θ' ∈ alt₀ then (trajLaw (π n) (ν θ₀) (q θ₀)).real
    {ω | (π n).stopIdx ω < (Nat.floor (τ * γ * Real.sqrt n /
      klDrift (P_X n θ₀) (ν θ₀) (ν θ')) : WithTop ℕ)} else 0
  have hlem2_all : (∀ᶠ n : ℕ in atTop, ∀ θ' ∈ alt₀, 0 < klDrift (P_X n θ₀) (ν θ₀) (ν θ') ∧
        τ * γ * Real.sqrt n / klDrift (P_X n θ₀) (ν θ₀) (ν θ') ≤ n) ∧
      Tendsto (fun n ↦ (trajLaw (π n) (ν θ₀) (q θ₀)).real
        {ω | (π n).stopIdx ω < (m n : WithTop ℕ)}) atTop (𝓝 0) := by
    have hθ' θ' : (∀ᶠ n in atTop, θ' ∈ alt₀ → 0 < klDrift (P_X n θ₀) (ν θ₀) (ν θ') ∧
        τ * γ * Real.sqrt n / klDrift (P_X n θ₀) (ν θ₀) (ν θ') ≤ n) ∧
        Tendsto (f_st θ') atTop (𝓝 0) := by
      by_cases hm : θ' ∈ alt₀
      · have h2 := lem2_stopTime_ge hK π ν q P_X hML hAdm.1 hkl_fin hkl_pos hkl_null hM_pos hM_bdd
          hγ_pos hγ_lt hτ_pos hτ_lt1 θ₀ θ' (mem_filter.mp hm).2
        exact ⟨h2.1.mono fun _ hn _ ↦ hn, by simpa [f_st, hm] using h2.2⟩
      · exact ⟨Eventually.of_forall fun _ h ↦ absurd h hm, by simp [f_st, hm]⟩
    refine ⟨eventually_all.mpr fun θ' ↦ (hθ' θ').1, squeeze_zero' (Eventually.of_forall fun _ ↦
      measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
        (by simpa only [sum_const_zero] using tendsto_finsetSum alt₀ fun θ' _ ↦ (hθ' θ').2)⟩
    have hle := single_le_sum (f := fun θ' ↦ f_st θ' n)
      (fun θ' _ ↦ by dsimp [f_st]; split_ifs; exact measureReal_nonneg) (hθ'_mem n)
    dsimp only [f_st] at hle; rwa [ite_eq_left_iff.mpr (absurd (hθ'_mem n) ·)] at hle
  have hev_cov := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt (hAdm.2 θ₀)
    ((ENNReal.ofReal_lt_ofReal_iff hη'_pos).mpr hη_lt))
  have hml_lim := (lem1_mlWrong_tail_bound_eventually_of_actionProb_ge π ν q P_X hML hkl_fin
    hkl_pos hM_pos hM_bdd θ₀ hc_lo_pos hc_lo_ev (by norm_num : (0 : ℝ) < 1 / 16)).congr
    fun _ ↦ by rw [show (1 / 2 + 1 / 16 : ℝ) = 9 / 16 by norm_num]
  let c_m : ℝ := τ * γ / (2 * d_max * c_hi); have hc_m_pos : 0 < c_m := by positivity
  have hlin_top := tendsto_natCast_atTop_atTop.const_mul_atTop hc_m_pos
  have hdiv_ge_ev : ∀ᶠ n : ℕ in atTop, 2 * c_m * n ≤ X_n n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hc_hi_ev, hlem2_all.1] with n hn hhi hlem2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    exact (show 2 * c_m * n = τ * γ * Real.sqrt n / (d_max * (c_hi / Real.sqrt n)) by
      dsimp [c_m]; field_simp [hd_max_pos.ne', hc_hi_pos.ne', hsn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]).trans_le (div_le_div_of_nonneg_left (by positivity)
        (hlem2 _ (hθ'_mem n)).1 ((klDrift_le_mul_actionSum' _ _ _ (hd_le _ (hθ'_mem n))).trans
          (mul_le_mul_of_nonneg_left (hhi θ₀) hd_max_pos.le)))
  have hm_ge_cm : ∀ᶠ n : ℕ in atTop, c_m * n ≤ (m n : ℝ) :=
    (hdiv_ge_ev.and (hlin_top.eventually_ge_atTop 1)).mono fun n ⟨hdiv, h1⟩ ↦ by
      linarith only [hdiv, h1, Nat.lt_floor_add_one (X_n n)]
  have hm_le_n : ∀ᶠ n : ℕ in atTop, m n ≤ n := hlem2_all.1.mono fun n hlem2 ↦ by
    exact_mod_cast (Nat.floor_le (div_nonneg (by positivity)
      (hlem2 _ (hθ'_mem n)).1.le)).trans (hlem2 _ (hθ'_mem n)).2
  have hm_tau : ∀ᶠ n : ℕ in atTop, τ * X_n n ≤ (m n : ℝ) :=
    (hdiv_ge_ev.and (hlin_top.eventually_ge_atTop (1 / (2 * (1 - τ))))).mono fun n ⟨hdiv, hb⟩ ↦ by
      have hX_ge : 1 / (1 - τ) ≤ X_n n := (show 1 / (1 - τ) = 2 * (1 / (2 * (1 - τ))) by
        field_simp [(sub_pos.mpr hτ_lt1).ne']).trans_le (by linarith only [hdiv, hb])
      linarith only [(div_le_iff₀' (sub_pos.mpr hτ_lt1)).mp hX_ge, Nat.lt_floor_add_one (X_n n)]
  let Δ_n n := (∑ x ∈ nonNullActs,
    |(avgActionMarginal (π n) (ν θ₀) (q θ₀) (m n) x : ℝ) - (P_X n θ₀).real {x}|) / α_n n
  have hΔ_lim := avgActionMarginal_relError_tendsto π ν q P_X hML θ₀ hc_lo_pos hc_hi_pos hc_m_pos
    hc_lo_ev hc_hi_ev m hm_ge_cm hlem2_all.2 hml_lim
  obtain ⟨n, _, hlo, _, hcm, hmlen, hmtau, hlem2, hcov, hmbig, hΔ1, hΔ2⟩ :=
    (eventually_ge_atTop (1 : ℕ) |>.and (hc_lo_ev.and (hc_hi_ev.and (hm_ge_cm.and (hm_le_n.and
      (hm_tau.and (hlem2_all.1.and (hev_cov.and (((hm_ge_cm.and (hlin_top.eventually_gt_atTop
        (η' / c_hi_b))).mono fun _ ⟨h1, h2⟩ ↦ h2.trans_le h1).and ((hΔ_lim.eventually
          (gt_mem_nhds (by linarith : 0 < 1 - τ))).and (hΔ_lim.eventually (gt_mem_nhds
            (by positivity : 0 < (1 - τ) * c₀ / (2 * (C_χ + 1))))))))))))))).exists
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hm_pos : 0 < m n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hcm : (0 : ℝ) < m n)
  have hm_r_pos : (0 : ℝ) < m n := by exact_mod_cast hm_pos
  have hα_pos : 0 < α_n n := lt_of_lt_of_le (by positivity) (hlo θ₀)
  let α_bar := avgNonNullAlpha (π n) (ν θ₀) (q θ₀) (m n)
  let w_bar := avgNonNullWeights (π n) (ν θ₀) (q θ₀) (m n)
  obtain ⟨hαbar_ge, hwbar_raw⟩ := avgNonNullWeights_l1_sub_le (π n) (ν θ₀) (q θ₀) (P_X n θ₀)
    (m n) hτ_pos hα_pos hΔ1.le
  have hα_coe : (α_nn n : ℝ) = α_n n := by dsimp [α_nn, α_n, p_n]; rw [NNReal.coe_sum]; rfl
  have hα_ne_nn : α_nn n ≠ 0 := fun h ↦ hα_pos.ne' (hα_coe.symm.trans (by simp [h]))
  have hwn_coe x (hx : x ≠ 0) : (w_n n x : ℝ) = (P_X n θ₀).real {x} / α_n n := by
    dsimp only [w_n]; rw [ite_eq_right_iff.mpr (absurd · hα_ne_nn),
      ite_eq_right_iff.mpr (absurd · hx), NNReal.coe_div, hα_coe]; rfl
  have hwbar_diff : ∑ x : Fin (K + 1), |(w_bar x : ℝ) - (w_n n x : ℝ)| ≤ 2 * Δ_n n := by
    have hw_eq : (fun x ↦ if x = 0 then (0 : ℝ≥0) else ((P_X n θ₀).real {x} / α_n n).toNNReal) =
        w_n n := by
      ext x; by_cases hx : x = 0
      · simp [hx, w_n, hα_ne_nn]
      · rw [ite_eq_right_iff.mpr (absurd · hx), Real.coe_toNNReal _ (div_nonneg measureReal_nonneg
          hα_pos.le), hwn_coe x hx]
    dsimp only [w_bar, Δ_n, α_n, nonNullActs]; rw [← hw_eq]; exact hwbar_raw
  have hχ_ge : τ * (chiSqDiv (nonNullMix (w_n n) (q θ₀)) (q θ₀ 0)).toReal ≤
      (chiSqDiv (nonNullMix w_bar (q θ₀)) (q θ₀ 0)).toReal := by
    have hΔnn : 0 ≤ Δ_n n := div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) hα_pos.le
    have h2 : C_χ * ∑ x : Fin (K + 1), |(w_bar x : ℝ) - (w_n n x : ℝ)| ≤ (1 - τ) * c₀ :=
      (mul_le_mul_of_nonneg_left hwbar_diff hC_χ_nn).trans ((by nlinarith only [hC_χ_nn, hΔnn] :
        C_χ * (2 * Δ_n n) ≤ (2 * (C_χ + 1)) * Δ_n n).trans (by
          have := mul_le_mul_of_nonneg_left hΔ2.le (by positivity : 0 ≤ 2 * (C_χ + 1))
          rwa [mul_div_cancel₀ _ (by positivity)] at this))
    linarith only [(abs_sub_le_iff.mp ((hLip w_bar (w_n n) (avgMarginal_zLaw_eq_mix hK (π n)
      (ν θ₀) (q θ₀) hm_pos).2.1 (hw_n n)).trans (h2.trans (mul_le_mul_of_nonneg_left
        (hc₀_le (w_n n) (hw_n n)) (sub_nonneg.mpr hτ_lt1.le))))).2]
  have hkl_m := toReal_klDiv_avgMarginal_le (π n) (ν θ₀) (q θ₀) hm_pos hmlen hη'_pos.le hcov
  obtain ⟨hα_le1, hw_v, hmix_eq, _⟩ := avgMarginal_zLaw_eq_mix hK (π n) (ν θ₀) (q θ₀) hm_pos
  have hαbar_le_δ : α_bar ≤ δ_b := by
    by_contra! hδ_lt; have hkl_ge := hbl_hi α_bar hδ_lt.le hα_le1 w_bar hw_v
    rw [← hmix_eq] at hkl_ge
    linarith only [(div_lt_iff₀ hc_hi_b_pos).mp hmbig,
      (mul_le_mul_of_nonneg_left hkl_ge hm_r_pos.le).trans hkl_m]
  have hkl_lo : τ * ((α_bar : ℝ) ^ 2 / 2) * (chiSqDiv (nonNullMix w_bar (q θ₀)) (q θ₀ 0)).toReal ≤
      (klDiv (avgMarginal (zLaw (π n) (ν θ₀) (q θ₀) (m n))) (q θ₀ 0)).toReal := by
    rw [hmix_eq]; simpa only [sub_sub_cancel] using hbl_lo α_bar hαbar_le_δ w_bar hw_v
  have hkld_eq :
      klDrift (P_X n θ₀) (ν θ₀) (ν (θ'_n n)) = α_n n * klMixRate ν θ₀ (θ'_n n) (w_n n) := by
    rw [klDrift_def, klMixRate_def, mul_sum]; refine sum_congr rfl fun x hx ↦ ?_
    rw [hwn_coe x (mem_filter.mp hx).2]; field_simp [hα_pos.ne']
  have hkld_pos : 0 < klDrift (P_X n θ₀) (ν θ₀) (ν (θ'_n n)) := (hlem2 _ (hθ'_mem n)).1
  have hkm_pos : 0 < klMixRate ν θ₀ (θ'_n n) (w_n n) :=
    pos_of_mul_pos_right (hkld_eq ▸ hkld_pos) hα_pos.le
  have hsn_α : τ * γ / klMixRate ν θ₀ (θ'_n n) (w_n n) ≤ Real.sqrt n * α_n n := by
    rw [div_le_iff₀ hkm_pos]
    have h1 := (div_le_iff₀ hkld_pos).mp (hlem2 _ (hθ'_mem n)).2; rw [hkld_eq] at h1
    exact le_of_mul_le_mul_left ((h1.trans_eq (by nth_rw 1 [← Real.mul_self_sqrt hn_pos.le]; ring)
      ).trans_eq' (mul_comm _ _)) hsn_pos
  let χ_n : ℝ := (chiSqDiv (nonNullMix (w_n n) (q θ₀)) (q θ₀ 0)).toReal
  have hχn_pos : 0 < χ_n := lt_of_lt_of_le hc₀_pos (hc₀_le (w_n n) (hw_n n))
  have hχn_ne_top := chiSqDiv_nonNullMix_ne_top (hχ θ₀) (w_n n)
  have hpr_eq :
      pairRatio ν q θ₀ (w_n n) (θ'_n n) ^ 2 = klMixRate ν θ₀ (θ'_n n) (w_n n) ^ 2 / χ_n := by
    rw [pairRatio_of_ne_top ν q θ₀ (w_n n) (θ'_n n) hχn_ne_top, div_pow, Real.sq_sqrt hχn_pos.le]
  have hstep_lb : τ ^ 7 * γ ^ 2 / (2 * pairRatio ν q θ₀ (w_n n) (θ'_n n) ^ 2) ≤ η' := by
    have hα_sq : τ ^ 2 * α_n n ^ 2 ≤ (α_bar : ℝ) ^ 2 :=
      (mul_pow τ (α_n n) 2).symm.trans_le (pow_le_pow_left₀ (by positivity) hαbar_ge 2)
    have h1 : τ * X_n n * (τ * ((τ ^ 2 * α_n n ^ 2) / 2) * (τ * χ_n)) ≤ η' :=
      (mul_le_mul hmtau (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hα_sq
        (by norm_num)) hτ_pos.le) hχ_ge (by positivity) (by positivity)) (by positivity)
        hm_r_pos.le).trans ((mul_le_mul_of_nonneg_left hkl_lo hm_r_pos.le).trans hkl_m)
    have h2 : τ * X_n n * (τ * ((τ ^ 2 * α_n n ^ 2) / 2) * (τ * χ_n)) =
        τ ^ 6 * γ * (Real.sqrt n * α_n n) * χ_n / (2 * klMixRate ν θ₀ (θ'_n n) (w_n n)) := by
      dsimp only [X_n]; rw [hkld_eq]; field_simp [hα_pos.ne', hkm_pos.ne']
    rw [show τ ^ 7 * γ ^ 2 / (2 * pairRatio ν q θ₀ (w_n n) (θ'_n n) ^ 2) = τ ^ 6 * γ *
        (τ * γ / klMixRate ν θ₀ (θ'_n n) (w_n n)) * χ_n / (2 * klMixRate ν θ₀ (θ'_n n) (w_n n))
      by rw [hpr_eq]; field_simp [hkm_pos.ne', hχn_pos.ne']]
    exact le_trans (by gcongr) (h2 ▸ h1)
  have hpr_pos : 0 < pairRatio ν q θ₀ (w_n n) (θ'_n n) := by
    rw [pairRatio_of_ne_top _ _ _ _ _ hχn_ne_top]; exact div_pos hkm_pos (Real.sqrt_pos.mpr hχn_pos)
  have hopt_bd : τ ^ 7 * γ ^ 2 / (2 * p1OptValue ν q ^ 2) ≤ η' :=
    le_trans (by gcongr; exact (hpr n).choose_spec.2) hstep_lb
  rw [div_le_iff₀ (by positivity)] at hopt_bd; linarith only [hτ_lt, hopt_bd]

/-- Covert testing converse (finite observation alphabet): drops the explicit LLR bound `M` using
`exists_llr_bound_of_fintype`. -/
theorem thm_main_result2_fintype [MeasurableSingletonClass Θ] [Finite 𝒴]
    (hK : 1 ≤ K) (hΘ : 2 ≤ Fintype.card Θ)
    (π : ℕ → Policy K 𝒴 Θ) (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (P_X : ℕ → Θ → Measure (Fin (K + 1))) [∀ n θ, IsProbabilityMeasure (P_X n θ)]
    (hML : ∀ n, IsMLControlPolicy (π n) ν (P_X n))
    {η : ℝ} (hη : 0 ≤ η) (hAdm : AdmPolicyP1 ν q η π)
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_pos : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → ∀ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0) :
    exponentP1 π ν q ≤ ((Real.sqrt (2 * η) * p1OptValue ν q : ℝ) : EReal) :=
  let ⟨_, hM_pos, hM_bdd⟩ := exists_llr_bound_of_fintype ν hkl_fin
  thm_main_result2 hK hΘ π ν q P_X hML hη hAdm hkl_fin hkl_pos hkl_null hM_pos hM_bdd hχ hno

end Theorem2Converse

end Papers.arxiv_2311_12176
