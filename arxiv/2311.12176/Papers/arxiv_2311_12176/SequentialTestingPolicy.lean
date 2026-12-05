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

public import Papers.arxiv_2311_12176.BlochDivergence
public import Papers.arxiv_2311_12176.LikelihoodRatioMartingale
public import Papers.arxiv_2311_12176.ModelConstraints
public import Papers.arxiv_2311_12176.SequentialDivergence
public import Papers.arxiv_2311_12176.SequentialTestingRate

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Process.StoppedValue

/-!
# Mixed GLR Policy, Time Budget, and Covertness for (P1)

This module formalizes the mixed GLR policy construction (`(514)–(556)`), stopping-time tail
bounds, time-budget admissibility, and covertness constraint of Section 6 of Chang–Bloch
(`arXiv:2311.12176v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.12176».glrAlpha`, `Papers.«arxiv-2311.12176».glrArmDist`,
  `Papers.«arxiv-2311.12176».glrThreshold`, `Papers.«arxiv-2311.12176».glrStopRule`,
  `Papers.«arxiv-2311.12176».glrPolicy`: mixed GLR sequential hypothesis testing policy.
* `Papers.«arxiv-2311.12176».glrPolicy_isMLControlPolicy`,
  `Papers.«arxiv-2311.12176».glrPolicy_timeBudgetOk`,
  `Papers.«arxiv-2311.12176».glrPolicy_covertnessP1`: ML control property, time-budget
  admissibility `(127)`, and covertness constraint `(134)`.

## Source correspondence

* `\label{sec:policy}` (`(514)–(556)`): `glrAlpha`, `glrArmDist`, `glrThreshold`, `glrPolicy`.
* `\label{sec:prof_thm1}` (`(614)–(738)`): `glrPolicy_timeBudgetOk`, `glrPolicy_covertnessP1`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section GLRPolicyConstructionAndCovertness

variable {K : ℕ} {Θ 𝒴 𝒵 : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]

/-- Non-null sampling probability `α_θ` (`(528)`), capped at `1 / 2` for finite horizons `n`. -/
noncomputable def glrAlpha (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ : ℝ) (n : ℕ) (θ : Θ) : ℝ≥0 :=
  ⟨min (1 / 2) (Real.sqrt (2 * η₀) /
      (Real.sqrt n * Real.sqrt (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal)),
    le_min (by norm_num) (by positivity)⟩

lemma glrAlpha_def (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ : ℝ) (n : ℕ) (θ : Θ) :
    (glrAlpha q w η₀ n θ : ℝ) = min (1 / 2) (Real.sqrt (2 * η₀) /
      (Real.sqrt n * Real.sqrt (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal)) := by
  rfl

lemma glrAlpha_le_half (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ : ℝ) (n : ℕ) (θ : Θ) : glrAlpha q w η₀ n θ ≤ 1 / 2 := by
  rw [← NNReal.coe_le_coe, glrAlpha_def]
  exact (min_le_left _ _).trans (by norm_num)

lemma glrAlpha_le_one (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ : ℝ) (n : ℕ) (θ : Θ) : glrAlpha q w η₀ n θ ≤ 1 :=
  (glrAlpha_le_half q w η₀ n θ).trans (by norm_num)

/-- Uniform upper/lower `O(n^{-1/2})` bounds and eventual equality on `glrAlpha`. -/
lemma glrAlpha_bounds [Finite Θ] [Nonempty Θ] (hK : 1 ≤ K)
    (q : Θ → Fin (K + 1) → Measure 𝒵) [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ)) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ c_lo c_hi c_χ : ℝ, 0 < c_lo ∧ 0 < c_hi ∧ 0 < c_χ ∧
      (∀ θ, c_χ ≤ (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal) ∧
      (∀ (n : ℕ) (θ : Θ), 1 ≤ n →
        c_lo / Real.sqrt n ≤ (glrAlpha q w η₀ n θ : ℝ) ∧
        (glrAlpha q w η₀ n θ : ℝ) ≤ c_hi / Real.sqrt n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ θ : Θ, (glrAlpha q w η₀ n θ : ℝ) = Real.sqrt (2 * η₀) /
        (Real.sqrt n * Real.sqrt (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal) := by
  let _inst : Fintype Θ := Fintype.ofFinite Θ
  choose c_loχ hc_pos hc_le using
    fun θ ↦ exists_pos_inf_chiSqDiv_of_no_null_mixture hK (hχ θ) (hno θ)
  let c_χ := Finset.univ.inf' Finset.univ_nonempty c_loχ
  have hc_χ_pos : 0 < c_χ := (Finset.lt_inf'_iff _).mpr fun θ _ ↦ hc_pos θ
  have hc_χ_le : ∀ θ, c_χ ≤ (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal :=
    fun θ ↦ (Finset.inf'_le c_loχ (Finset.mem_univ θ)).trans (hc_le θ (w θ) (hw θ))
  let χf : Θ → ℝ := fun θ ↦ (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal
  let χ_max := Finset.univ.sup' Finset.univ_nonempty χf
  have hχ_max_pos : 0 < χ_max := (hc_χ_pos.trans_le (hc_χ_le (Classical.arbitrary Θ))).trans_le
    (Finset.le_sup' χf (Finset.mem_univ _))
  let c_lo := min (1 / 2) (Real.sqrt (2 * η₀) / Real.sqrt χ_max)
  let c_hi := Real.sqrt (2 * η₀) / Real.sqrt c_χ
  have hup (n : ℕ) (θ : Θ) (hn : 1 ≤ n) : Real.sqrt (2 * η₀) / (Real.sqrt n * Real.sqrt (χf θ)) ≤
      c_hi / Real.sqrt n := by
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (mul_pos hsn (Real.sqrt_pos.mpr hc_χ_pos)) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hc_χ_le θ)) hsn.le)).trans_eq (by dsimp [c_hi]; ring)
  refine ⟨c_lo, c_hi, c_χ, lt_min (by norm_num) (by positivity), by positivity, hc_χ_pos,
    hc_χ_le, fun n θ hn ↦ ?_, ?_⟩
  · have hsn1 : 1 ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    have hsn : 0 < Real.sqrt n := by linarith
    rw [glrAlpha_def]
    refine ⟨le_min ((div_le_div_of_nonneg_right (min_le_left _ _) hsn.le).trans
      (div_le_self (by norm_num) hsn1)) ?_, (min_le_right _ _).trans (hup n θ hn)⟩
    have hχ_pos := Real.sqrt_pos.mpr (lt_of_lt_of_le hc_χ_pos (hc_χ_le θ))
    calc c_lo / Real.sqrt n ≤ Real.sqrt (2 * η₀) / (Real.sqrt n * Real.sqrt χ_max) :=
          (div_le_div_of_nonneg_right (min_le_right _ _) hsn.le).trans_eq (by ring)
      _ ≤ Real.sqrt (2 * η₀) / (Real.sqrt n * Real.sqrt (χf θ)) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hsn hχ_pos)
            (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (Finset.le_sup' χf (Finset.mem_univ θ))) hsn.le)
  · obtain ⟨N, hN⟩ := exists_nat_gt ((2 * c_hi) ^ 2)
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn θ
    have hsn_gt : 2 * c_hi < Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * c_hi)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (lt_of_lt_of_le hN (by exact_mod_cast le_of_max_le_right hn))
    rw [glrAlpha_def, min_eq_right ((hup n θ (le_of_max_le_left hn)).trans
      ((div_le_iff₀ (lt_of_le_of_lt (by positivity) hsn_gt)).mpr (by linarith)))]

/-- Step action distribution `P_{X;θ}` (`(537)–(542)`). -/
noncomputable def glrArmDist (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ : ℝ) (n : ℕ) (θ : Θ) : Measure (Fin (K + 1)) :=
  (1 - glrAlpha q w η₀ n θ) • Measure.dirac 0 +
    ∑ x : Fin (K + 1), (glrAlpha q w η₀ n θ * w θ x) • Measure.dirac x

lemma glrArmDist_def (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ : ℝ) (n : ℕ) (θ : Θ) :
    glrArmDist q w η₀ n θ = (1 - glrAlpha q w η₀ n θ) • Measure.dirac 0 +
      ∑ x : Fin (K + 1), (glrAlpha q w η₀ n θ * w θ x) • Measure.dirac x := by rfl

lemma isProbabilityMeasure_glrArmDist (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) {θ : Θ} (hw : IsNonNullWeights (w θ)) (η₀ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (glrArmDist q w η₀ n θ) := by
  refine ⟨?_⟩
  rw [glrArmDist_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hsum : (∑ x : Fin (K + 1), ((glrAlpha q w η₀ n θ * w θ x : ℝ≥0) : ℝ≥0∞)) =
      (glrAlpha q w η₀ n θ : ℝ≥0∞) := by
    exact_mod_cast (by rw [← Finset.mul_sum, hw.2, mul_one] :
      ∑ x : Fin (K + 1), glrAlpha q w η₀ n θ * w θ x = glrAlpha q w η₀ n θ)
  rw [hsum, ← ENNReal.coe_add, tsub_add_cancel_of_le (glrAlpha_le_one q w η₀ n θ),
    ENNReal.coe_one]

private lemma glrArmDist_singleton_zero (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) {θ : Θ} (hw : IsNonNullWeights (w θ)) (η₀ : ℝ) (n : ℕ) :
    glrArmDist q w η₀ n θ {0} = ((1 - glrAlpha q w η₀ n θ : ℝ≥0) : ℝ≥0∞) := by
  rw [glrArmDist_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem rfl, mul_one,
    Finset.sum_eq_zero fun x _ ↦ ?_, add_zero]
  rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul]
  by_cases hx : x = 0
  · subst hx; simp [hw.1]
  · rw [Measure.dirac_apply' x (measurableSet_singleton 0),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx), mul_zero]

private lemma glrArmDist_singleton_ne (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (η₀ : ℝ) (n : ℕ) (θ : Θ) {x : Fin (K + 1)} (hx : x ≠ 0) :
    glrArmDist q w η₀ n θ {x} = ((glrAlpha q w η₀ n θ * w θ x : ℝ≥0) : ℝ≥0∞) := by
  rw [glrArmDist_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    ← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
    Measure.dirac_apply' 0 (measurableSet_singleton x),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx.symm), mul_zero, zero_add,
    Finset.sum_eq_single x]
  · rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem rfl, mul_one]
  · intro y _ hy
    rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      Measure.dirac_apply' y (measurableSet_singleton x),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy), mul_zero]
  · intro hx'; exact absurd (Finset.mem_univ x) hx'

private lemma glrArmDist_real_singleton_ne (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (η₀ : ℝ) (n : ℕ) (θ : Θ) {x : Fin (K + 1)} (hx : x ≠ 0) :
    (glrArmDist q w η₀ n θ).real {x} = (glrAlpha q w η₀ n θ : ℝ) * (w θ x : ℝ) := by
  rw [Measure.real_def, glrArmDist_singleton_ne q w η₀ n θ hx, ENNReal.coe_toReal, NNReal.coe_mul]

private lemma glrArmDist_nonnull_sum_eq_alpha (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) {θ : Θ} (hw : IsNonNullWeights (w θ)) (η₀ : ℝ) (n : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0), (glrArmDist q w η₀ n θ).real {x} =
      (glrAlpha q w η₀ n θ : ℝ) := by
  have hwsum : ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ 0), (w θ x : ℝ) = 1 := by
    have hfull : ∑ x : Fin (K + 1), (w θ x : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw.2
    rw [← hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ≠ 0),
      show Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} from by ext x; simp,
      Finset.sum_singleton, hw.1, NNReal.coe_zero, add_zero]
  rw [Finset.sum_congr rfl fun x hx ↦
    glrArmDist_real_singleton_ne q w η₀ n θ (Finset.mem_filter.mp hx).2, ← Finset.mul_sum, hwsum,
    mul_one]

private lemma glrArmDist_zMix (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    {θ : Θ} (hw : IsNonNullWeights (w θ)) (η₀ : ℝ) (n : ℕ) (q₀ : Fin (K + 1) → Measure 𝒵) :
    ∑ x : Fin (K + 1), ((glrArmDist q w η₀ n θ) {x}).toNNReal • q₀ x =
      (1 - glrAlpha q w η₀ n θ) • q₀ 0 + glrAlpha q w η₀ n θ • nonNullMix (w θ) q₀ := by
  rw [Fin.sum_univ_succ, glrArmDist_singleton_zero q w hw η₀ n, ENNReal.toNNReal_coe]; congr 1
  rw [nonNullMix_def, Fin.sum_univ_succ, hw.1, zero_smul, zero_add, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [glrArmDist_singleton_ne q w η₀ n θ (Fin.succ_ne_zero i), ENNReal.toNNReal_coe, mul_smul]

/-- GLR stopping threshold `Γ_{θ, θ'}` (`(519)`). -/
noncomputable def glrThreshold (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (η₀ ζ₁ : ℝ) (n : ℕ) (θ θ' : Θ) : ℝ :=
  (n : ℝ) * (glrAlpha q w η₀ n θ : ℝ) * (klMixRate ν θ θ' (w θ) - ζ₁)

lemma glrThreshold_def (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (η₀ ζ₁ : ℝ) (n : ℕ) (θ θ' : Θ) :
    glrThreshold ν q w η₀ ζ₁ n θ θ' =
      (n : ℝ) * (glrAlpha q w η₀ n θ : ℝ) * (klMixRate ν θ θ' (w θ) - ζ₁) := by rfl

private lemma measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α]
    (p : α → Prop) [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    Measurable (fun a ↦ decide (p a)) := by
  intro s _; by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · rw [show (fun a ↦ decide (p a)) ⁻¹' s = Set.univ from by ext a; by_cases p a <;> simp [*]]
    exact .univ
  · rw [show (fun a ↦ decide (p a)) ⁻¹' s = {a | p a} from by ext a; by_cases p a <;> simp [*]]
    exact hp
  · rw [show (fun a ↦ decide (p a)) ⁻¹' s = {a | p a}ᶜ from by ext a; by_cases p a <;> simp [*]]
    exact hp.compl
  · rw [show (fun a ↦ decide (p a)) ⁻¹' s = ∅ from by ext a; by_cases p a <;> simp [*]]
    exact .empty

/-- Mixed GLR stopping indicator at round `m`. -/
noncomputable def glrStopRule (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ ζ₁ : ℝ) (n m : ℕ) (h : Iic m → Fin (K + 1) × 𝒴) : Bool := by
  classical
  exact decide (∃ θ₀ : Θ, ∀ θ' : Θ, θ' ≠ θ₀ →
    glrThreshold ν q w η₀ ζ₁ n θ₀ θ' ≤ pathLLR ν θ₀ θ' m h)

lemma glrStopRule_def (ν : Θ → Fin (K + 1) → Measure 𝒴)
    (q : Θ → Fin (K + 1) → Measure 𝒵) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ ζ₁ : ℝ) (n m : ℕ) (h : Iic m → Fin (K + 1) × 𝒴) :
    glrStopRule ν q w η₀ ζ₁ n m h =
      (by classical exact decide (∃ θ₀ : Θ, ∀ θ' : Θ, θ' ≠ θ₀ →
        glrThreshold ν q w η₀ ζ₁ n θ₀ θ' ≤ pathLLR ν θ₀ θ' m h)) := by rfl

/-- Mixed GLR covert sequential hypothesis testing policy (`(514)–(556)`). -/
noncomputable def glrPolicy [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (η₀ ζ₁ : ℝ) (n : ℕ) : Policy K 𝒴 Θ where
  initCtrl := Measure.dirac 0
  initCtrl_isProb := inferInstance
  ctrlStep r :=
    { toFun := fun h ↦ glrArmDist q w η₀ n (mlEst ν r h)
      measurable' := Measure.measurable_of_measurable_coe _ fun s _ ↦
        measurable_comp_mlEst ν r fun θ ↦ glrArmDist q w η₀ n θ s }
  ctrlStep_isMarkov r := ⟨fun _ ↦ isProbabilityMeasure_glrArmDist q w (hw _) η₀ n⟩
  stopRule := glrStopRule ν q w η₀ ζ₁ n
  stopRule_measurable m := by
    classical
    let p : (Iic m → Fin (K + 1) × 𝒴) → Prop := fun h ↦ ∃ θ₀ : Θ, ∀ θ' : Θ, θ' ≠ θ₀ →
      glrThreshold ν q w η₀ ζ₁ n θ₀ θ' ≤ pathLLR ν θ₀ θ' m h
    rw [show glrStopRule ν q w η₀ ζ₁ n m = fun h ↦ @decide (p h) (Classical.propDecidable _) from
      funext (glrStopRule_def ν q w η₀ ζ₁ n m)]
    refine @measurable_decide_of_measurableSet _ _ p (fun _ ↦ Classical.propDecidable _) ?_
    rw [show {h : Iic m → Fin (K + 1) × 𝒴 | p h} = ⋃ θ₀ : Θ, ⋂ θ' : Θ, if θ' ≠ θ₀ then
        {h | glrThreshold ν q w η₀ ζ₁ n θ₀ θ' ≤ pathLLR ν θ₀ θ' m h} else Set.univ from by
      ext h; simp only [p, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      exact exists_congr fun θ₀ ↦ ⟨fun H θ' ↦ by split_ifs with hne; exacts [H θ' hne, trivial],
        fun H θ' hne ↦ by simpa [hne] using H θ'⟩]
    refine MeasurableSet.iUnion fun θ₀ ↦ MeasurableSet.iInter fun θ' ↦ ?_
    split_ifs; exacts [measurableSet_le measurable_const (measurable_pathLLR ν θ₀ θ' m), .univ]
  decision := mlEst ν
  decision_measurable := mlEst_measurable ν

@[simp] lemma glrPolicy_initCtrl [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ)) (η₀ ζ₁ : ℝ) (n : ℕ) :
    (glrPolicy ν q w hw η₀ ζ₁ n).initCtrl = Measure.dirac 0 := by rfl

@[simp] lemma glrPolicy_ctrlStep [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (η₀ ζ₁ : ℝ) (n r : ℕ) (h : Iic r → Fin (K + 1) × 𝒴) :
    (glrPolicy ν q w hw η₀ ζ₁ n).ctrlStep r h = glrArmDist q w η₀ n (mlEst ν r h) := by rfl

@[simp] lemma glrPolicy_stopRule [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (η₀ ζ₁ : ℝ) (n m : ℕ) (h : Iic m → Fin (K + 1) × 𝒴) :
    (glrPolicy ν q w hw η₀ ζ₁ n).stopRule m h = glrStopRule ν q w η₀ ζ₁ n m h := by rfl

@[simp] lemma glrPolicy_decision [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (η₀ ζ₁ : ℝ) (n m : ℕ) (h : Iic m → Fin (K + 1) × 𝒴) :
    (glrPolicy ν q w hw η₀ ζ₁ n).decision m h = mlEst ν m h := by rfl

lemma glrPolicy_isMLControlPolicy [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ)) (η₀ ζ₁ : ℝ) (n : ℕ) :
    IsMLControlPolicy (glrPolicy ν q w hw η₀ ζ₁ n) ν (glrArmDist q w η₀ n) := by
  intro _ _; rfl

lemma glrPolicy_stopRule_true_iff [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (η₀ ζ₁ : ℝ) (n m : ℕ) (h : Iic m → Fin (K + 1) × 𝒴) :
    (glrPolicy ν q w hw η₀ ζ₁ n).stopRule m h = true ↔
      ∃ θ₀ : Θ, ∀ θ' ≠ θ₀, glrThreshold ν q w η₀ ζ₁ n θ₀ θ' ≤ pathLLR ν θ₀ θ' m h := by
  classical
  rw [glrPolicy_stopRule, glrStopRule_def]
  simp only [decide_eq_true_eq]

lemma glrPolicy_stopRule_false_iff [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    (η₀ ζ₁ : ℝ) (n m : ℕ) (h : Iic m → Fin (K + 1) × 𝒴) :
    (glrPolicy ν q w hw η₀ ζ₁ n).stopRule m h = false ↔
      ∀ θ₀ : Θ, ∃ θ' ≠ θ₀, pathLLR ν θ₀ θ' m h < glrThreshold ν q w η₀ ζ₁ n θ₀ θ' := by
  rw [Bool.eq_false_iff, ne_eq, glrPolicy_stopRule_true_iff]; push Not; rfl

private lemma tendsto_exp_neg_const_mul_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ p)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_rpow (γ := 0) hc hp

lemma tendsto_const_div_sqrt (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / Real.sqrt n) atTop (𝓝 0) := by
  simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).const_mul c).congr fun n ↦ by
      simp only [Function.comp_apply, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _),
        ← div_eq_mul_inv]

private lemma eventually_rpow_le_rpow {p q C : ℝ} (hpq : p < q) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ p ≤ (n : ℝ) ^ q := by
  have hlim := ((tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_ge_atTop C] with n hn hge
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hn_pos.le p)).trans_eq
    (by dsimp only [Function.comp_def]; rw [← Real.rpow_add hn_pos, sub_add_cancel])

lemma klMixRate_pos_of_dist {ν : Θ → Fin (K + 1) → Measure 𝒴}
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {w : Fin (K + 1) → ℝ≥0} (hw_pos : ∀ x ≠ 0, 0 < w x) {θ θ' : Θ} (hne : θ ≠ θ') :
    0 < klMixRate ν θ θ' w := by
  obtain ⟨x₀, hx₀, hkl₀⟩ := hdist θ θ' hne
  rw [klMixRate_def]
  exact lt_of_lt_of_le
    (mul_pos (hw_pos x₀ hx₀) (ENNReal.toReal_pos hkl₀.ne' (hkl_fin θ θ' x₀)))
    (Finset.single_le_sum (f := fun x ↦ (w x : ℝ) * (klDiv (ν θ x) (ν θ' x)).toReal)
      (fun x _ ↦ mul_nonneg (w x).coe_nonneg ENNReal.toReal_nonneg)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩))

lemma glr_pair_klMixRate_pos [Fintype Θ] [Nonempty Θ] {ν : Θ → Fin (K + 1) → Measure 𝒴}
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hdist : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ x ≠ 0, 0 < klDiv (ν θ₁ x) (ν θ₂ x))
    {w : Θ → Fin (K + 1) → ℝ≥0} (hw_pos : ∀ θ x, x ≠ 0 → 0 < w θ x) (θ : Θ)
    {alt : Finset Θ} (halt : alt.Nonempty) (hne : ∀ θ' ∈ alt, θ' ≠ θ) :
    0 < (Finset.univ ×ˢ alt).inf' (Finset.univ_nonempty.product halt)
      fun p : Θ × Θ ↦ klMixRate ν θ p.2 (w p.1) :=
  (Finset.lt_inf'_iff _).mpr fun p hp ↦ klMixRate_pos_of_dist hkl_fin hdist (hw_pos p.1)
    (hne p.2 (Finset.mem_product.mp hp).2).symm

lemma glrArmDist_klDrift_ge (q : Θ → Fin (K + 1) → Measure 𝒵)
    (ν : Θ → Fin (K + 1) → Measure 𝒴) (w : Θ → Fin (K + 1) → ℝ≥0)
    (η₀ : ℝ) (n : ℕ) (θ θ'' θ' : Θ) {c_lo kl_min : ℝ} (hkl_nn : 0 ≤ kl_min)
    (hα : c_lo / Real.sqrt n ≤ (glrAlpha q w η₀ n θ'' : ℝ))
    (hkl : kl_min ≤ klMixRate ν θ θ' (w θ'')) :
    (c_lo / Real.sqrt n) * kl_min ≤ ∑ x ∈ Finset.univ.filter (· ≠ 0),
      (glrArmDist q w η₀ n θ'').real {x} * (klDiv (ν θ x) (ν θ' x)).toReal := by
  refine (mul_le_mul hα hkl hkl_nn (glrAlpha q w η₀ n θ'').coe_nonneg).trans_eq ?_
  rw [klMixRate_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [glrArmDist_real_singleton_ne q w η₀ n θ'' (Finset.mem_filter.mp hx).2]; ring

omit [MeasurableSpace 𝒵] in
lemma hasStopped_false_subset_notStoppedBefore {Dec : Type*} [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (m : ℕ) :
    {h : Iic m → StepCoord K 𝒴 𝒵 | π.hasStopped m (alicePrefix m h) = false} ⊆
      {h | π.notStoppedBefore m h} := fun _ hh k hk ↦ by
  rw [Set.mem_ofPred_eq, Bool.eq_false_iff, ne_eq, Policy.hasStopped_eq_true_iff] at hh
  exact by_contra fun hne ↦ hh ⟨k, hk.le, Bool.eq_true_of_not_eq_false hne⟩

lemma stopRule_false_of_hasStopped_false {Dec : Type*} [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) {m : ℕ} {h : Iic m → Fin (K + 1) × 𝒴} (hh : π.hasStopped m h = false) :
    π.stopRule m h = false := by
  rw [Bool.eq_false_iff, ne_eq, Policy.hasStopped_eq_true_iff] at hh
  exact by_contra fun hne ↦ hh ⟨m, le_rfl, Bool.eq_true_of_not_eq_false hne⟩

private lemma glrPolicy_mlWrong_tendsto [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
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
  · calc c_lo * kl_min / (n : ℝ) ^ (1 / 2 : ℝ) = (c_lo / Real.sqrt n) * kl_min := by
          rw [Real.sqrt_eq_rpow]; ring
      _ ≤ _ := glrArmDist_klDrift_ge q ν w η₀ n θ θ'' θ' hkl_min_pos.le
          (hα_bd n θ'' (Nat.pos_of_ne_zero hn0)).1
          (Finset.inf'_le (s := Finset.univ ×ˢ alt) (b := (θ'', θ'))
            (fun p : Θ × Θ ↦ klMixRate ν θ p.2 (w p.1)) (Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ'⟩⟩))

private lemma glrPolicy_activeCount_tendsto [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (hK : 1 ≤ K) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    {η₀ : ℝ} (hη₀ : 0 < η₀) (ζ₁ : ℝ) (θ : Θ) :
    Tendsto (fun n : ℕ ↦ (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy (ν θ) (q θ)).real
      {ω | (n : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.range (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))),
        if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0}) atTop (𝓝 0) := by
  obtain ⟨_, c_hi, _, _, hc_hi, _, _, hα_bd, _⟩ := glrAlpha_bounds hK q hχ hno w hw hη₀
  let f_act : Fin (K + 1) × 𝒴 → ℝ := fun s ↦ if s.1 ≠ 0 then (-1 : ℝ) else 0
  have hf_meas : Measurable f_act := measurable_fin_apply
    (fun x _ ↦ if x ≠ 0 then (-1 : ℝ) else 0) fun _ ↦ measurable_const
  have hf_bdd : ∀ x, ∀ᵐ y ∂(ν θ x), |f_act (x, y)| ≤ 1 := fun x ↦ ae_of_all _ fun _ ↦ by
    dsimp only [f_act]; split_ifs <;> norm_num
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_exp_neg_const_mul_rpow (c := 3 / 32) (p := 1 / 4) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_rpow_le_rpow (p := 1 / 8) (q := 1 / 4) (C := 4 * c_hi) (by norm_num),
    eventually_rpow_le_rpow (p := 0) (q := 1 / 4) (C := 4 * (c_hi + 1)) (by norm_num)] with
    n hn h_8 h_0
  have hn_pos : (0 : ℝ) < n := by positivity
  let πn := glrPolicy ν q w hw η₀ ζ₁ n; let R₀ := Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))
  have hact_ctrl : ∀ k a, ∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k a).real {x} *
      (if x ≠ 0 then (1 : ℝ) else 0) ≤ c_hi / Real.sqrt n := fun k a ↦ by
    rw [Policy.effectiveCtrl_dummyPolicy, (IsMLControlPolicy_def _ _ _).mp
      (glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n)]
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [glrArmDist_nonnull_sum_eq_alpha q w (hw _) η₀ n]; exact (hα_bd n _ hn).2
  have hE₀_bd : ∀ k (ω : ℕ → StepCoord K 𝒴 𝒵), -(∑ x : Fin (K + 1),
      (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} * ∫ y, f_act (x, y) ∂(ν θ x)) ≤
      c_hi / Real.sqrt n := fun k ω ↦ by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun x _ ↦ by
      dsimp only [f_act]; by_cases hx : x = 0 <;> simp [hx]).trans_le (hact_ctrl k (aliceHist k ω))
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
  let δ₂ := (1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ); let v₂ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hfr := gatedStep_freedman_ge_le πn.dummyPolicy (ν θ) (q θ) f_act hf_meas zero_le_one hf_bdd
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) R₀
    (S := {ω | (n : ℝ) ^ (1 / 4 : ℝ) ≤
      ∑ k ∈ Finset.range R₀, if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0})
    (v := v₂) (δ := δ₂) (by positivity) (Real.rpow_pos_of_pos hn_pos _) (fun ω ↦ by
      simp_rw [one_mul, show ∀ x, ∫ y, f_act (x, y) ^ 2 ∂(ν θ x) = if x ≠ 0 then 1 else 0 from
        fun x ↦ by dsimp only [f_act]; by_cases hx : x = 0 <;> simp [hx]]
      exact ((Finset.sum_le_sum fun k _ ↦ hact_ctrl k (aliceHist k ω)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans
        (hsum_ub.trans (mul_le_of_le_one_left (by positivity) (by norm_num))))
    (ae_of_all _ fun ω (hω : (n : ℝ) ^ (1 / 4 : ℝ) ≤ _) ↦ by
      have hterm : ∑ k ∈ Finset.range R₀, (1 : ℝ) * ((∑ x : Fin (K + 1),
          (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, f_act (x, y) ∂(ν θ x)) - f_act ((ω (k + 1)).1, (ω (k + 1)).2.1)) =
          (∑ k ∈ Finset.range R₀, if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) -
            ∑ k ∈ Finset.range R₀, -(∑ x : Fin (K + 1),
              (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
                ∫ y, f_act (x, y) ∂(ν θ x)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [f_act]; by_cases hx : (ω (k + 1)).1 = 0 <;> simp [hx]; ring
      have hEsum := ((Finset.sum_le_sum fun k _ ↦ hE₀_bd k ω).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans hsum_ub
      rw [hterm]; dsimp only [δ₂]; linarith)
  refine hfr.trans (Real.exp_le_exp.mpr ?_)
  have hr_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)
  have hsq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := sq _
  dsimp only [v₂, δ₂]; rw [mul_pow, hsq]
  linarith [show -(((1 / 2 : ℝ) ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)))) /
    (2 * ((n : ℝ) ^ (1 / 4 : ℝ) + 2 * 1 * (1 / 2 * (n : ℝ) ^ (1 / 4 : ℝ)) / 3)) =
    -(3 / 32) * (n : ℝ) ^ (1 / 4 : ℝ) by field_simp [hr_pos.ne']; ring]

private lemma glrPolicy_llrTail_tendsto [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (hK : 1 ≤ K) (ν : Θ → Fin (K + 1) → Measure 𝒴) (q : Θ → Fin (K + 1) → Measure 𝒵)
    [∀ θ x, IsProbabilityMeasure (ν θ x)] [∀ θ x, IsProbabilityMeasure (q θ x)]
    (hkl_fin : ∀ θ₁ θ₂ x, klDiv (ν θ₁ x) (ν θ₂ x) ≠ ∞)
    (hkl_null : ∀ θ₁ θ₂, klDiv (ν θ₁ 0) (ν θ₂ 0) = 0)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_bdd : ∀ θ₁ θ₂ x, ∀ᵐ y ∂(ν θ₁ x), |llr (ν θ₁ x) (ν θ₂ x) y| ≤ M)
    (hχ : ∀ θ x, x ≠ 0 → chiSqDiv (q θ x) (q θ 0) ≠ ∞)
    (hno : ∀ θ, ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w (q θ) = q θ 0)
    (w : Θ → Fin (K + 1) → ℝ≥0) (hw : ∀ θ, IsNonNullWeights (w θ))
    {η₀ ζ₁ : ℝ} (hη₀ : 0 < η₀) (hζ₁ : 0 < ζ₁) (θ θ' : Θ) :
    Tendsto (fun n : ℕ ↦ (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy (ν θ) (q θ)).real
      {ω | pathLLR ν θ θ' (n - 1) (aliceHist (n - 1) ω) <
          glrThreshold ν q w η₀ ζ₁ n θ θ' ∧
        (∀ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) → mlEst ν r (aliceHist r ω) = θ) ∧
        (∑ k ∈ Finset.range (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))),
          if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (1 / 4 : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨c_lo, c_hi, _, hc_lo, hc_hi, _, _, hα_bd, _⟩ := glrAlpha_bounds hK q hχ hno w hw hη₀
  let K_kl := klMixRate ν θ θ' (w θ)
  let c_δ := c_lo * ζ₁ / 2; let c_v := c_hi * M ^ 2 + 1
  let c_exp := c_δ ^ 2 / (2 * (c_v + 2 * M * c_δ / 3))
  have hc_δ_pos : 0 < c_δ := by positivity
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_exp_neg_const_mul_rpow (by positivity : 0 < c_exp) (by norm_num : (0 : ℝ) < 1 / 2))
  let C_err := 3 * (2 * c_hi * K_kl + M + 1)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_rpow_le_rpow (p := 5 / 8) (q := 1) (C := 4) (by norm_num),
    eventually_rpow_le_rpow (p := 1 / 8) (q := 1 / 2) (C := C_err / c_δ) (by norm_num),
    eventually_rpow_le_rpow (p := 1 / 4) (q := 1 / 2) (C := C_err / c_δ) (by norm_num),
    eventually_rpow_le_rpow (p := 0) (q := 1 / 2) (C := C_err / c_δ) (by norm_num)] with
    n hn h_58 h_18 h_14 h_0
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let m := n - 1; let R₀ := Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))
  have hR₀_le : (R₀ : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hR₀_lt : R₀ + 1 ≤ n := by
    rw [Real.rpow_one] at h_58
    have h1 := Real.one_le_rpow
      (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 5 / 8)
    exact_mod_cast (by linarith : (R₀ : ℝ) + 1 ≤ (n : ℝ))
  let πn := glrPolicy ν q w hw η₀ ζ₁ n; let μ := trajLaw πn.dummyPolicy (ν θ) (q θ)
  let gate : (k : ℕ) → (Iic k → Fin (K + 1) × 𝒴) → ℝ := fun k h ↦ by
    classical exact if R₀ ≤ k ∧ mlEst ν k h = θ then 1 else 0
  have hg_meas : ∀ k, Measurable (gate k) := fun k ↦ by
    classical
    dsimp only [gate]
    by_cases h1 : R₀ ≤ k
    · simpa [h1] using
        Measurable.ite (measurableSet_mlEst_eq ν k θ) measurable_const measurable_const
    · simp [h1, measurable_const]
  have hnull_ae :
      ∀ᵐ ω ∂μ, ∀ i : ℕ, (ω i).1 = 0 → stepLLR ν θ θ' ((ω i).1, (ω i).2.1) = 0 :=
    (trajLaw_ae_step_y πn.dummyPolicy (ν θ) (q θ) (fun x y ↦ x = 0 → llr (ν θ 0) (ν θ' 0) y = 0)
      (fun x ↦ by
        by_cases hx : x = 0
        · simpa [hx] using measurableSet_eq_fun (measurable_llr _ _) measurable_const
        · simp [hx])
      (fun x ↦ by
        by_cases hx : x = 0
        · subst hx; rw [klDiv_eq_zero_iff.mp (hkl_null θ θ')]
          exact (llr_self (ν θ' 0)).mono fun _ hy _ ↦ hy
        · exact ae_of_all _ fun _ h0 ↦ absurd h0 hx)).mono fun ω hω i hi ↦ by
      rw [stepLLR_def, hi]; exact hω i hi
  have hL_bdd_ae : ∀ᵐ ω ∂μ, ∀ i : ℕ, |stepLLR ν θ θ' ((ω i).1, (ω i).2.1)| ≤ M :=
    (trajLaw_ae_step_y πn.dummyPolicy (ν θ) (q θ) (fun x y ↦ |llr (ν θ x) (ν θ' x) y| ≤ M)
      (fun _ ↦ measurableSet_le (continuous_abs.measurable.comp (measurable_llr _ _))
        measurable_const)
      (hM_bdd θ θ')).mono fun ω hω i ↦ by rw [stepLLR_def]; exact hω i
  have h0_int : ∫ y, stepLLR ν θ θ' (0, y) ∂(ν θ 0) = 0 := by
    simp_rw [stepLLR_def]
    rw [klDiv_eq_zero_iff.mp (hkl_null θ θ'), integral_congr_ae (llr_self (ν θ' 0))]; simp
  have h0_sq : ∫ y, stepLLR ν θ θ' (0, y) ^ 2 ∂(ν θ 0) = 0 := by
    simp_rw [stepLLR_def]; rw [klDiv_eq_zero_iff.mp (hkl_null θ θ')]
    rw [integral_congr_ae ((llr_self (ν θ' 0)).mono fun y hy ↦
      show (llr (ν θ' 0) (ν θ' 0) y) ^ 2 = 0 by simp [hy])]; simp
  have hE₀_θ : ∀ k h, mlEst ν k h = θ → ∑ x : Fin (K + 1),
      (πn.dummyPolicy.effectiveCtrl k h).real {x} * ∫ y, stepLLR ν θ θ' (x, y) ∂(ν θ x) =
      (glrAlpha q w η₀ n θ : ℝ) * K_kl := fun k h hest ↦ by
    rw [Policy.effectiveCtrl_dummyPolicy, (IsMLControlPolicy_def _ _ _).mp
      (glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n), hest,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ≠ 0),
      show Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} from by ext x; simp,
      Finset.sum_singleton, h0_int, mul_zero, add_zero]
    dsimp only [K_kl]; rw [klMixRate_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by
      simp_rw [stepLLR_def]
      rw [glrArmDist_real_singleton_ne q w η₀ n θ (Finset.mem_filter.mp hx).2,
        ← (toReal_klDiv_eq_integral_llr_and_le (hkl_fin θ θ' x) (hM_bdd θ θ' x)).2.1]; ring
  have hsq_le : ∀ x, ∫ y, stepLLR ν θ θ' (x, y) ^ 2 ∂(ν θ x) ≤ M ^ 2 := fun x ↦ by
    have h2 : ∀ᵐ y ∂(ν θ x), stepLLR ν θ θ' (x, y) ^ 2 ≤ M ^ 2 :=
      (hM_bdd θ θ' x).mono fun y hy ↦ by
        rw [stepLLR_def, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (llr (ν θ x) (ν θ' x) y)]) hy
    have hint2 : Integrable (fun y ↦ stepLLR ν θ θ' (x, y) ^ 2) (ν θ x) :=
      Integrable.of_bound (by
        simpa [stepLLR_def] using
          ((measurable_llr (ν θ x) (ν θ' x)).pow_const 2).aestronglyMeasurable)
        (M ^ 2) (h2.mono fun y hy ↦ by
          simpa [Real.norm_of_nonneg (sq_nonneg _)] using hy)
    exact (integral_mono_ae hint2 (integrable_const (M ^ 2)) h2).trans_eq (by simp)
  let δ₃ := c_δ * Real.sqrt n; let v₃ := c_v * Real.sqrt n
  have hfr := gatedStep_freedman_ge_le πn.dummyPolicy (ν θ) (q θ) (stepLLR ν θ θ')
    (measurable_stepLLR ν θ θ') hM_pos.le (hM_bdd θ θ') gate hg_meas
    (fun k h ↦ by dsimp only [gate]; split_ifs <;> norm_num) m
    (S := {ω | pathLLR ν θ θ' m (aliceHist m ω) < glrThreshold ν q w η₀ ζ₁ n θ θ' ∧
      (∀ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) → mlEst ν r (aliceHist r ω) = θ) ∧
      (∑ k ∈ Finset.range R₀, if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (1 / 4 : ℝ)})
    (v := v₃) (δ := δ₃) (by positivity) (by positivity) (fun ω ↦ by
      have hterm : ∀ k ∈ Finset.range m, gate k (aliceHist k ω) * ∑ x : Fin (K + 1),
          (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, stepLLR ν θ θ' (x, y) ^ 2 ∂(ν θ x) ≤ (c_hi / Real.sqrt n) * M ^ 2 := fun k _ ↦ by
        have hstep_sq : ∑ x : Fin (K + 1),
            (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
              ∫ y, stepLLR ν θ θ' (x, y) ^ 2 ∂(ν θ x) ≤ (c_hi / Real.sqrt n) * M ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ≠ 0),
            show Finset.univ.filter (fun x : Fin (K + 1) ↦ ¬ x ≠ 0) = {0} from by ext x; simp,
            Finset.sum_singleton, h0_sq, mul_zero, add_zero, Policy.effectiveCtrl_dummyPolicy,
            (IsMLControlPolicy_def _ _ _).mp (glrPolicy_isMLControlPolicy ν q w hw η₀ ζ₁ n)]
          exact (Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hsq_le x) measureReal_nonneg).trans
              (by rw [← Finset.sum_mul, glrArmDist_nonnull_sum_eq_alpha q w (hw _) η₀ n]
                  exact mul_le_mul_of_nonneg_right (hα_bd n _ hn1).2 (sq_nonneg M))
        dsimp only [gate]; split_ifs; exacts [by simpa using hstep_sq, by rw [zero_mul]; positivity]
      calc ∑ k ∈ Finset.range m, gate k (aliceHist k ω) * _
          ≤ (m : ℝ) * ((c_hi / Real.sqrt n) * M ^ 2) := (Finset.sum_le_sum hterm).trans_eq
              (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        _ ≤ (n : ℝ) * ((c_hi / Real.sqrt n) * M ^ 2) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.sub_le n 1) (by positivity)
        _ = (c_hi * M ^ 2) * Real.sqrt n := by
              rw [show (n : ℝ) * ((c_hi / Real.sqrt n) * M ^ 2) =
                (c_hi * M ^ 2) * ((n : ℝ) / Real.sqrt n) by ring]
              congr 1
              rw [div_eq_iff hsn_pos.ne', Real.mul_self_sqrt hn_pos.le]
        _ ≤ v₃ := by dsimp [v₃, c_v]; nlinarith [hsn_pos])
    ((hnull_ae.and hL_bdd_ae).mono fun ω ⟨hnull, hLb⟩ ⟨hlt, hml, hact⟩ ↦ by
      have hg_eq : ∀ k ∈ Finset.range m, gate k (aliceHist k ω) = if R₀ ≤ k then 1 else 0 :=
        fun k _ ↦ by
          dsimp only [gate]; split_ifs with h1 h2 h2
          · rfl
          · exact absurd h1.1 h2
          · exact absurd (hml k ((show (5 / 8 : ℝ) = 1 / 2 + 1 / 8 by norm_num) ▸
              (Nat.le_ceil _).trans (by exact_mod_cast h2))) fun h ↦ h1 ⟨h2, h⟩
          · rfl
      have hpart (f : ℕ → ℝ) : (∑ k ∈ Finset.range m, if R₀ ≤ k then f k else 0) =
          (∑ k ∈ Finset.range m, f k) - ∑ k ∈ Finset.range R₀, f k := by
        have hsub := Finset.sum_sdiff (Finset.range_mono (by omega : R₀ ≤ m)) (f := f)
        have hs1 : ∑ k ∈ Finset.range m \ Finset.range R₀, f k =
            ∑ k ∈ Finset.range m, if R₀ ≤ k then f k else 0 := by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr
            (by ext k; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]; omega)
            fun _ _ ↦ rfl
        linarith [hsub, hs1]
      have h1 : ∑ k ∈ Finset.range m, gate k (aliceHist k ω) *
          (∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, stepLLR ν θ θ' (x, y) ∂(ν θ x)) =
          ((n : ℝ) - ((R₀ + 1 : ℕ) : ℝ)) * ((glrAlpha q w η₀ n θ : ℝ) * K_kl) := by
        have hcg : ∀ k ∈ Finset.range m, gate k (aliceHist k ω) *
            (∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
              ∫ y, stepLLR ν θ θ' (x, y) ∂(ν θ x)) =
            if R₀ ≤ k then (glrAlpha q w η₀ n θ : ℝ) * K_kl else 0 := fun k hk ↦ by
          rw [hg_eq k hk]; split_ifs with hRk
          · rw [one_mul, hE₀_θ k _ (hml k ((show (5 / 8 : ℝ) = 1 / 2 + 1 / 8 by norm_num) ▸
              (Nat.le_ceil _).trans (by exact_mod_cast hRk)))]
          · rw [zero_mul]
        rw [Finset.sum_congr rfl hcg, hpart, Finset.sum_const, Finset.sum_const,
          Finset.card_range, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← sub_mul]
        congr 1; dsimp only [m]; rw [Nat.cast_sub hn1]; push_cast; ring
      have h2 : ∑ k ∈ Finset.range m, gate k (aliceHist k ω) *
          stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) =
          pathLLR ν θ θ' m (aliceHist m ω) - stepLLR ν θ θ' ((ω 0).1, (ω 0).2.1) -
            ∑ k ∈ Finset.range R₀, stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) := by
        have hcg2 : ∀ k ∈ Finset.range m, gate k (aliceHist k ω) *
            stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) =
            if R₀ ≤ k then stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) else 0 :=
          fun k hk ↦ by rw [hg_eq k hk]; split_ifs <;> simp
        rw [Finset.sum_congr rfl hcg2, hpart, pathLLR_eq_step_add_sum]; ring
      have hsum_gate : ∑ k ∈ Finset.range m, gate k (aliceHist k ω) *
          ((∑ x : Fin (K + 1), (πn.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {x} *
            ∫ y, stepLLR ν θ θ' (x, y) ∂(ν θ x)) -
              stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1)) =
          ((n : ℝ) - ((R₀ + 1 : ℕ) : ℝ)) * ((glrAlpha q w η₀ n θ : ℝ) * K_kl) -
            pathLLR ν θ θ' m (aliceHist m ω) + stepLLR ν θ θ' ((ω 0).1, (ω 0).2.1) +
            ∑ k ∈ Finset.range R₀, stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]; ring
      have hL0 : -M ≤ stepLLR ν θ θ' ((ω 0).1, (ω 0).2.1) := (abs_le.mp (hLb 0)).1
      have hLR₀ : -M * (n : ℝ) ^ (1 / 4 : ℝ) ≤
          ∑ k ∈ Finset.range R₀, stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) := by
        have hpt : ∀ k ∈ Finset.range R₀,
            -M * (if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) ≤
              stepLLR ν θ θ' ((ω (k + 1)).1, (ω (k + 1)).2.1) := fun k _ ↦ by
          by_cases hx : (ω (k + 1)).1 = 0
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd hx h, mul_zero]
            exact le_of_eq (hnull (k + 1) hx).symm
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, mul_one]
            exact (abs_le.mp (hLb (k + 1))).1
        calc -M * (n : ℝ) ^ (1 / 4 : ℝ) ≤ -M * ∑ k ∈ Finset.range R₀,
              if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0 := by nlinarith [hM_pos]
          _ = ∑ k ∈ Finset.range R₀, -M * (if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) :=
              Finset.mul_sum _ _ _
          _ ≤ _ := Finset.sum_le_sum hpt
      have hdiv : (n : ℝ) ^ (5 / 8 : ℝ) / Real.sqrt n = (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]; norm_num
      have h1sn : 1 / Real.sqrt n ≤ 1 := div_le_one_of_le₀
        (by simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)) (by positivity)
      have hK_nn : 0 ≤ K_kl := klMixRate_nonneg ν θ θ' (w θ)
      have hR₀_term : ((R₀ + 1 : ℕ) : ℝ) * ((glrAlpha q w η₀ n θ : ℝ) * K_kl) ≤
          c_hi * K_kl * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * c_hi * K_kl := by
        calc ((R₀ + 1 : ℕ) : ℝ) * ((glrAlpha q w η₀ n θ : ℝ) * K_kl)
            ≤ ((n : ℝ) ^ (5 / 8 : ℝ) + 2) * ((c_hi / Real.sqrt n) * K_kl) := by
              push_cast; exact mul_le_mul (by linarith)
                (mul_le_mul_of_nonneg_right (hα_bd n θ hn1).2 hK_nn)
                (by positivity) (by positivity)
          _ = c_hi * K_kl * ((n : ℝ) ^ (5 / 8 : ℝ) / Real.sqrt n) +
                2 * c_hi * K_kl * (1 / Real.sqrt n) := by ring
          _ ≤ c_hi * K_kl * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * c_hi * K_kl * 1 := by rw [hdiv]; gcongr
          _ = c_hi * K_kl * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * c_hi * K_kl := by ring
      have hgap : c_lo * ζ₁ * Real.sqrt n ≤ (n : ℝ) * (glrAlpha q w η₀ n θ : ℝ) * ζ₁ := by
        have h1 := mul_le_mul_of_nonneg_left (hα_bd n θ hn1).1 hn_pos.le
        have h2 : (n : ℝ) * (c_lo / Real.sqrt n) = c_lo * Real.sqrt n := by
          field_simp [hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
        rw [h2] at h1; exact (mul_le_mul_of_nonneg_right h1 hζ₁.le).trans_eq' (by ring)
      rw [Real.rpow_zero, mul_one] at h_0
      rw [(Real.sqrt_eq_rpow n).symm] at h_18 h_14 h_0
      have hC1 : c_hi * K_kl ≤ C_err / 3 := by dsimp [C_err]; linarith [mul_nonneg hc_hi.le hK_nn]
      have hC2 : M ≤ C_err / 3 := by dsimp [C_err]; linarith [mul_nonneg hc_hi.le hK_nn]
      have he1 : c_hi * K_kl * (n : ℝ) ^ (1 / 8 : ℝ) ≤ (c_δ / 3) * Real.sqrt n := by
        have hmul := (div_le_iff₀ hc_δ_pos).mp ((show C_err * (n : ℝ) ^ (1 / 8 : ℝ) / c_δ =
          (C_err / c_δ) * (n : ℝ) ^ (1 / 8 : ℝ) by ring).trans_le h_18)
        linarith [mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hn_pos.le (1 / 8 : ℝ))]
      have he2 : M * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (c_δ / 3) * Real.sqrt n := by
        have hmul := (div_le_iff₀ hc_δ_pos).mp ((show C_err * (n : ℝ) ^ (1 / 4 : ℝ) / c_δ =
          (C_err / c_δ) * (n : ℝ) ^ (1 / 4 : ℝ) by ring).trans_le h_14)
        linarith [mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ))]
      have he3 : 2 * c_hi * K_kl + M ≤ (c_δ / 3) * Real.sqrt n := by
        have hmul := (div_le_iff₀ hc_δ_pos).mp h_0
        dsimp [C_err] at hmul; linarith
      have htot : (n : ℝ) * (glrAlpha q w η₀ n θ : ℝ) * K_kl - pathLLR ν θ θ' m (aliceHist m ω) >
          (n : ℝ) * (glrAlpha q w η₀ n θ : ℝ) * ζ₁ := by
        rw [glrThreshold_def] at hlt; linarith
      have hl1 : c_lo * ζ₁ * Real.sqrt n - ((c_δ / 3) * Real.sqrt n + (c_δ / 3) * Real.sqrt n +
          (c_δ / 3) * Real.sqrt n) = δ₃ := by dsimp [δ₃, c_δ]; ring
      rw [hsum_gate, sub_mul]; linarith)
  refine hfr.trans (Real.exp_le_exp.mpr ?_)
  have hsq : (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hr2 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)
  have hden_pos : 0 < 2 * (c_v + 2 * M * c_δ / 3) := by positivity
  dsimp only [v₃, δ₃, c_exp]; rw [mul_pow, Real.sq_sqrt hn_pos.le, Real.sqrt_eq_rpow]
  calc -(c_δ ^ 2 * (n : ℝ)) / (2 * (c_v * (n : ℝ) ^ (1 / 2 : ℝ) +
        2 * M * (c_δ * (n : ℝ) ^ (1 / 2 : ℝ)) / 3))
      = -(c_δ ^ 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) /
          (2 * (c_v + 2 * M * c_δ / 3) * (n : ℝ) ^ (1 / 2 : ℝ)) := by rw [← hsq]; ring
    _ = -(c_δ ^ 2 / (2 * (c_v + 2 * M * c_δ / 3))) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        field_simp [hr2.ne', hden_pos.ne']
    _ ≤ _ := le_rfl

/-- Time-budget admissibility `(127)` for `glrPolicy` when `0 < ζ₁ < klMixRate ν θ θ' (w θ)`. -/
theorem glrPolicy_timeBudgetOk [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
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
    timeBudgetOk (glrPolicy ν q w hw η₀ ζ₁) ν q := by
  classical
  rw [timeBudgetOk_def]; intro θ
  let alt := Finset.univ.filter (fun θ' ↦ θ' ≠ θ)
  let tML : ℕ → ℝ := fun n ↦ (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy (ν θ) (q θ)).real
    {ω | ∃ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ}
  let tAct : ℕ → ℝ := fun n ↦ (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy (ν θ) (q θ)).real
    {ω | (n : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.range (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))),
      if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0}
  let tLLR : Θ → ℕ → ℝ := fun θ' n ↦
    (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy (ν θ) (q θ)).real
      {ω | pathLLR ν θ θ' (n - 1) (aliceHist (n - 1) ω) < glrThreshold ν q w η₀ ζ₁ n θ θ' ∧
        (∀ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) → mlEst ν r (aliceHist r ω) = θ) ∧
        (∑ k ∈ Finset.range (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))),
          if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (1 / 4 : ℝ)}
  have hlim_ml : Tendsto tML atTop (𝓝 0) :=
    (glrPolicy_mlWrong_tendsto hK hΘ ν q hkl_fin hdist hM_pos hM_bdd hχ hno w hw hw_pos hη₀
      ζ₁ θ 0).congr fun n ↦ by simp [tML]
  have hlim_act : Tendsto tAct atTop (𝓝 0) :=
    (glrPolicy_activeCount_tendsto hK ν q hχ hno w hw hη₀ ζ₁ θ).congr fun n ↦ by rfl
  have hlim_llr : ∀ θ' ∈ alt, Tendsto (tLLR θ') atTop (𝓝 0) := fun θ' _ ↦
    glrPolicy_llrTail_tendsto hK ν q hkl_fin hkl_null hM_pos hM_bdd hχ hno w hw hη₀ hζ₁ θ θ'
  have hlim_sum : Tendsto (fun n ↦ (alt.card : ℝ) * (tML n + tAct n) + ∑ θ' ∈ alt, tLLR θ' n)
      atTop (𝓝 0) := by
    have h0 : (alt.card : ℝ) * (0 + 0) + ∑ _ ∈ alt, (0 : ℝ) = 0 := by simp
    rw [← h0]
    exact ((hlim_ml.add hlim_act).const_mul (alt.card : ℝ)).add (tendsto_finsetSum alt hlim_llr)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_sum
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let πn := glrPolicy ν q w hw η₀ ζ₁ n; let m := n - 1
  let B₀ : Set (Iic m → StepCoord K 𝒴 𝒵) := {h | πn.hasStopped m (alicePrefix m h) = false}
  have hB₀_meas : MeasurableSet B₀ :=
    ((πn.measurable_hasStopped m).comp (measurable_alicePrefix m)) (measurableSet_singleton false)
  have hev_eq : {ω : ℕ → StepCoord K 𝒴 𝒵 | (n : WithTop ℕ) < πn.stopTime ω} =
      frestrictLe m ⁻¹' B₀ := by
    ext ω; change ((n : WithTop ℕ) < πn.stopTime ω) ↔ πn.hasStopped m (aliceHist m ω) = false
    rw [πn.stopTime_gt_iff, ← Nat.sub_add_cancel hn, Nat.cast_add, Nat.cast_one,
      show ((m : WithTop ℕ) + 1 ≤ πn.stopIdx ω) ↔ ¬ (πn.stopIdx ω ≤ m) from by
        cases hidx : πn.stopIdx ω with
        | top => simp
        | coe r =>
          change ((m : WithTop ℕ) + ((1 : ℕ) : WithTop ℕ) ≤ (r : WithTop ℕ)) ↔
            ¬ ((r : WithTop ℕ) ≤ (m : WithTop ℕ))
          rw [← Nat.cast_add, Nat.cast_le, Nat.cast_le]; omega,
      πn.stopIdx_le_iff_hasStopped, Bool.not_eq_true]
  have hB₀_sub_stop : frestrictLe m ⁻¹' B₀ ⊆
      ⋃ θ' ∈ alt, {ω | pathLLR ν θ θ' m (aliceHist m ω) < glrThreshold ν q w η₀ ζ₁ n θ θ'} := by
    intro ω hω
    obtain ⟨θ', hθ'ne, hlt⟩ := (glrPolicy_stopRule_false_iff _ _ _ _ _ _ _ _ _).mp
      (stopRule_false_of_hasStopped_false πn hω) θ
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ θ', hθ'ne⟩) hlt
  have hterm_le : ∀ θ' ∈ alt, (trajLaw πn.dummyPolicy (ν θ) (q θ)).real
      {ω | pathLLR ν θ θ' m (aliceHist m ω) < glrThreshold ν q w η₀ ζ₁ n θ θ'} ≤
      tML n + tAct n + tLLR θ' n := fun θ' _ ↦ by
    let EML := {ω : ℕ → StepCoord K 𝒴 𝒵 |
      ∃ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ}
    let EAct := {ω : ℕ → StepCoord K 𝒴 𝒵 |
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.range (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))),
        if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0}
    let ELLR := {ω : ℕ → StepCoord K 𝒴 𝒵 |
      pathLLR ν θ θ' m (aliceHist m ω) < glrThreshold ν q w η₀ ζ₁ n θ θ' ∧
        (∀ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) → mlEst ν r (aliceHist r ω) = θ) ∧
        (∑ k ∈ Finset.range (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))),
          if (ω (k + 1)).1 ≠ 0 then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (1 / 4 : ℝ)}
    have hsub : {ω : ℕ → StepCoord K 𝒴 𝒵 |
        pathLLR ν θ θ' m (aliceHist m ω) < glrThreshold ν q w η₀ ζ₁ n θ θ'} ⊆
        (EML ∪ EAct) ∪ ELLR := fun ω hω ↦ by
      by_cases h1 : ω ∈ EML
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ω ∈ EAct
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨hω, fun r hr ↦ by by_contra hne; exact h1 ⟨r, hr, hne⟩, le_of_not_ge h2⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le (EML ∪ EAct) ELLR).trans
      ((add_le_add_left (measureReal_union_le EML EAct) _).trans_eq (by ring)))
  rw [hev_eq, Measure.real_def, trajLaw_eq_dummyPolicy_of_le_stopIdx πn (ν θ) (q θ) hB₀_meas
    (hasStopped_false_subset_notStoppedBefore πn m), ← Measure.real_def]
  refine ((measureReal_mono hB₀_sub_stop (measure_ne_top _ _)).trans
    (MeasureTheory.measureReal_biUnion_finset_le alt _)).trans
    ((Finset.sum_le_sum hterm_le).trans_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring

private lemma zLaw_one_dirac_zero {Dec : Type*} [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    (hinit : π.initCtrl = Measure.dirac 0) :
    zLaw π ν q 1 = nullProdZ (q 0) 1 := by
  refine (Measure.pi_eq (μ := fun _ : Fin 1 ↦ q 0) fun s hs ↦ ?_).symm
  have hmeas_eval : Measurable (fun h : Iic 0 → StepCoord K 𝒴 𝒵 ↦
      (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
  have hmZ : Measurable fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2 := measurable_snd.comp measurable_snd
  have hbox : (zLaw π ν q 1) (Set.univ.pi s) =
      ((initStepMeasure π ν q).map (fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2)) (s 0) := by
    rw [zLaw_def, Measure.map_apply (measurable_zProj 1) (MeasurableSet.univ_pi hs),
      Measure.map_apply hmZ (hs 0)]
    have hpre : zProj 1 ⁻¹' Set.univ.pi s = frestrictLe 0 ⁻¹' ((fun h : Iic 0 → StepCoord K 𝒴 𝒵 ↦
        (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).2.2) ⁻¹' s 0) := by
      ext ω; simp [zProj_def, Fin.forall_fin_one]
    rw [hpre, ← Measure.map_apply (measurable_frestrictLe 0) (hmeas_eval (hs 0)),
      trajLaw_map_frestrictLe_zero,
      Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable (hmeas_eval (hs 0))]; rfl
  have hz_init : (initStepMeasure π ν q).map (fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) = q 0 := by
    ext t ht
    rw [initStepMeasure_def, Measure.map_apply hmZ ht, Measure.compProd_apply (hmZ ht), hinit,
      lintegral_dirac]
    have hpre : Prod.mk (0 : Fin (K + 1)) ⁻¹'
        ((fun p : StepCoord K 𝒴 𝒵 ↦ p.2.2) ⁻¹' t) = Prod.snd ⁻¹' t := rfl
    rw [hpre, obsKernel_apply, Measure.prod_apply (measurable_snd ht)]
    simp [show ∀ x : 𝒴, Prod.mk x ⁻¹' (Prod.snd ⁻¹' t) = t from fun _ ↦ rfl]
  rw [hbox, hz_init, Fin.prod_univ_one]

/-- Covertness constraint `(134)` for `glrPolicy`: when `0 < η₀ ≤ η`, the KL divergence to the
null product `(q θ 0)^{⊗ n}` has `limsup ≤ ENNReal.ofReal η`. -/
theorem glrPolicy_covertnessP1 [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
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
    (hw_pos : ∀ θ x, x ≠ 0 → 0 < w θ x) {η₀ η : ℝ} (hη₀ : 0 < η₀) (hη : η₀ ≤ η) (ζ₁ : ℝ) :
    covertnessP1 (glrPolicy ν q w hw η₀ ζ₁) ν q η := by
  classical
  rw [covertnessP1_def]; intro θ
  obtain ⟨_, c_hi, _, _, hc_hi, hc_χ_pos, hc_χ_le, hα_bd, hα_eq⟩ :=
    glrAlpha_bounds hK q hχ hno w hw hη₀
  let χ_max := Finset.univ.sup' Finset.univ_nonempty
    fun θ' ↦ (chiSqDiv (nonNullMix (w θ') (q θ)) (q θ 0)).toReal
  have hχ_fin : ∀ θ' : Θ, chiSqDiv (nonNullMix (w θ') (q θ)) (q θ 0) ≠ ∞ :=
    fun θ' ↦ chiSqDiv_nonNullMix_ne_top (hχ θ) (w θ')
  have hχ_max_nn : 0 ≤ χ_max := le_trans ENNReal.toReal_nonneg (Finset.le_sup' (fun θ' ↦
    (chiSqDiv (nonNullMix (w θ') (q θ)) (q θ 0)).toReal) (Finset.mem_univ θ))
  let C_kl := c_hi ^ 2 * χ_max
  let c_rem := c_hi ^ 3 * (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal
  let o1 : ℕ → ℝ := fun n ↦
    (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ)) : ℝ) * (C_kl / n) +
      (C_kl + 1) * (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy (ν θ) (q θ)).real
        {ω | ∃ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ} +
      c_rem / Real.sqrt n
  have ho1_lim : Tendsto o1 atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ)) : ℝ) * (C_kl / n))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ C_kl * ((n : ℝ) ^ (-(3 / 8 : ℝ)) + (n : ℝ) ^ (-1 : ℝ)))
          atTop (𝓝 0) := by
        simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
          tendsto_natCast_atTop_atTop).add ((tendsto_rpow_neg_atTop
            (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop)).const_mul C_kl
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h0
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hp58 : (n : ℝ) ^ (5 / 8 : ℝ) / n = (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      calc (Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ)) : ℝ) * (C_kl / n)
          ≤ ((n : ℝ) ^ (5 / 8 : ℝ) + 1) * (C_kl / n) :=
            mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)
        _ = C_kl * ((n : ℝ) ^ (-(3 / 8 : ℝ)) + (n : ℝ) ^ (-1 : ℝ)) := by
            rw [← hp58, Real.rpow_neg_one]; ring
    have h2 : Tendsto (fun n : ℕ ↦ (C_kl + 1) * (trajLaw (glrPolicy ν q w hw η₀ ζ₁ n).dummyPolicy
        (ν θ) (q θ)).real {ω | ∃ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) ∧
          mlEst ν r (aliceHist r ω) ≠ θ}) atTop (𝓝 0) := by
      simpa using (glrPolicy_mlWrong_tendsto hK hΘ ν q hkl_fin hdist hM_pos hM_bdd hχ hno w hw
        hw_pos hη₀ ζ₁ θ 0).const_mul (C_kl + 1)
    simpa [o1] using (h1.add h2).add (tendsto_const_div_sqrt c_rem)
  have hev_kl : ∀ᶠ n : ℕ in atTop,
      klDiv (zLaw (glrPolicy ν q w hw η₀ ζ₁ n) (ν θ) (q θ) n) (nullProdZ (q θ 0) n) ≤
        ENNReal.ofReal (η₀ + o1 n) := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hα_eq
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * c_hi) ^ 2)
    filter_upwards [eventually_ge_atTop (max 2 (max N₁ N₂))] with n hn
    have hn1 : 1 ≤ n := by omega
    have hnN₁ : N₁ ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
    have hnN₂ : N₂ ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsn_gt : 2 * c_hi < Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * c_hi)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hN₂ (by exact_mod_cast hnN₂))
    have hsn_pos : 0 < Real.sqrt n := lt_of_le_of_lt (by positivity) hsn_gt
    have hα_half : ∀ θ' : Θ, (glrAlpha q w η₀ n θ' : ℝ) ≤ 1 / 2 := fun θ' ↦
      (hα_bd n θ' hn1).2.trans ((div_le_iff₀ hsn_pos).mpr (by linarith))
    have hα_lt1 : ∀ θ' : Θ, glrAlpha q w η₀ n θ' < 1 :=
      fun θ' ↦ by exact_mod_cast (hα_half θ').trans_lt (by norm_num)
    have h1m_ge : ∀ θ' : Θ, (1 / 2 : ℝ) ≤ 1 - (glrAlpha q w η₀ n θ' : ℝ) :=
      fun θ' ↦ by linarith [hα_half θ']
    let πn := glrPolicy ν q w hw η₀ ζ₁ n; let R₀ := Nat.ceil ((n : ℝ) ^ (5 / 8 : ℝ))
    let p_ml := (trajLaw πn.dummyPolicy (ν θ) (q θ)).real
      {ω | ∃ r : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) ∧ mlEst ν r (aliceHist r ω) ≠ θ}
    let b_self := ((glrAlpha q w η₀ n θ : ℝ) ^ 2 / 2) *
        (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal +
      (glrAlpha q w η₀ n θ : ℝ) ^ 3 * (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal
    have hb_self_nn : 0 ≤ b_self := by positivity
    let B : (r : ℕ) → (Iic r → StepCoord K 𝒴 𝒵) → ℝ := fun r h ↦
      if πn.hasStopped r (alicePrefix r h) = true then 0
      else if mlEst ν r (alicePrefix r h) = θ then b_self else C_kl / n
    have hB_nn : ∀ r h, 0 ≤ B r h := fun r h ↦ by dsimp only [B]; split_ifs <;> positivity
    have hB_meas : ∀ r, Measurable (B r) := fun r ↦
      Measurable.ite ((πn.measurable_hasStopped r).comp (measurable_alicePrefix r)
        (measurableSet_singleton true)) measurable_const
        (Measurable.ite ((measurableSet_mlEst_eq ν r θ).preimage (measurable_alicePrefix r))
          measurable_const measurable_const)
    have hB_int : ∀ r, Integrable (B r) ((trajLaw πn (ν θ) (q θ)).map (frestrictLe r)) := fun r ↦
      Integrable.of_bound (hB_meas r).aestronglyMeasurable (max b_self (C_kl / n))
        (ae_of_all _ fun h ↦ by
          rw [Real.norm_of_nonneg (hB_nn r h)]; dsimp only [B]; split_ifs
          exacts [le_max_of_le_left hb_self_nn, le_max_left _ _, le_max_right _ _])
    have hB_bd : ∀ r (h : Iic r → StepCoord K 𝒴 𝒵),
        klDiv (∑ x : Fin (K + 1), ((πn.effectiveCtrl r (alicePrefix r h)) {x}).toNNReal • q θ x)
          (q θ 0) ≤ ENNReal.ofReal (B r h) := fun r h ↦ by
      dsimp only [B]; by_cases hst : πn.hasStopped r (alicePrefix r h) = true
      · simp only [hst, ↓reduceIte, ENNReal.ofReal_zero]
        have hsum_dirac : (∑ x : Fin (K + 1),
            ((πn.effectiveCtrl r (alicePrefix r h)) {x}).toNNReal • q θ x) = q θ 0 := by
          rw [πn.effectiveCtrl_apply_of_hasStopped hst, Finset.sum_eq_single (0 : Fin (K + 1))]
          · simp
          · intro x _ hx
            rw [Measure.dirac_apply' (0 : Fin (K + 1)) (measurableSet_singleton x),
              Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx.symm)]; simp
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        rw [hsum_dirac, klDiv_self]
      · have hstf := Bool.eq_false_iff.mpr hst
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hst,
          πn.effectiveCtrl_apply_of_not_hasStopped hstf, glrPolicy_ctrlStep]
        let theta_hat := mlEst ν r (alicePrefix r h)
        change klDiv (∑ x : Fin (K + 1), ((glrArmDist q w η₀ n theta_hat) {x}).toNNReal • q θ x)
          (q θ 0) ≤ ENNReal.ofReal (if theta_hat = θ then b_self else C_kl / n)
        rw [glrArmDist_zMix q w (hw theta_hat) η₀ n (q θ)]
        have : IsProbabilityMeasure (nonNullMix (w theta_hat) (q θ)) :=
          (hw theta_hat).isProbabilityMeasure (q θ)
        have hkl_toReal := toReal_klDiv_mix_le (hα_lt1 theta_hat) (hχ_fin theta_hat)
        rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (klDiv_mix_le (hα_lt1 theta_hat) (hχ_fin theta_hat)))]
        refine ENNReal.ofReal_le_ofReal ?_; split_ifs with hθ_eq
        · rw [hθ_eq] at hkl_toReal ⊢
          have hsub_eq : (glrAlpha q w η₀ n θ : ℝ) ^ 2 / (2 * (1 - (glrAlpha q w η₀ n θ : ℝ))) -
              (glrAlpha q w η₀ n θ : ℝ) ^ 2 / 2 =
              (glrAlpha q w η₀ n θ : ℝ) ^ 3 / (2 * (1 - (glrAlpha q w η₀ n θ : ℝ))) := by
            have hne : 1 - (glrAlpha q w η₀ n θ : ℝ) ≠ 0 := by linarith [h1m_ge θ]
            field_simp [hne]; ring
          have hle3 : (glrAlpha q w η₀ n θ : ℝ) ^ 3 / (2 * (1 - (glrAlpha q w η₀ n θ : ℝ))) ≤
              (glrAlpha q w η₀ n θ : ℝ) ^ 3 :=
            div_le_self (by positivity) (by linarith [h1m_ge θ])
          have hcoef : (glrAlpha q w η₀ n θ : ℝ) ^ 2 / (2 * (1 - (glrAlpha q w η₀ n θ : ℝ))) ≤
              (glrAlpha q w η₀ n θ : ℝ) ^ 2 / 2 + (glrAlpha q w η₀ n θ : ℝ) ^ 3 := by linarith
          exact hkl_toReal.trans ((mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg).trans_eq
            (by dsimp [b_self]; ring))
        · have hsq := (pow_le_pow_left₀ (glrAlpha q w η₀ n theta_hat).coe_nonneg
            (hα_bd n theta_hat hn1).2 2).trans_eq (by rw [div_pow, Real.sq_sqrt hn_pos.le])
          have h1 : (glrAlpha q w η₀ n theta_hat : ℝ) ^ 2 /
                (2 * (1 - (glrAlpha q w η₀ n theta_hat : ℝ))) ≤ c_hi ^ 2 / n :=
            (div_le_self (sq_nonneg _) (by linarith [h1m_ge theta_hat])).trans hsq
          have hχ_le := Finset.le_sup' (f := fun t ↦ (chiSqDiv (nonNullMix (w t) (q θ))
            (q θ 0)).toReal) (Finset.mem_univ theta_hat)
          exact hkl_toReal.trans ((mul_le_mul h1 hχ_le ENNReal.toReal_nonneg
            (by positivity)).trans_eq (by dsimp [C_kl]; ring))
    have hstep_int : ∀ r : ℕ, r < n - 1 →
        ∫ h, B r h ∂((trajLaw πn (ν θ) (q θ)).map (frestrictLe r)) ≤
          b_self + if r < R₀ then C_kl / n else (C_kl / n) * p_ml := fun r _ ↦ by
      let μr := (trajLaw πn (ν θ) (q θ)).map (frestrictLe r)
      by_cases hrR : r < R₀
      · simp only [hrR, ↓reduceIte]
        exact (integral_mono (hB_int r) (integrable_const (b_self + C_kl / n)) fun h ↦ by
          dsimp only [B]; split_ifs <;>
            linarith [hb_self_nn, show 0 ≤ C_kl / n by positivity]).trans_eq (by simp)
      · simp only [hrR, ↓reduceIte]
        have hr_pow : (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (r : ℝ) := by
          rw [show (1 / 2 + 1 / 8 : ℝ) = 5 / 8 by norm_num]
          exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_not_lt hrR)
        let S_bad : Set (Iic r → StepCoord K 𝒴 𝒵) :=
          {h | πn.hasStopped r (alicePrefix r h) = false ∧ mlEst ν r (alicePrefix r h) ≠ θ}
        have hS_bad_meas : MeasurableSet S_bad :=
          ((πn.measurable_hasStopped r).comp (measurable_alicePrefix r)
            (measurableSet_singleton false)).inter
            ((measurableSet_mlEst_eq ν r θ).preimage (measurable_alicePrefix r)).compl
        have hμr_bad : μr.real S_bad ≤ p_ml := by
          rw [Measure.real_def, Measure.map_apply (measurable_frestrictLe r) hS_bad_meas,
            trajLaw_eq_dummyPolicy_of_le_stopIdx πn (ν θ) (q θ) hS_bad_meas
              ((Set.sep_subset _ _).trans (hasStopped_false_subset_notStoppedBefore πn r))]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ ⟨r, hr_pow, hω.2⟩)
        let f_ub : (Iic r → StepCoord K 𝒴 𝒵) → ℝ :=
          fun h ↦ b_self + S_bad.indicator (fun _ ↦ C_kl / n) h
        have hpt : ∀ h, B r h ≤ f_ub h := fun h ↦ by
          dsimp only [B, f_ub]; split_ifs with h1 h2
          · rw [Set.indicator_apply]; split_ifs <;>
              linarith [hb_self_nn, show 0 ≤ C_kl / n by positivity]
          · rw [Set.indicator_apply]; split_ifs <;> linarith [show 0 ≤ C_kl / n by positivity]
          · rw [Set.indicator_of_mem (⟨Bool.eq_false_iff.mpr h1, h2⟩ : h ∈ S_bad)]
            linarith [hb_self_nn]
        refine (integral_mono (hB_int r) ((integrable_const b_self).add
          ((integrable_const (C_kl / n)).indicator hS_bad_meas)) hpt).trans ?_
        simp_rw [Pi.add_apply]
        rw [integral_add (integrable_const b_self)
            ((integrable_const (C_kl / n)).indicator hS_bad_meas),
          integral_const, probReal_univ, one_smul, integral_indicator hS_bad_meas,
          setIntegral_const, smul_eq_mul, mul_comm]; gcongr
    have hind : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        klDiv (zLaw πn (ν θ) (q θ) k) (nullProdZ (q θ 0) k) ≤
          ENNReal.ofReal (∑ r ∈ Finset.range (k - 1),
            ∫ h, B r h ∂((trajLaw πn (ν θ) (q θ)).map (frestrictLe r))) := fun k hk1 hkn ↦ by
      induction k with
      | zero => omega
      | succ r ih =>
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [zLaw_one_dirac_zero πn (ν θ) (q θ) (glrPolicy_initCtrl ν q w hw η₀ ζ₁ n)]
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr1
          have hstep := klDiv_zLaw_succ_le πn (ν θ) (q θ) (r - 1) (B (r - 1))
            (hB_nn (r - 1)) (hB_int (r - 1)) (hB_bd (r - 1))
          rw [hr_eq, show (r - 1) + 2 = r + 1 by omega] at hstep
          refine hstep.trans ((add_le_add (ih hr1 (Nat.le_of_succ_le hkn)) le_rfl).trans_eq ?_)
          rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun h ↦ hB_nn j h)
            (integral_nonneg fun h ↦ hB_nn (r - 1) h)]
          congr 1; simp only [Nat.add_sub_cancel]; rw [← Finset.sum_range_succ, hr_eq]
    refine (hind n hn1 le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_le : (∑ r ∈ Finset.range (n - 1),
        ∫ h, B r h ∂((trajLaw πn (ν θ) (q θ)).map (frestrictLe r))) ≤
        ∑ r ∈ Finset.range (n - 1),
          (b_self + if r < R₀ then C_kl / n else (C_kl / n) * p_ml) :=
      Finset.sum_le_sum fun r hr ↦ hstep_int r (Finset.mem_range.mp hr)
    have hpart1 : ∑ r ∈ Finset.range (n - 1), (if r < R₀ then C_kl / n else 0) ≤
        (R₀ : ℝ) * (C_kl / n) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc : ((Finset.range (n - 1)).filter (· < R₀)).card ≤ (Finset.range R₀).card :=
        Finset.card_le_card fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      simpa [Finset.card_range] using (Nat.cast_le (α := ℝ)).mpr hc
    have hsum_split : (∑ r ∈ Finset.range (n - 1),
        (b_self + if r < R₀ then C_kl / n else (C_kl / n) * p_ml)) ≤
        (n : ℝ) * b_self + (R₀ : ℝ) * (C_kl / n) + C_kl * p_ml := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnb : ((n - 1 : ℕ) : ℝ) * b_self ≤ (n : ℝ) * b_self :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hb_self_nn
      have hpart2 : ((n - 1 : ℕ) : ℝ) * ((C_kl / n) * p_ml) ≤ C_kl * p_ml :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ n)
          (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
      have hsum_r : (∑ r ∈ Finset.range (n - 1),
          (if r < R₀ then C_kl / n else (C_kl / n) * p_ml)) ≤
          (∑ r ∈ Finset.range (n - 1), (if r < R₀ then C_kl / n else 0)) +
            ((n - 1 : ℕ) : ℝ) * ((C_kl / n) * p_ml) := by
        calc ∑ r ∈ Finset.range (n - 1), (if r < R₀ then C_kl / n else (C_kl / n) * p_ml)
            ≤ ∑ r ∈ Finset.range (n - 1),
                ((if r < R₀ then C_kl / n else 0) + (C_kl / n) * p_ml) :=
              Finset.sum_le_sum fun r _ ↦ by
                split_ifs; exacts [le_add_of_nonneg_right (by positivity), by rw [zero_add]]
          _ = (∑ r ∈ Finset.range (n - 1), (if r < R₀ then C_kl / n else 0)) +
                ((n - 1 : ℕ) : ℝ) * ((C_kl / n) * p_ml) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    have hnb_le : (n : ℝ) * b_self ≤ η₀ + c_rem / Real.sqrt n := by
      have hχθ_pos := lt_of_lt_of_le hc_χ_pos (hc_χ_le θ)
      have hmain1 : (n : ℝ) * (((glrAlpha q w η₀ n θ : ℝ) ^ 2 / 2) *
          (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal) = η₀ := by
        rw [hN₁ n hnN₁ θ, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity),
          Real.sq_sqrt ENNReal.toReal_nonneg]; field_simp [hn_pos.ne', hχθ_pos.ne']
      have hrem1 : (n : ℝ) * ((glrAlpha q w η₀ n θ : ℝ) ^ 3 *
          (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal) ≤ c_rem / Real.sqrt n := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (glrAlpha q w η₀ n θ).coe_nonneg (hα_bd n θ hn1).2 3) ENNReal.toReal_nonneg)
          hn_pos.le).trans_eq ?_
        rw [div_pow, show (Real.sqrt n) ^ 3 = (Real.sqrt n) ^ 2 * Real.sqrt n by ring,
          Real.sq_sqrt hn_pos.le]
        dsimp [c_rem]; field_simp [hn_pos.ne', hsn_pos.ne']
      calc (n : ℝ) * b_self = (n : ℝ) * (((glrAlpha q w η₀ n θ : ℝ) ^ 2 / 2) *
            (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal) +
            (n : ℝ) * ((glrAlpha q w η₀ n θ : ℝ) ^ 3 *
              (chiSqDiv (nonNullMix (w θ) (q θ)) (q θ 0)).toReal) := by dsimp [b_self]; ring
        _ ≤ η₀ + c_rem / Real.sqrt n := (add_le_add_right hrem1 _).trans_eq (by rw [hmain1])
    have hCp_le : C_kl * p_ml ≤ (C_kl + 1) * p_ml :=
      mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    calc ∑ r ∈ Finset.range (n - 1), ∫ h, B r h ∂((trajLaw πn (ν θ) (q θ)).map (frestrictLe r))
        ≤ (n : ℝ) * b_self + (R₀ : ℝ) * (C_kl / n) + C_kl * p_ml := hsum_le.trans hsum_split
      _ ≤ (η₀ + c_rem / Real.sqrt n) + (R₀ : ℝ) * (C_kl / n) + (C_kl + 1) * p_ml := by gcongr
      _ = η₀ + o1 n := by dsimp only [o1, R₀, p_ml, πn]; ring
  have hlim_ub : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (η₀ + o1 n))
      atTop (𝓝 (ENNReal.ofReal η₀)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add ho1_lim)
  exact ((Filter.limsup_le_limsup hev_kl).trans_eq hlim_ub.limsup_eq).trans
    (ENNReal.ofReal_le_ofReal hη)

end GLRPolicyConstructionAndCovertness

end Papers.arxiv_2311_12176
