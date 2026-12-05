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

public import Papers.arxiv_2311_12176.BanditAchievability

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2311_12176.LikelihoodRatioMartingale

/-!
# Converse for Problem (P2) and Theorem 4 for Covert Stochastic Bandits

Formalizes the control-policy regularity assumptions `(411)–(436)`, the uniformly PAC
Bretagnolle–Huber lower bound `(1267)`–`(1273)`, the expected pull-count control bound `(1324)`,
and Theorem 4 (`exponentP2 π V q κ ≤ √(2 η) * p2OptValue V q`) of Chang–Bloch
(`arXiv:2311.12176v1`, Sections 4.2 and 9) for arbitrary polylogarithmic decay exponent `α > 0`,
bypassing `(1371)` via direct averaged-marginal analysis under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.12176».stopTimeENNReal`, `stopTimeReal`, `expectedStopTime`: stopping time
  and expected stopping time `𝔼[τ]`.
* `Papers.«arxiv-2311.12176».IsBanditControlPolicy`, `UniformlyPacP2`, `TauConcentratesP2`:
  control-policy regularity `(411)–(436)`.
* `Papers.«arxiv-2311.12176».dummy_armCount_lt_exp_decay_of_lower_bound`,
  `dummy_infDist_exp_decay_of_lower_bound`: fixed-policy exponential tail bounds.
* `Papers.«arxiv-2311.12176».expected_pulls_kl_ge_neg_log_four_mul_delta`,
  `gaussianAltValue_expected_pulls_ge`, `expected_pulls_ge_const_mul_abs_log`: `(1267)`, `(1273)`.
* `Papers.«arxiv-2311.12176».expected_pulls_le_control_mul_expected_stopTime`: `(1324)`.
* `Papers.«arxiv-2311.12176».thm_main_result4`: Theorem 4 converse bound.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section StoppingTimeAndPolicyDefs
variable {K : ℕ} {𝒴 𝒵 Dec : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
/-- Extended nonnegative real stopping time `τ : ℝ≥0∞` associated with `π.stopTime : WithTop ℕ`. -/
noncomputable def stopTimeENNReal (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) : ℝ≥0∞ :=
  match π.stopTime ω with | ⊤ => ∞ | (n : ℕ) => (n : ℝ≥0∞)
omit [MeasurableSpace 𝒵] in
lemma stopTimeENNReal_def (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    stopTimeENNReal π ω = match π.stopTime ω with | ⊤ => ∞ | (n : ℕ) => (n : ℝ≥0∞) := by rfl

/-- Real-valued stopping time `(stopTimeENNReal π ω).toReal` (returning `0` at `⊤`). -/
noncomputable def stopTimeReal (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) : ℝ :=
  (stopTimeENNReal π ω).toReal
omit [MeasurableSpace 𝒵] in
lemma stopTimeReal_def (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    stopTimeReal π ω = (stopTimeENNReal π ω).toReal := by rfl

/-- Expected stopping time `𝔼_{ν,q,π}[τ] = (∫⁻ ω, stopTimeENNReal π ω ∂trajLaw π ν q).toReal`. -/
noncomputable def expectedStopTime (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] : ℝ :=
  (∫⁻ ω, stopTimeENNReal π ω ∂trajLaw π ν q).toReal
lemma expectedStopTime_def (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] :
    expectedStopTime π ν q = (∫⁻ ω, stopTimeENNReal π ω ∂trajLaw π ν q).toReal := by rfl
omit [MeasurableSpace 𝒵] in
lemma stopTimeENNReal_eq_tsum (π : Policy K 𝒴 Dec) (ω : ℕ → StepCoord K 𝒴 𝒵) :
    stopTimeENNReal π ω = ∑' r : ℕ, if (r : WithTop ℕ) ≤ π.stopIdx ω then (1 : ℝ≥0∞) else 0 := by
  rw [stopTimeENNReal_def, Policy.stopTime_def]; cases h : π.stopIdx ω with
  | top => simp
  | coe n =>
    change ((n + 1 : ℕ) : ℝ≥0∞) =
      ∑' r : ℕ, if (r : WithTop ℕ) ≤ (n : WithTop ℕ) then (1 : ℝ≥0∞) else 0
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_left_iff.mpr fun hnot ↦
        absurd (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) hnot]; simp
    · exact fun r hr ↦ ite_eq_right_iff.mpr fun hle ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.cast_le.mp hle))) hr
lemma measurableSet_le_stopIdx (π : Policy K 𝒴 Dec) (r : ℕ) :
    MeasurableSet {ω : ℕ → StepCoord K 𝒴 𝒵 | (r : WithTop ℕ) ≤ π.stopIdx ω} := by
  rw [show {ω : ℕ → StepCoord K 𝒴 𝒵 | (r : WithTop ℕ) ≤ π.stopIdx ω} =
      frestrictLe r ⁻¹' {h | π.notStoppedBefore r h} from
    Set.ext fun ω ↦ (π.notStoppedBefore_frestrictLe_iff r ω).symm]
  exact measurable_frestrictLe r (π.measurableSet_notStoppedBefore r)
lemma lintegral_stopTimeENNReal_eq_tsum (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] :
    ∫⁻ ω, stopTimeENNReal π ω ∂trajLaw π ν q =
      ∑' r : ℕ, (trajLaw π ν q) {ω | (r : WithTop ℕ) ≤ π.stopIdx ω} := by
  simp_rw [stopTimeENNReal_eq_tsum, show ∀ (r : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵),
      (if (r : WithTop ℕ) ≤ π.stopIdx ω then (1 : ℝ≥0∞) else 0) =
      ({ω' : ℕ → StepCoord K 𝒴 𝒵 | (r : WithTop ℕ) ≤ π.stopIdx ω'}).indicator 1 ω from
    fun r ω ↦ by split_ifs <;> simp_all]
  rw [lintegral_tsum fun r ↦ (measurable_one.indicator (measurableSet_le_stopIdx π r)).aemeasurable]
  exact tsum_congr fun r ↦ lintegral_indicator_one (measurableSet_le_stopIdx π r)
omit [MeasurableSpace 𝒵] in
lemma stoppedArmPulls_le_stopTimeENNReal (π : Policy K 𝒴 Dec) (x : Fin (K + 1))
    (ω : ℕ → StepCoord K 𝒴 𝒵) : π.stoppedArmPulls x ω ≤ stopTimeENNReal π ω := by
  rw [Policy.stoppedArmPulls_def, stopTimeENNReal_eq_tsum]
  exact tsum_le_tsum fun r ↦ by split_ifs <;> simp_all
lemma lintegral_stoppedArmPulls_eq_tsum (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (ν x)]
    [∀ x, IsProbabilityMeasure (q x)] (x : Fin (K + 1)) :
    ∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π ν q =
      ∑' r : ℕ, (trajLaw π ν q) {ω | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω} := by
  have hm (r : ℕ) : MeasurableSet
      {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω} :=
    ((measurable_fst.comp (measurable_pi_apply r)) (measurableSet_singleton x)).inter
      (measurableSet_le_stopIdx π r)
  simp_rw [Policy.stoppedArmPulls_def, show ∀ (r : ℕ) (ω : ℕ → StepCoord K 𝒴 𝒵),
      (if (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω then (1 : ℝ≥0∞) else 0) =
      ({ω' | (ω' r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω'}).indicator 1 ω from
    fun r ω ↦ by split_ifs <;> simp_all]
  rw [lintegral_tsum fun r ↦ (measurable_one.indicator (hm r)).aemeasurable]
  exact tsum_congr fun r ↦ lintegral_indicator_one (hm r)

/-- Control-policy regularity assumptions `(411)–(433)` for Theorem 4, formulated for arbitrary
polylogarithmic decay exponent `α > 0`. -/
def IsBanditControlPolicy (π : ℝ → Policy K ℝ (Fin (K + 1)))
    (P : ℝ → GaussianBandit K → Measure (Fin (K + 1))) : Prop :=
  (∀ δ r h, (π δ).ctrlStep r h = P δ (empBandit r h)) ∧
  (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : Fin (K + 1),
    Continuous fun V' : GaussianBandit K ↦ (P δ V').real {x}) ∧
  (∃ D : ℝ, 0 < D ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' V'' : GaussianBandit K,
    ∀ x x' : Fin (K + 1), x ≠ 0 → x' ≠ 0 →
      |(P δ V').real {x} / (P δ V'').real {x} - 1| ≤ D * V'.infDist V'' ∧
      |(P δ V').real {x} / (P δ V').real {x'} - 1| ≤ D) ∧
  (∃ α p c_lo c_hi : ℝ, 0 < α ∧ 0 ≤ p ∧ 0 < c_lo ∧ 0 < c_hi ∧
    (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' : GaussianBandit K, ∀ x : Fin (K + 1), x ≠ 0 →
      c_lo / ((max 1 |Real.log δ|) ^ α * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p) ≤
        (P δ V').real {x}) ∧
    (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' : GaussianBandit K, ∀ x : Fin (K + 1), x ≠ 0 →
      (P δ V').real {x} ≤
        c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p / (max 1 |Real.log δ|) ^ α))
lemma IsBanditControlPolicy_def (π : ℝ → Policy K ℝ (Fin (K + 1)))
    (P : ℝ → GaussianBandit K → Measure (Fin (K + 1))) :
    IsBanditControlPolicy π P ↔
      (∀ δ r h, (π δ).ctrlStep r h = P δ (empBandit r h)) ∧
      (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : Fin (K + 1),
        Continuous fun V' : GaussianBandit K ↦ (P δ V').real {x}) ∧
      (∃ D : ℝ, 0 < D ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' V'' : GaussianBandit K,
        ∀ x x' : Fin (K + 1), x ≠ 0 → x' ≠ 0 →
          |(P δ V').real {x} / (P δ V'').real {x} - 1| ≤ D * V'.infDist V'' ∧
          |(P δ V').real {x} / (P δ V').real {x'} - 1| ≤ D) ∧
      (∃ α p c_lo c_hi : ℝ, 0 < α ∧ 0 ≤ p ∧ 0 < c_lo ∧ 0 < c_hi ∧
        (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' : GaussianBandit K, ∀ x : Fin (K + 1), x ≠ 0 →
          c_lo / ((max 1 |Real.log δ|) ^ α * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p) ≤
            (P δ V').real {x}) ∧
        (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' : GaussianBandit K, ∀ x : Fin (K + 1), x ≠ 0 →
          (P δ V').real {x} ≤
            c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p /
              (max 1 |Real.log δ|) ^ α)) := by exact Iff.rfl

/-- Uniform PAC confidence constraint over unique-best-arm alternative bandits `V' ∈ altBandits V`.
-/
def UniformlyPacP2 (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] : Prop :=
  ∀ V' ∈ altBandits V, (∃ x' : Fin (K + 1), UniqueBestArm V' x') → confidenceOk π V' q
lemma UniformlyPacP2_def (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] :
    UniformlyPacP2 π V q ↔
      ∀ V' ∈ altBandits V, (∃ x' : Fin (K + 1), UniqueBestArm V' x') → confidenceOk π V' q := by
  exact Iff.rfl

/-- Stopping-time concentration assumption `(436)`: finite expected stopping time eventually as
`δ → 0+` together with `ℙ(|τ - 𝔼[τ]| ≥ ε 𝔼[τ] ∨ τ = ∞) → 0` for every `ε > 0`. -/
def TauConcentratesP2 (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] : Prop :=
  (∀ᶠ δ : ℝ in 𝓝[>] 0, (∫⁻ ω, stopTimeENNReal (π δ) ω ∂trajLaw (π δ) V.armLaw q) ≠ ∞) ∧
  ∀ ε : ℝ, 0 < ε → Tendsto (fun δ : ℝ ↦ (trajLaw (π δ) V.armLaw q).real
    {ω | ε * expectedStopTime (π δ) V.armLaw q ≤
          |stopTimeReal (π δ) ω - expectedStopTime (π δ) V.armLaw q| ∨
        (π δ).stopTime ω = ⊤}) (𝓝[>] 0) (𝓝 0)
lemma TauConcentratesP2_def (π : ℝ → Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] :
    TauConcentratesP2 π V q ↔
      (∀ᶠ δ : ℝ in 𝓝[>] 0, (∫⁻ ω, stopTimeENNReal (π δ) ω ∂trajLaw (π δ) V.armLaw q) ≠ ∞) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun δ : ℝ ↦ (trajLaw (π δ) V.armLaw q).real
        {ω | ε * expectedStopTime (π δ) V.armLaw q ≤
              |stopTimeReal (π δ) ω - expectedStopTime (π δ) V.armLaw q| ∨
            (π δ).stopTime ω = ⊤}) (𝓝[>] 0) (𝓝 0) := by exact Iff.rfl
end StoppingTimeAndPolicyDefs

section AltBanditLowerBound
variable {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
private lemma altBandits_nonempty_of_uniqueBestArm' (hK : 1 ≤ K) {V : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) : (altBandits V).Nonempty := by
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · let x₂ : Fin (K + 1) := ⟨1, by omega⟩
    have hx₂ : x₂ ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [x₂])
    exact ⟨⟨fun y ↦ if y = x₂ then 1 else V.mean y, by simp [hx₂.symm, V.mean_zero]⟩,
      (mem_altBandits_iff_of_uniqueBestArm hbest).mpr ⟨x₂, hx₂, by simp [hx₂.symm, V.mean_zero]⟩⟩
  · exact ⟨⟨fun y ↦ if y = x₁ then -1 else V.mean y, by simp [hx₁.symm, V.mean_zero]⟩,
      (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
        ⟨0, hx₁.symm, by simp [hx₁.symm, V.mean_zero]⟩⟩
private lemma mul_gaussianAltValue_le_of_mul_le' {V : GaussianBandit K}
    (hne : (altBandits V).Nonempty) {c : ℝ} (hc : 0 ≤ c) {w₁ w₂ : Fin (K + 1) → ℝ≥0}
    (hw : ∀ x ≠ 0, c * (w₁ x : ℝ) ≤ (w₂ x : ℝ)) :
    c * gaussianAltValue V w₁ ≤ gaussianAltValue V w₂ := by
  rw [gaussianAltValue_def (w := w₂)]; refine le_csInf (hne.image _) ?_; rintro _ ⟨V', hV', rfl⟩
  have hle : gaussianAltValue V w₁ ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (w₁ x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal := by
    rw [gaussianAltValue_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity⟩
      ⟨V', hV', rfl⟩
  exact ((mul_le_mul_of_nonneg_left hle hc).trans_eq (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm)).trans
    (Finset.sum_le_sum fun x hx ↦
      mul_le_mul_of_nonneg_right (hw x (Finset.mem_erase.mp hx).1) ENNReal.toReal_nonneg)
private lemma gaussianAltValue_smul_eq {V : GaussianBandit K}
    (hne : (altBandits V).Nonempty) (c : ℝ≥0) (w : Fin (K + 1) → ℝ≥0) :
    gaussianAltValue V (fun x ↦ c * w x) = (c : ℝ) * gaussianAltValue V w := by
  refine le_antisymm ?_ (mul_gaussianAltValue_le_of_mul_le' hne c.coe_nonneg
    fun _ _ ↦ by push_cast; exact le_rfl)
  rw [gaussianAltValue_def, gaussianAltValue_def]
  have hle_all : ∀ V' ∈ altBandits V,
      sInf ((fun U : GaussianBandit K ↦ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        ((c * w x : ℝ≥0) : ℝ) * (klDiv (V.armLaw x) (U.armLaw x)).toReal) '' altBandits V) ≤
      (c : ℝ) * ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (w x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal := by
    intro V' hV'
    have hle1 : sInf ((fun U : GaussianBandit K ↦ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        ((c * w x : ℝ≥0) : ℝ) * (klDiv (V.armLaw x) (U.armLaw x)).toReal) '' altBandits V) ≤
        ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
          ((c * w x : ℝ≥0) : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity⟩
        ⟨V', hV', rfl⟩
    exact hle1.trans_eq
      (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring)
  rcases c.coe_nonneg.eq_or_lt' with h0 | hpos
  · obtain ⟨V', hV'⟩ := hne; exact (hle_all V' hV').trans_eq (by rw [h0, zero_mul, zero_mul])
  · rw [← div_le_iff₀' hpos]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨V', hV', rfl⟩; exact (div_le_iff₀' hpos).mpr (hle_all V' hV')
private lemma expected_pulls_kl_ge_of_uniqueBestArm {π : Policy K ℝ (Fin (K + 1))}
    {V V' : GaussianBandit K} {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hV' : V' ∈ altBandits V) {δ : ℝ} (hδ : 0 < δ) (herrV : errProbP2 π V q ≤ δ)
    (herrV' : errProbP2 π V' q ≤ δ)
    (hfin : (∫⁻ ω, stopTimeENNReal π ω ∂trajLaw π V.armLaw q) ≠ ∞) :
    -Real.log (4 * δ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π V.armLaw q).toReal *
        (klDiv (V.armLaw x) (V'.armLaw x)).toReal := by
  rw [errProbP2_def] at herrV herrV'
  let E : Set (ℕ → StepCoord K ℝ 𝒵) := {ω | π.stopIdx ω = ⊤ ∨ π.terminalDecision ω ∉ bestArmSet V}
  have hE_meas : MeasurableSet E :=
    ((π.isStoppingTime_stopIdx (𝒵 := 𝒵)).measurable' (measurableSet_singleton ⊤)).union
      (π.measurable_terminalDecision (MeasurableSet.of_discrete (s := (bestArmSet V)ᶜ)))
  have hEc_sub : Eᶜ ⊆ {ω | π.stopIdx ω = ⊤ ∨ π.terminalDecision ω ∉ bestArmSet V'} := fun ω hω ↦ by
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hω
    exact Or.inr fun hmem' ↦ Set.disjoint_left.mp hV' hω.2 hmem'
  have hkl_ge := ofReal_neg_log_two_mul_le_klDiv hE_meas.compl (by positivity : 0 < 2 * δ) (by
    rw [compl_compl]
    linarith [herrV, (measureReal_mono hEc_sub (measure_ne_top _ _)).trans herrV'])
  have hnull : V.armLaw 0 = V'.armLaw 0 := by
    rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def, V.mean_zero, V'.mean_zero]
  have hkl_fin : ∀ x ≠ (0 : Fin (K + 1)), klDiv (V.armLaw x) (V'.armLaw x) ≠ ∞ := fun x _ ↦ by
    rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def]
    exact klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  have hpull_fin : ∀ x ≠ (0 : Fin (K + 1)),
      (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π V.armLaw q) ≠ ∞ := fun x _ ↦
    ne_top_of_le_ne_top hfin (lintegral_mono (stoppedArmPulls_le_stopTimeENNReal π x))
  have htraj_fin : klDiv (trajLaw π V.armLaw q) (trajLaw π V'.armLaw q) ≠ ∞ := by
    rw [klDiv_trajLaw_eq_sum_stoppedArmPulls π V.armLaw V'.armLaw q hnull]
    exact ENNReal.sum_ne_top.mpr fun x hx ↦ ENNReal.mul_ne_top
      (hpull_fin x (Finset.ne_of_mem_erase hx)) (hkl_fin x (Finset.ne_of_mem_erase hx))
  have hreal := (ENNReal.ofReal_le_iff_le_toReal htraj_fin).mp hkl_ge
  rwa [show 2 * (2 * δ) = 4 * δ by ring,
    toReal_klDiv_trajLaw_eq_sum_stoppedArmPulls π V.armLaw V'.armLaw q hnull hkl_fin hpull_fin]
    at hreal

/-- **Equation `(1267)`**: for any policy satisfying `confidenceOk` at `V` and `UniformlyPacP2`
on `altBandits V` with finite expected stopping time `𝔼[τ] < ∞`, for every `δ > 0` and every
alternative bandit `V' ∈ altBandits V`,
`-log (4 δ) ≤ ∑_{x ≠ 0} 𝔼[T_x(τ)] · D(ν_x ‖ ν'_x)`. -/
theorem expected_pulls_kl_ge_neg_log_four_mul_delta
    {π : ℝ → Policy K ℝ (Fin (K + 1))} {V : GaussianBandit K} {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hconf : confidenceOk π V q) (hPac : UniformlyPacP2 π V q) {δ : ℝ} (hδ : 0 < δ)
    (hfin : (∫⁻ ω, stopTimeENNReal (π δ) ω ∂trajLaw (π δ) V.armLaw q) ≠ ∞)
    {V' : GaussianBandit K} (hV' : V' ∈ altBandits V) :
    -Real.log (4 * δ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal *
        (klDiv (V.armLaw x) (V'.armLaw x)).toReal := by
  by_cases hex : ∃ xstar ∈ bestArmSet V', xstar ≠ (0 : Fin (K + 1))
  · obtain ⟨xstar, hxstar_mem, hxstar_ne⟩ := hex
    let Vpert : ℝ → GaussianBandit K := fun t ↦
      ⟨fun y ↦ if y = xstar then V'.mean xstar + t else V'.mean y,
        by simp [hxstar_ne.symm, V'.mean_zero]⟩
    have hpert_mem (t : ℝ) (ht : 0 < t) :
        Vpert t ∈ altBandits V ∧ UniqueBestArm (Vpert t) xstar := by
      have hxstar_ne1 : xstar ≠ x₁ := fun h ↦ by
        subst h; exact Set.disjoint_left.mp hV' (fun y ↦ by
          by_cases hy : y = xstar <;> [subst hy; exact (hbest y hy).le]; exact le_rfl) hxstar_mem
      have huniq : UniqueBestArm (Vpert t) xstar := fun y hy ↦ by
        simp only [Vpert, hy, ↓reduceIte]; linarith [hxstar_mem y]
      exact ⟨(mem_altBandits_iff_of_uniqueBestArm hbest).mpr
        ⟨xstar, hxstar_ne1, huniq x₁ hxstar_ne1.symm⟩, huniq⟩
    let F : ℝ → ℝ := fun t ↦ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal *
        (klDiv (V.armLaw x) ((Vpert t).armLaw x)).toReal
    have hF_cont : Continuous F := by
      rw [show F = fun t ↦ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
          (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal *
            ((V.mean x - (if x = xstar then V'.mean xstar + t else V'.mean x)) ^ 2 / 2) from
        funext fun t ↦ Finset.sum_congr rfl fun x _ ↦ by
          rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def,
            toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero, NNReal.coe_one, mul_one]]
      exact continuous_finsetSum _ fun x _ ↦ Continuous.mul continuous_const
        (by by_cases hx : x = xstar <;> simp only [hx, ↓reduceIte] <;> fun_prop)
    rw [show ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
          (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal *
            (klDiv (V.armLaw x) (V'.armLaw x)).toReal = F 0 from by
      have hV0 : Vpert 0 = V' := by ext y; by_cases hy : y = xstar <;> simp [Vpert, hy]
      dsimp [F]; rw [hV0]]
    exact ge_of_tendsto (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ by
        obtain ⟨halt, huniq⟩ := hpert_mem t (Set.mem_Ioi.mp ht)
        exact expected_pulls_kl_ge_of_uniqueBestArm halt hδ (hconf δ hδ)
          (hPac (Vpert t) halt ⟨xstar, huniq⟩ δ hδ) hfin)
  · push Not at hex; obtain ⟨x₀, hx₀⟩ := bestArmSet_nonempty V'
    have hx₀_eq : x₀ = 0 := hex x₀ hx₀; subst hx₀_eq
    have huniq0 : UniqueBestArm V' 0 := fun y hy ↦ (hx₀ y).lt_or_eq.elim id fun heq ↦
      absurd (hex y fun z ↦ (hx₀ z).trans_eq heq.symm) hy
    exact expected_pulls_kl_ge_of_uniqueBestArm hV' hδ (hconf δ hδ)
      (hPac V' hV' ⟨0, huniq0⟩ δ hδ) hfin

/-- Infimum form of `(1267)`: `-log (4 δ) ≤ gaussianAltValue V (𝔼[T_x(τ)])`. -/
theorem gaussianAltValue_expected_pulls_ge (hK : 1 ≤ K)
    {π : ℝ → Policy K ℝ (Fin (K + 1))} {V : GaussianBandit K} {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hconf : confidenceOk π V q) (hPac : UniformlyPacP2 π V q) {δ : ℝ} (hδ : 0 < δ)
    (hfin : (∫⁻ ω, stopTimeENNReal (π δ) ω ∂trajLaw (π δ) V.armLaw q) ≠ ∞) :
    -Real.log (4 * δ) ≤ gaussianAltValue V (fun x ↦ if x = 0 then 0 else
      (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toNNReal) := by
  rw [gaussianAltValue_def]
  refine le_csInf ((altBandits_nonempty_of_uniqueBestArm' hK hbest).image _) ?_
  rintro _ ⟨V', hV', rfl⟩
  exact (expected_pulls_kl_ge_neg_log_four_mul_delta hbest q hconf hPac hδ hfin hV').trans_eq
    (Finset.sum_congr rfl fun x hx ↦ by
      simp [(Finset.mem_erase.mp hx).1, ENNReal.coe_toNNReal_eq_toReal])

/-- **Equation `(1273)`**: every active arm `x ≠ 0` must be pulled `Ω(|log δ|)` times in
expectation under `confidenceOk` + `UniformlyPacP2` + finite expected stopping time. -/
theorem expected_pulls_ge_const_mul_abs_log
    {π : ℝ → Policy K ℝ (Fin (K + 1))} {V : GaussianBandit K} {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hconf : confidenceOk π V q) (hPac : UniformlyPacP2 π V q)
    (hfin : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫⁻ ω, stopTimeENNReal (π δ) ω ∂trajLaw (π δ) V.armLaw q) ≠ ∞)
    {x : Fin (K + 1)} (hx : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, c * |Real.log δ| ≤
      (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal := by
  let μ_alt : ℝ := if x = x₁ then -1 else V.mean x₁ + 1
  let V' : GaussianBandit K :=
    ⟨fun y ↦ if y = x then μ_alt else V.mean y, by simp [hx.symm, V.mean_zero]⟩
  have hV' : V' ∈ altBandits V := by
    rw [mem_altBandits_iff_of_uniqueBestArm hbest]; by_cases hxx₁ : x = x₁
    · subst hxx₁; exact ⟨0, hx.symm, by simp [V', μ_alt, hx.symm, V.mean_zero]⟩
    · exact ⟨x, hxx₁, by simp [V', μ_alt, hxx₁, Ne.symm hxx₁]⟩
  have hdiff_ne : V.mean x - μ_alt ≠ 0 := by
    by_cases hxx₁ : x = x₁
    · subst hxx₁; simp only [μ_alt, ↓reduceIte]
      linarith [show 0 < V.mean x by simpa [V.mean_zero] using hbest 0 hx.symm]
    · simp only [μ_alt, hxx₁, ↓reduceIte]; linarith [hbest x hxx₁]
  let d : ℝ := (V.mean x - μ_alt) ^ 2 / 2; have hd_pos : 0 < d := by positivity
  refine ⟨1 / (2 * d), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    Ioo_mem_nhdsGT (Real.exp_pos (-2 * Real.log 4)), hfin] with δ hδ01 hδ_exp hfinδ
  have hlb := expected_pulls_kl_ge_neg_log_four_mul_delta hbest q hconf hPac hδ01.1 hfinδ hV'
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by
      rw [show V'.armLaw y = V.armLaw y by
          rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def]; simp [V', hyx],
        klDiv_self, ENNReal.toReal_zero, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩) hnot),
    GaussianBandit.armLaw_def, GaussianBandit.armLaw_def,
    toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero, NNReal.coe_one, mul_one] at hlb
  simp only [V', ↓reduceIte] at hlb
  have hlog_ge : |Real.log δ| / 2 ≤ -Real.log (4 * δ) := by
    rw [abs_of_neg (Real.log_neg hδ01.1 hδ01.2), Real.log_mul (by norm_num) hδ01.1.ne']
    linarith [(Real.log_lt_iff_lt_exp hδ01.1).mpr hδ_exp.2]
  exact le_of_mul_le_mul_right
    ((show (1 / (2 * d)) * |Real.log δ| * d = |Real.log δ| / 2 by field_simp [hd_pos.ne']).trans_le
      (hlog_ge.trans hlb)) hd_pos
end AltBanditLowerBound

section DummyExpDecay
variable {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
omit [MeasurableSpace 𝒵] in
private lemma empMean_aliceHist_of_ne_zero' {x : Fin (K + 1)} (hx : x ≠ 0) (t : ℕ)
    (ω : ℕ → StepCoord K ℝ 𝒵) : empMean x t (aliceHist t ω) = trajEmpMean x (t + 1) ω := by
  have h1 := histEmpMean_aliceHist x t ω; rw [histEmpMean_def, histPulls_aliceHist] at h1
  rw [empMean_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx, empPulls_aliceHist, ← h1,
    aliceHist_def, alicePrefix_def]
private lemma card_erase_zero_fin' (K : ℕ) : (Finset.univ.erase (0 : Fin (K + 1))).card = K := by
  simp [Finset.card_erase_of_mem]

/-- Exponential lower-tail decay of active-arm pull counts under any dummy policy whose step
probabilities for active arms are uniformly bounded below by `p_min > 0`. -/
theorem dummy_armCount_lt_exp_decay_of_lower_bound (π : Policy K ℝ (Fin (K + 1)))
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {p_min : ℝ} (hp_min : 0 < p_min)
    (hlo : ∀ r h (x : Fin (K + 1)), x ≠ 0 → p_min ≤ (π.ctrlStep r h).real {x})
    (t : ℕ) {x : Fin (K + 1)} (hx : x ≠ 0) :
    (trajLaw π.dummyPolicy V.armLaw q).real
        {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2} ≤
      Real.exp (-((p_min / 2) ^ 2 / (2 * (1 + p_min / 3))) * (t : ℝ)) := by
  let c₁ : ℝ := (p_min / 2) ^ 2 / (2 * (1 + p_min / 3))
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]; exact measureReal_le_one
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
  let f : Fin (K + 1) × ℝ → ℝ := fun s ↦ if s.1 = x then 1 else 0
  have hE a : (∫ y, f (a, y) ∂(V.armLaw a) = if a = x then 1 else 0) ∧
      (∫ y, f (a, y) ^ 2 ∂(V.armLaw a) = if a = x then 1 else 0) :=
    ⟨by dsimp [f]; split_ifs <;> simp, by dsimp [f]; split_ifs <;> simp⟩
  have hctrl k (ω : ℕ → StepCoord K ℝ 𝒵) : ∑ a : Fin (K + 1),
      (π.dummyPolicy.effectiveCtrl k (aliceHist k ω)).real {a} *
        (if a = x then (1 : ℝ) else 0) = (π.ctrlStep k (aliceHist k ω)).real {x} := by
    rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp [Policy.effectiveCtrl_dummyPolicy]
  refine (gatedStep_freedman_ge_le π.dummyPolicy V.armLaw q f
    (Measurable.ite (measurable_fst (measurableSet_singleton x)) measurable_const measurable_const)
    zero_le_one (fun a ↦ ae_of_all _ fun _ ↦ by dsimp [f]; split_ifs <;> norm_num)
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) t
    (S := {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2})
    (v := (t : ℝ)) (δ := p_min * (t : ℝ) / 2) (by positivity) ht_pos
    (fun ω ↦ by
      simp_rw [one_mul, fun a ↦ (hE a).2, hctrl]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ measureReal_le_one).trans_eq
        (by simp))
    (ae_of_all _ fun ω hω ↦ by
      simp_rw [one_mul, fun a ↦ (hE a).1, hctrl, Finset.sum_sub_distrib]
      have h1 : (t : ℝ) * p_min ≤ ∑ k ∈ Finset.range t, (π.ctrlStep k (aliceHist k ω)).real {x} :=
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
          (∑ _ ∈ Finset.range t, p_min) = (t : ℝ) * p_min) ▸
          (Finset.sum_le_sum fun k _ ↦ hlo k (aliceHist k ω) x hx)
      rw [Set.mem_ofPred_eq, armCount_def, Finset.sum_range_succ'] at hω; push_cast at hω
      have hf_eq : ∀ k, f ((ω (k + 1)).1, (ω (k + 1)).2.1) =
          if (ω (k + 1)).1 = x then (1 : ℝ) else 0 := fun _ ↦ rfl
      simp_rw [hf_eq]
      linarith [show (0 : ℝ) ≤ if (ω 0).1 = x then 1 else 0 by split_ifs <;> norm_num])).trans
    (Real.exp_le_exp.mpr <| by
      rw [show -(p_min * (t : ℝ) / 2) ^ 2 / (2 * ((t : ℝ) + 2 * 1 * (p_min * (t : ℝ) / 2) / 3)) =
        -c₁ * (t : ℝ) by dsimp [c₁]; field_simp [ht_pos.ne']])

/-- Fixed-policy exponential tail decay of empirical bandit estimation error under any uniform
positive active-arm lower bound `p_min > 0`. -/
theorem dummy_infDist_exp_decay_of_lower_bound (π : Policy K ℝ (Fin (K + 1)))
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {p_min ε : ℝ} (hp_min : 0 < p_min) (hε : 0 < ε)
    (hlo : ∀ r h (x : Fin (K + 1)), x ≠ 0 → p_min ≤ (π.ctrlStep r h).real {x}) :
    ∃ r : ℝ, 0 < r ∧ ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (trajLaw π.dummyPolicy V.armLaw q).real {ω | ε < V.infDist (empBandit t (aliceHist t ω))} ≤
        2 * (K : ℝ) * Real.exp (-r * (t : ℝ)) := by
  rcases eq_or_ne K 0 with rfl | hK0
  · refine ⟨1, zero_lt_one, 0, fun t _ ↦ ?_⟩
    rw [show {ω : ℕ → StepCoord 0 ℝ 𝒵 | ε < V.infDist (empBandit t (aliceHist t ω))} = ∅ from by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        GaussianBandit.infDist_def]
      exact Finset.sup'_le _ _ fun x _ ↦ by
        rw [Fin.eq_zero x, V.mean_zero, empBandit_mean, empMean_zero, sub_self, abs_zero]
        exact hε.le, measureReal_empty]; simp
  have hK : 1 ≤ K := Nat.pos_of_ne_zero hK0
  let c₁ : ℝ := (p_min / 2) ^ 2 / (2 * (1 + p_min / 3)); let c₂ : ℝ := p_min * ε ^ 2 / 16
  let r : ℝ := min c₁ c₂; have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hexp_t : Tendsto (fun t : ℕ ↦ Real.exp (-c₂ * (t : ℝ))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp (((tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atBot (by positivity : 0 < c₂)).congr
          fun _ ↦ by dsimp; ring)) (Eventually.of_forall fun _ ↦ Real.exp_pos _)
  have hthr_ev : ∀ᶠ t : ℕ in atTop, bandThresholdInv K (Real.exp (-c₂ * (t : ℝ))) ≤
      2 * c₂ * (t : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      ((tendsto_bandThresholdInv_div_neg_log hK).comp hexp_t).eventually
        (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))] with t ht1 hdiv
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Function.comp_apply, Real.log_exp] at hdiv
    rw [show -(-c₂ * (t : ℝ)) = c₂ * (t : ℝ) by ring] at hdiv
    exact ((div_le_iff₀ (by positivity : 0 < c₂ * (t : ℝ))).mp hdiv).trans_eq (by ring)
  have hlog_ev : ∀ᶠ t : ℕ in atTop, (K : ℝ) * banditLogTerm (t + 1) ≤ c₂ * (t : ℝ) := by
    filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil ((8 * (K : ℝ) / c₂) ^ 2)))] with t ht
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ((le_max_left _ _).trans ht)
    have htsq : (8 * (K : ℝ) / c₂) ^ 2 ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht))
    have hlog1 : banditLogTerm (t + 1) ≤ 4 * Real.sqrt ((t : ℝ) + 2) := by
      rw [banditLogTerm_of_ne_zero (Nat.succ_ne_zero t)]; push_cast
      have h1 : Real.log (((t : ℝ) + 1) ^ 2 + ((t : ℝ) + 1)) ≤ 2 * Real.log ((t : ℝ) + 2) :=
        (Real.log_le_log (by positivity) (by nlinarith :
          ((t : ℝ) + 1) ^ 2 + ((t : ℝ) + 1) ≤ ((t : ℝ) + 2) ^ (2 : ℕ))).trans_eq
          (by rw [Real.log_pow]; ring)
      have h2 := Real.log_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ) + 2)
      linarith [Real.log_le_sub_one_of_pos
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (t : ℝ) + 2))]
    refine (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg K)).trans
      (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    have hc₂_ne : c₂ ≠ 0 := by positivity
    have h64 : 64 * (K : ℝ) ^ 2 ≤ c₂ ^ 2 * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left htsq (sq_nonneg c₂)
      rwa [show c₂ ^ 2 * (8 * (K : ℝ) / c₂) ^ 2 = 64 * (K : ℝ) ^ 2 by
        field_simp [hc₂_ne]; ring] at this
    nlinarith [sq_nonneg (K : ℝ)]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hthr_ev.and (hlog_ev.and (eventually_ge_atTop 1)))
  refine ⟨r, hr, T₀, fun t ht ↦ ?_⟩; obtain ⟨hthr, hlogt, ht1⟩ := hT₀ t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ₀ := trajLaw π.dummyPolicy V.armLaw q
  let B_kl : Set (ℕ → StepCoord K ℝ 𝒵) :=
    {ω | ∃ k : ℕ, (K : ℝ) * banditLogTerm (activePulls (k + 1) ω) +
        bandThresholdInv K (Real.exp (-c₂ * (t : ℝ))) ≤
      ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (armCount x (k + 1) ω : ℝ) * (trajEmpMean x (k + 1) ω - V.mean x) ^ 2 / 2}
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 | ε < V.infDist (empBandit t (aliceHist t ω))} ⊆
      (⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2}) ∪ B_kl := by
    intro ω hgt; rw [Set.mem_ofPred_eq, GaussianBandit.infDist_def, Finset.lt_sup'_iff] at hgt
    obtain ⟨x, _, hlt⟩ := hgt
    have hx0 : x ≠ 0 := fun h ↦ by
      subst h; simp [V.mean_zero, empBandit_mean, empMean_zero] at hlt; linarith
    have hx_mem : x ∈ Finset.univ.erase (0 : Fin (K + 1)) :=
      Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
    by_cases hcnt : (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2
    · exact Or.inl (Set.mem_biUnion hx_mem hcnt)
    · refine Or.inr ⟨t, ?_⟩
      have hdev : ε < |trajEmpMean x (t + 1) ω - V.mean x| := by
        rwa [abs_sub_comm, empBandit_mean, empMean_aliceHist_of_ne_zero' hx0] at hlt
      have hsum_ge := (div_le_div_of_nonneg_right (mul_le_mul (not_lt.mp hcnt)
          (sq_le_sq.mpr (by rw [abs_of_pos hε]; exact hdev.le)) (sq_nonneg _) (Nat.cast_nonneg _))
          (by norm_num)).trans (Finset.single_le_sum
        (f := fun y ↦ (armCount y (t + 1) ω : ℝ) * (trajEmpMean y (t + 1) ω - V.mean y) ^ 2 / 2)
        (fun _ _ ↦ by positivity) hx_mem)
      have hact_le : activePulls (t + 1) ω ≤ t + 1 := by
        rw [activePulls_def]
        exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq
          (by simp)
      have hlog_le := (mul_le_mul_of_nonneg_left (banditLogTerm_monotone hact_le)
        (Nat.cast_nonneg K)).trans hlogt
      linarith [show (p_min * (t : ℝ) / 2) * ε ^ 2 / 2 = 4 * (c₂ * (t : ℝ)) by dsimp [c₂]; ring,
        show (0 : ℝ) < c₂ * (t : ℝ) by positivity]
  have hB_le : μ₀.real B_kl ≤ Real.exp (-r * (t : ℝ)) :=
    (trajLaw_exists_round_gaussian_kl_sum_ge_le hK π.dummyPolicy V q (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht_pos, show (0 : ℝ) < c₂ by positivity]))).trans
      (Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) ht_pos.le]))
  have hU_le : μ₀.real (⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        {ω | (armCount x (t + 1) ω : ℝ) < p_min * (t : ℝ) / 2}) ≤
      (K : ℝ) * Real.exp (-r * (t : ℝ)) :=
    (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ Real.exp (-r * (t : ℝ)))
      fun x hx ↦ (dummy_armCount_lt_exp_decay_of_lower_bound π V q hp_min hlo t
        (Finset.mem_erase.mp hx).1).trans (Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) ht_pos.le]))).trans_eq
      (by rw [Finset.sum_const, card_erase_zero_fin', nsmul_eq_mul]))
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (by nlinarith [Real.exp_pos (-r * (t : ℝ))])
private lemma summable_dummy_infDist_tail (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {p_min ε : ℝ} (hp_min : 0 < p_min) (hε : 0 < ε)
    (hlo : ∀ r h (x : Fin (K + 1)), x ≠ 0 → p_min ≤ (π.ctrlStep r h).real {x}) (R₀ : ℕ) :
    Summable fun j : ℕ ↦ (trajLaw π.dummyPolicy V.armLaw q).real
      {ω | ε < V.infDist (empBandit (R₀ + j) (aliceHist (R₀ + j) ω))} := by
  obtain ⟨r, hr, T₀, hexp⟩ := dummy_infDist_exp_decay_of_lower_bound π V q hp_min hε hlo
  rw [← summable_nat_add_iff T₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun j ↦ (hexp _ (by omega)).trans_eq
    (by rw [show -r * ((R₀ + (j + T₀) : ℕ) : ℝ) = -r * ((R₀ + T₀ : ℕ) : ℝ) + (j : ℝ) * (-r) by
          push_cast; ring, Real.exp_add, Real.exp_nat_mul]; ring))
    ((summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))).mul_left
        (2 * (K : ℝ) * Real.exp (-r * ((R₀ + T₀ : ℕ) : ℝ))))
end DummyExpDecay

section ActionProbAndPullBounds
private lemma tendsto_abs_log_nhdsGT_zero' :
    Tendsto (fun δ : ℝ ↦ |Real.log δ|) (𝓝[>] 0) atTop :=
  (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr'
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
      fun _ h ↦ (abs_of_neg (Real.log_neg h.1 h.2)).symm)
private lemma tendsto_one_add_max_log_rpow_div_rpow {s p : ℝ} (hs : 0 < s) (hp : 0 ≤ p) :
    Tendsto (fun L : ℝ ↦ (1 + max 0 (Real.log L)) ^ p / L ^ s) atTop (𝓝 0) := by
  let s' : ℝ := s / (2 * (p + 1)); have hs' : 0 < s' := by positivity
  refine squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono fun L hL ↦ by
      have : 0 < L := by linarith
      positivity) ?_
    ((tendsto_rpow_neg_atTop (half_pos hs)).const_mul ((1 + 1 / s') ^ p) |>.trans (by simp))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL; have hL0 : 0 < L := by linarith
  have hlog : Real.log L ≤ L ^ s' / s' := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL0 s')
    rw [Real.log_rpow hL0 s'] at h1; rw [le_div_iff₀ hs']; linarith
  have hmax : 1 + max 0 (Real.log L) ≤ (1 + 1 / s') * L ^ s' := by
    rw [add_mul, one_mul, one_div_mul_eq_div]
    exact add_le_add (Real.one_le_rpow hL hs'.le) (max_le (by positivity) hlog)
  have hnum : (1 + max 0 (Real.log L)) ^ p ≤ (1 + 1 / s') ^ p * L ^ (s / 2) :=
    ((Real.rpow_le_rpow (by positivity) hmax hp).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL0.le])).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by
        dsimp [s']; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith)) (by positivity))
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_sub hL0, show s / 2 - s = -(s / 2) by ring]
private lemma tendsto_rpow_half_add_mul_log_div {α p a b : ℝ} (hα : 0 < α) (hp : 0 ≤ p) :
    Tendsto (fun L : ℝ ↦
      a * ((L ^ (α + (1 / 2 : ℝ)) + b) * (1 + max 0 (Real.log L)) ^ p / L ^ (1 + α)))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun L : ℝ ↦
      a * ((1 + max 0 (Real.log L)) ^ p / L ^ (1 / 2 : ℝ)) +
      (a * b) * ((1 + max 0 (Real.log L)) ^ p / L ^ (1 + α))) atTop (𝓝 0) := by
    simpa using ((tendsto_one_add_max_log_rpow_div_rpow (by norm_num : (0 : ℝ) < 1 / 2) hp
      ).const_mul a).add ((tendsto_one_add_max_log_rpow_div_rpow (by linarith : 0 < 1 + α)
        hp).const_mul (a * b))
  refine hsum.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun L hL ↦ ?_)
  have hL0 : 0 < L := by linarith
  have hsq : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by rw [sq, ← Real.rpow_add hL0]; norm_num
  dsimp only; rw [Real.rpow_add hL0 α (1 / 2), Real.rpow_add hL0 1 α, Real.rpow_one]
  field_simp [hL0.ne', (Real.rpow_pos_of_pos hL0 α).ne', (Real.rpow_pos_of_pos hL0 (1 / 2)).ne']
  linear_combination -a * L ^ α * hsq
private lemma trajLaw_action_succ_le_stopIdx_inter {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    (r : ℕ) (x : Fin (K + 1)) {A : Set (Iic r → StepCoord K 𝒴 𝒵)} (hA : MeasurableSet A) :
    (trajLaw π ν q) {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω ∧
        frestrictLe r ω ∈ A} =
      ∫⁻ h in A ∩ {h | π.hasStopped r (alicePrefix r h) = false},
        (π.ctrlStep r (alicePrefix r h)) {x} ∂((trajLaw π ν q).map (frestrictLe r)) := by
  let H_ns : Set (Iic r → StepCoord K 𝒴 𝒵) := {h | π.hasStopped r (alicePrefix r h) = false}
  have hH_ns : MeasurableSet H_ns :=
    ((π.measurable_hasStopped r).comp (measurable_alicePrefix r)) (measurableSet_singleton false)
  let S : Set ((Iic r → StepCoord K 𝒴 𝒵) × StepCoord K 𝒴 𝒵) := {p | p.2.1 = x ∧ p.1 ∈ A ∩ H_ns}
  have hS : MeasurableSet S := ((measurable_fst.comp measurable_snd)
    (measurableSet_singleton x)).inter (measurable_fst (hA.inter hH_ns))
  have hpre : {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω (r + 1)).1 = x ∧
        ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω ∧ frestrictLe r ω ∈ A} =
      (fun ω ↦ (frestrictLe r ω, ω (r + 1))) ⁻¹' S := by
    ext ω
    have hstop : ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω ↔
        π.hasStopped r (alicePrefix r (frestrictLe r ω)) = false := by
      rw [← π.notStoppedBefore_frestrictLe_iff (r + 1) ω, π.notStoppedBefore_succ_iff r]; rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_inter_iff, H_ns, hstop]; tauto
  rw [hpre, ← Measure.map_apply ((measurable_frestrictLe r).prodMk (measurable_pi_apply (r + 1)))
      hS, trajLaw_def, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    ← trajLaw_def, Measure.compProd_apply hS, ← lintegral_indicator (hA.inter hH_ns)]
  refine lintegral_congr_ae (ae_of_all _ fun h ↦ ?_)
  by_cases hh : h ∈ A ∩ H_ns
  · simp only [Set.indicator_of_mem hh]
    rw [show Prod.mk h ⁻¹' S = Prod.fst ⁻¹' ({x} : Set (Fin (K + 1))) from
        Set.ext fun _ ↦ ⟨And.left, fun hs ↦ ⟨hs, hh⟩⟩,
      stepKernel_def, Kernel.compProd_apply (measurable_fst (measurableSet_singleton x)),
      Kernel.comap_apply, π.effectiveCtrl_apply_of_not_hasStopped hh.2, lintegral_fintype,
      Finset.sum_eq_single x]
    · rw [Kernel.comap_apply, obsKernel_apply, show Prod.mk x ⁻¹' (Prod.fst ⁻¹' ({x} : Set
        (Fin (K + 1)))) = (Set.univ : Set (𝒴 × 𝒵)) from by ext ⟨y, z⟩; simp, measure_univ, one_mul]
    · intro y _ hyx; rw [Kernel.comap_apply, obsKernel_apply,
        show Prod.mk y ⁻¹' (Prod.fst ⁻¹' ({x} : Set (Fin (K + 1)))) = (∅ : Set (𝒴 × 𝒵)) from by
          ext ⟨a, b⟩; simp [hyx], measure_empty, zero_mul]
    · exact fun hnot ↦ absurd (Finset.mem_univ x) hnot
  · simp only [Set.indicator_of_notMem hh]
    rw [show Prod.mk h ⁻¹' S = ∅ from Set.ext fun _ ↦ ⟨fun hs ↦ hh hs.2, False.elim⟩, measure_empty]
private lemma measurable_infDist_empBandit' {K : ℕ} (V : GaussianBandit K) (r : ℕ) :
    Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦ V.infDist (empBandit r h) := by
  rw [show (fun h ↦ V.infDist (empBandit r h)) = fun h ↦ dist V (empBandit r h) from
    funext fun h ↦ (dist_gaussianBandit_eq_infDist V _).symm]
  exact ((continuous_const (y := V)).dist continuous_id).measurable.comp (measurable_empBandit r)
private lemma infDist_symm {K : ℕ} (V₁ V₂ : GaussianBandit K) : V₁.infDist V₂ = V₂.infDist V₁ := by
  rw [← dist_gaussianBandit_eq_infDist, ← dist_gaussianBandit_eq_infDist, dist_comm]
private lemma trajLaw_action_eq_inter_le_stopIdx {K : ℕ} {𝒴 𝒵 Dec : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
    (π : Policy K 𝒴 Dec) (ν : Fin (K + 1) → Measure 𝒴) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (ν x)] [∀ x, IsProbabilityMeasure (q x)]
    {x : Fin (K + 1)} (hx : x ≠ 0) (r : ℕ) :
    (trajLaw π ν q) {ω | (ω r).1 = x} =
      (trajLaw π ν q) {ω | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω} := by
  refine measure_congr ?_
  filter_upwards [trajLaw_ae_stopped_eq_zero π ν q] with ω hω
  exact ⟨fun hrx ↦ ⟨hrx, by by_contra! hlt; exact hx (hrx.symm.trans (hω r hlt))⟩, And.left⟩
variable {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
private lemma trajLaw_action_succ_le_upper
    {π : Policy K ℝ (Fin (K + 1))} {P : GaussianBandit K → Measure (Fin (K + 1))}
    [∀ V', IsProbabilityMeasure (P V')] (hctrl : ∀ r h, π.ctrlStep r h = P (empBandit r h))
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {x : Fin (K + 1)} {u : ℝ} (hu : 0 ≤ u) (hub : ∀ V', (P V').real {x} ≤ u) (r : ℕ) :
    (trajLaw π V.armLaw q).real
        {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} ≤ u := by
  have heq := trajLaw_action_succ_le_stopIdx_inter π V.armLaw q r x MeasurableSet.univ
  simp only [Set.mem_univ, and_true, Set.univ_inter] at heq; rw [Measure.real_def, heq]
  have hle : ∫⁻ h in {h | π.hasStopped r (alicePrefix r h) = false},
        (π.ctrlStep r (alicePrefix r h)) {x} ∂((trajLaw π V.armLaw q).map (frestrictLe r)) ≤
      ENNReal.ofReal u :=
    (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal u)
      (((π.measurable_hasStopped r).comp (measurable_alicePrefix r))
        (measurableSet_singleton false)) fun h _ ↦ by
        rw [hctrl r (alicePrefix r h), ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (hub _)).trans
      (by rw [setLIntegral_const]; exact mul_le_of_le_one_right bot_le prob_le_one)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hu)
private lemma trajLaw_action_succ_ball_bounds
    {π : Policy K ℝ (Fin (K + 1))} {P : GaussianBandit K → Measure (Fin (K + 1))}
    [∀ V', IsProbabilityMeasure (P V')] (hctrl : ∀ r h, π.ctrlStep r h = P (empBandit r h))
    (V : GaussianBandit K) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {x : Fin (K + 1)} {ε c_lo c_hi : ℝ} (hc_lo : 0 ≤ c_lo) (hc_hi : 0 ≤ c_hi)
    (hball : ∀ V', V.infDist V' ≤ ε → c_lo ≤ (P V').real {x} ∧ (P V').real {x} ≤ c_hi) (r : ℕ) :
    (trajLaw π V.armLaw q).real
        {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} ≤
      c_hi * (trajLaw π V.armLaw q).real {ω | ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} +
        (trajLaw π.dummyPolicy V.armLaw q).real
          {ω | ε < V.infDist (empBandit r (aliceHist r ω))} ∧
    c_lo * ((trajLaw π V.armLaw q).real {ω | ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} -
        (trajLaw π.dummyPolicy V.armLaw q).real
          {ω | ε < V.infDist (empBandit r (aliceHist r ω))}) ≤
      (trajLaw π V.armLaw q).real
        {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} := by
  let μ := trajLaw π V.armLaw q; let μ₀ := trajLaw π.dummyPolicy V.armLaw q
  let μr := μ.map (frestrictLe r)
  let A : Set (Iic r → StepCoord K ℝ 𝒵) := {h | V.infDist (empBandit r (alicePrefix r h)) ≤ ε}
  let H_ns : Set (Iic r → StepCoord K ℝ 𝒵) := {h | π.hasStopped r (alicePrefix r h) = false}
  have hA : MeasurableSet A :=
    measurableSet_le ((measurable_infDist_empBandit' V r).comp (measurable_alicePrefix r))
      measurable_const
  have hH_ns : MeasurableSet H_ns :=
    ((π.measurable_hasStopped r).comp (measurable_alicePrefix r)) (measurableSet_singleton false)
  have hH_eq : μr H_ns = μ {ω | ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} := by
    rw [Measure.map_apply (measurable_frestrictLe r) hH_ns]; congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, H_ns]
    rw [← π.notStoppedBefore_frestrictLe_iff (r + 1) ω, π.notStoppedBefore_succ_iff r]; rfl
  have hAc_le : μr (Aᶜ ∩ H_ns) ≤ μ₀ {ω | ε < V.infDist (empBandit r (aliceHist r ω))} := by
    rw [Measure.map_apply (measurable_frestrictLe r) (hA.compl.inter hH_ns),
      trajLaw_eq_dummyPolicy_of_le_stopIdx π V.armLaw q (hA.compl.inter hH_ns) (fun h ⟨_,
        hns⟩ k hk ↦
        by by_contra htf
           have ht := (π.hasStopped_eq_true_iff r _).mpr
             ⟨k, hk.le, Bool.eq_true_of_not_eq_false htf⟩
           simp [H_ns] at hns; simp [hns] at ht)]
    exact measure_mono fun ω hω ↦ show ε < V.infDist (empBandit r (aliceHist r ω)) from
      lt_of_not_ge hω.1
  have hfull := trajLaw_action_succ_le_stopIdx_inter π V.armLaw q r x MeasurableSet.univ
  simp only [Set.mem_univ, and_true, Set.univ_inter] at hfull
  have hgood := trajLaw_action_succ_le_stopIdx_inter π V.armLaw q r x hA
  have hbad := trajLaw_action_succ_le_stopIdx_inter π V.armLaw q r x hA.compl
  have hunion_eq : (A ∩ H_ns) ∪ (Aᶜ ∩ H_ns) = H_ns := by ext; simp; tauto
  have hdisj : Disjoint (A ∩ H_ns) (Aᶜ ∩ H_ns) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hsplit : μ {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} =
      μ {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω ∧ frestrictLe r ω ∈ A} +
      μ {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω ∧
        frestrictLe r ω ∈ Aᶜ} := by
    rw [hfull, hgood, hbad, ← lintegral_union (hA.compl.inter hH_ns) hdisj, hunion_eq]
  have hgood_ub : μ {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω ∧
        frestrictLe r ω ∈ A} ≤
      ENNReal.ofReal c_hi * μ {ω | ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} := by
    rw [hgood, ← hH_eq, ← setLIntegral_const]
    exact (setLIntegral_mono' (hA.inter hH_ns) fun h hh ↦ by
      rw [hctrl r (alicePrefix r h), ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hball _ hh.1).2).trans
      (lintegral_mono_set Set.inter_subset_right)
  have hbad_ub : μ {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω ∧
        frestrictLe r ω ∈ Aᶜ} ≤ μ₀ {ω | ε < V.infDist (empBandit r (aliceHist r ω))} := by
    rw [hbad]; exact (setLIntegral_mono' (hA.compl.inter hH_ns) fun _ _ ↦ prob_le_one).trans
      (by simpa using hAc_le)
  have hgood_lb : ENNReal.ofReal c_lo * μr (A ∩ H_ns) ≤
      μ {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} := by
    rw [← setLIntegral_const]
    exact ((setLIntegral_mono' (hA.inter hH_ns) fun h hh ↦ by
      rw [hctrl r (alicePrefix r h), ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hball _ hh.1).1).trans_eq hgood.symm).trans
      (measure_mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  constructor
  · have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), measure_ne_top _ _⟩)
      (hsplit ▸ add_le_add hgood_ub hbad_ub)
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (measure_ne_top _ _), ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_hi] at hto
  · have hto := ENNReal.toReal_mono (measure_ne_top _ _) hgood_lb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_lo] at hto
    have hpart_r : μr.real H_ns = μr.real (A ∩ H_ns) + μr.real (Aᶜ ∩ H_ns) := by
      have hpart : μr H_ns = μr (A ∩ H_ns) + μr (Aᶜ ∩ H_ns) := by
        rw [← measure_union hdisj (hA.compl.inter hH_ns), hunion_eq]
      rw [Measure.real_def, hpart,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; rfl
    have hAc_r : μr.real (Aᶜ ∩ H_ns) ≤ μ₀.real {ω | ε < V.infDist (empBandit r (aliceHist r ω))} :=
      ENNReal.toReal_mono (measure_ne_top _ _) hAc_le
    have hH_r : μr.real H_ns = μ.real {ω | ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} :=
      congrArg ENNReal.toReal hH_eq
    change c_lo * μr.real (A ∩ H_ns) ≤ _ at hto
    exact (mul_le_mul_of_nonneg_left (by linarith only [hpart_r, hAc_r, hH_r]) hc_lo).trans hto
private lemma exists_min_pull_lower_bound (hK : 1 ≤ K) {π : ℝ → Policy K ℝ (Fin (K + 1))}
    {V : GaussianBandit K} {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hconf : confidenceOk π V q) (hPac : UniformlyPacP2 π V q)
    (hfin : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫⁻ ω, stopTimeENNReal (π δ) ω ∂trajLaw (π δ) V.armLaw q) ≠ ∞) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : Fin (K + 1), x ≠ 0 →
      c_min * |Real.log δ| ≤
        (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal := by
  let S := Finset.univ.erase (0 : Fin (K + 1))
  have hSne : S.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
    Finset.mem_univ _⟩⟩
  choose cf hcf_pos hcf_ev using fun x (hx : x ∈ S) ↦
    expected_pulls_ge_const_mul_abs_log hbest q hconf hPac hfin (Finset.mem_erase.mp hx).1
  let c_min : ℝ := S.inf' hSne fun x ↦ if hx : x ∈ S then cf x hx else 1
  have hfin_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : Fin (K + 1), (hx : x ∈ S) →
      cf x hx * |Real.log δ| ≤
        (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal :=
    eventually_all.mpr fun x ↦ by
      by_cases hx : x ∈ S
      · exact (hcf_ev x hx).mono fun δ hδ _ ↦ hδ
      · exact Eventually.of_forall fun _ h ↦ absurd h hx
  refine ⟨c_min, (Finset.lt_inf'_iff hSne).mpr fun x hx ↦ by simp [hx, hcf_pos x hx],
    hfin_ev.mono fun δ hδ x hx0 ↦ ?_⟩
  have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
  have hcle := Finset.inf'_le (s := S) (f := fun y ↦ if hy : y ∈ S then cf y hy else 1) hxS
  simp only [hxS, ↓reduceDIte] at hcle
  exact (mul_le_mul_of_nonneg_right hcle (abs_nonneg _)).trans (hδ x hxS)
private lemma pulls_upper_at_delta {π : Policy K ℝ (Fin (K + 1))}
    {P : GaussianBandit K → Measure (Fin (K + 1))} [∀ V', IsProbabilityMeasure (P V')]
    (hctrl : ∀ r h, π.ctrlStep r h = P (empBandit r h)) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hfin : (∫⁻ ω, stopTimeENNReal π ω ∂trajLaw π V.armLaw q) ≠ ∞)
    {x : Fin (K + 1)} {ε u_hi p_min c_hi : ℝ}
    (hε : 0 < ε) (hu_hi : 0 ≤ u_hi) (hp_min : 0 < p_min) (hc_hi : 0 ≤ c_hi)
    (hlo : ∀ V' (y : Fin (K + 1)), y ≠ 0 → p_min ≤ (P V').real {y})
    (hub : ∀ V', (P V').real {x} ≤ u_hi)
    (hball : ∀ V', V.infDist V' ≤ ε → (P V').real {x} ≤ c_hi) (R₀ : ℕ) :
    (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π V.armLaw q).toReal ≤
      (1 + (R₀ : ℝ) * u_hi) +
        (∑' j : ℕ, (trajLaw π.dummyPolicy V.armLaw q).real
          {ω | ε < V.infDist (empBandit (R₀ + j) (aliceHist (R₀ + j) ω))}) +
        c_hi * expectedStopTime π V.armLaw q := by
  let μ := trajLaw π V.armLaw q
  have hsumm_tau : Summable fun r : ℕ ↦ μ.real {ω | (r : WithTop ℕ) ≤ π.stopIdx ω} :=
    ENNReal.summable_toReal (by rwa [← lintegral_stopTimeENNReal_eq_tsum])
  have hsumm_pull : Summable fun r : ℕ ↦
      μ.real {ω | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω} :=
    hsumm_tau.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun r ↦
      measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
  have hhead : ∑ r ∈ Finset.range (R₀ + 1),
      μ.real {ω | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω} ≤ 1 + (R₀ : ℝ) * u_hi := by
    rw [Finset.sum_range_succ']
    exact (add_le_add ((Finset.sum_le_sum (g := fun _ ↦ u_hi) fun r _ ↦
      trajLaw_action_succ_le_upper hctrl V q hu_hi hub r).trans_eq (by simp))
      measureReal_le_one).trans_eq (add_comm _ _)
  have hsumm_g := summable_dummy_infDist_tail π V q hp_min hε
    (fun r h y hy ↦ by rw [hctrl r h]; exact hlo _ y hy) R₀
  have hsumm_shift : Summable fun j : ℕ ↦
      c_hi * μ.real {ω | ((R₀ + j + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} :=
    (((summable_nat_add_iff (R₀ + 1)).mpr hsumm_tau).congr fun j ↦ by
      rw [show j + (R₀ + 1) = R₀ + j + 1 by omega]).mul_left _
  have htail := Summable.tsum_le_tsum (fun j ↦ by
      rw [show j + (R₀ + 1) = (R₀ + j) + 1 by omega]
      exact (trajLaw_action_succ_ball_bounds hctrl V q le_rfl hc_hi
        (fun V' hV' ↦ ⟨measureReal_nonneg, hball V' hV'⟩) (R₀ + j)).1)
    ((summable_nat_add_iff (R₀ + 1)).mpr hsumm_pull) (hsumm_shift.add hsumm_g)
  rw [hsumm_shift.tsum_add hsumm_g, tsum_mul_left] at htail
  have htau_tail : (∑' j : ℕ, μ.real {ω | ((R₀ + j + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω}) ≤
      expectedStopTime π V.armLaw q := by
    rw [expectedStopTime_def, lintegral_stopTimeENNReal_eq_tsum,
      ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _,
      show (∑' r : ℕ, (μ {ω | (r : WithTop ℕ) ≤ π.stopIdx ω}).toReal) =
        ∑' r : ℕ, μ.real {ω | (r : WithTop ℕ) ≤ π.stopIdx ω} from rfl,
      ← hsumm_tau.sum_add_tsum_nat_add (R₀ + 1),
      tsum_congr fun j ↦ by rw [show R₀ + j + 1 = j + (R₀ + 1) by omega]]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  rw [show (∫⁻ ω, π.stoppedArmPulls x ω ∂μ).toReal =
      ∑' r : ℕ, μ.real {ω | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω} from by
    rw [lintegral_stoppedArmPulls_eq_tsum, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]; rfl,
    ← hsumm_pull.sum_add_tsum_nat_add (R₀ + 1)]
  linarith [mul_le_mul_of_nonneg_left htau_tail hc_hi]

/-- **Equation `(1324)`**: under `IsBanditControlPolicy`, `UniformlyPacP2`, `confidenceOk`, and
finite expected stopping time, for every `ε > 0`, eventually as `δ → 0+`, every active arm `x ≠ 0`
satisfies `𝔼[T_x(τ)] ≤ (1 + D ε) (1 + ε) P_{δ, V}(x) 𝔼[τ]`. -/
theorem expected_pulls_le_control_mul_expected_stopTime (hK : 1 ≤ K)
    {π : ℝ → Policy K ℝ (Fin (K + 1))} {P : ℝ → GaussianBandit K → Measure (Fin (K + 1))}
    [∀ δ V', IsProbabilityMeasure (P δ V')] {V : GaussianBandit K} {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hconf : confidenceOk π V q) (hPac : UniformlyPacP2 π V q)
    (hfin : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫⁻ ω, stopTimeENNReal (π δ) ω ∂trajLaw (π δ) V.armLaw q) ≠ ∞)
    (hCtrl : IsBanditControlPolicy π P) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : Fin (K + 1), x ≠ 0 →
      (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal ≤
        (1 + D * ε) * (1 + ε) * (P δ V).real {x} * expectedStopTime (π δ) V.armLaw q := by
  obtain ⟨hctrl, _, ⟨D, hD, hlip⟩, ⟨α, p, c_lo, c_hi, hα, hp, hc_lo, hc_hi, hlo, hhi⟩⟩ := hCtrl
  refine ⟨D, hD, fun ε hε ↦ ?_⟩
  have htsum_lim := lem_bandit_0_tsum_of_eventually hK V q P π hctrl hα hp hc_lo hc_hi hlo hhi
    hε (by norm_num : (0 : ℝ) < 1 / 2) 0
  simp only [Real.rpow_zero, one_mul] at htsum_lim
  have hR0_lim : Tendsto (fun δ : ℝ ↦
      (1 + ((Nat.ceil (|Real.log δ| ^ (α + (1 / 2 : ℝ))) : ℝ)) *
        (c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p /
          (max 1 |Real.log δ|) ^ α)) / |Real.log δ|) (𝓝[>] 0) (𝓝 0) := by
    have hlog_div : Tendsto (fun L : ℝ ↦
        (1 + (L ^ (α + (1 / 2 : ℝ)) + 1) *
          (c_hi * (1 + max 0 (Real.log L)) ^ p / L ^ α)) / L) atTop (𝓝 0) := by
      have hsum : Tendsto (fun L : ℝ ↦ 1 / L + c_hi * ((L ^ (α + (1 / 2 : ℝ)) + 1) *
          (1 + max 0 (Real.log L)) ^ p / L ^ (1 + α))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add
          (tendsto_rpow_half_add_mul_log_div (a := c_hi) (b := 1) hα hp)
      refine hsum.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun L hL ↦ ?_)
      have hL0 : 0 < L := by linarith
      dsimp only; rw [Real.rpow_add hL0 1 α, Real.rpow_one]
      field_simp [hL0.ne', (Real.rpow_pos_of_pos hL0 α).ne']
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (hlog_div.comp tendsto_abs_log_nhdsGT_zero')
    filter_upwards [tendsto_abs_log_nhdsGT_zero'.eventually (eventually_ge_atTop (1 : ℝ))]
      with δ hL1
    simp only [Function.comp_apply, max_eq_right hL1]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity)).le (by positivity))) (by positivity)
  obtain ⟨c_min, hc_min_pos, hlow_ev⟩ := exists_min_pull_lower_bound hK hbest q hconf hPac hfin
  have herr_lim : Tendsto (fun δ : ℝ ↦
      ((1 + ((Nat.ceil (|Real.log δ| ^ (α + (1 / 2 : ℝ))) : ℝ)) *
        (c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p /
          (max 1 |Real.log δ|) ^ α)) +
        ∑' j : ℕ, (trajLaw (π δ).dummyPolicy V.armLaw q).real
          {ω | ε < V.infDist (empBandit (Nat.ceil (|Real.log δ| ^ (α + (1 / 2 : ℝ))) + j)
            (aliceHist (Nat.ceil (|Real.log δ| ^ (α + (1 / 2 : ℝ))) + j) ω))}) /
        (c_min * |Real.log δ|)) (𝓝[>] 0) (𝓝 0) := by
    have hsum := (hR0_lim.add (htsum_lim.div_atTop tendsto_abs_log_nhdsGT_zero')).div_const c_min
    simp only [add_zero, zero_div] at hsum; exact hsum.congr fun _ ↦ by ring
  filter_upwards [hlip, hlo, hhi, hfin, hlow_ev,
    tendsto_abs_log_nhdsGT_zero'.eventually (eventually_gt_atTop (0 : ℝ)),
    herr_lim.eventually (Iic_mem_nhds (by positivity : 0 < ε / (1 + ε)))]
    with δ hlipδ hloδ hhiδ hfinδ hlowδ hLpos herrδ x hx0
  let p_min : ℝ := c_lo / ((max 1 |Real.log δ|) ^ α *
    (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p)
  have hpV_pos : 0 < (P δ V).real {x} := lt_of_lt_of_le (by positivity : 0 < p_min) (hloδ V x hx0)
  have hcomb := pulls_upper_at_delta (hctrl δ) V q hfinδ hε
    (by positivity : 0 ≤ c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p /
      (max 1 |Real.log δ|) ^ α) (by positivity : 0 < p_min)
    (by positivity : 0 ≤ (1 + D * ε) * (P δ V).real {x}) hloδ (fun V' ↦ hhiδ V' x hx0)
    (fun V' hV' ↦ by
      have h1 := (abs_le.mp (hlipδ V' V x x hx0 hx0).1).2; rw [infDist_symm V' V] at h1
      exact (div_le_iff₀ hpV_pos).mp (by linarith [mul_le_mul_of_nonneg_left hV' hD.le]))
    (Nat.ceil (|Real.log δ| ^ (α + (1 / 2 : ℝ))))
  have herr_pull := ((div_le_iff₀ (mul_pos hc_min_pos hLpos)).mp herrδ).trans
    (mul_le_mul_of_nonneg_left (hlowδ x hx0) (by positivity))
  have hmain : (1 / (1 + ε)) * (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal ≤
      (1 + D * ε) * (P δ V).real {x} * expectedStopTime (π δ) V.armLaw q := by
    have hsub : 1 - ε / (1 + ε) = 1 / (1 + ε) := by
      field_simp [(by positivity : 0 < 1 + ε).ne']; ring
    linarith [hcomb, herr_pull, show (1 - ε / (1 + ε)) *
        (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal =
      (1 / (1 + ε)) * (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal by
        rw [hsub]]
  exact ((div_le_iff₀' (by positivity : 0 < 1 + ε)).mp
    ((one_div_mul_eq_div _ _).symm.trans_le hmain)).trans_eq (by ring)
end ActionProbAndPullBounds

section Theorem4Converse
private noncomputable def unifNonNullWeights' (K : ℕ) : Fin (K + 1) → ℝ≥0 :=
  fun x ↦ if x = 0 then 0 else (K : ℝ≥0)⁻¹
private lemma unifNonNullWeights'_isNonNullWeights {K : ℕ} (hK : 1 ≤ K) :
    IsNonNullWeights (unifNonNullWeights' K) := by
  refine ⟨by simp [unifNonNullWeights'], ?_⟩; rw [Fin.sum_univ_succ]
  simp [unifNonNullWeights', Fin.succ_ne_zero,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (K : ℝ≥0) ≠ 0)]

section AvgMarginal
variable {K : ℕ} {𝒴 𝒵 Dec : Type*} [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [MeasurableSpace Dec]
  (π₀ : Policy K 𝒴 Dec) (ν₀ : Fin (K + 1) → Measure 𝒴) (q₀ : Fin (K + 1) → Measure 𝒵)
  [∀ x, IsProbabilityMeasure (ν₀ x)] [∀ x, IsProbabilityMeasure (q₀ x)]
private noncomputable def avgActionMarginal' (m : ℕ) (x : Fin (K + 1)) : ℝ≥0 :=
  (m : ℝ≥0)⁻¹ * ∑ j : Fin m, ((trajLaw π₀ ν₀ q₀) {ω | (ω j.1).1 = x}).toNNReal
private noncomputable def avgNonNullAlpha' (m : ℕ) : ℝ≥0 :=
  ∑ x ∈ Finset.univ.erase 0, avgActionMarginal' π₀ ν₀ q₀ m x
private noncomputable def avgNonNullWeights' (m : ℕ) : Fin (K + 1) → ℝ≥0 :=
  if avgNonNullAlpha' π₀ ν₀ q₀ m = 0 then unifNonNullWeights' K
  else fun x ↦ if x = 0 then 0 else avgActionMarginal' π₀ ν₀ q₀ m x / avgNonNullAlpha' π₀ ν₀ q₀ m
private lemma avgMarginal_zLaw_eq_mix' (hK : 1 ≤ K) {m : ℕ} (hm : 0 < m) :
    avgNonNullAlpha' π₀ ν₀ q₀ m ≤ 1 ∧ IsNonNullWeights (avgNonNullWeights' π₀ ν₀ q₀ m) ∧
      avgMarginal (zLaw π₀ ν₀ q₀ m) = (1 - avgNonNullAlpha' π₀ ν₀ q₀ m) • q₀ 0 +
        avgNonNullAlpha' π₀ ν₀ q₀ m • nonNullMix (avgNonNullWeights' π₀ ν₀ q₀ m) q₀ ∧
      (∀ x ≠ (0 : Fin (K + 1)),
        (m : ℝ) * (avgNonNullAlpha' π₀ ν₀ q₀ m : ℝ) * (avgNonNullWeights' π₀ ν₀ q₀ m x : ℝ) =
          ∑ j : Fin m, (trajLaw π₀ ν₀ q₀).real {ω | (ω j.1).1 = x}) := by
  let p_bar := avgActionMarginal' π₀ ν₀ q₀ m
  set α_bar := avgNonNullAlpha' π₀ ν₀ q₀ m; set w_bar := avgNonNullWeights' π₀ ν₀ q₀ m
  have hsum_j (j : Fin m) :
      ∑ x : Fin (K + 1), ((trajLaw π₀ ν₀ q₀) {ω | (ω j.1).1 = x}).toNNReal = 1 :=
    NNReal.coe_injective <| by
      simp only [NNReal.coe_sum, NNReal.coe_one]
      rw [show (∑ x : Fin (K + 1), (((trajLaw π₀ ν₀ q₀) {ω | (ω j.1).1 = x}).toNNReal : ℝ)) =
          ∑ x : Fin (K + 1), (trajLaw π₀ ν₀ q₀).real {ω | (ω j.1).1 = x} from rfl,
        ← measureReal_biUnion_finset (s := Finset.univ)
          (f := fun x : Fin (K + 1) ↦ {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω j.1).1 = x})
          (fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ (h1 : _ = _) (h2 : _ = _) ↦
            h (h1.symm.trans h2))
          fun x _ ↦ (measurable_fst.comp (measurable_pi_apply j.1)) (measurableSet_singleton x),
        show (⋃ x ∈ Finset.univ, {ω : ℕ → StepCoord K 𝒴 𝒵 | (ω j.1).1 = x}) = Set.univ from by
          ext; simp, probReal_univ]
  have hp_sum : ∑ x : Fin (K + 1), p_bar x = 1 := by
    dsimp only [p_bar, avgActionMarginal']; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hsum_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ≥0).mpr hm.ne')
  have hsplit : p_bar 0 + α_bar = 1 := by
    rw [← hp_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1)))]; rfl
  have hw_eq (h0 : α_bar ≠ 0) {x : Fin (K + 1)} (hx : x ≠ 0) : w_bar x = p_bar x / α_bar := by
    simp [w_bar, avgNonNullWeights', h0, hx, p_bar, α_bar]
  have hw_valid : IsNonNullWeights w_bar := by
    by_cases h0 : α_bar = 0
    · simpa [w_bar, avgNonNullWeights', h0, α_bar] using unifNonNullWeights'_isNonNullWeights hK
    · have hw0 : w_bar 0 = 0 := by simp [w_bar, avgNonNullWeights', h0, α_bar]
      refine ⟨hw0, ?_⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1))), hw0, zero_add,
        Finset.sum_congr rfl fun x hx ↦ hw_eq h0 (Finset.mem_erase.mp hx).1, ← Finset.sum_div]
      exact div_self h0
  have havg : avgMarginal (zLaw π₀ ν₀ q₀ m) = ∑ x : Fin (K + 1), p_bar x • q₀ x := by
    rw [avgMarginal_def, Fintype.card_fin]; simp_rw [zLaw_eval_eq_sum_action_prob π₀ ν₀ q₀]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; rfl
  refine ⟨hsplit ▸ le_add_self, hw_valid, ?_, fun x hx0 ↦ ?_⟩
  · rw [havg, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1))),
      (tsub_eq_of_eq_add hsplit.symm).symm]; congr 1
    by_cases h0 : α_bar = 0
    · rw [h0, zero_smul]; exact Finset.sum_eq_zero fun x hx ↦ by
        rw [le_antisymm ((Finset.single_le_sum (f := p_bar) (fun _ _ ↦ bot_le) hx).trans_eq h0)
          bot_le, zero_smul]
    · rw [nonNullMix_def, Finset.smul_sum, ← Finset.add_sum_erase _ _
        (Finset.mem_univ (0 : Fin (K + 1))), hw_valid.1, zero_smul, smul_zero, zero_add]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [smul_smul, hw_eq h0 (Finset.mem_erase.mp hx).1, mul_div_cancel₀ _ h0]
  · have hmp : (m : ℝ) * (p_bar x : ℝ) =
        ∑ j : Fin m, (trajLaw π₀ ν₀ q₀).real {ω | (ω j.1).1 = x} := by
      dsimp only [p_bar, avgActionMarginal']; push_cast
      field_simp [(Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0)]; rfl
    rw [← hmp]; by_cases h0 : α_bar = 0
    · have hp0 : p_bar x = 0 := le_antisymm ((Finset.single_le_sum (f := p_bar) (fun _ _ ↦ bot_le)
        (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩)).trans_eq h0) bot_le
      simp [h0, hp0]
    · rw [mul_assoc, ← NNReal.coe_mul, hw_eq h0 hx0, mul_div_cancel₀ _ h0]
end AvgMarginal
variable {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
private lemma expectedStopTime_lower_growth (hK : 1 ≤ K) {π : ℝ → Policy K ℝ (Fin (K + 1))}
    {P : ℝ → GaussianBandit K → Measure (Fin (K + 1))}
    {V : GaussianBandit K} {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hconf : confidenceOk π V q) (hPac : UniformlyPacP2 π V q)
    (hfin : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∫⁻ ω, stopTimeENNReal (π δ) ω ∂trajLaw (π δ) V.armLaw q) ≠ ∞)
    {α p c_hi : ℝ} (hc_hi : 0 < c_hi)
    (hhi : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ V' : GaussianBandit K, ∀ x : Fin (K + 1), x ≠ 0 →
      (P δ V').real {x} ≤
        c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p / (max 1 |Real.log δ|) ^ α)
    {D' : ℝ} (hD' : 0 < D')
    (h1324_1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : Fin (K + 1), x ≠ 0 →
      (∫⁻ ω, (π δ).stoppedArmPulls x ω ∂trajLaw (π δ) V.armLaw q).toReal ≤
        (1 + D' * 1) * (1 + 1) * (P δ V).real {x} * expectedStopTime (π δ) V.armLaw q) :
    ∃ c_E : ℝ, 0 < c_E ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      c_E * |Real.log δ| ^ (1 + α) / (1 + max 0 (Real.log |Real.log δ|)) ^ p ≤
        expectedStopTime (π δ) V.armLaw q := by
  let x₀ : Fin (K + 1) := ⟨1, by omega⟩
  have hx₀ : x₀ ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [x₀])
  obtain ⟨c_x, hc_x, hlow⟩ := expected_pulls_ge_const_mul_abs_log hbest q hconf hPac hfin hx₀
  refine ⟨c_x / (2 * (1 + D') * c_hi), by positivity, ?_⟩
  filter_upwards [tendsto_abs_log_nhdsGT_zero'.eventually (eventually_ge_atTop (1 : ℝ)),
    hlow, h1324_1, hhi] with δ hL1 hlowδ hbdδ hhiδ
  have hL0 : 0 < |Real.log δ| := by linarith
  have h3 : c_x * |Real.log δ| ≤
      2 * (1 + D') * (c_hi * (1 + max 0 (Real.log |Real.log δ|)) ^ p / |Real.log δ| ^ α) *
        expectedStopTime (π δ) V.armLaw q :=
    (hlowδ.trans (hbdδ x₀ hx₀)).trans <| by
      rw [show (1 + D' * 1) * (1 + 1) = 2 * (1 + D') by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by simpa [max_eq_right hL1] using hhiδ V x₀ hx₀) (by positivity)) ENNReal.toReal_nonneg
  have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hL0.le α)
  rw [show 2 * (1 + D') * (c_hi * (1 + max 0 (Real.log |Real.log δ|)) ^ p / |Real.log δ| ^ α) *
      expectedStopTime (π δ) V.armLaw q * |Real.log δ| ^ α = (2 * (1 + D') * c_hi) *
      (expectedStopTime (π δ) V.armLaw q * (1 + max 0 (Real.log |Real.log δ|)) ^ p) by
    field_simp [(Real.rpow_pos_of_pos hL0 α).ne']] at hmul
  rw [Real.rpow_add hL0, Real.rpow_one, div_le_iff₀ (by positivity)]
  exact (show c_x / (2 * (1 + D') * c_hi) * (|Real.log δ| * |Real.log δ| ^ α) =
      c_x * |Real.log δ| * |Real.log δ| ^ α / (2 * (1 + D') * c_hi) by ring).trans_le
    ((div_le_iff₀' (by positivity : 0 < 2 * (1 + D') * c_hi)).mpr hmul)
private lemma exists_stopTime_gt_lt_kappa (π : Policy K ℝ (Fin (K + 1))) (V : GaussianBandit K)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hfin : (∫⁻ ω, stopTimeENNReal π ω ∂trajLaw π V.armLaw q) ≠ ∞) {κ : ℝ} (hκ0 : 0 < κ) :
    ∃ a : ℕ, (trajLaw π V.armLaw q).real {ω | (a : WithTop ℕ) < π.stopTime ω} < κ := by
  let E := expectedStopTime π V.armLaw q; let a : ℕ := Nat.floor (E / κ) + 1
  have ha_gt : E / κ < (a : ℝ) := by push_cast [a]; exact Nat.lt_floor_add_one (E / κ)
  refine ⟨a, ?_⟩
  have hmeas : Measurable (stopTimeENNReal π (𝒵 := 𝒵)) := by
    rw [show (stopTimeENNReal π (𝒵 := 𝒵)) = fun ω ↦ ∑' r : ℕ,
        ({ω' : ℕ → StepCoord K ℝ 𝒵 | (r : WithTop ℕ) ≤ π.stopIdx ω'}).indicator 1 ω from
      funext fun ω ↦ by
        rw [stopTimeENNReal_eq_tsum]; exact tsum_congr fun r ↦ by split_ifs <;> simp_all]
    exact Measurable.tsum fun r ↦ measurable_const.indicator (measurableSet_le_stopIdx π r)
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 | (a : WithTop ℕ) < π.stopTime ω} ⊆
      {ω | (a : ℝ≥0∞) ≤ stopTimeENNReal π ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢; rw [stopTimeENNReal_def]
    cases hst : π.stopTime ω with
    | top => simp
    | coe n =>
      rw [hst] at hω; exact Nat.cast_le.mpr (Nat.cast_lt.mp (show (a : WithTop ℕ) < n from hω)).le
  have hreal := ENNReal.toReal_mono hfin ((mul_le_mul_of_nonneg_left (measure_mono hsub)
    bot_le).trans (mul_meas_ge_le_lintegral₀ hmeas.aemeasurable (a : ℝ≥0∞)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  change (a : ℝ) * (trajLaw π V.armLaw q).real {ω | (a : WithTop ℕ) < π.stopTime ω} ≤ E at hreal
  nlinarith [(div_lt_iff₀ hκ0).mp ha_gt]
private lemma thm4_at_delta (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η κ s D D' D_max : ℝ} (hη : 0 ≤ η) (hκ0 : 0 < κ) (hs0 : 0 < s) (hs8 : s < 1 / 8)
    (hD : 0 < D) (hD' : 0 < D') (hD_max : 0 < D_max)
    (hDε : D * (s / D_max) ≤ s) (hD'ε : D' * (s / D_max) ≤ s)
    {δ_bl : ℝ≥0} (hbl_lo : ∀ α : ℝ≥0, α ≤ δ_bl → ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      (1 - s) * ((α : ℝ) ^ 2 / 2) * (chiSqDiv (nonNullMix w q) (q 0)).toReal ≤
        (klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)).toReal)
    {π : Policy K ℝ (Fin (K + 1))} {P : GaussianBandit K → Measure (Fin (K + 1))}
    [∀ V', IsProbabilityMeasure (P V')] (hctrl : ∀ r h, π.ctrlStep r h = P (empBandit r h))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hfin : (∫⁻ ω, stopTimeENNReal π ω ∂trajLaw π V.armLaw q) ≠ ∞)
    (halt_pulls : -Real.log (4 * δ) ≤ gaussianAltValue V (fun x ↦ if x = 0 then 0 else
      (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π V.armLaw q).toNNReal))
    (hlip : ∀ V' V'' : GaussianBandit K, ∀ x x' : Fin (K + 1), x ≠ 0 → x' ≠ 0 →
      |(P V').real {x} / (P V'').real {x} - 1| ≤ D * V'.infDist V'' ∧
      |(P V').real {x} / (P V').real {x'} - 1| ≤ D)
    {p_min u_hi : ℝ} (hp_min : 0 < p_min)
    (hlo : ∀ V' (x : Fin (K + 1)), x ≠ 0 → p_min ≤ (P V').real {x})
    (hhi : ∀ V' (x : Fin (K + 1)), x ≠ 0 → (P V').real {x} ≤ u_hi)
    (hhi_bl : (K : ℝ) * (4 * (1 + D') * u_hi) ≤ (δ_bl : ℝ))
    (h1324ε : ∀ x ≠ (0 : Fin (K + 1)),
      (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π V.armLaw q).toReal ≤
        (1 + D' * (s / D_max)) * (1 + s / D_max) * (P V).real {x} * expectedStopTime π V.armLaw q)
    (h1324_1 : ∀ x ≠ (0 : Fin (K + 1)),
      (∫⁻ ω, π.stoppedArmPulls x ω ∂trajLaw π V.armLaw q).toReal ≤
        (1 + D' * 1) * (1 + 1) * (P V).real {x} * expectedStopTime π V.armLaw q)
    (hE4 : 4 ≤ expectedStopTime π V.armLaw q)
    {R₀ : ℕ} (hR0_le : (R₀ : ℝ) + 2 ≤ (s / 4) * expectedStopTime π V.armLaw q)
    (hgen_le : (trajLaw π.dummyPolicy V.armLaw q).real
      {ω | ∃ t : ℕ, R₀ ≤ t ∧ s / D_max < V.infDist (empBandit t (aliceHist t ω))} ≤ s / 4)
    (hconc : (trajLaw π V.armLaw q).real
      {ω | s * expectedStopTime π V.armLaw q ≤
            |stopTimeReal π ω - expectedStopTime π V.armLaw q| ∨ π.stopTime ω = ⊤} <
      min (1 - κ) (s / 4))
    (hcov : klDiv (zLaw π V.armLaw q (tauSup π V q κ))
      (nullProdZ (q 0) (tauSup π V q κ)) < ENNReal.ofReal (η + s))
    (hlog4_le : -Real.log δ ≤ (1 + s) * (-Real.log (4 * δ))) (hlog4_pos : 0 < -Real.log (4 * δ)) :
    tauSup π V q κ ≠ 0 ∧ -Real.log δ / Real.sqrt (tauSup π V q κ : ℝ) ≤
      ((1 + s) / ((1 - s) * (1 - 2 * s) / ((1 + s) * (1 + s / D_max)))) *
        Real.sqrt (2 * (η + s) / (1 - s)) * p2OptValue V q := by
  let μ := trajLaw π V.armLaw q; let μ₀ := trajLaw π.dummyPolicy V.armLaw q
  let Eτ : ℝ := expectedStopTime π V.armLaw q; have hE_pos : 0 < Eτ := by linarith only [hE4]
  let m : ℕ := Nat.floor ((1 - s) * Eτ)
  have hm_le : (m : ℝ) ≤ (1 - s) * Eτ := Nat.floor_le (by nlinarith only [hs8, hE_pos])
  have hm_ge : (1 - s) * Eτ - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  have hm_ge_half : Eτ / 2 ≤ (m : ℝ) := by nlinarith only [hs8, hE4, hm_ge]
  have hm_pos : 0 < m := Nat.cast_pos (α := ℝ).mp (by linarith only [hE_pos, hm_ge_half])
  have hPm_le : μ.real {ω | π.stopTime ω ≤ (m : WithTop ℕ)} < min (1 - κ) (s / 4) :=
    (measureReal_mono (fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢
      cases hst : π.stopTime ω with
      | top => exact Or.inr rfl
      | coe n =>
        refine Or.inl ?_; rw [hst] at hω
        have hn : (n : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.mpr (Nat.cast_le.mp (show (n : WithTop ℕ) ≤ m from hω))
        rw [stopTimeReal_def, stopTimeENNReal_def, hst, ENNReal.toReal_natCast, abs_sub_comm,
          abs_of_nonneg (by nlinarith only [hs0, hE_pos, hm_le, hn])]
        nlinarith only [hs0, hE_pos, hm_le, hn]) (measure_ne_top _ _)).trans_lt hconc
  have hPm_gt : μ.real {ω | (m : WithTop ℕ) < π.stopTime ω} =
      1 - μ.real {ω | π.stopTime ω ≤ (m : WithTop ℕ)} := by
    have hms : MeasurableSet {ω : ℕ → StepCoord K ℝ 𝒵 | π.stopTime ω ≤ (m : WithTop ℕ)} := by
      rw [show {ω : ℕ → StepCoord K ℝ 𝒵 | π.stopTime ω ≤ (m : WithTop ℕ)} =
          {ω | (m : WithTop ℕ) ≤ π.stopIdx ω}ᶜ from by ext ω; simp [← Policy.stopTime_gt_iff]]
      exact (measurableSet_le_stopIdx π m).compl
    rw [show {ω : ℕ → StepCoord K ℝ 𝒵 | (m : WithTop ℕ) < π.stopTime ω} =
        {ω | π.stopTime ω ≤ (m : WithTop ℕ)}ᶜ from by ext ω; simp [not_le],
      probReal_compl_eq_one_sub hms]
  have hm_lt_tauSup : m < tauSup π V q κ :=
    le_tauSup_iff (by linarith only [hPm_gt, hPm_le.trans_le (min_le_left _ _)])
      (exists_stopTime_gt_lt_kappa π V q hfin hκ0)
  obtain ⟨_, hw_valid, havg_eq, hmw_eq⟩ := avgMarginal_zLaw_eq_mix' π V.armLaw q hK hm_pos
  set α_bar := avgNonNullAlpha' π V.armLaw q m; set w_bar := avgNonNullWeights' π V.armLaw q m
  have hsumm_tau : Summable fun r : ℕ ↦ μ.real {ω | (r : WithTop ℕ) ≤ π.stopIdx ω} :=
    ENNReal.summable_toReal (by rwa [← lintegral_stopTimeENNReal_eq_tsum])
  have hsumm_pull (x : Fin (K + 1)) : Summable fun r : ℕ ↦
      μ.real {ω | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω} :=
    hsumm_tau.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun r ↦
      measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
  have hα_le_bl : α_bar ≤ δ_bl := by
    rw [← NNReal.coe_le_coe]
    have hsum_le : (α_bar : ℝ) ≤
        ∑ _ ∈ Finset.univ.erase (0 : Fin (K + 1)), 4 * (1 + D') * u_hi := by
      dsimp only [α_bar, avgNonNullAlpha']; rw [NNReal.coe_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_; have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hsum_m : (m : ℝ) * (avgActionMarginal' π V.armLaw q m x : ℝ) ≤
          (∫⁻ ω, π.stoppedArmPulls x ω ∂μ).toReal := by
        rw [show (m : ℝ) * (avgActionMarginal' π V.armLaw q m x : ℝ) =
            ∑ r ∈ Finset.range m, μ.real {ω | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω} by
          dsimp only [avgActionMarginal']; push_cast
          field_simp [(Nat.cast_ne_zero.mpr hm_pos.ne' : (m : ℝ) ≠ 0)]
          rw [← Fin.sum_univ_eq_sum_range (fun r ↦
            μ.real {ω | (ω r).1 = x ∧ (r : WithTop ℕ) ≤ π.stopIdx ω})]
          refine Finset.sum_congr rfl fun j _ ↦ congrArg ENNReal.toReal
            (trajLaw_action_eq_inter_le_stopIdx π V.armLaw q hx0 j.1),
          lintegral_stoppedArmPulls_eq_tsum, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
        exact (hsumm_pull x).sum_le_tsum (Finset.range m) fun _ _ ↦ measureReal_nonneg
      have hbd1 : (m : ℝ) * (avgActionMarginal' π V.armLaw q m x : ℝ) ≤
          2 * (1 + D') * (P V).real {x} * Eτ := by
        have h2 := h1324_1 x hx0; dsimp only [Eτ]; linarith only [hsum_m, h2]
      exact (show (avgActionMarginal' π V.armLaw q m x : ℝ) ≤ 4 * (1 + D') * (P V).real {x} by
        nlinarith only [hbd1, hm_ge_half, hE_pos, hD',
          (avgActionMarginal' π V.armLaw q m x).coe_nonneg,
          measureReal_nonneg (μ := P V) (s := {x})]).trans
        (mul_le_mul_of_nonneg_left (hhi V x hx0) (by linarith only [hD']))
    rw [Finset.sum_const, card_erase_zero_fin', nsmul_eq_mul] at hsum_le; exact hsum_le.trans hhi_bl
  have hR0_lt_m : R₀ ≤ m - 1 := by
    have : R₀ + 1 ≤ m := by
      exact_mod_cast (by nlinarith only [hR0_le, hm_ge, hs8, hE4] : (R₀ : ℝ) + 1 ≤ (m : ℝ))
    omega
  let c_ratio : ℝ := (1 - s) * (1 - 2 * s) / ((1 + s) * (1 + s / D_max))
  have hc_ratio_pos : 0 < c_ratio :=
    div_pos (mul_pos (by linarith only [hs8]) (by linarith only [hs8])) (by positivity)
  have hmw_ge_pulls : ∀ x ≠ (0 : Fin (K + 1)), c_ratio *
      (∫⁻ ω, π.stoppedArmPulls x ω ∂μ).toReal ≤ (m : ℝ) * (α_bar : ℝ) * (w_bar x : ℝ) := by
    intro x hx0; have hpV_pos : 0 < (P V).real {x} := lt_of_lt_of_le hp_min (hlo V x hx0)
    have hball_lb : ∀ V', V.infDist V' ≤ s / D_max → (1 - s) * (P V).real {x} ≤ (P V').real {x} ∧
        (P V').real {x} ≤ (1 + s) * (P V).real {x} := fun V' hV' ↦ by
      have h1 := abs_le.mp (hlip V' V x x hx0 hx0).1; rw [infDist_symm V' V] at h1
      have hDε' : D * V.infDist V' ≤ s := (mul_le_mul_of_nonneg_left hV' hD.le).trans hDε
      exact ⟨(le_div_iff₀ hpV_pos).mp (by linarith only [h1.1, hDε']),
        (div_le_iff₀ hpV_pos).mp (by linarith only [h1.2, hDε'])⟩
    have hmw_lb : (1 - s) * (1 - 2 * s) * (P V).real {x} * Eτ ≤
        (m : ℝ) * (α_bar : ℝ) * (w_bar x : ℝ) := by
      rw [hmw_eq x hx0, Fin.sum_univ_eq_sum_range (fun r ↦ μ.real {ω | (ω r).1 = x})]
      have hsum_ico : ∑ r ∈ Finset.Ico R₀ (m - 1), μ.real {ω | (ω (r + 1)).1 = x} ≤
          ∑ r ∈ Finset.range m, μ.real {ω | (ω r).1 = x} := by
        rw [← Finset.sum_image (f := fun k ↦ μ.real {ω | (ω k).1 = x}) (g := (· + 1))
          fun _ _ _ _ h ↦ Nat.succ.inj h]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ measureReal_nonneg
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hr).2; omega)
      have hico_ge : ((m - 1 - R₀ : ℕ) : ℝ) * ((1 - s) * (P V).real {x} * (1 - s / 2)) ≤
          ∑ r ∈ Finset.range m, μ.real {ω | (ω r).1 = x} := by
        have hsum_ge : ∑ _ ∈ Finset.Ico R₀ (m - 1), (1 - s) * (P V).real {x} * (1 - s / 2) ≤
            ∑ r ∈ Finset.Ico R₀ (m - 1), μ.real {ω | (ω (r + 1)).1 = x} :=
          Finset.sum_le_sum fun r hr ↦ by
            have hr_mem := Finset.mem_Ico.mp hr
            have hmono : μ.real {ω | (m : WithTop ℕ) < π.stopTime ω} ≤
                μ.real {ω | ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} :=
              measureReal_mono (fun ω hω ↦ (Nat.cast_le.mpr (show r + 1 ≤ m by omega)).trans
                ((Policy.stopTime_gt_iff _).mp hω)) (measure_ne_top _ _)
            have hbad_r : μ₀.real {ω | s / D_max < V.infDist (empBandit r (aliceHist r ω))} ≤
                s / 4 :=
              (measureReal_mono (s₂ := {ω | ∃ t : ℕ, R₀ ≤ t ∧
                  s / D_max < V.infDist (empBandit t (aliceHist t ω))})
                (fun ω hω ↦ ⟨r, hr_mem.1, hω⟩) (measure_ne_top _ _)).trans hgen_le
            rw [show μ.real {ω | (ω (r + 1)).1 = x} =
                μ.real {ω | (ω (r + 1)).1 = x ∧ ((r + 1 : ℕ) : WithTop ℕ) ≤ π.stopIdx ω} from
              congrArg ENNReal.toReal (trajLaw_action_eq_inter_le_stopIdx π V.armLaw q hx0 (r + 1))]
            exact (mul_le_mul_of_nonneg_left (by
                linarith only [hmono, hbad_r, hPm_gt, hPm_le.trans_le (min_le_right _ _)])
              (mul_nonneg (by linarith only [hs8]) hpV_pos.le)).trans
              (trajLaw_action_succ_ball_bounds hctrl V q
                (mul_nonneg (by linarith only [hs8]) hpV_pos.le) (by positivity) hball_lb r).2
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_ge; exact hsum_ge.trans hsum_ico
      have hcard_ge : (1 - 5 * s / 4) * Eτ ≤ ((m - 1 - R₀ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hR0_lt_m, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        linarith only [hm_ge, hR0_le]
      have hquad : (1 - 2 * s) * Eτ ≤ ((m - 1 - R₀ : ℕ) : ℝ) * (1 - s / 2) := by
        nlinarith only [hcard_ge, hs0, hs8, hE_pos, sq_nonneg s]
      exact (show (1 - s) * (1 - 2 * s) * (P V).real {x} * Eτ =
          ((1 - 2 * s) * Eτ) * ((1 - s) * (P V).real {x}) by ring).trans_le
        ((mul_le_mul_of_nonneg_right hquad (mul_nonneg (by linarith only [hs8]) hpV_pos.le)).trans
          (by linarith only [hico_ge, show ((m - 1 - R₀ : ℕ) : ℝ) * (1 - s / 2) *
            ((1 - s) * (P V).real {x}) =
            ((m - 1 - R₀ : ℕ) : ℝ) * ((1 - s) * (P V).real {x} * (1 - s / 2)) by ring]))
    have h1324x' : (∫⁻ ω, π.stoppedArmPulls x ω ∂μ).toReal ≤
        (1 + s) * (1 + s / D_max) * (P V).real {x} * Eτ :=
      (h1324ε x hx0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hD'ε])
          (by positivity)) hpV_pos.le) hE_pos.le)
    refine (mul_le_mul_of_nonneg_left h1324x' hc_ratio_pos.le).trans ?_
    rw [show c_ratio * ((1 + s) * (1 + s / D_max) * (P V).real {x} * Eτ) =
        (1 - s) * (1 - 2 * s) * (P V).real {x} * Eτ by
      dsimp [c_ratio]; field_simp [(by linarith only [hs0] : (0 : ℝ) < 1 + s).ne',
        (by positivity : (0 : ℝ) < 1 + s / D_max).ne']]
    exact hmw_lb
  have hne_alt := altBandits_nonempty_of_uniqueBestArm' hK hbest
  have halt_lb : c_ratio * (-Real.log (4 * δ)) ≤
    (m : ℝ) * (α_bar : ℝ) * gaussianAltValue V w_bar := by
    have h2 := mul_gaussianAltValue_le_of_mul_le' hne_alt hc_ratio_pos.le
      (w₁ := fun x ↦ if x = 0 then 0 else (∫⁻ ω, π.stoppedArmPulls x ω ∂μ).toNNReal)
      (w₂ := fun x ↦ ((m : ℝ≥0) * α_bar) * w_bar x) fun x hx0 ↦ by
        simp only [hx0, ↓reduceIte, NNReal.coe_mul, NNReal.coe_natCast,
          ENNReal.coe_toNNReal_eq_toReal]; exact hmw_ge_pulls x hx0
    rw [gaussianAltValue_smul_eq hne_alt ((m : ℝ≥0) * α_bar) w_bar, NNReal.coe_mul,
      NNReal.coe_natCast] at h2
    exact (mul_le_mul_of_nonneg_left halt_pulls hc_ratio_pos.le).trans h2
  have hrat := banditWeightRatio_le_p2OptValue hK V hχ hno hw_valid
  rw [banditWeightRatio_of_ne_top V (chiSqDiv_nonNullMix_ne_top hχ w_bar)] at hrat
  have hchi_pos : 0 < (chiSqDiv (nonNullMix w_bar q) (q 0)).toReal := by
    obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
    exact hc₀_pos.trans_le (hc₀_le w_bar hw_valid)
  have hg_sq : gaussianAltValue V w_bar ^ 2 ≤
      p2OptValue V q ^ 2 * (chiSqDiv (nonNullMix w_bar q) (q 0)).toReal :=
    (pow_le_pow_left₀ (gaussianAltValue_nonneg V w_bar)
      ((div_le_iff₀ (Real.sqrt_pos.mpr hchi_pos)).mp hrat) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hchi_pos.le])
  have hbl_m : (m : ℝ) * ((1 - s) * ((α_bar : ℝ) ^ 2 / 2) *
      (chiSqDiv (nonNullMix w_bar q) (q 0)).toReal) ≤ η + s := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (((card_mul_klDiv_avgMarginal_zLaw_le π V.armLaw q hm_pos).trans
        (klDiv_zLaw_le_of_le π V.armLaw q hm_lt_tauSup.le)).trans hcov.le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at h2
    have hbl := hbl_lo α_bar hα_le_bl w_bar hw_valid; rw [← havg_eq] at hbl
    exact (mul_le_mul_of_nonneg_left hbl (Nat.cast_nonneg m)).trans h2
  have hsqrt_bd : c_ratio * (-Real.log (4 * δ)) / Real.sqrt (m : ℝ) ≤
      Real.sqrt (2 * (η + s) / (1 - s)) * p2OptValue V q := by
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have h1ms : 0 < 1 - s := by linarith only [hs8]
    have hp2_nn : 0 ≤ p2OptValue V q := (p2OptValue_pos hK V hbest q hχ hno).le
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hm_r.le]
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) halt_lb 2)
      hm_r.le).trans ?_
    rw [show ((m : ℝ) * (α_bar : ℝ) * gaussianAltValue V w_bar) ^ 2 / (m : ℝ) =
        (m : ℝ) * (α_bar : ℝ) ^ 2 * gaussianAltValue V w_bar ^ 2 by field_simp [hm_r.ne']]
    refine (mul_le_mul_of_nonneg_left hg_sq (by positivity)).trans ?_
    rw [show (m : ℝ) * (α_bar : ℝ) ^ 2 *
        (p2OptValue V q ^ 2 * (chiSqDiv (nonNullMix w_bar q) (q 0)).toReal) =
        (2 / (1 - s)) * ((m : ℝ) * ((1 - s) * ((α_bar : ℝ) ^ 2 / 2) *
          (chiSqDiv (nonNullMix w_bar q) (q 0)).toReal)) * p2OptValue V q ^ 2 by
      field_simp [h1ms.ne'], show 2 * (η + s) / (1 - s) = (2 / (1 - s)) * (η + s) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl_m (by positivity)) (sq_nonneg _)
  refine ⟨by omega, ?_⟩
  have h1 : -Real.log δ / Real.sqrt (tauSup π V q κ : ℝ) ≤
      ((1 + s) / c_ratio) * (c_ratio * (-Real.log (4 * δ)) / Real.sqrt (m : ℝ)) := by
    rw [show ((1 + s) / c_ratio) * (c_ratio * (-Real.log (4 * δ)) / Real.sqrt (m : ℝ)) =
        (1 + s) * (-Real.log (4 * δ)) / Real.sqrt (m : ℝ) by field_simp [hc_ratio_pos.ne']]
    exact (div_le_div_of_nonneg_left
      (neg_nonneg.mpr (Real.log_nonpos hδ0.le (by linarith only [hδ4])))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos))
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm_lt_tauSup.le))).trans
      (div_le_div_of_nonneg_right hlog4_le (Real.sqrt_nonneg _))
  exact h1.trans ((mul_le_mul_of_nonneg_left hsqrt_bd (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

/-- **Theorem 4 (`thm:main_result4`, `main.tex:440–447`, `(1248)–(1441)`)**:
for any unit-variance Gaussian bandit `V` with a unique best arm, Willie channel laws `q` with
finite active `χ²`-divergences and no active mixture reproducing `q 0`, and any admissible
uniformly PAC bandit control policy `π` whose stopping time concentrates (`(411)–(436)`, for any
decay exponent `α > 0`), the `(P2)` error exponent satisfies
`exponentP2 π V q κ ≤ √(2 η) * p2OptValue V q`. -/
theorem thm_main_result4 (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {π : ℝ → Policy K ℝ (Fin (K + 1))}
    {P : ℝ → GaussianBandit K → Measure (Fin (K + 1))} [∀ δ V', IsProbabilityMeasure (P δ V')]
    (hAdm : AdmPolicyP2 V q η κ π) (hPac : UniformlyPacP2 π V q)
    (hCtrl : IsBanditControlPolicy π P) (hConc : TauConcentratesP2 π V q) :
    exponentP2 π V q κ ≤ ((Real.sqrt (2 * η) * p2OptValue V q : ℝ) : EReal) := by
  obtain ⟨hconf, hcov⟩ := hAdm; obtain ⟨hfin, hconc⟩ := hConc; have hCtrl_copy := hCtrl
  obtain ⟨hctrl, _, ⟨D, hD, hlip⟩, ⟨α, p, c_lo, c_hi, hα, hp, hc_lo, hc_hi, hlo, hhi⟩⟩ := hCtrl
  obtain ⟨D', hD', h1324_bd⟩ :=
    expected_pulls_le_control_mul_expected_stopTime hK hbest q hconf hPac hfin hCtrl_copy
  obtain ⟨c_E, hc_E, hE_lb⟩ := expectedStopTime_lower_growth hK hbest q hconf hPac hfin hc_hi hhi
    hD' (h1324_bd 1 zero_lt_one)
  let D_max : ℝ := max D D'; have hD_max : 0 < D_max := lt_of_lt_of_le hD (le_max_left _ _)
  have hE_atTop : Tendsto (fun δ : ℝ ↦
      c_E * |Real.log δ| ^ (1 + α) / (1 + max 0 (Real.log |Real.log δ|)) ^ p) (𝓝[>] 0) atTop := by
    have hinv_gt : Tendsto (fun L : ℝ ↦
        (1 / c_E) * ((1 + max 0 (Real.log L)) ^ p / L ^ (1 + α))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_one_add_max_log_rpow_div_rpow (by linarith : 0 < 1 + α)
          hp).const_mul (1 / c_E))
        ((eventually_ge_atTop (1 : ℝ)).mono fun L hL ↦ Set.mem_Ioi.mpr (by
          have : 0 < L := by linarith
          positivity))
    refine ((tendsto_inv_nhdsGT_zero.comp hinv_gt).comp tendsto_abs_log_nhdsGT_zero').congr'
      ((tendsto_abs_log_nhdsGT_zero'.eventually (eventually_ge_atTop (1 : ℝ))).mono fun δ hL1 ↦ ?_)
    have hL0 : 0 < |Real.log δ| := by linarith
    simp only [Function.comp_apply]
    field_simp [hc_E.ne', (Real.rpow_pos_of_pos hL0 (1 + α)).ne',
      (by positivity : 0 < (1 + max 0 (Real.log |Real.log δ|)) ^ p).ne']
  have hR0_div_E : Tendsto (fun δ : ℝ ↦
      ((Nat.ceil (|Real.log δ| ^ (α + (1 / 2 : ℝ))) : ℝ) + 2) /
        (c_E * |Real.log δ| ^ (1 + α) / (1 + max 0 (Real.log |Real.log δ|)) ^ p))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ((tendsto_abs_log_nhdsGT_zero'.eventually
        (eventually_ge_atTop (1 : ℝ))).mono fun δ hL1 ↦ by
      have : 0 < |Real.log δ| := by linarith
      positivity) ?_ ((tendsto_rpow_half_add_mul_log_div (a := 1 / c_E) (b := 3) hα hp).comp
        tendsto_abs_log_nhdsGT_zero')
    filter_upwards [tendsto_abs_log_nhdsGT_zero'.eventually (eventually_ge_atTop (1 : ℝ))]
      with δ hL1
    have hL0 : 0 < |Real.log δ| := by linarith
    simp only [Function.comp_apply]; rw [div_div_eq_mul_div, one_div_mul_eq_div, div_div,
      mul_comm _ c_E]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hL0.le (α + 1 / 2))])
      (by positivity)) (by positivity)
  have hhi_zero : Tendsto (fun δ : ℝ ↦
      (K : ℝ) * (4 * (1 + D') * (c_hi * (1 + max 0 (Real.log (max 1 |Real.log δ|))) ^ p /
        (max 1 |Real.log δ|) ^ α))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun L : ℝ ↦ ((K : ℝ) * (4 * (1 + D') * c_hi)) *
        ((1 + max 0 (Real.log L)) ^ p / L ^ α)) atTop (𝓝 0) := by
      simpa using (tendsto_one_add_max_log_rpow_div_rpow hα hp).const_mul _
    exact (h0.comp tendsto_abs_log_nhdsGT_zero').congr'
      ((tendsto_abs_log_nhdsGT_zero'.eventually (eventually_ge_atTop (1 : ℝ))).mono
        fun δ hL1 ↦ by simp only [Function.comp_apply, max_eq_right hL1]; ring)
  have hbound_s : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 8), exponentP2 π V q κ ≤
      ((((1 + s) / ((1 - s) * (1 - 2 * s) / ((1 + s) * (1 + s / D_max)))) *
        Real.sqrt (2 * (η + s) / (1 - s)) * p2OptValue V q : ℝ) : EReal) := by
    intro s ⟨hs0, hs8⟩; let ε : ℝ := s / D_max; have hε : 0 < ε := div_pos hs0 hD_max
    have hDε : D * ε ≤ s := by
      dsimp [ε]; rw [mul_div_assoc', div_le_iff₀ hD_max]
      exact (mul_le_mul_of_nonneg_right (le_max_left D D') hs0.le).trans_eq (mul_comm _ _)
    have hD'ε : D' * ε ≤ s := by
      dsimp [ε]; rw [mul_div_assoc', div_le_iff₀ hD_max]
      exact (mul_le_mul_of_nonneg_right (le_max_right D D') hs0.le).trans_eq (mul_comm _ _)
    obtain ⟨δ_bl, _, hδ_bl_pos, _, _, hbl_lo, _⟩ :=
      bloch_lemma1_lower_uniform hK hχ hno hs0 (by linarith)
    have hgen_lim := lem_bandit_0_general_of_eventually hK V q P π hctrl hα hp hc_lo hc_hi hlo hhi
      hε (by norm_num : (0 : ℝ) < 1 / 2) 0
    simp only [Real.rpow_zero, one_mul] at hgen_lim
    have hcov_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, klDiv (zLaw (π δ) V.armLaw q (tauSup (π δ) V q κ))
        (nullProdZ (q 0) (tauSup (π δ) V q κ)) < ENNReal.ofReal (η + s) :=
      Filter.eventually_lt_of_limsup_lt (hcov.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))
    have hlog4_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        -Real.log δ ≤ (1 + s) * (-Real.log (4 * δ)) ∧ 0 < -Real.log (4 * δ) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
        Ioo_mem_nhdsGT (Real.exp_pos (-((1 + s) / s) * Real.log 4))] with δ hδ4 hδe
      have hlog_lt := (Real.log_lt_iff_lt_exp hδ4.1).mpr hδe.2
      have h4_pos : 0 < -Real.log (4 * δ) :=
        neg_pos.mpr (Real.log_neg (mul_pos (by norm_num) hδ4.1) (by linarith [hδ4.2]))
      rw [Real.log_mul (by norm_num) hδ4.1.ne'] at h4_pos ⊢
      have hmul := mul_le_mul_of_nonneg_left hlog_lt.le hs0.le
      rw [show s * (-((1 + s) / s) * Real.log 4) = -((1 + s) * Real.log 4) by
        field_simp [hs0.ne']] at hmul
      exact ⟨by linarith, h4_pos⟩
    have hev_all : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        tauSup (π δ) V q κ ≠ 0 ∧ -Real.log δ / Real.sqrt (tauSup (π δ) V q κ : ℝ) ≤
          ((1 + s) / ((1 - s) * (1 - 2 * s) / ((1 + s) * (1 + s / D_max)))) *
            Real.sqrt (2 * (η + s) / (1 - s)) * p2OptValue V q := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
        tendsto_abs_log_nhdsGT_zero'.eventually (eventually_ge_atTop (1 : ℝ)),
        hlip, hlo, hhi, hfin, h1324_bd ε hε, h1324_bd 1 zero_lt_one, hE_lb,
        hE_atTop.eventually (eventually_ge_atTop (4 : ℝ)),
        hR0_div_E.eventually (Iic_mem_nhds (by positivity : 0 < s / 4)),
        hgen_lim.eventually (Iic_mem_nhds (by positivity : 0 < s / 4)),
        (hconc s hs0).eventually (Iio_mem_nhds (lt_min (sub_pos.mpr hκ1) (by linarith :
          (0 : ℝ) < s / 4))),
        hcov_ev, hhi_zero.eventually (Iic_mem_nhds (NNReal.coe_pos.mpr hδ_bl_pos)), hlog4_ev] with
        δ hδ4 hL1 hlipδ hloδ hhiδ hfinδ h1324ε h1324_1 hEδ hE4 hR0E hgenδ hconcδ hcovδ
        hhi_bl ⟨hlog4_le, hlog4_pos⟩
      have hL0 : 0 < |Real.log δ| := by linarith
      have hE_den : 0 < c_E * |Real.log δ| ^ (1 + α) / (1 + max 0 (Real.log |Real.log δ|)) ^ p :=
        by positivity
      exact thm4_at_delta hK V hbest q hχ hno hη hκ0 hs0 hs8 hD hD' hD_max hDε hD'ε hbl_lo
        (hctrl δ) hδ4.1 hδ4.2 hfinδ
        (gaussianAltValue_expected_pulls_ge hK hbest q hconf hPac hδ4.1 hfinδ) hlipδ
        (by positivity) hloδ hhiδ hhi_bl h1324ε h1324_1 (hE4.trans hEδ)
        (((div_le_iff₀ hE_den).mp hR0E).trans (mul_le_mul_of_nonneg_left hEδ (by positivity)))
        ((measureReal_mono
          (s₁ := {ω | ∃ t : ℕ, Nat.ceil (|Real.log δ| ^ (α + (1 / 2 : ℝ))) ≤ t ∧
            ε < V.infDist (empBandit t (aliceHist t ω))})
          (s₂ := {ω | ∃ t : ℕ, |Real.log δ| ^ (α + 1 / 2) ≤ (t : ℝ) ∧
            ε < V.infDist (empBandit t (aliceHist t ω))})
          (fun ω ⟨t, ht, hd⟩ ↦ ⟨t, (Nat.le_ceil _).trans (Nat.cast_le.mpr ht), hd⟩)
          (measure_ne_top _ _)).trans hgenδ) hconcδ hcovδ hlog4_le hlog4_pos
    rw [exponentP2_def]; refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨δ, hδ_b, htau_ne, hbd⟩ := (hb.frequently.and_eventually hev_all).exists
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h htau_ne] at hδ_b
    exact hδ_b.trans (EReal.coe_le_coe_iff.mpr hbd)
  have hc : ContinuousAt (fun s : ℝ ↦
      ((1 + s) / ((1 - s) * (1 - 2 * s) / ((1 + s) * (1 + s / D_max)))) *
        Real.sqrt (2 * (η + s) / (1 - s)) * p2OptValue V q) 0 :=
    ((ContinuousAt.div (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      (by norm_num)).mul (Real.continuous_sqrt.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)))).mul continuousAt_const
  exact ge_of_tendsto ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
    ((by simpa using hc.tendsto : Tendsto _ (𝓝 (0 : ℝ))
      (𝓝 (Real.sqrt (2 * η) * p2OptValue V q))).mono_left nhdsWithin_le_nhds))
    (Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)) hbound_s)
end Theorem4Converse
end Papers.arxiv_2311_12176
