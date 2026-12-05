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

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2311_12176.BlochDivergence
public import Papers.arxiv_2311_12176.ModelConstraints

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Bandit Divergence Tools, Threshold Inversion, and Self-Normalized Concentration

Formalizes the threshold inversion, alternative-bandit KL optimization, Gaussian mixture `χ²`,
and self-normalized concentration tools of Chang–Bloch (`arXiv:2311.12176v1`, Sec. 4 & 6).

## Main declarations

* `Papers.«arxiv-2311.12176».bandThresholdFun`, `Papers.«arxiv-2311.12176».bandThresholdInv`,
  `Papers.«arxiv-2311.12176».bandThresholdFun_bandThresholdInv`,
  `Papers.«arxiv-2311.12176».tendsto_bandThresholdInv_div_neg_log`: threshold `(951)` and inverse.
* `Papers.«arxiv-2311.12176».UniqueBestArm`, `Papers.«arxiv-2311.12176».armGap`,
  `Papers.«arxiv-2311.12176».uniqueBestArm_of_infDist_lt`,
  `Papers.«arxiv-2311.12176».gaussianAltValue`, `Papers.«arxiv-2311.12176».gaussianAltFormula`,
  `Papers.«arxiv-2311.12176».gaussianAltValue_eq_inf'_of_nonneg`,
  `Papers.«arxiv-2311.12176».gaussianAltValue_pos`,
  `Papers.«arxiv-2311.12176».continuousAt_gaussianAltValue`,
  `Papers.«arxiv-2311.12176».mul_gaussianAltValue_le_of_infDist_le`: Problem 33.4(a) `(375)`,
  `(1037)`, `(1041)`, `(1607)`.
* `Papers.«arxiv-2311.12176».toReal_chiSqDiv_gaussianReal_mix_eq`,
  `Papers.«arxiv-2311.12176».continuous_toReal_chiSqDiv_nonNullMix`: repaired `(380)` and `(1611)`.
* `Papers.«arxiv-2311.12176».two_mul_gaussianReal_Ici_le_exp`,
  `Papers.«arxiv-2311.12176».gaussian_anytime_mean_bound`: Lattimore Lemma 33.8 (`lem:bandit_2`).
* `Papers.«arxiv-2311.12176».sup_sum_process_tail_le`: Lattimore Proposition 33.9 (`(1166)`,
  requiring `(K : ℝ) ≤ a`; see `erratum_lattimore_prop33_9_a_lt_K` in `Errata.lean` for the
  counterexample to the literal `a > 0` hypothesis at `main.tex:1164` when `0 < a < K`).
-/

@[expose] public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section ThresholdFunction

/-- Confidence threshold tail function `(951)`: `f(a) = exp (K - a) * (a / K) ^ K`. -/
noncomputable def bandThresholdFun (K : ℕ) (a : ℝ) : ℝ :=
  Real.exp ((K : ℝ) - a) * (a / (K : ℝ)) ^ K

lemma bandThresholdFun_def (K : ℕ) (a : ℝ) :
    bandThresholdFun K a = Real.exp ((K : ℝ) - a) * (a / (K : ℝ)) ^ K := rfl

lemma bandThresholdFun_self {K : ℕ} (hK : 1 ≤ K) : bandThresholdFun K K = 1 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  rw [bandThresholdFun_def, sub_self, Real.exp_zero, div_self hK0, one_pow, mul_one]

lemma bandThresholdFun_pos {K : ℕ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) :
    0 < bandThresholdFun K a := by
  rw [bandThresholdFun_def]
  exact mul_pos (Real.exp_pos _) (pow_pos (div_pos ha (Nat.cast_pos.mpr hK)) K)

lemma bandThresholdFun_nonneg {K : ℕ} {a : ℝ} (ha : 0 ≤ a) : 0 ≤ bandThresholdFun K a := by
  rw [bandThresholdFun_def]
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg ha (Nat.cast_nonneg K)) K)

lemma bandThresholdFun_continuous (K : ℕ) : Continuous (bandThresholdFun K) := by
  unfold bandThresholdFun; fun_prop

lemma bandThresholdFun_continuousOn (K : ℕ) :
    ContinuousOn (bandThresholdFun K) (Set.Ici (K : ℝ)) :=
  (bandThresholdFun_continuous K).continuousOn

/-- For `1 ≤ K`, `bandThresholdFun K` is strictly decreasing on `[K, ∞)`. -/
theorem bandThresholdFun_strictAntiOn {K : ℕ} (hK : 1 ≤ K) :
    StrictAntiOn (bandThresholdFun K) (Set.Ici (K : ℝ)) := by
  intro x hx y hy hxy
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hxpos : 0 < x := lt_of_lt_of_le hKpos hx
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  have hexp_lt : y / x < Real.exp ((y - x) / x) := by
    have h1 := Real.add_one_lt_exp (div_pos hyx_pos hxpos).ne'
    rwa [show (y - x) / x + 1 = y / x by field_simp [hxpos.ne']; ring] at h1
  have hpow_lt : (y / x) ^ K < Real.exp ((K : ℝ) * ((y - x) / x)) := by
    have h := pow_lt_pow_left₀ hexp_lt (div_nonneg (hKpos.le.trans hy) hxpos.le) (Nat.ne_of_gt hK)
    rwa [← Real.exp_nat_mul] at h
  have hlin : (K : ℝ) * ((y - x) / x) ≤ y - x :=
    (show (K : ℝ) * ((y - x) / x) = ((K : ℝ) / x) * (y - x) by ring).trans_le
      ((mul_le_mul_of_nonneg_right ((div_le_one hxpos).mpr hx) hyx_pos.le).trans_eq (one_mul _))
  have hratio : Real.exp (x - y) * (y / x) ^ K < 1 := by
    refine (mul_lt_mul_of_pos_left (hpow_lt.trans_le (Real.exp_le_exp.mpr hlin))
      (Real.exp_pos _)).trans_eq ?_
    rw [← Real.exp_add, show x - y + (y - x) = 0 by ring, Real.exp_zero]
  have hfac : bandThresholdFun K y =
      bandThresholdFun K x * (Real.exp (x - y) * (y / x) ^ K) := by
    rw [bandThresholdFun_def, bandThresholdFun_def,
      show (y / (K : ℝ)) ^ K = (x / (K : ℝ)) ^ K * (y / x) ^ K by
        rw [← mul_pow]; congr 1; field_simp [hxpos.ne', hKpos.ne'],
      show Real.exp ((K : ℝ) - y) = Real.exp ((K : ℝ) - x) * Real.exp (x - y) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [hfac]; exact mul_lt_of_lt_one_right (bandThresholdFun_pos hK hxpos) hratio

/-- `bandThresholdFun K a → 0` as `a → ∞`. -/
theorem bandThresholdFun_tendsto_zero (K : ℕ) : Tendsto (bandThresholdFun K) atTop (𝓝 0) := by
  have heq : bandThresholdFun K = fun a : ℝ ↦
      (Real.exp (K : ℝ) / (K : ℝ) ^ K) * (a ^ K * Real.exp (-a)) := by
    ext a; rw [bandThresholdFun_def, div_pow, Real.exp_sub, Real.exp_neg]; ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := Real.exp (K : ℝ) / (K : ℝ) ^ K)).mul
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K)

/-- Confidence threshold inverse `(943)`, `(953)`, `(1121)`:
`f⁻¹(δ) = inf {a ≥ K | bandThresholdFun K a ≤ δ}`. -/
noncomputable def bandThresholdInv (K : ℕ) (δ : ℝ) : ℝ :=
  sInf {a : ℝ | (K : ℝ) ≤ a ∧ bandThresholdFun K a ≤ δ}

lemma bandThresholdInv_def (K : ℕ) (δ : ℝ) :
    bandThresholdInv K δ = sInf {a : ℝ | (K : ℝ) ≤ a ∧ bandThresholdFun K a ≤ δ} := rfl

private lemma bandThresholdInv_mem_set (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    bandThresholdInv K δ ∈ {a : ℝ | (K : ℝ) ≤ a ∧ bandThresholdFun K a ≤ δ} := by
  have hne : {a : ℝ | (K : ℝ) ≤ a ∧ bandThresholdFun K a ≤ δ}.Nonempty :=
    ((eventually_ge_atTop (K : ℝ)).and
      ((bandThresholdFun_tendsto_zero K).eventually (Iic_mem_nhds hδ))).exists
  have hclosed : IsClosed {a : ℝ | (K : ℝ) ≤ a ∧ bandThresholdFun K a ≤ δ} := by
    rw [show {a : ℝ | (K : ℝ) ≤ a ∧ bandThresholdFun K a ≤ δ} =
      Set.Ici (K : ℝ) ∩ (bandThresholdFun K) ⁻¹' Set.Iic δ from by ext a; simp]
    exact isClosed_Ici.inter (isClosed_Iic.preimage (bandThresholdFun_continuous K))
  rw [bandThresholdInv_def]; exact hclosed.csInf_mem hne ⟨(K : ℝ), fun _ ha ↦ ha.1⟩

lemma le_bandThresholdInv (K : ℕ) {δ : ℝ} (hδ : 0 < δ) : (K : ℝ) ≤ bandThresholdInv K δ :=
  (bandThresholdInv_mem_set K hδ).1

lemma bandThresholdFun_bandThresholdInv_le (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    bandThresholdFun K (bandThresholdInv K δ) ≤ δ :=
  (bandThresholdInv_mem_set K hδ).2

/-- Exact right-inversion `bandThresholdFun K (bandThresholdInv K δ) = δ` for `1 ≤ K` and
`0 < δ ≤ 1`. -/
theorem bandThresholdFun_bandThresholdInv {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : bandThresholdFun K (bandThresholdInv K δ) = δ := by
  refine le_antisymm (bandThresholdFun_bandThresholdInv_le K hδ0) ?_
  by_contra! hlt
  set a₀ := bandThresholdInv K δ
  have hKlt : (K : ℝ) < a₀ := lt_of_le_of_ne (le_bandThresholdInv K hδ0) fun hEq ↦ by
    have h1 : bandThresholdFun K a₀ = 1 := by rw [← hEq, bandThresholdFun_self hK]
    linarith
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.tendsto_nhds_nhds.mp
    (bandThresholdFun_continuous K).continuousAt (δ - bandThresholdFun K a₀) (sub_pos.mpr hlt)
  let ε : ℝ := min ((a₀ - (K : ℝ)) / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hKlt)) (half_pos hr_pos)
  have hdist : dist (a₀ - ε) a₀ < r := by
    rw [Real.dist_eq, show (a₀ - ε) - a₀ = -ε by ring, abs_neg, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  have hfun_lt : bandThresholdFun K (a₀ - ε) < δ := by
    have hsub := hr_ball hdist; rw [Real.dist_eq] at hsub; linarith [(abs_lt.mp hsub).2]
  have hle_inf : bandThresholdInv K δ ≤ a₀ - ε := by
    rw [bandThresholdInv_def]
    exact csInf_le ⟨(K : ℝ), fun _ ha ↦ ha.1⟩
      ⟨by linarith [min_le_left ((a₀ - (K : ℝ)) / 2) (r / 2)], hfun_lt.le⟩
  linarith

lemma bandThresholdInv_le_iff {K : ℕ} (hK : 1 ≤ K) {δ a : ℝ} (hδ : 0 < δ) (ha : (K : ℝ) ≤ a) :
    bandThresholdInv K δ ≤ a ↔ bandThresholdFun K a ≤ δ := by
  refine ⟨fun hle ↦ ?_, fun hfun ↦ ?_⟩
  · rcases hle.eq_or_lt with rfl | hlt
    · exact bandThresholdFun_bandThresholdInv_le K hδ
    · exact ((bandThresholdFun_strictAntiOn hK) (le_bandThresholdInv K hδ) ha hlt).le.trans
        (bandThresholdFun_bandThresholdInv_le K hδ)
  · rw [bandThresholdInv_def]; exact csInf_le ⟨(K : ℝ), fun _ hb ↦ hb.1⟩ ⟨ha, hfun⟩

lemma le_bandThresholdInv_iff {K : ℕ} (hK : 1 ≤ K) {δ a : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ha : (K : ℝ) ≤ a) :
    a ≤ bandThresholdInv K δ ↔ δ ≤ bandThresholdFun K a := by
  refine ⟨fun hle ↦ ?_, fun hfun ↦ ?_⟩
  · rcases hle.eq_or_lt with rfl | hlt
    · exact (bandThresholdFun_bandThresholdInv hK hδ0 hδ1).symm.le
    · rw [← bandThresholdFun_bandThresholdInv hK hδ0 hδ1]
      exact ((bandThresholdFun_strictAntiOn hK) ha (le_bandThresholdInv K hδ0) hlt).le
  · by_contra! hlt
    have hs := (bandThresholdFun_strictAntiOn hK) (le_bandThresholdInv K hδ0) ha hlt
    rw [bandThresholdFun_bandThresholdInv hK hδ0 hδ1] at hs; linarith

/-- Asymptotic growth `(953)`, `(1121)`: `f⁻¹(δ) / (-log δ) → 1` as `δ → 0+`. -/
theorem tendsto_bandThresholdInv_div_neg_log {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun δ : ℝ ↦ bandThresholdInv K δ / (-Real.log δ)) (𝓝[>] 0) (𝓝 1) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have htend_x : Tendsto (fun δ : ℝ ↦ -Real.log δ) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε' : 0 < ε / 2 := half_pos hε
  have htend_prod : Tendsto (fun x : ℝ ↦ x ^ K * Real.exp (-(ε / 2) * x)) atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ x ^ K * Real.exp (-(ε / 2) * x)) =
        fun x : ℝ ↦ ((ε / 2) ^ K)⁻¹ * (((ε / 2) * x) ^ K * Real.exp (-((ε / 2) * x))) := by
      ext x; rw [mul_pow, neg_mul]; field_simp [hε'.ne']
    rw [heq]; simpa using (tendsto_const_nhds (x := ((ε / 2) ^ K)⁻¹)).mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp (tendsto_id.const_mul_atTop hε'))
  let C : ℝ := Real.exp (K : ℝ) * ((1 + ε / 2) / (K : ℝ)) ^ K
  have htend_C : Tendsto (fun δ : ℝ ↦ C * ((-Real.log δ) ^ K *
      Real.exp (-(ε / 2) * (-Real.log δ)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (htend_prod.comp htend_x)
  have hev_K : ∀ᶠ δ : ℝ in 𝓝[>] 0, (K : ℝ) ≤ (1 + ε / 2) * (-Real.log δ) :=
    (htend_x.const_mul_atTop (by linarith)).eventually (eventually_ge_atTop (K : ℝ))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_K,
    htend_C.eventually (Iic_mem_nhds zero_lt_one)] with δ hδIoo hδK hδC
  have hδ0 : 0 < δ := hδIoo.1
  have hxpos : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ0 hδIoo.2)
  have haK : (K : ℝ) ≤ bandThresholdInv K δ := le_bandThresholdInv K hδ0
  have hlow_exp : Real.exp (-bandThresholdInv K δ) ≤ δ := by
    calc Real.exp (-bandThresholdInv K δ)
        ≤ bandThresholdFun K (bandThresholdInv K δ) := by
          rw [bandThresholdFun_def]
          simpa using mul_le_mul (Real.exp_le_exp.mpr (by linarith))
            (one_le_pow₀ ((one_le_div hKpos).mpr haK)) zero_le_one (Real.exp_pos _).le
      _ = δ := bandThresholdFun_bandThresholdInv hK hδ0 hδIoo.2.le
  have hlow_div : 1 ≤ bandThresholdInv K δ / (-Real.log δ) :=
    (one_le_div hxpos).mpr (by linarith [(Real.le_log_iff_exp_le hδ0).mpr hlow_exp])
  have hup_fun : bandThresholdFun K ((1 + ε / 2) * (-Real.log δ)) ≤ δ := by
    have hrew : bandThresholdFun K ((1 + ε / 2) * (-Real.log δ)) =
        δ * (C * ((-Real.log δ) ^ K * Real.exp (-(ε / 2) * (-Real.log δ)))) := by
      rw [bandThresholdFun_def,
        show (K : ℝ) - (1 + ε / 2) * (-Real.log δ) =
          Real.log δ + (K : ℝ) + -(ε / 2) * (-Real.log δ) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log hδ0,
        show ((1 + ε / 2) * (-Real.log δ) / (K : ℝ)) ^ K =
          ((1 + ε / 2) / (K : ℝ)) ^ K * (-Real.log δ) ^ K by rw [← mul_pow]; congr 1; ring]
      dsimp [C]; ring
    rw [hrew]; exact mul_le_of_le_one_right hδ0.le hδC
  have hup_div : bandThresholdInv K δ / (-Real.log δ) ≤ 1 + ε / 2 :=
    (div_le_iff₀ hxpos).mpr ((bandThresholdInv_le_iff hK hδ0 hδK).mpr hup_fun)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end ThresholdFunction

section AltBanditProblem

/-- Sup-norm metric on unit-variance Gaussian bandits `𝒱 ∈ ℰ_𝒩`, matching `(426)`. -/
instance instMetricSpaceGaussianBandit {K : ℕ} : MetricSpace (GaussianBandit K) :=
  MetricSpace.induced GaussianBandit.mean (fun _ _ h ↦ GaussianBandit.ext h) inferInstance

lemma dist_gaussianBandit_eq_infDist {K : ℕ} (V₁ V₂ : GaussianBandit K) :
    dist V₁ V₂ = V₁.infDist V₂ := by
  change dist V₁.mean V₂.mean = V₁.infDist V₂
  rw [GaussianBandit.infDist_def]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun x _ ↦ by
    rw [← Real.dist_eq]; exact dist_le_pi_dist V₁.mean V₂.mean x)
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      fun x : Fin (K + 1) ↦ |V₁.mean x - V₂.mean x| :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun x ↦ |V₁.mean x - V₂.mean x|) (Finset.mem_univ (0 : Fin (K + 1))))
  refine (dist_pi_le_iff hnn).mpr fun x ↦ ?_
  rw [Real.dist_eq]; exact Finset.le_sup' (fun y ↦ |V₁.mean y - V₂.mean y|) (Finset.mem_univ x)

lemma continuous_gaussianBandit_mean {K : ℕ} :
    Continuous (GaussianBandit.mean : GaussianBandit K → Fin (K + 1) → ℝ) := continuous_induced_dom

lemma continuous_gaussianBandit_mean_apply {K : ℕ} (x : Fin (K + 1)) :
    Continuous fun V : GaussianBandit K ↦ V.mean x :=
  (continuous_apply x).comp continuous_gaussianBandit_mean

/-- Predicate `UniqueBestArm V x₁`: arm `x₁` strictly dominates every other arm of `V`. -/
def UniqueBestArm {K : ℕ} (V : GaussianBandit K) (x₁ : Fin (K + 1)) : Prop :=
  ∀ x : Fin (K + 1), x ≠ x₁ → V.mean x < V.mean x₁

lemma UniqueBestArm_def {K : ℕ} (V : GaussianBandit K) (x₁ : Fin (K + 1)) :
    UniqueBestArm V x₁ ↔ ∀ x : Fin (K + 1), x ≠ x₁ → V.mean x < V.mean x₁ := Iff.rfl

lemma bestArmSet_eq_singleton_of_uniqueBestArm {K : ℕ} {V : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) : bestArmSet V = {x₁} := by
  ext x; rw [bestArmSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ by by_contra hne; linarith [hbest x hne, hx x₁], fun hx y ↦ ?_⟩
  rw [hx]; rcases eq_or_ne y x₁ with rfl | hne <;> [exact le_rfl; exact (hbest y hne).le]

lemma mem_altBandits_iff_of_uniqueBestArm {K : ℕ} {V V' : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) :
    V' ∈ altBandits V ↔ ∃ x : Fin (K + 1), x ≠ x₁ ∧ V'.mean x₁ < V'.mean x := by
  rw [altBandits_def, Set.mem_ofPred_eq, bestArmSet_eq_singleton_of_uniqueBestArm hbest,
    Set.disjoint_singleton_left, bestArmSet_def, Set.mem_ofPred_eq]
  push Not
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (ne_of_apply_ne V'.mean (ne_of_lt hx)).symm, hx⟩,
    fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩

/-- Minimum suboptimality gap `min_{x ≠ x₁} (μ(ν_{x₁}) - μ(ν_x))` for `1 ≤ K`. -/
noncomputable def armGap {K : ℕ} (hK : 1 ≤ K) (V : GaussianBandit K) (x₁ : Fin (K + 1)) : ℝ :=
  (Finset.univ.erase x₁).inf' (Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega))
    fun x ↦ V.mean x₁ - V.mean x

lemma armGap_def {K : ℕ} (hK : 1 ≤ K) (V : GaussianBandit K) (x₁ : Fin (K + 1)) :
    armGap hK V x₁ = (Finset.univ.erase x₁).inf' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega))
      fun x ↦ V.mean x₁ - V.mean x := rfl

lemma armGap_pos {K : ℕ} (hK : 1 ≤ K) {V : GaussianBandit K} {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) : 0 < armGap hK V x₁ := by
  rw [armGap_def, Finset.lt_inf'_iff]
  exact fun x hx ↦ sub_pos.mpr (hbest x (Finset.mem_erase.mp hx).1)

lemma armGap_le {K : ℕ} (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ x : Fin (K + 1)}
    (hx : x ≠ x₁) : armGap hK V x₁ ≤ V.mean x₁ - V.mean x :=
  Finset.inf'_le (fun y ↦ V.mean x₁ - V.mean y) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)

/-- Persistence of `UniqueBestArm` on open `infDist` balls of radius `armGap / 2`. -/
theorem uniqueBestArm_of_infDist_lt {K : ℕ} (hK : 1 ≤ K) {V V' : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hdist : V.infDist V' < armGap hK V x₁ / 2) : UniqueBestArm V' x₁ := by
  intro x hx
  linarith [armGap_le hK V hx, abs_le.mp (GaussianBandit.abs_sub_le_infDist V V' x₁),
    abs_le.mp (GaussianBandit.abs_sub_le_infDist V V' x)]

theorem bestArmSet_eq_of_infDist_lt {K : ℕ} (hK : 1 ≤ K) {V V' : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (hdist : V.infDist V' < armGap hK V x₁ / 2) : bestArmSet V' = bestArmSet V := by
  rw [bestArmSet_eq_singleton_of_uniqueBestArm (uniqueBestArm_of_infDist_lt hK hdist),
    bestArmSet_eq_singleton_of_uniqueBestArm hbest]

theorem altBandits_eq_of_infDist_lt {K : ℕ} (hK : 1 ≤ K) {V V' : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (hdist : V.infDist V' < armGap hK V x₁ / 2) : altBandits V' = altBandits V := by
  rw [altBandits_def, altBandits_def, bestArmSet_eq_of_infDist_lt hK hbest hdist]

/-- Alternative-bandit KL-infimum value `(375)`, `(1037)`, `(1041)`, `(1607)`:
`inf_{𝒱' ∈ ℰ_Alt(𝒱)} ∑_{x ≠ 0} w(x) D(ν_x ‖ ν'_x)`. -/
noncomputable def gaussianAltValue {K : ℕ} (V : GaussianBandit K)
    (w : Fin (K + 1) → ℝ≥0) : ℝ :=
  sInf ((fun V' : GaussianBandit K ↦
    ∑ x ∈ Finset.univ.erase 0, (w x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal) ''
      altBandits V)

lemma gaussianAltValue_def {K : ℕ} (V : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) :
    gaussianAltValue V w = sInf ((fun V' : GaussianBandit K ↦
      ∑ x ∈ Finset.univ.erase 0, (w x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal) ''
        altBandits V) := rfl

private noncomputable def altObjective {K : ℕ} (V V' : GaussianBandit K)
    (w : Fin (K + 1) → ℝ≥0) : ℝ :=
  ∑ x ∈ Finset.univ.erase 0, (w x : ℝ) * (V.mean x - V'.mean x) ^ 2 / 2

private lemma altObjective_eq {K : ℕ} (V V' : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) :
    ∑ x ∈ Finset.univ.erase 0, (w x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal =
      altObjective V V' w := by
  rw [altObjective]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def,
    toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero, mul_div_assoc]; simp

private lemma altObjective_nonneg {K : ℕ} (V V' : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) :
    0 ≤ altObjective V V' w :=
  Finset.sum_nonneg fun x _ ↦ div_nonneg (mul_nonneg (w x).coe_nonneg (sq_nonneg _)) (by norm_num)

private lemma weighted_sq_identity {a b u v u' v' : ℝ} (hab : a + b ≠ 0) :
    a * (u - u') ^ 2 + b * (v - v') ^ 2 =
      (a * b / (a + b)) * ((u - v) - (u' - v')) ^ 2 +
        (a * (u - u') + b * (v - v')) ^ 2 / (a + b) := by
  field_simp [hab]; ring

private lemma sInf_iUnion_finset_eq {ι α : Type*} (s : Finset ι) (hs : s.Nonempty)
    (A : ι → Set α) (hA : ∀ i ∈ s, (A i).Nonempty) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    sInf (f '' (⋃ i ∈ s, A i)) = s.inf' hs fun i ↦ sInf (f '' A i) := by
  have hBdd : ∀ i ∈ s, BddBelow (f '' A i) := fun _ _ ↦ ⟨0, by rintro _ ⟨a, _, rfl⟩; exact hf a⟩
  have hBddU : BddBelow (f '' (⋃ i ∈ s, A i)) := ⟨0, by rintro _ ⟨a, _, rfl⟩; exact hf a⟩
  have hneU : (f '' (⋃ i ∈ s, A i)).Nonempty := by
    obtain ⟨i, hi⟩ := hs; obtain ⟨a, ha⟩ := hA i hi; exact ⟨f a, a, Set.mem_biUnion hi ha, rfl⟩
  refine le_antisymm (Finset.le_inf' hs _ fun i hi ↦ ?_) (le_csInf hneU ?_)
  · obtain ⟨a, ha⟩ := hA i hi
    exact csInf_le_csInf hBddU ⟨f a, a, ha, rfl⟩ (Set.image_mono (Set.subset_biUnion_of_mem hi))
  · rintro _ ⟨a, ha, rfl⟩; rw [Set.mem_iUnion₂] at ha; obtain ⟨i, hi, hai⟩ := ha
    exact (Finset.inf'_le (fun j ↦ sInf (f '' A j)) hi).trans (csInf_le (hBdd i hi) ⟨a, hai, rfl⟩)

private lemma sInf_altPair_zero {K : ℕ} {V : GaussianBandit K} (w : Fin (K + 1) → ℝ≥0)
    {x : Fin (K + 1)} (hx0 : x ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (hV : s * V.mean x < 0) :
    sInf ((fun V' ↦ altObjective V V' w) '' {V' : GaussianBandit K | 0 < s * V'.mean x}) =
      (w x : ℝ) * (V.mean x) ^ 2 / 2 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpos : 0 < -s * V.mean x := by linarith
  have hx_mem : x ∈ Finset.univ.erase (0 : Fin (K + 1)) :=
    Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
  have hBdd : BddBelow ((fun V' ↦ altObjective V V' w) ''
      {V' : GaussianBandit K | 0 < s * V'.mean x}) :=
    ⟨0, by rintro _ ⟨V', _, rfl⟩; exact altObjective_nonneg V V' w⟩
  let witness : ℝ → GaussianBandit K := fun δ ↦
    ⟨fun y ↦ if y = x then s * δ else V.mean y, by simp [hx0.symm, V.mean_zero]⟩
  have hobj : ∀ δ, altObjective V (witness δ) w = (w x : ℝ) * (V.mean x - s * δ) ^ 2 / 2 := by
    intro δ; rw [altObjective, ← Finset.add_sum_erase _ _ hx_mem]
    have hz : ∑ y ∈ (Finset.univ.erase 0).erase x,
        (w y : ℝ) * (V.mean y - (witness δ).mean y) ^ 2 / 2 = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [witness, (Finset.mem_erase.mp hy).1]
    rw [hz, add_zero]; simp [witness]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let c : ℝ := 1 + (w x : ℝ) * (1 + 2 * (-s * V.mean x))
    have hc_pos : 0 < c := by positivity
    let δ : ℝ := min 1 (ε / c)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hc_pos)
    have hV'mem : witness δ ∈ {V' : GaussianBandit K | 0 < s * V'.mean x} := by
      change 0 < s * (if x = x then s * δ else V.mean x)
      simp only [↓reduceIte]; rwa [← mul_assoc, ← sq, hs2, one_mul]
    have hsq : (V.mean x - s * δ) ^ 2 - (V.mean x) ^ 2 = δ * (δ + 2 * (-s * V.mean x)) := by
      rw [sub_sq, mul_pow, hs2, one_mul]; ring
    have hbd : (w x : ℝ) * (δ * (δ + 2 * (-s * V.mean x))) / 2 ≤ ε := by
      have h1' : δ + 2 * (-s * V.mean x) ≤ 1 + 2 * (-s * V.mean x) := by
        linarith [min_le_left (1 : ℝ) (ε / c)]
      have hw0 : (0 : ℝ) ≤ (w x : ℝ) := (w x).coe_nonneg
      have h1 : (w x : ℝ) * (δ * (δ + 2 * (-s * V.mean x))) ≤ δ * c := by
        have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1' hδ_pos.le) hw0
        have hrhs : δ * c = δ + (w x : ℝ) * (δ * (1 + 2 * (-s * V.mean x))) := by dsimp [c]; ring
        linarith
      have h2 : δ * c ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right 1 (ε / c))
        hc_pos.le).trans_eq (div_mul_cancel₀ ε hc_pos.ne')
      linarith [mul_nonneg hw0 (mul_nonneg hδ_pos.le (by linarith : 0 ≤ δ + 2 * (-s * V.mean x)))]
    have hcs := csInf_le hBdd ⟨witness δ, hV'mem, rfl⟩
    dsimp only at hcs; rw [hobj δ] at hcs
    linarith [show (w x : ℝ) * (V.mean x - s * δ) ^ 2 / 2 - (w x : ℝ) * (V.mean x) ^ 2 / 2 =
      (w x : ℝ) * (δ * (δ + 2 * (-s * V.mean x))) / 2 by rw [← sub_div, ← mul_sub, hsq]]
  · refine le_csInf ⟨altObjective V (witness 1) w, witness 1, ?_, rfl⟩ ?_
    · change 0 < s * (if x = x then s * 1 else V.mean x)
      simp only [↓reduceIte, mul_one]; rw [← sq, hs2]; exact zero_lt_one
    · rintro _ ⟨V', hV', rfl⟩
      have hprod : V.mean x * V'.mean x < 0 := by
        have hmul : s ^ 2 * (V.mean x * V'.mean x) < 0 := by
          nlinarith [hV, show 0 < s * V'.mean x from hV',
            show s ^ 2 * (V.mean x * V'.mean x) = (s * V.mean x) * (s * V'.mean x) by ring]
        rwa [hs2, one_mul] at hmul
      have hsq : (V.mean x) ^ 2 ≤ (V.mean x - V'.mean x) ^ 2 := by nlinarith
      refine le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (w x).coe_nonneg) (by norm_num)) ?_
      unfold altObjective
      exact Finset.single_le_sum (f := fun y ↦ (w y : ℝ) * (V.mean y - V'.mean y) ^ 2 / 2)
        (fun y _ ↦ div_nonneg (mul_nonneg (w y).coe_nonneg (sq_nonneg _)) (by norm_num)) hx_mem

private lemma sInf_altPair_nonzero {K : ℕ} {V : GaussianBandit K} (w : Fin (K + 1) → ℝ≥0)
    {x₁ x : Fin (K + 1)} (hx₁0 : x₁ ≠ 0) (hx0 : x ≠ 0) (hxx₁ : x ≠ x₁)
    (hV : V.mean x < V.mean x₁) :
    sInf ((fun V' ↦ altObjective V V' w) '' {V' : GaussianBandit K | V'.mean x₁ < V'.mean x}) =
      ((w x₁ : ℝ) * (w x : ℝ) / ((w x₁ : ℝ) + (w x : ℝ))) * (V.mean x₁ - V.mean x) ^ 2 / 2 := by
  let a : ℝ := (w x₁ : ℝ); let b : ℝ := (w x : ℝ)
  let u : ℝ := V.mean x₁; let v : ℝ := V.mean x
  have ha0 : 0 ≤ a := (w x₁).coe_nonneg; have hb0 : 0 ≤ b := (w x).coe_nonneg
  have huv : 0 < u - v := sub_pos.mpr hV
  have hx₁_mem : x₁ ∈ Finset.univ.erase (0 : Fin (K + 1)) :=
    Finset.mem_erase.mpr ⟨hx₁0, Finset.mem_univ x₁⟩
  have hx_mem : x ∈ (Finset.univ.erase (0 : Fin (K + 1))).erase x₁ :=
    Finset.mem_erase.mpr ⟨hxx₁, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
  have hBdd : BddBelow ((fun V' ↦ altObjective V V' w) ''
      {V' : GaussianBandit K | V'.mean x₁ < V'.mean x}) :=
    ⟨0, by rintro _ ⟨V', _, rfl⟩; exact altObjective_nonneg V V' w⟩
  have hne : {V' : GaussianBandit K | V'.mean x₁ < V'.mean x}.Nonempty :=
    ⟨⟨fun y ↦ if y = x then u + 1 else V.mean y, by simp [hx0.symm, V.mean_zero]⟩,
      by simp [hxx₁.symm, u]⟩
  rcases (add_nonneg ha0 hb0).eq_or_lt' with hab0 | hab_pos
  · have ha_z : a = 0 := by linarith
    have hb_z : b = 0 := by linarith
    rw [show (a * b / (a + b)) * (u - v) ^ 2 / 2 = 0 by simp [ha_z, hb_z]]
    refine le_antisymm ?_
      (le_csInf (hne.image _) (by rintro _ ⟨V', _, rfl⟩; exact altObjective_nonneg _ _ _))
    let V' : GaussianBandit K :=
      ⟨fun y ↦ if y = x then u + 1 else V.mean y, by simp [hx0.symm, V.mean_zero]⟩
    have hval0 : altObjective V V' w = 0 := Finset.sum_eq_zero fun y _ ↦ by
      by_cases hyx : y = x
      · rw [hyx]; simp [show (w x : ℝ) = 0 from hb_z]
      · simp [V', hyx]
    exact (csInf_le hBdd ⟨V', by simp [V', hxx₁.symm, u], rfl⟩).trans_eq hval0
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let mStar : ℝ := (a * u + b * v) / (a + b)
      let C : ℝ := (a * b / (a + b)) * (1 + 2 * (u - v)) / 2 + (a - b) ^ 2 / (8 * (a + b))
      let δ : ℝ := min 1 (ε / (1 + C))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
      let V' : GaussianBandit K :=
        ⟨fun y ↦ if y = x₁ then mStar - δ / 2 else if y = x then mStar + δ / 2 else V.mean y,
          by simp [hx₁0.symm, hx0.symm, V.mean_zero]⟩
      have hV'mem : V' ∈ {V'' : GaussianBandit K | V''.mean x₁ < V''.mean x} := by
        simp [V', hxx₁]; linarith
      have hval : altObjective V V' w =
          (a * (u - (mStar - δ / 2)) ^ 2 + b * (v - (mStar + δ / 2)) ^ 2) / 2 := by
        rw [altObjective, ← Finset.add_sum_erase _ _ hx₁_mem, ← Finset.add_sum_erase _ _ hx_mem]
        have hz : ∑ y ∈ ((Finset.univ.erase 0).erase x₁).erase x,
            (w y : ℝ) * (V.mean y - V'.mean y) ^ 2 / 2 = 0 := Finset.sum_eq_zero fun y hy ↦ by
          simp [V', (Finset.mem_erase.mp hy).1,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1]
        rw [hz, add_zero, show V'.mean x₁ = mStar - δ / 2 from by simp [V'],
          show V'.mean x = mStar + δ / 2 from by simp [V', hxx₁]]
        simp only [a, b, u, v]; ring
      have hid := weighted_sq_identity (u := u) (v := v) (u' := mStar - δ / 2)
        (v' := mStar + δ / 2) hab_pos.ne'
      have hlin_eq : a * (u - (mStar - δ / 2)) + b * (v - (mStar + δ / 2)) =
          (a - b) * (δ / 2) := by dsimp [mStar]; field_simp [hab_pos.ne']; ring
      rw [show (u - v) - ((mStar - δ / 2) - (mStar + δ / 2)) = (u - v) + δ by ring, hlin_eq]
        at hid
      have hval2 : altObjective V V' w = (a * b / (a + b)) * ((u - v) + δ) ^ 2 / 2 +
          ((a - b) * (δ / 2)) ^ 2 / (2 * (a + b)) := by rw [hval, hid]; field_simp [hab_pos.ne']
      have hbd1 : (a * b / (a + b)) * ((u - v) + δ) ^ 2 / 2 -
          (a * b / (a + b)) * (u - v) ^ 2 / 2 ≤
          δ * ((a * b / (a + b)) * (1 + 2 * (u - v)) / 2) := by
        have h1 : δ + 2 * (u - v) ≤ 1 + 2 * (u - v) := by linarith [min_le_left 1 (ε / (1 + C))]
        have h2 : (a * b / (a + b)) * (δ * (δ + 2 * (u - v))) / 2 ≤
            (a * b / (a + b)) * (δ * (1 + 2 * (u - v))) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 hδ_pos.le) (by positivity)) (by norm_num)
        linarith
      have hbd2 : ((a - b) * (δ / 2)) ^ 2 / (2 * (a + b)) ≤
          δ * ((a - b) ^ 2 / (8 * (a + b))) := by
        have hδ_le1 : δ ≤ 1 := min_le_left _ _
        rw [show ((a - b) * (δ / 2)) ^ 2 / (2 * (a + b)) = δ ^ 2 * ((a - b) ^ 2 / (8 * (a + b)))
          by field_simp [hab_pos.ne']; ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have hC_bd : δ * C ≤ ε := by
        have h1C : (0 : ℝ) < 1 + C := by positivity
        exact (mul_le_mul (min_le_right 1 (ε / (1 + C))) (by linarith) (by positivity)
          (by positivity)).trans_eq (div_mul_cancel₀ ε h1C.ne')
      have hcs := csInf_le hBdd ⟨V', hV'mem, rfl⟩
      dsimp only at hcs; rw [hval2] at hcs; dsimp only [C] at hC_bd
      linarith [hcs, hbd1, hbd2, hC_bd]
    · refine le_csInf (hne.image _) ?_; rintro _ ⟨V', hV', rfl⟩
      have hterm : (a * (u - V'.mean x₁) ^ 2 + b * (v - V'.mean x) ^ 2) / 2 ≤
          altObjective V V' w := by
        rw [altObjective, ← Finset.add_sum_erase _ _ hx₁_mem, ← Finset.add_sum_erase _ _ hx_mem]
        have hrest : 0 ≤ ∑ y ∈ ((Finset.univ.erase 0).erase x₁).erase x,
            (w y : ℝ) * (V.mean y - V'.mean y) ^ 2 / 2 :=
          Finset.sum_nonneg fun y _ ↦ div_nonneg (mul_nonneg (w y).coe_nonneg (sq_nonneg _))
            (by norm_num)
        simp only [a, b, u, v]; linarith
      have hid := weighted_sq_identity (u := u) (v := v) (u' := V'.mean x₁) (v' := V'.mean x)
        hab_pos.ne'
      have hsq : (u - v) ^ 2 ≤ ((u - v) - (V'.mean x₁ - V'.mean x)) ^ 2 := by
        nlinarith [huv, sub_pos.mpr hV']
      have hsq2 : 0 ≤ (a * (u - V'.mean x₁) + b * (v - V'.mean x)) ^ 2 / (a + b) := by positivity
      calc (a * b / (a + b)) * (u - v) ^ 2 / 2
          ≤ (a * b / (a + b)) * ((u - v) - (V'.mean x₁ - V'.mean x)) ^ 2 / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
              (div_nonneg (mul_nonneg ha0 hb0) hab_pos.le)) (by norm_num)
        _ ≤ (a * (u - V'.mean x₁) ^ 2 + b * (v - V'.mean x) ^ 2) / 2 := by rw [hid]; linarith
        _ ≤ altObjective V V' w := hterm

private lemma gaussianAltValue_eq_inf_branches {K : ℕ} (hK : 1 ≤ K) {V : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) (w : Fin (K + 1) → ℝ≥0) :
    gaussianAltValue V w = (Finset.univ.erase x₁).inf' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega))
      fun x ↦ sInf ((fun V' ↦ altObjective V V' w) ''
        {V' : GaussianBandit K | V'.mean x₁ < V'.mean x}) := by
  rw [gaussianAltValue_def]
  have heq_img : (fun V' : GaussianBandit K ↦
        ∑ x ∈ Finset.univ.erase 0, (w x : ℝ) * (klDiv (V.armLaw x) (V'.armLaw x)).toReal) ''
      altBandits V = (fun V' ↦ altObjective V V' w) '' ⋃ x ∈ Finset.univ.erase x₁,
        {V' : GaussianBandit K | V'.mean x₁ < V'.mean x} := by
    ext r; constructor
    · rintro ⟨V', hV', rfl⟩
      obtain ⟨x, hx, hxlt⟩ := (mem_altBandits_iff_of_uniqueBestArm hbest).mp hV'
      exact ⟨V', Set.mem_biUnion (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩) hxlt,
        (altObjective_eq V V' w).symm⟩
    · rintro ⟨V', hV', rfl⟩; rw [Set.mem_iUnion₂] at hV'; obtain ⟨x, hx, hxlt⟩ := hV'
      exact ⟨V', (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
        ⟨x, (Finset.mem_erase.mp hx).1, hxlt⟩, altObjective_eq V V' w⟩
  rw [heq_img]; refine sInf_iUnion_finset_eq _ _ _ ?_ _ (fun V' ↦ altObjective_nonneg V V' w)
  intro x hx; have hne : x ≠ x₁ := (Finset.mem_erase.mp hx).1
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨⟨fun y ↦ if y = x₁ then -1 else V.mean y, by simp [hne, V.mean_zero]⟩,
      by simp [hne, V.mean_zero]⟩
  · exact ⟨⟨fun y ↦ if y = x then V.mean x₁ + 1 else V.mean y, by simp [hx0.symm, V.mean_zero]⟩,
      by simp [hne.symm]⟩

/-- **Lattimore Problem 33.4(a)** (`(375)`, `(1041)`, `(1607)`), case `x₁ ≠ 0` and `2 ≤ K`:
exact closed form including the null-arm comparison term. -/
theorem gaussianAltFormula {K : ℕ} {V : GaussianBandit K} {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V x₁) (hx₁ : x₁ ≠ 0)
    (hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty)
    (w : Fin (K + 1) → ℝ≥0) :
    gaussianAltValue V w = min ((w x₁ : ℝ) * (V.mean x₁) ^ 2 / 2)
      (((Finset.univ.erase 0).erase x₁).inf' hne fun x ↦
        ((w x₁ : ℝ) * (w x : ℝ) / ((w x₁ : ℝ) + (w x : ℝ))) *
          (V.mean x₁ - V.mean x) ^ 2 / 2) := by
  have hK : 1 ≤ K := by
    obtain ⟨x, hx⟩ := hne
    have hcard := Finset.one_lt_card.mpr ⟨0, Finset.mem_univ 0, x, Finset.mem_univ x,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm⟩
    rw [Finset.card_univ, Fintype.card_fin] at hcard; omega
  rw [gaussianAltValue_eq_inf_branches hK hbest w]
  have hsplit : Finset.univ.erase x₁ =
      insert 0 ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁) := by
    ext y; by_cases hy : y = 0 <;> simp [hy, hx₁.symm]
  rw [Finset.inf'_congr _ hsplit (fun _ _ ↦ rfl), Finset.inf'_insert hne]
  congr 1
  · rw [show {V' : GaussianBandit K | V'.mean x₁ < V'.mean 0} =
      {V' : GaussianBandit K | 0 < (-1 : ℝ) * V'.mean x₁} from by ext V'; simp [V'.mean_zero]]
    exact sInf_altPair_zero w hx₁ (Or.inr rfl) (by simpa [V.mean_zero] using hbest 0 hx₁.symm)
  · refine Finset.inf'_congr _ rfl fun x hx ↦ sInf_altPair_nonzero w hx₁
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
      (hbest x (Finset.mem_erase.mp hx).1)

/-- **Lattimore Problem 33.4(a)**, case `K = 1` and `x₁ ≠ 0`. -/
theorem gaussianAltValue_eq_of_uniqueBestArm_of_one {V : GaussianBandit 1} {x₁ : Fin 2}
    (hbest : UniqueBestArm V x₁) (hx₁ : x₁ ≠ 0) (w : Fin 2 → ℝ≥0) :
    gaussianAltValue V w = (w x₁ : ℝ) * (V.mean x₁) ^ 2 / 2 := by
  rw [gaussianAltValue_eq_inf_branches le_rfl hbest w]
  have hsing : Finset.univ.erase x₁ = {0} := by fin_cases x₁ <;> [contradiction; decide]
  rw [Finset.inf'_congr _ hsing (fun _ _ ↦ rfl), Finset.inf'_singleton,
    show {V' : GaussianBandit 1 | V'.mean x₁ < V'.mean 0} =
      {V' : GaussianBandit 1 | 0 < (-1 : ℝ) * V'.mean x₁} from by ext V'; simp [V'.mean_zero]]
  exact sInf_altPair_zero w hx₁ (Or.inr rfl) (by simpa [V.mean_zero] using hbest 0 hx₁.symm)

/-- **Repaired `(375)`**: when `2 ≤ K`, `UniqueBestArm V x₁`, `x₁ ≠ 0`, and all arm means are
nonnegative, the null-arm comparison term is dominated and `gaussianAltValue V w` simplifies
strictly to the `inf'` over `(Finset.univ.erase 0).erase x₁`. -/
theorem gaussianAltValue_eq_inf'_of_nonneg {K : ℕ} (hK : 2 ≤ K) {V : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) (hx₁ : x₁ ≠ 0)
    (hnn : ∀ x : Fin (K + 1), 0 ≤ V.mean x) (w : Fin (K + 1) → ℝ≥0) :
    gaussianAltValue V w = ((Finset.univ.erase 0).erase x₁).inf'
      (Finset.card_pos.mp (lt_of_lt_of_le (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega) Finset.pred_card_le_card_erase))
      fun x ↦ ((w x₁ : ℝ) * (w x : ℝ) / ((w x₁ : ℝ) + (w x : ℝ))) *
        (V.mean x₁ - V.mean x) ^ 2 / 2 := by
  have hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by simp; omega) Finset.pred_card_le_card_erase)
  rw [gaussianAltFormula hbest hx₁ hne w, min_eq_right]
  obtain ⟨x, hx⟩ := hne; refine (Finset.inf'_le _ hx).trans ?_
  have hsq : (V.mean x₁ - V.mean x) ^ 2 ≤ (V.mean x₁) ^ 2 := by
    have := hnn x₁; have := hnn x; have := (hbest x (Finset.mem_erase.mp hx).1).le; nlinarith
  have hw_le : (w x₁ : ℝ) * (w x : ℝ) / ((w x₁ : ℝ) + (w x : ℝ)) ≤ (w x₁ : ℝ) := by
    rcases (add_nonneg (w x₁).coe_nonneg (w x).coe_nonneg).eq_or_lt' with hab0 | hab_pos
    · simp [show (w x₁ : ℝ) = 0 by linarith [(w x₁).coe_nonneg, (w x).coe_nonneg]]
    · rw [div_le_iff₀ hab_pos]; nlinarith [(w x₁).coe_nonneg, (w x).coe_nonneg]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hw_le hsq (sq_nonneg _) (w x₁).coe_nonneg) (by norm_num)

/-- **Lattimore Problem 33.4(a)**, case `UniqueBestArm V 0` (`1 ≤ K`). -/
theorem gaussianAltValue_eq_inf'_of_uniqueBestArm_zero {K : ℕ} (hK : 1 ≤ K)
    {V : GaussianBandit K} (hbest : UniqueBestArm V 0) (w : Fin (K + 1) → ℝ≥0) :
    gaussianAltValue V w = (Finset.univ.erase 0).inf' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega)) fun x ↦ (w x : ℝ) * (V.mean x) ^ 2 / 2 := by
  rw [gaussianAltValue_eq_inf_branches hK hbest w]
  refine Finset.inf'_congr _ rfl fun x hx ↦ ?_
  have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
  rw [show {V' : GaussianBandit K | V'.mean 0 < V'.mean x} =
    {V' : GaussianBandit K | 0 < (1 : ℝ) * V'.mean x} from by ext V'; simp [V'.mean_zero]]
  exact sInf_altPair_zero w hx0 (Or.inl rfl) (by simpa [V.mean_zero] using hbest x hx0)

/-- Strict positivity of `gaussianAltValue V w` whenever `1 ≤ K`, `V` has a unique best arm, and
all active-arm weights `w x` (`x ≠ 0`) are strictly positive. -/
theorem gaussianAltValue_pos {K : ℕ} (hK : 1 ≤ K) {V : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) {w : Fin (K + 1) → ℝ≥0}
    (hw : ∀ x ≠ 0, 0 < w x) : 0 < gaussianAltValue V w := by
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · rw [gaussianAltValue_eq_inf'_of_uniqueBestArm_zero hK hbest w, Finset.lt_inf'_iff]
    intro x hx; have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    exact div_pos (mul_pos (hw x hx0)
      (sq_pos_of_neg (by simpa [V.mean_zero] using hbest x hx0))) (by norm_num)
  · have hVx₁ : 0 < V.mean x₁ := by simpa [V.mean_zero] using hbest 0 hx₁.symm
    have hnull_pos : 0 < (w x₁ : ℝ) * (V.mean x₁) ^ 2 / 2 :=
      div_pos (mul_pos (hw x₁ hx₁) (sq_pos_of_pos hVx₁)) (by norm_num)
    by_cases hK2 : 2 ≤ K
    · have hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (by simp; omega) Finset.pred_card_le_card_erase)
      rw [gaussianAltFormula hbest hx₁ hne w, lt_min_iff, Finset.lt_inf'_iff]
      refine ⟨hnull_pos, fun x hx ↦ ?_⟩
      have hwx : (0 : ℝ) < (w x : ℝ) := hw x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      exact div_pos (mul_pos (div_pos (mul_pos (hw x₁ hx₁) hwx)
        (add_pos (NNReal.coe_pos.mpr (hw x₁ hx₁)) hwx))
        (sq_pos_of_pos (sub_pos.mpr (hbest x (Finset.mem_erase.mp hx).1)))) (by norm_num)
    · have hK1 : K = 1 := by omega
      subst hK1; rw [gaussianAltValue_eq_of_uniqueBestArm_of_one hbest hx₁ w]; exact hnull_pos

private lemma continuous_nnreal_harmonic :
    Continuous fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) * (p.2 : ℝ) / ((p.1 : ℝ) + (p.2 : ℝ)) := by
  rw [continuous_iff_continuousAt]; rintro ⟨a, b⟩
  rcases (add_nonneg a.coe_nonneg b.coe_nonneg).eq_or_lt' with hab0 | hab_pos
  · have ha0 : a = 0 := NNReal.coe_eq_zero.mp (by linarith [a.coe_nonneg, b.coe_nonneg])
    have hb0 : b = 0 := NNReal.coe_eq_zero.mp (by linarith [a.coe_nonneg, b.coe_nonneg])
    subst ha0 hb0; rw [Metric.continuousAt_iff]
    refine fun ε hε ↦ ⟨ε, hε, fun {p} hdist ↦ ?_⟩
    have hp1_lt : (p.1 : ℝ) < ε := by
      simpa [NNReal.dist_eq, abs_of_nonneg p.1.coe_nonneg] using
        lt_of_le_of_lt (le_max_left _ _) hdist
    have hle_p1 : (p.1 : ℝ) * (p.2 : ℝ) / ((p.1 : ℝ) + (p.2 : ℝ)) ≤ (p.1 : ℝ) := by
      rcases (add_nonneg p.1.coe_nonneg p.2.coe_nonneg).eq_or_lt' with h0 | hpos
      · simp [show (p.1 : ℝ) = 0 by linarith [p.1.coe_nonneg, p.2.coe_nonneg]]
      · rw [div_le_iff₀ hpos]; nlinarith [p.1.coe_nonneg, p.2.coe_nonneg]
    rw [Real.dist_eq, show ((0 : ℝ≥0) : ℝ) * ((0 : ℝ≥0) : ℝ) /
      (((0 : ℝ≥0) : ℝ) + ((0 : ℝ≥0) : ℝ)) = 0 by simp, sub_zero, abs_of_nonneg (by positivity)]
    exact hle_p1.trans_lt hp1_lt
  · exact ContinuousAt.div ((NNReal.continuous_coe.comp continuous_fst).continuousAt.mul
        (NNReal.continuous_coe.comp continuous_snd).continuousAt)
      ((NNReal.continuous_coe.comp continuous_fst).continuousAt.add
        (NNReal.continuous_coe.comp continuous_snd).continuousAt) hab_pos.ne'

/-- Joint continuity `(1607)` of `(V', w') ↦ gaussianAltValue V' w'` at `(V, w)` whenever `V`
has a unique best arm. -/
theorem continuousAt_gaussianAltValue {K : ℕ} {V : GaussianBandit K}
    (hbest_ex : ∃ x₁, UniqueBestArm V x₁) (w : Fin (K + 1) → ℝ≥0) :
    ContinuousAt
      (fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦ gaussianAltValue p.1 p.2) (V, w) := by
  by_cases hK : 1 ≤ K
  · obtain ⟨x₁, hbest⟩ := hbest_ex
    have hev : ∀ᶠ p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) in 𝓝 (V, w),
        UniqueBestArm p.1 x₁ := by
      have hball := prod_mem_nhds (Metric.ball_mem_nhds V (half_pos (armGap_pos hK hbest)))
        (Filter.univ_mem : (Set.univ : Set (Fin (K + 1) → ℝ≥0)) ∈ 𝓝 w)
      filter_upwards [hball] with p hp
      exact uniqueBestArm_of_infDist_lt hK (by
        rw [← dist_gaussianBandit_eq_infDist, dist_comm]; exact hp.1)
    have hm : ∀ x, Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦ p.1.mean x :=
      fun x ↦ (continuous_gaussianBandit_mean_apply x).comp continuous_fst
    have hw : ∀ x, Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦ (p.2 x : ℝ) :=
      fun x ↦ NNReal.continuous_coe.comp ((continuous_apply x).comp continuous_snd)
    rcases eq_or_ne x₁ 0 with rfl | hx₁
    · have hg : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦
          (Finset.univ.erase 0).inf' (Finset.card_pos.mp (by
            simp [Finset.card_erase_of_mem]; omega)) fun x ↦ (p.2 x : ℝ) * (p.1.mean x) ^ 2 / 2 :=
        Continuous.finset_inf'_apply _ fun x _ ↦ ((hw x).mul ((hm x).pow 2)).div_const 2
      refine hg.continuousAt.congr ?_
      filter_upwards [hev] with p hp
      exact (gaussianAltValue_eq_inf'_of_uniqueBestArm_zero hK hp p.2).symm
    · have hnull : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦
          (p.2 x₁ : ℝ) * (p.1.mean x₁) ^ 2 / 2 := ((hw x₁).mul ((hm x₁).pow 2)).div_const 2
      by_cases hK2 : 2 ≤ K
      · have hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le (by simp; omega) Finset.pred_card_le_card_erase)
        have hg : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦
            min ((p.2 x₁ : ℝ) * (p.1.mean x₁) ^ 2 / 2)
              (((Finset.univ.erase 0).erase x₁).inf' hne fun x ↦
                ((p.2 x₁ : ℝ) * (p.2 x : ℝ) / ((p.2 x₁ : ℝ) + (p.2 x : ℝ))) *
                  (p.1.mean x₁ - p.1.mean x) ^ 2 / 2) := by
          refine hnull.min (Continuous.finset_inf'_apply hne fun x _ ↦ ?_)
          have hpair : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦
              (p.2 x₁, p.2 x) :=
            ((continuous_apply x₁).comp continuous_snd).prodMk
              ((continuous_apply x).comp continuous_snd)
          have hharm : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦
              (p.2 x₁ : ℝ) * (p.2 x : ℝ) / ((p.2 x₁ : ℝ) + (p.2 x : ℝ)) :=
            continuous_nnreal_harmonic.comp hpair
          have hsq : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦
              (p.1.mean x₁ - p.1.mean x) ^ 2 := ((hm x₁).sub (hm x)).pow 2
          exact (hharm.mul hsq).div_const 2
        refine hg.continuousAt.congr ?_
        filter_upwards [hev] with p hp; exact (gaussianAltFormula hp hx₁ hne p.2).symm
      · have hK1 : K = 1 := by omega
        subst hK1; refine hnull.continuousAt.congr ?_
        filter_upwards [hev] with p hp
        exact (gaussianAltValue_eq_of_uniqueBestArm_of_one hp hx₁ p.2).symm
  · have hK0 : K = 0 := by omega
    subst hK0
    have hconst : (fun p : GaussianBandit 0 × (Fin 1 → ℝ≥0) ↦ gaussianAltValue p.1 p.2) =
        fun _ ↦ 0 := by
      ext p; rw [gaussianAltValue_def]
      have hemp : altBandits p.1 = ∅ := by
        rw [altBandits_def]; ext V'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.not_disjoint_iff]
        exact ⟨0, by simp [bestArmSet_def, Fin.forall_fin_one],
          by simp [bestArmSet_def, Fin.forall_fin_one]⟩
      simp [hemp]
    rw [hconst]; exact continuousAt_const

/-- Uniform continuity ratio inequality `(1037)`: whenever `V.infDist Vhat ≤ ε` with
`0 ≤ ε` and `2 * ε < armGap hK V x₁`, `(1 - 2 * ε / armGap hK V x₁)^2 * gaussianAltValue V T ≤
gaussianAltValue Vhat T` uniformly over all arm-count/weight vectors `T : Fin (K + 1) → ℝ≥0`. -/
theorem mul_gaussianAltValue_le_of_infDist_le {K : ℕ} (hK : 1 ≤ K) {V Vhat : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_gap : 2 * ε < armGap hK V x₁) (hdist : V.infDist Vhat ≤ ε)
    (T : Fin (K + 1) → ℝ≥0) :
    (1 - 2 * ε / armGap hK V x₁) ^ 2 * gaussianAltValue V T ≤ gaussianAltValue Vhat T := by
  let gap : ℝ := armGap hK V x₁
  have hgap : 0 < gap := armGap_pos hK hbest
  have hc_pos : 0 < 1 - 2 * ε / gap := sub_pos.mpr ((div_lt_one hgap).mpr hε_gap)
  have hbest_hat : UniqueBestArm Vhat x₁ :=
    uniqueBestArm_of_infDist_lt hK (lt_of_le_of_lt hdist (by linarith))
  have hdiff_sq : ∀ x : Fin (K + 1), x ≠ x₁ →
      (1 - 2 * ε / gap) ^ 2 * (V.mean x₁ - V.mean x) ^ 2 ≤
        (Vhat.mean x₁ - Vhat.mean x) ^ 2 := by
    intro x hx; have hge_gap := armGap_le hK V hx
    have hd1 := abs_le.mp ((GaussianBandit.abs_sub_le_infDist V Vhat x₁).trans hdist)
    have hd2 := abs_le.mp ((GaussianBandit.abs_sub_le_infDist V Vhat x).trans hdist)
    have h2ε : 2 * ε ≤ (2 * ε / gap) * (V.mean x₁ - V.mean x) :=
      (show 2 * ε = (2 * ε / gap) * gap by field_simp [hgap.ne']).trans_le
        (mul_le_mul_of_nonneg_left hge_gap (div_nonneg (by linarith) hgap.le))
    have h1 : 0 ≤ (1 - 2 * ε / gap) * (V.mean x₁ - V.mean x) :=
      mul_nonneg hc_pos.le (sub_nonneg.mpr (hbest x hx).le)
    rw [← mul_pow]; exact sq_le_sq' (by linarith) (by linarith)
  have hscale : ∀ (c u v : ℝ), 0 ≤ c → (1 - 2 * ε / gap) ^ 2 * u ^ 2 ≤ v ^ 2 →
      (1 - 2 * ε / gap) ^ 2 * (c * u ^ 2 / 2) ≤ c * v ^ 2 / 2 := fun c u v hc hsq ↦
    (show (1 - 2 * ε / gap) ^ 2 * (c * u ^ 2 / 2) = c * ((1 - 2 * ε / gap) ^ 2 * u ^ 2) / 2 by
      ring).trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) (by norm_num))
  rcases eq_or_ne x₁ 0 with rfl | hx₁
  · rw [gaussianAltValue_eq_inf'_of_uniqueBestArm_zero hK hbest T,
      gaussianAltValue_eq_inf'_of_uniqueBestArm_zero hK hbest_hat T, Finset.le_inf'_iff]
    intro x hx; have hsq := hdiff_sq x (Finset.mem_erase.mp hx).1
    rw [V.mean_zero, Vhat.mean_zero, zero_sub, zero_sub, neg_sq, neg_sq] at hsq
    exact (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hx) (sq_nonneg _)).trans
      (hscale (T x : ℝ) (V.mean x) (Vhat.mean x) (T x).coe_nonneg hsq)
  · have hnull_bd : (1 - 2 * ε / gap) ^ 2 * ((T x₁ : ℝ) * (V.mean x₁) ^ 2 / 2) ≤
        (T x₁ : ℝ) * (Vhat.mean x₁) ^ 2 / 2 := by
      have hsq := hdiff_sq 0 hx₁.symm; rw [V.mean_zero, Vhat.mean_zero, sub_zero, sub_zero] at hsq
      exact hscale (T x₁ : ℝ) (V.mean x₁) (Vhat.mean x₁) (T x₁).coe_nonneg hsq
    by_cases hK2 : 2 ≤ K
    · have hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (by simp; omega) Finset.pred_card_le_card_erase)
      rw [gaussianAltFormula hbest hx₁ hne T, gaussianAltFormula hbest_hat hx₁ hne T, le_min_iff]
      refine ⟨(mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)).trans hnull_bd, ?_⟩
      rw [Finset.le_inf'_iff]; intro x hx
      exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (Finset.inf'_le _ hx))
        (sq_nonneg _)).trans (hscale _ _ _ (by positivity) (hdiff_sq x (Finset.mem_erase.mp hx).1))
    · have hK1 : K = 1 := by omega
      subst hK1; rw [gaussianAltValue_eq_of_uniqueBestArm_of_one hbest hx₁ T,
        gaussianAltValue_eq_of_uniqueBestArm_of_one hbest_hat hx₁ T]; exact hnull_bd

end AltBanditProblem

section GaussianChiSq

private lemma rnDeriv_gaussianReal_one_toReal_ae (m : ℝ) :
    (fun z : ℝ ↦ ((gaussianReal m 1).rnDeriv (gaussianReal 0 1) z).toReal) =ᵐ[gaussianReal 0 1]
      fun z : ℝ ↦ Real.exp (-m ^ 2 / 2) * Real.exp (m * z) := by
  have hdiv : (gaussianReal m 1).rnDeriv (gaussianReal 0 1) =ᵐ[volume]
      fun z ↦ (gaussianReal m 1).rnDeriv volume z / (gaussianReal 0 1).rnDeriv volume z :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
      (Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous m one_ne_zero)
        (gaussianReal_absolutelyContinuous 0 one_ne_zero))
  refine (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le ?_
  filter_upwards [hdiv, rnDeriv_gaussianReal m 1, rnDeriv_gaussianReal 0 1] with z hz h1 h2
  rw [hz, h1, h2, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    gaussianPDFReal_def, gaussianPDFReal_def]
  have hc : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
  have hn : Real.exp (-(z - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  simp only [NNReal.coe_one, mul_one, sub_zero]; field_simp [hc, hn]
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Finiteness of `chiSqDiv (gaussianReal m 1) (gaussianReal 0 1)` for every mean `m : ℝ`. -/
theorem chiSqDiv_gaussianReal_one_ne_top (m : ℝ) :
    chiSqDiv (gaussianReal m 1) (gaussianReal 0 1) ≠ ∞ := by
  have hac := gaussianReal_absolutelyContinuous_gaussianReal m 0 one_ne_zero one_ne_zero
  have hint_fn : Integrable
      (fun z : ℝ ↦ (Real.exp (-m ^ 2 / 2) * Real.exp (m * z) - 1) ^ 2) (gaussianReal 0 1) := by
    have heq : (fun z : ℝ ↦ (Real.exp (-m ^ 2 / 2) * Real.exp (m * z) - 1) ^ 2) =
        fun z : ℝ ↦ Real.exp (-m ^ 2) * Real.exp ((2 * m) * z) -
          2 * Real.exp (-m ^ 2 / 2) * Real.exp (m * z) + 1 := by
      ext z; rw [sub_sq, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * (-m ^ 2 / 2) = -m ^ 2 by ring, show (2 : ℕ) * (m * z) = 2 * m * z by ring]
      ring
    rw [heq]; exact (((integrable_exp_mul_gaussianReal (2 * m)).const_mul _).sub
      ((integrable_exp_mul_gaussianReal m).const_mul _)).add (integrable_const 1)
  have hint : Integrable
      (fun z ↦ (((gaussianReal m 1).rnDeriv (gaussianReal 0 1) z).toReal - 1) ^ 2)
      (gaussianReal 0 1) :=
    hint_fn.congr (by filter_upwards [rnDeriv_gaussianReal_one_toReal_ae m] with z hz; rw [← hz])
  rw [chiSqDiv_of_ac hac,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

private lemma integral_rnDeriv_sub_one_mul_gaussianReal (m₁ m₂ : ℝ) :
    ∫ z, (((gaussianReal m₁ 1).rnDeriv (gaussianReal 0 1) z).toReal - 1) *
        (((gaussianReal m₂ 1).rnDeriv (gaussianReal 0 1) z).toReal - 1) ∂(gaussianReal 0 1) =
      Real.exp (m₁ * m₂) - 1 := by
  have hae : (fun z : ℝ ↦
        (((gaussianReal m₁ 1).rnDeriv (gaussianReal 0 1) z).toReal - 1) *
          (((gaussianReal m₂ 1).rnDeriv (gaussianReal 0 1) z).toReal - 1)) =ᵐ[gaussianReal 0 1]
      fun z : ℝ ↦ Real.exp (-(m₁ ^ 2 + m₂ ^ 2) / 2) * Real.exp ((m₁ + m₂) * z) -
        Real.exp (-m₁ ^ 2 / 2) * Real.exp (m₁ * z) -
        Real.exp (-m₂ ^ 2 / 2) * Real.exp (m₂ * z) + 1 := by
    filter_upwards [rnDeriv_gaussianReal_one_toReal_ae m₁,
      rnDeriv_gaussianReal_one_toReal_ae m₂] with z h1 h2
    rw [h1, h2]
    have hp1 : Real.exp (-m₁ ^ 2 / 2) * Real.exp (-m₂ ^ 2 / 2) =
        Real.exp (-(m₁ ^ 2 + m₂ ^ 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hp2 : Real.exp (m₁ * z) * Real.exp (m₂ * z) = Real.exp ((m₁ + m₂) * z) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (Real.exp (m₁ * z) * Real.exp (m₂ * z)) * hp1 +
      Real.exp (-(m₁ ^ 2 + m₂ ^ 2) / 2) * hp2
  have hint_mgf (t : ℝ) : ∫ z, Real.exp (t * z) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have hint1 := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (m₁ + m₂)).const_mul
    (Real.exp (-(m₁ ^ 2 + m₂ ^ 2) / 2))
  have hint2 := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) m₁).const_mul
    (Real.exp (-m₁ ^ 2 / 2))
  have hint3 := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) m₂).const_mul
    (Real.exp (-m₂ ^ 2 / 2))
  rw [integral_congr_ae hae,
    integral_add (f := fun z ↦ Real.exp (-(m₁ ^ 2 + m₂ ^ 2) / 2) * Real.exp ((m₁ + m₂) * z) -
      Real.exp (-m₁ ^ 2 / 2) * Real.exp (m₁ * z) - Real.exp (-m₂ ^ 2 / 2) * Real.exp (m₂ * z))
      (g := fun _ ↦ 1) ((hint1.sub hint2).sub hint3) (integrable_const 1),
    integral_sub (f := fun z ↦ Real.exp (-(m₁ ^ 2 + m₂ ^ 2) / 2) * Real.exp ((m₁ + m₂) * z) -
      Real.exp (-m₁ ^ 2 / 2) * Real.exp (m₁ * z)) (hint1.sub hint2) hint3,
    integral_sub hint1 hint2, integral_const_mul, integral_const_mul, integral_const_mul,
    hint_mgf (m₁ + m₂), hint_mgf m₁, hint_mgf m₂, integral_const, probReal_univ, smul_eq_mul,
    mul_one, show Real.exp (-(m₁ ^ 2 + m₂ ^ 2) / 2) * Real.exp ((m₁ + m₂) ^ 2 / 2) =
      Real.exp (m₁ * m₂) by rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (-m₁ ^ 2 / 2) * Real.exp (m₁ ^ 2 / 2) = 1 by
      rw [← Real.exp_add, show -m₁ ^ 2 / 2 + m₁ ^ 2 / 2 = 0 by ring, Real.exp_zero],
    show Real.exp (-m₂ ^ 2 / 2) * Real.exp (m₂ ^ 2 / 2) = 1 by
      rw [← Real.exp_add, show -m₂ ^ 2 / 2 + m₂ ^ 2 / 2 = 0 by ring, Real.exp_zero]]
  ring

private lemma nonNullMix_cons_zero {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (w : Fin (K + 1) → ℝ≥0) (q₀ : Measure 𝒵) (q : Fin (K + 1) → Measure 𝒵) :
    nonNullMix (Fin.cons 0 w) (Fin.cons q₀ q) = nonNullMix w q := by
  rw [nonNullMix_def, nonNullMix_def, Fin.sum_univ_succ]; simp

/-- Finiteness of `chiSqDiv` for any unit-variance Gaussian mixture against `𝒩(0, 1)`. -/
theorem chiSqDiv_gaussianReal_mix_ne_top {K : ℕ} (μ : Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → ℝ≥0) :
    chiSqDiv (nonNullMix w (fun x ↦ gaussianReal (μ x) 1)) (gaussianReal 0 1) ≠ ∞ := by
  let q' : Fin (K + 2) → Measure ℝ := Fin.cons (gaussianReal 0 1) (fun x ↦ gaussianReal (μ x) 1)
  have hprob : ∀ i : Fin (K + 2), IsProbabilityMeasure (q' i) := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
      simp only [q', Fin.cons_zero, Fin.cons_succ] <;> infer_instance
  have hχ : ∀ i ≠ 0, chiSqDiv (q' i) (q' 0) ≠ ∞ := fun i hi ↦ by
    obtain ⟨x, rfl⟩ := Fin.exists_succ_eq.mpr hi
    simpa [q'] using chiSqDiv_gaussianReal_one_ne_top (μ x)
  simpa [q', nonNullMix_cons_zero] using
    @chiSqDiv_nonNullMix_ne_top _ _ _ q' hprob hχ (Fin.cons 0 w)

/-- **Repaired `(380)`**: exact closed-form `χ²`-divergence for a convex mixture of unit-variance
Gaussians against `𝒩(0, 1)`. -/
theorem toReal_chiSqDiv_gaussianReal_mix_eq {K : ℕ} (μ : Fin (K + 1) → ℝ)
    {w : Fin (K + 1) → ℝ≥0} (hw : ∑ x : Fin (K + 1), w x = 1) :
    (chiSqDiv (nonNullMix w (fun x ↦ gaussianReal (μ x) 1)) (gaussianReal 0 1)).toReal =
      (∑ x : Fin (K + 1), ∑ y : Fin (K + 1), (w x : ℝ) * (w y : ℝ) * Real.exp (μ x * μ y)) -
        1 := by
  let w' : Fin (K + 2) → ℝ≥0 := Fin.cons 0 w
  let q' : Fin (K + 2) → Measure ℝ := Fin.cons (gaussianReal 0 1) (fun x ↦ gaussianReal (μ x) 1)
  have hw' : ∑ i : Fin (K + 2), w' i = 1 := by rw [Fin.sum_univ_succ]; simp [w', hw]
  have hprob : ∀ i : Fin (K + 2), IsProbabilityMeasure (q' i) := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
      simp only [q', Fin.cons_zero, Fin.cons_succ] <;> infer_instance
  have hχ : ∀ i ≠ 0, chiSqDiv (q' i) (q' 0) ≠ ∞ := fun i hi ↦ by
    obtain ⟨x, rfl⟩ := Fin.exists_succ_eq.mpr hi
    simpa [q'] using chiSqDiv_gaussianReal_one_ne_top (μ x)
  have hmix_eq := @toReal_chiSqDiv_nonNullMix_eq _ _ _ q' hprob hχ w' hw'
  have hw0 : w' 0 = 0 := rfl
  have hw_s : ∀ x : Fin (K + 1), w' x.succ = w x := fun _ ↦ rfl
  have hq_s : ∀ x : Fin (K + 1), q' x.succ = gaussianReal (μ x) 1 := fun _ ↦ rfl
  rw [show nonNullMix w' q' = nonNullMix w fun x ↦ gaussianReal (μ x) 1 from
    nonNullMix_cons_zero _ _ _, show q' 0 = gaussianReal 0 1 from rfl] at hmix_eq
  rw [hmix_eq, Fin.sum_univ_succ]
  simp only [hw0, hw_s, hq_s, NNReal.coe_zero, zero_mul, Finset.sum_const_zero, zero_add]
  have hinner : ∀ x : Fin (K + 1),
      ∑ j : Fin (K + 2), (w x : ℝ) * (w' j : ℝ) *
        ∫ z, (((gaussianReal (μ x) 1).rnDeriv (gaussianReal 0 1) z).toReal - 1) *
          (((q' j).rnDeriv (gaussianReal 0 1) z).toReal - 1) ∂(gaussianReal 0 1) =
      ∑ y : Fin (K + 1), (w x : ℝ) * (w y : ℝ) * (Real.exp (μ x * μ y) - 1) := fun x ↦ by
    rw [Fin.sum_univ_succ]
    simp only [hw0, hw_s, hq_s, NNReal.coe_zero, mul_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_rnDeriv_sub_one_mul_gaussianReal]
  simp_rw [hinner, mul_sub, mul_one, Finset.sum_sub_distrib]
  have hw_real : ∑ x : Fin (K + 1), (w x : ℝ) = 1 := by simpa using congrArg NNReal.toReal hw
  rw [show ∑ x : Fin (K + 1), ∑ y : Fin (K + 1), (w x : ℝ) * (w y : ℝ) = 1 by
    simp_rw [← Finset.mul_sum, hw_real, mul_one]; exact hw_real]

private lemma rnDeriv_finset_sum_nnreal' {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (w : ι → ℝ≥0) (μ : ι → Measure α) (ν : Measure α)
    [∀ i, IsFiniteMeasure (μ i)] [SigmaFinite ν] :
    (∑ i : ι, w i • μ i).rnDeriv ν =ᵐ[ν]
      fun z ↦ ∑ i : ι, (w i : ℝ≥0∞) * (μ i).rnDeriv ν z := by
  classical
  have hind : ∀ s : Finset ι, (∑ i ∈ s, w i • μ i).rnDeriv ν =ᵐ[ν]
      fun z ↦ ∑ i ∈ s, (w i : ℝ≥0∞) * (μ i).rnDeriv ν z := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Measure.rnDeriv_zero ν
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Measure.rnDeriv_add' (w a • μ a) (∑ i ∈ s, w i • μ i) ν,
        Measure.rnDeriv_smul_left' (μ a) ν (w a), ih] with z hadd hsm hrest
      rw [Pi.add_apply] at hadd; rw [hadd, hsm, hrest, Pi.smul_apply]
      simp [ENNReal.smul_def, smul_eq_mul]
  exact hind Finset.univ

/-- Global continuity `(1611)` of `w ↦ (chiSqDiv (nonNullMix w q) (q 0)).toReal` on
`Fin (K + 1) → ℝ≥0` whenever `∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞`. -/
theorem continuous_toReal_chiSqDiv_nonNullMix {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞) :
    Continuous fun w : Fin (K + 1) → ℝ≥0 ↦ (chiSqDiv (nonNullMix w q) (q 0)).toReal := by
  have hχ_all : ∀ x : Fin (K + 1), chiSqDiv (q x) (q 0) ≠ ∞ := fun x ↦ by
    by_cases hx : x = 0 <;> [subst hx; exact hχ x hx]; simp
  let r : Fin (K + 1) → 𝒵 → ℝ := fun x z ↦ ((q x).rnDeriv (q 0) z).toReal
  have hr_mem : ∀ x, MemLp (r x) 2 (q 0) := fun x ↦ memLp_two_rnDeriv_of_chiSqDiv_ne_top (hχ_all x)
  have hint_prod : ∀ x y, Integrable (fun z ↦ r x z * r y z) (q 0) :=
    fun x y ↦ (hr_mem x).integrable_mul (hr_mem y)
  have hint_r : ∀ x, Integrable (r x) (q 0) := fun x ↦ (hr_mem x).integrable one_le_two
  have hint_eq_one : ∀ x, ∫ z, r x z ∂(q 0) = 1 := fun x ↦ by
    rw [Measure.integral_toReal_rnDeriv (absolutelyContinuous_of_chiSqDiv_ne_top (hχ_all x)),
      probReal_univ]
  have heq : (fun w : Fin (K + 1) → ℝ≥0 ↦ (chiSqDiv (nonNullMix w q) (q 0)).toReal) =
      fun w ↦ (∑ x : Fin (K + 1), ∑ y : Fin (K + 1),
        (w x : ℝ) * (w y : ℝ) * ∫ z, r x z * r y z ∂(q 0)) -
        2 * (∑ x : Fin (K + 1), (w x : ℝ)) + 1 := by
    ext w
    rw [← integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv (chiSqDiv_nonNullMix_ne_top hχ w)]
    have hae_sq :
        (fun z ↦ (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2) =ᵐ[q 0]
          fun z ↦ (∑ x : Fin (K + 1), ∑ y : Fin (K + 1),
            (w x : ℝ) * (w y : ℝ) * (r x z * r y z)) -
            2 * (∑ x : Fin (K + 1), (w x : ℝ) * r x z) + 1 := by
      filter_upwards [rnDeriv_finset_sum_nnreal' w q (q 0),
        ae_all_iff.mpr fun x ↦ Measure.rnDeriv_lt_top (q x) (q 0)] with z hz hlt
      have hsum_real : ((nonNullMix w q).rnDeriv (q 0) z).toReal =
          ∑ x : Fin (K + 1), (w x : ℝ) * r x z := by
        rw [nonNullMix_def, hz, ENNReal.toReal_sum]
        · exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
        · exact fun x _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hlt x).ne
      have hsq : (∑ x : Fin (K + 1), (w x : ℝ) * r x z) ^ 2 =
          ∑ x : Fin (K + 1), ∑ y : Fin (K + 1), (w x : ℝ) * (w y : ℝ) * (r x z * r y z) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hsum_real, ← hsq]; ring
    have hint_dbl : Integrable (fun z ↦ ∑ x : Fin (K + 1), ∑ y : Fin (K + 1),
        (w x : ℝ) * (w y : ℝ) * (r x z * r y z)) (q 0) :=
      integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ (hint_prod x y).const_mul _
    have hint_lin : Integrable (fun z ↦ 2 * ∑ x : Fin (K + 1), (w x : ℝ) * r x z) (q 0) :=
      (integrable_finsetSum _ fun x _ ↦ (hint_r x).const_mul (w x : ℝ)).const_mul 2
    rw [integral_congr_ae hae_sq,
      integral_add (f := fun z ↦ (∑ x, ∑ y, (w x : ℝ) * (w y : ℝ) * (r x z * r y z)) -
        2 * ∑ x, (w x : ℝ) * r x z) (g := fun _ ↦ 1) (hint_dbl.sub hint_lin) (integrable_const 1),
      integral_sub hint_dbl hint_lin, integral_finsetSum _ (fun x _ ↦
        integrable_finsetSum _ fun y _ ↦ (hint_prod x y).const_mul _),
      integral_const_mul, integral_finsetSum _ fun x _ ↦ (hint_r x).const_mul (w x : ℝ),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    simp_rw [integral_finsetSum _ fun y _ ↦ (hint_prod _ y).const_mul _, integral_const_mul,
      hint_eq_one, mul_one]
  rw [heq]; fun_prop

end GaussianChiSq

section AnytimeGaussianBound

/-- Standard normal upper tail bound: `2 * Φᶜ(t) ≤ exp (-t² / 2)` for `√(2 / π) ≤ t`. -/
theorem two_mul_gaussianReal_Ici_le_exp {t : ℝ} (ht : Real.sqrt (2 / Real.pi) ≤ t) :
    2 * (gaussianReal 0 1).real (Set.Ici t) ≤ Real.exp (-t ^ 2 / 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)) ht
  have hcoeff_le1 : 2 / (Real.sqrt (2 * Real.pi) * t) ≤ 1 := by
    have hsq : 2 / Real.pi ≤ t ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le
        (sq_le_sq' (by linarith [Real.sqrt_nonneg (2 / Real.pi)]) ht)
    have h4 : (2 : ℝ) ^ 2 ≤ (Real.sqrt (2 * Real.pi) * t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (show (2 : ℝ) ^ 2 = 2 * Real.pi * (2 / Real.pi) by
        field_simp [Real.pi_pos.ne']).trans_le (mul_le_mul_of_nonneg_left hsq (by positivity))
    exact (div_le_one (by positivity)).mpr (le_of_sq_le_sq h4 (by positivity))
  let F : ℝ → ℝ := fun x ↦ -Real.exp (-x ^ 2 / 2)
  let f' : ℝ → ℝ := fun x ↦ x * Real.exp (-x ^ 2 / 2)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (f' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x :=
      (((hasDerivAt_id x).pow 2).neg.div_const (2 : ℝ)).congr_deriv (by dsimp; ring)
    exact ((Real.hasDerivAt_exp _).comp x h1).neg.congr_deriv (by dsimp [f']; ring)
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot :=
      ((tendsto_const_mul_atBot_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)).mpr
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr (fun x ↦ by ring)
    simpa [F] using (Real.tendsto_exp_atBot.comp hneg).neg
  have hf'_nn : ∀ x ∈ Set.Ioi t, 0 ≤ f' x := fun x hx ↦
    mul_nonneg (le_of_lt (lt_trans ht_pos hx)) (Real.exp_pos _).le
  have hf'_int := integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hF_deriv x) hf'_nn hF_tend
  have hf'_val : ∫ x in Set.Ioi t, f' x = Real.exp (-t ^ 2 / 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hF_deriv x) hf'_nn hF_tend]; simp [F]
  have hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) (Set.Ioi t) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (ae_of_all _ fun x ↦ by ring_nf)).integrableOn
  have hmono : ∫ x in Set.Ioi t, Real.exp (-x ^ 2 / 2) ≤ ∫ x in Set.Ioi t, t⁻¹ * f' x := by
    refine setIntegral_mono_on hexp_int (hf'_int.const_mul t⁻¹) measurableSet_Ioi fun x hx ↦ ?_
    have htx : 1 ≤ t⁻¹ * x := by rw [← div_eq_inv_mul]; exact (one_le_div ht_pos).mpr (le_of_lt hx)
    exact (le_mul_of_one_le_left (Real.exp_pos _).le htx).trans_eq (by dsimp [f']; ring)
  have hIci_le : ∫ x in Set.Ici t, Real.exp (-x ^ 2 / 2) ≤ t⁻¹ * Real.exp (-t ^ 2 / 2) := by
    rw [integral_Ici_eq_integral_Ioi]; exact hmono.trans_eq (by rw [integral_const_mul, hf'_val])
  have hreal_eq : (gaussianReal 0 1).real (Set.Ici t) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in Set.Ici t, Real.exp (-x ^ 2 / 2) := by
    rw [Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ici t),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ ↦
        gaussianPDFReal_nonneg _ _ _),
      show (fun x ↦ gaussianPDFReal 0 1 x) = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-x ^ 2 / 2) from by ext x; rw [gaussianPDFReal_def]; simp [NNReal.coe_one],
      integral_const_mul]
  rw [hreal_eq]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIci_le (by positivity))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right hcoeff_le1 (Real.exp_pos _).le).trans_eq (one_mul _))

private lemma hasLaw_sum_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ} {I : ℕ → Ω → ℝ} (hI_indep : iIndepFun I P)
    (hI_law : ∀ k, HasLaw (I k) (gaussianReal μ 1) P) (s : Finset ℕ) :
    HasLaw (fun ω ↦ ∑ k ∈ s, I k ω) (gaussianReal ((s.card : ℝ) * μ) (s.card : ℝ≥0)) P := by
  classical
  have hP : IsProbabilityMeasure P := hI_indep.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, gaussianReal_zero_var]
    rw [Measure.map_const, measure_univ, one_smul]
  | @insert k s hk ih =>
    have hind : (fun ω ↦ ∑ j ∈ s, I j ω) ⟂ᵢ[P] I k := by
      convert hI_indep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hI_law j).aemeasurable) hk using 1
      ext ω; simp
    have hlaw_add := gaussianReal_add_gaussianReal_of_indepFun hind.symm (hI_law k) ih
    have hsum_eq : (fun ω ↦ ∑ j ∈ insert k s, I j ω) = I k + fun ω ↦ ∑ j ∈ s, I j ω := by
      ext ω; exact Finset.sum_insert hk
    refine ⟨((hI_law k).aemeasurable.add ih.aemeasurable).congr hsum_eq.symm.eventuallyEq, ?_⟩
    rw [hsum_eq, hlaw_add, Finset.card_insert_of_notMem hk]
    congr 1 <;> [push_cast; push_cast] <;> ring

private lemma two_div_pi_lt_two_mul_log_two : 2 / Real.pi < 2 * Real.log 2 := by
  have h1 : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left two_pos (by norm_num) Real.pi_gt_three
  linarith [Real.log_two_gt_d9]

/-- **Lattimore Lemma 33.8** (`lem:bandit_2`, `(1150)`): anytime self-normalized deviation bound
for i.i.d. unit-variance Gaussian random variables. -/
theorem gaussian_anytime_mean_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ} {I : ℕ → Ω → ℝ}
    (hI_indep : iIndepFun I P) (hI_law : ∀ k, HasLaw (I k) (gaussianReal μ 1) P)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧
      (-Real.log δ + Real.log ((n : ℝ) * ((n : ℝ) + 1))) ≤
        ((n : ℝ) / 2) * (((∑ k ∈ Finset.range n, I k ω) / (n : ℝ)) - μ) ^ 2} ≤ δ := by
  have hP : IsProbabilityMeasure P := hI_indep.isProbabilityMeasure
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans measureReal_le_one hδ1
  have hδ_lt1 : δ < 1 := lt_of_not_ge hδ1
  let E : ℕ → Set Ω := fun m ↦
    {ω | (-Real.log δ + Real.log (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) ≤
      (((m + 1 : ℕ) : ℝ) / 2) *
        (((∑ k ∈ Finset.range (m + 1), I k ω) / ((m + 1 : ℕ) : ℝ)) - μ) ^ 2}
  have hset_eq :
      {ω | ∃ n : ℕ, 1 ≤ n ∧ (-Real.log δ + Real.log ((n : ℝ) * ((n : ℝ) + 1))) ≤
        ((n : ℝ) / 2) * (((∑ k ∈ Finset.range n, I k ω) / (n : ℝ)) - μ) ^ 2} = ⋃ m : ℕ, E m := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨n, hn, h⟩ ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact ⟨m, h⟩,
      fun ⟨m, h⟩ ↦ ⟨m + 1, Nat.succ_pos m, h⟩⟩
  have hEm_le : ∀ m : ℕ, P.real (E m) ≤ δ / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    intro m; let n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    let a : ℝ := -Real.log δ + Real.log ((n : ℝ) * ((n : ℝ) + 1))
    have ha_ge : Real.log 2 ≤ a := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith [neg_pos.mpr (Real.log_neg hδ hδ_lt1),
        Real.log_le_log zero_lt_two (by nlinarith : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1))]
    have ha_pos : 0 < a := lt_of_lt_of_le (Real.log_pos one_lt_two) ha_ge
    let t : ℝ := Real.sqrt (2 * a)
    have ht_ge : Real.sqrt (2 / Real.pi) ≤ t :=
      Real.sqrt_le_sqrt (by linarith [two_div_pi_lt_two_mul_log_two])
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, I k ω
    have hS_law : HasLaw S (gaussianReal ((n : ℝ) * μ) (n : ℝ≥0)) P := by
      simpa [S, Finset.card_range] using hasLaw_sum_gaussianReal hI_indep hI_law (Finset.range n)
    let Z : Ω → ℝ := fun ω ↦ (S ω - (n : ℝ) * μ) / Real.sqrt n
    have hZ_law : HasLaw Z (gaussianReal 0 1) P := by
      have h1 := gaussianReal_div_const (gaussianReal_sub_const hS_law ((n : ℝ) * μ)) (Real.sqrt n)
      have hden : NNReal.mk (Real.sqrt n ^ 2) (sq_nonneg _) = (n : ℝ≥0) :=
        NNReal.coe_injective (by
          change Real.sqrt n ^ 2 = ((n : ℝ≥0) : ℝ)
          rw [Real.sq_sqrt (Nat.cast_nonneg n), NNReal.coe_natCast])
      convert h1 using 2
      · simp
      · rw [hden, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
    have hZ_neg_law : HasLaw (-Z) (gaussianReal 0 1) P := by simpa using gaussianReal_neg hZ_law
    have hE_eq : E m = {ω | t ≤ |Z ω|} := by
      ext ω; simp only [E, Set.mem_ofPred_eq]
      have hZsq : (Z ω) ^ 2 / 2 = ((n : ℝ) / 2) * ((S ω / (n : ℝ)) - μ) ^ 2 := by
        dsimp [Z]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp [hn_pos.ne']
      have h2a : t ^ 2 = 2 * a := Real.sq_sqrt (by linarith)
      have hiff1 : a ≤ ((n : ℝ) / 2) * ((S ω / (n : ℝ)) - μ) ^ 2 ↔ 2 * a ≤ (Z ω) ^ 2 := by
        rw [← hZsq]; constructor <;> intro h <;> linarith
      have hiff2 : t ^ 2 ≤ (Z ω) ^ 2 ↔ t ≤ |Z ω| := by
        rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa only [n, S, a, ← h2a, hiff1] using hiff2
    have hsub : {ω | t ≤ |Z ω|} = {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} := by ext ω; simp [le_abs]
    have hmeas1 : P.real {ω | t ≤ Z ω} = (gaussianReal 0 1).real (Set.Ici t) :=
      hZ_law.measureReal_eq (p := fun x : ℝ ↦ t ≤ x) measurableSet_Ici
    have hmeas2 : P.real {ω | t ≤ -Z ω} = (gaussianReal 0 1).real (Set.Ici t) :=
      hZ_neg_law.measureReal_eq (p := fun x : ℝ ↦ t ≤ x) measurableSet_Ici
    have hunion : P.real (E m) ≤ 2 * (gaussianReal 0 1).real (Set.Ici t) := by
      rw [hE_eq, hsub]
      exact (measureReal_union_le _ _).trans_eq (by rw [hmeas1, hmeas2]; ring)
    have hexp_eq : Real.exp (-t ^ 2 / 2) = δ / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      rw [show -t ^ 2 / 2 = -a by rw [Real.sq_sqrt (by linarith)]; ring]
      dsimp [a, n]
      rw [neg_add, Real.exp_add, neg_neg, Real.exp_log hδ, Real.exp_neg,
        Real.exp_log (by positivity), div_eq_mul_inv]
      congr 2; push_cast; ring
    exact hunion.trans ((two_mul_gaussianReal_Ici_le_exp ht_ge).trans_eq hexp_eq)
  have hP_le : P (⋃ m : ℕ, E m) ≤ ENNReal.ofReal δ := by
    refine (measure_iUnion_le E).trans
      ((tsum_le_tsum (g := fun m : ℕ ↦ ENNReal.ofReal (δ / (((m : ℝ) + 1) * ((m : ℝ) + 2))))
        fun m ↦ ?_).trans ?_)
    · rw [← ofReal_measureReal (measure_ne_top P (E m))]; exact ENNReal.ofReal_le_ofReal (hEm_le m)
    · rw [ENNReal.tsum_eq_iSup_nat, iSup_le_iff]; intro N
      rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      have htel : ∀ m : ℕ, δ / (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
          δ / ((m : ℝ) + 1) - δ / (((m + 1 : ℕ) : ℝ) + 1) := fun m ↦ by
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        push_cast; field_simp [hm1, hm2]; ring
      simp_rw [htel]; rw [Finset.sum_range_sub' (fun k : ℕ ↦ δ / ((k : ℝ) + 1)) N]
      simp only [Nat.cast_zero, zero_add]; linarith [show 0 ≤ δ / ((N : ℝ) + 1) by positivity]
  rw [hset_eq]; exact ENNReal.toReal_le_of_le_ofReal hδ.le hP_le

end AnytimeGaussianBound

section JointMaximalBound

private lemma measurable_finset_sup' {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a ↦ s.sup' hs fun i ↦ f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf i (Finset.mem_insert_self i ∅)
    · simp_rw [Finset.sup'_insert hs']
      exact (hf i (Finset.mem_insert_self i s)).sup
        (ih hs' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Lattimore Proposition 33.9** (`lem:bandit_3`, `(1166)`, with `(K : ℝ) ≤ a`):
joint exponential tail bound for independent processes `S x` satisfying single-arm anytime bounds.
-/
theorem sup_sum_process_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (hK : 1 ≤ K) {g : ℕ → ℝ} (hg : Monotone g) {S : Fin K → ℕ → Ω → ℝ}
    (hS_indep : iIndepFun (fun x ω n ↦ S x n ω) P) (hS_meas : ∀ x n, Measurable (S x n))
    (hS_bound : ∀ x (δ : ℝ), 0 < δ → δ < 1 →
      P.real {ω | ∃ n : ℕ, g n + (-Real.log δ) ≤ S x n ω} ≤ δ)
    {a : ℝ} (ha : (K : ℝ) ≤ a) :
    P.real {ω | ∃ t : Fin K → ℕ, (K : ℝ) * g (∑ x, t x) + a ≤ ∑ x, S x (t x) ω} ≤
      (a / (K : ℝ)) ^ K * Real.exp ((K : ℝ) - a) := by
  have hP : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rcases ha.eq_or_lt with rfl | hKa
  · rw [div_self hKpos.ne', one_pow, sub_self, Real.exp_zero, mul_one]; exact measureReal_le_one
  have ha_pos : 0 < a := lt_trans hKpos hKa
  let θ : ℝ := 1 - (K : ℝ) / a
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one ha_pos).mpr hKa)
  let E : ℕ → Set Ω := fun N ↦
    {ω | ∃ t : Fin K → ℕ, (∀ x, t x ≤ N) ∧ (K : ℝ) * g (∑ x, t x) + a ≤ ∑ x, S x (t x) ω}
  have hE_mono : Monotone E := fun _ _ hN _ ⟨t, ht, hs⟩ ↦ ⟨t, fun x ↦ (ht x).trans hN, hs⟩
  have hE_union : (⋃ N : ℕ, E N) =
      {ω | ∃ t : Fin K → ℕ, (K : ℝ) * g (∑ x, t x) + a ≤ ∑ x, S x (t x) ω} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨_, t, _, hs⟩ ↦ ⟨t, hs⟩,
      fun ⟨t, hs⟩ ↦ ⟨Finset.univ.sup t, t, fun x ↦ Finset.le_sup (Finset.mem_univ x), hs⟩⟩
  have hN_bound : ∀ N : ℕ, P.real (E N) ≤ (a / (K : ℝ)) ^ K * Real.exp ((K : ℝ) - a) := by
    intro N
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    let Φ : (ℕ → ℝ) → ℝ := fun u ↦
      min a (max 0 ((Finset.range (N + 1)).sup' hne fun n ↦ u n - g n))
    have hΦ_meas : Measurable Φ := measurable_const.min (measurable_const.max
      (measurable_finset_sup' _ hne _ fun n _ ↦ (measurable_pi_apply n).sub measurable_const))
    let M : Fin K → Ω → ℝ := fun x ω ↦ Φ (fun n ↦ S x n ω)
    have hM_meas : ∀ x, Measurable (M x) :=
      fun x ↦ hΦ_meas.comp (Measurable.of_eval fun n ↦ hS_meas x n)
    have hM_nn : ∀ x ω, 0 ≤ M x ω := fun x ω ↦ le_min ha_pos.le (le_max_left _ _)
    have hM_le : ∀ x ω, M x ω ≤ a := fun x ω ↦ min_le_left _ _
    have hE_sub : E N ⊆ {ω | Real.exp (θ * a) ≤ ∏ x : Fin K, Real.exp (θ * M x ω)} := by
      intro ω ⟨t, ht, hsum⟩
      have ha_sum : a ≤ ∑ x : Fin K, M x ω := by
        by_cases hcap : ∃ x₀ : Fin K,
            a ≤ max 0 ((Finset.range (N + 1)).sup' hne fun n ↦ S x₀ n ω - g n)
        · obtain ⟨x₀, hx₀⟩ := hcap
          exact (min_eq_left hx₀).symm.trans_le
            (Finset.single_le_sum (fun x _ ↦ hM_nn x ω) (Finset.mem_univ x₀))
        · push Not at hcap
          have hterm : ∀ x : Fin K, S x (t x) ω - g (∑ y, t y) ≤ M x ω := fun x ↦ by
            have hg_le := hg (Finset.single_le_sum (f := t)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x))
            have hsup := Finset.le_sup' (fun n ↦ S x n ω - g n)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le (ht x)))
            rw [show M x ω = max 0 ((Finset.range (N + 1)).sup' hne fun n ↦ S x n ω - g n) from
              min_eq_right (hcap x).le]
            exact le_trans (by linarith) (le_trans hsup (le_max_right _ _))
          refine (show a ≤ ∑ x : Fin K, (S x (t x) ω - g (∑ y, t y)) by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            linarith).trans (Finset.sum_le_sum fun x _ ↦ hterm x)
      change Real.exp (θ * a) ≤ ∏ x : Fin K, Real.exp (θ * M x ω)
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha_sum hθ_pos.le)
    let Y : Fin K → Ω → ℝ := fun x ω ↦ Real.exp (θ * M x ω)
    have hY_indep : iIndepFun Y P :=
      hS_indep.comp (fun _ u ↦ Real.exp (θ * Φ u)) fun _ ↦ (measurable_const.mul hΦ_meas).exp
    have hY_meas : ∀ x, Measurable (Y x) := fun x ↦ (measurable_const.mul (hM_meas x)).exp
    have hY_int : ∀ x, Integrable (Y x) P := fun x ↦ Integrable.of_bound
      (hY_meas x).aestronglyMeasurable (Real.exp (θ * a)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM_le x ω) hθ_pos.le))
    have hprod_int : Integrable (fun ω ↦ ∏ x : Fin K, Y x ω) P := Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun x _ ↦ (hY_meas x).aestronglyMeasurable)
      (∏ _ : Fin K, Real.exp (θ * a)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun x _ ↦ Real.exp_pos _)]
        exact Finset.prod_le_prod₀ (fun x _ ↦ (Real.exp_pos _).le) fun x _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM_le x ω) hθ_pos.le))
    have hmarkov : Real.exp (θ * a) * P.real (E N) ≤ ∫ ω, ∏ x : Fin K, Y x ω ∂P :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hE_sub) (Real.exp_pos _).le).trans
        (mul_meas_ge_le_integral_of_nonneg
          (ae_of_all P fun ω ↦ Finset.prod_nonneg fun x _ ↦ (Real.exp_pos _).le)
          hprod_int (Real.exp (θ * a)))
    have hprod_eq := hY_indep.integral_fun_prod_eq_prod_integral
      fun x ↦ (hY_meas x).aestronglyMeasurable
    have hmgf_le : ∀ x : Fin K, ∫ ω, Y x ω ∂P ≤ a / (K : ℝ) := fun x ↦ by
      have hsub_int : Integrable (fun ω ↦ Y x ω - 1) P := (hY_int x).sub (integrable_const 1)
      have hsub_nn : ∀ ω, 0 ≤ Y x ω - 1 :=
        fun ω ↦ sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ_pos.le (hM_nn x ω)))
      have hsplit : ∫ ω, Y x ω ∂P = 1 + ∫ ω, (Y x ω - 1) ∂P := by
        rw [show (fun ω ↦ Y x ω) = fun ω ↦ (Y x ω - 1) + 1 by ext ω; ring,
          integral_add hsub_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
          mul_one, add_comm]
      let g_exp : ℝ → ℝ := fun t ↦ θ * Real.exp (θ * t)
      have hftc : ∀ ω, ∫ t in (0 : ℝ)..(M x ω), g_exp t = Y x ω - 1 := fun ω ↦ by
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (M x ω),
            HasDerivAt (fun s : ℝ ↦ Real.exp (θ * s)) (g_exp t) t := fun t _ ↦
          ((Real.hasDerivAt_exp (θ * t)).comp t ((hasDerivAt_id t).const_mul θ)).congr_deriv
            (by dsimp [g_exp]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 (M x ω)), mul_zero, Real.exp_zero]
      have hlayer : ∫⁻ ω, ENNReal.ofReal (Y x ω - 1) ∂P =
          ∫⁻ t in Set.Ioi 0, P {ω | t ≤ M x ω} * ENNReal.ofReal (g_exp t) := by
        rw [← lintegral_comp_eq_lintegral_meas_le_mul P (f := M x) (g := g_exp)
          (ae_of_all P (hM_nn x)) (hM_meas x).aemeasurable
          (fun t _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 t)
          (ae_of_all _ fun t ↦ mul_nonneg hθ_pos.le (Real.exp_pos _).le)]
        exact lintegral_congr fun ω ↦ by rw [hftc ω]
      have htail_le : ∀ t ∈ Set.Ioi (0 : ℝ), P {ω | t ≤ M x ω} * ENNReal.ofReal (g_exp t) ≤
            (Set.Ioc 0 a).indicator (fun s ↦ ENNReal.ofReal (θ * Real.exp ((θ - 1) * s))) t := by
        intro t ht; have ht_pos : 0 < t := Set.mem_Ioi.mp ht
        by_cases hta : t ≤ a
        · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 a from ⟨ht_pos, hta⟩)]
          let δ : ℝ := Real.exp (-t)
          have hsub_ev : {ω | t ≤ M x ω} ⊆ {ω | ∃ n : ℕ, g n + (-Real.log δ) ≤ S x n ω} := by
            intro ω hω
            rcases le_max_iff.mp (le_trans (show t ≤ M x ω from hω) (min_le_right _ _)) with
              h0 | hsup
            · linarith
            · obtain ⟨n, _, hn_eq⟩ := Finset.exists_mem_eq_sup' hne (fun n ↦ S x n ω - g n)
              exact ⟨n, by linarith [hn_eq ▸ hsup, show -Real.log δ = t by simp [δ]]⟩
          have hP_le : P {ω | t ≤ M x ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
            refine (measure_mono hsub_ev).trans ((ofReal_measureReal (measure_ne_top P _)).symm ▸
              ENNReal.ofReal_le_ofReal (hS_bound x δ (Real.exp_pos _) ?_))
            exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)
          refine (mul_le_mul_of_nonneg_right hP_le bot_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1; dsimp [g_exp]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        · have hemp : {ω | t ≤ M x ω} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
            exact lt_of_le_of_lt (hM_le x ω) (lt_of_not_ge hta)
          simp [hemp]
      have hint_bound : ∫⁻ t in Set.Ioi 0, P {ω | t ≤ M x ω} * ENNReal.ofReal (g_exp t) ≤
            ENNReal.ofReal (a / (K : ℝ) - 1) := by
        refine (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ htail_le)).trans ?_
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
          ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
            (ae_of_all _ fun s ↦ mul_nonneg hθ_pos.le (Real.exp_pos _).le),
          ← intervalIntegral.integral_of_le ha_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hθ1 : θ - 1 ≠ 0 := by linarith [sub_lt_self 1 (div_pos hKpos ha_pos)]
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) a,
            HasDerivAt (fun u : ℝ ↦ (θ / (θ - 1)) * Real.exp ((θ - 1) * u))
              (θ * Real.exp ((θ - 1) * s)) s := fun s _ ↦
          (((Real.hasDerivAt_exp ((θ - 1) * s)).comp s
            ((hasDerivAt_id s).const_mul (θ - 1))).const_mul (θ / (θ - 1))).congr_deriv
            (by field_simp [hθ1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 a),
          show θ / (θ - 1) = -(a / (K : ℝ) - 1) by
            dsimp [θ]; field_simp [ha_pos.ne', hKpos.ne']; ring,
          show (θ - 1) * a = -(K : ℝ) by dsimp [θ]; field_simp [ha_pos.ne']; ring,
          mul_zero, Real.exp_zero, mul_one]
        have hpos_coef : 0 ≤ a / (K : ℝ) - 1 := by linarith [(one_lt_div hKpos).mpr hKa]
        nlinarith [Real.exp_pos (-(K : ℝ))]
      have hint_sub_le : ∫ ω, (Y x ω - 1) ∂P ≤ a / (K : ℝ) - 1 :=
        (ENNReal.ofReal_le_ofReal_iff (by linarith [(one_lt_div hKpos).mpr hKa])).mp
          ((ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all P hsub_nn)).symm ▸
            hlayer ▸ hint_bound)
      linarith [hsplit, hint_sub_le]
    have hprod_le : ∏ x : Fin K, ∫ ω, Y x ω ∂P ≤ (a / (K : ℝ)) ^ K :=
      (Finset.prod_le_prod₀ (fun x _ ↦ integral_nonneg fun ω ↦ (Real.exp_pos _).le)
        fun x _ ↦ hmgf_le x).trans_eq (by rw [Finset.prod_const, Finset.card_fin])
    have hmul_le := hmarkov.trans (hprod_eq.symm ▸ hprod_le)
    have hinv_exp : (Real.exp (θ * a))⁻¹ = Real.exp ((K : ℝ) - a) := by
      rw [← Real.exp_neg]; congr 1; dsimp [θ]; field_simp [ha_pos.ne']; ring
    exact (((le_div_iff₀' (Real.exp_pos _)).mpr hmul_le).trans_eq (div_eq_mul_inv _ _)).trans_eq
      (congrArg ((a / (K : ℝ)) ^ K * ·) hinv_exp)
  have htend_E : Tendsto (fun N : ℕ ↦ P.real (E N)) atTop (𝓝 (P.real (⋃ N : ℕ, E N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop (μ := P) hE_mono)
  rw [← hE_union]; exact le_of_tendsto htend_E (Eventually.of_forall hN_bound)

end JointMaximalBound

end Papers.arxiv_2311_12176
