module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dogan Kutay Pekcan, Ender Ayanoglu,
   "Achieving Optimum Received Power with Elementwise Updates in the Least Number of Steps for
   Discrete-Phase RISs", arXiv:2311.07686 (v1), https://arxiv.org/abs/2311.07686, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3386559. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_07686.OptimalityConditions
public import «Papers».arxiv_2311_07686.Periodicity
public import «Papers».arxiv_2311_07686.UPQ
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Ergodic Rate, Average Linear-Time Complexity, Step Counts, and Multicast Extension

Formalizes the ergodic rate formulation, the measure-theoretic uniform modular pushforward, the
$\mathcal{O}(N)$ expected comparison analysis via $N$-bucket sorting, deterministic Algorithm 3
step counts and literature comparisons, and the multiuser multicast max-min SNR extension from
Pekcan and Ayanoglu (`arXiv:2311.07686v1`).

## Main declarations

- `ergodicRate`, `ergodicRate_mono_of_receivedPower_le`, `ergodicRate_le_of_isOptimalPhaseConfig`:
  achievable ergodic data rate monotonicity with respect to received power.
- `isUniform_realMod_phaseStep`, `isUniform_updateOffset`, `iIndepFun_updateOffset`:
  uniform modular pushforward on $[0, 2\pi/K)$ and preservation of coordinate independence.
- `bucketIdx`, `bucketCount`, `bucketComparisons`, `bucketSqSum`, `prob_bucketIdx_eq`,
  `expect_bucketComparisons`, `expect_bucketSqSum`, `expect_bucketSortTotalOps`:
  exact $\mathcal{O}(N)$ expected comparison counts for $N$-bucket sorting on $[0, \omega)$.
- `alg3DistinctClassCount`, `alg3LoopSteps`, `alg3DistinctClassCount_le`,
  `alg3DistinctClassCount_lt_of_collision`, `alg3LoopSteps_le_N`, `sum_card_equivClassR`:
  deterministic loop step counts and elementwise update totals.
- `multicastUserSNR`, `multicastMinSNR`, `IsMulticastOptimal`, `multicastUserCandidates`,
  `multicastAlg2Config`, `multicastAlg2Config_ge`, `multicastAlg2_eval_count`:
  multiuser multicast max-min SNR extension and $\mathcal{O}(N U^2)$ evaluation count.

## Source correspondence

- `SystemModel.tex` (`\label{eq:ergodicRate}`)
- `ConvergenceToOptimality.tex`
- `ComparisonWithOptimalAlgorithms.tex` (`\label{tab:comparison}`)
- `ExtentionToMultiuserScenario.tex` (`\label{eqn:multicastOpt}`)
-/

public section
noncomputable section

namespace Papers.arxiv_2311_07686

open Complex Real MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

/-! ### 1. Ergodic Data Rate and Monotonicity -/

/-- Achievable ergodic data rate
$\gamma = \mathbb{E}[\log(1 + (P / \sigma^2)|h_0 + \mathbf{h}^T \mathbf{w}|^2)]$. -/
def ergodicRate {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (P_tx σsq : ℝ) (h₀ : Ω → ℂ) (h : Ω → Fin N → ℂ) (θ : Ω → Fin N → ℝ) : ℝ :=
  ∫ ω, Real.log (1 + (P_tx / σsq) * receivedPower (h₀ ω) (h ω) (θ ω)) ∂P

theorem ergodicRate_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (P_tx σsq : ℝ) (h₀ : Ω → ℂ) (h : Ω → Fin N → ℂ) (θ : Ω → Fin N → ℝ) :
    ergodicRate P P_tx σsq h₀ h θ =
      ∫ ω, Real.log (1 + (P_tx / σsq) * receivedPower (h₀ ω) (h ω) (θ ω)) ∂P := by
  unfold ergodicRate; rfl

lemma ergodicRate_nonneg {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P_tx σsq : ℝ} (hPtx : 0 ≤ P_tx) (hσ : 0 < σsq)
    (h₀ : Ω → ℂ) (h : Ω → Fin N → ℂ) (θ : Ω → Fin N → ℝ) :
    0 ≤ ergodicRate P P_tx σsq h₀ h θ := by
  rw [ergodicRate_def]
  refine integral_nonneg fun ω ↦ Real.log_nonneg ?_
  have hpow : 0 ≤ receivedPower (h₀ ω) (h ω) (θ ω) := receivedPower_nonneg _ _ _
  have hterm : 0 ≤ (P_tx / σsq) * receivedPower (h₀ ω) (h ω) (θ ω) :=
    mul_nonneg (div_nonneg hPtx hσ.le) hpow
  linarith

/-- Ergodic data rate is monotone with respect to a.e. received-power dominance. -/
theorem ergodicRate_mono_of_receivedPower_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P_tx σsq : ℝ} (hPtx : 0 ≤ P_tx) (hσ : 0 < σsq)
    {h₀ : Ω → ℂ} {h : Ω → Fin N → ℂ} {θ₁ θ₂ : Ω → Fin N → ℝ}
    (hle : ∀ᵐ ω ∂P, receivedPower (h₀ ω) (h ω) (θ₁ ω) ≤ receivedPower (h₀ ω) (h ω) (θ₂ ω))
    (hint₁ : Integrable
      (fun ω ↦ Real.log (1 + (P_tx / σsq) * receivedPower (h₀ ω) (h ω) (θ₁ ω))) P)
    (hint₂ : Integrable
      (fun ω ↦ Real.log (1 + (P_tx / σsq) * receivedPower (h₀ ω) (h ω) (θ₂ ω))) P) :
    ergodicRate P P_tx σsq h₀ h θ₁ ≤ ergodicRate P P_tx σsq h₀ h θ₂ := by
  rw [ergodicRate_def, ergodicRate_def]
  refine integral_mono_ae hint₁ hint₂ ?_
  filter_upwards [hle] with ω hω
  have hpow₁ : 0 ≤ receivedPower (h₀ ω) (h ω) (θ₁ ω) := receivedPower_nonneg _ _ _
  have hsnr_pos : 0 < 1 + (P_tx / σsq) * receivedPower (h₀ ω) (h ω) (θ₁ ω) := by
    have : 0 ≤ (P_tx / σsq) * receivedPower (h₀ ω) (h ω) (θ₁ ω) :=
      mul_nonneg (div_nonneg hPtx hσ.le) hpow₁
    linarith
  exact Real.log_le_log hsnr_pos (by gcongr)

/-- Pointwise-optimal discrete RIS phase choices maximize the achievable ergodic data rate over
all discrete phase selections with integrable log-SNR. -/
theorem ergodicRate_le_of_isOptimalPhaseConfig {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P_tx σsq : ℝ} (hPtx : 0 ≤ P_tx) (hσ : 0 < σsq)
    {h₀ : Ω → ℂ} {h : Ω → Fin N → ℂ} {kOpt k : Ω → Fin N → Fin K}
    (hkOpt : ∀ ω, IsOptimalPhaseConfig K (h₀ ω) (h ω) (kOpt ω))
    (hint₁ : Integrable
      (fun ω ↦ Real.log (1 + (P_tx / σsq) *
        receivedPower (h₀ ω) (h ω) (configPhases K (k ω)))) P)
    (hint₂ : Integrable
      (fun ω ↦ Real.log (1 + (P_tx / σsq) *
        receivedPower (h₀ ω) (h ω) (configPhases K (kOpt ω)))) P) :
    ergodicRate P P_tx σsq h₀ h (fun ω ↦ configPhases K (k ω)) ≤
      ergodicRate P P_tx σsq h₀ h (fun ω ↦ configPhases K (kOpt ω)) := by
  refine ergodicRate_mono_of_receivedPower_le hPtx hσ ?_ hint₁ hint₂
  exact Filter.Eventually.of_forall fun ω ↦ (isOptimalPhaseConfig_def ..).mp (hkOpt ω) (k ω)

/-- Any phase selection yields ergodic data rate bounded above by the continuous relaxation. -/
theorem ergodicRate_le_contOptPhase {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P_tx σsq : ℝ} (hPtx : 0 ≤ P_tx) (hσ : 0 < σsq)
    {h₀ : Ω → ℂ} {h : Ω → Fin N → ℂ} {θ : Ω → Fin N → ℝ}
    (hint₁ : Integrable
      (fun ω ↦ Real.log (1 + (P_tx / σsq) * receivedPower (h₀ ω) (h ω) (θ ω))) P)
    (hint₂ : Integrable
      (fun ω ↦ Real.log (1 + (P_tx / σsq) *
        receivedPower (h₀ ω) (h ω) (contOptPhase (h₀ ω) (h ω)))) P) :
    ergodicRate P P_tx σsq h₀ h θ ≤
      ergodicRate P P_tx σsq h₀ h (fun ω ↦ contOptPhase (h₀ ω) (h ω)) := by
  refine ergodicRate_mono_of_receivedPower_le hPtx hσ ?_ hint₁ hint₂
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [receivedPower_contOptPhase]
    exact receivedPower_le_sum_norm_sq _ _ _

/-! ### 2. Uniform Modular Pushforward -/

private lemma measurable_floor_real : Measurable (Int.floor : ℝ → ℤ) :=
  Monotone.measurable fun _ _ h ↦ Int.floor_mono h

private lemma measurable_realMod (p : ℝ) : Measurable (realMod p) := by
  have hfun : realMod p = fun x ↦ x - p * ↑⌊x / p⌋ := by
    ext x
    exact realMod_def p x
  rw [hfun]
  exact measurable_id.sub
    (measurable_const.mul (measurable_from_top.comp (measurable_floor_real.comp
      (measurable_id.div_const p))))

private lemma lintegral_Ico_add_right (f : ℝ → ℝ≥0∞) (a b d : ℝ) :
    ∫⁻ x in Set.Ico (a + d) (b + d), f x = ∫⁻ x in Set.Ico a b, f (x + d) := by
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
  rw [← lintegral_add_right_eq_self (fun x ↦ (Set.Ico (a + d) (b + d)).indicator f x) d]
  congr 1
  ext x
  by_cases hx : x ∈ Set.Ico a b
  · have hxd : x + d ∈ Set.Ico (a + d) (b + d) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxd]
  · have hxd : x + d ∉ Set.Ico (a + d) (b + d) := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxd]

private lemma lintegral_Ico_periodic_shift {f : ℝ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hf : ∀ x, f (x + p) = f x) (c : ℝ) :
    ∫⁻ x in Set.Ico c (c + p), f x = ∫⁻ x in Set.Ico 0 p, f x := by
  have hf_int : ∀ (m : ℤ) (x : ℝ), f (x + (m : ℝ) * p) = f x := by
    have hf_sub : ∀ x, f (x - p) = f x := fun x ↦ by
      have h := hf (x - p)
      rw [sub_add_cancel] at h
      exact h.symm
    intro m x
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hf, ih]
    | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, hf_sub, ih]
  set m : ℤ := ⌊c / p⌋
  set d : ℝ := realMod p c
  have hd0 : 0 ≤ d := realMod_nonneg hp c
  have hdp : d < p := realMod_lt hp c
  have hcd : c = d + (m : ℝ) * p := by
    dsimp only [d, m]
    rw [realMod_def]
    ring
  have hshift_m : ∫⁻ x in Set.Ico c (c + p), f x = ∫⁻ x in Set.Ico d (d + p), f x := by
    have h1 : Set.Ico c (c + p) = Set.Ico (d + (m : ℝ) * p) ((d + p) + (m : ℝ) * p) := by
      rw [hcd]
      ring_nf
    rw [h1, lintegral_Ico_add_right]
    refine setLIntegral_congr_fun measurableSet_Ico fun x _ ↦ hf_int m x
  rw [hshift_m]
  have hIco_d : Set.Ico d (d + p) = Set.Ico d p ∪ Set.Ico p (d + p) :=
    (Set.Ico_union_Ico_eq_Ico hdp.le (by linarith)).symm
  have hdisj_d : Disjoint (Set.Ico d p) (Set.Ico p (d + p)) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  have hIco_0 : Set.Ico 0 p = Set.Ico 0 d ∪ Set.Ico d p :=
    (Set.Ico_union_Ico_eq_Ico hd0 hdp.le).symm
  have hdisj_0 : Disjoint (Set.Ico 0 d) (Set.Ico d p) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  have htail : ∫⁻ x in Set.Ico p (d + p), f x = ∫⁻ x in Set.Ico 0 d, f x := by
    have h1 : Set.Ico p (d + p) = Set.Ico (0 + p) (d + p) := by rw [zero_add]
    rw [h1, lintegral_Ico_add_right]
    exact setLIntegral_congr_fun measurableSet_Ico fun x _ ↦ hf x
  rw [hIco_d, lintegral_union measurableSet_Ico hdisj_d, htail,
    hIco_0, lintegral_union measurableSet_Ico hdisj_0, add_comm]

private lemma lintegral_Ico_nat_mul_periodic {f : ℝ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hf : ∀ x, f (x + p) = f x) (K : ℕ) :
    ∫⁻ x in Set.Ico 0 ((K : ℝ) * p), f x = (K : ℝ≥0∞) * ∫⁻ x in Set.Ico 0 p, f x := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK0 : (0 : ℝ) ≤ (K : ℝ) * p := mul_nonneg (Nat.cast_nonneg K) hp.le
    have hunion : Set.Ico 0 (((K + 1 : ℕ) : ℝ) * p) =
        Set.Ico 0 ((K : ℝ) * p) ∪ Set.Ico ((K : ℝ) * p) ((K : ℝ) * p + p) := by
      rw [Nat.cast_add_one, add_mul, one_mul]
      exact (Set.Ico_union_Ico_eq_Ico hK0 (by linarith)).symm
    have hdisj : Disjoint (Set.Ico 0 ((K : ℝ) * p)) (Set.Ico ((K : ℝ) * p) ((K : ℝ) * p + p)) :=
      Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
    rw [hunion, lintegral_union measurableSet_Ico hdisj, ih,
      lintegral_Ico_periodic_shift hp hf ((K : ℝ) * p), Nat.cast_add_one, add_mul, one_mul]

/-- General uniform modular pushforward: if `X` is uniform on `[0, K * p)` (`K > 0`, `p > 0`),
then `(X + c) mod p` is uniform on `[0, p)`. -/
lemma isUniform_realMod_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (hK : 0 < K) {p : ℝ} (hp : 0 < p) {X : Ω → ℝ}
    (huX : pdf.IsUniform X (Set.Ico 0 ((K : ℝ) * p)) P) (c : ℝ) :
    pdf.IsUniform (fun ω ↦ realMod p (X ω + c)) (Set.Ico 0 p) P := by
  let f : ℝ → ℝ := fun x ↦ realMod p (x + c)
  have hf_meas : Measurable f := (measurable_realMod p).comp (measurable_id.add_const c)
  have hY_aemeas : AEMeasurable (fun ω ↦ f (X ω)) P := hf_meas.comp_aemeasurable huX.aemeasurable
  refine ⟨hY_aemeas, ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hY_aemeas hs]
  have hpre : (fun ω ↦ f (X ω)) ⁻¹' s = X ⁻¹' (f ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable huX.aemeasurable (hf_meas hs), huX.map_eq]
  rw [ProbabilityTheory.cond_apply measurableSet_Ico,
    ProbabilityTheory.cond_apply measurableSet_Ico]
  have hf_per : ∀ x, f (x + p) = f x := fun x ↦ by
    dsimp only [f]
    rw [show x + p + c = (x + c) + (1 : ℤ) * p by push_cast; ring]
    exact realMod_add_int_mul hp (x + c) 1
  let g : ℝ → ℝ≥0∞ := fun x ↦ s.indicator 1 (f x)
  have hg_per : ∀ x, g (x + p) = g x := fun x ↦ by simp [g, hf_per x]
  have hvol_Kp : volume (Set.Ico 0 ((K : ℝ) * p)) = (K : ℝ≥0∞) * volume (Set.Ico 0 p) := by
    rw [Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero,
      ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  have hset_Kp : volume (Set.Ico 0 ((K : ℝ) * p) ∩ f ⁻¹' s) =
      ∫⁻ x in Set.Ico 0 ((K : ℝ) * p), g x := by
    rw [← lintegral_indicator_one (measurableSet_Ico.inter (hf_meas hs)),
      ← lintegral_indicator measurableSet_Ico]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ico 0 ((K : ℝ) * p)
    · by_cases hfx : f x ∈ s <;> simp [g, hx, hfx]
    · simp [hx]
  have hset_c : ∫⁻ x in Set.Ico 0 p, g x = volume (Set.Ico 0 p ∩ s) := by
    have hshift : ∫⁻ x in Set.Ico 0 p, g x =
        ∫⁻ x in Set.Ico c (c + p), s.indicator 1 (realMod p x) := by
      have h1 : Set.Ico c (c + p) = Set.Ico (0 + c) (p + c) := by rw [zero_add, add_comm c p]
      rw [h1, lintegral_Ico_add_right]
    have hmod_per : ∀ x, s.indicator (1 : ℝ → ℝ≥0∞) (realMod p (x + p)) =
        s.indicator 1 (realMod p x) := fun x ↦ by
      rw [show x + p = x + (1 : ℤ) * p by push_cast; ring, realMod_add_int_mul hp]
    rw [hshift, lintegral_Ico_periodic_shift hp hmod_per c]
    have hself : ∫⁻ x in Set.Ico 0 p, s.indicator (1 : ℝ → ℝ≥0∞) (realMod p x) =
        ∫⁻ x in Set.Ico 0 p, s.indicator 1 x :=
      setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ by rw [realMod_eq_self hx.1 hx.2]
    rw [hself, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_indicator_one (measurableSet_Ico.inter hs)]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ico 0 p <;> by_cases hxs : x ∈ s <;> simp [hx, hxs]
  rw [hset_Kp, lintegral_Ico_nat_mul_periodic hp hg_per K, hset_c, hvol_Kp]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl hKtop)]
  calc
    ((K : ℝ≥0∞)⁻¹ * (volume (Set.Ico 0 p))⁻¹) * ((K : ℝ≥0∞) * volume (Set.Ico 0 p ∩ s))
      = ((K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)) * ((volume (Set.Ico 0 p))⁻¹ * volume (Set.Ico 0 p ∩ s)) := by
        ring
    _ = 1 * ((volume (Set.Ico 0 p))⁻¹ * volume (Set.Ico 0 p ∩ s)) := by
        rw [ENNReal.inv_mul_cancel hK0 hKtop]
    _ = (volume (Set.Ico 0 p))⁻¹ * volume (Set.Ico 0 p ∩ s) := one_mul _

/-- Uniformity on `[a, b)` equals uniformity on `[a, b]`. -/
lemma isUniform_Ico_iff_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} :
    pdf.IsUniform X (Set.Ico a b) P ↔ pdf.IsUniform X (Set.Icc a b) P := by
  have hcond : ProbabilityTheory.cond volume (Set.Ico a b) =
      ProbabilityTheory.cond volume (Set.Icc a b) := by
    have hvol : volume (Set.Ico a b) = volume (Set.Icc a b) := by
      rw [Real.volume_Ico, Real.volume_Icc]
    have hrest : volume.restrict (Set.Ico a b) = volume.restrict (Set.Icc a b) :=
      Measure.restrict_congr_set Ico_ae_eq_Icc
    simp [ProbabilityTheory.cond, hvol, hrest]
  simp only [pdf.IsUniform, hcond]

/-- If `X` is uniformly distributed on `[0, 2π)` and `K > 0`, then `(X + c) mod (2π/K)` is
uniformly distributed on `[0, 2π/K)`. -/
theorem isUniform_realMod_phaseStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (hK : 0 < K) {X : Ω → ℝ}
    (huX : pdf.IsUniform X (Set.Ico 0 (2 * Real.pi)) P) (c : ℝ) :
    pdf.IsUniform (fun ω ↦ realMod (phaseStep K) (X ω + c)) (Set.Ico 0 (phaseStep K)) P := by
  have h2pi : (K : ℝ) * phaseStep K = 2 * Real.pi := by
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    rw [phaseStep_def]
    field_simp
  rw [← h2pi] at huX
  exact isUniform_realMod_mul hK (phaseStep_pos hK) huX c

/-- Variant of `isUniform_realMod_phaseStep` for `Set.Icc 0 (2 * Real.pi)`. -/
theorem isUniform_realMod_phaseStep_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (hK : 0 < K) {X : Ω → ℝ}
    (huX : pdf.IsUniform X (Set.Icc 0 (2 * Real.pi)) P) (c : ℝ) :
    pdf.IsUniform (fun ω ↦ realMod (phaseStep K) (X ω + c)) (Set.Ico 0 (phaseStep K)) P :=
  isUniform_realMod_phaseStep hK (isUniform_Ico_iff_Icc.mpr huX) c

/-- If `α` is uniformly distributed on `[0, 2π)`, then `updateOffset K ϕ₀ α` is uniformly
distributed on `[0, 2π/K)`. -/
theorem isUniform_updateOffset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (hK : 0 < K) (ϕ₀ : ℝ) {α : Ω → ℝ}
    (hu : pdf.IsUniform α (Set.Ico 0 (2 * Real.pi)) P) :
    pdf.IsUniform (fun ω ↦ updateOffset K ϕ₀ (α ω)) (Set.Ico 0 (phaseStep K)) P := by
  have hfun : (fun ω ↦ updateOffset K ϕ₀ (α ω)) =
      fun ω ↦ realMod (phaseStep K) (α ω + (-ϕ₀ + Real.pi / K)) := by
    ext ω
    rw [updateOffset_def]
    ring_nf
  rw [hfun]
  exact isUniform_realMod_phaseStep hK hu (-ϕ₀ + Real.pi / K)

/-- If `α` is uniformly distributed on `[0, 2π)`, then `reducedPhase K α` is uniformly
distributed on `[0, 2π/K)`. -/
theorem isUniform_reducedPhase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} (hK : 0 < K) {α : Ω → ℝ}
    (hu : pdf.IsUniform α (Set.Ico 0 (2 * Real.pi)) P) :
    pdf.IsUniform (fun ω ↦ reducedPhase K (α ω)) (Set.Ico 0 (phaseStep K)) P := by
  have hfun : (fun ω ↦ reducedPhase K (α ω)) =
      fun ω ↦ realMod (phaseStep K) (α ω + 0) := by
    ext ω
    rw [reducedPhase_def, add_zero]
  rw [hfun]
  exact isUniform_realMod_phaseStep hK hu 0

/-- Independent channel phases uniform on `[0, 2π)` induce independent update offsets uniform on
`[0, 2π/K)`. -/
theorem iIndepFun_updateOffset {N K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ϕ₀ : ℝ) {α : Fin N → Ω → ℝ}
    (hindep : iIndepFun α P)
    (hu : ∀ n : Fin N, pdf.IsUniform (α n) (Set.Ico 0 (2 * Real.pi)) P) :
    iIndepFun (fun n ω ↦ updateOffset K ϕ₀ (α n ω)) P ∧
      ∀ n : Fin N,
        pdf.IsUniform (fun ω ↦ updateOffset K ϕ₀ (α n ω)) (Set.Ico 0 (phaseStep K)) P := by
  have hmeas : ∀ _ : Fin N, Measurable (updateOffset K ϕ₀) := fun _ ↦ by
    have hfun : updateOffset K ϕ₀ =
        fun x ↦ realMod (phaseStep K) (x + (-ϕ₀ + Real.pi / K)) := by
      ext x
      rw [updateOffset_def]
      ring_nf
    rw [hfun]
    exact (measurable_realMod (phaseStep K)).comp (measurable_id.add_const _)
  exact ⟨hindep.comp (fun _ ↦ updateOffset K ϕ₀) hmeas,
    fun n ↦ isUniform_updateOffset hK ϕ₀ (hu n)⟩

/-- Independent channel phases uniform on `[0, 2π)` induce independent reduced phases uniform on
`[0, 2π/K)`. -/
theorem iIndepFun_reducedPhase {N K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Fin N → Ω → ℝ}
    (hindep : iIndepFun α P)
    (hu : ∀ n : Fin N, pdf.IsUniform (α n) (Set.Ico 0 (2 * Real.pi)) P) :
    iIndepFun (fun n ω ↦ reducedPhase K (α n ω)) P ∧
      ∀ n : Fin N,
        pdf.IsUniform (fun ω ↦ reducedPhase K (α n ω)) (Set.Ico 0 (phaseStep K)) P := by
  have hmeas : ∀ _ : Fin N, Measurable (reducedPhase K) := fun _ ↦ by
    have hfun : reducedPhase K = realMod (phaseStep K) := by
      ext x
      exact reducedPhase_def K x
    rw [hfun]
    exact measurable_realMod (phaseStep K)
  exact ⟨hindep.comp (fun _ ↦ reducedPhase K) hmeas,
    fun n ↦ isUniform_reducedPhase hK (hu n)⟩

/-! ### 3. N-Bucket Sort Expected Comparisons O(N) -/

/-- Bucket index in `Fin N` partitioning `[0, ωStep)` into `N` equal subintervals. -/
def bucketIdx (N : ℕ) (hN : 0 < N) (ωStep x : ℝ) : Fin N :=
  ⟨min (N - 1) ⌊(N : ℝ) * x / ωStep⌋.toNat,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩

theorem bucketIdx_def (N : ℕ) (hN : 0 < N) (ωStep x : ℝ) :
    bucketIdx N hN ωStep x =
      ⟨min (N - 1) ⌊(N : ℝ) * x / ωStep⌋.toNat,
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩ := by
  unfold bucketIdx; rfl

/-- Number of elements among `X 0, ..., X (N - 1)` falling into bucket `b`. -/
def bucketCount (N : ℕ) {Ω : Type*} (ωStep : ℝ) (X : Fin N → Ω → ℝ) (b : Fin N) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun n : Fin N ↦ bucketIdx N b.pos ωStep (X n ω) = b)).card

theorem bucketCount_def (N : ℕ) {Ω : Type*} (ωStep : ℝ) (X : Fin N → Ω → ℝ) (b : Fin N)
    (ω : Ω) :
    bucketCount N ωStep X b ω =
      (Finset.univ.filter (fun n : Fin N ↦ bucketIdx N b.pos ωStep (X n ω) = b)).card := by
  unfold bucketCount; rfl

/-- Number of pairwise within-bucket comparisons `∑ b, C_b.choose 2`. -/
def bucketComparisons (N : ℕ) {Ω : Type*} (ωStep : ℝ) (X : Fin N → Ω → ℝ) (ω : Ω) : ℕ :=
  ∑ b : Fin N, (bucketCount N ωStep X b ω).choose 2

theorem bucketComparisons_def (N : ℕ) {Ω : Type*} (ωStep : ℝ) (X : Fin N → Ω → ℝ) (ω : Ω) :
    bucketComparisons N ωStep X ω = ∑ b : Fin N, (bucketCount N ωStep X b ω).choose 2 := by
  unfold bucketComparisons; rfl

/-- Sum of squared bucket occupancies `∑ b, C_b ^ 2`. -/
def bucketSqSum (N : ℕ) {Ω : Type*} (ωStep : ℝ) (X : Fin N → Ω → ℝ) (ω : Ω) : ℕ :=
  ∑ b : Fin N, (bucketCount N ωStep X b ω) ^ 2

theorem bucketSqSum_def (N : ℕ) {Ω : Type*} (ωStep : ℝ) (X : Fin N → Ω → ℝ) (ω : Ω) :
    bucketSqSum N ωStep X ω = ∑ b : Fin N, (bucketCount N ωStep X b ω) ^ 2 := by
  unfold bucketSqSum; rfl

private lemma measurable_bucketIdx (N : ℕ) (hN : 0 < N) (ωStep : ℝ) :
    Measurable (bucketIdx N hN ωStep) := by
  refine measurable_to_countable' fun b ↦ ?_
  have htoNat : Measurable (Int.toNat : ℤ → ℕ) := measurable_from_top
  have hdiv : Measurable (fun x : ℝ ↦ (N : ℝ) * x / ωStep) :=
    (measurable_const.mul measurable_id).div_const ωStep
  have hfl : Measurable (fun x : ℝ ↦ ⌊(N : ℝ) * x / ωStep⌋.toNat) :=
    htoNat.comp (measurable_floor_real.comp hdiv)
  have hmin : Measurable (fun x : ℝ ↦ min (N - 1) ⌊(N : ℝ) * x / ωStep⌋.toNat) :=
    measurable_const.min hfl
  have hpre : bucketIdx N hN ωStep ⁻¹' {b} =
      (fun x : ℝ ↦ min (N - 1) ⌊(N : ℝ) * x / ωStep⌋.toNat) ⁻¹' {(b : ℕ)} := by
    ext x
    simp [bucketIdx_def, Fin.ext_iff]
  rw [hpre]
  exact hmin (measurableSet_singleton _)

private lemma bucketIdx_eq_iff_of_mem_Ico {N : ℕ} (hN : 0 < N) {ωStep x : ℝ} (hω : 0 < ωStep)
    (hx : x ∈ Set.Ico 0 ωStep) (b : Fin N) :
    bucketIdx N hN ωStep x = b ↔
      x ∈ Set.Ico ((b : ℝ) * ωStep / N) (((b : ℝ) + 1) * ωStep / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set y : ℝ := (N : ℝ) * x / ωStep
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg hNpos.le hx.1) hω.le
  have hyN : y < (N : ℝ) := by
    rw [div_lt_iff₀ hω]
    nlinarith [hx.2]
  have hfl0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
  have hflN : ⌊y⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hyN)
  have htoNat_lt : ⌊y⌋.toNat < N := by omega
  have hmin_eq : min (N - 1) ⌊y⌋.toNat = ⌊y⌋.toNat := min_eq_right (by omega)
  rw [bucketIdx_def, Fin.ext_iff]
  dsimp only
  rw [hmin_eq]
  have hiff_int : ⌊y⌋.toNat = (b : ℕ) ↔ ⌊y⌋ = (b : ℤ) := by omega
  rw [hiff_int, Int.floor_eq_iff, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hNpos]
      have h1' : (b : ℝ) * ωStep ≤ (N : ℝ) * x := (le_div_iff₀ hω).mp (by exact_mod_cast h1)
      linarith
    · rw [lt_div_iff₀ hNpos]
      have h2' : (N : ℝ) * x < ((b : ℝ) + 1) * ωStep := (div_lt_iff₀ hω).mp (by exact_mod_cast h2)
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hω]
      have h1' : (b : ℝ) * ωStep ≤ x * (N : ℝ) := (div_le_iff₀ hNpos).mp h1
      push_cast
      linarith
    · push_cast
      rw [div_lt_iff₀ hω]
      have h2' : x * (N : ℝ) < ((b : ℝ) + 1) * ωStep := (lt_div_iff₀ hNpos).mp h2
      linarith

lemma sum_bucketCount_eq {N : ℕ} {Ω : Type*} (ωStep : ℝ) (X : Fin N → Ω → ℝ) (ω : Ω) :
    ∑ b : Fin N, bucketCount N ωStep X b ω = N := by
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  simp_rw [bucketCount_def]
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ : Finset (Fin N)).biUnion
        (fun b ↦ Finset.univ.filter (fun n : Fin N ↦ bucketIdx N b.pos ωStep (X n ω) = b)) =
        Finset.univ := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨bucketIdx N hNpos ωStep (X n ω), rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

lemma bucketSqSum_eq_add_two_mul_bucketComparisons {N : ℕ} {Ω : Type*} (ωStep : ℝ)
    (X : Fin N → Ω → ℝ) (ω : Ω) :
    bucketSqSum N ωStep X ω = N + 2 * bucketComparisons N ωStep X ω := by
  have hnat : ∀ c : ℕ, c ^ 2 = c + 2 * c.choose 2 := fun c ↦ by
    rw [Nat.choose_two_right]
    cases c with
    | zero => simp
    | succ m =>
      have hdvd : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨(m + 1) * k, by rw [hk]; ring⟩
        · exact ⟨(k + 1) * m, by rw [hk]; ring⟩
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel' hdvd]
      ring
  rw [bucketSqSum_def, bucketComparisons_def, Finset.mul_sum]
  simp_rw [hnat, Finset.sum_add_distrib, sum_bucketCount_eq]

private lemma bucketSqSum_eq_sum_eq {N : ℕ} (hN : 0 < N) {Ω : Type*} (ωStep : ℝ)
    (X : Fin N → Ω → ℝ) (ω : Ω) :
    bucketSqSum N ωStep X ω =
      ∑ i : Fin N, ∑ j : Fin N,
        if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω) then 1 else 0 := by
  rw [bucketSqSum_def]
  have hsq : ∀ b : Fin N, (bucketCount N ωStep X b ω) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        if bucketIdx N hN ωStep (X i ω) = b ∧ bucketIdx N hN ωStep (X j ω) = b then 1 else 0 := by
    intro b
    rw [bucketCount_def, sq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp_all
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω)
  · simp [hij]
  · have hzero : ∀ b : Fin N,
        (if bucketIdx N hN ωStep (X i ω) = b ∧ bucketIdx N hN ωStep (X j ω) = b
          then 1 else 0) = 0 := by
      intro b
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (h1.trans h2.symm) hij
    simp [hij, hzero]

private lemma integral_bucketIdx_indicator {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ωStep : ℝ} (hω : 0 < ωStep) {X : Ω → ℝ}
    (hu : pdf.IsUniform X (Set.Ico 0 ωStep) P) (b : Fin N) :
    ∫ ω, (if bucketIdx N hN ωStep (X ω) = b then (1 : ℝ) else 0) ∂P = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let lo : ℝ := (b : ℝ) * ωStep / N
  let hi : ℝ := ((b : ℝ) + 1) * ωStep / N
  let f : ℝ → ℝ := fun x ↦ if bucketIdx N hN ωStep x = b then 1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite ((measurable_bucketIdx N hN ωStep) (measurableSet_singleton b))
      measurable_const measurable_const
  rw [show ∫ ω, f (X ω) ∂P = ∫ ω, (f ∘ X) ω ∂P from rfl,
    hu.integral_comp hf_meas.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  have hB_sub : Set.Ico lo hi ⊆ Set.Ico 0 ωStep := fun x hx ↦ by
    refine ⟨le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hω.le) hNpos.le) hx.1, ?_⟩
    have hbN : ((b : ℝ) + 1) ≤ N := by exact_mod_cast b.isLt
    have hhi_le : hi ≤ ωStep := by
      dsimp only [hi]
      rw [div_le_iff₀ hNpos]
      nlinarith
    exact lt_of_lt_of_le hx.2 hhi_le
  have hcongr : ∀ᵐ x ∂(volume.restrict (Set.Ico 0 ωStep)),
      f x = (Set.Ico lo hi).indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    by_cases hmem : x ∈ Set.Ico lo hi
    · have hidx : bucketIdx N hN ωStep x = b := (bucketIdx_eq_iff_of_mem_Ico hN hω hx b).mpr hmem
      simp [f, hidx, Set.indicator_of_mem hmem]
    · have hidx : bucketIdx N hN ωStep x ≠ b :=
        fun h ↦ hmem ((bucketIdx_eq_iff_of_mem_Ico hN hω hx b).mp h)
      simp [f, hidx, Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hcongr,
    setIntegral_indicator (by exact measurableSet_Ico), Set.inter_eq_right.mpr hB_sub,
    setIntegral_const, smul_eq_mul, mul_one]
  have hlen : hi - lo = ωStep / N := by dsimp only [lo, hi]; ring
  rw [Real.volume_Ico, Measure.real_def, Real.volume_Ico, sub_zero, hlen,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hω.le,
    ENNReal.toReal_ofReal (div_nonneg hω.le hNpos.le)]
  field_simp

/-- Each element lands in bucket `b` with probability `1 / N`. -/
theorem prob_bucketIdx_eq {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ωStep : ℝ} (hω : 0 < ωStep) {X : Fin N → Ω → ℝ}
    (hu : ∀ n : Fin N, pdf.IsUniform (X n) (Set.Ico 0 ωStep) P) (n b : Fin N) :
    P.real {ω | bucketIdx N hN ωStep (X n ω) = b} = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let lo : ℝ := (b : ℝ) * ωStep / N
  let hi : ℝ := ((b : ℝ) + 1) * ωStep / N
  let B : Set ℝ := Set.Ico lo hi
  have hB_sub : B ⊆ Set.Ico 0 ωStep := fun x hx ↦ by
    refine ⟨le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hω.le) hNpos.le) hx.1, ?_⟩
    have hbN : ((b : ℝ) + 1) ≤ N := by exact_mod_cast b.isLt
    have hhi_le : hi ≤ ωStep := by
      dsimp only [hi]
      rw [div_le_iff₀ hNpos]
      nlinarith
    exact lt_of_lt_of_le hx.2 hhi_le
  have hX_ae : ∀ᵐ ω ∂P, X n ω ∈ Set.Ico 0 ωStep := by
    rw [ae_iff]
    have hpre : {ω | X n ω ∉ Set.Ico 0 ωStep} = X n ⁻¹' (Set.Ico 0 ωStep)ᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hu n).aemeasurable measurableSet_Ico.compl,
      (hu n).map_eq, ProbabilityTheory.cond_apply measurableSet_Ico]
    simp
  have hset_ae : {ω | bucketIdx N hN ωStep (X n ω) = b} =ᵐ[P] {ω | X n ω ∈ B} := by
    filter_upwards [hX_ae] with ω hωmem
    exact bucketIdx_eq_iff_of_mem_Ico hN hω hωmem b
  rw [Measure.real_def, measure_congr hset_ae]
  have hpreB : {ω | X n ω ∈ B} = X n ⁻¹' B := rfl
  rw [hpreB, ← Measure.map_apply_of_aemeasurable (hu n).aemeasurable measurableSet_Ico,
    (hu n).map_eq, ProbabilityTheory.cond_apply measurableSet_Ico,
    Set.inter_eq_right.mpr hB_sub]
  have hlen : hi - lo = ωStep / N := by dsimp only [lo, hi]; ring
  rw [Real.volume_Ico, Real.volume_Ico, sub_zero, hlen,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hω.le,
    ENNReal.toReal_ofReal (div_nonneg hω.le hNpos.le)]
  field_simp

private lemma two_mul_bucketComparisons_eq {N : ℕ} (hN : 0 < N) {Ω : Type*} (ωStep : ℝ)
    (X : Fin N → Ω → ℝ) (ω : Ω) :
    (2 : ℝ) * (bucketComparisons N ωStep X ω : ℝ) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω) then (1 : ℝ) else 0 := by
  have h1 := bucketSqSum_eq_add_two_mul_bucketComparisons ωStep X ω
  have h2 := bucketSqSum_eq_sum_eq hN ωStep X ω
  have hdiag : (∑ i : Fin N, ∑ j : Fin N,
      if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω) then (1 : ℕ) else 0) =
      N + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω) then 1 else 0 := by
    have hsplit : ∀ i : Fin N, (∑ j : Fin N,
        if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω) then (1 : ℕ) else 0) =
        1 + ∑ j ∈ Finset.univ.erase i,
          if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω) then 1 else 0 := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hnat : 2 * bucketComparisons N ωStep X ω =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω) then 1 else 0 := by
    omega
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
  push_cast at hreal
  simpa [apply_ite (Nat.cast : ℕ → ℝ)] using hreal

private lemma bucketEq_eq_sum_mul {N : ℕ} (hN : 0 < N) (ωStep x y : ℝ) :
    (if bucketIdx N hN ωStep x = bucketIdx N hN ωStep y then (1 : ℝ) else 0) =
      ∑ b : Fin N, (if bucketIdx N hN ωStep x = b then (1 : ℝ) else 0) *
        (if bucketIdx N hN ωStep y = b then (1 : ℝ) else 0) := by
  by_cases hij : bucketIdx N hN ωStep x = bucketIdx N hN ωStep y
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    symm
    refine (Finset.sum_eq_single (bucketIdx N hN ωStep x) ?_ ?_).trans ?_
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
    · simp [hij]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbx : bucketIdx N hN ωStep x = b
    · have hby : bucketIdx N hN ωStep y ≠ b := fun h ↦ hij (hbx.trans h.symm)
      simp [hbx, hby]
    · simp [hbx]

private lemma integrable_bucketEq_term {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωStep : ℝ} {X : Fin N → Ω → ℝ}
    (hu : ∀ n : Fin N, pdf.IsUniform (X n) (Set.Ico 0 ωStep) P) (i j b : Fin N) :
    Integrable (fun ω ↦
      (if bucketIdx N hN ωStep (X i ω) = b then (1 : ℝ) else 0) *
        (if bucketIdx N hN ωStep (X j ω) = b then (1 : ℝ) else 0)) P := by
  let f : ℝ → ℝ := fun x ↦ if bucketIdx N hN ωStep x = b then 1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite ((measurable_bucketIdx N hN ωStep) (measurableSet_singleton b))
      measurable_const measurable_const
  refine Integrable.of_bound
    ((hf_meas.comp_aemeasurable (hu i).aemeasurable).aestronglyMeasurable.mul
      (hf_meas.comp_aemeasurable (hu j).aemeasurable).aestronglyMeasurable)
    1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hfb : ∀ x, |f x| ≤ 1 := fun x ↦ by dsimp only [f]; split_ifs <;> norm_num
  exact (mul_le_mul (hfb _) (hfb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma integrable_bucketEq {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωStep : ℝ} {X : Fin N → Ω → ℝ}
    (hu : ∀ n : Fin N, pdf.IsUniform (X n) (Set.Ico 0 ωStep) P) (i j : Fin N) :
    Integrable (fun ω ↦
      if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω)
        then (1 : ℝ) else 0) P := by
  simp_rw [bucketEq_eq_sum_mul hN ωStep]
  exact integrable_finsetSum _ fun b _ ↦ integrable_bucketEq_term hN hu i j b

private lemma integrable_bucketComparisons {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωStep : ℝ} {X : Fin N → Ω → ℝ}
    (hu : ∀ n : Fin N, pdf.IsUniform (X n) (Set.Ico 0 ωStep) P) :
    Integrable (fun ω ↦ (bucketComparisons N ωStep X ω : ℝ)) P := by
  have hfun : (fun ω ↦ (bucketComparisons N ωStep X ω : ℝ)) =
      fun ω ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω)
          then (1 : ℝ) else 0 := by
    ext ω
    rw [← two_mul_bucketComparisons_eq hN ωStep X ω]
    ring
  rw [hfun]
  exact (integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_bucketEq hN hu i j).const_mul _

/-- Expected number of pairwise within-bucket comparisons for `N` independent uniform samples
in `[0, ωStep)` is `(N - 1) / 2` ($\mathcal{O}(N)$). -/
theorem expect_bucketComparisons {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωStep : ℝ} (hω : 0 < ωStep)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hu : ∀ n : Fin N, pdf.IsUniform (X n) (Set.Ico 0 ωStep) P) :
    ∫ ω, (bucketComparisons N ωStep X ω : ℝ) ∂P = ((N : ℝ) - 1) / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let f : Fin N → ℝ → ℝ := fun b x ↦ if bucketIdx N hN ωStep x = b then 1 else 0
  have hf_meas : ∀ b : Fin N, Measurable (f b) := fun b ↦
    Measurable.ite ((measurable_bucketIdx N hN ωStep) (measurableSet_singleton b))
      measurable_const measurable_const
  have hpair_exp : ∀ i j : Fin N, i ≠ j →
      ∫ ω, (if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω)
        then (1 : ℝ) else 0) ∂P = 1 / (N : ℝ) := fun i j hij ↦ by
    simp_rw [bucketEq_eq_sum_mul hN ωStep]
    rw [integral_finsetSum _ fun b _ ↦ integrable_bucketEq_term hN hu i j b]
    have hsingle : ∀ b : Fin N, ∫ ω, f b (X i ω) * f b (X j ω) ∂P = (1 / (N : ℝ)) ^ 2 := by
      intro b
      rw [(hindep.indepFun hij).integral_fun_comp_mul_comp (hu i).aemeasurable (hu j).aemeasurable
          (hf_meas b).aestronglyMeasurable (hf_meas b).aestronglyMeasurable,
        integral_bucketIdx_indicator hN hω (hu i) b,
        integral_bucketIdx_indicator hN hω (hu j) b, sq]
    simp_rw [show ∀ b : Fin N,
        ∫ ω, (if bucketIdx N hN ωStep (X i ω) = b then (1 : ℝ) else 0) *
          (if bucketIdx N hN ωStep (X j ω) = b then (1 : ℝ) else 0) ∂P = (1 / (N : ℝ)) ^ 2
        from hsingle,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have htwo_int : ∫ ω, (2 : ℝ) * (bucketComparisons N ωStep X ω : ℝ) ∂P =
      ((N : ℝ) - 1) := by
    simp_rw [two_mul_bucketComparisons_eq hN ωStep X]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ integrable_bucketEq hN hu i j]
    have hinner : ∀ i : Fin N, ∫ ω, (∑ j ∈ Finset.univ.erase i,
        if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω)
          then (1 : ℝ) else 0) ∂P = ((N : ℝ) - 1) / (N : ℝ) := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ integrable_bucketEq hN hu i j]
      have hconst : ∀ j ∈ Finset.univ.erase i,
          ∫ ω, (if bucketIdx N hN ωStep (X i ω) = bucketIdx N hN ωStep (X j ω)
            then (1 : ℝ) else 0) ∂P = 1 / (N : ℝ) :=
        fun j hj ↦ hpair_exp i j (Finset.mem_erase.mp hj).1.symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [integral_const_mul] at htwo_int
  linarith

/-- Expected sum of squared bucket sizes `∑ b, C_b ^ 2` is `2 * N - 1`. -/
theorem expect_bucketSqSum {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωStep : ℝ} (hω : 0 < ωStep)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hu : ∀ n : Fin N, pdf.IsUniform (X n) (Set.Ico 0 ωStep) P) :
    ∫ ω, (bucketSqSum N ωStep X ω : ℝ) ∂P = 2 * (N : ℝ) - 1 := by
  have hfun : (fun ω ↦ (bucketSqSum N ωStep X ω : ℝ)) =
      fun ω ↦ (N : ℝ) + 2 * (bucketComparisons N ωStep X ω : ℝ) := by
    ext ω
    exact_mod_cast bucketSqSum_eq_add_two_mul_bucketComparisons ωStep X ω
  rw [hfun, integral_add (integrable_const _) ((integrable_bucketComparisons hN hu).const_mul 2),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, expect_bucketComparisons hN hω hindep hu]
  ring

/-- Expected total bucket-sort operations `N + bucketComparisons` equals `(3 * N - 1) / 2 ≤ 2 * N`
($\mathcal{O}(N)$ average complexity). -/
theorem expect_bucketSortTotalOps {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωStep : ℝ} (hω : 0 < ωStep)
    {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hu : ∀ n : Fin N, pdf.IsUniform (X n) (Set.Ico 0 ωStep) P) :
    ∫ ω, ((N + bucketComparisons N ωStep X ω : ℕ) : ℝ) ∂P = (3 * (N : ℝ) - 1) / 2 ∧
      ∫ ω, ((N + bucketComparisons N ωStep X ω : ℕ) : ℝ) ∂P ≤ 2 * (N : ℝ) := by
  have hfun : (fun ω ↦ ((N + bucketComparisons N ωStep X ω : ℕ) : ℝ)) =
      fun ω ↦ (N : ℝ) + (bucketComparisons N ωStep X ω : ℝ) := by
    ext ω
    push_cast
    rfl
  have hexp : ∫ ω, ((N + bucketComparisons N ωStep X ω : ℕ) : ℝ) ∂P =
      (3 * (N : ℝ) - 1) / 2 := by
    rw [hfun, integral_add (integrable_const _) (integrable_bucketComparisons hN hu),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      expect_bucketComparisons hN hω hindep hu]
    ring
  refine ⟨hexp, ?_⟩
  rw [hexp]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Expected within-bucket comparisons for update offsets `updateOffset K ϕ₀ (α n ω)` induced by
i.i.d. uniform channel phases in `[0, 2π)`. -/
theorem expect_bucketComparisons_updateOffset {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ϕ₀ : ℝ)
    {α : Fin N → Ω → ℝ} (hindep : iIndepFun α P)
    (hu : ∀ n : Fin N, pdf.IsUniform (α n) (Set.Ico 0 (2 * Real.pi)) P) :
    ∫ ω, (bucketComparisons N (phaseStep K)
      (fun n ω ↦ updateOffset K ϕ₀ (α n ω)) ω : ℝ) ∂P = ((N : ℝ) - 1) / 2 := by
  obtain ⟨hi, hui⟩ := iIndepFun_updateOffset hK ϕ₀ hindep hu
  exact expect_bucketComparisons hN (phaseStep_pos hK) hi hui

/-- Expected squared bucket occupancy for update offsets `updateOffset K ϕ₀ (α n ω)`. -/
theorem expect_bucketSqSum_updateOffset {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ϕ₀ : ℝ)
    {α : Fin N → Ω → ℝ} (hindep : iIndepFun α P)
    (hu : ∀ n : Fin N, pdf.IsUniform (α n) (Set.Ico 0 (2 * Real.pi)) P) :
    ∫ ω, (bucketSqSum N (phaseStep K)
      (fun n ω ↦ updateOffset K ϕ₀ (α n ω)) ω : ℝ) ∂P = 2 * (N : ℝ) - 1 := by
  obtain ⟨hi, hui⟩ := iIndepFun_updateOffset hK ϕ₀ hindep hu
  exact expect_bucketSqSum hN (phaseStep_pos hK) hi hui

/-- Expected total bucket-sort operations on update offsets `updateOffset K ϕ₀ (α n ω)`. -/
theorem expect_bucketSortTotalOps_updateOffset {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ϕ₀ : ℝ)
    {α : Fin N → Ω → ℝ} (hindep : iIndepFun α P)
    (hu : ∀ n : Fin N, pdf.IsUniform (α n) (Set.Ico 0 (2 * Real.pi)) P) :
    ∫ ω, ((N + bucketComparisons N (phaseStep K)
      (fun n ω ↦ updateOffset K ϕ₀ (α n ω)) ω : ℕ) : ℝ) ∂P = (3 * (N : ℝ) - 1) / 2 ∧
      ∫ ω, ((N + bucketComparisons N (phaseStep K)
        (fun n ω ↦ updateOffset K ϕ₀ (α n ω)) ω : ℕ) : ℝ) ∂P ≤ 2 * (N : ℝ) := by
  obtain ⟨hi, hui⟩ := iIndepFun_updateOffset hK ϕ₀ hindep hu
  exact expect_bucketSortTotalOps hN (phaseStep_pos hK) hi hui

/-! ### 4. Deterministic Loop Step Counts and Multi-Paper Comparisons -/

/-- Number of distinct reduced phase equivalence classes $D = N - N'$. -/
def alg3DistinctClassCount {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : ℕ :=
  (sortedGammas K α).length

theorem alg3DistinctClassCount_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    alg3DistinctClassCount K α = (sortedGammas K α).length := by
  unfold alg3DistinctClassCount; rfl

/-- Exact number of loop iterations executed by Algorithm 3 (`D - 1` when `h₀ = 0`, else `D`). -/
def alg3LoopSteps {N : ℕ} (K : ℕ) (h₀ : ℂ) (α : Fin N → ℝ) : ℕ :=
  if h₀ = 0 then (sortedGammas K α).length - 1 else (sortedGammas K α).length

theorem alg3LoopSteps_def {N : ℕ} (K : ℕ) (h₀ : ℂ) (α : Fin N → ℝ) :
    alg3LoopSteps K h₀ α =
      if h₀ = 0 then (sortedGammas K α).length - 1 else (sortedGammas K α).length := by
  unfold alg3LoopSteps; rfl

lemma alg3DistinctClassCount_pos {N : ℕ} (hN : 0 < N) (K : ℕ) (α : Fin N → ℝ) :
    0 < alg3DistinctClassCount K α := by
  rw [alg3DistinctClassCount_def, sortedGammas_def, Finset.length_sort, reducedClasses_def]
  exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hN⟩)⟩

/-- Number of distinct equivalence classes satisfies $D \le N$. -/
theorem alg3DistinctClassCount_le {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    (sortedGammas K α).length ≤ N := by
  rw [sortedGammas_def, Finset.length_sort, reducedClasses_def]
  exact Finset.card_image_le.trans_eq (Finset.card_fin N)

/-- Whenever two elements share the same reduced phase $\gamma_n$, strictly fewer than $N$
distinct classes exist ($D = N - N' < N$). -/
theorem alg3DistinctClassCount_lt_of_collision {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    (hcol : ∃ n₁ n₂ : Fin N, n₁ ≠ n₂ ∧ reducedPhase K (α n₁) = reducedPhase K (α n₂)) :
    (sortedGammas K α).length < N := by
  obtain ⟨n₁, n₂, hne, heq⟩ := hcol
  rw [sortedGammas_def, Finset.length_sort, reducedClasses_def]
  have himg : Finset.univ.image (fun n ↦ reducedPhase K (α n)) =
      (Finset.univ.erase n₁).image (fun n ↦ reducedPhase K (α n)) := by
    ext γ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨n, rfl⟩
      by_cases hn : n = n₁
      · subst hn
        exact ⟨n₂, ⟨hne.symm, trivial⟩, heq.symm⟩
      · exact ⟨n, ⟨hn, trivial⟩, rfl⟩
    · rintro ⟨n, _, rfl⟩
      exact ⟨n, rfl⟩
  rw [himg]
  have hcard_erase : (Finset.univ.erase n₁).card < N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ n₁), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt n₁.pos zero_lt_one
  exact Finset.card_image_le.trans_lt hcard_erase

/-- Whenever some boundary point has more than one active element ($|\mathcal{N}(z)| > 1$),
strictly fewer than $N$ loop steps suffice. -/
theorem alg3DistinctClassCount_lt_of_active_collision {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (hcol : ∃ z : Circle, 1 < (activeElements K α z).card) :
    (sortedGammas K α).length < N := by
  have hnot_all : ¬ (∀ z : Circle, (activeElements K α z).card ≤ 1) := by
    intro hall
    obtain ⟨z, hz⟩ := hcol
    exact absurd (hall z) (not_le.mpr hz)
  have hnot_inj := (activeElements_card_le_one_iff hK α).not.mp hnot_all
  push Not at hnot_inj
  exact alg3DistinctClassCount_lt_of_collision K α hnot_inj

/-- Algorithm 3 executes at most $N$ loop steps for any channel realization, and strictly fewer
than $N$ when $h_0 = 0$ ($N > 0$) or when a phase-class collision occurs. -/
theorem alg3LoopSteps_le_N {N : ℕ} (K : ℕ) (h₀ : ℂ) (α : Fin N → ℝ) :
    alg3LoopSteps K h₀ α ≤ N := by
  rw [alg3LoopSteps_def]
  split_ifs
  · exact le_trans (Nat.sub_le _ _) (alg3DistinctClassCount_le K α)
  · exact alg3DistinctClassCount_le K α

theorem alg3LoopSteps_lt_of_direct_zero {N : ℕ} (hN : 0 < N) (K : ℕ) (α : Fin N → ℝ) :
    alg3LoopSteps K 0 α < N := by
  rw [alg3LoopSteps_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hpos := alg3DistinctClassCount_pos hN K α
  rw [alg3DistinctClassCount_def] at hpos
  exact lt_of_lt_of_le (Nat.sub_lt hpos zero_lt_one) (alg3DistinctClassCount_le K α)

theorem alg3LoopSteps_lt_of_collision {N : ℕ} (K : ℕ) (h₀ : ℂ) (α : Fin N → ℝ)
    (hcol : ∃ n₁ n₂ : Fin N, n₁ ≠ n₂ ∧ reducedPhase K (α n₁) = reducedPhase K (α n₂)) :
    alg3LoopSteps K h₀ α < N := by
  have hlt := alg3DistinctClassCount_lt_of_collision K α hcol
  rw [alg3LoopSteps_def]
  split_ifs
  · exact lt_of_le_of_lt (Nat.sub_le _ _) hlt
  · exact hlt

/-- Exact total number of elementwise phase updates across all equivalence classes
$\sum_{\gamma} |\mathcal{R}(\gamma)| = N$. -/
theorem sum_card_equivClassR {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    ∑ γ ∈ reducedClasses K α, (equivClassR K α γ).card = N := by
  rw [← Finset.card_biUnion (equivClassR_pairwiseDisjoint K α), biUnion_equivClassR,
    Finset.card_univ, Fintype.card_fin]

/-- Exact total number of elementwise phase updates across Algorithm 3's $D$-step loop window
starting from `i₀` equals $N$. -/
theorem sum_card_activeAtLambda_window {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    (α : Fin N → ℝ) (ϕ₀ : ℝ) {i₀ : ℤ}
    (h1 : cycLambda K α (i₀ - 1) < ϕ₀) (h2 : ϕ₀ ≤ cycLambda K α i₀) :
    ∑ r : Fin (sortedGammas K α).length,
      (activeAtLambda K α (cycLambda K α (i₀ + (r : ℤ)))).card = N := by
  classical
  have hord := (appendixb_order_eq hK hN α ϕ₀).2.2 i₀ h1 h2
  have hlen := sortedUpdateOffsets_length hK α ϕ₀
  have hL_pair : (sortedUpdateOffsets K α ϕ₀).Pairwise (· < ·) := by
    rw [sortedUpdateOffsets_def]
    exact (Finset.sortedLT_sort _).pairwise
  have hmem_img : ∀ r : Fin (sortedGammas K α).length,
      ∃ γ ∈ reducedClasses K α,
        updateOffset K ϕ₀ γ = (sortedUpdateOffsets K α ϕ₀)[r]'(by rw [hlen]; exact r.isLt) := by
    intro r
    have hmem : (sortedUpdateOffsets K α ϕ₀)[r]'(by rw [hlen]; exact r.isLt) ∈
        (reducedClasses K α).image (updateOffset K ϕ₀) := by
      rw [← Finset.mem_sort (· ≤ ·), ← sortedUpdateOffsets_def]
      exact List.getElem_mem _
    exact Finset.mem_image.mp hmem
  have hdisj : (↑(Finset.univ : Finset (Fin (sortedGammas K α).length)) :
      Set (Fin (sortedGammas K α).length)).PairwiseDisjoint
      (fun r ↦ activeAtLambda K α (cycLambda K α (i₀ + (r : ℤ)))) := by
    intro r₁ _ r₂ _ hne
    obtain ⟨γ₁, hγ₁, h1eq⟩ := hmem_img r₁
    obtain ⟨γ₂, hγ₂, h2eq⟩ := hmem_img r₂
    have hact₁ : activeAtLambda K α (cycLambda K α (i₀ + (r₁ : ℤ))) = equivClassR K α γ₁ :=
      (hord r₁).2 γ₁ hγ₁ |>.mp h1eq
    have hact₂ : activeAtLambda K α (cycLambda K α (i₀ + (r₂ : ℤ))) = equivClassR K α γ₂ :=
      (hord r₂).2 γ₂ hγ₂ |>.mp h2eq
    have hLne : (sortedUpdateOffsets K α ϕ₀)[r₁]'(by rw [hlen]; exact r₁.isLt) ≠
        (sortedUpdateOffsets K α ϕ₀)[r₂]'(by rw [hlen]; exact r₂.isLt) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (List.pairwise_iff_getElem.mp hL_pair r₁ r₂ (by rw [hlen]; exact r₁.isLt)
          (by rw [hlen]; exact r₂.isLt) (Fin.lt_def.mp hlt)).ne
      · exact (List.pairwise_iff_getElem.mp hL_pair r₂ r₁ (by rw [hlen]; exact r₂.isLt)
          (by rw [hlen]; exact r₁.isLt) (Fin.lt_def.mp hlt)).ne'
    have hγne : γ₁ ≠ γ₂ := fun heq ↦ hLne (by rw [← h1eq, ← h2eq, heq])
    rw [Function.onFun, hact₁, hact₂]
    exact equivClassR_pairwiseDisjoint K α hγ₁ hγ₂ hγne
  have hunion : Finset.univ.biUnion
      (fun r : Fin (sortedGammas K α).length ↦
        activeAtLambda K α (cycLambda K α (i₀ + (r : ℤ)))) = Finset.univ := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hγ : reducedPhase K (α n) ∈ reducedClasses K α := by
      rw [reducedClasses_def]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ n)
    have hoff : updateOffset K ϕ₀ (reducedPhase K (α n)) ∈ sortedUpdateOffsets K α ϕ₀ := by
      rw [sortedUpdateOffsets_def, Finset.mem_sort]
      exact Finset.mem_image_of_mem _ hγ
    obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hoff
    let rf : Fin (sortedGammas K α).length := ⟨r, by rw [← hlen]; exact hr_lt⟩
    refine ⟨rf, ?_⟩
    have hact : activeAtLambda K α (cycLambda K α (i₀ + (rf : ℤ))) =
        equivClassR K α (reducedPhase K (α n)) :=
      (hord rf).2 _ hγ |>.mp hr_eq.symm
    rw [hact, mem_equivClassR]
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Table 1 comparison bounds: $D \le N \le K N$ and $D \le 2N$, and Algorithm 3 loop steps are
bounded above by the full Algorithm 1 arc count $|\Lambda| = D K \le N K$. -/
theorem alg3DistinctClassCount_le_mul {N K : ℕ} (hK : 1 ≤ K) (α : Fin N → ℝ) :
    (sortedGammas K α).length ≤ K * N :=
  (alg3DistinctClassCount_le K α).trans (Nat.le_mul_of_pos_left N hK)

theorem alg3DistinctClassCount_le_two_mul {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    (sortedGammas K α).length ≤ 2 * N :=
  (alg3DistinctClassCount_le K α).trans (by omega)

theorem alg3LoopSteps_le_sortedLambdas {N K : ℕ} (hK : 1 ≤ K) (h₀ : ℂ) (α : Fin N → ℝ) :
    alg3LoopSteps K h₀ α ≤ (sortedLambdas K α).length ∧ (sortedLambdas K α).length ≤ N * K := by
  have hlen := sortedLambdas_length (by omega : 0 < K) α
  refine ⟨?_, ?_⟩
  · have hstep : alg3LoopSteps K h₀ α ≤ (sortedGammas K α).length := by
      rw [alg3LoopSteps_def]
      split_ifs
      · exact Nat.sub_le _ _
      · exact le_rfl
    exact hstep.trans (by rw [hlen]; exact Nat.le_mul_of_pos_right _ (by omega))
  · rw [hlen]
    exact Nat.mul_le_mul_right K (alg3DistinctClassCount_le K α)

/-! ### 5. Multiuser Multicast Max-Min SNR Extension -/

/-- Received SNR of a single multicast user: $P |\text{gain}|^2 / \sigma^2$. -/
def multicastUserSNR {N : ℕ} (P_tx σsq : ℝ) (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  P_tx * receivedPower h₀ h θ / σsq

theorem multicastUserSNR_def {N : ℕ} (P_tx σsq : ℝ) (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    multicastUserSNR P_tx σsq h₀ h θ = P_tx * receivedPower h₀ h θ / σsq := by
  unfold multicastUserSNR; rfl

/-- Minimum received SNR across $U > 0$ multicast receivers. -/
def multicastMinSNR {U N : ℕ} (hU : 0 < U) (P_tx : ℝ) (σsq : Fin U → ℝ)
    (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hU⟩⟩)
    (fun u ↦ multicastUserSNR P_tx (σsq u) (h₀ u) (h u) θ)

theorem multicastMinSNR_def {U N : ℕ} (hU : 0 < U) (P_tx : ℝ) (σsq : Fin U → ℝ)
    (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) (θ : Fin N → ℝ) :
    multicastMinSNR hU P_tx σsq h₀ h θ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hU⟩⟩)
        (fun u ↦ multicastUserSNR P_tx (σsq u) (h₀ u) (h u) θ) := by
  unfold multicastMinSNR; rfl

lemma multicastMinSNR_le_user {U N : ℕ} (hU : 0 < U) (P_tx : ℝ) (σsq : Fin U → ℝ)
    (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) (θ : Fin N → ℝ) (u : Fin U) :
    multicastMinSNR hU P_tx σsq h₀ h θ ≤ multicastUserSNR P_tx (σsq u) (h₀ u) (h u) θ := by
  rw [multicastMinSNR_def]
  exact Finset.inf'_le _ (Finset.mem_univ u)

lemma le_multicastMinSNR_iff {U N : ℕ} (hU : 0 < U) (P_tx : ℝ) (σsq : Fin U → ℝ)
    (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) (θ : Fin N → ℝ) (r : ℝ) :
    r ≤ multicastMinSNR hU P_tx σsq h₀ h θ ↔
      ∀ u : Fin U, r ≤ multicastUserSNR P_tx (σsq u) (h₀ u) (h u) θ := by
  rw [multicastMinSNR_def, Finset.le_inf'_iff]
  exact ⟨fun h u ↦ h u (Finset.mem_univ u), fun h u _ ↦ h u⟩

lemma multicastMinSNR_nonneg {U N : ℕ} (hU : 0 < U) {P_tx : ℝ} (hPtx : 0 ≤ P_tx)
    {σsq : Fin U → ℝ} (hσ : ∀ u, 0 < σsq u)
    (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) (θ : Fin N → ℝ) :
    0 ≤ multicastMinSNR hU P_tx σsq h₀ h θ :=
  (le_multicastMinSNR_iff hU P_tx σsq h₀ h θ 0).mpr fun u ↦ by
    rw [multicastUserSNR_def]
    exact div_nonneg (mul_nonneg hPtx (receivedPower_nonneg _ _ _)) (hσ u).le

lemma multicastMinSNR_one {N : ℕ} (P_tx : ℝ) (σsq : Fin 1 → ℝ)
    (h₀ : Fin 1 → ℂ) (h : Fin 1 → Fin N → ℂ) (θ : Fin N → ℝ) :
    multicastMinSNR zero_lt_one P_tx σsq h₀ h θ =
      multicastUserSNR P_tx (σsq 0) (h₀ 0) (h 0) θ := by
  rw [multicastMinSNR_def]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun u _ ↦ by rw [Fin.eq_zero u])

/-- Global max-min discrete SNR optimality predicate for a multicast RIS configuration. -/
def IsMulticastOptimal {U N : ℕ} (hU : 0 < U) (K : ℕ) (P_tx : ℝ) (σsq : Fin U → ℝ)
    (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) (k : Fin N → Fin K) : Prop :=
  ∀ k' : Fin N → Fin K,
    multicastMinSNR hU P_tx σsq h₀ h (configPhases K k') ≤
      multicastMinSNR hU P_tx σsq h₀ h (configPhases K k)

theorem isMulticastOptimal_def {U N : ℕ} (hU : 0 < U) (K : ℕ) (P_tx : ℝ) (σsq : Fin U → ℝ)
    (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) (k : Fin N → Fin K) :
    IsMulticastOptimal hU K P_tx σsq h₀ h k =
      (∀ k' : Fin N → Fin K,
        multicastMinSNR hU P_tx σsq h₀ h (configPhases K k') ≤
          multicastMinSNR hU P_tx σsq h₀ h (configPhases K k)) := by
  unfold IsMulticastOptimal; rfl

lemma exists_isMulticastOptimal {U N K : ℕ} (hU : 0 < U) (hK : 0 < K) (P_tx : ℝ)
    (σsq : Fin U → ℝ) (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) :
    ∃ kOpt : Fin N → Fin K, IsMulticastOptimal hU K P_tx σsq h₀ h kOpt := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hne : (Finset.univ : Finset (Fin N → Fin K)).Nonempty := Finset.univ_nonempty
  obtain ⟨kOpt, _, hkOpt⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin N → Fin K))
      (fun k ↦ multicastMinSNR hU P_tx σsq h₀ h (configPhases K k)) hne
  exact ⟨kOpt, fun k' ↦ hkOpt k' (Finset.mem_univ k')⟩

/-- Initial Algorithm 2 direction angle $\alpha_0 - \pi/K$ (or $0$ when $h_0 = 0$). -/
def alg2InitAngle (K : ℕ) (h₀ : ℂ) : ℝ :=
  if h₀ = 0 then 0 else realMod (2 * Real.pi) (Complex.arg h₀) - Real.pi / K

theorem alg2InitAngle_def (K : ℕ) (h₀ : ℂ) :
    alg2InitAngle K h₀ =
      if h₀ = 0 then 0 else realMod (2 * Real.pi) (Complex.arg h₀) - Real.pi / K := by
  unfold alg2InitAngle; rfl

/-- Starting cyclic-window index `i₀` for Algorithm 2's sweep of user `(h₀, h)`. -/
def alg2StartWindow {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (h₀ : ℂ) (h : Fin N → ℂ) : ℤ :=
  Classical.choose (exists_cycLambda_window hK hN (chanPhase h) (alg2InitAngle K h₀)).exists

theorem alg2StartWindow_def {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (h₀ : ℂ) (h : Fin N → ℂ) :
    alg2StartWindow hK hN h₀ h =
      Classical.choose
        (exists_cycLambda_window hK hN (chanPhase h) (alg2InitAngle K h₀)).exists := by
  unfold alg2StartWindow; rfl

private lemma alg2StartWindow_spec {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (h₀ : ℂ)
    (h : Fin N → ℂ) :
    cycLambda K (chanPhase h) (alg2StartWindow hK hN h₀ h - 1) < alg2InitAngle K h₀ ∧
      alg2InitAngle K h₀ ≤ cycLambda K (chanPhase h) (alg2StartWindow hK hN h₀ h) := by
  rw [alg2StartWindow_def]
  exact Classical.choose_spec
    (exists_cycLambda_window hK hN (chanPhase h) (alg2InitAngle K h₀)).exists

/-- The `N + 1` candidate phase configurations visited during Algorithm 2's sweep for user `u`. -/
def multicastUserCandidates {N K : ℕ} (hK : 0 < K) (h₀_u : ℂ) (h_u : Fin N → ℂ)
    (l : Fin (N + 1)) (n : Fin N) : Fin K :=
  leftPhaseIdx K hK (chanPhase h_u n)
    (arcSampleAngle K (chanPhase h_u) (alg2StartWindow hK n.pos h₀_u h_u + (l : ℤ)))

@[simp]
theorem multicastUserCandidates_apply {N K : ℕ} (hK : 0 < K) (h₀_u : ℂ) (h_u : Fin N → ℂ)
    (l : Fin (N + 1)) (n : Fin N) :
    multicastUserCandidates hK h₀_u h_u l n =
      leftPhaseIdx K hK (chanPhase h_u n)
        (arcSampleAngle K (chanPhase h_u) (alg2StartWindow hK n.pos h₀_u h_u + (l : ℤ))) := by
  unfold multicastUserCandidates; rfl

lemma configPhases_multicastUserCandidates {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    (h₀_u : ℂ) (h_u : Fin N → ℂ) (l : Fin (N + 1)) :
    configPhases K (multicastUserCandidates hK h₀_u h_u l) =
      arcPhaseAt K hK (chanPhase h_u)
        (arcSampleAngle K (chanPhase h_u) (alg2StartWindow hK hN h₀_u h_u + (l : ℤ))) := by
  ext n
  rw [configPhases_apply, multicastUserCandidates_apply, arcPhaseAt_apply]

lemma configPhases_multicastUserCandidates_zero {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    (h₀_u : ℂ) (h_u : Fin N → ℂ) :
    configPhases K (multicastUserCandidates hK h₀_u h_u 0) =
      arcPhaseAt K hK (chanPhase h_u) (alg2InitAngle K h₀_u) := by
  have hspec := alg2StartWindow_spec hK hN h₀_u h_u
  rw [configPhases_multicastUserCandidates hK hN, Fin.val_zero, Int.ofNat_zero, add_zero]
  exact (arcPhaseAt_eq_arcSampleAngle hK (chanPhase h_u) _ hspec.1 hspec.2).symm

/-- Multicast extension of Algorithm 2: evaluates all `U * (N + 1)` candidate configurations across
users and selects the one maximizing `multicastMinSNR`. -/
def multicastAlg2Config {U N K : ℕ} (hU : 0 < U) (hK : 0 < K) (P_tx : ℝ)
    (σsq : Fin U → ℝ) (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) : Fin N → Fin K :=
  let S : Finset (Fin U × Fin (N + 1)) := Finset.univ
  have hSne : S.Nonempty := ⟨(⟨0, hU⟩, 0), Finset.mem_univ _⟩
  let best := Classical.choose
    (Finset.exists_max_image S
      (fun p ↦ multicastMinSNR hU P_tx σsq h₀ h
        (configPhases K (multicastUserCandidates hK (h₀ p.1) (h p.1) p.2))) hSne)
  multicastUserCandidates hK (h₀ best.1) (h best.1) best.2

theorem multicastAlg2Config_eq_candidate {U N K : ℕ} (hU : 0 < U) (hK : 0 < K) (P_tx : ℝ)
    (σsq : Fin U → ℝ) (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) :
    ∃ (u : Fin U) (l : Fin (N + 1)),
      multicastAlg2Config hU hK P_tx σsq h₀ h =
        multicastUserCandidates hK (h₀ u) (h u) l := by
  let S : Finset (Fin U × Fin (N + 1)) := Finset.univ
  let hSne : S.Nonempty := ⟨(⟨0, hU⟩, 0), Finset.mem_univ _⟩
  let best := Classical.choose
    (Finset.exists_max_image S
      (fun p ↦ multicastMinSNR hU P_tx σsq h₀ h
        (configPhases K (multicastUserCandidates hK (h₀ p.1) (h p.1) p.2))) hSne)
  exact ⟨best.1, best.2, rfl⟩

/-- `multicastAlg2Config` achieves at least the minimum SNR of every `(u, l)` candidate and is
bounded above by the global max-min optimum. -/
theorem multicastAlg2Config_ge {U N K : ℕ} (hU : 0 < U) (hK : 0 < K) (P_tx : ℝ)
    (σsq : Fin U → ℝ) (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ) :
    (∀ (u : Fin U) (l : Fin (N + 1)),
      multicastMinSNR hU P_tx σsq h₀ h
        (configPhases K (multicastUserCandidates hK (h₀ u) (h u) l)) ≤
      multicastMinSNR hU P_tx σsq h₀ h
        (configPhases K (multicastAlg2Config hU hK P_tx σsq h₀ h))) ∧
    (∃ kOpt : Fin N → Fin K,
      IsMulticastOptimal hU K P_tx σsq h₀ h kOpt ∧
      multicastMinSNR hU P_tx σsq h₀ h
        (configPhases K (multicastAlg2Config hU hK P_tx σsq h₀ h)) ≤
      multicastMinSNR hU P_tx σsq h₀ h (configPhases K kOpt)) := by
  let S : Finset (Fin U × Fin (N + 1)) := Finset.univ
  have hSne : S.Nonempty := ⟨(⟨0, hU⟩, 0), Finset.mem_univ _⟩
  let obj : Fin U × Fin (N + 1) → ℝ := fun p ↦
    multicastMinSNR hU P_tx σsq h₀ h
      (configPhases K (multicastUserCandidates hK (h₀ p.1) (h p.1) p.2))
  have hspec := Classical.choose_spec (Finset.exists_max_image S obj hSne)
  refine ⟨fun u l ↦ ?_, ?_⟩
  · exact hspec.2 (u, l) (Finset.mem_univ _)
  · obtain ⟨kOpt, hkOpt⟩ := exists_isMulticastOptimal hU hK P_tx σsq h₀ h
    exact ⟨kOpt, hkOpt, hkOpt (multicastAlg2Config hU hK P_tx σsq h₀ h)⟩

lemma multicastMinSNR_le_of_isMulticastOptimal {U N K : ℕ} (hU : 0 < U) (hK : 0 < K) (P_tx : ℝ)
    (σsq : Fin U → ℝ) (h₀ : Fin U → ℂ) (h : Fin U → Fin N → ℂ)
    {kOpt : Fin N → Fin K} (hkOpt : IsMulticastOptimal hU K P_tx σsq h₀ h kOpt) :
    multicastMinSNR hU P_tx σsq h₀ h
      (configPhases K (multicastAlg2Config hU hK P_tx σsq h₀ h)) ≤
    multicastMinSNR hU P_tx σsq h₀ h (configPhases K kOpt) :=
  (isMulticastOptimal_def ..).mp hkOpt _

/-- Per-user and total `(user, step, eval_user)` SNR evaluations of the multicast Algorithm 2
extension (`multicastAlg2Config`): `(N + 1) * U` evaluations ($\mathcal{O}(NU)$) per
candidate-generating user and `U ^ 2 * (N + 1)` evaluations ($\mathcal{O}(N U^2)$) in total. -/
theorem multicastAlg2_eval_count (U N : ℕ) :
    (Finset.univ : Finset (Fin (N + 1) × Fin U)).card = (N + 1) * U ∧
      (Finset.univ : Finset (Fin U × Fin (N + 1) × Fin U)).card = U ^ 2 * (N + 1) ∧
      (1 ≤ N → U ^ 2 * (N + 1) ≤ 2 * N * U ^ 2) := by
  refine ⟨?_, ?_, fun hN ↦ ?_⟩
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · have hle : N + 1 ≤ 2 * N := by omega
    nlinarith [Nat.zero_le (U ^ 2)]

end Papers.arxiv_2311_07686
