module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Ciszewski, Jakob Söhl, Ton Leenen,
   Bart van Trigt, Geurt Jongbloed, "Testing for no effect in regression problems: a permutation
   approach", arXiv:2305.02685 (v3), https://arxiv.org/abs/2305.02685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2305_02685.PermutationInvariance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tennis Serve Biomechanics: 24-Channel IMU Time Series, Fourier Features, and VA Index

Formalizes the tennis serve application of Section 3.1 (`main.tex`, lines 389–485, Eq. (7),
Figure 2 in `fig11.jpg`, and Figure 3 in `fig12.jpg`) of Ciszewski, Söhl, Leenen, van Trigt, and
Jongbloed (`arXiv:2305.02685v3`):

- **24-dimensional IMU time-series model (`fig11.jpg`)**: Four body segments (`Fin 4`: trunk
  `0` / `IMU0`, pelvis `1` / `IMU1`, upper arm `2` / `IMU2`, lower arm `3` / `IMU3`) $\times$ two
  triaxial sensors (`Fin 2`: accelerometer, gyroscope) $\times$ three axes
  (`EuclideanSpace ℝ (Fin 3)`), yielding a 24-dimensional sample space `IMUSample`
  (`Module.finrank ℝ IMUSample = 24`) and continuous trajectory Banach space `IMUTimeSeries T` on
  $[0, T]$.
- **Fourier basis feature projection**: Bounded linear operator `imuFourierProjection hT K` mapping
  each 24-channel continuous IMU time series to its DC and $K$-harmonic cosine/sine Fourier
  integral coefficients in `EuclideanSpace ℝ (IMUFeatureIndex K)` of dimension $24(2K + 1)$,
  together with continuity (`continuous_imuFourierProjection`) and Borel measurability
  (`measurable_imuFourierProjection`).
- **Velocity-Accuracy (VA) index**: Formalization `vaIndex` of Eq. (7),
  $$\mathrm{VA\ index} = \frac{(\mathrm{ball\ velocity\ (kph)})^2}{100} \times
  \frac{\mathrm{achieved\ points}}{9},$$
  with nonnegativity, fault-zero characterization, speed/point monotonicity, and upper bound
  $\mathrm{velocity}^2 / 100$.
- **Serve Tennis Test (STT) target zones (`fig12.jpg`)**: Exact geometric partition of the
  $4.12\,\mathrm{m} \times 6.40\,\mathrm{m}$ service box for both Deuce and AD wide serves into
  target zones with discrete point scores $\{0, 1, 3, 6, 9\}$ (lateral strips of width
  $0.38\,\mathrm{m}$ at $0.38, 0.76, 1.14, 1.52\,\mathrm{m}$ and longitudinal depth bands at
  $1.21, 2.42\,\mathrm{m}$ from the net), mirror symmetry between Deuce and AD courts, fault-zero
  characterization, and explicit landing witnesses for all five point tiers.
- **Permutation test bridges**: Connection to `RegressionNullHypothesis`
  (`tennisServe_nullHypothesis_of_indepFun`, `serveVAIndex_nullHypothesis_of_indepFun`) when a
  response is independent of the IMU trajectory, vanishing of the VA-index vector and its total
  sum of squares $\mathrm{TSS}(y) = 0$ on all-fault serve samples
  (`sampleRSquared_serveVAIndex_all_faults`), and strict positivity `0 < TSS(y)` when both a
  fault and a positive-velocity valid serve occur
  (`totalSumSquares_serveVAIndex_pos_of_fault_and_valid`).

## Source correspondence

- `main.tex` (`arXiv:2305.02685v3`, Section 3.1):
  - Figure 2 (`fig11.jpg`): `trunkSegment`, `pelvisSegment`, `upperArmSegment`,
    `lowerArmSegment`, `accelerometerSensor`, `gyroscopeSensor`, `IMUSample`, `finrank_imuSample`,
    `IMUTimeSeries`, `IMUFeatureIndex`, `card_imuFeatureIndex`, `imuFourierProjection`,
    `continuous_imuFourierProjection`, `measurable_imuFourierProjection`.
  - Eq. (7): `vaIndex`, `vaIndex_nonneg`, `vaIndex_zero_points`,
    `vaIndex_nine_points`, `vaIndex_le_sq_div_hundred`, `vaIndex_mono_velocity`,
    `vaIndex_mono_points`.
  - Figure 3 (`fig12.jpg`): `CourtSide`, `serviceBoxWidth`, `serviceBoxLength`,
    `inServiceBox`, `deuceWideServePoints`, `wideServePoints`, `wideServePoints_mem_targets`,
    `wideServePoints_eq_zero_iff`, `wideServePoints_ad_reflect`, `serveVAIndex`,
    `serveVAIndex_eq_zero_of_fault`.
  - Application to permutation testing: `tennisServe_nullHypothesis_of_indepFun`,
    `serveVAIndex_nullHypothesis_of_indepFun`, `sampleRSquared_serveVAIndex_all_faults`,
    `totalSumSquares_serveVAIndex_pos_of_fault_and_valid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_02685

open MeasureTheory ProbabilityTheory Real

/-! ### 1. 24-Dimensional IMU Time Series and Fourier Basis Projection -/

section IMUData

/-- Body-segment index (`Fin 4`) matching `fig11.jpg`: trunk (`0`, `IMU0`), pelvis (`1`,
`IMU1`), upper arm (`2`, `IMU2`), and lower arm (`3`, `IMU3`). -/
@[nolint defsWithUnderscore] def trunkSegment : Fin 4 := 0

/-- Pelvis segment index (`1 : Fin 4`, `IMU1` in `fig11.jpg`). -/
@[nolint defsWithUnderscore] def pelvisSegment : Fin 4 := 1

/-- Upper arm segment index (`2 : Fin 4`, `IMU2` in `fig11.jpg`). -/
@[nolint defsWithUnderscore] def upperArmSegment : Fin 4 := 2

/-- Lower arm segment index (`3 : Fin 4`, `IMU3` in `fig11.jpg`). -/
@[nolint defsWithUnderscore] def lowerArmSegment : Fin 4 := 3

/-- Triaxial sensor index (`Fin 2`): accelerometer (`0`), gyroscope (`1`). -/
@[nolint defsWithUnderscore] def accelerometerSensor : Fin 2 := 0

/-- Gyroscope sensor index (`1 : Fin 2`). -/
@[nolint defsWithUnderscore] def gyroscopeSensor : Fin 2 := 1

/-- Single-instant 24-channel IMU measurement across 4 body segments, 2 triaxial sensors, and 3
spatial axes. -/
@[nolint defsWithUnderscore] abbrev IMUSample : Type :=
  Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin 3)

/-- The instantaneous IMU measurement space is 24-dimensional ($4 \times 2 \times 3 = 24$). -/
theorem finrank_imuSample : Module.finrank ℝ IMUSample = 24 := by
  simp [IMUSample, Module.finrank_pi_fintype]

/-- Continuous IMU time-series trajectory on the compact time interval $[0, T]$. -/
@[nolint defsWithUnderscore] abbrev IMUTimeSeries (T : ℝ) : Type :=
  C(Set.Icc (0 : ℝ) T, IMUSample)

/-- Index type for DC and $K$-harmonic cosine/sine Fourier features across all 24 IMU channels. -/
@[nolint defsWithUnderscore] abbrev IMUFeatureIndex (K : ℕ) : Type :=
  Fin 4 × Fin 2 × Fin 3 × (Unit ⊕ Fin K ⊕ Fin K)

/-- Dimension of the $K$-harmonic Fourier feature vector across all 24 IMU channels:
$24 \cdot (2K + 1)$. -/
theorem card_imuFeatureIndex (K : ℕ) :
    Fintype.card (IMUFeatureIndex K) = 24 * (2 * K + 1) := by
  simp only [IMUFeatureIndex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit]
  ring

private noncomputable def imuChannelEval (T : ℝ) (seg : Fin 4) (sens : Fin 2) (ax : Fin 3)
    (s : IMUTimeSeries T) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc (0 : ℝ) T then (s ⟨t, ht⟩ seg sens) ax else 0

private lemma continuousOn_imuChannelEval {T : ℝ} (seg : Fin 4) (sens : Fin 2)
    (ax : Fin 3) (s : IMUTimeSeries T) :
    ContinuousOn (imuChannelEval T seg sens ax s) (Set.Icc (0 : ℝ) T) := by
  have hcont : Continuous fun p : Set.Icc (0 : ℝ) T ↦ (s p seg sens) ax :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) ax).comp
      ((continuous_apply sens).comp ((continuous_apply seg).comp s.continuous))
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcont.congr fun p ↦ ?_
  simp [imuChannelEval, p.2]

private lemma norm_imuChannelEval_le {T : ℝ} (seg : Fin 4) (sens : Fin 2) (ax : Fin 3)
    (s : IMUTimeSeries T) (t : ℝ) :
    ‖imuChannelEval T seg sens ax s t‖ ≤ ‖s‖ := by
  rw [Real.norm_eq_abs]
  dsimp [imuChannelEval]
  split_ifs with ht
  · have h1 : |(s ⟨t, ht⟩ seg sens) ax| ≤ ‖s ⟨t, ht⟩ seg sens‖ :=
      PiLp.norm_apply_le (s ⟨t, ht⟩ seg sens) ax
    have h2 : ‖s ⟨t, ht⟩ seg sens‖ ≤ ‖s ⟨t, ht⟩ seg‖ :=
      norm_le_pi_norm (s ⟨t, ht⟩ seg) sens
    have h3 : ‖s ⟨t, ht⟩ seg‖ ≤ ‖s ⟨t, ht⟩‖ :=
      norm_le_pi_norm (s ⟨t, ht⟩) seg
    have h4 : ‖s ⟨t, ht⟩‖ ≤ ‖s‖ :=
      ContinuousMap.norm_coe_le_norm s ⟨t, ht⟩
    exact h1.trans (h2.trans (h3.trans h4))
  · simp

private noncomputable def imuFourierModeCLM {T : ℝ} (hT : 0 ≤ T) (seg : Fin 4) (sens : Fin 2)
    (ax : Fin 3) (w : ℝ → ℝ) (hw_cont : Continuous w) (hw_bound : ∀ t, |w t| ≤ 1) :
    IMUTimeSeries T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun s ↦ ∫ t in (0 : ℝ)..T, imuChannelEval T seg sens ax s t * w t
      map_add' := fun s₁ s₂ ↦ by
        have hi₁ : IntervalIntegrable (fun t ↦ imuChannelEval T seg sens ax s₁ t * w t)
            volume 0 T :=
          ((continuousOn_imuChannelEval seg sens ax s₁).mul
            hw_cont.continuousOn).intervalIntegrable_of_Icc hT
        have hi₂ : IntervalIntegrable (fun t ↦ imuChannelEval T seg sens ax s₂ t * w t)
            volume 0 T :=
          ((continuousOn_imuChannelEval seg sens ax s₂).mul
            hw_cont.continuousOn).intervalIntegrable_of_Icc hT
        have heq : (fun t ↦ imuChannelEval T seg sens ax (s₁ + s₂) t * w t) =
            fun t ↦ imuChannelEval T seg sens ax s₁ t * w t +
              imuChannelEval T seg sens ax s₂ t * w t := by
          ext t
          by_cases ht : t ∈ Set.Icc (0 : ℝ) T
          · simp [imuChannelEval, ht, add_mul]
          · simp [imuChannelEval, ht]
        rw [heq, intervalIntegral.integral_add hi₁ hi₂]
      map_smul' := fun c s ↦ by
        have heq : (fun t ↦ imuChannelEval T seg sens ax (c • s) t * w t) =
            fun t ↦ c * (imuChannelEval T seg sens ax s t * w t) := by
          ext t
          by_cases ht : t ∈ Set.Icc (0 : ℝ) T
          · simp [imuChannelEval, ht, mul_assoc]
          · simp [imuChannelEval, ht]
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [heq, intervalIntegral.integral_const_mul] }
    T
    (fun s ↦ by
      have hbound : ∀ t ∈ Set.uIoc 0 T,
          ‖imuChannelEval T seg sens ax s t * w t‖ ≤ ‖s‖ := fun t _ ↦ by
        rw [norm_mul, Real.norm_eq_abs (w t)]
        calc ‖imuChannelEval T seg sens ax s t‖ * |w t|
            ≤ ‖s‖ * 1 := mul_le_mul (norm_imuChannelEval_le seg sens ax s t) (hw_bound t)
              (abs_nonneg _) (norm_nonneg s)
          _ = ‖s‖ := mul_one _
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simpa [sub_zero, abs_of_nonneg hT, mul_comm] using hint)

/-- Continuous linear Fourier feature extraction mapping a 24-channel continuous IMU time series
on $[0, T]$ ($0 \le T$) to its DC integral and $K$-harmonic cosine and sine coefficients in
`EuclideanSpace ℝ (IMUFeatureIndex K)`. -/
@[nolint defsWithUnderscore]
noncomputable def imuFourierProjection {T : ℝ} (hT : 0 ≤ T) (K : ℕ) :
    IMUTimeSeries T →L[ℝ] EuclideanSpace ℝ (IMUFeatureIndex K) :=
  (EuclideanSpace.equiv (IMUFeatureIndex K) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun idx ↦ match idx with
      | (seg, sens, ax, Sum.inl ()) =>
        imuFourierModeCLM hT seg sens ax (fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num)
      | (seg, sens, ax, Sum.inr (Sum.inl k)) =>
        imuFourierModeCLM hT seg sens ax
          (fun t ↦ Real.cos (2 * π * ((k : ℕ) + 1) * t / T))
          (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _)
      | (seg, sens, ax, Sum.inr (Sum.inr k)) =>
        imuFourierModeCLM hT seg sens ax
          (fun t ↦ Real.sin (2 * π * ((k : ℕ) + 1) * t / T))
          (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _))

/-- Continuity of the Fourier feature map `imuFourierProjection` on continuous IMU time
series. -/
theorem continuous_imuFourierProjection {T : ℝ} (hT : 0 ≤ T) (K : ℕ) :
    Continuous (imuFourierProjection hT K) :=
  (imuFourierProjection hT K).continuous

/-- Borel measurability of the Fourier feature map `imuFourierProjection` on continuous IMU
time series. -/
theorem measurable_imuFourierProjection {T : ℝ} (hT : 0 ≤ T) (K : ℕ) :
    Measurable (imuFourierProjection hT K) :=
  (continuous_imuFourierProjection hT K).measurable

end IMUData

/-! ### 2. Velocity-Accuracy (VA) Index and Serve Tennis Test (STT) Target Zones -/

section TennisServeScoring

/-- Velocity-Accuracy (VA) index for a single tennis serve:
$$\mathrm{VA\ index} = \frac{(\mathrm{ball\ velocity\ (kph)})^2}{100} \times
\frac{\mathrm{achieved\ points}}{9}.$$ -/
@[expose, nolint defsWithUnderscore] noncomputable def vaIndex (velocityKph points : ℝ) : ℝ :=
  (velocityKph ^ 2 / 100) * (points / 9)

lemma vaIndex_def (velocityKph points : ℝ) :
    vaIndex velocityKph points = (velocityKph ^ 2 / 100) * (points / 9) :=
  rfl

/-- Nonnegativity of `vaIndex` whenever achieved points are nonnegative. -/
theorem vaIndex_nonneg (velocityKph : ℝ) {points : ℝ} (hp : 0 ≤ points) :
    0 ≤ vaIndex velocityKph points := by
  rw [vaIndex_def]
  positivity

/-- Any serve scoring zero accuracy points (a fault) has `vaIndex = 0`. -/
@[simp, grind =]
theorem vaIndex_zero_points (velocityKph : ℝ) :
    vaIndex velocityKph 0 = 0 := by
  simp [vaIndex_def]

/-- Hitting the 9-point center target zone yields `vaIndex = velocityKph ^ 2 / 100`. -/
@[simp, grind =]
theorem vaIndex_nine_points (velocityKph : ℝ) :
    vaIndex velocityKph 9 = velocityKph ^ 2 / 100 := by
  rw [vaIndex_def]
  ring

/-- For achieved points at most $9$, `vaIndex` is bounded above by `velocityKph ^ 2 / 100`. -/
theorem vaIndex_le_sq_div_hundred (velocityKph : ℝ) {points : ℝ} (hp : points ≤ 9) :
    vaIndex velocityKph points ≤ velocityKph ^ 2 / 100 := by
  rw [vaIndex_def]
  have hp1 : points / 9 ≤ 1 := (div_le_one (by norm_num)).2 hp
  have hv : 0 ≤ velocityKph ^ 2 / 100 := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp1 hv

/-- Monotonicity of `vaIndex` with respect to nonnegative ball velocity. -/
theorem vaIndex_mono_velocity {v₁ v₂ points : ℝ} (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂)
    (hp : 0 ≤ points) :
    vaIndex v₁ points ≤ vaIndex v₂ points := by
  rw [vaIndex_def, vaIndex_def]
  gcongr

/-- Monotonicity of `vaIndex` with respect to achieved accuracy points. -/
theorem vaIndex_mono_points (velocityKph : ℝ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    vaIndex velocityKph p₁ ≤ vaIndex velocityKph p₂ := by
  rw [vaIndex_def, vaIndex_def]
  have hv : 0 ≤ velocityKph ^ 2 / 100 := by positivity
  gcongr

/-- Court side (`deuce` or `ad`) for the Serve Tennis Test (STT) wide-serve target diagram
(`fig12.jpg`). -/
inductive CourtSide : Type
  | deuce
  | ad
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqCourtSide

/-- Width of a standard singles service box in meters ($4.12\,\mathrm{m}$, `fig12.jpg`). -/
@[expose, nolint defsWithUnderscore] noncomputable def serviceBoxWidth : ℝ := 412 / 100

/-- Length of a standard service box from the net to the service line in meters
($6.40\,\mathrm{m}$, `fig12.jpg`). -/
@[expose, nolint defsWithUnderscore] noncomputable def serviceBoxLength : ℝ := 640 / 100

/-- Predicate asserting that a landing coordinate $(x, y) \in \mathbb{R}^2$ lies inside the valid
$[0, 4.12] \times [0, 6.40]$ service box (where $x$ is measured laterally from the left edge of
the box and $y$ longitudinally from the net). -/
@[expose, nolint defsWithUnderscore] def inServiceBox (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ serviceBoxWidth ∧ 0 ≤ p.2 ∧ p.2 ≤ serviceBoxLength

@[nolint defsWithUnderscore]
noncomputable instance instDecidableInServiceBox (p : ℝ × ℝ) : Decidable (inServiceBox p) :=
  inferInstanceAs (Decidable (0 ≤ p.1 ∧ p.1 ≤ serviceBoxWidth ∧ 0 ≤ p.2 ∧ p.2 ≤ serviceBoxLength))

lemma inServiceBox_def (p : ℝ × ℝ) :
    inServiceBox p = (0 ≤ p.1 ∧ p.1 ≤ serviceBoxWidth ∧ 0 ≤ p.2 ∧ p.2 ≤ serviceBoxLength) :=
  rfl

/-- Serve Tennis Test (STT) wide-serve target point assignment on the Deuce court (`fig12.jpg`,
left diagram), assigning $9, 6, 3, 1$ points inside the $4.12 \times 6.40\,\mathrm{m}$ service box
and $0$ points for faults outside the box. -/
@[expose, nolint defsWithUnderscore] noncomputable def deuceWideServePoints (p : ℝ × ℝ) : ℕ :=
  if ¬ inServiceBox p then 0
  else if p.2 ≤ 121 / 100 then
    if p.1 ≤ 76 / 100 then 6
    else if p.1 ≤ 152 / 100 then 3
    else 1
  else if p.2 ≤ 242 / 100 then
    if p.1 ≤ 38 / 100 then 9
    else if p.1 ≤ 76 / 100 then 6
    else if p.1 ≤ 114 / 100 then 3
    else 1
  else 1

/-- Serve Tennis Test (STT) wide-serve point assignment for both Deuce and AD courts
(`fig12.jpg`), where the AD court target zones are the lateral mirror image
$x \mapsto 4.12 - x$ of the Deuce court zones. -/
@[expose, nolint defsWithUnderscore]
noncomputable def wideServePoints (side : CourtSide) (p : ℝ × ℝ) : ℕ :=
  match side with
  | CourtSide.deuce => deuceWideServePoints p
  | CourtSide.ad => deuceWideServePoints (serviceBoxWidth - p.1, p.2)

lemma wideServePoints_deuce (p : ℝ × ℝ) :
    wideServePoints CourtSide.deuce p = deuceWideServePoints p :=
  rfl

lemma wideServePoints_ad (p : ℝ × ℝ) :
    wideServePoints CourtSide.ad p = deuceWideServePoints (serviceBoxWidth - p.1, p.2) :=
  rfl

/-- Exact mirror symmetry between the AD and Deuce court wide-serve target zones (`fig12.jpg`). -/
theorem wideServePoints_ad_reflect (x y : ℝ) :
    wideServePoints CourtSide.ad (x, y) =
      wideServePoints CourtSide.deuce (serviceBoxWidth - x, y) :=
  rfl

/-- Mirror symmetry from Deuce to AD court wide-serve target zones (`fig12.jpg`). -/
theorem wideServePoints_deuce_reflect (x y : ℝ) :
    wideServePoints CourtSide.deuce (x, y) =
      wideServePoints CourtSide.ad (serviceBoxWidth - x, y) := by
  rw [wideServePoints_ad, wideServePoints_deuce, sub_sub_cancel]

private lemma deuceWideServePoints_mem_targets (p : ℝ × ℝ) :
    deuceWideServePoints p = 0 ∨ deuceWideServePoints p = 1 ∨ deuceWideServePoints p = 3 ∨
      deuceWideServePoints p = 6 ∨ deuceWideServePoints p = 9 := by
  unfold deuceWideServePoints
  split_ifs <;> simp

/-- Every serve receives discrete accuracy points in $\{0, 1, 3, 6, 9\}$ (`fig12.jpg`). -/
theorem wideServePoints_mem_targets (side : CourtSide) (p : ℝ × ℝ) :
    wideServePoints side p = 0 ∨ wideServePoints side p = 1 ∨ wideServePoints side p = 3 ∨
      wideServePoints side p = 6 ∨ wideServePoints side p = 9 := by
  cases side
  · exact deuceWideServePoints_mem_targets p
  · exact deuceWideServePoints_mem_targets (serviceBoxWidth - p.1, p.2)

/-- Maximum possible accuracy score in the Serve Tennis Test is $9$ points. -/
theorem wideServePoints_le_nine (side : CourtSide) (p : ℝ × ℝ) :
    wideServePoints side p ≤ 9 := by
  rcases wideServePoints_mem_targets side p with h | h | h | h | h <;> omega

private lemma inServiceBox_reflect_iff (x y : ℝ) :
    inServiceBox (serviceBoxWidth - x, y) ↔ inServiceBox (x, y) := by
  simp only [inServiceBox_def]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩

private lemma deuceWideServePoints_eq_zero_iff (p : ℝ × ℝ) :
    deuceWideServePoints p = 0 ↔ ¬ inServiceBox p := by
  unfold deuceWideServePoints
  split_ifs <;> simp [*]

/-- A serve scores $0$ accuracy points if and only if it lands outside the valid service box
(a fault). -/
theorem wideServePoints_eq_zero_iff (side : CourtSide) (p : ℝ × ℝ) :
    wideServePoints side p = 0 ↔ ¬ inServiceBox p := by
  cases side with
  | deuce => exact deuceWideServePoints_eq_zero_iff p
  | ad =>
    rw [wideServePoints_ad, deuceWideServePoints_eq_zero_iff, ← Prod.eta p,
      inServiceBox_reflect_iff]

/-- A serve scores strictly positive accuracy points if and only if it lands inside the valid
service box. -/
theorem wideServePoints_pos_iff (side : CourtSide) (p : ℝ × ℝ) :
    0 < wideServePoints side p ↔ inServiceBox p := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wideServePoints_eq_zero_iff, not_not]

/-- Characterization of the 9-point bullseye target zone on the Deuce court:
$0 \le x \le 0.38$ and $1.21 < y \le 2.42$. -/
theorem deuceWideServePoints_eq_nine_iff (x y : ℝ) :
    deuceWideServePoints (x, y) = 9 ↔
      0 ≤ x ∧ x ≤ 38 / 100 ∧ 121 / 100 < y ∧ y ≤ 242 / 100 := by
  unfold deuceWideServePoints
  simp only [inServiceBox_def, serviceBoxWidth, serviceBoxLength]
  split_ifs with hbox hy1 hx1 hx2 hy2 hx3
  all_goals
    constructor
    · intro h
      first
      | exact False.elim (by omega)
      | exact ⟨hbox.1, hx3, lt_of_not_ge hy1, hy2⟩
    · rintro ⟨hx0, hxle, hylt, hyle⟩
      first
      | rfl
      | exact False.elim (hbox ⟨hx0, by linarith, by linarith, by linarith⟩)
      | exact False.elim (by linarith)

/-- Characterization of the 9-point bullseye target zone on the AD court:
$3.74 \le x \le 4.12$ and $1.21 < y \le 2.42$. -/
theorem adWideServePoints_eq_nine_iff (x y : ℝ) :
    wideServePoints CourtSide.ad (x, y) = 9 ↔
      374 / 100 ≤ x ∧ x ≤ 412 / 100 ∧ 121 / 100 < y ∧ y ≤ 242 / 100 := by
  rw [wideServePoints_ad, deuceWideServePoints_eq_nine_iff]
  simp only [serviceBoxWidth]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩

/-- Non-vacuity witnesses showing all five discrete point tiers $\{0, 1, 3, 6, 9\}$ of `fig12.jpg`
are realized on the Deuce court. -/
theorem exists_deuceWideServePoints_tiers :
    deuceWideServePoints (-1, 1) = 0 ∧
    deuceWideServePoints (3, 4) = 1 ∧
    deuceWideServePoints (1, 1) = 3 ∧
    deuceWideServePoints (1 / 2, 1) = 6 ∧
    deuceWideServePoints (1 / 5, 2) = 9 := by
  unfold deuceWideServePoints
  simp only [inServiceBox_def, serviceBoxWidth, serviceBoxLength]
  norm_num

/-- Composite Velocity-Accuracy index for a tennis serve at speed `velocityKph` landing at court
coordinates `landing` on court side `side`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def serveVAIndex (side : CourtSide) (velocityKph : ℝ) (landing : ℝ × ℝ) : ℝ :=
  vaIndex velocityKph (wideServePoints side landing)

lemma serveVAIndex_def (side : CourtSide) (velocityKph : ℝ) (landing : ℝ × ℝ) :
    serveVAIndex side velocityKph landing = vaIndex velocityKph (wideServePoints side landing) :=
  rfl

/-- Nonnegativity of `serveVAIndex`. -/
theorem serveVAIndex_nonneg (side : CourtSide) (velocityKph : ℝ) (landing : ℝ × ℝ) :
    0 ≤ serveVAIndex side velocityKph landing :=
  vaIndex_nonneg velocityKph (Nat.cast_nonneg _)

/-- Any fault serve (landing outside the valid service box) has `serveVAIndex = 0`. -/
theorem serveVAIndex_eq_zero_of_fault (side : CourtSide) (velocityKph : ℝ) {landing : ℝ × ℝ}
    (hfault : ¬ inServiceBox landing) :
    serveVAIndex side velocityKph landing = 0 := by
  rw [serveVAIndex_def, (wideServePoints_eq_zero_iff side landing).mpr hfault, Nat.cast_zero,
    vaIndex_zero_points]

/-- Sharp upper bound `serveVAIndex ≤ velocityKph ^ 2 / 100`. -/
theorem serveVAIndex_le_sq_div_hundred (side : CourtSide) (velocityKph : ℝ) (landing : ℝ × ℝ) :
    serveVAIndex side velocityKph landing ≤ velocityKph ^ 2 / 100 :=
  vaIndex_le_sq_div_hundred velocityKph (by exact_mod_cast wideServePoints_le_nine side landing)

end TennisServeScoring

/-! ### 3. Bridges to Regression Null Hypothesis and Sample $R^2$ -/

section PermutationFrameworkBridges

/-- If a serve response `Y` (such as ball speed or `serveVAIndex`) is independent of the continuous
IMU time-series trajectory `S`, then `RegressionNullHypothesis` holds for the $K$-harmonic
Fourier feature vector `imuFourierProjection hT K (S ω)` across every measurable predictor class
`ℱ` on `EuclideanSpace ℝ (IMUFeatureIndex K)`. -/
theorem tennisServe_nullHypothesis_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) (K : ℕ)
    {ℱ : Set (EuclideanSpace ℝ (IMUFeatureIndex K) → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f)
    {S : Ω → IMUTimeSeries T} {Y : Ω → ℝ} {μ : Measure Ω}
    (hYS : IndepFun Y S μ) :
    RegressionNullHypothesis ℱ (fun ω ↦ imuFourierProjection hT K (S ω)) Y μ :=
  RegressionNullHypothesis.of_indepFun hℱ
    (hYS.comp measurable_id (measurable_imuFourierProjection hT K))

/-- Specialization of `tennisServe_nullHypothesis_of_indepFun` to the Velocity-Accuracy index
response `Y ω = serveVAIndex (side ω) (velocityKph ω) (landing ω)`: whenever this VA-index
response is independent of the continuous IMU trajectory `S`, `RegressionNullHypothesis` holds for
the Fourier features of `S` under every measurable predictor class `ℱ`. -/
theorem serveVAIndex_nullHypothesis_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) (K : ℕ)
    {ℱ : Set (EuclideanSpace ℝ (IMUFeatureIndex K) → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f)
    {S : Ω → IMUTimeSeries T}
    {side : Ω → CourtSide} {velocityKph : Ω → ℝ} {landing : Ω → ℝ × ℝ}
    {μ : Measure Ω}
    (hVAS : IndepFun (fun ω ↦ serveVAIndex (side ω) (velocityKph ω) (landing ω)) S μ) :
    RegressionNullHypothesis ℱ (fun ω ↦ imuFourierProjection hT K (S ω))
      (fun ω ↦ serveVAIndex (side ω) (velocityKph ω) (landing ω)) μ :=
  tennisServe_nullHypothesis_of_indepFun hT K hℱ hVAS

/-- When every serve in an $n$-serve sample is a fault (`∀ i, ¬ inServiceBox (landing i)`), the
VA-index response vector vanishes identically (`serveVAIndex = 0`) and its total sum of squares
vanishes ($\mathrm{TSS}(y) = 0$), so the denominator of $R^2$ in Eq. (5) vanishes and $R^2$ lies
outside its nondegenerate domain $0 < \mathrm{TSS}(y)$. -/
theorem sampleRSquared_serveVAIndex_all_faults {n : ℕ}
    (side : Fin n → CourtSide) (velocityKph : Fin n → ℝ) (landing : Fin n → ℝ × ℝ)
    (hfaults : ∀ i : Fin n, ¬ inServiceBox (landing i)) :
    (fun i ↦ serveVAIndex (side i) (velocityKph i) (landing i)) = 0 ∧
      Statistics.totalSumSquares (fun i ↦ serveVAIndex (side i) (velocityKph i) (landing i)) =
        0 := by
  have hy : (fun i ↦ serveVAIndex (side i) (velocityKph i) (landing i)) = 0 := by
    ext i
    exact serveVAIndex_eq_zero_of_fault (side i) (velocityKph i) (hfaults i)
  refine ⟨hy, ?_⟩
  rw [hy]
  exact Statistics.totalSumSquares_const 0

/-- Whenever an $n$-serve sample contains both a fault (`¬ inServiceBox (landing i₀)`) and a
valid serve with nonzero ball velocity (`inServiceBox (landing i₁)` and `velocityKph i₁ ≠ 0`),
the VA-index response vector has strictly positive total sum of squares `0 < TSS(y)`, placing
`sampleRSquared` in its nondegenerate domain. -/
theorem totalSumSquares_serveVAIndex_pos_of_fault_and_valid {n : ℕ}
    (side : Fin n → CourtSide) (velocityKph : Fin n → ℝ) (landing : Fin n → ℝ × ℝ)
    {i₀ i₁ : Fin n} (hfault : ¬ inServiceBox (landing i₀))
    (hvalid : inServiceBox (landing i₁)) (hvel : velocityKph i₁ ≠ 0) :
    0 < Statistics.totalSumSquares
      (fun i ↦ serveVAIndex (side i) (velocityKph i) (landing i)) := by
  refine Statistics.totalSumSquares_pos_of_ne (s := i₀) (t := i₁) ?_
  rw [serveVAIndex_eq_zero_of_fault (side i₀) (velocityKph i₀) hfault]
  have hpts : (0 : ℝ) < (wideServePoints (side i₁) (landing i₁) : ℝ) := by
    exact_mod_cast (wideServePoints_pos_iff (side i₁) (landing i₁)).2 hvalid
  have hva : 0 < serveVAIndex (side i₁) (velocityKph i₁) (landing i₁) := by
    rw [serveVAIndex_def, vaIndex_def]
    exact mul_pos (div_pos (sq_pos_of_ne_zero hvel) (by norm_num)) (div_pos hpts (by norm_num))
  exact hva.ne

end PermutationFrameworkBridges

end Papers.arxiv_2305_02685
