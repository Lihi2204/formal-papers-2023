module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Model Definitions for Altitude-Loss Optimal Gliding (`arXiv:2304.06499v1`)

This module formalizes the aircraft aerodynamic parameters, wind frame decomposition,
glide-slope and speed-to-fly expressions, and continuous-time trajectory optimization
problem from Section II and Appendix A of Segal, Bar-Gill, and Shimkin
(`arXiv:2304.06499v1`).
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory

/-- Aerodynamic and flight-envelope parameters of a thrustless gliding aircraft
(Section II.C and Appendix A, `arXiv:2304.06499v1`). -/
structure AircraftParams where
  /-- Constant air density `ρ > 0`. -/
  ρ : ℝ
  /-- Aerodynamic wing surface area `S > 0`. -/
  S : ℝ
  /-- Zero-lift (profile) drag coefficient `C_{D0} > 0`. -/
  C_D0 : ℝ
  /-- Maximum lift coefficient `C_{Lmax} > 0`. -/
  C_Lmax : ℝ
  /-- Induced drag coefficient `K > 0`. -/
  K : ℝ
  /-- Aircraft mass `m > 0`. -/
  m : ℝ
  /-- Gravitational acceleration `g > 0`. -/
  g : ℝ
  /-- Maximum permissible true airspeed `V_{max} > 0`. -/
  V_max : ℝ
  hρ : 0 < ρ
  hS : 0 < S
  hC_D0 : 0 < C_D0
  hC_Lmax : 0 < C_Lmax
  hK : 0 < K
  hm : 0 < m
  hg : 0 < g
  hV_max : 0 < V_max
  /-- Level-flight stall speed does not exceed maximum airspeed (`V_{stall}(1) ≤ V_{max}`). -/
  hStall_le : Real.sqrt (2 * m * g / (ρ * S * C_Lmax)) ≤ V_max

/-- Load factor under the small flight-path-angle approximation `n(φ) = 1 / cos(φ)`
(Section II.C and Appendix A, Eq. `eq:LoadFactorVsPhi`). -/
noncomputable def loadFactor (φ : ℝ) : ℝ :=
  (Real.cos φ)⁻¹

lemma loadFactor_def (φ : ℝ) : loadFactor φ = (Real.cos φ)⁻¹ := by rfl

@[simp]
lemma loadFactor_zero : loadFactor 0 = 1 := by
  simp [loadFactor]

lemma loadFactor_pos {φ : ℝ} (hcos : 0 < Real.cos φ) : 0 < loadFactor φ :=
  inv_pos.mpr hcos

/-- Exact load factor `n(φ, γ) = cos(γ) / cos(φ)` from `γ̇ = 0`
(Appendix A, Eq. `eq:LoadFactorVsPhi`). -/
noncomputable def loadFactorFull (φ γ : ℝ) : ℝ :=
  Real.cos γ / Real.cos φ

lemma loadFactorFull_def (φ γ : ℝ) : loadFactorFull φ γ = Real.cos γ / Real.cos φ := by rfl

@[simp]
lemma loadFactorFull_zero_gamma (φ : ℝ) : loadFactorFull φ 0 = loadFactor φ := by
  simp [loadFactorFull, loadFactor, one_div]

/-- Sink-rate constant `K_{SR} = ρ S C_{D0} / (2 m g)` (Section II.C and Appendix A). -/
noncomputable def AircraftParams.kSR (p : AircraftParams) : ℝ :=
  p.ρ * p.S * p.C_D0 / (2 * p.m * p.g)

lemma AircraftParams.kSR_def (p : AircraftParams) :
    p.kSR = p.ρ * p.S * p.C_D0 / (2 * p.m * p.g) := by rfl

lemma AircraftParams.kSR_pos (p : AircraftParams) : 0 < p.kSR := by
  unfold AircraftParams.kSR
  positivity [p.hρ, p.hS, p.hC_D0, p.hm, p.hg]

/-- Optimal max-range glide velocity in still air
`V_0 = sqrt((2 m g / (ρ S)) * sqrt(K / C_{D0}))`
(Appendix A, Eq. `eq:OptimalVelocityinStillAir`). -/
noncomputable def AircraftParams.vZero (p : AircraftParams) : ℝ :=
  Real.sqrt (2 * p.m * p.g / (p.ρ * p.S) * Real.sqrt (p.K / p.C_D0))

lemma AircraftParams.vZero_def (p : AircraftParams) :
    p.vZero = Real.sqrt (2 * p.m * p.g / (p.ρ * p.S) * Real.sqrt (p.K / p.C_D0)) := by rfl

lemma AircraftParams.vZero_pos (p : AircraftParams) : 0 < p.vZero := by
  unfold AircraftParams.vZero
  have h1 : 0 < Real.sqrt (p.K / p.C_D0) := Real.sqrt_pos.mpr (div_pos p.hK p.hC_D0)
  have h2 : 0 < 2 * p.m * p.g / (p.ρ * p.S) := by
    positivity [p.hm, p.hg, p.hρ, p.hS]
  exact Real.sqrt_pos.mpr (mul_pos h2 h1)

lemma AircraftParams.vZero_pow_four (p : AircraftParams) :
    p.vZero ^ 4 = (2 * p.m * p.g / (p.ρ * p.S)) ^ 2 * (p.K / p.C_D0) := by
  have h1 : 0 ≤ Real.sqrt (p.K / p.C_D0) := Real.sqrt_nonneg _
  have h2 : 0 ≤ 2 * p.m * p.g / (p.ρ * p.S) := by
    positivity [p.hm, p.hg, p.hρ, p.hS]
  have h3 : 0 ≤ p.K / p.C_D0 := le_of_lt (div_pos p.hK p.hC_D0)
  have hsq : p.vZero ^ 2 = 2 * p.m * p.g / (p.ρ * p.S) * Real.sqrt (p.K / p.C_D0) := by
    unfold AircraftParams.vZero
    exact Real.sq_sqrt (mul_nonneg h2 h1)
  calc
    p.vZero ^ 4 = (p.vZero ^ 2) ^ 2 := by ring
    _ = (2 * p.m * p.g / (p.ρ * p.S) * Real.sqrt (p.K / p.C_D0)) ^ 2 := by rw [hsq]
    _ = (2 * p.m * p.g / (p.ρ * p.S)) ^ 2 * (Real.sqrt (p.K / p.C_D0)) ^ 2 := by ring
    _ = (2 * p.m * p.g / (p.ρ * p.S)) ^ 2 * (p.K / p.C_D0) := by rw [Real.sq_sqrt h3]

lemma AircraftParams.kSR_mul_vZero_pow_four (p : AircraftParams) :
    p.kSR * p.vZero ^ 4 = 2 * p.K * p.m * p.g / (p.ρ * p.S) := by
  rw [p.vZero_pow_four, p.kSR_def]
  have hρ : p.ρ ≠ 0 := ne_of_gt p.hρ
  have hS : p.S ≠ 0 := ne_of_gt p.hS
  have hCD : p.C_D0 ≠ 0 := ne_of_gt p.hC_D0
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hg : p.g ≠ 0 := ne_of_gt p.hg
  field_simp

/-- Stall speed `V_{stall}(n) = sqrt((2 m g / (ρ S C_{Lmax})) * n)` as a function of
load factor `n` (Section II.C and Appendix A, Eq. `eq:VstallEq`). -/
noncomputable def AircraftParams.vStall (p : AircraftParams) (n : ℝ) : ℝ :=
  Real.sqrt (2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax) * n)

lemma AircraftParams.vStall_def (p : AircraftParams) (n : ℝ) :
    p.vStall n = Real.sqrt (2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax) * n) := by rfl

lemma AircraftParams.vStall_pos (p : AircraftParams) {n : ℝ} (hn : 0 < n) :
    0 < p.vStall n := by
  unfold AircraftParams.vStall
  have hbase : 0 < 2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax) := by
    positivity [p.hm, p.hg, p.hρ, p.hS, p.hC_Lmax]
  exact Real.sqrt_pos.mpr (mul_pos hbase hn)

lemma AircraftParams.vStall_one_pos (p : AircraftParams) : 0 < p.vStall 1 :=
  p.vStall_pos zero_lt_one

lemma AircraftParams.vStall_one_le_vMax (p : AircraftParams) : p.vStall 1 ≤ p.V_max := by
  simpa [AircraftParams.vStall] using p.hStall_le

/-- Sink-rate function `f_0(V, φ) = K_{SR} * ((V^4 + n(φ)^2 * V_0^4) / V)`
(Section II.C and Appendix A, Eq. `eq:ImprovedSinkrateEquation`). -/
noncomputable def AircraftParams.sinkRate (p : AircraftParams) (V φ : ℝ) : ℝ :=
  p.kSR * ((V ^ 4 + loadFactor φ ^ 2 * p.vZero ^ 4) / V)

lemma AircraftParams.sinkRate_def (p : AircraftParams) (V φ : ℝ) :
    p.sinkRate V φ = p.kSR * ((V ^ 4 + loadFactor φ ^ 2 * p.vZero ^ 4) / V) := by rfl

@[simp]
lemma AircraftParams.sinkRate_zero_bank (p : AircraftParams) (V : ℝ) :
    p.sinkRate V 0 = p.kSR * ((V ^ 4 + p.vZero ^ 4) / V) := by
  simp [AircraftParams.sinkRate]

lemma AircraftParams.sinkRate_pos (p : AircraftParams) {V : ℝ} (hV : 0 < V) (φ : ℝ) :
    0 < p.sinkRate V φ := by
  rw [p.sinkRate_def]
  have hk : 0 < p.kSR := p.kSR_pos
  have hnum : 0 < V ^ 4 + loadFactor φ ^ 2 * p.vZero ^ 4 := by
    have hV4 : 0 < V ^ 4 := pow_pos hV 4
    have h2 : 0 ≤ loadFactor φ ^ 2 * p.vZero ^ 4 := by positivity
    linarith
  exact mul_pos hk (div_pos hnum hV)

lemma AircraftParams.sinkRate_eq_basicSinkRate (p : AircraftParams) {V : ℝ} (hV : V ≠ 0)
    (φ : ℝ) :
    p.sinkRate V φ =
      p.ρ * p.S * p.C_D0 / (2 * p.m * p.g) * V ^ 3 +
      2 * p.K * p.m * p.g / (p.ρ * p.S) * (loadFactor φ ^ 2 / V) := by
  rw [p.sinkRate_def]
  have hkv := p.kSR_mul_vZero_pow_four
  calc
    p.kSR * ((V ^ 4 + loadFactor φ ^ 2 * p.vZero ^ 4) / V)
        = p.kSR * V ^ 3 + (p.kSR * p.vZero ^ 4) * (loadFactor φ ^ 2 / V) := by
            field_simp
    _ = p.ρ * p.S * p.C_D0 / (2 * p.m * p.g) * V ^ 3 +
        2 * p.K * p.m * p.g / (p.ρ * p.S) * (loadFactor φ ^ 2 / V) := by
            rw [hkv, p.kSR_def]

/-- Minimum-sink airspeed `V_{ms} = V_0 / 3^{1/4}` where `f_0(V, 0)` attains its unconstrained
minimum on `(0, ∞)`. -/
noncomputable def AircraftParams.minSinkSpeed (p : AircraftParams) : ℝ :=
  p.vZero / (3 : ℝ) ^ ((1 : ℝ) / 4)

lemma AircraftParams.minSinkSpeed_def (p : AircraftParams) :
    p.minSinkSpeed = p.vZero / (3 : ℝ) ^ ((1 : ℝ) / 4) := by rfl

lemma AircraftParams.minSinkSpeed_pos (p : AircraftParams) : 0 < p.minSinkSpeed :=
  div_pos p.vZero_pos (Real.rpow_pos_of_pos (by norm_num) _)

lemma AircraftParams.minSinkSpeed_pow_four (p : AircraftParams) :
    3 * p.minSinkSpeed ^ 4 = p.vZero ^ 4 := by
  rw [p.minSinkSpeed_def, div_pow]
  have h3 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [h3]
  ring

/-- Unit horizontal heading vector `(cos ψ, sin ψ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def headingVec (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos ψ, Real.sin ψ]

@[simp]
lemma headingVec_zero (ψ : ℝ) : headingVec ψ 0 = Real.cos ψ := by rfl

@[simp]
lemma headingVec_one (ψ : ℝ) : headingVec ψ 1 = Real.sin ψ := by rfl

@[simp]
lemma norm_headingVec (ψ : ℝ) : ‖headingVec ψ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Four-quadrant ground heading `ψ_g = arctan2(v_Y, v_X)` (Section II.A, Eq. `eq:HeadingSlopeEq`),
using the canonical `Real.arctan2` from `PaperLib.Geometry.Euclidean.AnnularSector`. -/
noncomputable def groundHeading (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan2 (v 1) (v 0)

lemma groundHeading_def (v : EuclideanSpace ℝ (Fin 2)) :
    groundHeading v = Real.arctan2 (v 1) (v 0) := by rfl

lemma cos_groundHeading {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Real.cos (groundHeading v) = v 0 / ‖v‖ := by
  have hnorm : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hz : ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    · have := congr_arg Complex.re h0
      simpa using this
    · have := congr_arg Complex.im h0
      simpa using this
  have hcnorm : ‖(v 0 : ℂ) + (v 1 : ℂ) * Complex.I‖ = ‖v‖ := by
    rw [hnorm, Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
  rw [groundHeading_def, Real.arctan2_def, Complex.cos_arg hz, hcnorm]
  simp

lemma sin_groundHeading (v : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (groundHeading v) = v 1 / ‖v‖ := by
  have hnorm : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hcnorm : ‖(v 0 : ℂ) + (v 1 : ℂ) * Complex.I‖ = ‖v‖ := by
    rw [hnorm, Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
  rw [groundHeading_def, Real.arctan2_def, Complex.sin_arg, hcnorm]
  simp

/-- Crosswind component `W_⊥(ψ_g) = -W_X sin(ψ_g) + W_Y cos(ψ_g)`
(Section II.D, Eq. `eq:crossWindEquality`). -/
noncomputable def crosswind (W : EuclideanSpace ℝ (Fin 2)) (ψ_g : ℝ) : ℝ :=
  -(W 0) * Real.sin ψ_g + W 1 * Real.cos ψ_g

lemma crosswind_def (W : EuclideanSpace ℝ (Fin 2)) (ψ_g : ℝ) :
    crosswind W ψ_g = -(W 0) * Real.sin ψ_g + W 1 * Real.cos ψ_g := by rfl

/-- In-plane (tailwind/headwind) component `W_∥(ψ_g) = W_X cos(ψ_g) + W_Y sin(ψ_g)`
(Section II.D, Eq. `eq:TailWindEquality`). -/
noncomputable def inPlaneWind (W : EuclideanSpace ℝ (Fin 2)) (ψ_g : ℝ) : ℝ :=
  W 0 * Real.cos ψ_g + W 1 * Real.sin ψ_g

lemma inPlaneWind_def (W : EuclideanSpace ℝ (Fin 2)) (ψ_g : ℝ) :
    inPlaneWind W ψ_g = W 0 * Real.cos ψ_g + W 1 * Real.sin ψ_g := by rfl

lemma inPlaneWind_sq_add_crosswind_sq (W : EuclideanSpace ℝ (Fin 2)) (ψ_g : ℝ) :
    inPlaneWind W ψ_g ^ 2 + crosswind W ψ_g ^ 2 = ‖W‖ ^ 2 := by
  rw [inPlaneWind_def, crosswind_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hcs := Real.cos_sq_add_sin_sq ψ_g
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (W 0), sq_nonneg (W 1)]

lemma abs_crosswind_le_norm (W : EuclideanSpace ℝ (Fin 2)) (ψ_g : ℝ) :
    |crosswind W ψ_g| ≤ ‖W‖ := by
  have hsq : crosswind W ψ_g ^ 2 ≤ ‖W‖ ^ 2 := by
    linarith [inPlaneWind_sq_add_crosswind_sq W ψ_g, sq_nonneg (inPlaneWind W ψ_g)]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg W)] at h

lemma abs_inPlaneWind_le_norm (W : EuclideanSpace ℝ (Fin 2)) (ψ_g : ℝ) :
    |inPlaneWind W ψ_g| ≤ ‖W‖ := by
  have hsq : inPlaneWind W ψ_g ^ 2 ≤ ‖W‖ ^ 2 := by
    linarith [inPlaneWind_sq_add_crosswind_sq W ψ_g, sq_nonneg (crosswind W ψ_g)]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg W)] at h

/-- Ground speed `V_g = sqrt(V^2 - W_⊥^2) + W_∥` in constant-heading glide
(Section II.D, Eq. `eq:ClosingVelocty`). -/
noncomputable def groundSpeed (W_par W_perp V : ℝ) : ℝ :=
  Real.sqrt (V ^ 2 - W_perp ^ 2) + W_par

lemma groundSpeed_def (W_par W_perp V : ℝ) :
    groundSpeed W_par W_perp V = Real.sqrt (V ^ 2 - W_perp ^ 2) + W_par := by rfl

/-- Minimal airspeed `V_b = sqrt(W_⊥^2 + max(0, -W_∥)^2)` for which `V_g > 0` is well-defined
(Section II.D, below Eq. `eq:SpeedToFly`). -/
noncomputable def minFeasibleSpeed (W_par W_perp : ℝ) : ℝ :=
  Real.sqrt (W_perp ^ 2 + max 0 (-W_par) ^ 2)

lemma minFeasibleSpeed_def (W_par W_perp : ℝ) :
    minFeasibleSpeed W_par W_perp = Real.sqrt (W_perp ^ 2 + max 0 (-W_par) ^ 2) := by rfl

lemma minFeasibleSpeed_nonneg (W_par W_perp : ℝ) : 0 ≤ minFeasibleSpeed W_par W_perp :=
  Real.sqrt_nonneg _

lemma abs_le_minFeasibleSpeed (W_par W_perp : ℝ) :
    |W_perp| ≤ minFeasibleSpeed W_par W_perp := by
  rw [minFeasibleSpeed_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma minFeasibleSpeed_le_norm (W : EuclideanSpace ℝ (Fin 2)) (ψ_g : ℝ) :
    minFeasibleSpeed (inPlaneWind W ψ_g) (crosswind W ψ_g) ≤ ‖W‖ := by
  rw [minFeasibleSpeed_def, ← Real.sqrt_sq (norm_nonneg W),
    ← inPlaneWind_sq_add_crosswind_sq W ψ_g]
  apply Real.sqrt_le_sqrt
  have hmax : max 0 (-inPlaneWind W ψ_g) ^ 2 ≤ inPlaneWind W ψ_g ^ 2 := by
    by_cases h : 0 ≤ -inPlaneWind W ψ_g
    · rw [max_eq_right h]; ring_nf; exact le_rfl
    · rw [max_eq_left (le_of_not_ge h)]; simp [sq_nonneg]
  linarith

lemma groundSpeed_pos_of_gt_minFeasibleSpeed {W_par W_perp V : ℝ}
    (hV : minFeasibleSpeed W_par W_perp < V) :
    0 < groundSpeed W_par W_perp V := by
  have hV_pos : 0 < V := lt_of_le_of_lt (minFeasibleSpeed_nonneg _ _) hV
  have hsq : W_perp ^ 2 + max 0 (-W_par) ^ 2 < V ^ 2 := by
    have h0 : 0 ≤ W_perp ^ 2 + max 0 (-W_par) ^ 2 := by positivity
    rw [minFeasibleSpeed_def] at hV
    have hlt := sq_lt_sq' (by linarith [Real.sqrt_nonneg (W_perp ^ 2 + max 0 (-W_par) ^ 2)]) hV
    rwa [Real.sq_sqrt h0] at hlt
  have hdiff : max 0 (-W_par) ^ 2 < V ^ 2 - W_perp ^ 2 := by linarith
  have hrt : max 0 (-W_par) < Real.sqrt (V ^ 2 - W_perp ^ 2) := by
    rw [← Real.sqrt_sq (le_max_left 0 (-W_par))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
  have hneg : -W_par ≤ max 0 (-W_par) := le_max_right 0 (-W_par)
  rw [groundSpeed_def]
  linarith

/-- Glide slope function `f_g(V) = f_0(V, 0) / V_g` (Section II.D, Eq. `eq:ExplicitFvGlideSope`). -/
noncomputable def AircraftParams.glideSlope (p : AircraftParams) (W_par W_perp V : ℝ) : ℝ :=
  p.sinkRate V 0 / groundSpeed W_par W_perp V

lemma AircraftParams.glideSlope_def (p : AircraftParams) (W_par W_perp V : ℝ) :
    p.glideSlope W_par W_perp V = p.sinkRate V 0 / groundSpeed W_par W_perp V := by rfl

lemma AircraftParams.glideSlope_pos (p : AircraftParams) {W_par W_perp V : ℝ}
    (hV : minFeasibleSpeed W_par W_perp < V) :
    0 < p.glideSlope W_par W_perp V := by
  have hV_pos : 0 < V := lt_of_le_of_lt (minFeasibleSpeed_nonneg _ _) hV
  exact div_pos (p.sinkRate_pos hV_pos 0) (groundSpeed_pos_of_gt_minFeasibleSpeed hV)

/-- Left-hand side of the sixth-degree speed-to-fly equation (Section II.D, Eq. `eq:SpeedToFly`):
`V^6 - (3/2) V^4 W_⊥^2 + (1/2) W_∥ sqrt(V^2 - W_⊥^2) (3 V^4 - V_0^4) - V^2 V_0^4 +
(1/2) W_⊥^2 V_0^4`. -/
noncomputable def AircraftParams.speedToFlyExpr (p : AircraftParams) (W_par W_perp V : ℝ) : ℝ :=
  V ^ 6 - (3 / 2 : ℝ) * V ^ 4 * W_perp ^ 2 +
    (1 / 2 : ℝ) * W_par * Real.sqrt (V ^ 2 - W_perp ^ 2) * (3 * V ^ 4 - p.vZero ^ 4) -
    V ^ 2 * p.vZero ^ 4 + (1 / 2 : ℝ) * W_perp ^ 2 * p.vZero ^ 4

lemma AircraftParams.speedToFlyExpr_def (p : AircraftParams) (W_par W_perp V : ℝ) :
    p.speedToFlyExpr W_par W_perp V =
      V ^ 6 - (3 / 2 : ℝ) * V ^ 4 * W_perp ^ 2 +
        (1 / 2 : ℝ) * W_par * Real.sqrt (V ^ 2 - W_perp ^ 2) * (3 * V ^ 4 - p.vZero ^ 4) -
        V ^ 2 * p.vZero ^ 4 + (1 / 2 : ℝ) * W_perp ^ 2 * p.vZero ^ 4 := by rfl

/-- Continuous-time free-space gliding trajectory from `P_A` to `P_B` under Assumption 1
and the kinematics/constraints of Eq. `eq:OptimizationProblem` (excluding terrain obstacles). -/
structure FreeSpaceTrajectory (p : AircraftParams) (W P_A P_B : EuclideanSpace ℝ (Fin 2)) where
  /-- Total flight duration `t_f ≥ 0`. -/
  t_f : ℝ
  ht_f : 0 ≤ t_f
  /-- True airspeed control `V(t)`. -/
  V : ℝ → ℝ
  /-- Air-mass heading control `ψ(t)`. -/
  ψ : ℝ → ℝ
  /-- Horizontal trajectory `(X(t), Y(t))` in the ground frame. -/
  pos : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Airspeed control lies in the flight envelope `[V_{stall}(1), V_{max}]`. -/
  hV_mem : ∀ t ∈ Set.Icc 0 t_f, p.vStall 1 ≤ V t ∧ V t ≤ p.V_max
  /-- Integrability of the airspeed control on `[0, t_f]`. -/
  hV_int : IntervalIntegrable V volume 0 t_f
  /-- Integrability of the horizontal ground velocity on `[0, t_f]`. -/
  hvel_int : IntervalIntegrable (fun t => V t • headingVec (ψ t) + W) volume 0 t_f
  /-- Integrability of the sink rate along the trajectory on `[0, t_f]`. -/
  hsink_int : IntervalIntegrable (fun t => p.sinkRate (V t) 0) volume 0 t_f
  /-- Kinematic integration: `(X(t), Y(t)) = P_A + ∫_0^t (V(s) (cos ψ(s), sin ψ(s)) + W) ds`. -/
  hpos_eq : ∀ t ∈ Set.Icc 0 t_f,
    pos t = P_A + ∫ s in (0 : ℝ)..t, (V s • headingVec (ψ s) + W)
  /-- Terminal position condition `(X(t_f), Y(t_f)) = P_B`. -/
  hpos_end : pos t_f = P_B

/-- Altitude loss `J(V) = ∫_0^{t_f} f_0(V(t), 0) dt` along a free-space trajectory
(Section II.C, Eq. `eq:CostFunctionEquation`). -/
noncomputable def FreeSpaceTrajectory.cost {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B) : ℝ :=
  ∫ t in (0 : ℝ)..γ.t_f, p.sinkRate (γ.V t) 0

lemma FreeSpaceTrajectory.cost_def {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B) :
    γ.cost = ∫ t in (0 : ℝ)..γ.t_f, p.sinkRate (γ.V t) 0 := by rfl

/-- Cumulative altitude loss up to time `t ∈ [0, t_f]`. -/
noncomputable def FreeSpaceTrajectory.altLossAt {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, p.sinkRate (γ.V s) 0

lemma FreeSpaceTrajectory.altLossAt_def {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B) (t : ℝ) :
    γ.altLossAt t = ∫ s in (0 : ℝ)..t, p.sinkRate (γ.V s) 0 := by rfl

@[simp]
lemma FreeSpaceTrajectory.altLossAt_zero {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B) :
    γ.altLossAt 0 = 0 := by
  simp [FreeSpaceTrajectory.altLossAt]

@[simp]
lemma FreeSpaceTrajectory.altLossAt_end {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B) :
    γ.altLossAt γ.t_f = γ.cost := by rfl

lemma FreeSpaceTrajectory.pos_zero {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B) :
    γ.pos 0 = P_A := by
  have h := γ.hpos_eq 0 ⟨le_rfl, γ.ht_f⟩
  simpa using h

/-- Continuous-time obstacle-avoiding feasible trajectory from `(P_A, Z_A)` to `P_B`
satisfying the terrain clearance constraint `-Z(t) ≥ DTM(X(t), Y(t))` of
Eq. `eq:OptimizationProblem` and Section III.A Definition 1 (`FREE = {LO ≥ 0}`). -/
structure FeasibleTrajectory (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (P_B : EuclideanSpace ℝ (Fin 2)) extends FreeSpaceTrajectory p W P_A P_B where
  /-- Terrain clearance constraint `-(Z_A + ΔZ(t)) ≥ DTM(pos(t))` for all `t ∈ [0, t_f]`. -/
  hclear : ∀ t ∈ Set.Icc 0 t_f,
    DTM (pos t) ≤ -(Z_A + toFreeSpaceTrajectory.altLossAt t)

/-- A feasible trajectory is Altitude-Loss Optimal (ALO) if its total altitude loss is
minimal among all feasible trajectories from `(P_A, Z_A)` to `P_B`. -/
def IsALOTrajectory {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A : EuclideanSpace ℝ (Fin 2)} {Z_A : ℝ}
    {P_B : EuclideanSpace ℝ (Fin 2)} (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) : Prop :=
  ∀ γ' : FeasibleTrajectory p W DTM P_A Z_A P_B, γ.cost ≤ γ'.cost

lemma isALOTrajectory_def {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A : EuclideanSpace ℝ (Fin 2)} {Z_A : ℝ}
    {P_B : EuclideanSpace ℝ (Fin 2)} (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) :
    IsALOTrajectory γ =
      ∀ γ' : FeasibleTrajectory p W DTM P_A Z_A P_B, γ.cost ≤ γ'.cost := by rfl

namespace EuclideanGeometry

section VisibilityAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Point `q` is visible from `p` in `S` when the closed segment `[p, q]` is contained in `S`. -/
@[expose] def visibleIn (S : Set E) (p q : E) : Prop :=
  segment ℝ p q ⊆ S

/-- Extract the segment containment from `visibleIn S p q`. -/
theorem visibleIn.segment_subset {S : Set E} {p q : E} (h : visibleIn S p q) :
    segment ℝ p q ⊆ S :=
  h

/-- Equivalence between `visibleIn S p q` and closed-segment containment `segment ℝ p q ⊆ S`. -/
theorem visibleIn_iff_segment_subset {S : Set E} {p q : E} :
    visibleIn S p q ↔ segment ℝ p q ⊆ S :=
  Iff.rfl

/-- A point `p` is visible from itself in `S` iff `p ∈ S`. -/
theorem visibleIn_self_iff {S : Set E} {p : E} :
    visibleIn S p p ↔ p ∈ S := by
  simp [visibleIn]

/-- The visibility region of `p` inside `S`: points `q ∈ S` whose connecting segment `[p, q]`
lies in `S`. -/
@[expose] def visPolygon (S : Set E) (p : E) : Set E :=
  {q ∈ S | segment ℝ p q ⊆ S}

/-- Membership in `visPolygon S p` is equivalent to `visibleIn S p q`. -/
theorem mem_visPolygon_iff_visibleIn {S : Set E} {p q : E} :
    q ∈ visPolygon S p ↔ visibleIn S p q :=
  ⟨fun h => h.2, fun h => ⟨h (right_mem_segment ℝ p q), h⟩⟩

/-- Monotonicity of `visPolygon` with respect to set inclusion. -/
theorem visPolygon_mono {S T : Set E} (h : S ⊆ T) (p : E) :
    visPolygon S p ⊆ visPolygon T p :=
  fun _ hq => ⟨h hq.1, hq.2.trans h⟩

/-- The chord extension of `P_T` from `P_A` in `S`: all points `q` visible from `P_A` in `S`
such that `P_T` lies on the closed segment `[P_A, q]`. -/
@[expose] def chordExtension (S : Set E) (P_T P_A : E) : Set E :=
  {q | P_T ∈ segment ℝ P_A q ∧ segment ℝ P_A q ⊆ S}

/-- Membership characterization of `chordExtension`. -/
theorem mem_chordExtension_iff {S : Set E} {P_T P_A q : E} :
    q ∈ chordExtension S P_T P_A ↔ P_T ∈ segment ℝ P_A q ∧ segment ℝ P_A q ⊆ S :=
  Iff.rfl

/-- A point `q` belongs to its own chord extension from `P_A` in `S` iff `q` is visible from
`P_A` in `S`. -/
theorem mem_chordExtension_self_iff {S : Set E} {P_A q : E} :
    q ∈ chordExtension S q P_A ↔ visibleIn S P_A q :=
  ⟨fun h => h.2, fun h => ⟨right_mem_segment ℝ P_A q, h⟩⟩

end VisibilityAlgebraic

section VisibilityTopological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- If `S` is closed, then the visibility region `visPolygon S p` is closed. -/
theorem isClosed_visPolygon {S : Set E} (hS : IsClosed S) (p : E) :
    IsClosed (visPolygon S p) := by
  have heq : visPolygon S p = ⋂ t ∈ Set.Icc (0 : ℝ) 1,
      (fun q : E => (1 - t) • p + t • q) ⁻¹' S := by
    ext q
    simp only [mem_visPolygon_iff_visibleIn, visibleIn_iff_segment_subset, Set.mem_iInter,
      Set.mem_preimage, segment_eq_image, Set.image_subset_iff]
    rfl
  rw [heq]
  refine isClosed_biInter fun t _ => hS.preimage ?_
  exact continuous_const.add (continuous_const.smul continuous_id)

/-- If `S` is open, then the visibility region `visPolygon S p` is open. -/
theorem isOpen_visPolygon {S : Set E} (hS : IsOpen S) (p : E) :
    IsOpen (visPolygon S p) := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  let f : ℝ × E → E := fun tx => (1 - tx.1) • p + tx.1 • tx.2
  have hf : Continuous f :=
    ((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul continuous_snd)
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ ({q} : Set E) ⊆ f ⁻¹' S := by
    rintro ⟨t, x⟩ ⟨ht, hxq⟩
    rw [Set.mem_singleton_iff] at hxq
    subst hxq
    exact hq.2 (segment_eq_image ℝ p x ▸ ⟨t, ht, rfl⟩)
  obtain ⟨U, V, _, hV_open, hIU, hqV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hS.preimage hf) hsub
  refine ⟨V, fun x hx => ?_, hV_open, hqV rfl⟩
  have hseg : segment ℝ p x ⊆ S := by
    rw [segment_eq_image]
    rintro _ ⟨t, ht, rfl⟩
    exact hUV (Set.mk_mem_prod (hIU ht) hx)
  exact ⟨hseg (right_mem_segment ℝ p x), hseg⟩

end VisibilityTopological

end EuclideanGeometry

end Papers.arxiv_2304_06499
