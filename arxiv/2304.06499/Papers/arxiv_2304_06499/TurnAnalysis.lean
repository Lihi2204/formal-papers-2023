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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2304_06499.Defs

/-!
# Aerodynamic Derivations, Turn Altitude Loss, and Cessna 172 Witness (`arXiv:2304.06499v1`)

This module formalizes the aerodynamic model derivations of Appendix A, the constant-bank-angle
turn altitude-loss analysis of Section IV and Appendix B (including optimal stall-speed turning
at bank angle `π / 4`, turn radius, arc loss, and kinetic-to-potential energy transfer), and
the concrete Cessna 172S aircraft-parameter witness of Appendix C under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_06499

open Real

/-! ## Appendix A: Aerodynamic Model Derivations -/

/-- Dynamic pressure `q = (1 / 2) ρ V^2` for air density `ρ` and airspeed `V`. -/
noncomputable def dynamicPressure (ρ V : ℝ) : ℝ :=
  (1 / 2) * ρ * V ^ 2

lemma dynamicPressure_def (ρ V : ℝ) : dynamicPressure ρ V = (1 / 2) * ρ * V ^ 2 := by rfl

lemma dynamicPressure_pos {ρ V : ℝ} (hρ : 0 < ρ) (hV : 0 < V) : 0 < dynamicPressure ρ V := by
  rw [dynamicPressure_def]
  positivity

/-- Aerodynamic lift force `L = q S C_L` under the standard parabolic polar model. -/
noncomputable def liftForce (ρ V S C_L : ℝ) : ℝ :=
  dynamicPressure ρ V * S * C_L

lemma liftForce_def (ρ V S C_L : ℝ) : liftForce ρ V S C_L = dynamicPressure ρ V * S * C_L := by rfl

/-- Aerodynamic drag force `D = q S (C_{D0} + K C_L^2)` under the parabolic drag polar. -/
noncomputable def dragForce (ρ V S C_D0 K C_L : ℝ) : ℝ :=
  dynamicPressure ρ V * S * (C_D0 + K * C_L ^ 2)

lemma dragForce_def (ρ V S C_D0 K C_L : ℝ) :
    dragForce ρ V S C_D0 K C_L = dynamicPressure ρ V * S * (C_D0 + K * C_L ^ 2) := by rfl

/-- Steady flight-path-angle equilibrium (`γ̇ = 0`) determines the load factor
`L / (m g) = cos(γ) / cos(φ)`. -/
theorem loadFactor_from_gammaDot_zero {g V m L φ γ : ℝ} (hg : 0 < g) (hV : 0 < V) (hm : 0 < m)
    (hcosφ : Real.cos φ ≠ 0)
    (hγdot : g / V * (L * Real.cos φ / (m * g) - Real.cos γ) = 0) :
    L / (m * g) = loadFactorFull φ γ := by
  have hgv : g / V ≠ 0 := ne_of_gt (div_pos hg hV)
  have hsub : L * Real.cos φ / (m * g) - Real.cos γ = 0 := (mul_eq_zero.mp hγdot).resolve_left hgv
  have hmg : m * g ≠ 0 := ne_of_gt (mul_pos hm hg)
  rw [loadFactorFull_def]
  have heq : L * Real.cos φ / (m * g) = Real.cos γ := sub_eq_zero.mp hsub
  calc
    L / (m * g) = (L * Real.cos φ / (m * g)) / Real.cos φ := by
      field_simp [hcosφ, hmg]
    _ = Real.cos γ / Real.cos φ := by rw [heq]

/-- Stall speed equation derived from `n = L / (m g)` at maximum lift coefficient `C_{Lmax}`. -/
theorem AircraftParams.vStall_from_maxLift (p : AircraftParams) {V n : ℝ} (hV : 0 ≤ V)
    (hn : n = liftForce p.ρ V p.S p.C_Lmax / (p.m * p.g)) :
    V = p.vStall n := by
  rw [p.vStall_def, hn, liftForce_def, dynamicPressure_def]
  have hρ : p.ρ ≠ 0 := ne_of_gt p.hρ
  have hS : p.S ≠ 0 := ne_of_gt p.hS
  have hCL : p.C_Lmax ≠ 0 := ne_of_gt p.hC_Lmax
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hg : p.g ≠ 0 := ne_of_gt p.hg
  have harg :
      2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax) *
        ((1 / 2) * p.ρ * V ^ 2 * p.S * p.C_Lmax / (p.m * p.g)) = V ^ 2 := by
    field_simp
  rw [harg, Real.sqrt_sq hV]

/-- Basic steady-glide sink-rate equation derived from `Ż = -V sin(γ)`, `V̇ = 0`
(`sin(γ) = -D / (m g)`), and the parabolic drag polar. -/
theorem AircraftParams.basicSinkRate_from_steadyGlide (p : AircraftParams) {V n L D C_L γ : ℝ}
    (hV : 0 < V) (hLn : L = n * p.m * p.g) (hL : L = liftForce p.ρ V p.S C_L)
    (hD : D = dragForce p.ρ V p.S p.C_D0 p.K C_L) (hsin : Real.sin γ = -D / (p.m * p.g)) :
    -V * Real.sin γ =
      p.ρ * p.S * p.C_D0 / (2 * p.m * p.g) * V ^ 3 +
        2 * p.K * p.m * p.g / (p.ρ * p.S) * (n ^ 2 / V) := by
  have hρ : p.ρ ≠ 0 := ne_of_gt p.hρ
  have hS : p.S ≠ 0 := ne_of_gt p.hS
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hg : p.g ≠ 0 := ne_of_gt p.hg
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hCL : C_L = 2 * n * p.m * p.g / (p.ρ * p.S * V ^ 2) := by
    have hEq : (1 / 2) * p.ρ * V ^ 2 * p.S * C_L = n * p.m * p.g := by
      rw [← hLn, hL, liftForce_def, dynamicPressure_def]
    field_simp
    linarith
  rw [hsin, hD, dragForce_def, dynamicPressure_def, hCL]
  field_simp

/-- Under the small-flight-path-angle load factor `n = loadFactor φ`, the steady-glide
sink rate equals `p.sinkRate V φ`. -/
theorem AircraftParams.sinkRate_from_steadyGlide (p : AircraftParams) {V φ L D C_L γ : ℝ}
    (hV : 0 < V) (hcosφ : Real.cos φ ≠ 0) (hLn : L = loadFactor φ * p.m * p.g)
    (hL : L = liftForce p.ρ V p.S C_L) (hD : D = dragForce p.ρ V p.S p.C_D0 p.K C_L)
    (hsin : Real.sin γ = -D / (p.m * p.g)) :
    -V * Real.sin γ = p.sinkRate V φ := by
  have hρ : p.ρ ≠ 0 := ne_of_gt p.hρ
  have hS : p.S ≠ 0 := ne_of_gt p.hS
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hg : p.g ≠ 0 := ne_of_gt p.hg
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hCL : C_L = 2 * p.m * p.g / (p.ρ * p.S * V ^ 2 * Real.cos φ) := by
    have hEq : (1 / 2) * p.ρ * V ^ 2 * p.S * C_L = (Real.cos φ)⁻¹ * p.m * p.g := by
      rw [← loadFactor_def, ← hLn, hL, liftForce_def, dynamicPressure_def]
    have hmul : (p.ρ * p.S * V ^ 2 * Real.cos φ) * C_L = 2 * p.m * p.g := by
      calc
        (p.ρ * p.S * V ^ 2 * Real.cos φ) * C_L
            = 2 * Real.cos φ * ((1 / 2) * p.ρ * V ^ 2 * p.S * C_L) := by ring
        _ = 2 * Real.cos φ * ((Real.cos φ)⁻¹ * p.m * p.g) := by rw [hEq]
        _ = 2 * p.m * p.g := by field_simp
    have hden : p.ρ * p.S * V ^ 2 * Real.cos φ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hρ hS) (ne_of_gt (pow_pos hV 2))) hcosφ
    exact (eq_div_iff hden).mpr (by rw [mul_comm, hmul])
  rw [hsin, hD, dragForce_def, dynamicPressure_def, hCL,
    p.sinkRate_eq_basicSinkRate hV0 φ, loadFactor_def]
  field_simp

/-- Still-air max-range-optimal dynamic pressure `q_0 = (m g / S) sqrt(K / C_{D0})`. -/
noncomputable def AircraftParams.qZero (p : AircraftParams) : ℝ :=
  p.m * p.g / p.S * Real.sqrt (p.K / p.C_D0)

lemma AircraftParams.qZero_def (p : AircraftParams) :
    p.qZero = p.m * p.g / p.S * Real.sqrt (p.K / p.C_D0) := by rfl

lemma AircraftParams.qZero_pos (p : AircraftParams) : 0 < p.qZero := by
  rw [p.qZero_def]
  have hrt : 0 < Real.sqrt (p.K / p.C_D0) := Real.sqrt_pos.mpr (div_pos p.hK p.hC_D0)
  positivity [p.hm, p.hg, p.hS]

/-- The dynamic pressure at the still-air optimal glide speed `V_0` equals `q_0`. -/
theorem AircraftParams.dynamicPressure_vZero (p : AircraftParams) :
    dynamicPressure p.ρ p.vZero = p.qZero := by
  rw [dynamicPressure_def, p.qZero_def, p.vZero_def]
  have hnonneg : 0 ≤ 2 * p.m * p.g / (p.ρ * p.S) * Real.sqrt (p.K / p.C_D0) := by
    have hrt : 0 ≤ Real.sqrt (p.K / p.C_D0) := Real.sqrt_nonneg _
    positivity [p.hm, p.hg, p.hρ, p.hS]
  rw [Real.sq_sqrt hnonneg]
  have hρ : p.ρ ≠ 0 := ne_of_gt p.hρ
  have hS : p.S ≠ 0 := ne_of_gt p.hS
  field_simp

/-! ## Section IV & Appendix B: Altitude Loss Due to Constant-Bank-Angle Turns -/

/-- Heading turn rate `ψ̇ = (g / V) tan(φ)` in a coordinated turn. -/
noncomputable def AircraftParams.headingTurnRate (p : AircraftParams) (V φ : ℝ) : ℝ :=
  p.g / V * Real.tan φ

lemma AircraftParams.headingTurnRate_def (p : AircraftParams) (V φ : ℝ) :
    p.headingTurnRate V φ = p.g / V * Real.tan φ := by rfl

lemma AircraftParams.headingTurnRate_pos (p : AircraftParams) {V φ : ℝ} (hV : 0 < V)
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < p.headingTurnRate V φ := by
  rw [p.headingTurnRate_def, Real.tan_eq_sin_div_cos]
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_trans hφ.2 (half_lt_self Real.pi_pos))
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hφ.1, hφ.2⟩
  exact mul_pos (div_pos p.hg hV) (div_pos hsin hcos)

/-- Coordinated turn rate derived from `ψ̇ = L sin(φ) / (m V cos(γ))`, `L = n m g`, and
`n = cos(γ) / cos(φ)`. -/
theorem AircraftParams.headingTurnRate_from_xiDot (p : AircraftParams) {V L n φ γ : ℝ}
    (hLn : L = n * p.m * p.g) (hn : n = loadFactorFull φ γ)
    (hcosγ : Real.cos γ ≠ 0) (hcosφ : Real.cos φ ≠ 0) (hV : V ≠ 0) :
    L * Real.sin φ / (p.m * V * Real.cos γ) = p.headingTurnRate V φ := by
  rw [hLn, hn, loadFactorFull_def, p.headingTurnRate_def, Real.tan_eq_sin_div_cos]
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  field_simp

/-- Altitude-loss rate per unit heading angle
`∂Z / ∂ψ = (2 K_{SR} / g) * ((V^4 cos^2(φ) + V_0^4) / sin(2 φ))`. -/
noncomputable def AircraftParams.turnAltLossRate (p : AircraftParams) (V φ : ℝ) : ℝ :=
  (2 * p.kSR / p.g) * ((V ^ 4 * Real.cos φ ^ 2 + p.vZero ^ 4) / Real.sin (2 * φ))

lemma AircraftParams.turnAltLossRate_def (p : AircraftParams) (V φ : ℝ) :
    p.turnAltLossRate V φ =
      (2 * p.kSR / p.g) * ((V ^ 4 * Real.cos φ ^ 2 + p.vZero ^ 4) / Real.sin (2 * φ)) := by rfl

/-- Ratio of sink rate to heading turn rate equals `turnAltLossRate`. -/
theorem AircraftParams.sinkRate_div_headingTurnRate (p : AircraftParams) {V φ : ℝ}
    (hV : 0 < V) (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    p.sinkRate V φ / p.headingTurnRate V φ = p.turnAltLossRate V φ := by
  have hsin : Real.sin φ ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_trans hφ.2 (half_lt_self Real.pi_pos)))
  have hcos : Real.cos φ ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo
      ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hφ.1, hφ.2⟩)
  have hg : p.g ≠ 0 := ne_of_gt p.hg
  have hV0 : V ≠ 0 := ne_of_gt hV
  rw [p.sinkRate_def, p.headingTurnRate_def, p.turnAltLossRate_def, loadFactor_def,
    Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  field_simp

/-- For any fixed bank angle `φ ∈ (0, π / 2)`, the altitude-loss rate per unit heading angle
is strictly increasing in airspeed `V > 0`. -/
theorem AircraftParams.turnAltLossRate_strictMonoOn_V (p : AircraftParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    StrictMonoOn (fun V => p.turnAltLossRate V φ) (Set.Ioi 0) := by
  intro V₁ hV₁ V₂ hV₂ hlt
  have hsin2 : 0 < Real.sin (2 * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hφ.1, hφ.2⟩
  have hcoeff : 0 < 2 * p.kSR / p.g := div_pos (mul_pos two_pos p.kSR_pos) p.hg
  have hpow : V₁ ^ 4 < V₂ ^ 4 := pow_lt_pow_left₀ hlt (le_of_lt hV₁) (by norm_num)
  have hnum :
      V₁ ^ 4 * Real.cos φ ^ 2 + p.vZero ^ 4 < V₂ ^ 4 * Real.cos φ ^ 2 + p.vZero ^ 4 := by
    have hcos2 : 0 < Real.cos φ ^ 2 := sq_pos_of_pos hcos
    nlinarith
  dsimp only
  rw [p.turnAltLossRate_def, p.turnAltLossRate_def]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hnum hsin2) hcoeff

/-- For fixed bank angle `φ ∈ (0, π / 2)`, the altitude-loss rate on `[V_{stall}(n(φ)), ∞)`
is minimized at `V = V_{stall}(n(φ))`. -/
theorem AircraftParams.turnAltLossRate_min_on_stall_ge (p : AircraftParams) {V φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) (hV : p.vStall (loadFactor φ) ≤ V) :
    p.turnAltLossRate (p.vStall (loadFactor φ)) φ ≤ p.turnAltLossRate V φ := by
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hφ.1, hφ.2⟩
  have hstall_pos : 0 < p.vStall (loadFactor φ) := p.vStall_pos (loadFactor_pos hcos)
  exact (p.turnAltLossRate_strictMonoOn_V hφ).monotoneOn
    hstall_pos (lt_of_lt_of_le hstall_pos hV) hV

/-- For fixed bank angle `φ ∈ (0, π / 2)` and `V ≥ V_{stall}(n(φ))`, the minimum altitude-loss
rate is attained if and only if `V = V_{stall}(n(φ))`. -/
theorem AircraftParams.turnAltLossRate_eq_stall_min_iff (p : AircraftParams) {V φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) (hV : p.vStall (loadFactor φ) ≤ V) :
    p.turnAltLossRate V φ = p.turnAltLossRate (p.vStall (loadFactor φ)) φ ↔
      V = p.vStall (loadFactor φ) := by
  constructor
  · intro heq
    by_contra hne
    have hlt : p.vStall (loadFactor φ) < V := lt_of_le_of_ne hV (Ne.symm hne)
    have hcos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hφ.1, hφ.2⟩
    have hstall_pos : 0 < p.vStall (loadFactor φ) := p.vStall_pos (loadFactor_pos hcos)
    have hstrict :=
      p.turnAltLossRate_strictMonoOn_V hφ hstall_pos (lt_trans hstall_pos hlt) hlt
    linarith
  · intro heq
    rw [heq]

/-- Stall-limited minimal altitude-loss rate per unit heading angle at bank angle `φ`:
`(∂Z / ∂ψ)^* = (2 K_{SR} / g) * ((V_{stall}(1)^4 + V_0^4) / sin(2 φ))`. -/
noncomputable def AircraftParams.turnAltLossRateStall (p : AircraftParams) (φ : ℝ) : ℝ :=
  (2 * p.kSR / p.g) * ((p.vStall 1 ^ 4 + p.vZero ^ 4) / Real.sin (2 * φ))

lemma AircraftParams.turnAltLossRateStall_def (p : AircraftParams) (φ : ℝ) :
    p.turnAltLossRateStall φ =
      (2 * p.kSR / p.g) * ((p.vStall 1 ^ 4 + p.vZero ^ 4) / Real.sin (2 * φ)) := by rfl

lemma AircraftParams.turnAltLossRateStall_pos (p : AircraftParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < p.turnAltLossRateStall φ := by
  rw [p.turnAltLossRateStall_def]
  have hsin2 : 0 < Real.sin (2 * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  have hcoeff : 0 < 2 * p.kSR / p.g := div_pos (mul_pos two_pos p.kSR_pos) p.hg
  have hnum : 0 < p.vStall 1 ^ 4 + p.vZero ^ 4 :=
    add_pos (pow_pos p.vStall_one_pos 4) (pow_pos p.vZero_pos 4)
  exact mul_pos hcoeff (div_pos hnum hsin2)

private lemma vStall_pow_four (p : AircraftParams) {n : ℝ} (hn : 0 ≤ n) :
    p.vStall n ^ 4 = p.vStall 1 ^ 4 * n ^ 2 := by
  have hbase : 0 ≤ 2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax) := by
    positivity [p.hm, p.hg, p.hρ, p.hS, p.hC_Lmax]
  have hsqn : p.vStall n ^ 2 = 2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax) * n := by
    rw [p.vStall_def, Real.sq_sqrt (mul_nonneg hbase hn)]
  have hsq1 : p.vStall 1 ^ 2 = 2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax) := by
    rw [p.vStall_def, mul_one, Real.sq_sqrt hbase]
  calc
    p.vStall n ^ 4 = (p.vStall n ^ 2) ^ 2 := by ring
    _ = (2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax) * n) ^ 2 := by rw [hsqn]
    _ = (2 * p.m * p.g / (p.ρ * p.S * p.C_Lmax)) ^ 2 * n ^ 2 := by ring
    _ = (p.vStall 1 ^ 2) ^ 2 * n ^ 2 := by rw [hsq1]
    _ = p.vStall 1 ^ 4 * n ^ 2 := by ring

/-- Substituting the stall speed `V_{stall}(n(φ))` into `turnAltLossRate` cancels the
`cos^2(φ)` factor and yields `turnAltLossRateStall φ`. -/
theorem AircraftParams.turnAltLossRate_at_stall (p : AircraftParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    p.turnAltLossRate (p.vStall (loadFactor φ)) φ = p.turnAltLossRateStall φ := by
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hφ.1, hφ.2⟩
  have hcos0 : Real.cos φ ≠ 0 := ne_of_gt hcos
  rw [p.turnAltLossRate_def, p.turnAltLossRateStall_def,
    vStall_pow_four p (le_of_lt (loadFactor_pos hcos)), loadFactor_def]
  have hcancel : (Real.cos φ)⁻¹ ^ 2 * Real.cos φ ^ 2 = 1 := by
    field_simp
  calc
    (2 * p.kSR / p.g) *
        ((p.vStall 1 ^ 4 * (Real.cos φ)⁻¹ ^ 2 * Real.cos φ ^ 2 + p.vZero ^ 4) /
          Real.sin (2 * φ))
        = (2 * p.kSR / p.g) *
            ((p.vStall 1 ^ 4 * ((Real.cos φ)⁻¹ ^ 2 * Real.cos φ ^ 2) + p.vZero ^ 4) /
              Real.sin (2 * φ)) := by ring
    _ = (2 * p.kSR / p.g) * ((p.vStall 1 ^ 4 + p.vZero ^ 4) / Real.sin (2 * φ)) := by
          rw [hcancel, mul_one]

private lemma sin_two_mul_eq_one_iff {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin (2 * φ) = 1 ↔ φ = Real.pi / 4 := by
  constructor
  · intro hsin
    have hcos_sq : Real.cos (2 * φ) ^ 2 = 0 := by
      have hcs := Real.cos_sq_add_sin_sq (2 * φ)
      rw [hsin] at hcs
      linarith
    have hcos : Real.cos (2 * φ) = Real.cos (Real.pi / 2) := by
      rw [Real.cos_pi_div_two]
      exact sq_eq_zero_iff.mp hcos_sq
    have hmem1 : 2 * φ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hmem2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨le_of_lt (half_pos Real.pi_pos), le_of_lt (half_lt_self Real.pi_pos)⟩
    have h2φ : 2 * φ = Real.pi / 2 := Real.strictAntiOn_cos.injOn hmem1 hmem2 hcos
    linarith
  · intro h
    rw [h]
    have : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]

/-- The stall-limited turn altitude-loss rate is minimized over `φ ∈ (0, π / 2)` at
`φ = π / 4`. -/
theorem AircraftParams.turnAltLossRateStall_min_at_pi_div_four (p : AircraftParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    p.turnAltLossRateStall (Real.pi / 4) ≤ p.turnAltLossRateStall φ := by
  rw [p.turnAltLossRateStall_def, p.turnAltLossRateStall_def]
  have hpi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [hpi, Real.sin_pi_div_two, div_one]
  have hsin2 : 0 < Real.sin (2 * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  have hle : Real.sin (2 * φ) ≤ 1 := Real.sin_le_one (2 * φ)
  have hcoeff : 0 ≤ 2 * p.kSR / p.g := le_of_lt (div_pos (mul_pos two_pos p.kSR_pos) p.hg)
  have hnum : 0 ≤ p.vStall 1 ^ 4 + p.vZero ^ 4 := by positivity
  apply mul_le_mul_of_nonneg_left _ hcoeff
  rw [le_div_iff₀ hsin2]
  nlinarith

/-- On `φ ∈ (0, π / 2)`, `turnAltLossRateStall φ` attains its minimum if and only if
`φ = π / 4`. -/
theorem AircraftParams.turnAltLossRateStall_eq_min_iff (p : AircraftParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    p.turnAltLossRateStall φ = p.turnAltLossRateStall (Real.pi / 4) ↔ φ = Real.pi / 4 := by
  constructor
  · intro heq
    rw [p.turnAltLossRateStall_def, p.turnAltLossRateStall_def] at heq
    have hpi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [hpi, Real.sin_pi_div_two, div_one] at heq
    have hcoeff : 2 * p.kSR / p.g ≠ 0 := ne_of_gt (div_pos (mul_pos two_pos p.kSR_pos) p.hg)
    have hnum : p.vStall 1 ^ 4 + p.vZero ^ 4 ≠ 0 :=
      ne_of_gt (add_pos (pow_pos p.vStall_one_pos 4) (pow_pos p.vZero_pos 4))
    have hsin2 : Real.sin (2 * φ) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2]))
    have hdiv : (p.vStall 1 ^ 4 + p.vZero ^ 4) / Real.sin (2 * φ) =
        p.vStall 1 ^ 4 + p.vZero ^ 4 := mul_left_cancel₀ hcoeff heq
    have hsin_eq : Real.sin (2 * φ) = 1 := by
      have h1 : p.vStall 1 ^ 4 + p.vZero ^ 4 =
          (p.vStall 1 ^ 4 + p.vZero ^ 4) * Real.sin (2 * φ) :=
        (div_eq_iff hsin2).mp hdiv
      have h2 : (p.vStall 1 ^ 4 + p.vZero ^ 4) * (Real.sin (2 * φ) - 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hnum)
    exact (sin_two_mul_eq_one_iff hφ).mp hsin_eq
  · intro h
    rw [h]

/-- Joint optimality in `(V, φ)`: among all `φ ∈ (0, π / 2)` and `V ≥ V_{stall}(n(φ))`, the
turn altitude-loss rate is minimized at `(V_{stall}(n(π / 4)), π / 4)`. -/
theorem AircraftParams.turnAltLossRate_min_at_stall_pi_div_four (p : AircraftParams) {V φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) (hV : p.vStall (loadFactor φ) ≤ V) :
    p.turnAltLossRate (p.vStall (loadFactor (Real.pi / 4))) (Real.pi / 4) ≤
      p.turnAltLossRate V φ := by
  have hpi4 : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [p.turnAltLossRate_at_stall hpi4]
  calc
    p.turnAltLossRateStall (Real.pi / 4) ≤ p.turnAltLossRateStall φ :=
      p.turnAltLossRateStall_min_at_pi_div_four hφ
    _ = p.turnAltLossRate (p.vStall (loadFactor φ)) φ := (p.turnAltLossRate_at_stall hφ).symm
    _ ≤ p.turnAltLossRate V φ := p.turnAltLossRate_min_on_stall_ge hφ hV

/-- Joint uniqueness in `(V, φ)`: among `φ ∈ (0, π / 2)` and `V ≥ V_{stall}(n(φ))`, the global
minimum turn altitude-loss rate is attained if and only if
`V = V_{stall}(n(π / 4))` and `φ = π / 4`. -/
theorem AircraftParams.turnAltLossRate_eq_min_at_stall_pi_div_four_iff (p : AircraftParams)
    {V φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) (hV : p.vStall (loadFactor φ) ≤ V) :
    p.turnAltLossRate V φ =
      p.turnAltLossRate (p.vStall (loadFactor (Real.pi / 4))) (Real.pi / 4) ↔
      V = p.vStall (loadFactor (Real.pi / 4)) ∧ φ = Real.pi / 4 := by
  have hpi4 : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  constructor
  · intro heq
    have h1 : p.turnAltLossRateStall (Real.pi / 4) ≤ p.turnAltLossRateStall φ :=
      p.turnAltLossRateStall_min_at_pi_div_four hφ
    have h2 : p.turnAltLossRate (p.vStall (loadFactor φ)) φ ≤ p.turnAltLossRate V φ :=
      p.turnAltLossRate_min_on_stall_ge hφ hV
    rw [p.turnAltLossRate_at_stall hpi4] at heq
    rw [p.turnAltLossRate_at_stall hφ] at h2
    have hrate : p.turnAltLossRateStall φ = p.turnAltLossRateStall (Real.pi / 4) := by linarith
    have hφ_eq : φ = Real.pi / 4 := (p.turnAltLossRateStall_eq_min_iff hφ).mp hrate
    have hV_eq : V = p.vStall (loadFactor φ) := by
      apply (p.turnAltLossRate_eq_stall_min_iff hφ hV).mp
      rw [p.turnAltLossRate_at_stall hφ]
      linarith
    exact ⟨hφ_eq ▸ hV_eq, hφ_eq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Constant turn radius `R = V^2 / (g tan(φ))` in the airmass frame. -/
noncomputable def AircraftParams.turnRadius (p : AircraftParams) (V φ : ℝ) : ℝ :=
  V ^ 2 / (p.g * Real.tan φ)

lemma AircraftParams.turnRadius_def (p : AircraftParams) (V φ : ℝ) :
    p.turnRadius V φ = V ^ 2 / (p.g * Real.tan φ) := by rfl

/-- The turn radius satisfies `R = V / ψ̇`. -/
theorem AircraftParams.turnRadius_eq_div_headingTurnRate (p : AircraftParams) {V φ : ℝ}
    (hV : V ≠ 0) (hcos : Real.cos φ ≠ 0) (htan : Real.tan φ ≠ 0) :
    p.turnRadius V φ = V / p.headingTurnRate V φ := by
  have hg : p.g ≠ 0 := ne_of_gt p.hg
  have hsin : Real.sin φ ≠ 0 := by
    intro h0
    apply htan
    rw [Real.tan_eq_sin_div_cos, h0, zero_div]
  rw [p.turnRadius_def, p.headingTurnRate_def, Real.tan_eq_sin_div_cos]
  field_simp

/-- For fixed bank angle `φ ∈ (0, π / 2)`, the turn radius is strictly increasing in `V > 0`,
so the stall limit yields the minimal turn radius. -/
theorem AircraftParams.turnRadius_strictMonoOn_V (p : AircraftParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    StrictMonoOn (fun V => p.turnRadius V φ) (Set.Ioi 0) := by
  intro V₁ hV₁ V₂ hV₂ hlt
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_trans hφ.2 (half_lt_self Real.pi_pos))
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hφ.1, hφ.2⟩
  have hden : 0 < p.g * Real.tan φ := by
    rw [Real.tan_eq_sin_div_cos]
    exact mul_pos p.hg (div_pos hsin hcos)
  have hsq : V₁ ^ 2 < V₂ ^ 2 := by nlinarith [le_of_lt hV₁]
  dsimp only
  rw [p.turnRadius_def, p.turnRadius_def]
  exact div_lt_div_of_pos_right hsq hden

/-- Altitude loss during a constant-bank-angle turn arc from airmass heading `ψ₀` to `ψ₁`:
`(ΔZ)_a = (∂Z / ∂ψ)^*(φ) * |ψ₁ - ψ₀|`. -/
noncomputable def AircraftParams.turnArcAltLoss (p : AircraftParams) (φ ψ₀ ψ₁ : ℝ) : ℝ :=
  p.turnAltLossRateStall φ * |ψ₁ - ψ₀|

lemma AircraftParams.turnArcAltLoss_def (p : AircraftParams) (φ ψ₀ ψ₁ : ℝ) :
    p.turnArcAltLoss φ ψ₀ ψ₁ = p.turnAltLossRateStall φ * |ψ₁ - ψ₀| := by rfl

/-- Total estimated turn altitude loss combining the circular arc loss and kinetic-energy
exchange between entry ground speed `Vg₀` and exit ground speed `Vg₁`. -/
noncomputable def AircraftParams.totalTurnAltLoss (p : AircraftParams)
    (φ Δψ Vg₀ Vg₁ : ℝ) : ℝ :=
  p.turnAltLossRateStall φ * |Δψ| + (1 / (2 * p.g)) * (Vg₁ ^ 2 - Vg₀ ^ 2)

lemma AircraftParams.totalTurnAltLoss_def (p : AircraftParams) (φ Δψ Vg₀ Vg₁ : ℝ) :
    p.totalTurnAltLoss φ Δψ Vg₀ Vg₁ =
      p.turnAltLossRateStall φ * |Δψ| + (1 / (2 * p.g)) * (Vg₁ ^ 2 - Vg₀ ^ 2) := by rfl

/-- Total turn altitude loss decomposes as the turn-arc loss plus the kinetic-energy term. -/
lemma AircraftParams.totalTurnAltLoss_eq_turnArcAltLoss_add (p : AircraftParams)
    (φ ψ₀ ψ₁ Vg₀ Vg₁ : ℝ) :
    p.totalTurnAltLoss φ (ψ₁ - ψ₀) Vg₀ Vg₁ =
      p.turnArcAltLoss φ ψ₀ ψ₁ + (1 / (2 * p.g)) * (Vg₁ ^ 2 - Vg₀ ^ 2) := by
  rw [p.totalTurnAltLoss_def, p.turnArcAltLoss_def]

/-- Conservation of mechanical energy under an instantaneous speed transition from `Vg₀` to
`Vg₁` yields the potential-energy altitude-loss term `Z₁ - Z₀ = (1 / (2 g)) (Vg₁^2 - Vg₀^2)`
(in North–East–Down coordinates where altitude is `-Z`). -/
theorem altDiff_from_energyConservation {m g Z₀ Z₁ Vg₀ Vg₁ : ℝ} (hm : 0 < m) (hg : 0 < g)
    (henergy : m * g * (-Z₀) + (1 / 2) * m * Vg₀ ^ 2 = m * g * (-Z₁) + (1 / 2) * m * Vg₁ ^ 2) :
    Z₁ - Z₀ = (1 / (2 * g)) * (Vg₁ ^ 2 - Vg₀ ^ 2) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hg0 : g ≠ 0 := ne_of_gt hg
  have h1 : m * g * (Z₁ - Z₀) = (1 / 2) * m * (Vg₁ ^ 2 - Vg₀ ^ 2) := by linarith
  field_simp
  nlinarith

/-- Total turn altitude loss is minimized over `φ ∈ (0, π / 2)` at `φ = π / 4`. -/
theorem AircraftParams.totalTurnAltLoss_min_at_pi_div_four (p : AircraftParams)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) (Δψ Vg₀ Vg₁ : ℝ) :
    p.totalTurnAltLoss (Real.pi / 4) Δψ Vg₀ Vg₁ ≤ p.totalTurnAltLoss φ Δψ Vg₀ Vg₁ := by
  rw [p.totalTurnAltLoss_def, p.totalTurnAltLoss_def]
  have hmin := p.turnAltLossRateStall_min_at_pi_div_four hφ
  have habs : 0 ≤ |Δψ| := abs_nonneg Δψ
  linarith [mul_le_mul_of_nonneg_right hmin habs]

/-- For a nonzero heading change `Δψ ≠ 0`, total turn altitude loss on `φ ∈ (0, π / 2)` attains
its minimum if and only if `φ = π / 4`. -/
theorem AircraftParams.totalTurnAltLoss_eq_min_iff (p : AircraftParams)
    {φ Δψ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) (hΔψ : Δψ ≠ 0) (Vg₀ Vg₁ : ℝ) :
    p.totalTurnAltLoss φ Δψ Vg₀ Vg₁ = p.totalTurnAltLoss (Real.pi / 4) Δψ Vg₀ Vg₁ ↔
      φ = Real.pi / 4 := by
  rw [p.totalTurnAltLoss_def, p.totalTurnAltLoss_def]
  have habs : |Δψ| ≠ 0 := abs_ne_zero.mpr hΔψ
  constructor
  · intro heq
    have hmul : p.turnAltLossRateStall φ * |Δψ| = p.turnAltLossRateStall (Real.pi / 4) * |Δψ| := by
      linarith
    have hrate : p.turnAltLossRateStall φ = p.turnAltLossRateStall (Real.pi / 4) :=
      mul_right_cancel₀ habs hmul
    exact (p.turnAltLossRateStall_eq_min_iff hφ).mp hrate
  · intro h
    rw [h]

/-! ## Appendix C: Concrete Non-Vacuity Witness (Cessna 172S) -/

/-- Concrete `AircraftParams` witness for the Cessna 172S aerodynamic model in standard
sea-level atmosphere (`C_{D0} = 0.0329`, `K = 0.0599`, `m = 907 kg`, `S = 15.9793 m^2`,
`ρ = 1.225 kg/m^3`, `g = 9.81 m/s^2`, `V_{stall}(1) = 27.27 m/s`, `V_{max} = 65 m/s`). -/
noncomputable def cessna172Params : AircraftParams where
  ρ := 1.225
  S := 15.9793
  C_D0 := 0.0329
  C_Lmax := 2 * 907 * 9.81 / (1.225 * 15.9793 * 27.27 ^ 2)
  K := 0.0599
  m := 907
  g := 9.81
  V_max := 65
  hρ := by norm_num
  hS := by norm_num
  hC_D0 := by norm_num
  hC_Lmax := by norm_num
  hK := by norm_num
  hm := by norm_num
  hg := by norm_num
  hV_max := by norm_num
  hStall_le := by
    have harg :
        2 * (907 : ℝ) * 9.81 /
          (1.225 * 15.9793 * (2 * 907 * 9.81 / (1.225 * 15.9793 * 27.27 ^ 2))) =
          (27.27 : ℝ) ^ 2 := by
      norm_num
    rw [harg, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27.27)]
    norm_num

@[simp] lemma cessna172Params_ρ : cessna172Params.ρ = 1.225 := by rfl
@[simp] lemma cessna172Params_S : cessna172Params.S = 15.9793 := by rfl
@[simp] lemma cessna172Params_C_D0 : cessna172Params.C_D0 = 0.0329 := by rfl
@[simp] lemma cessna172Params_C_Lmax :
    cessna172Params.C_Lmax = 2 * 907 * 9.81 / (1.225 * 15.9793 * 27.27 ^ 2) := by rfl
@[simp] lemma cessna172Params_K : cessna172Params.K = 0.0599 := by rfl
@[simp] lemma cessna172Params_m : cessna172Params.m = 907 := by rfl
@[simp] lemma cessna172Params_g : cessna172Params.g = 9.81 := by rfl
@[simp] lemma cessna172Params_V_max : cessna172Params.V_max = 65 := by rfl

/-- The Cessna 172S witness satisfies the reported level-flight stall speed
`V_{stall}(1) = 27.27 m/s`. -/
theorem cessna172_vStall_one : cessna172Params.vStall 1 = 27.27 := by
  rw [AircraftParams.vStall_def, cessna172Params_m, cessna172Params_g, cessna172Params_ρ,
    cessna172Params_S, cessna172Params_C_Lmax]
  have harg :
      2 * (907 : ℝ) * 9.81 /
        (1.225 * 15.9793 * (2 * 907 * 9.81 / (1.225 * 15.9793 * 27.27 ^ 2))) * 1 =
        (27.27 : ℝ) ^ 2 := by
    norm_num
  rw [harg, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27.27)]

/-- At the optimal bank angle `φ = π / 4`, the Cessna 172S stall speed remains strictly below
`V_{max} = 65 m/s`, witnessing flight-envelope admissibility of the optimal turn maneuver. -/
theorem cessna172_vStall_pi_div_four_lt_vMax :
    cessna172Params.vStall (loadFactor (Real.pi / 4)) < cessna172Params.V_max := by
  have hcos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hpow : cessna172Params.vStall (loadFactor (Real.pi / 4)) ^ 4 <
      cessna172Params.V_max ^ 4 := by
    rw [vStall_pow_four cessna172Params (le_of_lt (loadFactor_pos hcos)),
      cessna172_vStall_one, loadFactor_def, Real.cos_pi_div_four, cessna172Params_V_max]
    have hsq2 : (Real.sqrt 2 / 2)⁻¹ ^ 2 = (2 : ℝ) := by
      rw [inv_div, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsq2]
    norm_num
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (le_of_lt cessna172Params.hV_max) hle 4
  linarith

end Papers.arxiv_2304_06499
