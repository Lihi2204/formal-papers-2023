module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00730.CbfvTheory
public import Papers.arxiv_2312_00730.ImplicitPicCharge
public import Papers.arxiv_2312_00730.TimeStepBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Source Discrepancy Counterexamples
Genuine-carrier counterexamples for all compiled source discrepancies in Ricketson and Chacón
(`arXiv:2312.00730v1`, `paperdraftFLR.tex`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry
open scoped RealInnerProductSpace

private noncomputable def e0 : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
private noncomputable def e1 : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 1
private noncomputable def e2 : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 2
private lemma basis0_eq : EuclideanSpace.basisFun (Fin 3) ℝ 0 = e0 := rfl
private lemma hf3 : IsRightHandedFrame3 e0 e1 e2 := isRightHandedFrame3_basisFun

private lemma norm_sq_e01 (a b : ℝ) : ‖a • e0 + b • e1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, hf3.inner_t_t, hf3.inner_t_n,
    hf3.inner_n_t, hf3.inner_n_n]; ring

private lemma norm_two_e0 : ‖(2 : ℝ) • e0‖ = 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), hf3.norm_t, mul_one]

private lemma unitDir_two_e0 : unitDir ((2 : ℝ) • e0) = e0 := by
  rw [unitDir_def, norm_two_e0, smul_smul]; norm_num

private lemma e2_add_smul_e0_inj {a b : ℝ} (h : e2 + a • e0 = e2 + b • e0) : a = b := by
  have hd := congrArg (fun v : E3 ↦ ⟪v, e0⟫) h
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hf3.inner_b_t, hf3.inner_t_t] at hd; linarith

/-! ### Erratum 1: Printed `cbfvGSource` (`v_∥ / v_⊥`) vs. Eq. (6) -/

private lemma gyroVelocity_concrete_perp (φ : ℝ) :
    perpPart e2 (gyroVelocity e2 ((2 : ℝ) • e0) 1 1 φ) =
      (2 + Real.cos φ) • e0 + (-Real.sin φ) • e1 ∧
      ‖perpPart e2 (gyroVelocity e2 ((2 : ℝ) • e0) 1 1 φ)‖ =
        Real.sqrt (5 + 4 * Real.cos φ) := by
  have hp : perpPart e2 (gyroVelocity e2 ((2 : ℝ) • e0) 1 1 φ) =
      (2 + Real.cos φ) • e0 + (-Real.sin φ) • e1 := by
    rw [show gyroVelocity e2 ((2 : ℝ) • e0) 1 1 φ = (1 : ℝ) • e2 +
        ((2 + Real.cos φ) • e0 + (-Real.sin φ) • e1) by
      rw [gyroVelocity_def, unitDir_two_e0, hf3.cross3_t_b]; module, perpPart_add,
      perpPart_smul_self hf3.norm_b, zero_add, perpPart_def, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hf3.inner_t_b, hf3.inner_n_b]; module
  exact ⟨hp, by rw [← Real.sqrt_sq (norm_nonneg _), hp, norm_sq_e01]; congr 1
                linear_combination Real.sin_sq_add_cos_sq φ⟩

private lemma perp_gyro0 : ‖perpPart e2 (gyroVelocity e2 ((2 : ℝ) • e0) 1 1 0)‖ = 3 := by
  rw [(gyroVelocity_concrete_perp 0).2, Real.cos_zero,
    show (5 + 4 * (1 : ℝ)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma cbfvGSource_concrete_eq (vPerp : ℝ) :
    cbfvGSource e2 e2 ((2 : ℝ) • e0) 1 vPerp 1 2 = e2 + (8 / vPerp) • e0 := by
  rw [cbfvGSource_def]; dsimp only
  rw [unitDir_two_e0, parallelPart_def, perpPart_def, real_inner_self_eq_norm_sq, hf3.norm_b]
  simp only [one_pow, one_smul, sub_self, inner_zero_left, inner_zero_right, zero_smul, smul_zero,
    add_zero, zero_add, mul_one, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (2 : ℝ) > 1) h]; norm_num; module

/-- **Erratum 1a (`paperdraftFLR.tex:124`, Eq. (3) vs. Eq. (6))**: printed `cbfvGSource`
(`v_∥ / v_⊥`) varies with gyrophase `φ`, violating `⟨G⟩ = G` in Eq. (6). -/
theorem exists_cbfvGSource_not_gyroInvariant :
    ∃ (FB b vE : E3) (vPar u : ℝ),
      ‖b‖ = 1 ∧ ⟪vE, b⟫ = 0 ∧ 0 < u ∧ u < ‖vE‖ ∧ vPar ≠ 0 ∧ ⟪FB, b⟫ ≠ 0 ∧
      cbfvGSource FB b vE vPar ‖perpPart b (gyroVelocity b vE vPar u 0)‖ u ‖vE‖ ≠
        cbfvGSource FB b vE vPar ‖perpPart b (gyroVelocity b vE vPar u Real.pi)‖ u ‖vE‖ ∧
      (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          cbfvGSource FB b vE vPar ‖perpPart b (gyroVelocity b vE vPar u φ)‖ u ‖vE‖ ≠
        cbfvGSource FB b vE vPar ‖perpPart b (gyroVelocity b vE vPar u 0)‖ u ‖vE‖ := by
  let vE : E3 := (2 : ℝ) • e0; let g : ℝ → ℝ := fun φ ↦ 8 / Real.sqrt (5 + 4 * Real.cos φ)
  have hpos (φ : ℝ) : 1 ≤ 5 + 4 * Real.cos φ := by linarith [Real.neg_one_le_cos φ]
  have hg_c : Continuous g := continuous_const.div (Continuous.sqrt (by fun_prop))
    fun φ ↦ Real.sqrt_ne_zero'.mpr (by linarith [hpos φ])
  have hg_ge (φ : ℝ) : 8 / 3 ≤ g φ := div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (by linarith [hpos φ]))
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.cos_le_one φ]⟩)
  have hp := intervalIntegral.integral_pos Real.two_pi_pos
    (hg_c.sub continuous_const).continuousOn (fun φ _ ↦ sub_nonneg.mpr (hg_ge φ))
    ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
      by dsimp only [Pi.sub_apply, g]; rw [Real.cos_pi]; norm_num⟩
  change 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ - 8 / 3 at hp
  rw [intervalIntegral.integral_sub (hg_c.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_pos] at hp
  refine ⟨e2, e2, vE, 1, 1, hf3.norm_b, by rw [real_inner_smul_left, hf3.inner_t_b, mul_zero],
    zero_lt_one, by rw [norm_two_e0]; norm_num, one_ne_zero,
    by rw [real_inner_self_eq_norm_sq, hf3.norm_b]; norm_num, ?_, ?_⟩
  · rw [norm_two_e0, perp_gyro0, (gyroVelocity_concrete_perp Real.pi).2, Real.cos_pi,
      show (5 + 4 * (-1 : ℝ)) = 1 by norm_num, Real.sqrt_one, cbfvGSource_concrete_eq 3,
      cbfvGSource_concrete_eq 1]
    exact fun h ↦ by have := e2_add_smul_e0_inj h; norm_num at this
  · rw [show (fun φ : ℝ ↦
        cbfvGSource e2 e2 vE 1 ‖perpPart e2 (gyroVelocity e2 vE 1 1 φ)‖ 1 ‖vE‖) =
        fun φ : ℝ ↦ e2 + g φ • e0 from funext fun φ ↦ by
          rw [norm_two_e0, (gyroVelocity_concrete_perp φ).2, cbfvGSource_concrete_eq],
      norm_two_e0, perp_gyro0, cbfvGSource_concrete_eq 3,
      intervalIntegral.integral_add intervalIntegrable_const _, intervalIntegral.integral_const,
      sub_zero, intervalIntegral.integral_smul_const, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    · intro h; have hd := e2_add_smul_e0_inj h
      rw [inv_mul_eq_div, div_eq_iff Real.two_pi_pos.ne'] at hd; linarith
    · exact (hg_c.smul continuous_const).intervalIntegrable _ _

/-- **Erratum 1b (`paperdraftFLR.tex:124`, Eq. (3) vs. Eq. (6))**: evaluating printed
`cbfvGSource` at `φ = 0` (`v_⊥ = ‖v_E‖ + u`) violates `⟨F_eff⟩ = F_B` in Eq. (6). -/
theorem exists_cbfvGSource_printed_gyroAverage_ne_FB :
    ∃ (FB b vE : E3) (vPar u : ℝ),
      ‖b‖ = 1 ∧ ⟪vE, b⟫ = 0 ∧ 0 < u ∧ u < ‖vE‖ ∧ vPar ≠ 0 ∧ ⟪FB, b⟫ ≠ 0 ∧
      let GPrinted :=
        cbfvGSource FB b vE vPar ‖perpPart b (gyroVelocity b vE vPar u 0)‖ u ‖vE‖
      (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          cbfvEffectiveForce (gyroVelocity b vE vPar u φ) GPrinted b ≠ FB := by
  let vE : E3 := (2 : ℝ) • e0
  let GRep := cbfvGSourceRepaired e2 e2 vE 1 1 ‖vE‖
  let GPrint := cbfvGSource e2 e2 vE 1 ‖perpPart e2 (gyroVelocity e2 vE 1 1 0)‖ 1 ‖vE‖
  have hpos (φ : ℝ) : 0 < 5 + 4 * Real.cos φ := by linarith [Real.neg_one_le_cos φ]
  have hvsp (φ : ℝ) : gyroVelocity e2 vE 1 1 φ =
      (1 : ℝ) • e2 + perpPart e2 (gyroVelocity e2 vE 1 1 φ) := by
    rw [(gyroVelocity_concrete_perp φ).1, gyroVelocity_def, unitDir_two_e0, hf3.cross3_t_b]
    module
  have hvp_ne (φ : ℝ) : perpPart e2 (gyroVelocity e2 vE 1 1 φ) ≠ 0 := fun h ↦
    Real.sqrt_ne_zero'.mpr (hpos φ) (by rw [← (gyroVelocity_concrete_perp φ).2, h, norm_zero])
  have hvp_sq (φ : ℝ) : ‖perpPart e2 (gyroVelocity e2 vE 1 1 φ)‖ ^ 2 = 5 + 4 * Real.cos φ := by
    rw [(gyroVelocity_concrete_perp φ).2, Real.sq_sqrt (hpos φ).le]
  have hcont_f (G : E3) : Continuous
      fun φ ↦ cbfvEffectiveForce (gyroVelocity e2 vE 1 1 φ) G e2 := by
    have hc : Continuous fun φ : ℝ ↦ (2 + Real.cos φ) • e0 + (-Real.sin φ) • e1 := by fun_prop
    rw [show (fun φ ↦ cbfvEffectiveForce (gyroVelocity e2 vE 1 1 φ) G e2) = fun φ ↦ G -
        ((1 * ⟪G, e2⟫ + ⟪(2 + Real.cos φ) • e0 + (-Real.sin φ) • e1, perpPart e2 G⟫) /
          (5 + 4 * Real.cos φ)) • ((2 + Real.cos φ) • e0 + (-Real.sin φ) • e1) from funext
      fun φ ↦ by rw [hvsp φ, cbfvEffectiveForce_decomp hf3.norm_b (inner_perpPart_self
        hf3.norm_b _) (hvp_ne φ) 1 G, hvp_sq φ, (gyroVelocity_concrete_perp φ).1]]
    exact continuous_const.sub (((continuous_const.add (hc.inner continuous_const)).div
      (by fun_prop) fun φ ↦ (hpos φ).ne').smul hc)
  have hc₀_avg : (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ ^ 2 / (5 + 4 * Real.cos φ) = 1 / 8 := by
    have h := integral_sin_sq_div (r := 1 / 2) (by norm_num)
    rw [show (fun φ ↦ Real.sin φ ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) * Real.cos φ)) =
        fun φ ↦ 4 * (Real.sin φ ^ 2 / (5 + 4 * Real.cos φ)) from funext fun φ ↦ by
          field_simp [(hpos φ).ne']; ring, intervalIntegral.integral_const_mul] at h; linarith
  have hc₀_eq (φ : ℝ) : ⟪e0, cbfvEffectiveForce (gyroVelocity e2 vE 1 1 φ) e0 e2⟫ =
      Real.sin φ ^ 2 / (5 + 4 * Real.cos φ) := by
    rw [real_inner_comm, hvsp φ, cbfvEffectiveForce_decomp hf3.norm_b
        (inner_perpPart_self hf3.norm_b _) (hvp_ne φ) 1 e0, hf3.inner_t_b, mul_zero, zero_add,
      hvp_sq φ, show perpPart e2 e0 = e0 by rw [perpPart_def, hf3.inner_t_b, zero_smul, sub_zero],
      (gyroVelocity_concrete_perp φ).1, inner_sub_left, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hf3.inner_t_t, hf3.inner_n_t]
    simp only [mul_one, mul_zero, add_zero]; rw [div_mul_eq_mul_div, one_sub_div (hpos φ).ne']
    congr 1; linear_combination -Real.sin_sq_add_cos_sq φ
  have hsplit : (fun φ ↦ cbfvEffectiveForce (gyroVelocity e2 vE 1 1 φ) GPrint e2) =
      fun φ ↦ cbfvEffectiveForce (gyroVelocity e2 vE 1 1 φ) GRep e2 +
        (-4 / 3 : ℝ) • cbfvEffectiveForce (gyroVelocity e2 vE 1 1 φ) e0 e2 := funext fun φ ↦ by
    rw [show GPrint = GRep + (-4 / 3 : ℝ) • e0 by
        dsimp only [GPrint, GRep]; rw [norm_two_e0, perp_gyro0, cbfvGSourceRepaired_def,
          cbfvGSource_concrete_eq 3, cbfvGSource_concrete_eq 2,
          show (8 / 3 : ℝ) = 8 / 2 + (-4 / 3) by norm_num, add_smul]; abel,
      cbfvEffectiveForce_def, cbfvEffectiveForce_def, cross3_add_left, cross3_add_right,
      smul_add, cross3_smul_left, cross3_smul_right, smul_comm _ (-4 / 3 : ℝ),
      ← cbfvEffectiveForce_def, ← cbfvEffectiveForce_def]
  have hvE_b : ⟪vE, e2⟫ = 0 := by rw [real_inner_smul_left, hf3.inner_t_b, mul_zero]
  refine ⟨e2, e2, vE, 1, 1, hf3.norm_b, hvE_b, zero_lt_one, by rw [norm_two_e0]; norm_num,
    one_ne_zero, by rw [real_inner_self_eq_norm_sq, hf3.norm_b]; norm_num, ?_⟩; dsimp only
  rw [hsplit, intervalIntegral.integral_add ((hcont_f GRep).intervalIntegrable _ _) _, smul_add,
    cbfvEffectiveForce_gyroAverage_eq hf3.norm_b hvE_b
      (by rw [← norm_ne_zero_iff, norm_two_e0]; norm_num) zero_lt_one
      (by rw [norm_two_e0]; norm_num) 1 e2, intervalIntegral.integral_smul]
  · intro h; have hd := congrArg (innerSL ℝ e0) h
    rw [map_add, map_smul, map_smul,
      ← (innerSL ℝ e0).intervalIntegral_comp_comm ((hcont_f e0).intervalIntegrable _ _)] at hd
    simp only [innerSL_apply_apply, smul_eq_mul] at hd
    rw [show (fun x : ℝ ↦ ⟪e0, cbfvEffectiveForce (gyroVelocity e2 vE 1 1 x) e0 e2⟫) =
      fun φ ↦ Real.sin φ ^ 2 / (5 + 4 * Real.cos φ) from funext hc₀_eq] at hd; linarith [hc₀_avg]
  · exact (Continuous.smul (f := fun _ : ℝ ↦ (-4 / 3 : ℝ)) continuous_const
      (hcont_f e0)).intervalIntegrable _ _

/-! ### Erratum 2: Unscaled Eq. (8) & `picFlrCurrentDensity` Continuity Failure -/

/-- **Erratum 2a (`paperdraftFLR.tex:182-187`, Eq. (8))**: omitting `Δt` from particle updates
and `q_p` from current deposition violates `picTotalEnergy` conservation on
`periodicFinDiffOps 2 1`. -/
theorem exists_unscaled_picCbfv_energy_nonconservation :
    ∃ (S : E3 → ℝ) (xGrid : Fin 2 → E3) (cellVol ε₀ dt : ℝ) (q m : Fin 1 → ℝ)
      (BHalf : Fin 1 → E3) (s₀ s₁ : Fin 1 → ParticleState) (φ₀ φ₁ : Fin 2 → ℝ)
      (E₀ E₁ j : Fin 2 → E3),
      (∀ x y, S (x - y) = S (y - x)) ∧
      0 < cellVol ∧ 0 < ε₀ ∧ 0 < dt ∧ (∀ p, 0 < m p) ∧ (∀ p, q p ≠ 0) ∧
      (∀ p, BHalf p ≠ 0) ∧ E₀ ≠ E₁ ∧
      (∀ p, (s₁ p).x = (s₀ p).x + halfStepVec (s₀ p).v (s₁ p).v) ∧
      (∀ p, (s₁ p).v = (s₀ p).v + (q p / m p) •
        ((∑ i, S (halfStepVec (s₀ p).x (s₁ p).x - xGrid i) • halfStepVec (E₀ i) (E₁ i)) +
          cross3 (halfStepVec (s₀ p).v (s₁ p).v) (BHalf p))) ∧
      (∀ i, E₀ i = -(periodicFinDiffOps 2 1).grad φ₀ i) ∧
      (∀ i, E₁ i = -(periodicFinDiffOps 2 1).grad φ₁ i) ∧
      (∀ i, (periodicFinDiffOps 2 1).laplacian φ₁ i = (periodicFinDiffOps 2 1).laplacian φ₀ i +
        (dt / ε₀) * (periodicFinDiffOps 2 1).div j i) ∧
      (∀ i, j i = (1 / cellVol) •
        ∑ p, S (xGrid i - halfStepVec (s₀ p).x (s₁ p).x) • halfStepVec (s₀ p).v (s₁ p).v) ∧
      picTotalEnergy m s₁ ε₀ cellVol E₁ ≠ picTotalEnergy m s₀ ε₀ cellVol E₀ := by
  let ops := periodicFinDiffOps 2 1; let S : E3 → ℝ := fun x ↦ max 0 (1 - ‖x‖ ^ 2)
  let xGrid : Fin 2 → E3 := ![0, e0]; let q : Fin 1 → ℝ := fun _ ↦ 2
  let m : Fin 1 → ℝ := fun _ ↦ 1; let BHalf : Fin 1 → E3 := fun _ ↦ e2
  let φ₀ : Fin 2 → ℝ := fun _ ↦ 0; let φ₁ : Fin 2 → ℝ := ![0, 3 / 2]
  let j : Fin 2 → E3 := ![e0, 0]; let E₀ : Fin 2 → E3 := fun i ↦ -ops.grad φ₀ i
  let E₁ : Fin 2 → E3 := fun i ↦ -ops.grad φ₁ i
  let s₀ : Fin 1 → ParticleState := fun _ ↦ ⟨(-1 / 2 : ℝ) • e0, (7 / 4 : ℝ) • e0 + (1 : ℝ) • e1⟩
  let s₁ : Fin 1 → ParticleState := fun _ ↦ ⟨(1 / 2 : ℝ) • e0, (1 / 4 : ℝ) • e0 + (-1 : ℝ) • e1⟩
  have hxH (p : Fin 1) : halfStepVec (s₀ p).x (s₁ p).x = 0 := by
    rw [halfStepVec_def]; dsimp only [s₀, s₁]; module
  have hvH (p : Fin 1) : halfStepVec (s₀ p).v (s₁ p).v = e0 := by
    rw [halfStepVec_def]; dsimp only [s₀, s₁]; module
  have hS0 : S (0 - xGrid 0) = 1 := by simp [S, xGrid]
  have hS1 : S (0 - xGrid 1) = 0 := by simp [S, xGrid, hf3.norm_t]
  have hE₀ (i : Fin 2) : E₀ i = 0 := by simp [E₀, ops, periodicFinDiffOps_grad, φ₀]
  have hE₁ : E₁ 0 = (-3 / 2 : ℝ) • e0 ∧ E₁ 1 = (3 / 2 : ℝ) • e0 := by
    simp only [E₁, ops, periodicFinDiffOps_grad, basis0_eq]
    exact ⟨by simp [φ₁, neg_div], by simp [φ₁]⟩
  refine ⟨S, xGrid, 1, 1, 3, q, m, BHalf, s₀, s₁, φ₀, φ₁, E₀, E₁, j,
    fun x y ↦ by simp only [S, norm_sub_rev], zero_lt_one, zero_lt_one, by norm_num,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num [q],
    fun _ h ↦ by have := congrArg norm h; rw [hf3.norm_b, norm_zero] at this; norm_num at this,
    fun h ↦ by have hd := congrArg (fun E : Fin 2 → E3 ↦ ⟪E 0, e0⟫) h; rw [hE₀ 0, hE₁.1,
      inner_zero_left, real_inner_smul_left, hf3.inner_t_t] at hd; norm_num at hd,
    fun p ↦ by rw [hvH p]; dsimp only [s₀, s₁]; module,
    fun p ↦ by rw [hxH p, hvH p, Fin.sum_univ_two, hS0, hS1, one_smul, zero_smul, add_zero,
      halfStepVec_def, hE₀ 0, hE₁.1, zero_add, smul_smul]; simp only [q, m, BHalf, hf3.cross3_t_b,
      s₀, s₁]; norm_num; module,
    fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [periodicFinDiffOps_laplacian, periodicFinDiffOps_laplacian,
      periodicFinDiffOps_div, basis0_eq]
    rcases i with ⟨i, hi⟩; interval_cases i <;>
      [rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl]; rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl]] <;>
      simp only [Fin.reduceAdd, Fin.reduceSub, φ₀, φ₁, j, Matrix.cons_val_zero,
        Matrix.cons_val_one, hf3.inner_t_t, inner_zero_left] <;> norm_num
  · rw [one_div, inv_one, one_smul, Fin.sum_univ_one, hxH 0, hvH 0,
      show S (xGrid i - 0) = S (0 - xGrid i) by simp only [S, norm_sub_rev]]
    rcases i with ⟨i, hi⟩; interval_cases i <;>
      [rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, hS0, one_smul];
        rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, hS1, zero_smul]] <;> rfl
  · rw [picTotalEnergy_def, picTotalEnergy_def, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.sum_univ_two, hE₀ 0, hE₀ 1, hE₁.1, hE₁.2]
    simp only [m, norm_zero, norm_smul, Real.norm_eq_abs, hf3.norm_t, mul_one, sq_abs]
    dsimp only [s₀, s₁]; rw [norm_sq_e01, norm_sq_e01]; norm_num

private noncomputable def per2S (x : E3) : ℝ := if |⟪x, e0⟫| ≤ 1 / 2 then 1 else 0
private noncomputable def per2STilde (x : E3) : ℝ :=
  max 0 (1 - |⟪x, e0⟫|) + max 0 (1 - |(|⟪x, e0⟫| - 2)|)

private lemma per2STilde_lt1 {x : E3} (hx : |⟪x, e0⟫| < 1) : per2STilde x = 1 - |⟪x, e0⟫| := by
  dsimp only [per2STilde]; rw [max_eq_right (by linarith), max_eq_left (by
    rw [abs_of_neg (sub_neg.mpr (by linarith))]; linarith [abs_nonneg ⟪x, e0⟫]), add_zero]

private lemma isSubstepChargeBalanced_per2 {y₀ y₁ : E3}
    (hcell : (0 < ⟪y₀, e0⟫ ∧ ⟪y₀, e0⟫ < 1 ∧ 0 < ⟪y₁, e0⟫ ∧ ⟪y₁, e0⟫ < 1) ∨
      (1 < ⟪y₀, e0⟫ ∧ ⟪y₀, e0⟫ < 2 ∧ 1 < ⟪y₁, e0⟫ ∧ ⟪y₁, e0⟫ < 2)) :
    IsSubstepChargeBalanced (periodicFinDiffOps 2 1) per2S per2STilde
      (fun i : Fin 2 ↦ ((i : ℝ) + 1 / 2) • e0) (fun i : Fin 2 ↦ (i : ℝ) • e0) y₀ y₁ := by
  rw [isSubstepChargeBalanced_def]; intro i; set yH := halfStepVec y₀ y₁
  have hyH : ⟪yH, e0⟫ = (⟪y₀, e0⟫ + ⟪y₁, e0⟫) / 2 := by
    simp only [yH, halfStepVec_def, real_inner_smul_left, inner_add_left]; ring
  have hS1 (c : ℝ) (hc : |c - ⟪yH, e0⟫| ≤ 1 / 2) : per2S (c • e0 - yH) = 1 := ite_eq_left_iff.mpr
    fun h ↦ absurd (by rwa [inner_sub_left, real_inner_smul_left, hf3.inner_t_t, mul_one]) h
  have hS0 (c : ℝ) (hc : 1 / 2 < |c - ⟪yH, e0⟫|) : per2S (c • e0 - yH) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt
      (by rwa [inner_sub_left, real_inner_smul_left, hf3.inner_t_t, mul_one]))
  rw [periodicFinDiffOps_div, basis0_eq]; simp only [real_inner_smul_left, inner_sub_left]
  rcases hcell with ⟨h0a, h0b, h1a, h1b⟩ | ⟨h0a, h0b, h1a, h1b⟩
  · have hs0 := hS1 (1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hs1 := hS0 (3 / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have h01 (y : E3) (ha : 0 < ⟪y, e0⟫) (hb : ⟪y, e0⟫ < 1) : per2STilde (-y) = 1 - ⟪y, e0⟫ ∧
        per2STilde (e0 - y) = ⟪y, e0⟫ := by
      have h1 : |⟪e0 - y, e0⟫| = 1 - ⟪y, e0⟫ := by
        rw [inner_sub_left, hf3.inner_t_t, abs_of_pos (by linarith)]
      exact ⟨by rw [per2STilde_lt1 (by rwa [inner_neg_left, abs_neg, abs_of_pos ha]),
          inner_neg_left, abs_neg, abs_of_pos ha],
        by rw [per2STilde_lt1 (by linarith), h1]; ring⟩
    rcases i with ⟨i, hi⟩; interval_cases i <;>
      [rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, show (0 : Fin 2) - 1 = 1 from rfl];
       rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl]]
    · norm_num; rw [(h01 y₁ h1a h1b).1, (h01 y₀ h0a h0b).1, hs0, hs1]; ring
    · norm_num; rw [(h01 y₁ h1a h1b).2, (h01 y₀ h0a h0b).2, hs0, hs1]; ring
  · have hs0 := hS0 (1 / 2) (by rw [abs_of_neg (by linarith)]; linarith)
    have hs1 := hS1 (3 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h12 (y : E3) (ha : 1 < ⟪y, e0⟫) (hb : ⟪y, e0⟫ < 2) : per2STilde (-y) = ⟪y, e0⟫ - 1 ∧
        per2STilde (e0 - y) = 2 - ⟪y, e0⟫ := by
      have h1 : |⟪e0 - y, e0⟫| = ⟪y, e0⟫ - 1 := by
        rw [inner_sub_left, hf3.inner_t_t, abs_of_neg (by linarith)]; ring
      refine ⟨?_, by rw [per2STilde_lt1 (by linarith), h1]; ring⟩
      dsimp only [per2STilde]; rw [inner_neg_left, abs_neg, abs_of_pos (by linarith),
        max_eq_left (by linarith), zero_add, abs_of_neg (sub_neg.mpr hb),
        max_eq_right (by linarith)]; ring
    rcases i with ⟨i, hi⟩; interval_cases i <;>
      [rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, show (0 : Fin 2) - 1 = 1 from rfl];
       rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl]]
    · norm_num; rw [(h12 y₁ h1a h1b).1, (h12 y₀ h0a h0b).1, hs0, hs1]; ring
    · norm_num; rw [(h12 y₁ h1a h1b).2, (h12 y₀ h0a h0b).2, hs0, hs1]; ring

/-- **Erratum 2b (`paperdraftFLR.tex:383, 390-393`, Sec. 3.2)**:
`picFlrCurrentDensity` violates discrete continuity `ρ¹ = ρ⁰ - Δt ∇_h · j` on a
nonzero-gyroradius (`0 < ρ₀, ρ₁, ρHalf`) step whose gyrosamples all satisfy
`IsSubstepChargeBalanced`. -/
theorem exists_picFlrCurrentDensity_charge_nonconservation :
    ∃ (S STilde : E3 → ℝ) (cellVol dt : ℝ) (q : Fin 1 → ℝ) (b n₁ xc₀ xc₁ vHalf : Fin 1 → E3)
      (ρ₀ ρ₁ : Fin 1 → ℝ) (xGrid xHalfGrid : Fin 2 → E3),
      (∀ x y, S (x - y) = S (y - x)) ∧ (∀ x y, STilde (x - y) = STilde (y - x)) ∧
      0 < cellVol ∧ 0 < dt ∧ (∀ p, q p ≠ 0) ∧
      (∀ p, ‖b p‖ = 1) ∧ (∀ p, ‖n₁ p‖ = 1) ∧ (∀ p, ⟪n₁ p, b p⟫ = 0) ∧
      (∀ p, 0 < ρ₀ p) ∧ (∀ p, 0 < ρ₁ p) ∧ (∀ p, xc₁ p = xc₀ p + dt • vHalf p) ∧
      (∀ p, ∀ k ∈ Finset.range 4,
        IsSubstepChargeBalanced (periodicFinDiffOps 2 1) S STilde xGrid xHalfGrid
          (xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) 4 k)
          (xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) 4 k)) ∧
      picFlrChargeDensity STilde cellVol q xc₁ ρ₁ b n₁ 4 xHalfGrid ≠
        fun i ↦ picFlrChargeDensity STilde cellVol q xc₀ ρ₀ b n₁ 4 xHalfGrid i -
          dt * (periodicFinDiffOps 2 1).div (picFlrCurrentDensity S cellVol q vHalf
            (fun p ↦ halfStepVec (xc₀ p) (xc₁ p)) (fun p ↦ (ρ₀ p + ρ₁ p) / 2)
            b n₁ 4 xGrid) i := by
  let xG := fun i : Fin 2 ↦ ((i : ℝ) + 1 / 2) • e0; let vH := fun _ : Fin 1 ↦ (1 / 16 : ℝ) • e0
  let xH : Fin 2 → E3 := fun i ↦ (i : ℝ) • e0; let q : Fin 1 → ℝ := fun _ ↦ 1
  let b : Fin 1 → E3 := fun _ ↦ e2; let n₁ : Fin 1 → E3 := fun _ ↦ e0
  let xc₀ := fun _ : Fin 1 ↦ (17 / 16 : ℝ) • e0; let xc₁ := fun _ : Fin 1 ↦ (9 / 8 : ℝ) • e0
  let ρ₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4; let ρ₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hdir (k : ℕ) : ⟪gyroSampleDir e2 e0 4 k, e0⟫ = Real.cos (2 * Real.pi * (k : ℝ) / 4) := by
    rw [gyroSampleDir_def, rodriguesRotate_of_inner_eq_zero hf3.inner_t_b, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hf3.inner_t_t, hf3.cross3_t_b, inner_neg_left,
      hf3.inner_n_t, neg_zero, mul_zero, add_zero, mul_one]; norm_cast
  have ⟨hd0, hd1, hd2, hd3⟩ : ⟪gyroSampleDir e2 e0 4 0, e0⟫ = 1 ∧
      ⟪gyroSampleDir e2 e0 4 1, e0⟫ = 0 ∧ ⟪gyroSampleDir e2 e0 4 2, e0⟫ = -1 ∧
      ⟪gyroSampleDir e2 e0 4 3, e0⟫ = 0 :=
    ⟨by rw [gyroSampleDir_zero, hf3.inner_t_t],
     by rw [hdir, show 2 * Real.pi * ((1 : ℕ) : ℝ) / 4 = Real.pi / 2 by push_cast; ring,
       Real.cos_pi_div_two],
     by rw [hdir, show 2 * Real.pi * ((2 : ℕ) : ℝ) / 4 = Real.pi by push_cast; ring, Real.cos_pi],
     by rw [hdir, show 2 * Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi + Real.pi / 2 by push_cast; ring,
       Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]⟩
  have ha (c ρ : ℝ) (k : ℕ) : ⟪(c • e0) + ρ • gyroSampleDir e2 e0 4 k - xH 1, e0⟫ =
      c - 1 + ρ * ⟪gyroSampleDir e2 e0 4 k, e0⟫ := by
    simp only [xH, Fin.val_one, Nat.cast_one, one_smul, inner_sub_left, inner_add_left,
      real_inner_smul_left, hf3.inner_t_t]; ring
  have hrho (c ρ : ℝ) (h1 : |c - 1 + ρ| < 1) (h2 : |c - 1| < 1) (h3 : |c - 1 - ρ| < 1) :
      picFlrChargeDensity per2STilde 1 q (fun _ ↦ c • e0) (fun _ ↦ ρ) b n₁ 4 xH 1 =
        (4 - |c - 1 + ρ| - 2 * |c - 1| - |c - 1 - ρ|) / 4 := by
    rw [picFlrChargeDensity_def, Fin.sum_univ_one]; simp only [q, one_div, inv_one, one_mul,
      Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, b, n₁]
    rw [per2STilde_lt1 (by rw [ha c ρ 0, hd0, mul_one]; exact h1),
      per2STilde_lt1 (by rw [ha c ρ 1, hd1, mul_zero, add_zero]; exact h2),
      per2STilde_lt1 (by rw [ha c ρ 2, hd2, mul_neg_one, ← sub_eq_add_neg]; exact h3),
      per2STilde_lt1 (by rw [ha c ρ 3, hd3, mul_zero, add_zero]; exact h2),
      ha c ρ 0, ha c ρ 1, ha c ρ 2, ha c ρ 3, hd0, hd1, hd2, hd3]
    simp only [mul_one, mul_zero, add_zero, mul_neg, ← sub_eq_add_neg]; ring
  have hjv (i : Fin 2) (k : ℕ) :
      ⟪halfStepVec (xc₀ 0) (xc₁ 0) + ((ρ₀ 0 + ρ₁ 0) / 2) • gyroSampleDir e2 e0 4 k - xG i, e0⟫ =
        19 / 32 - (i : ℝ) + (3 / 8 : ℝ) * ⟪gyroSampleDir e2 e0 4 k, e0⟫ := by
    simp only [halfStepVec_def, xc₀, xc₁, ρ₀, ρ₁, xG, inner_sub_left, inner_add_left,
      real_inner_smul_left, hf3.inner_t_t]; ring
  have hj (i : Fin 2) : picFlrCurrentDensity per2S 1 q vH (fun p ↦ halfStepVec (xc₀ p) (xc₁ p))
      (fun p ↦ (ρ₀ p + ρ₁ p) / 2) b n₁ 4 xG i =
      (((if |19 / 32 - (i : ℝ) + 3 / 8| ≤ 1 / 2 then (1 : ℝ) else 0) +
        (if |19 / 32 - (i : ℝ)| ≤ 1 / 2 then 1 else 0) +
        (if |19 / 32 - (i : ℝ) - 3 / 8| ≤ 1 / 2 then 1 else 0) +
        (if |19 / 32 - (i : ℝ)| ≤ 1 / 2 then 1 else 0)) / 64) • e0 := by
    rw [picFlrCurrentDensity_def, Fin.sum_univ_one, one_div, inv_one, one_smul]
    simp only [q, Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, per2S, b, n₁]; rw [hjv i 0, hjv i 1, hjv i 2, hjv i 3, hd0, hd1, hd2, hd3]
    simp only [mul_one, mul_zero, add_zero, mul_neg, ← sub_eq_add_neg, ← add_smul]
    dsimp only [vH]; module
  refine ⟨per2S, per2STilde, 1, 1, q, b, n₁, xc₀, xc₁, vH, ρ₀, ρ₁, xG, xH,
    fun x y ↦ by dsimp only [per2S]; rw [← neg_sub y x, inner_neg_left, abs_neg],
    fun x y ↦ by dsimp only [per2STilde]; rw [← neg_sub y x, inner_neg_left, abs_neg],
    zero_lt_one, zero_lt_one, fun _ ↦ one_ne_zero, fun _ ↦ hf3.norm_b, fun _ ↦ hf3.norm_t,
    fun _ ↦ hf3.inner_t_b, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by simp only [xc₀, xc₁, vH, one_smul]; module, fun p k hk ↦ ?_, fun h ↦ ?_⟩
  · rw [Finset.mem_range] at hk; interval_cases k <;> apply isSubstepChargeBalanced_per2 <;>
      simp only [xc₀, xc₁, ρ₀, ρ₁, b, n₁, inner_add_left, real_inner_smul_left,
        hf3.inner_t_t, mul_one] <;> [exact Or.inr (by rw [hd0]; norm_num);
        exact Or.inr (by rw [hd1]; norm_num); exact Or.inl (by rw [hd2]; norm_num);
        exact Or.inr (by rw [hd3]; norm_num)]
  · have h1 := congrArg (fun f : Fin 2 → ℝ ↦ f 1) h
    rw [hrho (9 / 8) (1 / 2) (by norm_num) (by norm_num) (by norm_num), hrho (17 / 16) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num), periodicFinDiffOps_div, basis0_eq,
      show (1 : Fin 2) - 1 = 0 from rfl, hj 1, hj 0, real_inner_smul_left,
      real_inner_smul_left, hf3.inner_t_t] at h1; norm_num at h1

/-! ### Erratum 3: Appendix C Sign and Exponent Mismatches -/

/-- **Erratum 3a (`paperdraftFLR.tex:931`, Appendix C, Eq. (72))**: printed Eq. (72) has `+`
instead of `-` before `(I - 2 vPerpHat vPerpHat) · (∇B)_⊥`. -/
theorem exists_printed_anomDrift_sign_mismatch :
    ∃ (b vPerp vE gradB : E3) (u vPar μ μEff tildeMu m Ωc : ℝ),
      ‖b‖ = 1 ∧ ⟪vPerp, b⟫ = 0 ∧ vPerp ≠ 0 ∧ ⟪vE, b⟫ = 0 ∧
      0 < ‖vE‖ ∧ ‖vE‖ ≤ u ∧ μ = μEff + tildeMu ∧ 0 < tildeMu ∧ 0 < m ∧ 0 < Ωc ∧
      let vMid := vPar • b + vPerp
      let G := cbfvGSourceRepaired (cbfvForceFB tildeMu gradB) b vE vPar u ‖vE‖
      anomalousGradBDrift b Ωc μ μEff m gradB (cbfvEffectiveForce vMid G b) ≠
        (tildeMu / (m * Ωc)) • cross3 b
          ((vPar / ‖vPerp‖) • (parallelPart b gradB • unitDir vPerp) +
            householderReflect (unitDir vPerp) (perpPart b gradB)) := by
  let vE : E3 := (1 / 2 : ℝ) • e1; have hvE : ‖vE‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hf3.norm_n, mul_one]
  have hvP : e0 ≠ 0 := fun h ↦ by simpa [hf3.norm_t] using congrArg norm h
  refine ⟨e2, e0, vE, e0, 1, 0, 2, 1, 1, 1, 1, hf3.norm_b, hf3.inner_t_b, hvP,
    by rw [real_inner_smul_left, hf3.inner_n_b, mul_zero], by rw [hvE]; norm_num,
    by rw [hvE]; norm_num, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩; dsimp only
  rw [anomalousGradBDrift_eq (vE := vE) (gradB := e0) hf3.norm_b hf3.inner_t_b hvP (u := 1)
      (vPar := 0) (μ := 2) (μEff := 1) (tildeMu := 1) (m := 1) (Ωc := 1) (by rw [hvE]; norm_num)
      (by rw [hvE]; norm_num) (by norm_num) one_ne_zero one_ne_zero, parallelPart_def,
    hf3.inner_t_b, show householderReflect (unitDir e0) (perpPart e2 e0) = -e0 by
      rw [unitDir_def, hf3.norm_t, div_one, one_smul, perpPart_def, hf3.inner_t_b, zero_smul,
        sub_zero, householderReflect_def, hf3.inner_t_t]; module,
    zero_div, zero_smul, zero_add, sub_neg_eq_add, zero_add, cross3_neg_right, hf3.cross3_b_t,
    show (1 / (1 * 1 : ℝ)) = 1 by norm_num, one_smul, one_smul]
  intro h; have hd := congrArg (fun v : E3 ↦ ⟪v, e1⟫) h
  rw [hf3.inner_n_n, inner_neg_left, hf3.inner_n_n] at hd; norm_num at hd

/-- **Erratum 3b (`paperdraftFLR.tex:935`, Appendix C, Eq. (73))**: the printed denominator for
`tildeMu` uses `Δt^4` instead of `Δt^2`, giving `1 / 5 ≠ 1 / 2 = tildeMuCN 1 2 1`. -/
theorem exists_printed_tildeMu_exponent_mismatch :
    ∃ Ωc dt μ : ℝ, 0 < Ωc ∧ 0 < dt ∧ 0 < μ ∧
      ((Ωc ^ 2 * dt ^ 2 / 4) / (1 + Ωc ^ 2 * dt ^ 4 / 4)) * μ = 1 / 5 ∧
      tildeMuCN Ωc dt μ = 1 / 2 ∧
      ((Ωc ^ 2 * dt ^ 2 / 4) / (1 + Ωc ^ 2 * dt ^ 4 / 4)) * μ ≠ tildeMuCN Ωc dt μ :=
  ⟨1, 2, 1, zero_lt_one, by norm_num, zero_lt_one, by norm_num,
    by rw [tildeMuCN_def]; norm_num, by rw [tildeMuCN_def]; norm_num⟩

end Papers.arxiv_2312_00730
