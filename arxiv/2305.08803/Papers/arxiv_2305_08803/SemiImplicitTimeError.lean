module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Kirsten, Luca Saluzzi, "A
   multilinear HJB-POD method for the optimal control of PDEs", arXiv:2305.08803 (v1),
   https://arxiv.org/abs/2305.08803. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08803.SemiImplicitDiscretization

/-!
# Semilinear Time- and Control-Discretization Error Bounds (Section 6)

This module formalizes the full-order semilinear time- and control-discretization error bounds
connecting continuous Carathéodory trajectories (`valueFunction`) to the variable-first-step
semi-implicit scheme (`fullContSemiImplicitHJB`, `varStepCost`) needed in Section 6 Theorem 1
of Gerhard Kirsten and Luca Saluzzi, *A multilinear HJB-POD method for the optimal control of PDEs*
(`arXiv:2305.08803v1`).

## Main declarations

- `semiImplicitTimeErrorConst`, `semiImplicitCtrlErrorConst`: explicit error constants
  multiplying `Δt` and `∫_s^T ctrl_err(τ) dτ`.
- `semilinear_trajectory_increment_le`: state increment bound `‖y b - y a‖ ≤ (b - a) * M_tot`.
- `semilinear_abs_costFunctional_sub_varStepCost_le`: unified continuous-vs-semi-implicit Bolza
  cost bound on `[s, T]`.
- `semilinear_bddBelow_achievableCosts`, `valueFunction_le_fullContSemiImplicitHJB_add`: lower
  boundedness of `achievableCosts` and upper bound `valueFunction ≤ fullContSemiImplicitHJB + C Δt`.

## Source correspondence

- `KS_JSC.tex` lines 1056–1093 (Section 6, Theorem 1).
-/

public section

namespace Papers.arxiv_2305_08803

open Finset Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

section TimeAndControlDiscretization

/-- Explicit time-discretization error constant multiplying `Δt` between `valueFunction` and
`fullContSemiImplicitHJB` for semilinear dynamics. -/
noncomputable def semiImplicitTimeErrorConst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T M_fnl L_fnl K_fnl L_L K_L L_g : ℝ) (L_mat : Matrix ι ι ℝ) (ζ_full : ℝ)
    (x : ι → ℝ) : ℝ :=
  let L_tot := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl
  let R_cont := semiImplicitContRadius t T M_fnl L_fnl L_mat x
  let M_tot := L_tot * R_cont + M_fnl
  let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
  let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
  let E_time_traj := Real.exp (A * (T - t)) * ζ_full * ((T - t) * (L_tot * M_tot + K_fnl))
  (T - t) * (L_L * M_tot + K_L) + ((T - t) * L_L + L_g) * E_time_traj

/-- Definitional expansion of `semiImplicitTimeErrorConst`. -/
theorem semiImplicitTimeErrorConst_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T M_fnl L_fnl K_fnl L_L K_L L_g : ℝ) (L_mat : Matrix ι ι ℝ) (ζ_full : ℝ)
    (x : ι → ℝ) :
    semiImplicitTimeErrorConst t T M_fnl L_fnl K_fnl L_L K_L L_g L_mat ζ_full x =
      let L_tot := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl
      let R_cont := semiImplicitContRadius t T M_fnl L_fnl L_mat x
      let M_tot := L_tot * R_cont + M_fnl
      let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
      let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
      let E_time_traj := Real.exp (A * (T - t)) * ζ_full * ((T - t) * (L_tot * M_tot + K_fnl))
      (T - t) * (L_L * M_tot + K_L) + ((T - t) * L_L + L_g) * E_time_traj := by rfl

/-- Explicit control-discretization error constant multiplying `∫ dist(u(τ), ū(τ)) dτ` between
`valueFunction` and `fullContSemiImplicitHJB`. -/
noncomputable def semiImplicitCtrlErrorConst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T L_fnl L_fu L_L L_Lu L_g : ℝ) (L_mat : Matrix ι ι ℝ) (ζ_full : ℝ) : ℝ :=
  let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
  let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
  ((T - t) * L_L + L_g) * (Real.exp (A * (T - t)) * ζ_full * L_fu) + L_Lu

/-- Definitional expansion of `semiImplicitCtrlErrorConst`. -/
theorem semiImplicitCtrlErrorConst_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T L_fnl L_fu L_L L_Lu L_g : ℝ) (L_mat : Matrix ι ι ℝ) (ζ_full : ℝ) :
    semiImplicitCtrlErrorConst t T L_fnl L_fu L_L L_Lu L_g L_mat ζ_full =
      let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
      let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
      ((T - t) * L_L + L_g) * (Real.exp (A * (T - t)) * ζ_full * L_fu) + L_Lu := by rfl

/-- Nonnegativity of `semiImplicitTimeErrorConst`. -/
theorem semiImplicitTimeErrorConst_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t T M_fnl L_fnl K_fnl L_L K_L L_g ζ_full : ℝ} (htT : t ≤ T) (hM : 0 ≤ M_fnl)
    (hL : 0 ≤ L_fnl) (hK : 0 ≤ K_fnl) (hLL : 0 ≤ L_L) (hKL : 0 ≤ K_L) (hLg : 0 ≤ L_g)
    (hζ : 0 ≤ ζ_full) (L_mat : Matrix ι ι ℝ) (x : ι → ℝ) :
    0 ≤ semiImplicitTimeErrorConst t T M_fnl L_fnl K_fnl L_L K_L L_g L_mat ζ_full x := by
  rw [semiImplicitTimeErrorConst_def, semiImplicitContRadius_def]
  have hT : 0 ≤ T - t := sub_nonneg.mpr htT
  positivity

/-- Nonnegativity of `semiImplicitCtrlErrorConst`. -/
theorem semiImplicitCtrlErrorConst_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t T L_fnl L_fu L_L L_Lu L_g ζ_full : ℝ} (htT : t ≤ T) (hLfu : 0 ≤ L_fu)
    (hLL : 0 ≤ L_L) (hLLu : 0 ≤ L_Lu) (hLg : 0 ≤ L_g) (hζ : 0 ≤ ζ_full)
    (L_mat : Matrix ι ι ℝ) :
    0 ≤ semiImplicitCtrlErrorConst t T L_fnl L_fu L_L L_Lu L_g L_mat ζ_full := by
  rw [semiImplicitCtrlErrorConst_def]
  have hT : 0 ≤ T - t := sub_nonneg.mpr htT
  positivity

private lemma semilinear_vec_norm_le {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    {t T M_fnl L_fnl : ℝ} (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    {U : Set U_sp} (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (z : EuclideanSpace ℝ ι) {u : U_sp} (hu : u ∈ U) {τ : ℝ} (hτ : τ ∈ Icc t T) :
    ‖WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp u τ)‖ ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl) * ‖z‖ + M_fnl := by
  let L_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat
  have heq : WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp u τ) =
      L_clm z + WithLp.toLp 2 (f_nl z.ofLp u τ - f_nl 0 u τ) + WithLp.toLp 2 (f_nl 0 u τ) := by
    ext i; simp [L_clm]; ring
  have h1 : ‖L_clm z‖ ≤ ‖L_clm‖ * ‖z‖ := L_clm.le_opNorm z
  have h2 : ‖WithLp.toLp 2 (f_nl z.ofLp u τ - f_nl 0 u τ)‖ ≤ L_fnl * ‖z‖ := by
    simpa [WithLp.toLp_ofLp] using hf_lip z.ofLp 0 u hu τ hτ
  have h3 := hf0 u hu τ hτ
  rw [heq]
  have htri : ‖L_clm z + WithLp.toLp 2 (f_nl z.ofLp u τ - f_nl 0 u τ) +
      WithLp.toLp 2 (f_nl 0 u τ)‖ ≤
      ‖L_clm z‖ + ‖WithLp.toLp 2 (f_nl z.ofLp u τ - f_nl 0 u τ)‖ +
        ‖WithLp.toLp 2 (f_nl 0 u τ)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Increment bound `‖y b - y a‖ ≤ (b - a) * (L_tot * R + M_fnl)` along any semilinear state
trajectory bounded by `R` on `[s, T]`. -/
theorem semilinear_trajectory_increment_le {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    {t s T M_fnl L_fnl R : ℝ} (hts : t ≤ s) (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (U : Set U_sp) (hL_fnl : 0 ≤ L_fnl)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    {x : EuclideanSpace ℝ ι} {u : ℝ → U_sp} {y : ℝ → EuclideanSpace ℝ ι}
    (hu_mem : ∀ τ ∈ Icc s T, u τ ∈ U)
    (hy : IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      s T x u y)
    (hy_bd : ∀ τ ∈ Icc s T, ‖y τ‖ ≤ R) {a b : ℝ} (hsa : s ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    ‖y b - y a‖ ≤ (b - a) * ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl) * R + M_fnl) := by
  let f_E : EuclideanSpace ℝ ι → U_sp → ℝ → EuclideanSpace ℝ ι :=
    fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ)
  obtain ⟨_, _, hf_int, hsol⟩ := isStateTrajectoryOn_iff.mp hy
  have h1 : IntervalIntegrable (fun τ ↦ f_E (y τ) (u τ) τ) volume s a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsa).mpr
      (hf_int.mono_set (Icc_subset_Icc_right (hab.trans hbT)))
  have h2 : IntervalIntegrable (fun τ ↦ f_E (y τ) (u τ) τ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf_int.mono_set (Icc_subset_Icc hsa hbT))
  have hdiff : y b - y a = ∫ τ in a..b, f_E (y τ) (u τ) τ := by
    rw [hsol b ⟨hsa.trans hab, hbT⟩, hsol a ⟨hsa, hab.trans hbT⟩, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  rw [hdiff]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun τ ↦ f_E (y τ) (u τ) τ)
    (C := (‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl) * R + M_fnl) fun τ hτ ↦ by
      rw [uIoc_of_le hab] at hτ
      have hτ_sT : τ ∈ Icc s T := ⟨hsa.trans hτ.1.le, hτ.2.trans hbT⟩
      have hbd := semilinear_vec_norm_le L_mat f_nl hf0 hf_lip (y τ) (hu_mem τ hτ_sT)
        ⟨hts.trans hτ_sT.1, hτ_sT.2⟩
      exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_left (hy_bd τ hτ_sT)
        (add_nonneg (norm_nonneg _) hL_fnl)) le_rfl)
  rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hnorm
  exact hnorm

private lemma semilinear_varStep_error_step {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    {t s T M_fnl L_fnl K_fnl L_fu : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t)
    (hs : s ∈ Ico t T) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (U : Set U_sp) (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1)
    (hL_fnl : 0 ≤ L_fnl) (hK_fnl : 0 ≤ K_fnl) (hL_fu : 0 ≤ L_fu)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_time : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u τ₁ - f_nl z u τ₂)‖ ≤ K_fnl * |τ₁ - τ₂|)
    (x : ι → ℝ) {u : ℝ → U_sp} {y : ℝ → EuclideanSpace ℝ ι}
    (hu_mem : ∀ τ ∈ Icc s T, u τ ∈ U)
    (hy : IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      s T (WithLp.toLp 2 x) u y)
    (hy_bd : ∀ τ ∈ Icc s T, ‖y τ‖ ≤ semiImplicitContRadius t T M_fnl L_fnl L_mat x)
    {u_disc : ℕ → U_sp} (hu_disc : ∀ k < varStepCount t T N_t s, u_disc k ∈ U)
    {ctrl_err : ℝ → ℝ} (hctrl_int : IntegrableOn ctrl_err (Icc s T))
    (hctrl_nn : ∀ τ ∈ Icc s T, 0 ≤ ctrl_err τ)
    (hf_ctrl : ∀ k < varStepCount t T N_t s,
      ∀ τ ∈ Ico (varStepGrid t T N_t s k) (varStepGrid t T N_t s (k + 1)), ∀ z : ι → ℝ,
        ‖WithLp.toLp 2 (f_nl z (u τ) τ - f_nl z (u_disc k) τ)‖ ≤ L_fu * ctrl_err τ)
    {k : ℕ} (hk : k < varStepCount t T N_t s) :
    let dt := Dynamics.timeGridStep t T N_t
    let ζ_full := max 1 (1 - dt * Matrix.lpLogNorm 2 L_mat)⁻¹
    let I := varStepGrid t T N_t s
    let z := varStepFullRollout t T N_t L_mat f_nl s x u_disc
    let L_tot := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl
    let M_tot := L_tot * semiImplicitContRadius t T M_fnl L_fnl L_mat x + M_fnl
    let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
    let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
    ‖y (I (k + 1)) - WithLp.toLp 2 (z (k + 1))‖ ≤
      (1 + (I (k + 1) - I k) * A) * ‖y (I k) - WithLp.toLp 2 (z k)‖ +
        (ζ_full * (I (k + 1) - I k) * dt * (L_tot * M_tot + K_fnl) +
          ζ_full * L_fu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ) := by
  intro dt ζ_full I z L_tot M_tot μ_pos A
  obtain ⟨_, _, _, hstrict, hdiff, hsize, hmem⟩ := varStepGrid_props htT hN hs
  let L_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat
  let f_E : EuclideanSpace ℝ ι → U_sp → ℝ → EuclideanSpace ℝ ι :=
    fun w v τ ↦ WithLp.toLp 2 (L_mat *ᵥ w.ofLp + f_nl w.ofLp v τ)
  have hζ_nn : 0 ≤ ζ_full := zero_le_one.trans (le_max_left _ _)
  have hMtot_nn : 0 ≤ M_tot := (norm_nonneg _).trans
    ((semilinear_vec_norm_le L_mat f_nl hf0 hf_lip (y s)
      (hu_mem s (left_mem_Icc.mpr hs.2.le)) ⟨hs.1, hs.2.le⟩).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hy_bd s (left_mem_Icc.mpr hs.2.le))
        (add_nonneg (norm_nonneg _) hL_fnl)) le_rfl))
  have hdt_le : dt ≤ T - t := by
    rw [show dt = Dynamics.timeGridStep t T N_t from rfl, Dynamics.timeGridStep_apply]
    exact div_le_self (sub_nonneg.mpr htT.le) (by exact_mod_cast hN)
  obtain ⟨_, _, hf_int, hsol⟩ := isStateTrajectoryOn_iff.mp hy
  have hk_Icc := hmem k hk.le
  have hk1_Icc := hmem (k + 1) hk
  have hk_tT : I k ∈ Icc t T := ⟨hs.1.trans hk_Icc.1, hk_Icc.2⟩
  have hh_pos : 0 < I (k + 1) - I k := (hdiff k).symm ▸ (hsize k).1
  have hh_le : I (k + 1) - I k ≤ dt := (hdiff k).symm ▸ (hsize k).2
  have hh_T : I (k + 1) - I k ≤ T - t := hh_le.trans hdt_le
  obtain ⟨hmu_k, hζ_k⟩ := mul_lpLogNorm_lt_one_of_le hh_pos.le hh_le hmu
  have hζ_k' : (1 - (I (k + 1) - I k) * Matrix.lpLogNorm 2 L_mat)⁻¹ ≤ ζ_full := by
    simpa only [ζ_full, semiImplicitErrorZeta_def] using hζ_k
  have hinv_le := inv_one_sub_mul_le_one_add hh_pos.le hh_le hmu
  have hpos_inv : 0 ≤ (1 - (I (k + 1) - I k) * Matrix.lpLogNorm 2 L_mat)⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hmu_k).le
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_lpLogNorm_lt_one hh_pos.le hmu_k)
  have hzk1 : (1 - (I (k + 1) - I k) • L_mat) *ᵥ z (k + 1) =
      z k + (I (k + 1) - I k) • f_nl (z k) (u_disc k) (I k) := by
    have hzstep : z (k + 1) = (1 - (I (k + 1) - I k) • L_mat)⁻¹ *ᵥ
        (z k + (I (k + 1) - I k) • f_nl (z k) (u_disc k) (I k)) := by
      simp only [z, varStepFullRollout_succ, semiImplicitFullStep_def, I]
      rw [← hdiff k]
    rw [hzstep, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  let c_k : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (L_mat *ᵥ (y (I (k + 1))).ofLp + f_nl (z k) (u_disc k) (I k))
  have h1_ii : IntervalIntegrable (fun τ ↦ f_E (y τ) (u τ) τ) volume s (I k) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hk_Icc.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right hk_Icc.2))
  have h2_ii : IntervalIntegrable (fun τ ↦ f_E (y τ) (u τ) τ) volume (I k) (I (k + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hstrict.monotone k.le_succ)).mpr
      (hf_int.mono_set (Set.Icc_subset_Icc hk_Icc.1 hk1_Icc.2))
  have hy_diff : y (I (k + 1)) - y (I k) = ∫ τ in (I k)..(I (k + 1)), f_E (y τ) (u τ) τ := by
    rw [hsol (I (k + 1)) hk1_Icc, hsol (I k) hk_Icc, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals h1_ii h2_ii, add_sub_cancel_left]
  let rhs_vec : ι → ℝ := (1 - (I (k + 1) - I k) • L_mat) *ᵥ ((y (I (k + 1))).ofLp - z (k + 1))
  have hrhs_eq : WithLp.toLp 2 rhs_vec =
      (y (I k) - WithLp.toLp 2 (z k)) + ∫ τ in (I k)..(I (k + 1)), (f_E (y τ) (u τ) τ - c_k) := by
    rw [intervalIntegral.integral_sub h2_ii intervalIntegrable_const,
      intervalIntegral.integral_const, ← hy_diff]
    ext i
    have hzk_i := congrFun hzk1 i
    have hlin_i := congrFun (show (1 - (I (k + 1) - I k) • L_mat) *ᵥ (y (I (k + 1))).ofLp =
      (y (I (k + 1))).ofLp - (I (k + 1) - I k) • (L_mat *ᵥ (y (I (k + 1))).ofLp) by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]) i
    have hrhs_i := congrFun (show rhs_vec =
      (1 - (I (k + 1) - I k) • L_mat) *ᵥ (y (I (k + 1))).ofLp -
        (1 - (I (k + 1) - I k) • L_mat) *ᵥ z (k + 1) from
      Matrix.mulVec_sub _ _ _) i
    change rhs_vec i = ((y (I k)).ofLp i - z k i) +
      (((y (I (k + 1))).ofLp i - (y (I k)).ofLp i) -
        (I (k + 1) - I k) * ((L_mat *ᵥ (y (I (k + 1))).ofLp) i + f_nl (z k) (u_disc k) (I k) i))
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzk_i hlin_i hrhs_i
    linarith
  have hne_end : ∀ᵐ τ ∂volume, τ ≠ I (k + 1) := ae_iff.mpr (by simp)
  have hpt_bd : ∀ᵐ τ ∂volume, τ ∈ Ioc (I k) (I (k + 1)) →
      ‖f_E (y τ) (u τ) τ - c_k‖ ≤
        L_fnl * ‖y (I k) - WithLp.toLp 2 (z k)‖ + dt * (L_tot * M_tot + K_fnl) +
          L_fu * ctrl_err τ := by
    filter_upwards [hne_end] with τ hτ_ne hτ
    have hτ_Ico : τ ∈ Ico (I k) (I (k + 1)) := ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hτ_ne⟩
    have hτ_sT : τ ∈ Icc s T := ⟨hk_Icc.1.trans hτ_Ico.1, hτ.2.trans hk1_Icc.2⟩
    have hτ_tT : τ ∈ Icc t T := ⟨hs.1.trans hτ_sT.1, hτ_sT.2⟩
    have hsplit : f_E (y τ) (u τ) τ - c_k =
        L_clm (y τ - y (I (k + 1))) +
          WithLp.toLp 2 (f_nl (y τ).ofLp (u τ) τ - f_nl (y τ).ofLp (u_disc k) τ) +
          WithLp.toLp 2 (f_nl (y τ).ofLp (u_disc k) τ - f_nl (y (I k)).ofLp (u_disc k) τ) +
          WithLp.toLp 2 (f_nl (y (I k)).ofLp (u_disc k) τ -
            f_nl (y (I k)).ofLp (u_disc k) (I k)) +
          WithLp.toLp 2 (f_nl (y (I k)).ofLp (u_disc k) (I k) - f_nl (z k) (u_disc k) (I k)) := by
      ext i; simp [f_E, c_k, L_clm]; ring
    have hinc1 : ‖y τ - y (I (k + 1))‖ ≤ (I (k + 1) - I k) * M_tot := by
      rw [norm_sub_rev]
      exact (semilinear_trajectory_increment_le hs.1 L_mat f_nl U hL_fnl hf0 hf_lip hu_mem hy
        hy_bd hτ_sT.1 hτ.2 hk1_Icc.2).trans
        (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) hMtot_nn)
    have hinc2 : ‖y τ - y (I k)‖ ≤ (I (k + 1) - I k) * M_tot :=
      (semilinear_trajectory_increment_le hs.1 L_mat f_nl U hL_fnl hf0 hf_lip hu_mem hy hy_bd
        hk_Icc.1 hτ_Ico.1 hτ_sT.2).trans
        (mul_le_mul_of_nonneg_right (by linarith [hτ.2]) hMtot_nn)
    have hn1 : ‖L_clm (y τ - y (I (k + 1)))‖ ≤ ‖L_clm‖ * ((I (k + 1) - I k) * M_tot) :=
      (L_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_left hinc1 (norm_nonneg _))
    have hn2 := hf_ctrl k hk τ hτ_Ico (y τ).ofLp
    have hn3 : ‖WithLp.toLp 2 (f_nl (y τ).ofLp (u_disc k) τ -
        f_nl (y (I k)).ofLp (u_disc k) τ)‖ ≤ L_fnl * ((I (k + 1) - I k) * M_tot) := by
      have h := hf_lip (y τ).ofLp (y (I k)).ofLp (u_disc k) (hu_disc k hk) τ hτ_tT
      simpa [WithLp.toLp_ofLp] using h.trans (mul_le_mul_of_nonneg_left hinc2 hL_fnl)
    have hn4 : ‖WithLp.toLp 2 (f_nl (y (I k)).ofLp (u_disc k) τ -
        f_nl (y (I k)).ofLp (u_disc k) (I k))‖ ≤ K_fnl * (I (k + 1) - I k) := by
      have h := hf_time (y (I k)).ofLp (u_disc k) (hu_disc k hk) τ hτ_tT (I k) hk_tT
      rw [abs_of_nonneg (sub_nonneg.mpr hτ_Ico.1)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hK_fnl)
    have hn5 : ‖WithLp.toLp 2 (f_nl (y (I k)).ofLp (u_disc k) (I k) -
        f_nl (z k) (u_disc k) (I k))‖ ≤ L_fnl * ‖y (I k) - WithLp.toLp 2 (z k)‖ := by
      simpa [WithLp.toLp_ofLp] using
        hf_lip (y (I k)).ofLp (z k) (u_disc k) (hu_disc k hk) (I k) hk_tT
    have hdt1 : ‖L_clm‖ * ((I (k + 1) - I k) * M_tot) +
        L_fnl * ((I (k + 1) - I k) * M_tot) + K_fnl * (I (k + 1) - I k) ≤
        dt * (L_tot * M_tot + K_fnl) := by
      have hfac : ‖L_clm‖ * ((I (k + 1) - I k) * M_tot) +
          L_fnl * ((I (k + 1) - I k) * M_tot) + K_fnl * (I (k + 1) - I k) =
          (I (k + 1) - I k) * (L_tot * M_tot + K_fnl) := by
        dsimp only [L_tot, L_clm]; ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hh_le (by positivity)
    rw [hsplit]
    have htri : ∀ a₁ a₂ a₃ a₄ a₅ : EuclideanSpace ℝ ι,
        ‖a₁ + a₂ + a₃ + a₄ + a₅‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ := fun a₁ a₂ a₃ a₄ a₅ ↦ by
      calc ‖a₁ + a₂ + a₃ + a₄ + a₅‖
          ≤ ‖a₁ + a₂ + a₃ + a₄‖ + ‖a₅‖ := norm_add_le _ _
        _ ≤ ‖a₁ + a₂ + a₃‖ + ‖a₄‖ + ‖a₅‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖a₁ + a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ :=
            add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
    refine (htri _ _ _ _ _).trans ?_
    linarith
  have hctrl_int_k : IntervalIntegrable ctrl_err volume (I k) (I (k + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hstrict.monotone k.le_succ)).mpr
      (hctrl_int.mono_set (Set.Icc_subset_Icc hk_Icc.1 hk1_Icc.2))
  have hint_bd : ‖∫ τ in (I k)..(I (k + 1)), (f_E (y τ) (u τ) τ - c_k)‖ ≤
      (I (k + 1) - I k) * L_fnl * ‖y (I k) - WithLp.toLp 2 (z k)‖ +
        (I (k + 1) - I k) * dt * (L_tot * M_tot + K_fnl) +
        L_fu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ := by
    have hdom_ii : IntervalIntegrable
        (fun τ ↦ L_fnl * ‖y (I k) - WithLp.toLp 2 (z k)‖ + dt * (L_tot * M_tot + K_fnl) +
          L_fu * ctrl_err τ) volume (I k) (I (k + 1)) :=
      intervalIntegrable_const.add (hctrl_int_k.const_mul L_fu)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le
      (hstrict.monotone k.le_succ) hpt_bd hdom_ii
    rw [intervalIntegral.integral_add intervalIntegrable_const (hctrl_int_k.const_mul L_fu),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  have hrhs_bd : ‖WithLp.toLp 2 rhs_vec‖ ≤
      (1 + (I (k + 1) - I k) * L_fnl) * ‖y (I k) - WithLp.toLp 2 (z k)‖ +
        (I (k + 1) - I k) * dt * (L_tot * M_tot + K_fnl) +
        L_fu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ := by
    rw [hrhs_eq]
    exact (norm_add_le _ _).trans (by linarith)
  have he_inv : ‖y (I (k + 1)) - WithLp.toLp 2 (z (k + 1))‖ =
      ‖WithLp.toLp 2 ((1 - (I (k + 1) - I k) • L_mat)⁻¹ *ᵥ rhs_vec)‖ := by
    dsimp only [rhs_vec]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rfl
  have hint_nn : 0 ≤ ∫ τ in (I k)..(I (k + 1)), ctrl_err τ :=
    intervalIntegral.integral_nonneg (hstrict.monotone k.le_succ) fun τ hτ ↦
      hctrl_nn τ ⟨hk_Icc.1.trans hτ.1, hτ.2.trans hk1_Icc.2⟩
  have hdt_nn : 0 ≤ dt := hh_pos.le.trans hh_le
  rw [he_inv]
  calc ‖WithLp.toLp 2 ((1 - (I (k + 1) - I k) • L_mat)⁻¹ *ᵥ rhs_vec)‖
      ≤ (1 - (I (k + 1) - I k) * Matrix.lpLogNorm 2 L_mat)⁻¹ * ‖WithLp.toLp 2 rhs_vec‖ :=
        norm_inv_one_sub_smul_mulVec_le hh_pos.le hmu_k rhs_vec
    _ ≤ (1 - (I (k + 1) - I k) * Matrix.lpLogNorm 2 L_mat)⁻¹ *
          ((1 + (I (k + 1) - I k) * L_fnl) * ‖y (I k) - WithLp.toLp 2 (z k)‖ +
            ((I (k + 1) - I k) * dt * (L_tot * M_tot + K_fnl) +
              L_fu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos_inv
    _ = (1 - (I (k + 1) - I k) * Matrix.lpLogNorm 2 L_mat)⁻¹ *
          (1 + (I (k + 1) - I k) * L_fnl) * ‖y (I k) - WithLp.toLp 2 (z k)‖ +
          (1 - (I (k + 1) - I k) * Matrix.lpLogNorm 2 L_mat)⁻¹ *
            ((I (k + 1) - I k) * dt * (L_tot * M_tot + K_fnl) +
              L_fu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ) := by ring
    _ ≤ (1 + (I (k + 1) - I k) * μ_pos * ζ_full) * (1 + (I (k + 1) - I k) * L_fnl) *
            ‖y (I k) - WithLp.toLp 2 (z k)‖ +
          ζ_full * ((I (k + 1) - I k) * dt * (L_tot * M_tot + K_fnl) +
            L_fu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hζ_k' (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (by positivity))
          (norm_nonneg _)
    _ ≤ (1 + (I (k + 1) - I k) * A) * ‖y (I k) - WithLp.toLp 2 (z k)‖ +
          (ζ_full * (I (k + 1) - I k) * dt * (L_tot * M_tot + K_fnl) +
            ζ_full * L_fu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ) := by
        have hlin : (1 + (I (k + 1) - I k) * μ_pos * ζ_full) *
            (1 + (I (k + 1) - I k) * L_fnl) ≤ 1 + (I (k + 1) - I k) * A := by
          have hq : (I (k + 1) - I k) * (I (k + 1) - I k) * μ_pos * ζ_full * L_fnl ≤
              (I (k + 1) - I k) * (T - t) * μ_pos * ζ_full * L_fnl := by
            have h := mul_le_mul_of_nonneg_left hh_T (by positivity :
              0 ≤ (I (k + 1) - I k) * (μ_pos * ζ_full * L_fnl))
            linarith
          dsimp only [A]; linarith
        exact add_le_add (mul_le_mul_of_nonneg_right hlin (norm_nonneg _)) (by ring_nf; rfl)

/-- Unified continuous-vs-semi-implicit Bolza cost bound on `s ∈ [t, T)`:
`|costFunctional ... y u - varStepCost ... z u_disc| ≤ semiImplicitTimeErrorConst * Δt +
semiImplicitCtrlErrorConst * ∫ τ in s..T, ctrl_err τ`. -/
theorem semilinear_abs_costFunctional_sub_varStepCost_le {ι U_sp : Type*} [Fintype ι]
    [DecidableEq ι] {t s T M_fnl L_fnl K_fnl L_fu L_L K_L L_Lu L_g : ℝ}
    (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (hs : s ∈ Ico t T)
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ) (U : Set U_sp)
    (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1)
    (hL_fnl : 0 ≤ L_fnl) (hK_fnl : 0 ≤ K_fnl) (hL_fu : 0 ≤ L_fu) (hLL : 0 ≤ L_L)
    (hKL : 0 ≤ K_L) (hLg : 0 ≤ L_g)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_time : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u τ₁ - f_nl z u τ₂)‖ ≤ K_fnl * |τ₁ - τ₂|)
    (hL_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hL_time : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      |L z u τ₁ - L z u τ₂| ≤ K_L * |τ₁ - τ₂|)
    (hg_lip : ∀ z₁ z₂ : ι → ℝ, |g z₁ - g z₂| ≤ L_g * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (x : ι → ℝ) {u : ℝ → U_sp} {y : ℝ → EuclideanSpace ℝ ι}
    (hu_mem : ∀ τ ∈ Icc s T, u τ ∈ U)
    (hy : IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      s T (WithLp.toLp 2 x) u y)
    (hL_int : IntegrableOn (fun τ ↦ L (y τ).ofLp (u τ) τ) (Icc s T))
    (hy_bd : ∀ τ ∈ Icc s T, ‖y τ‖ ≤ semiImplicitContRadius t T M_fnl L_fnl L_mat x)
    {u_disc : ℕ → U_sp} (hu_disc : ∀ k < varStepCount t T N_t s, u_disc k ∈ U)
    {ctrl_err : ℝ → ℝ} (hctrl_int : IntegrableOn ctrl_err (Icc s T))
    (hctrl_nn : ∀ τ ∈ Icc s T, 0 ≤ ctrl_err τ)
    (hf_ctrl : ∀ k < varStepCount t T N_t s,
      ∀ τ ∈ Ico (varStepGrid t T N_t s k) (varStepGrid t T N_t s (k + 1)), ∀ z : ι → ℝ,
        ‖WithLp.toLp 2 (f_nl z (u τ) τ - f_nl z (u_disc k) τ)‖ ≤ L_fu * ctrl_err τ)
    (hL_ctrl : ∀ k < varStepCount t T N_t s,
      ∀ τ ∈ Ico (varStepGrid t T N_t s k) (varStepGrid t T N_t s (k + 1)), ∀ z : ι → ℝ,
        |L z (u τ) τ - L z (u_disc k) τ| ≤ L_Lu * ctrl_err τ) :
    let dt := Dynamics.timeGridStep t T N_t
    let ζ_full := max 1 (1 - dt * Matrix.lpLogNorm 2 L_mat)⁻¹
    let z := varStepFullRollout t T N_t L_mat f_nl s x u_disc
    |costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y u -
        varStepCost t T N_t L g s z u_disc| ≤
      semiImplicitTimeErrorConst t T M_fnl L_fnl K_fnl L_L K_L L_g L_mat ζ_full x * dt +
        semiImplicitCtrlErrorConst t T L_fnl L_fu L_L L_Lu L_g L_mat ζ_full *
          ∫ τ in s..T, ctrl_err τ := by
  intro dt ζ_full z
  obtain ⟨_, _, hgrid_T, hstrict, hdiff, hsize, hmem⟩ := varStepGrid_props htT hN hs
  let I := varStepGrid t T N_t s
  let M := varStepCount t T N_t s
  let L_tot := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl
  let M_tot := L_tot * semiImplicitContRadius t T M_fnl L_fnl L_mat x + M_fnl
  let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
  let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
  let e : ℕ → ℝ := fun k ↦ ‖y (I k) - WithLp.toLp 2 (z k)‖
  have hζ_nn : 0 ≤ ζ_full := zero_le_one.trans (le_max_left _ _)
  have hA_nn : 0 ≤ A := by positivity
  have hMtot_nn : 0 ≤ M_tot := (norm_nonneg _).trans
    ((semilinear_vec_norm_le L_mat f_nl hf0 hf_lip (y s)
      (hu_mem s (left_mem_Icc.mpr hs.2.le)) ⟨hs.1, hs.2.le⟩).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hy_bd s (left_mem_Icc.mpr hs.2.le))
        (add_nonneg (norm_nonneg _) hL_fnl)) le_rfl))
  have hdt_pos : 0 < dt := div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hI0 : I 0 = s := varStepGrid_zero t T N_t s
  have hIM : I M = T := hgrid_T
  let b : ℕ → ℝ := fun k ↦
    ζ_full * (I (k + 1) - I k) * dt * (L_tot * M_tot + K_fnl) +
      ζ_full * L_fu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ
  have hctrl_int_k : ∀ k < M, IntervalIntegrable ctrl_err volume (I k) (I (k + 1)) := fun k hk ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hstrict.monotone k.le_succ)).mpr
      (hctrl_int.mono_set (Set.Icc_subset_Icc (hmem k hk.le).1 (hmem (k + 1) hk).2))
  have hb_nn : ∀ k < M, 0 ≤ b k := fun k hk ↦ by
    have hle := hstrict.monotone k.le_succ
    have hint_nn : 0 ≤ ∫ τ in (I k)..(I (k + 1)), ctrl_err τ :=
      intervalIntegral.integral_nonneg hle fun τ hτ ↦
        hctrl_nn τ ⟨(hmem k hk.le).1.trans hτ.1, hτ.2.trans (hmem (k + 1) hk).2⟩
    have hh_nn : 0 ≤ I (k + 1) - I k := sub_nonneg.mpr hle
    positivity
  have hy_s : y s = WithLp.toLp 2 x := by
    have hsol0 := (isStateTrajectoryOn_iff.mp hy).2.2.2 s (left_mem_Icc.mpr hs.2.le)
    simpa only [intervalIntegral.integral_same, add_zero] using hsol0
  have he0 : e 0 = 0 := by simp [e, z, varStepFullRollout_zero, hI0, hy_s]
  have hgr := discrete_gronwall_varStep (e := e) (b := b) hstrict.monotone hA_nn
    (fun _ _ ↦ norm_nonneg _) hb_nn fun k hk ↦ by
      dsimp only [e, b]
      exact semilinear_varStep_error_step htT hN hs L_mat f_nl U hmu hL_fnl
        hK_fnl hL_fu hf0 hf_lip hf_time x hu_mem hy hy_bd hu_disc hctrl_int hctrl_nn hf_ctrl hk
  have hsum_ctrl : (∑ j ∈ Finset.range M, ∫ τ in (I j)..(I (j + 1)), ctrl_err τ) =
      ∫ τ in s..T, ctrl_err τ := by
    rw [← hI0, ← hIM]
    exact (sum_intervalIntegral_varGrid hstrict.monotone
      (by dsimp only [I, M] at hI0 hIM; rwa [hI0, hIM])).symm
  have hsum_step : ∑ j ∈ Finset.range M, (I (j + 1) - I j) = T - s := by
    rw [Finset.sum_range_sub I M, hI0, hIM]
  let E_time := Real.exp (A * (T - t)) * ζ_full * ((T - t) * (L_tot * M_tot + K_fnl))
  let E_ctrl := Real.exp (A * (T - t)) * ζ_full * L_fu
  have he_bd : ∀ k ≤ M, e k ≤ E_time * dt + E_ctrl * ∫ τ in s..T, ctrl_err τ := by
    intro k hk
    have hspan : I k - I 0 ≤ T - t := by
      have hk_Icc := hmem k hk
      linarith [hk_Icc.2, hs.1, hI0]
    have hsum_sub : ∑ j ∈ Finset.range k, b j ≤ ∑ j ∈ Finset.range M, b j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j hj _ ↦
        hb_nn j (Finset.mem_range.mp hj)
    have hsum_b : ∑ j ∈ Finset.range M, b j ≤
        ζ_full * ((T - t) * (L_tot * M_tot + K_fnl)) * dt +
          (ζ_full * L_fu) * ∫ τ in s..T, ctrl_err τ := by
      simp only [b, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_step,
        hsum_ctrl]
      have hTs : T - s ≤ T - t := by linarith [hs.1]
      have hle : ζ_full * (T - s) * dt * (L_tot * M_tot + K_fnl) ≤
          ζ_full * ((T - t) * (L_tot * M_tot + K_fnl)) * dt := by
        calc ζ_full * (T - s) * dt * (L_tot * M_tot + K_fnl)
            = (ζ_full * dt * (L_tot * M_tot + K_fnl)) * (T - s) := by ring
          _ ≤ (ζ_full * dt * (L_tot * M_tot + K_fnl)) * (T - t) :=
              mul_le_mul_of_nonneg_left hTs (by positivity)
          _ = ζ_full * ((T - t) * (L_tot * M_tot + K_fnl)) * dt := by ring
      linarith
    have hexp_le : Real.exp (A * (I k - I 0)) ≤ Real.exp (A * (T - t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hspan hA_nn)
    have hgr_k := hgr k hk
    rw [he0, zero_add] at hgr_k
    calc e k
        ≤ Real.exp (A * (I k - I 0)) * ∑ j ∈ Finset.range k, b j := hgr_k
      _ ≤ Real.exp (A * (T - t)) * ∑ j ∈ Finset.range M, b j :=
          mul_le_mul hexp_le hsum_sub (Finset.sum_nonneg fun j hj ↦
            hb_nn j ((Finset.mem_range.mp hj).trans_le hk)) (Real.exp_nonneg _)
      _ ≤ Real.exp (A * (T - t)) * (ζ_full * ((T - t) * (L_tot * M_tot + K_fnl)) * dt +
            (ζ_full * L_fu) * ∫ τ in s..T, ctrl_err τ) :=
          mul_le_mul_of_nonneg_left hsum_b (Real.exp_nonneg _)
      _ = E_time * dt + E_ctrl * ∫ τ in s..T, ctrl_err τ := by dsimp only [E_time, E_ctrl]; ring
  let E_bd := E_time * dt + E_ctrl * ∫ τ in s..T, ctrl_err τ
  have hE_nn : 0 ≤ E_bd := by
    have h0 := he_bd 0 (Nat.zero_le M)
    rwa [he0] at h0
  have hrun_eq : (∫ τ in s..T, L (y τ).ofLp (u τ) τ) -
      ∑ k ∈ Finset.range M, varStepSize t T N_t s k * L (z k) (u_disc k) (I k) =
      ∑ k ∈ Finset.range M,
        ∫ τ in (I k)..(I (k + 1)), (L (y τ).ofLp (u τ) τ - L (z k) (u_disc k) (I k)) := by
    have h1 : ∫ τ in s..T, L (y τ).ofLp (u τ) τ =
        ∑ k ∈ Finset.range M, ∫ τ in (I k)..(I (k + 1)), L (y τ).ofLp (u τ) τ := by
      rw [← hI0, ← hIM]
      exact sum_intervalIntegral_varGrid hstrict.monotone
        (by dsimp only [I, M] at hI0 hIM; rwa [hI0, hIM])
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hL_k : IntervalIntegrable (fun τ ↦ L (y τ).ofLp (u τ) τ) volume (I k) (I (k + 1)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hstrict.monotone k.le_succ)).mpr
        (hL_int.mono_set (Set.Icc_subset_Icc (hmem k hk_lt.le).1 (hmem (k + 1) hk_lt).2))
    rw [intervalIntegral.integral_sub hL_k intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hdiff k]
  have hrun_k : ∀ k ∈ Finset.range M,
      |∫ τ in (I k)..(I (k + 1)), (L (y τ).ofLp (u τ) τ - L (z k) (u_disc k) (I k))| ≤
        (I (k + 1) - I k) * ((L_L * M_tot + K_L) * dt + L_L * E_bd) +
          L_Lu * ∫ τ in (I k)..(I (k + 1)), ctrl_err τ := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hk_Icc := hmem k hk_lt.le
    have hk1_Icc := hmem (k + 1) hk_lt
    have hk_tT : I k ∈ Icc t T := ⟨hs.1.trans hk_Icc.1, hk_Icc.2⟩
    have hne_end : ∀ᵐ τ ∂volume, τ ≠ I (k + 1) := ae_iff.mpr (by simp)
    have hpt : ∀ᵐ τ ∂volume, τ ∈ Ioc (I k) (I (k + 1)) →
        ‖L (y τ).ofLp (u τ) τ - L (z k) (u_disc k) (I k)‖ ≤
          (L_L * M_tot + K_L) * dt + L_L * E_bd + L_Lu * ctrl_err τ := by
      filter_upwards [hne_end] with τ hτ_ne hτ
      have hτ_Ico : τ ∈ Ico (I k) (I (k + 1)) := ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hτ_ne⟩
      have hτ_sT : τ ∈ Icc s T := ⟨hk_Icc.1.trans hτ_Ico.1, hτ.2.trans hk1_Icc.2⟩
      have hτ_tT : τ ∈ Icc t T := ⟨hs.1.trans hτ_sT.1, hτ_sT.2⟩
      have hh_le : I (k + 1) - I k ≤ dt := (hdiff k).symm ▸ (hsize k).2
      have hinc : ‖y τ - y (I k)‖ ≤ dt * M_tot :=
        (semilinear_trajectory_increment_le hs.1 L_mat f_nl U hL_fnl hf0 hf_lip hu_mem hy hy_bd
          hk_Icc.1 hτ_Ico.1 hτ_sT.2).trans
          (mul_le_mul_of_nonneg_right (by linarith [hτ.2]) hMtot_nn)
      have ha1 := hL_ctrl k hk_lt τ hτ_Ico (y τ).ofLp
      have ha2 : |L (y τ).ofLp (u_disc k) τ - L (y (I k)).ofLp (u_disc k) τ| ≤
          L_L * (dt * M_tot) := by
        have h := hL_lip (y τ).ofLp (y (I k)).ofLp (u_disc k) (hu_disc k hk_lt) τ hτ_tT
        simpa [WithLp.toLp_ofLp] using h.trans (mul_le_mul_of_nonneg_left hinc hLL)
      have ha3 : |L (y (I k)).ofLp (u_disc k) τ - L (y (I k)).ofLp (u_disc k) (I k)| ≤
          K_L * dt := by
        have h := hL_time (y (I k)).ofLp (u_disc k) (hu_disc k hk_lt) τ hτ_tT (I k) hk_tT
        rw [abs_of_nonneg (sub_nonneg.mpr hτ_Ico.1)] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hKL)
      have ha4 : |L (y (I k)).ofLp (u_disc k) (I k) - L (z k) (u_disc k) (I k)| ≤ L_L * E_bd := by
        have h := hL_lip (y (I k)).ofLp (z k) (u_disc k) (hu_disc k hk_lt) (I k) hk_tT
        have hek : ‖WithLp.toLp 2 ((y (I k)).ofLp - z k)‖ ≤ E_bd := by
          simpa [e] using he_bd k hk_lt.le
        exact h.trans (mul_le_mul_of_nonneg_left hek hLL)
      rw [Real.norm_eq_abs, show L (y τ).ofLp (u τ) τ - L (z k) (u_disc k) (I k) =
        (L (y τ).ofLp (u τ) τ - L (y τ).ofLp (u_disc k) τ) +
        (L (y τ).ofLp (u_disc k) τ - L (y (I k)).ofLp (u_disc k) τ) +
        (L (y (I k)).ofLp (u_disc k) τ - L (y (I k)).ofLp (u_disc k) (I k)) +
        (L (y (I k)).ofLp (u_disc k) (I k) - L (z k) (u_disc k) (I k)) by ring]
      have htri : ∀ a₁ a₂ a₃ a₄ : ℝ, |a₁ + a₂ + a₃ + a₄| ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
        fun a₁ a₂ a₃ a₄ ↦ by
          calc |a₁ + a₂ + a₃ + a₄|
              ≤ |a₁ + a₂ + a₃| + |a₄| := abs_add_le _ _
            _ ≤ |a₁ + a₂| + |a₃| + |a₄| := add_le_add (abs_add_le _ _) le_rfl
            _ ≤ |a₁| + |a₂| + |a₃| + |a₄| :=
                add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      refine (htri _ _ _ _).trans ?_
      linarith
    have hdom_ii : IntervalIntegrable
        (fun τ ↦ (L_L * M_tot + K_L) * dt + L_L * E_bd + L_Lu * ctrl_err τ)
        volume (I k) (I (k + 1)) :=
      intervalIntegrable_const.add ((hctrl_int_k k hk_lt).const_mul L_Lu)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le
      (hstrict.monotone k.le_succ) hpt hdom_ii
    rw [Real.norm_eq_abs, intervalIntegral.integral_add intervalIntegrable_const
      ((hctrl_int_k k hk_lt).const_mul L_Lu), intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at h1
    linarith
  have hrun_bd : |(∫ τ in s..T, L (y τ).ofLp (u τ) τ) -
      ∑ k ∈ Finset.range M, varStepSize t T N_t s k * L (z k) (u_disc k) (I k)| ≤
      (T - t) * ((L_L * M_tot + K_L) * dt + L_L * E_bd) + L_Lu * ∫ τ in s..T, ctrl_err τ := by
    rw [hrun_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hrun_k).trans ?_)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_step, hsum_ctrl]
    have hTs : T - s ≤ T - t := by linarith [hs.1]
    have hcoef : 0 ≤ (L_L * M_tot + K_L) * dt + L_L * E_bd := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_right hTs hcoef) le_rfl
  have hterm_bd : |g (y T).ofLp - g (z M)| ≤ L_g * E_bd := by
    have h1 := hg_lip (y T).ofLp (z M)
    have heM : ‖WithLp.toLp 2 ((y T).ofLp - z M)‖ ≤ E_bd := by
      simpa [e, hIM] using he_bd M le_rfl
    exact h1.trans (mul_le_mul_of_nonneg_left heM hLg)
  rw [costFunctional_apply, varStepCost_def, show (∫ τ in s..T, L (y τ).ofLp (u τ) τ) +
    g (y T).ofLp - ((∑ k ∈ Finset.range M, varStepSize t T N_t s k * L (z k) (u_disc k) (I k)) +
      g (z M)) = ((∫ τ in s..T, L (y τ).ofLp (u τ) τ) -
        ∑ k ∈ Finset.range M, varStepSize t T N_t s k * L (z k) (u_disc k) (I k)) +
        (g (y T).ofLp - g (z M)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hrun_bd hterm_bd).trans_eq ?_)
  rw [semiImplicitTimeErrorConst_def, semiImplicitCtrlErrorConst_def]
  dsimp only [E_bd, E_time, E_ctrl, M_tot, L_tot, A, μ_pos]
  ring

/-- Lower boundedness of `achievableCosts` for semilinear dynamics with bounded running cost
`L` and Lipschitz terminal cost `g` (without requiring `L_mat *ᵥ z` or `g` globally bounded). -/
theorem semilinear_bddBelow_achievableCosts {ι U_sp : Type*} [Fintype ι]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {t s T M_fnl L_fnl M_L L_L L_g : ℝ} (hst : s ≤ T) (hts : t ≤ s)
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ) (U : Set U_sp)
    (hM_fnl : 0 ≤ M_fnl) (hL_fnl : 0 ≤ L_fnl) (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hL_bdd : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ M_L)
    (hL_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hg_lip : ∀ z₁ z₂ : ι → ℝ, |g z₁ - g z₂| ≤ L_g * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ f_nl z p.1 p.2)
    (hL_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : ι → ℝ) :
    BddBelow (achievableCosts
      (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s) := by
  classical
  let R := semiImplicitContRadius t T M_fnl L_fnl L_mat x
  refine ⟨-((T - s) * M_L + (|g 0| + L_g * R)), ?_⟩
  rintro J hJ
  obtain ⟨u, hu, y, hy_traj, _, rfl⟩ := mem_achievableCosts_iff.mp hJ
  obtain ⟨_, _, huniq, hbd⟩ := semilinear_trajectory_wellPosed hst hts L_mat f_nl L U
    hM_fnl hL_fnl hLL hf0 hf_lip hL_bdd hL_lip hf_cont hL_cont (WithLp.toLp 2 x) hu
  have hyT_norm : ‖y T‖ ≤ R := by
    rw [huniq y hy_traj (right_mem_Icc.mpr hst)]
    simpa [R] using hbd T (right_mem_Icc.mpr hst)
  have hg_bd : |g (y T).ofLp| ≤ |g 0| + L_g * R := by
    have h1 : |g (y T).ofLp - g 0| ≤ L_g * ‖y T‖ := by
      simpa [WithLp.toLp_ofLp] using hg_lip (y T).ofLp 0
    have h2 : L_g * ‖y T‖ ≤ L_g * R := mul_le_mul_of_nonneg_left hyT_norm hLg
    have h3 : |g (y T).ofLp| ≤ |g (y T).ofLp - g 0| + |g 0| := by
      simpa only [sub_zero] using abs_sub_le (g (y T).ofLp) (g 0) 0
    linarith
  have hint_bd : |∫ τ in s..T, L (y τ).ofLp (u τ) τ| ≤ M_L * (T - s) := by
    have hu_mem := (mem_admissibleControls_iff.mp hu).2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := T)
      (f := fun τ ↦ L (y τ).ofLp (u τ) τ) (C := M_L) fun τ hτ ↦ by
        rw [uIoc_of_le hst] at hτ
        have hτ_sT : τ ∈ Icc s T := ⟨hτ.1.le, hτ.2⟩
        exact hL_bdd (y τ).ofLp (u τ) (hu_mem τ hτ_sT) τ ⟨hts.trans hτ_sT.1, hτ_sT.2⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  rw [costFunctional_apply]
  linarith [neg_le_of_abs_le ((abs_add_le _ _).trans (add_le_add hint_bd hg_bd))]

/-- Upper time-discretization bound for semilinear dynamics on `s ∈ [t, T]`:
`valueFunction ... (WithLp.toLp 2 x) s ≤ fullContSemiImplicitHJB ... x s +
semiImplicitTimeErrorConst ... * Δt`. -/
theorem valueFunction_le_fullContSemiImplicitHJB_add {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {t s T M_fnl L_fnl K_fnl M_L L_L K_L L_g : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t)
    (hs : s ∈ Icc t T) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty)
    (U : Set U_sp) (hU_sub : (U_fin : Set U_sp) ⊆ U)
    (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1)
    (hM_fnl : 0 ≤ M_fnl) (hL_fnl : 0 ≤ L_fnl) (hK_fnl : 0 ≤ K_fnl) (hLL : 0 ≤ L_L)
    (hKL : 0 ≤ K_L) (hLg : 0 ≤ L_g)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_time : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u τ₁ - f_nl z u τ₂)‖ ≤ K_fnl * |τ₁ - τ₂|)
    (hL_bdd : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ M_L)
    (hL_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hL_time : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      |L z u τ₁ - L z u τ₂| ≤ K_L * |τ₁ - τ₂|)
    (hg_lip : ∀ z₁ z₂ : ι → ℝ, |g z₁ - g z₂| ≤ L_g * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ f_nl z p.1 p.2)
    (hL_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : ι → ℝ) :
    let dt := Dynamics.timeGridStep t T N_t
    let ζ_full := max 1 (1 - dt * Matrix.lpLogNorm 2 L_mat)⁻¹
    valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s ≤
      fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s +
        semiImplicitTimeErrorConst t T M_fnl L_fnl K_fnl L_L K_L L_g L_mat ζ_full x * dt := by
  intro dt ζ_full
  have hdt_pos : 0 < dt := div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hζ_nn : 0 ≤ ζ_full := zero_le_one.trans (le_max_left _ _)
  have hC_nn := semiImplicitTimeErrorConst_nonneg htT.le hM_fnl hL_fnl hK_fnl hLL hKL hLg hζ_nn
    L_mat x
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · rw [fullContSemiImplicitHJB_terminal]
    have hterm := semilinear_valueFunction_terminal L_mat f_nl L g U
      (let ⟨u₀, hu₀⟩ := hU; ⟨u₀, hU_sub hu₀⟩)
      htT.le hM_fnl hL_fnl hLL hf0 hf_lip hL_bdd hL_lip hf_cont hL_cont (WithLp.toLp 2 x)
    rw [WithLp.ofLp_toLp] at hterm
    linarith [mul_nonneg hC_nn hdt_pos.le]
  · have hs_Ico : s ∈ Ico t T := ⟨hs.1, hs_lt⟩
    obtain ⟨u_disc, hu_disc, hopt_eq⟩ := exists_optimal_varStepCost_eq_fullContSemiImplicitHJB
      htT hN L_mat f_nl L g U_fin hU hs_Ico x
    let I := varStepGrid t T N_t s
    let M := varStepCount t T N_t s
    let u := varGridControl I M u_disc
    obtain ⟨_, _, _, hstrict, _, _, _⟩ := varStepGrid_props htT hN hs_Ico
    have hu_adm : u ∈ admissibleControls s T U := mem_admissibleControls_iff.mpr
      ⟨measurable_varGridControl I M u_disc, fun r _ ↦
        varGridControl_mem I M u_disc (fun k _ ↦ hU_sub (hu_disc k)) r⟩
    let hf_car := semilinear_isCaratheodoryLipschitzOn hs_lt.le hs.1 L_mat f_nl U hL_fnl
      hf0 hf_lip hf_cont hu_adm
    let y := hf_car.forwardSol (WithLp.toLp 2 x)
    obtain ⟨hy_traj, hL_int, _, hy_bd⟩ := semilinear_trajectory_wellPosed hs_lt.le hs.1
      L_mat f_nl L U hM_fnl hL_fnl hLL hf0 hf_lip hL_bdd hL_lip hf_cont hL_cont
      (WithLp.toLp 2 x) hu_adm
    have hy_bd' : ∀ τ ∈ Icc s T, ‖y τ‖ ≤ semiImplicitContRadius t T M_fnl L_fnl L_mat x := by
      simpa [y, hf_car, WithLp.ofLp_toLp] using hy_bd
    have hcost_bd := semilinear_abs_costFunctional_sub_varStepCost_le (L_fu := 0) (L_Lu := 0)
      (ctrl_err := fun _ ↦ 0) htT hN hs_Ico L_mat f_nl L g U hmu hL_fnl hK_fnl le_rfl hLL hKL
      hLg hf0 hf_lip hf_time hL_lip hL_time hg_lip x (mem_admissibleControls_iff.mp hu_adm).2
      hy_traj hL_int hy_bd' (fun k _ ↦ hU_sub (hu_disc k)) integrableOn_zero (fun _ _ ↦ le_rfl)
      (fun k hk τ hτ z ↦ by
        dsimp only [u, I, M]
        rw [varGridControl_eq_of_mem_Ico hstrict.monotone M u_disc hk hτ]; simp)
      (fun k hk τ hτ z ↦ by
        dsimp only [u, I, M]
        rw [varGridControl_eq_of_mem_Ico hstrict.monotone M u_disc hk hτ]; simp)
    simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hcost_bd
    have hmem : costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y u ∈
        achievableCosts (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s :=
      mem_achievableCosts_iff.mpr ⟨u, hu_adm, y, hy_traj, hL_int, rfl⟩
    have hbdd := semilinear_bddBelow_achievableCosts hs_lt.le hs.1 L_mat f_nl L g U hM_fnl
      hL_fnl hLL hLg hf0 hf_lip hL_bdd hL_lip hg_lip hf_cont hL_cont x
    have hv_le : valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s ≤
        costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y u := by
      rw [valueFunction_def]; exact csInf_le hbdd hmem
    linarith [abs_le.mp hcost_bd]

end TimeAndControlDiscretization

end Papers.arxiv_2305_08803
