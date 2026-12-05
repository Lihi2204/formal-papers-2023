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

public import Papers.arxiv_2305_08803.SemiImplicitTimeError

/-!
# Reduced-Order and Control-Discretization HJB Value-Function Bounds (Section 6)

This module proves the two-sided bounded-variation control-discretization error bound for the
full-order semi-implicit HJB scheme (`abs_valueFunction_sub_fullContSemiImplicitHJB_le`) and the
two-sided full-vs-reduced semi-implicit HJB error bound with square-root scaling `√(E_y + E_f)`
(`abs_fullContSemiImplicitHJB_sub_redContSemiImplicitHJB_le`) for Gerhard Kirsten and Luca
Saluzzi, *A multilinear HJB-POD method for the optimal control of PDEs* (`arXiv:2305.08803v1`).

## Main declarations

- `bv_varGridControl_integral_dist_le`, `abs_valueFunction_sub_fullContSemiImplicitHJB_le`:
  bounded-variation control approximation over a `δ_u`-net `U_fin` and two-sided time/control
  error `|v - V_full| ≤ (C_time + C_ctrl * V_u) * Δt + C_ctrl * (T - t) * δ_u`.
- `mul_lpLogNorm_galerkin_lt_one`, `semiImplicitRedErrorConst`: Galerkin logarithmic-norm step
  preservation `Δt * μ₂(V_Yᵀ L V_Y) < 1` and explicit reduced error constant `C_red`.
- `abs_varStepCost_full_sub_red_le`, `abs_fullContSemiImplicitHJB_sub_redContSemiImplicitHJB_le`:
  branchwise rollout cost difference and two-sided reduced value-function estimate
  `|V_full(x, s) - V_red(V_Yᵀ x, s)| ≤ C_red * √(E_y + E_f)`.

## Source correspondence

- `KS_JSC.tex` lines 1056–1093 (Section 6, Theorem 1).
-/

public section

namespace Papers.arxiv_2305_08803

open Finset Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

/-! ### 1. Bounded-Variation Control Error and Two-Sided Full Time Discretization -/

section BoundedVariationControlError

/-- Piecewise-constant approximation of a bounded-variation control `u ∈ [s, T]` over a `δ_u`-net
`U_fin` satisfies `∫_s^T dist(u(τ), ū(τ)) dτ ≤ V_u * Δt + (T - s) * δ_u`. -/
theorem bv_varGridControl_integral_dist_le {U_sp : Type*} [PseudoMetricSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {t s T V_u δ_u : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (hs : s ∈ Ico t T)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (U : Set U_sp)
    (hnet : ∀ w ∈ U, ∃ u_d ∈ U_fin, dist w u_d ≤ δ_u)
    {u : ℝ → U_sp} (hu_meas : Measurable u) (hu_mem : ∀ τ ∈ Icc s T, u τ ∈ U)
    (hVu : 0 ≤ V_u) (hBV : eVariationOn u (Icc s T) ≤ ENNReal.ofReal V_u) :
    ∃ u_disc : ℕ → U_sp, (∀ k, u_disc k ∈ U_fin) ∧
      IntegrableOn
        (fun τ ↦ dist (u τ) (varGridControl (varStepGrid t T N_t s)
          (varStepCount t T N_t s) u_disc τ)) (Icc s T) ∧
      ∫ τ in s..T,
          dist (u τ) (varGridControl (varStepGrid t T N_t s)
            (varStepCount t T N_t s) u_disc τ) ≤
        V_u * Dynamics.timeGridStep t T N_t + (T - s) * δ_u := by
  classical
  let I := varStepGrid t T N_t s
  let M := varStepCount t T N_t s
  let dt := Dynamics.timeGridStep t T N_t
  obtain ⟨_, _, hIM, hstrict, hdiff, hsize, hmem⟩ := varStepGrid_props htT hN hs
  have hI0 : I 0 = s := varStepGrid_zero t T N_t s
  have hIM' : I M = T := hIM
  have hdt_pos : 0 < dt := div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hnet_grid : ∀ k : ℕ, ∃ u_d ∈ U_fin, k < M → dist (u (I k)) u_d ≤ δ_u := fun k ↦ by
    by_cases hk : k < M
    · obtain ⟨u_d, hu_d, hdist⟩ := hnet (u (I k)) (hu_mem (I k) (hmem k hk.le))
      exact ⟨u_d, hu_d, fun _ ↦ hdist⟩
    · obtain ⟨u₀, hu₀⟩ := hU
      exact ⟨u₀, hu₀, fun h ↦ absurd h hk⟩
  let u_disc : ℕ → U_sp := fun k ↦ (hnet_grid k).choose
  have hu_disc_mem : ∀ k, u_disc k ∈ U_fin := fun k ↦ (hnet_grid k).choose_spec.1
  have hu_disc_dist : ∀ k < M, dist (u (I k)) (u_disc k) ≤ δ_u := fun k hk ↦
    (hnet_grid k).choose_spec.2 hk
  let u_bar := varGridControl I M u_disc
  have hBV_fin : BoundedVariationOn u (Icc s T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBV
  have hBV_real : (eVariationOn u (Icc s T)).toReal ≤ V_u :=
    ENNReal.toReal_le_of_le_ofReal hVu hBV
  have h_aesm : AEStronglyMeasurable (fun τ ↦ dist (u τ) (u_bar τ)) (volume.restrict (Icc s T)) :=
    (continuous_dist.measurable.comp
      (hu_meas.prodMk (measurable_varGridControl I M u_disc))).aestronglyMeasurable
  let B : ℝ := V_u + ∑ k ∈ Finset.range (M + 1), dist (u s) (u_disc k)
  have h_int : IntegrableOn (fun τ ↦ dist (u τ) (u_bar τ)) (Icc s T) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top h_aesm B ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    have hd1 : dist (u τ) (u s) ≤ V_u :=
      (hBV_fin.dist_le hτ (left_mem_Icc.mpr hs.2.le)).trans hBV_real
    have hmem_range : u_bar τ ∈ ((Finset.range (M + 1)).image u_disc : Set U_sp) :=
      varGridControl_mem I M u_disc (fun j hj ↦ Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)) τ
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem_range)
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hd2 : dist (u s) (u_bar τ) ≤ ∑ j ∈ Finset.range (M + 1), dist (u s) (u_disc j) := by
      rw [← hk_eq]
      exact Finset.single_le_sum (fun _ _ ↦ dist_nonneg)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
    exact (dist_triangle (u τ) (u s) (u_bar τ)).trans (add_le_add hd1 hd2)
  have hsplit : ∫ τ in s..T, dist (u τ) (u_bar τ) =
      ∑ k ∈ Finset.range M, ∫ τ in (I k)..(I (k + 1)), dist (u τ) (u_bar τ) := by
    rw [← hI0, ← hIM']
    refine sum_intervalIntegral_varGrid hstrict.monotone ?_
    simpa only [show varStepGrid t T N_t s 0 = s from hI0,
      show varStepGrid t T N_t s M = T from hIM'] using h_int
  have hstep_bd : ∀ k ∈ Finset.range M,
      ∫ τ in (I k)..(I (k + 1)), dist (u τ) (u_bar τ) ≤
        dt * (eVariationOn u (Icc (I k) (I (k + 1)))).toReal + (I (k + 1) - I k) * δ_u := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hk_sub : Icc (I k) (I (k + 1)) ⊆ Icc s T :=
      Icc_subset_Icc (hmem k hk_lt.le).1 (hmem (k + 1) hk_lt).2
    have hBV_k : BoundedVariationOn u (Icc (I k) (I (k + 1))) := hBV_fin.mono hk_sub
    let v_k : ℝ := (eVariationOn u (Icc (I k) (I (k + 1)))).toReal
    have hv_nn : 0 ≤ v_k := ENNReal.toReal_nonneg
    have hne_end : ∀ᵐ τ ∂volume, τ ≠ I (k + 1) := ae_iff.mpr (by simp)
    have hpt : ∀ᵐ τ ∂volume, τ ∈ Ioc (I k) (I (k + 1)) →
        ‖dist (u τ) (u_bar τ)‖ ≤ v_k + δ_u := by
      filter_upwards [hne_end] with τ hτ_ne hτ
      have hτ_Ico : τ ∈ Ico (I k) (I (k + 1)) := ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hτ_ne⟩
      have hτ_Icc : τ ∈ Icc (I k) (I (k + 1)) := ⟨hτ.1.le, hτ.2⟩
      have hk_Icc : I k ∈ Icc (I k) (I (k + 1)) := left_mem_Icc.mpr (hstrict.monotone k.le_succ)
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      have hbar : u_bar τ = u_disc k :=
        varGridControl_eq_of_mem_Ico hstrict.monotone M u_disc hk_lt hτ_Ico
      calc dist (u τ) (u_bar τ)
          ≤ dist (u τ) (u (I k)) + dist (u (I k)) (u_bar τ) := dist_triangle _ _ _
        _ ≤ v_k + δ_u := add_le_add (hBV_k.dist_le hτ_Icc hk_Icc) (hbar ▸ hu_disc_dist k hk_lt)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le
      (hstrict.monotone k.le_succ) hpt intervalIntegrable_const
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hint_nn : 0 ≤ ∫ τ in (I k)..(I (k + 1)), dist (u τ) (u_bar τ) :=
      intervalIntegral.integral_nonneg (hstrict.monotone k.le_succ) fun _ _ ↦ dist_nonneg
    rw [abs_of_nonneg hint_nn] at hint_le
    have hh_le : I (k + 1) - I k ≤ dt := (hdiff k).symm ▸ (hsize k).2
    have hv_mul : (I (k + 1) - I k) * v_k ≤ dt * v_k := mul_le_mul_of_nonneg_right hh_le hv_nn
    linarith
  have hsum_var :
      (∑ k ∈ Finset.range M, (eVariationOn u (Icc (I k) (I (k + 1)))).toReal) ≤ V_u := by
    have hfin : ∀ k ∈ Finset.range M, eVariationOn u (Icc (I k) (I (k + 1))) ≠ ⊤ := fun k hk ↦
      hBV_fin.mono (Icc_subset_Icc (hmem k (Finset.mem_range.mp hk).le).1
        (hmem (k + 1) (Finset.mem_range.mp hk)).2)
    rw [← ENNReal.toReal_sum hfin, eVariationOn.sum' u hstrict.monotone]
    change (eVariationOn u (Icc (I 0) (I M))).toReal ≤ V_u
    rw [hI0, hIM']
    exact hBV_real
  have hsum_step : ∑ k ∈ Finset.range M, (I (k + 1) - I k) = T - s := by
    rw [Finset.sum_range_sub I M, hI0, hIM']
  refine ⟨u_disc, hu_disc_mem, h_int, ?_⟩
  rw [hsplit]
  refine (Finset.sum_le_sum hstep_bd).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_step]
  exact add_le_add ((mul_le_mul_of_nonneg_left hsum_var hdt_pos.le).trans_eq (mul_comm _ _)) le_rfl

/-- Two-sided full-order time- and control-discretization error bound for `s ∈ [t, T]`
under `δ_u`-net control discretization and bounded-variation near-optimal controls:
`|v(x, s) - fullContSemiImplicitHJB ... x s| ≤ (C_time + C_ctrl * V_u) * Δt +
C_ctrl * (T - t) * δ_u`. -/
theorem abs_valueFunction_sub_fullContSemiImplicitHJB_le {ι U_sp : Type*} [Fintype ι]
    [DecidableEq ι] [PseudoMetricSpace U_sp] [SecondCountableTopology U_sp] [MeasurableSpace U_sp]
    [BorelSpace U_sp] {t s T M_fnl L_fnl K_fnl L_fu M_L L_L K_L L_Lu L_g V_u δ_u : ℝ}
    (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (hs : s ∈ Icc t T) (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (U : Set U_sp) (hU_sub : (U_fin : Set U_sp) ⊆ U)
    (hnet : ∀ w ∈ U, ∃ u_d ∈ U_fin, dist w u_d ≤ δ_u)
    (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1)
    (hM_fnl : 0 ≤ M_fnl) (hL_fnl : 0 ≤ L_fnl) (hK_fnl : 0 ≤ K_fnl) (hL_fu : 0 ≤ L_fu)
    (hLL : 0 ≤ L_L) (hKL : 0 ≤ K_L) (hL_Lu : 0 ≤ L_Lu) (hLg : 0 ≤ L_g) (hVu : 0 ≤ V_u)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_time : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u τ₁ - f_nl z u τ₂)‖ ≤ K_fnl * |τ₁ - τ₂|)
    (hf_ctrl : ∀ z : ι → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u₁ τ - f_nl z u₂ τ)‖ ≤ L_fu * dist u₁ u₂)
    (hL_bdd : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ M_L)
    (hL_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hL_time : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      |L z u τ₁ - L z u τ₂| ≤ K_L * |τ₁ - τ₂|)
    (hL_ctrl : ∀ z : ι → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      |L z u₁ τ - L z u₂ τ| ≤ L_Lu * dist u₁ u₂)
    (hg_lip : ∀ z₁ z₂ : ι → ℝ, |g z₁ - g z₂| ≤ L_g * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ f_nl z p.1 p.2)
    (hL_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2) (x : ι → ℝ)
    (hbv_inf : ∀ ε > 0, ∃ u ∈ admissibleControls s T U,
      eVariationOn u (Icc s T) ≤ ENNReal.ofReal V_u ∧
        ∃ y : ℝ → EuclideanSpace ℝ ι,
          IsStateTrajectoryOn
            (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            s T (WithLp.toLp 2 x) u y ∧
          costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y u ≤
            valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
              (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s + ε) :
    let dt := Dynamics.timeGridStep t T N_t
    let ζ_full := max 1 (1 - dt * Matrix.lpLogNorm 2 L_mat)⁻¹
    let C_time := semiImplicitTimeErrorConst t T M_fnl L_fnl K_fnl L_L K_L L_g L_mat ζ_full x
    let C_ctrl := semiImplicitCtrlErrorConst t T L_fnl L_fu L_L L_Lu L_g L_mat ζ_full
    |valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s -
        fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s| ≤
      (C_time + C_ctrl * V_u) * dt + C_ctrl * (T - t) * δ_u := by
  intro dt ζ_full C_time C_ctrl
  have hdt_pos : 0 < dt := div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hζ_nn : 0 ≤ ζ_full := zero_le_one.trans (le_max_left _ _)
  have hCtime_nn := semiImplicitTimeErrorConst_nonneg htT.le hM_fnl hL_fnl hK_fnl hLL hKL hLg
    hζ_nn L_mat x
  have hCctrl_nn := semiImplicitCtrlErrorConst_nonneg (L_fnl := L_fnl) htT.le hL_fu hLL hL_Lu
    hLg hζ_nn L_mat
  have hδ_nn : 0 ≤ δ_u := by
    obtain ⟨u₀, hu₀⟩ := hU
    obtain ⟨_, _, hdist⟩ := hnet u₀ (hU_sub hu₀)
    exact dist_nonneg.trans hdist
  have hup := valueFunction_le_fullContSemiImplicitHJB_add htT hN hs L_mat f_nl L g U_fin hU U
    hU_sub hmu hM_fnl hL_fnl hK_fnl hLL hKL hLg hf0 hf_lip hf_time hL_bdd hL_lip hL_time hg_lip
    hf_cont hL_cont x
  have hlow : fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s ≤
      valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s +
        ((C_time + C_ctrl * V_u) * dt + C_ctrl * (T - t) * δ_u) := by
    rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt
    · rw [hs_eq, fullContSemiImplicitHJB_terminal]
      have hterm := semilinear_valueFunction_terminal L_mat f_nl L g U
        (let ⟨u₀, hu₀⟩ := hU; ⟨u₀, hU_sub hu₀⟩)
        htT.le hM_fnl hL_fnl hLL hf0 hf_lip hL_bdd hL_lip hf_cont hL_cont (WithLp.toLp 2 x)
      rw [WithLp.ofLp_toLp] at hterm
      have hrem_nn : 0 ≤ (C_time + C_ctrl * V_u) * dt + C_ctrl * (T - t) * δ_u := by
        have hT : 0 ≤ T - t := sub_nonneg.mpr htT.le
        positivity
      linarith
    · have hs_Ico : s ∈ Ico t T := ⟨hs.1, hs_lt⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨u, hu_adm, hBV, y, hy_traj, hcost_le⟩ := hbv_inf (ε / 2) (half_pos hε)
      obtain ⟨hu_meas, hu_mem⟩ := mem_admissibleControls_iff.mp hu_adm
      obtain ⟨_, hL_int_fwd, huniq, hy_bd_fwd⟩ := semilinear_trajectory_wellPosed hs_lt.le hs.1
        L_mat f_nl L U hM_fnl hL_fnl hLL hf0 hf_lip hL_bdd hL_lip hf_cont hL_cont
        (WithLp.toLp 2 x) hu_adm
      have hy_eqOn := huniq y hy_traj
      have hL_int : IntegrableOn (fun τ ↦ L (y τ).ofLp (u τ) τ) (Icc s T) :=
        hL_int_fwd.congr_fun (fun τ hτ ↦ by rw [hy_eqOn hτ]) measurableSet_Icc
      have hy_bd : ∀ τ ∈ Icc s T, ‖y τ‖ ≤ semiImplicitContRadius t T M_fnl L_fnl L_mat x :=
        fun τ hτ ↦ by simpa [hy_eqOn hτ, WithLp.ofLp_toLp] using hy_bd_fwd τ hτ
      obtain ⟨u_disc, hu_disc, hctrl_int, hctrl_bd⟩ := bv_varGridControl_integral_dist_le htT hN
        hs_Ico U_fin hU U hnet hu_meas hu_mem hVu hBV
      let I := varStepGrid t T N_t s
      let M := varStepCount t T N_t s
      let u_bar := varGridControl I M u_disc
      have hcost_bd := semilinear_abs_costFunctional_sub_varStepCost_le htT hN hs_Ico L_mat f_nl
        L g U hmu hL_fnl hK_fnl hL_fu hLL hKL hLg hf0 hf_lip hf_time hL_lip hL_time hg_lip
        x hu_mem hy_traj hL_int hy_bd (fun k _ ↦ hU_sub (hu_disc k)) hctrl_int
        (fun _ _ ↦ dist_nonneg)
        (fun k hk τ hτ z ↦ by
          have hτ_sT : τ ∈ Icc s T := by
            obtain ⟨_, _, _, _, _, _, hmem⟩ := varStepGrid_props htT hN hs_Ico
            exact ⟨(hmem k hk.le).1.trans hτ.1, hτ.2.le.trans (hmem (k + 1) hk).2⟩
          have hτ_tT : τ ∈ Icc t T := ⟨hs.1.trans hτ_sT.1, hτ_sT.2⟩
          have h1 := hf_ctrl z (u τ) (hu_mem τ hτ_sT) (u_disc k) (hU_sub (hu_disc k)) τ hτ_tT
          rwa [varGridControl_eq_of_mem_Ico (varStepGrid_props htT hN hs_Ico).2.2.2.1.monotone M
            u_disc hk hτ])
        (fun k hk τ hτ z ↦ by
          have hτ_sT : τ ∈ Icc s T := by
            obtain ⟨_, _, _, _, _, _, hmem⟩ := varStepGrid_props htT hN hs_Ico
            exact ⟨(hmem k hk.le).1.trans hτ.1, hτ.2.le.trans (hmem (k + 1) hk).2⟩
          have hτ_tT : τ ∈ Icc t T := ⟨hs.1.trans hτ_sT.1, hτ_sT.2⟩
          have h1 := hL_ctrl z (u τ) (hu_mem τ hτ_sT) (u_disc k) (hU_sub (hu_disc k)) τ hτ_tT
          rwa [varGridControl_eq_of_mem_Ico (varStepGrid_props htT hN hs_Ico).2.2.2.1.monotone M
            u_disc hk hτ])
      have hfull_le := fullContSemiImplicitHJB_le_varStepCost htT hN L_mat f_nl L g U_fin hU
        hs_Ico x hu_disc
      have hctrl_bd' : ∫ τ in s..T, dist (u τ) (u_bar τ) ≤ V_u * dt + (T - t) * δ_u :=
        hctrl_bd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [hs.1]) hδ_nn))
      have hmul_ctrl := mul_le_mul_of_nonneg_left hctrl_bd' hCctrl_nn
      change fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s ≤ _ at hfull_le
      have hcost_abs := (abs_le.mp hcost_bd).1
      linarith
  have hrem_nn : 0 ≤ C_ctrl * V_u * dt + C_ctrl * (T - t) * δ_u := by
    have hT : 0 ≤ T - t := sub_nonneg.mpr htT.le
    positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BoundedVariationControlError

/-! ### 2. Galerkin Logarithmic Norm and Reduced HJB Error (`O(√(E_y + E_f))`) -/

section ReducedSemiImplicitHJBError

/-- Modewise or subspace orthonormal projection `V_Yᵀ L V_Y` inherits the semi-implicit step
condition `dt * μ₂(V_Yᵀ L V_Y) < 1` from `dt * μ₂(L) < 1` for `0 ≤ dt`. -/
theorem mul_lpLogNorm_galerkin_lt_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {dt : ℝ} (hdt : 0 ≤ dt) {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ}
    (hVY : V_Y.IsOrthonormalCols) (hmu : dt * Matrix.lpLogNorm 2 L_mat < 1) :
    dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1 := by
  rcases isEmpty_or_nonempty κ with hemp | hne
  · have hzero : V_Yᵀ * L_mat * V_Y = 0 := Subsingleton.elim _ _
    rw [hzero, Matrix.lpLogNorm_zero, mul_zero]
    exact zero_lt_one
  · obtain ⟨k₀⟩ := hne
    have : Nontrivial (EuclideanSpace ℝ κ) := ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ κ ↦ v.ofLp k₀) h; simp at h0⟩
    let T_hat := Matrix.toEuclideanCLM (𝕜 := ℝ) (V_Yᵀ * L_mat * V_Y)
    let T_full := Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat
    let u₀ : EuclideanSpace ℝ κ := WithLp.toLp 2 (Pi.single k₀ 1)
    have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [u₀, Pi.single_apply]
    have hVtV : V_Yᵀ * V_Y = 1 := Matrix.isOrthonormalCols_iff.mp hVY
    have hle : Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) ≤ Matrix.lpLogNorm 2 L_mat := by
      rw [← logNorm_toEuclideanCLM_eq_lpLogNorm, ← logNorm_toEuclideanCLM_eq_lpLogNorm,
        ContinuousLinearMap.logNorm_eq_sSup_inner_sphere T_hat]
      refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
      rintro _ ⟨zhat, hzhat, rfl⟩
      have hzhat_norm : ‖zhat‖ = 1 := mem_sphere_zero_iff_norm.mp hzhat
      have hzhat_sq : ‖zhat‖ ^ 2 = 1 := by rw [hzhat_norm, one_pow]
      let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (V_Y *ᵥ zhat.ofLp)
      have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
        rw [← hzhat_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [z, Real.norm_eq_abs, sq_abs]
        have hdot1 : ∑ i, (V_Y *ᵥ zhat.ofLp) i ^ 2 =
            dotProduct (V_Y *ᵥ zhat.ofLp) (V_Y *ᵥ zhat.ofLp) := by
          simp [dotProduct, sq]
        have hdot2 : ∑ i, zhat.ofLp i ^ 2 = dotProduct zhat.ofLp zhat.ofLp := by
          simp [dotProduct, sq]
        rw [hdot1, hdot2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
      have hinner : ⟪zhat, T_hat zhat⟫_ℝ = ⟪z, T_full z⟫_ℝ := by
        simp only [PiLp.inner_apply, T_hat, T_full, z, Matrix.toEuclideanCLM_apply,
          Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
        change dotProduct ((V_Yᵀ * L_mat * V_Y) *ᵥ zhat.ofLp) zhat.ofLp =
          dotProduct (L_mat *ᵥ (V_Y *ᵥ zhat.ofLp)) (V_Y *ᵥ zhat.ofLp)
        rw [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      change ⟪zhat, T_hat zhat⟫_ℝ ≤ T_full.logNorm
      rw [hinner]
      exact (T_full.inner_le_logNorm_mul_norm_sq z).trans_eq (by rw [hz_norm_sq, mul_one])
    exact (mul_le_mul_of_nonneg_left hle hdt).trans_lt hmu

/-- Explicit constant multiplying `√(E_y + E_f)` in the full-vs-reduced value-function bound
`|fullContSemiImplicitHJB - redContSemiImplicitHJB| ≤ C_red * √(E_y + E_f)`. -/
noncomputable def semiImplicitRedErrorConst {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (t T dt : ℝ) (N_t : ℕ) (L_fnl c L_L L_g : ℝ)
    (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) : ℝ :=
  let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
  let ζ_tilde := max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y))
  let η := semiImplicitErrorEta dt γ
  let q_tilde := semiImplicitErrorQ N_t ζ_tilde η
  let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
  let β := semiImplicitErrorBeta c V_Y
  let C_state := max (1 + 2 * q_tilde * ζ_tilde ^ 2 * (T - t) * dt * α ^ 2)
    (2 * q_tilde * ζ_tilde ^ 2 * (T - t) * dt * β ^ 2)
  Real.sqrt (((T - t) * dt * L_L ^ 2 + L_g ^ 2) * C_state)

/-- Definitional expansion of `semiImplicitRedErrorConst`. -/
theorem semiImplicitRedErrorConst_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (t T dt : ℝ) (N_t : ℕ) (L_fnl c L_L L_g : ℝ) (L_mat : Matrix ι ι ℝ)
    (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) :
    semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim =
      let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
      let ζ_tilde := max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y))
      let η := semiImplicitErrorEta dt γ
      let q_tilde := semiImplicitErrorQ N_t ζ_tilde η
      let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
      let β := semiImplicitErrorBeta c V_Y
      let C_state := max (1 + 2 * q_tilde * ζ_tilde ^ 2 * (T - t) * dt * α ^ 2)
        (2 * q_tilde * ζ_tilde ^ 2 * (T - t) * dt * β ^ 2)
      Real.sqrt (((T - t) * dt * L_L ^ 2 + L_g ^ 2) * C_state) := by rfl

/-- Nonnegativity of `semiImplicitRedErrorConst`. -/
theorem semiImplicitRedErrorConst_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (t T dt : ℝ) (N_t : ℕ) (L_fnl c L_L L_g : ℝ) (L_mat : Matrix ι ι ℝ)
    (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) :
    0 ≤ semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim :=
  Real.sqrt_nonneg _

/-- Branchwise variable-step rollout cost comparison between full and reduced semi-implicit
schemes along any discrete control sequence `u_seq` taking values in `U_fin`. -/
theorem abs_varStepCost_full_sub_red_le {ι κ ρ U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ρ] {t s T L_fnl c L_L L_g : ℝ}
    (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (hs : s ∈ Ico t T)
    (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) (V_F : Matrix ι ρ ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hVY : V_Y.IsOrthonormalCols)
    (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1)
    (hL_fnl : 0 ≤ L_fnl) (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U_fin, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hp_deim : ∀ w : ι → ℝ, ‖WithLp.toLp 2 (w - P_deim *ᵥ w)‖ ≤
      c * ‖WithLp.toLp 2 (w - (V_F * V_Fᵀ) *ᵥ w)‖)
    (hL_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U_fin, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hg_lip : ∀ z₁ z₂ : ι → ℝ, |g z₁ - g z₂| ≤ L_g * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (x : ι → ℝ) {u_seq : ℕ → U_sp} (hu_seq : ∀ k, u_seq k ∈ U_fin) :
    let dt := Dynamics.timeGridStep t T N_t
    let I := varStepGrid t T N_t s
    let M := varStepCount t T N_t s
    let y := varStepFullRollout t T N_t L_mat f_nl s x u_seq
    let yhat := varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s (V_Yᵀ *ᵥ x) u_seq
    |varStepCost t T N_t L g s y u_seq -
        varStepCost t T N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ)
          (fun zhat ↦ g (V_Y *ᵥ zhat)) s yhat u_seq| ≤
      semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim *
        Real.sqrt (podProjErrorSq V_Y M y + deimBasisErrorSq V_F f_nl u_seq I M y) := by
  intro dt I M y yhat
  obtain ⟨_, hMT, hIM, hstrict, hdiff, hsize, hmem⟩ := varStepGrid_props htT hN hs
  have hdt_pos : 0 < dt := div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hmu_red : dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1 :=
    mul_lpLogNorm_galerkin_lt_one hdt_pos.le hVY hmu
  let h₀ := hjbFirstStep t T N_t s
  have hh₀_nn : 0 ≤ h₀ := (hjbTimeStepIndex_spec htT hN hs).2.2.2.2.1.le
  have hh₀_le : h₀ ≤ dt := (hjbTimeStepIndex_spec htT hN hs).2.2.2.2.2
  have hy_seq : ∀ j ∈ Finset.Icc 1 M,
      y j - y (j - 1) = (if j = 1 then h₀ else dt) •
        (L_mat *ᵥ y j + f_nl (y (j - 1)) (u_seq (j - 1)) (I (j - 1))) := by
    intro j hj
    have hj_ge : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj_ge
    let s_j : ℝ := if k + 1 = 1 then h₀ else dt
    have hsj_eq : s_j = varStepSize t T N_t s k := by
      cases k with
      | zero => simp [s_j, varStepSize_def, h₀]
      | succ k' => simp [s_j, varStepSize_def, dt]
    have hsj_nn : 0 ≤ s_j := hsj_eq ▸ (hsize k).1.le
    have hsj_le : s_j ≤ dt := hsj_eq ▸ (hsize k).2
    have hmu_j := (mul_lpLogNorm_lt_one_of_le hsj_nn hsj_le hmu).1
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_lpLogNorm_lt_one hsj_nn hmu_j)
    have hstep : y (k + 1) = (1 - s_j • L_mat)⁻¹ *ᵥ
        (y k + s_j • f_nl (y k) (u_seq k) (I k)) := by
      simp only [y, varStepFullRollout_succ, semiImplicitFullStep_def, hsj_eq, I]
    have hmul := congrArg ((1 - s_j • L_mat) *ᵥ ·) hstep
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Nat.add_sub_cancel, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    change y (k + 1) i - y k i = s_j * ((L_mat *ᵥ y (k + 1)) i + f_nl (y k) (u_seq k) (I k) i)
    linarith
  have hyhat_seq : ∀ j ∈ Finset.Icc 1 M,
      yhat j - yhat (j - 1) = (if j = 1 then h₀ else dt) •
        ((V_Yᵀ * L_mat * V_Y) *ᵥ yhat j +
          (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ yhat (j - 1)) (u_seq (j - 1)) (I (j - 1))) := by
    intro j hj
    have hj_ge : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj_ge
    let s_j : ℝ := if k + 1 = 1 then h₀ else dt
    have hsj_eq : s_j = varStepSize t T N_t s k := by
      cases k with
      | zero => simp [s_j, varStepSize_def, h₀]
      | succ k' => simp [s_j, varStepSize_def, dt]
    have hsj_nn : 0 ≤ s_j := hsj_eq ▸ (hsize k).1.le
    have hsj_le : s_j ≤ dt := hsj_eq ▸ (hsize k).2
    have hmu_j := (mul_lpLogNorm_lt_one_of_le hsj_nn hsj_le hmu_red).1
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_lpLogNorm_lt_one hsj_nn hmu_j)
    have hstep : yhat (k + 1) = (1 - s_j • (V_Yᵀ * L_mat * V_Y))⁻¹ *ᵥ
        (yhat k + s_j • ((V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ yhat k) (u_seq k) (I k))) := by
      simp only [yhat, varStepRedRollout_succ, semiImplicitRedStep_def, hsj_eq, I]
    have hmul := congrArg ((1 - s_j • (V_Yᵀ * L_mat * V_Y)) *ᵥ ·) hstep
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Nat.add_sub_cancel, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    change yhat (k + 1) i - yhat k i = s_j * (((V_Yᵀ * L_mat * V_Y) *ᵥ yhat (k + 1)) i +
      ((V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ yhat k) (u_seq k) (I k)) i)
    linarith
  have hsq_sum := semi_implicit_variable_first_step_error_sq_le (V_F := V_F) hVY hh₀_nn hh₀_le hMT
    hmu_red hy_seq hyhat_seq (by simp [y, yhat, varStepFullRollout_zero, varStepRedRollout_zero])
    hL_fnl
    (fun k hk z₁ z₂ ↦ hf_lip z₁ z₂ (u_seq k) (hu_seq k) (I k)
      ⟨hs.1.trans (hmem k hk.le).1, (hmem k hk.le).2⟩)
    (fun k _ ↦ hp_deim _)
  have hM_le_Nt : M ≤ N_t := by
    dsimp only [M]; rw [varStepCount_def]; simp only [hs.2, ↓reduceIte]; exact Nat.sub_le _ _
  let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
  let ζ_tilde := max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y))
  let η := semiImplicitErrorEta dt γ
  let q_M := semiImplicitErrorQ M ζ_tilde η
  let q_N := semiImplicitErrorQ N_t ζ_tilde η
  let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
  let β := semiImplicitErrorBeta c V_Y
  have hq_le : q_M ≤ q_N := by
    rw [show q_M = semiImplicitErrorQ M ζ_tilde η from rfl,
      show q_N = semiImplicitErrorQ N_t ζ_tilde η from rfl,
      semiImplicitErrorQ_def, semiImplicitErrorQ_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_le_Nt) fun k _ _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hC_le : max (1 + 2 * q_M * ζ_tilde ^ 2 * (T - t) * dt * α ^ 2)
      (2 * q_M * ζ_tilde ^ 2 * (T - t) * dt * β ^ 2) ≤
      max (1 + 2 * q_N * ζ_tilde ^ 2 * (T - t) * dt * α ^ 2)
        (2 * q_N * ζ_tilde ^ 2 * (T - t) * dt * β ^ 2) := by
    have hT : 0 ≤ T - t := sub_nonneg.mpr htT.le
    gcongr
  let e : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (y k - V_Y *ᵥ yhat k)‖
  let w : ℕ → ℝ := fun k ↦ if k < M then varStepSize t T N_t s k * L_L else L_g
  have hcost_tri : |varStepCost t T N_t L g s y u_seq -
      varStepCost t T N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ)
        (fun zhat ↦ g (V_Y *ᵥ zhat)) s yhat u_seq| ≤ ∑ k ∈ Finset.range (M + 1), w k * e k := by
    rw [varStepCost_def, varStepCost_def, Finset.sum_range_succ]
    have hsum_eq : (∑ k ∈ Finset.range M, w k * e k) =
        ∑ k ∈ Finset.range M, varStepSize t T N_t s k * L_L * e k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [w, Finset.mem_range.mp hk]
    have hwM : w M * e M = L_g * e M := by simp [w]
    rw [hsum_eq, hwM]
    have hdiff_eq : (∑ k ∈ Finset.range M, varStepSize t T N_t s k * L (y k) (u_seq k) (I k)) +
        g (y M) - ((∑ k ∈ Finset.range M, varStepSize t T N_t s k *
          L (V_Y *ᵥ yhat k) (u_seq k) (I k)) + g (V_Y *ᵥ yhat M)) =
        (∑ k ∈ Finset.range M, varStepSize t T N_t s k *
          (L (y k) (u_seq k) (I k) - L (V_Y *ᵥ yhat k) (u_seq k) (I k))) +
          (g (y M) - g (V_Y *ᵥ yhat M)) := by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      have : ∀ k ∈ Finset.range M, varStepSize t T N_t s k * L (y k) (u_seq k) (I k) -
          varStepSize t T N_t s k * L (V_Y *ᵥ yhat k) (u_seq k) (I k) =
          varStepSize t T N_t s k *
            (L (y k) (u_seq k) (I k) - L (V_Y *ᵥ yhat k) (u_seq k) (I k)) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl this]
    change |((∑ k ∈ Finset.range M, varStepSize t T N_t s k * L (y k) (u_seq k) (I k)) +
      g (y M)) - ((∑ k ∈ Finset.range M, varStepSize t T N_t s k *
        L (V_Y *ᵥ yhat k) (u_seq k) (I k)) + g (V_Y *ᵥ yhat M))| ≤ _
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦ ?_)) (hg_lip (y M) (V_Y *ᵥ yhat M)))
    have hk_lt : k < M := Finset.mem_range.mp hk
    rw [abs_mul, abs_of_nonneg (hsize k).1.le]
    exact (mul_le_mul_of_nonneg_left (hL_lip (y k) (V_Y *ᵥ yhat k) (u_seq k) (hu_seq k) (I k)
      ⟨hs.1.trans (hmem k hk_lt.le).1, (hmem k hk_lt.le).2⟩) (hsize k).1.le).trans_eq
      (by ring)
  have hw_sq : ∑ k ∈ Finset.range (M + 1), w k ^ 2 ≤ (T - t) * dt * L_L ^ 2 + L_g ^ 2 := by
    rw [Finset.sum_range_succ]
    have hsum_eq : ∑ k ∈ Finset.range M, w k ^ 2 =
        ∑ k ∈ Finset.range M, (varStepSize t T N_t s k * L_L) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by simp [w, Finset.mem_range.mp hk]
    have hwM : w M ^ 2 = L_g ^ 2 := by simp [w]
    rw [hsum_eq, hwM]
    refine add_le_add ?_ le_rfl
    have hterm : ∑ k ∈ Finset.range M, (varStepSize t T N_t s k * L_L) ^ 2 ≤
        ∑ k ∈ Finset.range M, (I (k + 1) - I k) * (dt * L_L ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hdiff k, mul_pow, pow_two]
      have h1 : varStepSize t T N_t s k * varStepSize t T N_t s k ≤
          varStepSize t T N_t s k * dt :=
        mul_le_mul_of_nonneg_left (hsize k).2 (hsize k).1.le
      calc varStepSize t T N_t s k * varStepSize t T N_t s k * L_L ^ 2
          ≤ varStepSize t T N_t s k * dt * L_L ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = varStepSize t T N_t s k * (dt * L_L ^ 2) := by ring
    refine hterm.trans ?_
    rw [← Finset.sum_mul, Finset.sum_range_sub I M]
    have hI0' : I 0 = s := varStepGrid_zero t T N_t s
    have hIM' : I M = T := hIM
    rw [hI0', hIM']
    have hTs : T - s ≤ T - t := by linarith [hs.1]
    exact (mul_le_mul_of_nonneg_right hTs (by positivity)).trans_eq (by ring)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (M + 1), w k * e k :=
    Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k < M
      · simp only [w, hk, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (hsize k).1.le hLL) (norm_nonneg _)
      · simp only [w, hk, ↓reduceIte]; exact mul_nonneg hLg (norm_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (M + 1)) w e
  have hq_N_nn : 0 ≤ q_N := semiImplicitErrorQ_nonneg _ _ _
  have hT : 0 ≤ T - t := sub_nonneg.mpr htT.le
  have hcs' : (∑ k ∈ Finset.range (M + 1), w k * e k) ^ 2 ≤
      (((T - t) * dt * L_L ^ 2 + L_g ^ 2) *
        max (1 + 2 * q_N * ζ_tilde ^ 2 * (T - t) * dt * α ^ 2)
          (2 * q_N * ζ_tilde ^ 2 * (T - t) * dt * β ^ 2)) *
        (podProjErrorSq V_Y M y + deimBasisErrorSq V_F f_nl u_seq I M y) := by
    have herr_nn : 0 ≤ podProjErrorSq V_Y M y + deimBasisErrorSq V_F f_nl u_seq I M y := by
      rw [podProjErrorSq_def, deimBasisErrorSq_def]; positivity
    have hsq_sum' : ∑ k ∈ Finset.range (M + 1), e k ^ 2 ≤
        max (1 + 2 * q_N * ζ_tilde ^ 2 * (T - t) * dt * α ^ 2)
          (2 * q_N * ζ_tilde ^ 2 * (T - t) * dt * β ^ 2) *
          (podProjErrorSq V_Y M y + deimBasisErrorSq V_F f_nl u_seq I M y) :=
      hsq_sum.trans (mul_le_mul_of_nonneg_right hC_le herr_nn)
    calc (∑ k ∈ Finset.range (M + 1), w k * e k) ^ 2
        ≤ (∑ k ∈ Finset.range (M + 1), w k ^ 2) * (∑ k ∈ Finset.range (M + 1), e k ^ 2) := hcs
      _ ≤ ((T - t) * dt * L_L ^ 2 + L_g ^ 2) *
            (max (1 + 2 * q_N * ζ_tilde ^ 2 * (T - t) * dt * α ^ 2)
              (2 * q_N * ζ_tilde ^ 2 * (T - t) * dt * β ^ 2) *
              (podProjErrorSq V_Y M y + deimBasisErrorSq V_F f_nl u_seq I M y)) :=
          mul_le_mul hw_sq hsq_sum' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hsqrt := Real.sqrt_le_sqrt hcs'
  rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (by positivity), ← semiImplicitRedErrorConst_def]
    at hsqrt
  exact hcost_tri.trans hsqrt

/-- Two-sided full-vs-reduced semi-implicit HJB value-function error estimate for `s ∈ [t, T]`:
`|fullContSemiImplicitHJB ... x s - redContSemiImplicitHJB ... (V_Yᵀ *ᵥ x) s| ≤
C_red * √(E_y + E_f)`. -/
theorem abs_fullContSemiImplicitHJB_sub_redContSemiImplicitHJB_le {ι κ ρ U_sp : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ]
    {t s T L_fnl c L_L L_g E_y E_f : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t)
    (hs : s ∈ Icc t T) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (V_F : Matrix ι ρ ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ)
    (g : (ι → ℝ) → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (hVY : V_Y.IsOrthonormalCols)
    (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1)
    (hL_fnl : 0 ≤ L_fnl) (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U_fin, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hp_deim : ∀ w : ι → ℝ, ‖WithLp.toLp 2 (w - P_deim *ᵥ w)‖ ≤
      c * ‖WithLp.toLp 2 (w - (V_F * V_Fᵀ) *ᵥ w)‖)
    (hL_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U_fin, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hg_lip : ∀ z₁ z₂ : ι → ℝ, |g z₁ - g z₂| ≤ L_g * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (x : ι → ℝ)
    (hEy : ∀ u_seq : ℕ → U_sp, (∀ k, u_seq k ∈ U_fin) →
      podProjErrorSq V_Y (varStepCount t T N_t s)
        (varStepFullRollout t T N_t L_mat f_nl s x u_seq) ≤ E_y)
    (hEf : ∀ u_seq : ℕ → U_sp, (∀ k, u_seq k ∈ U_fin) →
      deimBasisErrorSq V_F f_nl u_seq (varStepGrid t T N_t s)
        (varStepCount t T N_t s) (varStepFullRollout t T N_t L_mat f_nl s x u_seq) ≤ E_f) :
    let dt := Dynamics.timeGridStep t T N_t
    |fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s -
        redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU (V_Yᵀ *ᵥ x) s| ≤
      semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim *
        Real.sqrt (E_y + E_f) := by
  intro dt
  have hdt_pos : 0 < dt := div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hC_nn := semiImplicitRedErrorConst_nonneg t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim
  rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt
  · rw [hs_eq] at hEy hEf ⊢
    rw [fullContSemiImplicitHJB_terminal, redContSemiImplicitHJB_terminal, Matrix.mulVec_mulVec]
    let u₀ : ℕ → U_sp := fun _ ↦ hU.choose
    have hu₀ : ∀ k, u₀ k ∈ U_fin := fun _ ↦ hU.choose_spec
    have hcount0 : varStepCount t T N_t T = 0 := by
      rw [varStepCount_def]; simp only [lt_irrefl, ↓reduceIte]
    have hEy0 := hEy u₀ hu₀
    have hEf0 := hEf u₀ hu₀
    rw [hcount0, podProjErrorSq_def, Finset.sum_range_one, varStepFullRollout_zero] at hEy0
    rw [hcount0, deimBasisErrorSq_def, Finset.sum_range_zero] at hEf0
    have hT : 0 ≤ T - t := sub_nonneg.mpr htT.le
    have hq_nn : 0 ≤ semiImplicitErrorQ N_t
        (max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y)))
        (semiImplicitErrorEta dt (semiImplicitErrorGamma L_fnl V_Y P_deim)) :=
      semiImplicitErrorQ_nonneg _ _ _
    let C_st := max (1 + 2 * semiImplicitErrorQ N_t
          (max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y)))
          (semiImplicitErrorEta dt (semiImplicitErrorGamma L_fnl V_Y P_deim)) *
          (max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y))) ^ 2 * (T - t) * dt *
          (semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim) ^ 2)
        (2 * semiImplicitErrorQ N_t
          (max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y)))
          (semiImplicitErrorEta dt (semiImplicitErrorGamma L_fnl V_Y P_deim)) *
          (max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y))) ^ 2 * (T - t) * dt *
          (semiImplicitErrorBeta c V_Y) ^ 2)
    have hC1 : 1 ≤ C_st :=
      le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)
    have hsq : L_g ^ 2 * ‖WithLp.toLp 2 (x - (V_Y * V_Yᵀ) *ᵥ x)‖ ^ 2 ≤
        (((T - t) * dt * L_L ^ 2 + L_g ^ 2) * C_st) * (E_y + E_f) := by
      have hLg_le : L_g ^ 2 ≤ ((T - t) * dt * L_L ^ 2 + L_g ^ 2) * C_st := by
        calc L_g ^ 2
            ≤ (T - t) * dt * L_L ^ 2 + L_g ^ 2 := le_add_of_nonneg_left (by positivity)
          _ ≤ ((T - t) * dt * L_L ^ 2 + L_g ^ 2) * C_st :=
              le_mul_of_one_le_right (by positivity) hC1
      exact mul_le_mul hLg_le (by linarith) (sq_nonneg _) (by positivity)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLg, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (by positivity), ← semiImplicitRedErrorConst_def] at hsqrt
    exact (hg_lip x ((V_Y * V_Yᵀ) *ᵥ x)).trans hsqrt
  · have hs_Ico : s ∈ Ico t T := ⟨hs.1, hs_lt⟩
    obtain ⟨u_red, hu_red, hred_eq⟩ := exists_optimal_varStepCost_eq_redContSemiImplicitHJB htT hN
      L_mat V_Y P_deim f_nl L g U_fin hU hs_Ico (V_Yᵀ *ᵥ x)
    have hfull_le := fullContSemiImplicitHJB_le_varStepCost htT hN L_mat f_nl L g U_fin hU hs_Ico x
      hu_red
    have hbr_red := abs_varStepCost_full_sub_red_le htT hN hs_Ico L_mat V_Y P_deim V_F f_nl L g
      U_fin hVY hmu hL_fnl hLL hLg hf_lip hp_deim hL_lip hg_lip x hu_red
    have hbr_red' : varStepCost t T N_t L g s (varStepFullRollout t T N_t L_mat f_nl s x u_red)
          u_red -
        varStepCost t T N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ) (fun zhat ↦ g (V_Y *ᵥ zhat)) s
          (varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s (V_Yᵀ *ᵥ x) u_red) u_red ≤
        semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim *
          Real.sqrt (E_y + E_f) :=
      (abs_le.mp hbr_red).2.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (add_le_add (hEy u_red hu_red) (hEf u_red hu_red))) hC_nn)
    obtain ⟨u_full, hu_full, hfull_eq⟩ := exists_optimal_varStepCost_eq_fullContSemiImplicitHJB
      htT hN L_mat f_nl L g U_fin hU hs_Ico x
    have hred_le := redContSemiImplicitHJB_le_varStepCost htT hN L_mat V_Y P_deim f_nl L g U_fin
      hU hs_Ico (V_Yᵀ *ᵥ x) hu_full
    have hbr_full := abs_varStepCost_full_sub_red_le htT hN hs_Ico L_mat V_Y P_deim V_F f_nl L g
      U_fin hVY hmu hL_fnl hLL hLg hf_lip hp_deim hL_lip hg_lip x hu_full
    have hbr_full1 : varStepCost t T N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ)
          (fun zhat ↦ g (V_Y *ᵥ zhat)) s
          (varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s (V_Yᵀ *ᵥ x) u_full) u_full -
        varStepCost t T N_t L g s (varStepFullRollout t T N_t L_mat f_nl s x u_full) u_full ≤
        semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim *
          Real.sqrt (podProjErrorSq V_Y (varStepCount t T N_t s)
            (varStepFullRollout t T N_t L_mat f_nl s x u_full) +
            deimBasisErrorSq V_F f_nl u_full (varStepGrid t T N_t s)
              (varStepCount t T N_t s) (varStepFullRollout t T N_t L_mat f_nl s x u_full)) := by
      have h := (abs_le.mp hbr_full).1
      change -(semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim * _) ≤ _ at h
      linarith
    have hbr_full' : varStepCost t T N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ)
          (fun zhat ↦ g (V_Y *ᵥ zhat)) s
          (varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s (V_Yᵀ *ᵥ x) u_full) u_full -
        varStepCost t T N_t L g s (varStepFullRollout t T N_t L_mat f_nl s x u_full) u_full ≤
        semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim *
          Real.sqrt (E_y + E_f) :=
      hbr_full1.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (add_le_add (hEy u_full hu_full) (hEf u_full hu_full))) hC_nn)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end ReducedSemiImplicitHJBError

end Papers.arxiv_2305_08803
