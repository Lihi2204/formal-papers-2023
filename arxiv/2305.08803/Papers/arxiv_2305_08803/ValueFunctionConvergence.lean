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

public import Papers.arxiv_2305_08803.ReducedHJBError
public import Papers.arxiv_2305_08803.TensorMOR

/-!
# Value-Function Convergence for Semi-Implicit HO-POD-DEIM Control (Section 6 Theorem 1)

This module completes Section 6 Theorem 1 of Gerhard Kirsten and Luca Saluzzi, *A multilinear
HJB-POD method for the optimal control of PDEs* (`arXiv:2305.08803v1`), proving the repaired
two-sided value-function error bound for the semi-implicit POD-DEIM, vectorized Kronecker
HO-POD-DEIM, and array-form HO-POD-DEIM algorithms together with non-degenerate 2D and 2D×2D
multilinear joint-hypotheses witnesses for Theorem 1 and Proposition 4.

## Main declarations

- `theorem1_semiImplicit_pod_deim_valueFunction_convergence`,
  `theorem1_semiImplicit_hoPodDeim_valueFunction_convergence`: repaired Section 6 Theorem 1 for
  general POD-DEIM and multilinear Kronecker HO-POD-DEIM schemes with square-root scaling
  `√(E_y + E_f)` and transpose initial projection `V_Yᵀ *ᵥ x`.
- `arrayContSemiImplicitHJB`, `arrayContSemiImplicitHJB_eq_redContSemiImplicitHJB`,
  `theorem1_array_hoPodDeim_valueFunction_convergence`: array-form continuous-time reduced HJB
  value function, exact equivalence with `redContSemiImplicitHJB`, and array-form Theorem 1.
- `theorem1_joint_hypotheses_witness`, `theorem1_hoPodDeim_joint_hypotheses_witness`,
  `prop4_tensor_pod_deim_joint_witness`: concrete 2D and 2D×2D multilinear dissipative semilinear
  control problems jointly inhabiting all hypotheses of Theorem 1 and Proposition 4.

## Source correspondence

- `KS_JSC.tex` lines 676–692, 756–761, 1038–1049, 1056–1093.

## Formalization notes

- In `KS_JSC.tex` lines 1084 and 1089–1092 (Theorem 1), the bound writes `\widehat{V}(V_Y x, s)`
  instead of `\widehat{V}(V_Y^\top x, s)`, omits the square root on `\mathcal{E}_y +
  \mathcal{E}_f`, and pairs `\eqref{prop_estimate}` with `\eqref{HJBt4}` instead of the consistent
  semi-implicit scheme (disproved by counterexamples in `ValueFunctionErrata`).
-/

public section

namespace Papers.arxiv_2305_08803

open Finset Filter MeasureTheory PaperLib Set
open scoped InnerProductSpace Matrix NNReal Topology

/-! ### 1. Repaired Section 6 Theorem 1 (POD-DEIM and Multilinear HO-POD-DEIM) -/

section Theorem1ValueFunctionConvergence

/-- **Repaired Section 6 Theorem 1 (`KS_JSC.tex` lines 1088–1093)** for semi-implicit POD-DEIM:
on `s ∈ [t, T]`, using the transpose initial projection `V_Yᵀ *ᵥ x` and the consistent semi-implicit
reduced HJB scheme `redContSemiImplicitHJB`, the value-function error satisfies
`|v(x, s) - \widehat{V}(V_Yᵀ x, s)| ≤ (C_time + C_ctrl * V_u) * Δt + C_ctrl * (T - t) * δ_u +
C_red * √(E_y + E_f)`. -/
theorem theorem1_semiImplicit_pod_deim_valueFunction_convergence {ι κ ρ U_sp : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ]
    [PseudoMetricSpace U_sp] [SecondCountableTopology U_sp] [MeasurableSpace U_sp]
    [BorelSpace U_sp] {t s T M_fnl L_fnl K_fnl L_fu M_L L_L K_L L_Lu L_g V_u δ_u c E_y E_f : ℝ}
    (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (hs : s ∈ Icc t T) (L_mat : Matrix ι ι ℝ)
    (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) (V_F : Matrix ι ρ ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (U : Set U_sp) (hU_sub : (U_fin : Set U_sp) ⊆ U)
    (hnet : ∀ w ∈ U, ∃ u_d ∈ U_fin, dist w u_d ≤ δ_u) (hVY : V_Y.IsOrthonormalCols)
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
    (hp_deim : ∀ w : ι → ℝ, ‖WithLp.toLp 2 (w - P_deim *ᵥ w)‖ ≤
      c * ‖WithLp.toLp 2 (w - (V_F * V_Fᵀ) *ᵥ w)‖)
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
              (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s + ε)
    (hEy : ∀ u_seq : ℕ → U_sp, (∀ k, u_seq k ∈ U_fin) →
      podProjErrorSq V_Y (varStepCount t T N_t s)
        (varStepFullRollout t T N_t L_mat f_nl s x u_seq) ≤ E_y)
    (hEf : ∀ u_seq : ℕ → U_sp, (∀ k, u_seq k ∈ U_fin) →
      deimBasisErrorSq V_F f_nl u_seq (varStepGrid t T N_t s)
        (varStepCount t T N_t s) (varStepFullRollout t T N_t L_mat f_nl s x u_seq) ≤ E_f) :
    let dt := Dynamics.timeGridStep t T N_t
    let ζ_full := max 1 (1 - dt * Matrix.lpLogNorm 2 L_mat)⁻¹
    let C_time := semiImplicitTimeErrorConst t T M_fnl L_fnl K_fnl L_L K_L L_g L_mat ζ_full x
    let C_ctrl := semiImplicitCtrlErrorConst t T L_fnl L_fu L_L L_Lu L_g L_mat ζ_full
    let C_red := semiImplicitRedErrorConst t T dt N_t L_fnl c L_L L_g L_mat V_Y P_deim
    |valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s -
        redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU (V_Yᵀ *ᵥ x) s| ≤
      (C_time + C_ctrl * V_u) * dt + C_ctrl * (T - t) * δ_u + C_red * Real.sqrt (E_y + E_f) := by
  have h1 := abs_valueFunction_sub_fullContSemiImplicitHJB_le htT hN hs L_mat f_nl L g U_fin hU U
    hU_sub hnet hmu hM_fnl hL_fnl hK_fnl hL_fu hLL hKL hL_Lu hLg hVu hf0 hf_lip hf_time hf_ctrl
    hL_bdd hL_lip hL_time hL_ctrl hg_lip hf_cont hL_cont x hbv_inf
  have h2 := abs_fullContSemiImplicitHJB_sub_redContSemiImplicitHJB_le htT hN hs L_mat V_Y P_deim
    V_F f_nl L g U_fin hU hVY hmu hL_fnl hLL hLg
    (fun z₁ z₂ u hu τ hτ ↦ hf_lip z₁ z₂ u (hU_sub hu) τ hτ) hp_deim
    (fun z₁ z₂ u hu τ hτ ↦ hL_lip z₁ z₂ u (hU_sub hu) τ hτ) hg_lip x hEy hEf
  exact (abs_sub_le _ (fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s) _).trans
    (add_le_add h1 h2)

/-- **Repaired Section 6 Theorem 1 (`KS_JSC.tex` lines 1088–1093)** specialized to the
multilinear Kronecker HO-POD-DEIM approximation (`hoPodKronBasis V`, `hoPodProject V x`,
`hoDeimKronBasis Φ`, `hoDeimKronProj Φ p`, and conditioning constant `hoDeimCoeff Φ p`). -/
theorem theorem1_semiImplicit_hoPodDeim_valueFunction_convergence {d : ℕ} {n k r : Fin d → ℕ}
    {U_sp : Type*} [∀ m, NeZero (r m)] [PseudoMetricSpace U_sp] [SecondCountableTopology U_sp]
    [MeasurableSpace U_sp] [BorelSpace U_sp]
    {t s T M_fnl L_fnl K_fnl L_fu M_L L_L K_L L_Lu L_g V_u δ_u E_y E_f : ℝ}
    (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (hs : s ∈ Icc t T)
    (L_mat : Matrix (TensorIdx d n) (TensorIdx d n) ℝ)
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (f_nl : (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (U : Set U_sp) (hU_sub : (U_fin : Set U_sp) ⊆ U)
    (hnet : ∀ w ∈ U, ∃ u_d ∈ U_fin, dist w u_d ≤ δ_u)
    (hV : ∀ m, (V m).IsOrthonormalCols) (hΦ : ∀ m, (Φ m).IsOrthonormalCols)
    (hp : ∀ m, Function.Injective (p m))
    (hInv : ∀ m, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m))
    (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1)
    (hM_fnl : 0 ≤ M_fnl) (hL_fnl : 0 ≤ L_fnl) (hK_fnl : 0 ≤ K_fnl) (hL_fu : 0 ≤ L_fu)
    (hLL : 0 ≤ L_L) (hKL : 0 ≤ K_L) (hL_Lu : 0 ≤ L_Lu) (hLg : 0 ≤ L_g) (hVu : 0 ≤ V_u)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_time : ∀ z : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u τ₁ - f_nl z u τ₂)‖ ≤ K_fnl * |τ₁ - τ₂|)
    (hf_ctrl : ∀ z : TensorIdx d n → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u₁ τ - f_nl z u₂ τ)‖ ≤ L_fu * dist u₁ u₂)
    (hL_bdd : ∀ z : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ M_L)
    (hL_lip : ∀ z₁ z₂ : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hL_time : ∀ z : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      |L z u τ₁ - L z u τ₂| ≤ K_L * |τ₁ - τ₂|)
    (hL_ctrl : ∀ z : TensorIdx d n → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      |L z u₁ τ - L z u₂ τ| ≤ L_Lu * dist u₁ u₂)
    (hg_lip : ∀ z₁ z₂ : TensorIdx d n → ℝ, |g z₁ - g z₂| ≤ L_g * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_cont : ∀ z : TensorIdx d n → ℝ, Continuous fun p : U_sp × ℝ ↦ f_nl z p.1 p.2)
    (hL_cont : ∀ z : TensorIdx d n → ℝ, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2)
    (x : TensorIdx d n → ℝ)
    (hbv_inf : ∀ ε > 0, ∃ u ∈ admissibleControls s T U,
      eVariationOn u (Icc s T) ≤ ENNReal.ofReal V_u ∧
        ∃ y : ℝ → EuclideanSpace ℝ (TensorIdx d n),
          IsStateTrajectoryOn
            (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            s T (WithLp.toLp 2 x) u y ∧
          costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y u ≤
            valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
              (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s + ε)
    (hEy : ∀ u_seq : ℕ → U_sp, (∀ k, u_seq k ∈ U_fin) →
      podProjErrorSq (hoPodKronBasis V) (varStepCount t T N_t s)
        (varStepFullRollout t T N_t L_mat f_nl s x u_seq) ≤ E_y)
    (hEf : ∀ u_seq : ℕ → U_sp, (∀ k, u_seq k ∈ U_fin) →
      deimBasisErrorSq (hoDeimKronBasis Φ) f_nl u_seq (varStepGrid t T N_t s)
        (varStepCount t T N_t s) (varStepFullRollout t T N_t L_mat f_nl s x u_seq) ≤ E_f) :
    let dt := Dynamics.timeGridStep t T N_t
    let ζ_full := max 1 (1 - dt * Matrix.lpLogNorm 2 L_mat)⁻¹
    let C_time := semiImplicitTimeErrorConst t T M_fnl L_fnl K_fnl L_L K_L L_g L_mat ζ_full x
    let C_ctrl := semiImplicitCtrlErrorConst t T L_fnl L_fu L_L L_Lu L_g L_mat ζ_full
    let C_red := semiImplicitRedErrorConst t T dt N_t L_fnl (hoDeimCoeff Φ p) L_L L_g L_mat
      (hoPodKronBasis V) (hoDeimKronProj Φ p)
    |valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s -
        redContSemiImplicitHJB t T N_t L_mat (hoPodKronBasis V) (hoDeimKronProj Φ p) f_nl L g
          U_fin hU (hoPodProject V x) s| ≤
      (C_time + C_ctrl * V_u) * dt + C_ctrl * (T - t) * δ_u + C_red * Real.sqrt (E_y + E_f) := by
  rw [hoPodProject_eq_transpose_hoPodKronBasis_mulVec]
  exact theorem1_semiImplicit_pod_deim_valueFunction_convergence htT hN hs L_mat
    (hoPodKronBasis V) (hoDeimKronProj Φ p) (hoDeimKronBasis Φ) f_nl L g U_fin hU U hU_sub hnet
    (hoPodKronBasis_def V ▸ Matrix.IsOrthonormalCols.modeKronOp hV) hmu hM_fnl hL_fnl hK_fnl
    hL_fu hLL hKL hL_Lu hLg hVu hf0 hf_lip hf_time hf_ctrl
    (norm_sub_hoDeimKronProj_mulVec_le hΦ hp hInv) hL_bdd hL_lip hL_time hL_ctrl hg_lip hf_cont
    hL_cont x hbv_inf hEy hEf

/-- Array-form continuous-time reduced-order semi-implicit HJB value function built directly from
`arraySemiImplicitStep`, `hoReducedRunningCost`, and `hoReducedFinalCost`. -/
noncomputable def arrayContSemiImplicitHJB {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*}
    (t T : ℝ) (N_t : ℕ) (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (Xhat : TensorIdx d k → ℝ) (s : ℝ) : ℝ :=
  if s < T then
    let n_idx := hjbTimeStepIndex t T N_t s
    let h₀ := hjbFirstStep t T N_t s
    let dt := Dynamics.timeGridStep t T N_t
    let step := fun j Zhat u ↦
      arraySemiImplicitStep dt V A B Φ p F_arr (Dynamics.timeGridNode t T N_t j) Zhat u
    let L_red := hoReducedRunningCost V L
    let g_red := hoReducedFinalCost V g
    U_fin.inf' hU fun u ↦
      discreteHJB t T N_t step L_red g_red U_fin hU (n_idx + 1)
        (arraySemiImplicitStep h₀ V A B Φ p F_arr s Xhat u) + h₀ * L_red Xhat u s
  else
    hoReducedFinalCost V g Xhat

/-- Definitional expansion of `arrayContSemiImplicitHJB`. -/
theorem arrayContSemiImplicitHJB_def {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*}
    (t T : ℝ) (N_t : ℕ) (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (Xhat : TensorIdx d k → ℝ) (s : ℝ) :
    arrayContSemiImplicitHJB t T N_t V A B Φ p F_arr L g U_fin hU Xhat s =
      if s < T then
        let n_idx := hjbTimeStepIndex t T N_t s
        let h₀ := hjbFirstStep t T N_t s
        let dt := Dynamics.timeGridStep t T N_t
        let step := fun j Zhat u ↦
          arraySemiImplicitStep dt V A B Φ p F_arr (Dynamics.timeGridNode t T N_t j) Zhat u
        let L_red := hoReducedRunningCost V L
        let g_red := hoReducedFinalCost V g
        U_fin.inf' hU fun u ↦
          discreteHJB t T N_t step L_red g_red U_fin hU (n_idx + 1)
            (arraySemiImplicitStep h₀ V A B Φ p F_arr s Xhat u) + h₀ * L_red Xhat u s
      else
        hoReducedFinalCost V g Xhat := by rfl

/-- Terminal identity `arrayContSemiImplicitHJB ... Xhat T = hoReducedFinalCost V g Xhat`. -/
@[simp, grind =]
theorem arrayContSemiImplicitHJB_terminal {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*}
    (t T : ℝ) (N_t : ℕ) (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (Xhat : TensorIdx d k → ℝ) :
    arrayContSemiImplicitHJB t T N_t V A B Φ p F_arr L g U_fin hU Xhat T =
      hoReducedFinalCost V g Xhat := by
  rw [arrayContSemiImplicitHJB_def]
  simp only [lt_irrefl, ↓reduceIte]

/-- Exact equivalence between the array-form continuous-time semi-implicit HJB value function
`arrayContSemiImplicitHJB` and the vectorized Kronecker reduced HJB value function
`redContSemiImplicitHJB` when each mode basis `V_m` has orthonormal columns. -/
theorem arrayContSemiImplicitHJB_eq_redContSemiImplicitHJB {d : ℕ} {n k r : Fin d → ℕ}
    {U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    (hV : ∀ m : Fin d, (V m).IsOrthonormalCols)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (Xhat : TensorIdx d k → ℝ) (s : ℝ) :
    arrayContSemiImplicitHJB t T N_t V A B Φ p F_arr L g U_fin hU Xhat s =
      redContSemiImplicitHJB t T N_t (kroneckerModeSumMatrix A) (hoPodKronBasis V)
        (hoDeimKronProj Φ p) (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s')
        L g U_fin hU Xhat s := by
  rw [arrayContSemiImplicitHJB_def, redContSemiImplicitHJB_def]
  split_ifs with hs
  · have hstep :
        (fun j Zhat u ↦ arraySemiImplicitStep (Dynamics.timeGridStep t T N_t) V A B Φ p F_arr
          (Dynamics.timeGridNode t T N_t j) Zhat u) =
        (fun j Zhat u ↦ semiImplicitRedStep (Dynamics.timeGridStep t T N_t)
          (kroneckerModeSumMatrix A) (hoPodKronBasis V) (hoDeimKronProj Φ p)
          (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s')
          (Dynamics.timeGridNode t T N_t j) Zhat u) := by
      funext j Zhat u
      exact arraySemiImplicitStep_eq_semiImplicitRedStep _ hV A B Φ p F_arr _ Zhat u
    have hL : hoReducedRunningCost V L = fun Zhat u τ ↦ L (hoPodKronBasis V *ᵥ Zhat) u τ := by
      funext Zhat u τ
      rw [hoReducedRunningCost_def, hoPodLift_eq_hoPodKronBasis_mulVec]
    have hg : hoReducedFinalCost V g = fun Zhat ↦ g (hoPodKronBasis V *ᵥ Zhat) := by
      funext Zhat
      rw [hoReducedFinalCost_def, hoPodLift_eq_hoPodKronBasis_mulVec]
    dsimp only
    rw [hstep, hL, hg]
    refine Finset.inf'_congr hU rfl fun u _ ↦ ?_
    rw [arraySemiImplicitStep_eq_semiImplicitRedStep _ hV A B Φ p F_arr]
  · rw [hoReducedFinalCost_def, hoPodLift_eq_hoPodKronBasis_mulVec]

/-- Array-form repaired Theorem 1 for the multilinear HO-POD-DEIM semi-implicit HJB scheme
`arrayContSemiImplicitHJB` initialized at the modewise projection `hoPodProject V X`. -/
theorem theorem1_array_hoPodDeim_valueFunction_convergence {d : ℕ} {n k r : Fin d → ℕ}
    {U_sp : Type*} [∀ m, NeZero (r m)] [PseudoMetricSpace U_sp] [SecondCountableTopology U_sp]
    [MeasurableSpace U_sp] [BorelSpace U_sp]
    {t s T M_fnl L_fnl K_fnl L_fu M_L L_L K_L L_Lu L_g V_u δ_u E_y E_f : ℝ}
    (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (hs : s ∈ Icc t T)
    (V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ)
    (A B : (m : Fin d) → Matrix (Fin (n m)) (Fin (n m)) ℝ)
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m))
    (F_arr : (TensorIdx d n → ℝ) → (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ))
    (L : (TensorIdx d n → ℝ) → U_sp → ℝ → ℝ) (g : (TensorIdx d n → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (U : Set U_sp) (hU_sub : (U_fin : Set U_sp) ⊆ U)
    (hnet : ∀ w ∈ U, ∃ u_d ∈ U_fin, dist w u_d ≤ δ_u)
    (hV : ∀ m, (V m).IsOrthonormalCols) (hΦ : ∀ m, (Φ m).IsOrthonormalCols)
    (hp : ∀ m, Function.Injective (p m))
    (hInv : ∀ m, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m))
    (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 (kroneckerModeSumMatrix A) < 1)
    (hM_fnl : 0 ≤ M_fnl) (hL_fnl : 0 ≤ L_fnl) (hK_fnl : 0 ≤ K_fnl) (hL_fu : 0 ≤ L_fu)
    (hLL : 0 ≤ L_L) (hKL : 0 ≤ K_L) (hL_Lu : 0 ≤ L_Lu) (hLg : 0 ≤ L_g) (hVu : 0 ≤ V_u)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (F_arr (arrayModeSumOp B 0) 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (F_arr (arrayModeSumOp B z₁) z₁ u τ -
        F_arr (arrayModeSumOp B z₂) z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_time : ∀ z : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      ‖WithLp.toLp 2 (F_arr (arrayModeSumOp B z) z u τ₁ -
        F_arr (arrayModeSumOp B z) z u τ₂)‖ ≤ K_fnl * |τ₁ - τ₂|)
    (hf_ctrl : ∀ z : TensorIdx d n → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (F_arr (arrayModeSumOp B z) z u₁ τ -
        F_arr (arrayModeSumOp B z) z u₂ τ)‖ ≤ L_fu * dist u₁ u₂)
    (hL_bdd : ∀ z : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ M_L)
    (hL_lip : ∀ z₁ z₂ : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hL_time : ∀ z : TensorIdx d n → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      |L z u τ₁ - L z u τ₂| ≤ K_L * |τ₁ - τ₂|)
    (hL_ctrl : ∀ z : TensorIdx d n → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      |L z u₁ τ - L z u₂ τ| ≤ L_Lu * dist u₁ u₂)
    (hg_lip : ∀ z₁ z₂ : TensorIdx d n → ℝ, |g z₁ - g z₂| ≤ L_g * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_cont : ∀ z : TensorIdx d n → ℝ,
      Continuous fun q : U_sp × ℝ ↦ F_arr (arrayModeSumOp B z) z q.1 q.2)
    (hL_cont : ∀ z : TensorIdx d n → ℝ, Continuous fun q : U_sp × ℝ ↦ L z q.1 q.2)
    (X : TensorIdx d n → ℝ)
    (hbv_inf : ∀ ε > 0, ∃ u ∈ admissibleControls s T U,
      eVariationOn u (Icc s T) ≤ ENNReal.ofReal V_u ∧
        ∃ y : ℝ → EuclideanSpace ℝ (TensorIdx d n),
          IsStateTrajectoryOn
            (fun z v τ ↦ WithLp.toLp 2 (kroneckerModeSumMatrix A *ᵥ z.ofLp +
              F_arr (arrayModeSumOp B z.ofLp) z.ofLp v τ))
            s T (WithLp.toLp 2 X) u y ∧
          costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y u ≤
            valueFunction
              (fun z v τ ↦ WithLp.toLp 2 (kroneckerModeSumMatrix A *ᵥ z.ofLp +
                F_arr (arrayModeSumOp B z.ofLp) z.ofLp v τ))
              (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 X) s + ε)
    (hEy : ∀ u_seq : ℕ → U_sp, (∀ j, u_seq j ∈ U_fin) →
      podProjErrorSq (hoPodKronBasis V) (varStepCount t T N_t s)
        (varStepFullRollout t T N_t (kroneckerModeSumMatrix A)
          (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s') s X u_seq) ≤ E_y)
    (hEf : ∀ u_seq : ℕ → U_sp, (∀ j, u_seq j ∈ U_fin) →
      deimBasisErrorSq (hoDeimKronBasis Φ)
        (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s') u_seq (varStepGrid t T N_t s)
        (varStepCount t T N_t s)
        (varStepFullRollout t T N_t (kroneckerModeSumMatrix A)
          (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s') s X u_seq) ≤ E_f) :
    let L_mat := kroneckerModeSumMatrix A
    let dt := Dynamics.timeGridStep t T N_t
    let ζ_full := max 1 (1 - dt * Matrix.lpLogNorm 2 L_mat)⁻¹
    let C_time := semiImplicitTimeErrorConst t T M_fnl L_fnl K_fnl L_L K_L L_g L_mat ζ_full X
    let C_ctrl := semiImplicitCtrlErrorConst t T L_fnl L_fu L_L L_Lu L_g L_mat ζ_full
    let C_red := semiImplicitRedErrorConst t T dt N_t L_fnl (hoDeimCoeff Φ p) L_L L_g L_mat
      (hoPodKronBasis V) (hoDeimKronProj Φ p)
    |valueFunction
        (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp +
          F_arr (arrayModeSumOp B z.ofLp) z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 X) s -
        arrayContSemiImplicitHJB t T N_t V A B Φ p F_arr L g U_fin hU (hoPodProject V X) s| ≤
      (C_time + C_ctrl * V_u) * dt + C_ctrl * (T - t) * δ_u + C_red * Real.sqrt (E_y + E_f) := by
  intro L_mat dt ζ_full C_time C_ctrl C_red
  rw [arrayContSemiImplicitHJB_eq_redContSemiImplicitHJB t T N_t hV A B Φ p F_arr L g U_fin hU]
  exact theorem1_semiImplicit_hoPodDeim_valueFunction_convergence htT hN hs L_mat V Φ p
    (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s') L g U_fin hU U hU_sub hnet hV hΦ hp hInv
    hmu hM_fnl hL_fnl hK_fnl hL_fu hLL hKL hL_Lu hLg hVu hf0 hf_lip hf_time hf_ctrl hL_bdd hL_lip
    hL_time hL_ctrl hg_lip hf_cont hL_cont X hbv_inf hEy hEf

end Theorem1ValueFunctionConvergence

/-! ### 2. Joint-Hypotheses Non-Vacuity Witness for Theorem 1 -/

section Theorem1NonVacuity

private lemma abs_clamp_sub_clamp_le (a b : ℝ) :
    |min (1 : ℝ) (max (-1) a) - min (1 : ℝ) (max (-1) b)| ≤ |a - b| := by
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := fun c u v ↦ by
    have h1 : ∀ x y : ℝ, min c x - min c y ≤ |x - y| := fun x y ↦ by
      rcases le_total c y with hcy | hyc
      · rw [min_eq_left hcy]; exact (sub_nonpos.mpr (min_le_left _ _)).trans (abs_nonneg _)
      · rw [min_eq_right hyc]
        linarith [min_le_right c x, le_abs_self (x - y)]
    exact abs_le.mpr ⟨by linarith [h1 v u, abs_sub_comm u v], h1 u v⟩
  have hmax : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := fun c u v ↦ by
    have h1 : ∀ x y : ℝ, max c x - max c y ≤ |x - y| := fun x y ↦ by
      rcases le_total c x with hcx | hxc
      · rw [max_eq_right hcx]
        linarith [le_max_right c y, le_abs_self (x - y)]
      · rw [max_eq_left hxc]; exact (sub_nonpos.mpr (le_max_left _ _)).trans (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [h1 v u, abs_sub_comm u v], h1 u v⟩
  exact (hmin 1 _ _).trans (hmax (-1) a b)

private lemma abs_clamp_le_one (a : ℝ) : |min (1 : ℝ) (max (-1) a)| ≤ 1 := by
  rw [abs_le]; exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- Non-degenerate 2D dissipative semilinear optimal control problem (`L_mat ≠ 0`, `f_nl ≠ 0`,
`L ≠ 0`, `g ≠ 0`, `s = 0 < T = 1`, `U_fin = {-1, 1}`, `U = [-1, 1]`) proving that all hypotheses
of `theorem1_semiImplicit_pod_deim_valueFunction_convergence` are jointly satisfiable. -/
theorem theorem1_joint_hypotheses_witness :
    let t : ℝ := 0
    let s : ℝ := 0
    let T : ℝ := 1
    let N_t : ℕ := 2
    let L_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then -2 else -3
    let V_Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let V_F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let p : Fin 1 → Fin 2 := fun _ ↦ 0
    let P_deim : Matrix (Fin 2) (Fin 2) ℝ := Matrix.deimProj V_F (Matrix.deimSelectionMatrix p)
    let clamp : ℝ → ℝ := fun r ↦ min 1 (max (-1) r)
    let f_nl : (Fin 2 → ℝ) → ℝ → ℝ → (Fin 2 → ℝ) := fun z u τ i ↦
      if i = 0 then clamp (z 0) / 4 + τ / 4 else clamp (z 1) / 4 + u / 4
    let L : (Fin 2 → ℝ) → ℝ → ℝ → ℝ := fun z u τ ↦ clamp (z 0) / 4 + u + τ / 4
    let g : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0
    let U_fin : Finset ℝ := {-1, 1}
    let U : Set ℝ := Set.Icc (-1) 1
    let x : Fin 2 → ℝ := fun _ ↦ 1
    let hU : U_fin.Nonempty := ⟨-1, by simp [U_fin]⟩
    ∃ E_y E_f : ℝ,
      L_mat ≠ 0 ∧ (∀ τ ∈ Icc t T, g x ≠ 0) ∧
      (∀ z : Fin 2 → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
        ‖WithLp.toLp 2 (f_nl z u₁ τ - f_nl z u₂ τ)‖ ≤ (1 / 4 : ℝ) * dist u₁ u₂) ∧
      |valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s -
          redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU (V_Yᵀ *ᵥ x) s| ≤
        (semiImplicitTimeErrorConst t T 1 1 1 1 1 1 L_mat
            (max 1 (1 - Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat)⁻¹) x +
          semiImplicitCtrlErrorConst t T 1 (1 / 4) 1 1 1 L_mat
            (max 1 (1 - Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat)⁻¹) * 0) *
            Dynamics.timeGridStep t T N_t +
          semiImplicitCtrlErrorConst t T 1 (1 / 4) 1 1 1 L_mat
            (max 1 (1 - Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat)⁻¹) *
            (T - t) * 1 +
          semiImplicitRedErrorConst t T (Dynamics.timeGridStep t T N_t) N_t 1 1 1 1 L_mat V_Y
            P_deim * Real.sqrt (E_y + E_f) := by
  intro t s T N_t L_mat V_Y V_F p P_deim clamp f_nl L g U_fin U x hU
  let M : ℕ := varStepCount t T N_t s
  let I : ℕ → ℝ := varStepGrid t T N_t s
  let paths := Fintype.piFinset fun _ : Fin M ↦ U_fin
  let E_y : ℝ := paths.sup' ⟨fun _ ↦ -1, Fintype.mem_piFinset.mpr fun _ ↦ by simp [U_fin]⟩
    fun u_f ↦ podProjErrorSq V_Y M
      (varStepFullRollout t T N_t L_mat f_nl s x fun k ↦ if hk : k < M then u_f ⟨k, hk⟩ else -1)
  let E_f : ℝ := paths.sup' ⟨fun _ ↦ -1, Fintype.mem_piFinset.mpr fun _ ↦ by simp [U_fin]⟩
    fun u_f ↦ deimBasisErrorSq V_F f_nl
      (fun k ↦ if hk : k < M then u_f ⟨k, hk⟩ else -1) I M
      (varStepFullRollout t T N_t L_mat f_nl s x fun k ↦ if hk : k < M then u_f ⟨k, hk⟩ else -1)
  have hU_sub : (U_fin : Set ℝ) ⊆ U := by
    intro w hw; simp only [U_fin, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simp [U]
  have hnet : ∀ w ∈ U, ∃ u_d ∈ U_fin, dist w u_d ≤ (1 : ℝ) := fun w hw ↦ by
    rcases le_total w 0 with hw0 | hw0
    · refine ⟨-1, by simp [U_fin], ?_⟩
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hw.1, hw.2]
    · refine ⟨1, by simp [U_fin], ?_⟩
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hVY : V_Y.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V_Y, Matrix.mul_apply]
  have hmu_eq : Matrix.lpLogNorm 2 L_mat = -2 := by
    rw [show L_mat = -Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 3 from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L_mat], Matrix.lpLogNorm_neg_diagonal]
    exact le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      ((Finset.le_sup' (fun i : Fin 2 ↦ -(if i = 0 then (2 : ℝ) else 3))
        (Finset.mem_univ 0)).trans_eq' (by norm_num))
  have hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1 := by
    rw [Dynamics.timeGridStep_apply, hmu_eq]; norm_num
  have hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ (1 : ℝ) := fun u hu τ hτ ↦ by
    refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : f_nl 0 u τ 0 = τ / 4 := by simp [f_nl, clamp]
    have h1 : f_nl 0 u τ 1 = u / 4 := by simp [f_nl, clamp]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    nlinarith [sq_nonneg τ, sq_nonneg u, hτ.1, hτ.2, hu.1, hu.2]
  have hf_lip : ∀ z₁ z₂ : Fin 2 → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ (1 : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ :=
    fun z₁ z₂ u _ τ _ ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, f_nl, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      have h0 : |clamp (z₁ 0) / 4 + τ / 4 - (clamp (z₂ 0) / 4 + τ / 4)| ≤ |z₁ 0 - z₂ 0| := by
        rw [show clamp (z₁ 0) / 4 + τ / 4 - (clamp (z₂ 0) / 4 + τ / 4) =
          (clamp (z₁ 0) - clamp (z₂ 0)) / 4 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [abs_clamp_sub_clamp_le (z₁ 0) (z₂ 0), abs_nonneg (z₁ 0 - z₂ 0)]
      have h1 : |clamp (z₁ 1) / 4 + u / 4 - (clamp (z₂ 1) / 4 + u / 4)| ≤ |z₁ 1 - z₂ 1| := by
        rw [show clamp (z₁ 1) / 4 + u / 4 - (clamp (z₂ 1) / 4 + u / 4) =
          (clamp (z₁ 1) - clamp (z₂ 1)) / 4 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [abs_clamp_sub_clamp_le (z₁ 1) (z₂ 1), abs_nonneg (z₁ 1 - z₂ 1)]
      rw [← sq_abs (z₁ 0 - z₂ 0), ← sq_abs (z₁ 1 - z₂ 1),
        ← sq_abs (clamp (z₁ 0) / 4 + τ / 4 - (clamp (z₂ 0) / 4 + τ / 4)),
        ← sq_abs (clamp (z₁ 1) / 4 + u / 4 - (clamp (z₂ 1) / 4 + u / 4))]
      exact add_le_add ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h0)
        ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h1)
  have hf_time : ∀ z : Fin 2 → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u τ₁ - f_nl z u τ₂)‖ ≤ (1 : ℝ) * |τ₁ - τ₂| :=
    fun z u _ τ₁ _ τ₂ _ ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, f_nl, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, add_sub_add_left_eq_sub, sub_self]
      rw [show (τ₁ / 4 - τ₂ / 4) ^ 2 = (τ₁ - τ₂) ^ 2 / 16 by ring]
      nlinarith [sq_nonneg (τ₁ - τ₂), sq_abs (τ₁ - τ₂)]
  have hf_ctrl : ∀ z : Fin 2 → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z u₁ τ - f_nl z u₂ τ)‖ ≤ (1 / 4 : ℝ) * dist u₁ u₂ :=
    fun z u₁ _ u₂ _ _ _ ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, f_nl, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, sub_self, add_sub_add_left_eq_sub, Real.dist_eq, mul_pow]
      rw [show (u₁ / 4 - u₂ / 4) ^ 2 = (u₁ - u₂) ^ 2 / 16 by ring]
      linarith [sq_nonneg (u₁ - u₂)]
  have hp_deim : ∀ w : Fin 2 → ℝ, ‖WithLp.toLp 2 (w - P_deim *ᵥ w)‖ ≤
      (1 : ℝ) * ‖WithLp.toLp 2 (w - (V_F * V_Fᵀ) *ᵥ w)‖ := fun w ↦ by
    have hP : P_deim = V_F * V_Fᵀ := by
      have hsel : (Matrix.deimSelectionMatrix p)ᵀ * V_F = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Matrix.deimSelectionMatrix_apply, V_F, p]
      have hselT : (Matrix.deimSelectionMatrix p)ᵀ = V_Fᵀ := by
        ext i j; fin_cases i; fin_cases j <;>
          simp [Matrix.deimSelectionMatrix_apply, V_F, p]
      rw [show P_deim = Matrix.deimProj V_F (Matrix.deimSelectionMatrix p) from rfl,
        Matrix.deimProj_def, hsel, inv_one, Matrix.mul_one, hselT]
    rw [hP, one_mul]
  have hL_bdd : ∀ z : Fin 2 → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ (2 : ℝ) := fun z u hu τ hτ ↦ by
    dsimp only [L]
    have hc := abs_clamp_le_one (z 0)
    rw [abs_le] at hc ⊢; constructor <;> linarith [hu.1, hu.2, hτ.1, hτ.2]
  have hL_lip : ∀ z₁ z₂ : Fin 2 → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ (1 : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ := fun z₁ z₂ _ _ _ _ ↦ by
    rw [one_mul, show L z₁ _ _ - L z₂ _ _ = (clamp (z₁ 0) - clamp (z₂ 0)) / 4 from by
      dsimp only [L]; ring]
    have hc : |clamp (z₁ 0) - clamp (z₂ 0)| / 4 ≤ |z₁ 0 - z₂ 0| := by
      linarith [abs_clamp_sub_clamp_le (z₁ 0) (z₂ 0), abs_nonneg (z₁ 0 - z₂ 0)]
    have hp := PiLp.norm_apply_le (WithLp.toLp 2 (z₁ - z₂)) 0
    rw [WithLp.ofLp_toLp, Pi.sub_apply, Real.norm_eq_abs] at hp
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact hc.trans hp
  have hL_time : ∀ z : Fin 2 → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      |L z u τ₁ - L z u τ₂| ≤ (1 : ℝ) * |τ₁ - τ₂| := fun z u _ τ₁ _ τ₂ _ ↦ by
    rw [one_mul, show L z u τ₁ - L z u τ₂ = (τ₁ - τ₂) / 4 from by dsimp only [L]; ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_nonneg (τ₁ - τ₂)]
  have hL_ctrl : ∀ z : Fin 2 → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      |L z u₁ τ - L z u₂ τ| ≤ (1 : ℝ) * dist u₁ u₂ := fun z u₁ _ u₂ _ τ _ ↦ by
    rw [one_mul, show L z u₁ τ - L z u₂ τ = u₁ - u₂ from by dsimp only [L]; ring, Real.dist_eq]
  have hg_lip : ∀ z₁ z₂ : Fin 2 → ℝ, |g z₁ - g z₂| ≤ (1 : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ :=
    fun z₁ z₂ ↦ by
      rw [one_mul]; simpa [g] using PiLp.norm_apply_le (WithLp.toLp 2 (z₁ - z₂)) 0
  have hf_cont : ∀ z : Fin 2 → ℝ, Continuous fun q : ℝ × ℝ ↦ f_nl z q.1 q.2 := fun z ↦
    continuous_pi fun i ↦ by
      by_cases hi : i = 0
      · simp only [f_nl, hi, ↓reduceIte]; exact continuous_const.add (continuous_snd.div_const 4)
      · simp only [f_nl, hi, ↓reduceIte]; exact continuous_const.add (continuous_fst.div_const 4)
  have hL_cont : ∀ z : Fin 2 → ℝ, Continuous fun q : ℝ × ℝ ↦ L z q.1 q.2 := fun z ↦
    (continuous_const.add continuous_fst).add (continuous_snd.div_const 4)
  have hbv_inf : ∀ ε > 0, ∃ u ∈ admissibleControls s T U,
      eVariationOn u (Icc s T) ≤ ENNReal.ofReal 0 ∧
        ∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
          IsStateTrajectoryOn
            (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            s T (WithLp.toLp 2 x) u y ∧
          costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y u ≤
            valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
              (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s + ε := by
    intro ε hε
    let u_opt : ℝ → ℝ := fun _ ↦ -1
    have hu_opt : u_opt ∈ admissibleControls s T U :=
      mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ by simp [u_opt, U]⟩
    have hBV0 : eVariationOn u_opt (Icc s T) ≤ ENNReal.ofReal 0 := by
      rw [eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ by rw [← h1, ← h2])]
      exact zero_le
    let hf_opt := semilinear_isCaratheodoryLipschitzOn (by norm_num : s ≤ T) le_rfl L_mat f_nl U
      zero_le_one hf0 hf_lip hf_cont hu_opt
    let y_opt := hf_opt.forwardSol (WithLp.toLp 2 x)
    obtain ⟨hy_opt_traj, hL_opt, _, _⟩ := semilinear_trajectory_wellPosed (t := t) (s := s)
      (T := T) (by norm_num) le_rfl L_mat f_nl L U zero_le_one zero_le_one zero_le_one hf0 hf_lip
      hL_bdd hL_lip hf_cont hL_cont (WithLp.toLp 2 x) hu_opt
    let G0 : ℝ → ℝ → ℝ := fun τ z0 ↦ -2 * z0 + clamp z0 / 4 + τ / 4
    have hG0 : ODE.IsCaratheodoryLipschitzOn G0 s T (fun _ ↦ 3) := by
      rw [ODE.isCaratheodoryLipschitzOn_iff]
      refine ⟨by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall (fun _ ↦ by norm_num), fun z0 ↦
          (continuous_const.add (continuous_id.div_const 4)).aestronglyMeasurable, ?_, ?_⟩
      · refine IntegrableOn.of_bound measure_Icc_lt_top
          ((continuous_const.add (continuous_id.div_const 4)).aestronglyMeasurable) 1 ?_
        refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
        have hclamp0 : clamp 0 = 0 := by norm_num [clamp]
        have hs0 : s = 0 := rfl
        have hT1 : T = 1 := rfl
        rw [hs0, hT1] at hτ
        simp only [G0, hclamp0, Real.norm_eq_abs]; rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2]
      · refine (ae_restrict_iff' measurableSet_Icc).mpr
          (Eventually.of_forall fun τ _ z₁ z₂ ↦ ?_)
        have h1 : G0 τ z₁ - G0 τ z₂ = -2 * (z₁ - z₂) + (clamp z₁ - clamp z₂) / 4 := by
          dsimp [G0]; ring
        rw [Real.norm_eq_abs, Real.norm_eq_abs, h1]
        have hc := abs_clamp_sub_clamp_le z₁ z₂
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [abs_nonneg (z₁ - z₂)])
    have hy0_eq : ∀ {u : ℝ → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)},
        u ∈ admissibleControls s T U →
        IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          s T (WithLp.toLp 2 x) u y →
        ∀ τ ∈ Icc s T, (y τ).ofLp 0 = (y_opt τ).ofLp 0 := by
      intro u y _ hy
      have hcoord : ∀ {u' : ℝ → ℝ} {y' : ℝ → EuclideanSpace ℝ (Fin 2)},
          IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            s T (WithLp.toLp 2 x) u' y' →
          EqOn (fun τ ↦ (y' τ).ofLp 0) (hG0.forwardSol (x 0)) (Icc s T) := by
        intro u' y' hy'
        obtain ⟨_, hy'_cont, hf_int', hsol'⟩ := isStateTrajectoryOn_iff.mp hy'
        let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
        refine hG0.eqOn_forwardSol_of_eq_add_intervalIntegral (proj0.continuous.comp_continuousOn
          hy'_cont) fun r hr ↦ ?_
        have h1 := congrArg proj0 (hsol' r hr)
        have hii : IntervalIntegrable
            (fun τ ↦ WithLp.toLp 2 (L_mat *ᵥ (y' τ).ofLp + f_nl (y' τ).ofLp (u' τ) τ))
            volume s r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hf_int'.mono_set (Icc_subset_Icc_right hr.2))
        rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm proj0 hii] at h1
        simpa [proj0, G0, L_mat, f_nl, x, Matrix.mulVec, dotProduct, add_assoc] using h1
      intro τ hτ
      exact (hcoord hy hτ).trans (hcoord hy_opt_traj hτ).symm
    have hmin : costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y_opt u_opt ≤
        valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s := by
      have hne : (achievableCosts (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) s).Nonempty :=
        ⟨_, mem_achievableCosts_iff.mpr ⟨u_opt, hu_opt, y_opt, hy_opt_traj, hL_opt, rfl⟩⟩
      rw [valueFunction_def]
      refine le_csInf hne ?_
      rintro J hJ
      obtain ⟨u, hu, y, hy, hL_int, rfl⟩ := mem_achievableCosts_iff.mp hJ
      have hu_mem := (mem_admissibleControls_iff.mp hu).2
      have heq0 := hy0_eq hu hy
      have hg_eq : g (y T).ofLp = g (y_opt T).ofLp := by
        simp only [g, heq0 T (right_mem_Icc.mpr (by norm_num))]
      have hint_le : ∫ τ in s..T, L (y_opt τ).ofLp (u_opt τ) τ ≤
          ∫ τ in s..T, L (y τ).ofLp (u τ) τ := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hL_opt)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hL_int)
          fun τ hτ ↦ ?_
        have hτ0 := heq0 τ hτ
        have hu1 := (hu_mem τ hτ).1
        dsimp only [L, u_opt]; rw [hτ0]; linarith
      rw [costFunctional_apply, costFunctional_apply]; linarith
    exact ⟨u_opt, hu_opt, hBV0, y_opt, hy_opt_traj, by linarith⟩
  have hEy_ub : ∀ u_seq : ℕ → ℝ, (∀ k, u_seq k ∈ U_fin) →
      podProjErrorSq V_Y M (varStepFullRollout t T N_t L_mat f_nl s x u_seq) ≤ E_y := by
    intro u_seq hu_seq
    let u_f : (Fin M) → ℝ := fun k ↦ u_seq k.1
    have hu_f : u_f ∈ paths := Fintype.mem_piFinset.mpr fun k ↦ hu_seq k.1
    have hroll_eq : ∀ j ≤ M,
        varStepFullRollout t T N_t L_mat f_nl s x u_seq j =
          varStepFullRollout t T N_t L_mat f_nl s x
            (fun k ↦ if hk : k < M then u_f ⟨k, hk⟩ else -1) j := by
      intro j hj
      induction j with
      | zero => simp [varStepFullRollout_zero]
      | succ j' ih =>
        rw [varStepFullRollout_succ, varStepFullRollout_succ, ih (Nat.le_of_lt hj)]
        simp only [Nat.lt_of_succ_le hj, ↓reduceDIte, u_f]
    have hpod_eq : podProjErrorSq V_Y M (varStepFullRollout t T N_t L_mat f_nl s x u_seq) =
        podProjErrorSq V_Y M (varStepFullRollout t T N_t L_mat f_nl s x
          (fun k ↦ if hk : k < M then u_f ⟨k, hk⟩ else -1)) := by
      rw [podProjErrorSq_def, podProjErrorSq_def]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hroll_eq j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hpod_eq]
    exact Finset.le_sup' (f := fun u_g ↦ podProjErrorSq V_Y M
      (varStepFullRollout t T N_t L_mat f_nl s x fun k ↦ if hk : k < M then u_g ⟨k, hk⟩ else -1))
      hu_f
  have hEf_ub : ∀ u_seq : ℕ → ℝ, (∀ k, u_seq k ∈ U_fin) →
      deimBasisErrorSq V_F f_nl u_seq I M (varStepFullRollout t T N_t L_mat f_nl s x u_seq) ≤
        E_f := by
    intro u_seq hu_seq
    let u_f : (Fin M) → ℝ := fun k ↦ u_seq k.1
    have hu_f : u_f ∈ paths := Fintype.mem_piFinset.mpr fun k ↦ hu_seq k.1
    have hroll_eq : ∀ j ≤ M,
        varStepFullRollout t T N_t L_mat f_nl s x u_seq j =
          varStepFullRollout t T N_t L_mat f_nl s x
            (fun k ↦ if hk : k < M then u_f ⟨k, hk⟩ else -1) j := by
      intro j hj
      induction j with
      | zero => simp [varStepFullRollout_zero]
      | succ j' ih =>
        rw [varStepFullRollout_succ, varStepFullRollout_succ, ih (Nat.le_of_lt hj)]
        simp only [Nat.lt_of_succ_le hj, ↓reduceDIte, u_f]
    have hdeim_eq : deimBasisErrorSq V_F f_nl u_seq I M
          (varStepFullRollout t T N_t L_mat f_nl s x u_seq) =
        deimBasisErrorSq V_F f_nl (fun k ↦ if hk : k < M then u_f ⟨k, hk⟩ else -1) I M
          (varStepFullRollout t T N_t L_mat f_nl s x
            (fun k ↦ if hk : k < M then u_f ⟨k, hk⟩ else -1)) := by
      rw [deimBasisErrorSq_def, deimBasisErrorSq_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < M := Finset.mem_range.mp hj
      rw [hroll_eq j hj_lt.le]
      simp only [hj_lt, ↓reduceDIte, u_f]
    rw [hdeim_eq]
    exact Finset.le_sup' (f := fun u_g ↦ deimBasisErrorSq V_F f_nl
      (fun k ↦ if hk : k < M then u_g ⟨k, hk⟩ else -1) I M
      (varStepFullRollout t T N_t L_mat f_nl s x fun k ↦ if hk : k < M then u_g ⟨k, hk⟩ else -1))
      hu_f
  have hthm := theorem1_semiImplicit_pod_deim_valueFunction_convergence (t := t) (s := s) (T := T)
    (M_fnl := 1) (L_fnl := 1) (K_fnl := 1) (L_fu := 1 / 4) (M_L := 2) (L_L := 1) (K_L := 1)
    (L_Lu := 1) (L_g := 1) (V_u := 0) (δ_u := 1) (c := 1) (E_y := E_y) (E_f := E_f)
    (by norm_num) (by omega) (by norm_num) L_mat V_Y P_deim V_F f_nl L g U_fin hU U hU_sub
    hnet hVY hmu zero_le_one zero_le_one zero_le_one (by norm_num) zero_le_one zero_le_one
    zero_le_one zero_le_one le_rfl hf0 hf_lip hf_time hf_ctrl hp_deim hL_bdd hL_lip hL_time
    hL_ctrl hg_lip hf_cont hL_cont x hbv_inf hEy_ub hEf_ub
  refine ⟨E_y, E_f, fun h0 ↦ ?_, fun _ _ ↦ by simp [g, x], hf_ctrl, hthm⟩
  have := congrFun (congrFun h0 0) 0; simp [L_mat] at this

private lemma isCaratheodoryLipschitzOn_clampG0 :
    ODE.IsCaratheodoryLipschitzOn
      (fun τ z0 : ℝ ↦ -2 * z0 + min 1 (max (-1) z0) / 4 + τ / 4) 0 1 (fun _ ↦ 3) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall (fun _ ↦ by norm_num), fun z0 ↦
      (continuous_const.add (continuous_id.div_const 4)).aestronglyMeasurable, ?_, ?_⟩
  · refine IntegrableOn.of_bound measure_Icc_lt_top
      ((continuous_const.add (continuous_id.div_const 4)).aestronglyMeasurable) 1 ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    have hclamp0 : min (1 : ℝ) (max (-1) 0) = 0 := by norm_num
    simp only [hclamp0, Real.norm_eq_abs]; rw [abs_le]
    constructor <;> linarith [hτ.1, hτ.2]
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ _ z₁ z₂ ↦ ?_)
    have h1 : (-2 * z₁ + min 1 (max (-1) z₁) / 4 + τ / 4) -
        (-2 * z₂ + min 1 (max (-1) z₂) / 4 + τ / 4) =
        -2 * (z₁ - z₂) + (min 1 (max (-1) z₁) - min 1 (max (-1) z₂)) / 4 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h1]
    have hc := abs_clamp_sub_clamp_le z₁ z₂
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_nonneg (z₁ - z₂)])

private lemma matrix_of_eq_zero_isOrthonormalCols :
    ∀ {m_dim k_dim : ℕ}, m_dim = 2 → k_dim = 1 →
      (Matrix.of (fun (i : Fin m_dim) (_ : Fin k_dim) ↦
        if i.1 = 0 then (1 : ℝ) else 0)).IsOrthonormalCols
  | 2, 1, rfl, rfl => by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]

private lemma matrix_of_deimSelection_isUnit :
    ∀ {m_dim r_dim : ℕ}, m_dim = 2 → r_dim = 1 →
      ∀ (p : Fin r_dim → Fin m_dim), (∀ j, (p j).1 = 0) →
        IsUnit ((Matrix.deimSelectionMatrix p)ᵀ *
          Matrix.of (fun (i : Fin m_dim) (_ : Fin r_dim) ↦ if i.1 = 0 then (1 : ℝ) else 0))
  | 2, 1, rfl, rfl, p, hp => by
    have hp0 : p = fun _ ↦ (0 : Fin 2) := funext fun j ↦ Fin.ext (hp j)
    subst hp0
    have h1 : (Matrix.deimSelectionMatrix (fun _ : Fin 1 ↦ (0 : Fin 2)))ᵀ *
        Matrix.of (fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then (1 : ℝ) else 0) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.deimSelectionMatrix_apply]
    rw [h1]; exact isUnit_one

private lemma matrix_of_apply_ne_zero {m_dim k_dim : ℕ} (i : Fin m_dim) (k : Fin k_dim)
    (hi : i.1 ≠ 0) :
    Matrix.of (fun (a : Fin m_dim) (_ : Fin k_dim) ↦ if a.1 = 0 then (1 : ℝ) else 0) i k = 0 := by
  rw [Matrix.of_apply]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hi)

private lemma tensor2x2_V_isOrthonormalCols :
    let V : (m : Fin 2) → Matrix (Fin (![2, 2] m)) (Fin (![1, 1] m)) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    ∀ m : Fin 2, (V m).IsOrthonormalCols := by
  intro V m
  fin_cases m <;> exact matrix_of_eq_zero_isOrthonormalCols rfl rfl

private lemma tensor2x2_deimSelection_isUnit :
    let V : (m : Fin 2) → Matrix (Fin (![2, 2] m)) (Fin (![1, 1] m)) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let p : (m : Fin 2) → Fin (![1, 1] m) → Fin (![2, 2] m) :=
      fun m _ ↦ ⟨0, by fin_cases m <;> decide⟩
    ∀ m : Fin 2, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * V m) := by
  intro V p m
  fin_cases m <;> exact matrix_of_deimSelection_isUnit rfl rfl _ (fun _ ↦ rfl)

private lemma tensor2x2_kroneckerModeSumMatrix_eq :
    let A : (m : Fin 2) → Matrix (Fin (![2, 2] m)) (Fin (![2, 2] m)) ℝ :=
      fun _ ↦ Matrix.diagonal fun i ↦ if i.1 = 0 then (-1 : ℝ) else -2
    kroneckerModeSumMatrix A =
      -Matrix.diagonal (fun idx : TensorIdx 2 ![2, 2] ↦
        ∑ m : Fin 2, if (idx m).1 = 0 then (1 : ℝ) else 2) := by
  intro A
  ext i j
  rw [kroneckerModeSumMatrix_def, Matrix.sepKronOp_apply, Matrix.neg_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_eq_single m]
    · rw [Matrix.singleModeEndo_same]
      simp only [A, Matrix.diagonal_apply_eq]
      split_ifs <;> norm_num
    · intro m' _ hm'
      rw [Matrix.singleModeEndo_ne (Θ := fun l ↦ Fin (![2, 2] l)) m (A m) hm',
        Matrix.one_apply_eq]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  · simp only [hij, ↓reduceIte, neg_zero]
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hij
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
    by_cases hm : m₀ = m
    · subst hm
      rw [Matrix.singleModeEndo_same]
      exact Matrix.diagonal_apply_ne _ hm₀
    · rw [Matrix.singleModeEndo_ne (Θ := fun l ↦ Fin (![2, 2] l)) m (A m) hm]
      exact Matrix.one_apply_ne hm₀

private lemma tensor2x2_lpLogNorm_eq :
    let A : (m : Fin 2) → Matrix (Fin (![2, 2] m)) (Fin (![2, 2] m)) ℝ :=
      fun _ ↦ Matrix.diagonal fun i ↦ if i.1 = 0 then (-1 : ℝ) else -2
    Matrix.lpLogNorm 2 (kroneckerModeSumMatrix A) = -2 := by
  intro A
  let idx0 : TensorIdx 2 ![2, 2] := fun m ↦ ⟨0, by fin_cases m <;> decide⟩
  have : Nonempty (TensorIdx 2 ![2, 2]) := ⟨idx0⟩
  rw [tensor2x2_kroneckerModeSumMatrix_eq, Matrix.lpLogNorm_neg_diagonal]
  refine le_antisymm (Finset.sup'_le _ _ fun idx _ ↦ ?_)
    ((Finset.le_sup' (fun j : TensorIdx 2 ![2, 2] ↦
      -(∑ m : Fin 2, if (j m).1 = 0 then (1 : ℝ) else 2))
      (Finset.mem_univ idx0)).trans_eq' ?_)
  · rw [Fin.sum_univ_two]; split_ifs <;> norm_num
  · rw [Fin.sum_univ_two]
    have h0 : (idx0 0).1 = 0 := rfl
    have h1 : (idx0 1).1 = 0 := rfl
    simp [h0, h1]; norm_num

private lemma tensor2x2_proj_apply_idx1 :
    let V : (m : Fin 2) → Matrix (Fin (![2, 2] m)) (Fin (![1, 1] m)) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let idx1 : TensorIdx 2 ![2, 2] := fun m ↦ ⟨1, by fin_cases m <;> decide⟩
    ((hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ (fun _ ↦ (1 : ℝ))) idx1 = 0 := by
  intro V idx1
  rw [← Matrix.mulVec_mulVec, ← hoPodProject_eq_transpose_hoPodKronBasis_mulVec,
    ← hoPodLift_eq_hoPodKronBasis_mulVec, hoPodLift_hoPodProject,
    Matrix.multilinearContract_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)), zero_mul]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : V 0 (idx1 0) k = 0 :=
    matrix_of_apply_ne_zero (idx1 0) k (by decide)
  rw [h0, zero_mul]

private lemma tensor2x2_F_arr_lipschitz {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (idx0 idx1 : ι) (clamp : ℝ → ℝ) (hclamp : ∀ a, clamp a = min 1 (max (-1) a))
    (F_arr : W → (ι → ℝ) → ℝ → ℝ → (ι → ℝ))
    (hF : ∀ w z u τ idx, F_arr w z u τ idx =
      if idx = idx0 then clamp (z idx0) / 4 + τ / 4
      else if idx = idx1 then clamp (z idx1) / 4 + u / 4 else 0)
    (w₁ w₂ : W) (z₁ z₂ : ι → ℝ) (u τ : ℝ) :
    ‖WithLp.toLp 2 (F_arr w₁ z₁ u τ - F_arr w₂ z₂ u τ)‖ ≤
      (1 : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ := by
  have hcoord : ∀ a b c : ℝ,
      |clamp a / 4 + c / 4 - (clamp b / 4 + c / 4)| ≤ |a - b| := by
    intro a b c
    rw [hclamp a, hclamp b, show min 1 (max (-1) a) / 4 + c / 4 -
        (min 1 (max (-1) b) / 4 + c / 4) =
      (min 1 (max (-1) a) - min 1 (max (-1) b)) / 4 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_clamp_sub_clamp_le a b, abs_nonneg (a - b)]
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← sq_abs (z₁ i - z₂ i), ← sq_abs (F_arr w₁ z₁ u τ i - F_arr w₂ z₂ u τ i)]
  refine (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr ?_
  simp only [hF]
  by_cases hi0 : i = idx0
  · subst hi0; simp only [↓reduceIte]; exact hcoord _ _ _
  · by_cases hi1 : i = idx1
    · subst hi1; simp only [hi0, ↓reduceIte]; exact hcoord _ _ _
    · simp only [hi0, hi1, ↓reduceIte, sub_self, abs_zero, abs_nonneg]

/-- Non-degenerate 2D×2D multilinear dissipative semilinear optimal control problem (`d = 2`,
`n = ![2, 2]`, `k = ![1, 1]`, `r = ![1, 1]`, `A 0 = A 1 = diag(-1, -2)`, `U_fin = {-1, 1}`,
`U = [-1, 1]`, `t = s = 0 < T = 1`, `N_t = 2`) jointly inhabiting all hypotheses of both
`theorem1_array_hoPodDeim_valueFunction_convergence` and
`theorem1_semiImplicit_hoPodDeim_valueFunction_convergence`. -/
theorem theorem1_hoPodDeim_joint_hypotheses_witness :
    let n : Fin 2 → ℕ := ![2, 2]
    let k : Fin 2 → ℕ := ![1, 1]
    let r : Fin 2 → ℕ := ![1, 1]
    let t : ℝ := 0
    let s : ℝ := 0
    let T : ℝ := 1
    let N_t : ℕ := 2
    let A : (m : Fin 2) → Matrix (Fin (n m)) (Fin (n m)) ℝ :=
      fun _ ↦ Matrix.diagonal fun i ↦ if i.1 = 0 then -1 else -2
    let B : (m : Fin 2) → Matrix (Fin (n m)) (Fin (n m)) ℝ := fun _ ↦ 0
    let V : (m : Fin 2) → Matrix (Fin (n m)) (Fin (k m)) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let Φ : (m : Fin 2) → Matrix (Fin (n m)) (Fin (r m)) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let p : (m : Fin 2) → Fin (r m) → Fin (n m) := fun m _ ↦ ⟨0, by fin_cases m <;> decide⟩
    let idx0 : TensorIdx 2 n := fun m ↦ ⟨0, by fin_cases m <;> decide⟩
    let idx1 : TensorIdx 2 n := fun m ↦ ⟨1, by fin_cases m <;> decide⟩
    let clamp : ℝ → ℝ := fun a ↦ min 1 (max (-1) a)
    let F_arr : (TensorIdx 2 n → ℝ) → (TensorIdx 2 n → ℝ) → ℝ → ℝ → (TensorIdx 2 n → ℝ) :=
      fun _ z u τ idx ↦
        if idx = idx0 then clamp (z idx0) / 4 + τ / 4
        else if idx = idx1 then clamp (z idx1) / 4 + u / 4 else 0
    let L : (TensorIdx 2 n → ℝ) → ℝ → ℝ → ℝ := fun z u τ ↦ clamp (z idx0) / 4 + u + τ / 4
    let g : (TensorIdx 2 n → ℝ) → ℝ := fun z ↦ z idx0
    let U_fin : Finset ℝ := {-1, 1}
    let U : Set ℝ := Set.Icc (-1) 1
    let X : TensorIdx 2 n → ℝ := fun _ ↦ 1
    let hU : U_fin.Nonempty := ⟨-1, by simp [U_fin]⟩
    let L_mat := kroneckerModeSumMatrix A
    let dt := Dynamics.timeGridStep t T N_t
    let ζ_full := max 1 (1 - dt * Matrix.lpLogNorm 2 L_mat)⁻¹
    let C_time := semiImplicitTimeErrorConst t T 1 1 1 1 1 1 L_mat ζ_full X
    let C_ctrl := semiImplicitCtrlErrorConst t T 1 (1 / 4) 1 1 1 L_mat ζ_full
    let C_red := semiImplicitRedErrorConst t T dt N_t 1 (hoDeimCoeff Φ p) 1 1 L_mat
      (hoPodKronBasis V) (hoDeimKronProj Φ p)
    ∃ E_y E_f : ℝ,
      A 0 = Matrix.diagonal ![-1, -2] ∧ A 1 = Matrix.diagonal ![-1, -2] ∧
      Matrix.lpLogNorm 2 L_mat = -2 ∧ 0 < E_y ∧ g X ≠ 0 ∧
      |valueFunction
          (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp +
            F_arr (arrayModeSumOp B z.ofLp) z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 X) s -
          arrayContSemiImplicitHJB t T N_t V A B Φ p F_arr L g U_fin hU (hoPodProject V X) s| ≤
        (C_time + C_ctrl * 0) * dt + C_ctrl * (T - t) * 1 + C_red * Real.sqrt (E_y + E_f) ∧
      |valueFunction
          (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp +
            F_arr (arrayModeSumOp B z.ofLp) z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 X) s -
          redContSemiImplicitHJB t T N_t L_mat (hoPodKronBasis V) (hoDeimKronProj Φ p)
            (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s') L g U_fin hU
            (hoPodProject V X) s| ≤
        (C_time + C_ctrl * 0) * dt + C_ctrl * (T - t) * 1 + C_red * Real.sqrt (E_y + E_f) := by
  intro n k r t s T N_t A B V Φ p idx0 idx1 clamp F_arr L g U_fin U X hU L_mat dt ζ_full
    C_time C_ctrl C_red
  have : ∀ m : Fin 2, NeZero (r m) := fun m ↦ by fin_cases m <;> exact ⟨by decide⟩
  have hidx01 : idx0 ≠ idx1 := fun h ↦ by
    have := congrArg (fun f ↦ (f 0).1) h; simp [idx0, idx1] at this
  let f_nl : (TensorIdx 2 n → ℝ) → ℝ → ℝ → (TensorIdx 2 n → ℝ) :=
    fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s'
  let M : ℕ := varStepCount t T N_t s
  let I : ℕ → ℝ := varStepGrid t T N_t s
  let paths := Fintype.piFinset fun _ : Fin M ↦ U_fin
  let u0_path : Fin M → ℝ := fun _ ↦ -1
  have hu0_path : u0_path ∈ paths := Fintype.mem_piFinset.mpr fun _ ↦ by simp [u0_path, U_fin]
  let E_y : ℝ := paths.sup' ⟨u0_path, hu0_path⟩ fun u_f ↦
    podProjErrorSq (hoPodKronBasis V) M
      (varStepFullRollout t T N_t L_mat f_nl s X fun j ↦ if hj : j < M then u_f ⟨j, hj⟩ else -1)
  let E_f : ℝ := paths.sup' ⟨u0_path, hu0_path⟩ fun u_f ↦
    deimBasisErrorSq (hoDeimKronBasis Φ) f_nl
      (fun j ↦ if hj : j < M then u_f ⟨j, hj⟩ else -1) I M
      (varStepFullRollout t T N_t L_mat f_nl s X fun j ↦ if hj : j < M then u_f ⟨j, hj⟩ else -1)
  have hU_sub : (U_fin : Set ℝ) ⊆ U := by
    intro w hw; simp only [U_fin, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simp [U]
  have hnet : ∀ w ∈ U, ∃ u_d ∈ U_fin, dist w u_d ≤ (1 : ℝ) := fun w hw ↦ by
    rcases le_total w 0 with hw0 | hw0
    · refine ⟨-1, by simp [U_fin], ?_⟩
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hw.1, hw.2]
    · refine ⟨1, by simp [U_fin], ?_⟩
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hV : ∀ m : Fin 2, (V m).IsOrthonormalCols := tensor2x2_V_isOrthonormalCols
  have hΦ : ∀ m : Fin 2, (Φ m).IsOrthonormalCols := tensor2x2_V_isOrthonormalCols
  have hp : ∀ m : Fin 2, Function.Injective (p m) := fun m i j _ ↦ by
    fin_cases m <;> exact Subsingleton.elim (α := Fin 1) i j
  have hInv : ∀ m : Fin 2, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m) :=
    tensor2x2_deimSelection_isUnit
  have hmu_eq : Matrix.lpLogNorm 2 L_mat = -2 := tensor2x2_lpLogNorm_eq
  have hmu : dt * Matrix.lpLogNorm 2 L_mat < 1 := by
    dsimp only [dt]; rw [Dynamics.timeGridStep_apply, hmu_eq]; norm_num
  have hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (F_arr (arrayModeSumOp B 0) 0 u τ)‖ ≤ (1 : ℝ) := fun u hu τ hτ ↦ by
    refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : TensorIdx 2 n, ‖F_arr (arrayModeSumOp B 0) 0 u τ i‖ ^ 2 =
        (τ / 4) ^ 2 + (u / 4) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({idx0, idx1} : Finset (TensorIdx 2 n)))]
      · rw [Finset.sum_pair hidx01]
        have h0 : F_arr (arrayModeSumOp B 0) 0 u τ idx0 = τ / 4 := by simp [F_arr, clamp]
        have h1 : F_arr (arrayModeSumOp B 0) 0 u τ idx1 = u / 4 := by
          simp [F_arr, clamp, hidx01.symm]
        simp only [h0, h1, Real.norm_eq_abs, sq_abs]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [F_arr, hi.1, hi.2]
    rw [hsum]; nlinarith [sq_nonneg τ, sq_nonneg u, hτ.1, hτ.2, hu.1, hu.2]
  have hf_lip : ∀ z₁ z₂ : TensorIdx 2 n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (F_arr (arrayModeSumOp B z₁) z₁ u τ -
        F_arr (arrayModeSumOp B z₂) z₂ u τ)‖ ≤ (1 : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ :=
    fun z₁ z₂ u _ τ _ ↦
      tensor2x2_F_arr_lipschitz idx0 idx1 clamp (fun _ ↦ rfl) F_arr (fun _ _ _ _ _ ↦ rfl)
        (arrayModeSumOp B z₁) (arrayModeSumOp B z₂) z₁ z₂ u τ
  have hf_time : ∀ z : TensorIdx 2 n → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      ‖WithLp.toLp 2 (F_arr (arrayModeSumOp B z) z u τ₁ -
        F_arr (arrayModeSumOp B z) z u τ₂)‖ ≤ (1 : ℝ) * |τ₁ - τ₂| :=
    fun z u _ τ₁ _ τ₂ _ ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single idx0]
      · simp only [Pi.sub_apply, F_arr, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        rw [show clamp (z idx0) / 4 + τ₁ / 4 - (clamp (z idx0) / 4 + τ₂ / 4) =
          (τ₁ - τ₂) / 4 by ring]
        nlinarith [sq_nonneg (τ₁ - τ₂), sq_abs (τ₁ - τ₂)]
      · intro i _ hi
        simp only [Pi.sub_apply, F_arr, hi, ↓reduceIte]; split_ifs <;> simp
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have hf_ctrl : ∀ z : TensorIdx 2 n → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (F_arr (arrayModeSumOp B z) z u₁ τ -
        F_arr (arrayModeSumOp B z) z u₂ τ)‖ ≤ (1 / 4 : ℝ) * dist u₁ u₂ :=
    fun z u₁ _ u₂ _ _ _ ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single idx1]
      · simp only [Pi.sub_apply, F_arr, hidx01.symm, ↓reduceIte, Real.norm_eq_abs, sq_abs,
          Real.dist_eq, mul_pow]
        rw [show clamp (z idx1) / 4 + u₁ / 4 - (clamp (z idx1) / 4 + u₂ / 4) =
          (u₁ - u₂) / 4 by ring]
        linarith [sq_nonneg (u₁ - u₂)]
      · intro i _ hi
        simp only [Pi.sub_apply, F_arr, hi, ↓reduceIte]; split_ifs <;> simp
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have hL_bdd : ∀ z : TensorIdx 2 n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ (2 : ℝ) :=
    fun z u hu τ hτ ↦ by
      dsimp only [L]; have hc := abs_clamp_le_one (z idx0)
      rw [abs_le] at hc ⊢; constructor <;> linarith [hu.1, hu.2, hτ.1, hτ.2]
  have hL_lip : ∀ z₁ z₂ : TensorIdx 2 n → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ (1 : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ := fun z₁ z₂ _ _ _ _ ↦ by
    rw [one_mul, show L z₁ _ _ - L z₂ _ _ = (clamp (z₁ idx0) - clamp (z₂ idx0)) / 4 from by
      dsimp only [L]; ring]
    have hc : |clamp (z₁ idx0) - clamp (z₂ idx0)| / 4 ≤ |z₁ idx0 - z₂ idx0| := by
      linarith [abs_clamp_sub_clamp_le (z₁ idx0) (z₂ idx0), abs_nonneg (z₁ idx0 - z₂ idx0)]
    have hpr := PiLp.norm_apply_le (WithLp.toLp 2 (z₁ - z₂)) idx0
    rw [WithLp.ofLp_toLp, Pi.sub_apply, Real.norm_eq_abs] at hpr
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact hc.trans hpr
  have hL_time : ∀ z : TensorIdx 2 n → ℝ, ∀ u ∈ U, ∀ τ₁ ∈ Icc t T, ∀ τ₂ ∈ Icc t T,
      |L z u τ₁ - L z u τ₂| ≤ (1 : ℝ) * |τ₁ - τ₂| := fun z u _ τ₁ _ τ₂ _ ↦ by
    rw [one_mul, show L z u τ₁ - L z u τ₂ = (τ₁ - τ₂) / 4 from by dsimp only [L]; ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_nonneg (τ₁ - τ₂)]
  have hL_ctrl : ∀ z : TensorIdx 2 n → ℝ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ τ ∈ Icc t T,
      |L z u₁ τ - L z u₂ τ| ≤ (1 : ℝ) * dist u₁ u₂ := fun z u₁ _ u₂ _ τ _ ↦ by
    rw [one_mul, show L z u₁ τ - L z u₂ τ = u₁ - u₂ from by dsimp only [L]; ring, Real.dist_eq]
  have hg_lip : ∀ z₁ z₂ : TensorIdx 2 n → ℝ,
      |g z₁ - g z₂| ≤ (1 : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖ := fun z₁ z₂ ↦ by
    rw [one_mul]; simpa [g] using PiLp.norm_apply_le (WithLp.toLp 2 (z₁ - z₂)) idx0
  have hf_cont : ∀ z : TensorIdx 2 n → ℝ,
      Continuous fun q : ℝ × ℝ ↦ F_arr (arrayModeSumOp B z) z q.1 q.2 := fun z ↦
    continuous_pi fun i ↦ by
      by_cases hi0 : i = idx0
      · simp only [F_arr, hi0, ↓reduceIte]; exact continuous_const.add (continuous_snd.div_const 4)
      · by_cases hi1 : i = idx1
        · simp only [F_arr, hi1, ↓reduceIte]
          exact continuous_const.add (continuous_fst.div_const 4)
        · simp only [F_arr, hi0, hi1, ↓reduceIte]; exact continuous_const
  have hL_cont : ∀ z : TensorIdx 2 n → ℝ, Continuous fun q : ℝ × ℝ ↦ L z q.1 q.2 := fun z ↦
    (continuous_const.add continuous_fst).add (continuous_snd.div_const 4)
  have hbv_inf : ∀ ε > 0, ∃ u ∈ admissibleControls s T U,
      eVariationOn u (Icc s T) ≤ ENNReal.ofReal 0 ∧
        ∃ y : ℝ → EuclideanSpace ℝ (TensorIdx 2 n),
          IsStateTrajectoryOn
            (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            s T (WithLp.toLp 2 X) u y ∧
          costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y u ≤
            valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
              (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 X) s + ε := by
    intro ε hε
    let u_opt : ℝ → ℝ := fun _ ↦ -1
    have hu_opt : u_opt ∈ admissibleControls s T U :=
      mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ by simp [u_opt, U]⟩
    have hBV0 : eVariationOn u_opt (Icc s T) ≤ ENNReal.ofReal 0 := by
      rw [eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ by rw [← h1, ← h2])]
      exact zero_le
    let hf_opt := semilinear_isCaratheodoryLipschitzOn (by norm_num : s ≤ T) le_rfl L_mat f_nl U
      zero_le_one hf0 hf_lip hf_cont hu_opt
    let y_opt := hf_opt.forwardSol (WithLp.toLp 2 X)
    obtain ⟨hy_opt_traj, hL_opt, _, _⟩ := semilinear_trajectory_wellPosed (t := t) (s := s)
      (T := T) (by norm_num) le_rfl L_mat f_nl L U zero_le_one zero_le_one zero_le_one hf0 hf_lip
      hL_bdd hL_lip hf_cont hL_cont (WithLp.toLp 2 X) hu_opt
    have hG0 := isCaratheodoryLipschitzOn_clampG0
    have hLmat_idx0 : ∀ v : TensorIdx 2 n → ℝ, (L_mat *ᵥ v) idx0 = -2 * v idx0 := fun v ↦ by
      dsimp only [L_mat]
      rw [tensor2x2_kroneckerModeSumMatrix_eq, Matrix.neg_mulVec, Pi.neg_apply,
        Matrix.mulVec_diagonal, Fin.sum_univ_two]
      have h0 : (idx0 0).1 = 0 := rfl
      have h1 : (idx0 1).1 = 0 := rfl
      simp only [h0, h1, ↓reduceIte]
      ring
    have hy0_eq : ∀ {u : ℝ → ℝ} {y : ℝ → EuclideanSpace ℝ (TensorIdx 2 n)},
        u ∈ admissibleControls s T U →
        IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          s T (WithLp.toLp 2 X) u y →
        ∀ τ ∈ Icc s T, (y τ).ofLp idx0 = (y_opt τ).ofLp idx0 := by
      intro u y _ hy
      have hcoord : ∀ {u' : ℝ → ℝ} {y' : ℝ → EuclideanSpace ℝ (TensorIdx 2 n)},
          IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            s T (WithLp.toLp 2 X) u' y' →
          EqOn (fun τ ↦ (y' τ).ofLp idx0) (hG0.forwardSol (X idx0)) (Icc s T) := by
        intro u' y' hy'
        obtain ⟨_, hy'_cont, hf_int', hsol'⟩ := isStateTrajectoryOn_iff.mp hy'
        let proj0 : EuclideanSpace ℝ (TensorIdx 2 n) →L[ℝ] ℝ := EuclideanSpace.proj idx0
        refine hG0.eqOn_forwardSol_of_eq_add_intervalIntegral (proj0.continuous.comp_continuousOn
          hy'_cont) fun r hr ↦ ?_
        have h1 := congrArg proj0 (hsol' r hr)
        have hii : IntervalIntegrable
            (fun τ ↦ WithLp.toLp 2 (L_mat *ᵥ (y' τ).ofLp + f_nl (y' τ).ofLp (u' τ) τ))
            volume s r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hf_int'.mono_set (Icc_subset_Icc_right hr.2))
        rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm proj0 hii] at h1
        simpa [proj0, f_nl, F_arr, hLmat_idx0, add_assoc] using h1
      intro τ hτ
      exact (hcoord hy hτ).trans (hcoord hy_opt_traj hτ).symm
    have hmin : costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) s T y_opt u_opt ≤
        valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 X) s := by
      have hne : (achievableCosts (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 X) s).Nonempty :=
        ⟨_, mem_achievableCosts_iff.mpr ⟨u_opt, hu_opt, y_opt, hy_opt_traj, hL_opt, rfl⟩⟩
      rw [valueFunction_def]
      refine le_csInf hne ?_
      rintro J hJ
      obtain ⟨u, hu, y, hy, hL_int, rfl⟩ := mem_achievableCosts_iff.mp hJ
      have hu_mem := (mem_admissibleControls_iff.mp hu).2
      have heq0 := hy0_eq hu hy
      have hg_eq : g (y T).ofLp = g (y_opt T).ofLp := by
        simp only [g, heq0 T (right_mem_Icc.mpr (by norm_num))]
      have hint_le : ∫ τ in s..T, L (y_opt τ).ofLp (u_opt τ) τ ≤
          ∫ τ in s..T, L (y τ).ofLp (u τ) τ := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hL_opt)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hL_int)
          fun τ hτ ↦ ?_
        have hτ0 := heq0 τ hτ
        have hu1 := (hu_mem τ hτ).1
        dsimp only [L, u_opt]; rw [hτ0]; linarith
      rw [costFunctional_apply, costFunctional_apply]; linarith
    exact ⟨u_opt, hu_opt, hBV0, y_opt, hy_opt_traj, by linarith⟩
  have hroll_eq_fn : ∀ (u_seq : ℕ → ℝ) (u_f : Fin M → ℝ),
      (∀ j : Fin M, u_f j = u_seq j.1) → ∀ j ≤ M,
        varStepFullRollout t T N_t L_mat f_nl s X u_seq j =
          varStepFullRollout t T N_t L_mat f_nl s X
            (fun l ↦ if hl : l < M then u_f ⟨l, hl⟩ else -1) j := by
    intro u_seq u_f huf j hj
    induction j with
    | zero => simp [varStepFullRollout_zero]
    | succ j' ih =>
      rw [varStepFullRollout_succ, varStepFullRollout_succ, ih (Nat.le_of_lt hj)]
      simp only [Nat.lt_of_succ_le hj, ↓reduceDIte, huf]
  have hEy_ub : ∀ u_seq : ℕ → ℝ, (∀ j, u_seq j ∈ U_fin) →
      podProjErrorSq (hoPodKronBasis V) M (varStepFullRollout t T N_t L_mat f_nl s X u_seq) ≤
        E_y := by
    intro u_seq hu_seq
    let u_f : Fin M → ℝ := fun j ↦ u_seq j.1
    have hu_f : u_f ∈ paths := Fintype.mem_piFinset.mpr fun j ↦ hu_seq j.1
    have hpod_eq : podProjErrorSq (hoPodKronBasis V) M
          (varStepFullRollout t T N_t L_mat f_nl s X u_seq) =
        podProjErrorSq (hoPodKronBasis V) M
          (varStepFullRollout t T N_t L_mat f_nl s X
            (fun l ↦ if hl : l < M then u_f ⟨l, hl⟩ else -1)) := by
      rw [podProjErrorSq_def, podProjErrorSq_def]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hroll_eq_fn u_seq u_f (fun _ ↦ rfl) j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hpod_eq]
    exact Finset.le_sup' (f := fun u_g ↦ podProjErrorSq (hoPodKronBasis V) M
      (varStepFullRollout t T N_t L_mat f_nl s X
        fun l ↦ if hl : l < M then u_g ⟨l, hl⟩ else -1)) hu_f
  have hEf_ub : ∀ u_seq : ℕ → ℝ, (∀ j, u_seq j ∈ U_fin) →
      deimBasisErrorSq (hoDeimKronBasis Φ) f_nl u_seq I M
        (varStepFullRollout t T N_t L_mat f_nl s X u_seq) ≤ E_f := by
    intro u_seq hu_seq
    let u_f : Fin M → ℝ := fun j ↦ u_seq j.1
    have hu_f : u_f ∈ paths := Fintype.mem_piFinset.mpr fun j ↦ hu_seq j.1
    have hdeim_eq : deimBasisErrorSq (hoDeimKronBasis Φ) f_nl u_seq I M
          (varStepFullRollout t T N_t L_mat f_nl s X u_seq) =
        deimBasisErrorSq (hoDeimKronBasis Φ) f_nl
          (fun l ↦ if hl : l < M then u_f ⟨l, hl⟩ else -1) I M
          (varStepFullRollout t T N_t L_mat f_nl s X
            (fun l ↦ if hl : l < M then u_f ⟨l, hl⟩ else -1)) := by
      rw [deimBasisErrorSq_def, deimBasisErrorSq_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < M := Finset.mem_range.mp hj
      rw [hroll_eq_fn u_seq u_f (fun _ ↦ rfl) j hj_lt.le]
      simp only [hj_lt, ↓reduceDIte, u_f]
    rw [hdeim_eq]
    exact Finset.le_sup' (f := fun u_g ↦ deimBasisErrorSq (hoDeimKronBasis Φ) f_nl
      (fun l ↦ if hl : l < M then u_g ⟨l, hl⟩ else -1) I M
      (varStepFullRollout t T N_t L_mat f_nl s X
        fun l ↦ if hl : l < M then u_g ⟨l, hl⟩ else -1)) hu_f
  have hEy_pos : 0 < E_y := by
    have hle : podProjErrorSq (hoPodKronBasis V) M
        (varStepFullRollout t T N_t L_mat f_nl s X fun _ ↦ -1) ≤ E_y :=
      hEy_ub (fun _ ↦ -1) (fun _ ↦ by simp [U_fin])
    have h0_le : ‖WithLp.toLp 2 (X - (hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ X)‖ ^ 2 ≤
        podProjErrorSq (hoPodKronBasis V) M
          (varStepFullRollout t T N_t L_mat f_nl s X fun _ ↦ -1) := by
      rw [podProjErrorSq_def]
      simpa [varStepFullRollout_zero] using
        Finset.single_le_sum (f := fun j ↦
          ‖WithLp.toLp 2 (varStepFullRollout t T N_t L_mat f_nl s X (fun _ ↦ -1) j -
            (hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ
              varStepFullRollout t T N_t L_mat f_nl s X (fun _ ↦ -1) j)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ M))
    have hnorm_ge : (1 : ℝ) ≤
        ‖WithLp.toLp 2 (X - (hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ X)‖ := by
      have hpr := PiLp.norm_apply_le
        (WithLp.toLp 2 (X - (hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ X)) idx1
      rw [WithLp.ofLp_toLp, Pi.sub_apply, Real.norm_eq_abs, tensor2x2_proj_apply_idx1] at hpr
      simpa [X] using hpr
    nlinarith
  have hthm_arr := theorem1_array_hoPodDeim_valueFunction_convergence (t := t) (s := s) (T := T)
    (M_fnl := 1) (L_fnl := 1) (K_fnl := 1) (L_fu := 1 / 4) (M_L := 2) (L_L := 1) (K_L := 1)
    (L_Lu := 1) (L_g := 1) (V_u := 0) (δ_u := 1) (E_y := E_y) (E_f := E_f)
    (by norm_num) (by omega) (by norm_num) V A B Φ p F_arr L g U_fin hU U hU_sub hnet
    hV hΦ hp hInv hmu zero_le_one zero_le_one zero_le_one (by norm_num) zero_le_one zero_le_one
    zero_le_one zero_le_one le_rfl hf0 hf_lip hf_time hf_ctrl hL_bdd hL_lip hL_time hL_ctrl
    hg_lip hf_cont hL_cont X hbv_inf hEy_ub hEf_ub
  have hthm_red :
      |valueFunction
          (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp +
            F_arr (arrayModeSumOp B z.ofLp) z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 X) s -
          redContSemiImplicitHJB t T N_t L_mat (hoPodKronBasis V) (hoDeimKronProj Φ p)
            (fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s') L g U_fin hU
            (hoPodProject V X) s| ≤
        (C_time + C_ctrl * 0) * dt + C_ctrl * (T - t) * 1 + C_red * Real.sqrt (E_y + E_f) := by
    rwa [arrayContSemiImplicitHJB_eq_redContSemiImplicitHJB t T N_t hV A B Φ p F_arr L g U_fin hU]
      at hthm_arr
  have hA0 : A 0 = Matrix.diagonal ![-1, -2] := by
    change Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then (-1 : ℝ) else -2) =
      Matrix.diagonal ![-1, -2]
    congr 1; ext i; fin_cases i <;> rfl
  have hA1 : A 1 = Matrix.diagonal ![-1, -2] := by
    change Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then (-1 : ℝ) else -2) =
      Matrix.diagonal ![-1, -2]
    congr 1; ext i; fin_cases i <;> rfl
  exact ⟨E_y, E_f, hA0, hA1, hmu_eq, hEy_pos, by simp [g, X], hthm_arr, hthm_red⟩

/-- Non-degenerate 2D×2D multilinear joint-hypotheses witness for Proposition 4
(`semi_implicit_tensor_pod_deim_error_estimate`) with `d = 2`, `n = ![2, 2]`, `k = ![1, 1]`,
`r = ![1, 1]`, `A 0 = A 1 = diag(-1, -2)`, `dt = 1 / 2`, `N_t = 2`, `T = 1` (`N_t * dt = T`),
nontrivial nonlinear `f_nl`, explicit full/reduced rollouts `y` and `yhat` satisfying
`IsSemiImplicitFullSeq`, `IsSemiImplicitRedSeq`, `IsArraySemiImplicitStep`,
`yhat 0 = hoPodProject V (y 0)`, and strictly positive projection error `0 < podProjErrorSq`. -/
theorem prop4_tensor_pod_deim_joint_witness :
    let n : Fin 2 → ℕ := ![2, 2]
    let k : Fin 2 → ℕ := ![1, 1]
    let r : Fin 2 → ℕ := ![1, 1]
    let dt : ℝ := 1 / 2
    let N_t : ℕ := 2
    let T : ℝ := 1
    let A : (m : Fin 2) → Matrix (Fin (n m)) (Fin (n m)) ℝ :=
      fun _ ↦ Matrix.diagonal fun i ↦ if i.1 = 0 then -1 else -2
    let B : (m : Fin 2) → Matrix (Fin (n m)) (Fin (n m)) ℝ := fun _ ↦ 0
    let V : (m : Fin 2) → Matrix (Fin (n m)) (Fin (k m)) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let Φ : (m : Fin 2) → Matrix (Fin (n m)) (Fin (r m)) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let p : (m : Fin 2) → Fin (r m) → Fin (n m) := fun m _ ↦ ⟨0, by fin_cases m <;> decide⟩
    let idx0 : TensorIdx 2 n := fun m ↦ ⟨0, by fin_cases m <;> decide⟩
    let idx1 : TensorIdx 2 n := fun m ↦ ⟨1, by fin_cases m <;> decide⟩
    let clamp : ℝ → ℝ := fun a ↦ min 1 (max (-1) a)
    let F_arr : (TensorIdx 2 n → ℝ) → (TensorIdx 2 n → ℝ) → ℝ → ℝ → (TensorIdx 2 n → ℝ) :=
      fun _ z u τ idx ↦
        if idx = idx0 then clamp (z idx0) / 4 + τ / 4
        else if idx = idx1 then clamp (z idx1) / 4 + u / 4 else 0
    let f_nl : (TensorIdx 2 n → ℝ) → ℝ → ℝ → (TensorIdx 2 n → ℝ) :=
      fun Y u' s' ↦ F_arr (arrayModeSumOp B Y) Y u' s'
    let u : ℕ → ℝ := fun _ ↦ 1
    let t_grid : ℕ → ℝ := fun j ↦ (j : ℝ) * dt
    let X : TensorIdx 2 n → ℝ := fun _ ↦ 1
    let y := Dynamics.stateRollout
      (fun j z uk ↦ semiImplicitFullStep dt (kroneckerModeSumMatrix A) f_nl (t_grid j) z uk) X u
    let yhat := Dynamics.stateRollout
      (fun j zhat uk ↦ arraySemiImplicitStep dt V A B Φ p F_arr (t_grid j) zhat uk)
      (hoPodProject V X) u
    A 0 = Matrix.diagonal ![-1, -2] ∧ A 1 = Matrix.diagonal ![-1, -2] ∧
      (N_t : ℝ) * dt = T ∧
      IsSemiImplicitFullSeq dt (kroneckerModeSumMatrix A) f_nl u t_grid N_t y ∧
      IsSemiImplicitRedSeq dt (kroneckerModeSumMatrix A) (hoPodKronBasis V) (hoDeimKronProj Φ p)
        f_nl u t_grid N_t yhat ∧
      (∀ j ∈ Finset.Icc 1 N_t,
        IsArraySemiImplicitStep dt V A B Φ p F_arr (u (j - 1)) (t_grid (j - 1))
          (yhat (j - 1)) (yhat j)) ∧
      yhat 0 = hoPodProject V (y 0) ∧
      0 < podProjErrorSq (hoPodKronBasis V) N_t y ∧
      ∑ j ∈ Finset.range (N_t + 1),
          ‖WithLp.toLp 2 (y j - hoPodKronBasis V *ᵥ yhat j)‖ ^ 2 ≤
        semiImplicitErrorConst dt N_t 1 (hoDeimCoeff Φ p) (kroneckerModeSumMatrix A)
            (hoPodKronBasis V) (hoDeimKronProj Φ p) T *
          (podProjErrorSq (hoPodKronBasis V) N_t y +
            deimBasisErrorSq (hoDeimKronBasis Φ) f_nl u t_grid N_t y) := by
  intro n k r dt N_t T A B V Φ p idx0 idx1 clamp F_arr f_nl u t_grid X y yhat
  have : ∀ m : Fin 2, NeZero (r m) := fun m ↦ by fin_cases m <;> exact ⟨by decide⟩
  have hV : ∀ m : Fin 2, (V m).IsOrthonormalCols := tensor2x2_V_isOrthonormalCols
  have hΦ : ∀ m : Fin 2, (Φ m).IsOrthonormalCols := tensor2x2_V_isOrthonormalCols
  have hp : ∀ m : Fin 2, Function.Injective (p m) := fun m i j _ ↦ by
    fin_cases m <;> exact Subsingleton.elim (α := Fin 1) i j
  have hInv : ∀ m : Fin 2, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m) :=
    tensor2x2_deimSelection_isUnit
  have hdt_nn : 0 ≤ dt := by norm_num [dt]
  have hNT_eq : (N_t : ℝ) * dt = T := by norm_num [N_t, dt, T]
  have hmu_full : dt * Matrix.lpLogNorm 2 (kroneckerModeSumMatrix A) < 1 := by
    rw [tensor2x2_lpLogNorm_eq]; norm_num [dt]
  have hVY : (hoPodKronBasis V).IsOrthonormalCols :=
    hoPodKronBasis_def V ▸ Matrix.IsOrthonormalCols.modeKronOp hV
  have hmu_red :
      dt * Matrix.lpLogNorm 2 ((hoPodKronBasis V)ᵀ * kroneckerModeSumMatrix A * hoPodKronBasis V) <
        1 :=
    mul_lpLogNorm_galerkin_lt_one hdt_nn hVY hmu_full
  have hy_seq : IsSemiImplicitFullSeq dt (kroneckerModeSumMatrix A) f_nl u t_grid N_t y :=
    isSemiImplicitFullSeq_stateRollout hdt_nn hmu_full f_nl u t_grid N_t X
  have hyhat_eq : yhat = Dynamics.stateRollout
      (fun j zhat uk ↦ semiImplicitRedStep dt (kroneckerModeSumMatrix A) (hoPodKronBasis V)
        (hoDeimKronProj Φ p) f_nl (t_grid j) zhat uk)
      (hoPodProject V X) u := by
    dsimp only [yhat]
    congr 1; funext j zhat uk
    exact arraySemiImplicitStep_eq_semiImplicitRedStep dt hV A B Φ p F_arr (t_grid j) zhat uk
  have hyhat_seq :
      IsSemiImplicitRedSeq dt (kroneckerModeSumMatrix A) (hoPodKronBasis V) (hoDeimKronProj Φ p)
        f_nl u t_grid N_t yhat := by
    rw [hyhat_eq]
    exact isSemiImplicitRedSeq_stateRollout hdt_nn hmu_red (hoDeimKronProj Φ p) f_nl u t_grid N_t
      (hoPodProject V X)
  have hyhat_arr : ∀ j ∈ Finset.Icc 1 N_t,
      IsArraySemiImplicitStep dt V A B Φ p F_arr (u (j - 1)) (t_grid (j - 1))
        (yhat (j - 1)) (yhat j) :=
    (forall_isArraySemiImplicitStep_iff_isSemiImplicitRedSeq dt hV A B Φ p F_arr u t_grid N_t
      yhat).mpr hyhat_seq
  have hy0_proj : yhat 0 = hoPodProject V (y 0) := by
    simp [y, yhat, Dynamics.stateRollout_zero]
  have hy0_vec : yhat 0 = (hoPodKronBasis V)ᵀ *ᵥ y 0 := by
    rw [hy0_proj, hoPodProject_eq_transpose_hoPodKronBasis_mulVec]
  have hpod_pos : 0 < podProjErrorSq (hoPodKronBasis V) N_t y := by
    have h0_le : ‖WithLp.toLp 2 (X - (hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ X)‖ ^ 2 ≤
        podProjErrorSq (hoPodKronBasis V) N_t y := by
      rw [podProjErrorSq_def]
      simpa [y, Dynamics.stateRollout_zero] using
        Finset.single_le_sum (f := fun j ↦
          ‖WithLp.toLp 2 (y j - (hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ y j)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ N_t))
    have hnorm_ge : (1 : ℝ) ≤
        ‖WithLp.toLp 2 (X - (hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ X)‖ := by
      have hpr := PiLp.norm_apply_le
        (WithLp.toLp 2 (X - (hoPodKronBasis V * (hoPodKronBasis V)ᵀ) *ᵥ X)) idx1
      rw [WithLp.ofLp_toLp, Pi.sub_apply, Real.norm_eq_abs, tensor2x2_proj_apply_idx1] at hpr
      simpa [X] using hpr
    nlinarith
  have hprop4 := semi_implicit_tensor_pod_deim_error_estimate hV hΦ hp hInv hdt_nn hNT_eq.le
    hmu_red hy_seq hyhat_seq hy0_vec zero_le_one
    (fun j _ z₁ z₂ ↦ tensor2x2_F_arr_lipschitz idx0 idx1 clamp (fun _ ↦ rfl) F_arr
      (fun _ _ _ _ _ ↦ rfl) (arrayModeSumOp B z₁) (arrayModeSumOp B z₂) z₁ z₂ (u j) (t_grid j))
  have hA0 : A 0 = Matrix.diagonal ![-1, -2] := by
    change Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then (-1 : ℝ) else -2) =
      Matrix.diagonal ![-1, -2]
    congr 1; ext i; fin_cases i <;> rfl
  have hA1 : A 1 = Matrix.diagonal ![-1, -2] := by
    change Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then (-1 : ℝ) else -2) =
      Matrix.diagonal ![-1, -2]
    congr 1; ext i; fin_cases i <;> rfl
  exact ⟨hA0, hA1, hNT_eq, hy_seq, hyhat_seq, hyhat_arr, hy0_proj, hpod_pos, hprop4⟩

end Theorem1NonVacuity

end Papers.arxiv_2305_08803
