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

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2305_08803.ContinuousHJB
public import Papers.arxiv_2305_08803.ErrorEstimate
public import Papers.arxiv_2305_08803.TreeAndPruning

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuous-Time Semi-Implicit HJB Schemes and Time-Discretization Error (Section 6)

This module formalizes the continuous-time piecewise HJB dynamic programming equations
`\eqref{HJBt3}`–`\eqref{HJBt4}` from Section 6 of Gerhard Kirsten and Luca Saluzzi, *A multilinear
HJB-POD method for the optimal control of PDEs* (`arXiv:2305.08803v1`), their consistent
semi-implicit Euler counterparts aligned with `\eqref{semi_implicit_full}`–
`\eqref{semi_implicit_red}`, variable-first-step discrete rollout representations, and semilinear
Carathéodory trajectory well-posedness and stability bounds.

## Main declarations

- `hjbTimeStepIndex`, `hjbNextNode`, `hjbFirstStep`: time-interval lookup and first residual step
  `h₀ = t_{n+1} - s ∈ (0, Δt]` for `s ∈ [t, T)`.
- `fullContExplicitHJB`, `redContExplicitHJB`: explicit-Euler continuous-time HJB schemes
  `\eqref{HJBt3}` and `\eqref{HJBt4}`.
- `fullContSemiImplicitHJB`, `redContSemiImplicitHJB`: consistent semi-implicit continuous-time HJB
  schemes agreeing with `discreteHJB` at grid nodes and with `g` / `g ∘ V_Y` at `s = T`.
- `varStepGrid`, `varStepSize`, `varStepCount`, `varStepFullRollout`, `varStepRedRollout`,
  `varStepCost`: variable-first-step rollout representation bridging `fullContSemiImplicitHJB` and
  `redContSemiImplicitHJB` to `ErrorEstimate.semi_implicit_variable_first_step_error_sq_le`.
- `varGridControl`, `discrete_gronwall_varStep`, `inv_one_sub_mul_le_one_add`,
  `sum_intervalIntegral_varGrid`, `semiImplicitDiscRadius`, `semiImplicitContRadius`,
  `norm_varStepFullRollout_le`, `semilinear_isCaratheodoryLipschitzOn`,
  `semilinear_trajectory_wellPosed`, `semilinear_valueFunction_terminal`: grid control
  interpolation, variable-step discrete Grönwall lemma, rollout stability, and semilinear
  Carathéodory well-posedness.

## Source correspondence

- `KS_JSC.tex` lines 396, 685–692, 1006–1025, 1056–1093 (Sections
  2.1, 3.3.4, and 6: `\eqref{HJBt3}`, `\eqref{HJBt4}`, Theorem 1 time-discretization half).
-/

public section

namespace Papers.arxiv_2305_08803

open Finset Filter MeasureTheory PaperLib Set
open scoped InnerProductSpace Matrix NNReal Topology

/-! ### 1. Continuous-Time HJB Time Partition and Interpolation Schemes -/

section ContinuousTimeHJBSchemes

/-- Active interval index `n ∈ {0, …, N_t - 1}` such that `s ∈ [t_n, t_{n+1})` for `s ∈ [t, T)`
(`KS_JSC.tex` lines 1065, 1077). -/
noncomputable def hjbTimeStepIndex (t T : ℝ) (N_t : ℕ) (s : ℝ) : ℕ :=
  min (N_t - 1) ⌊(s - t) / Dynamics.timeGridStep t T N_t⌋₊

/-- Definitional expansion of `hjbTimeStepIndex`. -/
theorem hjbTimeStepIndex_def (t T : ℝ) (N_t : ℕ) (s : ℝ) :
    hjbTimeStepIndex t T N_t s =
      min (N_t - 1) ⌊(s - t) / Dynamics.timeGridStep t T N_t⌋₊ := by rfl

/-- Next discrete time node `t_{n+1}` following `s ∈ [t_n, t_{n+1})` (`KS_JSC.tex` lines 1063,
1075). -/
noncomputable def hjbNextNode (t T : ℝ) (N_t : ℕ) (s : ℝ) : ℝ :=
  Dynamics.timeGridNode t T N_t (hjbTimeStepIndex t T N_t s + 1)

/-- Definitional expansion of `hjbNextNode`. -/
theorem hjbNextNode_def (t T : ℝ) (N_t : ℕ) (s : ℝ) :
    hjbNextNode t T N_t s =
      Dynamics.timeGridNode t T N_t (hjbTimeStepIndex t T N_t s + 1) := by rfl

/-- Residual first time step `h₀ = t_{n+1} - s` from `s ∈ [t_n, t_{n+1})` to the next grid node
(`KS_JSC.tex` lines 1063, 1075). -/
noncomputable def hjbFirstStep (t T : ℝ) (N_t : ℕ) (s : ℝ) : ℝ :=
  hjbNextNode t T N_t s - s

/-- Definitional expansion of `hjbFirstStep`. -/
theorem hjbFirstStep_def (t T : ℝ) (N_t : ℕ) (s : ℝ) :
    hjbFirstStep t T N_t s = hjbNextNode t T N_t s - s := by rfl

/-- For `t < T`, `0 < N_t`, and `s ∈ [t, T)`, `hjbTimeStepIndex` equals `⌊(s - t) / Δt⌋₊ < N_t`,
`t_n ≤ s < t_{n+1}`, and `0 < hjbFirstStep t T N_t s ≤ Δt`. -/
theorem hjbTimeStepIndex_spec {t T : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) {s : ℝ}
    (hs : s ∈ Ico t T) :
    hjbTimeStepIndex t T N_t s = ⌊(s - t) / Dynamics.timeGridStep t T N_t⌋₊ ∧
      hjbTimeStepIndex t T N_t s < N_t ∧
      Dynamics.timeGridNode t T N_t (hjbTimeStepIndex t T N_t s) ≤ s ∧
      s < hjbNextNode t T N_t s ∧
      0 < hjbFirstStep t T N_t s ∧
      hjbFirstStep t T N_t s ≤ Dynamics.timeGridStep t T N_t := by
  have hdt_pos : 0 < Dynamics.timeGridStep t T N_t :=
    div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hdiv_nn : 0 ≤ (s - t) / Dynamics.timeGridStep t T N_t :=
    div_nonneg (sub_nonneg.mpr hs.1) hdt_pos.le
  have hN_mul : (N_t : ℝ) * Dynamics.timeGridStep t T N_t = T - t := by
    rw [Dynamics.timeGridStep_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  have hdiv_lt : (s - t) / Dynamics.timeGridStep t T N_t < (N_t : ℝ) := by
    rw [div_lt_iff₀ hdt_pos, hN_mul]; linarith [hs.2]
  have hfl_lt : ⌊(s - t) / Dynamics.timeGridStep t T N_t⌋₊ < N_t :=
    (Nat.floor_lt hdiv_nn).mpr hdiv_lt
  have hidx_eq : hjbTimeStepIndex t T N_t s = ⌊(s - t) / Dynamics.timeGridStep t T N_t⌋₊ := by
    rw [hjbTimeStepIndex_def]; exact min_eq_right (Nat.le_pred_of_lt hfl_lt)
  have hfl_le := Nat.floor_le hdiv_nn
  have hlt_fl := Nat.lt_floor_add_one ((s - t) / Dynamics.timeGridStep t T N_t)
  rw [← hidx_eq] at hfl_le hlt_fl
  have hnode_le : Dynamics.timeGridNode t T N_t (hjbTimeStepIndex t T N_t s) ≤ s := by
    rw [Dynamics.timeGridNode_apply]; nlinarith [(le_div_iff₀ hdt_pos).mp hfl_le]
  have hs_lt : s < hjbNextNode t T N_t s := by
    rw [hjbNextNode_def, Dynamics.timeGridNode_apply, Nat.cast_add, Nat.cast_one]
    nlinarith [(div_lt_iff₀ hdt_pos).mp hlt_fl]
  have hh0_le : hjbFirstStep t T N_t s ≤ Dynamics.timeGridStep t T N_t := by
    rw [hjbFirstStep_def, hjbNextNode_def, Dynamics.timeGridNode_apply, Nat.cast_add, Nat.cast_one]
    linarith [hnode_le, show Dynamics.timeGridNode t T N_t (hjbTimeStepIndex t T N_t s) =
      t + (hjbTimeStepIndex t T N_t s : ℝ) * Dynamics.timeGridStep t T N_t from
      Dynamics.timeGridNode_apply t T N_t _]
  exact ⟨hidx_eq, hidx_eq ▸ hfl_lt, hnode_le, hs_lt, sub_pos.mpr hs_lt, hh0_le⟩

/-- At any grid node `t_k` with `k < N_t`, `hjbTimeStepIndex` equals `k` and `hjbFirstStep` equals
`Δt`. -/
theorem hjbTimeStepIndex_timeGridNode {t T : ℝ} (htT : t < T) {N_t k : ℕ} (hk : k < N_t) :
    hjbTimeStepIndex t T N_t (Dynamics.timeGridNode t T N_t k) = k ∧
      hjbFirstStep t T N_t (Dynamics.timeGridNode t T N_t k) =
        Dynamics.timeGridStep t T N_t := by
  have hN : 0 < N_t := Nat.zero_lt_of_lt hk
  have hdt_pos : 0 < Dynamics.timeGridStep t T N_t :=
    div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hnode_mem : Dynamics.timeGridNode t T N_t k ∈ Ico t T := by
    have hIcc := Dynamics.timeGridNode_mem_Icc htT.le hk.le
    refine ⟨hIcc.1, ?_⟩
    rw [Dynamics.timeGridNode_apply]
    have hN_mul : (N_t : ℝ) * Dynamics.timeGridStep t T N_t = T - t := by
      rw [Dynamics.timeGridStep_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    have hk_lt : (k : ℝ) < (N_t : ℝ) := Nat.cast_lt.mpr hk
    nlinarith
  obtain ⟨hidx, -, -, -, -, _⟩ := hjbTimeStepIndex_spec htT hN hnode_mem
  have hk_idx : hjbTimeStepIndex t T N_t (Dynamics.timeGridNode t T N_t k) = k := by
    rw [hidx, Dynamics.timeGridNode_apply, add_sub_cancel_left,
      mul_div_cancel_right₀ _ hdt_pos.ne', Nat.floor_natCast]
  refine ⟨hk_idx, ?_⟩
  rw [hjbFirstStep_def, hjbNextNode_def, hk_idx, Dynamics.timeGridNode_succ_sub]

/-- Continuous-time explicit-Euler HJB value function `\eqref{HJBt3}` (`KS_JSC.tex` lines
1057–1069). -/
noncomputable def fullContExplicitHJB {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (x : E) (s : ℝ) : ℝ :=
  if s < T then
    let n := hjbTimeStepIndex t T N_t s
    let h₀ := hjbFirstStep t T N_t s
    let dt := Dynamics.timeGridStep t T N_t
    let step := fun k z u ↦ eulerStep dt f (Dynamics.timeGridNode t T N_t k) z u
    U_fin.inf' hU fun u ↦
      discreteHJB t T N_t step L g U_fin hU (n + 1) (eulerStep h₀ f s x u) + h₀ * L x u s
  else
    g x

/-- Definitional expansion of `fullContExplicitHJB`. -/
theorem fullContExplicitHJB_def {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (x : E) (s : ℝ) :
    fullContExplicitHJB t T N_t f L g U_fin hU x s =
      if s < T then
        let n := hjbTimeStepIndex t T N_t s
        let h₀ := hjbFirstStep t T N_t s
        let dt := Dynamics.timeGridStep t T N_t
        let step := fun k z u ↦ eulerStep dt f (Dynamics.timeGridNode t T N_t k) z u
        U_fin.inf' hU fun u ↦
          discreteHJB t T N_t step L g U_fin hU (n + 1) (eulerStep h₀ f s x u) + h₀ * L x u s
      else
        g x := by rfl

/-- Terminal identity `fullContExplicitHJB ... x T = g x` (`KS_JSC.tex` line 1065). -/
@[simp, grind =]
theorem fullContExplicitHJB_terminal {E U_sp : Type*} [AddCommGroup E] [Module ℝ E]
    (t T : ℝ) (N_t : ℕ) (f : E → U_sp → ℝ → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (x : E) :
    fullContExplicitHJB t T N_t f L g U_fin hU x T = g x := by
  rw [fullContExplicitHJB_def]
  simp only [lt_irrefl, ↓reduceIte]

/-- Continuous-time reduced explicit-Euler HJB value function `\eqref{HJBt4}` (`KS_JSC.tex` lines
1072–1081). -/
noncomputable def redContExplicitHJB {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (xhat : κ → ℝ) (s : ℝ) : ℝ :=
  let f_red : (κ → ℝ) → U_sp → ℝ → (κ → ℝ) := fun zhat u τ ↦
    (V_Yᵀ * L_mat * V_Y) *ᵥ zhat + (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ zhat) u τ
  let L_red : (κ → ℝ) → U_sp → ℝ → ℝ := fun zhat u τ ↦ L (V_Y *ᵥ zhat) u τ
  let g_red : (κ → ℝ) → ℝ := fun zhat ↦ g (V_Y *ᵥ zhat)
  fullContExplicitHJB t T N_t f_red L_red g_red U_fin hU xhat s

/-- Definitional expansion of `redContExplicitHJB`. -/
theorem redContExplicitHJB_def {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (xhat : κ → ℝ) (s : ℝ) :
    redContExplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU xhat s =
      fullContExplicitHJB t T N_t
        (fun zhat u τ ↦ (V_Yᵀ * L_mat * V_Y) *ᵥ zhat + (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ zhat) u τ)
        (fun zhat u τ ↦ L (V_Y *ᵥ zhat) u τ) (fun zhat ↦ g (V_Y *ᵥ zhat)) U_fin hU xhat s := by
  rfl

/-- Consistent continuous-time full-order semi-implicit HJB value function aligning `\eqref{HJBt3}`
with the semi-implicit scheme `\eqref{semi_implicit_full}` (`KS_JSC.tex` lines 1008, 1063). -/
noncomputable def fullContSemiImplicitHJB {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty)
    (x : ι → ℝ) (s : ℝ) : ℝ :=
  if s < T then
    let n := hjbTimeStepIndex t T N_t s
    let h₀ := hjbFirstStep t T N_t s
    let dt := Dynamics.timeGridStep t T N_t
    let step := fun k z u ↦ semiImplicitFullStep dt L_mat f_nl (Dynamics.timeGridNode t T N_t k) z u
    U_fin.inf' hU fun u ↦
      discreteHJB t T N_t step L g U_fin hU (n + 1) (semiImplicitFullStep h₀ L_mat f_nl s x u) +
        h₀ * L x u s
  else
    g x

/-- Definitional expansion of `fullContSemiImplicitHJB`. -/
theorem fullContSemiImplicitHJB_def {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty)
    (x : ι → ℝ) (s : ℝ) :
    fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s =
      if s < T then
        let n := hjbTimeStepIndex t T N_t s
        let h₀ := hjbFirstStep t T N_t s
        let dt := Dynamics.timeGridStep t T N_t
        let step := fun k z u ↦
          semiImplicitFullStep dt L_mat f_nl (Dynamics.timeGridNode t T N_t k) z u
        U_fin.inf' hU fun u ↦
          discreteHJB t T N_t step L g U_fin hU (n + 1)
            (semiImplicitFullStep h₀ L_mat f_nl s x u) + h₀ * L x u s
      else
        g x := by rfl

/-- Terminal identity `fullContSemiImplicitHJB ... x T = g x`. -/
@[simp, grind =]
theorem fullContSemiImplicitHJB_terminal {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty)
    (x : ι → ℝ) :
    fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x T = g x := by
  rw [fullContSemiImplicitHJB_def]
  simp only [lt_irrefl, ↓reduceIte]

/-- At any grid node `t_k` with `k ≤ N_t`, `fullContSemiImplicitHJB` coincides with `discreteHJB`.
-/
theorem fullContSemiImplicitHJB_timeGridNode {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    {t T : ℝ} (htT : t < T) {N_t k : ℕ} (hN : 0 < N_t) (hk : k ≤ N_t) (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (x : ι → ℝ) :
    fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x (Dynamics.timeGridNode t T N_t k) =
      discreteHJB t T N_t
        (fun j z u ↦
          semiImplicitFullStep (Dynamics.timeGridStep t T N_t) L_mat f_nl
            (Dynamics.timeGridNode t T N_t j) z u)
        L g U_fin hU k x := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [Dynamics.timeGridNode_eq_right t T hN.ne', fullContSemiImplicitHJB_terminal,
      discreteHJB_of_ge _ _ _ _ _ _ _ _ le_rfl]
  · have hdt_pos : 0 < Dynamics.timeGridStep t T N_t :=
      div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
    have hlt_T : Dynamics.timeGridNode t T N_t k < T := by
      rw [Dynamics.timeGridNode_apply]
      have hN_mul : (N_t : ℝ) * Dynamics.timeGridStep t T N_t = T - t := by
        rw [Dynamics.timeGridStep_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
      have hk_real : (k : ℝ) < (N_t : ℝ) := Nat.cast_lt.mpr hk_lt
      nlinarith
    obtain ⟨hidx, hh0⟩ := hjbTimeStepIndex_timeGridNode htT hk_lt
    rw [fullContSemiImplicitHJB_def]
    simp only [hlt_T, ↓reduceIte, hidx, hh0]
    rw [discreteHJB_of_lt _ _ _ _ _ _ _ _ hk_lt]

/-- Consistent continuous-time reduced-order semi-implicit HJB value function aligning
`\eqref{HJBt4}` with the semi-implicit scheme `\eqref{semi_implicit_red}` and dimensionally
consistent lift `V_Y *ᵥ zhat` (`KS_JSC.tex` lines 687–690, 1022, 1075). -/
noncomputable def redContSemiImplicitHJB {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ)
    (P_deim : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ)
    (g : (ι → ℝ) → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (xhat : κ → ℝ) (s : ℝ) : ℝ :=
  if s < T then
    let n := hjbTimeStepIndex t T N_t s
    let h₀ := hjbFirstStep t T N_t s
    let dt := Dynamics.timeGridStep t T N_t
    let step := fun k zhat u ↦
      semiImplicitRedStep dt L_mat V_Y P_deim f_nl (Dynamics.timeGridNode t T N_t k) zhat u
    let L_red : (κ → ℝ) → U_sp → ℝ → ℝ := fun zhat u τ ↦ L (V_Y *ᵥ zhat) u τ
    let g_red : (κ → ℝ) → ℝ := fun zhat ↦ g (V_Y *ᵥ zhat)
    U_fin.inf' hU fun u ↦
      discreteHJB t T N_t step L_red g_red U_fin hU (n + 1)
        (semiImplicitRedStep h₀ L_mat V_Y P_deim f_nl s xhat u) + h₀ * L_red xhat u s
  else
    g (V_Y *ᵥ xhat)

/-- Definitional expansion of `redContSemiImplicitHJB`. -/
theorem redContSemiImplicitHJB_def {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (xhat : κ → ℝ) (s : ℝ) :
    redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU xhat s =
      if s < T then
        let n := hjbTimeStepIndex t T N_t s
        let h₀ := hjbFirstStep t T N_t s
        let dt := Dynamics.timeGridStep t T N_t
        let step := fun k zhat u ↦
          semiImplicitRedStep dt L_mat V_Y P_deim f_nl (Dynamics.timeGridNode t T N_t k) zhat u
        let L_red : (κ → ℝ) → U_sp → ℝ → ℝ := fun zhat u τ ↦ L (V_Y *ᵥ zhat) u τ
        let g_red : (κ → ℝ) → ℝ := fun zhat ↦ g (V_Y *ᵥ zhat)
        U_fin.inf' hU fun u ↦
          discreteHJB t T N_t step L_red g_red U_fin hU (n + 1)
            (semiImplicitRedStep h₀ L_mat V_Y P_deim f_nl s xhat u) + h₀ * L_red xhat u s
      else
        g (V_Y *ᵥ xhat) := by rfl

/-- Terminal identity `redContSemiImplicitHJB ... xhat T = g (V_Y *ᵥ xhat)`. -/
@[simp, grind =]
theorem redContSemiImplicitHJB_terminal {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) (xhat : κ → ℝ) :
    redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU xhat T =
      g (V_Y *ᵥ xhat) := by
  rw [redContSemiImplicitHJB_def]
  simp only [lt_irrefl, ↓reduceIte]

end ContinuousTimeHJBSchemes

/-! ### 2. Variable-First-Step Rollout Representation -/

section VariableStepRollout

/-- Shifted time grid starting at `s` followed by `t_{n+1}, t_{n+2}, …` (`KS_JSC.tex` lines
1115–1118). -/
noncomputable def varStepGrid (t T : ℝ) (N_t : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | k + 1 => Dynamics.timeGridNode t T N_t (hjbTimeStepIndex t T N_t s + 1 + k)

/-- Step-size sequence `α_0 = t_{n+1} - s` and `α_k = Δt` for `k ≥ 1` (`KS_JSC.tex` lines
1110–1113). -/
noncomputable def varStepSize (t T : ℝ) (N_t : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then hjbFirstStep t T N_t s else Dynamics.timeGridStep t T N_t

/-- Number of remaining discrete steps `N_t - n` from `s ∈ [t, T]` (`0` when `T ≤ s`). -/
noncomputable def varStepCount (t T : ℝ) (N_t : ℕ) (s : ℝ) : ℕ :=
  if s < T then N_t - hjbTimeStepIndex t T N_t s else 0

/-- Definitional expansion of `varStepGrid`. -/
theorem varStepGrid_zero (t T : ℝ) (N_t : ℕ) (s : ℝ) : varStepGrid t T N_t s 0 = s := by rfl

/-- Step-index expansion of `varStepGrid`. -/
theorem varStepGrid_succ (t T : ℝ) (N_t : ℕ) (s : ℝ) (k : ℕ) :
    varStepGrid t T N_t s (k + 1) =
      Dynamics.timeGridNode t T N_t (hjbTimeStepIndex t T N_t s + 1 + k) := by rfl

/-- Definitional expansion of `varStepSize`. -/
theorem varStepSize_def (t T : ℝ) (N_t : ℕ) (s : ℝ) (k : ℕ) :
    varStepSize t T N_t s k =
      if k = 0 then hjbFirstStep t T N_t s else Dynamics.timeGridStep t T N_t := by rfl

/-- Definitional expansion of `varStepCount`. -/
theorem varStepCount_def (t T : ℝ) (N_t : ℕ) (s : ℝ) :
    varStepCount t T N_t s = if s < T then N_t - hjbTimeStepIndex t T N_t s else 0 := by rfl

/-- Variable-first-step full semi-implicit rollout from `(x, s)`. -/
noncomputable def varStepFullRollout {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (s : ℝ) (x : ι → ℝ) (u : ℕ → U_sp) : ℕ → ι → ℝ :=
  Dynamics.stateRollout
    (fun k z uk ↦ semiImplicitFullStep (varStepSize t T N_t s k) L_mat f_nl
      (varStepGrid t T N_t s k) z uk)
    x u

/-- Definitional expansion of `varStepFullRollout`. -/
theorem varStepFullRollout_def {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (s : ℝ) (x : ι → ℝ) (u : ℕ → U_sp) :
    varStepFullRollout t T N_t L_mat f_nl s x u =
      Dynamics.stateRollout
        (fun k z uk ↦ semiImplicitFullStep (varStepSize t T N_t s k) L_mat f_nl
          (varStepGrid t T N_t s k) z uk)
        x u := by rfl

/-- Initial value `varStepFullRollout ... 0 = x`. -/
@[simp, grind =]
theorem varStepFullRollout_zero {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (s : ℝ) (x : ι → ℝ) (u : ℕ → U_sp) :
    varStepFullRollout t T N_t L_mat f_nl s x u 0 = x := by rfl

/-- One-step recursion for `varStepFullRollout`. -/
@[simp, grind =]
theorem varStepFullRollout_succ {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (s : ℝ) (x : ι → ℝ) (u : ℕ → U_sp) (k : ℕ) :
    varStepFullRollout t T N_t L_mat f_nl s x u (k + 1) =
      semiImplicitFullStep (varStepSize t T N_t s k) L_mat f_nl (varStepGrid t T N_t s k)
        (varStepFullRollout t T N_t L_mat f_nl s x u k) (u k) := by rfl

/-- Variable-first-step reduced semi-implicit rollout from `(xhat, s)`. -/
noncomputable def varStepRedRollout {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (s : ℝ) (xhat : κ → ℝ) (u : ℕ → U_sp) : ℕ → κ → ℝ :=
  Dynamics.stateRollout
    (fun k zhat uk ↦ semiImplicitRedStep (varStepSize t T N_t s k) L_mat V_Y P_deim f_nl
      (varStepGrid t T N_t s k) zhat uk)
    xhat u

/-- Definitional expansion of `varStepRedRollout`. -/
theorem varStepRedRollout_def {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (s : ℝ) (xhat : κ → ℝ) (u : ℕ → U_sp) :
    varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s xhat u =
      Dynamics.stateRollout
        (fun k zhat uk ↦ semiImplicitRedStep (varStepSize t T N_t s k) L_mat V_Y P_deim f_nl
          (varStepGrid t T N_t s k) zhat uk)
        xhat u := by rfl

/-- Initial value `varStepRedRollout ... 0 = xhat`. -/
@[simp, grind =]
theorem varStepRedRollout_zero {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (s : ℝ) (xhat : κ → ℝ) (u : ℕ → U_sp) :
    varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s xhat u 0 = xhat := by rfl

/-- One-step recursion for `varStepRedRollout`. -/
@[simp, grind =]
theorem varStepRedRollout_succ {ι κ U_sp : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t T : ℝ) (N_t : ℕ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (s : ℝ) (xhat : κ → ℝ) (u : ℕ → U_sp) (k : ℕ) :
    varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s xhat u (k + 1) =
      semiImplicitRedStep (varStepSize t T N_t s k) L_mat V_Y P_deim f_nl
        (varStepGrid t T N_t s k) (varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s xhat u k)
        (u k) := by rfl

/-- Variable-first-step Bolza rollout cost along step-size schedule `varStepSize` and trajectory
`traj`. -/
noncomputable def varStepCost {E U_sp : Type*} (t T : ℝ) (N_t : ℕ) (L : E → U_sp → ℝ → ℝ)
    (g : E → ℝ) (s : ℝ) (traj : ℕ → E) (u : ℕ → U_sp) : ℝ :=
  (∑ k ∈ Finset.range (varStepCount t T N_t s),
      varStepSize t T N_t s k * L (traj k) (u k) (varStepGrid t T N_t s k)) +
    g (traj (varStepCount t T N_t s))

/-- Definitional expansion of `varStepCost`. -/
theorem varStepCost_def {E U_sp : Type*} (t T : ℝ) (N_t : ℕ) (L : E → U_sp → ℝ → ℝ)
    (g : E → ℝ) (s : ℝ) (traj : ℕ → E) (u : ℕ → U_sp) :
    varStepCost t T N_t L g s traj u =
      (∑ k ∈ Finset.range (varStepCount t T N_t s),
        varStepSize t T N_t s k * L (traj k) (u k) (varStepGrid t T N_t s k)) +
        g (traj (varStepCount t T N_t s)) := by rfl

/-- Basic step and grid properties of `varStepGrid`, `varStepSize`, and `varStepCount` on
`s ∈ [t, T)`. -/
theorem varStepGrid_props {t T : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) {s : ℝ}
    (hs : s ∈ Ico t T) :
    let M := varStepCount t T N_t s
    1 ≤ M ∧
      (M : ℝ) * Dynamics.timeGridStep t T N_t ≤ T - t ∧
      varStepGrid t T N_t s M = T ∧
      StrictMono (varStepGrid t T N_t s) ∧
      (∀ k, varStepGrid t T N_t s (k + 1) - varStepGrid t T N_t s k =
        varStepSize t T N_t s k) ∧
      (∀ k, 0 < varStepSize t T N_t s k ∧
        varStepSize t T N_t s k ≤ Dynamics.timeGridStep t T N_t) ∧
      (∀ k ≤ M, varStepGrid t T N_t s k ∈ Icc s T) := by
  obtain ⟨_, hlt, _, hs_next, hh0_pos, hh0_le⟩ := hjbTimeStepIndex_spec htT hN hs
  have hdt_pos : 0 < Dynamics.timeGridStep t T N_t :=
    div_pos (sub_pos.mpr htT) (Nat.cast_pos.mpr hN)
  have hM_def : varStepCount t T N_t s = N_t - hjbTimeStepIndex t T N_t s := by
    rw [varStepCount_def]
    simp only [hs.2, ↓reduceIte]
  have hM_ge : 1 ≤ varStepCount t T N_t s := by rw [hM_def]; omega
  have hMT : (varStepCount t T N_t s : ℝ) * Dynamics.timeGridStep t T N_t ≤ T - t := by
    have hle : (varStepCount t T N_t s : ℝ) ≤ N_t := by
      rw [hM_def]; exact_mod_cast Nat.sub_le N_t _
    calc (varStepCount t T N_t s : ℝ) * Dynamics.timeGridStep t T N_t
        ≤ (N_t : ℝ) * Dynamics.timeGridStep t T N_t := mul_le_mul_of_nonneg_right hle hdt_pos.le
      _ = T - t := by
        rw [Dynamics.timeGridStep_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  have hgrid_T : varStepGrid t T N_t s (varStepCount t T N_t s) = T := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM_ge)
    have hidx_eq : hjbTimeStepIndex t T N_t s + 1 + m = N_t := by rw [hM_def] at hm; omega
    rw [hm, varStepGrid_succ, hidx_eq, Dynamics.timeGridNode_eq_right t T hN.ne']
  have hdiff : ∀ k, varStepGrid t T N_t s (k + 1) - varStepGrid t T N_t s k =
      varStepSize t T N_t s k := fun k ↦ by
    cases k with
    | zero =>
      simp only [varStepSize_def, ↓reduceIte, varStepGrid_succ, Nat.add_zero, varStepGrid_zero,
        hjbFirstStep_def, hjbNextNode_def]
    | succ k' =>
      simp only [varStepSize_def, Nat.succ_ne_zero, ↓reduceIte, varStepGrid_succ,
        show hjbTimeStepIndex t T N_t s + 1 + (k' + 1) =
          (hjbTimeStepIndex t T N_t s + 1 + k') + 1 by omega,
        Dynamics.timeGridNode_succ_sub]
  have hsize : ∀ k, 0 < varStepSize t T N_t s k ∧
      varStepSize t T N_t s k ≤ Dynamics.timeGridStep t T N_t := fun k ↦ by
    cases k with
    | zero => simp only [varStepSize_def, ↓reduceIte]; exact ⟨hh0_pos, hh0_le⟩
    | succ k' => simp only [varStepSize_def, Nat.succ_ne_zero, ↓reduceIte]; exact ⟨hdt_pos, le_rfl⟩
  have hstrict : StrictMono (varStepGrid t T N_t s) :=
    strictMono_nat_of_lt_succ fun k ↦ sub_pos.mp (hdiff k ▸ (hsize k).1)
  have hmem : ∀ k ≤ varStepCount t T N_t s, varStepGrid t T N_t s k ∈ Icc s T := fun k hk ↦
    ⟨by simpa [varStepGrid_zero] using hstrict.monotone (Nat.zero_le k),
     by simpa [hgrid_T] using hstrict.monotone hk⟩
  exact ⟨hM_ge, hMT, hgrid_T, hstrict, hdiff, hsize, hmem⟩

private lemma discreteRolloutCost_tail_eq_varStepCost {E U_sp : Type*} (t T : ℝ) (N_t : ℕ)
    (step₀ : E → U_sp → E) (step : ℕ → E → U_sp → E) (L : E → U_sp → ℝ → ℝ) (g : E → ℝ)
    {s : ℝ} (hs : s < T) (x : E) (u : ℕ → U_sp) :
    let n := hjbTimeStepIndex t T N_t s
    let h₀ := hjbFirstStep t T N_t s
    let tail_traj := Dynamics.stateRollout
      (fun k z uk ↦ if k = 0 then step₀ z uk else step (n + k) z uk) x u
    let u_shift := fun j ↦ u (j - n)
    (∀ (_hn : n < N_t),
      discreteRolloutCost t T N_t step L g (n + 1) (step₀ x (u 0)) u_shift + h₀ * L x (u 0) s =
        varStepCost t T N_t L g s tail_traj u) := by
  intro n h₀ tail_traj u_shift _hn
  have hcount : varStepCount t T N_t s = N_t - n := by
    rw [varStepCount_def]
    simp only [hs, ↓reduceIte]; rfl
  have hsub : N_t - n = (N_t - (n + 1)) + 1 := by omega
  have hroll : ∀ k,
      Dynamics.stateRollout (fun j ↦ step (n + 1 + j)) (step₀ x (u 0))
          (fun j ↦ u_shift (n + 1 + j)) k =
        tail_traj (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp [tail_traj, Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
    | succ k ih =>
      rw [Dynamics.stateRollout_succ, ih]
      change step (n + 1 + k) (tail_traj (k + 1)) (u_shift (n + 1 + k)) =
        Dynamics.stateRollout (fun m z uk ↦ if m = 0 then step₀ z uk else step (n + m) z uk) x u
          (k + 1 + 1)
      rw [Dynamics.stateRollout_succ]
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hne, ↓reduceIte, show n + (k + 1) = n + 1 + k by omega]
      congr 1
      simp [u_shift, show n + 1 + k - n = k + 1 by omega]
  rw [varStepCost_def, hcount, hsub, Finset.sum_range_succ']
  rw [discreteRolloutCost_def, hroll (N_t - (n + 1))]
  have h0_term : varStepSize t T N_t s 0 * L (tail_traj 0) (u 0) (varStepGrid t T N_t s 0) =
      h₀ * L x (u 0) s := by
    simp [varStepSize_def, varStepGrid_zero, tail_traj, Dynamics.stateRollout_zero, h₀]
  have hsum :
      (∑ k ∈ Finset.range (N_t - (n + 1)),
          Dynamics.timeGridStep t T N_t *
            L (Dynamics.stateRollout (fun j ↦ step (n + 1 + j)) (step₀ x (u 0))
                (fun j ↦ u_shift (n + 1 + j)) k)
              (u_shift (n + 1 + k)) (Dynamics.timeGridNode t T N_t (n + 1 + k))) =
        ∑ k ∈ Finset.range (N_t - (n + 1)),
          varStepSize t T N_t s (k + 1) *
            L (tail_traj (k + 1)) (u (k + 1)) (varStepGrid t T N_t s (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hroll k]
    simp only [varStepSize_def, Nat.succ_ne_zero, ↓reduceIte, varStepGrid_succ]
    simp [u_shift, n, show hjbTimeStepIndex t T N_t s + 1 + k - hjbTimeStepIndex t T N_t s = k + 1
      by omega]
  rw [h0_term, hsum]; ring

/-- On `[t, T)`, `fullContSemiImplicitHJB` is bounded above by `varStepCost` along any discrete
control sequence taking values in `U_fin`. -/
theorem fullContSemiImplicitHJB_le_varStepCost {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    {t T : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) {s : ℝ} (hs : s ∈ Ico t T) (x : ι → ℝ)
    {u : ℕ → U_sp} (hu : ∀ k, u k ∈ U_fin) :
    fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s ≤
      varStepCost t T N_t L g s (varStepFullRollout t T N_t L_mat f_nl s x u) u := by
  obtain ⟨-, hn_lt, -, -, -, -⟩ := hjbTimeStepIndex_spec htT hN hs
  let dt := Dynamics.timeGridStep t T N_t
  let step := fun k z uk ↦ semiImplicitFullStep dt L_mat f_nl (Dynamics.timeGridNode t T N_t k) z uk
  let step₀ := fun z uk ↦ semiImplicitFullStep (hjbFirstStep t T N_t s) L_mat f_nl s z uk
  have hroll_eq : varStepFullRollout t T N_t L_mat f_nl s x u =
      Dynamics.stateRollout (fun k z uk ↦ if k = 0 then step₀ z uk else step
        (hjbTimeStepIndex t T N_t s + k) z uk) x u := by
    rw [varStepFullRollout]
    congr 1; funext k z uk
    cases k with
    | zero => simp [step₀, varStepSize_def, varStepGrid_zero]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, step, dt, varStepSize_def, varStepGrid_succ]
      congr 2; omega
  rw [hroll_eq, ← discreteRolloutCost_tail_eq_varStepCost t T N_t step₀ step L g hs.2 x u hn_lt,
    fullContSemiImplicitHJB_def]
  simp only [hs.2, ↓reduceIte]
  refine (Finset.inf'_le _ (hu 0)).trans ?_
  have hle := discreteHJB_le_discreteRolloutCost t T N_t step L g U_fin hU
    (hjbTimeStepIndex t T N_t s + 1) (step₀ x (u 0))
    (u := fun j ↦ u (j - hjbTimeStepIndex t T N_t s)) fun _ ↦ hu _
  linarith

/-- On `[t, T)`, there exists a discrete control sequence taking values in `U_fin` whose
`varStepFullRollout` cost attains `fullContSemiImplicitHJB`. -/
theorem exists_optimal_varStepCost_eq_fullContSemiImplicitHJB {ι U_sp : Type*} [Fintype ι]
    [DecidableEq ι] {t T : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (L_mat : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) {s : ℝ} (hs : s ∈ Ico t T) (x : ι → ℝ) :
    ∃ u : ℕ → U_sp, (∀ k, u k ∈ U_fin) ∧
      fullContSemiImplicitHJB t T N_t L_mat f_nl L g U_fin hU x s =
        varStepCost t T N_t L g s (varStepFullRollout t T N_t L_mat f_nl s x u) u := by
  obtain ⟨-, hn_lt, -, -, -, -⟩ := hjbTimeStepIndex_spec htT hN hs
  let n := hjbTimeStepIndex t T N_t s
  let h₀ := hjbFirstStep t T N_t s
  let dt := Dynamics.timeGridStep t T N_t
  let step := fun k z uk ↦ semiImplicitFullStep dt L_mat f_nl (Dynamics.timeGridNode t T N_t k) z uk
  let step₀ := fun z uk ↦ semiImplicitFullStep h₀ L_mat f_nl s z uk
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_mem_eq_inf' hU fun uk ↦
    discreteHJB t T N_t step L g U_fin hU (n + 1) (step₀ x uk) + h₀ * L x uk s
  let u_tail := optimalDiscreteControl t T N_t step L g U_fin hU (n + 1) (step₀ x u₀)
  let u : ℕ → U_sp := fun k ↦ if k = 0 then u₀ else u_tail (n + k)
  have hu_mem : ∀ k, u k ∈ U_fin := fun k ↦ by
    cases k with
    | zero => simpa [u] using hu₀
    | succ k' => simpa [u] using optimalDiscreteControl_mem t T N_t step L g U_fin hU (n + 1) _ _
  have hu0_eq : u 0 = u₀ := by simp [u]
  have hshift_eq : ∀ j, (fun m ↦ u (m - n)) (n + 1 + j) = u_tail (n + 1 + j) := fun j ↦ by
    have hne : n + 1 + j - n ≠ 0 := by omega
    simp [u, hne, show n + (n + 1 + j - n) = n + 1 + j by omega]
  have hcost_shift :
      discreteRolloutCost t T N_t step L g (n + 1) (step₀ x (u 0)) (fun m ↦ u (m - n)) =
        discreteRolloutCost t T N_t step L g (n + 1) (step₀ x u₀) u_tail := by
    simp only [discreteRolloutCost_def, hu0_eq, hshift_eq]
  have hroll_eq : varStepFullRollout t T N_t L_mat f_nl s x u =
      Dynamics.stateRollout (fun k z uk ↦ if k = 0 then step₀ z uk else step (n + k) z uk) x u := by
    rw [varStepFullRollout]
    congr 1; funext k z uk
    cases k with
    | zero => simp [step₀, varStepSize_def, varStepGrid_zero, h₀]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, step, dt, varStepSize_def, varStepGrid_succ, n]
      congr 2; omega
  refine ⟨u, hu_mem, ?_⟩
  rw [fullContSemiImplicitHJB_def]
  simp only [hs.2, ↓reduceIte]
  rw [show hjbTimeStepIndex t T N_t s = n from rfl, hmin,
    discreteHJB_eq_discreteRolloutCost_optimal t T N_t step L g U_fin hU (n + 1) (step₀ x u₀)]
  change discreteRolloutCost t T N_t step L g (n + 1) (step₀ x u₀) u_tail + h₀ * L x u₀ s = _
  rw [← hcost_shift, ← hu0_eq,
    discreteRolloutCost_tail_eq_varStepCost t T N_t step₀ step L g hs.2 x u hn_lt, ← hroll_eq]

/-- On `[t, T)`, `redContSemiImplicitHJB` is bounded above by the reduced `varStepCost` along any
control sequence in `U_fin`. -/
theorem redContSemiImplicitHJB_le_varStepCost {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {t T : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t) (L_mat : Matrix ι ι ℝ)
    (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ) (U_fin : Finset U_sp) (hU : U_fin.Nonempty)
    {s : ℝ} (hs : s ∈ Ico t T) (xhat : κ → ℝ) {u : ℕ → U_sp} (hu : ∀ k, u k ∈ U_fin) :
    redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU xhat s ≤
      varStepCost t T N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ) (fun zhat ↦ g (V_Y *ᵥ zhat)) s
        (varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s xhat u) u := by
  obtain ⟨-, hn_lt, -, -, -, -⟩ := hjbTimeStepIndex_spec htT hN hs
  let dt := Dynamics.timeGridStep t T N_t
  let step := fun k zhat uk ↦
    semiImplicitRedStep dt L_mat V_Y P_deim f_nl (Dynamics.timeGridNode t T N_t k) zhat uk
  let step₀ := fun zhat uk ↦
    semiImplicitRedStep (hjbFirstStep t T N_t s) L_mat V_Y P_deim f_nl s zhat uk
  let L_red : (κ → ℝ) → U_sp → ℝ → ℝ := fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ
  let g_red : (κ → ℝ) → ℝ := fun zhat ↦ g (V_Y *ᵥ zhat)
  have hroll_eq : varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s xhat u =
      Dynamics.stateRollout (fun k zhat uk ↦ if k = 0 then step₀ zhat uk else step
        (hjbTimeStepIndex t T N_t s + k) zhat uk) xhat u := by
    rw [varStepRedRollout]
    congr 1; funext k zhat uk
    cases k with
    | zero => simp [step₀, varStepSize_def, varStepGrid_zero]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, step, dt, varStepSize_def, varStepGrid_succ]
      congr 2; omega
  rw [hroll_eq, ← discreteRolloutCost_tail_eq_varStepCost t T N_t step₀ step L_red g_red hs.2 xhat u
    hn_lt, redContSemiImplicitHJB_def]
  simp only [hs.2, ↓reduceIte]
  refine (Finset.inf'_le _ (hu 0)).trans ?_
  have hle := discreteHJB_le_discreteRolloutCost t T N_t step L_red g_red U_fin hU
    (hjbTimeStepIndex t T N_t s + 1) (step₀ xhat (u 0))
    (u := fun j ↦ u (j - hjbTimeStepIndex t T N_t s)) fun _ ↦ hu _
  linarith

/-- On `[t, T)`, there exists a control sequence in `U_fin` whose reduced `varStepRedRollout` cost
attains `redContSemiImplicitHJB`. -/
theorem exists_optimal_varStepCost_eq_redContSemiImplicitHJB {ι κ U_sp : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {t T : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t)
    (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ)
    (U_fin : Finset U_sp) (hU : U_fin.Nonempty) {s : ℝ} (hs : s ∈ Ico t T) (xhat : κ → ℝ) :
    ∃ u : ℕ → U_sp, (∀ k, u k ∈ U_fin) ∧
      redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU xhat s =
        varStepCost t T N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ) (fun zhat ↦ g (V_Y *ᵥ zhat)) s
          (varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s xhat u) u := by
  obtain ⟨-, hn_lt, -, -, -, -⟩ := hjbTimeStepIndex_spec htT hN hs
  let n := hjbTimeStepIndex t T N_t s
  let h₀ := hjbFirstStep t T N_t s
  let dt := Dynamics.timeGridStep t T N_t
  let step := fun k zhat uk ↦
    semiImplicitRedStep dt L_mat V_Y P_deim f_nl (Dynamics.timeGridNode t T N_t k) zhat uk
  let step₀ := fun zhat uk ↦ semiImplicitRedStep h₀ L_mat V_Y P_deim f_nl s zhat uk
  let L_red : (κ → ℝ) → U_sp → ℝ → ℝ := fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ
  let g_red : (κ → ℝ) → ℝ := fun zhat ↦ g (V_Y *ᵥ zhat)
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_mem_eq_inf' hU fun uk ↦
    discreteHJB t T N_t step L_red g_red U_fin hU (n + 1) (step₀ xhat uk) + h₀ * L_red xhat uk s
  let u_tail := optimalDiscreteControl t T N_t step L_red g_red U_fin hU (n + 1) (step₀ xhat u₀)
  let u : ℕ → U_sp := fun k ↦ if k = 0 then u₀ else u_tail (n + k)
  have hu_mem : ∀ k, u k ∈ U_fin := fun k ↦ by
    cases k with
    | zero => simpa [u] using hu₀
    | succ k' =>
      simpa [u] using optimalDiscreteControl_mem t T N_t step L_red g_red U_fin hU (n + 1) _ _
  have hu0_eq : u 0 = u₀ := by simp [u]
  have hshift_eq : ∀ j, (fun m ↦ u (m - n)) (n + 1 + j) = u_tail (n + 1 + j) := fun j ↦ by
    have hne : n + 1 + j - n ≠ 0 := by omega
    simp [u, hne, show n + (n + 1 + j - n) = n + 1 + j by omega]
  have hcost_shift :
      discreteRolloutCost t T N_t step L_red g_red (n + 1) (step₀ xhat (u 0))
          (fun m ↦ u (m - n)) =
        discreteRolloutCost t T N_t step L_red g_red (n + 1) (step₀ xhat u₀) u_tail := by
    simp only [discreteRolloutCost_def, hu0_eq, hshift_eq]
  have hroll_eq : varStepRedRollout t T N_t L_mat V_Y P_deim f_nl s xhat u =
      Dynamics.stateRollout (fun k zhat uk ↦ if k = 0 then step₀ zhat uk else step (n + k) zhat uk)
        xhat u := by
    rw [varStepRedRollout]
    congr 1; funext k zhat uk
    cases k with
    | zero => simp [step₀, varStepSize_def, varStepGrid_zero, h₀]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, step, dt, varStepSize_def, varStepGrid_succ, n]
      congr 2; omega
  refine ⟨u, hu_mem, ?_⟩
  rw [redContSemiImplicitHJB_def]
  simp only [hs.2, ↓reduceIte]
  rw [show hjbTimeStepIndex t T N_t s = n from rfl, hmin,
    discreteHJB_eq_discreteRolloutCost_optimal t T N_t step L_red g_red U_fin hU (n + 1)
      (step₀ xhat u₀)]
  change discreteRolloutCost t T N_t step L_red g_red (n + 1) (step₀ xhat u₀) u_tail +
      h₀ * L_red xhat u₀ s = _
  rw [← hcost_shift, ← hu0_eq,
    discreteRolloutCost_tail_eq_varStepCost t T N_t step₀ step L_red g_red hs.2 xhat u hn_lt,
    ← hroll_eq]

end VariableStepRollout

/-! ### 3. Continuous-vs-Semi-Implicit Time Discretization Bound (`O(Δt + δ_u)`) -/

section TimeDiscretizationBound

/-- Piecewise-constant control interpolation over grid `I` taking `u_seq k` on `[I k, I (k + 1))`.
-/
noncomputable def varGridControl {U_sp : Type*} (I : ℕ → ℝ) : ℕ → (ℕ → U_sp) → ℝ → U_sp
  | 0, u_seq, _ => u_seq 0
  | k + 1, u_seq, r => if I k ≤ r ∧ r < I (k + 1) then u_seq k else varGridControl I k u_seq r

/-- `varGridControl` is measurable whenever `U_sp` carries a `MeasurableSpace`. -/
theorem measurable_varGridControl {U_sp : Type*} [MeasurableSpace U_sp] (I : ℕ → ℝ)
    (M : ℕ) (u_seq : ℕ → U_sp) : Measurable (varGridControl I M u_seq) := by
  induction M with
  | zero => exact measurable_const
  | succ k ih =>
    have hset : MeasurableSet {r : ℝ | I k ≤ r ∧ r < I (k + 1)} :=
      measurableSet_Ici.inter measurableSet_Iio
    exact Measurable.ite hset measurable_const ih

/-- Values of `varGridControl` stay in `U` when all discrete controls up to `M` lie in `U`. -/
theorem varGridControl_mem {U_sp : Type*} {U : Set U_sp} (I : ℕ → ℝ) (M : ℕ)
    (u_seq : ℕ → U_sp) (hu : ∀ k ≤ M, u_seq k ∈ U) (r : ℝ) :
    varGridControl I M u_seq r ∈ U := by
  induction M with
  | zero => exact hu 0 le_rfl
  | succ k ih =>
    rw [varGridControl]
    split_ifs
    · exact hu k (Nat.le_succ k)
    · exact ih fun j hj ↦ hu j (hj.trans (Nat.le_succ k))

/-- On each half-open step interval `[I k, I (k + 1))` with `k < M`, `varGridControl` equals
`u_seq k`. -/
theorem varGridControl_eq_of_mem_Ico {U_sp : Type*} {I : ℕ → ℝ} (hI : Monotone I)
    (M : ℕ) (u_seq : ℕ → U_sp) {k : ℕ} (hk : k < M) {r : ℝ} (hr : r ∈ Ico (I k) (I (k + 1))) :
    varGridControl I M u_seq r = u_seq k := by
  induction M with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ M' ih =>
    rw [varGridControl]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · have hnot : ¬ (I M' ≤ r ∧ r < I (M' + 1)) := fun h ↦
        not_le_of_gt (hr.2.trans_le (hI hk')) h.1
      simp only [hnot, ↓reduceIte]
      exact ih hk'
    · simp only [hr.1, hr.2, and_self, ↓reduceIte]

/-- Discrete Grönwall inequality for variable-step grid recurrences
`e (k + 1) ≤ (1 + (I (k + 1) - I k) * A) * e k + b k`. -/
theorem discrete_gronwall_varStep {I : ℕ → ℝ} (hI : Monotone I) {A : ℝ} (hA : 0 ≤ A)
    {M : ℕ} {e b : ℕ → ℝ} (he_nn : ∀ k ≤ M, 0 ≤ e k) (hb_nn : ∀ k < M, 0 ≤ b k)
    (hstep : ∀ k < M, e (k + 1) ≤ (1 + (I (k + 1) - I k) * A) * e k + b k) :
    ∀ k ≤ M, e k ≤ Real.exp (A * (I k - I 0)) * (e 0 + ∑ j ∈ Finset.range k, b j) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < M := hk
    have hih := ih (Nat.le_of_lt hk_lt)
    have hhk_le : 1 + (I (k + 1) - I k) * A ≤ Real.exp ((I (k + 1) - I k) * A) := by
      linarith [Real.add_one_le_exp ((I (k + 1) - I k) * A)]
    have hexp1 : 0 ≤ A * (I (k + 1) - I 0) :=
      mul_nonneg hA (sub_nonneg.mpr (hI (Nat.zero_le (k + 1))))
    have hmult : (1 + (I (k + 1) - I k) * A) * e k ≤
        Real.exp ((I (k + 1) - I k) * A) * e k :=
      mul_le_mul_of_nonneg_right hhk_le (he_nn k (Nat.le_of_lt hk_lt))
    calc e (k + 1)
        ≤ Real.exp ((I (k + 1) - I k) * A) * e k + b k :=
          (hstep k hk_lt).trans (add_le_add hmult le_rfl)
      _ ≤ Real.exp ((I (k + 1) - I k) * A) *
            (Real.exp (A * (I k - I 0)) * (e 0 + ∑ j ∈ Finset.range k, b j)) +
            Real.exp (A * (I (k + 1) - I 0)) * b k := by
          refine add_le_add (mul_le_mul_of_nonneg_left hih (Real.exp_nonneg _)) ?_
          exact le_mul_of_one_le_left (hb_nn k hk_lt) (Real.one_le_exp hexp1)
      _ = Real.exp (A * (I (k + 1) - I 0)) * (e 0 + ∑ j ∈ Finset.range (k + 1), b j) := by
          rw [← mul_assoc, ← Real.exp_add, show (I (k + 1) - I k) * A + A * (I k - I 0) =
            A * (I (k + 1) - I 0) by ring, Finset.sum_range_succ]; ring

/-- Linearized resolvent amplification bound `(1 - h μ)⁻¹ ≤ 1 + h * max 0 μ * max 1 (1 - dt μ)⁻¹`
for `0 ≤ h ≤ dt` and `dt * μ < 1`. -/
theorem inv_one_sub_mul_le_one_add {h dt μ : ℝ} (hh0 : 0 ≤ h) (hh_le : h ≤ dt)
    (hmu : dt * μ < 1) :
    (1 - h * μ)⁻¹ ≤ 1 + h * max 0 μ * max 1 (1 - dt * μ)⁻¹ := by
  let ζ := max 1 (1 - dt * μ)⁻¹
  by_cases hμ : μ ≤ 0
  · have hge : 1 ≤ 1 - h * μ := by nlinarith
    have hinv : (1 - h * μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    have hmax : max 0 μ = 0 := max_eq_left hμ
    simpa [hmax] using hinv
  · push Not at hμ
    have hdt_pos : 0 < 1 - dt * μ := sub_pos.mpr hmu
    have hsub_le : 1 - dt * μ ≤ 1 - h * μ := by nlinarith
    have hh_pos : 0 < 1 - h * μ := lt_of_lt_of_le hdt_pos hsub_le
    have hinv_le : (1 - h * μ)⁻¹ ≤ ζ := (inv_anti₀ hdt_pos hsub_le).trans (le_max_right _ _)
    have hmax : max 0 μ = μ := max_eq_right hμ.le
    rw [hmax]
    have hid : (1 - h * μ)⁻¹ - 1 = h * μ * (1 - h * μ)⁻¹ := by
      field_simp [hh_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hh0 hμ.le)]

/-- Additive splitting of an interval integral across a monotone grid `I 0, …, I M`. -/
theorem sum_intervalIntegral_varGrid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ℕ → ℝ} (hI : Monotone I) {F : ℝ → E} {M : ℕ}
    (hInt : IntegrableOn F (Icc (I 0) (I M))) :
    ∫ r in (I 0)..(I M), F r = ∑ k ∈ Finset.range M, ∫ r in (I k)..(I (k + 1)), F r := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hsub : Icc (I 0) (I k) ⊆ Icc (I 0) (I (k + 1)) := Icc_subset_Icc_right (hI k.le_succ)
    have h1 : IntervalIntegrable F volume (I 0) (I k) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hI (Nat.zero_le k))).mpr (hInt.mono_set hsub)
    have h2 : IntervalIntegrable F volume (I k) (I (k + 1)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hI k.le_succ)).mpr
        (hInt.mono_set (Icc_subset_Icc_left (hI (Nat.zero_le k))))
    rw [Finset.sum_range_succ, ← ih (hInt.mono_set hsub)]
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

/-- A priori Euclidean norm bound along variable-first-step semi-implicit full trajectories. -/
noncomputable def semiImplicitDiscRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T M_fnl L_fnl : ℝ) (L_mat : Matrix ι ι ℝ) (ζ_full : ℝ) (x : ι → ℝ) : ℝ :=
  let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
  let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
  (‖WithLp.toLp 2 x‖ + (T - t) * (ζ_full * M_fnl)) * Real.exp (A * (T - t))

/-- Definitional expansion of `semiImplicitDiscRadius`. -/
theorem semiImplicitDiscRadius_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T M_fnl L_fnl : ℝ) (L_mat : Matrix ι ι ℝ) (ζ_full : ℝ) (x : ι → ℝ) :
    semiImplicitDiscRadius t T M_fnl L_fnl L_mat ζ_full x =
      let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
      let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
      (‖WithLp.toLp 2 x‖ + (T - t) * (ζ_full * M_fnl)) * Real.exp (A * (T - t)) := by rfl

/-- A priori Euclidean norm bound along continuous semilinear Carathéodory trajectories. -/
noncomputable def semiImplicitContRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T M_fnl L_fnl : ℝ) (L_mat : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  let L_tot := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl
  (‖WithLp.toLp 2 x‖ + (T - t) * M_fnl) * Real.exp (L_tot * (T - t))

/-- Definitional expansion of `semiImplicitContRadius`. -/
theorem semiImplicitContRadius_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T M_fnl L_fnl : ℝ) (L_mat : Matrix ι ι ℝ) (x : ι → ℝ) :
    semiImplicitContRadius t T M_fnl L_fnl L_mat x =
      (‖WithLp.toLp 2 x‖ + (T - t) * M_fnl) *
        Real.exp ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl) * (T - t)) := by rfl

/-- Discrete Grönwall stability along `varStepFullRollout`: every iterate remains bounded by
`semiImplicitDiscRadius`. -/
theorem norm_varStepFullRollout_le {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    {t T M_fnl L_fnl : ℝ} (htT : t < T) {N_t : ℕ} (hN : 0 < N_t)
    {L_mat : Matrix ι ι ℝ} {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {U : Set U_sp}
    (hmu : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat < 1)
    (hM_nn : 0 ≤ M_fnl) (hL_nn : 0 ≤ L_fnl)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    {s : ℝ} (hs : s ∈ Ico t T) (x : ι → ℝ) {u : ℕ → U_sp}
    (hu : ∀ k < varStepCount t T N_t s, u k ∈ U) :
    let ζ_full := max 1 (1 - Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 L_mat)⁻¹
    ∀ k ≤ varStepCount t T N_t s,
      ‖WithLp.toLp 2 (varStepFullRollout t T N_t L_mat f_nl s x u k)‖ ≤
        semiImplicitDiscRadius t T M_fnl L_fnl L_mat ζ_full x := by
  intro ζ_full k hk
  obtain ⟨_, _, _, hstrict, hdiff, hsize, hmem⟩ := varStepGrid_props htT hN hs
  let I := varStepGrid t T N_t s
  let M := varStepCount t T N_t s
  let z := varStepFullRollout t T N_t L_mat f_nl s x u
  let μ_pos := max 0 (Matrix.lpLogNorm 2 L_mat)
  let A := μ_pos * ζ_full + L_fnl + (T - t) * μ_pos * ζ_full * L_fnl
  have hζ_ge : 1 ≤ ζ_full := le_max_left _ _
  have hζ_nn : 0 ≤ ζ_full := zero_le_one.trans hζ_ge
  have hA_nn : 0 ≤ A := by positivity
  have hdt_le : Dynamics.timeGridStep t T N_t ≤ T - t := by
    rw [Dynamics.timeGridStep_apply]
    exact div_le_self (sub_nonneg.mpr htT.le) (by exact_mod_cast hN)
  have hstep : ∀ j < M,
      ‖WithLp.toLp 2 (z (j + 1))‖ ≤
        (1 + (I (j + 1) - I j) * A) * ‖WithLp.toLp 2 (z j)‖ +
          (I (j + 1) - I j) * (ζ_full * M_fnl) := by
    intro j hj
    have hj_Icc : I j ∈ Icc t T := ⟨hs.1.trans (hmem j hj.le).1, (hmem j hj.le).2⟩
    have hh_pos : 0 < I (j + 1) - I j := (hdiff j).symm ▸ (hsize j).1
    have hh_le : I (j + 1) - I j ≤ Dynamics.timeGridStep t T N_t := (hdiff j).symm ▸ (hsize j).2
    have hh_T : I (j + 1) - I j ≤ T - t := hh_le.trans hdt_le
    obtain ⟨hmu_j, hζ_j⟩ := mul_lpLogNorm_lt_one_of_le hh_pos.le hh_le hmu
    have hζ_j' : (1 - (I (j + 1) - I j) * Matrix.lpLogNorm 2 L_mat)⁻¹ ≤ ζ_full := by
      simpa only [ζ_full, semiImplicitErrorZeta_def] using hζ_j
    have hinv_le := inv_one_sub_mul_le_one_add hh_pos.le hh_le hmu
    have hinv_norm := norm_inv_one_sub_smul_mulVec_le hh_pos.le hmu_j
      (z j + (I (j + 1) - I j) • f_nl (z j) (u j) (I j))
    have hstep_eq : z (j + 1) =
        (1 - (I (j + 1) - I j) • L_mat)⁻¹ *ᵥ
          (z j + (I (j + 1) - I j) • f_nl (z j) (u j) (I j)) := by
      simp only [z, varStepFullRollout, Dynamics.stateRollout_succ, semiImplicitFullStep_def]
      rw [hdiff j]
    have hf_bd : ‖WithLp.toLp 2 (f_nl (z j) (u j) (I j))‖ ≤
        L_fnl * ‖WithLp.toLp 2 (z j)‖ + M_fnl := by
      have htri : WithLp.toLp 2 (f_nl (z j) (u j) (I j)) =
          WithLp.toLp 2 (f_nl (z j) (u j) (I j) - f_nl 0 (u j) (I j)) +
            WithLp.toLp 2 (f_nl 0 (u j) (I j)) := by ext i; simp
      rw [htri]
      have h1 := hf_lip (z j) 0 (u j) (hu j hj) (I j) hj_Icc
      rw [sub_zero] at h1
      exact (norm_add_le _ _).trans (add_le_add h1 (hf0 (u j) (hu j hj) (I j) hj_Icc))
    have hrhs_bd :
        ‖WithLp.toLp 2 (z j + (I (j + 1) - I j) • f_nl (z j) (u j) (I j))‖ ≤
          (1 + (I (j + 1) - I j) * L_fnl) * ‖WithLp.toLp 2 (z j)‖ +
            (I (j + 1) - I j) * M_fnl := by
      have heq : WithLp.toLp 2 (z j + (I (j + 1) - I j) • f_nl (z j) (u j) (I j)) =
          WithLp.toLp 2 (z j) + (I (j + 1) - I j) • WithLp.toLp 2 (f_nl (z j) (u j) (I j)) := by
        ext i; simp
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
      nlinarith [mul_le_mul_of_nonneg_left hf_bd hh_pos.le]
    have hpos_inv : 0 ≤ (1 - (I (j + 1) - I j) * Matrix.lpLogNorm 2 L_mat)⁻¹ :=
      inv_nonneg.mpr (sub_pos.mpr hmu_j).le
    rw [hstep_eq]
    calc ‖WithLp.toLp 2 ((1 - (I (j + 1) - I j) • L_mat)⁻¹ *ᵥ
            (z j + (I (j + 1) - I j) • f_nl (z j) (u j) (I j)))‖
        ≤ (1 - (I (j + 1) - I j) * Matrix.lpLogNorm 2 L_mat)⁻¹ *
            ((1 + (I (j + 1) - I j) * L_fnl) * ‖WithLp.toLp 2 (z j)‖ +
              (I (j + 1) - I j) * M_fnl) :=
          hinv_norm.trans (mul_le_mul_of_nonneg_left hrhs_bd hpos_inv)
      _ = (1 - (I (j + 1) - I j) * Matrix.lpLogNorm 2 L_mat)⁻¹ *
            (1 + (I (j + 1) - I j) * L_fnl) * ‖WithLp.toLp 2 (z j)‖ +
            (1 - (I (j + 1) - I j) * Matrix.lpLogNorm 2 L_mat)⁻¹ *
              ((I (j + 1) - I j) * M_fnl) := by ring
      _ ≤ (1 + (I (j + 1) - I j) * μ_pos * ζ_full) * (1 + (I (j + 1) - I j) * L_fnl) *
              ‖WithLp.toLp 2 (z j)‖ +
            ζ_full * ((I (j + 1) - I j) * M_fnl) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hζ_j' (mul_nonneg hh_pos.le hM_nn))
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (by positivity))
            (norm_nonneg _)
      _ ≤ (1 + (I (j + 1) - I j) * A) * ‖WithLp.toLp 2 (z j)‖ +
            (I (j + 1) - I j) * (ζ_full * M_fnl) := by
          have hlin : (1 + (I (j + 1) - I j) * μ_pos * ζ_full) * (1 + (I (j + 1) - I j) * L_fnl) ≤
              1 + (I (j + 1) - I j) * A := by
            have hq : (I (j + 1) - I j) * (I (j + 1) - I j) * μ_pos * ζ_full * L_fnl ≤
                (I (j + 1) - I j) * (T - t) * μ_pos * ζ_full * L_fnl := by
              have hnn : 0 ≤ (I (j + 1) - I j) * μ_pos * ζ_full * L_fnl := by positivity
              nlinarith [mul_le_mul_of_nonneg_left hh_T (mul_nonneg hh_pos.le (by positivity :
                0 ≤ μ_pos * ζ_full * L_fnl))]
            dsimp only [A]; linarith
          exact add_le_add (mul_le_mul_of_nonneg_right hlin (norm_nonneg _)) (by ring_nf; rfl)
  have hgr := discrete_gronwall_varStep (e := fun m ↦ ‖WithLp.toLp 2 (z m)‖)
    hstrict.monotone hA_nn (fun _ _ ↦ norm_nonneg _)
    (fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hstrict.monotone j.le_succ)) (mul_nonneg hζ_nn hM_nn))
    hstep k hk
  have hsum_eq : ∑ j ∈ Finset.range k, (I (j + 1) - I j) * (ζ_full * M_fnl) =
      (I k - I 0) * (ζ_full * M_fnl) := by
    rw [← Finset.sum_mul, Finset.sum_range_sub I k]
  have hspan : I k - I 0 ≤ T - t := by
    have hk_mem := hmem k hk
    have h0_mem := hmem 0 (Nat.zero_le M)
    have hI0 : I 0 = s := varStepGrid_zero t T N_t s
    linarith [hk_mem.2, hs.1, hI0]
  rw [hsum_eq] at hgr
  have hpre : ‖WithLp.toLp 2 (z 0)‖ + (I k - I 0) * (ζ_full * M_fnl) ≤
      ‖WithLp.toLp 2 x‖ + (T - t) * (ζ_full * M_fnl) := by
    have hz0 : z 0 = x := by simp [z, varStepFullRollout]
    rw [hz0]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hspan (mul_nonneg hζ_nn hM_nn))
  have hexp_le : Real.exp (A * (I k - I 0)) ≤ Real.exp (A * (T - t)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hspan hA_nn)
  rw [semiImplicitDiscRadius_def]
  exact hgr.trans (mul_le_mul hexp_le hpre (add_nonneg (norm_nonneg _)
    (mul_nonneg (sub_nonneg.mpr (hstrict.monotone (Nat.zero_le k))) (mul_nonneg hζ_nn hM_nn)))
    (Real.exp_nonneg _)) |>.trans_eq (mul_comm _ _)

private lemma semilinear_aestronglyMeasurable {E U_sp : Type*} [NormedAddCommGroup E]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {φ : U_sp → ℝ → E} (hφ : Continuous fun p : U_sp × ℝ ↦ φ p.1 p.2)
    {u : ℝ → U_sp} (hu : Measurable u) (s T : ℝ) :
    AEStronglyMeasurable (fun τ ↦ φ (u τ) τ) (volume.restrict (Icc s T)) :=
  hφ.comp_aestronglyMeasurable (hu.prodMk measurable_id).aestronglyMeasurable

/-- The semilinear controlled vector field `L_mat *ᵥ z + f_nl z (u τ) τ` is
`L¹`-Carathéodory-Lipschitz on `[s, T]` for any admissible control `u ∈ admissibleControls s T U`.
-/
theorem semilinear_isCaratheodoryLipschitzOn {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {t s T M_fnl L_fnl : ℝ} (hst : s ≤ T) (hts : t ≤ s)
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (U : Set U_sp)
    (hL_fnl : 0 ≤ L_fnl)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ f_nl z p.1 p.2)
    {u : ℝ → U_sp} (hu : u ∈ admissibleControls s T U) :
    ODE.IsCaratheodoryLipschitzOn
      (fun τ (z : EuclideanSpace ℝ ι) ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp (u τ) τ))
      s T (fun _ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl) := by
  obtain ⟨hu_meas, hu_mem⟩ := mem_admissibleControls_iff.mp hu
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hst, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall (fun _ ↦ add_nonneg (norm_nonneg _) hL_fnl), fun z ↦ ?_, ?_, ?_⟩
  · refine semilinear_aestronglyMeasurable (E := EuclideanSpace ℝ ι)
      (φ := fun v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ)) ?_ hu_meas s T
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_const.add (hf_cont z.ofLp))
  · refine IntegrableOn.of_bound measure_Icc_lt_top (semilinear_aestronglyMeasurable
      (E := EuclideanSpace ℝ ι) (φ := fun v τ ↦ WithLp.toLp 2 (L_mat *ᵥ 0 + f_nl 0 v τ))
      ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_const.add (hf_cont 0)))
      hu_meas s T) M_fnl ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    have hτ' : τ ∈ Icc t T := ⟨hts.trans hτ.1, hτ.2⟩
    simpa [Matrix.mulVec_zero, zero_add] using hf0 (u τ) (hu_mem τ hτ) τ hτ'
  · refine (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun τ hτ z₁ z₂ ↦ ?_)
    have hτ' : τ ∈ Icc t T := ⟨hts.trans hτ.1, hτ.2⟩
    let L_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat
    have heq :
        WithLp.toLp 2 (L_mat *ᵥ z₁.ofLp + f_nl z₁.ofLp (u τ) τ) -
          WithLp.toLp 2 (L_mat *ᵥ z₂.ofLp + f_nl z₂.ofLp (u τ) τ) =
          L_clm (z₁ - z₂) + WithLp.toLp 2 (f_nl z₁.ofLp (u τ) τ - f_nl z₂.ofLp (u τ) τ) := by
      ext i
      simp [L_clm]
      ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have hlin : ‖L_clm (z₁ - z₂)‖ ≤ ‖L_clm‖ * ‖z₁ - z₂‖ := L_clm.le_opNorm _
    have hnl : ‖WithLp.toLp 2 (f_nl z₁.ofLp (u τ) τ - f_nl z₂.ofLp (u τ) τ)‖ ≤
        L_fnl * ‖z₁ - z₂‖ := by
      simpa [WithLp.toLp_ofLp] using hf_lip z₁.ofLp z₂.ofLp (u τ) (hu_mem τ hτ) τ hτ'
    linarith [show (‖L_clm‖ + L_fnl) * ‖z₁ - z₂‖ = ‖L_clm‖ * ‖z₁ - z₂‖ + L_fnl * ‖z₁ - z₂‖ by ring]

/-- Well-posedness, running-cost integrability, uniqueness, and a priori norm bound
`semiImplicitContRadius` for Carathéodory trajectories of semilinear controlled ODEs. -/
theorem semilinear_trajectory_wellPosed {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    {t s T M_fnl L_fnl M_L L_L : ℝ} (hst : s ≤ T) (hts : t ≤ s)
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (U : Set U_sp)
    (hM_fnl : 0 ≤ M_fnl) (hL_fnl : 0 ≤ L_fnl) (hLL : 0 ≤ L_L)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hL_bdd : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ M_L)
    (hL_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ f_nl z p.1 p.2)
    (hL_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2)
    (x : EuclideanSpace ℝ ι) {u : ℝ → U_sp} (hu : u ∈ admissibleControls s T U) :
    let f_E : EuclideanSpace ℝ ι → U_sp → ℝ → EuclideanSpace ℝ ι :=
      fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ)
    let hf := semilinear_isCaratheodoryLipschitzOn hst hts L_mat f_nl U hL_fnl hf0 hf_lip hf_cont hu
    let y := hf.forwardSol x
    IsStateTrajectoryOn f_E s T x u y ∧
      IntegrableOn (fun τ ↦ L (y τ).ofLp (u τ) τ) (Icc s T) ∧
      (∀ y' : ℝ → EuclideanSpace ℝ ι, IsStateTrajectoryOn f_E s T x u y' → EqOn y' y (Icc s T)) ∧
      (∀ τ ∈ Icc s T, ‖y τ‖ ≤ semiImplicitContRadius t T M_fnl L_fnl L_mat x.ofLp) := by
  intro f_E hf y
  have hy_cont := hf.continuousOn_forwardSol x
  have hy_traj : IsStateTrajectoryOn f_E s T x u y :=
    isStateTrajectoryOn_iff.mpr
      ⟨hst, hy_cont, hf.integrableOn_comp hy_cont, hf.forwardSol_eq_add_intervalIntegral x⟩
  obtain ⟨hu_meas, hu_mem⟩ := mem_admissibleControls_iff.mp hu
  let E := EuclideanSpace ℝ ι
  let G : ℝ → E × ℝ → E × ℝ := fun τ p ↦ (0, L p.1.ofLp (u τ) τ)
  have hG_car : ODE.IsCaratheodoryLipschitzOn G s T (fun _ ↦ L_L) := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨hst, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall (fun _ ↦ hLL), fun p ↦ ?_, ?_, ?_⟩
    · exact semilinear_aestronglyMeasurable (E := E × ℝ)
        (φ := fun v τ ↦ ((0 : E), L p.1.ofLp v τ)) (continuous_const.prodMk (hL_cont p.1.ofLp))
        hu_meas s T
    · refine IntegrableOn.of_bound measure_Icc_lt_top (semilinear_aestronglyMeasurable
        (E := E × ℝ) (φ := fun v τ ↦ ((0 : E), L 0 v τ))
        (continuous_const.prodMk (hL_cont 0)) hu_meas s T) M_L ?_
      refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
      have hτ' : τ ∈ Icc t T := ⟨hts.trans hτ.1, hτ.2⟩
      rw [show G τ 0 = ((0 : E), L 0 (u τ) τ) from rfl, Prod.norm_def, norm_zero,
        Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
      exact hL_bdd 0 (u τ) (hu_mem τ hτ) τ hτ'
    · refine (ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun τ hτ p₁ p₂ ↦ ?_)
      have hτ' : τ ∈ Icc t T := ⟨hts.trans hτ.1, hτ.2⟩
      have h1 : ‖p₁.1 - p₂.1‖ ≤ ‖p₁ - p₂‖ := le_max_left _ _
      have h2 : |L p₁.1.ofLp (u τ) τ - L p₂.1.ofLp (u τ) τ| ≤ L_L * ‖p₁.1 - p₂.1‖ := by
        simpa [WithLp.toLp_ofLp] using hL_lip p₁.1.ofLp p₂.1.ofLp (u τ) (hu_mem τ hτ) τ hτ'
      simpa [G, Prod.norm_def, Real.norm_eq_abs] using
        h2.trans (mul_le_mul_of_nonneg_left h1 hLL)
  have hG_int : IntegrableOn (fun τ ↦ G τ (y τ, (0 : ℝ))) (Icc s T) :=
    hG_car.integrableOn_comp (hy_cont.prodMk continuousOn_const)
  have hL_int : IntegrableOn (fun τ ↦ L (y τ).ofLp (u τ) τ) (Icc s T) :=
    (ContinuousLinearMap.snd ℝ E ℝ).integrable_comp hG_int
  have huniq : ∀ y' : ℝ → E, IsStateTrajectoryOn f_E s T x u y' → EqOn y' y (Icc s T) := by
    intro y' hy'
    obtain ⟨_, hy'_cont, _, hsol'⟩ := isStateTrajectoryOn_iff.mp hy'
    exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral hy'_cont hsol'
  have hbound : ∀ τ ∈ Icc s T, ‖y τ‖ ≤ semiImplicitContRadius t T M_fnl L_fnl L_mat x.ofLp := by
    let L_tot := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L_mat‖ + L_fnl
    have hLtot_nn : 0 ≤ L_tot := add_nonneg (norm_nonneg _) hL_fnl
    have hy_norm_cont : ContinuousOn (fun r ↦ ‖y r‖) (Icc s T) := hy_cont.norm
    have hk_int : IntegrableOn (fun _ : ℝ ↦ L_tot) (Icc s T) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hgr_ineq : ∀ r ∈ Icc s T,
        ‖y r‖ ≤ (‖x‖ + (T - t) * M_fnl) + ∫ τ in s..r, L_tot * ‖y τ‖ := by
      intro r hr
      have hf_pt : ∀ᵐ τ ∂volume, τ ∈ Ioc s r → ‖f_E (y τ) (u τ) τ‖ ≤ L_tot * ‖y τ‖ + M_fnl := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf.ae_lipschitz] with τ hτ_lip hτ
        have hτ_sT : τ ∈ Icc s T := ⟨hτ.1.le, hτ.2.trans hr.2⟩
        have hτ_tT : τ ∈ Icc t T := ⟨hts.trans hτ_sT.1, hτ_sT.2⟩
        have hlip_τ := hτ_lip hτ_sT (y τ) 0
        have h0_τ : ‖f_E 0 (u τ) τ‖ ≤ M_fnl := by
          simpa [f_E, Matrix.mulVec_zero, zero_add] using hf0 (u τ) (hu_mem τ hτ_sT) τ hτ_tT
        have htri :
            ‖f_E (y τ) (u τ) τ‖ ≤ ‖f_E (y τ) (u τ) τ - f_E 0 (u τ) τ‖ + ‖f_E 0 (u τ) τ‖ := by
          calc ‖f_E (y τ) (u τ) τ‖
              = ‖(f_E (y τ) (u τ) τ - f_E 0 (u τ) τ) + f_E 0 (u τ) τ‖ := by abel_nf
            _ ≤ ‖f_E (y τ) (u τ) τ - f_E 0 (u τ) τ‖ + ‖f_E 0 (u τ) τ‖ := norm_add_le _ _
        simp only [sub_zero] at hlip_τ
        exact htri.trans (add_le_add hlip_τ h0_τ)
      have hdom_ii : IntervalIntegrable (fun τ ↦ L_tot * ‖y τ‖ + M_fnl) volume s r :=
        ((continuousOn_const.mul (hy_norm_cont.mono (Icc_subset_Icc_right hr.2))).add
          continuousOn_const).intervalIntegrable_of_Icc hr.1
      have hysol : y r = x + ∫ τ in s..r, f_E (y τ) (u τ) τ :=
        hf.forwardSol_eq_add_intervalIntegral x r hr
      calc ‖y r‖ = ‖x + ∫ τ in s..r, f_E (y τ) (u τ) τ‖ := by rw [hysol]
        _ ≤ ‖x‖ + ‖∫ τ in s..r, f_E (y τ) (u τ) τ‖ := norm_add_le _ _
        _ ≤ ‖x‖ + ∫ τ in s..r, (L_tot * ‖y τ‖ + M_fnl) :=
            add_le_add le_rfl (intervalIntegral.norm_integral_le_of_norm_le hr.1 hf_pt hdom_ii)
        _ = ‖x‖ + (r - s) * M_fnl + ∫ τ in s..r, L_tot * ‖y τ‖ := by
            have h1 : IntervalIntegrable (fun τ ↦ L_tot * ‖y τ‖) volume s r :=
              (continuousOn_const.mul
                (hy_norm_cont.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1
            have h2 : IntervalIntegrable (fun _ : ℝ ↦ M_fnl) volume s r := intervalIntegrable_const
            rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul]
            ring
        _ ≤ (‖x‖ + (T - t) * M_fnl) + ∫ τ in s..r, L_tot * ‖y τ‖ := by
            have hrs : r - s ≤ T - t := by linarith [hr.2, hts]
            nlinarith [mul_le_mul_of_nonneg_right hrs hM_fnl]
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hy_norm_cont hk_int
      (Eventually.of_forall (fun _ ↦ hLtot_nn)) hgr_ineq
    intro τ hτ
    have hτ_le := hgr τ hτ
    have hexp_le : Real.exp (∫ _ in s..τ, L_tot) ≤ Real.exp (L_tot * (T - t)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [hτ.2, hts, hLtot_nn])
    have hpre_nn : 0 ≤ ‖x‖ + (T - t) * M_fnl :=
      add_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr (hts.trans hst)) hM_fnl)
    rw [semiImplicitContRadius_def, WithLp.toLp_ofLp]
    exact hτ_le.trans (mul_le_mul_of_nonneg_left hexp_le hpre_nn)
  exact ⟨hy_traj, hL_int, huniq, hbound⟩

/-- Terminal equality `valueFunction ... x T = g x.ofLp` for semilinear dynamics without global
boundedness of `L_mat`. -/
theorem semilinear_valueFunction_terminal {ι U_sp : Type*} [Fintype ι]
    [TopologicalSpace U_sp] [TopologicalSpace.PseudoMetrizableSpace U_sp]
    [SecondCountableTopology U_sp] [MeasurableSpace U_sp] [BorelSpace U_sp]
    (L_mat : Matrix ι ι ℝ) (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ))
    (L : (ι → ℝ) → U_sp → ℝ → ℝ) (g : (ι → ℝ) → ℝ) (U : Set U_sp) (hU : U.Nonempty)
    {t T M_fnl L_fnl M_L L_L : ℝ} (htT : t ≤ T)
    (hM_fnl : 0 ≤ M_fnl) (hL_fnl : 0 ≤ L_fnl) (hLL : 0 ≤ L_L)
    (hf0 : ∀ u ∈ U, ∀ τ ∈ Icc t T, ‖WithLp.toLp 2 (f_nl 0 u τ)‖ ≤ M_fnl)
    (hf_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      ‖WithLp.toLp 2 (f_nl z₁ u τ - f_nl z₂ u τ)‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hL_bdd : ∀ z : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T, |L z u τ| ≤ M_L)
    (hL_lip : ∀ z₁ z₂ : ι → ℝ, ∀ u ∈ U, ∀ τ ∈ Icc t T,
      |L z₁ u τ - L z₂ u τ| ≤ L_L * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hf_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ f_nl z p.1 p.2)
    (hL_cont : ∀ z : ι → ℝ, Continuous fun p : U_sp × ℝ ↦ L z p.1 p.2)
    (x : EuclideanSpace ℝ ι) :
    valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T x T = g x.ofLp := by
  classical
  let f_E : EuclideanSpace ℝ ι → U_sp → ℝ → EuclideanSpace ℝ ι :=
    fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ)
  let L_E : EuclideanSpace ℝ ι → U_sp → ℝ → ℝ := fun z v τ ↦ L z.ofLp v τ
  let g_E : EuclideanSpace ℝ ι → ℝ := fun z ↦ g z.ofLp
  have heq : ∀ J ∈ achievableCosts f_E L_E g_E U T x T, J = g x.ofLp := by
    rintro J hJ
    obtain ⟨u, _, y, hy_traj, _, rfl⟩ := mem_achievableCosts_iff.mp hJ
    have hyT : y T = x := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        (isStateTrajectoryOn_iff.mp hy_traj).2.2.2 T (right_mem_Icc.mpr le_rfl)
    simp only [costFunctional_apply, intervalIntegral.integral_same, zero_add, g_E, hyT]
  obtain ⟨u₀, hu₀⟩ := hU
  have hu : (fun _ : ℝ ↦ u₀) ∈ admissibleControls T T U :=
    mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ hu₀⟩
  obtain ⟨hy_traj, hL_int, _⟩ := semilinear_trajectory_wellPosed le_rfl htT L_mat f_nl L U
    hM_fnl hL_fnl hLL hf0 hf_lip hL_bdd hL_lip hf_cont hL_cont x hu
  have hmem : costFunctional L_E g_E T T _ (fun _ ↦ u₀) ∈ achievableCosts f_E L_E g_E U T x T :=
    mem_achievableCosts_iff.mpr ⟨fun _ ↦ u₀, hu, _, hy_traj, hL_int, rfl⟩
  rw [valueFunction_def]
  exact le_antisymm
    ((csInf_le ⟨g x.ofLp, fun J hJ ↦ (heq J hJ).ge⟩ hmem).trans (heq _ hmem).le)
    (le_csInf ⟨_, hmem⟩ fun J hJ ↦ (heq J hJ).ge)

end TimeDiscretizationBound

end Papers.arxiv_2305_08803

