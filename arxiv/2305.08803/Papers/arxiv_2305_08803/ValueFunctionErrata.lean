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
# Section 3.3.4 and Section 6 Value-Function Errata Counterexamples

This module constructs genuine-carrier counterexamples documenting the discrepancies in Sections
3.3.4 and 6 of Gerhard Kirsten and Luca Saluzzi, *A multilinear HJB-POD method for the optimal
control of PDEs* (`arXiv:2305.08803v1`, `KS_JSC.tex`).

## Main declarations

- `hoPodLift_transpose_erratum_witness`, `hoPodLift_transpose_erratum_witness_2d`: falsify writing
  `\bigtimes_{m=1}^d V_m^\top` instead of `\bigtimes_{m=1}^d V_m` (`hoPodLift V`, line 569) in
  `\widehat{L}` and `\widehat{g}` (`KS_JSC.tex` lines 687, 690) for `d = 1` and `d = 2`.
- `theorem1_transpose_projection_counterexample`: shows `|v(x, s) - Vhat(V_Y x, s)| = 2` at both
  terminal `s = 1` and interior `s = 0` while `E_y = E_f = 0` and `Δt → 0` (`KS_JSC.tex` lines
  1084, 1089–1092).
- `theorem1_missing_sqrt_counterexample`: shows `|v(0, 0) - Vhat(0, 0)| = 1 / m⁴` exceeds
  `C * (Δt + E_y + E_f) ≤ 3 C / m⁵` for arbitrarily large `C` (`KS_JSC.tex` lines 1089–1092).
- `theorem1_explicit_vs_semiImplicit_counterexample`: shows pairing explicit Euler `\eqref{HJBt4}`
  with the semi-implicit step condition `Δt * μ₂(V_Yᵀ L V_Y) < 1` yields error `> 9` while the
  consistent semi-implicit scheme remains close to `v = exp (-10)` (`KS_JSC.tex` lines 1075,
  1089–1092).

## Source correspondence

- `KS_JSC.tex` lines 569, 685–692 (`\eqref{HJB-2S}`) and lines
  1075–1093 (Section 6 Theorem 1).
-/

public section

namespace Papers.arxiv_2305_08803

open Finset Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

/-! ### Section 3.3.4 and Section 6 Formalization Notes Counterexamples -/

section Theorem1ErrataCounterexamples

/-- Counterexample to `KS_JSC.tex` lines 687 and 690 (`\eqref{HJB-2S}`): even when `V_m` is square
orthonormal (`d = 1`, `n = ![2]`, `k = ![2]`, 90° rotation), contracting with `V_mᵀ` differs from
lifting with `hoPodLift V` (`V_m`). -/
theorem hoPodLift_transpose_erratum_witness :
    let V : (m : Fin 1) → Matrix (Fin (![2] m)) (Fin (![2] m)) ℝ := fun _ ↦
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then 1 else 0
    let zhat : TensorIdx 1 ![2] → ℝ := fun idx ↦ if (idx 0).1 = 0 then 1 else 0
    (∀ m, (V m).IsOrthonormalCols) ∧
      Matrix.multilinearContract (fun m ↦ (V m)ᵀ) zhat ≠ hoPodLift V zhat := by
  intro V zhat
  refine ⟨fun m ↦ ?_, fun h ↦ ?_⟩
  · fin_cases m
    rw [Matrix.isOrthonormalCols_iff]
    change ((Matrix.of fun i j : Fin 2 ↦
        if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then (1 : ℝ) else 0)ᵀ *
      Matrix.of fun i j : Fin 2 ↦
        if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then (1 : ℝ) else 0) = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  · let idx₀ : TensorIdx 1 ![2] := fun m ↦ ⟨0, by fin_cases m; decide⟩
    let idx₁ : TensorIdx 1 ![2] := fun m ↦ ⟨1, by fin_cases m; decide⟩
    have h1 := congr_fun h idx₁
    simp only [V, zhat, hoPodLift_def, Matrix.multilinearContract_apply] at h1
    have hsingle : ∀ (f : TensorIdx 1 ![2] → ℝ),
        (∀ y : TensorIdx 1 ![2], (y 0).1 ≠ 0 → f y = 0) →
        ∑ y : TensorIdx 1 ![2], f y = f idx₀ := fun f hf ↦ by
      rw [Finset.sum_eq_single idx₀]
      · intro y _ hy
        exact hf y fun h0 ↦ hy (funext fun m ↦ by fin_cases m; exact Fin.ext h0)
      · intro hm; exact absurd (Finset.mem_univ idx₀) hm
    rw [hsingle _ (fun y hy ↦ by simp [hy]), hsingle _ (fun y hy ↦ by simp [hy])] at h1
    simp [idx₀, idx₁] at h1
    norm_num at h1

/-- Counterexample in dimension `d = 2` (`n = ![2, 2]`, `k = ![2, 2]`): with a 90° rotation on
mode 0 and the identity on mode 1, each factor has orthonormal columns yet contracting with `V_mᵀ`
differs from lifting with `hoPodLift V`. -/
theorem hoPodLift_transpose_erratum_witness_2d :
    let V : (m : Fin 2) → Matrix (Fin (![2, 2] m)) (Fin (![2, 2] m)) ℝ := fun m ↦
      if m.1 = 0 then
        Matrix.of fun i j ↦
          if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then 1 else 0
      else 1
    let zhat : TensorIdx 2 ![2, 2] → ℝ := fun idx ↦
      if (idx 0).1 = 0 ∧ (idx 1).1 = 0 then 1 else 0
    (∀ m, (V m).IsOrthonormalCols) ∧
      Matrix.multilinearContract (fun m ↦ (V m)ᵀ) zhat ≠ hoPodLift V zhat := by
  intro V zhat
  refine ⟨fun m ↦ ?_, fun h ↦ ?_⟩
  · fin_cases m
    · rw [Matrix.isOrthonormalCols_iff]
      change ((Matrix.of fun i j : Fin 2 ↦
          if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then (1 : ℝ) else 0)ᵀ *
        Matrix.of fun i j : Fin 2 ↦
          if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then (1 : ℝ) else 0) = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    · rw [Matrix.isOrthonormalCols_iff]
      change (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1
      simp
  · let idx₀ : TensorIdx 2 ![2, 2] := fun m ↦ ⟨0, by fin_cases m <;> decide⟩
    let idx₁ : TensorIdx 2 ![2, 2] := fun m ↦
      ⟨if m.1 = 0 then 1 else 0, by fin_cases m <;> decide⟩
    have h1 := congr_fun h idx₁
    simp only [zhat, hoPodLift_def, Matrix.multilinearContract_apply] at h1
    have hsingle : ∀ (f : TensorIdx 2 ![2, 2] → ℝ),
        (∀ y : TensorIdx 2 ![2, 2], ¬((y 0).1 = 0 ∧ (y 1).1 = 0) → f y = 0) →
        ∑ y : TensorIdx 2 ![2, 2], f y = f idx₀ := fun f hf ↦ by
      rw [Finset.sum_eq_single idx₀]
      · intro y _ hy
        exact hf y fun ⟨h0, h1'⟩ ↦ hy (funext fun m ↦ by
          fin_cases m
          · exact Fin.ext h0
          · exact Fin.ext h1')
      · intro hm; exact absurd (Finset.mem_univ idx₀) hm
    rw [hsingle _ (fun y hy ↦ by simp [hy]), hsingle _ (fun y hy ↦ by simp [hy])] at h1
    have hV0_apply : ∀ a b, V 0 a b =
        if a.1 = 0 ∧ b.1 = 1 then (-1 : ℝ) else if a.1 = 1 ∧ b.1 = 0 then 1 else 0 := by
      intro a b
      have h0 : V 0 = Matrix.of (fun i j : Fin (![2, 2] 0) ↦
          if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then (1 : ℝ) else 0) := by
        simp [V]
      rw [h0, Matrix.of_apply]
    have hV0T : (V 0)ᵀ (idx₁ 0) (idx₀ 0) = -1 := by
      rw [Matrix.transpose_apply, hV0_apply]
      simp [idx₀, idx₁]
    have hV0 : V 0 (idx₁ 0) (idx₀ 0) = 1 := by
      rw [hV0_apply]
      simp [idx₀, idx₁]
    have hV1_diag : V 1 (idx₀ 1) (idx₀ 1) = 1 := by
      dsimp only [V]
      split_ifs with h0
      · exact absurd h0 (by decide)
      · rw [Matrix.one_apply_eq]
    have hidx1 : idx₁ 1 = idx₀ 1 := Fin.ext (by decide)
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hV0T, hV0, hidx1, Matrix.transpose_apply,
      hV1_diag] at h1
    rw [show (if (idx₀ 0).1 = 0 ∧ (idx₀ 1).1 = 0 then (1 : ℝ) else 0) = 1 by simp [idx₀]] at h1
    norm_num at h1

/-- Counterexample to `KS_JSC.tex` lines 1084 and 1089–1092: using `V_Y *ᵥ x` instead of
`V_Yᵀ *ᵥ x` in Theorem 1 yields error `|v(x, s) - Vhat(V_Y x, s)| = 2 > C * (Δt + E_y + E_f)`
at both terminal `s = 1` and interior `s = 0` for `E_y = E_f = 0` and sufficiently large `N_t`,
even with square orthonormal `V_Y`. -/
theorem theorem1_transpose_projection_counterexample (C : ℝ) :
    let L_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let V_Y : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let P_deim : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f_nl : (Fin 2 → ℝ) → ℝ → ℝ → (Fin 2 → ℝ) := fun _ _ _ _ ↦ 0
    let L : (Fin 2 → ℝ) → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : (Fin 2 → ℝ) → ℝ := fun z ↦ max (-2) (min 2 (z 0))
    let U_fin : Finset ℝ := {0}
    let U : Set ℝ := {0}
    let hU : U_fin.Nonempty := ⟨0, by simp [U_fin]⟩
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    ∃ N_t : ℕ, 0 < N_t ∧
      V_Y.IsOrthonormalCols ∧
      IsBoundedControlProblem (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 0 1 0 0 2 ∧
      podProjErrorSq V_Y (varStepCount 0 1 N_t 1)
        (varStepFullRollout 0 1 N_t L_mat f_nl 1 x fun _ ↦ 0) = 0 ∧
      deimBasisErrorSq V_Y f_nl (fun _ ↦ 0) (varStepGrid 0 1 N_t 1)
        (varStepCount 0 1 N_t 1) (varStepFullRollout 0 1 N_t L_mat f_nl 1 x fun _ ↦ 0) = 0 ∧
      valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 1 = 1 ∧
      redContSemiImplicitHJB 0 1 N_t L_mat V_Y P_deim f_nl L g U_fin hU (V_Y *ᵥ x) 1 = -1 ∧
      C * (Dynamics.timeGridStep 0 1 N_t + 0 + 0) <
        |valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 1 -
          redContSemiImplicitHJB 0 1 N_t L_mat V_Y P_deim f_nl L g U_fin hU (V_Y *ᵥ x) 1| ∧
      podProjErrorSq V_Y (varStepCount 0 1 N_t 0)
        (varStepFullRollout 0 1 N_t L_mat f_nl 0 x fun _ ↦ 0) = 0 ∧
      deimBasisErrorSq V_Y f_nl (fun _ ↦ 0) (varStepGrid 0 1 N_t 0)
        (varStepCount 0 1 N_t 0) (varStepFullRollout 0 1 N_t L_mat f_nl 0 x fun _ ↦ 0) = 0 ∧
      valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0 = 1 ∧
      redContSemiImplicitHJB 0 1 N_t L_mat V_Y P_deim f_nl L g U_fin hU (V_Y *ᵥ x) 0 = -1 ∧
      C * (Dynamics.timeGridStep 0 1 N_t + 0 + 0) <
        |valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0 -
          redContSemiImplicitHJB 0 1 N_t L_mat V_Y P_deim f_nl L g U_fin hU (V_Y *ᵥ x) 0| := by
  intro L_mat V_Y P_deim f_nl L g U_fin U hU x
  let N_t : ℕ := max 1 (Nat.ceil (max C 0) + 1)
  have hN_pos : 0 < N_t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN_gt : max C 0 < (N_t : ℝ) :=
    (Nat.lt_of_ceil_lt (Nat.lt_succ_of_le (le_rfl))).trans_le (by exact_mod_cast le_max_right 1 _)
  have hVY : V_Y.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [V_Y, Matrix.mul_apply, Function.swap]
  have hVVt : V_Y * V_Yᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V_Y, Matrix.mul_apply, Function.swap]
  have hV2x0 : (V_Y * V_Y) *ᵥ x = fun i ↦ if i = 0 then (-1 : ℝ) else 0 := by
    ext i; fin_cases i <;> simp [V_Y, x, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hbdd : IsBoundedControlProblem
      (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 0 1 0 0 2 := by
    rw [isBoundedControlProblem_iff]
    refine ⟨le_rfl, le_rfl, by norm_num, fun z u _ s _ ↦ ?_, fun _ _ _ _ _ ↦ by simp [L],
      fun z ↦ ?_⟩
    · simp only [L_mat, Matrix.zero_mulVec, zero_add, f_nl]
      change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 0; rw [norm_zero]
    · simp only [g, abs_le]
      exact ⟨le_max_left (-2) _, max_le (by norm_num) (min_le_left _ _)⟩
  have hval : valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 1 = 1 := by
    have hterm := semilinear_valueFunction_terminal L_mat f_nl L g U ⟨0, by simp [U]⟩
      (t := 0) (T := 1) (M_fnl := 0) (L_fnl := 0) (M_L := 0) (L_L := 0) zero_le_one le_rfl le_rfl
      le_rfl (fun _ _ _ _ ↦ by simp [f_nl]; rfl) (fun _ _ _ _ _ _ ↦ by simp [f_nl])
      (fun _ _ _ _ _ ↦ by simp [L]) (fun _ _ _ _ _ _ ↦ by simp [L])
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) (WithLp.toLp 2 x)
    rw [hterm, WithLp.ofLp_toLp]; norm_num [g, x]
  have hred : redContSemiImplicitHJB 0 1 N_t L_mat V_Y P_deim f_nl L g U_fin hU
      (V_Y *ᵥ x) 1 = -1 := by
    rw [redContSemiImplicitHJB_terminal, Matrix.mulVec_mulVec, hV2x0]; norm_num [g]
  have hval0 : valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0 = 1 := by
    let y_const : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 x
    have hy_traj : ∀ u ∈ admissibleControls 0 1 U,
        IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          0 1 (WithLp.toLp 2 x) u y_const := by
      intro u _
      have hrhs : (fun τ : ℝ ↦ WithLp.toLp 2
          (L_mat *ᵥ (y_const τ).ofLp + f_nl (y_const τ).ofLp (u τ) τ)) = fun _ ↦ 0 := by
        ext τ i; simp [L_mat, f_nl]
      refine isStateTrajectoryOn_iff.mpr ⟨zero_le_one, continuous_const.continuousOn, ?_, ?_⟩
      · rw [hrhs]; exact integrableOn_zero
      · intro r _; rw [hrhs, intervalIntegral.integral_zero, add_zero]
    have hcost_eq : ∀ J ∈ achievableCosts
        (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0,
        J = 1 := by
      rintro J hJ
      obtain ⟨u, hu, y, hy, _, rfl⟩ := mem_achievableCosts_iff.mp hJ
      obtain ⟨_, _, huniq, _⟩ := semilinear_trajectory_wellPosed (t := 0) (s := 0) (T := 1)
        (M_fnl := 0) (L_fnl := 0) (M_L := 0) (L_L := 0) zero_le_one le_rfl L_mat f_nl L U
        le_rfl le_rfl le_rfl (fun _ _ _ _ ↦ by simp [f_nl]; rfl) (fun _ _ _ _ _ _ ↦ by simp [f_nl])
        (fun _ _ _ _ _ ↦ by simp [L]) (fun _ _ _ _ _ _ ↦ by simp [L])
        (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) (WithLp.toLp 2 x) hu
      have hy_eq := (huniq y hy (right_mem_Icc.mpr zero_le_one)).trans
        (huniq y_const (hy_traj u hu) (right_mem_Icc.mpr zero_le_one)).symm
      rw [costFunctional_apply, show ∫ τ in (0 : ℝ)..1, L (y τ).ofLp (u τ) τ = 0 by simp [L],
        zero_add, hy_eq]
      dsimp only [y_const]; norm_num [g, x]
    have hu0 : (fun _ : ℝ ↦ (0 : ℝ)) ∈ admissibleControls 0 1 U :=
      mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ by simp [U]⟩
    have hmem0 : costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) 0 1 y_const
        (fun _ ↦ 0) ∈ achievableCosts
          (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0 :=
      mem_achievableCosts_iff.mpr ⟨fun _ ↦ 0, hu0, y_const, hy_traj _ hu0, integrableOn_zero, rfl⟩
    rw [valueFunction_def]
    exact le_antisymm
      ((csInf_le ⟨1, fun J hJ ↦ (hcost_eq J hJ).ge⟩ hmem0).trans (hcost_eq _ hmem0).le)
      (le_csInf ⟨_, hmem0⟩ fun J hJ ↦ (hcost_eq J hJ).ge)
  have hred0 : redContSemiImplicitHJB 0 1 N_t L_mat V_Y P_deim f_nl L g U_fin hU
      (V_Y *ᵥ x) 0 = -1 := by
    have hs_Ico : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have hu_mem : ∀ k : ℕ, (fun _ : ℕ ↦ (0 : ℝ)) k ∈ U_fin := fun _ ↦ by simp [U_fin]
    have hle := redContSemiImplicitHJB_le_varStepCost (t := 0) (T := 1) (N_t := N_t)
      zero_lt_one hN_pos L_mat V_Y P_deim f_nl L g U_fin hU hs_Ico (V_Y *ᵥ x) hu_mem
    obtain ⟨u_opt, _, hopt⟩ := exists_optimal_varStepCost_eq_redContSemiImplicitHJB (t := 0)
      (T := 1) (N_t := N_t) zero_lt_one hN_pos L_mat V_Y P_deim f_nl L g U_fin hU hs_Ico
      (V_Y *ᵥ x)
    have hroll : ∀ u_seq : ℕ → ℝ, ∀ j : ℕ,
        varStepRedRollout 0 1 N_t L_mat V_Y P_deim f_nl 0 (V_Y *ᵥ x) u_seq j = V_Y *ᵥ x :=
      fun u_seq j ↦ by
        induction j with
        | zero => rw [varStepRedRollout_zero]
        | succ j' ih =>
          rw [varStepRedRollout_succ, ih, semiImplicitRedStep_def]
          have hVLP : (V_Yᵀ * L_mat * V_Y) = 0 := by simp [L_mat]
          have hfnl : f_nl (V_Y *ᵥ (V_Y *ᵥ x)) (u_seq j') (varStepGrid 0 1 N_t 0 j') = 0 := rfl
          rw [hVLP, hfnl, Matrix.mulVec_zero]
          simp
    have hcost : ∀ u_seq : ℕ → ℝ,
        varStepCost 0 1 N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ) (fun zhat ↦ g (V_Y *ᵥ zhat)) 0
          (varStepRedRollout 0 1 N_t L_mat V_Y P_deim f_nl 0 (V_Y *ᵥ x) u_seq) u_seq = -1 := by
      intro u_seq
      simp only [varStepCost_def, hroll, L, mul_zero, Finset.sum_const_zero, zero_add,
        Matrix.mulVec_mulVec, hV2x0]
      norm_num [g]
    rw [hcost] at hle hopt; linarith
  have hcount : varStepCount 0 1 N_t 1 = 0 := by
    rw [varStepCount_def]; simp only [lt_irrefl, ↓reduceIte]
  have hineq : C * (Dynamics.timeGridStep 0 1 N_t + 0 + 0) < 2 := by
    rw [Dynamics.timeGridStep_apply, sub_zero, add_zero, add_zero]
    have hN_posR : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr hN_pos
    calc C * (1 / (N_t : ℝ))
        ≤ max C 0 * (1 / (N_t : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ < (N_t : ℝ) * (1 / (N_t : ℝ)) := mul_lt_mul_of_pos_right hN_gt (by positivity)
      _ = 1 := mul_one_div_cancel hN_posR.ne'
      _ < 2 := one_lt_two
  refine ⟨N_t, hN_pos, hVY, hbdd, ?_, ?_, hval, hred, ?_, ?_, ?_, hval0, hred0, ?_⟩
  · simp [hcount, podProjErrorSq_def, hVVt]
  · simp [hcount, deimBasisErrorSq_def]
  · rw [hval, hred, show |(1 : ℝ) - (-1)| = 2 by norm_num]; exact hineq
  · simp [podProjErrorSq_def, hVVt]
  · rw [deimBasisErrorSq_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hf0 : f_nl (varStepFullRollout 0 1 N_t L_mat f_nl 0 x (fun _ ↦ 0) j) 0
        (varStepGrid 0 1 N_t 0 j) = 0 := rfl
    simp [hf0, Matrix.mulVec_zero]
  · rw [hval0, hred0, show |(1 : ℝ) - (-1)| = 2 by norm_num]; exact hineq

private lemma hasDerivAt_half_sq_posPart (a τ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (max 0 (r - a)) ^ 2 / 2) (max 0 (τ - a)) τ := by
  rcases lt_trichotomy τ a with hlt | rfl | hgt
  · have hev : (fun r : ℝ ↦ (max 0 (r - a)) ^ 2 / 2) =ᶠ[𝓝 τ] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds hlt] with r hr
      simp [max_eq_left (sub_nonpos.mpr hr.le)]
    rw [max_eq_left (sub_nonpos.mpr hlt.le)]
    exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : ∀ h : ℝ,
        ‖h⁻¹ • ((max 0 (τ + h - τ)) ^ 2 / 2 - (max 0 (τ - τ)) ^ 2 / 2)‖ ≤ |h| / 2 := fun h ↦ by
      rw [add_sub_cancel_left, sub_self, max_self, zero_pow two_ne_zero, zero_div, sub_zero,
        norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      by_cases hh : h = 0
      · simp [hh]
      · rcases le_total 0 h with hh_nn | hh_np
        · rw [max_eq_right hh_nn, abs_of_nonneg hh_nn, abs_of_nonneg (sq_nonneg h),
            sq, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
        · rw [max_eq_left hh_np, zero_pow two_ne_zero, abs_zero, zero_div, mul_zero]
          exact div_nonneg (abs_nonneg h) (by norm_num)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_)
    have hlim : Tendsto (fun h : ℝ ↦ |h| / 2) (𝓝[≠] 0) (𝓝 (|0| / 2)) :=
      ((continuous_abs.div_const 2).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hlim
  · have hev : (fun r : ℝ ↦ (max 0 (r - a)) ^ 2 / 2) =ᶠ[𝓝 τ] fun r ↦ (r - a) ^ 2 / 2 := by
      filter_upwards [eventually_gt_nhds hgt] with r hr
      rw [max_eq_right (sub_nonneg.mpr hr.le)]
    rw [max_eq_right (sub_nonneg.mpr hgt.le)]
    have h1 : HasDerivAt (fun r : ℝ ↦ (r - a) ^ 2 / 2) ((2 * (τ - a) ^ (2 - 1) * 1) / 2) τ :=
      (((hasDerivAt_id τ).sub_const a).pow 2).div_const 2
    have h2 : (2 * (τ - a) ^ (2 - 1) * 1) / 2 = τ - a := by ring
    exact (h2 ▸ h1).congr_of_eventuallyEq hev

/-- Counterexample to `KS_JSC.tex` lines 1089–1092: omitting the square root on
`\mathcal{E}_y + \mathcal{E}_f` in Theorem 1 fails as `E_y + E_f → 0`. For any constant `C`, taking
`m ≥ max 2 (⌈3 max C 0⌉ + 1)`, `N_t = m⁵`, `L_mat = 0`, `V_Y = e₀`, `V_F = P = e₁`,
`f_nl = ![0, max 0 (τ - (1 - √(2/m⁴)))]`, `g(y) = min 1 (max (-1) (y 1))` gives `E_f = 0`,
`E_y ≤ 2 / m⁵`, `Δt + E_y + E_f ≤ 3 / m⁵`, while `|v(0, 0) - Vhat(0, 0)| = 1 / m⁴ >
C * (Δt + E_y + E_f)`. -/
theorem theorem1_missing_sqrt_counterexample (C : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧
      let t : ℝ := 0
      let T : ℝ := 1
      let N_t : ℕ := m ^ 5
      let a : ℝ := 1 - Real.sqrt (2 / (m : ℝ) ^ 4)
      let L_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
      let V_Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
      let V_F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
      let p : Fin 1 → Fin 2 := fun _ ↦ 1
      let P_deim : Matrix (Fin 2) (Fin 2) ℝ := Matrix.deimProj V_F (Matrix.deimSelectionMatrix p)
      let f_nl : (Fin 2 → ℝ) → ℝ → ℝ → (Fin 2 → ℝ) := fun _ _ τ i ↦
        if i = 0 then 0 else max 0 (τ - a)
      let L : (Fin 2 → ℝ) → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
      let g : (Fin 2 → ℝ) → ℝ := fun z ↦ min 1 (max (-1) (z 1))
      let U_fin : Finset ℝ := {0}
      let U : Set ℝ := {0}
      let hU : U_fin.Nonempty := ⟨0, by simp [U_fin]⟩
      let x : Fin 2 → ℝ := fun _ ↦ 0
      let y_disc := varStepFullRollout t T N_t L_mat f_nl t x fun _ ↦ 0
      let E_y := podProjErrorSq V_Y (varStepCount t T N_t t) y_disc
      let E_f := deimBasisErrorSq V_F f_nl (fun _ ↦ 0) (varStepGrid t T N_t t)
        (varStepCount t T N_t t) y_disc
      V_Y.IsOrthonormalCols ∧ V_F.IsOrthonormalCols ∧
        IsBoundedControlProblem (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U t T 1 0 1 ∧
        E_f = 0 ∧ E_y ≤ 2 / (m : ℝ) ^ 5 ∧
        Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1 ∧
        C * (Dynamics.timeGridStep t T N_t + E_y + E_f) <
          |valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
              (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) t -
            redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU (V_Yᵀ *ᵥ x) t| ∧
        Function.Injective p ∧
        IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * V_F) ∧
        (∀ ε > 0, ∃ u ∈ admissibleControls t T U,
          eVariationOn u (Icc t T) ≤ ENNReal.ofReal 0 ∧
          ∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
            IsStateTrajectoryOn
              (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
              t T (WithLp.toLp 2 x) u y ∧
            costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) t T y u ≤
              valueFunction
                (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
                (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) t + ε) := by
  let m : ℕ := max 2 (Nat.ceil (3 * max C 0) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hm2
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_gt : 3 * max C 0 < (m : ℝ) :=
    (Nat.lt_of_ceil_lt (Nat.lt_succ_of_le le_rfl)).trans_le (by exact_mod_cast le_max_right 2 _)
  refine ⟨m, hm2, ?_⟩
  intro t T N_t a L_mat V_Y V_F p P_deim f_nl L g U_fin U hU x y_disc E_y E_f
  have hN_pos : 0 < N_t := pow_pos (by omega) 5
  have hVY : V_Y.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V_Y, Matrix.mul_apply, Function.swap]
  have hVF : V_F.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V_F, Matrix.mul_apply, Function.swap]
  have hp_inj : Function.Injective p := fun i j _ ↦ Subsingleton.elim i j
  have hsel : (Matrix.deimSelectionMatrix p)ᵀ * V_F = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.deimSelectionMatrix_apply, V_F, p]
  have hsel_unit : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * V_F) := hsel ▸ isUnit_one
  have ha_bounds : 0 < 1 - a ∧ 1 - a ≤ 1 ∧ a < 1 := by
    have h2m4_pos : (0 : ℝ) < 2 / (m : ℝ) ^ 4 := by positivity
    have h2m4_le : 2 / (m : ℝ) ^ 4 ≤ 1 / 8 := by
      have hm4 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by nlinarith [sq_nonneg ((m : ℝ) - 2)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsq_pos : 0 < Real.sqrt (2 / (m : ℝ) ^ 4) := Real.sqrt_pos.mpr h2m4_pos
    have hsq_le : Real.sqrt (2 / (m : ℝ) ^ 4) ≤ 1 :=
      (Real.sqrt_le_sqrt (h2m4_le.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))).trans (by simp)
    have h1a : 1 - a = Real.sqrt (2 / (m : ℝ) ^ 4) := by dsimp [a]; ring
    exact ⟨h1a ▸ hsq_pos, h1a ▸ hsq_le, by linarith⟩
  have hbdd : IsBoundedControlProblem
      (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U t T 1 0 1 := by
    rw [isBoundedControlProblem_iff]
    refine ⟨zero_le_one, le_rfl, zero_le_one, fun z _ _ τ hτ ↦ ?_,
      fun _ _ _ _ _ ↦ by simp [L], fun z ↦ by
        rw [abs_le]; exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩
    refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [L_mat, Matrix.zero_mulVec, zero_add, f_nl, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, Real.norm_eq_abs, sq_abs]
    have h0 : 0 ≤ max 0 (τ - a) := le_max_left _ _
    have h1 : max 0 (τ - a) ≤ 1 := max_le zero_le_one (by linarith [hτ.2, ha_bounds.2.1])
    nlinarith
  have hEf0 : E_f = 0 := by
    dsimp only [E_f]; rw [deimBasisErrorSq_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hproj : (V_F * V_Fᵀ) *ᵥ f_nl (y_disc j) 0 (varStepGrid t T N_t t j) =
        f_nl (y_disc j) 0 (varStepGrid t T N_t t j) := by
      ext i; fin_cases i <;> simp [V_F, f_nl, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simp [hproj]
  have hred0 : redContSemiImplicitHJB t T N_t L_mat V_Y P_deim f_nl L g U_fin hU
      (V_Yᵀ *ᵥ x) t = 0 := by
    have hs_Ico : t ∈ Ico t T := ⟨le_rfl, by norm_num [t, T]⟩
    have hu_mem : ∀ k : ℕ, (fun _ : ℕ ↦ (0 : ℝ)) k ∈ U_fin := fun _ ↦ by simp [U_fin]
    have hle := redContSemiImplicitHJB_le_varStepCost (t := t) (T := T) (N_t := N_t)
      (by norm_num) hN_pos L_mat V_Y P_deim f_nl L g U_fin hU hs_Ico (V_Yᵀ *ᵥ x) hu_mem
    obtain ⟨u_opt, _, hopt⟩ := exists_optimal_varStepCost_eq_redContSemiImplicitHJB (t := t)
      (T := T) (N_t := N_t) (by norm_num) hN_pos L_mat V_Y P_deim f_nl L g U_fin hU hs_Ico
      (V_Yᵀ *ᵥ x)
    have hroll0 : ∀ u_seq : ℕ → ℝ, ∀ j : ℕ,
        varStepRedRollout t T N_t L_mat V_Y P_deim f_nl t (V_Yᵀ *ᵥ x) u_seq j = 0 :=
      fun u_seq j ↦ by
        induction j with
        | zero =>
          ext i; fin_cases i; simp [x, varStepRedRollout_zero, Matrix.mulVec, dotProduct]
        | succ j' ih =>
          rw [varStepRedRollout_succ, ih, semiImplicitRedStep_def]
          have hVLP : (V_Yᵀ * L_mat * V_Y) = 0 := by simp [L_mat]
          have hVP : ∀ w : ℝ, (V_Yᵀ * P_deim) *ᵥ f_nl 0 w (varStepGrid t T N_t t j') = 0 := by
            intro w
            have hP : P_deim = V_F * (Matrix.deimSelectionMatrix p)ᵀ := by
              simp [P_deim, Matrix.deimProj_def, hsel]
            have hVYF : V_Yᵀ * V_F = 0 := by
              ext a b; fin_cases a; fin_cases b; simp [V_Y, V_F, Matrix.mul_apply, Function.swap]
            rw [hP, ← Matrix.mul_assoc, hVYF, Matrix.zero_mul, Matrix.zero_mulVec]
          simp [hVLP, hVP, Matrix.mulVec_zero]
    have hcost0 : ∀ u_seq : ℕ → ℝ,
        varStepCost t T N_t (fun zhat v τ ↦ L (V_Y *ᵥ zhat) v τ) (fun zhat ↦ g (V_Y *ᵥ zhat)) t
          (varStepRedRollout t T N_t L_mat V_Y P_deim f_nl t (V_Yᵀ *ᵥ x) u_seq) u_seq = 0 := by
      intro u_seq
      simp [varStepCost_def, hroll0, L, g, Matrix.mulVec_zero]
    rw [hcost0] at hle hopt; linarith
  have ⟨hval, hbv_inf⟩ :
      valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) t = 1 / (m : ℝ) ^ 4 ∧
      (∀ ε > 0, ∃ u ∈ admissibleControls t T U,
        eVariationOn u (Icc t T) ≤ ENNReal.ofReal 0 ∧
        ∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
          IsStateTrajectoryOn
            (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
            t T (WithLp.toLp 2 x) u y ∧
          costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) t T y u ≤
            valueFunction
              (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
              (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) t + ε) := by
    let φ : ℝ → ℝ := fun τ ↦ (max 0 (τ - a)) ^ 2 / 2
    let y_ex : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
      WithLp.toLp 2 fun i ↦ if i = 0 then 0 else φ τ
    have hcont_ex : Continuous y_ex :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]; exact continuous_const
        · simp only [hi, ↓reduceIte]
          exact ((continuous_const.max (continuous_id.sub continuous_const)).pow 2).div_const 2)
    have hφ_1 : φ 1 = 1 / (m : ℝ) ^ 4 := by
      dsimp only [φ]
      rw [max_eq_right (sub_nonneg.mpr ha_bounds.2.2.le),
        show (1 - a) = Real.sqrt (2 / (m : ℝ) ^ 4) by dsimp [a]; ring,
        Real.sq_sqrt (by positivity)]
      ring
    have hy_ex_traj : ∀ u ∈ admissibleControls t T U,
        IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          t T (WithLp.toLp 2 x) u y_ex := by
      intro u _
      refine isStateTrajectoryOn_iff.mpr ⟨by norm_num [t, T], hcont_ex.continuousOn, ?_, ?_⟩
      · refine Continuous.integrableOn_Icc ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ by
            by_cases hi : i = 0
            · simp only [Matrix.zero_mulVec, hi, Pi.add_apply, Pi.zero_apply, ↓reduceIte,
                add_zero, L_mat, f_nl]
              exact continuous_const
            · simp only [Matrix.zero_mulVec, hi, Pi.add_apply, Pi.zero_apply, ↓reduceIte,
                zero_add, L_mat, f_nl]
              exact continuous_const.max (continuous_id.sub continuous_const)))
      · intro r hr
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := φ) (f' := fun τ ↦ max 0 (τ - a)) (a := t) (b := r)
          (fun τ _ ↦ hasDerivAt_half_sq_posPart a τ)
          ((continuous_const.max (continuous_id.sub continuous_const)).intervalIntegrable t r)
        have hφ0 : φ 0 = 0 := by
          dsimp [φ]; rw [max_eq_left (by linarith [ha_bounds.2.2, ha_bounds.2.1])]; norm_num
        rw [show t = 0 from rfl, hφ0, sub_zero] at hftc
        ext i; fin_cases i
        · have h_ii : IntervalIntegrable (fun τ ↦ WithLp.toLp 2
              (L_mat *ᵥ (y_ex τ).ofLp + f_nl (y_ex τ).ofLp (u τ) τ)) volume 0 r :=
            ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
              by_cases hj : j = 0
              · simp only [Matrix.zero_mulVec, hj, Pi.add_apply, Pi.zero_apply, ↓reduceIte,
                  add_zero, L_mat, f_nl]
                exact continuous_const
              · simp only [Matrix.zero_mulVec, hj, Pi.add_apply, Pi.zero_apply, ↓reduceIte,
                  zero_add, L_mat, f_nl]
                exact continuous_const.max (continuous_id.sub continuous_const))).intervalIntegrable
              0 r
          change (y_ex r).ofLp 0 =
            (WithLp.toLp 2 x + ∫ τ in (0 : ℝ)..r,
              WithLp.toLp 2 (L_mat *ᵥ (y_ex τ).ofLp + f_nl (y_ex τ).ofLp (u τ) τ)).ofLp 0
          rw [show (WithLp.toLp 2 x + ∫ τ in (0 : ℝ)..r, _).ofLp 0 =
            x 0 + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (∫ τ in (0 : ℝ)..r, _) from rfl,
            ← ContinuousLinearMap.intervalIntegral_comp_comm _ h_ii]
          simp [y_ex, L_mat, f_nl, x]
        · have h_ii : IntervalIntegrable (fun τ ↦ WithLp.toLp 2
              (L_mat *ᵥ (y_ex τ).ofLp + f_nl (y_ex τ).ofLp (u τ) τ)) volume 0 r :=
            ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
              by_cases hj : j = 0
              · simp only [Matrix.zero_mulVec, hj, Pi.add_apply, Pi.zero_apply, ↓reduceIte,
                  add_zero, L_mat, f_nl]
                exact continuous_const
              · simp only [Matrix.zero_mulVec, hj, Pi.add_apply, Pi.zero_apply, ↓reduceIte,
                  zero_add, L_mat, f_nl]
                exact continuous_const.max (continuous_id.sub continuous_const))).intervalIntegrable
              0 r
          have hcomp : ∫ τ in (0 : ℝ)..r,
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (WithLp.toLp 2
                (L_mat *ᵥ (y_ex τ).ofLp + f_nl (y_ex τ).ofLp (u τ) τ)) =
              ∫ τ in (0 : ℝ)..r, max 0 (τ - a) := by
            refine intervalIntegral.integral_congr fun τ _ ↦ by
              simp [L_mat, f_nl]
          change (y_ex r).ofLp 1 =
            (WithLp.toLp 2 x + ∫ τ in (0 : ℝ)..r,
              WithLp.toLp 2 (L_mat *ᵥ (y_ex τ).ofLp + f_nl (y_ex τ).ofLp (u τ) τ)).ofLp 1
          rw [show (WithLp.toLp 2 x + ∫ τ in (0 : ℝ)..r, _).ofLp 1 =
            x 1 + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (∫ τ in (0 : ℝ)..r, _) from rfl,
            ← ContinuousLinearMap.intervalIntegral_comp_comm _ h_ii, hcomp, hftc]
          simp [y_ex, x]
    have hcost_eq : ∀ J ∈ achievableCosts
        (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) t,
        J = 1 / (m : ℝ) ^ 4 := by
      rintro J hJ
      obtain ⟨u, hu, y, hy, _, rfl⟩ := mem_achievableCosts_iff.mp hJ
      obtain ⟨_, _, huniq, _⟩ := semilinear_trajectory_wellPosed (t := t) (s := t) (T := T)
        (M_fnl := 1) (L_fnl := 0) (M_L := 0) (L_L := 0) (by norm_num) le_rfl L_mat f_nl L U
        zero_le_one le_rfl le_rfl (fun _ _ τ hτ ↦ by
          refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [f_nl, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Real.norm_eq_abs, sq_abs]
          have h0 : 0 ≤ max 0 (τ - a) := le_max_left _ _
          have h1 : max 0 (τ - a) ≤ 1 := max_le zero_le_one (by linarith [hτ.2, ha_bounds.2.1])
          nlinarith)
        (fun _ _ _ _ _ _ ↦ by simp [f_nl]) (fun _ _ _ _ _ ↦ by simp [L])
        (fun _ _ _ _ _ _ ↦ by simp [L])
        (fun _ ↦ continuous_pi fun i ↦ by
          by_cases hi : i = 0
          · simp only [f_nl, hi, ↓reduceIte]; exact continuous_const
          · simp only [f_nl, hi, ↓reduceIte]
            exact continuous_const.max (continuous_snd.sub continuous_const))
        (fun _ ↦ continuous_const) (WithLp.toLp 2 x) hu
      have hy_eq := (huniq y hy (right_mem_Icc.mpr (by norm_num))).trans
        (huniq y_ex (hy_ex_traj u hu) (right_mem_Icc.mpr (by norm_num))).symm
      have hm4_ge : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by linarith)
      have h01 : ((m : ℝ) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm4_ge
      rw [costFunctional_apply, show ∫ τ in t..T, L (y τ).ofLp (u τ) τ = 0 by simp [L],
        zero_add, hy_eq, show T = 1 from rfl]
      simp only [g, y_ex, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hφ_1, one_div]
      rw [max_eq_right (by linarith [inv_nonneg.mpr (pow_nonneg hm_pos.le 4)] :
        (-1 : ℝ) ≤ ((m : ℝ) ^ 4)⁻¹), min_eq_right h01]
    have u0_adm : (fun _ : ℝ ↦ (0 : ℝ)) ∈ admissibleControls t T U :=
      mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ by simp [U]⟩
    have hmem0 : costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) t T y_ex
        (fun _ ↦ 0) ∈ achievableCosts
          (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) t :=
      mem_achievableCosts_iff.mpr ⟨fun _ ↦ 0, u0_adm, y_ex, hy_ex_traj _ u0_adm,
        integrableOn_zero, rfl⟩
    have hval_eq : valueFunction
        (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U T (WithLp.toLp 2 x) t =
        1 / (m : ℝ) ^ 4 := by
      rw [valueFunction_def]
      exact le_antisymm
        ((csInf_le ⟨1 / (m : ℝ) ^ 4, fun J hJ ↦ (hcost_eq J hJ).ge⟩ hmem0).trans
          (hcost_eq _ hmem0).le)
        (le_csInf ⟨_, hmem0⟩ fun J hJ ↦ (hcost_eq J hJ).ge)
    refine ⟨hval_eq, fun ε hε ↦ ⟨fun _ ↦ 0, u0_adm, ?_, y_ex, hy_ex_traj _ u0_adm, ?_⟩⟩
    · rw [eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]
      exact zero_le
    · rw [hcost_eq _ hmem0, hval_eq]
      linarith
  have hEy_le : E_y ≤ 2 / (m : ℝ) ^ 5 := by
    let dt := Dynamics.timeGridStep t T N_t
    have hdt_eq : dt = 1 / (m : ℝ) ^ 5 := by
      dsimp only [dt]; rw [Dynamics.timeGridStep_apply]
      dsimp only [t, T, N_t]; push_cast; ring
    have hdt_pos : 0 < dt := hdt_eq ▸ by positivity
    have hgrid_eq : ∀ k : ℕ, varStepGrid t T N_t t k = (k : ℝ) * dt := fun k ↦ by
      cases k with
      | zero => simp [varStepGrid_zero, t]
      | succ k' =>
        have hidx := (hjbTimeStepIndex_timeGridNode (t := t) (T := T) (by norm_num) hN_pos).1
        rw [Dynamics.timeGridNode_zero] at hidx
        rw [varStepGrid_succ, hidx, Dynamics.timeGridNode_apply, zero_add, zero_add]
        push_cast; ring
    have hsize_eq : ∀ k : ℕ, varStepSize t T N_t t k = dt := fun k ↦ by
      cases k with
      | zero =>
        simp only [varStepSize_def, ↓reduceIte]
        have h1 := (hjbTimeStepIndex_timeGridNode (t := t) (T := T) (by norm_num) hN_pos).2
        rw [Dynamics.timeGridNode_zero] at h1
        exact h1
      | succ k' =>
        simp only [varStepSize_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rfl
    have hy_form : ∀ j : ℕ, y_disc j 0 = 0 ∧
        y_disc j 1 = ∑ i ∈ Finset.range j, dt * max 0 ((i : ℝ) * dt - a) := fun j ↦ by
      induction j with
      | zero => simp [y_disc, varStepFullRollout_zero, x]
      | succ j' ih =>
        dsimp only [y_disc]
        rw [varStepFullRollout_succ, semiImplicitFullStep_def, hsize_eq, hgrid_eq]
        have hmat : (1 - dt • L_mat)⁻¹ = 1 := by simp [L_mat]
        rw [hmat, Matrix.one_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f_nl, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide, mul_zero, add_zero, Finset.sum_range_succ]
        exact ⟨ih.1, by rw [← ih.2]⟩
    have hy_ub : ∀ j ≤ N_t, y_disc j 1 ≤ 1 / (m : ℝ) ^ 4 := fun j hj ↦ by
      rw [(hy_form j).2]
      have hsub : ∑ i ∈ Finset.range j, dt * max 0 ((i : ℝ) * dt - a) ≤
          ∑ i ∈ Finset.range N_t, dt * max 0 ((i : ℝ) * dt - a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ ↦
          mul_nonneg hdt_pos.le (le_max_left _ _)
      have hint_term : ∀ i ∈ Finset.range N_t,
          dt * max 0 ((i : ℝ) * dt - a) ≤
            ∫ τ in ((i : ℝ) * dt)..(((i + 1 : ℕ) : ℝ) * dt), max 0 (τ - a) := fun i _ ↦ by
        have hle : (i : ℝ) * dt ≤ ((i + 1 : ℕ) : ℝ) * dt := by push_cast; nlinarith
        have hmono : ∫ _ in ((i : ℝ) * dt)..(((i + 1 : ℕ) : ℝ) * dt), max 0 ((i : ℝ) * dt - a) ≤
            ∫ τ in ((i : ℝ) * dt)..(((i + 1 : ℕ) : ℝ) * dt), max 0 (τ - a) :=
          intervalIntegral.integral_mono_on hle intervalIntegrable_const
            ((continuous_const.max (continuous_id.sub continuous_const)).intervalIntegrable _ _)
            fun τ hτ ↦ max_le_max_left _ (sub_le_sub_right hτ.1 a)
        rwa [intervalIntegral.integral_const, smul_eq_mul,
          show (((i + 1 : ℕ) : ℝ) * dt - (i : ℝ) * dt) = dt by push_cast; ring] at hmono
      have hsum_int :
          ∑ i ∈ Finset.range N_t,
              ∫ τ in ((i : ℝ) * dt)..(((i + 1 : ℕ) : ℝ) * dt), max 0 (τ - a) =
            ∫ τ in (0 : ℝ)..1, max 0 (τ - a) := by
        have hsum_eq := sum_intervalIntegral_varGrid (I := fun i : ℕ ↦ (i : ℝ) * dt)
          (F := fun τ : ℝ ↦ max 0 (τ - a))
          (fun a b hab ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hdt_pos.le)
          (M := N_t) ((continuous_const.max (continuous_id.sub continuous_const)).integrableOn_Icc)
        rw [Nat.cast_zero, zero_mul, show (N_t : ℝ) * dt = 1 by
          rw [hdt_eq]; dsimp only [N_t]; push_cast; field_simp] at hsum_eq
        exact hsum_eq.symm
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ (max 0 (τ - a)) ^ 2 / 2) (f' := fun τ ↦ max 0 (τ - a)) (a := 0) (b := 1)
        (fun τ _ ↦ hasDerivAt_half_sq_posPart a τ)
        ((continuous_const.max (continuous_id.sub continuous_const)).intervalIntegrable 0 1)
      have h0 : (max 0 ((0 : ℝ) - a)) ^ 2 / 2 = 0 := by
        rw [max_eq_left (by linarith [ha_bounds.2.2, ha_bounds.2.1])]; norm_num
      have h1 : (max 0 ((1 : ℝ) - a)) ^ 2 / 2 = 1 / (m : ℝ) ^ 4 := by
        rw [max_eq_right (sub_nonneg.mpr ha_bounds.2.2.le),
          show 1 - a = Real.sqrt (2 / (m : ℝ) ^ 4) by dsimp [a]; ring,
          Real.sq_sqrt (by positivity)]; ring
      linarith [hsub, Finset.sum_le_sum hint_term, hsum_int, hftc, h0, h1]
    let K : ℕ := Nat.floor ((m : ℝ) ^ 5 * Real.sqrt (2 / (m : ℝ) ^ 4)) + 2
    have hK_le : (K : ℝ) ≤ 2 * (m : ℝ) ^ 3 := by
      have hsq : Real.sqrt (2 / (m : ℝ) ^ 4) ≤ (3 / 2 : ℝ) / (m : ℝ) ^ 2 := by
        rw [Real.sqrt_div (by norm_num),
          show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
          (by positivity)
      have hfl : (Nat.floor ((m : ℝ) ^ 5 * Real.sqrt (2 / (m : ℝ) ^ 4)) : ℝ) ≤
          (m : ℝ) ^ 5 * Real.sqrt (2 / (m : ℝ) ^ 4) :=
        Nat.floor_le (by positivity)
      have hm3 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
      have hm5 : (m : ℝ) ^ 5 * ((3 / 2 : ℝ) / (m : ℝ) ^ 2) = (3 / 2 : ℝ) * (m : ℝ) ^ 3 := by
        field_simp
      calc (K : ℝ)
          = (Nat.floor ((m : ℝ) ^ 5 * Real.sqrt (2 / (m : ℝ) ^ 4)) : ℝ) + 2 := by
              dsimp only [K]; push_cast; rfl
        _ ≤ (m : ℝ) ^ 5 * Real.sqrt (2 / (m : ℝ) ^ 4) + 2 := by linarith
        _ ≤ (m : ℝ) ^ 5 * ((3 / 2 : ℝ) / (m : ℝ) ^ 2) + 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) le_rfl
        _ = (3 / 2 : ℝ) * (m : ℝ) ^ 3 + 2 := by rw [hm5]
        _ ≤ 2 * (m : ℝ) ^ 3 := by linarith
    have hy_zero_of : ∀ j : ℕ, j + K ≤ N_t + 1 → y_disc j 1 = 0 := fun j hj ↦ by
      rw [(hy_form j).2]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < j := Finset.mem_range.mp hi
      have hi_add : i + K ≤ N_t := by omega
      have hK_gt : (m : ℝ) ^ 5 * Real.sqrt (2 / (m : ℝ) ^ 4) + 1 < (K : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ 5 * Real.sqrt (2 / (m : ℝ) ^ 4))
        dsimp only [K]; push_cast; linarith
      have hi_leR : (i : ℝ) ≤ (N_t : ℝ) - (K : ℝ) := by
        rw [← Nat.cast_sub (by omega : K ≤ N_t)]
        exact_mod_cast (by omega : i ≤ N_t - K)
      have hia : (i : ℝ) * dt < a := by
        calc (i : ℝ) * dt
            ≤ ((N_t : ℝ) - (K : ℝ)) * dt := mul_le_mul_of_nonneg_right hi_leR hdt_pos.le
          _ = 1 - (K : ℝ) / (m : ℝ) ^ 5 := by
              rw [hdt_eq]; dsimp only [N_t]; push_cast; field_simp
          _ < 1 - ((m : ℝ) ^ 5 * Real.sqrt (2 / (m : ℝ) ^ 4) + 1) / (m : ℝ) ^ 5 := by
              have hdiv := div_lt_div_of_pos_right hK_gt (by positivity : (0 : ℝ) < (m : ℝ) ^ 5)
              linarith
          _ < 1 - Real.sqrt (2 / (m : ℝ) ^ 4) := by field_simp; linarith
      rw [max_eq_left (sub_nonpos.mpr hia.le), mul_zero]
    have hcount0 : varStepCount t T N_t t = N_t := by
      have := (hjbTimeStepIndex_timeGridNode (t := t) (T := T) (by norm_num) hN_pos).1
      rw [Dynamics.timeGridNode_zero] at this
      simp only [varStepCount_def, show t < T by norm_num, ↓reduceIte, this, Nat.sub_zero]
    dsimp only [E_y]; rw [hcount0, podProjErrorSq_def]
    have hsplit_sum : ∑ j ∈ Finset.range (N_t + 1),
        ‖WithLp.toLp 2 (y_disc j - (V_Y * V_Yᵀ) *ᵥ y_disc j)‖ ^ 2 =
        ∑ j ∈ Finset.Ico (N_t + 1 - K) (N_t + 1),
          ‖WithLp.toLp 2 (y_disc j - (V_Y * V_Yᵀ) *ᵥ y_disc j)‖ ^ 2 := by
      have hsub : Finset.Ico (N_t + 1 - K) (N_t + 1) ⊆ Finset.range (N_t + 1) := fun j hj ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      rw [← Finset.sum_subset hsub]
      intro j hj hj_not
      have hj_le : j + K ≤ N_t + 1 := by
        simp only [Finset.mem_range, Finset.mem_Ico, not_and] at hj hj_not
        omega
      have hy0 := (hy_form j).1
      have hy1 := hy_zero_of j hj_le
      have hyj0 : y_disc j = 0 := by ext r; fin_cases r <;> assumption
      simp [hyj0, Matrix.mulVec_zero]
    rw [hsplit_sum]
    have hterm_le : ∀ j ∈ Finset.Ico (N_t + 1 - K) (N_t + 1),
        ‖WithLp.toLp 2 (y_disc j - (V_Y * V_Yᵀ) *ᵥ y_disc j)‖ ^ 2 ≤ (1 / (m : ℝ) ^ 4) ^ 2 := by
      intro j hj
      have hj_le : j ≤ N_t := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
      have hnorm_eq : ‖WithLp.toLp 2 (y_disc j - (V_Y * V_Yᵀ) *ᵥ y_disc j)‖ ^ 2 =
          (y_disc j 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [V_Y, (hy_form j).1, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hnorm_eq]
      have hy_nn : 0 ≤ y_disc j 1 := by
        rw [(hy_form j).2]; exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg hdt_pos.le (le_max_left _ _)
      exact sq_le_sq' (by linarith [hy_ub j hj_le]) (hy_ub j hj_le)
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard_le : ((N_t + 1 - (N_t + 1 - K) : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (by omega : N_t + 1 - (N_t + 1 - K) ≤ K)
    calc ((N_t + 1 - (N_t + 1 - K) : ℕ) : ℝ) * (1 / (m : ℝ) ^ 4) ^ 2
        ≤ (K : ℝ) * (1 / (m : ℝ) ^ 4) ^ 2 := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (2 * (m : ℝ) ^ 3) * (1 / (m : ℝ) ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 2 / (m : ℝ) ^ 5 := by field_simp
  have hmu_red : Dynamics.timeGridStep t T N_t * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1 := by
    rw [show V_Yᵀ * L_mat * V_Y = 0 by simp [L_mat], Matrix.lpLogNorm_zero, mul_zero]
    exact zero_lt_one
  refine ⟨hVY, hVF, hbdd, hEf0, hEy_le, hmu_red, ?_, hp_inj, hsel_unit, hbv_inf⟩
  rw [hval, hred0, sub_zero, abs_of_pos (by positivity), hEf0, add_zero,
    Dynamics.timeGridStep_apply, show T - t = 1 by norm_num]
  have hsum_le : (1 : ℝ) / (N_t : ℝ) + E_y ≤ 3 / (m : ℝ) ^ 5 := by
    have hdt' : (1 : ℝ) / (N_t : ℝ) = 1 / (m : ℝ) ^ 5 := by dsimp only [N_t]; push_cast; rfl
    have h3 : (3 : ℝ) / (m : ℝ) ^ 5 = 1 / (m : ℝ) ^ 5 + 2 / (m : ℝ) ^ 5 := by ring
    linarith
  have hdt_nn : 0 ≤ (1 : ℝ) / (N_t : ℝ) + E_y := by
    have : 0 ≤ E_y := by dsimp [E_y]; rw [podProjErrorSq_def]; positivity
    positivity
  calc C * (1 / (N_t : ℝ) + E_y)
      ≤ max C 0 * (1 / (N_t : ℝ) + E_y) := mul_le_mul_of_nonneg_right (le_max_left _ _) hdt_nn
    _ ≤ max C 0 * (3 / (m : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hsum_le (le_max_right _ _)
    _ = (3 * max C 0) / (m : ℝ) ^ 5 := by ring
    _ < (m : ℝ) / (m : ℝ) ^ 5 := div_lt_div_of_pos_right hm_gt (by positivity)
    _ = 1 / (m : ℝ) ^ 4 := by field_simp

/-- Counterexample to pairing the explicit-Euler HJB `\eqref{HJBt4}` (`redContExplicitHJB`) with
the semi-implicit stability condition `Δt * μ₂(V_Yᵀ L V_Y) < 1`: at `t = 0`, `T = 1`, `N_t = 1`,
`L_mat = -10 • 1`, `E_y = E_f = 0`, we have `Δt * μ₂(V_Yᵀ L V_Y) = -10 < 1` and
`redContSemiImplicitHJB = 1 / 11` close to `v = exp (-10)`, whereas `redContExplicitHJB = -9`. -/
theorem theorem1_explicit_vs_semiImplicit_counterexample :
    let L_mat : Matrix (Fin 1) (Fin 1) ℝ := -((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let V_Y : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P_deim : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f_nl : (Fin 1 → ℝ) → ℝ → ℝ → (Fin 1 → ℝ) := fun _ _ _ _ ↦ 0
    let L : (Fin 1 → ℝ) → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : (Fin 1 → ℝ) → ℝ := fun z ↦ max (-10) (min 10 (z 0))
    let U_fin : Finset ℝ := {0}
    let U : Set ℝ := {0}
    let hU : U_fin.Nonempty := ⟨0, by simp [U_fin]⟩
    let x : Fin 1 → ℝ := fun _ ↦ 1
    Dynamics.timeGridStep 0 1 1 * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1 ∧
      redContExplicitHJB 0 1 1 L_mat V_Y P_deim f_nl L g U_fin hU (V_Yᵀ *ᵥ x) 0 = -9 ∧
      redContSemiImplicitHJB 0 1 1 L_mat V_Y P_deim f_nl L g U_fin hU (V_Yᵀ *ᵥ x) 0 = 1 / 11 ∧
      valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0 =
        Real.exp (-10) ∧
      9 < |valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0 -
        redContExplicitHJB 0 1 1 L_mat V_Y P_deim f_nl L g U_fin hU (V_Yᵀ *ᵥ x) 0| := by
  intro L_mat V_Y P_deim f_nl L g U_fin U hU x
  have hmu_eq : Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) = -10 := by
    rw [show V_Yᵀ * L_mat * V_Y = -Matrix.diagonal (fun _ : Fin 1 ↦ (10 : ℝ)) from by
      ext i j; fin_cases i; fin_cases j; simp [V_Y, L_mat], Matrix.lpLogNorm_neg_diagonal]
    simp
  have hmu : Dynamics.timeGridStep 0 1 1 * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1 := by
    rw [Dynamics.timeGridStep_apply, hmu_eq]; norm_num
  have hidx0 : hjbTimeStepIndex 0 1 1 0 = 0 := by
    have h0 := (hjbTimeStepIndex_timeGridNode (t := 0) (T := 1) (N_t := 1) (k := 0)
      zero_lt_one one_pos).1
    rwa [Dynamics.timeGridNode_zero] at h0
  have hh0 : hjbFirstStep 0 1 1 0 = 1 := by
    have := (hjbTimeStepIndex_timeGridNode (t := 0) (T := 1) (N_t := 1) (k := 0) zero_lt_one
      one_pos).2
    rw [Dynamics.timeGridNode_zero, Dynamics.timeGridStep_apply] at this; linarith
  have hexpl : redContExplicitHJB 0 1 1 L_mat V_Y P_deim f_nl L g U_fin hU (V_Yᵀ *ᵥ x) 0 = -9 := by
    simp only [redContExplicitHJB_def, fullContExplicitHJB_def, show (0 : ℝ) < 1 by norm_num,
      ↓reduceIte, hidx0, hh0, zero_add, discreteHJB_of_ge _ _ _ _ _ _ _ _ le_rfl, U_fin,
      Finset.inf'_singleton]
    have hstep : (V_Yᵀ *ᵥ x) + (1 : ℝ) •
        ((V_Yᵀ * L_mat * V_Y) *ᵥ (V_Yᵀ *ᵥ x) +
          (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ (V_Yᵀ *ᵥ x)) 0 0) =
        fun _ ↦ -9 := by
      ext i; fin_cases i; simp [V_Y, L_mat, P_deim, f_nl, x, Matrix.mulVec, dotProduct]; norm_num
    simp only [eulerStep_apply, hstep, L, mul_zero, add_zero]
    norm_num [g, V_Y, Matrix.mulVec]
  have hsemi : redContSemiImplicitHJB 0 1 1 L_mat V_Y P_deim f_nl L g U_fin hU
      (V_Yᵀ *ᵥ x) 0 = 1 / 11 := by
    simp only [redContSemiImplicitHJB_def, show (0 : ℝ) < 1 by norm_num, ↓reduceIte, hidx0, hh0,
      zero_add, discreteHJB_of_ge _ _ _ _ _ _ _ _ le_rfl, U_fin, Finset.inf'_singleton]
    have hmat : 1 - (1 : ℝ) • (V_Yᵀ * L_mat * V_Y) = (11 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [V_Y, L_mat]; norm_num
    have hinv : (1 - (1 : ℝ) • (V_Yᵀ * L_mat * V_Y))⁻¹ =
        (1 / 11 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hmat]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp
    have hstep : semiImplicitRedStep 1 L_mat V_Y P_deim f_nl 0 (V_Yᵀ *ᵥ x) 0 =
        fun _ ↦ 1 / 11 := by
      rw [semiImplicitRedStep_def, hinv]; ext i; fin_cases i
      simp [V_Y, f_nl, x, Matrix.mulVec, dotProduct]
    rw [hstep]; simp only [L, mul_zero, add_zero]
    norm_num [g, V_Y, Matrix.mulVec]
  have hval : valueFunction (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
      (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0 =
      Real.exp (-10) := by
    let y_ex : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ WithLp.toLp 2 fun _ ↦ Real.exp (-10 * τ)
    have hy_traj : ∀ u ∈ admissibleControls 0 1 U,
        IsStateTrajectoryOn (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          0 1 (WithLp.toLp 2 x) u y_ex := by
      intro u _
      refine isStateTrajectoryOn_iff.mpr ⟨zero_le_one, ?_, ?_, ?_⟩
      · exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      · exact Continuous.integrableOn_Icc ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by
          simp only [L_mat, f_nl, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_zero]
          exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).neg))
      · intro r hr
        have hderiv : ∀ τ : ℝ,
            HasDerivAt (fun s ↦ Real.exp (-10 * s)) (-10 * Real.exp (-10 * τ)) τ := fun τ ↦ by
          have h := (Real.hasDerivAt_exp (-10 * τ)).comp τ ((hasDerivAt_id τ).const_mul (-10))
          simpa [Function.comp_def, mul_comm] using h
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
          (fun τ _ ↦ hderiv τ)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 r)
        rw [mul_zero, Real.exp_zero] at hftc
        ext i; fin_cases i
        change (y_ex r).ofLp 0 =
          (WithLp.toLp 2 x + ∫ τ in (0 : ℝ)..r,
            WithLp.toLp 2 (L_mat *ᵥ (y_ex τ).ofLp + f_nl (y_ex τ).ofLp (u τ) τ)).ofLp 0
        have h_ii : IntervalIntegrable (fun τ ↦ WithLp.toLp 2
            (L_mat *ᵥ (y_ex τ).ofLp + f_nl (y_ex τ).ofLp (u τ) τ)) volume 0 r :=
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by
            simp only [L_mat, f_nl, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_zero]
            exact (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).neg)).intervalIntegrable 0 r
        have hcomp : ∫ τ in (0 : ℝ)..r,
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (WithLp.toLp 2
              (L_mat *ᵥ (y_ex τ).ofLp + f_nl (y_ex τ).ofLp (u τ) τ)) =
            ∫ τ in (0 : ℝ)..r, (-10 * Real.exp (-10 * τ)) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            simp [y_ex, L_mat, f_nl, Matrix.mulVec, dotProduct]
        rw [show (WithLp.toLp 2 x + ∫ τ in (0 : ℝ)..r, _).ofLp 0 = x 0 +
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (∫ τ in (0 : ℝ)..r, _) from rfl,
          ← ContinuousLinearMap.intervalIntegral_comp_comm _ h_ii, hcomp, hftc]
        simp [y_ex, x]
    have hcost_eq : ∀ J ∈ achievableCosts
        (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
        (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0,
        J = Real.exp (-10) := by
      rintro J hJ
      obtain ⟨u, hu, y, hy, _, rfl⟩ := mem_achievableCosts_iff.mp hJ
      obtain ⟨_, _, huniq, _⟩ := semilinear_trajectory_wellPosed (t := 0) (s := 0) (T := 1)
        (M_L := 0) (L_L := 0) zero_le_one le_rfl L_mat f_nl L U le_rfl le_rfl le_rfl
        (fun _ _ _ _ ↦ by simp [f_nl]; rfl) (fun _ _ _ _ _ _ ↦ by simp [f_nl])
        (fun _ _ _ _ _ ↦ by simp [L]) (fun _ _ _ _ _ _ ↦ by simp [L])
        (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) (WithLp.toLp 2 x) hu
      have hy_eq := (huniq y hy (right_mem_Icc.mpr zero_le_one)).trans
        (huniq y_ex (hy_traj u hu) (right_mem_Icc.mpr zero_le_one)).symm
      have hexp_pos : 0 < Real.exp (-10) := Real.exp_pos _
      have hexp_lt : Real.exp (-10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      simp only [costFunctional_apply, L, intervalIntegral.integral_zero, zero_add, hy_eq, g, y_ex]
      simp [max_eq_right (by linarith : (-10 : ℝ) ≤ Real.exp (-10)),
        min_eq_right (by linarith : Real.exp (-10) ≤ 10)]
    have hu0 : (fun _ : ℝ ↦ (0 : ℝ)) ∈ admissibleControls 0 1 U :=
      mem_admissibleControls_iff.mpr ⟨measurable_const, fun _ _ ↦ by simp [U]⟩
    have hmem0 : costFunctional (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) 0 1 y_ex
        (fun _ ↦ 0) ∈ achievableCosts
          (fun z v τ ↦ WithLp.toLp 2 (L_mat *ᵥ z.ofLp + f_nl z.ofLp v τ))
          (fun z v τ ↦ L z.ofLp v τ) (fun z ↦ g z.ofLp) U 1 (WithLp.toLp 2 x) 0 :=
      mem_achievableCosts_iff.mpr ⟨fun _ ↦ 0, hu0, y_ex, hy_traj _ hu0, integrableOn_zero, rfl⟩
    rw [valueFunction_def]
    exact le_antisymm
      ((csInf_le ⟨Real.exp (-10), fun J hJ ↦ (hcost_eq J hJ).ge⟩ hmem0).trans
        (hcost_eq _ hmem0).le)
      (le_csInf ⟨_, hmem0⟩ fun J hJ ↦ (hcost_eq J hJ).ge)
  refine ⟨hmu, hexpl, hsemi, hval, ?_⟩
  rw [hval, hexpl]
  have hexp_pos : 0 < Real.exp (-10) := Real.exp_pos _
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end Theorem1ErrataCounterexamples

end Papers.arxiv_2305_08803
