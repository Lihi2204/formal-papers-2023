module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Paulin Fuente, Carlos Manuel López
   Arellano, Jaime Manuel Cabrera, "Singular Lagrangians and the Faddeev-Jackiw Formalism in
   Classical Mechanics", arXiv:2311.09407 (v1), https://arxiv.org/abs/2311.09407, DOI:
   https://doi.org/10.1007/s10773-024-05626-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.ConstraintReduction
import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Variational
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Brown's Gauge System: Constraints and First-Extended Symplectic Matrix

Formalization under standard Lean axioms of the first half of Section 3 (Gauge system,
`\label{34}`–`\label{42}`) of Jorge Paulin Fuente, Carlos Manuel López Arellano, and
Jaime Manuel Cabrera, *Singular Lagrangians and the Faddeev-Jackiw Formalism in Classical
Mechanics* (`Main.tex`, `arXiv:2311.09407v1`).

## Main declarations

- **Second-order singular Lagrangian**: `gaugeSystemLagrangian`,
  `lagrangianMomentum_gaugeSystemLagrangian`, `lagrangianMomentum_gaugeSystemLagrangian_zero`,
  `lagrangianMomentum_gaugeSystemLagrangian_one_eq_sub`, `gaugeSystemVelocityHessian`,
  `velocityHessianMatrix_gaugeSystemLagrangian`, `det_gaugeSystemVelocityHessian`,
  `rank_gaugeSystemVelocityHessian`, `isSingularLagrangian_gaugeSystemLagrangian`.
- **First-order Faddeev–Jackiw linearization (`\label{35}`–`\label{36}`)**:
  `gaugeSystemOneForm0`, `gaugeSystemPotential0`, `partialDeriv_gaugeSystemPotential0`,
  `faddeevJackiwLagrangian_gaugeSystem0`,
  `partialDeriv_p3_faddeevJackiwLagrangian_gaugeSystem0_eq_zero_iff`,
  `partialDeriv_p4_faddeevJackiwLagrangian_gaugeSystem0_eq_zero_iff`,
  `faddeevJackiwLagrangian_gaugeSystem0_recover`.
- **Initial $6 \times 6$ symplectic matrix, zero modes, and constraints
  (`\label{37}`–`\label{38}`)**:
  `gaugeSystemSymplectic0`, `faddeevJackiwMatrix_gaugeSystemOneForm0`,
  `det_gaugeSystemSymplectic0`, `gaugeSystemZeroMode0_1`, `gaugeSystemZeroMode0_2`,
  `linearIndependent_gaugeSystemZeroModes0`, `mulVec_gaugeSystemSymplectic0_eq_zero_iff`,
  `rank_gaugeSystemSymplectic0`, `gaugeSystemConstraint1`, `gaugeSystemConstraint2`,
  `gaugeSystemConstraintVec`, `partialDeriv_gaugeSystemConstraintVec`,
  `zeroModeConstraint_gaugeSystem0_1`, `zeroModeConstraint_gaugeSystem0_2`,
  `gaugeSystemConstraints_eq_zero_iff`, `gaugeSystemConstraints_eq_zero_of_mulVec_eq_grad`.
- **Liao–Huang $8 \times 6$ consistency matrix**: `gaugeSystemLiaoHuangMatrix`,
  `liaoHuangMatrix_gaugeSystem0`, `gaugeSystemLiaoHuangMode1`, `gaugeSystemLiaoHuangMode2`,
  `gaugeSystemLiaoHuangMode3`, `linearIndependent_gaugeSystemLiaoHuangModes`,
  `transpose_mulVec_gaugeSystemLiaoHuangMatrix_eq_zero_iff`, `rank_gaugeSystemLiaoHuangMatrix`,
  `dotProduct_gaugeSystemLiaoHuangMode1_liaoHuangVec`,
  `dotProduct_liaoHuangVec_eq_zero_of_constraints`.
- **First-extended 8D system and `\label{42}` discrepancy (`\label{40}`–`\label{42}`)**:
  `gaugeSystemOneForm1`, `gaugeSystemPotential1`, `partialDeriv_gaugeSystemPotential1`,
  `faddeevJackiwLagrangian_gaugeSystem1`, `gaugeSystemPotential1_eq_bnwLift`,
  `gaugeSystemSymplectic1`, `faddeevJackiwMatrix_gaugeSystemOneForm1`,
  `det_gaugeSystemSymplectic1`, `rank_gaugeSystemSymplectic1`, `gaugeSystemPaperEq42Matrix`,
  `faddeevJackiwMatrix_gaugeSystemOneForm1_ne_paperEq42`,
  `transpose_gaugeSystemPaperEq42Matrix_ne_neg`,
  `transpose_gaugeSystemPaperEq42Matrix_mulVec_gaugeMode1_ne_zero`.

## Source correspondence

From `Main.tex` (`arXiv:2311.09407v1`, Section 3, lines 394–483):
`\label{34}` (`gaugeSystemLagrangian`, `isSingularLagrangian_gaugeSystemLagrangian`);
`\label{35}`–`\label{36}` (`gaugeSystemOneForm0`, `gaugeSystemPotential0`,
`faddeevJackiwLagrangian_gaugeSystem0_recover`); `\label{37}`–`\label{38}`
(`gaugeSystemSymplectic0`, `gaugeSystemZeroMode0_1`, `gaugeSystemZeroMode0_2`,
`gaugeSystemConstraint1`, `gaugeSystemConstraint2`); `\label{39}` (`gaugeSystemLiaoHuangMatrix`,
`gaugeSystemLiaoHuangMode1`, `gaugeSystemLiaoHuangMode2`, `gaugeSystemLiaoHuangMode3`);
`\label{40}`–`\label{42}` (`gaugeSystemOneForm1`, `gaugeSystemPotential1`,
`gaugeSystemSymplectic1`).

## Formalization Notes

In `\label{42}` (`Main.tex` line 478), row $\lambda^2$ column $p_3$ (0-based entry `(7, 4)`) of
the iterated $8 \times 8$ symplectic matrix $f^{(1)}$ is printed as `0` instead of
$-\partial \Omega_2^{(0)} / \partial p_3 = -1$ (whereas the subsequent $10 \times 10$ matrix
$f^{(2)}$ in `\label{46}` at `Main.tex` line 513 prints `-1` at the same position). As proved in
`faddeevJackiwMatrix_gaugeSystemOneForm1_ne_paperEq42`,
`transpose_gaugeSystemPaperEq42Matrix_ne_neg`, and
`transpose_gaugeSystemPaperEq42Matrix_mulVec_gaugeMode1_ne_zero`, the displayed matrix in
`\label{42}` is not skew-symmetric and fails to annihilate the paper's left gauge mode
$(v^{(1)}_1)^T = (0, 0, 2, 0, 0, 0, 1, -2)$ from `\label{52}`.
-/

public section

namespace Papers.arxiv_2311_09407

open Dynamics PaperLib.Dynamics
open scoped Matrix

private lemma gs_diff_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
  differentiableAt_apply (𝕜 := ℝ) j x

private lemma gs_pd_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [partialDeriv_coord_self]; simp
  · rw [partialDeriv_coord_of_ne hij]; simp [hij]

private lemma gs_pd_sq {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i f x := by
  rw [show (fun y ↦ f y ^ 2) = fun y ↦ f y * f y from funext fun y ↦ sq (f y),
    partialDeriv_mul i hf hf]; ring

private lemma gs_fin2_cases (α : Fin 2) : α = 0 ∨ α = 1 := by
  fin_cases α <;> decide

private lemma gs_fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma gs_fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> decide

private lemma gs_fin8_add_cases (K : Fin (6 + 2)) :
    (∃ i : Fin 6, K = Fin.castAdd 2 i) ∨ (∃ α : Fin 2, K = Fin.natAdd 6 α) := by
  fin_cases K
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inl ⟨5, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

private lemma gs_sum_fin6 (f : Fin 6 → ℝ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_six]

private lemma gs_sum_fin8 (f : Fin (6 + 2) → ℝ) :
    ∑ K : Fin (6 + 2), f K = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Fin.sum_univ_add, Fin.sum_univ_six, Fin.sum_univ_two]
  change (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) + (f 6 + f 7) = _
  ring

private lemma gs_rank_eq_of_ker_basis {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin k → Fin n → ℝ) (hb : LinearIndependent ℝ b)
    (hker : ∀ v : Fin n → ℝ, M.mulVec v = 0 ↔ ∃ c : Fin k → ℝ, v = ∑ α : Fin k, c α • b α) :
    M.rank = n - k := by
  have hmem : ∀ c : Fin k → ℝ, ∑ α : Fin k, c α • b α ∈ LinearMap.ker M.mulVecLin := fun c ↦
    LinearMap.mem_ker.mpr ((hker _).mpr ⟨c, rfl⟩)
  let φ : (Fin k → ℝ) →ₗ[ℝ] LinearMap.ker M.mulVecLin :=
    { toFun := fun c ↦ ⟨∑ α : Fin k, c α • b α, hmem c⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun r c ↦ Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have hsub : ∑ α : Fin k, (c₁ - c₂) α • b α = 0 := by
        have hv : ∑ α : Fin k, c₁ α • b α = ∑ α : Fin k, c₂ α • b α := congrArg Subtype.val h
        calc ∑ α : Fin k, (c₁ - c₂) α • b α
            = ∑ α : Fin k, c₁ α • b α - ∑ α : Fin k, c₂ α • b α := by
              simp [sub_smul, Finset.sum_sub_distrib]
          _ = 0 := sub_eq_zero.mpr hv
      ext α
      exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hb) (c₁ - c₂) hsub α)
    · rcases (hker v).mp (LinearMap.mem_ker.mp hv) with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
  have hfinrank_ker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = k := by
    calc Module.finrank ℝ (LinearMap.ker M.mulVecLin)
        = Module.finrank ℝ (Fin k → ℝ) := (LinearEquiv.ofBijective φ hbij).symm.finrank_eq
      _ = k := Module.finrank_fin_fun ℝ
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, hfinrank_ker] at hdim
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) = n - k
  omega

/-! ### 1. Brown's second-order singular gauge Lagrangian -/

section SecondOrder

/-- Brown's singular second-order gauge Lagrangian on `(Fin 4 → ℝ) × (Fin 4 → ℝ)`. -/
noncomputable def gaugeSystemLagrangian (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  1 / 2 * ((x.1 0 + x.2 1 + x.2 2) ^ 2 + (x.2 3 - x.2 1) ^ 2 +
    (x.1 0 + 2 * x.1 1) * (x.1 0 + 2 * x.1 3))

theorem gaugeSystemLagrangian_def (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    gaugeSystemLagrangian x = 1 / 2 * ((x.1 0 + x.2 1 + x.2 2) ^ 2 + (x.2 3 - x.2 1) ^ 2 +
      (x.1 0 + 2 * x.1 1) * (x.1 0 + 2 * x.1 3)) := (rfl)

@[simp, grind =] theorem gaugeSystemLagrangian_mk (q v : Fin 4 → ℝ) :
    gaugeSystemLagrangian (q, v) = 1 / 2 * ((q 0 + v 1 + v 2) ^ 2 + (v 3 - v 1) ^ 2 +
      (q 0 + 2 * q 1) * (q 0 + 2 * q 3)) := (rfl)

/-- Conjugate momentum vector $p = \partial L / \partial \dot{q}$ of `gaugeSystemLagrangian`. -/
theorem lagrangianMomentum_gaugeSystemLagrangian (q v : Fin 4 → ℝ) :
    lagrangianMomentum gaugeSystemLagrangian q v =
      ![0, q 0 + 2 * v 1 + v 2 - v 3, q 0 + v 1 + v 2, v 3 - v 1] := by
  ext j; rw [lagrangianMomentum_apply]
  let c : ℝ := (q 0 + 2 * q 1) * (q 0 + 2 * q 3)
  have hf₁ : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ q 0 + u 1 + u 2) v :=
    ((differentiableAt_const (q 0)).fun_add (gs_diff_coord 1 v)).fun_add (gs_diff_coord 2 v)
  have hf₂ : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 3 - u 1) v :=
    (gs_diff_coord 3 v).fun_sub (gs_diff_coord 1 v)
  have hsq₁ : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ (q 0 + u 1 + u 2) ^ 2) v := by
    rw [show (fun u : Fin 4 → ℝ ↦ (q 0 + u 1 + u 2) ^ 2) = fun u ↦ (q 0 + u 1 + u 2) *
      (q 0 + u 1 + u 2) from funext fun u ↦ sq _]; exact hf₁.fun_mul hf₁
  have hsq₂ : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ (u 3 - u 1) ^ 2) v := by
    rw [show (fun u : Fin 4 → ℝ ↦ (u 3 - u 1) ^ 2) = fun u ↦ (u 3 - u 1) * (u 3 - u 1) from
      funext fun u ↦ sq _]; exact hf₂.fun_mul hf₂
  rw [show (fun u : Fin 4 → ℝ ↦ gaugeSystemLagrangian (q, u)) =
      fun u ↦ (1 / 2 : ℝ) * (((q 0 + u 1 + u 2) ^ 2 + (u 3 - u 1) ^ 2) + c) from
      funext fun u ↦ gaugeSystemLagrangian_mk q u,
    partialDeriv_const_mul,
    partialDeriv_add j (hsq₁.fun_add hsq₂) (differentiableAt_const c),
    partialDeriv_const, add_zero, partialDeriv_add j hsq₁ hsq₂,
    gs_pd_sq j hf₁, gs_pd_sq j hf₂,
    partialDeriv_add j ((differentiableAt_const (q 0)).fun_add (gs_diff_coord 1 v))
      (gs_diff_coord 2 v),
    partialDeriv_add j (differentiableAt_const (q 0)) (gs_diff_coord 1 v),
    partialDeriv_sub j (gs_diff_coord 3 v) (gs_diff_coord 1 v),
    partialDeriv_const, gs_pd_coord j 1 v, gs_pd_coord j 2 v, gs_pd_coord j 3 v]
  rcases gs_fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num <;> ring

/-- Primary momentum constraint $p_1 = 0$ of `gaugeSystemLagrangian`. -/
theorem lagrangianMomentum_gaugeSystemLagrangian_zero (q v : Fin 4 → ℝ) :
    lagrangianMomentum gaugeSystemLagrangian q v 0 = 0 := by
  rw [lagrangianMomentum_gaugeSystemLagrangian]; rfl

/-- Primary momentum relation $p_2 = p_3 - p_4$ of `gaugeSystemLagrangian`. -/
theorem lagrangianMomentum_gaugeSystemLagrangian_one_eq_sub (q v : Fin 4 → ℝ) :
    lagrangianMomentum gaugeSystemLagrangian q v 1 =
      lagrangianMomentum gaugeSystemLagrangian q v 2 -
        lagrangianMomentum gaugeSystemLagrangian q v 3 := by
  rw [lagrangianMomentum_gaugeSystemLagrangian]; norm_num; ring

/-- Constant $4 \times 4$ velocity Hessian matrix of `gaugeSystemLagrangian`. -/
def gaugeSystemVelocityHessian : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 0], ![0, 2, 1, -1], ![0, 1, 1, 0], ![0, -1, 0, 1]]

theorem gaugeSystemVelocityHessian_def : gaugeSystemVelocityHessian =
    Matrix.of ![![0, 0, 0, 0], ![0, 2, 1, -1], ![0, 1, 1, 0], ![0, -1, 0, 1]] := (rfl)

@[simp, grind =] theorem gaugeSystemVelocityHessian_apply (i j : Fin 4) :
    gaugeSystemVelocityHessian i j =
      (![![0, 0, 0, 0], ![0, 2, 1, -1], ![0, 1, 1, 0], ![0, -1, 0, 1]] :
        Fin 4 → Fin 4 → ℝ) i j := (rfl)

/-- The velocity Hessian of `gaugeSystemLagrangian` equals `gaugeSystemVelocityHessian`
everywhere. -/
theorem velocityHessianMatrix_gaugeSystemLagrangian (q v : Fin 4 → ℝ) :
    velocityHessianMatrix gaugeSystemLagrangian q v = gaugeSystemVelocityHessian := by
  ext i j
  rw [velocityHessianMatrix_apply, show (fun u : Fin 4 → ℝ ↦
      partialDeriv j (fun w ↦ gaugeSystemLagrangian (q, w)) u) =
      fun u ↦ lagrangianMomentum gaugeSystemLagrangian q u j from
      funext fun u ↦ (lagrangianMomentum_apply _ q u j).symm]
  rcases gs_fin4_cases j with rfl | rfl | rfl | rfl
  · rw [show (fun u : Fin 4 → ℝ ↦ lagrangianMomentum gaugeSystemLagrangian q u 0) = fun _ ↦ 0 from
      funext fun u ↦ lagrangianMomentum_gaugeSystemLagrangian_zero q u, partialDeriv_const]
    rcases gs_fin4_cases i with rfl | rfl | rfl | rfl <;> rfl
  · have hd1 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ (2 : ℝ) * u 1) v :=
      (gs_diff_coord 1 v).const_mul 2
    rw [show (fun u : Fin 4 → ℝ ↦ lagrangianMomentum gaugeSystemLagrangian q u 1) =
        fun u ↦ ((q 0 + (2 : ℝ) * u 1) + u 2) - u 3 from funext fun u ↦ by
        rw [lagrangianMomentum_gaugeSystemLagrangian]; norm_num,
      partialDeriv_sub i (((differentiableAt_const (q 0)).fun_add hd1).fun_add (gs_diff_coord 2 v))
        (gs_diff_coord 3 v),
      partialDeriv_add i ((differentiableAt_const (q 0)).fun_add hd1) (gs_diff_coord 2 v),
      partialDeriv_add i (differentiableAt_const (q 0)) hd1,
      partialDeriv_const, partialDeriv_const_mul,
      gs_pd_coord i 1 v, gs_pd_coord i 2 v, gs_pd_coord i 3 v]
    rcases gs_fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (fun u : Fin 4 → ℝ ↦ lagrangianMomentum gaugeSystemLagrangian q u 2) =
        fun u ↦ (q 0 + u 1) + u 2 from funext fun u ↦ by
        rw [lagrangianMomentum_gaugeSystemLagrangian]; norm_num,
      partialDeriv_add i ((differentiableAt_const (q 0)).fun_add (gs_diff_coord 1 v))
        (gs_diff_coord 2 v),
      partialDeriv_add i (differentiableAt_const (q 0)) (gs_diff_coord 1 v),
      partialDeriv_const, gs_pd_coord i 1 v, gs_pd_coord i 2 v]
    rcases gs_fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num
  · rw [show (fun u : Fin 4 → ℝ ↦ lagrangianMomentum gaugeSystemLagrangian q u 3) =
        fun u ↦ u 3 - u 1 from funext fun u ↦ by
        rw [lagrangianMomentum_gaugeSystemLagrangian]; rfl,
      partialDeriv_sub i (gs_diff_coord 3 v) (gs_diff_coord 1 v),
      gs_pd_coord i 3 v, gs_pd_coord i 1 v]
    rcases gs_fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num

/-- `gaugeSystemVelocityHessian` has vanishing determinant. -/
theorem det_gaugeSystemVelocityHessian : gaugeSystemVelocityHessian.det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
    rcases gs_fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- `gaugeSystemVelocityHessian` has rank `2`. -/
theorem rank_gaugeSystemVelocityHessian : gaugeSystemVelocityHessian.rank = 2 := by
  let b : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, -1, 1]]
  have hb : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, b, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    fin_cases i <;> simp <;> linarith
  refine gs_rank_eq_of_ker_basis gaugeSystemVelocityHessian b hb fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
  · have h2 := congrFun hv 2; have h3 := congrFun hv 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, gaugeSystemVelocityHessian_apply,
      Fin.isValue, Pi.zero_apply] at h2 h3
    norm_num at h2 h3
    refine ⟨![v 0, v 1], ?_⟩
    ext j
    simp only [Fin.sum_univ_two, b, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases gs_fin4_cases j with rfl | rfl | rfl | rfl <;>
      first | (norm_num; done) | (norm_num; linarith)
  · rintro ⟨c, rfl⟩; ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, b,
      gaugeSystemVelocityHessian_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.isValue]
    rcases gs_fin4_cases i with rfl | rfl | rfl | rfl <;>
      first | (norm_num; done) | (norm_num; ring)

/-- The velocity Hessian determinant of `gaugeSystemLagrangian` vanishes at every `(q, v)`. -/
theorem det_velocityHessianMatrix_gaugeSystemLagrangian (q v : Fin 4 → ℝ) :
    (velocityHessianMatrix gaugeSystemLagrangian q v).det = 0 := by
  rw [velocityHessianMatrix_gaugeSystemLagrangian, det_gaugeSystemVelocityHessian]

/-- The velocity Hessian of `gaugeSystemLagrangian` has rank `2` at every `(q, v)`. -/
theorem rank_velocityHessianMatrix_gaugeSystemLagrangian (q v : Fin 4 → ℝ) :
    (velocityHessianMatrix gaugeSystemLagrangian q v).rank = 2 := by
  rw [velocityHessianMatrix_gaugeSystemLagrangian, rank_gaugeSystemVelocityHessian]

/-- Brown's gauge Lagrangian is singular throughout tangent space. -/
theorem isSingularLagrangian_gaugeSystemLagrangian :
    IsSingularLagrangian gaugeSystemLagrangian :=
  isSingularLagrangian_iff.mpr det_velocityHessianMatrix_gaugeSystemLagrangian

end SecondOrder

/-! ### 2. First-order Faddeev–Jackiw linearization and Legendre recovery -/

section FirstOrderLinearization

/-- Initial canonical one-form $a^{(0)}(\xi) = (0, p_3 - p_4, p_3, p_4, 0, 0)$ on `Fin 6 → ℝ`
with coordinates `(q₁, q₂, q₃, q₄, p₃, p₄)`. -/
def gaugeSystemOneForm0 (ξ : Fin 6 → ℝ) : Fin 6 → ℝ := ![0, ξ 4 - ξ 5, ξ 4, ξ 5, 0, 0]

theorem gaugeSystemOneForm0_def (ξ : Fin 6 → ℝ) :
    gaugeSystemOneForm0 ξ = ![0, ξ 4 - ξ 5, ξ 4, ξ 5, 0, 0] := (rfl)

@[simp, grind =] theorem gaugeSystemOneForm0_apply (ξ : Fin 6 → ℝ) (i : Fin 6) :
    gaugeSystemOneForm0 ξ i = (![0, ξ 4 - ξ 5, ξ 4, ξ 5, 0, 0] : Fin 6 → ℝ) i := (rfl)

/-- `gaugeSystemOneForm0` is differentiable everywhere on `Fin 6 → ℝ`. -/
theorem differentiable_gaugeSystemOneForm0 : Differentiable ℝ gaugeSystemOneForm0 := by
  rw [differentiable_pi]; intro i x
  rcases gs_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact differentiableAt_const 0
  · exact (gs_diff_coord 4 x).fun_sub (gs_diff_coord 5 x)
  · exact gs_diff_coord 4 x
  · exact gs_diff_coord 5 x
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0

/-- Initial symplectic potential $V^{(0)}(\xi)$ on `Fin 6 → ℝ`. -/
noncomputable def gaugeSystemPotential0 (ξ : Fin 6 → ℝ) : ℝ :=
  1 / 2 * (ξ 4 ^ 2 + ξ 5 ^ 2 - 2 * ξ 4 * ξ 0 - (ξ 0 + 2 * ξ 1) * (ξ 0 + 2 * ξ 3))

theorem gaugeSystemPotential0_def (ξ : Fin 6 → ℝ) : gaugeSystemPotential0 ξ =
    1 / 2 * (ξ 4 ^ 2 + ξ 5 ^ 2 - 2 * ξ 4 * ξ 0 - (ξ 0 + 2 * ξ 1) * (ξ 0 + 2 * ξ 3)) := (rfl)

@[simp, grind =] theorem gaugeSystemPotential0_apply (ξ : Fin 6 → ℝ) : gaugeSystemPotential0 ξ =
    1 / 2 * (ξ 4 ^ 2 + ξ 5 ^ 2 - 2 * ξ 4 * ξ 0 - (ξ 0 + 2 * ξ 1) * (ξ 0 + 2 * ξ 3)) := (rfl)

/-- `gaugeSystemPotential0` is differentiable everywhere on `Fin 6 → ℝ`. -/
theorem differentiable_gaugeSystemPotential0 : Differentiable ℝ gaugeSystemPotential0 := by
  intro x
  have h4 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 4 ^ 2) x := by
    rw [show (fun y : Fin 6 → ℝ ↦ y 4 ^ 2) = fun y ↦ y 4 * y 4 from funext fun y ↦ sq _]
    exact (gs_diff_coord 4 x).fun_mul (gs_diff_coord 4 x)
  have h5 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 5 ^ 2) x := by
    rw [show (fun y : Fin 6 → ℝ ↦ y 5 ^ 2) = fun y ↦ y 5 * y 5 from funext fun y ↦ sq _]
    exact (gs_diff_coord 5 x).fun_mul (gs_diff_coord 5 x)
  have h40 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 2 * y 4 * y 0) x :=
    ((gs_diff_coord 4 x).const_mul 2).fun_mul (gs_diff_coord 0 x)
  have h01 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 0 + 2 * y 1) x :=
    (gs_diff_coord 0 x).fun_add ((gs_diff_coord 1 x).const_mul 2)
  have h03 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 0 + 2 * y 3) x :=
    (gs_diff_coord 0 x).fun_add ((gs_diff_coord 3 x).const_mul 2)
  rw [show gaugeSystemPotential0 = fun y : Fin 6 → ℝ ↦
      1 / 2 * (y 4 ^ 2 + y 5 ^ 2 - 2 * y 4 * y 0 - (y 0 + 2 * y 1) * (y 0 + 2 * y 3)) from
      funext fun y ↦ gaugeSystemPotential0_apply y]
  exact (((h4.fun_add h5).fun_sub h40).fun_sub (h01.fun_mul h03)).const_mul (1 / 2)

/-- Coordinate partial derivatives of `gaugeSystemPotential0` for all `i : Fin 6`. -/
theorem partialDeriv_gaugeSystemPotential0 (i : Fin 6) (ξ : Fin 6 → ℝ) :
    partialDeriv i gaugeSystemPotential0 ξ =
      (![-(ξ 0 + ξ 1 + ξ 3 + ξ 4), -(ξ 0 + 2 * ξ 3), 0, -(ξ 0 + 2 * ξ 1),
        ξ 4 - ξ 0, ξ 5] : Fin 6 → ℝ) i := by
  have h4 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 4 ^ 2) ξ := by
    rw [show (fun y : Fin 6 → ℝ ↦ y 4 ^ 2) = fun y ↦ y 4 * y 4 from funext fun y ↦ sq _]
    exact (gs_diff_coord 4 ξ).fun_mul (gs_diff_coord 4 ξ)
  have h5 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 5 ^ 2) ξ := by
    rw [show (fun y : Fin 6 → ℝ ↦ y 5 ^ 2) = fun y ↦ y 5 * y 5 from funext fun y ↦ sq _]
    exact (gs_diff_coord 5 ξ).fun_mul (gs_diff_coord 5 ξ)
  have h40 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ (2 : ℝ) * (y 4 * y 0)) ξ :=
    ((gs_diff_coord 4 ξ).fun_mul (gs_diff_coord 0 ξ)).const_mul 2
  have h01 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 0 + (2 : ℝ) * y 1) ξ :=
    (gs_diff_coord 0 ξ).fun_add ((gs_diff_coord 1 ξ).const_mul 2)
  have h03 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 0 + (2 : ℝ) * y 3) ξ :=
    (gs_diff_coord 0 ξ).fun_add ((gs_diff_coord 3 ξ).const_mul 2)
  rw [show gaugeSystemPotential0 = fun y : Fin 6 → ℝ ↦
      (1 / 2 : ℝ) * (((y 4 ^ 2 + y 5 ^ 2) - (2 : ℝ) * (y 4 * y 0)) -
        (y 0 + (2 : ℝ) * y 1) * (y 0 + (2 : ℝ) * y 3)) from
      funext fun y ↦ by rw [gaugeSystemPotential0_apply]; ring,
    partialDeriv_const_mul,
    partialDeriv_sub i ((h4.fun_add h5).fun_sub h40) (h01.fun_mul h03),
    partialDeriv_sub i (h4.fun_add h5) h40, partialDeriv_add i h4 h5,
    gs_pd_sq i (gs_diff_coord 4 ξ), gs_pd_sq i (gs_diff_coord 5 ξ),
    partialDeriv_const_mul, partialDeriv_mul i (gs_diff_coord 4 ξ) (gs_diff_coord 0 ξ),
    partialDeriv_mul i h01 h03,
    partialDeriv_add i (gs_diff_coord 0 ξ) ((gs_diff_coord 1 ξ).const_mul 2),
    partialDeriv_add i (gs_diff_coord 0 ξ) ((gs_diff_coord 3 ξ).const_mul 2),
    partialDeriv_const_mul, partialDeriv_const_mul,
    gs_pd_coord i 0 ξ, gs_pd_coord i 1 ξ, gs_pd_coord i 3 ξ,
    gs_pd_coord i 4 ξ, gs_pd_coord i 5 ξ]
  rcases gs_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> ring

/-- Gradient vector of `gaugeSystemPotential0`. -/
theorem grad_gaugeSystemPotential0 (ξ : Fin 6 → ℝ) :
    grad gaugeSystemPotential0 ξ =
      ![-(ξ 0 + ξ 1 + ξ 3 + ξ 4), -(ξ 0 + 2 * ξ 3), 0, -(ξ 0 + 2 * ξ 1), ξ 4 - ξ 0, ξ 5] := by
  ext i; rw [grad_apply, partialDeriv_gaugeSystemPotential0]

/-- Explicit first-order Faddeev–Jackiw Lagrangian
$\mathcal{L}^{(0)}(\xi, w) = (p_3 - p_4)\dot{q}_2 + p_3\dot{q}_3 + p_4\dot{q}_4 - V^{(0)}(\xi)$. -/
theorem faddeevJackiwLagrangian_gaugeSystem0 (ξ w : Fin 6 → ℝ) :
    faddeevJackiwLagrangian gaugeSystemOneForm0 gaugeSystemPotential0 (ξ, w) =
      (ξ 4 - ξ 5) * w 1 + ξ 4 * w 2 + ξ 5 * w 3 - gaugeSystemPotential0 ξ := by
  rw [faddeevJackiwLagrangian_mk, dotProduct, gs_sum_fin6]
  simp only [gaugeSystemOneForm0_apply, Fin.isValue]; norm_num

/-- Stationarity of $\mathcal{L}^{(0)}$ with respect to $p_3 = \xi_4$ characterizes
$p_3 = q_1 + \dot{q}_2 + \dot{q}_3$. -/
theorem partialDeriv_p3_faddeevJackiwLagrangian_gaugeSystem0_eq_zero_iff
    (ξ : Fin 6 → ℝ) (v : Fin 4 → ℝ) (wp₃ wp₄ : ℝ) :
    partialDeriv 4 (fun y ↦ faddeevJackiwLagrangian gaugeSystemOneForm0 gaugeSystemPotential0
        (y, ![v 0, v 1, v 2, v 3, wp₃, wp₄])) ξ = 0 ↔ ξ 4 = ξ 0 + v 1 + v 2 := by
  have hlin : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
      (v 1 + v 2) * y 4 + (v 3 - v 1) * y 5) ξ :=
    ((gs_diff_coord 4 ξ).const_mul (v 1 + v 2)).fun_add
      ((gs_diff_coord 5 ξ).const_mul (v 3 - v 1))
  rw [show (fun y ↦ faddeevJackiwLagrangian gaugeSystemOneForm0 gaugeSystemPotential0
        (y, ![v 0, v 1, v 2, v 3, wp₃, wp₄])) =
      fun y ↦ ((v 1 + v 2) * y 4 + (v 3 - v 1) * y 5) - gaugeSystemPotential0 y from
      funext fun y ↦ by rw [faddeevJackiwLagrangian_gaugeSystem0]; norm_num; ring,
    partialDeriv_sub 4 hlin (differentiable_gaugeSystemPotential0 ξ),
    partialDeriv_add 4 ((gs_diff_coord 4 ξ).const_mul _) ((gs_diff_coord 5 ξ).const_mul _),
    partialDeriv_const_mul, partialDeriv_const_mul,
    gs_pd_coord 4 4 ξ, gs_pd_coord 4 5 ξ, partialDeriv_gaugeSystemPotential0 4 ξ]
  norm_num; constructor <;> intro h <;> linarith

/-- Stationarity of $\mathcal{L}^{(0)}$ with respect to $p_4 = \xi_5$ characterizes
$p_4 = \dot{q}_4 - \dot{q}_2$. -/
theorem partialDeriv_p4_faddeevJackiwLagrangian_gaugeSystem0_eq_zero_iff
    (ξ : Fin 6 → ℝ) (v : Fin 4 → ℝ) (wp₃ wp₄ : ℝ) :
    partialDeriv 5 (fun y ↦ faddeevJackiwLagrangian gaugeSystemOneForm0 gaugeSystemPotential0
        (y, ![v 0, v 1, v 2, v 3, wp₃, wp₄])) ξ = 0 ↔ ξ 5 = v 3 - v 1 := by
  have hlin : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
      (v 1 + v 2) * y 4 + (v 3 - v 1) * y 5) ξ :=
    ((gs_diff_coord 4 ξ).const_mul (v 1 + v 2)).fun_add
      ((gs_diff_coord 5 ξ).const_mul (v 3 - v 1))
  rw [show (fun y ↦ faddeevJackiwLagrangian gaugeSystemOneForm0 gaugeSystemPotential0
        (y, ![v 0, v 1, v 2, v 3, wp₃, wp₄])) =
      fun y ↦ ((v 1 + v 2) * y 4 + (v 3 - v 1) * y 5) - gaugeSystemPotential0 y from
      funext fun y ↦ by rw [faddeevJackiwLagrangian_gaugeSystem0]; norm_num; ring,
    partialDeriv_sub 5 hlin (differentiable_gaugeSystemPotential0 ξ),
    partialDeriv_add 5 ((gs_diff_coord 4 ξ).const_mul _) ((gs_diff_coord 5 ξ).const_mul _),
    partialDeriv_const_mul, partialDeriv_const_mul,
    gs_pd_coord 5 4 ξ, gs_pd_coord 5 5 ξ, partialDeriv_gaugeSystemPotential0 5 ξ]
  norm_num; constructor <;> intro h <;> linarith

/-- Eliminating the auxiliary momenta $p_3 = q_1 + \dot{q}_2 + \dot{q}_3$ and
$p_4 = \dot{q}_4 - \dot{q}_2$ from $\mathcal{L}^{(0)}$ recovers `gaugeSystemLagrangian`. -/
theorem faddeevJackiwLagrangian_gaugeSystem0_recover (q v : Fin 4 → ℝ) (wp₃ wp₄ : ℝ) :
    faddeevJackiwLagrangian gaugeSystemOneForm0 gaugeSystemPotential0
        (![q 0, q 1, q 2, q 3, q 0 + v 1 + v 2, v 3 - v 1],
         ![v 0, v 1, v 2, v 3, wp₃, wp₄]) = gaugeSystemLagrangian (q, v) := by
  rw [faddeevJackiwLagrangian_gaugeSystem0, gaugeSystemPotential0_apply, gaugeSystemLagrangian_mk]
  norm_num; ring

end FirstOrderLinearization

/-! ### 3. Initial $6 \times 6$ symplectic matrix, zero modes, and internal constraints -/

section InitialSymplecticAndConstraints

/-- Initial $6 \times 6$ Faddeev–Jackiw symplectic matrix $f^{(0)}$. -/
def gaugeSystemSymplectic0 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 1], ![0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, -1], ![0, 1, 1, 0, 0, 0], ![0, -1, 0, 1, 0, 0]]

theorem gaugeSystemSymplectic0_def : gaugeSystemSymplectic0 =
    Matrix.of ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 1], ![0, 0, 0, 0, -1, 0],
      ![0, 0, 0, 0, 0, -1], ![0, 1, 1, 0, 0, 0], ![0, -1, 0, 1, 0, 0]] := (rfl)

@[simp, grind =] theorem gaugeSystemSymplectic0_apply (i j : Fin 6) :
    gaugeSystemSymplectic0 i j =
      (![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 1], ![0, 0, 0, 0, -1, 0],
        ![0, 0, 0, 0, 0, -1], ![0, 1, 1, 0, 0, 0], ![0, -1, 0, 1, 0, 0]] :
        Fin 6 → Fin 6 → ℝ) i j := (rfl)

private lemma gs_pd_oneForm0 (i j : Fin 6) (ξ : Fin 6 → ℝ) :
    partialDeriv i (fun y ↦ gaugeSystemOneForm0 y j) ξ =
      if j = 1 then (if i = 4 then 1 else 0) - (if i = 5 then 1 else 0)
      else if j = 2 then (if i = 4 then 1 else 0)
      else if j = 3 then (if i = 5 then 1 else 0) else 0 := by
  rcases gs_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (fun y ↦ gaugeSystemOneForm0 y 0) = fun _ ↦ 0 from funext fun y ↦ by
      rw [gaugeSystemOneForm0_apply]; norm_num, partialDeriv_const]; norm_num
  · rw [show (fun y ↦ gaugeSystemOneForm0 y 1) = fun y ↦ y 4 - y 5 from funext fun y ↦ by
      rw [gaugeSystemOneForm0_apply]; norm_num,
      partialDeriv_sub i (gs_diff_coord 4 ξ) (gs_diff_coord 5 ξ),
      gs_pd_coord i 4 ξ, gs_pd_coord i 5 ξ]; norm_num
  · rw [show (fun y ↦ gaugeSystemOneForm0 y 2) = fun y ↦ y 4 from funext fun y ↦ by
      rw [gaugeSystemOneForm0_apply]; norm_num, gs_pd_coord i 4 ξ]; norm_num
  · rw [show (fun y ↦ gaugeSystemOneForm0 y 3) = fun y ↦ y 5 from funext fun y ↦ by
      rw [gaugeSystemOneForm0_apply]; norm_num, gs_pd_coord i 5 ξ]; norm_num
  · rw [show (fun y ↦ gaugeSystemOneForm0 y 4) = fun _ ↦ 0 from funext fun y ↦ by
      rw [gaugeSystemOneForm0_apply]; norm_num, partialDeriv_const]; norm_num
  · rw [show (fun y ↦ gaugeSystemOneForm0 y 5) = fun _ ↦ 0 from funext fun y ↦ by
      rw [gaugeSystemOneForm0_apply]; norm_num, partialDeriv_const]; norm_num

/-- `faddeevJackiwMatrix gaugeSystemOneForm0 ξ` equals `gaugeSystemSymplectic0` for all `ξ`. -/
theorem faddeevJackiwMatrix_gaugeSystemOneForm0 (ξ : Fin 6 → ℝ) :
    faddeevJackiwMatrix gaugeSystemOneForm0 ξ = gaugeSystemSymplectic0 := by
  ext i j
  rw [faddeevJackiwMatrix_apply, gs_pd_oneForm0 i j ξ, gs_pd_oneForm0 j i ξ,
    gaugeSystemSymplectic0_apply]
  rcases gs_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases gs_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- `gaugeSystemSymplectic0` has vanishing determinant. -/
theorem det_gaugeSystemSymplectic0 : gaugeSystemSymplectic0.det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
    rw [gaugeSystemSymplectic0_apply]
    rcases gs_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- First null vector $v^{(0)}_1 = (0, 1, -1, 1, 0, 0)$ of `gaugeSystemSymplectic0`. -/
def gaugeSystemZeroMode0_1 : Fin 6 → ℝ := ![0, 1, -1, 1, 0, 0]

theorem gaugeSystemZeroMode0_1_def : gaugeSystemZeroMode0_1 = ![0, 1, -1, 1, 0, 0] := (rfl)

@[simp, grind =] theorem gaugeSystemZeroMode0_1_apply (i : Fin 6) :
    gaugeSystemZeroMode0_1 i = (![0, 1, -1, 1, 0, 0] : Fin 6 → ℝ) i := (rfl)

/-- Second null vector $v^{(0)}_2 = (1, 0, 0, 0, 0, 0)$ of `gaugeSystemSymplectic0`. -/
def gaugeSystemZeroMode0_2 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

theorem gaugeSystemZeroMode0_2_def : gaugeSystemZeroMode0_2 = ![1, 0, 0, 0, 0, 0] := (rfl)

@[simp, grind =] theorem gaugeSystemZeroMode0_2_apply (i : Fin 6) :
    gaugeSystemZeroMode0_2 i = (![1, 0, 0, 0, 0, 0] : Fin 6 → ℝ) i := (rfl)

/-- `gaugeSystemZeroMode0_1` and `gaugeSystemZeroMode0_2` are linearly independent over `ℝ`. -/
theorem linearIndependent_gaugeSystemZeroModes0 :
    LinearIndependent ℝ ![gaugeSystemZeroMode0_1, gaugeSystemZeroMode0_2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    gaugeSystemZeroMode0_1_apply, gaugeSystemZeroMode0_2_apply] at h0 h1
  fin_cases α <;> simp <;> linarith

/-- Complete right-nullspace characterization of `gaugeSystemSymplectic0`. -/
theorem mulVec_gaugeSystemSymplectic0_eq_zero_iff (v : Fin 6 → ℝ) :
    gaugeSystemSymplectic0.mulVec v = 0 ↔
      ∃ c₁ c₂ : ℝ, v = c₁ • gaugeSystemZeroMode0_1 + c₂ • gaugeSystemZeroMode0_2 := by
  constructor
  · intro hv
    have h2 := congrFun hv 2; have h3 := congrFun hv 3
    have h4 := congrFun hv 4; have h5 := congrFun hv 5
    simp only [Matrix.mulVec, dotProduct, gs_sum_fin6, gaugeSystemSymplectic0_apply,
      Fin.isValue, Pi.zero_apply] at h2 h3 h4 h5
    norm_num at h2 h3 h4 h5
    refine ⟨v 1, v 0, ?_⟩
    ext i
    rcases gs_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaugeSystemZeroMode0_1_apply,
        gaugeSystemZeroMode0_2_apply, Fin.isValue]
       first | (norm_num; done) | (norm_num; linarith))
  · rintro ⟨c₁, c₂, rfl⟩; ext i
    simp only [Matrix.mulVec, dotProduct, gs_sum_fin6, gaugeSystemSymplectic0_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      gaugeSystemZeroMode0_1_apply, gaugeSystemZeroMode0_2_apply, Fin.isValue]
    rcases gs_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Complete left-nullspace characterization of `gaugeSystemSymplectic0`. -/
theorem transpose_mulVec_gaugeSystemSymplectic0_eq_zero_iff (v : Fin 6 → ℝ) :
    gaugeSystemSymplectic0.transpose.mulVec v = 0 ↔
      ∃ c₁ c₂ : ℝ, v = c₁ • gaugeSystemZeroMode0_1 + c₂ • gaugeSystemZeroMode0_2 := by
  rw [← faddeevJackiwMatrix_gaugeSystemOneForm0 0,
    faddeevJackiwMatrix_transpose_mulVec_eq_zero_iff,
    faddeevJackiwMatrix_gaugeSystemOneForm0, mulVec_gaugeSystemSymplectic0_eq_zero_iff]

/-- `gaugeSystemSymplectic0` has rank `4`. -/
theorem rank_gaugeSystemSymplectic0 : gaugeSystemSymplectic0.rank = 4 := by
  refine gs_rank_eq_of_ker_basis gaugeSystemSymplectic0
    ![gaugeSystemZeroMode0_1, gaugeSystemZeroMode0_2] linearIndependent_gaugeSystemZeroModes0
    fun v ↦ ?_
  rw [mulVec_gaugeSystemSymplectic0_eq_zero_iff]
  exact ⟨fun ⟨c₁, c₂, hv⟩ ↦ ⟨![c₁, c₂], by rw [Fin.sum_univ_two]; exact hv⟩,
    fun ⟨c, hv⟩ ↦ ⟨c 0, c 1, by rw [Fin.sum_univ_two] at hv; exact hv⟩⟩

/-- First internal constraint $\Omega^{(0)}_1(\xi) = 2(q_1 + q_2 + q_4)$ on `Fin 6 → ℝ`. -/
def gaugeSystemConstraint1 (ξ : Fin 6 → ℝ) : ℝ := 2 * (ξ 0 + ξ 1 + ξ 3)

theorem gaugeSystemConstraint1_def (ξ : Fin 6 → ℝ) :
    gaugeSystemConstraint1 ξ = 2 * (ξ 0 + ξ 1 + ξ 3) := (rfl)

@[simp, grind =] theorem gaugeSystemConstraint1_apply (ξ : Fin 6 → ℝ) :
    gaugeSystemConstraint1 ξ = 2 * (ξ 0 + ξ 1 + ξ 3) := (rfl)

/-- Second internal constraint $\Omega^{(0)}_2(\xi) = q_1 + q_2 + q_4 + p_3$ on `Fin 6 → ℝ`. -/
def gaugeSystemConstraint2 (ξ : Fin 6 → ℝ) : ℝ := ξ 0 + ξ 1 + ξ 3 + ξ 4

theorem gaugeSystemConstraint2_def (ξ : Fin 6 → ℝ) :
    gaugeSystemConstraint2 ξ = ξ 0 + ξ 1 + ξ 3 + ξ 4 := (rfl)

@[simp, grind =] theorem gaugeSystemConstraint2_apply (ξ : Fin 6 → ℝ) :
    gaugeSystemConstraint2 ξ = ξ 0 + ξ 1 + ξ 3 + ξ 4 := (rfl)

/-- Two-component constraint vector $\Omega^{(0)} = (\Omega^{(0)}_1, \Omega^{(0)}_2)$. -/
def gaugeSystemConstraintVec (ξ : Fin 6 → ℝ) : Fin 2 → ℝ :=
  ![gaugeSystemConstraint1 ξ, gaugeSystemConstraint2 ξ]

theorem gaugeSystemConstraintVec_def (ξ : Fin 6 → ℝ) :
    gaugeSystemConstraintVec ξ = ![gaugeSystemConstraint1 ξ, gaugeSystemConstraint2 ξ] := (rfl)

@[simp, grind =] theorem gaugeSystemConstraintVec_apply (ξ : Fin 6 → ℝ) (α : Fin 2) :
    gaugeSystemConstraintVec ξ α =
      (![gaugeSystemConstraint1 ξ, gaugeSystemConstraint2 ξ] : Fin 2 → ℝ) α := (rfl)

/-- `gaugeSystemConstraintVec` is differentiable everywhere on `Fin 6 → ℝ`. -/
theorem differentiable_gaugeSystemConstraintVec : Differentiable ℝ gaugeSystemConstraintVec := by
  rw [differentiable_pi]; intro α x
  rcases gs_fin2_cases α with rfl | rfl
  · rw [show (fun y ↦ gaugeSystemConstraintVec y 0) = fun y ↦ 2 * (y 0 + y 1 + y 3) from
      funext fun y ↦ by rw [gaugeSystemConstraintVec_apply]; norm_num]
    exact (((gs_diff_coord 0 x).fun_add (gs_diff_coord 1 x)).fun_add
      (gs_diff_coord 3 x)).const_mul 2
  · rw [show (fun y ↦ gaugeSystemConstraintVec y 1) = fun y ↦ y 0 + y 1 + y 3 + y 4 from
      funext fun y ↦ by rw [gaugeSystemConstraintVec_apply]; norm_num]
    exact (((gs_diff_coord 0 x).fun_add (gs_diff_coord 1 x)).fun_add
      (gs_diff_coord 3 x)).fun_add (gs_diff_coord 4 x)

/-- Coordinate partial derivatives of `gaugeSystemConstraint1`. -/
theorem partialDeriv_gaugeSystemConstraint1 (j : Fin 6) (ξ : Fin 6 → ℝ) :
    partialDeriv j gaugeSystemConstraint1 ξ = (![2, 2, 0, 2, 0, 0] : Fin 6 → ℝ) j := by
  rw [show gaugeSystemConstraint1 = fun y : Fin 6 → ℝ ↦ (2 : ℝ) * ((y 0 + y 1) + y 3) from
      funext fun y ↦ gaugeSystemConstraint1_apply y,
    partialDeriv_const_mul,
    partialDeriv_add j ((gs_diff_coord 0 ξ).fun_add (gs_diff_coord 1 ξ)) (gs_diff_coord 3 ξ),
    partialDeriv_add j (gs_diff_coord 0 ξ) (gs_diff_coord 1 ξ),
    gs_pd_coord j 0 ξ, gs_pd_coord j 1 ξ, gs_pd_coord j 3 ξ]
  rcases gs_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Coordinate partial derivatives of `gaugeSystemConstraint2`. -/
theorem partialDeriv_gaugeSystemConstraint2 (j : Fin 6) (ξ : Fin 6 → ℝ) :
    partialDeriv j gaugeSystemConstraint2 ξ = (![1, 1, 0, 1, 1, 0] : Fin 6 → ℝ) j := by
  rw [show gaugeSystemConstraint2 = fun y : Fin 6 → ℝ ↦ ((y 0 + y 1) + y 3) + y 4 from
      funext fun y ↦ gaugeSystemConstraint2_apply y,
    partialDeriv_add j (((gs_diff_coord 0 ξ).fun_add (gs_diff_coord 1 ξ)).fun_add
      (gs_diff_coord 3 ξ)) (gs_diff_coord 4 ξ),
    partialDeriv_add j ((gs_diff_coord 0 ξ).fun_add (gs_diff_coord 1 ξ)) (gs_diff_coord 3 ξ),
    partialDeriv_add j (gs_diff_coord 0 ξ) (gs_diff_coord 1 ξ),
    gs_pd_coord j 0 ξ, gs_pd_coord j 1 ξ, gs_pd_coord j 3 ξ, gs_pd_coord j 4 ξ]
  rcases gs_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Coordinate partial derivatives of `gaugeSystemConstraintVec`. -/
theorem partialDeriv_gaugeSystemConstraintVec (α : Fin 2) (j : Fin 6) (ξ : Fin 6 → ℝ) :
    partialDeriv j (fun y ↦ gaugeSystemConstraintVec y α) ξ =
      if α = 0 then (![2, 2, 0, 2, 0, 0] : Fin 6 → ℝ) j
      else (![1, 1, 0, 1, 1, 0] : Fin 6 → ℝ) j := by
  rcases gs_fin2_cases α with rfl | rfl
  · rw [show (fun y ↦ gaugeSystemConstraintVec y 0) = gaugeSystemConstraint1 from
      funext fun y ↦ by rw [gaugeSystemConstraintVec_apply]; rfl,
      partialDeriv_gaugeSystemConstraint1]; simp
  · rw [show (fun y ↦ gaugeSystemConstraintVec y 1) = gaugeSystemConstraint2 from
      funext fun y ↦ by rw [gaugeSystemConstraintVec_apply]; rfl,
      partialDeriv_gaugeSystemConstraint2]; simp

/-- Contracting `gaugeSystemZeroMode0_1` with `∇ V^{(0)}` yields `-gaugeSystemConstraint1`. -/
theorem zeroModeConstraint_gaugeSystem0_1 (ξ : Fin 6 → ℝ) :
    zeroModeConstraint gaugeSystemZeroMode0_1 gaugeSystemPotential0 ξ =
      -gaugeSystemConstraint1 ξ := by
  rw [zeroModeConstraint_apply, grad_gaugeSystemPotential0, dotProduct, gs_sum_fin6,
    gaugeSystemConstraint1_apply]
  simp only [gaugeSystemZeroMode0_1_apply, Fin.isValue]; norm_num; ring

/-- Contracting `gaugeSystemZeroMode0_2` with `∇ V^{(0)}` yields `-gaugeSystemConstraint2`. -/
theorem zeroModeConstraint_gaugeSystem0_2 (ξ : Fin 6 → ℝ) :
    zeroModeConstraint gaugeSystemZeroMode0_2 gaugeSystemPotential0 ξ =
      -gaugeSystemConstraint2 ξ := by
  rw [zeroModeConstraint_apply, grad_gaugeSystemPotential0, dotProduct, gs_sum_fin6,
    gaugeSystemConstraint2_apply]
  simp only [gaugeSystemZeroMode0_2_apply, Fin.isValue]; norm_num

/-- Joint vanishing of $\Omega^{(0)}_1$ and $\Omega^{(0)}_2$ is equivalent to
$q_1 + q_2 + q_4 = 0$ and $p_3 = 0$. -/
theorem gaugeSystemConstraints_eq_zero_iff (ξ : Fin 6 → ℝ) :
    gaugeSystemConstraint1 ξ = 0 ∧ gaugeSystemConstraint2 ξ = 0 ↔
      ξ 0 + ξ 1 + ξ 3 = 0 ∧ ξ 4 = 0 := by
  rw [gaugeSystemConstraint1_apply, gaugeSystemConstraint2_apply]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Solvability of the initial Faddeev–Jackiw equation $f^{(0)} w = \nabla V^{(0)}(\xi)$ forces
both internal constraints $\Omega^{(0)}_1(\xi) = 0$ and $\Omega^{(0)}_2(\xi) = 0$. -/
theorem gaugeSystemConstraints_eq_zero_of_mulVec_eq_grad {ξ w : Fin 6 → ℝ}
    (hw : (faddeevJackiwMatrix gaugeSystemOneForm0 ξ).mulVec w = grad gaugeSystemPotential0 ξ) :
    gaugeSystemConstraint1 ξ = 0 ∧ gaugeSystemConstraint2 ξ = 0 := by
  have hv₁ : (faddeevJackiwMatrix gaugeSystemOneForm0 ξ).mulVec gaugeSystemZeroMode0_1 = 0 := by
    rw [faddeevJackiwMatrix_gaugeSystemOneForm0, mulVec_gaugeSystemSymplectic0_eq_zero_iff]
    exact ⟨1, 0, by simp⟩
  have hv₂ : (faddeevJackiwMatrix gaugeSystemOneForm0 ξ).mulVec gaugeSystemZeroMode0_2 = 0 := by
    rw [faddeevJackiwMatrix_gaugeSystemOneForm0, mulVec_gaugeSystemSymplectic0_eq_zero_iff]
    exact ⟨0, 1, by simp⟩
  have hz₁ := zeroModeConstraint_eq_zero_of_mulVec_eq_grad hv₁ hw
  have hz₂ := zeroModeConstraint_eq_zero_of_mulVec_eq_grad hv₂ hw
  rw [zeroModeConstraint_gaugeSystem0_1, neg_eq_zero] at hz₁
  rw [zeroModeConstraint_gaugeSystem0_2, neg_eq_zero] at hz₂
  exact ⟨hz₁, hz₂⟩

/-- Solvability of $f^{(0)} w = \nabla V^{(0)}(\xi)$ forces $p_3 = \xi_4 = 0$. -/
theorem p3_eq_zero_of_mulVec_eq_grad {ξ w : Fin 6 → ℝ}
    (hw : (faddeevJackiwMatrix gaugeSystemOneForm0 ξ).mulVec w = grad gaugeSystemPotential0 ξ) :
    ξ 4 = 0 :=
  ((gaugeSystemConstraints_eq_zero_iff ξ).mp
    (gaugeSystemConstraints_eq_zero_of_mulVec_eq_grad hw)).2

end InitialSymplecticAndConstraints

/-! ### 4. Liao–Huang $8 \times 6$ consistency matrix and three left zero modes -/

section LiaoHuangConsistency

/-- Constant $8 \times 6$ Liao–Huang consistency matrix $\tilde{f}^{(1)}$ stacking $f^{(0)}$
over the constraint gradients $\partial \Omega^{(0)}_1 / \partial \xi$ and
$\partial \Omega^{(0)}_2 / \partial \xi$. -/
def gaugeSystemLiaoHuangMatrix : Matrix (Fin (6 + 2)) (Fin 6) ℝ :=
  Matrix.of (Fin.addCases (fun i j ↦ gaugeSystemSymplectic0 i j)
    (fun α j ↦ if α = 0 then (![2, 2, 0, 2, 0, 0] : Fin 6 → ℝ) j
      else (![1, 1, 0, 1, 1, 0] : Fin 6 → ℝ) j))

theorem gaugeSystemLiaoHuangMatrix_def : gaugeSystemLiaoHuangMatrix =
    Matrix.of (Fin.addCases (fun i j ↦ gaugeSystemSymplectic0 i j)
      (fun α j ↦ if α = 0 then (![2, 2, 0, 2, 0, 0] : Fin 6 → ℝ) j
        else (![1, 1, 0, 1, 1, 0] : Fin 6 → ℝ) j)) := (rfl)

@[simp, grind =] theorem gaugeSystemLiaoHuangMatrix_castAdd (i j : Fin 6) :
    gaugeSystemLiaoHuangMatrix (Fin.castAdd 2 i) j = gaugeSystemSymplectic0 i j := by
  simp [gaugeSystemLiaoHuangMatrix]

@[simp, grind =] theorem gaugeSystemLiaoHuangMatrix_natAdd (α : Fin 2) (j : Fin 6) :
    gaugeSystemLiaoHuangMatrix (Fin.natAdd 6 α) j =
      if α = 0 then (![2, 2, 0, 2, 0, 0] : Fin 6 → ℝ) j
      else (![1, 1, 0, 1, 1, 0] : Fin 6 → ℝ) j := by
  simp [gaugeSystemLiaoHuangMatrix]

/-- `liaoHuangMatrix gaugeSystemOneForm0 gaugeSystemConstraintVec ξ` equals
`gaugeSystemLiaoHuangMatrix` everywhere. -/
theorem liaoHuangMatrix_gaugeSystem0 (ξ : Fin 6 → ℝ) :
    liaoHuangMatrix gaugeSystemOneForm0 gaugeSystemConstraintVec ξ =
      gaugeSystemLiaoHuangMatrix := by
  ext K j
  rcases gs_fin8_add_cases K with ⟨i, rfl⟩ | ⟨α, rfl⟩
  · rw [liaoHuangMatrix_castAdd, faddeevJackiwMatrix_gaugeSystemOneForm0,
      gaugeSystemLiaoHuangMatrix_castAdd]
  · rw [liaoHuangMatrix_natAdd, partialDeriv_gaugeSystemConstraintVec,
      gaugeSystemLiaoHuangMatrix_natAdd]

/-- First left zero mode $\tilde{v}^{(1)}_1 = (0, 0, 2, 0, 0, 0, -1, 2)$ of
`gaugeSystemLiaoHuangMatrix`. -/
def gaugeSystemLiaoHuangMode1 : Fin (6 + 2) → ℝ := ![0, 0, 2, 0, 0, 0, -1, 2]

theorem gaugeSystemLiaoHuangMode1_def :
    gaugeSystemLiaoHuangMode1 = ![0, 0, 2, 0, 0, 0, -1, 2] := (rfl)

@[simp, grind =] theorem gaugeSystemLiaoHuangMode1_apply (K : Fin (6 + 2)) :
    gaugeSystemLiaoHuangMode1 K = (![0, 0, 2, 0, 0, 0, -1, 2] : Fin (6 + 2) → ℝ) K := (rfl)

/-- Second left zero mode $\tilde{v}^{(1)}_2 = (0, 1, -1, 1, 0, 0, 0, 0)$ of
`gaugeSystemLiaoHuangMatrix`. -/
def gaugeSystemLiaoHuangMode2 : Fin (6 + 2) → ℝ := ![0, 1, -1, 1, 0, 0, 0, 0]

theorem gaugeSystemLiaoHuangMode2_def :
    gaugeSystemLiaoHuangMode2 = ![0, 1, -1, 1, 0, 0, 0, 0] := (rfl)

@[simp, grind =] theorem gaugeSystemLiaoHuangMode2_apply (K : Fin (6 + 2)) :
    gaugeSystemLiaoHuangMode2 K = (![0, 1, -1, 1, 0, 0, 0, 0] : Fin (6 + 2) → ℝ) K := (rfl)

/-- Third left zero mode $\tilde{v}^{(1)}_3 = (1, 0, 0, 0, 0, 0, 0, 0)$ of
`gaugeSystemLiaoHuangMatrix`. -/
def gaugeSystemLiaoHuangMode3 : Fin (6 + 2) → ℝ := ![1, 0, 0, 0, 0, 0, 0, 0]

theorem gaugeSystemLiaoHuangMode3_def :
    gaugeSystemLiaoHuangMode3 = ![1, 0, 0, 0, 0, 0, 0, 0] := (rfl)

@[simp, grind =] theorem gaugeSystemLiaoHuangMode3_apply (K : Fin (6 + 2)) :
    gaugeSystemLiaoHuangMode3 K = (![1, 0, 0, 0, 0, 0, 0, 0] : Fin (6 + 2) → ℝ) K := (rfl)

/-- The three Liao–Huang left zero modes are linearly independent over `ℝ`. -/
theorem linearIndependent_gaugeSystemLiaoHuangModes :
    LinearIndependent ℝ
      ![gaugeSystemLiaoHuangMode1, gaugeSystemLiaoHuangMode2, gaugeSystemLiaoHuangMode3] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  rw [Fin.sum_univ_three] at hc
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h6 := congrFun hc 6
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    gaugeSystemLiaoHuangMode1_apply, gaugeSystemLiaoHuangMode2_apply,
    gaugeSystemLiaoHuangMode3_apply] at h0 h1 h6
  norm_num at h0 h1 h6
  fin_cases α <;> simp <;> linarith

/-- Complete 3D left-nullspace characterization of `gaugeSystemLiaoHuangMatrix`. -/
theorem transpose_mulVec_gaugeSystemLiaoHuangMatrix_eq_zero_iff (w : Fin (6 + 2) → ℝ) :
    gaugeSystemLiaoHuangMatrix.transpose.mulVec w = 0 ↔
      ∃ c₁ c₂ c₃ : ℝ, w = c₁ • gaugeSystemLiaoHuangMode1 + c₂ • gaugeSystemLiaoHuangMode2 +
        c₃ • gaugeSystemLiaoHuangMode3 := by
  constructor
  · intro hw
    have h0 := congrFun hw 0; have h1 := congrFun hw 1; have h2 := congrFun hw 2
    have h4 := congrFun hw 4; have h5 := congrFun hw 5
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_six, Fin.sum_univ_two,
      Matrix.transpose_apply, gaugeSystemLiaoHuangMatrix_castAdd,
      gaugeSystemLiaoHuangMatrix_natAdd, gaugeSystemSymplectic0_apply, Fin.isValue,
      Pi.zero_apply] at h0 h1 h2 h4 h5
    norm_num at h0 h1 h2 h4 h5
    change (2 : ℝ) * w 6 + w 7 = 0 at h0
    change w 4 + -w 5 + ((2 : ℝ) * w 6 + w 7) = 0 at h1
    change w 4 = 0 at h2
    change -w 1 + -w 2 + w 7 = 0 at h4
    change w 1 + -w 3 = 0 at h5
    refine ⟨-w 6, w 1, w 0, ?_⟩
    ext K; fin_cases K <;>
      (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaugeSystemLiaoHuangMode1_apply,
        gaugeSystemLiaoHuangMode2_apply, gaugeSystemLiaoHuangMode3_apply]
       first | (norm_num; done) | (norm_num; linarith))
  · rintro ⟨c₁, c₂, c₃, rfl⟩; ext j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_six, Fin.sum_univ_two,
      Matrix.transpose_apply, gaugeSystemLiaoHuangMatrix_castAdd,
      gaugeSystemLiaoHuangMatrix_natAdd, gaugeSystemSymplectic0_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      gaugeSystemLiaoHuangMode1_apply, gaugeSystemLiaoHuangMode2_apply,
      gaugeSystemLiaoHuangMode3_apply, Fin.isValue]
    rcases gs_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [show Fin.castAdd 2 (0 : Fin 6) = 0 from rfl,
        show Fin.castAdd 2 (1 : Fin 6) = 1 from rfl,
        show Fin.castAdd 2 (2 : Fin 6) = 2 from rfl,
        show Fin.castAdd 2 (3 : Fin 6) = 3 from rfl,
        show Fin.castAdd 2 (4 : Fin 6) = 4 from rfl,
        show Fin.castAdd 2 (5 : Fin 6) = 5 from rfl,
        show Fin.natAdd 6 (0 : Fin 2) = 6 from rfl,
        show Fin.natAdd 6 (1 : Fin 2) = 7 from rfl, Fin.isValue]
       first | (norm_num; done) | (norm_num; ring))

/-- `gaugeSystemLiaoHuangMatrix` has rank `5`. -/
theorem rank_gaugeSystemLiaoHuangMatrix : gaugeSystemLiaoHuangMatrix.rank = 5 := by
  rw [← Matrix.rank_transpose]
  refine gs_rank_eq_of_ker_basis gaugeSystemLiaoHuangMatrix.transpose
    ![gaugeSystemLiaoHuangMode1, gaugeSystemLiaoHuangMode2, gaugeSystemLiaoHuangMode3]
    linearIndependent_gaugeSystemLiaoHuangModes fun w ↦ ?_
  rw [transpose_mulVec_gaugeSystemLiaoHuangMatrix_eq_zero_iff]
  exact ⟨fun ⟨c₁, c₂, c₃, hw⟩ ↦ ⟨![c₁, c₂, c₃], by rw [Fin.sum_univ_three]; exact hw⟩,
    fun ⟨c, hw⟩ ↦ ⟨c 0, c 1, c 2, by rw [Fin.sum_univ_three] at hw; exact hw⟩⟩

/-- `gaugeSystemLiaoHuangMode1` is orthogonal to `liaoHuangVec 2 gaugeSystemPotential0 ξ`
identically for all `ξ`. -/
theorem dotProduct_gaugeSystemLiaoHuangMode1_liaoHuangVec (ξ : Fin 6 → ℝ) :
    dotProduct gaugeSystemLiaoHuangMode1 (liaoHuangVec 2 gaugeSystemPotential0 ξ) = 0 := by
  rw [dotProduct_liaoHuangVec, gs_sum_fin6]
  simp only [show ∀ i : Fin 6, gaugeSystemLiaoHuangMode1 (Fin.castAdd 2 i) =
      (![0, 0, 2, 0, 0, 0] : Fin 6 → ℝ) i from fun i ↦ by
      rcases gs_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [gaugeSystemLiaoHuangMode1_apply]; norm_num),
    partialDeriv_gaugeSystemPotential0, Fin.isValue]
  norm_num

/-- Contracting `gaugeSystemLiaoHuangMode2` with `liaoHuangVec 2 gaugeSystemPotential0 ξ`
reproduces `-gaugeSystemConstraint1 ξ`. -/
theorem dotProduct_gaugeSystemLiaoHuangMode2_liaoHuangVec (ξ : Fin 6 → ℝ) :
    dotProduct gaugeSystemLiaoHuangMode2 (liaoHuangVec 2 gaugeSystemPotential0 ξ) =
      -gaugeSystemConstraint1 ξ := by
  rw [dotProduct_liaoHuangVec, gs_sum_fin6, gaugeSystemConstraint1_apply]
  simp only [show ∀ i : Fin 6, gaugeSystemLiaoHuangMode2 (Fin.castAdd 2 i) =
      gaugeSystemZeroMode0_1 i from fun i ↦ by
      rcases gs_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [gaugeSystemLiaoHuangMode2_apply, gaugeSystemZeroMode0_1_apply]; norm_num),
    gaugeSystemZeroMode0_1_apply, partialDeriv_gaugeSystemPotential0, Fin.isValue]
  norm_num; ring

/-- Contracting `gaugeSystemLiaoHuangMode3` with `liaoHuangVec 2 gaugeSystemPotential0 ξ`
reproduces `-gaugeSystemConstraint2 ξ`. -/
theorem dotProduct_gaugeSystemLiaoHuangMode3_liaoHuangVec (ξ : Fin 6 → ℝ) :
    dotProduct gaugeSystemLiaoHuangMode3 (liaoHuangVec 2 gaugeSystemPotential0 ξ) =
      -gaugeSystemConstraint2 ξ := by
  rw [dotProduct_liaoHuangVec, gs_sum_fin6, gaugeSystemConstraint2_apply]
  simp only [show ∀ i : Fin 6, gaugeSystemLiaoHuangMode3 (Fin.castAdd 2 i) =
      gaugeSystemZeroMode0_2 i from fun i ↦ by
      rcases gs_fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [gaugeSystemLiaoHuangMode3_apply, gaugeSystemZeroMode0_2_apply]; norm_num),
    gaugeSystemZeroMode0_2_apply, partialDeriv_gaugeSystemPotential0, Fin.isValue]
  norm_num

/-- On the constraint surface $\Omega^{(0)}_1(\xi) = 0$ and $\Omega^{(0)}_2(\xi) = 0$, every left
zero mode of `gaugeSystemLiaoHuangMatrix` annihilates `liaoHuangVec 2 gaugeSystemPotential0 ξ`, so
no new secondary constraints arise. -/
theorem dotProduct_liaoHuangVec_eq_zero_of_constraints {ξ : Fin 6 → ℝ} {w : Fin (6 + 2) → ℝ}
    (hw : gaugeSystemLiaoHuangMatrix.transpose.mulVec w = 0)
    (hΩ₁ : gaugeSystemConstraint1 ξ = 0) (hΩ₂ : gaugeSystemConstraint2 ξ = 0) :
    dotProduct w (liaoHuangVec 2 gaugeSystemPotential0 ξ) = 0 := by
  rcases (transpose_mulVec_gaugeSystemLiaoHuangMatrix_eq_zero_iff w).mp hw with ⟨c₁, c₂, c₃, rfl⟩
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_gaugeSystemLiaoHuangMode1_liaoHuangVec,
    dotProduct_gaugeSystemLiaoHuangMode2_liaoHuangVec,
    dotProduct_gaugeSystemLiaoHuangMode3_liaoHuangVec, hΩ₁, hΩ₂]; simp

end LiaoHuangConsistency

/-! ### 5. First-extended 8D system, persistent singularity, and matrix discrepancy -/

section ExtendedSystem

/-- Barcelos-Neto–Wotzasek first-extended canonical one-form $a^{(1)}$ on `Fin (6 + 2) → ℝ` with
coordinates `(q₁, q₂, q₃, q₄, p₃, p₄, λ¹, λ²)`. -/
def gaugeSystemOneForm1 : (Fin (6 + 2) → ℝ) → Fin (6 + 2) → ℝ :=
  bnwExtendedOneForm gaugeSystemOneForm0 gaugeSystemConstraintVec

theorem gaugeSystemOneForm1_def :
    gaugeSystemOneForm1 = bnwExtendedOneForm gaugeSystemOneForm0 gaugeSystemConstraintVec := (rfl)

@[simp, grind =] theorem gaugeSystemOneForm1_castAdd (z : Fin (6 + 2) → ℝ) (i : Fin 6) :
    gaugeSystemOneForm1 z (Fin.castAdd 2 i) = gaugeSystemOneForm0 (bnwPhys z) i :=
  bnwExtendedOneForm_castAdd _ _ z i

@[simp, grind =] theorem gaugeSystemOneForm1_natAdd (z : Fin (6 + 2) → ℝ) (α : Fin 2) :
    gaugeSystemOneForm1 z (Fin.natAdd 6 α) = gaugeSystemConstraintVec (bnwPhys z) α :=
  bnwExtendedOneForm_natAdd _ _ z α

/-- `gaugeSystemOneForm1` is differentiable everywhere on `Fin (6 + 2) → ℝ`. -/
theorem differentiable_gaugeSystemOneForm1 : Differentiable ℝ gaugeSystemOneForm1 := by
  have hphys : Differentiable ℝ (bnwPhys : (Fin (6 + 2) → ℝ) → Fin 6 → ℝ) := by
    rw [differentiable_pi]; intro i z
    rw [show (fun y : Fin (6 + 2) → ℝ ↦ bnwPhys y i) = fun y ↦ y (Fin.castAdd 2 i) from
      funext fun y ↦ bnwPhys_apply y i]
    exact gs_diff_coord (Fin.castAdd 2 i) z
  rw [differentiable_pi]; intro K z
  rcases gs_fin8_add_cases K with ⟨i, rfl⟩ | ⟨α, rfl⟩
  · simp only [gaugeSystemOneForm1_castAdd]
    exact ((differentiable_pi.mp differentiable_gaugeSystemOneForm0 i) (bnwPhys z)).comp z
      (hphys z)
  · simp only [gaugeSystemOneForm1_natAdd]
    exact ((differentiable_pi.mp differentiable_gaugeSystemConstraintVec α) (bnwPhys z)).comp z
      (hphys z)

/-- Constraint-reduced first-extended symplectic potential
$V^{(1)}(z) = \frac{1}{2}[p_4^2 - (q_1 + 2 q_2)(q_1 + 2 q_4)]$ on `Fin (6 + 2) → ℝ`. -/
noncomputable def gaugeSystemPotential1 (z : Fin (6 + 2) → ℝ) : ℝ :=
  1 / 2 * (z 5 ^ 2 - (z 0 + 2 * z 1) * (z 0 + 2 * z 3))

theorem gaugeSystemPotential1_def (z : Fin (6 + 2) → ℝ) :
    gaugeSystemPotential1 z = 1 / 2 * (z 5 ^ 2 - (z 0 + 2 * z 1) * (z 0 + 2 * z 3)) := (rfl)

@[simp, grind =] theorem gaugeSystemPotential1_apply (z : Fin (6 + 2) → ℝ) :
    gaugeSystemPotential1 z = 1 / 2 * (z 5 ^ 2 - (z 0 + 2 * z 1) * (z 0 + 2 * z 3)) := (rfl)

/-- `gaugeSystemPotential1` is differentiable everywhere on `Fin (6 + 2) → ℝ`. -/
theorem differentiable_gaugeSystemPotential1 : Differentiable ℝ gaugeSystemPotential1 := by
  intro z
  have h5 : DifferentiableAt ℝ (fun y : Fin (6 + 2) → ℝ ↦ y 5 ^ 2) z := by
    rw [show (fun y : Fin (6 + 2) → ℝ ↦ y 5 ^ 2) = fun y ↦ y 5 * y 5 from funext fun y ↦ sq _]
    exact (gs_diff_coord 5 z).fun_mul (gs_diff_coord 5 z)
  have h01 : DifferentiableAt ℝ (fun y : Fin (6 + 2) → ℝ ↦ y 0 + 2 * y 1) z :=
    (gs_diff_coord 0 z).fun_add ((gs_diff_coord 1 z).const_mul 2)
  have h03 : DifferentiableAt ℝ (fun y : Fin (6 + 2) → ℝ ↦ y 0 + 2 * y 3) z :=
    (gs_diff_coord 0 z).fun_add ((gs_diff_coord 3 z).const_mul 2)
  rw [show gaugeSystemPotential1 = fun y : Fin (6 + 2) → ℝ ↦
      1 / 2 * (y 5 ^ 2 - (y 0 + 2 * y 1) * (y 0 + 2 * y 3)) from
      funext fun y ↦ gaugeSystemPotential1_apply y]
  exact (h5.fun_sub (h01.fun_mul h03)).const_mul (1 / 2)

/-- Coordinate partial derivatives of `gaugeSystemPotential1` for all `I : Fin (6 + 2)`. -/
theorem partialDeriv_gaugeSystemPotential1 (I : Fin (6 + 2)) (z : Fin (6 + 2) → ℝ) :
    partialDeriv I gaugeSystemPotential1 z =
      (![-(z 0 + z 1 + z 3), -(z 0 + 2 * z 3), 0, -(z 0 + 2 * z 1), 0, z 5, 0, 0] :
        Fin (6 + 2) → ℝ) I := by
  have h5 : DifferentiableAt ℝ (fun y : Fin (6 + 2) → ℝ ↦ y 5 ^ 2) z := by
    rw [show (fun y : Fin (6 + 2) → ℝ ↦ y 5 ^ 2) = fun y ↦ y 5 * y 5 from funext fun y ↦ sq _]
    exact (gs_diff_coord 5 z).fun_mul (gs_diff_coord 5 z)
  have h01 : DifferentiableAt ℝ (fun y : Fin (6 + 2) → ℝ ↦ y 0 + (2 : ℝ) * y 1) z :=
    (gs_diff_coord 0 z).fun_add ((gs_diff_coord 1 z).const_mul 2)
  have h03 : DifferentiableAt ℝ (fun y : Fin (6 + 2) → ℝ ↦ y 0 + (2 : ℝ) * y 3) z :=
    (gs_diff_coord 0 z).fun_add ((gs_diff_coord 3 z).const_mul 2)
  rw [show gaugeSystemPotential1 = fun y : Fin (6 + 2) → ℝ ↦
      (1 / 2 : ℝ) * (y 5 ^ 2 - (y 0 + (2 : ℝ) * y 1) * (y 0 + (2 : ℝ) * y 3)) from
      funext fun y ↦ gaugeSystemPotential1_apply y,
    partialDeriv_const_mul, partialDeriv_sub I h5 (h01.fun_mul h03),
    gs_pd_sq I (gs_diff_coord 5 z), partialDeriv_mul I h01 h03,
    partialDeriv_add I (gs_diff_coord 0 z) ((gs_diff_coord 1 z).const_mul 2),
    partialDeriv_add I (gs_diff_coord 0 z) ((gs_diff_coord 3 z).const_mul 2),
    partialDeriv_const_mul, partialDeriv_const_mul,
    gs_pd_coord I 0 z, gs_pd_coord I 1 z, gs_pd_coord I 3 z, gs_pd_coord I 5 z]
  fin_cases I <;> norm_num <;> ring

/-- Gradient vector of `gaugeSystemPotential1`. -/
theorem grad_gaugeSystemPotential1 (z : Fin (6 + 2) → ℝ) :
    grad gaugeSystemPotential1 z =
      ![-(z 0 + z 1 + z 3), -(z 0 + 2 * z 3), 0, -(z 0 + 2 * z 1), 0, z 5, 0, 0] := by
  ext I; rw [grad_apply, partialDeriv_gaugeSystemPotential1]

/-- Explicit formula for the first-extended Faddeev–Jackiw Lagrangian $\mathcal{L}^{(1)}(z, dz)$. -/
theorem faddeevJackiwLagrangian_gaugeSystem1 (z dz : Fin (6 + 2) → ℝ) :
    faddeevJackiwLagrangian gaugeSystemOneForm1 gaugeSystemPotential1 (z, dz) =
      (z 4 - z 5) * dz 1 + z 4 * dz 2 + z 5 * dz 3 +
        2 * (z 0 + z 1 + z 3) * dz 6 + (z 0 + z 1 + z 3 + z 4) * dz 7 -
        gaugeSystemPotential1 z := by
  rw [faddeevJackiwLagrangian_mk, dotProduct, Fin.sum_univ_add, Fin.sum_univ_six, Fin.sum_univ_two]
  simp only [gaugeSystemOneForm1_castAdd, gaugeSystemOneForm1_natAdd,
    gaugeSystemOneForm0_apply, gaugeSystemConstraintVec_apply,
    gaugeSystemConstraint1_apply, gaugeSystemConstraint2_apply, bnwPhys_apply, Fin.isValue]
  norm_num
  change ((z 4 - z 5) * dz 1 + z 4 * dz 2 + z 5 * dz 3) +
      (2 * (z 0 + z 1 + z 3) * dz 6 + (z 0 + z 1 + z 3 + z 4) * dz 7) = _
  ring

/-- On the constraint surface $\Omega^{(0)}_1(\mathrm{bnwPhys}\ z) = 0$ and
$\Omega^{(0)}_2(\mathrm{bnwPhys}\ z) = 0$, `gaugeSystemPotential1 z` agrees with
`bnwLift 2 gaugeSystemPotential0 z`. -/
theorem gaugeSystemPotential1_eq_bnwLift {z : Fin (6 + 2) → ℝ}
    (hΩ₁ : gaugeSystemConstraint1 (bnwPhys z) = 0)
    (hΩ₂ : gaugeSystemConstraint2 (bnwPhys z) = 0) :
    gaugeSystemPotential1 z = bnwLift 2 gaugeSystemPotential0 z := by
  have hp3 : z 4 = 0 := by
    have h := ((gaugeSystemConstraints_eq_zero_iff (bnwPhys z)).mp ⟨hΩ₁, hΩ₂⟩).2
    rw [bnwPhys_apply] at h; exact h
  rw [gaugeSystemPotential1_apply, bnwLift_apply, gaugeSystemPotential0_apply]
  simp only [bnwPhys_apply]
  change 1 / 2 * (z 5 ^ 2 - (z 0 + 2 * z 1) * (z 0 + 2 * z 3)) =
    1 / 2 * (z 4 ^ 2 + z 5 ^ 2 - 2 * z 4 * z 0 - (z 0 + 2 * z 1) * (z 0 + 2 * z 3))
  rw [hp3]; ring

/-- True skew-symmetric $8 \times 8$ first-extended symplectic matrix $f^{(1)}$ on `Fin (6 + 2)`
(with entry `(7, 4) = -1`). -/
def gaugeSystemSymplectic1 : Matrix (Fin (6 + 2)) (Fin (6 + 2)) ℝ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, -1, 1, 2, 1], ![0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 2, 1], ![0, 1, 1, 0, 0, 0, 0, 1], ![0, -1, 0, 1, 0, 0, 0, 0],
    ![-2, -2, 0, -2, 0, 0, 0, 0], ![-1, -1, 0, -1, -1, 0, 0, 0]]

theorem gaugeSystemSymplectic1_def : gaugeSystemSymplectic1 =
    Matrix.of ![![0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, -1, 1, 2, 1], ![0, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 2, 1], ![0, 1, 1, 0, 0, 0, 0, 1], ![0, -1, 0, 1, 0, 0, 0, 0],
      ![-2, -2, 0, -2, 0, 0, 0, 0], ![-1, -1, 0, -1, -1, 0, 0, 0]] := (rfl)

@[simp, grind =] theorem gaugeSystemSymplectic1_apply (I J : Fin (6 + 2)) :
    gaugeSystemSymplectic1 I J =
      (![![0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, -1, 1, 2, 1], ![0, 0, 0, 0, -1, 0, 0, 0],
        ![0, 0, 0, 0, 0, -1, 2, 1], ![0, 1, 1, 0, 0, 0, 0, 1], ![0, -1, 0, 1, 0, 0, 0, 0],
        ![-2, -2, 0, -2, 0, 0, 0, 0], ![-1, -1, 0, -1, -1, 0, 0, 0]] :
        Fin (6 + 2) → Fin (6 + 2) → ℝ) I J := (rfl)

/-- `faddeevJackiwMatrix gaugeSystemOneForm1 z` equals `gaugeSystemSymplectic1` everywhere. -/
theorem faddeevJackiwMatrix_gaugeSystemOneForm1 (z : Fin (6 + 2) → ℝ) :
    faddeevJackiwMatrix gaugeSystemOneForm1 z = gaugeSystemSymplectic1 := by
  ext I J; rw [gaugeSystemOneForm1_def]
  rcases gs_fin8_add_cases I with ⟨i, rfl⟩ | ⟨α, rfl⟩ <;>
    rcases gs_fin8_add_cases J with ⟨j, rfl⟩ | ⟨β, rfl⟩
  · rw [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_castAdd,
      faddeevJackiwMatrix_gaugeSystemOneForm0, gaugeSystemSymplectic0_apply,
      gaugeSystemSymplectic1_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd,
      partialDeriv_gaugeSystemConstraintVec, gaugeSystemSymplectic1_apply]
    fin_cases i <;> fin_cases β <;> norm_num
  · rw [faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_castAdd,
      partialDeriv_gaugeSystemConstraintVec, gaugeSystemSymplectic1_apply]
    fin_cases α <;> fin_cases j <;> norm_num
  · rw [faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd, gaugeSystemSymplectic1_apply]
    fin_cases α <;> fin_cases β <;> norm_num

private lemma gs_symplectic1_ker_iff (v : Fin (6 + 2) → ℝ) :
    gaugeSystemSymplectic1.mulVec v = 0 ↔
      ∃ c₁ c₂ : ℝ, v = c₁ • (![0, 0, 2, 0, 0, 0, 1, -2] : Fin (6 + 2) → ℝ) +
        c₂ • (![2, -1, 1, -1, 0, 0, 0, 0] : Fin (6 + 2) → ℝ) := by
  constructor
  · intro hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
    have h4 := congrFun hv 4; have h5 := congrFun hv 5; have h6 := congrFun hv 6
    simp only [Matrix.mulVec, dotProduct, gs_sum_fin8, gaugeSystemSymplectic1_apply,
      Fin.isValue, Pi.zero_apply] at h0 h1 h2 h4 h5 h6
    norm_num at h0 h1 h2 h4 h5 h6
    refine ⟨v 6, -v 1, ?_⟩
    ext I; fin_cases I <;>
      (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
       first | (norm_num; done) | (norm_num; linarith))
  · rintro ⟨c₁, c₂, rfl⟩; ext I
    simp only [Matrix.mulVec, dotProduct, gs_sum_fin8, gaugeSystemSymplectic1_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    fin_cases I <;> first | (norm_num; done) | (norm_num; ring)

/-- `gaugeSystemSymplectic1` remains singular (`det = 0`) after incorporating all internal
constraints, signaling the presence of gauge symmetry. -/
theorem det_gaugeSystemSymplectic1 : gaugeSystemSymplectic1.det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨![0, 0, 2, 0, 0, 0, 1, -2], ?_, ?_⟩
  · intro h; have h6 := congrFun h 6; norm_num at h6
  · exact (gs_symplectic1_ker_iff _).mpr ⟨1, 0, by simp⟩

/-- `gaugeSystemSymplectic1` has rank `6` (2-dimensional kernel). -/
theorem rank_gaugeSystemSymplectic1 : gaugeSystemSymplectic1.rank = 6 := by
  let b : Fin 2 → Fin (6 + 2) → ℝ :=
    ![![0, 0, 2, 0, 0, 0, 1, -2], ![2, -1, 1, -1, 0, 0, 0, 0]]
  have hb : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    have h1 := congrFun hc 1; have h6 := congrFun hc 6
    simp only [Fin.sum_univ_two, b, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h6
    norm_num at h1 h6
    fin_cases α <;> simp <;> linarith
  refine gs_rank_eq_of_ker_basis gaugeSystemSymplectic1 b hb fun v ↦ ?_
  rw [gs_symplectic1_ker_iff]
  exact ⟨fun ⟨c₁, c₂, hv⟩ ↦ ⟨![c₁, c₂], by rw [Fin.sum_univ_two]; exact hv⟩,
    fun ⟨c, hv⟩ ↦ ⟨c 0, c 1, by rw [Fin.sum_univ_two] at hv; exact hv⟩⟩

/-- Displayed $8 \times 8$ matrix in the source text with `0` instead of `-1` at `(7, 4)`. -/
def gaugeSystemPaperEq42Matrix : Matrix (Fin (6 + 2)) (Fin (6 + 2)) ℝ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, -1, 1, 2, 1], ![0, 0, 0, 0, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 2, 1], ![0, 1, 1, 0, 0, 0, 0, 1], ![0, -1, 0, 1, 0, 0, 0, 0],
    ![-2, -2, 0, -2, 0, 0, 0, 0], ![-1, -1, 0, -1, 0, 0, 0, 0]]

theorem gaugeSystemPaperEq42Matrix_def : gaugeSystemPaperEq42Matrix =
    Matrix.of ![![0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, -1, 1, 2, 1], ![0, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 2, 1], ![0, 1, 1, 0, 0, 0, 0, 1], ![0, -1, 0, 1, 0, 0, 0, 0],
      ![-2, -2, 0, -2, 0, 0, 0, 0], ![-1, -1, 0, -1, 0, 0, 0, 0]] := (rfl)

@[simp, grind =] theorem gaugeSystemPaperEq42Matrix_apply (I J : Fin (6 + 2)) :
    gaugeSystemPaperEq42Matrix I J =
      (![![0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, -1, 1, 2, 1], ![0, 0, 0, 0, -1, 0, 0, 0],
        ![0, 0, 0, 0, 0, -1, 2, 1], ![0, 1, 1, 0, 0, 0, 0, 1], ![0, -1, 0, 1, 0, 0, 0, 0],
        ![-2, -2, 0, -2, 0, 0, 0, 0], ![-1, -1, 0, -1, 0, 0, 0, 0]] :
        Fin (6 + 2) → Fin (6 + 2) → ℝ) I J := (rfl)

/-- `faddeevJackiwMatrix gaugeSystemOneForm1 z` differs from `gaugeSystemPaperEq42Matrix` at
entry `(7, 4)`. -/
theorem faddeevJackiwMatrix_gaugeSystemOneForm1_ne_paperEq42 (z : Fin (6 + 2) → ℝ) :
    faddeevJackiwMatrix gaugeSystemOneForm1 z ≠ gaugeSystemPaperEq42Matrix := by
  rw [faddeevJackiwMatrix_gaugeSystemOneForm1]
  intro h; have h74 := congrFun (congrFun h 7) 4
  norm_num [gaugeSystemSymplectic1_apply, gaugeSystemPaperEq42Matrix_apply] at h74

/-- `gaugeSystemPaperEq42Matrix` fails to be skew-symmetric (`(4, 7) = 1` whereas `(7, 4) = 0`). -/
theorem transpose_gaugeSystemPaperEq42Matrix_ne_neg :
    gaugeSystemPaperEq42Matrix.transpose ≠ -gaugeSystemPaperEq42Matrix := by
  intro h; have h74 := congrFun (congrFun h 7) 4
  norm_num [Matrix.transpose_apply, gaugeSystemPaperEq42Matrix_apply] at h74

/-- Whereas the true symplectic matrix `gaugeSystemSymplectic1` annihilates the left gauge mode
$(0, 0, 2, 0, 0, 0, 1, -2)$, `gaugeSystemPaperEq42Matrix.transpose` does not. -/
theorem transpose_gaugeSystemSymplectic1_mulVec_gaugeMode1 :
    gaugeSystemSymplectic1.transpose.mulVec ![0, 0, 2, 0, 0, 0, 1, -2] = 0 := by
  rw [← faddeevJackiwMatrix_gaugeSystemOneForm1 0,
    faddeevJackiwMatrix_transpose_mulVec_eq_zero_iff, faddeevJackiwMatrix_gaugeSystemOneForm1]
  exact (gs_symplectic1_ker_iff _).mpr ⟨1, 0, by simp⟩

/-- `gaugeSystemPaperEq42Matrix` fails to annihilate the left gauge mode
$(0, 0, 2, 0, 0, 0, 1, -2)$ on the left (`(f^{(1)}_{\mathrm{eq.42}})^T v^{(1)}_1 \neq 0`). -/
theorem transpose_gaugeSystemPaperEq42Matrix_mulVec_gaugeMode1_ne_zero :
    gaugeSystemPaperEq42Matrix.transpose.mulVec ![0, 0, 2, 0, 0, 0, 1, -2] ≠ 0 := by
  intro h; have h4 := congrFun h 4
  simp only [Matrix.mulVec, dotProduct, gs_sum_fin8, Matrix.transpose_apply,
    gaugeSystemPaperEq42Matrix_apply, Pi.zero_apply] at h4
  norm_num at h4

/-- Row-vector contraction `(v^{(1)}_1)^T f^{(1)}_{\mathrm{eq.42}}` is nonzero. -/
theorem vecMul_gaugeMode1_gaugeSystemPaperEq42Matrix_ne_zero :
    Matrix.vecMul ![0, 0, 2, 0, 0, 0, 1, -2] gaugeSystemPaperEq42Matrix ≠ 0 := by
  rw [← Matrix.mulVec_transpose]
  exact transpose_gaugeSystemPaperEq42Matrix_mulVec_gaugeMode1_ne_zero

end ExtendedSystem

end Papers.arxiv_2311_09407
