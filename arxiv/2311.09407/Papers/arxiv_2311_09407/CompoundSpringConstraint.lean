module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Paulin Fuente, Carlos Manuel López
   Arellano, Jaime Manuel Cabrera, "Singular Lagrangians and the Faddeev-Jackiw Formalism in
   Classical Mechanics", arXiv:2311.09407 (v2), https://arxiv.org/abs/2311.09407, DOI:
   https://doi.org/10.1007/s10773-024-05626-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.ConstraintReduction
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Compound Spring System: Constraint Extraction and Liao–Huang Consistency

Formalization under standard Lean axioms of the singular Lagrangian, first-order Faddeev–Jackiw
linearization, initial symplectic matrix, zero-mode constraint extraction, reduced phase-space
parametrization, and Liao–Huang consistency analysis of the compound spring system in Section 2.1
of Jorge Mauricio Paulin Fuentes, Carlos Manuel López Arellano, and Jaime Manuel Cabrera,
*Singular Lagrangians and the Faddeev-Jackiw Formalism in Classical Mechanics*
(`Main.tex`, `arXiv:2311.09407v2`).

## Main declarations

- **Second-order singular Lagrangian**: `compoundSpringLagrangian`,
  `lagrangianMomentum_compoundSpringLagrangian`, `grad_compoundSpringLagrangian_pos`,
  `velocityHessianMatrix_compoundSpringLagrangian`,
  `det_velocityHessianMatrix_compoundSpringLagrangian`,
  `isSingularLagrangian_compoundSpringLagrangian`.
- **First-order linearization & Legendre recovery**: `compoundSpringOneForm0`,
  `compoundSpringPotential0`, `partialDeriv_compoundSpringPotential0`,
  `faddeevJackiwLagrangian_compoundSpring0`,
  `partialDeriv_faddeevJackiwLagrangian_compoundSpring0_eq_zero_iff`,
  `faddeevJackiwLagrangian_compoundSpring0_recover`.
- **Initial symplectic matrix & constraint**: `compoundSpringSymplectic0`,
  `faddeevJackiwMatrix_compoundSpringOneForm0`, `det_compoundSpringSymplectic0`,
  `compoundSpringZeroMode0`, `mulVec_compoundSpringSymplectic0_eq_zero_iff`,
  `transpose_mulVec_compoundSpringSymplectic0_eq_zero_iff`, `rank_compoundSpringSymplectic0`,
  `compoundSpringConstraint`, `partialDeriv_compoundSpringConstraint`,
  `compoundSpringConstraintVec`, `zeroModeConstraint_compoundSpring0`,
  `compoundSpringConstraint_eq_zero_of_mulVec_eq_grad`, `compoundSpringConstraintEquiv`.
- **Liao–Huang consistency & fourth-row analysis**: `compoundSpringLiaoHuangMatrix`,
  `liaoHuangMatrix_compoundSpring0`, `rank_compoundSpringLiaoHuangMatrix`,
  `compoundSpringLiaoHuangMode`, `transpose_mulVec_compoundSpringLiaoHuangMatrix_eq_zero_iff`,
  `dotProduct_compoundSpringLiaoHuangMode_liaoHuangVec`,
  `dotProduct_compoundSpringLiaoHuangMode_liaoHuangVec_of_constraint`,
  `compoundSpringPaperEq12Matrix`, `liaoHuangMatrix_compoundSpring0_ne_paperEq12`,
  `liaoHuangMatrix_compoundSpring0_benchmark_ne_paperEq12`, `rank_compoundSpringPaperEq12Matrix`.

## Source correspondence

From `Main.tex` (`arXiv:2311.09407v2`, Section 2.1): `\label{2}` &
Footnote 2 (`compoundSpringLagrangian`, `isSingularLagrangian_compoundSpringLagrangian`);
`\label{1}`, `\label{4}` (`compoundSpringOneForm0`, `compoundSpringPotential0`,
`faddeevJackiwLagrangian_compoundSpring0_recover`); `\label{5}`–`\label{8}`
(`compoundSpringSymplectic0`, `compoundSpringZeroMode0`, `compoundSpringConstraint`,
`compoundSpringConstraintEquiv`); `\label{9}`–`\label{13}` (`compoundSpringLiaoHuangMatrix`,
`compoundSpringLiaoHuangMode`,
`dotProduct_compoundSpringLiaoHuangMode_liaoHuangVec_of_constraint`).

In Eq. `(12)` (`Main.tex`, `arXiv:2311.09407v2`, lines 203–216), row $4$ of $\tilde{f}^{(1)}$
is printed as $(1, 1, 0)$ rather than $\partial \Omega^{(0)}_1 / \partial \xi = (k_1, -k_2, 0)$;
both the repaired matrix `compoundSpringLiaoHuangMatrix` and the comparison with the printed
matrix `compoundSpringPaperEq12Matrix` (`liaoHuangMatrix_compoundSpring0_ne_paperEq12`,
`liaoHuangMatrix_compoundSpring0_benchmark_ne_paperEq12`, `rank_compoundSpringPaperEq12Matrix`)
are formalized here.
-/

public section
namespace Papers.arxiv_2311_09407
open Dynamics PaperLib.Dynamics
open scoped Matrix

private lemma cs_diff_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
  differentiableAt_apply (𝕜 := ℝ) j x

private lemma cs_diff_sub_sq {n : ℕ} (j : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (y j - c) ^ 2) x := by
  rw [show (fun y : Fin n → ℝ ↦ (y j - c) ^ 2) = fun y ↦ (y j - c) * (y j - c) from
    funext fun y ↦ sq (y j - c)]
  have hsub := (cs_diff_coord j x).fun_sub (differentiableAt_const c)
  exact hsub.fun_mul hsub

private lemma cs_pd_sub_sq {n : ℕ} (i j : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ (y j - c) ^ 2) x =
      if i = j then 2 * (x j - c) else 0 := by
  have hsub := (cs_diff_coord j x).fun_sub (differentiableAt_const c)
  rw [show (fun y : Fin n → ℝ ↦ (y j - c) ^ 2) = fun y ↦ (y j - c) * (y j - c) from
      funext fun y ↦ sq (y j - c), partialDeriv_mul i hsub hsub,
    partialDeriv_sub i (cs_diff_coord j x) (differentiableAt_const c), partialDeriv_const]
  by_cases hij : i = j
  · subst hij; simp only [partialDeriv_coord_self, ↓reduceIte]; ring
  · simp only [partialDeriv_coord_of_ne hij, hij, ↓reduceIte]; ring

private lemma cs_pd_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [partialDeriv_coord_self]; simp
  · rw [partialDeriv_coord_of_ne hij]; simp [hij]

private lemma cs_diff_gen_pot {n : ℕ} (i₀ i₁ i₂ : Fin n) (a b c₀ c₁ l₁ l₂ : ℝ)
    (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦
      a * (y i₂ - 0) ^ 2 - b * (y i₀ + y i₁) +
        c₀ * (y i₀ - l₁) ^ 2 + c₁ * (y i₁ - l₂) ^ 2) x :=
  ((((cs_diff_sub_sq i₂ 0 x).const_mul a).fun_sub
    (((cs_diff_coord i₀ x).fun_add (cs_diff_coord i₁ x)).const_mul b)).fun_add
    ((cs_diff_sub_sq i₀ l₁ x).const_mul c₀)).fun_add ((cs_diff_sub_sq i₁ l₂ x).const_mul c₁)

private lemma cs_pd_gen_pot {n : ℕ} (i i₀ i₁ i₂ : Fin n) (a b c₀ c₁ l₁ l₂ : ℝ)
    (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦
      a * (y i₂ - 0) ^ 2 - b * (y i₀ + y i₁) +
        c₀ * (y i₀ - l₁) ^ 2 + c₁ * (y i₁ - l₂) ^ 2) x =
      a * (if i = i₂ then 2 * x i₂ else 0) -
        b * ((if i = i₀ then 1 else 0) + (if i = i₁ then 1 else 0)) +
        c₀ * (if i = i₀ then 2 * (x i₀ - l₁) else 0) +
        c₁ * (if i = i₁ then 2 * (x i₁ - l₂) else 0) := by
  have ht1 := (cs_diff_sub_sq i₂ 0 x).const_mul a
  have ht2 := ((cs_diff_coord i₀ x).fun_add (cs_diff_coord i₁ x)).const_mul b
  have ht3 := (cs_diff_sub_sq i₀ l₁ x).const_mul c₀
  have ht4 := (cs_diff_sub_sq i₁ l₂ x).const_mul c₁
  rw [partialDeriv_add i ((ht1.fun_sub ht2).fun_add ht3) ht4,
    partialDeriv_add i (ht1.fun_sub ht2) ht3, partialDeriv_sub i ht1 ht2,
    partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_const_mul, partialDeriv_add i (cs_diff_coord i₀ x) (cs_diff_coord i₁ x),
    cs_pd_sub_sq i i₂ 0 x, cs_pd_sub_sq i i₀ l₁ x, cs_pd_sub_sq i i₁ l₂ x,
    cs_pd_coord i i₀ x, cs_pd_coord i i₁ x, sub_zero]

private lemma cs_fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma cs_fin4_cases (K : Fin (3 + 1)) :
    K = Fin.castAdd 1 0 ∨ K = Fin.castAdd 1 1 ∨
      K = Fin.castAdd 1 2 ∨ K = Fin.natAdd 3 0 := by
  fin_cases K <;> decide

private lemma cs_rank_eq_two {m : ℕ} (A : Matrix (Fin m) (Fin 3) ℝ) {v : Fin 3 → ℝ}
    (hv : A.mulVec v = 0) (hv0 : v 0 ≠ 0) (r : Fin 2 → Fin m) (c : Fin 2 → Fin 3)
    (hdet : (A.submatrix r c).det ≠ 0) : A.rank = 2 := by
  apply le_antisymm
  · have hdim := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hdim
    have hmem : v ∈ LinearMap.ker A.mulVecLin := by rw [LinearMap.mem_ker]; exact hv
    have hne : LinearMap.ker A.mulVecLin ≠ ⊥ := fun hbot ↦ by
      rw [Submodule.eq_bot_iff] at hbot; exact hv0 (congrFun (hbot v hmem) 0)
    have hpos := Submodule.one_le_finrank_iff.mpr hne
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ 2; omega
  · calc 2 = (A.submatrix r c).rank := by
          rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
      _ ≤ A.rank := A.rank_submatrix_le r c

/-! ### 1. Second-order singular Lagrangian, conjugate momenta, and velocity Hessian -/

section SecondOrder

/-- Second-order Lagrangian of a mass `m` attached to two coupled springs under gravity `g`. -/
noncomputable def compoundSpringLagrangian (m g k₁ k₂ l₁ l₂ : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  m / 2 * (x.2 0 + x.2 1) ^ 2 + m * g * (x.1 0 + x.1 1) -
    k₁ / 2 * (x.1 0 - l₁) ^ 2 - k₂ / 2 * (x.1 1 - l₂) ^ 2

theorem compoundSpringLagrangian_def (m g k₁ k₂ l₁ l₂ : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    compoundSpringLagrangian m g k₁ k₂ l₁ l₂ x =
      m / 2 * (x.2 0 + x.2 1) ^ 2 + m * g * (x.1 0 + x.1 1) -
        k₁ / 2 * (x.1 0 - l₁) ^ 2 - k₂ / 2 * (x.1 1 - l₂) ^ 2 := by rfl

@[simp, grind =]
theorem compoundSpringLagrangian_mk (m g k₁ k₂ l₁ l₂ : ℝ) (q v : Fin 2 → ℝ) :
    compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (q, v) =
      m / 2 * (v 0 + v 1) ^ 2 + m * g * (q 0 + q 1) -
        k₁ / 2 * (q 0 - l₁) ^ 2 - k₂ / 2 * (q 1 - l₂) ^ 2 := by rfl

private lemma cs_pd_vel_sum (j : Fin 2) (u : Fin 2 → ℝ) :
    partialDeriv j (fun w : Fin 2 → ℝ ↦ w 0 + w 1) u = 1 := by
  rw [partialDeriv_add j (cs_diff_coord 0 u) (cs_diff_coord 1 u),
    cs_pd_coord j 0 u, cs_pd_coord j 1 u]
  fin_cases j <;> norm_num

/-- Conjugate momentum vector of `compoundSpringLagrangian`. -/
theorem lagrangianMomentum_compoundSpringLagrangian (m g k₁ k₂ l₁ l₂ : ℝ) (q v : Fin 2 → ℝ) :
    lagrangianMomentum (compoundSpringLagrangian m g k₁ k₂ l₁ l₂) q v =
      ![m * (v 0 + v 1), m * (v 0 + v 1)] := by
  ext j; rw [lagrangianMomentum_apply]
  let c : ℝ := m * g * (q 0 + q 1) - k₁ / 2 * (q 0 - l₁) ^ 2 - k₂ / 2 * (q 1 - l₂) ^ 2
  have hds := (cs_diff_coord 0 v).fun_add (cs_diff_coord 1 v)
  rw [show (fun u : Fin 2 → ℝ ↦ compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (q, u)) =
      fun u ↦ (m / 2) * ((u 0 + u 1) * (u 0 + u 1)) + c from funext fun u ↦ by
      rw [compoundSpringLagrangian_mk]; dsimp [c]; ring,
    partialDeriv_add j ((hds.fun_mul hds).const_mul _) (differentiableAt_const c),
    partialDeriv_const, add_zero, partialDeriv_const_mul, partialDeriv_mul j hds hds,
    cs_pd_vel_sum j v]
  fin_cases j <;> simp <;> ring

/-- Generalized force gradient of `compoundSpringLagrangian` with respect to position `q`. -/
theorem grad_compoundSpringLagrangian_pos (m g k₁ k₂ l₁ l₂ : ℝ) (q v : Fin 2 → ℝ) :
    grad (fun y ↦ compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (y, v)) q =
      ![m * g - k₁ * (q 0 - l₁), m * g - k₂ * (q 1 - l₂)] := by
  ext j; rw [grad_apply]; let c : ℝ := m / 2 * (v 0 + v 1) ^ 2
  rw [show (fun y : Fin 2 → ℝ ↦ compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (y, v)) =
      fun y ↦ c + (0 * (y 0 - 0) ^ 2 - (-m * g) * (y 0 + y 1) +
        (-k₁ / 2) * (y 0 - l₁) ^ 2 + (-k₂ / 2) * (y 1 - l₂) ^ 2) from
      funext fun y ↦ by rw [compoundSpringLagrangian_mk]; dsimp [c]; ring,
    partialDeriv_add j (differentiableAt_const c) (cs_diff_gen_pot 0 1 0 _ _ _ _ _ _ q),
    partialDeriv_const, zero_add, cs_pd_gen_pot j 0 1 0]
  fin_cases j <;> simp <;> ring

/-- Every entry of the $2 \times 2$ velocity Hessian of `compoundSpringLagrangian` equals `m`. -/
theorem velocityHessianMatrix_compoundSpringLagrangian (m g k₁ k₂ l₁ l₂ : ℝ) (q v : Fin 2 → ℝ) :
    velocityHessianMatrix (compoundSpringLagrangian m g k₁ k₂ l₁ l₂) q v =
      Matrix.of fun _ _ : Fin 2 ↦ m := by
  ext i j; rw [velocityHessianMatrix_apply, Matrix.of_apply]
  rw [show (fun u : Fin 2 → ℝ ↦
      partialDeriv j (fun w ↦ compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (q, w)) u) =
      fun u ↦ m * (u 0 + u 1) from funext fun u ↦ by
      rw [← lagrangianMomentum_apply, lagrangianMomentum_compoundSpringLagrangian]
      fin_cases j <;> rfl, partialDeriv_const_mul, cs_pd_vel_sum i v, mul_one]

/-- The velocity Hessian determinant of `compoundSpringLagrangian` vanishes identically. -/
theorem det_velocityHessianMatrix_compoundSpringLagrangian (m g k₁ k₂ l₁ l₂ : ℝ)
    (q v : Fin 2 → ℝ) :
    (velocityHessianMatrix (compoundSpringLagrangian m g k₁ k₂ l₁ l₂) q v).det = 0 := by
  rw [velocityHessianMatrix_compoundSpringLagrangian, Matrix.det_fin_two]; simp

/-- `compoundSpringLagrangian` is unconditionally singular for all `m, g, k₁, k₂, l₁, l₂ : ℝ`. -/
theorem isSingularLagrangian_compoundSpringLagrangian (m g k₁ k₂ l₁ l₂ : ℝ) :
    IsSingularLagrangian (compoundSpringLagrangian m g k₁ k₂ l₁ l₂) :=
  isSingularLagrangian_iff.mpr
    (det_velocityHessianMatrix_compoundSpringLagrangian m g k₁ k₂ l₁ l₂)

end SecondOrder

/-! ### 2. First-order Faddeev–Jackiw linearization and Legendre recovery -/

section FirstOrderLinearization

/-- Initial canonical one-form $a^{(0)}(\xi) = (\xi_2, \xi_2, 0)$ on `Fin 3 → ℝ`. -/
def compoundSpringOneForm0 (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ξ 2, ξ 2, 0]

theorem compoundSpringOneForm0_def (ξ : Fin 3 → ℝ) :
    compoundSpringOneForm0 ξ = ![ξ 2, ξ 2, 0] := by rfl

@[simp, grind =]
theorem compoundSpringOneForm0_apply (ξ : Fin 3 → ℝ) (i : Fin 3) :
    compoundSpringOneForm0 ξ i = (![ξ 2, ξ 2, 0] : Fin 3 → ℝ) i := by rfl

/-- Initial symplectic potential $V^{(0)}(\xi)$ on `Fin 3 → ℝ`. -/
noncomputable def compoundSpringPotential0 (m g k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) : ℝ :=
  ξ 2 ^ 2 / (2 * m) - m * g * (ξ 0 + ξ 1) +
    k₁ / 2 * (ξ 0 - l₁) ^ 2 + k₂ / 2 * (ξ 1 - l₂) ^ 2

theorem compoundSpringPotential0_def (m g k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) :
    compoundSpringPotential0 m g k₁ k₂ l₁ l₂ ξ =
      ξ 2 ^ 2 / (2 * m) - m * g * (ξ 0 + ξ 1) +
        k₁ / 2 * (ξ 0 - l₁) ^ 2 + k₂ / 2 * (ξ 1 - l₂) ^ 2 := by rfl

@[simp, grind =]
theorem compoundSpringPotential0_apply (m g k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) :
    compoundSpringPotential0 m g k₁ k₂ l₁ l₂ ξ =
      ξ 2 ^ 2 / (2 * m) - m * g * (ξ 0 + ξ 1) +
        k₁ / 2 * (ξ 0 - l₁) ^ 2 + k₂ / 2 * (ξ 1 - l₂) ^ 2 := by rfl

private lemma cs_potential0_eq (m g k₁ k₂ l₁ l₂ : ℝ) :
    compoundSpringPotential0 m g k₁ k₂ l₁ l₂ = fun y ↦
      (2 * m)⁻¹ * (y 2 - 0) ^ 2 - (m * g) * (y 0 + y 1) +
        (k₁ / 2) * (y 0 - l₁) ^ 2 + (k₂ / 2) * (y 1 - l₂) ^ 2 :=
  funext fun y ↦ by rw [compoundSpringPotential0_apply]; ring

/-- Partial derivatives of the initial symplectic potential `compoundSpringPotential0`. -/
theorem partialDeriv_compoundSpringPotential0 (i : Fin 3) (m g k₁ k₂ l₁ l₂ : ℝ)
    (ξ : Fin 3 → ℝ) :
    partialDeriv i (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) ξ =
      (2 * m)⁻¹ * (if i = 2 then 2 * ξ 2 else 0) -
        m * g * ((if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)) +
        k₁ / 2 * (if i = 0 then 2 * (ξ 0 - l₁) else 0) +
        k₂ / 2 * (if i = 1 then 2 * (ξ 1 - l₂) else 0) := by
  rw [cs_potential0_eq, cs_pd_gen_pot i 0 1 2]

/-- Explicit evaluation $\mathcal{L}^{(0)}(\xi, v) = \xi_2(v_0 + v_1) - V^{(0)}(\xi)$. -/
theorem faddeevJackiwLagrangian_compoundSpring0 (m g k₁ k₂ l₁ l₂ : ℝ) (ξ v : Fin 3 → ℝ) :
    faddeevJackiwLagrangian compoundSpringOneForm0
        (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) (ξ, v) =
      ξ 2 * (v 0 + v 1) - compoundSpringPotential0 m g k₁ k₂ l₁ l₂ ξ := by
  rw [faddeevJackiwLagrangian_mk, dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, compoundSpringOneForm0_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    zero_mul, add_zero]
  ring

/-- Stationarity of `faddeevJackiwLagrangian` with respect to `ξ 2` when `m ≠ 0`. -/
theorem partialDeriv_faddeevJackiwLagrangian_compoundSpring0_eq_zero_iff {m : ℝ} (hm : m ≠ 0)
    (g k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) (v : Fin 2 → ℝ) (vp : ℝ) :
    partialDeriv 2 (fun y ↦ faddeevJackiwLagrangian compoundSpringOneForm0
        (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) (y, ![v 0, v 1, vp])) ξ = 0 ↔
      ξ 2 = m * (v 0 + v 1) := by
  have hdiff : DifferentiableAt ℝ (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) ξ := by
    rw [cs_potential0_eq]; exact cs_diff_gen_pot 0 1 2 _ _ _ _ _ _ ξ
  rw [show (fun y ↦ faddeevJackiwLagrangian compoundSpringOneForm0
      (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) (y, ![v 0, v 1, vp])) =
      fun y ↦ (v 0 + v 1) * y 2 - compoundSpringPotential0 m g k₁ k₂ l₁ l₂ y from
      funext fun y ↦ by
        rw [faddeevJackiwLagrangian_compoundSpring0]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
    partialDeriv_sub 2 ((cs_diff_coord 2 ξ).const_mul _) hdiff,
    partialDeriv_const_mul, partialDeriv_coord_self, mul_one,
    partialDeriv_compoundSpringPotential0 2]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero, mul_zero, sub_zero]
  rw [show (2 * m)⁻¹ * (2 * ξ 2) = ξ 2 / m by field_simp [hm], sub_eq_zero]
  exact ⟨fun h ↦ by
      calc ξ 2 = m * (ξ 2 / m) := by field_simp [hm]
        _ = m * (v 0 + v 1) := by rw [← h],
    fun h ↦ by rw [h, mul_div_cancel_left₀ _ hm]⟩

/-- Substituting `ξ = ![x 0, x 1, m * (v 0 + v 1)]` recovers `compoundSpringLagrangian`. -/
theorem faddeevJackiwLagrangian_compoundSpring0_recover (m g k₁ k₂ l₁ l₂ : ℝ)
    (x v : Fin 2 → ℝ) (vp : ℝ) :
    faddeevJackiwLagrangian compoundSpringOneForm0 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂)
        (![x 0, x 1, m * (v 0 + v 1)], ![v 0, v 1, vp]) =
      compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (x, v) := by
  rw [faddeevJackiwLagrangian_compoundSpring0, compoundSpringPotential0_apply,
    compoundSpringLagrangian_mk]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  by_cases hm : m = 0
  · subst hm; ring
  · field_simp [hm]; ring

end FirstOrderLinearization

/-! ### 3. Initial symplectic matrix, rank, zero mode, and secondary constraint -/

section InitialSymplecticAndConstraint

/-- Initial $3 \times 3$ Faddeev–Jackiw symplectic matrix $f^{(0)}$. -/
def compoundSpringSymplectic0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∨ i = 1) ∧ j = 2 then -1 else if i = 2 ∧ (j = 0 ∨ j = 1) then 1 else 0

theorem compoundSpringSymplectic0_def :
    compoundSpringSymplectic0 = Matrix.of fun i j ↦
      if (i = 0 ∨ i = 1) ∧ j = 2 then -1 else if i = 2 ∧ (j = 0 ∨ j = 1) then 1 else 0 := by rfl

@[simp, grind =]
theorem compoundSpringSymplectic0_apply (i j : Fin 3) :
    compoundSpringSymplectic0 i j =
      if (i = 0 ∨ i = 1) ∧ j = 2 then -1 else if i = 2 ∧ (j = 0 ∨ j = 1) then 1 else 0 := by rfl

/-- `faddeevJackiwMatrix compoundSpringOneForm0 ξ = compoundSpringSymplectic0` for all `ξ`. -/
theorem faddeevJackiwMatrix_compoundSpringOneForm0 (ξ : Fin 3 → ℝ) :
    faddeevJackiwMatrix compoundSpringOneForm0 ξ = compoundSpringSymplectic0 := by
  ext i j; rw [faddeevJackiwMatrix_apply, compoundSpringSymplectic0_apply]
  rcases cs_fin3_cases i with rfl | rfl | rfl <;>
    rcases cs_fin3_cases j with rfl | rfl | rfl <;>
    (simp only [compoundSpringOneForm0_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      cs_pd_coord, partialDeriv_const]; norm_num)

/-- `compoundSpringSymplectic0` has vanishing determinant. -/
theorem det_compoundSpringSymplectic0 : compoundSpringSymplectic0.det = 0 := by
  rw [Matrix.det_fin_three]; norm_num [compoundSpringSymplectic0_apply]

/-- Zero mode $v^{(0)}_1 = (-1, 1, 0)$ of `compoundSpringSymplectic0`. -/
def compoundSpringZeroMode0 : Fin 3 → ℝ :=
  ![-1, 1, 0]

theorem compoundSpringZeroMode0_def : compoundSpringZeroMode0 = ![-1, 1, 0] := by rfl

@[simp, grind =]
theorem compoundSpringZeroMode0_apply (i : Fin 3) :
    compoundSpringZeroMode0 i = (![-1, 1, 0] : Fin 3 → ℝ) i := by rfl

/-- Right nullspace characterization of `compoundSpringSymplectic0`. -/
theorem mulVec_compoundSpringSymplectic0_eq_zero_iff (v : Fin 3 → ℝ) :
    compoundSpringSymplectic0.mulVec v = 0 ↔ ∃ c : ℝ, v = c • compoundSpringZeroMode0 := by
  constructor
  · intro hv; have h0 := congrFun hv 0; have h2 := congrFun hv 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, compoundSpringSymplectic0_apply,
      Fin.isValue, Pi.zero_apply] at h0 h2
    norm_num at h0 h2
    exact ⟨-v 0, by ext i; fin_cases i <;> simp [compoundSpringZeroMode0_def] <;> linarith⟩
  · rintro ⟨c, rfl⟩; ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, compoundSpringSymplectic0_apply]

/-- Left nullspace characterization of `compoundSpringSymplectic0`. -/
theorem transpose_mulVec_compoundSpringSymplectic0_eq_zero_iff (v : Fin 3 → ℝ) :
    compoundSpringSymplectic0.transpose.mulVec v = 0 ↔
      ∃ c : ℝ, v = c • compoundSpringZeroMode0 := by
  rw [← faddeevJackiwMatrix_compoundSpringOneForm0 0,
    faddeevJackiwMatrix_transpose_mulVec_eq_zero_iff,
    faddeevJackiwMatrix_compoundSpringOneForm0, mulVec_compoundSpringSymplectic0_eq_zero_iff]

/-- `compoundSpringSymplectic0` has rank $2$. -/
theorem rank_compoundSpringSymplectic0 : compoundSpringSymplectic0.rank = 2 :=
  cs_rank_eq_two compoundSpringSymplectic0
    ((mulVec_compoundSpringSymplectic0_eq_zero_iff _).mpr ⟨1, (one_smul ℝ _).symm⟩)
    (by norm_num) ![0, 2] ![0, 2]
    (by rw [Matrix.det_fin_two]; norm_num [compoundSpringSymplectic0_apply])

/-- Hooke force-balance constraint $\Omega^{(0)}_1(\xi) = k_1(\xi_0 - l_1) - k_2(\xi_1 - l_2)$. -/
def compoundSpringConstraint (k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) : ℝ :=
  k₁ * (ξ 0 - l₁) - k₂ * (ξ 1 - l₂)

theorem compoundSpringConstraint_def (k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) :
    compoundSpringConstraint k₁ k₂ l₁ l₂ ξ = k₁ * (ξ 0 - l₁) - k₂ * (ξ 1 - l₂) := by rfl

@[simp, grind =]
theorem compoundSpringConstraint_apply (k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) :
    compoundSpringConstraint k₁ k₂ l₁ l₂ ξ = k₁ * (ξ 0 - l₁) - k₂ * (ξ 1 - l₂) := by rfl

/-- Partial derivatives of `compoundSpringConstraint` with respect to `ξ = (x₁, x₂, p₁)`. -/
theorem partialDeriv_compoundSpringConstraint (k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) (j : Fin 3) :
    partialDeriv j (compoundSpringConstraint k₁ k₂ l₁ l₂) ξ = (![k₁, -k₂, 0] : Fin 3 → ℝ) j := by
  rw [show compoundSpringConstraint k₁ k₂ l₁ l₂ =
      fun y ↦ k₁ * y 0 - k₂ * y 1 + (-k₁ * l₁ + k₂ * l₂) from
    funext fun y ↦ by rw [compoundSpringConstraint_apply]; ring, partialDeriv_add j
      (((cs_diff_coord 0 ξ).const_mul k₁).fun_sub ((cs_diff_coord 1 ξ).const_mul k₂))
      (differentiableAt_const _), partialDeriv_const, add_zero,
    partialDeriv_sub j ((cs_diff_coord 0 ξ).const_mul k₁) ((cs_diff_coord 1 ξ).const_mul k₂),
    partialDeriv_const_mul, partialDeriv_const_mul, cs_pd_coord j 0 ξ, cs_pd_coord j 1 ξ]
  rcases cs_fin3_cases j with rfl | rfl | rfl <;> norm_num

/-- Single-component constraint vector `Fin 1 → ℝ` wrapping `compoundSpringConstraint`. -/
def compoundSpringConstraintVec (k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) : Fin 1 → ℝ :=
  ![compoundSpringConstraint k₁ k₂ l₁ l₂ ξ]

theorem compoundSpringConstraintVec_def (k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) :
    compoundSpringConstraintVec k₁ k₂ l₁ l₂ ξ =
      ![compoundSpringConstraint k₁ k₂ l₁ l₂ ξ] := by rfl

@[simp, grind =]
theorem compoundSpringConstraintVec_zero (k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) :
    compoundSpringConstraintVec k₁ k₂ l₁ l₂ ξ 0 = compoundSpringConstraint k₁ k₂ l₁ l₂ ξ := by rfl

/-- Contracting `compoundSpringZeroMode0` with `∇ V^{(0)}` gives `-compoundSpringConstraint`. -/
theorem zeroModeConstraint_compoundSpring0 (m g k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) :
    zeroModeConstraint compoundSpringZeroMode0 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) ξ =
      -compoundSpringConstraint k₁ k₂ l₁ l₂ ξ := by
  rw [zeroModeConstraint_apply, dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, compoundSpringZeroMode0_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, grad_apply,
    zero_mul, add_zero, partialDeriv_compoundSpringPotential0 0,
    partialDeriv_compoundSpringPotential0 1, compoundSpringConstraint_apply]
  norm_num; ring

/-- Solvability of the initial Faddeev–Jackiw equation forces `compoundSpringConstraint` to
vanish at `ξ`. -/
theorem compoundSpringConstraint_eq_zero_of_mulVec_eq_grad {m g k₁ k₂ l₁ l₂ : ℝ}
    {ξ w : Fin 3 → ℝ}
    (hw : (faddeevJackiwMatrix compoundSpringOneForm0 ξ).mulVec w =
      grad (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) ξ) :
    compoundSpringConstraint k₁ k₂ l₁ l₂ ξ = 0 := by
  have hv : (faddeevJackiwMatrix compoundSpringOneForm0 ξ).mulVec compoundSpringZeroMode0 = 0 := by
    rw [faddeevJackiwMatrix_compoundSpringOneForm0, mulVec_compoundSpringSymplectic0_eq_zero_iff]
    exact ⟨1, (one_smul ℝ _).symm⟩
  have hz := zeroModeConstraint_eq_zero_of_mulVec_eq_grad hv hw
  rwa [zeroModeConstraint_compoundSpring0, neg_eq_zero] at hz

/-- Two-degree-of-freedom parametrization of the constraint surface by `(x₁, p₁)` (`k₂ ≠ 0`). -/
noncomputable def compoundSpringConstraintEquiv (k₁ : ℝ) {k₂ : ℝ} (l₁ l₂ : ℝ) (hk₂ : k₂ ≠ 0) :
    {ξ : Fin 3 → ℝ // compoundSpringConstraint k₁ k₂ l₁ l₂ ξ = 0} ≃ (Fin 2 → ℝ) where
  toFun ξ := ![ξ.1 0, ξ.1 2]
  invFun u := ⟨![u 0, l₂ + k₁ / k₂ * (u 0 - l₁), u 1], by
    rw [compoundSpringConstraint_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hk₂]; ring⟩
  left_inv ξ := by
    ext i; have hΩ := ξ.2; rw [compoundSpringConstraint_apply] at hΩ; fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      calc l₂ + k₁ / k₂ * (ξ.1 0 - l₁) = l₂ + (k₁ * (ξ.1 0 - l₁)) / k₂ := by ring
        _ = l₂ + (k₂ * (ξ.1 1 - l₂)) / k₂ := by
            rw [show k₁ * (ξ.1 0 - l₁) = k₂ * (ξ.1 1 - l₂) by linarith]
        _ = ξ.1 1 := by field_simp [hk₂]; ring
    · simp
  right_inv u := by ext j; fin_cases j <;> simp

@[simp, grind =]
theorem compoundSpringConstraintEquiv_apply (k₁ : ℝ) {k₂ : ℝ} (l₁ l₂ : ℝ) (hk₂ : k₂ ≠ 0)
    (ξ : {ξ : Fin 3 → ℝ // compoundSpringConstraint k₁ k₂ l₁ l₂ ξ = 0}) :
    compoundSpringConstraintEquiv k₁ l₁ l₂ hk₂ ξ = ![ξ.1 0, ξ.1 2] := by rfl

@[simp, grind =]
theorem compoundSpringConstraintEquiv_symm_apply (k₁ : ℝ) {k₂ : ℝ} (l₁ l₂ : ℝ) (hk₂ : k₂ ≠ 0)
    (u : Fin 2 → ℝ) :
    ((compoundSpringConstraintEquiv k₁ l₁ l₂ hk₂).symm u : Fin 3 → ℝ) =
      ![u 0, l₂ + k₁ / k₂ * (u 0 - l₁), u 1] := by rfl

end InitialSymplecticAndConstraint

/-! ### 4. Liao–Huang consistency matrix, left zero mode, and fourth-row discrepancy -/

section LiaoHuangConsistency

/-- True $4 \times 3$ Liao–Huang consistency matrix $\tilde{f}^{(1)}$ with row $4$ equal to
$(k_1, -k_2, 0)$. -/
def compoundSpringLiaoHuangMatrix (k₁ k₂ : ℝ) : Matrix (Fin (3 + 1)) (Fin 3) ℝ :=
  Matrix.of (Fin.addCases
    (fun i j ↦ compoundSpringSymplectic0 i j)
    (fun _ j ↦ (![k₁, -k₂, 0] : Fin 3 → ℝ) j))

theorem compoundSpringLiaoHuangMatrix_def (k₁ k₂ : ℝ) :
    compoundSpringLiaoHuangMatrix k₁ k₂ = Matrix.of (Fin.addCases
      (fun i j ↦ compoundSpringSymplectic0 i j)
      (fun _ j ↦ (![k₁, -k₂, 0] : Fin 3 → ℝ) j)) := by rfl

@[simp, grind =]
theorem compoundSpringLiaoHuangMatrix_castAdd (k₁ k₂ : ℝ) (i j : Fin 3) :
    compoundSpringLiaoHuangMatrix k₁ k₂ (Fin.castAdd 1 i) j = compoundSpringSymplectic0 i j := by
  simp [compoundSpringLiaoHuangMatrix]

@[simp, grind =]
theorem compoundSpringLiaoHuangMatrix_natAdd (k₁ k₂ : ℝ) (α : Fin 1) (j : Fin 3) :
    compoundSpringLiaoHuangMatrix k₁ k₂ (Fin.natAdd 3 α) j = (![k₁, -k₂, 0] : Fin 3 → ℝ) j := by
  simp [compoundSpringLiaoHuangMatrix]

/-- `liaoHuangMatrix` of the initial system equals `compoundSpringLiaoHuangMatrix`. -/
theorem liaoHuangMatrix_compoundSpring0 (k₁ k₂ l₁ l₂ : ℝ) (ξ : Fin 3 → ℝ) :
    liaoHuangMatrix compoundSpringOneForm0 (compoundSpringConstraintVec k₁ k₂ l₁ l₂) ξ =
      compoundSpringLiaoHuangMatrix k₁ k₂ := by
  ext K j; rcases cs_fin4_cases K with rfl | rfl | rfl | rfl; all_goals first
    | rw [liaoHuangMatrix_castAdd, faddeevJackiwMatrix_compoundSpringOneForm0,
        compoundSpringLiaoHuangMatrix_castAdd]
    | (rw [liaoHuangMatrix_natAdd, compoundSpringLiaoHuangMatrix_natAdd]
       exact partialDeriv_compoundSpringConstraint k₁ k₂ l₁ l₂ ξ j)

/-- Whenever `k₁ + k₂ ≠ 0`, `compoundSpringLiaoHuangMatrix k₁ k₂` has rank `3`. -/
theorem rank_compoundSpringLiaoHuangMatrix {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0) :
    (compoundSpringLiaoHuangMatrix k₁ k₂).rank = 3 := by
  apply le_antisymm (Matrix.rank_le_width _)
  let r : Fin 3 → Fin (3 + 1) := ![Fin.castAdd 1 0, Fin.castAdd 1 2, Fin.natAdd 3 0]
  let sub := (compoundSpringLiaoHuangMatrix k₁ k₂).submatrix r id
  have hdet : sub.det = k₁ + k₂ := by
    rw [Matrix.det_fin_three]
    simp only [sub, Matrix.submatrix_apply, id_eq, r, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      compoundSpringLiaoHuangMatrix_castAdd, compoundSpringLiaoHuangMatrix_natAdd,
      compoundSpringSymplectic0_apply]
    norm_num; ring
  calc 3 = sub.rank := by rw [Matrix.rank_of_det_ne_zero (hdet ▸ hk₁₂), Fintype.card_fin]
    _ ≤ _ := (compoundSpringLiaoHuangMatrix k₁ k₂).rank_submatrix_le r id

/-- Left zero mode $\tilde{v}^{(1)}_1 = (-1, 1, 0, 0)$ of `compoundSpringLiaoHuangMatrix`. -/
def compoundSpringLiaoHuangMode : Fin (3 + 1) → ℝ :=
  ![-1, 1, 0, 0]

theorem compoundSpringLiaoHuangMode_def : compoundSpringLiaoHuangMode = ![-1, 1, 0, 0] := by rfl

@[simp, grind =]
theorem compoundSpringLiaoHuangMode_apply (K : Fin (3 + 1)) :
    compoundSpringLiaoHuangMode K = (![-1, 1, 0, 0] : Fin (3 + 1) → ℝ) K := by rfl

/-- When `k₁ + k₂ ≠ 0`, the left nullspace of `compoundSpringLiaoHuangMatrix k₁ k₂` is spanned by
`compoundSpringLiaoHuangMode = ![-1, 1, 0, 0]`. -/
theorem transpose_mulVec_compoundSpringLiaoHuangMatrix_eq_zero_iff {k₁ k₂ : ℝ}
    (hk₁₂ : k₁ + k₂ ≠ 0) (w : Fin (3 + 1) → ℝ) :
    (compoundSpringLiaoHuangMatrix k₁ k₂).transpose.mulVec w = 0 ↔
      ∃ c : ℝ, w = c • compoundSpringLiaoHuangMode := by
  constructor
  · intro hw; have h0 := congrFun hw 0; have h1 := congrFun hw 1; have h2 := congrFun hw 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_three, Fin.sum_univ_one,
      Matrix.transpose_apply, compoundSpringLiaoHuangMatrix_castAdd,
      compoundSpringLiaoHuangMatrix_natAdd, compoundSpringSymplectic0_apply,
      Fin.isValue, Pi.zero_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    change w 2 + k₁ * w 3 = 0 at h0; change w 2 + -(k₂ * w 3) = 0 at h1
    change -w 0 + -w 1 = 0 at h2
    have hw3 : w 3 = 0 :=
      (mul_eq_zero.mp (by linarith : (k₁ + k₂) * w 3 = 0)).resolve_left hk₁₂
    rw [hw3, mul_zero, add_zero] at h0
    exact ⟨-w 0, by
      ext K; fin_cases K <;> simp [compoundSpringLiaoHuangMode_def] <;> linarith⟩
  · rintro ⟨c, rfl⟩; ext j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_three, Fin.sum_univ_one,
      Matrix.transpose_apply, compoundSpringLiaoHuangMatrix_castAdd,
      compoundSpringLiaoHuangMatrix_natAdd, compoundSpringSymplectic0_apply,
      compoundSpringLiaoHuangMode_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rcases cs_fin3_cases j with rfl | rfl | rfl <;>
      (simp only [show Fin.castAdd 1 (0 : Fin 3) = 0 from rfl,
        show Fin.castAdd 1 (1 : Fin 3) = 1 from rfl,
        show Fin.castAdd 1 (2 : Fin 3) = 2 from rfl,
        show Fin.natAdd 3 (0 : Fin 1) = 3 from rfl, Fin.isValue]; norm_num)

/-- Contracting `compoundSpringLiaoHuangMode` with `liaoHuangVec 1 V^{(0)}` yields `-Ω^{(0)}_1`. -/
theorem dotProduct_compoundSpringLiaoHuangMode_liaoHuangVec (m g k₁ k₂ l₁ l₂ : ℝ)
    (ξ : Fin 3 → ℝ) :
    dotProduct compoundSpringLiaoHuangMode
        (liaoHuangVec 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) ξ) =
      -compoundSpringConstraint k₁ k₂ l₁ l₂ ξ := by
  rw [dotProduct_liaoHuangVec, Fin.sum_univ_three]
  change compoundSpringLiaoHuangMode 0 * partialDeriv 0 _ ξ +
      compoundSpringLiaoHuangMode 1 * partialDeriv 1 _ ξ +
      compoundSpringLiaoHuangMode 2 * partialDeriv 2 _ ξ = _
  simp only [compoundSpringLiaoHuangMode_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul,
    add_zero, partialDeriv_compoundSpringPotential0 0, partialDeriv_compoundSpringPotential0 1,
    compoundSpringConstraint_apply]
  norm_num; ring

/-- On `compoundSpringConstraint k₁ k₂ l₁ l₂ ξ = 0`, the Liao–Huang contraction vanishes. -/
theorem dotProduct_compoundSpringLiaoHuangMode_liaoHuangVec_of_constraint
    {m g k₁ k₂ l₁ l₂ : ℝ} {ξ : Fin 3 → ℝ} (hΩ : compoundSpringConstraint k₁ k₂ l₁ l₂ ξ = 0) :
    dotProduct compoundSpringLiaoHuangMode
        (liaoHuangVec 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) ξ) = 0 := by
  rw [dotProduct_compoundSpringLiaoHuangMode_liaoHuangVec, hΩ, neg_zero]

/-- Candidate $4 \times 3$ matrix stacking `compoundSpringSymplectic0` over `(1, 1, 0)`. -/
def compoundSpringPaperEq12Matrix : Matrix (Fin (3 + 1)) (Fin 3) ℝ :=
  Matrix.of (Fin.addCases
    (fun i j ↦ compoundSpringSymplectic0 i j)
    (fun _ j ↦ (![1, 1, 0] : Fin 3 → ℝ) j))

theorem compoundSpringPaperEq12Matrix_def :
    compoundSpringPaperEq12Matrix = Matrix.of (Fin.addCases
      (fun i j ↦ compoundSpringSymplectic0 i j)
      (fun _ j ↦ (![1, 1, 0] : Fin 3 → ℝ) j)) := by rfl

@[simp, grind =]
theorem compoundSpringPaperEq12Matrix_castAdd (i j : Fin 3) :
    compoundSpringPaperEq12Matrix (Fin.castAdd 1 i) j = compoundSpringSymplectic0 i j := by
  simp [compoundSpringPaperEq12Matrix]

@[simp, grind =]
theorem compoundSpringPaperEq12Matrix_natAdd (α : Fin 1) (j : Fin 3) :
    compoundSpringPaperEq12Matrix (Fin.natAdd 3 α) j = (![1, 1, 0] : Fin 3 → ℝ) j := by
  simp [compoundSpringPaperEq12Matrix]

/-- For every `k₂ > 0`, `liaoHuangMatrix` differs from `compoundSpringPaperEq12Matrix`. -/
theorem liaoHuangMatrix_compoundSpring0_ne_paperEq12 {k₁ k₂ l₁ l₂ : ℝ} (hk₂ : 0 < k₂)
    (ξ : Fin 3 → ℝ) :
    liaoHuangMatrix compoundSpringOneForm0 (compoundSpringConstraintVec k₁ k₂ l₁ l₂) ξ ≠
      compoundSpringPaperEq12Matrix := by
  rw [liaoHuangMatrix_compoundSpring0]; intro h
  have h31 := congrFun (congrFun h (Fin.natAdd 3 0)) 1
  simp only [compoundSpringLiaoHuangMatrix_natAdd, compoundSpringPaperEq12Matrix_natAdd,
    Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h31
  linarith

/-- Positive-parameter benchmark (`k₁ = 2, k₂ = 3, l₁ = 0, l₂ = 0`) refuting equality with
`compoundSpringPaperEq12Matrix`. -/
theorem liaoHuangMatrix_compoundSpring0_benchmark_ne_paperEq12 :
    liaoHuangMatrix compoundSpringOneForm0 (compoundSpringConstraintVec 2 3 0 0) 0 ≠
      compoundSpringPaperEq12Matrix :=
  liaoHuangMatrix_compoundSpring0_ne_paperEq12 (by norm_num) 0

/-- The displayed matrix `compoundSpringPaperEq12Matrix` has rank `2` (rather than `3`). -/
theorem rank_compoundSpringPaperEq12Matrix : compoundSpringPaperEq12Matrix.rank = 2 := by
  refine cs_rank_eq_two compoundSpringPaperEq12Matrix (v := compoundSpringZeroMode0)
    ?_ (by norm_num) ![Fin.castAdd 1 0, Fin.castAdd 1 2] ![0, 2] ?_
  · ext K; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    rcases cs_fin4_cases K with rfl | rfl | rfl | rfl <;>
      (simp only [compoundSpringPaperEq12Matrix_castAdd, compoundSpringPaperEq12Matrix_natAdd,
        compoundSpringSymplectic0_apply, compoundSpringZeroMode0_apply, Fin.isValue]; norm_num)
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      compoundSpringPaperEq12Matrix_castAdd, compoundSpringSymplectic0_apply]
    norm_num

end LiaoHuangConsistency

end Papers.arxiv_2311_09407
