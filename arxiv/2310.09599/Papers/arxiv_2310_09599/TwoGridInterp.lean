module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, "An efficient
   two-grid fourth-order compact difference scheme with variable-step BDF2 method for the
   semilinear parabolic equation", arXiv:2310.09599, https://arxiv.org/abs/2310.09599, DOI:
   https://doi.org/10.1051/m2an/2024008. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09599.LagrangeInterp
public import Papers.arxiv_2310_09599.NonlinearScheme


import Mathlib.Tactic

/-!
# Two-Grid Coarse Convergence and Bi-Cubic Interpolation Estimates (`arXiv:2310.09599`, Section 4)

First half of Section 4 of Zhang and Fu (`arXiv:2310.09599`, DOI `10.1051/m2an/2024008`) for the
Dirichlet semilinear parabolic problem:

- `dirichletNewtonF`, `IsDirichletFineSol`: coarse-to-fine Newton linearization (`\eqref{def:F}`)
  and linearized fine-grid compact difference scheme (`\eqref{sch:fine_equ1}`).
- `twoGridConstC9Of`, `twoGridConstC9`, `twoGridConstC10Of`, `twoGridConstC10`,
  `twoGridConstC11Of`, `twoGridConstC11`: explicit constants `C_9, C_{10}, C_{11}`.
- `thm_conver_coarse`: coarse-grid convergence (`thm:Conver_Coarse`).
- `cor_inter_err_L2`, `cor_inter_err_inf_sharp`, `cor_inter_err`: discrete `L^2` and `L^\infty`
  interpolation error bounds and `B_\delta` membership (`cor:Inter_err`).
- `rem_cubic_solution_fallback`: fallback `L^\infty` bound without `lem:Lagrange_bounds_Inf`
  (`rem:cubic_solution`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_09599

open NumericalAnalysis NumericalAnalysis.VariableBDF2
open scoped BigOperators InnerProductSpace

/-! ### 1. Linearized Fine-Grid Scheme and Explicit Two-Grid Constants -/

section TwoGridDefs

variable {Nx Ny : ℕ}

/-- Newton linearization `F^n_{i,j} = f([\Pi_H u_H^n]_{i,j}) + f'([\Pi_H u_H^n]_{i,j})
(u^n_{h,i,j} - [\Pi_H u_H^n]_{i,j})` (`\eqref{def:F}`). -/
noncomputable def dirichletNewtonF (f : ℝ → ℝ) (uHInt uFine : GridFun Nx Ny) : GridFun Nx Ny :=
  fun p ↦ f (uHInt p) + deriv f (uHInt p) * (uFine p - uHInt p)

theorem dirichletNewtonF_def (f : ℝ → ℝ) (uHInt uFine : GridFun Nx Ny) :
    dirichletNewtonF f uHInt uFine =
      fun p ↦ f (uHInt p) + deriv f (uHInt p) * (uFine p - uHInt p) := by
  unfold dirichletNewtonF; rfl

@[simp, grind =] theorem dirichletNewtonF_apply (f : ℝ → ℝ) (uHInt uFine : GridFun Nx Ny)
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    dirichletNewtonF f uHInt uFine p =
      f (uHInt p) + deriv f (uHInt p) * (uFine p - uHInt p) := by
  rw [dirichletNewtonF_def]

/-- Linearized variable-step BDF2 compact difference scheme on the fine grid
(`\eqref{sch:fine_equ1}`) driven by coarse-grid solution `uH`. -/
def IsDirichletFineSol (Lx Ly c : ℝ) (Nx Ny Mx My N : ℕ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (u0 : GridFun (Mx * Nx) (My * Ny)) (bdry : ℕ → GridFun (Mx * Nx) (My * Ny))
    (uH : ℕ → GridFun Nx Ny) (uFine : ℕ → GridFun (Mx * Nx) (My * Ny)) : Prop :=
  uFine 0 = u0 ∧
    (∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1),
      (p.1.1 = 0 ∨ p.1.1 = Mx * Nx ∨ p.2.1 = 0 ∨ p.2.1 = My * Ny) → uFine n p = bdry n p) ∧
    ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
      let q := (iIdx p.1, iIdx p.2)
      bdf2Diff τ (fun k ↦ compactOp (uFine k)) n q -
          c * compactLaplacian (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) (uFine n) q =
        compactOp (dirichletNewtonF f (interp2D Nx Ny Mx My (uH n)) (uFine n)) q +
          compactOp (sampleGrid Lx Ly (Mx * Nx) (My * Ny) (fun x y ↦ g x y (t n))) q

theorem isDirichletFineSol_iff (Lx Ly c : ℝ) (Nx Ny Mx My N : ℕ) (f : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0 : GridFun (Mx * Nx) (My * Ny))
    (bdry : ℕ → GridFun (Mx * Nx) (My * Ny)) (uH : ℕ → GridFun Nx Ny)
    (uFine : ℕ → GridFun (Mx * Nx) (My * Ny)) :
    IsDirichletFineSol Lx Ly c Nx Ny Mx My N f g t τ u0 bdry uH uFine ↔
      uFine 0 = u0 ∧
        (∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1),
          (p.1.1 = 0 ∨ p.1.1 = Mx * Nx ∨ p.2.1 = 0 ∨ p.2.1 = My * Ny) → uFine n p = bdry n p) ∧
        ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
          let q := (iIdx p.1, iIdx p.2)
          bdf2Diff τ (fun k ↦ compactOp (uFine k)) n q -
              c * compactLaplacian (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) (uFine n) q =
            compactOp (dirichletNewtonF f (interp2D Nx Ny Mx My (uH n)) (uFine n)) q +
              compactOp (sampleGrid Lx Ly (Mx * Nx) (My * Ny) (fun x y ↦ g x y (t n))) q :=
  Iff.rfl

/-- Parameterized interpolation `L^2` error constant `C_9 = C_2 + C_3 C_8` (`cor:Inter_err`). -/
def twoGridConstC9Of (C2 C3 C8 : ℝ) : ℝ := C2 + C3 * C8

theorem twoGridConstC9Of_def (C2 C3 C8 : ℝ) :
    twoGridConstC9Of C2 C3 C8 = C2 + C3 * C8 := by unfold twoGridConstC9Of; rfl

@[simp, grind =] theorem twoGridConstC9Of_apply (C2 C3 C8 : ℝ) :
    twoGridConstC9Of C2 C3 C8 = C2 + C3 * C8 := twoGridConstC9Of_def C2 C3 C8

/-- Explicit interpolation `L^2` error constant `C_9` (`cor:Inter_err`). -/
noncomputable def twoGridConstC9 (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 : ℝ) : ℝ :=
  twoGridConstC9Of (cubicErrConstC2 Lx Ly M4) lagrangeConstC3
    (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6)

theorem twoGridConstC9_def (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 : ℝ) :
    twoGridConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 =
      twoGridConstC9Of (cubicErrConstC2 Lx Ly M4) lagrangeConstC3
        (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6) := by unfold twoGridConstC9; rfl

/-- Parameterized interpolation `L^\infty` error constant `C_{10} = C_1 + C_0 C_4 C_8`
(`cor:Inter_err`). -/
def twoGridConstC10Of (C0 C1 C4 C8 : ℝ) : ℝ := C1 + C0 * C4 * C8

theorem twoGridConstC10Of_def (C0 C1 C4 C8 : ℝ) :
    twoGridConstC10Of C0 C1 C4 C8 = C1 + C0 * C4 * C8 := by unfold twoGridConstC10Of; rfl

@[simp, grind =] theorem twoGridConstC10Of_apply (C0 C1 C4 C8 : ℝ) :
    twoGridConstC10Of C0 C1 C4 C8 = C1 + C0 * C4 * C8 := twoGridConstC10Of_def C0 C1 C4 C8

/-- Explicit interpolation `L^\infty` error constant `C_{10}` (`cor:Inter_err`). -/
noncomputable def twoGridConstC10 (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) : ℝ :=
  twoGridConstC10Of (Real.sqrt ρ) (cubicErrConstC1 M4) lagrangeConstC4
    (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6)

theorem twoGridConstC10_def (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) :
    twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ =
      twoGridConstC10Of (Real.sqrt ρ) (cubicErrConstC1 M4) lagrangeConstC4
        (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6) := by unfold twoGridConstC10; rfl

/-- Parameterized fine-grid error constant
`C_{11} = 2\sqrt{3}\exp(4\sqrt{3} K_f T)\max(4\sqrt{3} C_5 + 2\sqrt{3} C_6 T + C_9 C_{10} K_f T,
6\sqrt{3} C_7 T)` (`thm:Conver_Fine`). -/
noncomputable def twoGridConstC11Of (C5 C6 C7 C9 C10 Kf T : ℝ) : ℝ :=
  2 * Real.sqrt 3 * Real.exp (4 * Real.sqrt 3 * Kf * T) *
    max (4 * Real.sqrt 3 * C5 + 2 * Real.sqrt 3 * C6 * T + C9 * C10 * Kf * T)
      (6 * Real.sqrt 3 * C7 * T)

theorem twoGridConstC11Of_def (C5 C6 C7 C9 C10 Kf T : ℝ) :
    twoGridConstC11Of C5 C6 C7 C9 C10 Kf T =
      2 * Real.sqrt 3 * Real.exp (4 * Real.sqrt 3 * Kf * T) *
        max (4 * Real.sqrt 3 * C5 + 2 * Real.sqrt 3 * C6 * T + C9 * C10 * Kf * T)
          (6 * Real.sqrt 3 * C7 * T) := by unfold twoGridConstC11Of; rfl

@[simp, grind =] theorem twoGridConstC11Of_apply (C5 C6 C7 C9 C10 Kf T : ℝ) :
    twoGridConstC11Of C5 C6 C7 C9 C10 Kf T =
      2 * Real.sqrt 3 * Real.exp (4 * Real.sqrt 3 * Kf * T) *
        max (4 * Real.sqrt 3 * C5 + 2 * Real.sqrt 3 * C6 * T + C9 * C10 * Kf * T)
          (6 * Real.sqrt 3 * C7 * T) := twoGridConstC11Of_def C5 C6 C7 C9 C10 Kf T

/-- Explicit fine-grid convergence constant `C_{11}` (`thm:Conver_Fine`). -/
noncomputable def twoGridConstC11 (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) : ℝ :=
  twoGridConstC11Of (truncConstC5 Lx Ly Mt2) (truncConstC6 Lx Ly Mt3) (truncConstC7 Lx Ly c Ms6)
    (twoGridConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4) (twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ)
    Kf T

theorem twoGridConstC11_def (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) :
    twoGridConstC11 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ =
      twoGridConstC11Of (truncConstC5 Lx Ly Mt2) (truncConstC6 Lx Ly Mt3)
        (truncConstC7 Lx Ly c Ms6) (twoGridConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4)
        (twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ) Kf T := by
  unfold twoGridConstC11; rfl

end TwoGridDefs

/-! ### 2. Coarse-Grid Convergence (`thm:Conver_Coarse`) and Interpolation Bounds (`cor:Inter_err`,
`rem:cubic_solution`) -/

section CoarseAndInterp

/-- Theorem `thm:Conver_Coarse`: existence, `O(\tau^2 + H^4)` convergence, and uniqueness inside
`B_\delta` and inside the error ball for the coarse-grid nonlinear compact scheme
`\eqref{sch:coar_equ1}`. -/
theorem thm_conver_coarse {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 ρ : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hN : 1 ≤ N)
    (hδ : 0 < δ) (hKf : 0 ≤ Kf) (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hf : HasLocalC2Bound f m M δ Kf) (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hsmall : Real.sqrt ρ * (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ *
      dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
        (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) ≤ δ) :
    ∃ uH : ℕ → GridFun Nx Ny,
      IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
          (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uH ∧
        (∀ n ≤ N, ∀ p, uH n p ∈ Set.Icc (m - δ) (M + δ)) ∧
        (∀ n ∈ Finset.Icc 1 N,
          normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) ≤
            dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
              (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) ∧
        (∀ uH' : ℕ → GridFun Nx Ny,
          IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
              (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uH' →
            (∀ n ∈ Finset.Icc 1 N, ∀ p, uH' n p ∈ Set.Icc (m - δ) (M + δ)) →
            ∀ n ≤ N, uH' n = uH n) ∧
        (∀ uH' : ℕ → GridFun Nx Ny,
          IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
              (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uH' →
            (∀ n ∈ Finset.Icc 1 N,
              normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH' n) ≤
                dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
                  (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) →
            ∀ n ≤ N, uH' n = uH n) :=
  thm_conver_non_new hLx hLy hc hNx hNy hN hδ hKf hmesh hratio hreg hf hstep hρ hsmall

private lemma reg_spatial_c4_slice {c Lx Ly T m M Mt2 Mt3 Ms6 M4 : ℝ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {s : ℝ}
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hM4 : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ r ∈ Set.Icc 0 T,
      |iteratedDeriv 4 (fun z ↦ u z y r) x| ≤ M4 ∧ |iteratedDeriv 4 (fun z ↦ u x z r) y| ≤ M4)
    (hs : s ∈ Set.Icc 0 T) :
    ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun z ↦ u z y s) x ∧ ContDiffAt ℝ 4 (fun z ↦ u x z s) y ∧
        |iteratedDeriv 4 (fun z ↦ u z y s) x| ≤ M4 ∧
        |iteratedDeriv 4 (fun z ↦ u x z s) y| ≤ M4 := by
  have hreg' := (isRegularSolution_iff ..).mp hreg
  intro x hx y hy
  have h6 := hreg'.2.2.2 x hx y hy s hs
  have h4 := hM4 x hx y hy s hs
  exact ⟨h6.1.of_le (by norm_num), h6.2.1.of_le (by norm_num), h4.1, h4.2⟩

/-- Discrete `L^2` interpolation error estimate (`\eqref{cubic:err_L2}` in Corollary
`cor:Inter_err`): `\|U^n - \Pi_H u_H^n\|_h \le C_9 (\tau^2 + H^4)`. -/
theorem cor_inter_err_L2 {Lx Ly T c m M Kf Mt2 Mt3 Ms6 M4 : ℝ} {Nx Ny Mx My N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {uH : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hM4 : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ s ∈ Set.Icc 0 T,
      |iteratedDeriv 4 (fun z ↦ u z y s) x| ≤ M4 ∧ |iteratedDeriv 4 (fun z ↦ u x z s) y| ≤ M4)
    (hbd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - uH n))
    (herr : ∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) ≤
        dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) :
    ∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny))
          (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - interp2D Nx Ny Mx My (uH n)) ≤
        twoGridConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) := by
  set Hx := gridStep Lx Nx
  set Hy := gridStep Ly Ny
  set H := max Hx Hy
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hHy : 0 < Hy := gridStep_pos hLy (by omega)
  have hhx_nn : 0 ≤ Hx / (Mx : ℝ) := by positivity
  have hhy_nn : 0 ≤ Hy / (My : ℝ) := by positivity
  intro n hn
  have hnIcc := Finset.mem_Icc.mp hn
  have htn : t n ∈ Set.Icc 0 T := hmesh.mem_Icc hnIcc.2
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hM4 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ _ htn).1
  have hC2_nn : 0 ≤ cubicErrConstC2 Lx Ly M4 := by
    rw [cubicErrConstC2_apply, cubicErrConstC1_apply]; positivity
  set Uh := exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n
  set UH := exactGrid Lx Ly Nx Ny u t n
  have hsplit : Uh - interp2D Nx Ny Mx My (uH n) =
      (Uh - interp2D Nx Ny Mx My UH) + interp2D Nx Ny Mx My (UH - uH n) := by
    rw [interp2D_sub]; abel
  have h1 : normH (Hx / (Mx : ℝ)) (Hy / (My : ℝ)) (Uh - interp2D Nx Ny Mx My UH) ≤
      cubicErrConstC2 Lx Ly M4 * H ^ 4 := by
    have hEq := cubic_interp_error_L2 hLx hLy hNx hNy hMx hMy
      (reg_spatial_c4_slice hreg hM4 htn)
    simpa only [Uh, UH, exactGrid_def, sampleGrid_def, Hx, Hy, H] using hEq
  have h2 : normH (Hx / (Mx : ℝ)) (Hy / (My : ℝ)) (interp2D Nx Ny Mx My (UH - uH n)) ≤
      lagrangeConstC3 * (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
        (maxStep τ N ^ 2 + H ^ 4)) :=
    (lagrange_bounds_L2 hHx hHy hNx hNy hMx hMy (hbd n hn)).trans
      (mul_le_mul_of_nonneg_left (herr n hn) lagrangeConstC3_pos.le)
  have hC2_le : cubicErrConstC2 Lx Ly M4 * H ^ 4 ≤
      cubicErrConstC2 Lx Ly M4 * (maxStep τ N ^ 2 + H ^ 4) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hC2_nn
  rw [gridStep_mul Lx Mx Nx, gridStep_mul Ly My Ny, hsplit]
  calc normH (Hx / (Mx : ℝ)) (Hy / (My : ℝ))
          ((Uh - interp2D Nx Ny Mx My UH) + interp2D Nx Ny Mx My (UH - uH n))
      ≤ normH (Hx / (Mx : ℝ)) (Hy / (My : ℝ)) (Uh - interp2D Nx Ny Mx My UH) +
          normH (Hx / (Mx : ℝ)) (Hy / (My : ℝ)) (interp2D Nx Ny Mx My (UH - uH n)) :=
        normH_add_le hhx_nn hhy_nn _ _
    _ ≤ cubicErrConstC2 Lx Ly M4 * H ^ 4 +
          lagrangeConstC3 * (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
            (maxStep τ N ^ 2 + H ^ 4)) := add_le_add h1 h2
    _ ≤ cubicErrConstC2 Lx Ly M4 * (maxStep τ N ^ 2 + H ^ 4) +
          lagrangeConstC3 * (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
            (maxStep τ N ^ 2 + H ^ 4)) := add_le_add hC2_le le_rfl
    _ = twoGridConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 * (maxStep τ N ^ 2 + H ^ 4) := by
        rw [twoGridConstC9_def, twoGridConstC9Of_apply]; ring

/-- Sharp `L^\infty` interpolation error estimate without assuming `H \le 1`:
`\|U^n - \Pi_H u_H^n\|_{h,\infty} \le C_1 H^4 + \sqrt{\rho} C_4 C_8 (H^{-1}\tau^2 + H^3)`. -/
theorem cor_inter_err_inf_sharp {Lx Ly T c m M Kf Mt2 Mt3 Ms6 M4 ρ : ℝ} {Nx Ny Mx My N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {uH : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hM4 : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ s ∈ Set.Icc 0 T,
      |iteratedDeriv 4 (fun z ↦ u z y s) x| ≤ M4 ∧ |iteratedDeriv 4 (fun z ↦ u x z s) y| ≤ M4)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hbd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - uH n))
    (herr : ∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) ≤
        dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) :
    ∀ n ∈ Finset.Icc 1 N,
      normInf (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - interp2D Nx Ny Mx My (uH n)) ≤
        cubicErrConstC1 M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 +
          Real.sqrt ρ * lagrangeConstC4 * dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
            ((max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
              max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3) := by
  set Hx := gridStep Lx Nx
  set Hy := gridStep Ly Ny
  set H := max Hx Hy
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hHy : 0 < Hy := gridStep_pos hLy (by omega)
  have hH_pos : 0 < H := lt_of_lt_of_le hHx (le_max_left Hx Hy)
  intro n hn
  have hnIcc := Finset.mem_Icc.mp hn
  have htn : t n ∈ Set.Icc 0 T := hmesh.mem_Icc hnIcc.2
  set Uh := exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n
  set UH := exactGrid Lx Ly Nx Ny u t n
  have hsplit : Uh - interp2D Nx Ny Mx My (uH n) =
      (Uh - interp2D Nx Ny Mx My UH) + interp2D Nx Ny Mx My (UH - uH n) := by
    rw [interp2D_sub]; abel
  have h1 : normInf (Uh - interp2D Nx Ny Mx My UH) ≤ cubicErrConstC1 M4 * H ^ 4 := by
    have hEq := cubic_interp_error_inf hLx hLy hNx hNy hMx hMy
      (reg_spatial_c4_slice hreg hM4 htn)
    simpa only [Uh, UH, exactGrid_def, sampleGrid_def, Hx, Hy, H] using hEq
  have h2 : normInf (interp2D Nx Ny Mx My (UH - uH n)) ≤
      Real.sqrt ρ * lagrangeConstC4 * dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
        (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by
    calc normInf (interp2D Nx Ny Mx My (UH - uH n))
        ≤ lagrangeConstC4 * normInf (UH - uH n) :=
          lagrange_bounds_Inf hNx hNy hMx hMy (UH - uH n)
      _ ≤ lagrangeConstC4 * (Real.sqrt ρ * H⁻¹ * normH Hx Hy (UH - uH n)) :=
          mul_le_mul_of_nonneg_left (inverse_ineq_zeroBoundary hHx hHy hρ (hbd n hn))
            lagrangeConstC4_pos.le
      _ ≤ lagrangeConstC4 * (Real.sqrt ρ * H⁻¹ *
            (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (maxStep τ N ^ 2 + H ^ 4))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (herr n hn) (by positivity)) lagrangeConstC4_pos.le
      _ = Real.sqrt ρ * lagrangeConstC4 * dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
            (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by
          have hH3 : H⁻¹ * H ^ 4 = H ^ 3 := by field_simp [hH_pos.ne']
          calc lagrangeConstC4 * (Real.sqrt ρ * H⁻¹ *
                (dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (maxStep τ N ^ 2 + H ^ 4)))
              = Real.sqrt ρ * lagrangeConstC4 * dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
                  (H⁻¹ * maxStep τ N ^ 2 + H⁻¹ * H ^ 4) := by ring
            _ = Real.sqrt ρ * lagrangeConstC4 * dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
                  (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by rw [hH3]
  rw [hsplit]
  exact (normInf_add_le _ _).trans (add_le_add h1 h2)

/-- Corollary `cor:Inter_err`: discrete `L^2` and `L^\infty` interpolation error estimates
(`\eqref{cubic:err_L2}`–`\eqref{cubic:err_Linfty}`) and fine-grid `B_\delta` membership
(`\eqref{cubic:bound}`) for `\Pi_H u_H^n`. -/
theorem cor_inter_err {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 M4 ρ : ℝ} {Nx Ny Mx My N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {uH : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hM4 : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ s ∈ Set.Icc 0 T,
      |iteratedDeriv 4 (fun z ↦ u z y s) x| ≤ M4 ∧ |iteratedDeriv 4 (fun z ↦ u x z s) y| ≤ M4)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hH1 : max (gridStep Lx Nx) (gridStep Ly Ny) ≤ 1)
    (hsmall_interp : twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
      ((max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
        max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3) ≤ δ)
    (hbd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - uH n))
    (herr : ∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) ≤
        dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) :
    (∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny))
          (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - interp2D Nx Ny Mx My (uH n)) ≤
        twoGridConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) ∧
    (∀ n ∈ Finset.Icc 1 N,
      normInf (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - interp2D Nx Ny Mx My (uH n)) ≤
        twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
          ((max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
            max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3)) ∧
    (∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1),
      interp2D Nx Ny Mx My (uH n) p ∈ Set.Icc (m - δ) (M + δ)) := by
  set Hx := gridStep Lx Nx
  set Hy := gridStep Ly Ny
  set H := max Hx Hy
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hH_pos : 0 < H := lt_of_lt_of_le hHx (le_max_left Hx Hy)
  have hL2 := cor_inter_err_L2 hLx hLy hNx hNy hMx hMy hmesh hreg hM4 hbd herr
  have hInf_sharp := cor_inter_err_inf_sharp hLx hLy hNx hNy hMx hMy hmesh hreg hM4 hρ hbd herr
  have hInf : ∀ n ∈ Finset.Icc 1 N,
      normInf (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - interp2D Nx Ny Mx My (uH n)) ≤
        twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
          (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by
    intro n hn
    have htn : t n ∈ Set.Icc 0 T := hmesh.mem_Icc (Finset.mem_Icc.mp hn).2
    have hM4_nn : 0 ≤ M4 :=
      (abs_nonneg _).trans (hM4 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ _ htn).1
    have hC1_nn : 0 ≤ cubicErrConstC1 M4 := by rw [cubicErrConstC1_apply]; positivity
    have hH4_le : H ^ 4 ≤ H⁻¹ * maxStep τ N ^ 2 + H ^ 3 := by
      have hH43 : H ^ 4 ≤ H ^ 3 := by
        calc H ^ 4 = H * H ^ 3 := by ring
          _ ≤ 1 * H ^ 3 := mul_le_mul_of_nonneg_right hH1 (by positivity)
          _ = H ^ 3 := one_mul _
      have hnn : 0 ≤ H⁻¹ * maxStep τ N ^ 2 := by positivity
      linarith
    calc normInf (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - interp2D Nx Ny Mx My (uH n))
        ≤ cubicErrConstC1 M4 * H ^ 4 +
            Real.sqrt ρ * lagrangeConstC4 * dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
              (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := hInf_sharp n hn
      _ ≤ cubicErrConstC1 M4 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) +
            Real.sqrt ρ * lagrangeConstC4 * dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
              (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hH4_le hC1_nn) le_rfl
      _ = twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
            (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by
          rw [twoGridConstC10_def, twoGridConstC10Of_apply]; ring
  refine ⟨hL2, hInf, fun n hn p ↦ ?_⟩
  have hnIcc := Finset.mem_Icc.mp hn
  have hreg' := (isRegularSolution_iff ..).mp hreg
  have hU : exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n p ∈ Set.Icc m M := by
    rw [exactGrid_apply]
    exact hreg'.2.1 _ (gridCoord_mem_Icc hLx.le (by nlinarith) p.1) _
      (gridCoord_mem_Icc hLy.le (by nlinarith) p.2) _ (hmesh.mem_Icc hnIcc.2)
  have hpt : |exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n p - interp2D Nx Ny Mx My (uH n) p| ≤ δ :=
    (abs_apply_le_normInf _ p).trans ((hInf n hn).trans hsmall_interp)
  rw [abs_le] at hpt
  exact ⟨by linarith [hU.1, hpt.2], by linarith [hU.2, hpt.1]⟩

/-- Remark `rem:cubic_solution` fallback estimate: applying `lem:inverse` on the fine grid and
`lem:Lagrange_bounds_L2` without `lem:Lagrange_bounds_Inf` yields
`\|\Pi_H U^n - \Pi_H u_H^n\|_{h,\infty} \le \sqrt{\rho_h} h^{-1} C_3 C_8 (\tau^2 + H^4)`,
degrading the stepsize restriction to `\tau = o(h^{1/2})`. -/
theorem rem_cubic_solution_fallback {Lx Ly C8 ρh : ℝ} {Nx Ny Mx My N n : ℕ}
    {u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {uH : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    (hρh : max (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) /
      min (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) ≤ ρh)
    (hbd : IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - uH n))
    (herr : normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) ≤
      C8 * (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) :
    normInf (interp2D Nx Ny Mx My (exactGrid Lx Ly Nx Ny u t n) -
        interp2D Nx Ny Mx My (uH n)) ≤
      Real.sqrt ρh * (max (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)))⁻¹ *
        lagrangeConstC3 * C8 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) := by
  set Hx := gridStep Lx Nx
  set Hy := gridStep Ly Ny
  set hx := gridStep Lx (Mx * Nx)
  set hy := gridStep Ly (My * Ny)
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hHy : 0 < Hy := gridStep_pos hLy (by omega)
  have hhx : 0 < hx := gridStep_pos hLx (by nlinarith)
  have hhy : 0 < hy := gridStep_pos hLy (by nlinarith)
  have hzb : IsZeroBoundary (interp2D Nx Ny Mx My (exactGrid Lx Ly Nx Ny u t n - uH n)) :=
    isZeroBoundary_interp2D hNx hNy hMx hMy hbd
  rw [← interp2D_sub]
  calc normInf (interp2D Nx Ny Mx My (exactGrid Lx Ly Nx Ny u t n - uH n))
      ≤ Real.sqrt ρh * (max hx hy)⁻¹ *
          normH hx hy (interp2D Nx Ny Mx My (exactGrid Lx Ly Nx Ny u t n - uH n)) :=
        inverse_ineq_zeroBoundary hhx hhy hρh hzb
    _ ≤ Real.sqrt ρh * (max hx hy)⁻¹ *
          (lagrangeConstC3 * normH Hx Hy (exactGrid Lx Ly Nx Ny u t n - uH n)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show hx = Hx / (Mx : ℝ) from gridStep_mul Lx Mx Nx,
          show hy = Hy / (My : ℝ) from gridStep_mul Ly My Ny]
        exact lagrange_bounds_L2 hHx hHy hNx hNy hMx hMy hbd
    _ ≤ Real.sqrt ρh * (max hx hy)⁻¹ *
          (lagrangeConstC3 * (C8 * (maxStep τ N ^ 2 + max Hx Hy ^ 4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr lagrangeConstC3_pos.le)
          (by positivity)
    _ = Real.sqrt ρh * (max hx hy)⁻¹ * lagrangeConstC3 * C8 *
          (maxStep τ N ^ 2 + max Hx Hy ^ 4) := by ring

end CoarseAndInterp

/-! ### 4. Sharp Interpolation Error and Boundary-Trace Compact-Operator Bounds -/

section InhomogeneousHelpers

private lemma lebesgue_refBasis_le_five_thirds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 3) :
    ∑ s : Fin 4, |refBasis s t| ≤ 5 / 3 := by
  have h01 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 + u * (1 - u) * (3 - u) ≤ 5 / 3 := fun u hu ↦ by
    have h1 : 0 ≤ (2 - u) * (1 - 2 * u) ^ 2 + u ^ 3 :=
      add_nonneg (mul_nonneg (by linarith [hu.2]) (sq_nonneg _)) (pow_nonneg hu.1 3)
    linarith
  by_cases h1 : t ≤ 1
  · rw [(lebesgue_refBasis_Icc_01 ⟨ht.1, h1⟩).1]
    exact h01 t ⟨ht.1, h1⟩
  · by_cases h2 : t ≤ 2
    · exact (lebesgue_refBasis_Icc_12 ⟨le_of_not_ge h1, h2⟩).2.trans (by norm_num)
    · rw [(lebesgue_refBasis_Icc_23 ⟨le_of_not_ge h2, ht.2⟩).1]
      have h := h01 (3 - t) ⟨by linarith [ht.2], by linarith [le_of_not_ge h2]⟩
      linarith

private lemma abs_interp1DGrid_le_five_thirds {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M)
    (w : Fin (N + 1) → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ k : Fin (N + 1), |w k| ≤ B)
    (j : Fin (M * N + 1)) :
    |interp1DGrid N M w j| ≤ (5 / 3 : ℝ) * B := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set i := min (N - 1) (j.1 / M)
  have hi_lt : i < N := by omega
  have hj1 : i * M ≤ j.1 := (Nat.le_div_iff_mul_le hM).mp (Nat.min_le_right _ _)
  have hj2 : j.1 ≤ (i + 1) * M := by
    by_cases hlt : j.1 / M < N - 1
    · rw [show i = j.1 / M from min_eq_right hlt.le]
      exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _))
    · have hj := j.isLt; rw [show i = N - 1 from min_eq_left (by omega)]
      have h1 : N - 1 + 1 = N := by omega
      rw [h1]; nlinarith
  rw [interp1DGrid_eq_cell hN hM hi_lt w hj1 hj2]
  set b := cubicBaseIdx N i
  set t := ((j.1 : ℝ) - (b : ℝ) * (M : ℝ)) / (M : ℝ)
  have hbi : b ≤ i ∧ i + 1 ≤ b + 3 :=
    (fun m (hm : m < N) ↦ show cubicBaseIdx N m ≤ m ∧ m + 1 ≤ cubicBaseIdx N m + 3 by
      rw [cubicBaseIdx_def]; split_ifs <;> omega) i hi_lt
  have ht : t ∈ Set.Icc (0 : ℝ) 3 := by
    have hlow : (b : ℝ) * (M : ℝ) ≤ (j.1 : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right M hbi.1).trans hj1
    have hhi : (j.1 : ℝ) ≤ ((b + 3 : ℕ) : ℝ) * (M : ℝ) := by
      exact_mod_cast hj2.trans (Nat.mul_le_mul_right M hbi.2)
    push_cast at hhi
    exact ⟨(le_div_iff₀ hMpos).mpr (by linarith), (div_le_iff₀ hMpos).mpr (by linarith)⟩
  calc |∑ s : Fin 4, w ⟨b + s.1, cubicBaseIdx_add_lt hN i s⟩ * refBasis s t|
      ≤ ∑ s : Fin 4, |w ⟨b + s.1, cubicBaseIdx_add_lt hN i s⟩ * refBasis s t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin 4, |w ⟨b + s.1, cubicBaseIdx_add_lt hN i s⟩| * |refBasis s t| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ s : Fin 4, B * |refBasis s t| :=
        Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _)
    _ = (∑ s : Fin 4, |refBasis s t|) * B := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (5 / 3 : ℝ) * B := mul_le_mul_of_nonneg_right (lebesgue_refBasis_le_five_thirds ht) hB

/-- Sharpened `L^\infty` bi-cubic interpolation error estimate using the `5/3` Lebesgue bound:
`\|w - \Pi_H w\|_{h,\infty} \le \frac{32}{33} C_1 H^4`. -/
theorem cubic_interp_error_inf_sharp {Lx Ly M4 : ℝ} {Nx Ny Mx My : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    {w : ℝ → ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun s ↦ w s y) x ∧ ContDiffAt ℝ 4 (fun s ↦ w x s) y ∧
        |iteratedDeriv 4 (fun s ↦ w s y) x| ≤ M4 ∧ |iteratedDeriv 4 (fun s ↦ w x s) y| ≤ M4) :
    normInf ((fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
        w (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1)) -
      interp2D Nx Ny Mx My (fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
        w (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1))) ≤
      (32 / 33 : ℝ) * cubicErrConstC1 M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  set Hx := gridStep Lx Nx; set Hy := gridStep Ly Ny; set H := max Hx Hy
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hHy : 0 < Hy := gridStep_pos hLy (by omega)
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hw 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩).2.2.1
  have hNLx : (Nx : ℝ) * Hx = Lx := by
    simp only [Hx, gridStep_apply]; exact mul_div_cancel₀ Lx (Nat.cast_ne_zero.mpr (by omega))
  have hNLy : (Ny : ℝ) * Hy = Ly := by
    simp only [Hy, gridStep_apply]; exact mul_div_cancel₀ Ly (Nat.cast_ne_zero.mpr (by omega))
  rw [normInf_le_iff]; intro ⟨i, j⟩
  set xi := gridCoord Lx (Mx * Nx) i.1; set yj := gridCoord Ly (My * Ny) j.1
  have hxi : xi ∈ Set.Icc 0 Lx := gridCoord_mem_Icc hLx.le (by nlinarith) i
  have hyj : yj ∈ Set.Icc 0 Ly := gridCoord_mem_Icc hLy.le (by nlinarith) j
  let wy : Fin (Ny + 1) → ℝ := fun l ↦ w xi (gridCoord Ly Ny l.1)
  let wx : Fin (Ny + 1) → ℝ := fun l ↦
    interp1DGrid Nx Mx (fun k ↦ w (gridCoord Lx Nx k.1) (gridCoord Ly Ny l.1)) i
  have hsplit : ((fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
        w (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1)) -
      interp2D Nx Ny Mx My (fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
        w (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1))) (i, j) =
      (w xi yj - interp1DGrid Ny My wy j) + interp1DGrid Ny My (wy - wx) j := by
    simp only [Pi.sub_apply, interp2D_apply, interpY_apply, interpX_apply, interp1DGrid_sub, wx, wy,
      xi, yj]; ring
  rw [hsplit]
  have hterm1 : |w xi yj - interp1DGrid Ny My wy j| ≤ (1 / 24 : ℝ) * M4 * H ^ 4 := by
    rw [interp1DGrid_eq_interp1D hLy hNy hMy]
    have h1 := interp1D_error_le hHy hNy (f := fun s ↦ w xi s)
      (fun s hs ↦ (hw xi hxi s (hNLy ▸ hs)).2.1) (fun s hs ↦ (hw xi hxi s (hNLy ▸ hs)).2.2.2)
      (hNLy.symm ▸ hyj)
    rw [show (fun k : Fin (Ny + 1) ↦ w xi ((k.1 : ℝ) * Hy)) = wy by
      ext l; simp [wy, gridCoord_apply, Hy]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hHy.le (le_max_right Hx Hy) 4) (by positivity))
  have hslice_x : ∀ l : Fin (Ny + 1), |(wy - wx) l| ≤ (1 / 24 : ℝ) * M4 * H ^ 4 := fun l ↦ by
    have hyl : gridCoord Ly Ny l.1 ∈ Set.Icc 0 Ly := gridCoord_mem_Icc hLy.le (by omega) l
    simp only [Pi.sub_apply, wy, wx]; rw [interp1DGrid_eq_interp1D hLx hNx hMx]
    have h1 := interp1D_error_le hHx hNx (f := fun s ↦ w s (gridCoord Ly Ny l.1))
      (fun s hs ↦ (hw s (hNLx ▸ hs) _ hyl).1) (fun s hs ↦ (hw s (hNLx ▸ hs) _ hyl).2.2.1)
      (hNLx.symm ▸ hxi)
    rw [show (fun k : Fin (Nx + 1) ↦ w ((k.1 : ℝ) * Hx) (gridCoord Ly Ny l.1)) =
      (fun k : Fin (Nx + 1) ↦ w (gridCoord Lx Nx k.1) (gridCoord Ly Ny l.1)) by
      ext k; simp [gridCoord_apply, Hx]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hHx.le (le_max_left Hx Hy) 4) (by positivity))
  have hterm2 := abs_interp1DGrid_le_five_thirds hNy hMy (wy - wx) (by positivity) hslice_x j
  calc _ ≤ |w xi yj - interp1DGrid Ny My wy j| + |interp1DGrid Ny My (wy - wx) j| := abs_add_le _ _
    _ ≤ (1 / 24 : ℝ) * M4 * H ^ 4 + (5 / 3 : ℝ) * ((1 / 24 : ℝ) * M4 * H ^ 4) :=
        add_le_add hterm1 hterm2
    _ = (32 / 33 : ℝ) * cubicErrConstC1 M4 * H ^ 4 := by rw [cubicErrConstC1_apply]; ring

/-- Sharpened discrete `L^2` bi-cubic interpolation error estimate:
`\|w - \Pi_H w\|_h \le \frac{32}{33} C_2 H^4`. -/
theorem cubic_interp_error_L2_sharp {Lx Ly M4 : ℝ} {Nx Ny Mx My : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    {w : ℝ → ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun s ↦ w s y) x ∧ ContDiffAt ℝ 4 (fun s ↦ w x s) y ∧
        |iteratedDeriv 4 (fun s ↦ w s y) x| ≤ M4 ∧ |iteratedDeriv 4 (fun s ↦ w x s) y| ≤ M4) :
    normH (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny))
      ((fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
          w (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1)) -
        interp2D Nx Ny Mx My (fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
          w (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1))) ≤
      (32 / 33 : ℝ) * cubicErrConstC2 Lx Ly M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  set v : GridFun (Mx * Nx) (My * Ny) :=
    (fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
      w (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1)) -
    interp2D Nx Ny Mx My (fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
      w (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1))
  have hhx : 0 < gridStep Lx (Mx * Nx) := gridStep_pos hLx (by nlinarith)
  have hhy : 0 < gridStep Ly (My * Ny) := gridStep_pos hLy (by nlinarith)
  have hnorm_le : normH (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) v ≤
      Real.sqrt (Lx * Ly) * normInf v := by
    rw [normH_def, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (normInf_nonneg v)),
      mul_pow, Real.sq_sqrt (by positivity), innerH_def]
    have hsum : ∑ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
        v (iIdx p.1, iIdx p.2) * v (iIdx p.1, iIdx p.2) ≤
        ((Mx * Nx : ℕ) : ℝ) * ((My * Ny : ℕ) : ℝ) * normInf v ^ 2 := by
      calc ∑ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
            v (iIdx p.1, iIdx p.2) * v (iIdx p.1, iIdx p.2)
          ≤ ∑ _p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1), normInf v ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [← sq, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_normInf v _) 2
        _ = ((Mx * Nx - 1 : ℕ) : ℝ) * ((My * Ny - 1 : ℕ) : ℝ) * normInf v ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        _ ≤ ((Mx * Nx : ℕ) : ℝ) * ((My * Ny : ℕ) : ℝ) * normInf v ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity))
              (sq_nonneg _)
            · exact_mod_cast Nat.sub_le _ _
            · exact_mod_cast Nat.sub_le _ _
    have hmul : gridStep Lx (Mx * Nx) * gridStep Ly (My * Ny) *
        (((Mx * Nx : ℕ) : ℝ) * ((My * Ny : ℕ) : ℝ)) = Lx * Ly := by
      have h1 : ((Mx * Nx : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
      have h2 : ((My * Ny : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
      simp only [gridStep_apply]; field_simp [h1, h2]
    calc _ ≤ gridStep Lx (Mx * Nx) * gridStep Ly (My * Ny) *
            (((Mx * Nx : ℕ) : ℝ) * ((My * Ny : ℕ) : ℝ) * normInf v ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Lx * Ly * normInf v ^ 2 := by rw [← mul_assoc, hmul]
  calc normH (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) v
      ≤ Real.sqrt (Lx * Ly) * normInf v := hnorm_le
    _ ≤ Real.sqrt (Lx * Ly) *
          ((32 / 33 : ℝ) * cubicErrConstC1 M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) :=
        mul_le_mul_of_nonneg_left (cubic_interp_error_inf_sharp hLx hLy hNx hNy hMx hMy hw)
          (Real.sqrt_nonneg _)
    _ = (32 / 33 : ℝ) * cubicErrConstC2 Lx Ly M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
        rw [cubicErrConstC2_apply]; ring

/-- Boundary-node bi-cubic interpolation error bound: on any boundary node `p \in \partial\omega_h`,
the interpolation reduces to 1D cubic interpolation along the edge, yielding
`|w(p) - (\Pi_H w)(p)| \le \frac{1}{24} M_4 H^4`. -/
theorem cubic_interp_error_boundary_le {Lx Ly M4 : ℝ} {Nx Ny Mx My : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    {w : ℝ → ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun s ↦ w s y) x ∧ ContDiffAt ℝ 4 (fun s ↦ w x s) y ∧
        |iteratedDeriv 4 (fun s ↦ w s y) x| ≤ M4 ∧ |iteratedDeriv 4 (fun s ↦ w x s) y| ≤ M4)
    {p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1)}
    (hp : p.1.1 = 0 ∨ p.1.1 = Mx * Nx ∨ p.2.1 = 0 ∨ p.2.1 = My * Ny) :
    |((fun q : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
        w (gridCoord Lx (Mx * Nx) q.1.1) (gridCoord Ly (My * Ny) q.2.1)) -
      interp2D Nx Ny Mx My (fun q : Fin (Nx + 1) × Fin (Ny + 1) ↦
        w (gridCoord Lx Nx q.1.1) (gridCoord Ly Ny q.2.1))) p| ≤
      (1 / 24 : ℝ) * M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  rcases p with ⟨i, j⟩
  set Hx := gridStep Lx Nx; set Hy := gridStep Ly Ny; set H := max Hx Hy
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hHy : 0 < Hy := gridStep_pos hLy (by omega)
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hw 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩).2.2.1
  have hNLx : (Nx : ℝ) * Hx = Lx := by
    simp only [Hx, gridStep_apply]; exact mul_div_cancel₀ Lx (Nat.cast_ne_zero.mpr (by omega))
  have hNLy : (Ny : ℝ) * Hy = Ly := by
    simp only [Hy, gridStep_apply]; exact mul_div_cancel₀ Ly (Nat.cast_ne_zero.mpr (by omega))
  set xi := gridCoord Lx (Mx * Nx) i.1; set yj := gridCoord Ly (My * Ny) j.1
  have hxi : xi ∈ Set.Icc 0 Lx := gridCoord_mem_Icc hLx.le (by nlinarith) i
  have hyj : yj ∈ Set.Icc 0 Ly := gridCoord_mem_Icc hLy.le (by nlinarith) j
  let wy : Fin (Ny + 1) → ℝ := fun l ↦ w xi (gridCoord Ly Ny l.1)
  let wx : Fin (Ny + 1) → ℝ := fun l ↦
    interp1DGrid Nx Mx (fun k ↦ w (gridCoord Lx Nx k.1) (gridCoord Ly Ny l.1)) i
  have hsplit : ((fun q : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
        w (gridCoord Lx (Mx * Nx) q.1.1) (gridCoord Ly (My * Ny) q.2.1)) -
      interp2D Nx Ny Mx My (fun q : Fin (Nx + 1) × Fin (Ny + 1) ↦
        w (gridCoord Lx Nx q.1.1) (gridCoord Ly Ny q.2.1))) (i, j) =
      (w xi yj - interp1DGrid Ny My wy j) + interp1DGrid Ny My (wy - wx) j := by
    simp only [Pi.sub_apply, interp2D_apply, interpY_apply, interpX_apply, interp1DGrid_sub, wx, wy,
      xi, yj]; ring
  have hterm1 : |w xi yj - interp1DGrid Ny My wy j| ≤ (1 / 24 : ℝ) * M4 * H ^ 4 := by
    rw [interp1DGrid_eq_interp1D hLy hNy hMy]
    have h1 := interp1D_error_le hHy hNy (f := fun s ↦ w xi s)
      (fun s hs ↦ (hw xi hxi s (hNLy ▸ hs)).2.1) (fun s hs ↦ (hw xi hxi s (hNLy ▸ hs)).2.2.2)
      (hNLy.symm ▸ hyj)
    rw [show (fun k : Fin (Ny + 1) ↦ w xi ((k.1 : ℝ) * Hy)) = wy by
      ext l; simp [wy, gridCoord_apply, Hy]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hHy.le (le_max_right Hx Hy) 4) (by positivity))
  have hslice_x : ∀ l : Fin (Ny + 1), |(wy - wx) l| ≤ (1 / 24 : ℝ) * M4 * H ^ 4 := fun l ↦ by
    have hyl : gridCoord Ly Ny l.1 ∈ Set.Icc 0 Ly := gridCoord_mem_Icc hLy.le (by omega) l
    simp only [Pi.sub_apply, wy, wx]; rw [interp1DGrid_eq_interp1D hLx hNx hMx]
    have h1 := interp1D_error_le hHx hNx (f := fun s ↦ w s (gridCoord Ly Ny l.1))
      (fun s hs ↦ (hw s (hNLx ▸ hs) _ hyl).1) (fun s hs ↦ (hw s (hNLx ▸ hs) _ hyl).2.2.1)
      (hNLx.symm ▸ hxi)
    rw [show (fun k : Fin (Nx + 1) ↦ w ((k.1 : ℝ) * Hx) (gridCoord Ly Ny l.1)) =
      (fun k : Fin (Nx + 1) ↦ w (gridCoord Lx Nx k.1) (gridCoord Ly Ny l.1)) by
      ext k; simp [gridCoord_apply, Hx]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hHx.le (le_max_left Hx Hy) 4) (by positivity))
  rw [hsplit]
  dsimp only at hp
  rcases hp with hi0 | hiN | hj0 | hjN
  · have hi_eq : i = 0 := Fin.ext hi0
    have hdiff0 : wy - wx = 0 := by
      ext l
      simp only [Pi.sub_apply, Pi.zero_apply, wy, wx, xi, hi_eq, Fin.val_zero,
        interp1DGrid_zero_node hNx hMx, gridCoord_zero, sub_self]
    rw [hdiff0, interp1DGrid_zero, Pi.zero_apply, add_zero]
    exact hterm1
  · have hi_eq : i = Fin.last (Mx * Nx) := Fin.ext hiN
    have hdiff0 : wy - wx = 0 := by
      ext l
      simp only [Pi.sub_apply, Pi.zero_apply, wy, wx, xi, hi_eq, Fin.val_last,
        interp1DGrid_last_node hNx hMx, gridCoord_last (by nlinarith : Mx * Nx ≠ 0),
        gridCoord_last (by omega : Nx ≠ 0), sub_self]
    rw [hdiff0, interp1DGrid_zero, Pi.zero_apply, add_zero]
    exact hterm1
  · have hj_eq : j = 0 := Fin.ext hj0
    have ht1 : w xi yj - interp1DGrid Ny My wy j = 0 := by
      simp only [hj_eq, yj, Fin.val_zero, interp1DGrid_zero_node hNy hMy, wy, gridCoord_zero,
        sub_self]
    rw [ht1, zero_add, hj_eq, interp1DGrid_zero_node hNy hMy]
    exact hslice_x 0
  · have hj_eq : j = Fin.last (My * Ny) := Fin.ext hjN
    have ht1 : w xi yj - interp1DGrid Ny My wy j = 0 := by
      simp only [hj_eq, yj, Fin.val_last, interp1DGrid_last_node hNy hMy, wy,
        gridCoord_last (by nlinarith : My * Ny ≠ 0), gridCoord_last (by omega : Ny ≠ 0), sub_self]
    rw [ht1, zero_add, hj_eq, interp1DGrid_last_node hNy hMy]
    exact hslice_x (Fin.last Ny)

private lemma abs_compactY_le {nx ny : ℕ} {w q : GridFun nx ny}
    (hwq : ∀ p, |w p| ≤ q p) (i : Fin (nx + 1)) {j : Fin (ny + 1)} (hj1 : 1 ≤ j.1)
    (hj2 : j.1 + 1 ≤ ny) :
    |compactY w (i, j)| ≤ compactY q (i, j) := by
  rw [compactY_apply_interior w i hj1 hj2, compactY_apply_interior q i hj1 hj2, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have h1 := abs_add_le (w (i, ⟨j.1 - 1, by omega⟩) + 10 * w (i, j)) (w (i, ⟨j.1 + 1, by omega⟩))
  have h2 := abs_add_le (w (i, ⟨j.1 - 1, by omega⟩)) (10 * w (i, j))
  have h10 : |10 * w (i, j)| = 10 * |w (i, j)| := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
  linarith [hwq (i, ⟨j.1 - 1, by omega⟩), hwq (i, j), hwq (i, ⟨j.1 + 1, by omega⟩)]

/-- Discrete `L^2` norm bound for the compact operator applied to a boundary-supported grid
function: `\|\mathcal{A}_h (v_\partial)\|_h \le \frac{1}{7} \sqrt{L_x L_y} B` whenever
`|v| \le B` on `\partial\omega_h` and `n_x, n_y \ge 3`. -/
theorem normH_compactOp_boundaryMask_le {Lx Ly B : ℝ} {nx ny : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hnx : 3 ≤ nx) (hny : 3 ≤ ny) (hB : 0 ≤ B)
    {v : GridFun nx ny}
    (hv : ∀ p, (p.1.1 = 0 ∨ p.1.1 = nx ∨ p.2.1 = 0 ∨ p.2.1 = ny) → |v p| ≤ B) :
    normH (gridStep Lx nx) (gridStep Ly ny) (compactOp (boundaryMask v)) ≤
      (1 / 7 : ℝ) * Real.sqrt (Lx * Ly) * B := by
  set hx := gridStep Lx nx; set hy := gridStep Ly ny
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  let indX : GridFun nx ny := fun p ↦ if p.1.1 = 0 ∨ p.1.1 = nx then 1 else 0
  let indY : GridFun nx ny := fun p ↦ if p.2.1 = 0 ∨ p.2.1 = ny then 1 else 0
  have hpt_bd : ∀ p, |boundaryMask v p| ≤ B * (indX p + indY p) := fun p ↦ by
    rw [boundaryMask_apply]
    by_cases hp : p.1.1 = 0 ∨ p.1.1 = nx ∨ p.2.1 = 0 ∨ p.2.1 = ny
    · simp only [hp, ↓reduceIte]
      have hge1 : (1 : ℝ) ≤ indX p + indY p := by
        dsimp only [indX, indY]
        rcases hp with h | h | h | h
        · simp [h]; split_ifs <;> norm_num
        · simp [h]; split_ifs <;> norm_num
        · simp [h]; split_ifs <;> norm_num
        · simp [h]; split_ifs <;> norm_num
      exact (hv p hp).trans (by nlinarith)
    · simp only [hp, ↓reduceIte, abs_zero]
      have hnn : 0 ≤ indX p + indY p := by dsimp only [indX, indY]; split_ifs <;> norm_num
      exact mul_nonneg hB hnn
  have hcompact_pt : ∀ p : Fin (nx - 1) × Fin (ny - 1),
      |compactOp (boundaryMask v) (iIdx p.1, iIdx p.2)| ≤
        |(B • compactOp indX + B • compactOp indY) (iIdx p.1, iIdx p.2)| := by
    intro ⟨i, j⟩
    have hi1 : 1 ≤ (iIdx i).1 := by rw [iIdx_val]; omega
    have hi2 : (iIdx i).1 + 1 ≤ nx := by rw [iIdx_val]; omega
    have hj1 : 1 ≤ (iIdx j).1 := by rw [iIdx_val]; omega
    have hj2 : (iIdx j).1 + 1 ≤ ny := by rw [iIdx_val]; omega
    have hY_le : ∀ r : Fin (nx + 1) × Fin (ny + 1),
        r.2 = iIdx j → |compactY (boundaryMask v) r| ≤
          compactY (B • (indX + indY)) r := fun r hr ↦ by
      rcases r with ⟨r1, r2⟩; dsimp only at hr; subst hr
      exact abs_compactY_le (fun q ↦ by
        simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hpt_bd q) r1 hj1 hj2
    have hX_le : |compactOp (boundaryMask v) (iIdx i, iIdx j)| ≤
        compactOp (B • (indX + indY)) (iIdx i, iIdx j) := by
      rw [compactOp_def, compactOp_def, compactX_apply_interior _ hi1 hi2,
        compactX_apply_interior _ hi1 hi2, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h1 := abs_add_le
        (compactY (boundaryMask v) (⟨(iIdx i).1 - 1, by omega⟩, iIdx j) +
          10 * compactY (boundaryMask v) (iIdx i, iIdx j))
        (compactY (boundaryMask v) (⟨(iIdx i).1 + 1, by omega⟩, iIdx j))
      have h2 := abs_add_le
        (compactY (boundaryMask v) (⟨(iIdx i).1 - 1, by omega⟩, iIdx j))
        (10 * compactY (boundaryMask v) (iIdx i, iIdx j))
      have h10 : |10 * compactY (boundaryMask v) (iIdx i, iIdx j)| =
          10 * |compactY (boundaryMask v) (iIdx i, iIdx j)| := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith [hY_le (⟨(iIdx i).1 - 1, by omega⟩, iIdx j) rfl, hY_le (iIdx i, iIdx j) rfl,
        hY_le (⟨(iIdx i).1 + 1, by omega⟩, iIdx j) rfl]
    have hlin : compactOp (B • (indX + indY)) = B • compactOp indX + B • compactOp indY := by
      rw [compactOp_smul, compactOp_add, smul_add]
    rw [hlin] at hX_le
    exact hX_le.trans (le_abs_self _)
  have hindX_eval : ∀ i : Fin (nx - 1), ∀ j : Fin (ny - 1),
      compactOp indX (iIdx i, iIdx j) = if i.1 = 0 ∨ i.1 = nx - 2 then (1 / 12 : ℝ) else 0 := by
    intro i j
    have hi1 : 1 ≤ (iIdx i).1 := by rw [iIdx_val]; omega
    have hi2 : (iIdx i).1 + 1 ≤ nx := by rw [iIdx_val]; omega
    have hj1 : 1 ≤ (iIdx j).1 := by rw [iIdx_val]; omega
    have hj2 : (iIdx j).1 + 1 ≤ ny := by rw [iIdx_val]; omega
    have hYconst : ∀ k : Fin (nx + 1), compactY indX (k, iIdx j) = indX (k, iIdx j) := fun k ↦ by
      rw [compactY_apply_interior indX k hj1 hj2]; dsimp only [indX]; ring
    rw [compactOp_def, compactX_apply_interior _ hi1 hi2, hYconst, hYconst, hYconst]
    dsimp only [indX]
    have hmid : ¬((iIdx i).1 = 0 ∨ (iIdx i).1 = nx) := by rw [iIdx_val]; omega
    have hleft : ((iIdx i).1 - 1 = 0 ∨ (iIdx i).1 - 1 = nx) ↔ i.1 = 0 := by rw [iIdx_val]; omega
    have hright : ((iIdx i).1 + 1 = 0 ∨ (iIdx i).1 + 1 = nx) ↔ i.1 = nx - 2 := by
      rw [iIdx_val]; omega
    have hne0 : nx - 2 ≠ 0 := by omega
    simp only [hmid, ↓reduceIte, hleft, hright]
    by_cases h0 : i.1 = 0
    · simp [h0, hne0.symm]
    · by_cases hlast : i.1 = nx - 2
      · simp [hlast, hne0]
      · simp [h0, hlast]
  have hindY_eval : ∀ i : Fin (nx - 1), ∀ j : Fin (ny - 1),
      compactOp indY (iIdx i, iIdx j) = if j.1 = 0 ∨ j.1 = ny - 2 then (1 / 12 : ℝ) else 0 := by
    intro i j
    have hi1 : 1 ≤ (iIdx i).1 := by rw [iIdx_val]; omega
    have hi2 : (iIdx i).1 + 1 ≤ nx := by rw [iIdx_val]; omega
    have hj1 : 1 ≤ (iIdx j).1 := by rw [iIdx_val]; omega
    have hj2 : (iIdx j).1 + 1 ≤ ny := by rw [iIdx_val]; omega
    have hXconst : ∀ l : Fin (ny + 1), compactX indY (iIdx i, l) = indY (iIdx i, l) := fun l ↦ by
      rw [compactX_apply_interior indY hi1 hi2]; dsimp only [indY]; ring
    rw [compactOp_eq_compactY_compactX, compactY_apply_interior _ _ hj1 hj2,
      hXconst, hXconst, hXconst]
    dsimp only [indY]
    have hmid : ¬((iIdx j).1 = 0 ∨ (iIdx j).1 = ny) := by rw [iIdx_val]; omega
    have hleft : ((iIdx j).1 - 1 = 0 ∨ (iIdx j).1 - 1 = ny) ↔ j.1 = 0 := by rw [iIdx_val]; omega
    have hright : ((iIdx j).1 + 1 = 0 ∨ (iIdx j).1 + 1 = ny) ↔ j.1 = ny - 2 := by
      rw [iIdx_val]; omega
    have hne0 : ny - 2 ≠ 0 := by omega
    simp only [hmid, ↓reduceIte, hleft, hright]
    by_cases h0 : j.1 = 0
    · simp [h0, hne0.symm]
    · by_cases hlast : j.1 = ny - 2
      · simp [hlast, hne0]
      · simp [h0, hlast]
  have hsum_1d : ∀ m : ℕ, 3 ≤ m →
      ∑ k : Fin (m - 1), (if k.1 = 0 ∨ k.1 = m - 2 then (1 / 12 : ℝ) else 0) ^ 2 ≤ 1 / 72 := by
    intro m hm
    calc ∑ k : Fin (m - 1), (if k.1 = 0 ∨ k.1 = m - 2 then (1 / 12 : ℝ) else 0) ^ 2
        ≤ ∑ k : Fin (m - 1),
            ((if k.1 = 0 then (1 / 144 : ℝ) else 0) +
              (if k.1 = m - 2 then (1 / 144 : ℝ) else 0)) :=
          Finset.sum_le_sum fun k _ ↦ by
            by_cases h1 : k.1 = 0
            · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl h1)),
                ite_eq_left_of_eq_true _ _ (eq_true h1)]
              have hnn : 0 ≤ if k.1 = m - 2 then (1 / 144 : ℝ) else 0 := by split_ifs <;> norm_num
              linarith
            · by_cases h2 : k.1 = m - 2
              · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr h2)),
                  ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_left_of_eq_true _ _ (eq_true h2)]
                norm_num
              · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨h1, h2⟩)),
                  ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_right_of_eq_false _ _ (eq_false h2)]
                norm_num
      _ = (∑ k : Fin (m - 1), if k.1 = 0 then (1 / 144 : ℝ) else 0) +
            (∑ k : Fin (m - 1), if k.1 = m - 2 then (1 / 144 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = 1 / 144 + 1 / 144 := by
          have ha : (∑ k : Fin (m - 1), if k.1 = 0 then (1 / 144 : ℝ) else 0) = 1 / 144 := by
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (m - 1))]
            · simp
            · intro b _ hb; simp [show b.1 ≠ 0 from fun h ↦ hb (Fin.ext h)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hb : (∑ k : Fin (m - 1), if k.1 = m - 2 then (1 / 144 : ℝ) else 0) = 1 / 144 := by
            rw [Finset.sum_eq_single (⟨m - 2, by omega⟩ : Fin (m - 1))]
            · simp
            · intro b _ hb; simp [show b.1 ≠ m - 2 from fun h ↦ hb (Fin.ext h)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [ha, hb]
      _ = 1 / 72 := by norm_num
  have hnormX : normH hx hy (compactOp indX) ≤ (1 / 14 : ℝ) * Real.sqrt (Lx * Ly) := by
    rw [normH_def, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      innerH_def]
    have hsum : ∑ p : Fin (nx - 1) × Fin (ny - 1),
        compactOp indX (iIdx p.1, iIdx p.2) * compactOp indX (iIdx p.1, iIdx p.2) ≤
        ((ny : ℕ) : ℝ) * (1 / 72 : ℝ) := by
      rw [Fintype.sum_prod_type_right]
      calc ∑ j : Fin (ny - 1), ∑ i : Fin (nx - 1),
            compactOp indX (iIdx i, iIdx j) * compactOp indX (iIdx i, iIdx j)
          ≤ ∑ _j : Fin (ny - 1), (1 / 72 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            simpa only [hindX_eval, ← sq] using hsum_1d nx hnx
        _ = ((ny - 1 : ℕ) : ℝ) * (1 / 72 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (ny : ℝ) * (1 / 72 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast Nat.sub_le ny 1
    have hnx_pos : (0 : ℝ) < (nx : ℝ) := Nat.cast_pos.mpr (by omega)
    have hny_pos : (0 : ℝ) < (ny : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnx3 : (3 : ℝ) ≤ (nx : ℝ) := by exact_mod_cast hnx
    calc hx * hy * ∑ p : Fin (nx - 1) × Fin (ny - 1),
            compactOp indX (iIdx p.1, iIdx p.2) * compactOp indX (iIdx p.1, iIdx p.2)
        ≤ hx * hy * ((ny : ℝ) * (1 / 72 : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Lx * Ly / (72 * (nx : ℝ)) := by
          simp only [hx, hy, gridStep_apply]; field_simp [hnx_pos.ne', hny_pos.ne']
      _ ≤ Lx * Ly / (72 * 3) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ ≤ (1 / 14 : ℝ) ^ 2 * (Lx * Ly) := by nlinarith [mul_pos hLx hLy]
  have hnormY : normH hx hy (compactOp indY) ≤ (1 / 14 : ℝ) * Real.sqrt (Lx * Ly) := by
    rw [normH_def, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      innerH_def]
    have hsum : ∑ p : Fin (nx - 1) × Fin (ny - 1),
        compactOp indY (iIdx p.1, iIdx p.2) * compactOp indY (iIdx p.1, iIdx p.2) ≤
        ((nx : ℕ) : ℝ) * (1 / 72 : ℝ) := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin (nx - 1), ∑ j : Fin (ny - 1),
            compactOp indY (iIdx i, iIdx j) * compactOp indY (iIdx i, iIdx j)
          ≤ ∑ _i : Fin (nx - 1), (1 / 72 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            simpa only [hindY_eval, ← sq] using hsum_1d ny hny
        _ = ((nx - 1 : ℕ) : ℝ) * (1 / 72 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (nx : ℝ) * (1 / 72 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast Nat.sub_le nx 1
    have hnx_pos : (0 : ℝ) < (nx : ℝ) := Nat.cast_pos.mpr (by omega)
    have hny_pos : (0 : ℝ) < (ny : ℝ) := Nat.cast_pos.mpr (by omega)
    have hny3 : (3 : ℝ) ≤ (ny : ℝ) := by exact_mod_cast hny
    calc hx * hy * ∑ p : Fin (nx - 1) × Fin (ny - 1),
            compactOp indY (iIdx p.1, iIdx p.2) * compactOp indY (iIdx p.1, iIdx p.2)
        ≤ hx * hy * ((nx : ℝ) * (1 / 72 : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Lx * Ly / (72 * (ny : ℝ)) := by
          simp only [hx, hy, gridStep_apply]; field_simp [hnx_pos.ne', hny_pos.ne']
      _ ≤ Lx * Ly / (72 * 3) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ ≤ (1 / 14 : ℝ) ^ 2 * (Lx * Ly) := by nlinarith [mul_pos hLx hLy]
  have hle_sum : normH hx hy (compactOp (boundaryMask v)) ≤
      normH hx hy (B • compactOp indX + B • compactOp indY) := by
    rw [normH_def, normH_def]; apply Real.sqrt_le_sqrt
    rw [innerH_def, innerH_def]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun p _ ↦ by
      rw [← sq, ← sq, ← sq_abs (compactOp (boundaryMask v) _),
        ← sq_abs ((B • compactOp indX + B • compactOp indY) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcompact_pt p) 2
  calc normH hx hy (compactOp (boundaryMask v))
      ≤ normH hx hy (B • compactOp indX + B • compactOp indY) := hle_sum
    _ ≤ normH hx hy (B • compactOp indX) + normH hx hy (B • compactOp indY) :=
        normH_add_le hhx.le hhy.le _ _
    _ = |B| * normH hx hy (compactOp indX) + |B| * normH hx hy (compactOp indY) := by
        rw [normH_smul, normH_smul]
    _ = B * normH hx hy (compactOp indX) + B * normH hx hy (compactOp indY) := by
        rw [abs_of_nonneg hB]
    _ ≤ B * ((1 / 14 : ℝ) * Real.sqrt (Lx * Ly)) + B * ((1 / 14 : ℝ) * Real.sqrt (Lx * Ly)) :=
        add_le_add (mul_le_mul_of_nonneg_left hnormX hB) (mul_le_mul_of_nonneg_left hnormY hB)
    _ = (1 / 7 : ℝ) * Real.sqrt (Lx * Ly) * B := by ring

end InhomogeneousHelpers

end Papers.arxiv_2310_09599
