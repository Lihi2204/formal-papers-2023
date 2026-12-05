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
public import Papers.arxiv_2310_09599.TruncationError

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Section 5 (Part 1): Periodic Coarse Scheme and Core Energy Infrastructure (`arXiv:2310.09599`)

Formalization of the periodic scheme predicates, error constants, DOC-kernel energy estimate,
coarse-grid solvability/uniqueness/convergence, and global non-uniqueness erratum witness from
Section 5 of Zhang and Fu (`arXiv:2310.09599`, DOI `10.1051/m2an/2024008`).

## Main declarations

- `IsPeriodicNonlinearSol`, `IsPeriodicAuxSol`, `periodicNewtonF`, `IsPeriodicFineSol`:
  periodic coarse nonlinear, cut-off auxiliary, Newton-linearized, and fine linear schemes.
- `periodicSharpConstC8`, `periodicConstC8`, `periodicConstC9`, `periodicConstC10`,
  `periodicConstC12`: explicit error constants matching Section 5 of the source paper.
- `periodic_doc_gronwall_bound`, `double_sum_docKernel_truncErrPer_le`: unified periodic
  DOC-kernel energy estimate and double-sum truncation-error bound.
- `periodic_aux_solva`, `periodic_aux_unique`, `periodic_aux_conver`, `periodic_coarse_conver`:
  solvability, uniqueness, and fourth-order convergence of the periodic coarse nonlinear scheme.
- `periodic_nonlinear_global_nonuniqueness`: constructive erratum witness showing that without
  restricting to `B_\delta`, the coarse nonlinear periodic scheme can admit distinct solutions.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_09599

open scoped BigOperators InnerProductSpace
open NumericalAnalysis NumericalAnalysis.VariableBDF2

/-! ### 1. Periodic Scheme Predicates and Explicit Error Constants -/

section SchemeDefs

/-- Coarse-grid periodic nonlinear compact BDF2 scheme (`\eqref{schp:coar_equ1}`). -/
def IsPeriodicNonlinearSol (Lx Ly c : ℝ) (Nx Ny N : ℕ) (f : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0 : GridFun Nx Ny) (u : ℕ → GridFun Nx Ny) : Prop :=
  u 0 = u0 ∧
    (∀ n ∈ Finset.Icc 1 N, IsPeriodicGrid (u n)) ∧
    ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin Nx × Fin Ny,
      let q : Fin (Nx + 1) × Fin (Ny + 1) := (p.1.succ, p.2.succ)
      bdf2Diff τ (fun k ↦ compactOpPer (u k)) n q -
          c * compactLaplacianPer (gridStep Lx Nx) (gridStep Ly Ny) (u n) q =
        compactOpPer (fun r ↦ f (u n r)) q +
          compactOpPer (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) q

theorem isPeriodicNonlinearSol_iff (Lx Ly c : ℝ) (Nx Ny N : ℕ) (f : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0 : GridFun Nx Ny) (u : ℕ → GridFun Nx Ny) :
    IsPeriodicNonlinearSol Lx Ly c Nx Ny N f g t τ u0 u ↔
      u 0 = u0 ∧
        (∀ n ∈ Finset.Icc 1 N, IsPeriodicGrid (u n)) ∧
        ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin Nx × Fin Ny,
          let q : Fin (Nx + 1) × Fin (Ny + 1) := (p.1.succ, p.2.succ)
          bdf2Diff τ (fun k ↦ compactOpPer (u k)) n q -
              c * compactLaplacianPer (gridStep Lx Nx) (gridStep Ly Ny) (u n) q =
            compactOpPer (fun r ↦ f (u n r)) q +
              compactOpPer (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) q :=
  Iff.rfl

/-- Periodic auxiliary compact BDF2 scheme with globally Lipschitz cut-off `\bar{f}`. -/
def IsPeriodicAuxSol (Lx Ly c m M δ : ℝ) (Nx Ny N : ℕ) (f : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0 : GridFun Nx Ny) (u : ℕ → GridFun Nx Ny) : Prop :=
  IsPeriodicNonlinearSol Lx Ly c Nx Ny N (cutoffFun f (m - δ) (M + δ)) g t τ u0 u

theorem isPeriodicAuxSol_iff (Lx Ly c m M δ : ℝ) (Nx Ny N : ℕ) (f : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0 : GridFun Nx Ny) (u : ℕ → GridFun Nx Ny) :
    IsPeriodicAuxSol Lx Ly c m M δ Nx Ny N f g t τ u0 u ↔
      IsPeriodicNonlinearSol Lx Ly c Nx Ny N (cutoffFun f (m - δ) (M + δ)) g t τ u0 u :=
  Iff.rfl

/-- Pointwise Newton linearization `F(v, w) = f(v) + f'(v) (w - v)` (`\eqref{def:F}`). -/
noncomputable def periodicNewtonF {Nx Ny : ℕ} (f : ℝ → ℝ) (v w : GridFun Nx Ny) :
    GridFun Nx Ny :=
  fun p ↦ f (v p) + deriv f (v p) * (w p - v p)

theorem periodicNewtonF_def {Nx Ny : ℕ} (f : ℝ → ℝ) (v w : GridFun Nx Ny) :
    periodicNewtonF f v w = fun p ↦ f (v p) + deriv f (v p) * (w p - v p) := by
  unfold periodicNewtonF; rfl

@[simp, grind =]
theorem periodicNewtonF_apply {Nx Ny : ℕ} (f : ℝ → ℝ) (v w : GridFun Nx Ny)
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    periodicNewtonF f v w p = f (v p) + deriv f (v p) * (w p - v p) := by
  rw [periodicNewtonF_def]

/-- Fine-grid periodic linearized compact BDF2 scheme (`\eqref{schp:fine_equ1}`). -/
def IsPeriodicFineSol (Lx Ly c : ℝ) (Nx Ny Mx My N : ℕ) (f : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0h : GridFun (Mx * Nx) (My * Ny))
    (uH : ℕ → GridFun Nx Ny) (uh : ℕ → GridFun (Mx * Nx) (My * Ny)) : Prop :=
  uh 0 = u0h ∧
    (∀ n ∈ Finset.Icc 1 N, IsPeriodicGrid (uh n)) ∧
    ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Mx * Nx) × Fin (My * Ny),
      let q : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) := (p.1.succ, p.2.succ)
      bdf2Diff τ (fun k ↦ compactOpPer (uh k)) n q -
          c * compactLaplacianPer (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) (uh n) q =
        compactOpPer (periodicNewtonF f (interp2D Nx Ny Mx My (uH n)) (uh n)) q +
          compactOpPer (sampleGrid Lx Ly (Mx * Nx) (My * Ny) (fun x y ↦ g x y (t n))) q

theorem isPeriodicFineSol_iff (Lx Ly c : ℝ) (Nx Ny Mx My N : ℕ) (f : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0h : GridFun (Mx * Nx) (My * Ny))
    (uH : ℕ → GridFun Nx Ny) (uh : ℕ → GridFun (Mx * Nx) (My * Ny)) :
    IsPeriodicFineSol Lx Ly c Nx Ny Mx My N f g t τ u0h uH uh ↔
      uh 0 = u0h ∧
        (∀ n ∈ Finset.Icc 1 N, IsPeriodicGrid (uh n)) ∧
        ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Mx * Nx) × Fin (My * Ny),
          let q : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) := (p.1.succ, p.2.succ)
          bdf2Diff τ (fun k ↦ compactOpPer (uh k)) n q -
              c * compactLaplacianPer (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) (uh n) q =
            compactOpPer (periodicNewtonF f (interp2D Nx Ny Mx My (uH n)) (uh n)) q +
              compactOpPer (sampleGrid Lx Ly (Mx * Nx) (My * Ny) (fun x y ↦ g x y (t n))) q :=
  Iff.rfl

/-- Sharp periodic coarse-grid error constant
`9 \exp(6 K_f T) \max(2 C_5 + C_6 T, 3 C_7 T)`. -/
noncomputable def periodicSharpConstC8 (Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ) : ℝ :=
  9 * Real.exp (6 * Kf * T) *
    max (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
      (3 * truncConstC7 Lx Ly c Ms6 * T)

theorem periodicSharpConstC8_def (Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ) :
    periodicSharpConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 =
      9 * Real.exp (6 * Kf * T) *
        max (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
          (3 * truncConstC7 Lx Ly c Ms6 * T) := by unfold periodicSharpConstC8; rfl

@[simp, grind =] theorem periodicSharpConstC8_apply (Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ) :
    periodicSharpConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 =
      9 * Real.exp (6 * Kf * T) *
        max (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
          (3 * truncConstC7 Lx Ly c Ms6 * T) :=
  periodicSharpConstC8_def Lx Ly T c Kf Mt2 Mt3 Ms6

/-- Paper's coarse-grid error constant
`C_8 = 12 \exp(4 \sqrt{3} K_f T) \max(2 C_5 + C_6 T, 3 C_7 T)`. -/
noncomputable def periodicConstC8 (Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ) : ℝ :=
  12 * Real.exp (4 * Real.sqrt 3 * Kf * T) *
    max (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
      (3 * truncConstC7 Lx Ly c Ms6 * T)

theorem periodicConstC8_def (Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ) :
    periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 =
      12 * Real.exp (4 * Real.sqrt 3 * Kf * T) *
        max (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
          (3 * truncConstC7 Lx Ly c Ms6 * T) := by unfold periodicConstC8; rfl

@[simp, grind =] theorem periodicConstC8_apply (Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ) :
    periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 =
      12 * Real.exp (4 * Real.sqrt 3 * Kf * T) *
        max (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
          (3 * truncConstC7 Lx Ly c Ms6 * T) :=
  periodicConstC8_def Lx Ly T c Kf Mt2 Mt3 Ms6

/-- The sharp periodic constant `periodicSharpConstC8` is bounded above by `periodicConstC8`. -/
theorem periodicSharpConstC8_le_periodicConstC8 {Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ}
    (hT : 0 ≤ T) (hKf : 0 ≤ Kf) (hMs6 : 0 ≤ Ms6) :
    periodicSharpConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 ≤
      periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 := by
  rw [periodicSharpConstC8_apply, periodicConstC8_apply]
  have h6 : (6 : ℝ) ≤ 4 * Real.sqrt 3 := by
    have hsq : (6 : ℝ) ^ 2 ≤ (4 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hexp : Real.exp (6 * Kf * T) ≤ Real.exp (4 * Real.sqrt 3 * Kf * T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hKf hT])
  have hmax : 0 ≤ max (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
      (3 * truncConstC7 Lx Ly c Ms6 * T) :=
    le_max_of_le_right (by rw [truncConstC7_apply]; positivity)
  exact mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos (6 * Kf * T)]) hmax

/-- Periodic `L^2` interpolation error constant `C_9 = C_2 + C_3 C_8`. -/
noncomputable def periodicConstC9 (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 : ℝ) : ℝ :=
  cubicErrConstC2 Lx Ly M4 + lagrangeConstC3 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6

theorem periodicConstC9_def (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 : ℝ) :
    periodicConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 =
      cubicErrConstC2 Lx Ly M4 + lagrangeConstC3 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 := by
  unfold periodicConstC9; rfl

@[simp, grind =] theorem periodicConstC9_apply (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 : ℝ) :
    periodicConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 =
      cubicErrConstC2 Lx Ly M4 + lagrangeConstC3 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 :=
  periodicConstC9_def Lx Ly T c Kf Mt2 Mt3 Ms6 M4

/-- Periodic `L^\infty` interpolation error constant `C_{10} = C_1 + \sqrt{\rho} C_4 C_8`. -/
noncomputable def periodicConstC10 (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) : ℝ :=
  cubicErrConstC1 M4 +
    Real.sqrt ρ * lagrangeConstC4 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6

theorem periodicConstC10_def (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) :
    periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ =
      cubicErrConstC1 M4 +
        Real.sqrt ρ * lagrangeConstC4 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 := by
  unfold periodicConstC10; rfl

@[simp, grind =] theorem periodicConstC10_apply (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) :
    periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ =
      cubicErrConstC1 M4 +
        Real.sqrt ρ * lagrangeConstC4 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 :=
  periodicConstC10_def Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ

/-- Periodic fine-grid two-grid error constant
`C_{12} = 3 \exp(6 K_f T) \max(6 C_5 + 3 C_6 T + C_9 C_{10} K_f T, 9 C_7 T)`. -/
noncomputable def periodicConstC12 (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) : ℝ :=
  3 * Real.exp (6 * Kf * T) *
    max (6 * truncConstC5 Lx Ly Mt2 + 3 * truncConstC6 Lx Ly Mt3 * T +
        periodicConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 *
          periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ * Kf * T)
      (9 * truncConstC7 Lx Ly c Ms6 * T)

theorem periodicConstC12_def (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) :
    periodicConstC12 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ =
      3 * Real.exp (6 * Kf * T) *
        max (6 * truncConstC5 Lx Ly Mt2 + 3 * truncConstC6 Lx Ly Mt3 * T +
            periodicConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 *
              periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ * Kf * T)
          (9 * truncConstC7 Lx Ly c Ms6 * T) := by unfold periodicConstC12; rfl

@[simp, grind =] theorem periodicConstC12_apply (Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ : ℝ) :
    periodicConstC12 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ =
      3 * Real.exp (6 * Kf * T) *
        max (6 * truncConstC5 Lx Ly Mt2 + 3 * truncConstC6 Lx Ly Mt3 * T +
            periodicConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 *
              periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ * Kf * T)
          (9 * truncConstC7 Lx Ly c Ms6 * T) :=
  periodicConstC12_def Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ

end SchemeDefs

/-! ### 2. Shared Periodic Infrastructure (One-Step Solvability and DOC-Kernel Energy Estimate) -/

section PeriodicCore

/-- Extract basic nonnegativity and ordering bounds from a periodic regular solution. -/
theorem periodicRegularSolution_bounds {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hT : 0 ≤ T)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    m ≤ M ∧ 0 ≤ Mt2 ∧ 0 ≤ Mt3 ∧ 0 ≤ Ms6 := by
  have hreg0 := ((isPeriodicRegularSolution_iff ..).mp hreg).1
  have ⟨_, hrange, htreg, hsreg⟩ := (isRegularSolution_iff ..).mp hreg0
  have h0 := hrange 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ 0 ⟨le_rfl, hT⟩
  have ht := htreg 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ 0 ⟨le_rfl, hT⟩
  have hs := hsreg 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ 0 ⟨le_rfl, hT⟩
  exact ⟨h0.1.trans h0.2, (abs_nonneg _).trans ht.2.1, (abs_nonneg _).trans ht.2.2,
    (abs_nonneg _).trans hs.2.2.1⟩

/-- The leading BDF2 kernel entry satisfies `b_0^{(n)} \ge 1 / \tau_n`. -/
theorem bdf2Kernel_zero_ge_inv {t τ : ℕ → ℝ} {N n : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) (hn : n ∈ Finset.Icc 1 N) :
    1 / τ n ≤ bdf2Kernel τ n 0 := by
  have hnIcc := Finset.mem_Icc.mp hn
  have hτn : 0 < τ n := hmesh.tau_pos hn
  by_cases hn1 : n = 1
  · subst hn1; rw [bdf2Kernel_one_zero]
  · have hn2 : 2 ≤ n := by omega
    have hτp : 0 < τ (n - 1) := hmesh.tau_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [bdf2Kernel_zero]
    have hr : 0 < stepRatio τ n := stepRatio_pos hn2 hτn hτp
    rw [div_le_div_iff₀ hτn (mul_pos hτn (by linarith))]
    nlinarith

/-- Split the BDF2 difference at step `n \ge 1` into leading term `b_0^{(n)} w^n` minus history. -/
theorem bdf2Diff_split_head {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (w : ℕ → E) {n : ℕ} (hn : 1 ≤ n) :
    ∃ hist : E,
      (∀ w' : ℕ → E, (∀ k < n, w' k = w k) →
        bdf2Diff τ w' n = bdf2Kernel τ n 0 • w' n - hist) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨(1 / τ 1) • w 0, fun w' hw' ↦ ?_⟩
    rw [bdf2Diff_one, bdf2Kernel_one_zero, smul_sub, hw' 0 (by omega)]
  · have hn2 : 2 ≤ n := by omega
    refine ⟨bdf2Kernel τ n 0 • w (n - 1) - bdf2Kernel τ n 1 • (w (n - 1) - w (n - 2)),
      fun w' hw' ↦ ?_⟩
    rw [bdf2Diff_of_two_le τ w' hn2, hw' (n - 1) (by omega), hw' (n - 2) (by omega), smul_sub]
    abel

private lemma normPer_le_of_pointwise {Nx Ny : ℕ} {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    {w q : GridFun Nx Ny} (h : ∀ p : Fin Nx × Fin Ny,
      |w (p.1.succ, p.2.succ)| ≤ q (p.1.succ, p.2.succ)) :
    normPer hx hy w ≤ normPer hx hy q := by
  rw [normPer_def, normPer_def]
  apply Real.sqrt_le_sqrt
  rw [innerPer_def, innerPer_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (mul_nonneg hhx hhy)
  change w (p.1.succ, p.2.succ) * w (p.1.succ, p.2.succ) ≤
    q (p.1.succ, p.2.succ) * q (p.1.succ, p.2.succ)
  rw [← sq, ← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h p) 2

/-- Periodic `L^2` bound for a grid function bounded pointwise by `a |v| + |b|`. -/
theorem normPer_comp_affine_le {Nx Ny : ℕ} {hx hy a : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (ha : 0 ≤ a) {w v b : GridFun Nx Ny}
    (h : ∀ p : Fin Nx × Fin Ny,
      |w (p.1.succ, p.2.succ)| ≤ a * |v (p.1.succ, p.2.succ)| + |b (p.1.succ, p.2.succ)|) :
    normPer hx hy w ≤ a * normPer hx hy v + normPer hx hy b := by
  let q : GridFun Nx Ny := fun r ↦ a * |v r| + |b r|
  have h1 : normPer hx hy w ≤ normPer hx hy q := normPer_le_of_pointwise hhx hhy h
  have hqeq : q = a • (fun r ↦ |v r|) + (fun r ↦ |b r|) := by ext r; simp [q]
  have habs : ∀ u : GridFun Nx Ny, normPer hx hy (fun r ↦ |u r|) = normPer hx hy u := by
    intro u; rw [normPer_def, normPer_def, innerPer_def, innerPer_def]
    congr 2; exact Finset.sum_congr rfl fun p _ ↦ by rw [← sq, ← sq, sq_abs]
  calc normPer hx hy w ≤ normPer hx hy q := h1
    _ ≤ normPer hx hy (a • fun r ↦ |v r|) + normPer hx hy (fun r ↦ |b r|) := by
        rw [hqeq]; exact normPer_add_le hhx hhy _ _
    _ = a * normPer hx hy v + normPer hx hy b := by
        rw [normPer_smul, abs_of_nonneg ha, habs, habs]

private lemma continuous_discreteL2_coord {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    (p : ι) : Continuous (fun ξ : DiscreteL2Space ι w ↦ ξ p) := by
  have hlin : Continuous (DiscreteL2Space.toFunLinearEquiv (ι := ι) (w := w)) :=
    (DiscreteL2Space.toFunLinearEquiv (ι := ι) (w := w)).toLinearMap.continuous_of_finiteDimensional
  exact (continuous_apply p).comp hlin

private lemma continuous_discreteL2_mk {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {X : Type*} [TopologicalSpace X] {F : X → ι → ℝ} (hF : ∀ p, Continuous (fun x ↦ F x p)) :
    Continuous (fun x ↦ (⟨F x⟩ : DiscreteL2Space ι w)) := by
  have hlin : Continuous (DiscreteL2Space.toFunLinearEquiv (ι := ι) (w := w)).symm :=
    (DiscreteL2Space.toFunLinearEquiv (ι := ι)
      (w := w)).symm.toLinearMap.continuous_of_finiteDimensional
  have heq : (fun x ↦ (⟨F x⟩ : DiscreteL2Space ι w)) =
      (DiscreteL2Space.toFunLinearEquiv (ι := ι) (w := w)).symm ∘ F := by
    ext x p; simp [DiscreteL2Space.toFunLinearEquiv_symm_apply]
  rw [heq]
  exact hlin.comp (continuous_pi hF)

private lemma continuous_fromPeriodicL2_coord {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {hx hy : ℝ} [Fact (0 < hx * hy)] (r : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      fromPeriodicL2 hx hy ξ r) := by
  have h := continuous_discreteL2_coord (ι := Fin Nx × Fin Ny) (w := hx * hy)
    (⟨if r.1.1 = 0 then Nx - 1 else r.1.1 - 1, have := NeZero.pos Nx; by split_ifs <;> omega⟩,
     ⟨if r.2.1 = 0 then Ny - 1 else r.2.1 - 1, have := NeZero.pos Ny; by split_ifs <;> omega⟩)
  simpa only [fromPeriodicL2_apply] using h

private lemma continuous_compactOpPer_from {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {hx hy : ℝ} [Fact (0 < hx * hy)]
    {F : GridFun Nx Ny → GridFun Nx Ny}
    (hF : ∀ r, Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      F (fromPeriodicL2 hx hy ξ) r))
    (r : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      compactOpPer (F (fromPeriodicL2 hx hy ξ)) r) := by
  have hY : ∀ s : Fin (Nx + 1) × Fin (Ny + 1),
      Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
        compactYPer (F (fromPeriodicL2 hx hy ξ)) s) := fun s ↦ by
    simp only [compactYPer_apply]
    exact (((hF _).add (continuous_const.mul (hF _))).add (hF _)).div_const 12
  simp only [compactOpPer_apply, compactXPer_apply]
  exact (((hY _).add (continuous_const.mul (hY _))).add (hY _)).div_const 12

private lemma continuous_compactLaplacianPer_from {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {hx hy : ℝ} [Fact (0 < hx * hy)] (r : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      compactLaplacianPer hx hy (fromPeriodicL2 hx hy ξ) r) := by
  have hbase := continuous_fromPeriodicL2_coord (Nx := Nx) (Ny := Ny) (hx := hx) (hy := hy)
  have hdY : ∀ s, Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      diff2YPer hy (fromPeriodicL2 hx hy ξ) s) := fun s ↦ by
    simp only [diff2YPer_apply]
    exact (((hbase _).sub (continuous_const.mul (hbase _))).add (hbase _)).div_const _
  have hdX : ∀ s, Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      diff2XPer hx (fromPeriodicL2 hx hy ξ) s) := fun s ↦ by
    simp only [diff2XPer_apply]
    exact (((hbase _).sub (continuous_const.mul (hbase _))).add (hbase _)).div_const _
  have hc1 : Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      compactXPer (diff2YPer hy (fromPeriodicL2 hx hy ξ)) r) := by
    simp only [compactXPer_apply]
    exact (((hdY _).add (continuous_const.mul (hdY _))).add (hdY _)).div_const 12
  have hc2 : Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      compactYPer (diff2XPer hx (fromPeriodicL2 hx hy ξ)) r) := by
    simp only [compactYPer_apply]
    exact (((hdX _).add (continuous_const.mul (hdX _))).add (hdX _)).div_const 12
  simp only [compactLaplacianPer_apply]
  exact hc1.add hc2

/-- General one-step existence on the periodic grid via Temam's acute-angle zero theorem. -/
theorem periodic_step_exists {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    {hx hy b0 c Kf C0 : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hb0 : 0 < b0)
    (hc : 0 ≤ c) (hKf : 6 * Kf ≤ b0)
    (rhs : GridFun Nx Ny) (F : GridFun Nx Ny → GridFun Nx Ny)
    (hF_cont : ∀ r, Continuous (fun w : GridFun Nx Ny ↦ F w r))
    (hF_bound : ∀ w : GridFun Nx Ny, normPer hx hy (F w) ≤ Kf * normPer hx hy w + C0) :
    ∃ w : GridFun Nx Ny, IsPeriodicGrid w ∧
      ∀ p : Fin Nx × Fin Ny,
        let q : Fin (Nx + 1) × Fin (Ny + 1) := (p.1.succ, p.2.succ)
        b0 * compactOpPer w q - c * compactLaplacianPer hx hy w q =
          compactOpPer (F w) q + rhs q := by
  have : NeZero Nx := ⟨by omega⟩
  have : NeZero Ny := ⟨by omega⟩
  have : Fact (0 < hx * hy) := ⟨mul_pos hhx hhy⟩
  let P : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) →
      DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) := fun ξ ↦
    let w := fromPeriodicL2 hx hy ξ
    toPeriodicL2 hx hy
      (b0 • compactOpPer w - c • compactLaplacianPer hx hy w - compactOpPer (F w) - rhs)
  have hF_from : ∀ r, Continuous (fun ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) ↦
      F (fromPeriodicL2 hx hy ξ) r) := fun r ↦
    (hF_cont r).comp (continuous_pi fun s ↦ continuous_fromPeriodicL2_coord s)
  have hP_cont : Continuous P := by
    have hP_eq : P = fun ξ ↦
        (⟨fun p ↦ b0 * compactOpPer (fromPeriodicL2 hx hy ξ) (p.1.succ, p.2.succ) -
          c * compactLaplacianPer hx hy (fromPeriodicL2 hx hy ξ) (p.1.succ, p.2.succ) -
          compactOpPer (F (fromPeriodicL2 hx hy ξ)) (p.1.succ, p.2.succ) -
          rhs (p.1.succ, p.2.succ)⟩ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy)) := by
      ext ξ p
      simp only [P, toPeriodicL2_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hP_eq]
    refine continuous_discreteL2_mk fun p ↦ ?_
    have h1 := (continuous_const (y := b0)).mul (continuous_compactOpPer_from (hx := hx) (hy := hy)
      (F := id) (fun r ↦ continuous_fromPeriodicL2_coord r) (p.1.succ, p.2.succ))
    have h2 := (continuous_const (y := c)).mul (continuous_compactLaplacianPer_from (Nx := Nx)
      (Ny := Ny) (hx := hx) (hy := hy) (p.1.succ, p.2.succ))
    have h3 := continuous_compactOpPer_from (hx := hx) (hy := hy) hF_from (p.1.succ, p.2.succ)
    exact ((h1.sub h2).sub h3).sub continuous_const
  set cCoerc : ℝ := (5 / 18 : ℝ) * b0
  set bCoerc : ℝ := max 0 C0 + normPer hx hy rhs
  have hcCoerc : 0 < cCoerc := by positivity
  have hcoerc : ∀ ξ : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy),
      cCoerc * ‖ξ‖ ^ 2 - bCoerc * ‖ξ‖ ≤ inner ℝ (P ξ) ξ := by
    intro ξ
    set w := fromPeriodicL2 hx hy ξ
    have hξw : toPeriodicL2 hx hy w = ξ := toPeriodicL2_fromPeriodicL2 hx hy ξ
    have hnorm : ‖ξ‖ = normPer hx hy w := by rw [← hξw, norm_toPeriodicL2_eq_normPer]
    have hinner : inner ℝ (P ξ) ξ =
        b0 * innerPer hx hy (compactOpPer w) w +
          c * (-innerPer hx hy (compactLaplacianPer hx hy w) w) -
          innerPer hx hy (compactOpPer (F w)) w - innerPer hx hy rhs w := by
      have h0 : inner ℝ (P ξ) ξ =
          innerPer hx hy
            (b0 • compactOpPer w - c • compactLaplacianPer hx hy w - compactOpPer (F w) - rhs)
            w := by
        simpa only [P, hξw] using inner_toPeriodicL2_eq_innerPer hx hy
          (b0 • compactOpPer w - c • compactLaplacianPer hx hy w - compactOpPer (F w) - rhs) w
      rw [h0, innerPer_sub_left, innerPer_sub_left, innerPer_sub_left,
        innerPer_smul_left, innerPer_smul_left]
      ring
    have h1 : (4 / 9 : ℝ) * b0 * normPer hx hy w ^ 2 ≤ b0 * innerPer hx hy (compactOpPer w) w := by
      have hge := innerPer_compactOpPer_self_ge hhx.le hhy.le w
      rw [normPer_sq hhx.le hhy.le w]; nlinarith
    have h2 : 0 ≤ c * (-innerPer hx hy (compactLaplacianPer hx hy w) w) :=
      mul_nonneg hc (neg_innerPer_compactLaplacianPer_nonneg hhx hhy w)
    have h3 : innerPer hx hy (compactOpPer (F w)) w ≤
        (Kf * normPer hx hy w + max 0 C0) * normPer hx hy w := by
      calc innerPer hx hy (compactOpPer (F w)) w
          ≤ normPer hx hy (compactOpPer (F w)) * normPer hx hy w :=
            innerPer_le_normPer_mul_normPer hhx.le hhy.le _ _
        _ ≤ normPer hx hy (F w) * normPer hx hy w :=
            mul_le_mul_of_nonneg_right (normPer_compactOpPer_le hhx.le hhy.le _)
              (normPer_nonneg hx hy w)
        _ ≤ (Kf * normPer hx hy w + max 0 C0) * normPer hx hy w :=
            mul_le_mul_of_nonneg_right
              ((hF_bound w).trans (add_le_add le_rfl (le_max_right 0 C0)))
              (normPer_nonneg hx hy w)
    have h4 : innerPer hx hy rhs w ≤ normPer hx hy rhs * normPer hx hy w :=
      innerPer_le_normPer_mul_normPer hhx.le hhy.le rhs w
    rw [hinner, hnorm]
    dsimp only [cCoerc, bCoerc]
    have hnw2 : 0 ≤ normPer hx hy w ^ 2 := sq_nonneg _
    nlinarith [h1, h2, h3, h4, hKf, hnw2]
  obtain ⟨ξ, _, hPξ⟩ := exists_zero_of_quadratic_inner_lower_bound hP_cont hcCoerc
    (lt_add_one (max 0 (bCoerc / cCoerc))) hcoerc
  refine ⟨fromPeriodicL2 hx hy ξ, isPeriodicGrid_fromPeriodicL2 hx hy ξ, fun p ↦ ?_⟩
  have hp : P ξ p = 0 := by rw [hPξ, DiscreteL2Space.zero_apply]
  simp only [P, toPeriodicL2_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp
  dsimp only [Fin.succ]
  linarith

/-- Congruence of the periodic discrete inner product when two functions agree on active nodes. -/
theorem innerPer_eq_of_eq_on_periodic {Nx Ny : ℕ} {hx hy : ℝ}
    {u v w : GridFun Nx Ny}
    (h : ∀ p : Fin Nx × Fin Ny, u (p.1.succ, p.2.succ) = v (p.1.succ, p.2.succ)) :
    innerPer hx hy u w = innerPer hx hy v w := by
  rw [innerPer_def, innerPer_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change u (p.1.succ, p.2.succ) * w (p.1.succ, p.2.succ) =
    v (p.1.succ, p.2.succ) * w (p.1.succ, p.2.succ)
  rw [h p]

private lemma sum_Icc_triangle_swap_real (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, F k m =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc m n, F k m := by
  simp_rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩
  · intro _ _; rfl

/-- Unified periodic DOC-kernel energy estimate + variable-step discrete Grönwall bound. -/
theorem periodic_doc_gronwall_bound {Nx Ny N : ℕ} {hx hy T c Kf B : ℝ}
    {t τ : ℕ → ℝ} {e nl rem : ℕ → GridFun Nx Ny} {β : ℕ → ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hc : 0 ≤ c) (hKf : 0 ≤ Kf) (hB : 0 ≤ B)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hτ : 6 * Kf * maxStep τ N ≤ 1)
    (he0 : e 0 = 0)
    (heq : ∀ m ∈ Finset.Icc 1 N, ∀ p : Fin Nx × Fin Ny,
      let q : Fin (Nx + 1) × Fin (Ny + 1) := (p.1.succ, p.2.succ)
      bdf2Diff τ (fun k ↦ compactOpPer (e k)) m q -
          c * compactLaplacianPer hx hy (e m) q =
        compactOpPer (nl m) q + rem m q)
    (hnl : ∀ m ∈ Finset.Icc 1 N, normPer hx hy (nl m) ≤ Kf * normPer hx hy (e m) + β m)
    (hβ : ∀ m ∈ Finset.Icc 1 N, 0 ≤ β m)
    (hS : ∀ n ∈ Finset.Icc 1 N,
      2 * (2 * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β m +
        3 * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
          docKernel τ k (k - m) * normPer hx hy (rem m)) ≤ B) :
    ∀ n ∈ Finset.Icc 1 N, normPer hx hy (e n) ≤ (3 / 2 : ℝ) * Real.exp (6 * Kf * T) * B := by
  have hτ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < τ k := fun k hk ↦ hmesh.tau_pos hk
  -- Step 1: Quadratic energy inequality for `normAPer (e n) ^ 2`
  have hquad : ∀ n ∈ Finset.Icc 1 N,
      normAPer hx hy (e n) ^ 2 ≤
        3 * Kf * ∑ k ∈ Finset.Icc 1 n, normAPer hx hy (e k) *
            ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normAPer hx hy (e m) +
          2 * ∑ k ∈ Finset.Icc 1 n, normAPer hx hy (e k) *
            ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β m +
          3 * ∑ k ∈ Finset.Icc 1 n, normAPer hx hy (e k) *
            ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normPer hx hy (rem m) := by
    intro n hn
    have hnN := (Finset.mem_Icc.mp hn).2
    have hstep_eq : ∀ k ∈ Finset.Icc 1 n,
        2 * innerPer hx hy (compactOpPer (e k - e (k - 1))) (e k) -
          2 * c * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) *
            innerPer hx hy (compactLaplacianPer hx hy (e m)) (e k) =
        2 * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) *
            innerPer hx hy (compactOpPer (nl m)) (e k) +
          2 * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * innerPer hx hy (rem m) (e k) := by
      intro k hk
      have hkIcc := Finset.mem_Icc.mp hk
      have hinv := sum_docKernel_smul_bdf2Diff (τ := τ) (fun j ↦ compactOpPer (e j))
        hkIcc.1 (fun j hj ↦ hτ_pos j (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (hkIcc.2.trans hnN)⟩))
      have hpw : ∀ p : Fin Nx × Fin Ny,
          (compactOpPer (e k - e (k - 1)) -
            c • ∑ m ∈ Finset.Icc 1 k,
              docKernel τ k (k - m) • compactLaplacianPer hx hy (e m)) (p.1.succ, p.2.succ) =
          ((∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) • compactOpPer (nl m)) +
            ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) • rem m) (p.1.succ, p.2.succ) := by
        intro p
        have hqinv : compactOpPer (e k - e (k - 1)) (p.1.succ, p.2.succ) =
            ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) *
              bdf2Diff τ (fun j ↦ compactOpPer (e j)) m (p.1.succ, p.2.succ) := by
          rw [compactOpPer_sub, ← hinv]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [hqinv, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmN : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (hkIcc.2.trans hnN)⟩
        have hmp := heq m hmN p
        dsimp only at hmp
        linear_combination docKernel τ k (k - m) * hmp
      have hlin_inner : ∀ (F : ℕ → GridFun Nx Ny),
          innerPer hx hy (∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) • F m) (e k) =
            ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * innerPer hx hy (F m) (e k) := by
        intro F
        induction (Finset.Icc 1 k) using Finset.cons_induction with
        | empty => simp [innerPer_def]
        | cons a s ha ih =>
          rw [Finset.sum_cons, innerPer_add_left, innerPer_smul_left, Finset.sum_cons, ih]
      have hinner := innerPer_eq_of_eq_on_periodic (hx := hx) (hy := hy) (w := e k) hpw
      rw [innerPer_sub_left, innerPer_smul_left, innerPer_add_left,
        hlin_inner, hlin_inner, hlin_inner] at hinner
      linarith
    have htele : normAPer hx hy (e n) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 n, 2 * innerPer hx hy (compactOpPer (e k - e (k - 1))) (e k) := by
      have hsub : ∀ k ∈ Finset.Icc 1 n,
          normAPer hx hy (e k) ^ 2 - normAPer hx hy (e (k - 1)) ^ 2 ≤
            2 * innerPer hx hy (compactOpPer (e k - e (k - 1))) (e k) := fun k _ ↦ by
        rw [innerPer_compactOpPer_sub_self hhx.le hhy.le]
        linarith [sq_nonneg (normAPer hx hy (e k - e (k - 1)))]
      have hsum_tele : ∀ r, ∑ k ∈ Finset.Icc 1 r,
          (normAPer hx hy (e k) ^ 2 - normAPer hx hy (e (k - 1)) ^ 2) =
            normAPer hx hy (e r) ^ 2 - normAPer hx hy (e 0) ^ 2 := by
        intro r; induction r with
        | zero => simp
        | succ r ih =>
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
      have he0norm : normAPer hx hy (e 0) = 0 := by
        rw [he0, normAPer_def, compactOpPer_zero, innerPer_def]; simp
      calc normAPer hx hy (e n) ^ 2
          = normAPer hx hy (e n) ^ 2 - normAPer hx hy (e 0) ^ 2 := by rw [he0norm]; ring
        _ = ∑ k ∈ Finset.Icc 1 n, (normAPer hx hy (e k) ^ 2 - normAPer hx hy (e (k - 1)) ^ 2) :=
            (hsum_tele n).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 n, 2 * innerPer hx hy (compactOpPer (e k - e (k - 1))) (e k) :=
            Finset.sum_le_sum hsub
    have hdiff_nn : 0 ≤ -(2 * c * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
        docKernel τ k (k - m) * innerPer hx hy (compactLaplacianPer hx hy (e m)) (e k)) := by
      have hpsd := neg_kernel_sum_compactLaplacianPer_nonneg
        (θ := fun k m ↦ docKernel τ k (k - m))
        (fun a ↦ docKernel_posSemidef
          (fun k hk ↦ hτ_pos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2.trans hnN⟩))
          (fun k hk ↦ hratio.le (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2.trans hnN⟩)) a)
        hhx hhy e
      have : -(2 * c * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
          docKernel τ k (k - m) * innerPer hx hy (compactLaplacianPer hx hy (e m)) (e k)) =
          (2 * c) * (-∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * innerPer hx hy (compactLaplacianPer hx hy (e m)) (e k)) := by
        ring
      rw [this]; exact mul_nonneg (by linarith) hpsd
    have hsum_id :
        (∑ k ∈ Finset.Icc 1 n, 2 * innerPer hx hy (compactOpPer (e k - e (k - 1))) (e k)) -
          2 * c * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * innerPer hx hy (compactLaplacianPer hx hy (e m)) (e k) =
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * innerPer hx hy (compactOpPer (nl m)) (e k) +
          2 * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * innerPer hx hy (rem m) (e k) := by
      have h := Finset.sum_congr rfl hstep_eq
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact h
    have hnl_sum :
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * innerPer hx hy (compactOpPer (nl m)) (e k) ≤
          3 * Kf * ∑ k ∈ Finset.Icc 1 n, normAPer hx hy (e k) *
              ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normAPer hx hy (e m) +
            2 * ∑ k ∈ Finset.Icc 1 n, normAPer hx hy (e k) *
              ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β m := by
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          2 * ∑ m ∈ Finset.Icc 1 k,
              docKernel τ k (k - m) * innerPer hx hy (compactOpPer (nl m)) (e k) ≤
            3 * Kf * (normAPer hx hy (e k) *
                ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normAPer hx hy (e m)) +
              2 * (normAPer hx hy (e k) *
                ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β m) := by
        intro k hk
        have hkIcc := Finset.mem_Icc.mp hk
        have hinner : ∑ m ∈ Finset.Icc 1 k,
              docKernel τ k (k - m) * innerPer hx hy (compactOpPer (nl m)) (e k) ≤
            ∑ m ∈ Finset.Icc 1 k,
              docKernel τ k (k - m) *
                (((3 / 2 : ℝ) * Kf * normAPer hx hy (e m) + β m) * normAPer hx hy (e k)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmIcc := Finset.mem_Icc.mp hm
          have hmN : m ∈ Finset.Icc 1 N :=
            Finset.mem_Icc.mpr ⟨hmIcc.1, hmIcc.2.trans (hkIcc.2.trans hnN)⟩
          refine mul_le_mul_of_nonneg_left ?_
            (docKernel_pos hmIcc.1 hmIcc.2 (hkIcc.2.trans hnN) hτ_pos).le
          calc innerPer hx hy (compactOpPer (nl m)) (e k)
              ≤ |innerPer hx hy (compactOpPer (nl m)) (e k)| := le_abs_self _
            _ ≤ normAPer hx hy (nl m) * normAPer hx hy (e k) :=
                innerPer_compactOpPer_le hhx.le hhy.le _ _
            _ ≤ normPer hx hy (nl m) * normAPer hx hy (e k) :=
                mul_le_mul_of_nonneg_right (compact_norm_equiv_periodic hhx.le hhy.le _).2
                  (normAPer_nonneg hx hy _)
            _ ≤ (Kf * normPer hx hy (e m) + β m) * normAPer hx hy (e k) :=
                mul_le_mul_of_nonneg_right (hnl m hmN) (normAPer_nonneg hx hy _)
            _ ≤ ((3 / 2 : ℝ) * Kf * normAPer hx hy (e m) + β m) * normAPer hx hy (e k) :=
                mul_le_mul_of_nonneg_right (by
                  have h32 := normPer_le_three_halves_mul_normAPer hhx.le hhy.le (e m); nlinarith)
                  (normAPer_nonneg hx hy _)
        have hrew : 2 * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) *
              (((3 / 2 : ℝ) * Kf * normAPer hx hy (e m) + β m) * normAPer hx hy (e k)) =
            3 * Kf * (normAPer hx hy (e k) *
                ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normAPer hx hy (e m)) +
              2 * (normAPer hx hy (e k) *
                ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β m) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      calc 2 * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
              docKernel τ k (k - m) * innerPer hx hy (compactOpPer (nl m)) (e k)
          = ∑ k ∈ Finset.Icc 1 n, 2 * ∑ m ∈ Finset.Icc 1 k,
              docKernel τ k (k - m) * innerPer hx hy (compactOpPer (nl m)) (e k) :=
            Finset.mul_sum ..
        _ ≤ ∑ k ∈ Finset.Icc 1 n, (3 * Kf * (normAPer hx hy (e k) *
                ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normAPer hx hy (e m)) +
              2 * (normAPer hx hy (e k) *
                ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β m)) := Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hrem_sum :
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * innerPer hx hy (rem m) (e k) ≤
          3 * ∑ k ∈ Finset.Icc 1 n, normAPer hx hy (e k) *
            ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normPer hx hy (rem m) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkIcc := Finset.mem_Icc.mp hk
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmIcc := Finset.mem_Icc.mp hm
      have hθ : 0 ≤ docKernel τ k (k - m) :=
        (docKernel_pos hmIcc.1 hmIcc.2 (hkIcc.2.trans hnN) hτ_pos).le
      have hcs := innerPer_le_normPer_mul_normPer hhx.le hhy.le (rem m) (e k)
      have h32 := normPer_le_three_halves_mul_normAPer hhx.le hhy.le (e k)
      have hrnn := normPer_nonneg hx hy (rem m)
      have h1 : innerPer hx hy (rem m) (e k) ≤
          (3 / 2 : ℝ) * normPer hx hy (rem m) * normAPer hx hy (e k) := by nlinarith
      nlinarith
    linarith
  -- Step 2: Maximize `normAPer (e k)` over `k ∈ Icc 1 n` to get linear Grönwall recurrence
  have hrec : ∀ n ∈ Finset.Icc 1 N,
      normAPer hx hy (e n) ≤
        6 * Kf * ∑ k ∈ Finset.Icc 1 (n - 1), τ k * normAPer hx hy (e k) + B := by
    intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnIcc.1⟩⟩
    obtain ⟨nStar, hnStar_mem, hnStar_max⟩ :=
      Finset.exists_max_image (Finset.Icc 1 n) (fun k ↦ normAPer hx hy (e k)) hne
    have hnStarIcc := Finset.mem_Icc.mp hnStar_mem
    have hnStarN : nStar ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨hnStarIcc.1, hnStarIcc.2.trans hnIcc.2⟩
    have hM_ge_n : normAPer hx hy (e n) ≤ normAPer hx hy (e nStar) :=
      hnStar_max n (Finset.mem_Icc.mpr ⟨hnIcc.1, le_rfl⟩)
    set M := normAPer hx hy (e nStar)
    have hM_nn : 0 ≤ M := normAPer_nonneg hx hy _
    have hlin_n : normAPer hx hy (e n) ≤
        3 * Kf * ∑ k ∈ Finset.Icc 1 n, τ k * normAPer hx hy (e k) + B / 2 := by
      by_cases hM0 : M = 0
      · have hzero : normAPer hx hy (e n) ≤ 0 := hM_ge_n.trans (le_of_eq hM0)
        have hsum_nn : 0 ≤ 3 * Kf * ∑ k ∈ Finset.Icc 1 n, τ k * normAPer hx hy (e k) :=
          mul_nonneg (by linarith) (Finset.sum_nonneg fun k hk ↦ mul_nonneg
            (hτ_pos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
              (Finset.mem_Icc.mp hk).2.trans hnIcc.2⟩)).le (normAPer_nonneg hx hy _))
        linarith
      · have hMpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        have hq := hquad nStar hnStarN
        have ht1 : ∑ k ∈ Finset.Icc 1 nStar, normAPer hx hy (e k) *
              ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normAPer hx hy (e m) ≤
            M * ∑ k ∈ Finset.Icc 1 nStar, τ k * normAPer hx hy (e k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkIcc := Finset.mem_Icc.mp hk
          have hinner : ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normAPer hx hy (e m) ≤
              M * τ k := by
            calc ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * normAPer hx hy (e m)
                ≤ ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * M :=
                  Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
                    (hnStar_max m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
                      (Finset.mem_Icc.mp hm).2.trans (hkIcc.2.trans hnStarIcc.2)⟩))
                    (docKernel_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
                      (hkIcc.2.trans (hnStarIcc.2.trans hnIcc.2)) hτ_pos).le
              _ = M * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) := by
                  rw [← Finset.sum_mul, mul_comm]
              _ = M * τ k := by rw [sum_docKernel_row τ hkIcc.1]
          have := mul_le_mul_of_nonneg_left hinner (normAPer_nonneg hx hy (e k))
          linarith
        have hbound_M : ∀ (g : ℕ → ℝ), (∀ m ∈ Finset.Icc 1 N, 0 ≤ g m) →
            ∑ k ∈ Finset.Icc 1 nStar, normAPer hx hy (e k) *
              ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * g m ≤
            M * ∑ k ∈ Finset.Icc 1 nStar, ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * g m := by
          intro g hg; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (hnStar_max k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
              (Finset.mem_Icc.mp hk).2.trans hnStarIcc.2⟩))
            (Finset.sum_nonneg fun m hm ↦ mul_nonneg
              (docKernel_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
                ((Finset.mem_Icc.mp hk).2.trans (hnStarIcc.2.trans hnIcc.2)) hτ_pos).le
              (hg m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
                (Finset.mem_Icc.mp hm).2.trans ((Finset.mem_Icc.mp hk).2.trans
                  (hnStarIcc.2.trans hnIcc.2))⟩)))
        have ht2 := hbound_M β hβ
        have ht3 := hbound_M (fun m ↦ normPer hx hy (rem m)) (fun _ _ ↦ normPer_nonneg hx hy _)
        have hM_le : M ≤
            3 * Kf * ∑ k ∈ Finset.Icc 1 nStar, τ k * normAPer hx hy (e k) +
              2 * ∑ k ∈ Finset.Icc 1 nStar, ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β m +
              3 * ∑ k ∈ Finset.Icc 1 nStar, ∑ m ∈ Finset.Icc 1 k,
                docKernel τ k (k - m) * normPer hx hy (rem m) := by
          nlinarith [hq, ht1, ht2, ht3, hMpos]
        have hext1 : ∑ k ∈ Finset.Icc 1 nStar, τ k * normAPer hx hy (e k) ≤
            ∑ k ∈ Finset.Icc 1 n, τ k * normAPer hx hy (e k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnStarIcc.2)
            fun k hk _ ↦ mul_nonneg (hτ_pos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
              (Finset.mem_Icc.mp hk).2.trans hnIcc.2⟩)).le (normAPer_nonneg hx hy _)
        have hSnStar := hS nStar hnStarN
        nlinarith [hM_ge_n, hM_le, hext1, hSnStar]
    have hsplit : ∑ k ∈ Finset.Icc 1 n, τ k * normAPer hx hy (e k) =
        ∑ k ∈ Finset.Icc 1 (n - 1), τ k * normAPer hx hy (e k) + τ n * normAPer hx hy (e n) := by
      have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    rw [hsplit] at hlin_n
    have hτn_le : τ n ≤ maxStep τ N := tau_le_maxStep hn
    have hsmall : 3 * Kf * τ n ≤ 1 / 2 := by nlinarith
    have hnn : 0 ≤ normAPer hx hy (e n) := normAPer_nonneg hx hy _
    nlinarith
  -- Step 3: Apply `variableStep_discrete_gronwall`
  let ξ : ℕ → ℝ := fun k ↦ if k = 0 then B else 0
  have hξ_nn : ∀ k ∈ Finset.Icc 0 N, 0 ≤ ξ k := fun k _ ↦ by
    dsimp only [ξ]; split_ifs <;> linarith
  have hξ_sum : ∀ n, ∑ k ∈ Finset.Icc 0 n, ξ k = B := fun n ↦ by
    rw [Finset.sum_eq_single 0]
    · simp [ξ]
    · intro k _ hk0; simp [ξ, hk0]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩) h0
  have hgron := variableStep_discrete_gronwall (τ := τ) (ξ := ξ)
    (w := fun k ↦ normAPer hx hy (e k)) (lam := 6 * Kf) (N := N)
    (by linarith) (fun k hk ↦ (hτ_pos k hk).le) hξ_nn
    (fun n hn ↦ by rw [hξ_sum]; exact hrec n hn)
  intro n hn
  have hgn := hgron n hn
  rw [hξ_sum] at hgn
  have hsum_τ : ∑ k ∈ Finset.Icc 1 (n - 1), τ k ≤ T := by
    calc ∑ k ∈ Finset.Icc 1 (n - 1), τ k
        ≤ ∑ k ∈ Finset.Icc 1 N, τ k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (by have := (Finset.mem_Icc.mp hn).2; omega))
            fun k hk _ ↦ (hτ_pos k hk).le
      _ = T := hmesh.sum_tau_eq_T
  have hexp_le : Real.exp (6 * Kf * ∑ k ∈ Finset.Icc 1 (n - 1), τ k) ≤ Real.exp (6 * Kf * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_τ (by linarith))
  calc normPer hx hy (e n)
      ≤ (3 / 2 : ℝ) * normAPer hx hy (e n) := normPer_le_three_halves_mul_normAPer hhx.le hhy.le _
    _ ≤ (3 / 2 : ℝ) * (Real.exp (6 * Kf * ∑ k ∈ Finset.Icc 1 (n - 1), τ k) * B) :=
        mul_le_mul_of_nonneg_left hgn (by norm_num)
    _ ≤ (3 / 2 : ℝ) * (Real.exp (6 * Kf * T) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le hB) (by norm_num)
    _ = (3 / 2 : ℝ) * Real.exp (6 * Kf * T) * B := by ring

/-- Double DOC-kernel sum estimate for the periodic local truncation error. -/
theorem double_sum_docKernel_truncErrPer_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {Nx Ny N n : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hn : n ∈ Finset.Icc 1 N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
        docKernel τ k (k - m) *
          normPer (gridStep Lx Nx) (gridStep Ly Ny) (truncErrPer Lx Ly c Nx Ny u t τ m) ≤
      (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T) * maxStep τ N ^ 2 +
        3 * truncConstC7 Lx Ly c Ms6 * T * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  have hnIcc := Finset.mem_Icc.mp hn
  have hN : 1 ≤ N := le_trans hnIcc.1 hnIcc.2
  have hτ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < τ k := fun k hk ↦ hmesh.tau_pos hk
  have hτ_le_T : maxStep τ N ≤ T := by
    rw [maxStep_le_iff hN]
    intro k hk
    calc τ k ≤ ∑ j ∈ Finset.Icc 1 N, τ j :=
          Finset.single_le_sum (fun j hj ↦ (hτ_pos j hj).le) hk
      _ = T := hmesh.sum_tau_eq_T
  have hT_pos : 0 < T := hmesh.T_pos hN
  have ⟨_, hMt2_nn, hMt3_nn, hMs6_nn⟩ := periodicRegularSolution_bounds hLx hLy hT_pos.le hreg
  have hC5_nn : 0 ≤ truncConstC5 Lx Ly Mt2 := by rw [truncConstC5_apply]; positivity
  have hC6_nn : 0 ≤ truncConstC6 Lx Ly Mt3 := by rw [truncConstC6_apply]; positivity
  have hC7_nn : 0 ≤ truncConstC7 Lx Ly c Ms6 := by rw [truncConstC7_apply]; positivity
  set τm := maxStep τ N
  set H := max (gridStep Lx Nx) (gridStep Ly Ny)
  set R := fun j ↦ normPer (gridStep Lx Nx) (gridStep Ly Ny) (truncErrPer Lx Ly c Nx Ny u t τ j)
  rw [sum_Icc_triangle_swap_real]
  have hsplit : ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc j n, docKernel τ k (k - j) * R j =
      (∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1)) * R 1 +
        ∑ j ∈ Finset.Icc 2 n, (∑ k ∈ Finset.Icc j n, docKernel τ k (k - j)) * R j := by
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    trans ∑ j ∈ insert 1 (Finset.Icc 2 n), ∑ k ∈ Finset.Icc j n, docKernel τ k (k - j) * R j
    · rw [hIcc]
    · rw [Finset.sum_insert (by simp), ← Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦
        (Finset.sum_mul (Finset.Icc j n) (fun k ↦ docKernel τ k (k - j)) (R j)).symm
  rw [hsplit]
  have hcol1 : ∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1) ≤ 2 * τm :=
    sum_docKernel_col_le le_rfl hnIcc.1 hnIcc.2 hτ_pos fun k hk ↦ tau_le_maxStep hk
  have hR1 : R 1 ≤ truncConstC5 Lx Ly Mt2 * τm + truncConstC7 Lx Ly c Ms6 * H ^ 4 :=
    (truncErrPer_normPer_one_le hLx hLy hNx hNy hN hmesh hreg).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (tau_le_maxStep (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)) hC5_nn) le_rfl)
  have hterm1 : (∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1)) * R 1 ≤
      2 * τm * (truncConstC5 Lx Ly Mt2 * τm + truncConstC7 Lx Ly c Ms6 * H ^ 4) :=
    mul_le_mul hcol1 hR1 (normPer_nonneg ..) (by have := maxStep_pos hmesh hN; linarith)
  have hcol_sum : ∑ j ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc j n, docKernel τ k (k - j) ≤ T := by
    calc ∑ j ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc j n, docKernel τ k (k - j)
        ≤ ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc j n, docKernel τ k (k - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
            fun j hj _ ↦ Finset.sum_nonneg fun k hk ↦
              (docKernel_pos (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1
                ((Finset.mem_Icc.mp hk).2.trans hnIcc.2) hτ_pos).le
      _ = ∑ k ∈ Finset.Icc 1 n, τ k := sum_sum_docKernel τ n
      _ ≤ ∑ k ∈ Finset.Icc 1 N, τ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnIcc.2)
            fun k hk _ ↦ (hτ_pos k hk).le
      _ = T := hmesh.sum_tau_eq_T
  have hterm2 : ∑ j ∈ Finset.Icc 2 n, (∑ k ∈ Finset.Icc j n, docKernel τ k (k - j)) * R j ≤
      T * (truncConstC6 Lx Ly Mt3 * τm ^ 2 + truncConstC7 Lx Ly c Ms6 * H ^ 4) := by
    calc ∑ j ∈ Finset.Icc 2 n, (∑ k ∈ Finset.Icc j n, docKernel τ k (k - j)) * R j
        ≤ ∑ j ∈ Finset.Icc 2 n, (∑ k ∈ Finset.Icc j n, docKernel τ k (k - j)) *
            (truncConstC6 Lx Ly Mt3 * τm ^ 2 + truncConstC7 Lx Ly c Ms6 * H ^ 4) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_
            (Finset.sum_nonneg fun k hk ↦
              (docKernel_pos (by have := (Finset.mem_Icc.mp hj).1; omega)
                (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hnIcc.2) hτ_pos).le)
          have hjIcc := Finset.mem_Icc.mp hj
          have hRj := truncErrPer_normPer_le hLx hLy hNx hNy hjIcc.1 (hjIcc.2.trans hnIcc.2)
            hmesh hreg
          have hτj : τ j ≤ τm :=
            tau_le_maxStep (Finset.mem_Icc.mpr ⟨by omega, hjIcc.2.trans hnIcc.2⟩)
          have hτm_nn : 0 ≤ τm := (maxStep_pos hmesh hN).le
          have hmul : truncConstC6 Lx Ly Mt3 * τ j * τm ≤
              truncConstC6 Lx Ly Mt3 * τm ^ 2 := by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτj hC6_nn) hτm_nn
          exact hRj.trans (add_le_add hmul le_rfl)
      _ = (∑ j ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc j n, docKernel τ k (k - j)) *
            (truncConstC6 Lx Ly Mt3 * τm ^ 2 + truncConstC7 Lx Ly c Ms6 * H ^ 4) :=
          (Finset.sum_mul ..).symm
      _ ≤ T * (truncConstC6 Lx Ly Mt3 * τm ^ 2 + truncConstC7 Lx Ly c Ms6 * H ^ 4) :=
          mul_le_mul_of_nonneg_right hcol_sum (by positivity)
  have hH4_nn : 0 ≤ H ^ 4 := by positivity
  nlinarith [hterm1, hterm2, hτ_le_T, mul_nonneg hC7_nn hH4_nn]

end PeriodicCore

/-! ### 3. Coarse-Grid Periodic Auxiliary and Nonlinear Theorems -/

section CoarsePeriodic

/-- Existence of a solution to the periodic auxiliary cut-off scheme under
`6 K_f \tau \le 1`. -/
theorem periodic_aux_solva {Lx Ly T c m M δ Kf : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hc : 0 ≤ c) (hab : m - δ ≤ M + δ)
    (hmesh : IsTimeMesh t τ N T) (hf : HasLocalC2Bound f m M δ Kf)
    (hτ : 6 * Kf * maxStep τ N ≤ 1) (u0 : GridFun Nx Ny) :
    ∃ uBar : ℕ → GridFun Nx Ny,
      IsPeriodicAuxSol Lx Ly c m M δ Nx Ny N f g t τ u0 uBar := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hKf_nn : 0 ≤ Kf := hf.nonneg hab
  set fBar := cutoffFun f (m - δ) (M + δ)
  have hlip : ∀ x y, |fBar x - fBar y| ≤ Kf * |x - y| := hf.cutoffFun_lipschitz hab
  have hcont : Continuous fBar := hf.continuous_cutoffFun hab
  have hind : ∀ K ≤ N, ∃ uBar : ℕ → GridFun Nx Ny,
      uBar 0 = u0 ∧
      (∀ n ∈ Finset.Icc 1 K, IsPeriodicGrid (uBar n)) ∧
      (∀ n ∈ Finset.Icc 1 K, ∀ p : Fin Nx × Fin Ny,
        let q : Fin (Nx + 1) × Fin (Ny + 1) := (p.1.succ, p.2.succ)
        bdf2Diff τ (fun k ↦ compactOpPer (uBar k)) n q -
            c * compactLaplacianPer hx hy (uBar n) q =
          compactOpPer (fun r ↦ fBar (uBar n r)) q +
            compactOpPer (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) q) := by
    intro K
    induction K with
    | zero =>
      intro _; exact ⟨fun _ ↦ u0, rfl, fun n hn ↦ by simp at hn, fun n hn ↦ by simp at hn⟩
    | succ K ih =>
      intro hKN
      obtain ⟨uPrev, hu0, hperPrev, heqPrev⟩ := ih (by omega)
      have hnN : K + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hKN⟩
      have hb0_ge := bdf2Kernel_zero_ge_inv hmesh hnN
      have hτk_pos : 0 < τ (K + 1) := hmesh.tau_pos hnN
      have hb0_pos : 0 < bdf2Kernel τ (K + 1) 0 := lt_of_lt_of_le (by positivity) hb0_ge
      have h6Kf : 6 * Kf ≤ bdf2Kernel τ (K + 1) 0 := by
        have hτk_le : τ (K + 1) ≤ maxStep τ N := tau_le_maxStep hnN
        have h1 : 6 * Kf * τ (K + 1) ≤ 1 := by nlinarith
        exact ((le_div_iff₀ hτk_pos).mpr h1).trans hb0_ge
      obtain ⟨hist, hhist⟩ := bdf2Diff_split_head τ (fun k ↦ compactOpPer (uPrev k))
        (n := K + 1) (by omega)
      let rhs : GridFun Nx Ny :=
        hist + compactOpPer (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t (K + 1))))
      obtain ⟨w, hw_per, hw_eq⟩ := periodic_step_exists hNx hNy hhx hhy hb0_pos hc h6Kf rhs
        (fun v r ↦ fBar (v r)) (fun r ↦ hcont.comp (continuous_apply r))
        (fun v ↦ normPer_comp_affine_le hhx.le hhy.le hKf_nn (b := fun _ ↦ fBar 0) fun p ↦ by
          have h1 := hlip (v (p.1.succ, p.2.succ)) 0
          rw [sub_zero] at h1
          have htri := abs_sub_abs_le_abs_sub (fBar (v (p.1.succ, p.2.succ))) (fBar 0)
          linarith)
      let uNext : ℕ → GridFun Nx Ny := fun k ↦ if k = K + 1 then w else uPrev k
      refine ⟨uNext, by simp [uNext, hu0], ?_, ?_⟩
      · intro n hn
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).2 with rfl | hlt
        · simpa only [uNext, ↓reduceIte] using hw_per
        · simpa only [uNext, ne_of_lt hlt, ↓reduceIte] using
            hperPrev n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by omega⟩)
      · intro n hn p
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).2 with rfl | hlt
        · have hsp := hhist (fun k ↦ compactOpPer (uNext k))
            (fun k hk ↦ by simp [uNext, ne_of_lt hk])
          dsimp only at hsp ⊢; rw [hsp]
          have hwp := hw_eq p
          dsimp only [uNext, rhs] at hwp ⊢
          simp only [↓reduceIte, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwp ⊢
          linarith
        · have hne : n ≠ K + 1 := ne_of_lt hlt
          have hprev := heqPrev n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by omega⟩) p
          have hdiff : bdf2Diff τ (fun k ↦ compactOpPer (uNext k)) n =
              bdf2Diff τ (fun k ↦ compactOpPer (uPrev k)) n := by
            rw [bdf2Diff_def, bdf2Diff_def]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkIcc := Finset.mem_Icc.mp hk
            have hk1 : k ≠ K + 1 := by omega
            have hk2 : k - 1 ≠ K + 1 := by omega
            simp [uNext, hk1, hk2]
          dsimp only at hprev ⊢
          rw [hdiff]
          simpa only [uNext, hne, ↓reduceIte] using hprev
  obtain ⟨uBar, h1, h2, h3⟩ := hind N le_rfl
  exact ⟨uBar, h1, h2, h3⟩

/-- Uniqueness of the solution to the periodic auxiliary cut-off scheme under
`StepRatioBound τ N` and `6 K_f \tau \le 1`. -/
theorem periodic_aux_unique {Lx Ly T c m M δ Kf : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {u0 : GridFun Nx Ny}
    {u1 u2 : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hc : 0 ≤ c) (hab : m - δ ≤ M + δ)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hf : HasLocalC2Bound f m M δ Kf) (hτ : 6 * Kf * maxStep τ N ≤ 1)
    (hu1 : IsPeriodicAuxSol Lx Ly c m M δ Nx Ny N f g t τ u0 u1)
    (hu2 : IsPeriodicAuxSol Lx Ly c m M δ Nx Ny N f g t τ u0 u2) :
    ∀ n ∈ Finset.Icc 0 N, u1 n = u2 n := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hKf_nn : 0 ≤ Kf := hf.nonneg hab
  set fBar := cutoffFun f (m - δ) (M + δ)
  have hlip := hf.cutoffFun_lipschitz hab
  let e : ℕ → GridFun Nx Ny := fun k ↦ u1 k - u2 k
  let nl : ℕ → GridFun Nx Ny := fun k r ↦ fBar (u1 k r) - fBar (u2 k r)
  have hbd := periodic_doc_gronwall_bound hhx hhy hc hKf_nn le_rfl hmesh hratio hτ
    (e := e) (nl := nl) (rem := fun _ ↦ 0) (β := fun _ ↦ 0)
    (by simp [e, hu1.1, hu2.1])
    (fun m hm p ↦ by
      have h1 := hu1.2.2 m hm p
      have h2 := hu2.2.2 m hm p
      have hbd1 : bdf2Diff τ (fun k ↦ compactOpPer (u1 k - u2 k)) m =
          bdf2Diff τ (fun k ↦ compactOpPer (u1 k)) m -
            bdf2Diff τ (fun k ↦ compactOpPer (u2 k)) m := by
        simp_rw [compactOpPer_sub]; exact bdf2Diff_sub τ _ _ m
      have hnl_eq : nl m = (fun r ↦ fBar (u1 m r)) - (fun r ↦ fBar (u2 m r)) := rfl
      dsimp only [e] at h1 h2 ⊢
      rw [hbd1, compactLaplacianPer_sub, hnl_eq, compactOpPer_sub]
      simp only [Pi.sub_apply, Pi.zero_apply, add_zero] at h1 h2 ⊢
      linarith)
    (fun m _ ↦ by
      have h := normPer_comp_affine_le hhx.le hhy.le hKf_nn (w := nl m) (v := e m) (b := 0)
        fun p ↦ by
          simpa only [nl, e, Pi.sub_apply, Pi.zero_apply, abs_zero, add_zero] using
            hlip (u1 m (p.1.succ, p.2.succ)) (u2 m (p.1.succ, p.2.succ))
      have h0 : normPer hx hy (0 : GridFun Nx Ny) = 0 := by simp [normPer_def, innerPer_def]
      linarith)
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by
      have h0 : normPer hx hy (0 : GridFun Nx Ny) = 0 := by simp [normPer_def, innerPer_def]
      simp [h0])
  intro n hn
  by_cases hn0 : n = 0
  · subst hn0; rw [hu1.1, hu2.1]
  · have hn1 : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hn).2⟩
    have hle := hbd n hn1
    rw [mul_zero] at hle
    have heq0 : normPer hx hy (e n) = 0 := le_antisymm hle (normPer_nonneg hx hy _)
    have hper : IsPeriodicGrid (e n) := isPeriodicGrid_sub (hu1.2.1 n hn1) (hu2.2.1 n hn1)
    exact sub_eq_zero.mp ((normPer_eq_zero_iff hhx hhy hNx hNy hper).mp heq0)

/-- Fourth-order convergence of the periodic auxiliary scheme with both the sharp constant
`periodicSharpConstC8` and the paper's constant `periodicConstC8`. -/
theorem periodic_aux_conver {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {uBar : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hN : 1 ≤ N)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hf : HasLocalC2Bound f m M δ Kf) (hτ : 6 * Kf * maxStep τ N ≤ 1)
    (huBar : IsPeriodicAuxSol Lx Ly c m M δ Nx Ny N f g t τ
      (exactGrid Lx Ly Nx Ny u t 0) uBar) :
    ∀ n ∈ Finset.Icc 1 N,
      normPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uBar n) ≤
        periodicSharpConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) ∧
      normPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uBar n) ≤
        periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  set H := max hx hy
  set τm := maxStep τ N
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hT_pos : 0 < T := hmesh.T_pos hN
  have ⟨hmM, hMt2_nn, hMt3_nn, hMs6_nn⟩ := periodicRegularSolution_bounds hLx hLy hT_pos.le hreg
  have hreg0 := ((isPeriodicRegularSolution_iff ..).mp hreg).1
  have hrange := ((isRegularSolution_iff ..).mp hreg0).2.1
  have hab : m - δ ≤ M + δ := by linarith
  have hKf_nn : 0 ≤ Kf := hf.nonneg hab
  set fBar := cutoffFun f (m - δ) (M + δ)
  have hlip := hf.cutoffFun_lipschitz hab
  let U := exactGrid Lx Ly Nx Ny u t
  let e : ℕ → GridFun Nx Ny := fun k ↦ U k - uBar k
  let nl : ℕ → GridFun Nx Ny := fun k r ↦ fBar (U k r) - fBar (uBar k r)
  set B : ℝ := 6 * ((2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T) * τm ^ 2 +
      3 * truncConstC7 Lx Ly c Ms6 * T * H ^ 4)
  have hB_nn : 0 ≤ B := by
    simp only [B, truncConstC5_apply, truncConstC6_apply, truncConstC7_apply]; positivity
  have hbd := periodic_doc_gronwall_bound hhx hhy hc hKf_nn hB_nn hmesh hratio hτ
    (e := e) (nl := nl) (rem := truncErrPer Lx Ly c Nx Ny u t τ) (β := fun _ ↦ 0)
    (by simp [e, U, huBar.1])
    (fun k hk p ↦ by
      have hkIcc := Finset.mem_Icc.mp hk
      have hres := congrFun (exact_residual_eq_per hLx.le hLy.le hNx hNy hkIcc.2 hmesh hreg0)
        (p.1.succ, p.2.succ)
      have hsch := huBar.2.2 k hk p
      have hcut : (fun r ↦ f (U k r)) = (fun r ↦ fBar (U k r)) := by
        ext r
        have hmem := hrange _ (gridCoord_mem_Icc hLx.le hNx r.1)
          _ (gridCoord_mem_Icc hLy.le hNy r.2) _ (hmesh.mem_Icc hkIcc.2)
        exact (cutoffFun_eq_of_mem_Icc (show U k r ∈ Set.Icc (m - δ) (M + δ) by
          simp only [U, exactGrid_apply, Set.mem_Icc]
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)).symm
      have hbd1 : bdf2Diff τ (fun j ↦ compactOpPer (U j - uBar j)) k =
          bdf2Diff τ (fun j ↦ compactOpPer (U j)) k -
            bdf2Diff τ (fun j ↦ compactOpPer (uBar j)) k := by
        simp_rw [compactOpPer_sub]; exact bdf2Diff_sub τ _ _ k
      have hnl_eq : nl k = (fun r ↦ fBar (U k r)) - (fun r ↦ fBar (uBar k r)) := rfl
      dsimp only [e, U] at hres hsch hcut ⊢
      rw [hbd1, compactLaplacianPer_sub, hnl_eq, compactOpPer_sub]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hres hsch ⊢
      rw [hcut] at hres
      linarith)
    (fun k _ ↦ by
      have h := normPer_comp_affine_le hhx.le hhy.le hKf_nn (w := nl k) (v := e k) (b := 0)
        fun p ↦ by
          simpa only [nl, e, Pi.sub_apply, Pi.zero_apply, abs_zero, add_zero] using
            hlip (U k (p.1.succ, p.2.succ)) (uBar k (p.1.succ, p.2.succ))
      have h0 : normPer hx hy (0 : GridFun Nx Ny) = 0 := by simp [normPer_def, innerPer_def]
      linarith)
    (fun _ _ ↦ le_rfl)
    (fun n hn ↦ by
      have hd := double_sum_docKernel_truncErrPer_le hLx hLy hNx hNy hn hmesh hreg
      simp only [mul_zero, Finset.sum_const_zero, zero_add]
      linarith)
  intro n hn
  have h1 : normPer hx hy (e n) ≤
      periodicSharpConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (τm ^ 2 + H ^ 4) := by
    have hsharp := hbd n hn
    set Mmax := max (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
      (3 * truncConstC7 Lx Ly c Ms6 * T)
    have hB_le : B ≤ 6 * Mmax * (τm ^ 2 + H ^ 4) := by
      have hle1 := le_max_left (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
        (3 * truncConstC7 Lx Ly c Ms6 * T)
      have hle2 := le_max_right (2 * truncConstC5 Lx Ly Mt2 + truncConstC6 Lx Ly Mt3 * T)
        (3 * truncConstC7 Lx Ly c Ms6 * T)
      have hτ2 : 0 ≤ τm ^ 2 := sq_nonneg _
      have hH4 : 0 ≤ H ^ 4 := by positivity
      dsimp only [B, Mmax]; nlinarith
    calc normPer hx hy (e n)
        ≤ (3 / 2 : ℝ) * Real.exp (6 * Kf * T) * B := hsharp
      _ ≤ (3 / 2 : ℝ) * Real.exp (6 * Kf * T) * (6 * Mmax * (τm ^ 2 + H ^ 4)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = periodicSharpConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (τm ^ 2 + H ^ 4) := by
          rw [periodicSharpConstC8_apply]; ring
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right
    (periodicSharpConstC8_le_periodicConstC8 hT_pos.le hKf_nn hMs6_nn) (by positivity))⟩

/-- Coarse-grid periodic nonlinear convergence, existence, and `B_\delta`-uniqueness. -/
theorem periodic_coarse_conver {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 ρ : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hN : 1 ≤ N)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hf : HasLocalC2Bound f m M δ Kf) (hτ : 6 * Kf * maxStep τ N ≤ 1)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hsmall : Real.sqrt ρ * (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ *
        periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) ≤ δ) :
    ∃ uH : ℕ → GridFun Nx Ny,
      IsPeriodicNonlinearSol Lx Ly c Nx Ny N f g t τ (exactGrid Lx Ly Nx Ny u t 0) uH ∧
      (∀ n ∈ Finset.Icc 1 N, ∀ p, uH n p ∈ Set.Icc (m - δ) (M + δ)) ∧
      (∀ n ∈ Finset.Icc 1 N,
        normPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) ≤
          periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
            (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) ∧
      (∀ v : ℕ → GridFun Nx Ny,
        IsPeriodicNonlinearSol Lx Ly c Nx Ny N f g t τ (exactGrid Lx Ly Nx Ny u t 0) v →
        (∀ n ∈ Finset.Icc 1 N, ∀ p, v n p ∈ Set.Icc (m - δ) (M + δ)) →
        ∀ n ∈ Finset.Icc 0 N, v n = uH n) := by
  have hT_pos : 0 < T := hmesh.T_pos hN
  have ⟨hmM, _, _, _⟩ := periodicRegularSolution_bounds hLx hLy hT_pos.le hreg
  have ⟨hreg0, hperX, hperY⟩ := (isPeriodicRegularSolution_iff ..).mp hreg
  have hrange := ((isRegularSolution_iff ..).mp hreg0).2.1
  have hab : m - δ ≤ M + δ := by linarith
  obtain ⟨uH, huH_aux⟩ := periodic_aux_solva hLx hLy hNx hNy hc hab hmesh hf hτ
    (exactGrid Lx Ly Nx Ny u t 0)
  have hconv := periodic_aux_conver hLx hLy hNx hNy hN hc hδ hmesh hratio hreg hf hτ huH_aux
  have hhx : 0 < gridStep Lx Nx := gridStep_pos hLx (by omega)
  have hhy : 0 < gridStep Ly Ny := gridStep_pos hLy (by omega)
  have huH_mem : ∀ n ∈ Finset.Icc 1 N, ∀ p, uH n p ∈ Set.Icc (m - δ) (M + δ) := by
    intro n hn p
    have hnN := (Finset.mem_Icc.mp hn).2
    have hU_per : IsPeriodicGrid (exactGrid Lx Ly Nx Ny u t n) := by
      rw [exactGrid_def]
      exact isPeriodicGrid_sampleGrid hNx hNy (fun x y ↦ hperX x y (t n))
        (fun x y ↦ hperY x y (t n))
    have he_per : IsPeriodicGrid (exactGrid Lx Ly Nx Ny u t n - uH n) :=
      isPeriodicGrid_sub hU_per (huH_aux.2.1 n hn)
    have hinf : normInf (exactGrid Lx Ly Nx Ny u t n - uH n) ≤ δ := by
      calc normInf (exactGrid Lx Ly Nx Ny u t n - uH n)
          ≤ Real.sqrt ρ * (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ *
              normPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) :=
            inverse_ineq_periodic hhx hhy hNx hNy hρ he_per
        _ ≤ Real.sqrt ρ * (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ *
              (periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
                (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) :=
            mul_le_mul_of_nonneg_left (hconv n hn).2 (by positivity)
        _ ≤ δ := by linarith
    have habs : |exactGrid Lx Ly Nx Ny u t n p - uH n p| ≤ δ :=
      (abs_apply_le_normInf (exactGrid Lx Ly Nx Ny u t n - uH n) p).trans hinf
    have hU_mem := hrange _ (gridCoord_mem_Icc hLx.le hNx p.1)
      _ (gridCoord_mem_Icc hLy.le hNy p.2) _ (hmesh.mem_Icc hnN)
    rw [exactGrid_apply, abs_le] at habs
    exact ⟨by linarith [hU_mem.1, habs.2], by linarith [hU_mem.2, habs.1]⟩
  have huH_nl : IsPeriodicNonlinearSol Lx Ly c Nx Ny N f g t τ
      (exactGrid Lx Ly Nx Ny u t 0) uH := by
    refine ⟨huH_aux.1, huH_aux.2.1, fun n hn p ↦ ?_⟩
    have h := huH_aux.2.2 n hn p
    have hcut : (fun r ↦ cutoffFun f (m - δ) (M + δ) (uH n r)) = (fun r ↦ f (uH n r)) :=
      funext fun r ↦ cutoffFun_eq_of_mem_Icc (huH_mem n hn r)
    simpa only [hcut] using h
  refine ⟨uH, huH_nl, huH_mem, fun n hn ↦ (hconv n hn).2, fun v hv hv_mem ↦ ?_⟩
  have hv_aux : IsPeriodicAuxSol Lx Ly c m M δ Nx Ny N f g t τ
      (exactGrid Lx Ly Nx Ny u t 0) v := by
    refine ⟨hv.1, hv.2.1, fun n hn p ↦ ?_⟩
    have h := hv.2.2 n hn p
    have hcut : (fun r ↦ cutoffFun f (m - δ) (M + δ) (v n r)) = (fun r ↦ f (v n r)) :=
      funext fun r ↦ cutoffFun_eq_of_mem_Icc (hv_mem n hn r)
    simpa only [hcut] using h
  exact periodic_aux_unique hLx hLy hNx hNy hc hab hmesh hratio hf hτ hv_aux huH_aux

end CoarsePeriodic

/-! ### 4. Erratum Witness: Global Non-Uniqueness of the Coarse Periodic Nonlinear Scheme -/

section NonuniquenessWitness

private lemma hasDerivAt_posPart_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max 0 t ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ max 0 t ^ 2) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [max_eq_left (le_of_lt ht)]; norm_num
    rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Filter.Tendsto (fun t : ℝ ↦ |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa only [abs_zero] using
        (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hmax_le : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
      abs_of_nonneg (le_max_left 0 t)]
    have hsq : max 0 t ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (le_max_left 0 t) hmax_le 2
    calc |t|⁻¹ * max 0 t ^ 2 ≤ |t|⁻¹ * |t| ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg t))
      _ = |t| := by rw [sq, inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]
  · have hev : (fun t : ℝ ↦ max 0 t ^ 2) =ᶠ[nhds x] fun t ↦ t ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hx.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq hev

private lemma hasDerivAt_posPart_cube (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max 0 t ^ 3) (3 * max 0 x ^ 2) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ max 0 t ^ 3) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [max_eq_left (le_of_lt ht)]; norm_num
    rw [max_eq_left hx.le]
    simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Filter.Tendsto (fun t : ℝ ↦ |t| ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa only [abs_zero, zero_pow (by norm_num : 2 ≠ 0)] using
        ((continuous_abs.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).pow 2
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ 2) ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hmax_le : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
      abs_of_nonneg (le_max_left 0 t)]
    have hcb : max 0 t ^ 3 ≤ |t| ^ 3 := pow_le_pow_left₀ (le_max_left 0 t) hmax_le 3
    calc |t|⁻¹ * max 0 t ^ 3 ≤ |t|⁻¹ * |t| ^ 3 :=
          mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr (abs_nonneg t))
      _ = |t| ^ 2 := by rw [pow_succ', inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]
  · have hev : (fun t : ℝ ↦ max 0 t ^ 3) =ᶠ[nhds x] fun t ↦ t ^ 3 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hx.le]
    simpa using (hasDerivAt_pow 3 x).congr_of_eventuallyEq hev

private lemma contDiff_posPart_cube : ContDiff ℝ 2 (fun t : ℝ ↦ max 0 t ^ 3) := by
  have hd1 : deriv (fun t : ℝ ↦ max 0 t ^ 3) = fun t ↦ 3 * max 0 t ^ 2 :=
    funext fun x ↦ (hasDerivAt_posPart_cube x).deriv
  have hd2 : deriv (fun t : ℝ ↦ 3 * max 0 t ^ 2) = fun t ↦ 6 * max 0 t := by
    ext x; rw [((hasDerivAt_posPart_sq x).const_mul 3).deriv]; ring
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_posPart_cube x).differentiableAt, by simp, ?_⟩
  rw [hd1, contDiff_one_iff_deriv]
  refine ⟨fun x ↦ ((hasDerivAt_posPart_sq x).const_mul 3).differentiableAt, ?_⟩
  rw [hd2]
  exact continuous_const.mul (continuous_const.max continuous_id)

private lemma compactOpPer_const {Nx Ny : ℕ} (a : ℝ) :
    compactOpPer (fun _ : Fin (Nx + 1) × Fin (Ny + 1) ↦ a) = fun _ ↦ a := by
  ext p; simp only [compactOpPer_apply, compactXPer_apply, compactYPer_apply]; ring

private lemma compactLaplacianPer_const {Nx Ny : ℕ} (hx hy a : ℝ) :
    compactLaplacianPer hx hy (fun _ : Fin (Nx + 1) × Fin (Ny + 1) ↦ a) = 0 := by
  ext p
  simp only [compactLaplacianPer_apply, Pi.zero_apply, compactXPer_apply,
    compactYPer_apply, diff2XPer_apply, diff2YPer_apply]
  ring

/-- Erratum witness for Step 1 of Theorem `thmp:Conver_Non`: on any periodic grid and any step
size `\tau_1 > 0` (even arbitrarily small, satisfying `6 K_f \tau_1 \le 1`), the coarse nonlinear
periodic scheme with a locally `C^2` nonlinearity (`HasLocalC2Bound f 0 0 1 1`) admits two
distinct periodic solutions (`u_1 \equiv 0` inside `B_\delta` and a spurious constant solution
`u_2^1 \equiv 2` outside `B_\delta`). Thus uniqueness in `thmp:Conver_Non` holds only inside
`B_\delta`, not globally. -/
theorem periodic_nonlinear_global_nonuniqueness {Lx Ly c τ1 : ℝ} {Nx Ny : ℕ} (hτ1 : 0 < τ1) :
    let f : ℝ → ℝ := fun w ↦ (2 / τ1) * max 0 (w - 1) ^ 3
    let g : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let u : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let t : ℕ → ℝ := fun k ↦ if k = 0 then 0 else τ1
    let τ : ℕ → ℝ := fun _ ↦ τ1
    let u1 : ℕ → GridFun Nx Ny := fun _ ↦ 0
    let u2 : ℕ → GridFun Nx Ny := fun n ↦ if n = 0 then 0 else fun _ ↦ 2
    HasLocalC2Bound f 0 0 1 1 ∧
      IsTimeMesh t τ 1 τ1 ∧
      StepRatioBound τ 1 ∧
      IsPeriodicRegularSolution c f g u Lx Ly τ1 0 0 0 0 0 ∧
      IsPeriodicNonlinearSol Lx Ly c Nx Ny 1 f g t τ (exactGrid Lx Ly Nx Ny u t 0) u1 ∧
      IsPeriodicNonlinearSol Lx Ly c Nx Ny 1 f g t τ (exactGrid Lx Ly Nx Ny u t 0) u2 ∧
      u1 ≠ u2 := by
  intro f g u t τ u1 u2
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_const.mul (contDiff_posPart_cube.comp (contDiff_id.sub contDiff_const))
  have hf_deriv : ∀ w, deriv f w = 3 * (2 / τ1) * max 0 (w - 1) ^ 2 := fun w ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 w := (hasDerivAt_id w).sub_const 1
    have h2 := (hasDerivAt_posPart_cube (w - 1)).comp w h1
    have h3 : HasDerivAt f ((2 / τ1) * (3 * max 0 (w - 1) ^ 2 * 1)) w :=
      h2.const_mul (2 / τ1)
    rw [h3.deriv]; ring
  have hf_deriv2 : ∀ w, iteratedDeriv 2 f w = 6 * (2 / τ1) * max 0 (w - 1) := fun w ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hf_deriv]
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 w := (hasDerivAt_id w).sub_const 1
    have h2 := (hasDerivAt_posPart_sq (w - 1)).comp w h1
    have h3 : HasDerivAt (fun x : ℝ ↦ 3 * (2 / τ1) * max 0 (x - 1) ^ 2)
        (3 * (2 / τ1) * (2 * max 0 (w - 1) * 1)) w := h2.const_mul (3 * (2 / τ1))
    rw [h3.deriv]; ring
  have hf_bound : HasLocalC2Bound f 0 0 1 1 := by
    rw [hasLocalC2Bound_iff]
    refine ⟨fun w _ ↦ hf_cd.contDiffAt, fun w hw ↦ ?_⟩
    have hm0 : max 0 (w - 1) = 0 := max_eq_left (by linarith [hw.2])
    rw [hf_deriv w, hf_deriv2 w]; simp [f, hm0]
  have hmesh : IsTimeMesh t τ 1 τ1 := by
    rw [isTimeMesh_iff]
    refine ⟨rfl, by simp [t], fun k hk ↦ ?_⟩
    have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
    subst hk1; exact ⟨hτ1, by simp [t, τ]⟩
  have hratio : StepRatioBound τ 1 := by
    rw [stepRatioBound_iff]; intro k hk; simp at hk
  have hreg : IsPeriodicRegularSolution c f g u Lx Ly τ1 0 0 0 0 0 := by
    rw [isPeriodicRegularSolution_iff, isRegularSolution_iff]
    have hf0 : f 0 = 0 := by simp [f]
    refine ⟨⟨fun _ _ _ _ _ _ ↦ by simp [u, g, hf0],
      fun _ _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ _ _ _ _ ↦ ⟨contDiffAt_const, by simp [u], by simp [u]⟩,
      fun _ _ _ _ _ _ ↦ ⟨contDiffAt_const, contDiffAt_const, by simp [u], by simp [u]⟩⟩,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hu0 : exactGrid Lx Ly Nx Ny u t 0 = 0 := by ext p; simp [u]
  have hu1_sol : IsPeriodicNonlinearSol Lx Ly c Nx Ny 1 f g t τ
      (exactGrid Lx Ly Nx Ny u t 0) u1 := by
    refine ⟨hu0.symm, fun _ _ ↦ isPeriodicGrid_zero, fun n hn p ↦ ?_⟩
    have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
    subst hn1
    have hf0 : (fun r : Fin (Nx + 1) × Fin (Ny + 1) ↦ f ((0 : GridFun Nx Ny) r)) = 0 := by
      ext _; simp [f]
    have hg0 : sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t 1)) = 0 := by ext _; simp [g]
    dsimp only [u1]
    rw [bdf2Diff_one, compactOpPer_zero, sub_self, smul_zero, compactLaplacianPer_zero,
      hf0, hg0, compactOpPer_zero]
    simp
  have hu2_sol : IsPeriodicNonlinearSol Lx Ly c Nx Ny 1 f g t τ
      (exactGrid Lx Ly Nx Ny u t 0) u2 := by
    refine ⟨by simp [u2, hu0], fun n hn ↦ ?_, fun n hn p ↦ ?_⟩
    · have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
      subst hn1; rw [isPeriodicGrid_iff]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
      subst hn1
      have hg0 : sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t 1)) = 0 := by ext _; simp [g]
      have hf2 : f 2 = 2 / τ1 := by
        simp only [f]; rw [show (2 : ℝ) - 1 = 1 by norm_num, max_eq_right zero_le_one]; ring
      dsimp only [u2]
      rw [bdf2Diff_one]
      simp only [Nat.one_ne_zero, ↓reduceIte, compactOpPer_zero, compactOpPer_const,
        compactLaplacianPer_const, hg0, hf2, sub_zero, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, mul_zero, add_zero, τ]
      ring
  have hne : u1 ≠ u2 := by
    intro heq
    have h0 := congrFun (congrFun heq 1) (0, 0)
    simp [u1, u2] at h0
  exact ⟨hf_bound, hmesh, hratio, hreg, hu1_sol, hu2_sol, hne⟩

end NonuniquenessWitness

end Papers.arxiv_2310_09599
