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

public import Papers.arxiv_2310_09599.TruncationError

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Nonlinear Variable-Step BDF2 Compact Difference Scheme (`arXiv:2310.09599`, Section 3)

Formalization of Section 3 of Zhang and Fu (`arXiv:2310.09599`, DOI `10.1051/m2an/2024008`) for the
Dirichlet semilinear parabolic problem:

- `IsDirichletNonlinearSol`, `IsDirichletAuxSol`: the nonlinear variable-step BDF2 compact scheme
  (`\eqref{sch:Non_CDM}`) and its cut-off auxiliary scheme (`\eqref{sch:Non_AE}`).
- `dirichletConstC8Of`, `dirichletConstC8`: explicit convergence constant `C_8`.
- `thm_non_solva`, `thm_non_solva_of_le_div`: solvability of the auxiliary scheme under
  `4 K_f \tau \le 1` via homogenization and Temam's acute-angle zero theorem.
- `thm_non_unique`: uniqueness of the auxiliary scheme under `0 < r_k < 4.8645` and
  `4 \sqrt{3} K_f \tau \le 1` via DOC kernels and the variable-step discrete Grönwall lemma.
- `sum_docKernel_trunc_le`, `thm_conver_non`: `O(\tau^2 + h^4)` discrete `L^2` error estimate for
  the auxiliary scheme.
- `thm_conver_non_new`, `thm_conver_non_new_asymptotic`: existence, `O(\tau^2 + h^4)` convergence,
  and uniqueness within `B_\delta` (and within the error ball) for the original nonlinear scheme
  under the mesh aspect ratio bound and `o(h^{1/2})` step-size condition.
- `dirichlet_nonlinear_global_nonuniqueness`: constructive counterexample showing that global
  uniqueness outside `B_\delta` fails for `\eqref{sch:Non_CDM}` for every `c > 0` and `\tau_1 > 0`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_09599

open NumericalAnalysis NumericalAnalysis.VariableBDF2
open scoped BigOperators InnerProductSpace

/-! ### 1. Scheme Predicates and Explicit Error Constant -/

section SchemeDefs

variable {Nx Ny : ℕ}

/-- Nonlinear variable-step BDF2 compact difference scheme (`\eqref{sch:Non_CDM}`) with Dirichlet
initial and boundary conditions. -/
def IsDirichletNonlinearSol (Lx Ly c : ℝ) (Nx Ny N : ℕ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (u0 : GridFun Nx Ny) (bdry : ℕ → GridFun Nx Ny)
    (u : ℕ → GridFun Nx Ny) : Prop :=
  u 0 = u0 ∧
    (∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Nx + 1) × Fin (Ny + 1),
      (p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny) → u n p = bdry n p) ∧
    ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
      let q := (iIdx p.1, iIdx p.2)
      bdf2Diff τ (fun k ↦ compactOp (u k)) n q -
          c * compactLaplacian (gridStep Lx Nx) (gridStep Ly Ny) (u n) q =
        compactOp (fun r ↦ f (u n r)) q +
          compactOp (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) q

theorem isDirichletNonlinearSol_iff (Lx Ly c : ℝ) (Nx Ny N : ℕ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (u0 : GridFun Nx Ny) (bdry : ℕ → GridFun Nx Ny) (u : ℕ → GridFun Nx Ny) :
    IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ u0 bdry u ↔
      u 0 = u0 ∧
        (∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Nx + 1) × Fin (Ny + 1),
          (p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny) → u n p = bdry n p) ∧
        ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
          let q := (iIdx p.1, iIdx p.2)
          bdf2Diff τ (fun k ↦ compactOp (u k)) n q -
              c * compactLaplacian (gridStep Lx Nx) (gridStep Ly Ny) (u n) q =
            compactOp (fun r ↦ f (u n r)) q +
              compactOp (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) q :=
  Iff.rfl

/-- Auxiliary cut-off nonlinear variable-step BDF2 compact difference scheme (`\eqref{sch:Non_AE}`)
obtained by replacing `f` with `cutoffFun f (m - δ) (M + δ)`. -/
def IsDirichletAuxSol (Lx Ly c : ℝ) (Nx Ny N : ℕ) (f : ℝ → ℝ) (m M δ : ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0 : GridFun Nx Ny) (bdry : ℕ → GridFun Nx Ny)
    (u : ℕ → GridFun Nx Ny) : Prop :=
  IsDirichletNonlinearSol Lx Ly c Nx Ny N (cutoffFun f (m - δ) (M + δ)) g t τ u0 bdry u

theorem isDirichletAuxSol_iff (Lx Ly c : ℝ) (Nx Ny N : ℕ) (f : ℝ → ℝ) (m M δ : ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (u0 : GridFun Nx Ny) (bdry : ℕ → GridFun Nx Ny)
    (u : ℕ → GridFun Nx Ny) :
    IsDirichletAuxSol Lx Ly c Nx Ny N f m M δ g t τ u0 bdry u ↔
      IsDirichletNonlinearSol Lx Ly c Nx Ny N (cutoffFun f (m - δ) (M + δ)) g t τ u0 bdry u :=
  Iff.rfl

/-- Parameterized error constant
`C_8(C_5, C_6, C_7, K_f, T) = 12 \exp(4 \sqrt{3} K_f T) \max(2 C_5 + C_6 T, 3 C_7 T)`. -/
noncomputable def dirichletConstC8Of (C5 C6 C7 Kf T : ℝ) : ℝ :=
  12 * Real.exp (4 * Real.sqrt 3 * Kf * T) * max (2 * C5 + C6 * T) (3 * C7 * T)

theorem dirichletConstC8Of_def (C5 C6 C7 Kf T : ℝ) :
    dirichletConstC8Of C5 C6 C7 Kf T =
      12 * Real.exp (4 * Real.sqrt 3 * Kf * T) * max (2 * C5 + C6 * T) (3 * C7 * T) := by
  unfold dirichletConstC8Of; rfl

@[simp, grind =] theorem dirichletConstC8Of_apply (C5 C6 C7 Kf T : ℝ) :
    dirichletConstC8Of C5 C6 C7 Kf T =
      12 * Real.exp (4 * Real.sqrt 3 * Kf * T) * max (2 * C5 + C6 * T) (3 * C7 * T) :=
  dirichletConstC8Of_def C5 C6 C7 Kf T

/-- Explicit convergence constant `C_8` in Theorems `thm:Conver_Non` and `thm:Conver_Non_New`. -/
noncomputable def dirichletConstC8 (Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ) : ℝ :=
  dirichletConstC8Of (truncConstC5 Lx Ly Mt2) (truncConstC6 Lx Ly Mt3)
    (truncConstC7 Lx Ly c Ms6) Kf T

theorem dirichletConstC8_def (Lx Ly T c Kf Mt2 Mt3 Ms6 : ℝ) :
    dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 =
      dirichletConstC8Of (truncConstC5 Lx Ly Mt2) (truncConstC6 Lx Ly Mt3)
        (truncConstC7 Lx Ly c Ms6) Kf T := by
  unfold dirichletConstC8; rfl

end SchemeDefs

/-! ### 2. Solvability of the Auxiliary Scheme (`thm:Non_solva`) -/

section Solvability

variable {Nx Ny : ℕ}

private lemma normH_le_mul_of_abs_le {hx hy L : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hL : 0 ≤ L)
    {w q : GridFun Nx Ny} (h : ∀ p, |q p| ≤ L * |w p|) :
    normH hx hy q ≤ L * normH hx hy w := by
  rw [normH_def, normH_def, ← Real.sqrt_sq hL, ← Real.sqrt_mul (sq_nonneg L)]
  refine Real.sqrt_le_sqrt ?_
  rw [innerH_def, innerH_def]
  calc hx * hy * ∑ p : Fin (Nx - 1) × Fin (Ny - 1), q (iIdx p.1, iIdx p.2) * q (iIdx p.1, iIdx p.2)
      ≤ hx * hy * ∑ p : Fin (Nx - 1) × Fin (Ny - 1),
          L ^ 2 * (w (iIdx p.1, iIdx p.2) * w (iIdx p.1, iIdx p.2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (mul_nonneg hhx hhy)
        have hsq : q (iIdx p.1, iIdx p.2) ^ 2 ≤ (L * |w (iIdx p.1, iIdx p.2)|) ^ 2 := by
          rw [← sq_abs (q _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h (iIdx p.1, iIdx p.2)) 2
        rw [mul_pow, sq_abs, sq (q _), sq (w _)] at hsq
        exact hsq
    _ = L ^ 2 * (hx * hy * ∑ p : Fin (Nx - 1) × Fin (Ny - 1),
          w (iIdx p.1, iIdx p.2) * w (iIdx p.1, iIdx p.2)) := by
        rw [← Finset.mul_sum]; ring

private lemma bdf2Kernel_zero_ge_inv_tau {t τ : ℕ → ℝ} {N n : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) (hn : n ∈ Finset.Icc 1 N) :
    1 / τ n ≤ bdf2Kernel τ n 0 := by
  have hnIcc := Finset.mem_Icc.mp hn
  have hτn : 0 < τ n := hmesh.tau_pos hn
  by_cases hn1 : n = 1
  · subst hn1; rw [bdf2Kernel_one_zero]
  · have hn2 : 2 ≤ n := by omega
    have hτp : 0 < τ (n - 1) := hmesh.tau_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hr : 0 < stepRatio τ n := stepRatio_pos hn2 hτn hτp
    rw [bdf2Kernel_zero τ n, div_le_div_iff₀ hτn (mul_pos hτn (by linarith))]
    nlinarith

private lemma bdf2Diff_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) {w₁ w₂ : ℕ → E} {n : ℕ} (h : ∀ k ≤ n, w₁ k = w₂ k) :
    bdf2Diff τ w₁ n = bdf2Diff τ w₂ n := by
  rw [bdf2Diff_def, bdf2Diff_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkIcc := Finset.mem_Icc.mp hk
  rw [h k hkIcc.2, h (k - 1) (by omega)]

private lemma bdf2Diff_split_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (uPrev : ℕ → E) (uNew : E) {n : ℕ} (hn : 1 ≤ n) :
    bdf2Diff τ (fun k ↦ if k = n then uNew else uPrev k) n =
      bdf2Kernel τ n 0 • uNew -
        (if n = 1 then bdf2Kernel τ 1 0 • uPrev 0
         else (bdf2Kernel τ n 0 - bdf2Kernel τ n 1) • uPrev (n - 1) +
           bdf2Kernel τ n 1 • uPrev (n - 2)) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [bdf2Diff_one, bdf2Kernel_one_zero]
    simp [smul_sub]
  · have hn2 : 2 ≤ n := by omega
    rw [bdf2Diff_of_two_le τ _ hn2]
    have h1 : n - 1 ≠ n := by omega
    have h2 : n - 2 ≠ n := by omega
    simp only [↓reduceIte, h1, h2, hn1, smul_sub, sub_smul]
    abel

private lemma continuous_discreteL2_apply {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)] (p : ι) :
    Continuous (fun u : DiscreteL2Space ι w ↦ u p) := by
  have h : (fun u : DiscreteL2Space ι w ↦ u p) =
      fun u ↦ (Real.sqrt w)⁻¹ * DiscreteL2Space.euclideanEquiv u p := by
    ext u
    rw [DiscreteL2Space.euclideanEquiv_apply,
      inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr Fact.out)]
  rw [h]
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ p).comp
    DiscreteL2Space.euclideanEquiv.continuous)

private lemma continuous_discreteL2_of_apply {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {F : DiscreteL2Space ι w → DiscreteL2Space ι w}
    (hF : ∀ p, Continuous (fun u ↦ F u p)) : Continuous F := by
  have h : F = fun u ↦ DiscreteL2Space.euclideanEquiv.symm
      (WithLp.toLp 2 fun p ↦ Real.sqrt w * F u p) := by
    ext u p
    rw [DiscreteL2Space.euclideanEquiv_symm_apply]
    exact (inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr Fact.out) _).symm
  rw [h]
  exact DiscreteL2Space.euclideanEquiv.symm.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_const.mul (hF p)))

private lemma continuous_fromInteriorL2_apply {hx hy : ℝ} [Fact (0 < hx * hy)]
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun u : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) ↦
      fromInteriorL2 hx hy u p) := by
  simp only [fromInteriorL2_apply]
  split_ifs
  · exact continuous_discreteL2_apply _
  · exact continuous_const

private lemma continuous_compactX_apply {α : Type*} [TopologicalSpace α]
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ compactX (F a) p) := by
  simp only [compactX_apply]
  split_ifs
  · exact (((hF _).add (continuous_const.mul (hF _))).add (hF _)).div_const _
  · exact hF p

private lemma continuous_compactY_apply {α : Type*} [TopologicalSpace α]
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ compactY (F a) p) := by
  simp only [compactY_apply]
  split_ifs
  · exact (((hF _).add (continuous_const.mul (hF _))).add (hF _)).div_const _
  · exact hF p

private lemma continuous_compactOp_apply {α : Type*} [TopologicalSpace α]
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ compactOp (F a) p) := by
  simp only [compactOp_apply]
  exact continuous_compactX_apply (continuous_compactY_apply hF) p

private lemma continuous_diff2X_apply {α : Type*} [TopologicalSpace α] {hx : ℝ}
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ diff2X hx (F a) p) := by
  simp only [diff2X_apply]
  split_ifs
  · exact (((hF _).sub (continuous_const.mul (hF _))).add (hF _)).div_const _
  · exact continuous_const

private lemma continuous_diff2Y_apply {α : Type*} [TopologicalSpace α] {hy : ℝ}
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ diff2Y hy (F a) p) := by
  simp only [diff2Y_apply]
  split_ifs
  · exact (((hF _).sub (continuous_const.mul (hF _))).add (hF _)).div_const _
  · exact continuous_const

private lemma continuous_compactLaplacian_apply {α : Type*} [TopologicalSpace α] {hx hy : ℝ}
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ compactLaplacian hx hy (F a) p) := by
  simp only [compactLaplacian_apply]
  exact (continuous_compactX_apply (continuous_diff2Y_apply hF) p).add
    (continuous_compactY_apply (continuous_diff2X_apply hF) p)

private lemma exists_dirichlet_aux_step {Lx Ly T c m M δ Kf : ℝ} {Nx Ny N n : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {bdry : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hN : 1 ≤ N)
    (hn : n ∈ Finset.Icc 1 N) (hmesh : IsTimeMesh t τ N T) (hmM : m - δ ≤ M + δ)
    (hKf : 0 ≤ Kf) (hf : HasLocalC2Bound f m M δ Kf) (hstep : 4 * Kf * maxStep τ N ≤ 1)
    (uPrev : ℕ → GridFun Nx Ny) :
    ∃ uNew : GridFun Nx Ny,
      (∀ p : Fin (Nx + 1) × Fin (Ny + 1),
        (p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny) → uNew p = bdry n p) ∧
      ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
        let q := (iIdx p.1, iIdx p.2)
        bdf2Diff τ (fun k ↦ compactOp (if k = n then uNew else uPrev k)) n q -
            c * compactLaplacian (gridStep Lx Nx) (gridStep Ly Ny) uNew q =
          compactOp (fun r ↦ cutoffFun f (m - δ) (M + δ) (uNew r)) q +
            compactOp (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) q := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hτmax : 0 < maxStep τ N := maxStep_pos hmesh hN
  have hτn : 0 < τ n := hmesh.tau_pos hn
  set b0 := bdf2Kernel τ n 0
  have hb0_ge : 1 / maxStep τ N ≤ b0 :=
    (one_div_le_one_div_of_le hτn (tau_le_maxStep hn)).trans (bdf2Kernel_zero_ge_inv_tau hmesh hn)
  have hb0_pos : 0 < b0 := lt_of_lt_of_le (one_div_pos.mpr hτmax) hb0_ge
  have h4Kf_le : 4 * Kf ≤ b0 := ((le_div_iff₀ hτmax).mpr hstep).trans hb0_ge
  have hcoerc_pos : 0 < (b0 - 3 * Kf) / 3 := by linarith
  set fBar := cutoffFun f (m - δ) (M + δ)
  set β := boundaryMask (bdry n)
  set gGrid := sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))
  set Gn : GridFun Nx Ny :=
    if n = 1 then bdf2Kernel τ 1 0 • compactOp (uPrev 0)
    else (bdf2Kernel τ n 0 - bdf2Kernel τ n 1) • compactOp (uPrev (n - 1)) +
      bdf2Kernel τ n 1 • compactOp (uPrev (n - 2))
  set R0 : GridFun Nx Ny :=
    Gn - b0 • compactOp β + c • compactLaplacian hx hy β +
      compactOp (fun r ↦ fBar (β r)) + compactOp gGrid
  let qMap : GridFun Nx Ny → GridFun Nx Ny := fun w r ↦ fBar (w r + β r) - fBar (β r)
  let Tgrid : GridFun Nx Ny → GridFun Nx Ny := fun w ↦
    b0 • compactOp (w + β) - Gn - c • compactLaplacian hx hy (w + β) -
      compactOp (fun r ↦ fBar ((w + β) r)) - compactOp gGrid
  have hTgrid_eq : ∀ w : GridFun Nx Ny,
      Tgrid w = b0 • compactOp w - c • compactLaplacian hx hy w - compactOp (qMap w) - R0 := by
    intro w
    have hfsplit : (fun r ↦ fBar ((w + β) r)) = qMap w + fun r ↦ fBar (β r) := by
      ext r; simp [qMap]
    simp only [Tgrid, R0, compactOp_add, compactLaplacian_add, smul_add, hfsplit]
    abel
  have : Fact (0 < hx * hy) := ⟨mul_pos hhx hhy⟩
  let P : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) →
      DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) :=
    fun ξ ↦ toInteriorL2 hx hy (Tgrid (fromInteriorL2 hx hy ξ))
  have hP_cont : Continuous P := by
    refine continuous_discreteL2_of_apply fun p ↦ ?_
    simp only [P, toInteriorL2_apply, Tgrid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have harg : ∀ r, Continuous (fun ξ : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) ↦
        (fromInteriorL2 hx hy ξ + β) r) :=
      fun r ↦ (continuous_fromInteriorL2_apply r).add continuous_const
    have hcomp1 : Continuous fun ξ : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) ↦
        b0 * compactOp (fromInteriorL2 hx hy ξ + β) (iIdx p.1, iIdx p.2) :=
      continuous_const.mul (continuous_compactOp_apply harg (iIdx p.1, iIdx p.2))
    have hcomp2 : Continuous fun ξ : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) ↦
        c * compactLaplacian hx hy (fromInteriorL2 hx hy ξ + β) (iIdx p.1, iIdx p.2) :=
      continuous_const.mul (continuous_compactLaplacian_apply harg (iIdx p.1, iIdx p.2))
    have hcomp3 : Continuous fun ξ : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) ↦
        compactOp (fun r ↦ fBar ((fromInteriorL2 hx hy ξ + β) r)) (iIdx p.1, iIdx p.2) :=
      continuous_compactOp_apply
        (fun r ↦ (hf.continuous_cutoffFun hmM).comp (harg r)) (iIdx p.1, iIdx p.2)
    exact (((hcomp1.sub continuous_const).sub hcomp2).sub hcomp3).sub continuous_const
  have hcoerc : ∀ ξ : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy),
      ((b0 - 3 * Kf) / 3) * ‖ξ‖ ^ 2 - normH hx hy R0 * ‖ξ‖ ≤ ⟪P ξ, ξ⟫_ℝ := by
    intro ξ
    set w := fromInteriorL2 hx hy ξ
    have hw : IsZeroBoundary w := isZeroBoundary_fromInteriorL2 hx hy ξ
    have hnorm : ‖ξ‖ = normH hx hy w := by simpa [w] using norm_toInteriorL2_eq_normH hx hy w
    have hinner : ⟪P ξ, ξ⟫_ℝ = innerH hx hy (Tgrid w) w := by
      simpa [P, w] using inner_toInteriorL2_eq_innerH hx hy (Tgrid w) w
    rw [hinner, hnorm, hTgrid_eq w, innerH_sub_left, innerH_sub_left, innerH_sub_left,
      innerH_smul_left, innerH_smul_left, ← normA_sq hhx.le hhy.le hw]
    have hS3 : 0 ≤ -(c * innerH hx hy (compactLaplacian hx hy w) w) := by
      rw [← mul_neg]
      exact mul_nonneg hc (neg_innerH_compactLaplacian_nonneg hhx hhy hw)
    have hqw_zb : IsZeroBoundary (qMap w) := (isZeroBoundary_iff _).mpr fun r hr ↦ by
      simp [qMap, isZeroBoundary_apply hw r hr]
    have hqw_norm : normH hx hy (qMap w) ≤ Kf * normH hx hy w :=
      normH_le_mul_of_abs_le hhx.le hhy.le hKf fun r ↦ by
        simpa only [qMap, fBar, add_sub_cancel_right] using
          hf.cutoffFun_lipschitz hmM (w r + β r) (β r)
    have hS4 : innerH hx hy (compactOp (qMap w)) w ≤ 3 * Kf * normA hx hy w ^ 2 := by
      have hwn : 0 ≤ normH hx hy w := normH_nonneg hx hy w
      calc innerH hx hy (compactOp (qMap w)) w
          ≤ normH hx hy (compactOp (qMap w)) * normH hx hy w :=
            innerH_le_normH_mul_normH hhx.le hhy.le _ _
        _ ≤ normH hx hy (qMap w) * normH hx hy w := mul_le_mul_of_nonneg_right
            ((normH_compactOp_le_normTrapez hhx.le hhy.le _).trans_eq
              (normTrapez_eq_normH_of_isZeroBoundary hx hy hqw_zb)) hwn
        _ ≤ (Kf * normH hx hy w) * normH hx hy w := mul_le_mul_of_nonneg_right hqw_norm hwn
        _ = Kf * normH hx hy w ^ 2 := by ring
        _ ≤ Kf * (3 * normA hx hy w ^ 2) := mul_le_mul_of_nonneg_left
            (by linarith [(compact_norm_equiv hhx.le hhy.le hw).1]) hKf
        _ = 3 * Kf * normA hx hy w ^ 2 := by ring
    have hS5 : innerH hx hy R0 w ≤ normH hx hy R0 * normH hx hy w :=
      innerH_le_normH_mul_normH hhx.le hhy.le R0 w
    have hnormA_lb : ((b0 - 3 * Kf) / 3) * normH hx hy w ^ 2 ≤
        (b0 - 3 * Kf) * normA hx hy w ^ 2 := by
      have h1 := (compact_norm_equiv hhx.le hhy.le hw).1
      nlinarith
    linarith
  set rad := max 0 (normH hx hy R0 / ((b0 - 3 * Kf) / 3)) + 1
  obtain ⟨ξ, _, hPξ⟩ := exists_zero_of_quadratic_inner_lower_bound hP_cont hcoerc_pos
    (lt_add_one _) hcoerc
  refine ⟨fromInteriorL2 hx hy ξ + β, fun p hp ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [β]
    rw [Pi.add_apply, isZeroBoundary_apply (isZeroBoundary_fromInteriorL2 hx hy ξ) p hp, zero_add,
      boundaryMask_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
  · have hq0 : Tgrid (fromInteriorL2 hx hy ξ) (iIdx p.1, iIdx p.2) = 0 := by
      have hp0 : P ξ p = 0 := by rw [hPξ]; rfl
      exact (toInteriorL2_apply hx hy _ p).symm.trans hp0
    have hbdf : bdf2Diff τ (fun k ↦ compactOp (if k = n then fromInteriorL2 hx hy ξ + β
        else uPrev k)) n = b0 • compactOp (fromInteriorL2 hx hy ξ + β) - Gn := by
      have hfn : (fun k ↦ compactOp (if k = n then fromInteriorL2 hx hy ξ + β else uPrev k)) =
          fun k ↦
            if k = n then compactOp (fromInteriorL2 hx hy ξ + β) else compactOp (uPrev k) := by
        ext k r; split_ifs <;> rfl
      rw [hfn]
      exact bdf2Diff_split_top τ (fun k ↦ compactOp (uPrev k))
        (compactOp (fromInteriorL2 hx hy ξ + β)) (Finset.mem_Icc.mp hn).1
    dsimp only
    rw [hbdf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Tgrid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hq0
    linarith

/-- Theorem `thm:Non_solva` (solvability of the auxiliary nonlinear compact difference scheme
`\eqref{sch:Non_AE}`): under `4 K_f \tau \le 1`, the auxiliary scheme admits a solution on
`0 \le n \le N`. -/
theorem thm_non_solva {Lx Ly T c m M δ Kf : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {u0 : GridFun Nx Ny} {bdry : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hN : 1 ≤ N)
    (hmesh : IsTimeMesh t τ N T) (hmM : m - δ ≤ M + δ) (hKf : 0 ≤ Kf)
    (hf : HasLocalC2Bound f m M δ Kf) (hstep : 4 * Kf * maxStep τ N ≤ 1) :
    ∃ uBar : ℕ → GridFun Nx Ny,
      IsDirichletAuxSol Lx Ly c Nx Ny N f m M δ g t τ u0 bdry uBar := by
  have hind : ∀ k ≤ N, ∃ uBar : ℕ → GridFun Nx Ny,
      uBar 0 = u0 ∧
      (∀ n ∈ Finset.Icc 1 k, ∀ p : Fin (Nx + 1) × Fin (Ny + 1),
        (p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny) → uBar n p = bdry n p) ∧
      ∀ n ∈ Finset.Icc 1 k, ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
        let q := (iIdx p.1, iIdx p.2)
        bdf2Diff τ (fun j ↦ compactOp (uBar j)) n q -
            c * compactLaplacian (gridStep Lx Nx) (gridStep Ly Ny) (uBar n) q =
          compactOp (fun r ↦ cutoffFun f (m - δ) (M + δ) (uBar n r)) q +
            compactOp (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) q := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ ↦ u0, rfl, fun _ hn ↦ by simp at hn, fun _ hn ↦ by simp at hn⟩
    | succ k ih =>
      intro hkN
      obtain ⟨uPrev, h0, hbd, heq⟩ := ih (by omega)
      obtain ⟨uNew, hbdNew, heqNew⟩ := exists_dirichlet_aux_step hLx hLy hc hNx hNy hN
        (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) hmesh hmM hKf hf hstep uPrev
      refine ⟨fun j ↦ if j = k + 1 then uNew else uPrev j, by simp [h0], fun n hn p hp ↦ ?_,
        fun n hn p ↦ ?_⟩
      · have hnIcc := Finset.mem_Icc.mp hn
        by_cases hnk : n = k + 1
        · subst hnk; simpa using hbdNew p hp
        · simp only [hnk, ↓reduceIte]
          exact hbd n (Finset.mem_Icc.mpr ⟨hnIcc.1, by omega⟩) p hp
      · have hnIcc := Finset.mem_Icc.mp hn
        by_cases hnk : n = k + 1
        · subst hnk
          simpa using heqNew p
        · have hcongr : bdf2Diff τ (fun j ↦ compactOp (if j = k + 1 then uNew else uPrev j)) n =
              bdf2Diff τ (fun j ↦ compactOp (uPrev j)) n :=
            bdf2Diff_congr τ fun j hj ↦ by
              have : j ≠ k + 1 := by omega
              simp [this]
          dsimp only
          rw [hcongr]
          simp only [hnk, ↓reduceIte]
          exact heq n (Finset.mem_Icc.mpr ⟨hnIcc.1, by omega⟩) p
  obtain ⟨uBar, h0, hbd, heq⟩ := hind N le_rfl
  exact ⟨uBar, h0, hbd, heq⟩

/-- Division-form corollary of `thm_non_solva` for `0 < K_f` and `\tau \le 1 / (4 K_f)`. -/
theorem thm_non_solva_of_le_div {Lx Ly T c m M δ Kf : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {u0 : GridFun Nx Ny} {bdry : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hN : 1 ≤ N)
    (hmesh : IsTimeMesh t τ N T) (hmM : m - δ ≤ M + δ) (hKf : 0 < Kf)
    (hf : HasLocalC2Bound f m M δ Kf) (hstep : maxStep τ N ≤ 1 / (4 * Kf)) :
    ∃ uBar : ℕ → GridFun Nx Ny,
      IsDirichletAuxSol Lx Ly c Nx Ny N f m M δ g t τ u0 bdry uBar :=
  thm_non_solva hLx hLy hc hNx hNy hN hmesh hmM hKf.le hf (by
    have h4 : (0 : ℝ) < 4 * Kf := by positivity
    simpa [mul_comm] using (le_div_iff₀ h4).mp hstep)

end Solvability

/-! ### 3. DOC-Kernel Energy Stability, Uniqueness (`thm:Non_unique`), and Convergence
(`thm:Conver_Non`) -/

section UniquenessAndConvergence

variable {Nx Ny : ℕ}

private lemma sum_Icc_telescope (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (a k - a (k - 1)) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    ring

private lemma innerH_sum_left {ι : Type*} (s : Finset ι) (hx hy : ℝ)
    (w : ι → GridFun Nx Ny) (q : GridFun Nx Ny) :
    innerH hx hy (∑ i ∈ s, w i) q = ∑ i ∈ s, innerH hx hy (w i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerH_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, innerH_add_left, ih, Finset.sum_insert ha]

private lemma innerH_congr_interior {hx hy : ℝ} {w₁ w₂ q : GridFun Nx Ny}
    (h : ∀ p : Fin (Nx - 1) × Fin (Ny - 1), w₁ (iIdx p.1, iIdx p.2) = w₂ (iIdx p.1, iIdx p.2)) :
    innerH hx hy w₁ q = innerH hx hy w₂ q := by
  rw [innerH_def, innerH_def]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ congrArg (· * _) (h p)

/-- Shared DOC-kernel `\|\cdot\|_{\mathcal{A},h}` stability recurrence underlying both
`thm:Non_unique` (`R = 0`) and `thm:Conver_Non` (`R = truncErr`). -/
private lemma doc_energy_gronwall_bound {hx hy T c m M δ Kf : ℝ} {N : ℕ}
    {f : ℝ → ℝ} {t τ : ℕ → ℝ} {u1 u2 R : ℕ → GridFun Nx Ny}
    (hhx : 0 < hx) (hhy : 0 < hy) (hc : 0 ≤ c)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hmM : m - δ ≤ M + δ) (hKf : 0 ≤ Kf) (hf : HasLocalC2Bound f m M δ Kf)
    (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (h0 : u1 0 = u2 0)
    (hbd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (u1 n - u2 n))
    (heq : ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
      let q := (iIdx p.1, iIdx p.2)
      bdf2Diff τ (fun k ↦ compactOp (u1 k - u2 k)) n q -
          c * compactLaplacian hx hy (u1 n - u2 n) q =
        compactOp (fun r ↦
            cutoffFun f (m - δ) (M + δ) (u1 n r) - cutoffFun f (m - δ) (M + δ) (u2 n r)) q +
          R n q) :
    ∀ n ∈ Finset.Icc 1 N,
      normA hx hy (u1 n - u2 n) ≤
        4 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 (n - 1), τ k * normA hx hy (u1 k - u2 k) +
          4 * Real.sqrt 3 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * normH hx hy (R m') := by
  set v : ℕ → GridFun Nx Ny := fun k ↦ u1 k - u2 k
  set fBar := cutoffFun f (m - δ) (M + δ)
  set df : ℕ → GridFun Nx Ny := fun k r ↦ fBar (u1 k r) - fBar (u2 k r)
  set a : ℕ → ℝ := fun k ↦ normA hx hy (v k)
  have hv0 : v 0 = 0 := sub_eq_zero.mpr h0
  have hv_zb : ∀ k ≤ N, IsZeroBoundary (v k) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [hv0]; exact isZeroBoundary_zero
    · exact hbd k (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
  have hτpos : ∀ k ∈ Finset.Icc 1 N, 0 < τ k := fun k hk ↦ hmesh.tau_pos hk
  -- Quadratic DOC energy inequality for every `n ∈ [1, N]`
  have hquad : ∀ n ∈ Finset.Icc 1 N,
      a n ^ 2 ≤
        2 * Real.sqrt 3 * Kf *
          ∑ k ∈ Finset.Icc 1 n, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' +
        2 * Real.sqrt 3 *
          ∑ k ∈ Finset.Icc 1 n, a k *
            ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') := by
    intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hstep_k : ∀ k ∈ Finset.Icc 1 n,
        2 * innerH hx hy (compactOp (v k - v (k - 1))) (v k) -
          2 * c * ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (compactLaplacian hx hy (v m')) (v k) =
        2 * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (v k) +
          2 * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * innerH hx hy (R m') (v k) := by
      intro k hk
      have hkIcc := Finset.mem_Icc.mp hk
      have hτk : ∀ j ∈ Finset.Icc 1 k, 0 < τ j := fun j hj ↦
        hτpos j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (hkIcc.2.trans hnIcc.2)⟩)
      have hdoc_id :
          ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') • bdf2Diff τ (fun j ↦ compactOp (v j)) m' =
            compactOp (v k - v (k - 1)) := by
        rw [sum_docKernel_smul_bdf2Diff (fun j ↦ compactOp (v j)) hkIcc.1 hτk, ← compactOp_sub]
      have hint_eq : ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
          (compactOp (v k - v (k - 1)) -
            c • ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') • compactLaplacian hx hy (v m'))
              (iIdx p.1, iIdx p.2) =
          (∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') • compactOp (df m') +
            ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') • R m') (iIdx p.1, iIdx p.2) := by
        intro p
        rw [← hdoc_id]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' hm' ↦ ?_
        have hm'Icc := Finset.mem_Icc.mp hm'
        have hm'N : m' ∈ Finset.Icc 1 N :=
          Finset.mem_Icc.mpr ⟨hm'Icc.1, hm'Icc.2.trans (hkIcc.2.trans hnIcc.2)⟩
        have hpt := heq m' hm'N p
        dsimp only at hpt
        have hmul := congrArg (fun x ↦ docKernel τ k (k - m') * x) hpt
        linarith
      have hinner := innerH_congr_interior (hx := hx) (hy := hy) (q := v k) hint_eq
      rw [innerH_sub_left, innerH_smul_left, innerH_add_left, innerH_sum_left, innerH_sum_left,
        innerH_sum_left] at hinner
      simp only [innerH_smul_left] at hinner
      linarith
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 n, 2 * innerH hx hy (compactOp (v k - v (k - 1))) (v k) -
          2 * c * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (compactLaplacian hx hy (v m')) (v k) =
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (v k) +
          2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (R m') (v k) := by
      simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using
        Finset.sum_congr rfl hstep_k
    -- Lower bound on the time-derivative telescoping term
    have htime : a n ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 n, 2 * innerH hx hy (compactOp (v k - v (k - 1))) (v k) := by
      have htele : a n ^ 2 = ∑ k ∈ Finset.Icc 1 n, (a k ^ 2 - a (k - 1) ^ 2) := by
        rw [sum_Icc_telescope (fun k ↦ a k ^ 2) n]
        simp [a, hv0]
      rw [htele]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkIcc := Finset.mem_Icc.mp hk
      have hsub := innerH_compactOp_sub_self hhx.le hhy.le
        (hv_zb k (hkIcc.2.trans hnIcc.2)) (hv_zb (k - 1) (by omega))
      linarith [sq_nonneg (normA hx hy (v k - v (k - 1)))]
    -- Nonnegativity of the compact-Laplacian DOC term
    have hlap : 0 ≤ -(2 * c * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
        docKernel τ k (k - m') * innerH hx hy (compactLaplacian hx hy (v m')) (v k)) := by
      have hpsd := neg_kernel_sum_compactLaplacian_nonneg (n := n)
        (θ := fun k m' ↦ docKernel τ k (k - m'))
        (fun w ↦ docKernel_posSemidef
          (fun k hk ↦ hτpos k (Finset.Icc_subset_Icc_right hnIcc.2 hk))
          (fun k hk ↦ hratio.le (Finset.Icc_subset_Icc_right hnIcc.2 hk)) w)
        hhx hhy (fun m' hm' ↦ hv_zb m' ((Finset.mem_Icc.mp hm').2.trans hnIcc.2))
      rw [← mul_neg]
      exact mul_nonneg (by positivity) hpsd
    -- Upper bound on the nonlinear term
    have hnonlin :
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (v k) ≤
          2 * Real.sqrt 3 * Kf *
            ∑ k ∈ Finset.Icc 1 n, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' := by
      calc 2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (v k)
          = ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              2 * docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (v k) := by
            simp only [Finset.mul_sum, mul_assoc]
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              2 * Real.sqrt 3 * Kf * (a k * (docKernel τ k (k - m') * a m')) := by
            refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun m' hm' ↦ ?_
            have hkIcc := Finset.mem_Icc.mp hk
            have hm'Icc := Finset.mem_Icc.mp hm'
            have hθ : 0 ≤ docKernel τ k (k - m') :=
              (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans hnIcc.2) hτpos).le
            have hvk := hv_zb k (hkIcc.2.trans hnIcc.2)
            have hvm := hv_zb m' (hm'Icc.2.trans (hkIcc.2.trans hnIcc.2))
            have hdf_zb : IsZeroBoundary (df m') := (isZeroBoundary_iff _).mpr fun r hr ↦ by
              have hvmr : u1 m' r = u2 m' r := sub_eq_zero.mp (isZeroBoundary_apply hvm r hr)
              simp [df, hvmr]
            have hdf_norm : normH hx hy (df m') ≤ Kf * normH hx hy (v m') :=
              normH_le_mul_of_abs_le hhx.le hhy.le hKf fun r ↦ by
                simpa only [df, v, fBar, Pi.sub_apply] using
                  hf.cutoffFun_lipschitz hmM (u1 m' r) (u2 m' r)
            have hak : 0 ≤ a k := normA_nonneg hx hy (v k)
            have hcs : innerH hx hy (compactOp (df m')) (v k) ≤
                Real.sqrt 3 * Kf * a m' * a k := by
              calc innerH hx hy (compactOp (df m')) (v k)
                  ≤ |innerH hx hy (compactOp (df m')) (v k)| := le_abs_self _
                _ ≤ normA hx hy (df m') * a k := innerH_compactOp_le hhx.le hhy.le hdf_zb hvk
                _ ≤ normH hx hy (df m') * a k :=
                    mul_le_mul_of_nonneg_right (normA_le_normH hhx.le hhy.le hdf_zb) hak
                _ ≤ (Kf * normH hx hy (v m')) * a k := mul_le_mul_of_nonneg_right hdf_norm hak
                _ ≤ (Kf * (Real.sqrt 3 * a m')) * a k := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (normH_le_sqrt_three_mul_normA hhx.le hhy.le hvm) hKf) hak
                _ = Real.sqrt 3 * Kf * a m' * a k := by ring
            have hmul :=
              mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * docKernel τ k (k - m'))
            linarith
        _ = 2 * Real.sqrt 3 * Kf *
              ∑ k ∈ Finset.Icc 1 n, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' := by
            simp only [Finset.mul_sum]
    -- Upper bound on the residual term `R`
    have hres :
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (R m') (v k) ≤
          2 * Real.sqrt 3 *
            ∑ k ∈ Finset.Icc 1 n, a k *
              ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') := by
      calc 2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * innerH hx hy (R m') (v k)
          = ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              2 * docKernel τ k (k - m') * innerH hx hy (R m') (v k) := by
            simp only [Finset.mul_sum, mul_assoc]
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              2 * Real.sqrt 3 * (a k * (docKernel τ k (k - m') * normH hx hy (R m'))) := by
            refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun m' hm' ↦ ?_
            have hkIcc := Finset.mem_Icc.mp hk
            have hm'Icc := Finset.mem_Icc.mp hm'
            have hθ : 0 ≤ docKernel τ k (k - m') :=
              (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans hnIcc.2) hτpos).le
            have hvk := hv_zb k (hkIcc.2.trans hnIcc.2)
            have hcs : innerH hx hy (R m') (v k) ≤ Real.sqrt 3 * normH hx hy (R m') * a k := by
              calc innerH hx hy (R m') (v k)
                  ≤ normH hx hy (R m') * normH hx hy (v k) :=
                    innerH_le_normH_mul_normH hhx.le hhy.le _ _
                _ ≤ normH hx hy (R m') * (Real.sqrt 3 * a k) := mul_le_mul_of_nonneg_left
                    (normH_le_sqrt_three_mul_normA hhx.le hhy.le hvk) (normH_nonneg hx hy _)
                _ = Real.sqrt 3 * normH hx hy (R m') * a k := by ring
            have hmul :=
              mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * docKernel τ k (k - m'))
            linarith
        _ = 2 * Real.sqrt 3 * ∑ k ∈ Finset.Icc 1 n,
              a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') := by
            simp only [Finset.mul_sum]
    linarith
  -- Maximize `a k` over `1 ≤ k ≤ n`, cancel `a n*`, and peel off `k = n`
  intro n hn
  have hnIcc := Finset.mem_Icc.mp hn
  obtain ⟨ns, hns, hns_max⟩ := Finset.exists_max_image (Finset.Icc 1 n) a
    (Finset.nonempty_Icc.mpr hnIcc.1)
  have hnsIcc := Finset.mem_Icc.mp hns
  have hnsN : ns ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hnsIcc.1, hnsIcc.2.trans hnIcc.2⟩
  have han_le : a n ≤ a ns := hns_max n (Finset.mem_Icc.mpr ⟨hnIcc.1, le_rfl⟩)
  have hlin_ns : a ns ≤
      2 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 ns, τ k * a k +
        2 * Real.sqrt 3 * ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k,
          docKernel τ k (k - m') * normH hx hy (R m') := by
    by_cases hans0 : a ns = 0
    · rw [hans0]
      refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦
          Finset.sum_nonneg fun m' hm' ↦ ?_))
      · exact mul_nonneg (hτpos k (Finset.Icc_subset_Icc_right (hnsIcc.2.trans hnIcc.2) hk)).le
          (normA_nonneg hx hy _)
      · have hkIcc := Finset.mem_Icc.mp hk
        have hm'Icc := Finset.mem_Icc.mp hm'
        exact mul_nonneg (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans (hnsIcc.2.trans hnIcc.2))
          hτpos).le (normH_nonneg hx hy _)
    · have hans_pos : 0 < a ns := lt_of_le_of_ne (normA_nonneg hx hy _) (Ne.symm hans0)
      have hq := hquad ns hnsN
      have hterm1 :
          ∑ k ∈ Finset.Icc 1 ns, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' ≤
            a ns * ∑ k ∈ Finset.Icc 1 ns, τ k * a k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkIcc := Finset.mem_Icc.mp hk
        have hinner_le :
            ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' ≤ τ k * a ns := by
          calc ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m'
              ≤ ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a ns := by
                refine Finset.sum_le_sum fun m' hm' ↦ ?_
                have hm'Icc := Finset.mem_Icc.mp hm'
                have hm'_mem : m' ∈ Finset.Icc 1 n :=
                  Finset.mem_Icc.mpr ⟨hm'Icc.1, hm'Icc.2.trans (hkIcc.2.trans hnsIcc.2)⟩
                exact mul_le_mul_of_nonneg_left (hns_max m' hm'_mem)
                  (docKernel_pos hm'Icc.1 hm'Icc.2
                    (hkIcc.2.trans (hnsIcc.2.trans hnIcc.2)) hτpos).le
            _ = (∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m')) * a ns := (Finset.sum_mul ..).symm
            _ = τ k * a ns := by rw [sum_docKernel_row τ hkIcc.1]
        have hmul := mul_le_mul_of_nonneg_left hinner_le (normA_nonneg hx hy (v k))
        linarith
      have hterm2 :
          ∑ k ∈ Finset.Icc 1 ns, a k *
              ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') ≤
            a ns * ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * normH hx hy (R m') := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkIcc := Finset.mem_Icc.mp hk
        have hsum_nn : 0 ≤ ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') :=
          Finset.sum_nonneg fun m' hm' ↦ by
            have hm'Icc := Finset.mem_Icc.mp hm'
            exact mul_nonneg
              (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans (hnsIcc.2.trans hnIcc.2)) hτpos).le
              (normH_nonneg hx hy _)
        exact mul_le_mul_of_nonneg_right
          (hns_max k (Finset.mem_Icc.mpr ⟨hkIcc.1, hkIcc.2.trans hnsIcc.2⟩)) hsum_nn
      have hmul_le : a ns * a ns ≤ a ns * (2 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 ns, τ k * a k +
          2 * Real.sqrt 3 * ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * normH hx hy (R m')) := by
        have h1 : 2 * Real.sqrt 3 * Kf *
            ∑ k ∈ Finset.Icc 1 ns, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' ≤
            2 * Real.sqrt 3 * Kf * (a ns * ∑ k ∈ Finset.Icc 1 ns, τ k * a k) :=
          mul_le_mul_of_nonneg_left hterm1 (by positivity)
        have h2 : 2 * Real.sqrt 3 *
            ∑ k ∈ Finset.Icc 1 ns, a k *
              ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') ≤
            2 * Real.sqrt 3 * (a ns * ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * normH hx hy (R m')) :=
          mul_le_mul_of_nonneg_left hterm2 (by positivity)
        rw [sq] at hq
        linarith
      exact le_of_mul_le_mul_left hmul_le hans_pos
  have hext1 : ∑ k ∈ Finset.Icc 1 ns, τ k * a k ≤ ∑ k ∈ Finset.Icc 1 n, τ k * a k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnsIcc.2)
      fun k hk _ ↦ mul_nonneg (hτpos k (Finset.Icc_subset_Icc_right hnIcc.2 hk)).le
        (normA_nonneg hx hy _)
  have hext2 :
      ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') ≤
        ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnsIcc.2)
      fun k hk _ ↦ Finset.sum_nonneg fun m' hm' ↦ by
        have hkIcc := Finset.mem_Icc.mp hk
        have hm'Icc := Finset.mem_Icc.mp hm'
        exact mul_nonneg (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans hnIcc.2) hτpos).le
          (normH_nonneg hx hy _)
  have hlin_n : a n ≤
      2 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 n, τ k * a k +
        2 * Real.sqrt 3 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
          docKernel τ k (k - m') * normH hx hy (R m') := by
    have h1 := mul_le_mul_of_nonneg_left hext1 (by positivity : 0 ≤ 2 * Real.sqrt 3 * Kf)
    have h2 := mul_le_mul_of_nonneg_left hext2 (by positivity : 0 ≤ 2 * Real.sqrt 3)
    linarith
  have hsplit : ∑ k ∈ Finset.Icc 1 n, τ k * a k =
      (∑ k ∈ Finset.Icc 1 (n - 1), τ k * a k) + τ n * a n := by
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  rw [hsplit] at hlin_n
  have hcoeff : 2 * Real.sqrt 3 * Kf * τ n ≤ 1 / 2 := by
    have hτle : τ n ≤ maxStep τ N := tau_le_maxStep hn
    have hmul : 4 * Real.sqrt 3 * Kf * τ n ≤ 4 * Real.sqrt 3 * Kf * maxStep τ N :=
      mul_le_mul_of_nonneg_left hτle (by positivity)
    linarith
  have hhalf : 2 * Real.sqrt 3 * Kf * (τ n * a n) ≤ (1 / 2) * a n := by
    have := mul_le_mul_of_nonneg_right hcoeff (normA_nonneg hx hy (v n))
    linarith
  linarith

/-- Theorem `thm:Non_unique` (uniqueness of the auxiliary nonlinear compact difference scheme
`\eqref{sch:Non_AE}`): under `0 < r_k < 4.8645` and `4 \sqrt{3} K_f \tau \le 1`, any two solutions
agree for all `n \le N`. -/
theorem thm_non_unique {Lx Ly T c m M δ Kf : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {u0 : GridFun Nx Ny} {bdry : ℕ → GridFun Nx Ny}
    {u1 u2 : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hmM : m - δ ≤ M + δ) (hKf : 0 ≤ Kf) (hf : HasLocalC2Bound f m M δ Kf)
    (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (hu1 : IsDirichletAuxSol Lx Ly c Nx Ny N f m M δ g t τ u0 bdry u1)
    (hu2 : IsDirichletAuxSol Lx Ly c Nx Ny N f m M δ g t τ u0 bdry u2) :
    ∀ n ≤ N, u1 n = u2 n := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hbd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (u1 n - u2 n) := fun n hn ↦
    isZeroBoundary_of_eq_on_boundary fun p hp ↦ by rw [hu1.2.1 n hn p hp, hu2.2.1 n hn p hp]
  have heq : ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
      let q := (iIdx p.1, iIdx p.2)
      bdf2Diff τ (fun k ↦ compactOp (u1 k - u2 k)) n q -
          c * compactLaplacian hx hy (u1 n - u2 n) q =
        compactOp (fun r ↦
            cutoffFun f (m - δ) (M + δ) (u1 n r) - cutoffFun f (m - δ) (M + δ) (u2 n r)) q +
          (0 : ℕ → GridFun Nx Ny) n q := by
    intro n hn p
    have h1 := hu1.2.2 n hn p
    have h2 := hu2.2.2 n hn p
    dsimp only at h1 h2 ⊢
    have hfn1 : (fun k ↦ compactOp (u1 k - u2 k)) =
        fun k ↦ compactOp (u1 k) - compactOp (u2 k) := funext fun k ↦ compactOp_sub _ _
    have hfn2 : (fun r ↦ cutoffFun f (m - δ) (M + δ) (u1 n r) -
        cutoffFun f (m - δ) (M + δ) (u2 n r)) =
        (fun r ↦ cutoffFun f (m - δ) (M + δ) (u1 n r)) -
          (fun r ↦ cutoffFun f (m - δ) (M + δ) (u2 n r)) := rfl
    rw [hfn1, bdf2Diff_sub, Pi.sub_apply, compactLaplacian_sub, Pi.sub_apply, hfn2, compactOp_sub,
      Pi.sub_apply]
    simp only [Pi.zero_apply, add_zero]
    linarith
  have hrec := doc_energy_gronwall_bound hhx hhy hc hmesh hratio hmM hKf hf hstep
    (hu1.1.trans hu2.1.symm) hbd heq
  have hgron := variableStep_discrete_gronwall (τ := τ) (ξ := fun _ ↦ (0 : ℝ))
    (w := fun k ↦ normA hx hy (u1 k - u2 k)) (lam := 4 * Real.sqrt 3 * Kf) (N := N)
    (by positivity) (fun k hk ↦ (hmesh.tau_pos hk).le) (fun _ _ ↦ le_rfl)
    (fun n hn ↦ by
      have hr := hrec n hn
      have hzero : normH hx hy (0 : GridFun Nx Ny) = 0 := by simp [normH_def, innerH_def]
      simpa [hzero] using hr)
  intro n hn
  by_cases hn0 : n = 0
  · subst hn0; exact hu1.1.trans hu2.1.symm
  · have hnIcc : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hn⟩
    have ha0 : normA hx hy (u1 n - u2 n) ≤ 0 := by simpa using hgron n hnIcc
    have hh0 : normH hx hy (u1 n - u2 n) = 0 :=
      le_antisymm ((normH_le_sqrt_three_mul_normA hhx.le hhy.le (hbd n hnIcc)).trans
        (by nlinarith [Real.sqrt_nonneg 3])) (normH_nonneg hx hy _)
    exact sub_eq_zero.mp ((normH_eq_zero_iff hhx hhy (hbd n hnIcc)).mp hh0)

private lemma sum_Icc_triangle_swap_local {α : Type*} [AddCommMonoid α]
    (n : ℕ) (F : ℕ → ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, F k m =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc m n, F k m := by
  have hL :
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, F k m =
        ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n, if m ≤ k then F k m else 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkIcc := Finset.mem_Icc.mp hk
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  have hR :
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc m n, F k m =
        ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, if m ≤ k then F k m else 0 :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hmIcc := Finset.mem_Icc.mp hm
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hL, hR, Finset.sum_comm]

/-- Reusable DOC truncation-error double-sum estimate (`\eqref{EE:non_e7b}` and its `T`-uniform
consequence): if `r 1 \le C_5 \tau_1 + C_7 h^4` and `r m \le C_6 \tau_m \tau + C_7 h^4` for
`2 \le m \le n`, then
`\sum_{k=1}^n \sum_{m=1}^k \theta^{(k)}_{k-m} r_m \le (2 C_5 + C_6 T)\tau^2 + 3 C_7 T h^4`. -/
theorem sum_docKernel_trunc_le {t τ r : ℕ → ℝ} {C5 C6 C7 h T : ℝ} {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hC7 : 0 ≤ C7)
    (hr1 : r 1 ≤ C5 * τ 1 + C7 * h ^ 4)
    (hr : ∀ m ∈ Finset.Icc 2 n, r m ≤ C6 * τ m * maxStep τ N + C7 * h ^ 4) :
    ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * r m ≤
      (2 * C5 + C6 * T) * maxStep τ N ^ 2 + 3 * C7 * T * h ^ 4 := by
  have hN : 1 ≤ N := hn1.trans hnN
  have hτpos : ∀ k ∈ Finset.Icc 1 N, 0 < τ k := fun k hk ↦ hmesh.tau_pos hk
  have hτmax_pos : 0 < maxStep τ N := maxStep_pos hmesh hN
  have hτmax_le_T : maxStep τ N ≤ T := by
    rw [maxStep_le_iff hN]
    intro k hk
    rw [← hmesh.sum_tau_eq_T]
    exact Finset.single_le_sum (fun j hj ↦ (hτpos j hj).le) hk
  have hsum_le_T : ∑ k ∈ Finset.Icc 1 n, τ k ≤ T := by
    rw [← hmesh.sum_tau_eq_T]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN)
      fun j hj _ ↦ (hτpos j hj).le
  rw [sum_Icc_triangle_swap_local]
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hswap_pull :
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc m n, docKernel τ k (k - m) * r m =
        (∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1)) * r 1 +
          ∑ m ∈ Finset.Icc 2 n, (∑ k ∈ Finset.Icc m n, docKernel τ k (k - m)) * r m := by
    rw [hsplit, Finset.sum_insert (by simp), ← Finset.sum_mul]
    congr 1
    · rw [← hsplit]
    · exact Finset.sum_congr rfl fun m _ ↦
        (Finset.sum_mul (Finset.Icc m n) (fun k ↦ docKernel τ k (k - m)) (r m)).symm
  rw [hswap_pull]
  have hcol1_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1) :=
    Finset.sum_nonneg fun k hk ↦ by
      have hkIcc := Finset.mem_Icc.mp hk
      exact (docKernel_pos le_rfl hkIcc.1 (hkIcc.2.trans hnN) hτpos).le
  have hcol1_le : ∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1) ≤ 2 * maxStep τ N :=
    sum_docKernel_col_le le_rfl hn1 hnN hτpos fun k hk ↦ tau_le_maxStep hk
  have hτ1_le : τ 1 ≤ maxStep τ N := tau_le_maxStep (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  have hterm1 : (∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1)) * r 1 ≤
      2 * C5 * maxStep τ N ^ 2 + 2 * C7 * maxStep τ N * h ^ 4 := by
    have hbound1 : r 1 ≤ C5 * maxStep τ N + C7 * h ^ 4 := by
      have := mul_le_mul_of_nonneg_left hτ1_le hC5
      linarith
    have hnn1 : 0 ≤ C5 * maxStep τ N + C7 * h ^ 4 := by positivity
    calc (∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1)) * r 1
        ≤ (∑ k ∈ Finset.Icc 1 n, docKernel τ k (k - 1)) * (C5 * maxStep τ N + C7 * h ^ 4) :=
          mul_le_mul_of_nonneg_left hbound1 hcol1_nn
      _ ≤ (2 * maxStep τ N) * (C5 * maxStep τ N + C7 * h ^ 4) :=
          mul_le_mul_of_nonneg_right hcol1_le hnn1
      _ = 2 * C5 * maxStep τ N ^ 2 + 2 * C7 * maxStep τ N * h ^ 4 := by ring
  have hterm2 :
      ∑ m ∈ Finset.Icc 2 n, (∑ k ∈ Finset.Icc m n, docKernel τ k (k - m)) * r m ≤
        C6 * T * maxStep τ N ^ 2 + C7 * T * h ^ 4 := by
    have hB_nn : 0 ≤ C6 * maxStep τ N ^ 2 + C7 * h ^ 4 := by positivity
    calc ∑ m ∈ Finset.Icc 2 n, (∑ k ∈ Finset.Icc m n, docKernel τ k (k - m)) * r m
        ≤ ∑ m ∈ Finset.Icc 2 n, (∑ k ∈ Finset.Icc m n, docKernel τ k (k - m)) *
              (C6 * maxStep τ N ^ 2 + C7 * h ^ 4) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmIcc := Finset.mem_Icc.mp hm
          have hcol_nn : 0 ≤ ∑ k ∈ Finset.Icc m n, docKernel τ k (k - m) :=
            Finset.sum_nonneg fun k hk ↦ by
              have hkIcc := Finset.mem_Icc.mp hk
              exact (docKernel_pos (by omega) hkIcc.1 (hkIcc.2.trans hnN) hτpos).le
          have hrm : r m ≤ C6 * maxStep τ N ^ 2 + C7 * h ^ 4 := by
            have h1 := hr m hm
            have hτm : τ m ≤ maxStep τ N :=
              tau_le_maxStep (Finset.mem_Icc.mpr ⟨by omega, hmIcc.2.trans hnN⟩)
            have h2 : C6 * τ m * maxStep τ N ≤ C6 * maxStep τ N ^ 2 := by
              rw [sq, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτm hC6) hτmax_pos.le
            linarith
          exact mul_le_mul_of_nonneg_left hrm hcol_nn
      _ = (∑ m ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc m n, docKernel τ k (k - m)) *
            (C6 * maxStep τ N ^ 2 + C7 * h ^ 4) := (Finset.sum_mul ..).symm
      _ ≤ (∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc m n, docKernel τ k (k - m)) *
            (C6 * maxStep τ N ^ 2 + C7 * h ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ hB_nn
          rw [hsplit, Finset.sum_insert (by simp)]
          linarith
      _ = (∑ k ∈ Finset.Icc 1 n, τ k) * (C6 * maxStep τ N ^ 2 + C7 * h ^ 4) := by
          rw [sum_sum_docKernel]
      _ ≤ T * (C6 * maxStep τ N ^ 2 + C7 * h ^ 4) := mul_le_mul_of_nonneg_right hsum_le_T hB_nn
      _ = C6 * T * maxStep τ N ^ 2 + C7 * T * h ^ 4 := by ring
  have h2τ : 2 * C7 * maxStep τ N * h ^ 4 ≤ 2 * C7 * T * h ^ 4 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτmax_le_T (by positivity)) (by positivity)
  linarith

/-- Theorem `thm:Conver_Non` (convergence of the auxiliary nonlinear compact difference scheme
`\eqref{sch:Non_AE}`): under `0 < r_k < 4.8645` and `4 \sqrt{3} K_f \tau \le 1`,
`\|U^n - \bar{u}^n\|_h \le C_8 (\tau^2 + h^4)` for all `1 \le n \le N`. -/
theorem thm_conver_non {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {uBar : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hN : 1 ≤ N)
    (hδ : 0 < δ) (hKf : 0 ≤ Kf) (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hf : HasLocalC2Bound f m M δ Kf) (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (huBar : IsDirichletAuxSol Lx Ly c Nx Ny N f m M δ g t τ
      (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uBar) :
    ∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uBar n) ≤
        dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  set h := max hx hy
  set U := exactGrid Lx Ly Nx Ny u t
  set R := truncErr Lx Ly c Nx Ny u t τ
  set C5 := truncConstC5 Lx Ly Mt2
  set C6 := truncConstC6 Lx Ly Mt3
  set C7 := truncConstC7 Lx Ly c Ms6
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hT_pos : 0 < T := hmesh.T_pos hN
  have hreg' := (isRegularSolution_iff ..).mp hreg
  have h0x : (0 : ℝ) ∈ Set.Icc 0 Lx := ⟨le_rfl, hLx.le⟩
  have h0y : (0 : ℝ) ∈ Set.Icc 0 Ly := ⟨le_rfl, hLy.le⟩
  have h0t : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hmM_base : m ≤ M := (hreg'.2.1 0 h0x 0 h0y 0 h0t).1.trans (hreg'.2.1 0 h0x 0 h0y 0 h0t).2
  have hmM : m - δ ≤ M + δ := by linarith
  have hMt2 : 0 ≤ Mt2 := (abs_nonneg _).trans (hreg'.2.2.1 0 h0x 0 h0y 0 h0t).2.1
  have hMt3 : 0 ≤ Mt3 := (abs_nonneg _).trans (hreg'.2.2.1 0 h0x 0 h0y 0 h0t).2.2
  have hMs6 : 0 ≤ Ms6 := (abs_nonneg _).trans (hreg'.2.2.2 0 h0x 0 h0y 0 h0t).2.2.1
  have hC5 : 0 ≤ C5 := by simp only [C5, truncConstC5_def]; positivity
  have hC6 : 0 ≤ C6 := by simp only [C6, truncConstC6_def]; positivity
  have hC7 : 0 ≤ C7 := by simp only [C7, truncConstC7_def]; positivity
  have hbd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (U n - uBar n) := fun n hn ↦
    isZeroBoundary_of_eq_on_boundary fun p hp ↦ (huBar.2.1 n hn p hp).symm
  have heq : ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
      let q := (iIdx p.1, iIdx p.2)
      bdf2Diff τ (fun k ↦ compactOp (U k - uBar k)) n q -
          c * compactLaplacian hx hy (U n - uBar n) q =
        compactOp (fun r ↦
            cutoffFun f (m - δ) (M + δ) (U n r) - cutoffFun f (m - δ) (M + δ) (uBar n r)) q +
          R n q := by
    intro n hn p
    have hnIcc := Finset.mem_Icc.mp hn
    have hex := congrFun (exact_residual_eq (Nx := Nx) (Ny := Ny) hLx.le hLy.le
      (by omega) (by omega) hnIcc.2 hmesh hreg) (iIdx p.1, iIdx p.2)
    have haux := huBar.2.2 n hn p
    have hfU : (fun r ↦ f (U n r)) = fun r ↦ cutoffFun f (m - δ) (M + δ) (U n r) := by
      ext r
      have hr : U n r ∈ Set.Icc m M := by
        dsimp only [U]
        rw [exactGrid_apply]
        exact hreg'.2.1 _ (gridCoord_mem_Icc hLx.le (by omega) r.1) _
          (gridCoord_mem_Icc hLy.le (by omega) r.2) _ (hmesh.mem_Icc hnIcc.2)
      exact (cutoffFun_eq_of_mem_Icc ⟨by linarith [hr.1], by linarith [hr.2]⟩).symm
    have hfn1 : (fun k ↦ compactOp (U k - uBar k)) =
        fun k ↦ compactOp (U k) - compactOp (uBar k) := funext fun k ↦ compactOp_sub _ _
    have hfn2 : (fun r ↦ cutoffFun f (m - δ) (M + δ) (U n r) -
        cutoffFun f (m - δ) (M + δ) (uBar n r)) =
        (fun r ↦ cutoffFun f (m - δ) (M + δ) (U n r)) -
          (fun r ↦ cutoffFun f (m - δ) (M + δ) (uBar n r)) := rfl
    dsimp only at haux ⊢
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hex
    rw [hfn1, bdf2Diff_sub, Pi.sub_apply, compactLaplacian_sub, Pi.sub_apply, hfn2, compactOp_sub,
      Pi.sub_apply]
    rw [hfU] at hex
    linarith
  have hrec := doc_energy_gronwall_bound hhx hhy hc hmesh hratio hmM hKf hf hstep
    huBar.1.symm hbd heq
  set B : ℝ := (2 * C5 + C6 * T) * maxStep τ N ^ 2 + 3 * C7 * T * h ^ 4
  have hB_nn : 0 ≤ B := by positivity
  have hsum_ξ : ∀ n, ∑ k ∈ Finset.Icc 0 n, (if k = 0 then 4 * Real.sqrt 3 * B else 0) =
      4 * Real.sqrt 3 * B := fun n ↦ by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hk0]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩) h0
  have hrec_B : ∀ n ∈ Finset.Icc 1 N,
      normA hx hy (U n - uBar n) ≤
        4 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 (n - 1), τ k * normA hx hy (U k - uBar k) +
          ∑ k ∈ Finset.Icc 0 n, (if k = 0 then 4 * Real.sqrt 3 * B else 0) := by
    intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    rw [hsum_ξ n]
    have htrunc : ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
        docKernel τ k (k - m') * normH hx hy (R m') ≤ B :=
      sum_docKernel_trunc_le hnIcc.1 hnIcc.2 hmesh hC5 hC6 hC7
        (truncErr_normH_one_le hLx hLy (by omega) (by omega) hN hmesh hreg)
        (fun m' hm' ↦ truncErr_normH_le hLx hLy (by omega) (by omega)
          (Finset.mem_Icc.mp hm').1 ((Finset.mem_Icc.mp hm').2.trans hnIcc.2) hmesh hreg)
    have hmul := mul_le_mul_of_nonneg_left htrunc (by positivity : 0 ≤ 4 * Real.sqrt 3)
    linarith [hrec n hn]
  have hgron := variableStep_discrete_gronwall (τ := τ)
    (ξ := fun k ↦ if k = 0 then 4 * Real.sqrt 3 * B else 0)
    (w := fun k ↦ normA hx hy (U k - uBar k)) (lam := 4 * Real.sqrt 3 * Kf) (N := N)
    (by positivity) (fun k hk ↦ (hmesh.tau_pos hk).le)
    (fun k _ ↦ by split_ifs <;> positivity) hrec_B
  intro n hn
  have hnIcc := Finset.mem_Icc.mp hn
  have hτsum_le : ∑ k ∈ Finset.Icc 1 (n - 1), τ k ≤ T := by
    rw [← hmesh.sum_tau_eq_T]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun j hj _ ↦ (hmesh.tau_pos hj).le
  have hexp_le : Real.exp (4 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 (n - 1), τ k) ≤
      Real.exp (4 * Real.sqrt 3 * Kf * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτsum_le (by positivity))
  have ha_le : normA hx hy (U n - uBar n) ≤
      Real.exp (4 * Real.sqrt 3 * Kf * T) * (4 * Real.sqrt 3 * B) := by
    have hg := hgron n hn
    rw [hsum_ξ n] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  have hB_le : B ≤ max (2 * C5 + C6 * T) (3 * C7 * T) * (maxStep τ N ^ 2 + h ^ 4) := by
    have h1 : (2 * C5 + C6 * T) * maxStep τ N ^ 2 ≤
        max (2 * C5 + C6 * T) (3 * C7 * T) * maxStep τ N ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : (3 * C7 * T) * h ^ 4 ≤ max (2 * C5 + C6 * T) (3 * C7 * T) * h ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [B]
    linarith
  calc normH hx hy (U n - uBar n)
      ≤ Real.sqrt 3 * normA hx hy (U n - uBar n) :=
        normH_le_sqrt_three_mul_normA hhx.le hhy.le (hbd n hn)
    _ ≤ Real.sqrt 3 * (Real.exp (4 * Real.sqrt 3 * Kf * T) * (4 * Real.sqrt 3 * B)) :=
        mul_le_mul_of_nonneg_left ha_le (Real.sqrt_nonneg 3)
    _ = 12 * Real.exp (4 * Real.sqrt 3 * Kf * T) * B := by
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        calc Real.sqrt 3 * (Real.exp (4 * Real.sqrt 3 * Kf * T) * (4 * Real.sqrt 3 * B))
            = 4 * (Real.sqrt 3 * Real.sqrt 3) * Real.exp (4 * Real.sqrt 3 * Kf * T) * B := by ring
          _ = 12 * Real.exp (4 * Real.sqrt 3 * Kf * T) * B := by rw [hsq3]; ring
    _ ≤ 12 * Real.exp (4 * Real.sqrt 3 * Kf * T) *
          (max (2 * C5 + C6 * T) (3 * C7 * T) * (maxStep τ N ^ 2 + h ^ 4)) :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
    _ = dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (maxStep τ N ^ 2 + h ^ 4) := by
        rw [dirichletConstC8_def, dirichletConstC8Of_def]; ring

end UniquenessAndConvergence

/-! ### 4. Original Nonlinear Scheme (`thm:Conver_Non_New`), Asymptotic Corollary, and Global
Nonuniqueness Witness -/

section NonlinearConvergenceAndErratum

variable {Nx Ny : ℕ}

private lemma mem_Bdelta_of_error_le {Lx Ly T c m M δ ρ C8 Mt2 Mt3 Ms6 : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {w : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    (hδ : 0 < δ) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hsmall : Real.sqrt ρ * (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * C8 *
      (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) ≤ δ)
    (h0 : w 0 = exactGrid Lx Ly Nx Ny u t 0)
    (hbd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - w n))
    (herr : ∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - w n) ≤
        C8 * (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) :
    ∀ n ≤ N, ∀ p : Fin (Nx + 1) × Fin (Ny + 1), w n p ∈ Set.Icc (m - δ) (M + δ) := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hreg' := (isRegularSolution_iff ..).mp hreg
  intro n hn p
  have hU : exactGrid Lx Ly Nx Ny u t n p ∈ Set.Icc m M := by
    rw [exactGrid_apply]
    exact hreg'.2.1 _ (gridCoord_mem_Icc hLx.le (by omega) p.1) _
      (gridCoord_mem_Icc hLy.le (by omega) p.2) _ (hmesh.mem_Icc hn)
  by_cases hn0 : n = 0
  · subst hn0; rw [h0]
    exact ⟨by linarith [hU.1], by linarith [hU.2]⟩
  · have hnIcc : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hn⟩
    have hinf : normInf (exactGrid Lx Ly Nx Ny u t n - w n) ≤ δ :=
      (inverse_ineq_zeroBoundary hhx hhy hρ (hbd n hnIcc)).trans <|
        (mul_le_mul_of_nonneg_left (herr n hnIcc) (by positivity)).trans <| by
          simpa [mul_assoc] using hsmall
    have hpt : |exactGrid Lx Ly Nx Ny u t n p - w n p| ≤ δ :=
      (abs_apply_le_normInf _ p).trans hinf
    rw [abs_le] at hpt
    exact ⟨by linarith [hU.1, hpt.2], by linarith [hU.2, hpt.1]⟩

/-- Theorem `thm:Conver_Non_New` (existence, `O(\tau^2 + h^4)` convergence, and uniqueness inside
`B_\delta` and inside the error ball for the original nonlinear compact difference scheme
`\eqref{sch:Non_CDM}`). -/
theorem thm_conver_non_new {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 ρ : ℝ} {Nx Ny N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hN : 1 ≤ N)
    (hδ : 0 < δ) (hKf : 0 ≤ Kf) (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hf : HasLocalC2Bound f m M δ Kf) (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hsmall : Real.sqrt ρ * (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ *
      dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
        (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) ≤ δ) :
    ∃ uNum : ℕ → GridFun Nx Ny,
      IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
          (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uNum ∧
        (∀ n ≤ N, ∀ p, uNum n p ∈ Set.Icc (m - δ) (M + δ)) ∧
        (∀ n ∈ Finset.Icc 1 N,
          normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uNum n) ≤
            dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
              (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) ∧
        (∀ uNum' : ℕ → GridFun Nx Ny,
          IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
              (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uNum' →
            (∀ n ∈ Finset.Icc 1 N, ∀ p, uNum' n p ∈ Set.Icc (m - δ) (M + δ)) →
            ∀ n ≤ N, uNum' n = uNum n) ∧
        (∀ uNum' : ℕ → GridFun Nx Ny,
          IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
              (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uNum' →
            (∀ n ∈ Finset.Icc 1 N,
              normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uNum' n) ≤
                dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
                  (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) →
            ∀ n ≤ N, uNum' n = uNum n) := by
  have hT_pos : 0 < T := hmesh.T_pos hN
  have hreg' := (isRegularSolution_iff ..).mp hreg
  have hmM_base : m ≤ M :=
    (hreg'.2.1 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ 0 ⟨le_rfl, hT_pos.le⟩).1.trans
      (hreg'.2.1 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ 0 ⟨le_rfl, hT_pos.le⟩).2
  have hmM : m - δ ≤ M + δ := by linarith
  have hstep_solva : 4 * Kf * maxStep τ N ≤ 1 := by
    have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hτnn : 0 ≤ maxStep τ N := (maxStep_pos hmesh hN).le
    nlinarith
  obtain ⟨uBar, huBar⟩ := thm_non_solva hLx hLy hc hNx hNy hN hmesh hmM hKf hf hstep_solva
    (u0 := exactGrid Lx Ly Nx Ny u t 0) (bdry := exactGrid Lx Ly Nx Ny u t)
  have herr := thm_conver_non hLx hLy hc hNx hNy hN hδ hKf hmesh hratio hreg hf hstep huBar
  have hbd_bar : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - uBar n) :=
    fun n hn ↦ isZeroBoundary_of_eq_on_boundary fun p hp ↦ (huBar.2.1 n hn p hp).symm
  have hmem := mem_Bdelta_of_error_le hLx hLy hNx hNy hδ hmesh hreg hρ hsmall huBar.1 hbd_bar herr
  have hsol : IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
      (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uBar := by
    refine ⟨huBar.1, huBar.2.1, fun n hn p ↦ ?_⟩
    have hnIcc := Finset.mem_Icc.mp hn
    have hf_eq : (fun r ↦ cutoffFun f (m - δ) (M + δ) (uBar n r)) = fun r ↦ f (uBar n r) := by
      ext r; exact cutoffFun_eq_of_mem_Icc (hmem n hnIcc.2 r)
    have h := huBar.2.2 n hn p
    dsimp only at h ⊢
    rwa [hf_eq] at h
  have huniq_B : ∀ uNum' : ℕ → GridFun Nx Ny,
      IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
          (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uNum' →
        (∀ n ∈ Finset.Icc 1 N, ∀ p, uNum' n p ∈ Set.Icc (m - δ) (M + δ)) →
        ∀ n ≤ N, uNum' n = uBar n := by
    intro uNum' hu' hmem'
    have hu'_aux : IsDirichletAuxSol Lx Ly c Nx Ny N f m M δ g t τ
        (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uNum' := by
      refine ⟨hu'.1, hu'.2.1, fun n hn p ↦ ?_⟩
      have hf_eq : (fun r ↦ cutoffFun f (m - δ) (M + δ) (uNum' n r)) = fun r ↦ f (uNum' n r) := by
        ext r; exact cutoffFun_eq_of_mem_Icc (hmem' n hn r)
      have h := hu'.2.2 n hn p
      dsimp only at h ⊢
      rwa [hf_eq]
    exact thm_non_unique hLx hLy hc hNx hNy hmesh hratio hmM hKf hf hstep hu'_aux huBar
  refine ⟨uBar, hsol, hmem, herr, huniq_B, fun uNum' hu' herr' ↦ ?_⟩
  have hbd' : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - uNum' n) :=
    fun n hn ↦ isZeroBoundary_of_eq_on_boundary fun p hp ↦ (hu'.2.1 n hn p hp).symm
  have hmem' := mem_Bdelta_of_error_le hLx hLy hNx hNy hδ hmesh hreg hρ hsmall hu'.1 hbd' herr'
  exact huniq_B uNum' hu' (fun n hn p ↦ hmem' n (Finset.mem_Icc.mp hn).2 p)

/-- Asymptotic `o(h^{1/2})` corollary for `thm_conver_non_new`: if `h_k > 0`, `h_k \to 0`, and
`\tau_k / \sqrt{h_k} \to 0`, then the smallness condition
`\sqrt{\rho} h_k^{-1} C_8 (\tau_k^2 + h_k^4) \le \delta` holds eventually. -/
theorem thm_conver_non_new_asymptotic {hSeq τSeq : ℕ → ℝ} {ρ C8 δ : ℝ}
    (hδ : 0 < δ) (hpos : ∀ k, 0 < hSeq k)
    (hh : Filter.Tendsto hSeq Filter.atTop (nhds 0))
    (hτ : Filter.Tendsto (fun k ↦ τSeq k / Real.sqrt (hSeq k)) Filter.atTop (nhds 0)) :
    ∀ᶠ k in Filter.atTop,
      Real.sqrt ρ * (hSeq k)⁻¹ * C8 * (τSeq k ^ 2 + hSeq k ^ 4) ≤ δ := by
  have heq : ∀ k, Real.sqrt ρ * (hSeq k)⁻¹ * C8 * (τSeq k ^ 2 + hSeq k ^ 4) =
      Real.sqrt ρ * C8 * ((τSeq k / Real.sqrt (hSeq k)) ^ 2 + hSeq k ^ 3) := by
    intro k
    have hk : 0 < hSeq k := hpos k
    have hsq : Real.sqrt (hSeq k) ^ 2 = hSeq k := Real.sq_sqrt hk.le
    rw [div_pow, hsq]
    field_simp [hk.ne']
  simp_rw [heq]
  have hlim : Filter.Tendsto
      (fun k ↦ Real.sqrt ρ * C8 * ((τSeq k / Real.sqrt (hSeq k)) ^ 2 + hSeq k ^ 3))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k ↦ (τSeq k / Real.sqrt (hSeq k)) ^ 2) Filter.atTop (nhds 0) := by
      simpa using hτ.pow 2
    have h2 : Filter.Tendsto (fun k ↦ hSeq k ^ 3) Filter.atTop (nhds 0) := by
      simpa using hh.pow 3
    simpa using (tendsto_const_nhds (x := Real.sqrt ρ * C8)).mul (h1.add h2)
  exact (hlim.eventually (gt_mem_nhds hδ)).mono fun _ hk ↦ hk.le

private lemma hasDerivAt_max_zero_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max 0 t ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ max 0 t ^ 2) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [max_eq_left (le_of_lt ht)]; norm_num
    rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto]
    have hnorm : Filter.Tendsto (fun t : ℝ ↦ |t|) (nhds 0) (nhds 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_) hnorm
    by_cases ht : t = 0
    · subst ht; simp
    · have hmax_le : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
      have hsq : max 0 t ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (le_max_left 0 t) hmax_le 2
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
        max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        abs_pow, abs_of_nonneg (le_max_left 0 t)]
      calc |t|⁻¹ * max 0 t ^ 2 ≤ |t|⁻¹ * |t| ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg t))
        _ = |t| := by rw [sq, inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]
  · have hev : (fun t : ℝ ↦ max 0 t ^ 2) =ᶠ[nhds x] fun t ↦ t ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hx.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq hev

private lemma hasDerivAt_max_zero_cube (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max 0 t ^ 3) (3 * max 0 x ^ 2) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ max 0 t ^ 3) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [max_eq_left (le_of_lt ht)]; norm_num
    rw [max_eq_left hx.le]
    simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_tendsto]
    have hnorm : Filter.Tendsto (fun t : ℝ ↦ t ^ 2) (nhds 0) (nhds 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    refine squeeze_zero_norm (a := fun t : ℝ ↦ t ^ 2) (fun t ↦ ?_) hnorm
    by_cases ht : t = 0
    · subst ht; simp
    · have hmax_le : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
      have hcb : max 0 t ^ 3 ≤ |t| ^ 3 := pow_le_pow_left₀ (le_max_left 0 t) hmax_le 3
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
        max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        abs_pow, abs_of_nonneg (le_max_left 0 t)]
      calc |t|⁻¹ * max 0 t ^ 3 ≤ |t|⁻¹ * |t| ^ 3 :=
            mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr (abs_nonneg t))
        _ = |t| ^ 2 := by rw [pow_succ', inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]
        _ = t ^ 2 := sq_abs t
  · have hev : (fun t : ℝ ↦ max 0 t ^ 3) =ᶠ[nhds x] fun t ↦ t ^ 3 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hx.le]
    simpa using (hasDerivAt_pow 3 x).congr_of_eventuallyEq hev

private lemma contDiff_max_zero_cube : ContDiff ℝ 2 (fun t : ℝ ↦ max 0 t ^ 3) := by
  have hd1 : deriv (fun t : ℝ ↦ max 0 t ^ 3) = fun t ↦ 3 * max 0 t ^ 2 :=
    funext fun x ↦ (hasDerivAt_max_zero_cube x).deriv
  have hd2 : deriv (fun t : ℝ ↦ 3 * max 0 t ^ 2) = fun t ↦ 6 * max 0 t := by
    ext x
    have h := (hasDerivAt_max_zero_sq x).const_mul 3
    rw [h.deriv]; ring
  change ContDiff ℝ ((1 : ℕ) + 1) _
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_max_zero_cube x).differentiableAt, by simp, ?_⟩
  rw [hd1, Nat.cast_one, contDiff_one_iff_deriv]
  refine ⟨fun x ↦ ((hasDerivAt_max_zero_sq x).const_mul 3).differentiableAt, ?_⟩
  rw [hd2]
  exact continuous_const.mul (continuous_const.max continuous_id)

/-- Erratum witness for Theorems `thm:Conver_Non_New` and `thm:Conver_Coarse`: without restricting
solutions to `B_\delta`, the nonlinear compact difference scheme `\eqref{sch:Non_CDM}` fails to
have a globally unique solution for EVERY `c : \mathbb{R}` (in particular every `c > 0`) and EVERY
`\tau_1 > 0` (including arbitrarily small `\tau_1 \le 1 / (4 \sqrt{3})`), even with exact solution
`u \equiv 0`, `g \equiv 0`, `m = M = 0`, `\delta = 1`, `K_f = 1`, and globally `C^2` `f`. -/
theorem dirichlet_nonlinear_global_nonuniqueness {c τ1 : ℝ} (hτ1 : 0 < τ1) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ1
    let τ : ℕ → ℝ := fun _ ↦ τ1
    ∃ (f : ℝ → ℝ) (u1 u2 : ℕ → GridFun 2 2),
      ContDiff ℝ 2 f ∧
      HasLocalC2Bound f 0 0 1 1 ∧
      IsRegularSolution c f (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) 1 1 τ1 0 0 0 0 0 ∧
      IsTimeMesh t τ 1 τ1 ∧
      StepRatioBound τ 1 ∧
      IsDirichletNonlinearSol 1 1 c 2 2 1 f (fun _ _ _ ↦ 0) t τ 0 (fun _ ↦ 0) u1 ∧
      IsDirichletNonlinearSol 1 1 c 2 2 1 f (fun _ _ _ ↦ 0) t τ 0 (fun _ ↦ 0) u2 ∧
      u1 1 ≠ u2 1 := by
  intro t τ
  set hx := gridStep 1 2
  set hy := gridStep 1 2
  set A : ℝ := 2 * (1 / τ1 + 12 * c / 5 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2))
  let f : ℝ → ℝ := fun w ↦ A * max 0 (w - 1) ^ 3
  let w2 : GridFun 2 2 := fun p ↦ if p = (1, 1) then 2 else 0
  let u1 : ℕ → GridFun 2 2 := fun _ ↦ 0
  let u2 : ℕ → GridFun 2 2 := fun k ↦ if k = 1 then w2 else 0
  have hf_cont : ContDiff ℝ 2 f :=
    contDiff_const.mul (contDiff_max_zero_cube.comp (contDiff_id.sub contDiff_const))
  have hf_d1 : ∀ w, deriv f w = 3 * A * max 0 (w - 1) ^ 2 := fun w ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ max 0 (x - 1) ^ 3) (3 * max 0 (w - 1) ^ 2 * 1) w := by
      simpa only [Function.comp_def, id_eq] using
        (hasDerivAt_max_zero_cube (w - 1)).comp w ((hasDerivAt_id' w).sub_const 1)
    rw [(h2.const_mul A).deriv]; ring
  have hf_d2 : ∀ w, iteratedDeriv 2 f w = 6 * A * max 0 (w - 1) := fun w ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hf_d1]
    have h2 : HasDerivAt (fun x : ℝ ↦ max 0 (x - 1) ^ 2) (2 * max 0 (w - 1) * 1) w := by
      simpa only [Function.comp_def, id_eq] using
        (hasDerivAt_max_zero_sq (w - 1)).comp w ((hasDerivAt_id' w).sub_const 1)
    rw [(h2.const_mul (3 * A)).deriv]; ring
  have hf_bound : HasLocalC2Bound f 0 0 1 1 := (hasLocalC2Bound_iff ..).mpr <| by
    refine ⟨fun w _ ↦ hf_cont.contDiffAt, fun w hw ↦ ?_⟩
    have hmax : max 0 (w - 1) = 0 := max_eq_left (by linarith [hw.2])
    rw [hf_d1 w, hf_d2 w]; simp [f, hmax]
  have hf0 : f 0 = 0 := by simp [f]
  have hzero_it : ∀ (k : ℕ) (x : ℝ), iteratedDeriv (k + 1) (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
    intro k x; induction k generalizing x with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, funext ih, deriv_const]
  have hreg : IsRegularSolution c f (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) 1 1 τ1 0 0 0 0 0 :=
    (isRegularSolution_iff ..).mpr
      ⟨fun _ _ _ _ _ _ ↦ by simp [hf0, hzero_it 1],
       fun _ _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
       fun _ _ _ _ _ _ ↦ ⟨contDiffAt_const, by simp [hzero_it 1], by simp [hzero_it 2]⟩,
       fun _ _ _ _ _ _ ↦ ⟨contDiffAt_const, contDiffAt_const,
         by simp [hzero_it 5], by simp [hzero_it 5]⟩⟩
  have hmesh : IsTimeMesh t τ 1 τ1 := (isTimeMesh_iff ..).mpr
    ⟨by simp [t], by simp [t], fun k hk ↦ by
      have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
      subst hk1; exact ⟨hτ1, by simp [t, τ]⟩⟩
  have hratio : StepRatioBound τ 1 := (stepRatioBound_iff ..).mpr fun k hk ↦ by simp at hk
  have hu1_sol : IsDirichletNonlinearSol 1 1 c 2 2 1 f (fun _ _ _ ↦ 0) t τ 0 (fun _ ↦ 0) u1 := by
    refine ⟨rfl, fun _ _ _ _ ↦ rfl, fun n hn p ↦ ?_⟩
    have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
    subst hn1
    have hfu : (fun _ : Fin 3 × Fin 3 ↦ f 0) = 0 := by ext; exact hf0
    have hgs : sampleGrid 1 1 2 2 (fun _ _ ↦ (0 : ℝ)) = 0 := by ext; simp
    dsimp only [u1]; simp [bdf2Diff_one, hfu, hgs]
  have hu2_sol : IsDirichletNonlinearSol 1 1 c 2 2 1 f (fun _ _ _ ↦ 0) t τ 0 (fun _ ↦ 0) u2 := by
    refine ⟨rfl, fun n hn p hp ↦ ?_, fun n hn p ↦ ?_⟩
    · have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
      subst hn1
      have hne : p ≠ (1, 1) := fun heq ↦ by rw [heq] at hp; simp at hp
      simp [u2, w2, hne]
    · have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
      subst hn1
      have hp0 : p = (0, 0) := by ext <;> simp only [Fin.val_zero] <;> omega
      subst hp0
      have hq : (iIdx (0 : Fin 1), iIdx (0 : Fin 1)) = ((1 : Fin 3), (1 : Fin 3)) := rfl
      have hcomp_point : ∀ (v : ℝ),
          compactOp (fun r : Fin 3 × Fin 3 ↦ if r = (1, 1) then v else 0) (1, 1) =
            25 / 36 * v := fun v ↦ by
        rw [compactOp_apply, compactX_apply]
        simp only [Fin.val_one, le_refl, Nat.reduceAdd, and_self, ↓reduceDIte]
        have h01 : compactY (fun r : Fin 3 × Fin 3 ↦ if r = (1, 1) then v else 0)
            (⟨0, by omega⟩, (1 : Fin 3)) = 0 := by rw [compactY_apply]; simp
        have h21 : compactY (fun r : Fin 3 × Fin 3 ↦ if r = (1, 1) then v else 0)
            (⟨2, by omega⟩, (1 : Fin 3)) = 0 := by rw [compactY_apply]; simp
        have h11 : compactY (fun r : Fin 3 × Fin 3 ↦ if r = (1, 1) then v else 0)
            ((1 : Fin 3), (1 : Fin 3)) = 5 / 6 * v := by rw [compactY_apply]; simp; ring
        rw [h01, h11, h21]; ring
      have hlap_w2 : compactLaplacian hx hy w2 (1, 1) = -(5 / 3) * 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) := by
        have hhx : hx ≠ 0 := (gridStep_pos zero_lt_one (by omega)).ne'
        have hhy : hy ≠ 0 := (gridStep_pos zero_lt_one (by omega)).ne'
        rw [compactLaplacian_apply, compactX_apply, compactY_apply]
        simp only [Fin.val_one, le_refl, Nat.reduceAdd, and_self, ↓reduceDIte]
        have hdY0 : diff2Y hy w2 (⟨0, by omega⟩, (1 : Fin 3)) = 0 := by
          rw [diff2Y_apply]; simp [w2]
        have hdY2 : diff2Y hy w2 (⟨2, by omega⟩, (1 : Fin 3)) = 0 := by
          rw [diff2Y_apply]; simp [w2]
        have hdY1 : diff2Y hy w2 ((1 : Fin 3), (1 : Fin 3)) = -4 / hy ^ 2 := by
          rw [diff2Y_apply]; simp [w2]; ring
        have hdX0 : diff2X hx w2 ((1 : Fin 3), ⟨0, by omega⟩) = 0 := by
          rw [diff2X_apply]; simp [w2]
        have hdX2 : diff2X hx w2 ((1 : Fin 3), ⟨2, by omega⟩) = 0 := by
          rw [diff2X_apply]; simp [w2]
        have hdX1 : diff2X hx w2 ((1 : Fin 3), (1 : Fin 3)) = -4 / hx ^ 2 := by
          rw [diff2X_apply]; simp [w2]; ring
        rw [hdY0, hdY1, hdY2, hdX0, hdX1, hdX2]; field_simp [hhx, hhy]; ring
      have hfw2 : (fun r ↦ f (w2 r)) = fun r : Fin 3 × Fin 3 ↦ if r = (1, 1) then A else 0 := by
        ext r; by_cases hr : r = (1, 1)
        · subst hr; simp [w2, f]; norm_num
        · simp [w2, hr, hf0]
      have hgs : sampleGrid 1 1 2 2 (fun _ _ ↦ (0 : ℝ)) = 0 := by ext; simp
      dsimp only; rw [hq, bdf2Diff_one]
      simp only [u2, ↓reduceIte, zero_ne_one, compactOp_zero, sub_zero, Pi.smul_apply, smul_eq_mul,
        hgs, hfw2]
      change (1 / τ1) * compactOp w2 (1, 1) - c * compactLaplacian hx hy w2 (1, 1) =
        compactOp (fun r : Fin 3 × Fin 3 ↦ if r = (1, 1) then A else 0) (1, 1) + 0
      rw [hcomp_point 2, hcomp_point A, hlap_w2]; dsimp only [A]; ring
  have hne : u1 1 ≠ u2 1 := fun h ↦ by
    have h11 := congrFun h (1, 1); simp [u1, u2, w2] at h11
  exact ⟨f, u1, u2, hf_cont, hf_bound, hreg, hmesh, hratio, hu1_sol, hu2_sol, hne⟩

end NonlinearConvergenceAndErratum

end Papers.arxiv_2310_09599
