module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Muir, Kenneth Duru, Matthew Hole,
   Stuart Hudson, "A provably stable numerical method for the anisotropic diffusion equation in
   confined magnetic fields", arXiv:2306.00423 (v4), https://arxiv.org/abs/2306.00423. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00423.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Manufactured Solutions, NIMROD Benchmark, and H-Norm Conjugate Gradient

Benchmarks and $\mathbf{H}$-inner-product Conjugate Gradient analysis for `arXiv:2306.00423v4`:
method of manufactured solutions (§4.1), NIMROD benchmark and $\kappa_\perp \to 0$ limit
(§4.2), and $\mathbf{H}$-norm CG convergence and repaired single-step `alg:cg` recurrence
(Appendix B).

## Main results

- `Papers.arxiv_2306_00423`:
  - `mmsExact`, `mmsSource`, `hasDerivAt_mmsExact_t`, `hasDerivAt_mmsExact_x`,
    `hasDerivAt_mmsExact_xx`, `hasDerivAt_mmsExact_y`, `hasDerivAt_mmsExact_yy`,
    `mmsExact_solves_pde`, `mmsExact_periodic_y`, `mmsExact_spatial_params`,
    `mmsExact_temporal_params`, `mmsExact_benchmark_params`.
  - `nimrodPsi`, `nimrodB`, `nimrodExact`, `nimrodSource`, `nimrodB_eq_zCrossGrad`,
    `nimrodB_div_free`, `nimrodB_dot_grad_nimrodPsi`, `nimrodPsi_neg_laplacian`,
    `nimrodExact_initial`, `nimrodExact_dirichlet_bc`, `nimrodExact_gradParallel_eq_zero`,
    `nimrodB_nontrivial`, `nimrodExact_solves_pde`, `tendsto_nimrodExact_zero`,
    `tendsto_nimrodExact_zero_at_tf`.
  - `cgSystemMat`, `cgPrecondMat`, `cgIterateH`, `H_mul_cgSystemMat_posDef`,
    `cgPrecondMat_eq_symm`, `cgPrecondMat_posDef`, `energyNorm_cgPrecondMat`, `cgIterateH_zero`,
    `cgIterateH_eq_solve_of_card_le`, `normH_cgIterateH_sub_le_chebyshev`,
    `normH_cgIterateH_sub_le_l2CondNumber`, `algCG_residual_update`, `algCG_orthog_step`,
    `algCG_conjugate_step`, `algCG_beta_eq_ratio`, `algCG_step_invariants`,
    `exists_nonSymmetric_H_posSemidef_cg_witness`.

## References

- `main.tex` (§4.1 `main.tex:734-758`, §4.2
  `main.tex:867-883, 1100-1102`, Appendix B `main.tex:648, 1667-1698`).
-/

public section

namespace Papers.arxiv_2306_00423

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Topology

private lemma hasDerivAt_aff (a b x : ℝ) : HasDerivAt (fun s ↦ a * s + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma hasDerivAt_lin (a x : ℝ) : HasDerivAt (fun s ↦ a * s) a x := by
  simpa using (hasDerivAt_id x).const_mul a

/-! ### Section 4.1: Method of Manufactured Solutions -/

section ManufacturedSolutions

/-- Manufactured exact solution
$\widetilde{u}(x,y,t) = \cos(2\pi\omega_t t)\sin(2\pi\omega_x x + c_x)\sin(2\pi\omega_y y + c_y)$
(`main.tex:734-736`). -/
noncomputable def mmsExact (ωx ωy ωt cx cy x y t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * ωt * t) * Real.sin (2 * Real.pi * ωx * x + cx) *
    Real.sin (2 * Real.pi * ωy * y + cy)

/-- Manufactured source term
$F(x,y,t) = \partial_t\widetilde{u} - \kappa_\perp(\partial_{xx}\widetilde{u} +
\partial_{yy}\widetilde{u})$ (`main.tex:753-755`). -/
noncomputable def mmsSource (κPerp ωx ωy ωt cx cy x y t : ℝ) : ℝ :=
  (-2 * Real.pi * ωt * Real.sin (2 * Real.pi * ωt * t) +
    4 * Real.pi ^ 2 * κPerp * (ωx ^ 2 + ωy ^ 2) * Real.cos (2 * Real.pi * ωt * t)) *
    Real.sin (2 * Real.pi * ωx * x + cx) * Real.sin (2 * Real.pi * ωy * y + cy)

theorem mmsExact_def (ωx ωy ωt cx cy x y t : ℝ) :
    mmsExact ωx ωy ωt cx cy x y t = Real.cos (2 * Real.pi * ωt * t) *
      Real.sin (2 * Real.pi * ωx * x + cx) * Real.sin (2 * Real.pi * ωy * y + cy) := by rfl

theorem mmsSource_def (κPerp ωx ωy ωt cx cy x y t : ℝ) :
    mmsSource κPerp ωx ωy ωt cx cy x y t =
      (-2 * Real.pi * ωt * Real.sin (2 * Real.pi * ωt * t) +
        4 * Real.pi ^ 2 * κPerp * (ωx ^ 2 + ωy ^ 2) * Real.cos (2 * Real.pi * ωt * t)) *
        Real.sin (2 * Real.pi * ωx * x + cx) * Real.sin (2 * Real.pi * ωy * y + cy) := by rfl

@[simp, grind =]
theorem mmsExact_zero_time (ωx ωy ωt cx cy x y : ℝ) :
    mmsExact ωx ωy ωt cx cy x y 0 =
      Real.sin (2 * Real.pi * ωx * x + cx) * Real.sin (2 * Real.pi * ωy * y + cy) := by
  simp [mmsExact_def]

/-- Exact time derivative $\partial_t\widetilde{u}$ of `mmsExact`. -/
theorem hasDerivAt_mmsExact_t (ωx ωy ωt cx cy x y t : ℝ) :
    HasDerivAt (fun s ↦ mmsExact ωx ωy ωt cx cy x y s)
      (-2 * Real.pi * ωt * Real.sin (2 * Real.pi * ωt * t) *
        Real.sin (2 * Real.pi * ωx * x + cx) * Real.sin (2 * Real.pi * ωy * y + cy)) t := by
  convert (((hasDerivAt_lin (2 * Real.pi * ωt) t).cos.mul_const
    (Real.sin (2 * Real.pi * ωx * x + cx))).mul_const
      (Real.sin (2 * Real.pi * ωy * y + cy))) using 1
  · ext s; simp [mmsExact_def, mul_assoc]
  · ring

/-- Exact first $x$-derivative $\partial_x\widetilde{u}$ of `mmsExact`. -/
theorem hasDerivAt_mmsExact_x (ωx ωy ωt cx cy x y t : ℝ) :
    HasDerivAt (fun s ↦ mmsExact ωx ωy ωt cx cy s y t)
      (2 * Real.pi * ωx * Real.cos (2 * Real.pi * ωt * t) *
        Real.cos (2 * Real.pi * ωx * x + cx) * Real.sin (2 * Real.pi * ωy * y + cy)) x := by
  convert (((hasDerivAt_aff (2 * Real.pi * ωx) cx x).sin.const_mul
    (Real.cos (2 * Real.pi * ωt * t))).mul_const (Real.sin (2 * Real.pi * ωy * y + cy))) using 1
  · ext s; simp [mmsExact_def]
  · ring

/-- Exact second $x$-derivative $\partial_{xx}\widetilde{u}$ of `mmsExact`. -/
theorem hasDerivAt_mmsExact_xx (ωx ωy ωt cx cy x y t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ mmsExact ωx ωy ωt cx cy z y t) s)
      (-4 * Real.pi ^ 2 * ωx ^ 2 * mmsExact ωx ωy ωt cx cy x y t) x := by
  rw [show (fun s ↦ deriv (fun z ↦ mmsExact ωx ωy ωt cx cy z y t) s) =
      fun s ↦ 2 * Real.pi * ωx * Real.cos (2 * Real.pi * ωt * t) *
        Real.cos (2 * Real.pi * ωx * s + cx) * Real.sin (2 * Real.pi * ωy * y + cy)
    from funext fun s ↦ (hasDerivAt_mmsExact_x ωx ωy ωt cx cy s y t).deriv]
  convert (((hasDerivAt_aff (2 * Real.pi * ωx) cx x).cos.const_mul
    (2 * Real.pi * ωx * Real.cos (2 * Real.pi * ωt * t))).mul_const
      (Real.sin (2 * Real.pi * ωy * y + cy))) using 1
  rw [mmsExact_def]; ring

/-- Exact first $y$-derivative $\partial_y\widetilde{u}$ of `mmsExact`. -/
theorem hasDerivAt_mmsExact_y (ωx ωy ωt cx cy x y t : ℝ) :
    HasDerivAt (fun s ↦ mmsExact ωx ωy ωt cx cy x s t)
      (2 * Real.pi * ωy * Real.cos (2 * Real.pi * ωt * t) *
        Real.sin (2 * Real.pi * ωx * x + cx) * Real.cos (2 * Real.pi * ωy * y + cy)) y := by
  convert ((hasDerivAt_aff (2 * Real.pi * ωy) cy y).sin.const_mul
    (Real.cos (2 * Real.pi * ωt * t) * Real.sin (2 * Real.pi * ωx * x + cx))) using 1
  · ext s; rw [mmsExact_def, mul_assoc]
  · ring

/-- Exact second $y$-derivative $\partial_{yy}\widetilde{u}$ of `mmsExact`. -/
theorem hasDerivAt_mmsExact_yy (ωx ωy ωt cx cy x y t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ mmsExact ωx ωy ωt cx cy x z t) s)
      (-4 * Real.pi ^ 2 * ωy ^ 2 * mmsExact ωx ωy ωt cx cy x y t) y := by
  rw [show (fun s ↦ deriv (fun z ↦ mmsExact ωx ωy ωt cx cy x z t) s) =
      fun s ↦ 2 * Real.pi * ωy * Real.cos (2 * Real.pi * ωt * t) *
        Real.sin (2 * Real.pi * ωx * x + cx) * Real.cos (2 * Real.pi * ωy * s + cy)
    from funext fun s ↦ (hasDerivAt_mmsExact_y ωx ωy ωt cx cy x s t).deriv]
  convert ((hasDerivAt_aff (2 * Real.pi * ωy) cy y).cos.const_mul
    (2 * Real.pi * ωy * Real.cos (2 * Real.pi * ωt * t) *
      Real.sin (2 * Real.pi * ωx * x + cx))) using 1
  rw [mmsExact_def]; ring

/-- Manufactured solution PDE identity
$\partial_t \widetilde{u} = \kappa_\perp (\partial_{xx}\widetilde{u} + \partial_{yy}\widetilde{u})
+ F$ everywhere on $\mathbb{R}^3$. -/
theorem mmsExact_solves_pde (κPerp ωx ωy ωt cx cy x y t : ℝ) :
    deriv (fun s ↦ mmsExact ωx ωy ωt cx cy x y s) t =
      κPerp * (deriv (fun s ↦ deriv (fun z ↦ mmsExact ωx ωy ωt cx cy z y t) s) x +
        deriv (fun s ↦ deriv (fun z ↦ mmsExact ωx ωy ωt cx cy x z t) s) y) +
        mmsSource κPerp ωx ωy ωt cx cy x y t := by
  rw [(hasDerivAt_mmsExact_t ωx ωy ωt cx cy x y t).deriv,
    (hasDerivAt_mmsExact_xx ωx ωy ωt cx cy x y t).deriv,
    (hasDerivAt_mmsExact_yy ωx ωy ωt cx cy x y t).deriv, mmsExact_def, mmsSource_def]
  ring

/-- For integer frequency `ωy : ℤ`, `mmsExact` and its $y$-derivative are $1$-periodic in $y$
on $[0, 1] \times [0, 1]$. -/
theorem mmsExact_periodic_y (ωx : ℝ) (ωy : ℤ) (ωt cx cy x t : ℝ) :
    mmsExact ωx (ωy : ℝ) ωt cx cy x 0 t = mmsExact ωx (ωy : ℝ) ωt cx cy x 1 t ∧
      deriv (fun y ↦ mmsExact ωx (ωy : ℝ) ωt cx cy x y t) 0 =
        deriv (fun y ↦ mmsExact ωx (ωy : ℝ) ωt cx cy x y t) 1 := by
  have harg : 2 * Real.pi * (ωy : ℝ) * 1 + cy =
      (2 * Real.pi * (ωy : ℝ) * 0 + cy) + ωy * (2 * Real.pi) := by ring
  refine ⟨by simp only [mmsExact_def, harg, Real.sin_add_int_mul_two_pi], ?_⟩
  rw [(hasDerivAt_mmsExact_y ωx (ωy : ℝ) ωt cx cy x 0 t).deriv,
    (hasDerivAt_mmsExact_y ωx (ωy : ℝ) ωt cx cy x 1 t).deriv, harg, Real.cos_add_int_mul_two_pi]

/-- Spatial MMS parameter check (`main.tex:744-745`: $c_x = 1$, $c_y = 0$, $\omega_x = 15/2$,
$\omega_y = 5$, $\omega_t = 1$): solves the PDE, both value and $\partial_y$ derivative are
$1$-periodic in $y$, and the solution is non-zero at $(0, 1/20, 0)$. -/
theorem mmsExact_spatial_params (κPerp x y t : ℝ) :
    deriv (fun s ↦ mmsExact (15 / 2) 5 1 1 0 x y s) t =
      κPerp * (deriv (fun s ↦ deriv (fun z ↦ mmsExact (15 / 2) 5 1 1 0 z y t) s) x +
        deriv (fun s ↦ deriv (fun z ↦ mmsExact (15 / 2) 5 1 1 0 x z t) s) y) +
        mmsSource κPerp (15 / 2) 5 1 1 0 x y t ∧
      (mmsExact (15 / 2) 5 1 1 0 x 0 t = mmsExact (15 / 2) 5 1 1 0 x 1 t ∧
        deriv (fun y' ↦ mmsExact (15 / 2) 5 1 1 0 x y' t) 0 =
          deriv (fun y' ↦ mmsExact (15 / 2) 5 1 1 0 x y' t) 1) ∧
      mmsExact (15 / 2) 5 1 1 0 0 (1 / 20) 0 ≠ 0 := by
  refine ⟨mmsExact_solves_pde κPerp (15 / 2) 5 1 1 0 x y t, ?_, ?_⟩
  · simpa only [Int.cast_ofNat] using mmsExact_periodic_y (15 / 2) 5 1 1 0 x t
  · rw [mmsExact_zero_time]
    have h1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    have h2 : Real.sin (2 * Real.pi * 5 * (1 / 20) + 0) = 1 := by
      rw [show 2 * Real.pi * 5 * (1 / 20) + 0 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [show 2 * Real.pi * (15 / 2) * 0 + 1 = 1 by ring, h2, mul_one]; exact h1.ne'

/-- Temporal MMS parameter check (`main.tex:744, 746`: $c_x = 1$, $c_y = 0$, $\omega_x = 1$,
$\omega_y = 1$, $\omega_t = 9$): solves the PDE, both value and $\partial_y$ derivative are
$1$-periodic in $y$, and the solution is non-zero at $(0, 1/4, 0)$. -/
theorem mmsExact_temporal_params (κPerp x y t : ℝ) :
    deriv (fun s ↦ mmsExact 1 1 9 1 0 x y s) t =
      κPerp * (deriv (fun s ↦ deriv (fun z ↦ mmsExact 1 1 9 1 0 z y t) s) x +
        deriv (fun s ↦ deriv (fun z ↦ mmsExact 1 1 9 1 0 x z t) s) y) +
        mmsSource κPerp 1 1 9 1 0 x y t ∧
      (mmsExact 1 1 9 1 0 x 0 t = mmsExact 1 1 9 1 0 x 1 t ∧
        deriv (fun y' ↦ mmsExact 1 1 9 1 0 x y' t) 0 =
          deriv (fun y' ↦ mmsExact 1 1 9 1 0 x y' t) 1) ∧
      mmsExact 1 1 9 1 0 0 (1 / 4) 0 ≠ 0 := by
  refine ⟨mmsExact_solves_pde κPerp 1 1 9 1 0 x y t, ?_, ?_⟩
  · simpa only [Int.cast_one] using mmsExact_periodic_y 1 1 9 1 0 x t
  · rw [mmsExact_zero_time]
    have h1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    have h2 : Real.sin (2 * Real.pi * 1 * (1 / 4) + 0) = 1 := by
      rw [show 2 * Real.pi * 1 * (1 / 4) + 0 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [show 2 * Real.pi * 1 * 0 + 1 = 1 by ring, h2, mul_one]; exact h1.ne'

/-- Combined Table 1 MMS parameter check (`main.tex:740-749`), asserting the PDE identity,
full $1$-periodicity (value and $\partial_y$) in $y$, and non-zero evaluation for both the
spatial and temporal test suites. -/
theorem mmsExact_benchmark_params (κPerp x y t : ℝ) :
    (deriv (fun s ↦ mmsExact (15 / 2) 5 1 1 0 x y s) t =
        κPerp * (deriv (fun s ↦ deriv (fun z ↦ mmsExact (15 / 2) 5 1 1 0 z y t) s) x +
          deriv (fun s ↦ deriv (fun z ↦ mmsExact (15 / 2) 5 1 1 0 x z t) s) y) +
          mmsSource κPerp (15 / 2) 5 1 1 0 x y t ∧
      (mmsExact (15 / 2) 5 1 1 0 x 0 t = mmsExact (15 / 2) 5 1 1 0 x 1 t ∧
        deriv (fun y' ↦ mmsExact (15 / 2) 5 1 1 0 x y' t) 0 =
          deriv (fun y' ↦ mmsExact (15 / 2) 5 1 1 0 x y' t) 1) ∧
      mmsExact (15 / 2) 5 1 1 0 0 (1 / 20) 0 ≠ 0) ∧
    (deriv (fun s ↦ mmsExact 1 1 9 1 0 x y s) t =
        κPerp * (deriv (fun s ↦ deriv (fun z ↦ mmsExact 1 1 9 1 0 z y t) s) x +
          deriv (fun s ↦ deriv (fun z ↦ mmsExact 1 1 9 1 0 x z t) s) y) +
          mmsSource κPerp 1 1 9 1 0 x y t ∧
      (mmsExact 1 1 9 1 0 x 0 t = mmsExact 1 1 9 1 0 x 1 t ∧
        deriv (fun y' ↦ mmsExact 1 1 9 1 0 x y' t) 0 =
          deriv (fun y' ↦ mmsExact 1 1 9 1 0 x y' t) 1) ∧
      mmsExact 1 1 9 1 0 0 (1 / 4) 0 ≠ 0) :=
  ⟨mmsExact_spatial_params κPerp x y t, mmsExact_temporal_params κPerp x y t⟩

end ManufacturedSolutions

/-! ### Section 4.2: NIMROD Benchmark -/

section NimrodBenchmark

/-- Streamfunction $\psi(x, y) = \cos(\pi x)\cos(\pi y)$ (`main.tex:867`). -/
noncomputable def nimrodPsi (x y : ℝ) : ℝ := Real.cos (Real.pi * x) * Real.cos (Real.pi * y)

/-- Magnetic field $\mathbf{B}(x, y) = \hat{\mathbf{z}} \times \nabla\psi(x, y)$
(`main.tex:867`). -/
noncomputable def nimrodB (x y : ℝ) : Fin 3 → ℝ :=
  ![Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y),
    -Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y), 0]

/-- Analytic NIMROD solution
$u(x, y, t) = \frac{1 - \exp(-2 t \kappa_\perp \pi^2)}{\kappa_\perp} \psi(x, y)$
(`main.tex:870-872`). -/
noncomputable def nimrodExact (κPerp x y t : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * t * κPerp * Real.pi ^ 2)) / κPerp) * nimrodPsi x y

/-- NIMROD source term $F(x, y) = -\nabla^2\psi(x, y) = 2\pi^2\psi(x, y)$ (`main.tex:869`). -/
noncomputable def nimrodSource (x y : ℝ) : ℝ := 2 * Real.pi ^ 2 * nimrodPsi x y

theorem nimrodPsi_def (x y : ℝ) :
    nimrodPsi x y = Real.cos (Real.pi * x) * Real.cos (Real.pi * y) := by rfl

theorem nimrodB_def (x y : ℝ) : nimrodB x y = ![Real.pi * Real.cos (Real.pi * x) *
    Real.sin (Real.pi * y), -Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y), 0] := by
  rfl

theorem nimrodExact_def (κPerp x y t : ℝ) : nimrodExact κPerp x y t =
    ((1 - Real.exp (-2 * t * κPerp * Real.pi ^ 2)) / κPerp) * nimrodPsi x y := by rfl

theorem nimrodSource_def (x y : ℝ) : nimrodSource x y = 2 * Real.pi ^ 2 * nimrodPsi x y := by rfl

@[simp, grind =] theorem nimrodB_zero (x y : ℝ) :
    nimrodB x y 0 = Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) := by
  rw [nimrodB_def]; rfl

@[simp, grind =] theorem nimrodB_one (x y : ℝ) :
    nimrodB x y 1 = -Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y) := by
  rw [nimrodB_def]; rfl

@[simp, grind =] theorem nimrodB_two (x y : ℝ) : nimrodB x y 2 = 0 := by rw [nimrodB_def]; rfl

/-- First $x$-derivative $\partial_x\psi$ of `nimrodPsi`. -/
theorem hasDerivAt_nimrodPsi_x (x y : ℝ) :
    HasDerivAt (fun s ↦ nimrodPsi s y)
      (-Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y)) x := by
  convert (hasDerivAt_lin Real.pi x).cos.mul_const (Real.cos (Real.pi * y)) using 1
  · ext s; simp [nimrodPsi_def]
  · ring

/-- First $y$-derivative $\partial_y\psi$ of `nimrodPsi`. -/
theorem hasDerivAt_nimrodPsi_y (x y : ℝ) :
    HasDerivAt (fun s ↦ nimrodPsi x s)
      (-Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) y := by
  convert (hasDerivAt_lin Real.pi y).cos.const_mul (Real.cos (Real.pi * x)) using 1
  · ext s; simp [nimrodPsi_def]
  · ring

/-- Second $x$-derivative $\partial_{xx}\psi$ of `nimrodPsi`. -/
theorem hasDerivAt_nimrodPsi_xx (x y : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ nimrodPsi z y) s) (-Real.pi ^ 2 * nimrodPsi x y) x := by
  rw [show (fun s ↦ deriv (fun z ↦ nimrodPsi z y) s) =
      fun s ↦ -Real.pi * Real.sin (Real.pi * s) * Real.cos (Real.pi * y)
    from funext fun s ↦ (hasDerivAt_nimrodPsi_x s y).deriv]
  convert ((hasDerivAt_lin Real.pi x).sin.const_mul (-Real.pi)).mul_const
    (Real.cos (Real.pi * y)) using 1
  rw [nimrodPsi_def]; ring

/-- Second $y$-derivative $\partial_{yy}\psi$ of `nimrodPsi`. -/
theorem hasDerivAt_nimrodPsi_yy (x y : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ nimrodPsi x z) s) (-Real.pi ^ 2 * nimrodPsi x y) y := by
  rw [show (fun s ↦ deriv (fun z ↦ nimrodPsi x z) s) =
      fun s ↦ -Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * s)
    from funext fun s ↦ (hasDerivAt_nimrodPsi_y x s).deriv]
  convert (hasDerivAt_lin Real.pi y).sin.const_mul (-Real.pi * Real.cos (Real.pi * x)) using 1
  rw [nimrodPsi_def]; ring

/-- Exact identity $\mathbf{B} = \hat{\mathbf{z}} \times \nabla\psi = (-\partial_y\psi,
\partial_x\psi, 0)$. -/
theorem nimrodB_eq_zCrossGrad (x y : ℝ) :
    nimrodB x y = ![-deriv (fun s ↦ nimrodPsi x s) y, deriv (fun s ↦ nimrodPsi s y) x, 0] := by
  rw [(hasDerivAt_nimrodPsi_y x y).deriv, (hasDerivAt_nimrodPsi_x x y).deriv]
  ext i; fin_cases i <;> simp [nimrodB_zero, nimrodB_one, nimrodB_two]

/-- Divergence-free condition $\partial_x B_0 + \partial_y B_1 = 0$ for `nimrodB`. -/
theorem nimrodB_div_free (x y : ℝ) :
    deriv (fun s ↦ nimrodB s y 0) x + deriv (fun s ↦ nimrodB x s 1) y = 0 := by
  have h0 : HasDerivAt (fun s ↦ nimrodB s y 0)
      (-Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) x := by
    convert ((hasDerivAt_lin Real.pi x).cos.const_mul Real.pi).mul_const
      (Real.sin (Real.pi * y)) using 1
    · ext s; simp [nimrodB_zero, mul_assoc]
    · ring
  have h1 : HasDerivAt (fun s ↦ nimrodB x s 1)
      (Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) y := by
    convert (hasDerivAt_lin Real.pi y).cos.const_mul (-Real.pi * Real.sin (Real.pi * x)) using 1
    · ext s; simp [nimrodB_one]
    · ring
  rw [h0.deriv, h1.deriv]; ring

/-- Field lines of `nimrodB` lie on level contours of `nimrodPsi`:
$B_0 \partial_x\psi + B_1 \partial_y\psi = 0$. -/
theorem nimrodB_dot_grad_nimrodPsi (x y : ℝ) :
    nimrodB x y 0 * deriv (fun s ↦ nimrodPsi s y) x +
      nimrodB x y 1 * deriv (fun s ↦ nimrodPsi x s) y = 0 := by
  rw [(hasDerivAt_nimrodPsi_x x y).deriv, (hasDerivAt_nimrodPsi_y x y).deriv,
    nimrodB_zero, nimrodB_one]; ring

/-- Negative Laplacian identity $-\nabla^2\psi = 2\pi^2\psi$ matching `nimrodSource`. -/
theorem nimrodPsi_neg_laplacian (x y : ℝ) :
    -(deriv (fun s ↦ deriv (fun z ↦ nimrodPsi z y) s) x +
      deriv (fun s ↦ deriv (fun z ↦ nimrodPsi x z) s) y) = 2 * Real.pi ^ 2 * nimrodPsi x y := by
  rw [(hasDerivAt_nimrodPsi_xx x y).deriv, (hasDerivAt_nimrodPsi_yy x y).deriv]; ring

@[simp, grind =] theorem nimrodExact_initial (κPerp x y : ℝ) : nimrodExact κPerp x y 0 = 0 := by
  simp [nimrodExact_def]

/-- Homogeneous Dirichlet boundary condition for `nimrodExact` on $[-1/2, 1/2]^2$. -/
theorem nimrodExact_dirichlet_bc (κPerp x y t : ℝ) :
    nimrodExact κPerp (-(1 / 2)) y t = 0 ∧ nimrodExact κPerp (1 / 2) y t = 0 ∧
      nimrodExact κPerp x (-(1 / 2)) t = 0 ∧ nimrodExact κPerp x (1 / 2) t = 0 := by
  have h1 : Real.cos (Real.pi * -(1 / 2 : ℝ)) = 0 := by
    rw [show Real.pi * -(1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have h2 : Real.cos (Real.pi * (1 / 2 : ℝ)) = 0 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  simp only [nimrodExact_def, nimrodPsi_def, h1, h2, mul_zero, zero_mul, and_self]

private lemma deriv_nimrodExact_x (κPerp x y t : ℝ) :
    deriv (fun s ↦ nimrodExact κPerp s y t) x =
      ((1 - Real.exp (-2 * t * κPerp * Real.pi ^ 2)) / κPerp) *
        deriv (fun s ↦ nimrodPsi s y) x := by
  have hx' := hasDerivAt_nimrodPsi_x x y; rw [← hx'.deriv] at hx'
  simpa only [nimrodExact_def] using
    (hx'.const_mul ((1 - Real.exp (-2 * t * κPerp * Real.pi ^ 2)) / κPerp)).deriv

private lemma deriv_nimrodExact_y (κPerp x y t : ℝ) :
    deriv (fun s ↦ nimrodExact κPerp x s t) y =
      ((1 - Real.exp (-2 * t * κPerp * Real.pi ^ 2)) / κPerp) *
        deriv (fun s ↦ nimrodPsi x s) y := by
  have hy' := hasDerivAt_nimrodPsi_y x y; rw [← hy'.deriv] at hy'
  simpa only [nimrodExact_def] using
    (hy'.const_mul ((1 - Real.exp (-2 * t * κPerp * Real.pi ^ 2)) / κPerp)).deriv

/-- Parallel projection of $\nabla u$ vanishes identically along `nimrodB`:
`gradParallel (nimrodB x y) ![∂_x u, ∂_y u, 0] = 0`. -/
theorem nimrodExact_gradParallel_eq_zero (κPerp x y t : ℝ) :
    gradParallel (nimrodB x y)
      ![deriv (fun s ↦ nimrodExact κPerp s y t) x,
        deriv (fun s ↦ nimrodExact κPerp x s t) y, 0] = 0 := by
  have hdot : nimrodB x y ⬝ᵥ ![deriv (fun s ↦ nimrodExact κPerp s y t) x,
      deriv (fun s ↦ nimrodExact κPerp x s t) y, 0] = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, deriv_nimrodExact_x, deriv_nimrodExact_y, mul_zero, add_zero]
    rw [← mul_zero ((1 - Real.exp (-2 * t * κPerp * Real.pi ^ 2)) / κPerp),
      ← nimrodB_dot_grad_nimrodPsi x y]; ring
  rw [gradParallel_def, hdot, zero_div, zero_smul]

/-- Non-triviality check: `nimrodB 0 (1 / 2) ≠ 0`. -/
theorem nimrodB_nontrivial : nimrodB 0 (1 / 2) ≠ 0 := fun h ↦ by
  have h0 := congr_fun h 0
  rw [nimrodB_zero, mul_zero, Real.cos_zero, mul_one,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one] at h0
  exact Real.pi_ne_zero h0

/-- For $\kappa_\perp \ne 0$, `nimrodExact` solves
$\partial_t u = \kappa_\perp (\partial_{xx} u + \partial_{yy} u) + F$ (`nimrodSource`). -/
theorem nimrodExact_solves_pde {κPerp : ℝ} (hκ : κPerp ≠ 0) (x y t : ℝ) :
    deriv (fun s ↦ nimrodExact κPerp x y s) t =
      κPerp * (deriv (fun s ↦ deriv (fun z ↦ nimrodExact κPerp z y t) s) x +
        deriv (fun s ↦ deriv (fun z ↦ nimrodExact κPerp x z t) s) y) +
        nimrodSource x y := by
  let c : ℝ := (1 - Real.exp (-2 * t * κPerp * Real.pi ^ 2)) / κPerp
  have hlin : HasDerivAt (fun s ↦ -2 * s * κPerp * Real.pi ^ 2) (-2 * κPerp * Real.pi ^ 2) t := by
    simpa [mul_assoc] using (((hasDerivAt_id t).const_mul (-2 : ℝ)).mul_const κPerp).mul_const
      (Real.pi ^ 2)
  have ht : HasDerivAt (fun s ↦ nimrodExact κPerp x y s)
      (2 * Real.pi ^ 2 * Real.exp (-2 * t * κPerp * Real.pi ^ 2) * nimrodPsi x y) t := by
    convert (((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).div_const κPerp).mul_const
      (nimrodPsi x y) using 1
    · ext s; simp [nimrodExact_def]
    · field_simp [hκ]; ring
  have hxx : deriv (fun s ↦ deriv (fun z ↦ nimrodExact κPerp z y t) s) x =
      c * (-Real.pi ^ 2 * nimrodPsi x y) := by
    rw [show (fun s ↦ deriv (fun z ↦ nimrodExact κPerp z y t) s) =
      fun s ↦ c * deriv (fun z ↦ nimrodPsi z y) s from funext fun s ↦ deriv_nimrodExact_x _ _ _ _]
    exact ((hasDerivAt_nimrodPsi_xx x y).const_mul c).deriv
  have hyy : deriv (fun s ↦ deriv (fun z ↦ nimrodExact κPerp x z t) s) y =
      c * (-Real.pi ^ 2 * nimrodPsi x y) := by
    rw [show (fun s ↦ deriv (fun z ↦ nimrodExact κPerp x z t) s) =
      fun s ↦ c * deriv (fun z ↦ nimrodPsi x z) s from funext fun s ↦ deriv_nimrodExact_y _ _ _ _]
    exact ((hasDerivAt_nimrodPsi_yy x y).const_mul c).deriv
  rw [ht.deriv, hxx, hyy, nimrodSource_def]; dsimp only [c]; field_simp [hκ]; ring

/-- Asymptotic limit as $\kappa_\perp \to 0$ (`main.tex:870-872, 1100-1102`):
$\lim_{\kappa_\perp \to 0} u(x, y, t) = 2\pi^2 t \psi(x, y)$. -/
theorem tendsto_nimrodExact_zero (x y t : ℝ) :
    Filter.Tendsto (fun κ ↦ nimrodExact κ x y t) (𝓝[≠] 0)
      (𝓝 (2 * Real.pi ^ 2 * t * nimrodPsi x y)) := by
  let g : ℝ → ℝ := fun κ ↦ 1 - Real.exp (-2 * t * κ * Real.pi ^ 2)
  have hlin : HasDerivAt (fun κ ↦ -2 * t * κ * Real.pi ^ 2) (-2 * t * Real.pi ^ 2) 0 := by
    simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * t)).mul_const (Real.pi ^ 2)
  have hg : HasDerivAt g (2 * Real.pi ^ 2 * t) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hlin.exp using 1; simp; ring
  have hquot : Filter.Tendsto (fun κ ↦ g κ / κ) (𝓝[≠] 0) (𝓝 (2 * Real.pi ^ 2 * t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg).congr fun κ ↦ by simp [g, slope_def_field, div_eq_inv_mul]
  simpa [nimrodExact_def, g] using hquot.mul_const (nimrodPsi x y)

/-- At $t_f = (2\pi^2)^{-1}$, the $\kappa_\perp \to 0$ limit equals $\psi(x, y)$
(`main.tex:870-872, 1100-1102`). -/
theorem tendsto_nimrodExact_zero_at_tf (x y : ℝ) :
    Filter.Tendsto (fun κ ↦ nimrodExact κ x y (2 * Real.pi ^ 2)⁻¹) (𝓝[≠] 0)
      (𝓝 (nimrodPsi x y)) := by
  have h := tendsto_nimrodExact_zero x y (2 * Real.pi ^ 2)⁻¹
  have hpi : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  rwa [mul_inv_cancel₀ hpi, one_mul] at h

end NimrodBenchmark

/-! ### Appendix B: Conjugate Gradient in the H-Norm (`main.tex:1667-1698`) -/

section HNormCG

/-- Stage-1 implicit perpendicular solve matrix $\mathbf{I} - \Delta t \mathbf{P}_\perp$
(`main.tex:648, 1685`). -/
def cgSystemMat {ι : Type*} [DecidableEq ι] (Pperp : Matrix ι ι ℝ) (dt : ℝ) : Matrix ι ι ℝ :=
  (1 : Matrix ι ι ℝ) - dt • Pperp

theorem cgSystemMat_def {ι : Type*} [DecidableEq ι] (Pperp : Matrix ι ι ℝ) (dt : ℝ) :
    cgSystemMat Pperp dt = (1 : Matrix ι ι ℝ) - dt • Pperp := by rfl

section FintypeCG
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Action of `cgSystemMat` on a vector: $(I - \Delta t P_\perp) v = v - \Delta t (P_\perp v)$. -/
theorem cgSystemMat_mulVec (Pperp : Matrix ι ι ℝ) (dt : ℝ) (v : ι → ℝ) :
    cgSystemMat Pperp dt *ᵥ v = v - dt • (Pperp *ᵥ v) := by
  rw [cgSystemMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Similarity-preconditioned symmetric system matrix
$\mathbf{H}^{1/2} (I - \Delta t \mathbf{P}_\perp) \mathbf{H}^{-1/2}$. -/
noncomputable def cgPrecondMat (H Pperp : Matrix ι ι ℝ) (dt : ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt H * cgSystemMat Pperp dt * (CFC.sqrt H)⁻¹

theorem cgPrecondMat_def (H Pperp : Matrix ι ι ℝ) (dt : ℝ) :
    cgPrecondMat H Pperp dt = CFC.sqrt H * cgSystemMat Pperp dt * (CFC.sqrt H)⁻¹ := by rfl

/-- $\mathbf{H}$-norm Conjugate Gradient iterate $x_k = \mathbf{H}^{-1/2}\tilde{x}_k$ lifted
from `Matrix.cgIterate` for `cgPrecondMat H Pperp dt`. -/
noncomputable def cgIterateH (H Pperp : Matrix ι ι ℝ) (dt : ℝ) (b x₀ : ι → ℝ) (k : ℕ) :
    ι → ℝ :=
  (CFC.sqrt H)⁻¹ *ᵥ ((cgPrecondMat H Pperp dt).cgIterate (WithLp.toLp 2 (CFC.sqrt H *ᵥ b))
    (WithLp.toLp 2 (CFC.sqrt H *ᵥ x₀)) k).ofLp

theorem cgIterateH_def (H Pperp : Matrix ι ι ℝ) (dt : ℝ) (b x₀ : ι → ℝ) (k : ℕ) :
    cgIterateH H Pperp dt b x₀ k = (CFC.sqrt H)⁻¹ *ᵥ
      ((cgPrecondMat H Pperp dt).cgIterate (WithLp.toLp 2 (CFC.sqrt H *ᵥ b))
        (WithLp.toLp 2 (CFC.sqrt H *ᵥ x₀)) k).ofLp := by rfl

private lemma isUnit_cfcSqrt {H : Matrix ι ι ℝ} (hH : H.PosDef) : IsUnit (CFC.sqrt H) := by
  have hdet : (CFC.sqrt H).det ≠ 0 := by
    rw [hH.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hH.posSemidef.det_nonneg]
    exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hH.det_pos).ne'
  exact (CFC.sqrt H).isUnit_iff_isUnit_det.mpr hdet.isUnit

private lemma cfcSqrt_inv_mul {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 :=
  Matrix.nonsing_inv_mul _ ((CFC.sqrt H).isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt hH))

private lemma cfcSqrt_mul_inv {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((CFC.sqrt H).isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt hH))

/-- $\mathbf{H} (I - \Delta t \mathbf{P}_\perp) = \mathbf{H} + \Delta t (-\mathbf{H}
\mathbf{P}_\perp)$ is symmetric positive definite when $\mathbf{H} > 0$,
$-\mathbf{H}\mathbf{P}_\perp \ge 0$, and $\Delta t \ge 0$. -/
theorem H_mul_cgSystemMat_posDef {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) :
    (H * cgSystemMat Pperp dt).PosDef := by
  rw [show H * cgSystemMat Pperp dt = H + dt • (-(H * Pperp)) by
    rw [cgSystemMat_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      sub_eq_add_neg, ← smul_neg]]
  exact hH.add_posSemidef (hA.smul hdt)

/-- Symmetric similarity representation
`cgPrecondMat H Pperp dt = H⁻¹/² * (H * cgSystemMat Pperp dt) * H⁻¹/²`. -/
theorem cgPrecondMat_eq_symm {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef) (dt : ℝ) :
    cgPrecondMat H Pperp dt = (CFC.sqrt H)⁻¹ * (H * cgSystemMat Pperp dt) * (CFC.sqrt H)⁻¹ := by
  have hnonneg : 0 ≤ H := hH.posSemidef.nonneg
  have hsq : CFC.sqrt H * CFC.sqrt H = H := by rw [← sq, CFC.sq_sqrt H]
  rw [cgPrecondMat_def]
  calc CFC.sqrt H * cgSystemMat Pperp dt * (CFC.sqrt H)⁻¹
      = ((CFC.sqrt H)⁻¹ * CFC.sqrt H) * CFC.sqrt H * cgSystemMat Pperp dt * (CFC.sqrt H)⁻¹ := by
          rw [cfcSqrt_inv_mul hH, Matrix.one_mul]
    _ = (CFC.sqrt H)⁻¹ * (CFC.sqrt H * CFC.sqrt H * cgSystemMat Pperp dt) * (CFC.sqrt H)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt H)⁻¹ * (H * cgSystemMat Pperp dt) * (CFC.sqrt H)⁻¹ := by rw [hsq]

/-- The similarity-transformed operator `cgPrecondMat H Pperp dt` is positive definite. -/
theorem cgPrecondMat_posDef {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) :
    (cgPrecondMat H Pperp dt).PosDef := by
  rw [cgPrecondMat_eq_symm hH dt]
  have hSt : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg H).1.eq
  have hconj : ((CFC.sqrt H)⁻¹)ᴴ = (CFC.sqrt H)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hSt]
  have hinj : Function.Injective (CFC.sqrt H)⁻¹.mulVec := fun u v huv ↦ by
    have h := congr_arg (fun w ↦ CFC.sqrt H *ᵥ w) huv
    simpa [Matrix.mulVec_mulVec, cfcSqrt_mul_inv hH, Matrix.one_mulVec] using h
  have hpos := (H_mul_cgSystemMat_posDef hH hA hdt).conjTranspose_mul_mul_same hinj
  rwa [hconj] at hpos

/-- Exact energy-norm equivalence between `cgPrecondMat H Pperp dt` and
`normH (H * cgSystemMat Pperp dt)`. -/
theorem energyNorm_cgPrecondMat {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef) (dt : ℝ) (v : ι → ℝ) :
    (cgPrecondMat H Pperp dt).energyNorm (WithLp.toLp 2 (CFC.sqrt H *ᵥ v)) =
      normH (H * cgSystemMat Pperp dt) v := by
  let S := CFC.sqrt H; let M := cgSystemMat Pperp dt
  have hnonneg : 0 ≤ H := hH.posSemidef.nonneg
  have hsq : S * S = H := by rw [← sq, CFC.sq_sqrt H]
  have hSt : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg H).1.eq
  have hmul : cgPrecondMat H Pperp dt *ᵥ (S *ᵥ v) = S *ᵥ (M *ᵥ v) := by
    rw [cgPrecondMat_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cfcSqrt_inv_mul hH, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  have hdot : (S *ᵥ v) ⬝ᵥ (S *ᵥ (M *ᵥ v)) = v ⬝ᵥ ((H * M) *ᵥ v) := by
    rw [← Matrix.vecMul_transpose S v, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hSt, hsq, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.energyNorm_def, normH_def, Matrix.energyNorm_def, RCLike.re_to_real,
    RCLike.re_to_real, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    hmul, hdot]

@[simp, grind =]
theorem cgIterateH_zero {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef) (dt : ℝ) (b x₀ : ι → ℝ) :
    cgIterateH H Pperp dt b x₀ 0 = x₀ := by
  simp [cgIterateH_def, Matrix.mulVec_mulVec, cfcSqrt_inv_mul hH, Matrix.one_mulVec]

private lemma cfcSqrt_mulVec_cgIterateH {H : Matrix ι ι ℝ} (hH : H.PosDef) (Pperp : Matrix ι ι ℝ)
    (dt : ℝ) (b x₀ : ι → ℝ) (k : ℕ) :
    CFC.sqrt H *ᵥ cgIterateH H Pperp dt b x₀ k =
      ((cgPrecondMat H Pperp dt).cgIterate (WithLp.toLp 2 (CFC.sqrt H *ᵥ b))
        (WithLp.toLp 2 (CFC.sqrt H *ᵥ x₀)) k).ofLp := by
  rw [cgIterateH_def, Matrix.mulVec_mulVec, cfcSqrt_mul_inv hH, Matrix.one_mulVec]

private lemma isUnit_cgSystemMat {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsUnit (cgSystemMat Pperp dt) := by
  have hHMdet := (H * cgSystemMat Pperp dt).isUnit_iff_isUnit_det.mp
    (H_mul_cgSystemMat_posDef hH hA hdt).isUnit
  rw [Matrix.det_mul] at hHMdet
  exact (cgSystemMat Pperp dt).isUnit_iff_isUnit_det.mpr (isUnit_of_mul_isUnit_right hHMdet)

private lemma cgPrecondMat_inv_toEuclideanLin_mulVec {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) (b : ι → ℝ) :
    (cgPrecondMat H Pperp dt)⁻¹.toEuclideanLin (WithLp.toLp 2 (CFC.sqrt H *ᵥ b)) =
      WithLp.toLp 2 (CFC.sqrt H *ᵥ ((cgSystemMat Pperp dt)⁻¹ *ᵥ b)) := by
  let A := cgPrecondMat H Pperp dt; let M := cgSystemMat Pperp dt; let S := CFC.sqrt H
  have hMdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (isUnit_cgSystemMat hH hA hdt)
  have hAdet : IsUnit A.det :=
    A.isUnit_iff_isUnit_det.mp (cgPrecondMat_posDef hH hA hdt).isUnit
  have hM_mul : A *ᵥ (S *ᵥ (M⁻¹ *ᵥ b)) = S *ᵥ b := by
    rw [show A = S * M * S⁻¹ from rfl, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cfcSqrt_inv_mul hH, Matrix.mul_one,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hMdet, Matrix.mul_one]
  have hA_inv : S *ᵥ (M⁻¹ *ᵥ b) = A⁻¹ *ᵥ (S *ᵥ b) := by
    have h := congr_arg (fun w ↦ A⁻¹ *ᵥ w) hM_mul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec] at h
  apply WithLp.ofLp_injective 2
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hA_inv.symm

/-- Finite termination in at most `|ι|` iterations (`Fintype.card ι ≤ k`):
`cgSystemMat Pperp dt *ᵥ cgIterateH H Pperp dt b x₀ k = b`. -/
theorem cgIterateH_eq_solve_of_card_le {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) (b x₀ : ι → ℝ) {k : ℕ}
    (hk : Fintype.card ι ≤ k) :
    cgSystemMat Pperp dt *ᵥ cgIterateH H Pperp dt b x₀ k = b := by
  have hof := congr_arg (WithLp.ofLp (p := 2)) (Matrix.cgIterate_eq_of_card_le
    (cgPrecondMat_posDef hH hA hdt) (WithLp.toLp 2 (CFC.sqrt H *ᵥ b))
    (WithLp.toLp 2 (CFC.sqrt H *ᵥ x₀)) hk)
  rw [← cfcSqrt_mulVec_cgIterateH hH, cgPrecondMat_inv_toEuclideanLin_mulVec hH hA hdt] at hof
  have hcancel := congr_arg (fun w ↦ (CFC.sqrt H)⁻¹ *ᵥ w) hof
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cfcSqrt_inv_mul hH,
    Matrix.one_mulVec, Matrix.one_mulVec] at hcancel
  have hMdet : IsUnit (cgSystemMat Pperp dt).det :=
    (cgSystemMat Pperp dt).isUnit_iff_isUnit_det.mp (isUnit_cgSystemMat hH hA hdt)
  have hmul := congr_arg (fun w ↦ cgSystemMat Pperp dt *ᵥ w) hcancel
  rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mulVec] at hmul

private lemma cgIterateH_err_toLp {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) (b x₀ : ι → ℝ) (k : ℕ) :
    (cgPrecondMat H Pperp dt).cgIterate (WithLp.toLp 2 (CFC.sqrt H *ᵥ b))
        (WithLp.toLp 2 (CFC.sqrt H *ᵥ x₀)) k -
      (cgPrecondMat H Pperp dt)⁻¹.toEuclideanLin (WithLp.toLp 2 (CFC.sqrt H *ᵥ b)) =
      WithLp.toLp 2
        (CFC.sqrt H *ᵥ (cgIterateH H Pperp dt b x₀ k - (cgSystemMat Pperp dt)⁻¹ *ᵥ b)) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, ← cfcSqrt_mulVec_cgIterateH hH,
    cgPrecondMat_inv_toEuclideanLin_mulVec hH hA hdt, Matrix.mulVec_sub]

private lemma cgInit_err_toLp {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) (b x₀ : ι → ℝ) :
    WithLp.toLp 2 (CFC.sqrt H *ᵥ x₀) -
      (cgPrecondMat H Pperp dt)⁻¹.toEuclideanLin (WithLp.toLp 2 (CFC.sqrt H *ᵥ b)) =
      WithLp.toLp 2 (CFC.sqrt H *ᵥ (x₀ - (cgSystemMat Pperp dt)⁻¹ *ᵥ b)) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, cgPrecondMat_inv_toEuclideanLin_mulVec hH hA hdt, Matrix.mulVec_sub]

/-- Chebyshev convergence bound in `normH (H * cgSystemMat Pperp dt)` for `cgIterateH`. -/
theorem normH_cgIterateH_sub_le_chebyshev {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L)
    (heig : ∀ i : ι,
      Matrix.IsHermitian.eigenvalues (cgPrecondMat_posDef hH hA hdt).isHermitian i ∈
        Set.Icc μ L)
    (b x₀ : ι → ℝ) (k : ℕ) :
    let x_star := (cgSystemMat Pperp dt)⁻¹ *ᵥ b; let κ := L / μ
    normH (H * cgSystemMat Pperp dt) (cgIterateH H Pperp dt b x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k *
        normH (H * cgSystemMat Pperp dt) (x₀ - x_star) := by
  have hcheb := Matrix.energyNorm_cgIterate_sub_le_chebyshev (cgPrecondMat_posDef hH hA hdt)
    hμ hμL heig (WithLp.toLp 2 (CFC.sqrt H *ᵥ b)) (WithLp.toLp 2 (CFC.sqrt H *ᵥ x₀)) k
  dsimp only at hcheb ⊢
  rwa [cgIterateH_err_toLp hH hA hdt, cgInit_err_toLp hH hA hdt,
    energyNorm_cgPrecondMat hH dt, energyNorm_cgPrecondMat hH dt] at hcheb

/-- Condition-number convergence bound in `normH (H * cgSystemMat Pperp dt)` for `cgIterateH`. -/
theorem normH_cgIterateH_sub_le_l2CondNumber [Nonempty ι] {H Pperp : Matrix ι ι ℝ}
    (hH : H.PosDef) (hA : (-(H * Pperp)).PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt)
    (b x₀ : ι → ℝ) (k : ℕ) :
    let x_star := (cgSystemMat Pperp dt)⁻¹ *ᵥ b
    let κ := (cgPrecondMat H Pperp dt).l2CondNumber
    normH (H * cgSystemMat Pperp dt) (cgIterateH H Pperp dt b x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k *
        normH (H * cgSystemMat Pperp dt) (x₀ - x_star) := by
  have hcond := Matrix.energyNorm_cgIterate_sub_le_l2CondNumber (cgPrecondMat_posDef hH hA hdt)
    (WithLp.toLp 2 (CFC.sqrt H *ᵥ b)) (WithLp.toLp 2 (CFC.sqrt H *ᵥ x₀)) k
  dsimp only at hcond ⊢
  rwa [cgIterateH_err_toLp hH hA hdt, cgInit_err_toLp hH hA hdt,
    energyNorm_cgPrecondMat hH dt, energyNorm_cgPrecondMat hH dt] at hcond

end FintypeCG

section AlgCG
variable {ι : Type*} [Fintype ι]

private lemma symm_HM_dotProduct {H M : Matrix ι ι ℝ} (hH : H.PosDef) (hHM : (H * M).PosDef)
    (u v : ι → ℝ) : (M *ᵥ u) ⬝ᵥ (H *ᵥ v) = u ⬝ᵥ (H *ᵥ (M *ᵥ v)) := by
  have hH_sym : Hᵀ = H := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have hHM_sym : (H * M)ᵀ = H * M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hHM.isHermitian.eq
  have hMT_H : Mᵀ * H = H * M := by
    conv_lhs => rw [← hH_sym]
    rw [← Matrix.transpose_mul, hHM_sym]
  rw [← Matrix.vecMul_transpose M u, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hMT_H,
    ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]

/-- Residual recurrence for `alg:cg`:
`M *ᵥ (u_k + α • d_k) - b = (M *ᵥ u_k - b) + α • (M *ᵥ d_k)`. -/
theorem algCG_residual_update (M : Matrix ι ι ℝ) (b u_k d_k : ι → ℝ) (α : ℝ) :
    M *ᵥ (u_k + α • d_k) - b = (M *ᵥ u_k - b) + α • (M *ᵥ d_k) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]; abel

/-- Repaired single-step $\mathbf{H}$-orthogonality of `alg:cg`: $r_{\mathrm{next}}^T H d_k = 0$. -/
theorem algCG_orthog_step {H M : Matrix ι ι ℝ} (hH : H.PosDef) (hHM : (H * M).PosDef)
    (r_k d_k : ι → ℝ) (hd : d_k ≠ 0) :
    let α := -(r_k ⬝ᵥ (H *ᵥ d_k)) / (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)))
    let r_next := r_k + α • (M *ᵥ d_k)
    r_next ⬝ᵥ (H *ᵥ d_k) = 0 := by
  intro α r_next
  have hden : d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)) ≠ 0 := by
    rw [Matrix.mulVec_mulVec]; exact (hHM.dotProduct_mulVec_pos hd).ne'
  rw [show r_next = r_k + α • (M *ᵥ d_k) from rfl, add_dotProduct, smul_dotProduct,
    smul_eq_mul, symm_HM_dotProduct hH hHM d_k d_k]
  dsimp only [α]; field_simp [hden]; ring

/-- Repaired single-step $(\mathbf{H}\mathbf{M})$-conjugacy of `alg:cg`:
$d_{\mathrm{next}}^T H M d_k = 0$. -/
theorem algCG_conjugate_step {H M : Matrix ι ι ℝ} (hHM : (H * M).PosDef)
    (r_next d_k : ι → ℝ) (hd : d_k ≠ 0) :
    let β := (r_next ⬝ᵥ (H *ᵥ (M *ᵥ d_k))) / (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)))
    let d_next := -r_next + β • d_k
    d_next ⬝ᵥ (H *ᵥ (M *ᵥ d_k)) = 0 := by
  intro β d_next
  have hden : d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)) ≠ 0 := by
    rw [Matrix.mulVec_mulVec]; exact (hHM.dotProduct_mulVec_pos hd).ne'
  rw [show d_next = -r_next + β • d_k from rfl, add_dotProduct, neg_dotProduct, smul_dotProduct,
    smul_eq_mul]
  dsimp only [β]; field_simp [hden]; ring

/-- Equivalence between $(r_{\mathrm{next}}^T H M d_k) / (d_k^T H M d_k)$ and
$(r_{\mathrm{next}}^T H r_{\mathrm{next}}) / (r_k^T H r_k)$ along an exact CG step. -/
theorem algCG_beta_eq_ratio {H M : Matrix ι ι ℝ} (hH : H.PosDef) (hHM : (H * M).PosDef)
    {r_k d_k : ι → ℝ} (hrk : r_k ≠ 0) (hd : d_k ≠ 0)
    (hrd : r_k ⬝ᵥ (H *ᵥ d_k) = -(r_k ⬝ᵥ (H *ᵥ r_k)))
    (horth :
      let α := -(r_k ⬝ᵥ (H *ᵥ d_k)) / (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)))
      let r_next := r_k + α • (M *ᵥ d_k)
      r_next ⬝ᵥ (H *ᵥ r_k) = 0) :
    let α := -(r_k ⬝ᵥ (H *ᵥ d_k)) / (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)))
    let r_next := r_k + α • (M *ᵥ d_k)
    (r_next ⬝ᵥ (H *ᵥ (M *ᵥ d_k))) / (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k))) =
      (r_next ⬝ᵥ (H *ᵥ r_next)) / (r_k ⬝ᵥ (H *ᵥ r_k)) := by
  intro α r_next
  have hd_pos : 0 < d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)) := by
    rw [Matrix.mulVec_mulVec]; exact hHM.dotProduct_mulVec_pos hd
  have hα : α = (r_k ⬝ᵥ (H *ᵥ r_k)) / (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k))) := by
    dsimp only [α]; rw [hrd, neg_neg]
  have hα_ne : α ≠ 0 := by
    rw [hα]; exact (div_pos (hH.dotProduct_mulVec_pos hrk) hd_pos).ne'
  have hMd : α * (r_next ⬝ᵥ (H *ᵥ (M *ᵥ d_k))) = r_next ⬝ᵥ (H *ᵥ r_next) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul,
      show α • (M *ᵥ d_k) = r_next - r_k by dsimp only [r_next]; abel,
      Matrix.mulVec_sub, dotProduct_sub, horth, sub_zero]
  have hdenom : α * (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k))) = r_k ⬝ᵥ (H *ᵥ r_k) := by
    rw [hα, div_mul_cancel₀ _ hd_pos.ne']
  rw [← hMd, ← hdenom, mul_div_mul_left _ _ hα_ne]

/-- Full single-step `alg:cg` invariant update from `d_k = -r_k + β_prev • d_prev` when
`r_k ⊥_H d_prev` and `d_k ⊥_{HM} d_prev`. -/
theorem algCG_step_invariants {H M : Matrix ι ι ℝ} (hH : H.PosDef) (hHM : (H * M).PosDef)
    {r_k d_k d_prev : ι → ℝ} (hrk : r_k ≠ 0) (hd : d_k ≠ 0) (β_prev : ℝ)
    (hd_rec : d_k = -r_k + β_prev • d_prev) (hr_prev : r_k ⬝ᵥ (H *ᵥ d_prev) = 0)
    (hd_prev : d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_prev)) = 0) :
    let α := -(r_k ⬝ᵥ (H *ᵥ d_k)) / (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)))
    let r_next := r_k + α • (M *ᵥ d_k)
    let β := (r_next ⬝ᵥ (H *ᵥ (M *ᵥ d_k))) / (d_k ⬝ᵥ (H *ᵥ (M *ᵥ d_k)))
    let d_next := -r_next + β • d_k
    r_k ⬝ᵥ (H *ᵥ d_k) = -(r_k ⬝ᵥ (H *ᵥ r_k)) ∧
      r_next ⬝ᵥ (H *ᵥ d_k) = 0 ∧ r_next ⬝ᵥ (H *ᵥ r_k) = 0 ∧
      r_next ⬝ᵥ (H *ᵥ d_prev) = 0 ∧
      β = (r_next ⬝ᵥ (H *ᵥ r_next)) / (r_k ⬝ᵥ (H *ᵥ r_k)) ∧
      d_next ⬝ᵥ (H *ᵥ (M *ᵥ d_k)) = 0 := by
  intro α r_next β d_next
  have hrd : r_k ⬝ᵥ (H *ᵥ d_k) = -(r_k ⬝ᵥ (H *ᵥ r_k)) := by
    rw [hd_rec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, hr_prev, mul_zero, add_zero]
  have horth_d := algCG_orthog_step hH hHM r_k d_k hd
  have horth_prev : r_next ⬝ᵥ (H *ᵥ d_prev) = 0 := by
    dsimp only [r_next]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hr_prev,
      symm_HM_dotProduct hH hHM d_k d_prev, hd_prev, mul_zero, add_zero]
  have horth_r : r_next ⬝ᵥ (H *ᵥ r_k) = 0 := by
    rw [show r_k = -d_k + β_prev • d_prev by rw [hd_rec]; abel, Matrix.mulVec_add,
      Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, horth_d, horth_prev, neg_zero, mul_zero, add_zero]
  exact ⟨hrd, horth_d, horth_r, horth_prev, algCG_beta_eq_ratio hH hHM hrk hd hrd horth_r,
    algCG_conjugate_step hHM r_next d_k hd⟩

end AlgCG

/-- Non-vacuity witness showing a non-symmetric `Pperp` (`Pperpᵀ ≠ Pperp`) satisfying `H.PosDef`
and `(-(H * Pperp)).PosSemidef`, yielding SPD `(H * cgSystemMat Pperp 1)` and
`cgPrecondMat H Pperp 1`. -/
theorem exists_nonSymmetric_H_posSemidef_cg_witness :
    ∃ (H Pperp : Matrix (Fin 2) (Fin 2) ℝ),
      H.PosDef ∧ (-(H * Pperp)).PosSemidef ∧ Pperpᵀ ≠ Pperp ∧
        (H * cgSystemMat Pperp 1).PosDef ∧ (cgPrecondMat H Pperp 1).PosDef := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Pperp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 1 / 2 else -1)
  have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_sym : (-(H * Pperp)).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Pperp, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : (-(H * Pperp)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA_sym, fun x ↦ ?_⟩
    have hval : star x ⬝ᵥ (-(H * Pperp) *ᵥ x) = (x 0 - x 1) ^ 2 + x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.mul_apply,
        Fin.sum_univ_two, H, Pperp, Matrix.diagonal_apply]; norm_num; ring
    rw [hval]; positivity
  have hP_nsym : Pperpᵀ ≠ Pperp := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; simp [Pperp] at h01
  exact ⟨H, Pperp, hH, hA, hP_nsym,
    H_mul_cgSystemMat_posDef hH hA zero_le_one, cgPrecondMat_posDef hH hA zero_le_one⟩

end HNormCG

end Papers.arxiv_2306_00423
