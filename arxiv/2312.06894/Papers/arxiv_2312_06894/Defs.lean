module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Arsenović, Jelena Gajić,
   "Schwarz-Pick Lemma for $(\alpha, \beta)$-Harmonic Functions in the Unit Disc",
   arXiv:2312.06894, https://arxiv.org/abs/2312.06894. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Core Definitions for $(\alpha, \beta)$-Harmonic Functions and Poisson Integrals

This module defines the $(\alpha, \beta)$-Laplacian `L_{\alpha,\beta}`, the space
`h_{\alpha,\beta}(\mathbb{D})` (including $\alpha$-harmonic and $T_\alpha$-harmonic functions),
the fundamental kernel `u_{\alpha,\beta}`, normalizing constant `c_{\alpha,\beta}`, Poisson kernel
`P_{\alpha,\beta}`, Poisson integral `P_{\alpha,\beta}[f]`, Hardy spaces
`h^p_{\alpha,\beta}(\mathbb{D})`, the origin functional `I(\varphi)`, and mixed iterated
Wirtinger derivatives, together with complete unfolding APIs, vector-space closure, conjugation
symmetry, real-positivity of `P_{t,t}`, and non-vacuity witnesses.

## Main declarations

* `alphaBetaLaplacian`, `IsAlphaBetaHarmonic`, `IsAlphaHarmonic`, `IsTAlphaHarmonic`:
  the second-order elliptic operator `L_{\alpha,\beta}` on the unit disc `Complex.openUnitDisk`,
  relation to the Euclidean Laplacian at `(0, 0)`, and vector-space closure.
* `IsAdmissibleParams`, `alphaBetaKernel`, `alphaBetaNormConst`, `alphaBetaPoissonKernel`,
  `alphaBetaPoissonIntegral`: kernel, normalizing constant, Poisson extension, and positivity for
  real diagonal parameters `α = β > -1/2`.
* `alphaBetaHardyNorm`, `IsInAlphaBetaHardySpace`, `alphaBetaOriginFunc`, `mixedWirtingerDeriv`:
  `h^p_{\alpha,\beta}(\mathbb{D})` norm and membership, origin functional `I(\varphi)`, and mixed
  iterated Wirtinger derivatives `\partial^k \overline{\partial}^l`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.06894`):
* Section 1 (`main.tex:106-134`): `alphaBetaLaplacian`, `IsAlphaBetaHarmonic`,
  `IsAlphaHarmonic`, `IsTAlphaHarmonic`, `isAlphaBetaHarmonic_zero_zero_iff_harmonicOnNhd`.
* Section 2 (`main.tex:175-228`, `311-321`, `354-363`): `IsAdmissibleParams`,
  `alphaBetaKernel` (`\eqref{ualphabeta}`), `alphaBetaNormConst` (`\eqref{coef}`),
  `alphaBetaPoissonKernel` (`\eqref{valphabeta}`), `alphaBetaPoissonIntegral` (`\label{Poissonext}`,
  `\eqref{poissonL1}`), `alphaBetaOriginFunc` (`\eqref{Ivarphi}`),
  `alphaBetaHardyNorm`, `IsInAlphaBetaHardySpace` (`\label{shLp}`, `\eqref{shpnorm}`,
  `\eqref{shinfty}`).
* Section 3 (`main.tex:560-611`): `mixedWirtingerDeriv`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Laplacian Real

namespace Papers.arxiv_2312_06894

/-! ### Wirtinger Regularity and Laplacian Identities -/

section WirtingerCalculusAPI

/-- The holomorphic planar Wirtinger derivative of a `C^{m+1}` map is `C^m`. -/
theorem contDiffAt_planarWirtingerDeriv {g : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (planarWirtingerDeriv g) z := by
  have h (w : ℂ) : ContDiffAt ℝ m (fun y ↦ fderiv ℝ g y w) z :=
    (hg.fderiv_right hmn).clm_apply contDiffAt_const
  have heq : planarWirtingerDeriv g =
      fun y ↦ (2 : ℂ)⁻¹ * (fderiv ℝ g y 1 - I * fderiv ℝ g y I) :=
    funext fun y ↦ planarWirtingerDeriv_eq_fderiv g y
  rw [heq]
  exact contDiffAt_const.mul ((h 1).sub (contDiffAt_const.mul (h I)))

/-- The conjugate planar Wirtinger derivative of a `C^{m+1}` map is `C^m`. -/
theorem contDiffAt_planarWirtingerDerivBar {g : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (planarWirtingerDerivBar g) z := by
  simpa only [planarWirtingerDerivBar_def] using hg.conjWirtingerDeriv_apply hmn 1

/-- The holomorphic planar Wirtinger derivative of a `C^{m+1}` map on an open set is `C^m`. -/
theorem contDiffOn_planarWirtingerDeriv_of_isOpen {g : ℂ → ℂ} {s : Set ℂ} {m n : WithTop ℕ∞}
    (hg : ContDiffOn ℝ n g s) (hs : IsOpen s) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (planarWirtingerDeriv g) s :=
  fun _ hz ↦
    (contDiffAt_planarWirtingerDeriv (hg.contDiffAt (hs.mem_nhds hz)) hmn).contDiffWithinAt

/-- The conjugate planar Wirtinger derivative of a `C^{m+1}` map on an open set is `C^m`. -/
theorem contDiffOn_planarWirtingerDerivBar_of_isOpen {g : ℂ → ℂ} {s : Set ℂ} {m n : WithTop ℕ∞}
    (hg : ContDiffOn ℝ n g s) (hs : IsOpen s) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (planarWirtingerDerivBar g) s :=
  fun _ hz ↦
    (contDiffAt_planarWirtingerDerivBar (hg.contDiffAt (hs.mem_nhds hz)) hmn).contDiffWithinAt

private lemma hasFDerivAt_planarWirtingerDeriv {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    HasFDerivAt (planarWirtingerDeriv g)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) z).flip 1 -
        I • (fderiv ℝ (fderiv ℝ g) z).flip I)) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsub := ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const 1 z)).sub
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const I z)).const_smul I)).const_smul (2 : ℂ)⁻¹
  refine (hsub.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · rw [planarWirtingerDeriv_eq_fderiv]; simp [smul_eq_mul]
  · ext a; simp

/-- For a `C^2` map `u : ℂ → ℂ`, `\partial_z \partial_{\bar z} u(z) = (1 / 4) * \Delta u(z)`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_eq_laplacian {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    planarWirtingerDeriv (planarWirtingerDerivBar u) z = (4 : ℂ)⁻¹ * Δ u z := by
  have hf := (hu.hasFDerivAt_conjWirtingerDeriv_apply 1).fderiv
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_def, hf]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have h1I : fderiv ℝ (fderiv ℝ u) z I 1 = fderiv ℝ (fderiv ℝ u) z 1 I := hsymm I 1
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h1I]
  calc (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z 1 1 + I * fderiv ℝ (fderiv ℝ u) z 1 I) -
        I * ((2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z 1 I + I * fderiv ℝ (fderiv ℝ u) z I I)))
      = (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z 1 1 - (I * I) * fderiv ℝ (fderiv ℝ u) z I I) := by ring
    _ = (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I) := by
      rw [I_mul_I]; ring

/-- For a `C^2` map `u : ℂ → ℂ`, `\partial_{\bar z} \partial_z u(z) = (1 / 4) * \Delta u(z)`. -/
theorem planarWirtingerDerivBar_planarWirtingerDeriv_eq_laplacian {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    planarWirtingerDerivBar (planarWirtingerDeriv u) z = (4 : ℂ)⁻¹ * Δ u z := by
  have hf := (hasFDerivAt_planarWirtingerDeriv hu).fderiv
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  rw [planarWirtingerDerivBar_eq_fderiv, hf,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have h1I : fderiv ℝ (fderiv ℝ u) z I 1 = fderiv ℝ (fderiv ℝ u) z 1 I := hsymm I 1
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h1I]
  calc (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z 1 1 - I * fderiv ℝ (fderiv ℝ u) z 1 I) +
        I * ((2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z 1 I - I * fderiv ℝ (fderiv ℝ u) z I I)))
      = (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z 1 1 - (I * I) * fderiv ℝ (fderiv ℝ u) z I I) := by ring
    _ = (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I) := by
      rw [I_mul_I]; ring

/-- Symmetry of mixed second Wirtinger derivatives for `C^2` maps. -/
theorem planarWirtingerDeriv_comm_planarWirtingerDerivBar {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    planarWirtingerDeriv (planarWirtingerDerivBar u) z =
      planarWirtingerDerivBar (planarWirtingerDeriv u) z := by
  rw [planarWirtingerDeriv_planarWirtingerDerivBar_eq_laplacian hu,
    planarWirtingerDerivBar_planarWirtingerDeriv_eq_laplacian hu]

end WirtingerCalculusAPI

/-! ### Differential Operator and $(\alpha, \beta)$-Harmonic Functions -/

section OperatorAndHarmonic

/-- The second-order elliptic operator
`L_{\alpha,\beta} u(z) = (1 - |z|^2)((1 - |z|^2) \partial_z \partial_{\bar z} u(z) +`
`\alpha z \partial_z u(z) + \beta \bar z \partial_{\bar z} u(z) - \alpha \beta u(z))`. -/
def alphaBetaLaplacian (α β : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
    (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar u) z +
      α * z * planarWirtingerDeriv u z +
      β * star z * planarWirtingerDerivBar u z -
      α * β * u z)

/-- Function-level unfolding of `alphaBetaLaplacian`. -/
lemma alphaBetaLaplacian_def (α β : ℂ) (u : ℂ → ℂ) :
    alphaBetaLaplacian α β u = fun z ↦
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar u) z +
          α * z * planarWirtingerDeriv u z +
          β * star z * planarWirtingerDerivBar u z -
          α * β * u z) := by rfl

/-- Pointwise evaluation of `alphaBetaLaplacian`. -/
@[simp, grind =]
lemma alphaBetaLaplacian_apply (α β : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    alphaBetaLaplacian α β u z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar u) z +
          α * z * planarWirtingerDeriv u z +
          β * star z * planarWirtingerDerivBar u z -
          α * β * u z) := by rfl

/-- Pointwise `C^2` expression of `alphaBetaLaplacian` via the Euclidean Laplacian. -/
theorem alphaBetaLaplacian_eq_laplacian {α β : ℂ} {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    alphaBetaLaplacian α β u z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * ((4 : ℂ)⁻¹ * Δ u z) +
          α * z * planarWirtingerDeriv u z +
          β * star z * planarWirtingerDerivBar u z -
          α * β * u z) := by
  rw [alphaBetaLaplacian_apply, planarWirtingerDeriv_planarWirtingerDerivBar_eq_laplacian hu]

/-- At `(\alpha, \beta) = (0, 0)`, `L_{0,0} u(z) = 4^{-1} (1 - |z|^2)^2 \Delta u(z)` for `C^2`
functions. -/
theorem alphaBetaLaplacian_zero_zero_eq_laplacian {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    alphaBetaLaplacian 0 0 u z =
      (((4 : ℝ)⁻¹ * (1 - ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) * Δ u z := by
  rw [alphaBetaLaplacian_eq_laplacian hu]
  push_cast
  ring

private lemma planarWirtingerDeriv_smul_fun {c : ℂ} {u : ℂ → ℂ} {z : ℂ} :
    planarWirtingerDeriv (fun w ↦ c * u w) z = c * planarWirtingerDeriv u z := by
  have h1 : (fun w ↦ c * u w) = c • u := rfl
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, h1, fderiv_const_smul_field]
  simp [smul_eq_mul]; ring

private lemma planarWirtingerDerivBar_smul_fun {c : ℂ} {u : ℂ → ℂ} {z : ℂ} :
    planarWirtingerDerivBar (fun w ↦ c * u w) z = c * planarWirtingerDerivBar u z := by
  have h1 : (fun w ↦ c * u w) = c • u := rfl
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, h1,
    fderiv_const_smul_field]
  simp [smul_eq_mul]; ring

/-- On the zero function, `alphaBetaLaplacian α β 0 z = 0`. -/
theorem alphaBetaLaplacian_zero (α β : ℂ) (z : ℂ) : alphaBetaLaplacian α β 0 z = 0 := by
  simp [alphaBetaLaplacian_apply, show planarWirtingerDerivBar 0 = 0 from funext fun _ ↦ by simp]

/-- Constant functions under `alphaBetaLaplacian`. -/
theorem alphaBetaLaplacian_const (α β c z : ℂ) :
    alphaBetaLaplacian α β (fun _ ↦ c) z = -(((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (α * β * c)) := by
  have hbar : planarWirtingerDerivBar (fun _ : ℂ ↦ c) = 0 :=
    funext fun w ↦ planarWirtingerDerivBar_const c w
  simp [alphaBetaLaplacian_apply, hbar]

/-- Germ invariance of `alphaBetaLaplacian`. -/
theorem alphaBetaLaplacian_congr (α β : ℂ) {u v : ℂ → ℂ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    alphaBetaLaplacian α β u z = alphaBetaLaplacian α β v z := by
  have hbar : planarWirtingerDerivBar u =ᶠ[𝓝 z] planarWirtingerDerivBar v := by
    filter_upwards [eventually_eventually_nhds.mpr h] with w hw
    exact Filter.EventuallyEq.planarWirtingerDerivBar hw
  rw [alphaBetaLaplacian_apply, alphaBetaLaplacian_apply,
    hbar.planarWirtingerDeriv, h.planarWirtingerDeriv, h.planarWirtingerDerivBar, h.eq_of_nhds]

/-- Additivity of `alphaBetaLaplacian` for `C^2` functions at `z`. -/
theorem alphaBetaLaplacian_add (α β : ℂ) {u v : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    alphaBetaLaplacian α β (fun w ↦ u w + v w) z =
      alphaBetaLaplacian α β u z + alphaBetaLaplacian α β v z := by
  have hdu : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ v z := hv.differentiableAt (by norm_num)
  have hlap : Δ (fun w ↦ u w + v w) z = Δ u z + Δ v z := hu.laplacian_add hv
  rw [alphaBetaLaplacian_eq_laplacian (hu.add hv), alphaBetaLaplacian_eq_laplacian hu,
    alphaBetaLaplacian_eq_laplacian hv, hlap,
    planarWirtingerDeriv_add hdu hdv, planarWirtingerDerivBar_add hdu hdv]
  ring

/-- Complex scalar homogeneity of `alphaBetaLaplacian` for `C^2` functions at `z`. -/
theorem alphaBetaLaplacian_smul (α β c : ℂ) {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    alphaBetaLaplacian α β (fun w ↦ c * u w) z = c * alphaBetaLaplacian α β u z := by
  have hcu : ContDiffAt ℝ 2 (fun w ↦ c * u w) z := contDiffAt_const.mul hu
  have hlap : Δ (fun w ↦ c * u w) z = c * Δ u z := by
    change Δ (c • u) z = c • Δ u z
    exact InnerProductSpace.laplacian_smul c hu
  rw [alphaBetaLaplacian_eq_laplacian hcu, alphaBetaLaplacian_eq_laplacian hu,
    hlap, planarWirtingerDeriv_smul_fun, planarWirtingerDerivBar_smul_fun]
  ring

/-- Negation under `alphaBetaLaplacian` for `C^2` functions at `z`. -/
theorem alphaBetaLaplacian_neg (α β : ℂ) {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    alphaBetaLaplacian α β (fun w ↦ -u w) z = -alphaBetaLaplacian α β u z := by
  simpa using alphaBetaLaplacian_smul α β (-1) hu

/-- Subtraction under `alphaBetaLaplacian` for `C^2` functions at `z`. -/
theorem alphaBetaLaplacian_sub (α β : ℂ) {u v : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    alphaBetaLaplacian α β (fun w ↦ u w - v w) z =
      alphaBetaLaplacian α β u z - alphaBetaLaplacian α β v z := by
  have hsub : (fun w ↦ u w - v w) = fun w ↦ u w + -v w := by ext w; ring
  rw [hsub, alphaBetaLaplacian_add α β hu hv.neg, alphaBetaLaplacian_neg α β hv]
  ring

private lemma planarWirtingerDeriv_comp_conj {u : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u (star z)) :
    planarWirtingerDeriv (fun w ↦ u (star w)) z = planarWirtingerDerivBar u (star z) := by
  have hu' : DifferentiableAt ℝ u (conj z) := hu
  change planarWirtingerDeriv (u ∘ conj) z = planarWirtingerDerivBar u (conj z)
  rw [planarWirtingerDeriv_comp hu' Complex.conjCLE.differentiableAt,
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj, mul_zero, zero_add, map_one,
    mul_one]

private lemma planarWirtingerDerivBar_comp_conj {u : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u (star z)) :
    planarWirtingerDerivBar (fun w ↦ u (star w)) z = planarWirtingerDeriv u (star z) := by
  have hu' : DifferentiableAt ℝ u (conj z) := hu
  change planarWirtingerDerivBar (u ∘ conj) z = planarWirtingerDeriv u (conj z)
  rw [planarWirtingerDerivBar_comp hu' Complex.conjCLE.differentiableAt,
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj, mul_one, map_zero, mul_zero,
    add_zero]

private lemma laplacian_comp_conj {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u (star z)) :
    Δ (fun w ↦ u (star w)) z = Δ u (star z) := by
  let C : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hu_nhd : ∀ᶠ y in 𝓝 (star z), DifferentiableAt ℝ u y :=
    ((hu.of_le (by norm_num)).eventually (by norm_num)).mono
      fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hC_nhd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u (C w) :=
    Complex.conjCLE.continuousAt.eventually hu_nhd
  have hf_ev : ∀ v : ℂ, (fun w ↦ fderiv ℝ (fun y ↦ u (star y)) w v) =ᶠ[𝓝 z]
      (fun w ↦ fderiv ℝ u (C w) (C v)) := fun v ↦ by
    filter_upwards [hC_nhd] with w hw
    have hcomp := (hw.hasFDerivAt.comp w C.hasFDerivAt).fderiv
    change (fderiv ℝ (u ∘ ⇑C) w) v = (fderiv ℝ u (C w)) (C v)
    rw [hcomp]
    simp
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) (star z) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have huc : ContDiffAt ℝ 2 (fun y ↦ u (star y)) z :=
    hu.comp z Complex.conjCLE.contDiff.contDiffAt
  have hDuc : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u (star y))) z :=
    (huc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hstep (v : ℂ) : fderiv ℝ (fderiv ℝ (fun y ↦ u (star y))) z v v =
      fderiv ℝ (fderiv ℝ u) (star z) (C v) (C v) := by
    have h1 := ((hDuc.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv)
    have h2 := (((hDu.hasFDerivAt.comp z C.hasFDerivAt).clm_apply
      (hasFDerivAt_const (C v) z)).fderiv)
    have h1_ev : fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ u (star y)) w v) z =
        fderiv ℝ (fun w ↦ fderiv ℝ u (C w) (C v)) z :=
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hf_ev v)
    have h1v := DFunLike.congr_fun h1 v
    have h2v := DFunLike.congr_fun h2 v
    have h1ev_v := DFunLike.congr_fun h1_ev v
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply] at h1v h2v
    rw [← h1v, h1ev_v]
    exact h2v
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hstep 1, hstep I]
  have hC1 : C 1 = 1 := by simp [C]
  have hCI : C I = -I := by simp [C]
  rw [hC1, hCI]
  have hm : (fderiv ℝ (fderiv ℝ u) (star z) (-I)) (-I) =
      (fderiv ℝ (fderiv ℝ u) (star z) I) I := by
    rw [map_neg (fderiv ℝ (fderiv ℝ u) (star z)) I, neg_apply, map_neg, neg_neg]
  rw [hm]

/-- Precomposing with conjugation swaps `(\alpha, \beta)`. -/
theorem alphaBetaLaplacian_comp_conj (α β : ℂ) {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u (star z)) :
    alphaBetaLaplacian α β (fun w ↦ u (star w)) z = alphaBetaLaplacian β α u (star z) := by
  have hcd : ContDiffAt ℝ 2 (fun w ↦ u (star w)) z :=
    hu.comp z Complex.conjCLE.contDiff.contDiffAt
  have hdu : DifferentiableAt ℝ u (star z) := hu.differentiableAt (by norm_num)
  rw [alphaBetaLaplacian_eq_laplacian hcd, alphaBetaLaplacian_eq_laplacian hu,
    laplacian_comp_conj hu, planarWirtingerDeriv_comp_conj hdu,
    planarWirtingerDerivBar_comp_conj hdu]
  simp only [norm_star, star_star]
  ring

private lemma planarWirtingerDeriv_conj_comp {u : ℂ → ℂ} {z : ℂ} :
    planarWirtingerDeriv (fun w ↦ star (u w)) z = star (planarWirtingerDerivBar u z) := by
  change planarWirtingerDeriv ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) ∘ u) z = _
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    ContinuousLinearEquiv.comp_fderiv]
  simp [star_add, star_mul]
  ring

private lemma planarWirtingerDerivBar_conj_comp {u : ℂ → ℂ} {z : ℂ} :
    planarWirtingerDerivBar (fun w ↦ star (u w)) z = star (planarWirtingerDeriv u z) := by
  have h := congr_arg star (planarWirtingerDeriv_conj_comp (u := fun w ↦ star (u w)) (z := z))
  have hss : (fun w ↦ star (star (u w))) = u := funext fun w ↦ star_star (u w)
  rw [hss, star_star] at h
  exact h.symm

/-- Outer complex conjugation conjugates parameters to `(\bar \beta, \bar \alpha)`. -/
theorem alphaBetaLaplacian_conj (α β : ℂ) {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    star (alphaBetaLaplacian α β u z) =
      alphaBetaLaplacian (star β) (star α) (fun w ↦ star (u w)) z := by
  have hcu : ContDiffAt ℝ 2 (fun w ↦ star (u w)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z hu
  have hlap : Δ (fun w ↦ star (u w)) z = star (Δ u z) := by
    change Δ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ u) z = _
    simpa [Complex.conjCLE_apply] using
      hu.laplacian_CLM_comp_left (l := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  rw [alphaBetaLaplacian_eq_laplacian hu, alphaBetaLaplacian_eq_laplacian hcu,
    hlap, planarWirtingerDeriv_conj_comp, planarWirtingerDerivBar_conj_comp]
  simp only [star_mul, star_sub, star_add, star_star]
  have hr : star ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    change (starRingEnd ℂ) ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = _
    exact Complex.conj_ofReal _
  have h4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by norm_num
  rw [hr, h4]
  ring

/-- A function `u : ℂ → ℂ` is `(\alpha, \beta)`-harmonic on `\mathbb{D}` if `u \in C^2(\mathbb{D})`
and `L_{\alpha,\beta} u(z) = 0` for all `z \in \mathbb{D}`. -/
def IsAlphaBetaHarmonic (α β : ℂ) (u : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ 2 u openUnitDisk ∧ ∀ z ∈ openUnitDisk, alphaBetaLaplacian α β u z = 0

/-- Definition unfolding of `IsAlphaBetaHarmonic`. -/
lemma isAlphaBetaHarmonic_def (α β : ℂ) (u : ℂ → ℂ) :
    IsAlphaBetaHarmonic α β u =
      (ContDiffOn ℝ 2 u openUnitDisk ∧ ∀ z ∈ openUnitDisk, alphaBetaLaplacian α β u z = 0) :=
  by rfl

/-- Characterization of `IsAlphaBetaHarmonic`. -/
@[simp, grind =]
lemma isAlphaBetaHarmonic_iff {α β : ℂ} {u : ℂ → ℂ} :
    IsAlphaBetaHarmonic α β u ↔
      ContDiffOn ℝ 2 u openUnitDisk ∧ ∀ z ∈ openUnitDisk, alphaBetaLaplacian α β u z = 0 :=
  by rfl

lemma IsAlphaBetaHarmonic.contDiffOn {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u) :
    ContDiffOn ℝ 2 u openUnitDisk := hu.1

lemma IsAlphaBetaHarmonic.contDiffAt {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u)
    {z : ℂ} (hz : z ∈ openUnitDisk) : ContDiffAt ℝ 2 u z :=
  hu.1.contDiffAt (isOpen_openUnitDisk.mem_nhds hz)

lemma IsAlphaBetaHarmonic.laplacian_eq_zero {α β : ℂ} {u : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) {z : ℂ} (hz : z ∈ openUnitDisk) :
    alphaBetaLaplacian α β u z = 0 := hu.2 z hz

lemma IsAlphaBetaHarmonic.continuousOn {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u) :
    ContinuousOn u openUnitDisk := hu.1.continuousOn

lemma IsAlphaBetaHarmonic.congr {α β : ℂ} {u v : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u)
    (h : EqOn u v openUnitDisk) : IsAlphaBetaHarmonic α β v := by
  refine ⟨hu.1.congr h.symm, fun z hz ↦ ?_⟩
  have hev : u =ᶠ[𝓝 z] v := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
    exact h hw
  rw [← alphaBetaLaplacian_congr α β hev]
  exact hu.2 z hz

/-- The zero function is `(\alpha, \beta)`-harmonic. -/
theorem isAlphaBetaHarmonic_zero (α β : ℂ) : IsAlphaBetaHarmonic α β 0 :=
  ⟨contDiffOn_const, fun z _ ↦ alphaBetaLaplacian_zero α β z⟩

/-- Vector-space closure: sum of `(\alpha, \beta)`-harmonic functions. -/
theorem IsAlphaBetaHarmonic.add {α β : ℂ} {u v : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) (hv : IsAlphaBetaHarmonic α β v) :
    IsAlphaBetaHarmonic α β (fun z ↦ u z + v z) :=
  ⟨hu.1.add hv.1, fun z hz ↦ by
    rw [alphaBetaLaplacian_add α β (hu.contDiffAt hz) (hv.contDiffAt hz), hu.2 z hz, hv.2 z hz,
      add_zero]⟩

/-- Vector-space closure: scalar multiple of an `(\alpha, \beta)`-harmonic function. -/
theorem IsAlphaBetaHarmonic.smul {α β : ℂ} (c : ℂ) {u : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) : IsAlphaBetaHarmonic α β (fun z ↦ c * u z) :=
  ⟨contDiffOn_const.mul hu.1, fun z hz ↦ by
    rw [alphaBetaLaplacian_smul α β c (hu.contDiffAt hz), hu.2 z hz, mul_zero]⟩

/-- Vector-space closure: negation of an `(\alpha, \beta)`-harmonic function. -/
theorem IsAlphaBetaHarmonic.neg {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u) :
    IsAlphaBetaHarmonic α β (fun z ↦ -u z) :=
  ⟨hu.1.neg, fun z hz ↦ by
    rw [alphaBetaLaplacian_neg α β (hu.contDiffAt hz), hu.2 z hz, neg_zero]⟩

/-- Vector-space closure: difference of `(\alpha, \beta)`-harmonic functions. -/
theorem IsAlphaBetaHarmonic.sub {α β : ℂ} {u v : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) (hv : IsAlphaBetaHarmonic α β v) :
    IsAlphaBetaHarmonic α β (fun z ↦ u z - v z) :=
  ⟨hu.1.sub hv.1, fun z hz ↦ by
    rw [alphaBetaLaplacian_sub α β (hu.contDiffAt hz) (hv.contDiffAt hz), hu.2 z hz, hv.2 z hz,
      sub_zero]⟩

/-- Precomposition by `conj` maps `h_{\alpha,\beta}(\mathbb{D})` to
`h_{\beta,\alpha}(\mathbb{D})`. -/
theorem IsAlphaBetaHarmonic.comp_conj {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u) :
    IsAlphaBetaHarmonic β α (fun z ↦ u (star z)) := by
  refine ⟨hu.1.comp Complex.conjCLE.contDiff.contDiffOn (fun z hz ↦ by simpa using hz),
    fun z hz ↦ ?_⟩
  have hsz : star z ∈ openUnitDisk := by simpa using hz
  rw [alphaBetaLaplacian_comp_conj β α (hu.contDiffAt hsz)]
  simpa using hu.2 (star z) hsz

/-- Outer conjugation maps `h_{\alpha,\beta}(\mathbb{D})` to
`h_{\bar\beta,\bar\alpha}(\mathbb{D})`. -/
theorem IsAlphaBetaHarmonic.conj {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u) :
    IsAlphaBetaHarmonic (star β) (star α) (fun z ↦ star (u z)) := by
  refine ⟨Complex.conjCLE.contDiff.contDiffOn.comp hu.1 (fun _ _ ↦ mem_univ _),
    fun z hz ↦ ?_⟩
  rw [← alphaBetaLaplacian_conj α β (hu.contDiffAt hz), hu.2 z hz, star_zero]

/-- `IsAlphaBetaHarmonic 0 0 u` coincides with Euclidean harmonicity on `openUnitDisk`. -/
theorem isAlphaBetaHarmonic_zero_zero_iff_harmonicOnNhd {u : ℂ → ℂ} :
    IsAlphaBetaHarmonic 0 0 u ↔ InnerProductSpace.HarmonicOnNhd u openUnitDisk := by
  constructor
  · intro hu z hz
    refine ⟨hu.contDiffAt hz, ?_⟩
    filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
    have hcd := hu.contDiffAt hw
    have h0 := hu.2 w hw
    rw [alphaBetaLaplacian_zero_zero_eq_laplacian hcd] at h0
    have hnorm : 1 - ‖w‖ ^ 2 ≠ 0 := by
      have hw1 : ‖w‖ < 1 := mem_openUnitDisk_iff.mp hw
      nlinarith [norm_nonneg w]
    have hc : (((4 : ℝ)⁻¹ * (1 - ‖w‖ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (by positivity)
    exact (mul_eq_zero.mp h0).resolve_left hc
  · intro hu
    refine ⟨hu.contDiffOn, fun z hz ↦ ?_⟩
    have hcd := (hu z hz).1
    have hlap : Δ u z = 0 := (hu z hz).2.self_of_nhds
    rw [alphaBetaLaplacian_zero_zero_eq_laplacian hcd, hlap, mul_zero]

/-- A holomorphic function on `openUnitDisk` is `(0, \beta)`-harmonic for every
`\beta \in \mathbb{C}`. -/
theorem isAlphaBetaHarmonic_zero_left_of_differentiableOn {β : ℂ} {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u openUnitDisk) : IsAlphaBetaHarmonic 0 β u := by
  have han : AnalyticOnNhd ℂ u openUnitDisk := hu.analyticOnNhd isOpen_openUnitDisk
  refine ⟨((han.contDiffOn isOpen_openUnitDisk.uniqueDiffOn).restrict_scalars ℝ).of_le le_top,
    fun z hz ↦ ?_⟩
  have hev : planarWirtingerDerivBar u =ᶠ[𝓝 z] 0 := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
    exact planarWirtingerDerivBar_of_differentiableAt
      (hu.differentiableAt (isOpen_openUnitDisk.mem_nhds hw))
  rw [alphaBetaLaplacian_apply, hev.planarWirtingerDeriv, planarWirtingerDeriv_zero,
    hev.self_of_nhds]
  simp

/-- `\alpha`-harmonic functions (`(0, \alpha)`-harmonic for `\alpha > -1`). -/
def IsAlphaHarmonic (α : ℝ) (u : ℂ → ℂ) : Prop :=
  IsAlphaBetaHarmonic 0 (α : ℂ) u

/-- Characterization of `IsAlphaHarmonic`. -/
@[simp, grind =]
lemma isAlphaHarmonic_iff {α : ℝ} {u : ℂ → ℂ} :
    IsAlphaHarmonic α u ↔ IsAlphaBetaHarmonic 0 (α : ℂ) u := by rfl

/-- `T_\alpha`-harmonic functions (`(\alpha/2, \alpha/2)`-harmonic for `\alpha \in \mathbb{R}`). -/
def IsTAlphaHarmonic (α : ℝ) (u : ℂ → ℂ) : Prop :=
  IsAlphaBetaHarmonic ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) u

/-- Characterization of `IsTAlphaHarmonic`. -/
@[simp, grind =]
lemma isTAlphaHarmonic_iff {α : ℝ} {u : ℂ → ℂ} :
    IsTAlphaHarmonic α u ↔ IsAlphaBetaHarmonic ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) u :=
  by rfl

end OperatorAndHarmonic

/-! ### Parameters, Fundamental Kernel, Poisson Kernel, and Hardy Spaces -/

section KernelsAndSpaces

/-- Admissible parameters `\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-` with
`\Re \alpha + \Re \beta > -1`. -/
def IsAdmissibleParams (α β : ℂ) : Prop :=
  (∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0) ∧
    (∀ n : ℕ, β + (n : ℂ) + 1 ≠ 0) ∧
    -1 < α.re + β.re

/-- Unfolding characterization of `IsAdmissibleParams`. -/
@[simp, grind =]
lemma isAdmissibleParams_iff {α β : ℂ} :
    IsAdmissibleParams α β ↔
      (∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0) ∧
        (∀ n : ℕ, β + (n : ℂ) + 1 ≠ 0) ∧
        -1 < α.re + β.re := by rfl

lemma IsAdmissibleParams.alpha_add_nat_add_one_ne_zero {α β : ℂ}
    (h : IsAdmissibleParams α β) (n : ℕ) : α + (n : ℂ) + 1 ≠ 0 := h.1 n

lemma IsAdmissibleParams.beta_add_nat_add_one_ne_zero {α β : ℂ}
    (h : IsAdmissibleParams α β) (n : ℕ) : β + (n : ℂ) + 1 ≠ 0 := h.2.1 n

lemma IsAdmissibleParams.neg_one_lt_re_add {α β : ℂ} (h : IsAdmissibleParams α β) :
    -1 < α.re + β.re := h.2.2

lemma IsAdmissibleParams.alpha_add_one_ne_zero {α β : ℂ} (h : IsAdmissibleParams α β) :
    α + 1 ≠ 0 := by simpa using h.1 0

lemma IsAdmissibleParams.beta_add_one_ne_zero {α β : ℂ} (h : IsAdmissibleParams α β) :
    β + 1 ≠ 0 := by simpa using h.2.1 0

lemma IsAdmissibleParams.symm {α β : ℂ} (h : IsAdmissibleParams α β) :
    IsAdmissibleParams β α :=
  ⟨h.2.1, h.1, by linarith [h.2.2]⟩

lemma IsAdmissibleParams.conj {α β : ℂ} (h : IsAdmissibleParams α β) :
    IsAdmissibleParams (star α) (star β) :=
  ⟨fun n ↦ by
    have hn : star (α + (n : ℂ) + 1) ≠ 0 := star_ne_zero.mpr (h.1 n)
    simpa [add_assoc] using hn,
   fun n ↦ by
    have hn : star (β + (n : ℂ) + 1) ≠ 0 := star_ne_zero.mpr (h.2.1 n)
    simpa [add_assoc] using hn,
   by simpa using h.2.2⟩

lemma IsAdmissibleParams.gamma_alpha_add_one_ne_zero {α β : ℂ}
    (h : IsAdmissibleParams α β) : Gamma (α + 1) ≠ 0 :=
  Gamma_ne_zero fun n ↦ by
    intro heq
    apply h.1 n
    linear_combination heq

lemma IsAdmissibleParams.gamma_beta_add_one_ne_zero {α β : ℂ}
    (h : IsAdmissibleParams α β) : Gamma (β + 1) ≠ 0 :=
  h.symm.gamma_alpha_add_one_ne_zero

lemma IsAdmissibleParams.gamma_add_add_one_ne_zero {α β : ℂ}
    (h : IsAdmissibleParams α β) : Gamma (α + β + 1) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith [h.2.2])

lemma isAdmissibleParams_of_real {α β : ℝ} (hα : ∀ n : ℕ, α + (n : ℝ) + 1 ≠ 0)
    (hβ : ∀ n : ℕ, β + (n : ℝ) + 1 ≠ 0) (hab : -1 < α + β) :
    IsAdmissibleParams (α : ℂ) (β : ℂ) :=
  ⟨fun n heq ↦ hα n (ofReal_injective (by simpa using heq)),
   fun n heq ↦ hβ n (ofReal_injective (by simpa using heq)),
   by simpa using hab⟩

lemma isAdmissibleParams_zero_real {α : ℝ} (hα : -1 < α) : IsAdmissibleParams 0 (α : ℂ) :=
  isAdmissibleParams_of_real (fun n ↦ by positivity) (fun n ↦ by linarith) (by linarith)

lemma isAdmissibleParams_half_real {α : ℝ} (hα : -1 < α) :
    IsAdmissibleParams ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) :=
  isAdmissibleParams_of_real (fun n ↦ by linarith) (fun n ↦ by linarith) (by linarith)

lemma isAdmissibleParams_one_one : IsAdmissibleParams 1 1 :=
  isAdmissibleParams_of_real (fun n ↦ by positivity) (fun n ↦ by positivity) (by norm_num)

/-- The fundamental `(\alpha, \beta)`-harmonic kernel
`u_{\alpha,\beta}(z) = (1 - |z|^2)^{\alpha+\beta+1} / ((1 - z)^{\alpha+1}(1 - \bar z)^{\beta+1})`.
-/
def alphaBetaKernel (α β z : ℂ) : ℂ :=
  ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) /
    ((1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1))

/-- Function-level unfolding of `alphaBetaKernel`. -/
lemma alphaBetaKernel_def (α β : ℂ) :
    alphaBetaKernel α β = fun z ↦
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) /
        ((1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1)) := by rfl

/-- Pointwise evaluation of `alphaBetaKernel`. -/
@[simp, grind =]
lemma alphaBetaKernel_apply (α β z : ℂ) :
    alphaBetaKernel α β z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) /
        ((1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1)) := by rfl

lemma alphaBetaKernel_zero (α β : ℂ) : alphaBetaKernel α β 0 = 1 := by
  simp [alphaBetaKernel_apply]

lemma alphaBetaKernel_conj_arg (α β z : ℂ) :
    alphaBetaKernel α β (star z) = alphaBetaKernel β α z := by
  simp only [alphaBetaKernel_apply, norm_star, star_star]
  rw [add_comm β α, mul_comm ((1 - z) ^ (β + 1))]

lemma alphaBetaKernel_conj {α β z : ℂ} (hz : z ∈ openUnitDisk) :
    star (alphaBetaKernel α β z) = alphaBetaKernel (star β) (star α) z := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1r : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hre1 : 0 < (1 - z).re := by
    simp only [sub_re, one_re, sub_pos]
    exact lt_of_le_of_lt (re_le_norm z) hz1
  have hre2 : 0 < (1 - star z).re := by
    simp only [sub_re, one_re, star_def, conj_re, sub_pos]
    exact lt_of_le_of_lt (re_le_norm z) hz1
  have harg0 : (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)).arg ≠ π :=
    slitPlane_arg_ne_pi (ofReal_mem_slitPlane.mpr h1r)
  have harg1 : (1 - z).arg ≠ π := slitPlane_arg_ne_pi (Or.inl hre1)
  have harg2 : (1 - star z).arg ≠ π := slitPlane_arg_ne_pi (Or.inl hre2)
  have h0 := congr_arg star (cpow_conj (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) (star (α + β + 1)) harg0)
  have h1 := congr_arg star (cpow_conj (1 - z) (star (α + 1)) harg1)
  have h2 := congr_arg star (cpow_conj (1 - star z) (star (β + 1)) harg2)
  have hconj_r : star ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    change (starRingEnd ℂ) ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = _
    exact Complex.conj_ofReal _
  simp only [starRingEnd_apply, star_star] at h0 h1 h2
  rw [hconj_r] at h0
  simp only [star_sub, star_one, star_star] at h1 h2
  rw [alphaBetaKernel_apply, alphaBetaKernel_apply, star_div₀, star_mul, h0, h1, h2]
  simp only [star_add, star_one]
  rw [add_comm (star β) (star α), mul_comm ((1 - z) ^ (star β + 1))]

/-- The normalizing constant
`c_{\alpha,\beta} = \Gamma(\alpha + 1) \Gamma(\beta + 1) / \Gamma(\alpha + \beta + 1)`. -/
def alphaBetaNormConst (α β : ℂ) : ℂ :=
  Gamma (α + 1) * Gamma (β + 1) / Gamma (α + β + 1)

/-- Definition unfolding of `alphaBetaNormConst`. -/
lemma alphaBetaNormConst_def (α β : ℂ) :
    alphaBetaNormConst α β = Gamma (α + 1) * Gamma (β + 1) / Gamma (α + β + 1) := by rfl

lemma alphaBetaNormConst_ne_zero {α β : ℂ} (h : IsAdmissibleParams α β) :
    alphaBetaNormConst α β ≠ 0 :=
  div_ne_zero (mul_ne_zero h.gamma_alpha_add_one_ne_zero h.gamma_beta_add_one_ne_zero)
    h.gamma_add_add_one_ne_zero

lemma alphaBetaNormConst_symm (α β : ℂ) : alphaBetaNormConst α β = alphaBetaNormConst β α := by
  simp only [alphaBetaNormConst_def, mul_comm (Gamma (α + 1)), add_comm α β]

lemma alphaBetaNormConst_conj (α β : ℂ) :
    star (alphaBetaNormConst α β) = alphaBetaNormConst (star α) (star β) := by
  simp only [alphaBetaNormConst_def, star_div₀, star_mul]
  change (starRingEnd ℂ) (Gamma (β + 1)) * (starRingEnd ℂ) (Gamma (α + 1)) /
      (starRingEnd ℂ) (Gamma (α + β + 1)) = _
  rw [← Complex.Gamma_conj, ← Complex.Gamma_conj, ← Complex.Gamma_conj]
  simp only [starRingEnd_apply, star_add, star_one]
  rw [mul_comm (Gamma (star β + 1))]

@[simp]
lemma alphaBetaNormConst_zero_zero : alphaBetaNormConst 0 0 = 1 := by
  simp [alphaBetaNormConst_def]

lemma alphaBetaNormConst_zero_real {α : ℝ} (hα : -1 < α) :
    alphaBetaNormConst 0 (α : ℂ) = 1 := by
  have hne : Gamma ((α : ℂ) + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith)
  simp [alphaBetaNormConst_def, div_self hne]

lemma alphaBetaNormConst_diag_real {t : ℝ} :
    alphaBetaNormConst (t : ℂ) (t : ℂ) =
      (((Real.Gamma (t + 1)) ^ 2 / Real.Gamma (2 * t + 1) : ℝ) : ℂ) := by
  simp only [alphaBetaNormConst_def]
  rw [show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; ring,
    show (t : ℂ) + (t : ℂ) + 1 = ((2 * t + 1 : ℝ) : ℂ) by push_cast; ring,
    Gamma_ofReal, Gamma_ofReal]
  push_cast
  ring

/-- The `(\alpha, \beta)`-harmonic Poisson kernel
`P_{\alpha,\beta}(z, \zeta) = c_{\alpha,\beta} u_{\alpha,\beta}(z \bar \zeta)`. -/
def alphaBetaPoissonKernel (α β z ζ : ℂ) : ℂ :=
  alphaBetaNormConst α β * alphaBetaKernel α β (z * star ζ)

/-- Definition unfolding of `alphaBetaPoissonKernel`. -/
lemma alphaBetaPoissonKernel_def (α β : ℂ) :
    alphaBetaPoissonKernel α β = fun z ζ ↦
      alphaBetaNormConst α β * alphaBetaKernel α β (z * star ζ) := by rfl

/-- Pointwise evaluation of `alphaBetaPoissonKernel`. -/
@[simp, grind =]
lemma alphaBetaPoissonKernel_apply (α β z ζ : ℂ) :
    alphaBetaPoissonKernel α β z ζ =
      alphaBetaNormConst α β * alphaBetaKernel α β (z * star ζ) := by rfl

lemma alphaBetaPoissonKernel_zero_left (α β ζ : ℂ) :
    alphaBetaPoissonKernel α β 0 ζ = alphaBetaNormConst α β := by
  simp [alphaBetaPoissonKernel_apply]

/-- For real diagonal parameters `\alpha = \beta = t > -1/2`, `P_{t,t}(z, \zeta)` is real and
strictly positive for `z \in \mathbb{D}` and `\zeta \in \mathbb{T}`. -/
theorem alphaBetaPoissonKernel_real_pos_of_diag {t : ℝ} (ht : -1 / 2 < t) {z ζ : ℂ}
    (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    (alphaBetaPoissonKernel (t : ℂ) (t : ℂ) z ζ).im = 0 ∧
      0 < (alphaBetaPoissonKernel (t : ℂ) (t : ℂ) z ζ).re := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
  set w : ℂ := z * star ζ
  have hw1 : ‖w‖ < 1 := by simpa [w, hζ1] using hz1
  have h1r : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hre_w : 0 < (1 - w).re := by
    simp only [sub_re, one_re, sub_pos]
    exact lt_of_le_of_lt (re_le_norm w) hw1
  have hw_ne : 1 - w ≠ 0 := fun heq ↦ by
    have : (1 - w).re = 0 := by rw [heq]; simp
    linarith
  have harg : (1 - w).arg ≠ π := slitPlane_arg_ne_pi (Or.inl hre_w)
  set D : ℂ := (1 - w) ^ ((t : ℂ) + 1)
  have hD_conj : star D = (1 - star w) ^ ((t : ℂ) + 1) := by
    have hst : (starRingEnd ℂ) ((t : ℂ) + 1) = (t : ℂ) + 1 := by
      rw [map_add, map_one, Complex.conj_ofReal]
    have hc := cpow_conj (1 - w) ((t : ℂ) + 1) harg
    rw [hst] at hc
    simp only [starRingEnd_apply, star_sub, star_one] at hc
    change (starRingEnd ℂ) D = _
    dsimp only [D]
    rw [hc, starRingEnd_apply, star_star]
  have hD_ne : D ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hw_ne)
  have hden : (1 - w) ^ ((t : ℂ) + 1) * (1 - star w) ^ ((t : ℂ) + 1) = ((‖D‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hD_conj]
    change D * starRingEnd ℂ D = _
    rw [mul_conj, normSq_eq_norm_sq]
  have hnum : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((t : ℂ) + (t : ℂ) + 1) =
      (((1 - ‖w‖ ^ 2) ^ (2 * t + 1) : ℝ) : ℂ) := by
    rw [show (t : ℂ) + (t : ℂ) + 1 = ((2 * t + 1 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow h1r.le]
  have hP : alphaBetaPoissonKernel (t : ℂ) (t : ℂ) z ζ =
      (((Real.Gamma (t + 1) ^ 2 / Real.Gamma (2 * t + 1) *
        ((1 - ‖w‖ ^ 2) ^ (2 * t + 1) / ‖D‖ ^ 2) : ℝ) : ℂ)) := by
    rw [alphaBetaPoissonKernel_apply, alphaBetaNormConst_diag_real, alphaBetaKernel_apply]
    change ((Real.Gamma (t + 1) ^ 2 / Real.Gamma (2 * t + 1) : ℝ) : ℂ) *
        (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((t : ℂ) + (t : ℂ) + 1) /
          ((1 - w) ^ ((t : ℂ) + 1) * (1 - star w) ^ ((t : ℂ) + 1))) = _
    rw [hnum, hden]
    push_cast
    ring
  rw [hP, ofReal_im, ofReal_re]
  refine ⟨rfl, ?_⟩
  have hg1 : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma (2 * t + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hD2 : 0 < ‖D‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hD_ne)
  have hrp : 0 < (1 - ‖w‖ ^ 2) ^ (2 * t + 1) := Real.rpow_pos_of_pos h1r _
  positivity

/-- The `(\alpha, \beta)`-Poisson integral
`P_{\alpha,\beta}[f](z) = \int_{\mathbb{T}} P_{\alpha,\beta}(z, \zeta) f(\zeta) dm(\zeta)`. -/
def alphaBetaPoissonIntegral (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, alphaBetaPoissonKernel α β z ζ * f ζ ∂unitCircleMeasure

/-- Function-level unfolding of `alphaBetaPoissonIntegral`. -/
lemma alphaBetaPoissonIntegral_def (α β : ℂ) (f : ℂ → ℂ) :
    alphaBetaPoissonIntegral α β f =
      fun z ↦ ∫ ζ, alphaBetaPoissonKernel α β z ζ * f ζ ∂unitCircleMeasure := by rfl

/-- Pointwise evaluation of `alphaBetaPoissonIntegral`. -/
@[simp, grind =]
lemma alphaBetaPoissonIntegral_apply (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    alphaBetaPoissonIntegral α β f z =
      ∫ ζ, alphaBetaPoissonKernel α β z ζ * f ζ ∂unitCircleMeasure := by rfl

lemma alphaBetaPoissonIntegral_zero_left (α β : ℂ) (f : ℂ → ℂ) :
    alphaBetaPoissonIntegral α β f 0 =
      alphaBetaNormConst α β * ∫ ζ, f ζ ∂unitCircleMeasure := by
  simp only [alphaBetaPoissonIntegral_apply, alphaBetaPoissonKernel_zero_left, integral_const_mul]

lemma alphaBetaPoissonIntegral_zero (α β : ℂ) (z : ℂ) :
    alphaBetaPoissonIntegral α β 0 z = 0 := by
  simp [alphaBetaPoissonIntegral_apply]

lemma alphaBetaPoissonIntegral_congr_ae {α β : ℂ} {f g : ℂ → ℂ}
    (h : f =ᵐ[unitCircleMeasure] g) (z : ℂ) :
    alphaBetaPoissonIntegral α β f z = alphaBetaPoissonIntegral α β g z := by
  simp only [alphaBetaPoissonIntegral_apply]
  exact integral_congr_ae (h.mono fun ζ hζ ↦ by simp [hζ])

lemma alphaBetaPoissonIntegral_add {α β : ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hf : Integrable (fun ζ ↦ alphaBetaPoissonKernel α β z ζ * f ζ) unitCircleMeasure)
    (hg : Integrable (fun ζ ↦ alphaBetaPoissonKernel α β z ζ * g ζ) unitCircleMeasure) :
    alphaBetaPoissonIntegral α β (fun ζ ↦ f ζ + g ζ) z =
      alphaBetaPoissonIntegral α β f z + alphaBetaPoissonIntegral α β g z := by
  simp only [alphaBetaPoissonIntegral_apply, mul_add]
  exact integral_add hf hg

lemma alphaBetaPoissonIntegral_smul (α β c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    alphaBetaPoissonIntegral α β (fun ζ ↦ c * f ζ) z =
      c * alphaBetaPoissonIntegral α β f z := by
  simp only [alphaBetaPoissonIntegral_apply]
  have hmul : (fun ζ ↦ alphaBetaPoissonKernel α β z ζ * (c * f ζ)) =
      fun ζ ↦ c * (alphaBetaPoissonKernel α β z ζ * f ζ) := by
    ext ζ; ring
  rw [hmul, integral_const_mul]

lemma alphaBetaPoissonIntegral_neg (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    alphaBetaPoissonIntegral α β (fun ζ ↦ -f ζ) z =
      -alphaBetaPoissonIntegral α β f z := by
  simpa using alphaBetaPoissonIntegral_smul α β (-1) f z

lemma alphaBetaPoissonIntegral_sub {α β : ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hf : Integrable (fun ζ ↦ alphaBetaPoissonKernel α β z ζ * f ζ) unitCircleMeasure)
    (hg : Integrable (fun ζ ↦ alphaBetaPoissonKernel α β z ζ * g ζ) unitCircleMeasure) :
    alphaBetaPoissonIntegral α β (fun ζ ↦ f ζ - g ζ) z =
      alphaBetaPoissonIntegral α β f z - alphaBetaPoissonIntegral α β g z := by
  simp only [alphaBetaPoissonIntegral_apply, mul_sub]
  exact integral_sub hf hg

/-- The Hardy-type norm `\|u\|_{\alpha,\beta; p}` in `ℝ≥0∞`:
for `1 ≤ p < ∞`, `\sup_{0 \le r < 1} (\int_{\mathbb{T}} |u(r \zeta)|^p dm(\zeta))^{1/p}`;
for `p = ∞`, `\sup_{z \in \mathbb{D}} |u(z)|`. -/
def alphaBetaHardyNorm (p : ℝ≥0∞) (u : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ z ∈ openUnitDisk, ‖u z‖ₑ
  else ⨆ r ∈ Set.Ico (0 : ℝ) 1, eLpNorm (fun ζ ↦ u ((r : ℂ) * ζ)) p unitCircleMeasure

/-- Definition unfolding of `alphaBetaHardyNorm`. -/
lemma alphaBetaHardyNorm_def (p : ℝ≥0∞) (u : ℂ → ℂ) :
    alphaBetaHardyNorm p u =
      if p = ⊤ then ⨆ z ∈ openUnitDisk, ‖u z‖ₑ
      else ⨆ r ∈ Set.Ico (0 : ℝ) 1, eLpNorm (fun ζ ↦ u ((r : ℂ) * ζ)) p unitCircleMeasure :=
  by rfl

@[simp]
lemma alphaBetaHardyNorm_top (u : ℂ → ℂ) :
    alphaBetaHardyNorm ⊤ u = ⨆ z ∈ openUnitDisk, ‖u z‖ₑ := by
  simp [alphaBetaHardyNorm_def]

lemma alphaBetaHardyNorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (u : ℂ → ℂ) :
    alphaBetaHardyNorm p u =
      ⨆ r ∈ Set.Ico (0 : ℝ) 1, eLpNorm (fun ζ ↦ u ((r : ℂ) * ζ)) p unitCircleMeasure := by
  simp [alphaBetaHardyNorm_def, hp]

private lemma enorm_le_ofReal_iff_norm_le {x : ℂ} {M : ℝ} (hM : 0 ≤ M) :
    ‖x‖ₑ ≤ ENNReal.ofReal M ↔ ‖x‖ ≤ M := by
  rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hM, ENNReal.coe_le_coe]
  exact NNReal.coe_le_coe.symm

lemma alphaBetaHardyNorm_top_le_iff {u : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M) :
    alphaBetaHardyNorm ⊤ u ≤ ENNReal.ofReal M ↔ ∀ z ∈ openUnitDisk, ‖u z‖ ≤ M := by
  simp only [alphaBetaHardyNorm_top, iSup_le_iff, enorm_le_ofReal_iff_norm_le hM]

lemma alphaBetaHardyNorm_top_lt_top_iff {u : ℂ → ℂ} :
    alphaBetaHardyNorm ⊤ u < ⊤ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ openUnitDisk, ‖u z‖ ≤ M := by
  constructor
  · intro h
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ alphaBetaHardyNorm ⊤ u ≤ ENNReal.ofReal M := by
      refine ⟨(alphaBetaHardyNorm ⊤ u).toReal, ENNReal.toReal_nonneg, ?_⟩
      rw [ENNReal.ofReal_toReal h.ne]
    exact ⟨M, hM0, (alphaBetaHardyNorm_top_le_iff hM0).mp hM⟩
  · rintro ⟨M, hM0, hM⟩
    exact lt_of_le_of_lt ((alphaBetaHardyNorm_top_le_iff hM0).mpr hM) ENNReal.ofReal_lt_top

lemma alphaBetaHardyNorm_lt_top_iff_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) {u : ℂ → ℂ} :
    alphaBetaHardyNorm p u < ⊤ ↔
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ r ∈ Set.Ico (0 : ℝ) 1,
          eLpNorm (fun ζ ↦ u ((r : ℂ) * ζ)) p unitCircleMeasure ≤ ENNReal.ofReal M := by
  constructor
  · intro h
    refine ⟨(alphaBetaHardyNorm p u).toReal, ENNReal.toReal_nonneg, fun r hr ↦ ?_⟩
    rw [ENNReal.ofReal_toReal h.ne, alphaBetaHardyNorm_of_ne_top hp]
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  · rintro ⟨M, _, hM⟩
    rw [alphaBetaHardyNorm_of_ne_top hp]
    exact lt_of_le_of_lt (iSup₂_le hM) ENNReal.ofReal_lt_top

/-- The Hardy space `h^p_{\alpha,\beta}(\mathbb{D})` (`1 ≤ p ≤ ∞`) of `(\alpha, \beta)`-harmonic
functions with finite `alphaBetaHardyNorm p u`. -/
def IsInAlphaBetaHardySpace (α β : ℂ) (p : ℝ≥0∞) (u : ℂ → ℂ) : Prop :=
  IsAlphaBetaHarmonic α β u ∧ 1 ≤ p ∧ alphaBetaHardyNorm p u < ⊤

/-- Characterization of `IsInAlphaBetaHardySpace`. -/
@[simp, grind =]
lemma isInAlphaBetaHardySpace_iff {α β : ℂ} {p : ℝ≥0∞} {u : ℂ → ℂ} :
    IsInAlphaBetaHardySpace α β p u ↔
      IsAlphaBetaHarmonic α β u ∧ 1 ≤ p ∧ alphaBetaHardyNorm p u < ⊤ := by rfl

lemma IsInAlphaBetaHardySpace.isAlphaBetaHarmonic {α β : ℂ} {p : ℝ≥0∞} {u : ℂ → ℂ}
    (hu : IsInAlphaBetaHardySpace α β p u) : IsAlphaBetaHarmonic α β u := hu.1

lemma IsInAlphaBetaHardySpace.one_le {α β : ℂ} {p : ℝ≥0∞} {u : ℂ → ℂ}
    (hu : IsInAlphaBetaHardySpace α β p u) : 1 ≤ p := hu.2.1

lemma IsInAlphaBetaHardySpace.hardyNorm_lt_top {α β : ℂ} {p : ℝ≥0∞} {u : ℂ → ℂ}
    (hu : IsInAlphaBetaHardySpace α β p u) : alphaBetaHardyNorm p u < ⊤ := hu.2.2

/-- The origin derivative functional
`I(\varphi) = |\alpha + 1| |\int_{\mathbb{T}} \bar \zeta \varphi(\zeta) dm(\zeta)| +`
`|\beta + 1| |\int_{\mathbb{T}} \zeta \varphi(\zeta) dm(\zeta)|`. -/
def alphaBetaOriginFunc (α β : ℂ) (φ : ℂ → ℂ) : ℝ :=
  ‖α + 1‖ * ‖∫ ζ, star ζ * φ ζ ∂unitCircleMeasure‖ +
    ‖β + 1‖ * ‖∫ ζ, ζ * φ ζ ∂unitCircleMeasure‖

/-- Definition unfolding of `alphaBetaOriginFunc`. -/
lemma alphaBetaOriginFunc_def (α β : ℂ) (φ : ℂ → ℂ) :
    alphaBetaOriginFunc α β φ =
      ‖α + 1‖ * ‖∫ ζ, star ζ * φ ζ ∂unitCircleMeasure‖ +
        ‖β + 1‖ * ‖∫ ζ, ζ * φ ζ ∂unitCircleMeasure‖ := by rfl

lemma alphaBetaOriginFunc_nonneg (α β : ℂ) (φ : ℂ → ℂ) :
    0 ≤ alphaBetaOriginFunc α β φ := by
  rw [alphaBetaOriginFunc_def]
  positivity

@[simp]
lemma alphaBetaOriginFunc_zero (α β : ℂ) : alphaBetaOriginFunc α β 0 = 0 := by
  simp [alphaBetaOriginFunc_def]

lemma alphaBetaOriginFunc_smul (α β c : ℂ) (φ : ℂ → ℂ) :
    alphaBetaOriginFunc α β (fun ζ ↦ c * φ ζ) = ‖c‖ * alphaBetaOriginFunc α β φ := by
  simp only [alphaBetaOriginFunc_def]
  have h1 : (fun ζ ↦ star ζ * (c * φ ζ)) = fun ζ ↦ c * (star ζ * φ ζ) := by ext ζ; ring
  have h2 : (fun ζ ↦ ζ * (c * φ ζ)) = fun ζ ↦ c * (ζ * φ ζ) := by ext ζ; ring
  rw [h1, h2, integral_const_mul, integral_const_mul, norm_mul, norm_mul]
  ring

/-- Mixed iterated Wirtinger derivative `\partial^k \overline{\partial}^l u`. -/
def mixedWirtingerDeriv (k l : ℕ) (u : ℂ → ℂ) : ℂ → ℂ :=
  planarWirtingerDeriv^[k] (planarWirtingerDerivBar^[l] u)

lemma mixedWirtingerDeriv_def (k l : ℕ) (u : ℂ → ℂ) :
    mixedWirtingerDeriv k l u = planarWirtingerDeriv^[k] (planarWirtingerDerivBar^[l] u) := by rfl

@[simp]
lemma mixedWirtingerDeriv_zero_zero (u : ℂ → ℂ) : mixedWirtingerDeriv 0 0 u = u := by
  simp [mixedWirtingerDeriv_def]

lemma mixedWirtingerDeriv_succ_left (k l : ℕ) (u : ℂ → ℂ) :
    mixedWirtingerDeriv (k + 1) l u = planarWirtingerDeriv (mixedWirtingerDeriv k l u) := by
  simp [mixedWirtingerDeriv_def, Function.iterate_succ_apply']

@[simp]
lemma mixedWirtingerDeriv_one_zero (u : ℂ → ℂ) :
    mixedWirtingerDeriv 1 0 u = planarWirtingerDeriv u := by
  simp [mixedWirtingerDeriv_def]

@[simp]
lemma mixedWirtingerDeriv_zero_one (u : ℂ → ℂ) :
    mixedWirtingerDeriv 0 1 u = planarWirtingerDerivBar u := by
  simp [mixedWirtingerDeriv_def]

end KernelsAndSpaces

/-! ### Non-Vacuity Witnesses -/

section Witnesses

private lemma contDiff_one_add_mul_conj :
    ContDiff ℝ ⊤ (fun w : ℂ ↦ (1 : ℂ) + w * star w) := by
  refine contDiff_const.add (contDiff_id.mul (Complex.conjCLE.contDiff))

private lemma fderiv_one_add_mul_conj_apply (z v : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ (1 : ℂ) + w * star w) z v = z * star v + star z * v := by
  have hd := (hasFDerivAt_const (1 : ℂ) z).add
    ((hasFDerivAt_id z).mul (Complex.conjCLE.hasFDerivAt (x := z)))
  change fderiv ℝ ((fun _ : ℂ ↦ (1 : ℂ)) + id * ⇑Complex.conjCLE) z v = _
  rw [hd.fderiv]
  simp only [zero_add, add_apply, smul_apply, smul_eq_mul, Complex.conjCLE_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

private lemma planarWirtingerDeriv_one_add_mul_conj (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ (1 : ℂ) + w * star w) z = star z := by
  rw [planarWirtingerDeriv_eq_fderiv, fderiv_one_add_mul_conj_apply,
    fderiv_one_add_mul_conj_apply]
  change (2 : ℂ)⁻¹ * (z * (starRingEnd ℂ) 1 + star z * 1 -
      I * (z * (starRingEnd ℂ) I + star z * I)) = _
  rw [map_one, Complex.conj_I]
  rw [show I * (z * -I + star z * I) = z * (-(I * I)) + star z * (I * I) by ring, I_mul_I]
  ring

private lemma planarWirtingerDerivBar_one_add_mul_conj :
    planarWirtingerDerivBar (fun w : ℂ ↦ (1 : ℂ) + w * star w) = id := by
  ext z
  rw [planarWirtingerDerivBar_eq_fderiv, fderiv_one_add_mul_conj_apply,
    fderiv_one_add_mul_conj_apply]
  change (2 : ℂ)⁻¹ * (z * (starRingEnd ℂ) 1 + star z * 1 +
      I * (z * (starRingEnd ℂ) I + star z * I)) = z
  rw [map_one, Complex.conj_I]
  rw [show I * (z * -I + star z * I) = z * (-(I * I)) + star z * (I * I) by ring, I_mul_I]
  ring

/-- Explicit non-constant, non-harmonic witness `u(z) = 1 + |z|^2` in `h^p_{1,1}(\mathbb{D})` for
every `1 ≤ p ≤ ∞`, confirming that `IsAdmissibleParams`, `IsAlphaBetaHarmonic`, and
`IsInAlphaBetaHardySpace` are jointly inhabited on a genuine function on `\mathbb{D}`. -/
theorem witness_one_add_norm_sq_in_hardy {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsAdmissibleParams 1 1 ∧
      IsInAlphaBetaHardySpace 1 1 p (fun z ↦ (1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun z : ℂ ↦ (1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)) = fun z ↦ (1 : ℂ) + z * star z := by
    ext z
    rw [show z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) from by
      change z * starRingEnd ℂ z = _
      rw [mul_conj, normSq_eq_norm_sq]]
  have hharm : IsAlphaBetaHarmonic 1 1 (fun z ↦ (1 : ℂ) + z * star z) := by
    refine ⟨contDiff_one_add_mul_conj.contDiffOn.of_le le_top, fun z _ ↦ ?_⟩
    rw [alphaBetaLaplacian_apply, planarWirtingerDerivBar_one_add_mul_conj,
      planarWirtingerDeriv_id', planarWirtingerDeriv_one_add_mul_conj]
    have hns : ((‖z‖ : ℂ) ^ 2) = z * star z := by
      rw [← ofReal_pow]
      change _ = z * starRingEnd ℂ z
      rw [mul_conj, normSq_eq_norm_sq]
    push_cast
    dsimp only [id]
    rw [hns]
    ring
  have hharm' : IsAlphaBetaHarmonic 1 1 (fun z ↦ (1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
    rwa [heq]
  have hbound : ∀ z ∈ openUnitDisk, ‖(1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ 2 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
    have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    have hle : ‖(1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)‖ = 1 + ‖z‖ ^ 2 := by
      rw [show (1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hle]
    nlinarith [norm_nonneg z]
  have hnorm_lt : alphaBetaHardyNorm p (fun z ↦ (1 : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ)) < ⊤ := by
    by_cases hpt : p = ⊤
    · subst hpt
      exact alphaBetaHardyNorm_top_lt_top_iff.mpr ⟨2, by norm_num, hbound⟩
    · refine (alphaBetaHardyNorm_lt_top_iff_of_ne_top hpt).mpr ⟨2, by norm_num, fun r hr ↦ ?_⟩
      have hmeas : AEStronglyMeasurable
          (fun ζ ↦ (1 : ℂ) + ((‖(r : ℂ) * ζ‖ ^ 2 : ℝ) : ℂ)) unitCircleMeasure :=
        (continuous_const.add (continuous_ofReal.comp
          ((continuous_const.mul continuous_id).norm.pow 2))).aestronglyMeasurable
      have hae : ∀ᵐ ζ ∂unitCircleMeasure,
          ‖(1 : ℂ) + ((‖(r : ℂ) * ζ‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖(2 : ℝ)‖ := by
        filter_upwards [ae_mem_unitCircleSet] with ζ hζ
        rw [Real.norm_of_nonneg (by norm_num)]
        apply hbound
        rw [mem_openUnitDisk_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1,
          mem_unitCircleSet_iff.mp hζ, mul_one]
        exact hr.2
      have hconst : eLpNorm (fun _ : ℂ ↦ (2 : ℝ)) p unitCircleMeasure ≤ ENNReal.ofReal 2 := by
        have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
        have hp_prob : IsProbabilityMeasure unitCircleMeasure :=
          isProbabilityMeasure_unitCircleMeasure
        rw [eLpNorm_const (2 : ℝ) hp0 (IsProbabilityMeasure.ne_zero unitCircleMeasure)]
        simp [eNorm_eq_nnNorm]
      exact (eLpNorm_mono_ae hmeas hae).trans hconst
  exact ⟨isAdmissibleParams_one_one, ⟨hharm', hp, hnorm_lt⟩⟩

end Witnesses

end Papers.arxiv_2312_06894
