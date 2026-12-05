module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Tadmor, "Runge-Kutta methods are
   stable", arXiv:2312.15546v1, https://arxiv.org/abs/2312.15546. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2312_15546.WeightedSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.ODE.Linear

/-!
# Core Runge-Kutta Stability Definitions, Semi-Boundedness, and Model Matrices

This module establishes the core continuous-time and discrete-time definitions and foundational
identities for `arXiv:2312.15546v1` (*Runge-Kutta methods are stable*, Eitan Tadmor, 2023) under
standard Lean axioms:

- Semi-bounded and $H$-negative operators ($L^* H + H L \le 2\eta H$ and $L^* H + H L \le 0$ in the
  Loewner order) together with continuous-time ODE energy stability $|\mathbf{y}(t)|_{\ell^2} \le
  K_H e^{\eta t} |\mathbf{y}_0|_{\ell^2}$.
- Explicit $s$-stage Runge-Kutta amplification polynomials (`taylorRKPoly`, `rkPoly1`, `rkPoly2`,
  `rkPoly3`, `rkPoly4`), equivalence between nonlinear `rk4Trajectory` on linear systems and matrix
  polynomial powers, regions of absolute stability $\mathscr{A}_s$, left semi-discs $B_r^-$, and
  the Imaginary Interval Condition.
- Canonical non-periodic model matrices (`nilpotentShift`, `jordanBlock`, `oneSidedDiff`,
  `centeredDiffInterior`) analyzed across Sections 2 and 3.

## Main declarations

- `Papers.«arxiv-2312.15546».semiBounded_iff_re_weightedNumericalRange_le`,
  `Papers.«arxiv-2312.15546».weightedNegative_iff_re_weightedNumericalRange_nonpos`,
  `Papers.«arxiv-2312.15546».norm_exp_smul_le_of_semiBounded`,
  `Papers.«arxiv-2312.15546».norm_exp_smul_le_of_weightedNegative`: semi-boundedness
  characterization and continuous-time ODE $\ell^2$ stability bounds.
- `Papers.«arxiv-2312.15546».taylorRKPoly`, `Papers.«arxiv-2312.15546».rkPoly1`,
  `Papers.«arxiv-2312.15546».rkPoly2`, `Papers.«arxiv-2312.15546».rkPoly3`,
  `Papers.«arxiv-2312.15546».rkPoly4`, `Papers.«arxiv-2312.15546».rkStep`,
  `Papers.«arxiv-2312.15546».rkIterate`, `Papers.«arxiv-2312.15546».absStabilityRegion`,
  `Papers.«arxiv-2312.15546».leftSemiDisc`, `Papers.«arxiv-2312.15546».ImaginaryIntervalCondition`:
  Runge-Kutta polynomial iterations and stability regions.
- `Papers.«arxiv-2312.15546».nilpotentShift`, `Papers.«arxiv-2312.15546».jordanBlock`,
  `Papers.«arxiv-2312.15546».oneSidedDiff`, `Papers.«arxiv-2312.15546».centeredDiffInterior`:
  translation, Jordan, forward-difference, and interior centered-difference matrices.

## Source correspondence

- `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 277–331 (`\label{eq:nonlinear-RK4}`,
  `\label{eq:linear}`, `\label{eq:RK4}`, `\label{eq:RKs}`, `\label{eq:negative}`,
  `\label{eq:stable}`, `\label{eq:stable-RK-scheme}`, `\label{eq:power-boundedness}`).
- `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 384–408 (`\label{def:interval-condition}`,
  `\label{eq:along-iaxis}`, `\label{eq:FE}`, `\label{eq:RK2}`, `\label{eq:RK3}`).
- `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 501–536, 634–641, 819–827 (`\label{eq:Jordan}`,
  `\label{eq:transport}`, `\label{eq:J0}`, `\label{eq:centered}`).

## Formalization notes

1. In Equation (1.4) (`\label{eq:negative}`, line 312; also line 304), the symmetrizer inequality is
   printed as $H_N L_N^\top + L_N H_N \le 0$, whereas the energy derivative along $\dot{y} = L_N y$
   (line 316), the coercivity inequality (line 763), the proof of stability of Runge-Kutta methods
   (line 896), and the initial-boundary value problem symmetrizer calculation (line 1307) all use
   $L_N^* H_N + H_N L_N \le 0$. We formulate weighted negativity and semi-boundedness with
   $L^* H + H L \le 2\eta H$ (`Lᴴ * H + H * L ≤ (2 * η : ℝ) • H`), and prove a $2 \times 2$
   counterexample in `FourierAndIBVP.lean` (`symmetrizer_transposed_order_counterexample`).
2. In Equation (3.13) (`\label{eq:centered}`, line 820), $\mathbb{D}_N^0$ is printed as
   $\frac{1}{\Delta x}(\mathbb{J}_0 - \mathbb{J}_0^\top)$, omitting the factor $1/2$ needed for
   line 828's $W(\Delta t a \mathbb{D}_N^0) = [-i R_N, i R_N]$ with
   $R_N = a \delta \cos(\pi/(N+1))$. `centeredDiffInterior` uses `(2 * Δx)⁻¹`, and
   `CoerciveStability.lean` proves a counterexample to the literal $\Delta x^{-1}$ prefactor
   (`centeredDiffInterior_literal_prefactor_counterexample`, documented in
   `README.md#formalization-notes`).
-/

public section

noncomputable section

open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise Polynomial

namespace Papers.arxiv_2312_15546

/-! ### Semi-Boundedness, Weighted Negativity, and Continuous-Time ODE Stability -/

section SemiBoundedODE

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem re_weightedInner_self_apply_eq {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (L : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    2 * RCLike.re (weightedInner H x (L.toEuclideanLin x)) =
      RCLike.re (weightedInner (Lᴴ * H + H * L) x x) := by
  have h1 : ⟪x, (Lᴴ * H).toEuclideanLin x⟫_ℂ = star ⟪x, (H * L).toEuclideanLin x⟫_ℂ := by
    have hconj : (H * L)ᴴ = Lᴴ * H := by rw [conjTranspose_mul, hH.eq]
    rw [← hconj, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      RCLike.star_def, inner_conj_symm]
  have h2 : weightedInner (Lᴴ * H + H * L) x x =
      ⟪x, (Lᴴ * H).toEuclideanLin x⟫_ℂ + ⟪x, (H * L).toEuclideanLin x⟫_ℂ := by
    rw [weightedInner_apply, map_add, LinearMap.add_apply, inner_add_right]
  have h3 : ⟪x, (H * L).toEuclideanLin x⟫_ℂ = weightedInner H x (L.toEuclideanLin x) := by
    rw [weightedInner_apply, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [h2, h1, h3]
  change 2 * (weightedInner H x (L.toEuclideanLin x)).re =
    (star (weightedInner H x (L.toEuclideanLin x)) +
      weightedInner H x (L.toEuclideanLin x)).re
  simp only [Complex.add_re, RCLike.star_def, Complex.conj_re]
  ring

/-- Characterization of semi-boundedness $L^* H + H L \le 2\eta H$ in terms of the real part of the
$H$-weighted numerical range $W_H(L)$. -/
theorem semiBounded_iff_re_weightedNumericalRange_le {H : Matrix n n ℂ} (hH : H.PosDef)
    (L : Matrix n n ℂ) (η : ℝ) :
    Lᴴ * H + H * L ≤ (2 * η : ℝ) • H ↔
      ∀ z ∈ weightedNumericalRange H L, z.re ≤ η := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  constructor
  · intro hsemi z hz
    rcases mem_weightedNumericalRange_iff.mp hz with ⟨x, hx1, rfl⟩
    have hle := re_weightedInner_le_of_le hsemi x
    have hrhs : RCLike.re (weightedInner ((2 * η : ℝ) • H) x x) = 2 * η := by
      have hmat : ((2 * η : ℝ) • H : Matrix n n ℂ) = ((2 * η : ℝ) : ℂ) • H := by
        ext i j; simp [Complex.real_smul]
      rw [weightedInner_apply, hmat, map_smul, LinearMap.smul_apply,
        inner_smul_right, ← weightedInner_apply]
      change ((2 * η : ℝ) * weightedInner H x x).re = 2 * η
      rw [Complex.re_ofReal_mul]
      have hsq : (weightedInner H x x).re = 1 := by
        change RCLike.re (weightedInner H x x) = 1
        rw [← sq_weightedNorm hH0 x, hx1, one_pow]
      rw [hsq, mul_one]
    have hlhs := re_weightedInner_self_apply_eq hH.isHermitian L x
    change (weightedInner H x (L.toEuclideanLin x)).re ≤ η
    have hre : RCLike.re (weightedInner H x (L.toEuclideanLin x)) =
        (weightedInner H x (L.toEuclideanLin x)).re := rfl
    linarith
  · intro hw
    rw [← sub_nonneg, nonneg_iff_isHermitian_and_re_weightedInner_nonneg]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
        conjTranspose_mul, conjTranspose_conjTranspose, hH.isHermitian.eq,
        conjTranspose_smul, star_trivial, hH.isHermitian.eq, add_comm]
    · have hexp : RCLike.re (weightedInner ((2 * η : ℝ) • H - (Lᴴ * H + H * L)) x x) =
          2 * η * weightedNorm H x ^ 2 -
            2 * RCLike.re (weightedInner H x (L.toEuclideanLin x)) := by
        have hsub : weightedInner ((2 * η : ℝ) • H - (Lᴴ * H + H * L)) x x =
            weightedInner ((2 * η : ℝ) • H) x x - weightedInner (Lᴴ * H + H * L) x x := by
          rw [weightedInner_apply, weightedInner_apply, weightedInner_apply, map_sub,
            LinearMap.sub_apply, inner_sub_right]
        have hsmul : RCLike.re (weightedInner ((2 * η : ℝ) • H) x x) =
            2 * η * weightedNorm H x ^ 2 := by
          have hmat : ((2 * η : ℝ) • H : Matrix n n ℂ) = ((2 * η : ℝ) : ℂ) • H := by
            ext i j; simp [Complex.real_smul]
          rw [weightedInner_apply, hmat, map_smul, LinearMap.smul_apply,
            inner_smul_right, ← weightedInner_apply]
          change ((2 * η : ℝ) * weightedInner H x x).re = 2 * η * weightedNorm H x ^ 2
          rw [Complex.re_ofReal_mul]
          change 2 * η * RCLike.re (weightedInner H x x) = 2 * η * weightedNorm H x ^ 2
          rw [← sq_weightedNorm hH0 x]
        rw [hsub, map_sub, hsmul, ← re_weightedInner_self_apply_eq hH.isHermitian]
      rw [hexp]
      by_cases hx : x = 0
      · simp [hx]
      · have hpos : 0 < weightedNorm H x :=
          lt_of_le_of_ne (weightedNorm_nonneg H x)
            (Ne.symm ((weightedNorm_eq_zero_iff hH x).not.mpr hx))
        let u : EuclideanSpace ℂ n := (weightedNorm H x : ℂ)⁻¹ • x
        have hu1 : weightedNorm H u = 1 := by
          rw [weightedNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
        have hzu := hw _ (mem_weightedNumericalRange_iff.mpr ⟨u, hu1, rfl⟩)
        have hx_eq : x = (weightedNorm H x : ℂ) • u := by
          simp only [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul]
        have hquad : RCLike.re (weightedInner H x (L.toEuclideanLin x)) =
            weightedNorm H x ^ 2 * (weightedInner H u (L.toEuclideanLin u)).re := by
          conv_lhs => rw [hx_eq]
          rw [map_smul, weightedInner_smul_left, weightedInner_smul_right, ← mul_assoc]
          have hc : star (weightedNorm H x : ℂ) * (weightedNorm H x : ℂ) =
              ((weightedNorm H x ^ 2 : ℝ) : ℂ) := by
            simp [RCLike.star_def, pow_two]
          rw [hc]
          exact Complex.re_ofReal_mul _ _
        rw [hquad]
        nlinarith [sq_nonneg (weightedNorm H x)]

/-- Weighted negativity $L^* H + H L \le 0$ holds if and only if $W_H(L)$ lies in the closed left
half-plane $\{z \in \mathbb{C} : \mathrm{Re}\,z \le 0\}$. -/
theorem weightedNegative_iff_re_weightedNumericalRange_nonpos {H : Matrix n n ℂ} (hH : H.PosDef)
    (L : Matrix n n ℂ) :
    Lᴴ * H + H * L ≤ 0 ↔ ∀ z ∈ weightedNumericalRange H L, z.re ≤ 0 := by
  simpa using semiBounded_iff_re_weightedNumericalRange_le hH L 0

private lemma hasDerivAt_re_weightedInner_exp (H L : Matrix n n ℂ) (hH : H.IsHermitian)
    (y₀ : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ RCLike.re (weightedInner H
        ((NormedSpace.exp (s • L)).toEuclideanLin y₀)
        ((NormedSpace.exp (s • L)).toEuclideanLin y₀)))
      (2 * RCLike.re (weightedInner H
        ((NormedSpace.exp (t • L)).toEuclideanLin y₀)
        (L.toEuclideanLin ((NormedSpace.exp (t • L)).toEuclideanLin y₀)))) t := by
  let E : ℝ → Matrix n n ℂ := fun s ↦ NormedSpace.exp (s • L)
  have hE : HasDerivAt E (L * E t) t := hasDerivAt_exp_smul_const' L t
  let evalLin : Matrix n n ℂ →ₗ[ℝ] EuclideanSpace ℂ n :=
    { toFun := fun M ↦ M.toEuclideanLin y₀
      map_add' := fun A B ↦ by simp [LinearMap.add_apply]
      map_smul' := fun r A ↦ by
        have hr : (r • A : Matrix n n ℂ) = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
        rw [hr, map_smul, LinearMap.smul_apply]
        rfl }
  let evalCLM : Matrix n n ℂ →L[ℝ] EuclideanSpace ℂ n :=
    LinearMap.toContinuousLinearMap evalLin
  have hy : HasDerivAt (fun s : ℝ ↦ (E s).toEuclideanLin y₀)
      (L.toEuclideanLin ((E t).toEuclideanLin y₀)) t := by
    have hcomp := evalCLM.hasFDerivAt.comp_hasDerivAt t hE
    have hfn_eq : evalCLM ∘ E = (fun s : ℝ ↦ (E s).toEuclideanLin y₀) := rfl
    have hval : evalCLM (L * E t) = L.toEuclideanLin ((E t).toEuclideanLin y₀) := by
      change (L * E t).toEuclideanLin y₀ = _
      rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hfn_eq, hval] at hcomp
    exact hcomp
  let Hclm : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
    (toEuclideanCLM (n := n) (𝕜 := ℂ) H).restrictScalars ℝ
  have hHy : HasDerivAt (fun s : ℝ ↦ H.toEuclideanLin ((E s).toEuclideanLin y₀))
      (H.toEuclideanLin (L.toEuclideanLin ((E t).toEuclideanLin y₀))) t := by
    have hcomp := Hclm.hasFDerivAt.comp_hasDerivAt t hy
    have hfn_eq : (Hclm ∘ fun s : ℝ ↦ (E s).toEuclideanLin y₀) =
        (fun s : ℝ ↦ H.toEuclideanLin ((E s).toEuclideanLin y₀)) := by
      ext s i
      have h1 : Hclm ((E s).toEuclideanLin y₀) = H.toEuclideanLin ((E s).toEuclideanLin y₀) :=
        toEuclideanCLM_apply H _
      exact congrArg (fun z : EuclideanSpace ℂ n ↦ z i) h1
    have hval : Hclm (L.toEuclideanLin ((E t).toEuclideanLin y₀)) =
        H.toEuclideanLin (L.toEuclideanLin ((E t).toEuclideanLin y₀)) :=
      toEuclideanCLM_apply H _
    rw [hfn_eq, hval] at hcomp
    exact hcomp
  have hprod := hy.inner ℂ hHy
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
  have hfn_eq : (Complex.reCLM ∘ fun s : ℝ ↦ ⟪(E s).toEuclideanLin y₀,
      H.toEuclideanLin ((E s).toEuclideanLin y₀)⟫_ℂ) =
      (fun s : ℝ ↦ RCLike.re (weightedInner H ((E s).toEuclideanLin y₀)
        ((E s).toEuclideanLin y₀))) := by
    ext s
    rw [Function.comp_apply, Complex.reCLM_apply, weightedInner_apply]
    rfl
  rw [hfn_eq] at hre
  convert hre using 1
  simp only [Complex.reCLM_apply, map_add, RCLike.re_to_complex]
  have hsym := weightedInner_conj_symm hH
    (L.toEuclideanLin ((E t).toEuclideanLin y₀)) ((E t).toEuclideanLin y₀)
  have hre_eq : (⟪L.toEuclideanLin ((E t).toEuclideanLin y₀),
      H.toEuclideanLin ((E t).toEuclideanLin y₀)⟫_ℂ).re =
      (⟪(E t).toEuclideanLin y₀,
        H.toEuclideanLin (L.toEuclideanLin ((E t).toEuclideanLin y₀))⟫_ℂ).re := by
    have h1 := congrArg Complex.re hsym
    simp only [weightedInner_apply, RCLike.star_def, Complex.conj_re] at h1
    exact h1
  rw [weightedInner_apply, hre_eq, two_mul]

/-- Continuous-time ODE stability for semi-bounded matrices: if $L^* H + H L \le 2\eta H$ and
$0 < K_H^{-1} I \le H \le K_H I$, then $|\exp(t L) y_0|_{\ell^2} \le K_H e^{\eta t} |y_0|_{\ell^2}$
for all $t \ge 0$. -/
theorem norm_exp_smul_le_of_semiBounded {H : Matrix n n ℂ} {K_H η : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) {L : Matrix n n ℂ}
    (hsemi : Lᴴ * H + H * L ≤ (2 * η : ℝ) • H) {t : ℝ} (ht : 0 ≤ t)
    (y₀ : EuclideanSpace ℂ n) :
    ‖(NormedSpace.exp (t • L)).toEuclideanLin y₀‖ ≤ K_H * Real.exp (η * t) * ‖y₀‖ := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  let E : ℝ → ℝ := fun s ↦ RCLike.re (weightedInner H
    ((NormedSpace.exp (s • L)).toEuclideanLin y₀)
    ((NormedSpace.exp (s • L)).toEuclideanLin y₀))
  let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * η * s) * E s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (Real.exp (-2 * η * s) *
        (2 * RCLike.re (weightedInner H
          ((NormedSpace.exp (s • L)).toEuclideanLin y₀)
          (L.toEuclideanLin ((NormedSpace.exp (s • L)).toEuclideanLin y₀))) -
          2 * η * E s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -2 * η * r) (-2 * η * 1) s :=
      (hasDerivAt_id s).const_mul (-2 * η)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * η * r))
        (Real.exp (-2 * η * s) * (-2 * η)) s := by
      simpa using HasDerivAt.exp hlin
    have hmul := hexp.mul (hasDerivAt_re_weightedInner_exp H L hH.isHermitian y₀ s)
    convert hmul using 1
    ring
  have hg_anti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hg_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hg_deriv s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    let ys := (NormedSpace.exp (s • L)).toEuclideanLin y₀
    have hle := re_weightedInner_le_of_le hsemi ys
    have hrhs : RCLike.re (weightedInner ((2 * η : ℝ) • H) ys ys) = 2 * η * E s := by
      have hmat : ((2 * η : ℝ) • H : Matrix n n ℂ) = ((2 * η : ℝ) : ℂ) • H := by
        ext i j; simp [Complex.real_smul]
      rw [weightedInner_apply, hmat, map_smul, LinearMap.smul_apply,
        inner_smul_right, ← weightedInner_apply]
      exact Complex.re_ofReal_mul (2 * η) (weightedInner H ys ys)
    rw [← re_weightedInner_self_apply_eq hH.isHermitian L ys, hrhs] at hle
    linarith
  have hgt : g t ≤ g 0 := hg_anti ht
  have hg0 : g 0 = weightedNorm H y₀ ^ 2 := by
    have hexp0 : (NormedSpace.exp ((0 : ℝ) • L)).toEuclideanLin y₀ = y₀ := by
      rw [zero_smul, NormedSpace.exp_zero, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    simp only [g, E, mul_zero, Real.exp_zero, one_mul, hexp0, ← sq_weightedNorm hH0 y₀]
  have hEt : E t ≤ Real.exp (2 * η * t) * weightedNorm H y₀ ^ 2 := by
    rw [hg0] at hgt
    have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (2 * η * t)).le
    have hexp_cancel : Real.exp (2 * η * t) * (Real.exp (-2 * η * t) * E t) = E t := by
      rw [← mul_assoc, ← Real.exp_add]
      have hz : 2 * η * t + -2 * η * t = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    dsimp only [g] at hmul
    rw [hexp_cancel] at hmul
    exact hmul
  have hw_t : weightedNorm H ((NormedSpace.exp (t • L)).toEuclideanLin y₀) ≤
      Real.exp (η * t) * weightedNorm H y₀ := by
    have hsq : weightedNorm H ((NormedSpace.exp (t • L)).toEuclideanLin y₀) ^ 2 ≤
        (Real.exp (η * t) * weightedNorm H y₀) ^ 2 := by
      rw [sq_weightedNorm hH0, mul_pow, ← Real.exp_nat_mul]
      convert hEt using 2
      ring_nf
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (weightedNorm_nonneg H _),
      Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (weightedNorm_nonneg H _))] at h
  calc ‖(NormedSpace.exp (t • L)).toEuclideanLin y₀‖
      ≤ Real.sqrt K_H * weightedNorm H ((NormedSpace.exp (t • L)).toEuclideanLin y₀) :=
        norm_le_sqrt_mul_weightedNorm hK hlo _
    _ ≤ Real.sqrt K_H * (Real.exp (η * t) * weightedNorm H y₀) :=
        mul_le_mul_of_nonneg_left hw_t (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt K_H * (Real.exp (η * t) * (Real.sqrt K_H * ‖y₀‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (weightedNorm_le_sqrt_mul_norm hK.le hH0 hhi y₀)
            (Real.exp_pos _).le)
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt K_H * Real.sqrt K_H) * Real.exp (η * t) * ‖y₀‖ := by ring
    _ = K_H * Real.exp (η * t) * ‖y₀‖ := by rw [Real.mul_self_sqrt hK.le]

/-- Continuous-time ODE stability for $H$-negative matrices (`\label{eq:stable}`): if
$L^* H + H L \le 0$ and $0 < K_H^{-1} I \le H \le K_H I$, then
$|\exp(t L) y_0|_{\ell^2} \le K_H |y_0|_{\ell^2}$ for all $t \ge 0$. -/
theorem norm_exp_smul_le_of_weightedNegative {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) {L : Matrix n n ℂ}
    (hneg : Lᴴ * H + H * L ≤ 0) {t : ℝ} (ht : 0 ≤ t) (y₀ : EuclideanSpace ℂ n) :
    ‖(NormedSpace.exp (t • L)).toEuclideanLin y₀‖ ≤ K_H * ‖y₀‖ := by
  simpa using norm_exp_smul_le_of_semiBounded hH hK hlo hhi (η := 0) (by simpa using hneg) ht y₀

end SemiBoundedODE

/-! ### Explicit Runge-Kutta Polynomials, Stability Regions, and Discrete Trajectories -/

section RungeKuttaDefs

/-- Truncated exponential polynomial $\sum_{k=0}^s \frac{z^k}{k!} \in \mathbb{R}[X]$ for an
$s$-stage $s$-th order explicit Runge-Kutta method. -/
def taylorRKPoly (s : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (s + 1), Polynomial.C ((k.factorial : ℝ)⁻¹) * Polynomial.X ^ k

theorem taylorRKPoly_def (s : ℕ) :
    taylorRKPoly s =
      ∑ k ∈ Finset.range (s + 1), Polynomial.C ((k.factorial : ℝ)⁻¹) * Polynomial.X ^ k := by rfl

@[simp]
theorem coeff_taylorRKPoly (s k : ℕ) :
    (taylorRKPoly s).coeff k = if k ≤ s then (k.factorial : ℝ)⁻¹ else 0 := by
  rw [taylorRKPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  simp [Finset.mem_range]

/-- Amplification polynomial $\mathcal{P}_1(z) = 1 + z$ of the 1-stage Forward Euler method
(`\label{eq:FE}`). -/
def rkPoly1 : ℝ[X] := taylorRKPoly 1

/-- Amplification polynomial $\mathcal{P}_2(z) = 1 + z + \frac{1}{2} z^2$ of the 2-stage Heun
method (`\label{eq:RK2}`). -/
def rkPoly2 : ℝ[X] := taylorRKPoly 2

/-- Amplification polynomial $\mathcal{P}_3(z) = 1 + z + \frac{1}{2} z^2 + \frac{1}{6} z^3$ of the
3-stage Kutta method (`\label{eq:RK3}`). -/
def rkPoly3 : ℝ[X] := taylorRKPoly 3

/-- Amplification polynomial
$\mathcal{P}_4(z) = 1 + z + \frac{1}{2} z^2 + \frac{1}{6} z^3 + \frac{1}{24} z^4$ of the classical
4-stage Runge-Kutta method (`\label{eq:RK4}`). -/
def rkPoly4 : ℝ[X] := taylorRKPoly 4

theorem rkPoly1_def : rkPoly1 = taylorRKPoly 1 := by rfl
theorem rkPoly2_def : rkPoly2 = taylorRKPoly 2 := by rfl
theorem rkPoly3_def : rkPoly3 = taylorRKPoly 3 := by rfl
theorem rkPoly4_def : rkPoly4 = taylorRKPoly 4 := by rfl

theorem rkPoly1_eq : rkPoly1 = 1 + Polynomial.X := by
  ext k
  rcases k with _ | _ | k <;>
    simp [rkPoly1_def, coeff_taylorRKPoly, Polynomial.coeff_one, Polynomial.coeff_X]

theorem rkPoly2_eq :
    rkPoly2 = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k <;>
    simp [rkPoly2_def, coeff_taylorRKPoly, Polynomial.coeff_one, Polynomial.coeff_X, Nat.factorial]

theorem rkPoly3_eq :
    rkPoly3 = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3 := by
  ext k
  rcases k with _ | _ | _ | _ | k <;>
    simp [rkPoly3_def, coeff_taylorRKPoly, Polynomial.coeff_one, Polynomial.coeff_X, Nat.factorial]

theorem rkPoly4_eq :
    rkPoly4 = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 24 : ℝ) * Polynomial.X ^ 4 := by
  ext k
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp [rkPoly4_def, coeff_taylorRKPoly, Polynomial.coeff_one, Polynomial.coeff_X, Nat.factorial]

@[simp]
theorem aeval_rkPoly1 {A : Type*} [Semiring A] [Algebra ℝ A] (z : A) :
    Polynomial.aeval z rkPoly1 = 1 + z := by
  simp [rkPoly1_eq]

@[simp]
theorem aeval_rkPoly2 {A : Type*} [Semiring A] [Algebra ℝ A] (z : A) :
    Polynomial.aeval z rkPoly2 = 1 + z + (1 / 2 : ℝ) • z ^ 2 := by
  simp [rkPoly2_eq, Algebra.smul_def]

@[simp]
theorem aeval_rkPoly3 {A : Type*} [Semiring A] [Algebra ℝ A] (z : A) :
    Polynomial.aeval z rkPoly3 = 1 + z + (1 / 2 : ℝ) • z ^ 2 + (1 / 6 : ℝ) • z ^ 3 := by
  simp [rkPoly3_eq, Algebra.smul_def]

@[simp]
theorem aeval_rkPoly4 {A : Type*} [Semiring A] [Algebra ℝ A] (z : A) :
    Polynomial.aeval z rkPoly4 =
      1 + z + (1 / 2 : ℝ) • z ^ 2 + (1 / 6 : ℝ) • z ^ 3 + (1 / 24 : ℝ) • z ^ 4 := by
  simp [rkPoly4_eq, Algebra.smul_def]

/-- Region of absolute stability $\mathscr{A}_P = \{z \in \mathbb{C} : |P(z)| \le 1\}$ associated
with an explicit Runge-Kutta polynomial $P \in \mathbb{R}[X]$ (`\label{eq:absolute-stability}`). -/
def absStabilityRegion (P : ℝ[X]) : Set ℂ :=
  {z : ℂ | ‖Polynomial.aeval z P‖ ≤ 1}

theorem absStabilityRegion_def (P : ℝ[X]) :
    absStabilityRegion P = {z : ℂ | ‖Polynomial.aeval z P‖ ≤ 1} := by rfl

@[simp, grind =]
theorem mem_absStabilityRegion_iff {P : ℝ[X]} {z : ℂ} :
    z ∈ absStabilityRegion P ↔ ‖Polynomial.aeval z P‖ ≤ 1 := by rfl

/-- Closed left semi-disc $B_r^- = \{z \in \mathbb{C} : \mathrm{Re}\,z \le 0 \land |z| \le r\}$
inscribed in the left half-plane (`\label{eq:BCsinAs}`). -/
def leftSemiDisc (r : ℝ) : Set ℂ :=
  {z : ℂ | z.re ≤ 0 ∧ ‖z‖ ≤ r}

theorem leftSemiDisc_def (r : ℝ) :
    leftSemiDisc r = {z : ℂ | z.re ≤ 0 ∧ ‖z‖ ≤ r} := by rfl

@[simp, grind =]
theorem mem_leftSemiDisc_iff {r : ℝ} {z : ℂ} :
    z ∈ leftSemiDisc r ↔ z.re ≤ 0 ∧ ‖z‖ ≤ r := by rfl

theorem leftSemiDisc_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    leftSemiDisc r₁ ⊆ leftSemiDisc r₂ :=
  fun _ hz ↦ by
    rw [mem_leftSemiDisc_iff] at hz ⊢
    exact ⟨hz.1, hz.2.trans hr⟩

theorem convex_leftSemiDisc (r : ℝ) :
    Convex ℝ (leftSemiDisc r) := by
  rw [leftSemiDisc_def]
  have h1 : Convex ℝ {z : ℂ | z.re ≤ 0} :=
    convex_halfSpace_le Complex.reLm.isLinear 0
  have h2 : Convex ℝ {z : ℂ | ‖z‖ ≤ r} := by
    simpa [Metric.closedBall] using convex_closedBall (0 : ℂ) r
  exact h1.inter h2

/-- Imaginary Interval Condition with explicit radius $R > 0$ (`\label{def:interval-condition}`,
`\label{eq:along-iaxis}`): $R > 0$ and $|P(i\sigma)| \le 1$ for all $\sigma \in [-R, R]$. -/
def ImaginaryIntervalConditionAt (P : ℝ[X]) (R : ℝ) : Prop :=
  0 < R ∧ ∀ σ ∈ Set.Icc (-R) R, ‖Polynomial.aeval (Complex.I * (σ : ℂ)) P‖ ≤ 1

theorem imaginaryIntervalConditionAt_def (P : ℝ[X]) (R : ℝ) :
    ImaginaryIntervalConditionAt P R =
      (0 < R ∧ ∀ σ ∈ Set.Icc (-R) R, ‖Polynomial.aeval (Complex.I * (σ : ℂ)) P‖ ≤ 1) := by rfl

@[simp, grind =]
theorem imaginaryIntervalConditionAt_iff {P : ℝ[X]} {R : ℝ} :
    ImaginaryIntervalConditionAt P R ↔
      0 < R ∧ ∀ σ ∈ Set.Icc (-R) R, ‖Polynomial.aeval (Complex.I * (σ : ℂ)) P‖ ≤ 1 := by rfl

/-- Existential Imaginary Interval Condition (`\label{def:interval-condition}`): there exists
$R > 0$ such that $[-i R, i R] \subseteq \mathscr{A}_P$. -/
def ImaginaryIntervalCondition (P : ℝ[X]) : Prop :=
  ∃ R : ℝ, ImaginaryIntervalConditionAt P R

theorem imaginaryIntervalCondition_def (P : ℝ[X]) :
    ImaginaryIntervalCondition P = ∃ R : ℝ, ImaginaryIntervalConditionAt P R := by rfl

@[simp, grind =]
theorem imaginaryIntervalCondition_iff {P : ℝ[X]} :
    ImaginaryIntervalCondition P ↔ ∃ R : ℝ, ImaginaryIntervalConditionAt P R := by rfl

section MatrixSteps

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Single-step amplification matrix $P(\Delta t \cdot L) \in M_n(\mathbb{C})$ of an explicit
Runge-Kutta scheme (`\label{eq:RKs}`). -/
def rkStep (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) : Matrix n n ℂ :=
  Polynomial.aeval (Δt • L) P

theorem rkStep_def (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) :
    rkStep P Δt L = Polynomial.aeval (Δt • L) P := by rfl

@[simp, grind =]
theorem rkStep_apply (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) :
    rkStep P Δt L = Polynomial.aeval (Δt • L) P := by rfl

/-- Discrete Runge-Kutta trajectory $u_m = P(\Delta t \cdot L)^m u_0$ solving
$u_{m+1} = P(\Delta t \cdot L) u_m$ from initial vector $u_0$ (`\label{eq:RKs}`). -/
def rkIterate (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    EuclideanSpace ℂ n :=
  ((rkStep P Δt L) ^ m).toEuclideanLin u₀

theorem rkIterate_def (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) :
    rkIterate P Δt L u₀ = fun m ↦ ((rkStep P Δt L) ^ m).toEuclideanLin u₀ := by rfl

theorem rkIterate_apply (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n)
    (m : ℕ) :
    rkIterate P Δt L u₀ m = ((rkStep P Δt L) ^ m).toEuclideanLin u₀ := by rfl

@[simp]
theorem rkIterate_zero (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) :
    rkIterate P Δt L u₀ 0 = u₀ := by
  rw [rkIterate_apply, pow_zero, toEuclideanLin, toLpLin_one, LinearMap.id_apply]

@[simp]
theorem rkIterate_succ (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    rkIterate P Δt L u₀ (m + 1) = (rkStep P Δt L).toEuclideanLin (rkIterate P Δt L u₀ m) := by
  rw [rkIterate_apply, rkIterate_apply, pow_succ', toEuclideanLin, toLpLin_mul_same,
    LinearMap.comp_apply]

theorem norm_rkIterate_le (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n)
    (m : ℕ) :
    ‖rkIterate P Δt L u₀ m‖ ≤ ‖(rkStep P Δt L) ^ m‖ * ‖u₀‖ := by
  rw [rkIterate_apply, ← toEuclideanCLM_apply, ← l2_opNorm_toEuclideanCLM]
  exact (toEuclideanCLM (n := n) (𝕜 := ℂ) ((rkStep P Δt L) ^ m)).le_opNorm u₀

/-- Reduction of the nonlinear 4-stage Runge-Kutta method (`\label{eq:nonlinear-RK4}`) on an
autonomous linear ODE $\dot{y} = L y$ (`\label{eq:linear}`) to the polynomial iteration
$u_m = \mathcal{P}_4(\Delta t \cdot L)^m u_0$ (`\label{eq:RK4}`). -/
theorem rk4Trajectory_linear_eq_rkIterate (L : Matrix n n ℂ) (Δt t₀ : ℝ)
    (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    rk4Trajectory (fun _ y ↦ L.toEuclideanLin y) Δt t₀ u₀ m =
      rkIterate rkPoly4 Δt L u₀ m := by
  induction m with
  | zero => simp [rk4Trajectory_zero]
  | succ m ih =>
    rw [rk4Trajectory_succ, ih, rkIterate_succ]
    set v := rkIterate rkPoly4 Δt L u₀ m
    let Lr : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n :=
      L.toEuclideanLin.restrictScalars ℝ
    have hstep := rk4Step_linearMap_autonomous Lr Δt (t₀ + (m : ℝ) * Δt) v
    have hLr_eq : (fun (_ : ℝ) (z : EuclideanSpace ℂ n) ↦ Lr z) =
        (fun _ y ↦ L.toEuclideanLin y) := rfl
    rw [hLr_eq] at hstep
    rw [hstep]
    have hL2 : ∀ w : EuclideanSpace ℂ n,
        (L ^ 2).toEuclideanLin w = L.toEuclideanLin (L.toEuclideanLin w) := fun w ↦ by
      rw [sq, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    have hL3 : ∀ w : EuclideanSpace ℂ n, (L ^ 3).toEuclideanLin w =
        L.toEuclideanLin (L.toEuclideanLin (L.toEuclideanLin w)) := fun w ↦ by
      rw [pow_succ, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      exact hL2 (L.toEuclideanLin w)
    have hL4 : ∀ w : EuclideanSpace ℂ n, (L ^ 4).toEuclideanLin w =
        L.toEuclideanLin (L.toEuclideanLin (L.toEuclideanLin (L.toEuclideanLin w))) := fun w ↦ by
      rw [pow_succ, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      exact hL3 (L.toEuclideanLin w)
    have hsmul_mat : ∀ (r : ℝ) (M : Matrix n n ℂ) (w : EuclideanSpace ℂ n),
        (r • M).toEuclideanLin w = r • M.toEuclideanLin w := fun r M w ↦ by
      have hr : (r • M : Matrix n n ℂ) = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]
      rw [hr, map_smul, LinearMap.smul_apply]
      rfl
    have h1_mat : (1 : Matrix n n ℂ).toEuclideanLin v = v := by
      rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    rw [rkStep_apply, aeval_rkPoly4]
    simp only [map_add, LinearMap.add_apply, h1_mat, hsmul_mat, smul_pow, smul_smul, hL2, hL3, hL4]
    change v + Δt • L.toEuclideanLin v + (Δt ^ 2 / 2 : ℝ) • L.toEuclideanLin (L.toEuclideanLin v) +
        (Δt ^ 3 / 6 : ℝ) • L.toEuclideanLin (L.toEuclideanLin (L.toEuclideanLin v)) +
        (Δt ^ 4 / 24 : ℝ) •
          L.toEuclideanLin (L.toEuclideanLin (L.toEuclideanLin (L.toEuclideanLin v))) = _
    have hs2 : Δt ^ 2 / 2 = 1 / 2 * Δt ^ 2 := by ring
    have hs3 : Δt ^ 3 / 6 = 1 / 6 * Δt ^ 3 := by ring
    have hs4 : Δt ^ 4 / 24 = 1 / 24 * Δt ^ 4 := by ring
    rw [hs2, hs3, hs4]

end MatrixSteps

end RungeKuttaDefs

/-! ### Canonical Non-Periodic Model Matrices (`\bbJ_0`, `\bbJ_q`, `\bbD_N^+`, `\bbD_N^0`) -/

section ModelMatrices

/-- The $N \times N$ nilpotent superdiagonal translation matrix $\mathbb{J}_0$ with ones on the
first superdiagonal (`\label{eq:J0}`). -/
def nilpotentShift (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

@[simp, grind =]
theorem nilpotentShift_apply (N : ℕ) (i j : Fin N) :
    nilpotentShift N i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by rfl

theorem nilpotentShift_def (N : ℕ) :
    nilpotentShift N = Matrix.of (fun i j : Fin N ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) := by
  ext i j
  rw [nilpotentShift_apply, Matrix.of_apply]

/-- Parameterized $N \times N$ Jordan block $\mathbb{J}_q = -q I + (1 + q) \mathbb{J}_0$
(`\label{eq:Jordan}`). -/
def jordanBlock (N : ℕ) (q : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (-q : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) + (1 + q : ℝ) • nilpotentShift N

theorem jordanBlock_def (N : ℕ) (q : ℝ) :
    jordanBlock N q =
      (-q : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) + (1 + q : ℝ) • nilpotentShift N := by rfl

/-- One-sided forward-difference transport operator
$\mathbb{D}_N^+ = \frac{1}{\Delta x}(-I + \mathbb{J}_0)$ (`\label{eq:transport}`). -/
def oneSidedDiff (N : ℕ) (Δx : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (Δx⁻¹ : ℝ) • (-(1 : Matrix (Fin N) (Fin N) ℂ) + nilpotentShift N)

theorem oneSidedDiff_def (N : ℕ) (Δx : ℝ) :
    oneSidedDiff N Δx =
      (Δx⁻¹ : ℝ) • (-(1 : Matrix (Fin N) (Fin N) ℂ) + nilpotentShift N) := by rfl

/-- Interior skew-symmetric centered-difference operator
$\mathbb{D}_N^0 = \frac{1}{2 \Delta x}(\mathbb{J}_0 - \mathbb{J}_0^*)$ (`\label{eq:centered}`,
using the $\frac{1}{2\Delta x}$ scaling matching line 828 rather than the $\frac{1}{\Delta x}$
typo printed at line 820). -/
def centeredDiffInterior (N : ℕ) (Δx : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((2 * Δx)⁻¹ : ℝ) • (nilpotentShift N - (nilpotentShift N)ᴴ)

theorem centeredDiffInterior_def (N : ℕ) (Δx : ℝ) :
    centeredDiffInterior N Δx =
      ((2 * Δx)⁻¹ : ℝ) • (nilpotentShift N - (nilpotentShift N)ᴴ) := by rfl

end ModelMatrices

end Papers.arxiv_2312_15546
