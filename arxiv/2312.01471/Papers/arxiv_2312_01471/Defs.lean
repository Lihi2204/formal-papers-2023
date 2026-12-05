module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "Nonstandard finite
   difference methods preserving general quadratic Lyapunov functions", arXiv:2312.01471v1,
   https://arxiv.org/abs/2312.01471. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.NumericalAnalysis.TimeIntegration.NonstandardFiniteDifference

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Definitions and Core Properties for Quadratic-Lyapunov-Preserving NSFD Schemes

This module formalizes the foundational definitions, algebraic identities, norm bounds,
smoothness and Fréchet-derivative formulas, radial unboundedness, implicit-to-explicit step
equivalence, and critical weight thresholds from `arXiv:2312.01471v1`
(`HoangMT_NSFD_LyapunovFunctions.tex`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2312.01471».IsEquilibrium`: equilibrium condition $f(y^*) = 0$ on
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-2312.01471».quadLyapunov`, `Papers.«arxiv-2312.01471».quadLyapunovDeriv`:
  general diagonal-weighted quadratic Lyapunov function
  $V_{\mathrm{QLF}}(y) = \sum_{i=1}^n \alpha_i (y_i - y_i^*)^2$ and its Lie derivative
  $\dot{V}_{\mathrm{QLF}}(y) = 2 \sum_{i=1}^n \alpha_i (y_i - y_i^*) f_i(y)$, together with
  positive-definiteness, sharp Euclidean norm bounds, $C^\infty$ smoothness, Fréchet derivative
  identification, and radial unboundedness along `Bornology.cobounded`.
- `Papers.«arxiv-2312.01471».discreteLyapunovDiff`,
  `Papers.«arxiv-2312.01471».PreservesDiscreteLyapunov`: one-step Lyapunov variation
  $\Delta V(y) = V(\Phi(\Delta t, y)) - V(y)$ and preservation of a discrete Lyapunov function
  for all step sizes $\Delta t > 0$.
- `Papers.«arxiv-2312.01471».nsfdRhsApprox`, `Papers.«arxiv-2312.01471».IsNsfdImplicitStep`,
  `Papers.«arxiv-2312.01471».nsfdStep`, `Papers.«arxiv-2312.01471».nsfdTrajectory`: weighted
  non-local right-hand-side approximation, implicit NSFD difference equation, explicit resolved
  NSFD one-step map, and discrete trajectory, together with consistency, implicit-explicit
  equivalence (`one_add_mul_tau_pos`), and equilibrium continuity.
- `Papers.«arxiv-2312.01471».tauL`, `Papers.«arxiv-2312.01471».tauStar`,
  `Papers.«arxiv-2312.01471».tauStarMax`: critical Lyapunov-preservation weight threshold
  $\tau_L(y)$ and coordinatewise/uniform positivity-preservation weight thresholds $\tau_i^*(y)$
  and $\max_i \tau_i^*(y)$.

## Source correspondence

- `\eqref{eq:1}` (L116–122): autonomous ODE system $\dot{y}(t) = f(y(t))$ on $\mathbb{R}^n$ and
  equilibrium condition $f(y^*) = 0$ (`IsEquilibrium`).
- `\eqref{eq:3}` (L140–143) and `\eqref{eq:5}` (L155–158): general one-step method
  $y^{k+1} = \Phi(\Delta t, y^k)$, discrete variation $\Delta V(y^k)$, and unconditional
  discrete Lyapunov preservation (`discreteLyapunovDiff`, `PreservesDiscreteLyapunov`).
- `\eqref{eq:4}` (L151–154) and `\eqref{eq:6}` (L171–173): general quadratic Lyapunov function
  $V_{\mathrm{QLF}}$ and its Lie derivative $\dot{V}_{\mathrm{QLF}}$ (`quadLyapunov`,
  `quadLyapunovDeriv`, `fderiv_quadLyapunov_apply`, `tendsto_norm_quadLyapunov_cobounded`).
- `\eqref{eq:7}`–`\eqref{eq:10}` (L178–197): NSFD denominator function
  (`NumericalAnalysis.IsNsfdDenominator`), weighted non-local right-hand side (`nsfdRhsApprox`),
  implicit NSFD scheme (`IsNsfdImplicitStep`), explicit update (`nsfdStep`), and equivalence
  (`isNsfdImplicitStep_iff_eq_nsfdStep`).
- `\eqref{eq:10new}` (L203–205) and Remark at L258–260: critical Lyapunov weight $\tau_L(y)$
  and its nonnegativity (`tauL`, `tauL_nonneg`).
- `\eqref{eq:17}` (L532–534) and `\eqref{eq:19}`–`\eqref{eq:19a}` (L545–557): nonnegative
  orthant $\mathbb{R}_+^n$ (`ODE.nonnegOrthant (Fin n)`) and critical positivity weights
  (`tauStar`, `tauStarMax`).
-/

public section

namespace Papers.arxiv_2312_01471

open Filter Topology

/-! ### Equilibrium points -/

/-- A state $y^* \in \mathbb{R}^n$ is an equilibrium point of the autonomous vector field
$f : \mathbb{R}^n \to \mathbb{R}^n$ if $f(y^*) = 0$. -/
def IsEquilibrium {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  f yStar = 0

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium f yStar = (f yStar = 0) := by
  rfl

/-- Characterization of `IsEquilibrium` as vanishing of the vector field. -/
@[simp, grind =]
theorem isEquilibrium_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin n)} :
    IsEquilibrium f yStar ↔ f yStar = 0 := by
  rfl

/-- Coordinatewise vanishing of $f$ at an equilibrium point. -/
theorem IsEquilibrium.apply_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin n)} (hf : IsEquilibrium f yStar) (i : Fin n) :
    f yStar i = 0 := by
  rw [isEquilibrium_iff.mp hf]
  rfl

/-! ### General quadratic Lyapunov function and its Lie derivative -/

/-- The general diagonal-weighted quadratic Lyapunov function
$$V_{\mathrm{QLF}}(y) = \sum_{i=1}^n \alpha_i (y_i - y_i^*)^2$$
centered at $y^* \in \mathbb{R}^n$ with coordinate weights
$\alpha : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def quadLyapunov {n : ℕ} (α : Fin n → ℝ) (yStar y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, α i * (y i - yStar i) ^ 2

/-- Function-level unfolding of `quadLyapunov`. -/
theorem quadLyapunov_def {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov α yStar = fun y ↦ ∑ i : Fin n, α i * (y i - yStar i) ^ 2 := by
  rfl

/-- Pointwise evaluation of `quadLyapunov`. -/
@[simp, grind =]
theorem quadLyapunov_apply {n : ℕ} (α : Fin n → ℝ) (yStar y : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov α yStar y = ∑ i : Fin n, α i * (y i - yStar i) ^ 2 := by
  rfl

/-- The quadratic Lyapunov function vanishes at its center $y^*$. -/
theorem quadLyapunov_self {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov α yStar yStar = 0 := by
  simp

/-- Nonnegativity of `quadLyapunov` under nonnegative weights $\alpha_i \ge 0$. -/
theorem quadLyapunov_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 ≤ α i)
    (yStar y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadLyapunov α yStar y := by
  rw [quadLyapunov_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (sq_nonneg _)

/-- Strict positivity of `quadLyapunov` away from $y^*$ under positive weights $\alpha_i > 0$. -/
theorem quadLyapunov_pos_of_ne {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 < α i)
    {yStar y : EuclideanSpace ℝ (Fin n)} (hne : y ≠ yStar) :
    0 < quadLyapunov α yStar y := by
  have hex : ∃ j : Fin n, y j ≠ yStar j := by
    by_contra! h
    exact hne (PiLp.ext h)
  rcases hex with ⟨j, hj⟩
  rw [quadLyapunov_apply]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hα i).le (sq_nonneg _))
    ⟨j, Finset.mem_univ j, mul_pos (hα j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))⟩

/-- Under positive weights $\alpha_i > 0$, `quadLyapunov` vanishes if and only if $y = y^*$. -/
theorem quadLyapunov_eq_zero_iff {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 < α i)
    {yStar y : EuclideanSpace ℝ (Fin n)} :
    quadLyapunov α yStar y = 0 ↔ y = yStar := by
  constructor
  · intro h
    by_contra hne
    exact (quadLyapunov_pos_of_ne hα hne).ne' h
  · rintro rfl
    exact quadLyapunov_self α y

private theorem norm_sub_sq_eq_sum_sq {n : ℕ} (y yStar : EuclideanSpace ℝ (Fin n)) :
    ‖y - yStar‖ ^ 2 = ∑ i : Fin n, (y i - yStar i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- Lower quadratic Euclidean norm bound
$(\min_i \alpha_i) \|y - y^*\|^2 \le V_{\mathrm{QLF}}(y)$ in positive dimension. -/
theorem inf'_mul_norm_sub_sq_le_quadLyapunov {n : ℕ} [NeZero n] (α : Fin n → ℝ)
    (yStar y : EuclideanSpace ℝ (Fin n)) :
    (Finset.univ.inf' Finset.univ_nonempty α) * ‖y - yStar‖ ^ 2 ≤ quadLyapunov α yStar y := by
  rw [norm_sub_sq_eq_sum_sq, Finset.mul_sum, quadLyapunov_apply]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le α (Finset.mem_univ i)) (sq_nonneg _)

/-- Upper quadratic Euclidean norm bound
$V_{\mathrm{QLF}}(y) \le (\max_i \alpha_i) \|y - y^*\|^2$ in positive dimension. -/
theorem quadLyapunov_le_sup'_mul_norm_sub_sq {n : ℕ} [NeZero n] (α : Fin n → ℝ)
    (yStar y : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov α yStar y ≤ (Finset.univ.sup' Finset.univ_nonempty α) * ‖y - yStar‖ ^ 2 := by
  rw [norm_sub_sq_eq_sum_sq, Finset.mul_sum, quadLyapunov_apply]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' α (Finset.mem_univ i)) (sq_nonneg _)

/-- Smoothness of `quadLyapunov` of arbitrary order $m \in \mathbb{N}_\infty^\omega$. -/
theorem contDiff_quadLyapunov {n : ℕ} {m : WithTop ℕ∞} (α : Fin n → ℝ)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (quadLyapunov α yStar) := by
  rw [quadLyapunov_def]
  refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
  exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).sub
    contDiff_const).pow 2

/-- Smoothness ($C^1$) of `quadLyapunov`. -/
theorem contDiff_one_quadLyapunov {n : ℕ} (α : Fin n → ℝ)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (quadLyapunov α yStar) :=
  contDiff_quadLyapunov α yStar

/-- Continuity of `quadLyapunov`. -/
theorem continuous_quadLyapunov {n : ℕ} (α : Fin n → ℝ)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    Continuous (quadLyapunov α yStar) :=
  (contDiff_quadLyapunov (m := 0) α yStar).continuous

/-- Radial unboundedness of `quadLyapunov`: when $\alpha_i > 0$ for all $i$,
$V_{\mathrm{QLF}}(y) \to +\infty$ along the cobounded filter on $\mathbb{R}^n$. -/
theorem tendsto_quadLyapunov_cobounded {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 < α i)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    Tendsto (quadLyapunov α yStar) (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hbot : Bornology.cobounded (EuclideanSpace ℝ (Fin 0)) = ⊥ := by
      rw [Bornology.cobounded_eq_bot_iff, ← Bornology.isBounded_univ]
      exact isBounded_iff_forall_norm_le.mpr ⟨0, fun x _ ↦ by
        rw [Subsingleton.elim x 0, norm_zero]⟩
    rw [hbot]
    exact tendsto_bot
  · have : NeZero n := ⟨hn⟩
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty α
    have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hα i
    have hnorm_sub :
        Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - yStar‖)
          (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop := by
      have hshift :
          Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ - ‖yStar‖)
            (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
        tendsto_norm_cobounded_atTop.atTop_add tendsto_const_nhds
      exact tendsto_atTop_mono (fun y ↦ norm_sub_norm_le y yStar) hshift
    have hsq :
        Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - yStar‖ ^ 2)
          (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hnorm_sub
    have hcmul :
        Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ c * ‖y - yStar‖ ^ 2)
          (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
      Tendsto.const_mul_atTop hc hsq
    exact tendsto_atTop_mono (inf'_mul_norm_sub_sq_le_quadLyapunov α yStar) hcmul

/-- Norm radial unboundedness of `quadLyapunov`: when $\alpha_i > 0$ for all $i$,
$\|V_{\mathrm{QLF}}(y)\| \to +\infty$ along the cobounded filter on $\mathbb{R}^n$. -/
theorem tendsto_norm_quadLyapunov_cobounded {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 < α i)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun y ↦ ‖quadLyapunov α yStar y‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop := by
  refine tendsto_atTop_mono (fun y ↦ ?_) (tendsto_quadLyapunov_cobounded hα yStar)
  rw [Real.norm_eq_abs]
  exact le_abs_self _

/-- The formal Lie derivative of `quadLyapunov` along a vector field
$f : \mathbb{R}^n \to \mathbb{R}^n$:
$$\dot{V}_{\mathrm{QLF}}(y) = 2 \sum_{i=1}^n \alpha_i (y_i - y_i^*) f_i(y).$$ -/
def quadLyapunovDeriv {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * ∑ i : Fin n, α i * (y i - yStar i) * f y i

/-- Function-level unfolding of `quadLyapunovDeriv`. -/
theorem quadLyapunovDeriv_def {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    quadLyapunovDeriv α yStar f = fun y ↦ 2 * ∑ i : Fin n, α i * (y i - yStar i) * f y i := by
  rfl

/-- Pointwise evaluation of `quadLyapunovDeriv`. -/
@[simp, grind =]
theorem quadLyapunovDeriv_apply {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    quadLyapunovDeriv α yStar f y = 2 * ∑ i : Fin n, α i * (y i - yStar i) * f y i := by
  rfl

/-- The Lie derivative `quadLyapunovDeriv` vanishes at the center $y^*$. -/
theorem quadLyapunovDeriv_self {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    quadLyapunovDeriv α yStar f yStar = 0 := by
  simp

/-- Explicit Fréchet derivative of `quadLyapunov` at $y \in \mathbb{R}^n$. -/
theorem hasFDerivAt_quadLyapunov {n : ℕ} (α : Fin n → ℝ)
    (yStar y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (quadLyapunov α yStar)
      (∑ i : Fin n, (2 * α i * (y i - yStar i)) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y := by
  rw [quadLyapunov_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ α i * (z i - yStar i) ^ 2)
        ((2 * α i * (y i - yStar i)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y := by
    intro i _
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i - yStar i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt).sub_const (yStar i)
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i - yStar i) ^ 2)
        ((2 * (y i - yStar i)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y := by
      simpa [pow_one, Nat.cast_ofNat] using hproj.pow 2
    simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hsq.const_mul (α i)
  simpa using HasFDerivAt.fun_sum hterm

/-- Directional evaluation of the Fréchet derivative of `quadLyapunov` along $f(y)$ equals
`quadLyapunovDeriv`. -/
theorem fderiv_quadLyapunov_apply {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (quadLyapunov α yStar) y) (f y) = quadLyapunovDeriv α yStar f y := by
  rw [(hasFDerivAt_quadLyapunov α yStar y).fderiv, FunLike.coe_sum,
    Finset.sum_apply, quadLyapunovDeriv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change (2 * α i * (y i - yStar i)) * (PiLp.proj 2 (fun _ ↦ ℝ) i (f y)) =
    2 * (α i * (y i - yStar i) * f y i)
  rw [PiLp.proj_apply]
  ring

/-! ### Discrete Lyapunov variation and preservation -/

/-- The one-step discrete Lyapunov variation
$\Delta V(y) = V(\Phi(\Delta t, y)) - V(y)$ for a numerical one-step map $\Phi(\Delta t, \cdot)$. -/
def discreteLyapunovDiff {E : Type*} (V : E → ℝ) (Φ : ℝ → E → E) (Δt : ℝ) (y : E) : ℝ :=
  V (Φ Δt y) - V y

/-- Function-level unfolding of `discreteLyapunovDiff`. -/
theorem discreteLyapunovDiff_def {E : Type*} (V : E → ℝ) (Φ : ℝ → E → E) (Δt : ℝ) :
    discreteLyapunovDiff V Φ Δt = fun y ↦ V (Φ Δt y) - V y := by
  rfl

/-- Pointwise evaluation of `discreteLyapunovDiff`. -/
@[simp, grind =]
theorem discreteLyapunovDiff_apply {E : Type*} (V : E → ℝ) (Φ : ℝ → E → E) (Δt : ℝ) (y : E) :
    discreteLyapunovDiff V Φ Δt y = V (Φ Δt y) - V y := by
  rfl

/-- A one-step numerical method $\Phi : \mathbb{R} \to E \to E$ preserves a Lyapunov function
$V : E \to \mathbb{R}$ centered at $y^*$ for all step sizes $\Delta t > 0$ if $y^*$ is a fixed
point of $\Phi(\Delta t, \cdot)$ and $\Delta V(y) = V(\Phi(\Delta t, y)) - V(y) < 0$ for all
$y \neq y^*$ and $\Delta t > 0$. -/
def PreservesDiscreteLyapunov {E : Type*} (V : E → ℝ) (yStar : E) (Φ : ℝ → E → E) : Prop :=
  (∀ Δt > 0, Φ Δt yStar = yStar) ∧
    ∀ Δt > 0, ∀ y, y ≠ yStar → discreteLyapunovDiff V Φ Δt y < 0

/-- Definitional unfolding of `PreservesDiscreteLyapunov`. -/
theorem preservesDiscreteLyapunov_def {E : Type*} (V : E → ℝ) (yStar : E) (Φ : ℝ → E → E) :
    PreservesDiscreteLyapunov V yStar Φ =
      ((∀ Δt > 0, Φ Δt yStar = yStar) ∧
        ∀ Δt > 0, ∀ y, y ≠ yStar → discreteLyapunovDiff V Φ Δt y < 0) := by
  rfl

/-- Characterization of `PreservesDiscreteLyapunov` via equilibrium fixed-point preservation and
strict Lyapunov decrease away from $y^*$ for every positive step size. -/
@[simp, grind =]
theorem preservesDiscreteLyapunov_iff {E : Type*} {V : E → ℝ} {yStar : E} {Φ : ℝ → E → E} :
    PreservesDiscreteLyapunov V yStar Φ ↔
      (∀ Δt > 0, Φ Δt yStar = yStar) ∧
        ∀ Δt > 0, ∀ y, y ≠ yStar → discreteLyapunovDiff V Φ Δt y < 0 := by
  rfl

/-- Under `PreservesDiscreteLyapunov`, $y^*$ is a fixed point of $\Phi(\Delta t, \cdot)$ for every
$\Delta t > 0$. -/
theorem PreservesDiscreteLyapunov.map_eq_self {E : Type*} {V : E → ℝ} {yStar : E}
    {Φ : ℝ → E → E} (h : PreservesDiscreteLyapunov V yStar Φ) {Δt : ℝ} (hΔt : 0 < Δt) :
    Φ Δt yStar = yStar :=
  h.1 Δt hΔt

/-- Under `PreservesDiscreteLyapunov`, $V(\Phi(\Delta t, y)) < V(y)$ for every $\Delta t > 0$ and
$y \neq y^*$. -/
theorem PreservesDiscreteLyapunov.map_lt {E : Type*} {V : E → ℝ} {yStar : E}
    {Φ : ℝ → E → E} (h : PreservesDiscreteLyapunov V yStar Φ) {Δt : ℝ} (hΔt : 0 < Δt)
    {y : E} (hne : y ≠ yStar) :
    V (Φ Δt y) < V y :=
  sub_neg.mp (h.2 Δt hΔt y hne)

/-- Under `PreservesDiscreteLyapunov`, $V(\Phi(\Delta t, y)) \le V(y)$ for every $\Delta t > 0$ and
every state $y \in E$. -/
theorem PreservesDiscreteLyapunov.map_le {E : Type*} {V : E → ℝ} {yStar : E}
    {Φ : ℝ → E → E} (h : PreservesDiscreteLyapunov V yStar Φ) {Δt : ℝ} (hΔt : 0 < Δt) (y : E) :
    V (Φ Δt y) ≤ V y := by
  by_cases hne : y = yStar
  · rw [hne, h.map_eq_self hΔt]
  · exact (h.map_lt hΔt hne).le

/-! ### NSFD non-local approximation, implicit scheme, and explicit step -/

/-- Weighted non-local NSFD approximation of the $i$-th component $f_i(y)$ using current state $y$,
next state $y_{\mathrm{next}}$, and scalar weight $\tau(y)$:
$$f_i(y) + \bigl(y_i \tau(y) - y_{\mathrm{next}, i} \tau(y)\bigr).$$ -/
def nsfdRhsApprox {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  f y i + (y i * τ y - yNext i * τ y)

/-- Function-level unfolding of `nsfdRhsApprox`. -/
theorem nsfdRhsApprox_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) :
    nsfdRhsApprox f τ y yNext = fun i ↦ f y i + (y i * τ y - yNext i * τ y) := by
  rfl

/-- Pointwise evaluation of `nsfdRhsApprox`. -/
@[simp, grind =]
theorem nsfdRhsApprox_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nsfdRhsApprox f τ y yNext i = f y i + (y i * τ y - yNext i * τ y) := by
  rfl

/-- Exact consistency of the non-local zero-approximation when $y_{\mathrm{next}} = y$. -/
theorem nsfdRhsApprox_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nsfdRhsApprox f τ y y i = f y i := by
  simp

/-- Implicit NSFD one-step relation between current state $y$ and next state $y_{\mathrm{next}}$:
$$\frac{y_{\mathrm{next}, i} - y_i}{\phi(\Delta t)}
  = f_i(y) + y_i \tau(y) - y_{\mathrm{next}, i} \tau(y)
\quad (\forall i).$$ -/
def IsNsfdImplicitStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y yNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, (yNext i - y i) / φ Δt = f y i + y i * τ y - yNext i * τ y

/-- Definitional unfolding of `IsNsfdImplicitStep`. -/
theorem isNsfdImplicitStep_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ) (y yNext : EuclideanSpace ℝ (Fin n)) :
    IsNsfdImplicitStep f φ τ Δt y yNext =
      (∀ i : Fin n, (yNext i - y i) / φ Δt = f y i + y i * τ y - yNext i * τ y) := by
  rfl

/-- Coordinatewise characterization of `IsNsfdImplicitStep`. -/
@[simp, grind =]
theorem isNsfdImplicitStep_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)} :
    IsNsfdImplicitStep f φ τ Δt y yNext ↔
      ∀ i : Fin n, (yNext i - y i) / φ Δt = f y i + y i * τ y - yNext i * τ y := by
  rfl

/-- Reformulation of `IsNsfdImplicitStep` directly in terms of `nsfdRhsApprox`. -/
theorem isNsfdImplicitStep_iff_nsfdRhsApprox {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)} :
    IsNsfdImplicitStep f φ τ Δt y yNext ↔
      ∀ i : Fin n, (yNext i - y i) / φ Δt = nsfdRhsApprox f τ y yNext i := by
  simp [add_sub_assoc]

/-- The explicit resolved NSFD one-step update map on $\mathbb{R}^n$:
$$(\mathrm{nsfdStep}\,f\,\phi\,\tau\,\Delta t\,y)_i
  = y_i + \frac{\phi(\Delta t) f_i(y)}{1 + \phi(\Delta t) \tau(y)}.$$ -/
noncomputable def nsfdStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ y i + φ Δt * f y i / (1 + φ Δt * τ y))

/-- Vector-level unfolding of `nsfdStep`. -/
theorem nsfdStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    nsfdStep f φ τ Δt y = WithLp.toLp 2 (fun i ↦ y i + φ Δt * f y i / (1 + φ Δt * τ y)) := by
  rfl

/-- Coordinatewise evaluation of `nsfdStep`. -/
@[simp, grind =]
theorem nsfdStep_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nsfdStep f φ τ Δt y i = y i + φ Δt * f y i / (1 + φ Δt * τ y) := by
  rfl

/-- Vector-space representation of `nsfdStep` as a state-dependent scalar step along $f(y)$. -/
theorem nsfdStep_eq_add_smul {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    nsfdStep f φ τ Δt y = y + (φ Δt / (1 + φ Δt * τ y)) • f y := by
  ext i
  simp [div_mul_eq_mul_div]

/-- Fractional form of `nsfdStep` with common denominator $1 + \phi(\Delta t)\tau(y) \neq 0$:
$$(\mathrm{nsfdStep}\,f\,\phi\,\tau\,\Delta t\,y)_i
  = \frac{y_i + \phi(\Delta t)\bigl(f_i(y) + y_i \tau(y)\bigr)}{1 + \phi(\Delta t)\tau(y)}.$$ -/
theorem nsfdStep_apply_eq_div {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (hden : 1 + φ Δt * τ y ≠ 0) (i : Fin n) :
    nsfdStep f φ τ Δt y i =
      (y i + φ Δt * (f y i + y i * τ y)) / (1 + φ Δt * τ y) := by
  rw [nsfdStep_apply]
  field_simp
  ring

/-- Every equilibrium point of $f$ is a fixed point of `nsfdStep` for every $\Delta t$. -/
theorem nsfdStep_eq_self_of_isEquilibrium {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin n)} (hf : IsEquilibrium f yStar)
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ) :
    nsfdStep f φ τ Δt yStar = yStar := by
  rw [nsfdStep_eq_add_smul, isEquilibrium_iff.mp hf, smul_zero, add_zero]

/-- Positivity of $1 + \phi(\Delta t)\tau(y)$ for $\phi(\Delta t) > 0$ and $\tau(y) \ge 0$. -/
theorem one_add_mul_tau_pos {E : Type*} {φ : ℝ → ℝ} {τ : E → ℝ} {Δt : ℝ} {y : E}
    (hφ : 0 < φ Δt) (hτ : 0 ≤ τ y) : 0 < 1 + φ Δt * τ y := by positivity

/-- Continuity of `nsfdStep f φ τ Δt` at an equilibrium $y^*$ whenever $f$ is continuous at
$y^*$, $\phi(\Delta t) \ge 0$, and $\tau \ge 0$ everywhere (even if $\tau$ blows up at $y^*$). -/
theorem nsfdStep_continuousAt_of_isEquilibrium {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin n)} (hfc : ContinuousAt f yStar)
    (hf : IsEquilibrium f yStar) {φ : ℝ → ℝ} {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ}
    (hφ : 0 ≤ φ Δt) (hτ : ∀ y, 0 ≤ τ y) :
    ContinuousAt (nsfdStep f φ τ Δt) yStar := by
  rw [Metric.continuousAt_iff]
  refine fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hfc (ε / (2 * (φ Δt + 1))) (by positivity)
  refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁_pos, fun {y} hy ↦ ?_⟩
  rw [nsfdStep_eq_self_of_isEquilibrium hf, dist_eq_norm, nsfdStep_eq_add_smul, add_sub_right_comm]
  have hsmul : ‖(φ Δt / (1 + φ Δt * τ y)) • f y‖ < ε / 2 := by
    have hcoef : |φ Δt / (1 + φ Δt * τ y)| ≤ φ Δt := by
      rw [abs_of_nonneg (div_nonneg hφ (by have := hτ y; positivity))]
      exact div_le_self hφ (le_add_of_nonneg_right (mul_nonneg hφ (hτ y)))
    have hfy : ‖f y‖ < ε / (2 * (φ Δt + 1)) := by
      simpa [isEquilibrium_iff.mp hf] using hδ₁ (lt_of_lt_of_le hy (min_le_right _ _))
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |φ Δt / (1 + φ Δt * τ y)| * ‖f y‖ ≤ (φ Δt + 1) * ‖f y‖ :=
        mul_le_mul_of_nonneg_right (hcoef.trans (le_add_of_nonneg_right zero_le_one))
          (norm_nonneg _)
      _ < (φ Δt + 1) * (ε / (2 * (φ Δt + 1))) := mul_lt_mul_of_pos_left hfy (by positivity)
      _ = ε / 2 := by field_simp
  have hy_lt : ‖y - yStar‖ < ε / 2 :=
    (dist_eq_norm y yStar) ▸ lt_of_lt_of_le hy (min_le_left _ _)
  linarith [norm_add_le (y - yStar) ((φ Δt / (1 + φ Δt * τ y)) • f y)]

/-- Equivalence between the implicit NSFD equation `IsNsfdImplicitStep` and the explicit step
`nsfdStep` whenever $\phi(\Delta t) \neq 0$ and $1 + \phi(\Delta t)\tau(y) \neq 0$. -/
theorem isNsfdImplicitStep_iff_eq_nsfdStep {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)}
    (hφ : φ Δt ≠ 0) (hden : 1 + φ Δt * τ y ≠ 0) :
    IsNsfdImplicitStep f φ τ Δt y yNext ↔ yNext = nsfdStep f φ τ Δt y := by
  rw [isNsfdImplicitStep_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [div_eq_iff hφ, nsfdStep_apply_eq_div f φ τ Δt y hden i, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsNsfdImplicitStep` and `nsfdStep` when $\phi(\Delta t) > 0$ and
$\tau(y) \ge 0$. -/
theorem isNsfdImplicitStep_iff_eq_nsfdStep_of_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {Δt : ℝ} {y yNext : EuclideanSpace ℝ (Fin n)}
    (hφ : 0 < φ Δt) (hτ : 0 ≤ τ y) :
    IsNsfdImplicitStep f φ τ Δt y yNext ↔ yNext = nsfdStep f φ τ Δt y :=
  isNsfdImplicitStep_iff_eq_nsfdStep hφ.ne' (one_add_mul_tau_pos hφ hτ).ne'

/-- Equivalence between `IsNsfdImplicitStep` and `nsfdStep` for an admissible NSFD denominator
function $\phi$ at any positive step size $\Delta t > 0$ and nonnegative weight $\tau(y) \ge 0$. -/
theorem isNsfdImplicitStep_iff_eq_nsfdStep_of_isNsfdDenominator {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    (hφ : NumericalAnalysis.IsNsfdDenominator φ) {τ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Δt : ℝ} (hΔt : 0 < Δt) {y yNext : EuclideanSpace ℝ (Fin n)} (hτ : 0 ≤ τ y) :
    IsNsfdImplicitStep f φ τ Δt y yNext ↔ yNext = nsfdStep f φ τ Δt y :=
  isNsfdImplicitStep_iff_eq_nsfdStep_of_pos (hφ.pos hΔt) hτ

/-- The explicit step `nsfdStep` satisfies `IsNsfdImplicitStep` whenever $\phi(\Delta t) \neq 0$
and $1 + \phi(\Delta t)\tau(y) \neq 0$. -/
theorem isNsfdImplicitStep_nsfdStep {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) {Δt : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hφ : φ Δt ≠ 0) (hden : 1 + φ Δt * τ y ≠ 0) :
    IsNsfdImplicitStep f φ τ Δt y (nsfdStep f φ τ Δt y) :=
  (isNsfdImplicitStep_iff_eq_nsfdStep hφ hden).mpr rfl

/-- The discrete NSFD trajectory $y^k = (\mathrm{nsfdStep}\,f\,\phi\,\tau\,\Delta t)^k(y_0)$
starting from initial state $y_0 \in \mathbb{R}^n$. -/
noncomputable def nsfdTrajectory {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (nsfdStep f φ τ Δt)^[k] y₀

/-- Definitional unfolding of `nsfdTrajectory` via function iteration. -/
theorem nsfdTrajectory_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nsfdTrajectory f φ τ Δt y₀ k = (nsfdStep f φ τ Δt)^[k] y₀ := by
  rfl

/-- Initial condition of `nsfdTrajectory` at step $k = 0$. -/
@[simp, grind =]
theorem nsfdTrajectory_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    nsfdTrajectory f φ τ Δt y₀ 0 = y₀ := by
  rfl

/-- One-step recurrence of `nsfdTrajectory` at step $k + 1$. -/
@[simp, grind =]
theorem nsfdTrajectory_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nsfdTrajectory f φ τ Δt y₀ (k + 1) =
      nsfdStep f φ τ Δt (nsfdTrajectory f φ τ Δt y₀ k) := by
  exact Function.iterate_succ_apply' (nsfdStep f φ τ Δt) k y₀

/-- An equilibrium point $y^*$ yields a constant NSFD trajectory $y^k = y^*$ for all
$k \in \mathbb{N}$. -/
theorem nsfdTrajectory_eq_self_of_isEquilibrium {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin n)} (hf : IsEquilibrium f yStar)
    (φ : ℝ → ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ) (k : ℕ) :
    nsfdTrajectory f φ τ Δt yStar k = yStar := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nsfdTrajectory_succ, ih, nsfdStep_eq_self_of_isEquilibrium hf]

/-! ### Critical Lyapunov and positivity weights -/

/-- Critical Lyapunov-preservation weight threshold
$$\tau_L(y) = -\frac{\sum_{i=1}^n \alpha_i (f_i(y))^2}{\dot{V}_{\mathrm{QLF}}(y)},$$
taking value $0$ at $y = y^*$ by division-by-zero totalization since
$\dot{V}_{\mathrm{QLF}}(y^*) = 0$. -/
noncomputable def tauL {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i : Fin n, α i * (f y i) ^ 2) / quadLyapunovDeriv α yStar f y

/-- Function-level unfolding of `tauL`. -/
theorem tauL_def {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    tauL α yStar f =
      fun y ↦ -(∑ i : Fin n, α i * (f y i) ^ 2) / quadLyapunovDeriv α yStar f y := by
  rfl

/-- Pointwise evaluation of `tauL`. -/
@[simp, grind =]
theorem tauL_apply {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    tauL α yStar f y = -(∑ i : Fin n, α i * (f y i) ^ 2) / quadLyapunovDeriv α yStar f y := by
  rfl

/-- At the equilibrium center $y^*$, `tauL` evaluates to $0$. -/
theorem tauL_self {n : ℕ} (α : Fin n → ℝ) (yStar : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    tauL α yStar f yStar = 0 := by
  simp

/-- Algebraic cancellation between `tauL` and `quadLyapunovDeriv` for nonzero Lie derivative. -/
theorem quadLyapunovDeriv_add_tauL_mul {n : ℕ} {α : Fin n → ℝ} {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hderiv : quadLyapunovDeriv α yStar f y ≠ 0) :
    tauL α yStar f y * quadLyapunovDeriv α yStar f y + ∑ i : Fin n, α i * (f y i) ^ 2 = 0 := by
  rw [tauL_apply, div_mul_cancel₀ _ hderiv, neg_add_cancel]

/-- Pointwise nonnegativity of `tauL` whenever $\alpha_i \ge 0$ and
$\dot{V}_{\mathrm{QLF}}(y) \le 0$. -/
theorem tauL_nonneg_of_deriv_nonpos {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 ≤ α i)
    {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (hderiv : quadLyapunovDeriv α yStar f y ≤ 0) :
    0 ≤ tauL α yStar f y := by
  rw [tauL_apply]
  refine div_nonneg_of_nonpos ?_ hderiv
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (sq_nonneg _))

/-- Global nonnegativity of `tauL` on $\mathbb{R}^n$ (including at $y = y^*$) whenever
$\alpha_i \ge 0$ and $\dot{V}_{\mathrm{QLF}}(y) < 0$ for all $y \neq y^*$. -/
theorem tauL_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 ≤ α i)
    {yStar : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hderiv : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ yStar → quadLyapunovDeriv α yStar f z < 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tauL α yStar f y := by
  by_cases hy : y = yStar
  · rw [hy, tauL_self]
  · exact tauL_nonneg_of_deriv_nonpos hα (hderiv y hy).le

/-- Coordinatewise critical positivity-preservation weight threshold
$$\tau_i^*(y) = \begin{cases} 0 & \text{if } f_i(y) \ge 0, \\
  -f_i(y) / y_i & \text{if } f_i(y) < 0. \end{cases}$$ -/
noncomputable def tauStar {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  if 0 ≤ f y i then 0 else -f y i / y i

/-- Function-level unfolding of `tauStar`. -/
theorem tauStar_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    tauStar f y = fun i ↦ if 0 ≤ f y i then 0 else -f y i / y i := by
  rfl

/-- Pointwise evaluation of `tauStar`. -/
@[simp, grind =]
theorem tauStar_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tauStar f y i = if 0 ≤ f y i then 0 else -f y i / y i := by
  rfl

/-- When $f_i(y) \ge 0$, the critical positivity weight $\tau_i^*(y)$ vanishes. -/
theorem tauStar_of_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hf : 0 ≤ f y i) :
    tauStar f y i = 0 := by
  rw [tauStar_apply, ite_eq_left_iff.mpr fun h ↦ absurd hf h]

/-- When $f_i(y) < 0$, the critical positivity weight equals $-f_i(y) / y_i$. -/
theorem tauStar_of_neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hf : f y i < 0) :
    tauStar f y i = -f y i / y i := by
  rw [tauStar_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hf)]

/-- Nonnegativity of $\tau_i^*(y)$ whenever $y_i \ge 0$. -/
theorem tauStar_nonneg_of_coord_nonneg {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hyi : 0 ≤ y i) :
    0 ≤ tauStar f y i := by
  rw [tauStar_apply]
  split_ifs with h
  · exact le_rfl
  · have hneg : 0 < -f y i := neg_pos.mpr (lt_of_not_ge h)
    exact div_nonneg hneg.le hyi

/-- Nonnegativity of $\tau_i^*(y)$ on the nonnegative orthant $\mathbb{R}_+^n$. -/
theorem tauStar_nonneg_of_mem_nonnegOrthant {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ODE.nonnegOrthant (Fin n)) (i : Fin n) :
    0 ≤ tauStar f y i :=
  tauStar_nonneg_of_coord_nonneg f (ODE.mem_nonnegOrthant_iff.mp hy i)

/-- Uniform critical positivity-preservation weight threshold
$\max_{1 \le i \le n} \tau_i^*(y)$ in positive dimension $n \ge 1$. -/
noncomputable def tauStarMax {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ tauStar f y i)

/-- Function-level unfolding of `tauStarMax`. -/
theorem tauStarMax_def {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    tauStarMax f =
      fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ tauStar f y i) := by
  rfl

/-- Pointwise evaluation of `tauStarMax`. -/
@[simp, grind =]
theorem tauStarMax_apply {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    tauStarMax f y = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ tauStar f y i) := by
  rfl

/-- Each coordinate positivity threshold $\tau_i^*(y)$ is bounded above by `tauStarMax`. -/
theorem tauStar_le_tauStarMax {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tauStar f y i ≤ tauStarMax f y :=
  Finset.le_sup' (fun j : Fin n ↦ tauStar f y j) (Finset.mem_univ i)

/-- Characterization of upper bounds on `tauStarMax` as uniform upper bounds across all
coordinates $i \in \mathrm{Fin}\,n$. -/
theorem tauStarMax_le_iff {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    tauStarMax f y ≤ c ↔ ∀ i : Fin n, tauStar f y i ≤ c := by
  rw [tauStarMax_apply, Finset.sup'_le_iff]
  simp

/-- Nonnegativity of `tauStarMax` on the nonnegative orthant $\mathbb{R}_+^n$. -/
theorem tauStarMax_nonneg_of_mem_nonnegOrthant {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ODE.nonnegOrthant (Fin n)) :
    0 ≤ tauStarMax f y :=
  (tauStar_nonneg_of_mem_nonnegOrthant f hy (0 : Fin n)).trans (tauStar_le_tauStarMax f y 0)

end Papers.arxiv_2312_01471
