module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Definitions for the Fully Fractional Heat Operator, Parabolic Hölder Spaces, and Moving Planes

Core definitions for the formalization of Lingwei Ma, Yahong Guo, and Zhenqiu Zhang,
*Radial symmetry and Liouville theorem for master equations* (`arXiv:2306.11554`):

## Main declarations

- `Papers.arxiv_2306_11554.fractionalHeatConst`: normalization constant
  $C_{n,s} = \frac{1}{(4\pi)^{n/2} |\Gamma(-s)|}$.
- `Papers.arxiv_2306_11554.fractionalHeatKernel`: space-time fractional heat kernel
  $(t-\tau)^{-(n/2 + 1 + s)} \exp(-\|x - y\|^2 / (4(t - \tau)))$.
- `Papers.arxiv_2306_11554.fractionalHeatOp`: fully fractional heat operator
  $(\partial_t - \Delta)^s u(x,t)$.
- `Papers.arxiv_2306_11554.marchaudLeftDeriv`,
  `Papers.arxiv_2306_11554.marchaudRightDeriv`: one-sided Marchaud fractional derivatives
  $D_{\mathrm{left}}^s$ and $D_{\mathrm{right}}^s$.
- `Papers.arxiv_2306_11554.IsSlowlyIncreasing`,
  `Papers.arxiv_2306_11554.IsOneSidedSlowlyIncreasing`: slowly increasing function spaces
  $\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ and $\mathcal{L}^-_s(\mathbb{R})$.
- `Papers.arxiv_2306_11554.IsParabolicHolder`,
  `Papers.arxiv_2306_11554.IsParabolicHolderLoc`: parabolic Hölder spaces
  $C^{2\alpha,\alpha}_{x,t}$ and $C^{2\alpha,\alpha}_{x,t,\mathrm{loc}}$.
- `Papers.arxiv_2306_11554.hyperplane`, `Papers.arxiv_2306_11554.leftHalfSpace`,
  `Papers.arxiv_2306_11554.ballCap`, `Papers.arxiv_2306_11554.reflectAcross`,
  `Papers.arxiv_2306_11554.reflectedFn`, `Papers.arxiv_2306_11554.antisymmDiff`: moving-plane
  hyperplanes, half-spaces, spherical caps, reflections, and antisymmetric comparison functions.
- `Papers.arxiv_2306_11554.IsRadiallySymmetricOnBall`,
  `Papers.arxiv_2306_11554.IsStrictlyRadiallyDecreasingOnBall`: radial symmetry and strict
  radial decrease about the origin on $B_1(0)$.

## Source correspondence

- `main.tex` (`arXiv:2306.11554`):
  - Section 1: `fractionalHeatConst`, `fractionalHeatKernel`,
    `fractionalHeatOp`, `marchaudLeftDeriv`, `IsSlowlyIncreasing`, `hyperplane`, `leftHalfSpace`,
    `ballCap`, `reflectAcross`, `reflectedFn`, `antisymmDiff`.
  - Section 2: `IsParabolicHolder`, `IsParabolicHolderLoc`.
  - Section 4.2: `IsOneSidedSlowlyIncreasing`, `marchaudRightDeriv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real

/-! ### Fractional Heat Operator and Marchaud Derivatives -/

/-- Normalization constant $C_{n,s} = \frac{1}{(4\pi)^{n/2} |\Gamma(-s)|}$ in the pointwise
singular integral representation of the fully fractional heat operator $(\partial_t - \Delta)^s$. -/
def fractionalHeatConst (n : ℕ) (s : ℝ) : ℝ :=
  1 / ((4 * Real.pi) ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|)

theorem fractionalHeatConst_def (n : ℕ) (s : ℝ) :
    fractionalHeatConst n s = 1 / ((4 * Real.pi) ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|) := rfl

/-- For $0 < s < 1$, we have $\Gamma(-s) < 0$ and in particular $|\Gamma(-s)| > 0$. -/
theorem abs_gamma_neg_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < |Real.Gamma (-s)| := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs1
  have hGamma : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
    have heq : 1 - s = -s + 1 := by ring
    rw [heq, Real.Gamma_add_one (neg_ne_zero.mpr hs0.ne')]
  have hneg : Real.Gamma (-s) < 0 := by
    have hpos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos h1
    nlinarith
  exact abs_pos.mpr hneg.ne

/-- For any $n \in \mathbb{N}$ and $0 < s < 1$, the normalization constant $C_{n,s}$ is strictly
positive. -/
theorem fractionalHeatConst_pos (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < fractionalHeatConst n s := by
  rw [fractionalHeatConst_def]
  refine div_pos zero_lt_one (mul_pos ?_ (abs_gamma_neg_pos hs0 hs1))
  exact rpow_pos_of_pos (by positivity) _

/-- Space-time kernel $(t - \tau)^{-(n/2 + 1 + s)} \exp(-\|x - y\|^2 / (4(t - \tau)))$ of the
fully fractional heat operator $(\partial_t - \Delta)^s$. -/
def fractionalHeatKernel (n : ℕ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)

theorem fractionalHeatKernel_def (n : ℕ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    fractionalHeatKernel n s x t y τ =
      Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s) := rfl

theorem fractionalHeatKernel_pos (n : ℕ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (y : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : τ < t) :
    0 < fractionalHeatKernel n s x t y τ := by
  rw [fractionalHeatKernel_def]
  exact div_pos (Real.exp_pos _) (rpow_pos_of_pos (sub_pos.mpr hτ) _)

/-- Pointwise singular-integral representation of the fully fractional heat operator
$(\partial_t - \Delta)^s u(x,t) = C_{n,s} \int_{-\infty}^t \int_{\mathbb{R}^n}
\frac{u(x,t) - u(y,\tau)}{(t-\tau)^{n/2+1+s}} e^{-\|x-y\|^2/(4(t-\tau))}\,dy\,d\tau$. -/
def fractionalHeatOp (n : ℕ) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  fractionalHeatConst n s *
    ∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
      (u x t - u y τ) * fractionalHeatKernel n s x t y τ

theorem fractionalHeatOp_def (n : ℕ) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fractionalHeatOp n s u x t =
      fractionalHeatConst n s *
        ∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
          (u x t - u y τ) * fractionalHeatKernel n s x t y τ := rfl

/-- Left Marchaud fractional derivative
$D_{\mathrm{left}}^s u(t) = \frac{1}{|\Gamma(-s)|} \int_{-\infty}^t
\frac{u(t) - u(\tau)}{(t-\tau)^{1+s}}\,d\tau$. -/
def marchaudLeftDeriv (s : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / |Real.Gamma (-s)|) * ∫ τ in Set.Iio t, (u t - u τ) / (t - τ) ^ (1 + s)

theorem marchaudLeftDeriv_def (s : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    marchaudLeftDeriv s u t =
      (1 / |Real.Gamma (-s)|) * ∫ τ in Set.Iio t, (u t - u τ) / (t - τ) ^ (1 + s) := rfl

/-- Right Marchaud fractional derivative on complex-valued test functions
$D_{\mathrm{right}}^s \psi(t) = \frac{1}{|\Gamma(-s)|} \int_t^{+\infty}
\frac{\psi(t) - \psi(\tau)}{(\tau-t)^{1+s}}\,d\tau$. -/
def marchaudRightDeriv (s : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((1 / |Real.Gamma (-s)| : ℝ) : ℂ) *
    ∫ τ in Set.Ioi t, (ψ t - ψ τ) / ((τ - t) ^ (1 + s) : ℝ)

theorem marchaudRightDeriv_def (s : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    marchaudRightDeriv s ψ t =
      ((1 / |Real.Gamma (-s)| : ℝ) : ℂ) *
        ∫ τ in Set.Ioi t, (ψ t - ψ τ) / ((τ - t) ^ (1 + s) : ℝ) := rfl

/-! ### Slowly Increasing Function Spaces -/

/-- Slowly increasing space $\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ of locally integrable
functions satisfying $\int_{-\infty}^t \int_{\mathbb{R}^n}
\frac{|u(x,\tau)| e^{-\|x\|^2/(4(t-\tau))}}{1 + (t-\tau)^{n/2+1+s}}\,dx\,d\tau < \infty$ for all
$t \in \mathbb{R}$. -/
def IsSlowlyIncreasing (n : ℕ) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ K : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsCompact K → IntegrableOn (Function.uncurry u) K) ∧
    ∀ t : ℝ, IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        |u p.1 p.2| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
          (1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s)))
      (Set.univ ×ˢ Set.Iio t)

/-- One-sided slowly increasing space $\mathcal{L}^-_s(\mathbb{R})$ of locally integrable
functions on $\mathbb{R}$ satisfying $\int_{-\infty}^t \frac{|u(\tau)|}{1 + |\tau|^{1+s}}\,d\tau
< \infty$ for every $t \in \mathbb{R}$. -/
def IsOneSidedSlowlyIncreasing (s : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ K : Set ℝ, IsCompact K → IntegrableOn u K) ∧
    ∀ t : ℝ, IntegrableOn (fun τ : ℝ ↦ |u τ| / (1 + |τ| ^ (1 + s))) (Set.Iic t)

/-! ### Parabolic Hölder Spaces -/

/-- Parabolic Hölder regularity $C^{2\alpha,\alpha}_{x,t}(U \times I)$ for $\alpha > 0$:
- for $0 < \alpha \le 1/2$, $|u(x,t) - u(y,\tau)| \le C (\|x-y\| + |t-\tau|^{1/2})^{2\alpha}$;
- for $1/2 < \alpha \le 1$, $u$ is $\alpha$-Hölder in $t$ uniformly in $x$, and the spatial
  Fréchet derivative $D_x u$ is $(2\alpha-1)$-Hölder in $x$ uniformly in $t$ and
  $(\alpha - 1/2)$-Hölder in $t$ uniformly in $x$;
- for $\alpha > 1$, $\partial_t u$ and all second spatial directional derivatives belong to
  $C^{2\alpha-2,\alpha-1}_{x,t}(U \times I)$. -/
def IsParabolicHolder (n : ℕ) (α : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  if α ≤ 1 / 2 then
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ U, ∀ t ∈ I, ∀ y ∈ U, ∀ τ ∈ I,
        |u x t - u y τ| ≤ C * (‖x - y‖ + Real.sqrt |t - τ|) ^ (2 * α)
  else if α ≤ 1 then
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ U, ∀ t ∈ I, ∀ τ ∈ I, |u x t - u x τ| ≤ C * |t - τ| ^ α) ∧
      (∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ I,
        ‖fderiv ℝ (fun z ↦ u z t) x - fderiv ℝ (fun z ↦ u z t) y‖ ≤
          C * ‖x - y‖ ^ (2 * α - 1)) ∧
      (∀ x ∈ U, ∀ t ∈ I, ∀ τ ∈ I,
        ‖fderiv ℝ (fun z ↦ u z t) x - fderiv ℝ (fun z ↦ u z τ) x‖ ≤
          C * |t - τ| ^ (α - 1 / 2))
  else
    (∀ x ∈ U, ∀ t ∈ I, DifferentiableAt ℝ (fun τ ↦ u x τ) t) ∧
    (∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
    (∀ t ∈ I, ∀ v : EuclideanSpace ℝ (Fin n), ∀ x ∈ U,
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v) x) ∧
    IsParabolicHolder n (α - 1) U I (fun x t ↦ deriv (fun τ ↦ u x τ) t) ∧
    ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n),
      IsParabolicHolder n (α - 1) U I
        (fun x t ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v₁) x v₂)
termination_by Nat.floor α
decreasing_by
  all_goals
    have hα : 1 < α := by linarith
    have h1 : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast le_of_lt hα)
    have h2 : Nat.floor (α - 1) = Nat.floor α - 1 := Nat.floor_sub_one α
    omega

theorem IsParabolicHolder_def (n : ℕ) (α : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsParabolicHolder n α U I u ↔
      if α ≤ 1 / 2 then
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ x ∈ U, ∀ t ∈ I, ∀ y ∈ U, ∀ τ ∈ I,
            |u x t - u y τ| ≤ C * (‖x - y‖ + Real.sqrt |t - τ|) ^ (2 * α)
      else if α ≤ 1 then
        ∃ C : ℝ, 0 ≤ C ∧
          (∀ x ∈ U, ∀ t ∈ I, ∀ τ ∈ I, |u x t - u x τ| ≤ C * |t - τ| ^ α) ∧
          (∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
          (∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ I,
            ‖fderiv ℝ (fun z ↦ u z t) x - fderiv ℝ (fun z ↦ u z t) y‖ ≤
              C * ‖x - y‖ ^ (2 * α - 1)) ∧
          (∀ x ∈ U, ∀ t ∈ I, ∀ τ ∈ I,
            ‖fderiv ℝ (fun z ↦ u z t) x - fderiv ℝ (fun z ↦ u z τ) x‖ ≤
              C * |t - τ| ^ (α - 1 / 2))
      else
        (∀ x ∈ U, ∀ t ∈ I, DifferentiableAt ℝ (fun τ ↦ u x τ) t) ∧
        (∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
        (∀ t ∈ I, ∀ v : EuclideanSpace ℝ (Fin n), ∀ x ∈ U,
          DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v) x) ∧
        IsParabolicHolder n (α - 1) U I (fun x t ↦ deriv (fun τ ↦ u x τ) t) ∧
        ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n),
          IsParabolicHolder n (α - 1) U I
            (fun x t ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v₁) x v₂) := by
  conv_lhs => unfold IsParabolicHolder

/-- Local parabolic Hölder space $C^{2\alpha,\alpha}_{x,t,\mathrm{loc}}(U \times I)$:
`IsParabolicHolder n α Kx Kt u` holds on every compact subset $K_x \times K_t \subseteq U \times I$,
with interior differentiability on $U \times I$ when $\alpha > 1/2$. -/
def IsParabolicHolderLoc (n : ℕ) (α : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ Kx : Set (EuclideanSpace ℝ (Fin n)), IsCompact Kx → Kx ⊆ U →
    ∀ Kt : Set ℝ, IsCompact Kt → Kt ⊆ I → IsParabolicHolder n α Kx Kt u) ∧
  (1 / 2 < α → ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
  (1 < α → ∀ x ∈ U, ∀ t ∈ I, DifferentiableAt ℝ (fun τ ↦ u x τ) t)

/-! ### Moving-Plane Geometry and Radial Symmetry -/

/-- Moving hyperplane $T_{\nu,\lambda} = \{x \in \mathbb{R}^n \mid
\langle x, \nu \rangle = \lambda\}$ normal to $\nu$ at level $\lambda$. -/
def hyperplane {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x ν = lam}

/-- Left open half-space $\Sigma_{\nu,\lambda} = \{x \in \mathbb{R}^n \mid
\langle x, \nu \rangle < \lambda\}$. -/
def leftHalfSpace {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x ν < lam}

/-- Spherical cap $\Omega_{\nu,\lambda} = \{x \in B_1(0) \mid \langle x, \nu \rangle < \lambda\}$
inside the unit ball. -/
def ballCap {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | inner ℝ x ν < lam}

/-- Orthogonal reflection $x^{\nu,\lambda} = x - 2(\langle x, \nu \rangle - \lambda)\nu$ across
the hyperplane $T_{\nu,\lambda}$. -/
def reflectAcross {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (2 * (inner ℝ x ν - lam)) • ν

/-- Reflected function $u_{\nu,\lambda}(x,t) = u(x^{\nu,\lambda}, t)$. -/
def reflectedFn {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  u (reflectAcross ν lam x) t

/-- Antisymmetric comparison function $w_{\nu,\lambda}(x,t) = u(x^{\nu,\lambda}, t) - u(x,t)$. -/
def antisymmDiff {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  reflectedFn ν lam u x t - u x t

theorem hyperplane_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    hyperplane ν lam = {x | inner ℝ x ν = lam} := rfl

theorem leftHalfSpace_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    leftHalfSpace ν lam = {x | inner ℝ x ν < lam} := rfl

theorem ballCap_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ballCap ν lam = {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | inner ℝ x ν < lam} := rfl

theorem reflectAcross_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectAcross ν lam x = x - (2 * (inner ℝ x ν - lam)) • ν := rfl

theorem reflectedFn_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    reflectedFn ν lam u x t = u (reflectAcross ν lam x) t := rfl

theorem antisymmDiff_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    antisymmDiff ν lam u x t = reflectedFn ν lam u x t - u x t := rfl

/-- Reflection across a unit hyperplane is an involution. -/
@[simp] theorem reflectAcross_involutive {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    reflectAcross ν lam (reflectAcross ν lam x) = x := by
  have hν_inner : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  simp only [reflectAcross_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hν_inner]
  module

/-- Inner product of $x^{\nu,\lambda}$ with $\nu$ equals $2\lambda - \langle x, \nu \rangle$. -/
theorem inner_reflectAcross {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (reflectAcross ν lam x) ν = 2 * lam - inner ℝ x ν := by
  have hν_inner : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  simp only [reflectAcross_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hν_inner]
  ring

/-- Exact squared-distance identity across a unit hyperplane:
$\|x - y^{\nu,\lambda}\|^2 - \|x - y\|^2 = 4(\lambda - \langle x, \nu \rangle)
(\lambda - \langle y, \nu \rangle)$. -/
theorem norm_sub_reflectAcross_sq {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - reflectAcross ν lam y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (lam - inner ℝ x ν) * (lam - inner ℝ y ν) := by
  have hν_inner : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hdiff : x - reflectAcross ν lam y = (x - y) + (2 * (inner ℝ y ν - lam)) • ν := by
    rw [reflectAcross_def]; module
  rw [hdiff, norm_add_sq_real, norm_smul, hν, Real.norm_eq_abs, mul_one,
    sq_abs, inner_smul_right, inner_sub_left]
  ring

/-- For $x, y \in \Sigma_{\nu,\lambda}$, the reflected point $y^{\nu,\lambda}$ is strictly farther
from $x$ than $y$ is: $\|x - y\| < \|x - y^{\nu,\lambda}\|$. -/
theorem norm_sub_lt_norm_sub_reflectAcross {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ leftHalfSpace ν lam) (hy : y ∈ leftHalfSpace ν lam) :
    ‖x - y‖ < ‖x - reflectAcross ν lam y‖ := by
  have hsq := norm_sub_reflectAcross_sq hν lam x y
  have hpos : 0 < 4 * (lam - inner ℝ x ν) * (lam - inner ℝ y ν) := by
    have h1 : 0 < lam - inner ℝ x ν := sub_pos.mpr hx
    have h2 : 0 < lam - inner ℝ y ν := sub_pos.mpr hy
    positivity
  have hlt : ‖x - y‖ ^ 2 < ‖x - reflectAcross ν lam y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - reflectAcross ν lam y)]

/-- Distance between $x$ and $x^{\nu,\lambda}$ equals $2 |\langle x, \nu \rangle - \lambda|$. -/
theorem norm_sub_reflectAcross_self {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - reflectAcross ν lam x‖ = 2 * |inner ℝ x ν - lam| := by
  have hdiff : x - reflectAcross ν lam x = (2 * (inner ℝ x ν - lam)) • ν := by
    rw [reflectAcross_def]; module
  rw [hdiff, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]

/-- Reflection across $T_{\nu,\lambda}$ preserves norms when $\lambda = 0$. -/
theorem norm_reflectAcross_zero {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖reflectAcross ν 0 x‖ = ‖x‖ := by
  have h := norm_sub_reflectAcross_sq hν 0 0 x
  simp only [zero_sub, norm_neg, inner_zero_left, sub_zero, mul_zero, zero_mul, sub_eq_zero] at h
  nlinarith [norm_nonneg (reflectAcross ν 0 x), norm_nonneg x]

/-- Reflection across $T_{\nu,\lambda}$ is an isometry of $\mathbb{R}^n$. -/
theorem isometry_reflectAcross {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) :
    Isometry (reflectAcross ν lam) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : reflectAcross ν lam x - reflectAcross ν lam y =
      reflectAcross ν 0 (x - y) := by
    simp only [reflectAcross_def, inner_sub_left, sub_zero]
    module
  rw [hdiff, norm_reflectAcross_zero hν]

/-- Reflection across $T_{\nu,\lambda}$ is antisymmetric for $w_{\nu,\lambda}$. -/
@[simp] theorem antisymmDiff_reflectAcross {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    antisymmDiff ν lam u (reflectAcross ν lam x) t = -antisymmDiff ν lam u x t := by
  simp only [antisymmDiff_def, reflectedFn_def, reflectAcross_involutive hν]
  ring

/-- A function $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ is radially symmetric about the
origin in $B_1(0)$ at every time $t \in \mathbb{R}$ if
$\|x\| = \|y\| < 1 \implies u(x,t) = u(y,t)$. -/
def IsRadiallySymmetricOnBall {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖x‖ = ‖y‖ → u x t = u y t

/-- A function $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ is strictly radially decreasing
about the origin in $B_1(0)$ at every time $t \in \mathbb{R}$ if
$\|x\| < \|y\| < 1 \implies u(y,t) < u(x,t)$. -/
def IsStrictlyRadiallyDecreasingOnBall {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖x‖ < ‖y‖ → u y t < u x t

end Papers.arxiv_2306_11554
