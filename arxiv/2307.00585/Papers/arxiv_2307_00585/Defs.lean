module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Devine, Paschalis Karageorgis,
   "Monotonic convergence of positive radial solutions for general quasilinear elliptic
   systems", arXiv:2307.00585, https://arxiv.org/abs/2307.00585, DOI:
   https://doi.org/10.1088/1361-6544/ad2633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radial Quasilinear Elliptic Systems: Definitions and Structural Hypotheses

Core definitions, structural hypotheses, radial $p$-Laplace PDE-to-ODE bridge, and comparison
quotients for the quasilinear elliptic systems studied by Devine and Karageorgis
(`arXiv:2307.00585v1`).

## Main declarations

- `gradVec`, `pLaplaceFlux`, `pLaplace`, `pLaplace_radial`: Euclidean gradient, $p$-Laplace flux,
  divergence-form $p$-Laplacian on `EuclideanSpace ℝ (Fin n)`, and its radial reduction.
- `IsRadialSysSolution`: radial solution predicate on an interval `I` (`Set.Ioo 0 R` or
  `Set.Ioi 0`) encoding the radial ODE system and boundary behavior at the origin.
- `HypB1`, `HypB2`, `quotientQ`, `HypB3`, `HypB4`, `HypB5`: structural assumptions on the
  nonlinearities $f_i, g_j, h_j$ for the general comparison systems.
- `HypA1`, `HypA2`, `HypA3`, `ExistenceCond`: polynomial-growth assumptions and parameter
  existence condition for the power-asymptotic system.
- `OriginDecayCond`, `quotientU`, `quotientV`, `quotientW`, `quotientY`: origin compatibility
  condition and monotonic comparison quotients.

## Source correspondence

- `main.tex`: equations (1.1), (1.7), (1.3), (2.1), (3.1), (2.2), (3.4), (3.5),
  and assumptions `(A1)`–`(A3)` and `(B1)`–`(B5)` (`arXiv:2307.00585v1`).
  See `Papers/arxiv_2307_00585/README.md` (`Formalization Notes`) for notes on `(B2)` regularity
  and component-wise non-constancy in `IsRadialSysSolution`.
-/

@[expose] public section

namespace Papers.arxiv_2307_00585

open Filter Set Topology

/-- Euclidean gradient vector of a scalar function `U : EuclideanSpace ℝ (Fin n) → ℝ` at `x`. -/
noncomputable def gradVec {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, fderiv ℝ U x (EuclideanSpace.single i 1) • EuclideanSpace.single i 1

lemma gradVec_def {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradVec U x =
      ∑ i : Fin n, fderiv ℝ U x (EuclideanSpace.single i 1) • EuclideanSpace.single i 1 :=
  rfl

@[simp]
lemma gradVec_apply {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradVec U x i = fderiv ℝ U x (EuclideanSpace.single i 1) := by
  simp [gradVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    EuclideanSpace.single, Pi.single_apply]

/-- The $p$-Laplace flux field $|\nabla U|^{p-2} \nabla U$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def pLaplaceFlux {n : ℕ} (p : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖gradVec U x‖ ^ (p - 2) • gradVec U x

lemma pLaplaceFlux_def {n : ℕ} (p : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pLaplaceFlux p U x = ‖gradVec U x‖ ^ (p - 2) • gradVec U x :=
  rfl

/-- The divergence-form $p$-Laplace operator
$\Delta_p U = \mathrm{div}(|\nabla U|^{p-2}\nabla U)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def pLaplace {n : ℕ} (p : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y ↦ pLaplaceFlux p U y i) x (EuclideanSpace.single i 1)

lemma pLaplace_def {n : ℕ} (p : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pLaplace p U x =
      ∑ i : Fin n, fderiv ℝ (fun y ↦ pLaplaceFlux p U y i) x (EuclideanSpace.single i 1) :=
  rfl

private lemma gradVec_radial {n : ℕ} {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u ‖x‖) :
    gradVec (fun y ↦ u ‖y‖) x = (deriv u ‖x‖ / ‖x‖) • x := by
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ u ‖y‖)
      (deriv u ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hu.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  ext i
  rw [gradVec_apply, hf.fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, div_eq_inv_mul,
    mul_comm, mul_left_comm]

private lemma norm_gradVec_radial {n : ℕ} {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u ‖x‖) :
    ‖gradVec (fun y ↦ u ‖y‖) x‖ = |deriv u ‖x‖| := by
  rw [gradVec_radial hx hu, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (norm_pos_iff.mpr hx), div_mul_cancel₀ _ (norm_pos_iff.mpr hx).ne']

/-- Radial reduction of the $p$-Laplace operator on `EuclideanSpace ℝ (Fin n)`:
if $U(x) = u(\|x\|)$ and $r \mapsto r^{n-1} u'(r) |u'(r)|^{p-2}$ has derivative $\psi(\|x\|)$ at
$r = \|x\| > 0$, then $\Delta_p U(x) = \|x\|^{-(n-1)} \psi(\|x\|)$. -/
theorem pLaplace_radial {n : ℕ} (hn : 1 ≤ n) {p : ℝ} {u : ℝ → ℝ} {ψ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hu : ∀ᶠ r in 𝓝 ‖x‖, DifferentiableAt ℝ u r)
    (hψ : HasDerivAt (fun r ↦ r ^ (n - 1) * deriv u r * |deriv u r| ^ (p - 2)) ψ ‖x‖) :
    pLaplace p (fun y ↦ u ‖y‖) x = ‖x‖ ^ (-(n - 1 : ℤ)) * ψ := by
  set r₀ : ℝ := ‖x‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hx
  let φ : ℝ → ℝ := fun r ↦ deriv u r * |deriv u r| ^ (p - 2)
  have hφ_diff : DifferentiableAt ℝ φ r₀ := by
    have h1 : HasDerivAt (fun r ↦ r ^ (n - 1) * φ r) ψ r₀ := by
      simpa [φ, mul_assoc] using hψ
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * r₀ ^ (n - 1 - 1)) r₀ :=
      hasDerivAt_pow (n - 1) r₀
    have h3 : HasDerivAt (fun r ↦ (r ^ (n - 1) * φ r) / r ^ (n - 1))
        ((ψ * r₀ ^ (n - 1) - (r₀ ^ (n - 1) * φ r₀) * (((n - 1 : ℕ) : ℝ) * r₀ ^ (n - 1 - 1))) /
          (r₀ ^ (n - 1)) ^ 2) r₀ :=
      h1.div h2 (pow_ne_zero _ hr₀.ne')
    have h4 : (fun r ↦ (r ^ (n - 1) * φ r) / r ^ (n - 1)) =ᶠ[𝓝 r₀] φ := by
      filter_upwards [continuousAt_id.eventually_ne hr₀.ne'] with r hr
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hr)
    exact (h3.congr_of_eventuallyEq h4.symm).differentiableAt
  have hflux_ev : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
      pLaplaceFlux p (fun z ↦ u ‖z‖) y i = (φ ‖y‖ / ‖y‖) * y i := by
    have hy_ne : ∀ᶠ y in 𝓝 x, y ≠ 0 := continuousAt_id.eventually_ne hx
    have hu_y : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u ‖y‖ :=
      continuous_norm.continuousAt.eventually hu
    filter_upwards [hy_ne, hu_y] with y hy huy i
    rw [pLaplaceFlux_def, norm_gradVec_radial hy huy, gradVec_radial hy huy]
    simp only [PiLp.smul_apply, smul_eq_mul, φ]
    ring
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y ↦ pLaplaceFlux p (fun z ↦ u ‖z‖) y i) x (EuclideanSpace.single i 1) =
        deriv (fun r ↦ φ r / r) r₀ * (x i ^ 2 / r₀) + φ r₀ / r₀ := by
    intro i
    let g : ℝ → ℝ := fun r ↦ φ r / r
    have hg : DifferentiableAt ℝ g r₀ := hφ_diff.div differentiableAt_id hr₀.ne'
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖)
        (deriv g r₀ • (r₀⁻¹ • innerSL ℝ x)) x := by
      simpa [Function.comp_def] using
        hg.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖ * y i)
        (g ‖x‖ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i +
          x i • (deriv g r₀ • (r₀⁻¹ • innerSL ℝ x))) x :=
      h1.mul h2
    have hfd_eq : fderiv ℝ (fun y ↦ pLaplaceFlux p (fun z ↦ u ‖z‖) y i) x =
        fderiv ℝ (fun y ↦ g ‖y‖ * y i) x := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hflux_ev] with y hy
      exact hy i
    rw [hfd_eq, hfd.fderiv]
    simp only [add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
    ring
  rw [pLaplace_def]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum_sq : ∑ i : Fin n, x i ^ 2 / r₀ = r₀ := by
    rw [← Finset.sum_div]
    have hnsq : ∑ i : Fin n, x i ^ 2 = r₀ ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq x
      simpa [r₀, sq] using h.symm
    rw [hnsq, sq, mul_div_cancel_right₀ _ hr₀.ne']
  rw [hsum_sq]
  have hprod : deriv (fun r ↦ r ^ (n - 1) * φ r) r₀ = ψ := by
    have h1 : HasDerivAt (fun r ↦ r ^ (n - 1) * φ r) ψ r₀ := by
      simpa [φ, mul_assoc] using hψ
    exact h1.deriv
  have hderiv_mul : deriv (fun r ↦ r ^ (n - 1) * φ r) r₀ =
      ((n - 1 : ℕ) : ℝ) * r₀ ^ (n - 1 - 1) * φ r₀ + r₀ ^ (n - 1) * deriv φ r₀ := by
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * r₀ ^ (n - 1 - 1)) r₀ :=
      hasDerivAt_pow (n - 1) r₀
    exact (h2.mul hφ_diff.hasDerivAt).deriv
  have hderiv_div : deriv (fun r ↦ φ r / r) r₀ =
      (deriv φ r₀ * r₀ - φ r₀) / r₀ ^ 2 := by
    have hd := (hφ_diff.hasDerivAt.fun_div (hasDerivAt_id r₀) hr₀.ne').deriv
    simpa only [id_eq, mul_one] using hd
  rw [hderiv_div]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hrel : ψ = r₀ ^ m * ((deriv φ r₀ * r₀ - φ r₀) / r₀ ^ 2 * r₀ +
      ((m + 1 : ℕ) : ℝ) * (φ r₀ / r₀)) := by
    rw [← hprod, hderiv_mul]
    rcases m with _ | k
    · simp
      field_simp [hr₀.ne']
      ring
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : r₀ ^ (k + 1) = r₀ ^ k * r₀ := pow_succ r₀ k
      rw [hpow]
      field_simp [hr₀.ne']
      ring
  have hexp : -(↑(m + 1) - 1 : ℤ) = -((m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hrel, hexp, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ hr₀.ne')]

/-- A radial positive solution $(u, v)$ on a radial interval `I` (typically `Set.Ioo 0 R` for
the ball $B_R$ or `Set.Ioi 0` for $\mathbb{R}^n$) satisfying the radial ODE system `\eqref{sysrad1}`
with $u'(0) = v'(0) = 0$, positivity on `I`, and non-constancy near the origin (`u 0 < u r` and
`v 0 < v r` for all $r \in I$). -/
structure IsRadialSysSolution (p : ℝ) (n : ℕ) (α : ℝ) (f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ)
    (I : Set ℝ) (u v : ℝ → ℝ) : Prop where
  /-- Continuity of $u$ on $\{0\} \cup I$. -/
  u_cont : ContinuousOn u (insert 0 I)
  /-- Continuity of $v$ on $\{0\} \cup I$. -/
  v_cont : ContinuousOn v (insert 0 I)
  /-- Continuity of $u'$ on $\{0\} \cup I$. -/
  u_deriv_cont : ContinuousOn (deriv u) (insert 0 I)
  /-- Continuity of $v'$ on $\{0\} \cup I$. -/
  v_deriv_cont : ContinuousOn (deriv v) (insert 0 I)
  /-- Differentiability of $u$ on $I$. -/
  u_diff : DifferentiableOn ℝ u I
  /-- Differentiability of $v$ on $I$. -/
  v_diff : DifferentiableOn ℝ v I
  /-- Radial symmetry boundary condition $u'(0) = 0$. -/
  u_deriv_zero : deriv u 0 = 0
  /-- Radial symmetry boundary condition $v'(0) = 0$. -/
  v_deriv_zero : deriv v 0 = 0
  /-- Positivity of $u$ on $I$. -/
  u_pos : ∀ r ∈ I, 0 < u r
  /-- Positivity of $v$ on $I$. -/
  v_pos : ∀ r ∈ I, 0 < v r
  /-- Non-constancy of $u$ near $0$: $u(0) < u(r)$ on $I$. -/
  u_nontriv : ∀ r ∈ I, u 0 < u r
  /-- Non-constancy of $v$ near $0$: $v(0) < v(r)$ on $I$. -/
  v_nontriv : ∀ r ∈ I, v 0 < v r
  /-- First radial $p$-Laplace equation on $I$. -/
  eq₁ : ∀ r ∈ I,
    HasDerivAt (fun s ↦ s ^ (n - 1) * deriv u s * |deriv u s| ^ (p - 2))
      (r ^ (n - 1) * f₁ r * g₁ (v r) * |deriv u r| ^ α) r
  /-- Second radial $p$-Laplace equation on $I$. -/
  eq₂ : ∀ r ∈ I,
    HasDerivAt (fun s ↦ s ^ (n - 1) * deriv v s * |deriv v s| ^ (p - 2))
      (r ^ (n - 1) * f₂ r * g₂ (v r) * g₃ |deriv u r|) r

/-- Assumption `(B1)`: each $f_i, g_j, h_j$ is continuous and non-decreasing on $[0, \infty)$ and
strictly positive on $(0, \infty)$. -/
structure HypB1 (f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ) : Prop where
  /-- Continuity of $f_1$ on $[0, \infty)$. -/
  f₁_cont : ContinuousOn f₁ (Ici 0)
  /-- Continuity of $f_2$ on $[0, \infty)$. -/
  f₂_cont : ContinuousOn f₂ (Ici 0)
  /-- Continuity of $g_1$ on $[0, \infty)$. -/
  g₁_cont : ContinuousOn g₁ (Ici 0)
  /-- Continuity of $g_2$ on $[0, \infty)$. -/
  g₂_cont : ContinuousOn g₂ (Ici 0)
  /-- Continuity of $g_3$ on $[0, \infty)$. -/
  g₃_cont : ContinuousOn g₃ (Ici 0)
  /-- Continuity of $h_1$ on $[0, \infty)$. -/
  h₁_cont : ContinuousOn h₁ (Ici 0)
  /-- Continuity of $h_2$ on $[0, \infty)$. -/
  h₂_cont : ContinuousOn h₂ (Ici 0)
  /-- Continuity of $h_3$ on $[0, \infty)$. -/
  h₃_cont : ContinuousOn h₃ (Ici 0)
  /-- Monotonicity of $f_1$ on $[0, \infty)$. -/
  f₁_mono : MonotoneOn f₁ (Ici 0)
  /-- Monotonicity of $f_2$ on $[0, \infty)$. -/
  f₂_mono : MonotoneOn f₂ (Ici 0)
  /-- Monotonicity of $g_1$ on $[0, \infty)$. -/
  g₁_mono : MonotoneOn g₁ (Ici 0)
  /-- Monotonicity of $g_2$ on $[0, \infty)$. -/
  g₂_mono : MonotoneOn g₂ (Ici 0)
  /-- Monotonicity of $g_3$ on $[0, \infty)$. -/
  g₃_mono : MonotoneOn g₃ (Ici 0)
  /-- Monotonicity of $h_1$ on $[0, \infty)$. -/
  h₁_mono : MonotoneOn h₁ (Ici 0)
  /-- Monotonicity of $h_2$ on $[0, \infty)$. -/
  h₂_mono : MonotoneOn h₂ (Ici 0)
  /-- Monotonicity of $h_3$ on $[0, \infty)$. -/
  h₃_mono : MonotoneOn h₃ (Ici 0)
  /-- Positivity of $f_1$ on $(0, \infty)$. -/
  f₁_pos : ∀ s ∈ Ioi 0, 0 < f₁ s
  /-- Positivity of $f_2$ on $(0, \infty)$. -/
  f₂_pos : ∀ s ∈ Ioi 0, 0 < f₂ s
  /-- Positivity of $g_1$ on $(0, \infty)$. -/
  g₁_pos : ∀ s ∈ Ioi 0, 0 < g₁ s
  /-- Positivity of $g_2$ on $(0, \infty)$. -/
  g₂_pos : ∀ s ∈ Ioi 0, 0 < g₂ s
  /-- Positivity of $g_3$ on $(0, \infty)$. -/
  g₃_pos : ∀ s ∈ Ioi 0, 0 < g₃ s
  /-- Positivity of $h_1$ on $(0, \infty)$. -/
  h₁_pos : ∀ s ∈ Ioi 0, 0 < h₁ s
  /-- Positivity of $h_2$ on $(0, \infty)$. -/
  h₂_pos : ∀ s ∈ Ioi 0, 0 < h₂ s
  /-- Positivity of $h_3$ on $(0, \infty)$. -/
  h₃_pos : ∀ s ∈ Ioi 0, 0 < h₃ s

/-- Assumption `(B2)`: each $g_j, h_j$ is differentiable on $(0, \infty)$, and $g_1, g_2$ are
strictly increasing on $(0, \infty)$. -/
structure HypB2 (g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ) : Prop where
  /-- Differentiability of $g_1$ on $(0, \infty)$. -/
  g₁_diff : DifferentiableOn ℝ g₁ (Ioi 0)
  /-- Differentiability of $g_2$ on $(0, \infty)$. -/
  g₂_diff : DifferentiableOn ℝ g₂ (Ioi 0)
  /-- Differentiability of $g_3$ on $(0, \infty)$. -/
  g₃_diff : DifferentiableOn ℝ g₃ (Ioi 0)
  /-- Differentiability of $h_1$ on $(0, \infty)$. -/
  h₁_diff : DifferentiableOn ℝ h₁ (Ioi 0)
  /-- Differentiability of $h_2$ on $(0, \infty)$. -/
  h₂_diff : DifferentiableOn ℝ h₂ (Ioi 0)
  /-- Differentiability of $h_3$ on $(0, \infty)$. -/
  h₃_diff : DifferentiableOn ℝ h₃ (Ioi 0)
  /-- Strict monotonicity of $g_1$ on $(0, \infty)$. -/
  g₁_strictMono : StrictMonoOn g₁ (Ioi 0)
  /-- Strict monotonicity of $g_2$ on $(0, \infty)$. -/
  g₂_strictMono : StrictMonoOn g₂ (Ioi 0)

/-- The comparison quotient $Q_j(s, t) = g_j(s t) / h_j(t)$. -/
noncomputable def quotientQ (g h : ℝ → ℝ) (s t : ℝ) : ℝ :=
  g (s * t) / h t

lemma quotientQ_def (g h : ℝ → ℝ) (s t : ℝ) :
    quotientQ g h s t = g (s * t) / h t :=
  rfl

/-- Assumption `(B3)`: for every $s \ge 1$, the quotient $t \mapsto Q_j(s, t) = g_j(s t)/h_j(t)$
is non-increasing on $(0, \infty)$ for $j = 1, 2, 3$. -/
structure HypB3 (g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ) : Prop where
  /-- Antitonicity of $t \mapsto Q_1(s, t)$ on $(0, \infty)$ for $s \ge 1$. -/
  q₁_anti : ∀ s ≥ 1, AntitoneOn (quotientQ g₁ h₁ s) (Ioi 0)
  /-- Antitonicity of $t \mapsto Q_2(s, t)$ on $(0, \infty)$ for $s \ge 1$. -/
  q₂_anti : ∀ s ≥ 1, AntitoneOn (quotientQ g₂ h₂ s) (Ioi 0)
  /-- Antitonicity of $t \mapsto Q_3(s, t)$ on $(0, \infty)$ for $s \ge 1$. -/
  q₃_anti : ∀ s ≥ 1, AntitoneOn (quotientQ g₃ h₃ s) (Ioi 0)

/-- Assumption `(B4)`: there exist exponents $k_1, k_2, k_3 \ge 0$ such that
$\lim_{t \to \infty} Q_j(s, t) = s^{k_j}$ for all $s \ge 1$ and $j = 1, 2, 3$. -/
structure HypB4 (g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ) (k₁ k₂ k₃ : ℝ) : Prop where
  /-- Nonnegativity of $k_1$. -/
  k₁_nonneg : 0 ≤ k₁
  /-- Nonnegativity of $k_2$. -/
  k₂_nonneg : 0 ≤ k₂
  /-- Nonnegativity of $k_3$. -/
  k₃_nonneg : 0 ≤ k₃
  /-- Asymptotic limit of $Q_1(s, t)$ as $t \to \infty$. -/
  q₁_tendsto : ∀ s ≥ 1, Tendsto (quotientQ g₁ h₁ s) atTop (𝓝 (s ^ k₁))
  /-- Asymptotic limit of $Q_2(s, t)$ as $t \to \infty$. -/
  q₂_tendsto : ∀ s ≥ 1, Tendsto (quotientQ g₂ h₂ s) atTop (𝓝 (s ^ k₂))
  /-- Asymptotic limit of $Q_3(s, t)$ as $t \to \infty$. -/
  q₃_tendsto : ∀ s ≥ 1, Tendsto (quotientQ g₃ h₃ s) atTop (𝓝 (s ^ k₃))

/-- Assumption `(B5)`: $g_j(t) \ge h_j(t)$ for all $t > 0$ and $j = 1, 2, 3$. -/
structure HypB5 (g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ) : Prop where
  /-- Pointwise dominance $g_1(t) \ge h_1(t)$ on $(0, \infty)$. -/
  g₁_ge : ∀ t ∈ Ioi 0, h₁ t ≤ g₁ t
  /-- Pointwise dominance $g_2(t) \ge h_2(t)$ on $(0, \infty)$. -/
  g₂_ge : ∀ t ∈ Ioi 0, h₂ t ≤ g₂ t
  /-- Pointwise dominance $g_3(t) \ge h_3(t)$ on $(0, \infty)$. -/
  g₃_ge : ∀ t ∈ Ioi 0, h₃ t ≤ g₃ t

/-- Assumptions `(B3)` and `(B4)` imply $Q_j(s, t) \ge s^{k_j}$ for all $s \ge 1$ and $t > 0$. -/
lemma quotientQ_ge_rpow {g h : ℝ → ℝ} {k s t : ℝ} (ht : 0 < t)
    (hanti : AntitoneOn (quotientQ g h s) (Ioi 0))
    (hlim : Tendsto (quotientQ g h s) atTop (𝓝 (s ^ k))) :
    s ^ k ≤ quotientQ g h s t := by
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop t] with T hle
  exact hanti ht (lt_of_lt_of_le ht hle) hle

/-- Assumptions `(B3)` and `(B4)` imply `(B5)`. -/
theorem hypB5_of_hypB3_hypB4 {g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ} {k₁ k₂ k₃ : ℝ}
    (hb₁ : ∀ t ∈ Ioi 0, 0 < h₁ t) (hb₂ : ∀ t ∈ Ioi 0, 0 < h₂ t)
    (hb₃ : ∀ t ∈ Ioi 0, 0 < h₃ t)
    (hb3 : HypB3 g₁ g₂ g₃ h₁ h₂ h₃) (hb4 : HypB4 g₁ g₂ g₃ h₁ h₂ h₃ k₁ k₂ k₃) :
    HypB5 g₁ g₂ g₃ h₁ h₂ h₃ where
  g₁_ge t ht := by
    have hq := quotientQ_ge_rpow (k := k₁) ht
      (hb3.q₁_anti 1 le_rfl) (hb4.q₁_tendsto 1 le_rfl)
    rw [quotientQ_def, one_mul, Real.one_rpow, one_le_div (hb₁ t ht)] at hq
    exact hq
  g₂_ge t ht := by
    have hq := quotientQ_ge_rpow (k := k₂) ht
      (hb3.q₂_anti 1 le_rfl) (hb4.q₂_tendsto 1 le_rfl)
    rw [quotientQ_def, one_mul, Real.one_rpow, one_le_div (hb₂ t ht)] at hq
    exact hq
  g₃_ge t ht := by
    have hq := quotientQ_ge_rpow (k := k₃) ht
      (hb3.q₃_anti 1 le_rfl) (hb4.q₃_tendsto 1 le_rfl)
    rw [quotientQ_def, one_mul, Real.one_rpow, one_le_div (hb₃ t ht)] at hq
    exact hq

/-- Assumption `(A1)`: each $g_j$ is continuous on $[0, \infty)$, differentiable on $(0, \infty)$,
and non-decreasing on $[0, \infty)$. -/
structure HypA1 (g₁ g₂ g₃ : ℝ → ℝ) : Prop where
  /-- Continuity of $g_1$ on $[0, \infty)$. -/
  g₁_cont : ContinuousOn g₁ (Ici 0)
  /-- Continuity of $g_2$ on $[0, \infty)$. -/
  g₂_cont : ContinuousOn g₂ (Ici 0)
  /-- Continuity of $g_3$ on $[0, \infty)$. -/
  g₃_cont : ContinuousOn g₃ (Ici 0)
  /-- Differentiability of $g_1$ on $(0, \infty)$. -/
  g₁_diff : DifferentiableOn ℝ g₁ (Ioi 0)
  /-- Differentiability of $g_2$ on $(0, \infty)$. -/
  g₂_diff : DifferentiableOn ℝ g₂ (Ioi 0)
  /-- Differentiability of $g_3$ on $(0, \infty)$. -/
  g₃_diff : DifferentiableOn ℝ g₃ (Ioi 0)
  /-- Monotonicity of $g_1$ on $[0, \infty)$. -/
  g₁_mono : MonotoneOn g₁ (Ici 0)
  /-- Monotonicity of $g_2$ on $[0, \infty)$. -/
  g₂_mono : MonotoneOn g₂ (Ici 0)
  /-- Monotonicity of $g_3$ on $[0, \infty)$. -/
  g₃_mono : MonotoneOn g₃ (Ici 0)

/-- Assumption `(A2)`: each $g_j$ is positive on $(0, \infty)$, and $g_1, g_2$ are strictly
increasing on $(0, \infty)$. -/
structure HypA2 (g₁ g₂ g₃ : ℝ → ℝ) : Prop where
  /-- Positivity of $g_1$ on $(0, \infty)$. -/
  g₁_pos : ∀ s ∈ Ioi 0, 0 < g₁ s
  /-- Positivity of $g_2$ on $(0, \infty)$. -/
  g₂_pos : ∀ s ∈ Ioi 0, 0 < g₂ s
  /-- Positivity of $g_3$ on $(0, \infty)$. -/
  g₃_pos : ∀ s ∈ Ioi 0, 0 < g₃ s
  /-- Strict monotonicity of $g_1$ on $(0, \infty)$. -/
  g₁_strictMono : StrictMonoOn g₁ (Ioi 0)
  /-- Strict monotonicity of $g_2$ on $(0, \infty)$. -/
  g₂_strictMono : StrictMonoOn g₂ (Ioi 0)

/-- Assumption `(A3)`: there exist $k_1, k_2, k_3 \ge 0$ such that $g_j(s)/s^{k_j}$ is
non-increasing on $(0, \infty)$ with limit $1$ as $s \to \infty$. -/
structure HypA3 (g₁ g₂ g₃ : ℝ → ℝ) (k₁ k₂ k₃ : ℝ) : Prop where
  /-- Nonnegativity of $k_1$. -/
  k₁_nonneg : 0 ≤ k₁
  /-- Nonnegativity of $k_2$. -/
  k₂_nonneg : 0 ≤ k₂
  /-- Nonnegativity of $k_3$. -/
  k₃_nonneg : 0 ≤ k₃
  /-- Antitonicity of $s \mapsto g_1(s)/s^{k_1}$ on $(0, \infty)$. -/
  ratio₁_anti : AntitoneOn (fun s ↦ g₁ s / s ^ k₁) (Ioi 0)
  /-- Antitonicity of $s \mapsto g_2(s)/s^{k_2}$ on $(0, \infty)$. -/
  ratio₂_anti : AntitoneOn (fun s ↦ g₂ s / s ^ k₂) (Ioi 0)
  /-- Antitonicity of $s \mapsto g_3(s)/s^{k_3}$ on $(0, \infty)$. -/
  ratio₃_anti : AntitoneOn (fun s ↦ g₃ s / s ^ k₃) (Ioi 0)
  /-- Asymptotic limit $\lim_{s \to \infty} g_1(s)/s^{k_1} = 1$. -/
  ratio₁_tendsto : Tendsto (fun s ↦ g₁ s / s ^ k₁) atTop (𝓝 1)
  /-- Asymptotic limit $\lim_{s \to \infty} g_2(s)/s^{k_2} = 1$. -/
  ratio₂_tendsto : Tendsto (fun s ↦ g₂ s / s ^ k₂) atTop (𝓝 1)
  /-- Asymptotic limit $\lim_{s \to \infty} g_3(s)/s^{k_3} = 1$. -/
  ratio₃_tendsto : Tendsto (fun s ↦ g₃ s / s ^ k₃) atTop (𝓝 1)

/-- Existence and subcriticality condition `\eqref{excon}`:
$0 \le \alpha < p - 1$ and $(p - 1 - \alpha)(p - 1 - k_2) > k_1 k_3$. -/
structure ExistenceCond (p α k₁ k₂ k₃ : ℝ) : Prop where
  /-- Nonnegativity of gradient exponent $\alpha$. -/
  alpha_nonneg : 0 ≤ α
  /-- Upper bound $\alpha < p - 1$. -/
  alpha_lt : α < p - 1
  /-- Coupling inequality $(p - 1 - \alpha)(p - 1 - k_2) > k_1 k_3$. -/
  coupling_gt : k₁ * k₃ < (p - 1 - α) * (p - 1 - k₂)

/-- Origin vanishing and finite ratio condition `\eqref{origin}` on $(u_0, v_0)$:
$u_0(0) = v_0(0) = 0$ and $\lim_{r \to 0^+} u_0(r)/u_0'(r)$, $\lim_{r \to 0^+} v_0(r)/v_0'(r)$
exist as finite real numbers. -/
structure OriginDecayCond (u₀ v₀ : ℝ → ℝ) : Prop where
  /-- Vanishing of $u_0$ at $0$. -/
  u₀_zero : u₀ 0 = 0
  /-- Vanishing of $v_0$ at $0$. -/
  v₀_zero : v₀ 0 = 0
  /-- Finite right-hand limit of $u_0(r)/u_0'(r)$ at $0$. -/
  u₀_ratio_tendsto : ∃ L₁ : ℝ, Tendsto (fun r ↦ u₀ r / deriv u₀ r) (𝓝[>] 0) (𝓝 L₁)
  /-- Finite right-hand limit of $v_0(r)/v_0'(r)$ at $0$. -/
  v₀_ratio_tendsto : ∃ L₂ : ℝ, Tendsto (fun r ↦ v₀ r / deriv v₀ r) (𝓝[>] 0) (𝓝 L₂)

/-- Solution ratio $\mathcal{U}(r) = u(r) / u_0(r)$. -/
noncomputable def quotientU (u u₀ : ℝ → ℝ) (r : ℝ) : ℝ := u r / u₀ r

/-- Solution ratio $\mathcal{V}(r) = v(r) / v_0(r)$. -/
noncomputable def quotientV (v v₀ : ℝ → ℝ) (r : ℝ) : ℝ := v r / v₀ r

/-- Derivative ratio $\mathcal{W}(r) = u'(r) / u_0'(r)$. -/
noncomputable def quotientW (u u₀ : ℝ → ℝ) (r : ℝ) : ℝ := deriv u r / deriv u₀ r

/-- Derivative ratio $\mathcal{Y}(r) = v'(r) / v_0'(r)$. -/
noncomputable def quotientY (v v₀ : ℝ → ℝ) (r : ℝ) : ℝ := deriv v r / deriv v₀ r

lemma quotientU_def (u u₀ : ℝ → ℝ) (r : ℝ) : quotientU u u₀ r = u r / u₀ r := rfl

lemma quotientV_def (v v₀ : ℝ → ℝ) (r : ℝ) : quotientV v v₀ r = v r / v₀ r := rfl

lemma quotientW_def (u u₀ : ℝ → ℝ) (r : ℝ) : quotientW u u₀ r = deriv u r / deriv u₀ r := rfl

lemma quotientY_def (v v₀ : ℝ → ℝ) (r : ℝ) : quotientY v v₀ r = deriv v r / deriv v₀ r := rfl

private lemma continuousOn_rpow_Ici {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun r : ℝ ↦ r ^ a) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
  · rcases eq_or_lt_of_le ha with rfl | hapos
    · simp only [Real.rpow_zero]
      exact continuousWithinAt_const
    · exact (Real.continuous_rpow_const ha).continuousAt.continuousWithinAt
  · exact (Real.continuousAt_rpow_const x a (Or.inl hxpos.ne')).continuousWithinAt

private lemma monotoneOn_rpow_Ici {a : ℝ} (ha : 0 ≤ a) :
    MonotoneOn (fun r : ℝ ↦ r ^ a) (Ici 0) := by
  intro x hx y hy hxy
  exact Real.rpow_le_rpow (mem_Ici.mp hx) hxy ha

/-- Specialization of `(A1)`–`(A3)` to $f_i(r) = c_i r^{m_i}$ and $h_j(s) = s^{k_j}$ yields
`(B1)`–`(B5)`. -/
theorem hypB_of_hypA {c₁ c₂ m₁ m₂ k₁ k₂ k₃ : ℝ} {g₁ g₂ g₃ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (ha1 : HypA1 g₁ g₂ g₃) (ha2 : HypA2 g₁ g₂ g₃) (ha3 : HypA3 g₁ g₂ g₃ k₁ k₂ k₃) :
    HypB1 (fun r ↦ c₁ * r ^ m₁) (fun r ↦ c₂ * r ^ m₂) g₁ g₂ g₃
      (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) ∧
    HypB2 g₁ g₂ g₃ (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) ∧
    HypB3 g₁ g₂ g₃ (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) ∧
    HypB4 g₁ g₂ g₃ (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) k₁ k₂ k₃ ∧
    HypB5 g₁ g₂ g₃ (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) := by
  have hb1 : HypB1 (fun r ↦ c₁ * r ^ m₁) (fun r ↦ c₂ * r ^ m₂) g₁ g₂ g₃
      (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) := {
    f₁_cont := continuousOn_const.mul (continuousOn_rpow_Ici hm₁)
    f₂_cont := continuousOn_const.mul (continuousOn_rpow_Ici hm₂)
    g₁_cont := ha1.g₁_cont
    g₂_cont := ha1.g₂_cont
    g₃_cont := ha1.g₃_cont
    h₁_cont := continuousOn_rpow_Ici ha3.k₁_nonneg
    h₂_cont := continuousOn_rpow_Ici ha3.k₂_nonneg
    h₃_cont := continuousOn_rpow_Ici ha3.k₃_nonneg
    f₁_mono := fun x hx y hy hxy ↦
      mul_le_mul_of_nonneg_left (monotoneOn_rpow_Ici hm₁ hx hy hxy) hc₁.le
    f₂_mono := fun x hx y hy hxy ↦
      mul_le_mul_of_nonneg_left (monotoneOn_rpow_Ici hm₂ hx hy hxy) hc₂.le
    g₁_mono := ha1.g₁_mono
    g₂_mono := ha1.g₂_mono
    g₃_mono := ha1.g₃_mono
    h₁_mono := monotoneOn_rpow_Ici ha3.k₁_nonneg
    h₂_mono := monotoneOn_rpow_Ici ha3.k₂_nonneg
    h₃_mono := monotoneOn_rpow_Ici ha3.k₃_nonneg
    f₁_pos := fun s hs ↦ mul_pos hc₁ (Real.rpow_pos_of_pos (mem_Ioi.mp hs) _)
    f₂_pos := fun s hs ↦ mul_pos hc₂ (Real.rpow_pos_of_pos (mem_Ioi.mp hs) _)
    g₁_pos := ha2.g₁_pos
    g₂_pos := ha2.g₂_pos
    g₃_pos := ha2.g₃_pos
    h₁_pos := fun s hs ↦ Real.rpow_pos_of_pos (mem_Ioi.mp hs) _
    h₂_pos := fun s hs ↦ Real.rpow_pos_of_pos (mem_Ioi.mp hs) _
    h₃_pos := fun s hs ↦ Real.rpow_pos_of_pos (mem_Ioi.mp hs) _
  }
  have hrpow_diff : ∀ k : ℝ, DifferentiableOn ℝ (fun s : ℝ ↦ s ^ k) (Ioi 0) := fun k x hx ↦
    (Real.differentiableAt_rpow_const_of_ne k (mem_Ioi.mp hx).ne').differentiableWithinAt
  have hb2 : HypB2 g₁ g₂ g₃ (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) := {
    g₁_diff := ha1.g₁_diff
    g₂_diff := ha1.g₂_diff
    g₃_diff := ha1.g₃_diff
    h₁_diff := hrpow_diff k₁
    h₂_diff := hrpow_diff k₂
    h₃_diff := hrpow_diff k₃
    g₁_strictMono := ha2.g₁_strictMono
    g₂_strictMono := ha2.g₂_strictMono
  }
  have hq_eq : ∀ (g : ℝ → ℝ) (k s t : ℝ), 0 < s → 0 < t →
      quotientQ g (fun r ↦ r ^ k) s t = (g (s * t) / (s * t) ^ k) * s ^ k := by
    intro g k s t hs ht
    rw [quotientQ_def, Real.mul_rpow hs.le ht.le, mul_comm (s ^ k) (t ^ k), div_mul_eq_div_div,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs k).ne']
  have hanti_helper : ∀ (g : ℝ → ℝ) (k : ℝ),
      AntitoneOn (fun r ↦ g r / r ^ k) (Ioi 0) →
      ∀ s ≥ 1, AntitoneOn (quotientQ g (fun r ↦ r ^ k) s) (Ioi 0) := by
    intro g k hanti s hs t₁ ht₁ t₂ ht₂ hle
    have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    rw [hq_eq g k s t₁ hspos (mem_Ioi.mp ht₁),
      hq_eq g k s t₂ hspos (mem_Ioi.mp ht₂)]
    exact mul_le_mul_of_nonneg_right
      (hanti (mul_pos hspos ht₁) (mul_pos hspos ht₂) (mul_le_mul_of_nonneg_left hle hspos.le))
      (Real.rpow_nonneg hspos.le k)
  have hb3 : HypB3 g₁ g₂ g₃ (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) := {
    q₁_anti := hanti_helper g₁ k₁ ha3.ratio₁_anti
    q₂_anti := hanti_helper g₂ k₂ ha3.ratio₂_anti
    q₃_anti := hanti_helper g₃ k₃ ha3.ratio₃_anti
  }
  have htend_helper : ∀ (g : ℝ → ℝ) (k : ℝ),
      Tendsto (fun r ↦ g r / r ^ k) atTop (𝓝 1) →
      ∀ s ≥ 1, Tendsto (quotientQ g (fun r ↦ r ^ k) s) atTop (𝓝 (s ^ k)) := by
    intro g k hlim s hs
    have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hmul : Tendsto (fun t : ℝ ↦ s * t) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop hspos tendsto_id
    have hcomp : Tendsto (fun t : ℝ ↦ (g (s * t) / (s * t) ^ k) * s ^ k) atTop (𝓝 (1 * s ^ k)) :=
      (hlim.comp hmul).mul tendsto_const_nhds
    rw [one_mul] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hq_eq g k s t hspos ht).symm
  have hb4 : HypB4 g₁ g₂ g₃ (fun s ↦ s ^ k₁) (fun s ↦ s ^ k₂) (fun s ↦ s ^ k₃) k₁ k₂ k₃ := {
    k₁_nonneg := ha3.k₁_nonneg
    k₂_nonneg := ha3.k₂_nonneg
    k₃_nonneg := ha3.k₃_nonneg
    q₁_tendsto := htend_helper g₁ k₁ ha3.ratio₁_tendsto
    q₂_tendsto := htend_helper g₂ k₂ ha3.ratio₂_tendsto
    q₃_tendsto := htend_helper g₃ k₃ ha3.ratio₃_tendsto
  }
  exact ⟨hb1, hb2, hb3, hb4, hypB5_of_hypB3_hypB4 hb1.h₁_pos hb1.h₂_pos hb1.h₃_pos hb3 hb4⟩

end Papers.arxiv_2307_00585

end
