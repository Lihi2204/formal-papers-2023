module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Garra, Francesco Maltese, "A note
   on nonlinear diffusive equations on Poincar\'e half plane", arXiv:2309.13400,
   https://arxiv.org/abs/2309.13400. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
public import Papers.arxiv_2309_13400.RadialHyperbolic

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Nonlinear Diffusive Equations on the Poincaré Half-Plane: First Separable Case

Formalizes Subsection 2.1 ("A first interesting case") and eqs. `(1)`, `(2in)` of Garra and
Maltese (`arXiv:2309.13400`), except the Laguerre / Bessel–Clifford $C_0$ specialization which is
factored into `Papers.«arxiv-2309.13400».LaguerreCase`:

1. **Theorem 1 (`theorem_one_separable_solution`, `theorem_one_separable_solution_nat`)**:
   separable exact solution
   $u(\eta, t) = f(t)\bigl(c_1 \ln(\tanh(\eta / 2)) + c_2\bigr)^{1 / n}$ of
   $\widehat{O}_t u = \Delta_H u^n - u$ ($n > 1$) whenever $\widehat{O}_t f(t) = -f(t)$.
2. **Caputo time-fractional case (`caputo_mittagLeffler_solution`)**: specialization to
   $\widehat{O}_t = {}^C D_{0^+}^\beta$ ($0 < \beta < 1$) with $f(t) = E_\beta(-t^\beta)$,
   reusing `MeasureTheory.caputoDeriv_mittagLefflerOne_mul_rpow` and `Real.mittagLeffler_neg_pos`,
   plus a 2D `UpperHalfPlane` lifting (`caputo_mittagLeffler_solution_upperHalfPlane`).
3. **Classical exponential case (`classical_exp_solution`)**: specialization $\beta = 1$ with
   $f(t) = e^{-t}$.
4. **Proposition 1 (`prop_one_periodic_solution`, `prop_one_periodic_solution_nat`,
   `prop_one_solution_periodic`)**: complex-valued time-periodic separating solution
   $u(\eta, t) = \exp(\frac{i\omega}{\alpha} t)(c_1 \ln(\tanh(\eta / 2)) + c_2)^{1/n}$ of
   $\partial_t u - \frac{i\omega}{\alpha} u = \Delta_H u^n$.

## Source correspondence

- `main.tex` (`arXiv:2309.13400`, Subsection 2.1):
  - Eq. `\label{3.5}` and Theorem `\label{2}` (`main.tex:133-167`):
    `theorem_one_separable_solution`, `theorem_one_separable_solution_nat`,
    `theorem_one_linearMap_solution`.
  - Eqs. `\label{1}`, `\label{a}`, `\label{aa}` (`main.tex:107-109, 169-182`):
    `caputo_mittagLeffler_solution`, `caputo_mittagLeffler_solution_pos`,
    `caputo_mittagLeffler_solution_upperHalfPlane`.
  - Eqs. `\label{abis}`, `\label{aas}` (`main.tex:183-190`): `classical_exp_solution`.
  - Proposition 1, Eqs. (2.11)–(2.12) (`main.tex:208-218`): `prop_one_periodic_solution`,
    `prop_one_periodic_solution_nat`, `prop_one_solution_periodic`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology UpperHalfPlane

namespace Papers.arxiv_2309_13400

/-! ### Theorem 1: Generalized Separation of Variables for $\widehat{O}_t u = \Delta_H u^n - u$ -/

private lemma tanh_half_pos {η : ℝ} (hη : 0 < η) : 0 < Real.tanh (η / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (half_pos hη)) (Real.cosh_pos _)

private lemma eventually_spatial_pos {c₁ c₂ η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    ∀ᶠ ξ in 𝓝 η, 0 < c₁ * Real.log (Real.tanh (ξ / 2)) + c₂ := by
  have hc : ContinuousAt (fun ξ : ℝ ↦ c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) η := by
    have hdiv : ContinuousAt (fun ξ : ℝ ↦ ξ / 2) η := continuousAt_id.div_const 2
    have htan : ContinuousAt (fun ξ : ℝ ↦ Real.tanh (ξ / 2)) η :=
      Real.continuous_tanh.continuousAt.comp hdiv
    have hlog : ContinuousAt (fun ξ : ℝ ↦ Real.log (Real.tanh (ξ / 2))) η :=
      htan.log (tanh_half_pos hη).ne'
    exact (continuousAt_const.mul hlog).add continuousAt_const
  exact hc.eventually (Ioi_mem_nhds hpos)

/-- Vanishing of the radial hyperbolic Laplacian on $\bigl(a (c_1 \ln(\tanh(\eta/2)) +
c_2)^{1/n}\bigr)^n$ whenever $a \ge 0$, $n \neq 0$, $\eta > 0$, and the kernel argument is
positive. -/
theorem radialHyperbolicLaplacian_rpow_kernel_zero
    {a n c₁ c₂ η : ℝ} (ha : 0 ≤ a) (hn : n ≠ 0) (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    radialHyperbolicLaplacian
      (fun ξ ↦ (a * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)) ^ n) η = 0 := by
  have hev : (fun ξ ↦ (a * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)) ^ n) =ᶠ[𝓝 η]
      fun ξ ↦ a ^ n * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) := by
    filter_upwards [eventually_spatial_pos hη hpos] with ξ hξ
    rw [Real.mul_rpow ha (Real.rpow_nonneg hξ.le _),
      ← Real.rpow_mul hξ.le, one_div_mul_cancel hn, Real.rpow_one]
  rw [radialHyperbolicLaplacian_congr hev, radialHyperbolicLaplacian_const_mul,
    radialHyperbolicLaplacian_kernel_comb c₁ c₂ hη, mul_zero]

private lemma radialHyperbolicLaplacian_rpow_kernel_nat_zero
    (a : ℝ) {n : ℕ} {c₁ c₂ η : ℝ} (hn : (n : ℝ) ≠ 0) (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    radialHyperbolicLaplacian
      (fun ξ ↦ (a * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / (n : ℝ))) ^ n) η = 0 := by
  have hev :
      (fun ξ ↦ (a * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / (n : ℝ))) ^ n) =ᶠ[𝓝 η]
      fun ξ ↦ a ^ n * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) := by
    filter_upwards [eventually_spatial_pos hη hpos] with ξ hξ
    rw [mul_pow, ← Real.rpow_natCast ((c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / (n : ℝ))),
      ← Real.rpow_mul hξ.le, one_div_mul_cancel hn, Real.rpow_one]
  rw [radialHyperbolicLaplacian_congr hev, radialHyperbolicLaplacian_const_mul,
    radialHyperbolicLaplacian_kernel_comb c₁ c₂ hη, mul_zero]

/-- **Theorem 1 (`\label{2}`, `main.tex:139-148`, real exponent $n > 1$, $f(t) \ge 0$)**:
For any linear time-operator $\widehat{O}_t$ acting on $t$, real $n > 1$, and constants
$c_1, c_2 \in \mathbb{R}$,
$$u(\eta, t) = f(t)\bigl(c_1 \ln(\tanh(\eta / 2)) + c_2\bigr)^{1 / n}$$
solves $\widehat{O}_t u(\eta, t) = \Delta_H(u^n)(\eta, t) - u(\eta, t)$ at every
$(\eta, t)$ with $\eta > 0$, $c_1 \ln(\tanh(\eta / 2)) + c_2 > 0$, and $f(t) \ge 0$, provided
$\widehat{O}_t f(t) = -f(t)$. -/
theorem theorem_one_separable_solution
    (O : (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) (n c₁ c₂ t : ℝ)
    (hn : 1 < n) (hf_nonneg : 0 ≤ f t)
    (hO : ∀ a : ℝ, O (fun s ↦ a * f s) t = a * O f t)
    (hf : O f t = -f t)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      f s * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    O (u η) t = radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t := by
  intro u
  have hn0 : n ≠ 0 := by linarith
  have hlhs : O (u η) t = -u η t := by
    have hu_eq : u η = fun s ↦ ((c₁ * Real.log (Real.tanh (η / 2)) + c₂) ^ (1 / n)) * f s := by
      ext s
      simp only [u, mul_comm]
    rw [hu_eq, hO, hf]
    dsimp only [u]
    ring
  have hlap : radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η = 0 :=
    radialHyperbolicLaplacian_rpow_kernel_zero hf_nonneg hn0 hη hpos
  rw [hlhs, hlap, zero_sub]

/-- **Theorem 1 (`\label{2}`, `main.tex:139-148`, natural-number exponent $n > 1$)**:
Integer-exponent form valid for arbitrary sign of $f(t)$. -/
theorem theorem_one_separable_solution_nat
    (O : (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) (n : ℕ) (c₁ c₂ t : ℝ)
    (hn : 1 < n)
    (hO : ∀ a : ℝ, O (fun s ↦ a * f s) t = a * O f t)
    (hf : O f t = -f t)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      f s * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / (n : ℝ))
    O (u η) t = radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t := by
  intro u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlhs : O (u η) t = -u η t := by
    have hu_eq : u η =
        fun s ↦ ((c₁ * Real.log (Real.tanh (η / 2)) + c₂) ^ (1 / (n : ℝ))) * f s := by
      ext s
      simp only [u, mul_comm]
    rw [hu_eq, hO, hf]
    dsimp only [u]
    ring
  have hlap : radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η = 0 :=
    radialHyperbolicLaplacian_rpow_kernel_nat_zero (f t) hn0 hη hpos
  rw [hlhs, hlap, zero_sub]

/-- Bundled $\mathbb{R}$-linear-operator specialization of Theorem 1. -/
theorem theorem_one_linearMap_solution
    (O : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (f : ℝ → ℝ) (n c₁ c₂ t : ℝ)
    (hn : 1 < n) (hf_nonneg : 0 ≤ f t) (hf : O f t = -f t)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      f s * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    O (u η) t = radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t := by
  refine theorem_one_separable_solution (fun g s ↦ O g s) f n c₁ c₂ t hn hf_nonneg
    (fun a ↦ ?_) hf hη hpos
  have hfun : (fun s ↦ a * f s) = a • f := rfl
  rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]

/-! ### Application 1: Caputo Time-Fractional Nonlinear Diffusion (`\label{a}`, `\label{aa}`) -/

/-- **Time-fractional Caputo nonlinear diffusion solution (`\label{1}`, `\label{a}`, `\label{aa}`,
`main.tex:107-109, 169-182`)**: For fractional order $\beta \in (0, 1)$, $n > 1$, $t > 0$, and
$\eta > 0$ with $c_1 \ln(\tanh(\eta / 2)) + c_2 > 0$,
$$u(\eta, t) = E_\beta(-t^\beta)\bigl(c_1 \ln(\tanh(\eta / 2)) + c_2\bigr)^{1 / n}$$
solves ${}^C D_{0^+}^\beta u(\eta, t) = \Delta_H(u^n)(\eta, t) - u(\eta, t)$. -/
theorem caputo_mittagLeffler_solution
    (β n c₁ c₂ t : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hn : 1 < n) (ht : 0 < t)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      Real.mittagLefflerOne β (-(s ^ β)) *
        (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    MeasureTheory.caputoDeriv β 0 (u η) t =
      radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t := by
  let f : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne β (-(s ^ β))
  have hf_nonneg : 0 ≤ f t := by
    dsimp only [f, Real.mittagLefflerOne_def]
    exact (Real.mittagLeffler_neg_pos hβ0 hβ1.le hβ1.le (Real.rpow_nonneg ht.le β)).le
  have hO : ∀ a : ℝ, MeasureTheory.caputoDeriv β 0 (fun s ↦ a * f s) t =
      a * MeasureTheory.caputoDeriv β 0 f t := by
    intro a
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
    have hd : deriv (fun s ↦ a * f s) = a • deriv f := by
      ext s
      exact deriv_const_mul_field (𝕜 := ℝ) a
    rw [hd, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  have hf_eq : MeasureTheory.caputoDeriv β 0 f t = -f t := by
    have hml := MeasureTheory.caputoDeriv_mittagLefflerOne_mul_rpow hβ0 hβ1 (-1) ht
    have hfun : (fun s : ℝ ↦ Real.mittagLefflerOne β (-1 * s ^ β)) = f := by
      ext s
      simp [f]
    rw [hfun, sub_self, Real.rpow_zero, mul_one,
      show β + 1 - β = 1 by ring, neg_one_mul, ← Real.mittagLefflerOne_def] at hml
    simpa [f] using hml
  exact theorem_one_separable_solution (MeasureTheory.caputoDeriv β 0) f n c₁ c₂ t
    hn hf_nonneg hO hf_eq hη hpos

/-- Strict positivity and spatial $n$-th-power harmonicity of the Caputo Mittag-Leffler solution
for all $t \ge 0$, $n > 1$, and $\eta > 0$. -/
theorem caputo_mittagLeffler_solution_pos
    (β n c₁ c₂ t : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hn : 1 < n) (ht : 0 ≤ t)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      Real.mittagLefflerOne β (-(s ^ β)) *
        (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    0 < u η t ∧ radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η = 0 := by
  have hml : 0 < Real.mittagLefflerOne β (-(t ^ β)) := by
    rw [Real.mittagLefflerOne_def]
    exact Real.mittagLeffler_neg_pos hβ0 hβ1.le hβ1.le (Real.rpow_nonneg ht β)
  have hn0 : n ≠ 0 := by linarith
  exact ⟨mul_pos hml (Real.rpow_pos_of_pos hpos _),
    radialHyperbolicLaplacian_rpow_kernel_zero hml.le hn0 hη hpos⟩

/-- **Poincaré half-plane 2D realization of `caputo_mittagLeffler_solution`**: for
$U(z, s) = E_\beta(-s^\beta)\bigl(c_1 \ln(\tanh(\mathrm{dist}(z, z_0) / 2)) + c_2\bigr)^{1/n}$,
at any $z \neq z_0$ with $c_1 \ln(\tanh(\mathrm{dist}(z, z_0) / 2)) + c_2 > 0$,
${}^C D_{0^+}^\beta U(z, \cdot)(t) = -\Delta_{\mathbb{H}}(U(\cdot, t)^n)(z) - U(z, t)$. -/
theorem caputo_mittagLeffler_solution_upperHalfPlane
    (β n c₁ c₂ t : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hn : 1 < n) (ht : 0 < t)
    (z₀ z : ℍ) (hne : z ≠ z₀)
    (hpos : 0 < c₁ * Real.log (Real.tanh (dist z z₀ / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      Real.mittagLefflerOne β (-(s ^ β)) *
        (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    ((MeasureTheory.caputoDeriv β 0 (u (dist z z₀)) t : ℝ) : ℂ) =
      -ModularForm.hyperbolicLaplacian (fun w : ℍ ↦ ((u (dist w z₀) t ^ n : ℝ) : ℂ)) z -
        (u (dist z z₀) t : ℂ) := by
  intro u
  set η : ℝ := dist z z₀
  have hη : 0 < η := dist_pos.mpr hne
  have hn0 : n ≠ 0 := by linarith
  have hf_nonneg : 0 ≤ Real.mittagLefflerOne β (-(t ^ β)) := by
    rw [Real.mittagLefflerOne_def]
    exact (Real.mittagLeffler_neg_pos hβ0 hβ1.le hβ1.le (Real.rpow_nonneg ht.le β)).le
  have htan_c2 : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ Real.tanh (ξ / 2)) η := by
    have hdiv : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ ξ / 2) η := contDiffAt_id.div_const 2
    have hfun : (fun ξ : ℝ ↦ Real.tanh (ξ / 2)) =
        fun ξ : ℝ ↦ Real.sinh (ξ / 2) / Real.cosh (ξ / 2) := by
      ext ξ
      exact Real.tanh_eq_sinh_div_cosh (ξ / 2)
    rw [hfun]
    exact (Real.contDiff_sinh.contDiffAt.comp η hdiv).div
      (Real.contDiff_cosh.contDiffAt.comp η hdiv) (Real.cosh_pos _).ne'
  have hg_c2 : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ ((u ξ t ^ n : ℝ) : ℂ)) η := by
    have hev : (fun ξ : ℝ ↦ ((u ξ t ^ n : ℝ) : ℂ)) =ᶠ[𝓝 η]
        fun ξ : ℝ ↦ (((Real.mittagLefflerOne β (-(t ^ β)) ^ n : ℝ) *
          (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) : ℝ) : ℂ) := by
      filter_upwards [eventually_spatial_pos hη hpos] with ξ hξ
      dsimp only [u]
      rw [Real.mul_rpow hf_nonneg (Real.rpow_nonneg hξ.le _),
        ← Real.rpow_mul hξ.le, one_div_mul_cancel hn0, Real.rpow_one]
    have hlog : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ Real.log (Real.tanh (ξ / 2))) η :=
      htan_c2.log (tanh_half_pos hη).ne'
    have hreal : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ Real.mittagLefflerOne β (-(t ^ β)) ^ n *
        (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂)) η :=
      contDiffAt_const.mul ((contDiffAt_const.mul hlog).add contDiffAt_const)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp η hreal).congr_of_eventuallyEq hev
  have hbridge := hyperbolicLaplacian_comp_dist_eq_neg_radialHyperbolicLaplacian z₀ z hne hg_c2
  have hev_r : (fun ξ : ℝ ↦ ((u ξ t ^ n : ℝ) : ℂ)) =ᶠ[𝓝 η]
      fun ξ : ℝ ↦ (((Real.mittagLefflerOne β (-(t ^ β)) ^ n : ℝ) *
        (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) : ℝ) : ℂ) := by
    filter_upwards [eventually_spatial_pos hη hpos] with ξ hξ
    dsimp only [u]
    rw [Real.mul_rpow hf_nonneg (Real.rpow_nonneg hξ.le _),
      ← Real.rpow_mul hξ.le, one_div_mul_cancel hn0, Real.rpow_one]
  have hlap0 : radialHyperbolicLaplacian (fun ξ : ℝ ↦ ((u ξ t ^ n : ℝ) : ℂ)) η = 0 := by
    rw [radialHyperbolicLaplacian_congr hev_r]
    have hev_c : (fun ξ : ℝ ↦ (((Real.mittagLefflerOne β (-(t ^ β)) ^ n : ℝ) *
          (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) : ℝ) : ℂ)) =
        fun ξ : ℝ ↦ (Real.mittagLefflerOne β (-(t ^ β)) ^ n * c₁) •
          ((Real.log (Real.tanh (ξ / 2)) : ℂ)) +
          ((Real.mittagLefflerOne β (-(t ^ β)) ^ n * c₂ : ℝ) : ℂ) := by
      ext ξ
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hev_c]
    have hc1 : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ (Real.mittagLefflerOne β (-(t ^ β)) ^ n * c₁) •
        (Real.log (Real.tanh (ξ / 2)) : ℂ)) η :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp η
        (htan_c2.log (tanh_half_pos hη).ne')).const_smul _
    rw [radialHyperbolicLaplacian_add hc1 contDiffAt_const, radialHyperbolicLaplacian_const,
      add_zero, radialHyperbolicLaplacian_smul]
    have hlog_c : radialHyperbolicLaplacian (fun ξ : ℝ ↦ (Real.log (Real.tanh (ξ / 2)) : ℂ)) η =
        0 := by
      rw [radialHyperbolicLaplacian_complex_eq]
      have hev_d : (fun ξ ↦ (Real.sinh ξ : ℂ) *
            deriv (fun r : ℝ ↦ (Real.log (Real.tanh (r / 2)) : ℂ)) ξ) =ᶠ[𝓝 η]
          fun _ ↦ (1 : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hη] with ξ hξ
        have hd : HasDerivAt (fun r : ℝ ↦ (Real.log (Real.tanh (r / 2)) : ℂ))
            ((Real.sinh ξ : ℂ)⁻¹) ξ := by
          have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_log_tanh_half hξ)
          simpa [Function.comp_def, Complex.ofReal_inv] using hr
        rw [hd.deriv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hξ).ne')]
      rw [hev_d.deriv_eq, deriv_const, mul_zero]
    rw [hlog_c, smul_zero]
  have hsol := caputo_mittagLeffler_solution β n c₁ c₂ t hβ0 hβ1 hn ht hη hpos
  dsimp only at hsol
  have hlap_real : radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η = 0 :=
    radialHyperbolicLaplacian_rpow_kernel_zero hf_nonneg hn0 hη hpos
  rw [hlap_real, zero_sub] at hsol
  rw [hbridge, hlap0, neg_zero, neg_zero, zero_sub, ← Complex.ofReal_neg, hsol]

/-! ### Application 2: Classical $\beta = 1$ Nonlinear Diffusion (`\label{abis}`, `\label{aas}`) -/

/-- **Classical $\beta = 1$ nonlinear diffusion solution (`\label{abis}`, `\label{aas}`,
`main.tex:183-190`)**: For $n > 1$, $t \in \mathbb{R}$, and $\eta > 0$ with
$c_1 \ln(\tanh(\eta / 2)) + c_2 > 0$,
$$u(\eta, t) = e^{-t}\bigl(c_1 \ln(\tanh(\eta / 2)) + c_2\bigr)^{1 / n}$$
solves $\partial_t u(\eta, t) = \Delta_H(u^n)(\eta, t) - u(\eta, t)$. -/
theorem classical_exp_solution
    (n c₁ c₂ t : ℝ) (hn : 1 < n) {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      Real.exp (-s) * (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    deriv (u η) t = radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-s)
  have hf_eq : deriv f t = -f t := by
    have hd : HasDerivAt f (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact hd.deriv
  exact theorem_one_separable_solution (fun g s ↦ deriv g s) f n c₁ c₂ t hn
    (Real.exp_pos (-t)).le (fun a ↦ deriv_const_mul_field a) hf_eq hη hpos

/-! ### Proposition 1: Time-Periodic Complex Separating Solution (`\label{0}`, `\label{00}`) -/

/-- **Proposition 1 (`\label{0}`, `\label{00}`, `main.tex:208-218`, real $n > 1$)**:
For $\omega, \alpha, c_1, c_2 \in \mathbb{R}$ with $\alpha \neq 0$, $n > 1$, $t \in \mathbb{R}$, and
$\eta > 0$ satisfying $c_1 \ln(\tanh(\eta / 2)) + c_2 > 0$,
$$u(\eta, t) = \exp\!\left(\frac{i\omega}{\alpha} t\right)
  \bigl(c_1 \ln(\tanh(\eta / 2)) + c_2\bigr)^{1 / n}$$
solves $\partial_t u - \frac{i\omega}{\alpha} u = \Delta_H u^n$. -/
theorem prop_one_periodic_solution
    (ω₀ α n c₁ c₂ t : ℝ) (hα : α ≠ 0) (hn : 1 < n)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℂ := fun ξ s ↦
      Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (s : ℂ)) *
        (((c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n) : ℝ) : ℂ)
    deriv (u η) t - Complex.I * ((ω₀ / α : ℝ) : ℂ) * u η t =
      radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ (n : ℂ)) η := by
  intro u
  have hn0 : n ≠ 0 := by linarith
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hlhs : deriv (u η) t - Complex.I * ((ω₀ / α : ℝ) : ℂ) * u η t = 0 := by
    have h_lin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((ω₀ / α : ℝ) : ℂ) * (s : ℂ))
        (Complex.I * ((ω₀ / α : ℝ) : ℂ)) t := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
      have hc := h.const_mul (Complex.I * ((ω₀ / α : ℝ) : ℂ))
      simpa [Function.comp_def] using hc
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (t : ℂ)) *
          (Complex.I * ((ω₀ / α : ℝ) : ℂ))) t :=
      h_lin.cexp
    have hu_d : HasDerivAt (u η)
        (Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (t : ℂ)) *
          (Complex.I * ((ω₀ / α : ℝ) : ℂ)) *
          (((c₁ * Real.log (Real.tanh (η / 2)) + c₂) ^ (1 / n) : ℝ) : ℂ)) t :=
      hexp.mul_const _
    rw [hu_d.deriv]
    dsimp only [u]
    rw [Complex.ofReal_div]
    field_simp [hαc]
    ring
  have hev : (fun ξ : ℝ ↦ u ξ t ^ (n : ℂ)) =ᶠ[𝓝 η]
      fun ξ : ℝ ↦ Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (t : ℂ)) ^ (n : ℂ) *
        ((c₁ * Real.log (Real.tanh (ξ / 2)) + c₂ : ℝ) : ℂ) := by
    filter_upwards [eventually_spatial_pos hη hpos] with ξ hξ
    dsimp only [u]
    set r : ℝ := (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hξ.le _
    rw [mul_comm, TauCeti.ofReal_mul_cpow hr_nn, mul_comm, ← Complex.ofReal_cpow hr_nn,
      ← Real.rpow_mul hξ.le, one_div_mul_cancel hn0, Real.rpow_one]
  have hlap : radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ (n : ℂ)) η = 0 := by
    rw [radialHyperbolicLaplacian_congr hev, radialHyperbolicLaplacian_complex_eq]
    have hdrv : (fun ξ : ℝ ↦ (Real.sinh ξ : ℂ) * deriv (fun s : ℝ ↦
          Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (t : ℂ)) ^ (n : ℂ) *
            ((c₁ * Real.log (Real.tanh (s / 2)) + c₂ : ℝ) : ℂ)) ξ) =ᶠ[𝓝 η]
        fun _ ↦ Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (t : ℂ)) ^ (n : ℂ) * (c₁ : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hη] with ξ hξ
      have hd_r : HasDerivAt (fun s : ℝ ↦ c₁ * Real.log (Real.tanh (s / 2)) + c₂)
          (c₁ * (Real.sinh ξ)⁻¹) ξ :=
        ((hasDerivAt_log_tanh_half hξ).const_mul c₁).add_const c₂
      have hd_c : HasDerivAt (fun s : ℝ ↦
            Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (t : ℂ)) ^ (n : ℂ) *
              ((c₁ * Real.log (Real.tanh (s / 2)) + c₂ : ℝ) : ℂ))
          (Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (t : ℂ)) ^ (n : ℂ) *
            ((c₁ * (Real.sinh ξ)⁻¹ : ℝ) : ℂ)) ξ := by
        simpa [Function.comp_def] using
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hd_r).const_mul _
      rw [hd_c.deriv, Complex.ofReal_mul, Complex.ofReal_inv]
      have hs0 : (Real.sinh ξ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hξ).ne'
      field_simp [hs0]
    rw [hdrv.deriv_eq, deriv_const, mul_zero]
  rw [hlhs, hlap]

/-- **Proposition 1 (`\label{0}`, `\label{00}`, natural-number exponent $n > 1$)**:
Integer-power variant of `prop_one_periodic_solution`. -/
theorem prop_one_periodic_solution_nat
    (ω₀ α : ℝ) (n : ℕ) (c₁ c₂ t : ℝ) (hα : α ≠ 0) (hn : 1 < n)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℂ := fun ξ s ↦
      Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (s : ℂ)) *
        (((c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / (n : ℝ)) : ℝ) : ℂ)
    deriv (u η) t - Complex.I * ((ω₀ / α : ℝ) : ℂ) * u η t =
      radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η := by
  intro u
  have hreal := prop_one_periodic_solution ω₀ α (n : ℝ) c₁ c₂ t hα
    (by exact_mod_cast hn) hη hpos
  have hev : (fun ξ : ℝ ↦ u ξ t ^ n) =
      fun ξ : ℝ ↦ u ξ t ^ ((n : ℝ) : ℂ) := by
    ext ξ
    rw [Complex.ofReal_natCast, Complex.cpow_natCast]
  simpa only [u, hev] using hreal

/-- **Time-periodicity of Proposition 1's solution**: when $\omega \neq 0$, $\alpha \neq 0$,
$n > 1$, $\eta > 0$, and $c_1 \ln(\tanh(\eta/2)) + c_2 > 0$, $u(\eta, t)$ is periodic in $t$
with period $2\pi \alpha / \omega$ and solves the PDE at every shifted time. -/
theorem prop_one_solution_periodic
    (ω₀ α n c₁ c₂ t : ℝ) (hω : ω₀ ≠ 0) (hα : α ≠ 0) (hn : 1 < n) (k : ℤ)
    {η : ℝ} (hη : 0 < η)
    (hpos : 0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂) :
    let u : ℝ → ℝ → ℂ := fun ξ s ↦
      Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (s : ℂ)) *
        (((c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n) : ℝ) : ℂ)
    u η (t + (k : ℝ) * (2 * Real.pi * α / ω₀)) = u η t ∧
      deriv (u η) (t + (k : ℝ) * (2 * Real.pi * α / ω₀)) -
          Complex.I * ((ω₀ / α : ℝ) : ℂ) * u η (t + (k : ℝ) * (2 * Real.pi * α / ω₀)) =
        radialHyperbolicLaplacian
          (fun ξ ↦ u ξ (t + (k : ℝ) * (2 * Real.pi * α / ω₀)) ^ (n : ℂ)) η := by
  intro u
  refine ⟨?_, prop_one_periodic_solution ω₀ α n c₁ c₂
    (t + (k : ℝ) * (2 * Real.pi * α / ω₀)) hα hn hη hpos⟩
  dsimp only [u]
  have harg : Complex.I * ((ω₀ / α : ℝ) : ℂ) *
        ((t + (k : ℝ) * (2 * Real.pi * α / ω₀) : ℝ) : ℂ) =
      Complex.I * ((ω₀ / α : ℝ) : ℂ) * (t : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    have hmul : ((ω₀ : ℂ) / (α : ℂ)) * ((k : ℂ) * (2 * Real.pi * (α : ℂ) / (ω₀ : ℂ))) =
        (k : ℂ) * (2 * Real.pi) := by
      have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
      field_simp [hωc, hαc]
    calc Complex.I * ((ω₀ : ℂ) / (α : ℂ)) *
            ((t : ℂ) + (k : ℂ) * (2 * Real.pi * (α : ℂ) / (ω₀ : ℂ)))
        = Complex.I * ((ω₀ : ℂ) / (α : ℂ)) * (t : ℂ) +
            Complex.I * (((ω₀ : ℂ) / (α : ℂ)) *
              ((k : ℂ) * (2 * Real.pi * (α : ℂ) / (ω₀ : ℂ)))) := by
          ring
      _ = Complex.I * ((ω₀ : ℂ) / (α : ℂ)) * (t : ℂ) +
            (k : ℤ) * (2 * Real.pi * Complex.I) := by
          rw [hmul]
          ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Non-Vacuity Witnesses for Subsection 2.1 -/

/-- Non-vacuity witness for Theorem 1 and its Caputo specialization ($\beta = 1/2$, $n = 2$,
$c_1 = 0$, $c_2 = 1$, $t = 1$, $\eta = 1$). -/
theorem caputo_mittagLeffler_nonvacuity :
    ∃ (β n c₁ c₂ t η : ℝ), 0 < β ∧ β < 1 ∧ 1 < n ∧ 0 < t ∧ 0 < η ∧
      0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂ ∧
      let u : ℝ → ℝ → ℝ := fun ξ s ↦
        Real.mittagLefflerOne β (-(s ^ β)) *
          (c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n)
      0 < u η t ∧
        MeasureTheory.caputoDeriv β 0 (u η) t =
          radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ n) η - u η t :=
  ⟨1 / 2, 2, 0, 1, 1, 1, by norm_num, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    by norm_num,
    (caputo_mittagLeffler_solution_pos (1 / 2) 2 0 1 1 (by norm_num) (by norm_num) (by norm_num)
      zero_le_one zero_lt_one (by norm_num)).1,
    caputo_mittagLeffler_solution (1 / 2) 2 0 1 1 (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one (by norm_num)⟩

/-- Non-vacuity witness for Proposition 1 ($\omega = 1$, $\alpha = 1$, $n = 2$, $c_1 = 0$,
$c_2 = 1$, $t = 0$, $\eta = 1$). -/
theorem prop_one_nonvacuity :
    ∃ (ω₀ α n c₁ c₂ t η : ℝ), ω₀ ≠ 0 ∧ α ≠ 0 ∧ 1 < n ∧ 0 < η ∧
      0 < c₁ * Real.log (Real.tanh (η / 2)) + c₂ ∧
      let u : ℝ → ℝ → ℂ := fun ξ s ↦
        Complex.exp (Complex.I * ((ω₀ / α : ℝ) : ℂ) * (s : ℂ)) *
          (((c₁ * Real.log (Real.tanh (ξ / 2)) + c₂) ^ (1 / n) : ℝ) : ℂ)
      u η t ≠ 0 ∧
        deriv (u η) t - Complex.I * ((ω₀ / α : ℝ) : ℂ) * u η t =
          radialHyperbolicLaplacian (fun ξ ↦ u ξ t ^ (n : ℂ)) η := by
  refine ⟨1, 1, 2, 0, 1, 0, 1, one_ne_zero, one_ne_zero, by norm_num, zero_lt_one, by norm_num, ?_,
    prop_one_periodic_solution 1 1 2 0 1 0 one_ne_zero (by norm_num) zero_lt_one (by norm_num)⟩
  simp

end Papers.arxiv_2309_13400
