module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01870.AttainmentMultiplicity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concentric Sphere Solutions, Complementary Shell, and Hashin Multi-Ball Family

This module formalizes the radial concentric-sphere and multi-ball solutions of Section 4
(`\label{sec:attainment}`, `\eqref{rotinvsol}`, lines 1272–1356) of Yury Grabovsky and Lev
Truskinovsky, *A class of nonlinear elasticity problems with no local but many global minimizers*
(`arXiv:2301.01870v1`), under standard Lean axioms:

- `concentricSphereRadialPotential` and `concentricSpherePotential`: explicit radial potential
  $h_\omega(|x|)$ for $d \ge 3$ and $\omega \in (0, 1)$, proving boundary vanishing
  ($h_\omega(1) = h_\omega'(1) = 0$), $C^1$ interface matching across $r_0 = \omega^{1/d}$, and the
  piecewise free-boundary Poisson equation
  $\Delta h = (\theta_1 - \theta_2)(\chi_{B(0, r_0)} - \omega)$ (`\eqref{inverse}`).
- `complementaryShellPotential`: complementary spherical shell $-h_{1-\omega}(|x|)$ corresponding to
  phase $\theta_1$ nucleating from the outer boundary $\partial B(0, 1)$ (morphological hysteresis).
- `hashinBallPotential`: rescaled Hashin concentric-sphere potential
  $R_i^2 h_\omega(|x - x_i|/R_i)$ solving `\eqref{inverse}` on arbitrary balls $B(x_i, R_i)$.
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open Filter MeasureTheory Metric Set Topology
open scoped Topology

section ConcentricSpheres

/-- Euclidean $\ell^2$ norm $|x| = \sqrt{\sum_{i=1}^d x_i^2}$ on $\mathbb{R}^d$. -/
noncomputable def euclideanNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

/-- **Concentric sphere radial potential $h_\omega(r)$ (`\eqref{rotinvsol}`)**:
For $d \ge 3$ and $\omega \in (0, 1)$,
$$h_\omega(r) = \begin{cases}
\dfrac{1}{2d}(\theta_1 - \theta_2)(1 - \omega)\left(r^2 -
\dfrac{d(\omega^{2/d} - \omega)}{(d - 2)(1 - \omega)}\right), & 0 \le r \le \omega^{1/d},\\[1ex]
-\dfrac{1}{2d}(\theta_1 - \theta_2)\omega\left(r^2 + \dfrac{2}{(d - 2)r^{d - 2}} -
\dfrac{d}{d - 2}\right), & r > \omega^{1/d}.
\end{cases}$$ -/
noncomputable def concentricSphereRadialPotential (d : ℕ) (θ₁ θ₂ ω r : ℝ) : ℝ :=
  if r ≤ ω ^ ((1 : ℝ) / d) then
    (1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * (1 - ω) *
      (r ^ 2 - (d : ℝ) * (ω ^ ((2 : ℝ) / d) - ω) / (((d : ℝ) - 2) * (1 - ω)))
  else
    -(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * ω *
      (r ^ 2 + 2 / (((d : ℝ) - 2) * r ^ (d - 2)) - (d : ℝ) / ((d : ℝ) - 2))

/-- Radially symmetric concentric sphere potential $h(x) = h_\omega(|x|)$ on $\mathbb{R}^d$. -/
noncomputable def concentricSpherePotential (d : ℕ) (θ₁ θ₂ ω : ℝ) (x : Fin d → ℝ) : ℝ :=
  concentricSphereRadialPotential d θ₁ θ₂ ω (euclideanNorm x)

/-- Complementary spherical shell potential $h_{\mathrm{shell}}(x) = -h_{1-\omega}(|x|)$
corresponding to phase $\theta_1$ nucleating from the outer boundary $\partial B(0, 1)$
(line 1291–1293, Figure 2 right panel). -/
noncomputable def complementaryShellPotential (d : ℕ) (θ₁ θ₂ ω : ℝ) (x : Fin d → ℝ) : ℝ :=
  -concentricSpherePotential d θ₁ θ₂ (1 - ω) x

/-- Rescaled Hashin concentric-sphere potential $h_i(x) = R_i^2 h_\omega(|x - x_i|/R_i)$ supported
in the ball $B(x_i, R_i)$ (line 1314). -/
noncomputable def hashinBallPotential (d : ℕ) (θ₁ θ₂ ω R : ℝ) (x₀ x : Fin d → ℝ) : ℝ :=
  R ^ 2 * concentricSpherePotential d θ₁ θ₂ ω ((1 / R) • (x - x₀))

/-- Boundary vanishing $h_\omega(1) = 0$ on the unit sphere $r = 1$. -/
theorem concentricSphereRadialPotential_one {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ : ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    concentricSphereRadialPotential d θ₁ θ₂ ω 1 = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have hlt : ω ^ ((1 : ℝ) / d) < 1 := Real.rpow_lt_one hω0.le hω1 (by positivity)
  rw [concentricSphereRadialPotential, ite_eq_right (not_le.mpr hlt)]
  have hring : (1 : ℝ) ^ 2
    + 2 / (((d : ℝ) - 2) * (1 : ℝ) ^ (d - 2)) - (d : ℝ) / ((d : ℝ) - 2) = 0 := by
    field_simp [hd2_ne]; ring
  rw [hring, mul_zero]

private lemma hasDerivAt_outerRadialBranch {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ ω : ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ -(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * ω *
        (t ^ 2 + 2 / (((d : ℝ) - 2) * t ^ (d - 2)) - (d : ℝ) / ((d : ℝ) - 2)))
      (-(1 / (d : ℝ)) * (θ₁ - θ₂) * ω * (r - r ^ (-(d : ℤ) + 1))) r := by
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (d - 2)) (((d - 2 : ℕ) : ℝ) * r ^ (d - 2 - 1)) r :=
    hasDerivAt_pow (d - 2) r
  have hinv : HasDerivAt (fun t : ℝ ↦ (((d : ℝ) - 2) * t ^ (d - 2))⁻¹)
      (-((((d : ℝ) - 2) * (((d - 2 : ℕ) : ℝ) * r ^ (d - 2 - 1))) /
        (((d : ℝ) - 2) * r ^ (d - 2)) ^ 2)) r := by
    convert (hpow.const_mul ((d : ℝ) - 2)).inv (mul_ne_zero hd2_ne (pow_ne_zero (d - 2) hr)) using 1
    ring
  have hcomb := ((hasDerivAt_pow 2 r).add (hinv.const_mul 2)).sub_const ((d : ℝ) / ((d : ℝ) - 2))
  have htot := hcomb.const_mul (-(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * ω)
  convert htot using 1
  · ext t; simp [div_eq_mul_inv]
  have hd_sub2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ d)
  have hzpow1 : r ^ (-(d : ℤ) + 1) = (r ^ (d - 1))⁻¹ := by
    have heq : -(d : ℤ) + 1 = -((d - 1 : ℕ) : ℤ) := by omega
    rw [heq, zpow_neg, zpow_natCast]
  have hpow_rel : r ^ (d - 1) = r * r ^ (d - 2) := by
    have h1 : d - 1 = (d - 2) + 1 := by omega
    conv_lhs => rw [h1]
    rw [pow_succ']
  have hpow_rel2 : r ^ (d - 2) = r * r ^ (d - 2 - 1) := by
    have h1 : d - 2 = (d - 2 - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [pow_succ']
  rw [hd_sub2, hzpow1, hpow_rel, hpow_rel2]
  field_simp [hd_ne, hd2_ne, hr, pow_ne_zero (d - 2 - 1) hr]
  ring

/-- Vanishing radial derivative $h_\omega'(1) = 0$ on the unit sphere $r = 1$. -/
theorem hasDerivAt_concentricSphereRadialPotential_one {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ : ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    HasDerivAt (concentricSphereRadialPotential d θ₁ θ₂ ω) 0 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlt : ω ^ ((1 : ℝ) / d) < 1 := Real.rpow_lt_one hω0.le hω1 (by positivity)
  have hev : concentricSphereRadialPotential d θ₁ θ₂ ω =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ -(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * ω *
        (t ^ 2 + 2 / (((d : ℝ) - 2) * t ^ (d - 2)) - (d : ℝ) / ((d : ℝ) - 2)) := by
    filter_upwards [Ioi_mem_nhds hlt] with t ht
    rw [concentricSphereRadialPotential, ite_eq_right (not_le.mpr ht)]
  have h1 := hasDerivAt_outerRadialBranch hd θ₁ θ₂ ω one_ne_zero
  simp only [one_zpow, sub_self, mul_zero] at h1
  exact h1.congr_of_eventuallyEq hev

/-- Interface value continuity of $h_\omega(r)$ across $r_0 = \omega^{1/d}$
(`\eqref{rotinvsol}`). -/
theorem concentricSphereRadialPotential_interface_eq {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ : ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    let r₀ : ℝ := ω ^ ((1 : ℝ) / d)
    (1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * (1 - ω) *
        (r₀ ^ 2 - (d : ℝ) * (ω ^ ((2 : ℝ) / d) - ω) / (((d : ℝ) - 2) * (1 - ω))) =
      -(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * ω *
        (r₀ ^ 2 + 2 / (((d : ℝ) - 2) * r₀ ^ (d - 2)) - (d : ℝ) / ((d : ℝ) - 2)) := by
  dsimp only
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have h1ω_ne : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.ne'
  have hr₀_pos : 0 < ω ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hω0 _
  have hr₀_sq : (ω ^ ((1 : ℝ) / d)) ^ 2 = ω ^ ((2 : ℝ) / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hω0.le]
    congr 1; push_cast; ring
  have hr₀_pow : ω * ((ω ^ ((1 : ℝ) / d)) ^ (d - 2))⁻¹ = ω ^ ((2 : ℝ) / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hω0.le, ← Real.rpow_neg hω0.le,
      show ω * ω ^ (-((1 : ℝ) / d * ((d - 2 : ℕ) : ℝ))) =
        ω ^ (1 : ℝ) * ω ^ (-((1 : ℝ) / d * ((d - 2 : ℕ) : ℝ))) by simp,
      ← Real.rpow_add hω0]
    congr 1
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    field_simp [hd_ne]
    ring
  rw [hr₀_sq]
  have hrhs : -(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * ω *
      (ω ^ ((2 : ℝ) / d) + 2 / (((d : ℝ) - 2) * (ω ^ ((1 : ℝ) / d)) ^ (d - 2)) -
        (d : ℝ) / ((d : ℝ) - 2)) =
      -(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) *
        (ω * ω ^ ((2 : ℝ) / d) + 2 * (ω * ((ω ^ ((1 : ℝ) / d)) ^ (d - 2))⁻¹) / ((d : ℝ) - 2) -
          (d : ℝ) * ω / ((d : ℝ) - 2)) := by
    field_simp [hd_ne, hd2_ne, (pow_ne_zero (d - 2) hr₀_pos.ne')]
  rw [hrhs, hr₀_pow]
  field_simp [hd_ne, hd2_ne, h1ω_ne]
  ring

/-- Continuous radial differentiability ($C^1$ interface matching) of $h_\omega(r)$ across the
phase boundary $r_0 = \omega^{1/d}$ (`\eqref{rotinvsol}`):
$$h_\omega'(\omega^{1/d}) = \frac{1}{d}(\theta_1 - \theta_2)(1 - \omega)\omega^{1/d}.$$ -/
theorem hasDerivAt_concentricSphereRadialPotential_interface {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ : ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    let r₀ : ℝ := ω ^ ((1 : ℝ) / d)
    HasDerivAt (concentricSphereRadialPotential d θ₁ θ₂ ω)
      ((1 / (d : ℝ)) * (θ₁ - θ₂) * (1 - ω) * r₀) r₀ := by
  dsimp only
  set r₀ : ℝ := ω ^ ((1 : ℝ) / d)
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hω0 _
  let fL : ℝ → ℝ := fun r ↦
    (1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * (1 - ω) *
      (r ^ 2 - (d : ℝ) * (ω ^ ((2 : ℝ) / d) - ω) / (((d : ℝ) - 2) * (1 - ω)))
  let fR : ℝ → ℝ := fun r ↦
    -(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * ω *
      (r ^ 2 + 2 / (((d : ℝ) - 2) * r ^ (d - 2)) - (d : ℝ) / ((d : ℝ) - 2))
  have hfL : HasDerivAt fL ((1 / (d : ℝ)) * (θ₁ - θ₂) * (1 - ω) * r₀) r₀ := by
    have h1 := ((hasDerivAt_pow 2 r₀).sub_const
      ((d : ℝ) * (ω ^ ((2 : ℝ) / d) - ω) / (((d : ℝ) - 2) * (1 - ω)))).const_mul
      ((1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * (1 - ω))
    convert h1 using 1; field_simp [hd_ne]; ring
  have hfR : HasDerivAt fR ((1 / (d : ℝ)) * (θ₁ - θ₂) * (1 - ω) * r₀) r₀ := by
    have h1 := hasDerivAt_outerRadialBranch hd θ₁ θ₂ ω hr₀_pos.ne'
    convert h1 using 1
    have hr₀_inv : ω * r₀ ^ (-(d : ℤ) + 1) = r₀ := by
      have heq1 : r₀ ^ (-(d : ℤ) + 1) = ω ^ (((-(d : ℤ) + 1 : ℝ)) / d) := by
        dsimp only [r₀]
        rw [← Real.rpow_intCast, ← Real.rpow_mul hω0.le]
        congr 1; push_cast; ring
      rw [heq1, show ω * ω ^ (((-(d : ℤ) + 1 : ℝ)) / d) =
        ω ^ (1 : ℝ) * ω ^ (((-(d : ℤ) + 1 : ℝ)) / d) by simp, ← Real.rpow_add hω0]
      dsimp only [r₀]; congr 1; push_cast; field_simp [hd_ne]; ring
    have hexp : -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω * (r₀ - r₀ ^ (-(d : ℤ) + 1)) =
        -(1 / (d : ℝ)) * (θ₁ - θ₂) * (ω * r₀ - ω * r₀ ^ (-(d : ℤ) + 1)) := by ring
    rw [hexp, hr₀_inv]
    ring
  have hval : fL r₀ = fR r₀ := concentricSphereRadialPotential_interface_eq hd θ₁ θ₂ hω0 hω1
  have hL_within : HasDerivWithinAt (concentricSphereRadialPotential d θ₁ θ₂ ω)
      ((1 / (d : ℝ)) * (θ₁ - θ₂) * (1 - ω) * r₀) (Set.Iic r₀) r₀ := by
    refine hfL.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
    · rw [concentricSphereRadialPotential, ite_eq_left (Set.mem_Iic.mp hr)]
    · rw [concentricSphereRadialPotential, ite_eq_left le_rfl]
  have hR_within : HasDerivWithinAt (concentricSphereRadialPotential d θ₁ θ₂ ω)
      ((1 / (d : ℝ)) * (θ₁ - θ₂) * (1 - ω) * r₀) (Set.Ici r₀) r₀ := by
    refine hfR.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
    · rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hgt
      · rw [concentricSphereRadialPotential, ite_eq_left le_rfl]
        exact hval
      · rw [concentricSphereRadialPotential, ite_eq_right (not_le.mpr hgt)]
    · rw [concentricSphereRadialPotential, ite_eq_left le_rfl]
      exact hval
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL_within.union hR_within

/-- **Inner-ball free-boundary Poisson equation (`\eqref{inverse}`)**:
For $d \ge 3$ and $\omega \in (0, 1)$, on the open inner ball $|x| < \omega^{1/d}$, the concentric
sphere potential $h(x) = h_\omega(|x|)$ satisfies
$$\Delta h(x) = (\theta_1 - \theta_2)(1 - \omega).$$ -/
theorem scalarLaplacian_concentricSpherePotential_inner {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ : ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) {x : Fin d → ℝ}
    (hx : euclideanNorm x < ω ^ ((1 : ℝ) / d)) :
    scalarLaplacian (concentricSpherePotential d θ₁ θ₂ ω) x = (θ₁ - θ₂) * (1 - ω) := by
  have _ := hω0
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  let c : ℝ := (1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * (1 - ω)
  let c₀ : ℝ := c * ((d : ℝ) * (ω ^ ((2 : ℝ) / d) - ω) / (((d : ℝ) - 2) * (1 - ω)))
  have hev : concentricSpherePotential d θ₁ θ₂ ω =ᶠ[𝓝 x]
      fun z : Fin d → ℝ ↦ c * (∑ k : Fin d, (z k) ^ 2) - c₀ := by
    have hcont : Continuous (euclideanNorm (d := d)) := by
      unfold euclideanNorm; fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx)] with z hz
    dsimp only [concentricSpherePotential]
    rw [concentricSphereRadialPotential, ite_eq_left (le_of_lt hz)]
    have hsq : (euclideanNorm z) ^ 2 = ∑ k : Fin d, (z k) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    rw [hsq]; dsimp only [c, c₀]; ring
  have hgrad_ev : scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) =ᶠ[𝓝 x]
      fun z : Fin d → ℝ ↦ fun i ↦ 2 * c * z i := by
    filter_upwards [hev.eventuallyEq_nhds] with z hz
    ext i
    rw [scalarGrad_def, hz.fderiv_eq]
    have hfd : HasDerivAt
        (fun t : ℝ ↦ c * (∑ k : Fin d, ((z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) k) ^ 2) - c₀)
        (2 * c * z i) 0 := by
      have hsum : ∀ t : ℝ,
          ∑ k : Fin d, ((z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) k) ^ 2 =
            (∑ k : Fin d, (z k) ^ 2) + 2 * z i * t + t ^ 2 := by
        intro t
        have hterm : ∀ k : Fin d,
            ((z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) k) ^ 2 =
              (z k) ^ 2 + (if k = i then 2 * z i * t + t ^ 2 else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki; simp; ring
          · simp [hki]
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ i]; simp; ring
      simp_rw [hsum]
      have hd1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * z i)).const_add
        (∑ k : Fin d, (z k) ^ 2)
      have hd2 := hasDerivAt_pow 2 (0 : ℝ)
      convert ((hd1.add hd2).const_mul c).sub_const c₀ using 1
      norm_num; ring
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))
        (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z
    have hdiff_z : HasFDerivAt
        (fun w : Fin d → ℝ ↦ c * (∑ k : Fin d, (w k) ^ 2) - c₀)
        (fderiv ℝ (fun w : Fin d → ℝ ↦ c * (∑ k : Fin d, (w k) ^ 2) - c₀) z)
        (z + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
      simpa using (by fun_prop : DifferentiableAt ℝ
        (fun w : Fin d → ℝ ↦ c * (∑ k : Fin d, (w k) ^ 2) - c₀) z).hasFDerivAt
    have hcomp_z := hdiff_z.comp_hasDerivAt (0 : ℝ) hline
    simp only [Function.comp_def] at hcomp_z
    exact hcomp_z.unique hfd
  rw [scalarLaplacian_def]
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun z ↦ scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) z i) x (Pi.single i 1) =
        2 * c := by
    intro i
    have hev_i : (fun z ↦ scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) z i) =ᶠ[𝓝 x]
        fun z : Fin d → ℝ ↦ 2 * c * z i := by
      filter_upwards [hgrad_ev] with z hz; exact congr_fun hz i
    rw [hev_i.fderiv_eq]
    have hdiff_i : HasFDerivAt (fun z : Fin d → ℝ ↦ 2 * c * z i)
        (fderiv ℝ (fun z : Fin d → ℝ ↦ 2 * c * z i) x)
        (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
      simpa using (by fun_prop : DifferentiableAt ℝ
        (fun z : Fin d → ℝ ↦ 2 * c * z i) x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))
        (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
    have h1 : HasDerivAt
        (fun t : ℝ ↦ 2 * c * (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i) (2 * c) 0 := by
      have heq : (fun t : ℝ ↦ 2 * c * (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i) =
          fun t : ℝ ↦ 2 * c * x i + (2 * c) * t := by
        ext t; simp; ring
      rw [heq]
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)).const_add (2 * c * x i)
    have hcomp_i := hdiff_i.comp_hasDerivAt (0 : ℝ) hline
    simp only [Function.comp_def] at hcomp_i
    exact hcomp_i.unique h1
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [c]
  field_simp [hd_ne]

/-- **Outer-shell free-boundary Poisson equation (`\eqref{inverse}`)**:
For $d \ge 3$ and $\omega \in (0, 1)$, on the open outer shell $|x| > \omega^{1/d}$, the concentric
sphere potential $h(x) = h_\omega(|x|)$ satisfies
$$\Delta h(x) = -(\theta_1 - \theta_2)\omega.$$ -/
theorem scalarLaplacian_concentricSpherePotential_outer {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ : ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (_hω1 : ω < 1) {x : Fin d → ℝ}
    (hx : ω ^ ((1 : ℝ) / d) < euclideanNorm x) :
    scalarLaplacian (concentricSpherePotential d θ₁ θ₂ ω) x = -(θ₁ - θ₂) * ω := by
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hr₀_pos : 0 < ω ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hω0 _
  let C : ℝ := -(1 / (2 * (d : ℝ))) * (θ₁ - θ₂) * ω
  have hnorm_pos : ∀ z : Fin d → ℝ, ω ^ ((1 : ℝ) / d) < euclideanNorm z → 0 < euclideanNorm z :=
    fun z hz ↦ hr₀_pos.trans hz
  have hnorm_diff : ∀ z : Fin d → ℝ, 0 < euclideanNorm z →
      DifferentiableAt ℝ (euclideanNorm (d := d)) z := by
    intro z hz
    have hsum_pos : 0 < ∑ k : Fin d, (z k) ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ k : Fin d, (z k) ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      simp [euclideanNorm, h0] at hz
    have hsqrt_eq : (euclideanNorm (d := d)) = fun w : Fin d → ℝ ↦
        (∑ k : Fin d, (w k) ^ 2) ^ ((1 : ℝ) / 2) := by
      ext w; exact Real.sqrt_eq_rpow _
    rw [hsqrt_eq]
    exact (Real.differentiableAt_rpow_const_of_ne ((1 : ℝ) / 2) hsum_pos.ne').comp z
      (by fun_prop : DifferentiableAt ℝ (fun w : Fin d → ℝ ↦ ∑ k : Fin d, (w k) ^ 2) z)
  have hnorm_fderiv : ∀ z : Fin d → ℝ, 0 < euclideanNorm z → ∀ i : Fin d,
      fderiv ℝ (euclideanNorm (d := d)) z (Pi.single i 1) = z i / euclideanNorm z := by
    intro z hz i
    have hsum_pos : 0 < ∑ k : Fin d, (z k) ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ k : Fin d, (z k) ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      simp [euclideanNorm, h0] at hz
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))
        (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z
    have hsum_d : HasDerivAt
        (fun t : ℝ ↦ ∑ k : Fin d, ((z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) k) ^ 2)
        (2 * z i) 0 := by
      have hsum : ∀ t : ℝ,
          ∑ k : Fin d, ((z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) k) ^ 2 =
            (∑ k : Fin d, (z k) ^ 2) + 2 * z i * t + t ^ 2 := by
        intro t
        have hterm : ∀ k : Fin d,
            ((z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) k) ^ 2 =
              (z k) ^ 2 + (if k = i then 2 * z i * t + t ^ 2 else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki; simp; ring
          · simp [hki]
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ i]; simp; ring
      simp_rw [hsum]
      have hd1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * z i)).const_add
        (∑ k : Fin d, (z k) ^ 2)
      convert hd1.add (hasDerivAt_pow 2 (0 : ℝ)) using 1
      norm_num
    have hrpow0 : HasDerivAt (fun y : ℝ ↦ y ^ ((1 : ℝ) / 2))
        (((1 : ℝ) / 2) * (∑ k : Fin d, (z k) ^ 2) ^ ((1 : ℝ) / 2 - 1))
        (∑ k : Fin d, ((z + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) k) ^ 2) := by
      simpa using Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hsum_pos.ne')
    have hpow_d := hrpow0.comp (0 : ℝ) hsum_d
    have hsqrt_d : HasDerivAt
        (fun t : ℝ ↦ euclideanNorm (z + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)))
        (((1 : ℝ) / 2) * (∑ k : Fin d, (z k) ^ 2) ^ ((1 : ℝ) / 2 - 1) * (2 * z i)) 0 := by
      simpa only [euclideanNorm, Real.sqrt_eq_rpow, Function.comp_def] using hpow_d
    have hnd0 : HasFDerivAt (euclideanNorm (d := d))
        (fderiv ℝ (euclideanNorm (d := d)) z)
        (z + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
      simpa using (hnorm_diff z hz).hasFDerivAt
    have hcomp_nd := hnd0.comp_hasDerivAt (0 : ℝ) hline
    simp only [Function.comp_def] at hcomp_nd
    have hun := hcomp_nd.unique hsqrt_d
    rw [hun]
    have hpow_eq : (∑ k : Fin d, (z k) ^ 2) ^ ((1 : ℝ) / 2 - 1) = (euclideanNorm z)⁻¹ := by
      dsimp only [euclideanNorm]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
      congr 1; norm_num
    rw [hpow_eq]
    field_simp [hz.ne']
  have hcont : Continuous (euclideanNorm (d := d)) := by unfold euclideanNorm; fun_prop
  have hopen : ∀ᶠ z in 𝓝 x, ω ^ ((1 : ℝ) / d) < euclideanNorm z :=
    hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)
  have hgrad_ev : scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) =ᶠ[𝓝 x]
      fun z : Fin d → ℝ ↦ fun i ↦
        -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          (1 - (euclideanNorm z) ^ (-(d : ℤ))) * z i := by
    filter_upwards [hopen, hopen.eventually_nhds] with z hz hz_nhds
    ext i
    have hz_pos : 0 < euclideanNorm z := hnorm_pos z hz
    have hev_z : concentricSpherePotential d θ₁ θ₂ ω =ᶠ[𝓝 z]
        fun w : Fin d → ℝ ↦ C *
          ((euclideanNorm w) ^ 2 + 2 / (((d : ℝ) - 2) * (euclideanNorm w) ^ (d - 2)) -
            (d : ℝ) / ((d : ℝ) - 2)) := by
      filter_upwards [hz_nhds] with w hw
      dsimp only [concentricSpherePotential]
      rw [concentricSphereRadialPotential, ite_eq_right (not_le.mpr hw)]
    rw [scalarGrad_def, hev_z.fderiv_eq]
    dsimp only [C]
    have hrad := hasDerivAt_outerRadialBranch hd θ₁ θ₂ ω hz_pos.ne'
    have hcomp := (hrad.comp_hasFDerivAt z (hnorm_diff z hz_pos).hasFDerivAt).fderiv
    simp only [Function.comp_def] at hcomp
    rw [hcomp, smul_apply, hnorm_fderiv z hz_pos i, smul_eq_mul]
    have hzpow : (euclideanNorm z - (euclideanNorm z) ^ (-(d : ℤ) + 1)) * (z i / euclideanNorm z) =
        (1 - (euclideanNorm z) ^ (-(d : ℤ))) * z i := by
      have heq1 : (euclideanNorm z) ^ (-(d : ℤ) + 1) =
          (euclideanNorm z) ^ (-(d : ℤ)) * euclideanNorm z := by
        rw [zpow_add₀ hz_pos.ne', zpow_one]
      rw [heq1]
      field_simp [hz_pos.ne']
    calc -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          (euclideanNorm z - (euclideanNorm z) ^ (-(d : ℤ) + 1)) * (z i / euclideanNorm z)
        = -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
            ((euclideanNorm z - (euclideanNorm z) ^ (-(d : ℤ) + 1)) * (z i / euclideanNorm z)) := by
          ring
      _ = -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω * (1 - (euclideanNorm z) ^ (-(d : ℤ))) * z i := by
          rw [hzpow]; ring
  have hx_pos : 0 < euclideanNorm x := hnorm_pos x hx
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun z ↦ scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) z i) x (Pi.single i 1) =
        -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          ((1 - (euclideanNorm x) ^ (-(d : ℤ))) +
            (d : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 2) * (x i) ^ 2) := by
    intro i
    have hev_i : (fun z ↦ scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) z i) =ᶠ[𝓝 x]
        fun z : Fin d → ℝ ↦ -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          (1 - (euclideanNorm z) ^ (-(d : ℤ))) * z i := by
      filter_upwards [hgrad_ev] with z hz; exact congr_fun hz i
    rw [hev_i.fderiv_eq]
    have hzpow_d : DifferentiableAt ℝ (fun r : ℝ ↦ r ^ (-(d : ℤ))) (euclideanNorm x) :=
      differentiableAt_zpow.mpr (Or.inl hx_pos.ne')
    have hcomp_z : HasDerivAt (fun r : ℝ ↦ r ^ (-(d : ℤ)))
        ((-(d : ℤ) : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 1)) (euclideanNorm x) := by
      convert hasDerivAt_zpow (-(d : ℤ)) (euclideanNorm x) (Or.inl hx_pos.ne') using 1
      push_cast; ring
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))
        (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
    have hnd0 : HasFDerivAt (euclideanNorm (d := d))
        (fderiv ℝ (euclideanNorm (d := d)) x)
        (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
      simpa using (hnorm_diff x hx_pos).hasFDerivAt
    have hnorm_line : HasDerivAt
        (fun t : ℝ ↦ euclideanNorm (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)))
        (x i / euclideanNorm x) 0 := by
      have h1 := hnd0.comp_hasDerivAt (0 : ℝ) hline
      simp only [Function.comp_def, hnorm_fderiv x hx_pos i] at h1
      exact h1
    have hcomp_z0 : HasDerivAt (fun r : ℝ ↦ r ^ (-(d : ℤ)))
        ((-(d : ℤ) : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 1))
        (euclideanNorm (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ))) := by
      simpa using hcomp_z
    have hfactor1 : HasDerivAt
        (fun t : ℝ ↦ 1 - (euclideanNorm (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))) ^ (-(d : ℤ)))
        (-((-(d : ℤ) : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 1) * (x i / euclideanNorm x))) 0 := by
      simpa only [Function.comp_def] using (hcomp_z0.comp (0 : ℝ) hnorm_line).const_sub 1
    have hfactor2 : HasDerivAt
        (fun t : ℝ ↦ (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i) 1 0 := by
      have heq :
          (fun t : ℝ ↦ (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i) = fun t : ℝ ↦ x i + t := by
        ext t; simp
      rw [heq]
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x i)
    have hprod : HasDerivAt
        (fun t : ℝ ↦ -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          (1 - (euclideanNorm (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))) ^ (-(d : ℤ))) *
            (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i)
        (-(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          (-((-(d : ℤ) : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 1) * (x i / euclideanNorm x)) *
            (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i +
            (1 - (euclideanNorm (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ))) ^ (-(d : ℤ))) *
              1))
        0 := by
      convert (hfactor1.mul hfactor2).const_mul (-(1 / (d : ℝ)) * (θ₁ - θ₂) * ω) using 1
      ext t; simp only [Pi.mul_apply]; ring
    have hdiff_all0 : HasFDerivAt
        (fun z : Fin d → ℝ ↦ -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          (1 - (euclideanNorm z) ^ (-(d : ℤ))) * z i)
        (fderiv ℝ (fun z : Fin d → ℝ ↦ -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          (1 - (euclideanNorm z) ^ (-(d : ℤ))) * z i) x)
        (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
      have hd1 : DifferentiableAt ℝ
          (fun z : Fin d → ℝ ↦ -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
            (1 - (euclideanNorm z) ^ (-(d : ℤ)))) x :=
        ((hzpow_d.comp x (hnorm_diff x hx_pos)).const_sub 1).const_mul _
      have hd2 : DifferentiableAt ℝ (fun z : Fin d → ℝ ↦ z i) x := by fun_prop
      have hmul : HasFDerivAt
          (fun z : Fin d → ℝ ↦ -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
            (1 - (euclideanNorm z) ^ (-(d : ℤ))) * z i)
          (fderiv ℝ (fun z : Fin d → ℝ ↦ -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
            (1 - (euclideanNorm z) ^ (-(d : ℤ))) * z i) x) x :=
        (hd1.mul hd2).hasFDerivAt
      simpa only [zero_smul, add_zero] using hmul
    have hcomp_all := hdiff_all0.comp_hasDerivAt (0 : ℝ) hline
    simp only [Function.comp_def] at hcomp_all
    have hun := hcomp_all.unique hprod
    simp only [zero_smul, add_zero] at hun
    rw [hun]
    have hzpow_rel : (euclideanNorm x) ^ (-(d : ℤ) - 1) / euclideanNorm x =
        (euclideanNorm x) ^ (-(d : ℤ) - 2) := by
      have heq : -(d : ℤ) - 1 = (-(d : ℤ) - 2) + 1 := by ring
      rw [heq, zpow_add₀ hx_pos.ne', zpow_one, mul_div_cancel_right₀ _ hx_pos.ne']
    push_cast
    calc -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
          (-(-(d : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 1) * (x i / euclideanNorm x)) * x i +
            (1 - (euclideanNorm x) ^ (-(d : ℤ))) * 1)
        = -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
            ((1 - (euclideanNorm x) ^ (-(d : ℤ))) +
              (d : ℝ) * ((euclideanNorm x) ^ (-(d : ℤ) - 1) / euclideanNorm x) * (x i) ^ 2) := by
          ring
      _ = -(1 / (d : ℝ)) * (θ₁ - θ₂) * ω *
            ((1 - (euclideanNorm x) ^ (-(d : ℤ))) +
              (d : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 2) * (x i) ^ 2) := by
          rw [hzpow_rel]
  rw [scalarLaplacian_def]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum_term : ∑ i : Fin d, (d : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 2) * (x i) ^ 2 =
      (d : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 2) * ∑ i : Fin d, (x i) ^ 2 := by
    rw [← Finset.mul_sum]
  have hsum_sq : ∑ i : Fin d, (x i) ^ 2 = (euclideanNorm x) ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)).symm
  rw [hsum_term, hsum_sq]
  have hzpow_cancel : (euclideanNorm x) ^ (-(d : ℤ) - 2) * (euclideanNorm x) ^ 2 =
      (euclideanNorm x) ^ (-(d : ℤ)) := by
    rw [← zpow_natCast (euclideanNorm x) 2, ← zpow_add₀ hx_pos.ne']
    congr 1; ring
  have hcancel : (d : ℝ) * (1 - (euclideanNorm x) ^ (-(d : ℤ))) +
      (d : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 2) * (euclideanNorm x) ^ 2 = (d : ℝ) := by
    calc (d : ℝ) * (1 - (euclideanNorm x) ^ (-(d : ℤ))) +
          (d : ℝ) * (euclideanNorm x) ^ (-(d : ℤ) - 2) * (euclideanNorm x) ^ 2
        = (d : ℝ) * (1 - (euclideanNorm x) ^ (-(d : ℤ))) +
            (d : ℝ) * ((euclideanNorm x) ^ (-(d : ℤ) - 2) * (euclideanNorm x) ^ 2) := by ring
      _ = (d : ℝ) * (1 - (euclideanNorm x) ^ (-(d : ℤ))) +
            (d : ℝ) * (euclideanNorm x) ^ (-(d : ℤ)) := by rw [hzpow_cancel]
      _ = (d : ℝ) := by ring
  rw [hcancel]
  field_simp [hd_ne]

/-- **Complementary spherical shell solution (`-h_{1-\omega}(|x|)`, line 1291–1293)**:
Swapping phases $\theta_1 \leftrightarrow \theta_2$ and volume fraction $\omega \leftrightarrow 1
  - \omega$
produces a second energetically equivalent global minimizer in the unit ball where phase $\theta_1$
occupies the outer spherical shell $(1 - \omega)^{1/d} < |x| < 1$ and phase $\theta_2$ occupies the
inner core $|x| < (1 - \omega)^{1/d}$. -/
theorem scalarLaplacian_complementaryShellPotential {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ : ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) {x : Fin d → ℝ} :
    (euclideanNorm x < (1 - ω) ^ ((1 : ℝ) / d) →
      scalarLaplacian (complementaryShellPotential d θ₁ θ₂ ω) x = -(θ₁ - θ₂) * ω) ∧
    ((1 - ω) ^ ((1 : ℝ) / d) < euclideanNorm x →
      scalarLaplacian (complementaryShellPotential d θ₁ θ₂ ω) x = (θ₁ - θ₂) * (1 - ω)) := by
  have h1ω0 : 0 < 1 - ω := sub_pos.mpr hω1
  have h1ω1 : 1 - ω < 1 := by linarith
  have hneg_lap : scalarLaplacian (complementaryShellPotential d θ₁ θ₂ ω) x =
      -scalarLaplacian (concentricSpherePotential d θ₁ θ₂ (1 - ω)) x := by
    unfold complementaryShellPotential
    simp only [scalarLaplacian_def, scalarGrad_def]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (fun z ↦ fderiv ℝ (fun w ↦ -concentricSpherePotential d θ₁ θ₂ (1 - ω) w) z
        (Pi.single i 1)) =
        -(fun z ↦ fderiv ℝ (concentricSpherePotential d θ₁ θ₂ (1 - ω)) z (Pi.single i 1)) := by
      ext z; simp
    rw [hev, fderiv_neg, neg_apply]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [hneg_lap, scalarLaplacian_concentricSpherePotential_inner hd θ₁ θ₂ h1ω0 h1ω1 hlt]
    ring
  · rw [hneg_lap, scalarLaplacian_concentricSpherePotential_outer hd θ₁ θ₂ h1ω0 h1ω1 hgt]
    ring

/-- **Hashin concentric-sphere multi-ball scaling (`R_i^2 h_\omega(|x - x_i|/R_i)`, line 1314)**:
For any ball $B(x_0, R)$ ($R > 0$) and inner concentric inclusion $B(x_0, a)$ with
$a / R = \omega^{1/d}$, the rescaled potential $h_i(x) = R^2 h_\omega(|x - x_0|/R)$ solves the
free-boundary Poisson equation `\eqref{inverse}` inside $B(x_0, R)$ with vanishing value and
gradient on $\partial B(x_0, R)$. -/
theorem scalarLaplacian_hashinBallPotential {d : ℕ} (hd : 3 ≤ d) (θ₁ θ₂ : ℝ)
    {ω R : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hR : 0 < R) {x₀ x : Fin d → ℝ} :
    (euclideanNorm (x - x₀) < R * ω ^ ((1 : ℝ) / d) →
      scalarLaplacian (hashinBallPotential d θ₁ θ₂ ω R x₀) x = (θ₁ - θ₂) * (1 - ω)) ∧
    (R * ω ^ ((1 : ℝ) / d) < euclideanNorm (x - x₀) →
      scalarLaplacian (hashinBallPotential d θ₁ θ₂ ω R x₀) x = -(θ₁ - θ₂) * ω) := by
  let y : Fin d → ℝ := (1 / R) • (x - x₀)
  have hnorm_y : euclideanNorm y = euclideanNorm (x - x₀) / R := by
    dsimp only [y, euclideanNorm]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), one_div, inv_mul_eq_div]
  have hlap_scale : scalarLaplacian (hashinBallPotential d θ₁ θ₂ ω R x₀) x =
      scalarLaplacian (concentricSpherePotential d θ₁ θ₂ ω) y := by
    let T : (Fin d → ℝ) → (Fin d → ℝ) := fun z ↦ (1 / R) • (z - x₀)
    have hT_diff : ∀ z : Fin d → ℝ, DifferentiableAt ℝ T z := by
      intro z; dsimp only [T]; fun_prop
    have hT_fderiv : ∀ z : Fin d → ℝ, ∀ v : Fin d → ℝ,
        fderiv ℝ T z v = (1 / R) • v := by
      intro z v
      have h1 : HasDerivAt (fun t : ℝ ↦ T (z + t • v)) ((1 / R) • v) 0 := by
        have heq : (fun t : ℝ ↦ T (z + t • v)) = fun t : ℝ ↦ T z + t • ((1 / R) • v) := by
          ext t k; dsimp only [T]; simp; ring
        rw [heq]
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 / R) • v)).const_add (T z)
      have hTz0 : HasFDerivAt T (fderiv ℝ T z) (z + (0 : ℝ) • v) := by
        simpa using (hT_diff z).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
      have hcomp := hTz0.comp_hasDerivAt (0 : ℝ) hline
      simp only [Function.comp_def] at hcomp
      have hun := hcomp.unique h1
      simpa using hun
    have hgrad_rel : ∀ z : Fin d → ℝ, ∀ i : Fin d,
        scalarGrad (hashinBallPotential d θ₁ θ₂ ω R x₀) z i =
          R * scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) (T z) i := by
      intro z i
      simp only [scalarGrad_def]
      by_cases hd_at : DifferentiableAt ℝ (concentricSpherePotential d θ₁ θ₂ ω) (T z)
      · have hcomp := hd_at.hasFDerivAt.comp z (hT_diff z).hasFDerivAt
        change (fderiv ℝ (fun w ↦ R ^ 2 * (concentricSpherePotential d θ₁ θ₂ ω ∘ T) w) z)
            (Pi.single i 1) = _
        rw [fderiv_const_mul (hd_at.comp z (hT_diff z)), hcomp.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          hT_fderiv z (Pi.single i 1), map_smul, smul_eq_mul]
        field_simp [hR.ne']
      · have hnd_comp : ¬ DifferentiableAt ℝ
            (fun w ↦ R ^ 2 * concentricSpherePotential d θ₁ θ₂ ω (T w)) z := by
          intro hdiff_comp
          have hTinv : ∀ w : Fin d → ℝ, T (x₀ + R • w) = w := by
            intro w; ext k; dsimp only [T]; simp; field_simp [hR.ne']
          have hT_right : x₀ + R • T z = z := by
            ext k; dsimp only [T]; simp; field_simp [hR.ne']; ring
          have hdiff_comp' :
              DifferentiableAt ℝ (fun w ↦ R ^ 2 * concentricSpherePotential d θ₁ θ₂ ω (T w))
                (x₀ + R • T z) := by rwa [hT_right]
          have haff : DifferentiableAt ℝ (fun w : Fin d → ℝ ↦ x₀ + R • w) (T z) := by fun_prop
          have h1 : DifferentiableAt ℝ
              (fun w ↦ R ^ 2 * concentricSpherePotential d θ₁ θ₂ ω (T (x₀ + R • w))) (T z) := by
            simpa only [Function.comp_def] using
              (hdiff_comp'.hasFDerivAt.comp (T z) haff.hasFDerivAt).differentiableAt
          have heq_w : (fun w ↦ R ^ 2 * concentricSpherePotential d θ₁ θ₂ ω (T (x₀ + R • w))) =
              fun w ↦ R ^ 2 * concentricSpherePotential d θ₁ θ₂ ω w := by
            ext w; rw [hTinv]
          rw [heq_w] at h1
          have h2 := h1.const_mul (R ^ 2)⁻¹
          have heq_w2 : (fun w ↦ (R ^ 2)⁻¹ * (R ^ 2 * concentricSpherePotential d θ₁ θ₂ ω w)) =
              concentricSpherePotential d θ₁ θ₂ ω := by
            ext w; field_simp [hR.ne']
          rw [heq_w2] at h2
          exact hd_at h2
        change (fderiv ℝ (fun w ↦ R ^ 2 * concentricSpherePotential d θ₁ θ₂ ω (T w)) z)
            (Pi.single i 1) = _
        rw [fderiv_zero_of_not_differentiableAt hnd_comp, fderiv_zero_of_not_differentiableAt hd_at]
        simp
    rw [scalarLaplacian_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hgrad_rel]
    by_cases hgi : DifferentiableAt ℝ (fun w ↦ scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) w
      i) y
    · have hcomp := hgi.hasFDerivAt.comp x (hT_diff x).hasFDerivAt
      change (fderiv ℝ (fun z ↦ R *
          ((fun w ↦ scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) w i) ∘ T) z) x)
          (Pi.single i 1) = _
      rw [fderiv_const_mul (hgi.comp x (hT_diff x)), hcomp.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        hT_fderiv x (Pi.single i 1), map_smul, smul_eq_mul]
      change R * ((1 / R) * fderiv ℝ (fun w ↦ scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) w i)
        y (Pi.single i 1)) = _
      field_simp [hR.ne']
    · have hnd_i : ¬ DifferentiableAt ℝ
          (fun z ↦ R * scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) (T z) i) x := by
        intro hdiff_i
        have hTinv : ∀ w : Fin d → ℝ, T (x₀ + R • w) = w := by
          intro w; ext k; dsimp only [T]; simp; field_simp [hR.ne']
        have hT_right_y : x₀ + R • y = x := by
          ext k; dsimp only [y]; simp; field_simp [hR.ne']; ring
        have hdiff_i' :
            DifferentiableAt ℝ
              (fun z ↦ R * scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) (T z) i)
              (x₀ + R • y) := by rwa [hT_right_y]
        have haff : DifferentiableAt ℝ (fun w : Fin d → ℝ ↦ x₀ + R • w) y := by fun_prop
        have h1 : DifferentiableAt ℝ
            (fun w ↦ R * scalarGrad (concentricSpherePotential d θ₁ θ₂ ω)
              (T (x₀ + R • w)) i) y := by
          simpa only [Function.comp_def] using
            (hdiff_i'.hasFDerivAt.comp y haff.hasFDerivAt).differentiableAt
        have heq_w : (fun w ↦ R * scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) (T (x₀
          + R • w)) i) =
            fun w ↦ R * scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) w i := by
          ext w; rw [hTinv]
        rw [heq_w] at h1
        have h2 := h1.const_mul R⁻¹
        have heq_w2 : (fun w ↦ R⁻¹ * (R * scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) w i)) =
            fun w ↦ scalarGrad (concentricSpherePotential d θ₁ θ₂ ω) w i := by
          ext w; field_simp [hR.ne']
        rw [heq_w2] at h2
        exact hgi h2
      rw [fderiv_zero_of_not_differentiableAt hnd_i, fderiv_zero_of_not_differentiableAt hgi]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hlt' : euclideanNorm y < ω ^ ((1 : ℝ) / d) := by
      rw [hnorm_y, div_lt_iff₀ hR]; linarith
    rw [hlap_scale]
    exact scalarLaplacian_concentricSpherePotential_inner hd θ₁ θ₂ hω0 hω1 hlt'
  · have hgt' : ω ^ ((1 : ℝ) / d) < euclideanNorm y := by
      rw [hnorm_y, lt_div_iff₀ hR]; linarith
    rw [hlap_scale]
    exact scalarLaplacian_concentricSpherePotential_outer hd θ₁ θ₂ hω0 hω1 hgt'

end ConcentricSpheres

end Papers.arxiv_2301_01870
