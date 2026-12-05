module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "New classical integrable systems from generalized $T\bar{T}$-deformations",
   arXiv:2311.06369 (v1), https://arxiv.org/abs/2311.06369v1, DOI:
   https://doi.org/10.1103/PhysRevLett.132.251602. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2311_06369.Defs
public import Papers.arxiv_2311_06369.ScatteringAndMicroscopic

/-!
# Generalized Hydrodynamics Limit for Semiclassical Bethe Systems

Formalization of the generalized hydrodynamics (GHD) derivation and properties from Doyon,
Hübner, and Yoshimura (`arXiv:2311.06369v1`, compiled in `main.tex` lines 274–325).

## Main declarations

- `empiricalPairing`, `hasDerivAt_empiricalPairing_continuity`: weak empirical density pairing
  and exact microscopic continuity equation.
- `scaled_trajectory_equation`, `macroscopic_velocity_balance`: macroscopically scaled
  position equation (`main.tex` line 284) and differentiated velocity balance.
- `tendsto_rescaled_kernel_integral`, `tendsto_ghdVelocity_kernel_limit`: rigorous
  approximate-identity limit $L\,\partial_\theta\partial_x \psi(L \bar{x}, \theta) \to
  \delta(\bar{x})\,\varphi(\theta)$ yielding `ghdEffectiveVelocityOperator`.
- `ghdEffectiveVelocity_eq_dressed_form`: equivalence with the metric-change dressing form
  (`main.tex` line 306).
- `existsUnique_ghdEffectiveVelocity`, `ghdEffectiveVelocity_odd_of_even`: existence,
  uniqueness, and oddness of solutions to `IsGHDEffectiveVelocity` for nonnegative densities and
  nonnegative scattering shifts via Banach's fixed-point theorem.
- `isGHDSolution_freeTransport`, `ghdSolution_totalDensity_conserved`: free-particle GHD
  solution and conservation of integrated rapidity density.
- `doubleGaussInitial`, `integral_doubleGaussInitial_theta`,
  `doubleGaussInitial_occupation_gt_one`, `existsUnique_ghdEffectiveVelocity_doubleGauss`:
  exact analysis of the double-Gaussian initial state from `\label{fig:GHD}` (`main.tex` lines
  310–317), including its unique GHD effective velocity and classical violation of the fermionic
  occupation bound $n \le 1$.

## Source correspondence

- `main.tex` lines 274–325.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06369

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

section EmpiricalContinuity

/-- Weak pairing $\langle \rho_{\mathrm{e}}(\cdot, \bar{t}), \eta \rangle =
L^{-1} \sum_{i=1}^N \eta(\bar{x}_i(\bar{t}), \theta_i)$ of the empirical density against a test
function $\eta : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def empiricalPairing {N : ℕ} (L : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
    (η : ℝ × ℝ → ℝ) (tbar : ℝ) : ℝ :=
  (1 / L) * ∑ i : Fin N, η ((x (L * tbar)).ofLp i / L, θ.ofLp i)

lemma empiricalPairing_def {N : ℕ} (L : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin N)) (η : ℝ × ℝ → ℝ) (tbar : ℝ) :
    empiricalPairing L x θ η tbar =
      (1 / L) * ∑ i : Fin N, η ((x (L * tbar)).ofLp i / L, θ.ofLp i) :=
  rfl

/-- Weak microscopic continuity equation:
$\frac{\mathrm{d}}{\mathrm{d}\bar{t}} \langle \rho_{\mathrm{e}}, \eta \rangle =
L^{-1} \sum_{i=1}^N \dot{\bar{x}}_i(\bar{t}) \,
\partial_{\bar{x}}\eta(\bar{x}_i(\bar{t}), \theta_i)$. -/
theorem hasDerivAt_empiricalPairing_continuity {N : ℕ} (L : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
    (η : ℝ × ℝ → ℝ) (tbar : ℝ) (xBarDot d1η : Fin N → ℝ)
    (hx : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ ↦ (x (L * s)).ofLp i / L) (xBarDot i) tbar)
    (hη : ∀ i : Fin N,
      HasDerivAt (fun u : ℝ ↦ η (u, θ.ofLp i)) (d1η i) ((x (L * tbar)).ofLp i / L)) :
    HasDerivAt (empiricalPairing L x θ η)
      ((1 / L) * ∑ i : Fin N, xBarDot i * d1η i) tbar := by
  have hterm : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ ↦ η ((x (L * s)).ofLp i / L, θ.ofLp i))
        (d1η i * xBarDot i) tbar := fun i ↦
    HasDerivAt.comp (h₂ := fun u : ℝ ↦ η (u, θ.ofLp i)) tbar (hη i) (hx i)
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ i : Fin N, η ((x (L * s)).ofLp i / L, θ.ofLp i))
        (∑ i : Fin N, d1η i * xBarDot i) tbar :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hmul := hsum.const_mul (1 / L)
  have heq : empiricalPairing L x θ η =
      fun s : ℝ ↦ (1 / L) * ∑ i : Fin N, η ((x (L * s)).ofLp i / L, θ.ofLp i) := by
    funext s
    exact empiricalPairing_def L x θ η s
  rw [heq]
  convert hmul using 2
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end EmpiricalContinuity

section MacroscopicScaling

/-- Macroscopically scaled coordinate identity (`main.tex` lines 283–284):
for $L \neq 0$, a canonical trajectory satisfies
$\bar{x}_i(\bar{t}) = \bar{y}_i + \theta_i \bar{t} - \frac{1}{L}\sum_{j \neq i}
\partial_\theta \psi(L(\bar{x}_i(\bar{t}) - \bar{x}_j(\bar{t})), \theta_i - \theta_j)$. -/
theorem scaled_trajectory_equation {N : ℕ} (ψ : ℝ × ℝ → ℝ) (L : ℝ) (hL : L ≠ 0)
    (x p : ℝ → EuclideanSpace ℝ (Fin N)) (y₀ θ : EuclideanSpace ℝ (Fin N)) (tbar : ℝ)
    (hrel : IsCanonicalRelated ψ (x (L * tbar), p (L * tbar))
      (y₀ + (L * tbar) • θ, θ)) (i : Fin N) :
    (x (L * tbar)).ofLp i / L =
      y₀.ofLp i / L + θ.ofLp i * tbar -
        (1 / L) * ∑ j ∈ Finset.univ.erase i,
          partialTheta ψ (L * ((x (L * tbar)).ofLp i / L - (x (L * tbar)).ofLp j / L))
            (θ.ofLp i - θ.ofLp j) := by
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i)
    (isCanonicalRelated_iff.mp hrel).1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, asymptoticPosMap_ofLp] at hy
  have harg : ∀ j : Fin N,
      L * ((x (L * tbar)).ofLp i / L - (x (L * tbar)).ofLp j / L) =
        (x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j := by
    intro j
    field_simp [hL]
  simp_rw [harg]
  have hy' : y₀.ofLp i + (L * tbar) * θ.ofLp i =
      (x (L * tbar)).ofLp i +
        ∑ j ∈ Finset.univ.erase i,
          partialTheta ψ ((x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j)
            (θ.ofLp i - θ.ofLp j) := hy
  have hdiv := congrArg (fun r : ℝ ↦ r / L) hy'
  field_simp [hL] at hdiv ⊢
  linarith

/-- Differentiating the scaled coordinate identity in $\bar{t}$ gives the exact finite-$L$
macroscopic velocity balance (`\label{dotbarxi}` before taking $L \to \infty$):
$\dot{\bar{x}}_i(\bar{t}) = \theta_i - \sum_{j \neq i} \partial_\theta \partial_x
\psi(L(\bar{x}_i(\bar{t}) - \bar{x}_j(\bar{t})), \theta_i - \theta_j)\,
(\dot{\bar{x}}_i(\bar{t}) - \dot{\bar{x}}_j(\bar{t}))$. -/
theorem macroscopic_velocity_balance {N : ℕ} (ψ : ℝ × ℝ → ℝ) (L : ℝ) (hL : L ≠ 0)
    (x p : ℝ → EuclideanSpace ℝ (Fin N)) (y₀ θ : EuclideanSpace ℝ (Fin N)) (tbar : ℝ)
    (xBarDot : Fin N → ℝ)
    (hrel : ∀ s : ℝ, IsCanonicalRelated ψ (x (L * s), p (L * s))
      (y₀ + (L * s) • θ, θ))
    (hx : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ ↦ (x (L * s)).ofLp i / L) (xBarDot i) tbar)
    (hpt : ∀ i j : Fin N, j ≠ i →
      HasDerivAt (fun u : ℝ ↦ partialTheta ψ u (θ.ofLp i - θ.ofLp j))
        (mixedPartial ψ ((x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j)
          (θ.ofLp i - θ.ofLp j))
        ((x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j))
    (i : Fin N) :
    xBarDot i = θ.ofLp i -
      ∑ j ∈ Finset.univ.erase i,
        mixedPartial ψ (L * ((x (L * tbar)).ofLp i / L - (x (L * tbar)).ofLp j / L))
          (θ.ofLp i - θ.ofLp j) * (xBarDot i - xBarDot j) := by
  let fRhs : ℝ → ℝ := fun s ↦
    y₀.ofLp i / L + θ.ofLp i * s -
      (1 / L) * ∑ j ∈ Finset.univ.erase i,
        partialTheta ψ (L * ((x (L * s)).ofLp i / L - (x (L * s)).ofLp j / L))
          (θ.ofLp i - θ.ofLp j)
  have heqFun : (fun s : ℝ ↦ (x (L * s)).ofLp i / L) = fRhs := by
    funext s
    exact scaled_trajectory_equation ψ L hL x p y₀ θ s (hrel s) i
  have harg : ∀ j : Fin N,
      L * ((x (L * tbar)).ofLp i / L - (x (L * tbar)).ofLp j / L) =
        (x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j := by
    intro j
    field_simp [hL]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun s : ℝ ↦
        partialTheta ψ (L * ((x (L * s)).ofLp i / L - (x (L * s)).ofLp j / L))
          (θ.ofLp i - θ.ofLp j))
        (mixedPartial ψ ((x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j)
          (θ.ofLp i - θ.ofLp j) * (L * (xBarDot i - xBarDot j))) tbar := by
    intro j hj
    have hsub : HasDerivAt
        (fun s : ℝ ↦ L * ((x (L * s)).ofLp i / L - (x (L * s)).ofLp j / L))
        (L * (xBarDot i - xBarDot j)) tbar :=
      ((hx i).sub (hx j)).const_mul L
    have hpt' := hpt i j (Finset.ne_of_mem_erase hj)
    have hpt'' : HasDerivAt (fun u : ℝ ↦ partialTheta ψ u (θ.ofLp i - θ.ofLp j))
        (mixedPartial ψ ((x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j)
          (θ.ofLp i - θ.ofLp j))
        (L * ((x (L * tbar)).ofLp i / L - (x (L * tbar)).ofLp j / L)) :=
      (harg j).symm ▸ hpt'
    exact HasDerivAt.comp (h₂ := fun u : ℝ ↦ partialTheta ψ u (θ.ofLp i - θ.ofLp j))
      tbar hpt'' hsub
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / L)
  have hlin : HasDerivAt (fun s : ℝ ↦ y₀.ofLp i / L + θ.ofLp i * s) (θ.ofLp i) tbar := by
    simpa using ((hasDerivAt_id tbar).const_mul (θ.ofLp i)).const_add (y₀.ofLp i / L)
  have hrhs : HasDerivAt fRhs
      (θ.ofLp i - (1 / L) * ∑ j ∈ Finset.univ.erase i,
        mixedPartial ψ ((x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j)
          (θ.ofLp i - θ.ofLp j) * (L * (xBarDot i - xBarDot j))) tbar :=
    hlin.sub hsum
  have hlhs : HasDerivAt fRhs (xBarDot i) tbar := heqFun ▸ hx i
  have hderiv := hlhs.unique hrhs
  calc xBarDot i
      = θ.ofLp i - (1 / L) * ∑ j ∈ Finset.univ.erase i,
          mixedPartial ψ ((x (L * tbar)).ofLp i - (x (L * tbar)).ofLp j)
            (θ.ofLp i - θ.ofLp j) * (L * (xBarDot i - xBarDot j)) := hderiv
    _ = θ.ofLp i - ∑ j ∈ Finset.univ.erase i,
          mixedPartial ψ (L * ((x (L * tbar)).ofLp i / L - (x (L * tbar)).ofLp j / L))
            (θ.ofLp i - θ.ofLp j) * (xBarDot i - xBarDot j) := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [harg j]
        field_simp [hL]

/-- Rigorous approximate-identity limit justifying the replacement
$L\,k(L(\bar{x} - \bar{x}')) \to \delta(\bar{x} - \bar{x}') \varphi_0$ (`main.tex` line 285):
for integrable $k$ with $\int k = \varphi_0$ and bounded continuous $g$,
$\int g(\bar{x}')\, L\, k(L(\bar{x} - \bar{x}'))\,\mathrm{d}\bar{x}' \to g(\bar{x}) \varphi_0$
as $L \to \infty$. -/
theorem tendsto_rescaled_kernel_integral {k g : ℝ → ℝ} {φ₀ xbar : ℝ}
    (hk : Integrable k) (hint : ∫ u : ℝ, k u = φ₀)
    (hgCont : Continuous g) (hgBound : ∃ C : ℝ, ∀ u : ℝ, |g u| ≤ C) :
    Tendsto (fun L : ℝ ↦ ∫ x' : ℝ, g x' * (L * k (L * (xbar - x'))))
      atTop (𝓝 (g xbar * φ₀)) := by
  rcases hgBound with ⟨C, hC⟩
  have hChange : ∀ᶠ L : ℝ in atTop,
      (∫ x' : ℝ, g x' * (L * k (L * (xbar - x')))) =
        ∫ u : ℝ, g (xbar - u / L) * k u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hsub : (∫ x' : ℝ, g x' * (L * k (L * (xbar - x')))) =
        ∫ y : ℝ, g (xbar - y) * (L * k (L * y)) := by
      have h := integral_sub_left_eq_self (fun y : ℝ ↦ g (xbar - y) * (L * k (L * y)))
        volume xbar
      simpa only [sub_sub_cancel] using h
    have hcomp := Measure.integral_comp_mul_left (fun u : ℝ ↦ g (xbar - u / L) * k u) L
    have hinv : |L⁻¹| = L⁻¹ := abs_of_pos (inv_pos.mpr hL)
    rw [smul_eq_mul, hinv] at hcomp
    have heq1 : (fun y : ℝ ↦ g (xbar - L * y / L) * k (L * y)) =
        fun y : ℝ ↦ g (xbar - y) * k (L * y) := by
      funext y
      rw [mul_div_cancel_left₀ y hL.ne']
    rw [heq1] at hcomp
    have hmul := congrArg (fun r : ℝ ↦ L * r) hcomp
    have hLmul : L * (L⁻¹ * ∫ u : ℝ, g (xbar - u / L) * k u) =
        ∫ u : ℝ, g (xbar - u / L) * k u := by
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    rw [hLmul, ← integral_const_mul] at hmul
    rw [hsub, ← hmul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  refine Tendsto.congr' (EventuallyEq.symm hChange) ?_
  have hpoint : ∀ᵐ u ∂volume,
      Tendsto (fun L : ℝ ↦ g (xbar - u / L) * k u) atTop (𝓝 (g xbar * k u)) := by
    refine ae_of_all _ fun u ↦ ?_
    have hdiv : Tendsto (fun L : ℝ ↦ u / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub : Tendsto (fun L : ℝ ↦ xbar - u / L) atTop (𝓝 (xbar - 0)) :=
      tendsto_const_nhds.sub hdiv
    rw [sub_zero] at hsub
    exact (hgCont.continuousAt.tendsto.comp hsub).mul tendsto_const_nhds
  have hbound : ∀ᶠ L : ℝ in atTop, ∀ᵐ u ∂volume,
      ‖g (xbar - u / L) * k u‖ ≤ C * ‖k u‖ := by
    filter_upwards with L
    refine ae_of_all _ fun u ↦ ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC (xbar - u / L)) (norm_nonneg _)
  have hmeas : ∀ᶠ L : ℝ in atTop,
      AEStronglyMeasurable (fun u : ℝ ↦ g (xbar - u / L) * k u) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
    have hcont : Continuous (fun u : ℝ ↦ g (xbar - u / L)) :=
      hgCont.comp (continuous_const.sub (continuous_id.div_const L))
    exact hcont.aestronglyMeasurable.mul hk.aestronglyMeasurable
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun u ↦ C * ‖k u‖)
    hmeas hbound (hk.norm.const_mul C) hpoint
  have hint2 : ∫ u : ℝ, g xbar * k u = g xbar * φ₀ := by
    rw [integral_const_mul, hint]
  rwa [hint2] at hlim

/-- Under FTC along the spatial argument, $\int_{-\infty}^\infty
\partial_\theta\partial_x \psi(u, \Delta\theta)\,\mathrm{d}u = \varphi(\Delta\theta)$, so the
rescaled kernel $L\,\partial_\theta\partial_x\psi(L(\bar{x} - \bar{x}'), \Delta\theta)$ produces
the two-body shift $\varphi(\Delta\theta)$ in the $L \to \infty$ limit. -/
theorem tendsto_rescaled_mixedPartial_integral {ψ : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {Δθ xbar : ℝ}
    (hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ partialTheta ψ x Δθ) (mixedPartial ψ u Δθ) u)
    (hmix : Integrable (fun u : ℝ ↦ mixedPartial ψ u Δθ))
    {Lplus Lminus : ℝ}
    (hplus : Tendsto (fun u : ℝ ↦ partialTheta ψ u Δθ) atTop (𝓝 Lplus))
    (hminus : Tendsto (fun u : ℝ ↦ partialTheta ψ u Δθ) atBot (𝓝 Lminus))
    (hgCont : Continuous g) (hgBound : ∃ C : ℝ, ∀ u : ℝ, |g u| ≤ C) :
    Tendsto (fun L : ℝ ↦ ∫ x' : ℝ, g x' * (L * mixedPartial ψ (L * (xbar - x')) Δθ))
      atTop (𝓝 (g xbar * twoBodyShift ψ Δθ)) := by
  have hint : ∫ u : ℝ, mixedPartial ψ u Δθ = Lplus - Lminus :=
    integral_of_hasDerivAt_of_tendsto (fun u ↦ hderiv u) hmix hminus hplus
  have hshift : twoBodyShift ψ Δθ = Lplus - Lminus :=
    twoBodyShift_eq_sub_of_tendsto (ψ := ψ) (Lplus := fun _ ↦ Lplus) (Lminus := fun _ ↦ Lminus)
      Δθ hplus hminus
  rw [hshift]
  exact tendsto_rescaled_kernel_integral hmix hint hgCont hgBound

/-- Macroscopic integral velocity limit (`main.tex` lines 291–300): for bounded continuous ansatz
velocity $f$ and continuous density $\rho$ dominated uniformly in $x'$ by an integrable profile in
$\theta'$, the smoothed finite-$L$ macroscopic integral converges to
`ghdEffectiveVelocityOperator φ (fun θ' ↦ ρ θ' xbar) (fun θ' ↦ f xbar θ') θ`. -/
theorem tendsto_ghdVelocity_kernel_limit {ψ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {xbar θ : ℝ}
    (hmix : ∀ Δθ : ℝ, Integrable (fun u : ℝ ↦ mixedPartial ψ u Δθ))
    (hContMix : Continuous (Function.uncurry (mixedPartial ψ)))
    (hshift : ∀ Δθ : ℝ, ∫ u : ℝ, mixedPartial ψ u Δθ = φ Δθ)
    (hContρ : Continuous (Function.uncurry ρ))
    (hContF : Continuous (Function.uncurry f))
    (hBoundF : ∃ Cf : ℝ, ∀ x' θ' : ℝ, |f x' θ'| ≤ Cf)
    (hBoundρ : ∃ Mρ : ℝ → ℝ, Integrable Mρ ∧
      ∀ θ' x' : ℝ, |ρ θ' x'| ≤ Mρ θ')
    (hMixNorm : ∃ K : ℝ, ∀ θ' : ℝ, ∫ u : ℝ, |mixedPartial ψ u (θ - θ')| ≤ K) :
    Tendsto
      (fun L : ℝ ↦
        θ - ∫ θ' : ℝ, ∫ x' : ℝ,
          (ρ θ' x' * (f xbar θ - f x' θ')) *
            (L * mixedPartial ψ (L * (xbar - x')) (θ - θ')))
      atTop
      (𝓝 (ghdEffectiveVelocityOperator φ (fun θ' ↦ ρ θ' xbar) (fun θ' ↦ f xbar θ') θ)) := by
  rcases hBoundF with ⟨Cf, hCf⟩
  rcases hBoundρ with ⟨Mρ, hMρInt, hMρ⟩
  rcases hMixNorm with ⟨K, hK⟩
  have hgBound : ∀ θ' : ℝ, ∀ x' : ℝ, |ρ θ' x' * (f xbar θ - f x' θ')| ≤ Mρ θ' * (2 * Cf) := by
    intro θ' x'
    rw [abs_mul]
    have hdiff : |f xbar θ - f x' θ'| ≤ 2 * Cf := by
      have h1 := abs_sub (f xbar θ) (f x' θ')
      linarith [hCf xbar θ, hCf x' θ']
    exact mul_le_mul (hMρ θ' x') hdiff (abs_nonneg _) ((abs_nonneg _).trans (hMρ θ' x'))
  have hinner : ∀ᵐ θ' ∂volume,
      Tendsto (fun L : ℝ ↦ ∫ x' : ℝ, (ρ θ' x' * (f xbar θ - f x' θ')) *
          (L * mixedPartial ψ (L * (xbar - x')) (θ - θ')))
        atTop (𝓝 (ρ θ' xbar * φ (θ - θ') * (f xbar θ - f xbar θ'))) := by
    refine ae_of_all _ fun θ' ↦ ?_
    have hgCont : Continuous (fun x' : ℝ ↦ ρ θ' x' * (f xbar θ - f x' θ')) :=
      (hContρ.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_const.sub (hContF.comp (continuous_id.prodMk continuous_const)))
    have ht := tendsto_rescaled_kernel_integral (xbar := xbar) (hmix (θ - θ'))
      (hshift (θ - θ')) hgCont ⟨Mρ θ' * (2 * Cf), hgBound θ'⟩
    have heq : (ρ θ' xbar * (f xbar θ - f xbar θ')) * φ (θ - θ') =
        ρ θ' xbar * φ (θ - θ') * (f xbar θ - f xbar θ') := by ring
    rwa [heq] at ht
  have houterBound : ∀ᶠ L : ℝ in atTop, ∀ᵐ θ' ∂volume,
      ‖∫ x' : ℝ, (ρ θ' x' * (f xbar θ - f x' θ')) *
          (L * mixedPartial ψ (L * (xbar - x')) (θ - θ'))‖ ≤
        (2 * Cf * K) * Mρ θ' := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    refine ae_of_all _ fun θ' ↦ ?_
    have hkL : Integrable (fun x' : ℝ ↦ L * mixedPartial ψ (L * (xbar - x')) (θ - θ')) := by
      have h1 := (hmix (θ - θ')).comp_sub_left (xbar * L)
      have h2 := (h1.comp_mul_left' hL.ne').const_mul L
      convert h2 using 2
      ring_nf
    have hnormInt : ∫ x' : ℝ, |L * mixedPartial ψ (L * (xbar - x')) (θ - θ')| =
        ∫ u : ℝ, |mixedPartial ψ u (θ - θ')| := by
      have hsub : ∫ x' : ℝ, |L * mixedPartial ψ (L * (xbar - x')) (θ - θ')| =
          ∫ y : ℝ, |L * mixedPartial ψ (L * y) (θ - θ')| := by
        simpa only [sub_sub_cancel] using
          integral_sub_left_eq_self
            (fun y : ℝ ↦ |L * mixedPartial ψ (L * y) (θ - θ')|) volume xbar
      rw [hsub]
      have hmul : ∫ y : ℝ, |L * mixedPartial ψ (L * y) (θ - θ')| =
          L * ∫ y : ℝ, |mixedPartial ψ (L * y) (θ - θ')| := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_pos hL]
      rw [hmul]
      have hcomp := Measure.integral_comp_mul_left
        (fun u : ℝ ↦ |mixedPartial ψ u (θ - θ')|) L
      rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hL)] at hcomp
      have hmul2 := congrArg (fun r : ℝ ↦ L * r) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul2
      exact hmul2
    have hle : ‖∫ x' : ℝ, (ρ θ' x' * (f xbar θ - f x' θ')) *
          (L * mixedPartial ψ (L * (xbar - x')) (θ - θ'))‖ ≤
        ∫ x' : ℝ, (Mρ θ' * (2 * Cf)) * |L * mixedPartial ψ (L * (xbar - x')) (θ - θ')| := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
      · exact ae_of_all _ fun _ ↦ norm_nonneg _
      · exact hkL.abs.const_mul (Mρ θ' * (2 * Cf))
      · refine ae_of_all _ fun x' ↦ ?_
        change ‖(ρ θ' x' * (f xbar θ - f x' θ')) *
            (L * mixedPartial ψ (L * (xbar - x')) (θ - θ'))‖ ≤
          (Mρ θ' * (2 * Cf)) * |L * mixedPartial ψ (L * (xbar - x')) (θ - θ')|
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hgBound θ' x') (abs_nonneg _)
    calc ‖∫ x' : ℝ, (ρ θ' x' * (f xbar θ - f x' θ')) *
            (L * mixedPartial ψ (L * (xbar - x')) (θ - θ'))‖
        ≤ (Mρ θ' * (2 * Cf)) *
            ∫ x' : ℝ, |L * mixedPartial ψ (L * (xbar - x')) (θ - θ')| := by
          simpa only [integral_const_mul] using hle
      _ = (Mρ θ' * (2 * Cf)) * ∫ u : ℝ, |mixedPartial ψ u (θ - θ')| := by rw [hnormInt]
      _ ≤ (Mρ θ' * (2 * Cf)) * K :=
          mul_le_mul_of_nonneg_left (hK θ')
            (mul_nonneg ((abs_nonneg _).trans (hMρ θ' 0))
              (by linarith [abs_nonneg (f xbar θ), hCf xbar θ]))
      _ = (2 * Cf * K) * Mρ θ' := by ring
  have houterMeas : ∀ᶠ L : ℝ in atTop,
      AEStronglyMeasurable
        (fun θ' : ℝ ↦ ∫ x' : ℝ, (ρ θ' x' * (f xbar θ - f x' θ')) *
          (L * mixedPartial ψ (L * (xbar - x')) (θ - θ'))) volume := by
    filter_upwards with L
    have hjoint : Continuous (fun p : ℝ × ℝ ↦
        (ρ p.1 p.2 * (f xbar θ - f p.2 p.1)) *
          (L * mixedPartial ψ (L * (xbar - p.2)) (θ - p.1))) := by
      have hcρ : Continuous (fun p : ℝ × ℝ ↦ ρ p.1 p.2) := hContρ
      have hcf : Continuous (fun p : ℝ × ℝ ↦ f p.2 p.1) := hContF.comp continuous_swap
      have hcm : Continuous (fun p : ℝ × ℝ ↦ mixedPartial ψ (L * (xbar - p.2)) (θ - p.1)) :=
        hContMix.comp ((continuous_const.mul (continuous_const.sub continuous_snd)).prodMk
          (continuous_const.sub continuous_fst))
      exact (hcρ.mul (continuous_const.sub hcf)).mul (continuous_const.mul hcm)
    exact hjoint.aestronglyMeasurable.integral_prod_right'
  have hOuter := tendsto_integral_filter_of_dominated_convergence
    (fun θ' ↦ (2 * Cf * K) * Mρ θ') houterMeas houterBound
    (hMρInt.const_mul (2 * Cf * K)) hinner
  rw [ghdEffectiveVelocityOperator_def]
  exact tendsto_const_nhds.sub hOuter

/-- Metric-change form of the GHD effective velocity operator (`main.tex` line 306):
$(1 + \int \rho(\theta')\varphi(\theta - \theta')\,\mathrm{d}\theta')\, v(\theta) =
\theta + \int \rho(\theta')\varphi(\theta - \theta')\, v(\theta')\,\mathrm{d}\theta'$. -/
theorem ghdEffectiveVelocity_eq_dressed_form {φ ρ v : ℝ → ℝ} {θ : ℝ}
    (h1 : Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ')))
    (h2 : Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * v θ')) :
    v θ = ghdEffectiveVelocityOperator φ ρ v θ ↔
      (1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ')) * v θ =
        θ + ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * v θ' := by
  rw [ghdEffectiveVelocityOperator_def]
  have hsplit : (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * (v θ - v θ')) =
      fun θ' : ℝ ↦ (ρ θ' * φ (θ - θ')) * v θ - ρ θ' * φ (θ - θ') * v θ' := by
    funext θ'
    ring
  rw [hsplit, integral_sub (h1.mul_const (v θ)) h2, integral_mul_const]
  constructor
  · intro hv
    linarith
  · intro hv
    linarith

end MacroscopicScaling

section EffectiveVelocityExistence

/-- Contraction map defining $u(\theta) = v^{\mathrm{eff}}_{[\rho]}(\theta) - \theta$ on
bounded continuous functions $\mathbb{R} \to_b \mathbb{R}$. -/
private noncomputable def ghdVelocityContractMap (φ ρ : ℝ → ℝ)
    (hρCont : Continuous ρ) (hρNonneg : ∀ θ, 0 ≤ ρ θ) (hρInt : Integrable ρ)
    (hφCont : Continuous φ) (hφNonneg : ∀ Δ, 0 ≤ φ Δ)
    {Cφ B : ℝ} (hCφ : ∀ Δ, φ Δ ≤ Cφ) (hB : ∀ Δ, |φ Δ * Δ| ≤ B)
    (u : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ where
  toFun θ :=
    (-(∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) +
      ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ') /
      (1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ'))
  continuous_toFun := by
    have hCφ0 : 0 ≤ Cφ := (hφNonneg 0).trans (hCφ 0)
    have h1 : Continuous (fun θ : ℝ ↦ ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) := by
      refine continuous_of_dominated
        (F := fun θ θ' ↦ ρ θ' * φ (θ - θ') * (θ - θ')) (bound := fun θ' ↦ B * ρ θ')
        ?_ ?_ ?_ ?_
      · intro θ
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · intro θ
        refine ae_of_all _ fun θ' ↦ ?_
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hρNonneg θ'), mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB (θ - θ')) (hρNonneg θ')
      · exact hρInt.const_mul B
      · refine ae_of_all _ fun θ' ↦ ?_
        exact ((hφCont.comp (continuous_id.sub continuous_const)).const_mul (ρ θ')).mul
          (continuous_id.sub continuous_const)
    have h2 : Continuous (fun θ : ℝ ↦ ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ') := by
      refine continuous_of_dominated
        (F := fun θ θ' ↦ ρ θ' * φ (θ - θ') * u θ') (bound := fun θ' ↦ (Cφ * ‖u‖) * ρ θ')
        ?_ ?_ ?_ ?_
      · intro θ
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · intro θ
        refine ae_of_all _ fun θ' ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρNonneg θ'),
          abs_of_nonneg (hφNonneg (θ - θ'))]
        have hu := u.norm_coe_le_norm θ'
        rw [Real.norm_eq_abs] at hu
        calc ρ θ' * φ (θ - θ') * |u θ'| ≤ ρ θ' * Cφ * ‖u‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hCφ (θ - θ')) (hρNonneg θ')) hu
                (abs_nonneg _) (mul_nonneg (hρNonneg θ') hCφ0)
          _ = (Cφ * ‖u‖) * ρ θ' := by ring
      · exact hρInt.const_mul (Cφ * ‖u‖)
      · refine ae_of_all _ fun θ' ↦ ?_
        exact ((hφCont.comp (continuous_id.sub continuous_const)).const_mul (ρ θ')).mul_const
          (u θ')
    have h3 : Continuous (fun θ : ℝ ↦ ∫ θ' : ℝ, ρ θ' * φ (θ - θ')) := by
      refine continuous_of_dominated
        (F := fun θ θ' ↦ ρ θ' * φ (θ - θ')) (bound := fun θ' ↦ Cφ * ρ θ') ?_ ?_ ?_ ?_
      · intro θ
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · intro θ
        refine ae_of_all _ fun θ' ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρNonneg θ'),
          abs_of_nonneg (hφNonneg (θ - θ')), mul_comm Cφ]
        exact mul_le_mul_of_nonneg_left (hCφ (θ - θ')) (hρNonneg θ')
      · exact hρInt.const_mul Cφ
      · refine ae_of_all _ fun θ' ↦ ?_
        exact (hφCont.comp (continuous_id.sub continuous_const)).const_mul (ρ θ')
    refine (h1.neg.add h2).div (continuous_const.add h3) fun θ ↦ ?_
    have hintNonneg : 0 ≤ ∫ θ' : ℝ, ρ θ' * φ (θ - θ') :=
      integral_nonneg fun θ' ↦ mul_nonneg (hρNonneg θ') (hφNonneg (θ - θ'))
    linarith
  map_bounded' := by
    have hCφ0 : 0 ≤ Cφ := (hφNonneg 0).trans (hCφ 0)
    let Mρ := ∫ θ' : ℝ, ρ θ'
    refine ⟨2 * ((B + Cφ * ‖u‖) * Mρ), fun x y ↦ ?_⟩
    have hpt : ∀ θ : ℝ,
        |( -(∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) +
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ') /
          (1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ'))| ≤ (B + Cφ * ‖u‖) * Mρ := by
      intro θ
      have hintNonneg : 0 ≤ ∫ θ' : ℝ, ρ θ' * φ (θ - θ') :=
        integral_nonneg fun θ' ↦ mul_nonneg (hρNonneg θ') (hφNonneg (θ - θ'))
      have hden : 1 ≤ 1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ') := by linarith
      rw [abs_div, abs_of_pos (show 0 < 1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ') by linarith)]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      have hI1 : |∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')| ≤ B * Mρ := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint : Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * (θ - θ')) := by
          refine Integrable.mono' (hρInt.const_mul B)
            (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun θ' ↦ ?_)
          rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hρNonneg θ'), mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB (θ - θ')) (hρNonneg θ')
        have hdom : ∫ θ' : ℝ, ‖ρ θ' * φ (θ - θ') * (θ - θ')‖ ≤ ∫ θ' : ℝ, B * ρ θ' := by
          refine integral_mono hint.norm (hρInt.const_mul B) fun θ' ↦ ?_
          rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hρNonneg θ'), mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB (θ - θ')) (hρNonneg θ')
        simpa only [integral_const_mul] using hdom
      have hI2 : |∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ'| ≤ Cφ * ‖u‖ * Mρ := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint : Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * u θ') := by
          refine Integrable.mono' (hρInt.const_mul (Cφ * ‖u‖))
            (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun θ' ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρNonneg θ'),
            abs_of_nonneg (hφNonneg (θ - θ'))]
          have hu := u.norm_coe_le_norm θ'
          rw [Real.norm_eq_abs] at hu
          calc ρ θ' * φ (θ - θ') * |u θ'| ≤ ρ θ' * Cφ * ‖u‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hCφ (θ - θ')) (hρNonneg θ')) hu
                  (abs_nonneg _) (mul_nonneg (hρNonneg θ') hCφ0)
            _ = (Cφ * ‖u‖) * ρ θ' := by ring
        have hdom : ∫ θ' : ℝ, ‖ρ θ' * φ (θ - θ') * u θ'‖ ≤ ∫ θ' : ℝ, (Cφ * ‖u‖) * ρ θ' := by
          refine integral_mono hint.norm (hρInt.const_mul (Cφ * ‖u‖)) fun θ' ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρNonneg θ'),
            abs_of_nonneg (hφNonneg (θ - θ'))]
          have hu := u.norm_coe_le_norm θ'
          rw [Real.norm_eq_abs] at hu
          calc ρ θ' * φ (θ - θ') * |u θ'| ≤ ρ θ' * Cφ * ‖u‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hCφ (θ - θ')) (hρNonneg θ')) hu
                  (abs_nonneg _) (mul_nonneg (hρNonneg θ') hCφ0)
            _ = (Cφ * ‖u‖) * ρ θ' := by ring
        simpa only [integral_const_mul] using hdom
      calc |-(∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) +
              ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ'|
          ≤ |-(∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ'))| +
              |∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ'| := abs_add_le _ _
        _ = |∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')| +
              |∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ'| := by rw [abs_neg]
        _ ≤ B * Mρ + Cφ * ‖u‖ * Mρ := add_le_add hI1 hI2
        _ = (B + Cφ * ‖u‖) * Mρ := by ring
    exact (Real.dist_eq _ _ ▸ abs_sub _ _).trans (by linarith [hpt x, hpt y])

/-- Existence and uniqueness of the GHD effective velocity (`main.tex` Eq. on lines 295–300):
for any nonnegative integrable continuous density $\rho$ and nonnegative bounded continuous
scattering shift $\varphi$ with bounded $|\varphi(\Delta)\Delta|$, there is a unique solution $v$
to `IsGHDEffectiveVelocity φ ρ v` with bounded continuous drift $v(\theta) - \theta$. -/
theorem existsUnique_ghdEffectiveVelocity (φ ρ : ℝ → ℝ)
    (hρCont : Continuous ρ) (hρNonneg : ∀ θ, 0 ≤ ρ θ) (hρInt : Integrable ρ)
    (hφCont : Continuous φ) (hφNonneg : ∀ Δ, 0 ≤ φ Δ)
    {Cφ B : ℝ} (hCφ : ∀ Δ, φ Δ ≤ Cφ) (hB : ∀ Δ, |φ Δ * Δ| ≤ B) :
    ∃! u : ℝ →ᵇ ℝ, IsGHDEffectiveVelocity φ ρ (fun θ ↦ θ + u θ) := by
  have hCφ0 : 0 ≤ Cφ := (hφNonneg 0).trans (hCφ 0)
  let M : ℝ := Cφ * ∫ θ' : ℝ, ρ θ'
  have hM0 : 0 ≤ M := mul_nonneg hCφ0 (integral_nonneg hρNonneg)
  let Knn : NNReal := ⟨M / (1 + M), div_nonneg hM0 (by linarith)⟩
  have hKlt : Knn < 1 := by
    change M / (1 + M) < 1
    rw [div_lt_one (by linarith)]
    linarith
  let T : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) :=
    ghdVelocityContractMap φ ρ hρCont hρNonneg hρInt hφCont hφNonneg hCφ hB
  have hint1 : ∀ θ : ℝ, Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ')) := by
    intro θ
    refine Integrable.mono' (hρInt.const_mul Cφ)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun θ' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρNonneg θ'),
      abs_of_nonneg (hφNonneg (θ - θ')), mul_comm Cφ]
    exact mul_le_mul_of_nonneg_left (hCφ (θ - θ')) (hρNonneg θ')
  have hintL : ∀ θ : ℝ, Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * (θ - θ')) := by
    intro θ
    refine Integrable.mono' (hρInt.const_mul B)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun θ' ↦ ?_)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hρNonneg θ'), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (θ - θ')) (hρNonneg θ')
  have hintu : ∀ (u : ℝ →ᵇ ℝ) (θ : ℝ), Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * u θ') := by
    intro u θ
    refine Integrable.mono' (hρInt.const_mul (Cφ * ‖u‖))
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun θ' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρNonneg θ'),
      abs_of_nonneg (hφNonneg (θ - θ'))]
    have hu := u.norm_coe_le_norm θ'
    rw [Real.norm_eq_abs] at hu
    calc ρ θ' * φ (θ - θ') * |u θ'| ≤ ρ θ' * Cφ * ‖u‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hCφ (θ - θ')) (hρNonneg θ')) hu
            (abs_nonneg _) (mul_nonneg (hρNonneg θ') hCφ0)
      _ = (Cφ * ‖u‖) * ρ θ' := by ring
  have hLip : ContractingWith Knn T := by
    refine ⟨hKlt, fun u₁ u₂ ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg Knn)
      dist_nonneg)).2 fun θ ↦ ?_
    let S := ∫ θ' : ℝ, ρ θ' * φ (θ - θ')
    have hS0 : 0 ≤ S := integral_nonneg fun θ' ↦ mul_nonneg (hρNonneg θ') (hφNonneg (θ - θ'))
    have hSM : S ≤ M := by
      have hdom : ∫ θ' : ℝ, ρ θ' * φ (θ - θ') ≤ ∫ θ' : ℝ, Cφ * ρ θ' := by
        refine integral_mono (hint1 θ) (hρInt.const_mul Cφ) fun θ' ↦ ?_
        rw [mul_comm Cφ]
        exact mul_le_mul_of_nonneg_left (hCφ (θ - θ')) (hρNonneg θ')
      simpa only [integral_const_mul] using hdom
    have hsub : (T u₁) θ - (T u₂) θ =
        (∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (u₁ θ' - u₂ θ')) / (1 + S) := by
      change ((-(∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) +
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u₁ θ') / (1 + S)) -
          ((-(∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) +
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u₂ θ') / (1 + S)) =
        (∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (u₁ θ' - u₂ θ')) / (1 + S)
      have hIsub : (∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u₁ θ') -
          (∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u₂ θ') =
          ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (u₁ θ' - u₂ θ') := by
        rw [← integral_sub (hintu u₁ θ) (hintu u₂ θ)]
        refine integral_congr_ae (ae_of_all _ fun θ' ↦ ?_)
        dsimp only [Pi.sub_apply]
        ring
      rw [← sub_div, ← hIsub]
      congr 1
      ring
    rw [Real.dist_eq, hsub, abs_div, abs_of_pos (show 0 < 1 + S by linarith)]
    have hdiffEq : (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * (u₁ θ' - u₂ θ')) =
        (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * u₁ θ') -
          (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * u₂ θ') := by
      funext θ'
      dsimp only [Pi.sub_apply]
      ring
    have hintDiff : Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * (u₁ θ' - u₂ θ')) := by
      rw [hdiffEq]
      exact (hintu u₁ θ).sub (hintu u₂ θ)
    have hnum : |∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (u₁ θ' - u₂ θ')| ≤ S * dist u₁ u₂ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : ∫ θ' : ℝ, ‖ρ θ' * φ (θ - θ') * (u₁ θ' - u₂ θ')‖ ≤
          ∫ θ' : ℝ, (ρ θ' * φ (θ - θ')) * dist u₁ u₂ := by
        refine integral_mono hintDiff.norm ((hint1 θ).mul_const (dist u₁ u₂)) fun θ' ↦ ?_
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (hρNonneg θ') (hφNonneg (θ - θ')))]
        have hdu : |u₁ θ' - u₂ θ'| ≤ dist u₁ u₂ := by
          rw [← Real.dist_eq]
          exact BoundedContinuousFunction.dist_coe_le_dist θ'
        exact mul_le_mul_of_nonneg_left hdu (mul_nonneg (hρNonneg θ') (hφNonneg (θ - θ')))
      simpa only [integral_mul_const] using hdom
    have hfrac : S / (1 + S) ≤ M / (1 + M) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc |∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (u₁ θ' - u₂ θ')| / (1 + S)
        ≤ (S * dist u₁ u₂) / (1 + S) := div_le_div_of_nonneg_right hnum (by linarith)
      _ = (S / (1 + S)) * dist u₁ u₂ := by ring
      _ ≤ (M / (1 + M)) * dist u₁ u₂ := mul_le_mul_of_nonneg_right hfrac dist_nonneg
  have hequiv : ∀ u : ℝ →ᵇ ℝ,
      IsGHDEffectiveVelocity φ ρ (fun θ ↦ θ + u θ) ↔ T u = u := by
    intro u
    rw [isGHDEffectiveVelocity_iff]
    constructor
    · intro h
      ext θ
      have hθ := h θ
      have hintV : Integrable (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * (θ' + u θ')) := by
        have hfn : (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * (θ' + u θ')) =
            fun θ' : ℝ ↦ (ρ θ' * φ (θ - θ') * θ - ρ θ' * φ (θ - θ') * (θ - θ')) +
              ρ θ' * φ (θ - θ') * u θ' := by
          funext θ'
          ring
        rw [hfn]
        exact (((hint1 θ).mul_const θ).sub (hintL θ)).add (hintu u θ)
      have hd := (ghdEffectiveVelocity_eq_dressed_form (hint1 θ) hintV).mp hθ
      have hintSplit : ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ' + u θ') =
          θ * (∫ θ' : ℝ, ρ θ' * φ (θ - θ')) -
            (∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) +
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ' := by
        have hfn : (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * (θ' + u θ')) =
            fun θ' : ℝ ↦
              (ρ θ' * φ (θ - θ') * θ - ρ θ' * φ (θ - θ') * (θ - θ')) +
                ρ θ' * φ (θ - θ') * u θ' := by
          funext θ'
          ring
        have hadd := integral_add (((hint1 θ).mul_const θ).sub (hintL θ)) (hintu u θ)
        have hsub := integral_sub ((hint1 θ).mul_const θ) (hintL θ)
        dsimp only [Pi.sub_apply] at hadd
        change ∫ θ' : ℝ, ((ρ θ' * φ (θ - θ') * θ - ρ θ' * φ (θ - θ') * (θ - θ')) +
            ρ θ' * φ (θ - θ') * u θ') =
          (∫ θ' : ℝ, (ρ θ' * φ (θ - θ') * θ - ρ θ' * φ (θ - θ') * (θ - θ'))) +
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ' at hadd
        change ∫ θ' : ℝ, (ρ θ' * φ (θ - θ') * θ - ρ θ' * φ (θ - θ') * (θ - θ')) = _ at hsub
        rw [hfn, hadd, hsub, integral_mul_const]
        ring
      rw [hintSplit] at hd
      have hden : 0 < 1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ') := by
        linarith [integral_nonneg (μ := volume) fun θ' ↦
          mul_nonneg (hρNonneg θ') (hφNonneg (θ - θ'))]
      change (-(∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) +
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ') /
          (1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ')) = u θ
      rw [div_eq_iff hden.ne']
      linarith
    · intro hFix θ
      have hθ := congrArg (fun f : ℝ →ᵇ ℝ ↦ f θ) hFix
      change (-(∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) +
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ') /
          (1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ')) = u θ at hθ
      have hden : 0 < 1 + ∫ θ' : ℝ, ρ θ' * φ (θ - θ') := by
        linarith [integral_nonneg (μ := volume) fun θ' ↦
          mul_nonneg (hρNonneg θ') (hφNonneg (θ - θ'))]
      rw [div_eq_iff hden.ne'] at hθ
      rw [ghdEffectiveVelocityOperator_def]
      have hintSub : ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * ((θ + u θ) - (θ' + u θ')) =
          (∫ θ' : ℝ, ρ θ' * φ (θ - θ')) * u θ +
            (∫ θ' : ℝ, ρ θ' * φ (θ - θ') * (θ - θ')) -
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ' := by
        have hfn : (fun θ' : ℝ ↦ ρ θ' * φ (θ - θ') * ((θ + u θ) - (θ' + u θ'))) =
            fun θ' : ℝ ↦
              (ρ θ' * φ (θ - θ') * u θ + ρ θ' * φ (θ - θ') * (θ - θ')) -
                ρ θ' * φ (θ - θ') * u θ' := by
          funext θ'
          ring
        have hsub := integral_sub (((hint1 θ).mul_const (u θ)).add (hintL θ)) (hintu u θ)
        have hadd := integral_add ((hint1 θ).mul_const (u θ)) (hintL θ)
        dsimp only [Pi.add_apply] at hsub
        change ∫ θ' : ℝ, ((ρ θ' * φ (θ - θ') * u θ + ρ θ' * φ (θ - θ') * (θ - θ')) -
            ρ θ' * φ (θ - θ') * u θ') =
          (∫ θ' : ℝ, (ρ θ' * φ (θ - θ') * u θ + ρ θ' * φ (θ - θ') * (θ - θ'))) -
            ∫ θ' : ℝ, ρ θ' * φ (θ - θ') * u θ' at hsub
        change ∫ θ' : ℝ, (ρ θ' * φ (θ - θ') * u θ + ρ θ' * φ (θ - θ') * (θ - θ')) = _ at hadd
        rw [hfn, hsub, hadd, integral_mul_const]
      rw [hintSub]
      linarith
  obtain ⟨uStar, huFix, _, _⟩ := hLip.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨uStar, (hequiv uStar).mpr huFix, fun u hu ↦ ?_⟩
  exact (hLip.fixedPoint_unique ((hequiv u).mp hu)).trans (hLip.fixedPoint_unique huFix).symm

/-- Parity symmetry: when both $\rho$ and $\varphi$ are even, the unique effective velocity is
odd: $v^{\mathrm{eff}}(-\theta) = -v^{\mathrm{eff}}(\theta)$. -/
theorem ghdEffectiveVelocity_odd_of_even {φ ρ : ℝ → ℝ} {u : ℝ →ᵇ ℝ}
    (hUnique : ∀ u' : ℝ →ᵇ ℝ,
      IsGHDEffectiveVelocity φ ρ (fun θ ↦ θ + u' θ) → u' = u)
    (hρEven : ∀ θ, ρ (-θ) = ρ θ) (hφEven : ∀ Δ, φ (-Δ) = φ Δ)
    (hu : IsGHDEffectiveVelocity φ ρ (fun θ ↦ θ + u θ)) (θ : ℝ) :
    (-θ + u (-θ)) = -(θ + u θ) := by
  let uNeg : ℝ →ᵇ ℝ :=
    { toFun := fun x ↦ -u (-x)
      continuous_toFun := u.continuous.comp continuous_neg |>.neg
      map_bounded' := ⟨2 * ‖u‖, fun x y ↦ by
        have hx := u.norm_coe_le_norm (-x)
        have hy := u.norm_coe_le_norm (-y)
        rw [Real.norm_eq_abs] at hx hy
        rw [Real.dist_eq]
        calc |-u (-x) - -u (-y)| = |u (-y) - u (-x)| := by rw [neg_sub_neg]
          _ ≤ |u (-y)| + |u (-x)| := abs_sub _ _
          _ ≤ ‖u‖ + ‖u‖ := add_le_add hy hx
          _ = 2 * ‖u‖ := by ring⟩ }
  have huNeg : IsGHDEffectiveVelocity φ ρ (fun x ↦ x + uNeg x) := by
    intro x
    have hx := hu (-x)
    rw [ghdEffectiveVelocityOperator_def] at hx ⊢
    have hch : (∫ θ' : ℝ, ρ θ' * φ (x - θ') * ((x + uNeg x) - (θ' + uNeg θ'))) =
        -∫ θ' : ℝ, ρ θ' * φ (-x - θ') * ((-x + u (-x)) - (θ' + u θ')) := by
      have href := integral_neg_eq_self
        (fun θ' : ℝ ↦ ρ θ' * φ (x - θ') * ((x + uNeg x) - (θ' + uNeg θ'))) volume
      rw [← href, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun θ' ↦ ?_)
      dsimp only
      have harg : x - -θ' = -(-x - θ') := by ring
      rw [harg, hφEven (-x - θ'), hρEven θ']
      change ρ θ' * φ (-x - θ') * (x - u (-x) - (-θ' - u (- -θ'))) =
        -(ρ θ' * φ (-x - θ') * (-x + u (-x) - (θ' + u θ')))
      rw [neg_neg]
      ring
    rw [hch]
    change x - u (-x) = x - -(∫ θ' : ℝ, ρ θ' * φ (-x - θ') * (-x + u (-x) - (θ' + u θ')))
    linarith
  have heq := hUnique uNeg huNeg
  have hpt := congrArg (fun f : ℝ →ᵇ ℝ ↦ f θ) heq
  change -u (-θ) = u θ at hpt
  linarith

end EffectiveVelocityExistence

section GHDContinuityAndExample

/-- Non-interacting GHD baseline (`\label{fig:GHD}` dashed curves): for $\varphi = 0$, the unique
effective velocity is $v^{\mathrm{eff}}(\theta) = \theta$. -/
theorem isGHDEffectiveVelocity_zero_iff (ρ v : ℝ → ℝ) :
    IsGHDEffectiveVelocity (fun _ ↦ 0) ρ v ↔ ∀ θ : ℝ, v θ = θ := by
  simp [isGHDEffectiveVelocity_iff, ghdEffectiveVelocityOperator_def]

/-- Free transport $\rho_{\mathrm{p}}(\theta, \bar{x}, \bar{t}) = \rho_0(\theta,
\bar{x} - \theta \bar{t})$ satisfies `IsGHDSolution` for the free velocity
$v^{\mathrm{eff}}_{[\rho]}(\theta) = \theta$. -/
theorem isGHDSolution_freeTransport {ρ₀ : ℝ → ℝ → ℝ}
    (hDiff : ∀ θ u : ℝ, DifferentiableAt ℝ (ρ₀ θ) u) :
    IsGHDSolution (fun _ θ ↦ θ) (fun θ xbar tbar ↦ ρ₀ θ (xbar - θ * tbar)) := by
  rw [isGHDSolution_iff]
  intro θ xbar tbar
  have ht : HasDerivAt (fun s : ℝ ↦ ρ₀ θ (xbar - θ * s))
      (deriv (ρ₀ θ) (xbar - θ * tbar) * (-θ)) tbar := by
    have hlin : HasDerivAt (fun s : ℝ ↦ xbar - θ * s) (-θ) tbar := by
      simpa using ((hasDerivAt_id tbar).const_mul θ).const_sub xbar
    exact (hDiff θ (xbar - θ * tbar)).hasDerivAt.comp tbar hlin
  have hx : HasDerivAt (fun y : ℝ ↦ θ * ρ₀ θ (y - θ * tbar))
      (θ * deriv (ρ₀ θ) (xbar - θ * tbar)) xbar := by
    have hlin : HasDerivAt (fun y : ℝ ↦ y - θ * tbar) 1 xbar := by
      simpa using (hasDerivAt_id xbar).sub_const (θ * tbar)
    have hcomp := (hDiff θ (xbar - θ * tbar)).hasDerivAt.comp xbar hlin
    have hmul := hcomp.const_mul θ
    simpa only [Function.comp_def, mul_one] using hmul
  rw [ht.deriv, hx.deriv]
  ring

/-- Global mass/charge conservation along an Euler-scale GHD solution when the spatial flux
vanishes at spatial infinity. -/
theorem ghdSolution_totalDensity_conserved {vEff : (ℝ → ℝ) → ℝ → ℝ}
    {ρp : ℝ → ℝ → ℝ → ℝ} (hGHD : IsGHDSolution vEff ρp) (θ tbar : ℝ)
    (hDerInt : HasDerivAt (fun t : ℝ ↦ ∫ xbar : ℝ, ρp θ xbar t)
      (∫ xbar : ℝ, deriv (fun s ↦ ρp θ xbar s) tbar) tbar)
    (hFluxDeriv : ∀ xbar : ℝ,
      HasDerivAt (fun y : ℝ ↦ vEff (fun θ' ↦ ρp θ' y tbar) θ * ρp θ y tbar)
        (deriv (fun y : ℝ ↦ vEff (fun θ' ↦ ρp θ' y tbar) θ * ρp θ y tbar) xbar) xbar)
    (hFluxInt : Integrable
      (fun xbar : ℝ ↦ deriv (fun y : ℝ ↦ vEff (fun θ' ↦ ρp θ' y tbar) θ * ρp θ y tbar) xbar))
    (hFluxTop : Tendsto (fun xbar : ℝ ↦ vEff (fun θ' ↦ ρp θ' xbar tbar) θ * ρp θ xbar tbar)
      atTop (𝓝 0))
    (hFluxBot : Tendsto (fun xbar : ℝ ↦ vEff (fun θ' ↦ ρp θ' xbar tbar) θ * ρp θ xbar tbar)
      atBot (𝓝 0)) :
    deriv (fun t : ℝ ↦ ∫ xbar : ℝ, ρp θ xbar t) tbar = 0 := by
  have hfluxZero :
      ∫ xbar : ℝ, deriv (fun y : ℝ ↦ vEff (fun θ' ↦ ρp θ' y tbar) θ * ρp θ y tbar) xbar = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto (fun xbar ↦ hFluxDeriv xbar)
      hFluxInt hFluxBot hFluxTop
    simpa only [sub_zero] using h
  have hpt : (fun xbar : ℝ ↦ deriv (fun s ↦ ρp θ xbar s) tbar) =
      fun xbar : ℝ ↦ -deriv (fun y : ℝ ↦ vEff (fun θ' ↦ ρp θ' y tbar) θ * ρp θ y tbar) xbar := by
    funext xbar
    have h := (isGHDSolution_iff.mp hGHD) θ xbar tbar
    linarith
  rw [hDerInt.deriv, hpt, integral_neg, hfluxZero, neg_zero]

/-- Double-Gaussian initial rapidity-space density from `\label{fig:GHD}` (`main.tex` line 313):
$\rho_{\mathrm{p}}(\theta, x, 0) = \frac{25}{2\pi} e^{-x^2 / 2}
(e^{-25(\theta - 1)^2 / 2} + e^{-25(\theta + 1)^2 / 2})$. -/
@[expose] noncomputable def doubleGaussInitial (θ x : ℝ) : ℝ :=
  (25 / (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) *
    (Real.exp (-25 * (θ - 1) ^ 2 / 2) + Real.exp (-25 * (θ + 1) ^ 2 / 2))

lemma doubleGaussInitial_def (θ x : ℝ) :
    doubleGaussInitial θ x =
      (25 / (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) *
        (Real.exp (-25 * (θ - 1) ^ 2 / 2) + Real.exp (-25 * (θ + 1) ^ 2 / 2)) :=
  rfl

lemma doubleGaussInitial_nonneg (θ x : ℝ) : 0 ≤ doubleGaussInitial θ x := by
  rw [doubleGaussInitial_def]
  positivity

lemma doubleGaussInitial_even_theta (θ x : ℝ) :
    doubleGaussInitial (-θ) x = doubleGaussInitial θ x := by
  rw [doubleGaussInitial_def, doubleGaussInitial_def]
  have h1 : (-θ - 1) ^ 2 = (θ + 1) ^ 2 := by ring
  have h2 : (-θ + 1) ^ 2 = (θ - 1) ^ 2 := by ring
  rw [h1, h2, add_comm (Real.exp (-25 * (θ + 1) ^ 2 / 2))]

lemma continuous_doubleGaussInitial (x : ℝ) :
    Continuous (fun θ : ℝ ↦ doubleGaussInitial θ x) := by
  simp_rw [doubleGaussInitial_def]
  fun_prop

lemma integrable_doubleGaussInitial_theta (x : ℝ) :
    Integrable (fun θ : ℝ ↦ doubleGaussInitial θ x) := by
  have hb : (0 : ℝ) < 25 / 2 := by norm_num
  have hg : Integrable (fun u : ℝ ↦ Real.exp (-(25 / 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hg1 : Integrable (fun θ : ℝ ↦ Real.exp (-25 * (θ - 1) ^ 2 / 2)) := by
    have hcomp := hg.comp_sub_right (1 : ℝ)
    convert hcomp using 2
    ring_nf
  have hg2 : Integrable (fun θ : ℝ ↦ Real.exp (-25 * (θ + 1) ^ 2 / 2)) := by
    have hcomp := hg.comp_add_right (1 : ℝ)
    convert hcomp using 2
    ring_nf
  have hsum : Integrable (fun θ : ℝ ↦
      (25 / (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) *
        (Real.exp (-25 * (θ - 1) ^ 2 / 2) + Real.exp (-25 * (θ + 1) ^ 2 / 2))) :=
    (hg1.add hg2).const_mul ((25 / (2 * Real.pi)) * Real.exp (-x ^ 2 / 2))
  simpa only [doubleGaussInitial_def] using hsum

/-- Exact spatial density $\bar{\rho}_0(x) = \int \mathrm{d}\theta\,\rho_{\mathrm{p}}(\theta, x, 0)
= \frac{10}{\sqrt{2\pi}} e^{-x^2 / 2}$ (`main.tex` / `fig:GHD`). -/
theorem integral_doubleGaussInitial_theta (x : ℝ) :
    ∫ θ : ℝ, doubleGaussInitial θ x =
      (10 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) := by
  have hb : (0 : ℝ) < 25 / 2 := by norm_num
  have hg : Integrable (fun u : ℝ ↦ Real.exp (-(25 / 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hg1 : Integrable (fun θ : ℝ ↦ Real.exp (-25 * (θ - 1) ^ 2 / 2)) := by
    convert hg.comp_sub_right (1 : ℝ) using 2
    ring_nf
  have hg2 : Integrable (fun θ : ℝ ↦ Real.exp (-25 * (θ + 1) ^ 2 / 2)) := by
    convert hg.comp_add_right (1 : ℝ) using 2
    ring_nf
  have hval : ∫ u : ℝ, Real.exp (-(25 / 2) * u ^ 2) = Real.sqrt (2 * Real.pi) / 5 := by
    rw [integral_gaussian (25 / 2)]
    have hdiv : Real.pi / (25 / 2) = (2 * Real.pi) / 5 ^ 2 := by ring
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  have hi1 : ∫ θ : ℝ, Real.exp (-25 * (θ - 1) ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 5 := by
    have heq : (fun θ : ℝ ↦ Real.exp (-25 * (θ - 1) ^ 2 / 2)) =
        fun θ : ℝ ↦ Real.exp (-(25 / 2) * (θ - 1) ^ 2) := by
      funext θ
      ring_nf
    rw [heq, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(25 / 2) * u ^ 2)) 1, hval]
  have hi2 : ∫ θ : ℝ, Real.exp (-25 * (θ + 1) ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 5 := by
    have heq : (fun θ : ℝ ↦ Real.exp (-25 * (θ + 1) ^ 2 / 2)) =
        fun θ : ℝ ↦ Real.exp (-(25 / 2) * (θ + 1) ^ 2) := by
      funext θ
      ring_nf
    rw [heq, integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(25 / 2) * u ^ 2)) 1, hval]
  simp_rw [doubleGaussInitial_def]
  rw [integral_const_mul, integral_add hg1 hg2, hi1, hi2]
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hsqNe : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpiPos.ne', hsqNe]
  nlinarith [hsq]

/-- Classical realization of an over-occupied initial state (`main.tex` line 317): for the
Lieb–Liniger scattering shift with coupling $c \ge 1$, the occupation ratio $n(1, 0) =
2\pi \rho_{\mathrm{p}}(1, 0) / (1 + \int \varphi_{\mathrm{LL}}(1 - \theta')
\rho_{\mathrm{p}}(\theta', 0)\,\mathrm{d}\theta')$ strictly exceeds the quantum fermionic bound
$1$. -/
theorem doubleGaussInitial_occupation_gt_one {c : ℝ} (hc : 1 ≤ c) :
    1 < (2 * Real.pi * doubleGaussInitial 1 0) /
      (1 + ∫ θ' : ℝ, liebLinigerShift c (1 - θ') * doubleGaussInitial θ' 0) := by
  have hcPos : 0 < c := by linarith
  have hφBound : ∀ Δ : ℝ, liebLinigerShift c Δ ≤ 2 := by
    intro Δ
    rw [liebLinigerShift_apply, div_le_iff₀ (by positivity)]
    have hc1 : c ≤ c ^ 2 := by nlinarith
    have hΔ2 : 0 ≤ Δ ^ 2 := sq_nonneg Δ
    nlinarith
  have hφNonneg : ∀ Δ : ℝ, 0 ≤ liebLinigerShift c Δ := by
    intro Δ
    rw [liebLinigerShift_apply]
    positivity
  have hInt0 : ∫ θ' : ℝ, doubleGaussInitial θ' 0 = 10 / Real.sqrt (2 * Real.pi) := by
    simpa using integral_doubleGaussInitial_theta 0
  have hIntBound :
      ∫ θ' : ℝ, liebLinigerShift c (1 - θ') * doubleGaussInitial θ' 0 ≤
        2 * (10 / Real.sqrt (2 * Real.pi)) := by
    have hmono :
        ∫ θ' : ℝ, liebLinigerShift c (1 - θ') * doubleGaussInitial θ' 0 ≤
          ∫ θ' : ℝ, 2 * doubleGaussInitial θ' 0 := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun θ' ↦ mul_nonneg (hφNonneg (1 - θ')) (doubleGaussInitial_nonneg θ' 0))
        ((integrable_doubleGaussInitial_theta 0).const_mul 2)
        (ae_of_all _ fun θ' ↦ ?_)
      exact mul_le_mul_of_nonneg_right (hφBound (1 - θ')) (doubleGaussInitial_nonneg θ' 0)
    simpa [integral_const_mul, hInt0] using hmono
  have hsqrtGt2 : 2 < Real.sqrt (2 * Real.pi) := by
    conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    linarith [Real.pi_gt_three]
  have hIntLt10 : ∫ θ' : ℝ, liebLinigerShift c (1 - θ') * doubleGaussInitial θ' 0 < 10 := by
    have hdiv : 10 / Real.sqrt (2 * Real.pi) < 5 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hdenPos : 0 < 1 + ∫ θ' : ℝ, liebLinigerShift c (1 - θ') * doubleGaussInitial θ' 0 := by
    have h0 : 0 ≤ ∫ θ' : ℝ, liebLinigerShift c (1 - θ') * doubleGaussInitial θ' 0 :=
      integral_nonneg fun θ' ↦ mul_nonneg (hφNonneg _) (doubleGaussInitial_nonneg θ' 0)
    linarith
  have hnumGt25 : 25 < 2 * Real.pi * doubleGaussInitial 1 0 := by
    rw [doubleGaussInitial_def]
    have hexp0 : Real.exp (-(0 : ℝ) ^ 2 / 2) = 1 := by simp
    have hexp1 : Real.exp (-25 * (1 - 1 : ℝ) ^ 2 / 2) = 1 := by simp
    rw [hexp0, hexp1]
    have hpos : 0 < Real.exp (-25 * (1 + 1 : ℝ) ^ 2 / 2) := Real.exp_pos _
    have hpiNe : Real.pi ≠ 0 := Real.pi_ne_zero
    calc (25 : ℝ) < 25 * (1 + Real.exp (-25 * (1 + 1 : ℝ) ^ 2 / 2)) := by linarith
      _ = 2 * Real.pi *
            ((25 / (2 * Real.pi)) * 1 * (1 + Real.exp (-25 * (1 + 1 : ℝ) ^ 2 / 2))) := by
          field_simp [hpiNe]
  rw [lt_div_iff₀ hdenPos]
  linarith

/-- Non-vacuous GHD existence and uniqueness for the double-Gaussian initial state with
Lieb–Liniger scattering shift. -/
theorem existsUnique_ghdEffectiveVelocity_doubleGauss {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∃! u : ℝ →ᵇ ℝ,
      IsGHDEffectiveVelocity (liebLinigerShift c)
        (fun θ ↦ doubleGaussInitial θ x) (fun θ ↦ θ + u θ) := by
  have hφCont : Continuous (liebLinigerShift c) := by
    have heq : liebLinigerShift c = fun Δ : ℝ ↦ 2 * c / (c ^ 2 + Δ ^ 2) := by
      funext Δ
      exact liebLinigerShift_apply c Δ
    rw [heq]
    exact continuous_const.div (continuous_const.add (continuous_pow 2)) fun Δ ↦ by positivity
  have hφNonneg : ∀ Δ : ℝ, 0 ≤ liebLinigerShift c Δ := fun Δ ↦ by
    rw [liebLinigerShift_apply]
    positivity
  have hCφ : ∀ Δ : ℝ, liebLinigerShift c Δ ≤ 2 / c := fun Δ ↦ by
    rw [liebLinigerShift_apply, div_le_div_iff₀ (by positivity) hc]
    nlinarith [sq_nonneg Δ]
  have hB : ∀ Δ : ℝ, |liebLinigerShift c Δ * Δ| ≤ 1 := fun Δ ↦ by
    rw [liebLinigerShift_apply, abs_mul, abs_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have hsq : 0 ≤ (c - |Δ|) ^ 2 := sq_nonneg _
    have hsq' : c ^ 2 + |Δ| ^ 2 = c ^ 2 + Δ ^ 2 := by rw [sq_abs]
    linarith [show (c - |Δ|) ^ 2 = c ^ 2 + |Δ| ^ 2 - 2 * c * |Δ| by ring]
  exact existsUnique_ghdEffectiveVelocity (liebLinigerShift c)
    (fun θ ↦ doubleGaussInitial θ x) (continuous_doubleGaussInitial x)
    (fun θ ↦ doubleGaussInitial_nonneg θ x) (integrable_doubleGaussInitial_theta x)
    hφCont hφNonneg hCφ hB

end GHDContinuityAndExample

end Papers.arxiv_2311_06369
