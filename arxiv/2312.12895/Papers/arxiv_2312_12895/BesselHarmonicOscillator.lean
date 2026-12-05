module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.BesselFeynmanKac
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bessel Harmonic Oscillator Kernel and Change-of-Index Analysis

Formalization of the radial harmonic oscillator Feynman–Kac kernel (`\eqref{BesselFKHO}`),
change-of-index Radon–Nikodym analysis (`\eqref{BesselFK2}`, Erratum #8), and Dirichlet/odd
gauge conjugation (`\eqref{BesselFK3}`) from Appendix A of Georg Junker, *"On the Path Integral
Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`), under standard Lean axioms.

## Main declarations

* `besselHOKernel`, `besselHOKernel_eq_besselI`, `besselHOKernel_add`, `besselHO_pde`,
  `tendsto_besselFKKernelN_ho`, `besselPathFKExpectation_ho`: radial harmonic oscillator kernel
  (`\eqref{BesselFKHO}`), semigroup property, parabolic PDE, exact discrete-time convergence for all
  `α > -1`, and continuous-path Feynman–Kac identity for all integer dimensions `d ≥ 1`.
* `besselSpeedRatio_mul_pow`, `erratum_bessel_change_of_index_counterexample`,
  `besselDirichletHOKernel_add`, `besselDirichletHO_pde`, `besselGirsanovWeight_eq`: speed-measure
  conversion, Erratum #8 counterexample at `α = -1/2, β = 1/2`, sharp Dirichlet/odd gauge repair
  (`\eqref{BesselFK3}`), and positive-path Radon–Nikodym identity (`\eqref{BesselFK2}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2312_12895

/-! ### 3. Bessel Harmonic Oscillator Kernel and Exact Feynman–Kac Formula (`\eqref{BesselFKHO}`) -/

/-- Radial harmonic oscillator kernel (`\eqref{BesselFKHO}`), defined smoothly on all `x, y : ℝ`
by rescaling `besselTransitionDensity` with `u = sinh (ω τ) / ω`. -/
def besselHOKernel (α ω τ x y : ℝ) : ℝ :=
  if 0 < ω ∧ 0 < τ then
    Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) * (x ^ 2 + y ^ 2)) *
      besselTransitionDensity α (Real.sinh (ω * τ) / ω) x y
  else 0

/-- Definitional unfolding of `besselHOKernel`. -/
theorem besselHOKernel_def (α ω τ x y : ℝ) :
    besselHOKernel α ω τ x y =
      if 0 < ω ∧ 0 < τ then
        Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) * (x ^ 2 + y ^ 2)) *
          besselTransitionDensity α (Real.sinh (ω * τ) / ω) x y
      else 0 := by rfl

/-- Symmetry of `besselHOKernel` in `x` and `y`. -/
theorem besselHOKernel_comm (α ω τ x y : ℝ) :
    besselHOKernel α ω τ x y = besselHOKernel α ω τ y x := by
  simp only [besselHOKernel_def, add_comm (x ^ 2) (y ^ 2), besselTransitionDensity_comm]

/-- Even parity of `besselHOKernel` in `x`. -/
theorem besselHOKernel_neg_left (α ω τ x y : ℝ) :
    besselHOKernel α ω τ (-x) y = besselHOKernel α ω τ x y := by
  simp only [besselHOKernel_def, neg_sq, besselTransitionDensity_neg_left]

/-- Even parity of `besselHOKernel` in `y`. -/
theorem besselHOKernel_neg_right (α ω τ x y : ℝ) :
    besselHOKernel α ω τ x (-y) = besselHOKernel α ω τ x y := by
  simp only [besselHOKernel_def, neg_sq, besselTransitionDensity_neg_right]

/-- Strict positivity of `besselHOKernel` for `-1 < α`, `0 < ω`, `0 < τ`, and all `x, y : ℝ`. -/
theorem besselHOKernel_pos {α ω τ : ℝ} (hα : -1 < α) (hω : 0 < ω) (hτ : 0 < τ) (x y : ℝ) :
    0 < besselHOKernel α ω τ x y := by
  rw [besselHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ⟩ h]
  have hu : 0 < Real.sinh (ω * τ) / ω := div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ)) hω
  exact mul_pos (Real.exp_pos _) (besselTransitionDensity_pos hα hu x y)

/-- Explicit modified-Bessel closed form (`\eqref{BesselFKHO}`) for `0 < ω, τ, x, y`. -/
theorem besselHOKernel_eq_besselI (α : ℝ) {ω τ x y : ℝ} (hω : 0 < ω) (hτ : 0 < τ)
    (hx : 0 < x) (hy : 0 < y) :
    besselHOKernel α ω τ x y =
      (2 * (x * y) ^ α)⁻¹ * (ω / Real.sinh (ω * τ)) *
        Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * Real.coth (ω * τ)) *
        Real.besselI α (ω * x * y / Real.sinh (ω * τ)) := by
  have hs : 0 < Real.sinh (ω * τ) := Real.sinh_pos_iff.mpr (mul_pos hω hτ)
  have hu : 0 < Real.sinh (ω * τ) / ω := div_pos hs hω
  rw [besselHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ⟩ h,
    besselTransitionDensity_eq_besselI α hu hx hy, Real.coth_def,
    Real.rpow_neg (mul_pos hx hy).le]
  have hexp : Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) *
        (x ^ 2 + y ^ 2)) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (Real.sinh (ω * τ) / ω))) =
      Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * (Real.cosh (ω * τ) / Real.sinh (ω * τ))) := by
    rw [← Real.exp_add]; congr 1; field_simp [hω.ne', hs.ne']; ring
  have harg : x * y / (Real.sinh (ω * τ) / ω) = ω * x * y / Real.sinh (ω * τ) := by
    field_simp [hω.ne', hs.ne']
  rw [harg]
  calc _ = ((2 * (Real.sinh (ω * τ) / ω))⁻¹ * ((x * y) ^ α)⁻¹) *
          (Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) *
            (x ^ 2 + y ^ 2)) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (Real.sinh (ω * τ) / ω)))) *
          Real.besselI α (ω * x * y / Real.sinh (ω * τ)) := by ring
    _ = _ := by rw [hexp]; field_simp [hω.ne', hs.ne']

/-- Joint continuity of `(ω, τ) ↦ besselHOKernel α ω τ x y` on `(0, ∞) × (0, ∞)`. -/
theorem continuousAt_besselHOKernel_param (α : ℝ) {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (x y : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ besselHOKernel α p.1 p.2 x y) (ω, τ) := by
  have hev : (fun p : ℝ × ℝ ↦
      Real.exp (-((Real.cosh (p.1 * p.2) - 1) / (2 * (Real.sinh (p.1 * p.2) / p.1))) *
        (x ^ 2 + y ^ 2)) *
        besselTransitionDensity α (Real.sinh (p.1 * p.2) / p.1) x y) =ᶠ[𝓝 (ω, τ)]
      fun p : ℝ × ℝ ↦ besselHOKernel α p.1 p.2 x y := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hω, hτ⟩] with p hp
    rw [besselHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp.1, hp.2⟩ h]
  refine ContinuousAt.congr ?_ hev
  have hu : 0 < Real.sinh (ω * τ) / ω := div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ)) hω
  have hu_cont : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sinh (p.1 * p.2) / p.1) (ω, τ) :=
    (Real.continuous_sinh.continuousAt.comp (continuous_fst.mul continuous_snd).continuousAt).div
      continuous_fst.continuousAt hω.ne'
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦
      Real.exp (-((Real.cosh (p.1 * p.2) - 1) / (2 * (Real.sinh (p.1 * p.2) / p.1))) *
        (x ^ 2 + y ^ 2))) (ω, τ) :=
    Real.continuous_exp.continuousAt.comp (((((Real.continuous_cosh.continuousAt.comp
      (continuous_fst.mul continuous_snd).continuousAt).sub continuousAt_const).div
      (continuousAt_const.mul hu_cont) (mul_ne_zero two_ne_zero hu.ne')).neg).mul
      continuousAt_const)
  have hcont3 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ besselTransitionDensity α p.1 p.2.1 p.2.2)
      (Real.sinh (ω * τ) / ω, x, y) :=
    (continuousOn_besselTransitionDensity α).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (Set.mk_mem_prod hu trivial))
  have harg : ContinuousAt (fun p : ℝ × ℝ ↦ (Real.sinh (p.1 * p.2) / p.1, x, y)) (ω, τ) :=
    hu_cont.prodMk (continuousAt_const.prodMk continuousAt_const)
  have h2 : ContinuousAt
      (fun p : ℝ × ℝ ↦ besselTransitionDensity α (Real.sinh (p.1 * p.2) / p.1) x y) (ω, τ) :=
    hcont3.tendsto.comp harg.tendsto
  exact h1.mul h2

/-- Zero-frequency limit: `besselHOKernel α ω τ x y → besselTransitionDensity α τ x y` as
`ω → 0⁺`. -/
theorem tendsto_besselHOKernel_omega_zero (α : ℝ) {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    Tendsto (fun ω : ℝ ↦ besselHOKernel α ω τ x y) (𝓝[>] 0)
      (𝓝 (besselTransitionDensity α τ x y)) := by
  have hsinh_slope : Tendsto (fun t : ℝ ↦ Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
    rw [Real.cosh_zero] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    simp [slope_def_field, Real.sinh_zero]
  have hωτ_0 : Tendsto (fun ω : ℝ ↦ ω * τ) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun ω : ℝ ↦ ω * τ) := continuous_id.mul continuous_const
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hωτ_ne : Tendsto (fun ω : ℝ ↦ ω * τ) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hωτ_0
      (eventually_nhdsWithin_of_forall fun ω (hω : 0 < ω) ↦ (mul_pos hω hτ).ne')
  have hu_lim : Tendsto (fun ω : ℝ ↦ Real.sinh (ω * τ) / ω) (𝓝[>] 0) (𝓝 τ) := by
    have h1 := (hsinh_slope.comp hωτ_ne).const_mul τ; rw [mul_one] at h1
    exact h1.congr' (eventually_nhdsWithin_of_forall fun ω (hω : 0 < ω) ↦ by
      dsimp only [Function.comp_apply]; field_simp [hω.ne', hτ.ne'])
  have hcosh_lim : Tendsto (fun ω : ℝ ↦ Real.cosh (ω * τ) - 1) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.cosh_zero] using (Real.continuous_cosh.continuousAt.tendsto.comp hωτ_0).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hexp_lim : Tendsto (fun ω : ℝ ↦
      Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) * (x ^ 2 + y ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
    have harg : Tendsto (fun ω : ℝ ↦
        -((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) * (x ^ 2 + y ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.div_def] using
        (((hcosh_lim.div (hu_lim.const_mul 2) (by positivity)).neg).mul_const (x ^ 2 + y ^ 2))
    simpa [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp harg
  have hcont3 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ besselTransitionDensity α p.1 p.2.1 p.2.2)
      (τ, x, y) :=
    (continuousOn_besselTransitionDensity α).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (Set.mk_mem_prod hτ trivial))
  have hker_lim : Tendsto (fun ω : ℝ ↦ besselTransitionDensity α (Real.sinh (ω * τ) / ω) x y)
      (𝓝[>] 0) (𝓝 (besselTransitionDensity α τ x y)) :=
    hcont3.tendsto.comp (hu_lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
  have hprod := hexp_lim.mul hker_lim; rw [one_mul] at hprod
  exact hprod.congr' (eventually_nhdsWithin_of_forall fun ω (hω : 0 < ω) ↦ by
    dsimp only; rw [besselHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ⟩ h])

/-- Master Gaussian-weighted Bessel convolution identity: for `-1 < α`, `u₁, u₂ > 0`, `λ ≥ 0`,
letting `u = u₁ + u₂ + 2 λ u₁ u₂`, integrating `exp (-λ z^2) b_{u₁}(x, z) b_{u₂}(z, y)` against
`besselSpeedMeasure α` gives `exp (-(λ u₂ / u) x^2 - (λ u₁ / u) y^2) b_u(x, y)`. -/
theorem integral_exp_neg_sq_mul_besselTransitionDensity {α u₁ u₂ lam : ℝ} (hα : -1 < α)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hlam : 0 ≤ lam) (x y : ℝ) :
    ∫ z, Real.exp (-lam * z ^ 2) * besselTransitionDensity α u₁ x z *
        besselTransitionDensity α u₂ z y ∂(besselSpeedMeasure α) =
      Real.exp (-(lam * u₂ / (u₁ + u₂ + 2 * lam * u₁ * u₂)) * x ^ 2 -
          (lam * u₁ / (u₁ + u₂ + 2 * lam * u₁ * u₂)) * y ^ 2) *
        besselTransitionDensity α (u₁ + u₂ + 2 * lam * u₁ * u₂) x y := by
  let u : ℝ := u₁ + u₂ + 2 * lam * u₁ * u₂
  have hu : 0 < u := by dsimp [u]; positivity
  let κ : ℝ := u / (u₁ + u₂)
  have hκ : 0 < κ := div_pos hu (add_pos hu₁ hu₂)
  let t₁ : ℝ := u₁ / κ; let t₂ : ℝ := u₂ / κ
  have ht₁ : 0 < t₁ := div_pos hu₁ hκ; have ht₂ : 0 < t₂ := div_pos hu₂ hκ
  let x' : ℝ := x / κ; let y' : ℝ := y / κ
  have ht_sum : t₁ + t₂ = (u₁ + u₂) / κ := by dsimp [t₁, t₂]; ring
  have hpow_ratio : ∀ (a : ℝ), 0 < a →
      (2 * a) ^ (-(α + 1)) = κ ^ (-(α + 1)) * (2 * (a / κ)) ^ (-(α + 1)) := fun a ha ↦ by
    rw [show 2 * (a / κ) = (2 * a) / κ by ring, Real.div_rpow (by positivity) hκ.le,
      div_eq_mul_inv, mul_left_comm, ← Real.rpow_neg hκ.le, ← Real.rpow_add hκ,
      add_neg_cancel, Real.rpow_zero, mul_one]
  have hpt : ∀ z : ℝ,
      Real.exp (-lam * z ^ 2) * besselTransitionDensity α u₁ x z *
        besselTransitionDensity α u₂ z y =
      (κ ^ (-(2 * (α + 1))) *
        Real.exp (-((κ - 1) / (2 * κ * u₁)) * x ^ 2 - ((κ - 1) / (2 * κ * u₂)) * y ^ 2)) *
        (besselTransitionDensity α t₁ x' z * besselTransitionDensity α t₂ z y') := fun z ↦ by
    rw [besselTransitionDensity_def α u₁, besselTransitionDensity_def α u₂,
      besselTransitionDensity_def α t₁, besselTransitionDensity_def α t₂,
      ite_eq_left_iff.mpr fun h ↦ absurd hu₁ h, ite_eq_left_iff.mpr fun h ↦ absurd hu₂ h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h, ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h]
    have harg1 : x' * z / (2 * t₁) = x * z / (2 * u₁) := by
      dsimp [x', t₁]; field_simp [hκ.ne', hu₁.ne']
    have harg2 : z * y' / (2 * t₂) = z * y / (2 * u₂) := by
      dsimp [y', t₂]; field_simp [hκ.ne', hu₂.ne']
    have hexp_eq :
        -lam * z ^ 2 + -(x ^ 2 + z ^ 2) / (2 * u₁) + -(z ^ 2 + y ^ 2) / (2 * u₂) =
        (-((κ - 1) / (2 * κ * u₁)) * x ^ 2 - ((κ - 1) / (2 * κ * u₂)) * y ^ 2) +
          (-(x' ^ 2 + z ^ 2) / (2 * t₁) + -(z ^ 2 + y' ^ 2) / (2 * t₂)) := by
      dsimp [x', y', t₁, t₂, κ, u]; field_simp [hu₁.ne', hu₂.ne', (add_pos hu₁ hu₂).ne', hu.ne']
      ring
    have hκ2 : κ ^ (-(α + 1)) * κ ^ (-(α + 1)) = κ ^ (-(2 * (α + 1))) := by
      rw [← Real.rpow_add hκ]; congr 1; ring
    rw [harg1, harg2, hpow_ratio u₁ hu₁, hpow_ratio u₂ hu₂]
    set H₁ := (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((x * z / (2 * u₁)) ^ 2 : ℝ) : ℂ)).re
    set H₂ := (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((z * y / (2 * u₂)) ^ 2 : ℝ) : ℂ)).re
    calc Real.exp (-lam * z ^ 2) *
          (κ ^ (-(α + 1)) * (2 * t₁) ^ (-(α + 1)) * Real.exp (-(x ^ 2 + z ^ 2) / (2 * u₁)) * H₁) *
          (κ ^ (-(α + 1)) * (2 * t₂) ^ (-(α + 1)) * Real.exp (-(z ^ 2 + y ^ 2) / (2 * u₂)) * H₂)
        = (κ ^ (-(α + 1)) * κ ^ (-(α + 1))) *
            (Real.exp (-lam * z ^ 2) * Real.exp (-(x ^ 2 + z ^ 2) / (2 * u₁)) *
              Real.exp (-(z ^ 2 + y ^ 2) / (2 * u₂))) *
            ((2 * t₁) ^ (-(α + 1)) * (2 * t₂) ^ (-(α + 1)) * H₁ * H₂) := by ring
      _ = κ ^ (-(2 * (α + 1))) *
            (Real.exp (-((κ - 1) / (2 * κ * u₁)) * x ^ 2 - ((κ - 1) / (2 * κ * u₂)) * y ^ 2) *
              (Real.exp (-(x' ^ 2 + z ^ 2) / (2 * t₁)) *
                Real.exp (-(z ^ 2 + y' ^ 2) / (2 * t₂)))) *
            ((2 * t₁) ^ (-(α + 1)) * (2 * t₂) ^ (-(α + 1)) * H₁ * H₂) := by
          rw [hκ2, ← Real.exp_add, ← Real.exp_add, hexp_eq, Real.exp_add, Real.exp_add]
      _ = _ := by ring
  simp_rw [hpt]
  rw [integral_const_mul, ← besselTransitionDensity_add_speedMeasure hα ht₂ ht₁ x' y',
    add_comm t₂ t₁, besselTransitionDensity_def α (t₁ + t₂), besselTransitionDensity_def α u,
    ite_eq_left_iff.mpr fun h ↦ absurd (add_pos ht₁ ht₂) h,
    ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  have harg_fin : x' * y' / (2 * (t₁ + t₂)) = x * y / (2 * u) := by
    rw [ht_sum]; dsimp [x', y', κ, u]; field_simp [hu.ne', (add_pos hu₁ hu₂).ne']
  have hpow_fin : κ ^ (-(2 * (α + 1))) * (2 * (t₁ + t₂)) ^ (-(α + 1)) = (2 * u) ^ (-(α + 1)) := by
    have h2 : 2 * (t₁ + t₂) = (2 * u) / κ ^ 2 := by
      rw [ht_sum]; dsimp [κ, u]; field_simp [hu.ne', (add_pos hu₁ hu₂).ne']
    rw [h2, Real.div_rpow (by positivity) (sq_nonneg κ), div_eq_mul_inv,
      ← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ.le, ← Real.rpow_neg hκ.le,
      mul_left_comm, ← Real.rpow_add hκ,
      show -(2 * (α + 1)) + -((2 : ℕ) * -(α + 1)) = 0 by push_cast; ring,
      Real.rpow_zero, mul_one]
  have hexp_fin :
      (-((κ - 1) / (2 * κ * u₁)) * x ^ 2 - ((κ - 1) / (2 * κ * u₂)) * y ^ 2) +
        -(x' ^ 2 + y' ^ 2) / (2 * (t₁ + t₂)) =
      (-(lam * u₂ / u) * x ^ 2 - (lam * u₁ / u) * y ^ 2) + -(x ^ 2 + y ^ 2) / (2 * u) := by
    rw [ht_sum]; dsimp [x', y', κ, u]
    field_simp [hu₁.ne', hu₂.ne', (add_pos hu₁ hu₂).ne', hu.ne']; ring
  rw [harg_fin]
  set H := (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((x * y / (2 * u)) ^ 2 : ℝ) : ℂ)).re
  calc κ ^ (-(2 * (α + 1))) *
        Real.exp (-((κ - 1) / (2 * κ * u₁)) * x ^ 2 - ((κ - 1) / (2 * κ * u₂)) * y ^ 2) *
        ((2 * (t₁ + t₂)) ^ (-(α + 1)) * Real.exp (-(x' ^ 2 + y' ^ 2) / (2 * (t₁ + t₂))) * H)
      = (κ ^ (-(2 * (α + 1))) * (2 * (t₁ + t₂)) ^ (-(α + 1))) *
          (Real.exp (-((κ - 1) / (2 * κ * u₁)) * x ^ 2 - ((κ - 1) / (2 * κ * u₂)) * y ^ 2) *
            Real.exp (-(x' ^ 2 + y' ^ 2) / (2 * (t₁ + t₂)))) * H := by ring
    _ = (2 * u) ^ (-(α + 1)) *
          (Real.exp (-(lam * u₂ / u) * x ^ 2 - (lam * u₁ / u) * y ^ 2) *
            Real.exp (-(x ^ 2 + y ^ 2) / (2 * u))) * H := by
        rw [hpow_fin, ← Real.exp_add, hexp_fin, Real.exp_add]
    _ = _ := by ring

/-- **Chapman–Kolmogorov semigroup identity** for `besselHOKernel` under `besselSpeedMeasure α`. -/
theorem besselHOKernel_add {α ω τ₁ τ₂ : ℝ} (hα : -1 < α) (hω : 0 < ω)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x y : ℝ) :
    ∫ z, besselHOKernel α ω τ₁ x z * besselHOKernel α ω τ₂ z y ∂(besselSpeedMeasure α) =
      besselHOKernel α ω (τ₁ + τ₂) x y := by
  let s₁ := Real.sinh (ω * τ₁); let c₁ := Real.cosh (ω * τ₁); let u₁ := s₁ / ω
  let s₂ := Real.sinh (ω * τ₂); let c₂ := Real.cosh (ω * τ₂); let u₂ := s₂ / ω
  have hs₁ : 0 < s₁ := Real.sinh_pos_iff.mpr (mul_pos hω hτ₁)
  have hs₂ : 0 < s₂ := Real.sinh_pos_iff.mpr (mul_pos hω hτ₂)
  have hu₁ : 0 < u₁ := div_pos hs₁ hω; have hu₂ : 0 < u₂ := div_pos hs₂ hω
  let lam : ℝ := (c₁ - 1) / (2 * u₁) + (c₂ - 1) / (2 * u₂)
  have hlam : 0 ≤ lam := add_nonneg
    (div_nonneg (by linarith [Real.one_le_cosh (ω * τ₁)]) (by positivity))
    (div_nonneg (by linarith [Real.one_le_cosh (ω * τ₂)]) (by positivity))
  have hu_eq : u₁ + u₂ + 2 * lam * u₁ * u₂ = Real.sinh (ω * (τ₁ + τ₂)) / ω := by
    rw [mul_add ω τ₁ τ₂, Real.sinh_add]
    dsimp [lam, u₁, u₂, s₁, s₂, c₁, c₂]; field_simp [hω.ne', hs₁.ne', hs₂.ne']; ring
  have hpt : ∀ z : ℝ, besselHOKernel α ω τ₁ x z * besselHOKernel α ω τ₂ z y =
      Real.exp (-((c₁ - 1) / (2 * u₁)) * x ^ 2 - ((c₂ - 1) / (2 * u₂)) * y ^ 2) *
        (Real.exp (-lam * z ^ 2) * besselTransitionDensity α u₁ x z *
          besselTransitionDensity α u₂ z y) := fun z ↦ by
    rw [besselHOKernel_def α ω τ₁, besselHOKernel_def α ω τ₂,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ₁⟩ h,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ₂⟩ h]
    change Real.exp (-((c₁ - 1) / (2 * u₁)) * (x ^ 2 + z ^ 2)) *
        besselTransitionDensity α u₁ x z *
        (Real.exp (-((c₂ - 1) / (2 * u₂)) * (z ^ 2 + y ^ 2)) *
          besselTransitionDensity α u₂ z y) = _
    have hexp : Real.exp (-((c₁ - 1) / (2 * u₁)) * (x ^ 2 + z ^ 2)) *
          Real.exp (-((c₂ - 1) / (2 * u₂)) * (z ^ 2 + y ^ 2)) =
        Real.exp (-((c₁ - 1) / (2 * u₁)) * x ^ 2 - ((c₂ - 1) / (2 * u₂)) * y ^ 2) *
          Real.exp (-lam * z ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [lam]; ring
    calc _ = (Real.exp (-((c₁ - 1) / (2 * u₁)) * (x ^ 2 + z ^ 2)) *
              Real.exp (-((c₂ - 1) / (2 * u₂)) * (z ^ 2 + y ^ 2))) *
            (besselTransitionDensity α u₁ x z * besselTransitionDensity α u₂ z y) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_exp_neg_sq_mul_besselTransitionDensity hα hu₁ hu₂ hlam x y,
    ← mul_assoc, ← Real.exp_add, hu_eq, besselHOKernel_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, add_pos hτ₁ hτ₂⟩ h]
  congr 2
  have hs12 : 0 < Real.sinh (ω * (τ₁ + τ₂)) := Real.sinh_pos_iff.mpr (mul_pos hω (add_pos hτ₁ hτ₂))
  have hc1_sq : c₁ ^ 2 - s₁ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hc2_sq : c₂ ^ 2 - s₂ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  rw [mul_add ω τ₁ τ₂, Real.cosh_add, Real.sinh_add]
  have hden : s₁ * c₂ + c₁ * s₂ ≠ 0 := by
    rw [← Real.sinh_add, ← mul_add]; exact hs12.ne'
  dsimp [lam, u₁, u₂]
  field_simp [hω.ne', hs₁.ne', hs₂.ne', hden]
  linear_combination -(x ^ 2 * s₂ ^ 2) * hc1_sq - (y ^ 2 * s₁ ^ 2) * hc2_sq

/-- **Bessel harmonic oscillator PDE (`\eqref{BesselFKHO}`)**: for `0 < ω, τ, x, y`,
`∂_τ b^{HO} = L_B^{(α)} b^{HO} - (ω^2 x^2 / 2) b^{HO}`. -/
theorem besselHO_pde (α : ℝ) {ω τ x y : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (hx : 0 < x) (hy : 0 < y) :
    deriv (fun t ↦ besselHOKernel α ω t x y) τ =
      besselDiffOp α (fun z ↦ besselHOKernel α ω τ z y) x -
        (ω ^ 2 * x ^ 2 / 2) * besselHOKernel α ω τ x y := by
  let s : ℝ := Real.sinh (ω * τ); let c : ℝ := Real.cosh (ω * τ)
  have hs : 0 < s := Real.sinh_pos_iff.mpr (mul_pos hω hτ)
  let a : ℝ := ω / s; let b : ℝ := ω * c / s; let w : ℝ := a * x * y
  have ha : 0 < a := div_pos hω hs; have hw : 0 < w := by dsimp [w]; positivity
  let I : ℝ := Real.besselI α w; let I' : ℝ := deriv (Real.besselI α) w
  let I'' : ℝ := deriv (deriv (Real.besselI α)) w
  have hI_ode : w ^ 2 * I'' + w * I' - (w ^ 2 + α ^ 2) * I = 0 :=
    Real.sq_mul_deriv_deriv_besselI_sub α hw.ne'
  have hI_d1 : HasDerivAt (Real.besselI α) I' w :=
    (Real.hasDerivAt_besselI α hw.ne').congr_deriv (Real.deriv_besselI α hw.ne').symm
  have hI_d2 : HasDerivAt (deriv (Real.besselI α)) I'' w := by
    have hev : deriv (Real.besselI α) =ᶠ[𝓝 w]
        fun z ↦ Real.besselI (α + 1) z + α / z * Real.besselI α z := by
      filter_upwards [isOpen_Ioi.mem_nhds hw] with z (hz : 0 < z); exact Real.deriv_besselI α hz.ne'
    exact ((((Real.hasDerivAt_besselI (α + 1) hw.ne').differentiableAt).add
      (((differentiableAt_const α).div differentiableAt_id hw.ne').mul
        hI_d1.differentiableAt)).congr_of_eventuallyEq hev).hasDerivAt
  have hs_d : HasDerivAt (fun t ↦ Real.sinh (ω * t)) (ω * c) τ := by
    have h := (Real.hasDerivAt_sinh (ω * τ)).comp τ ((hasDerivAt_id' τ).const_mul ω)
    exact h.congr_deriv (by dsimp [c]; ring)
  have hc_d : HasDerivAt (fun t ↦ Real.cosh (ω * t)) (ω * s) τ := by
    have h := (Real.hasDerivAt_cosh (ω * τ)).comp τ ((hasDerivAt_id' τ).const_mul ω)
    exact h.congr_deriv (by dsimp [s]; ring)
  have ha_d : HasDerivAt (fun t ↦ ω / Real.sinh (ω * t)) (-a * b) τ := by
    refine ((hasDerivAt_const τ ω).div hs_d hs.ne').congr_deriv ?_
    dsimp [a, b]; field_simp [hs.ne']; ring
  have hcot_d : HasDerivAt (fun t ↦ Real.cosh (ω * t) / Real.sinh (ω * t)) (-(ω / s ^ 2)) τ := by
    refine (hc_d.div hs_d hs.ne').congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq (ω * τ)
    change (ω * s * s - c * (ω * c)) / s ^ 2 = -(ω / s ^ 2)
    have hnum : ω * s * s - c * (ω * c) = -ω * (c ^ 2 - s ^ 2) := by ring
    rw [hnum, hcs]; ring
  let E : ℝ := Real.exp (-(b / 2) * (x ^ 2 + y ^ 2)); let C₀ : ℝ := (2 * (x * y) ^ α)⁻¹
  have hexp_t : HasDerivAt (fun t ↦ Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) *
        (Real.cosh (ω * t) / Real.sinh (ω * t)))) (E * (a ^ 2 / 2 * (x ^ 2 + y ^ 2))) τ := by
    refine ((hcot_d.const_mul (-(ω / 2) * (x ^ 2 + y ^ 2))).exp).congr_deriv ?_
    have he : -(ω / 2) * (x ^ 2 + y ^ 2) * (c / s) = -(b / 2) * (x ^ 2 + y ^ 2) := by
      dsimp [b]; ring
    dsimp [E]; rw [he]; dsimp [a]; field_simp [hs.ne']
  have hw_d : HasDerivAt (fun t ↦ ω * x * y / Real.sinh (ω * t)) (-b * w) τ := by
    have h1 : (fun t ↦ ω * x * y / Real.sinh (ω * t)) =
        fun t ↦ (x * y) * (ω / Real.sinh (ω * t)) := funext fun t ↦ by ring
    rw [h1]; exact (ha_d.const_mul (x * y)).congr_deriv (by dsimp [w]; ring)
  have hI_t : HasDerivAt (fun t ↦ Real.besselI α (ω * x * y / Real.sinh (ω * t)))
      (I' * (-b * w)) τ := by
    have harg : ω * x * y / Real.sinh (ω * τ) = w := by dsimp [w, a, s]; ring
    exact (harg ▸ hI_d1).comp τ hw_d
  have hdt : deriv (fun t ↦ besselHOKernel α ω t x y) τ =
      C₀ * a * E * ((-b + a ^ 2 / 2 * (x ^ 2 + y ^ 2)) * I - b * w * I') := by
    have hG_ev : (fun t ↦ besselHOKernel α ω t x y) =ᶠ[𝓝 τ]
        fun t ↦ C₀ * (ω / Real.sinh (ω * t)) *
          Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * (Real.cosh (ω * t) / Real.sinh (ω * t))) *
          Real.besselI α (ω * x * y / Real.sinh (ω * t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ] with t (ht : 0 < t)
      rw [besselHOKernel_eq_besselI α hω ht hx hy, Real.coth_def]
    have hdt_raw : HasDerivAt (fun t ↦ C₀ * (ω / Real.sinh (ω * t)) *
        Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * (Real.cosh (ω * t) / Real.sinh (ω * t))) *
        Real.besselI α (ω * x * y / Real.sinh (ω * t)))
        (((C₀ * (-a * b) * Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * (c / s)) +
            C₀ * a * (E * (a ^ 2 / 2 * (x ^ 2 + y ^ 2)))) * Real.besselI α (ω * x * y / s) +
          C₀ * a * Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * (c / s)) * (I' * (-b * w)))) τ :=
      ((ha_d.const_mul C₀).mul hexp_t).mul hI_t
    rw [hG_ev.deriv_eq, hdt_raw.deriv]
    have he : -(ω / 2) * (x ^ 2 + y ^ 2) * (c / s) = -(b / 2) * (x ^ 2 + y ^ 2) := by
      dsimp [b]; ring
    have harg : ω * x * y / s = w := by dsimp [w, a]; ring
    rw [he, harg]; change ((C₀ * (-a * b) * E + C₀ * a * (E * (a ^ 2 / 2 * (x ^ 2 + y ^ 2)))) * I +
      C₀ * a * E * (I' * (-b * w))) = _; ring
  let C₁ : ℝ := (2 * y ^ α)⁻¹ * a * Real.exp (-(b / 2) * y ^ 2)
  let u : ℝ → ℝ := fun z ↦ z ^ (-α) * Real.exp (-(b / 2) * z ^ 2)
  let v : ℝ → ℝ := fun z ↦ Real.besselI α (a * y * z)
  have hFx_ev : (fun z ↦ besselHOKernel α ω τ z y) =ᶠ[𝓝 x] fun z ↦ C₁ * (u z * v z) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with z (hz : 0 < z)
    rw [besselHOKernel_eq_besselI α hω hτ hz hy, Real.coth_def, Real.mul_rpow hz.le hy.le]
    dsimp only [C₁, u, v]; rw [Real.rpow_neg hz.le]
    have hexp : Real.exp (-(ω / 2) * (z ^ 2 + y ^ 2) * (c / s)) =
        Real.exp (-(b / 2) * y ^ 2) * Real.exp (-(b / 2) * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp [b]; ring
    rw [hexp, show ω * z * y / s = a * y * z by dsimp [a]; ring]
    dsimp only [a, s]; field_simp [(Real.rpow_pos_of_pos hz _).ne', hs.ne']
  have hu_d : ∀ z : ℝ, 0 < z → HasDerivAt u ((-α / z - b * z) * u z) z := fun z hz ↦ by
    have h1 := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hz.ne')
    have h2 : HasDerivAt (fun r ↦ Real.exp (-(b / 2) * r ^ 2))
        (Real.exp (-(b / 2) * z ^ 2) * (-(b * z))) z :=
      (((hasDerivAt_pow 2 z).const_mul (-(b / 2))).exp).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    rw [Real.rpow_sub hz, Real.rpow_one]; dsimp only [u]; field_simp [hz.ne']; ring
  have hv_d : ∀ z : ℝ, 0 < z → HasDerivAt v (a * y * deriv (Real.besselI α) (a * y * z)) z :=
    fun z hz ↦ by
      have hp : 0 < a * y * z := by positivity
      have hd := (Real.hasDerivAt_besselI α hp.ne').congr_deriv (Real.deriv_besselI α hp.ne').symm
      exact (hd.comp z ((hasDerivAt_id' z).const_mul (a * y))).congr_deriv (by ring)
  have hdx1_ev : deriv (fun z ↦ besselHOKernel α ω τ z y) =ᶠ[𝓝 x]
      fun z ↦ C₁ * (((-α / z - b * z) * u z) * v z +
        u z * (a * y * deriv (Real.besselI α) (a * y * z))) := by
    filter_upwards [hFx_ev.deriv, isOpen_Ioi.mem_nhds hx] with z hz hz0
    have hd : HasDerivAt (fun r ↦ C₁ * (u r * v r))
        (C₁ * (((-α / z - b * z) * u z) * v z +
          u z * (a * y * deriv (Real.besselI α) (a * y * z)))) z :=
      ((hu_d z hz0).mul (hv_d z hz0)).const_mul C₁
    rw [hz, hd.deriv]
  have hu'_d : HasDerivAt (fun z ↦ (-α / z - b * z) * u z)
      ((α / x ^ 2 - b) * u x + (-α / x - b * x) * ((-α / x - b * x) * u x)) x :=
    ((((hasDerivAt_const x (-α)).div (hasDerivAt_id' x) hx.ne').sub
      ((hasDerivAt_id' x).const_mul b)).congr_deriv (by field_simp [hx.ne']; ring)).mul (hu_d x hx)
  have hv'_d : HasDerivAt (fun z ↦ a * y * deriv (Real.besselI α) (a * y * z))
      ((a * y) ^ 2 * I'') x := by
    have harg : a * y * x = w := by dsimp [w]; ring
    exact (((harg ▸ hI_d2).comp x ((hasDerivAt_id' x).const_mul (a * y))).const_mul (a * y)
      ).congr_deriv (by ring)
  have hdx2 : deriv (deriv (fun z ↦ besselHOKernel α ω τ z y)) x =
      C₁ * (((α / x ^ 2 - b) * u x + (-α / x - b * x) ^ 2 * u x) * I +
        2 * ((-α / x - b * x) * u x) * (a * y * I') + u x * ((a * y) ^ 2 * I'')) := by
    have hd2 : HasDerivAt (fun z ↦ C₁ * (((-α / z - b * z) * u z) * v z +
          u z * (a * y * deriv (Real.besselI α) (a * y * z))))
        (C₁ * ((((α / x ^ 2 - b) * u x + (-α / x - b * x) * ((-α / x - b * x) * u x)) * v x +
            ((-α / x - b * x) * u x) * (a * y * deriv (Real.besselI α) (a * y * x))) +
          (((-α / x - b * x) * u x) * (a * y * deriv (Real.besselI α) (a * y * x)) +
            u x * ((a * y) ^ 2 * I'')))) x :=
      ((hu'_d.mul (hv_d x hx)).add ((hu_d x hx).mul hv'_d)).const_mul C₁
    rw [hdx1_ev.deriv_eq, hd2.deriv]
    have harg : a * y * x = w := by dsimp [w]; ring
    have hvx : v x = I := by dsimp only [v, I]; rw [harg]
    rw [hvx, harg]; ring
  have hdx1 : deriv (fun z ↦ besselHOKernel α ω τ z y) x =
      C₁ * (((-α / x - b * x) * u x) * I + u x * (a * y * I')) := by
    have h := hdx1_ev.eq_of_nhds
    have harg : a * y * x = w := by dsimp [w]; ring
    have hvx : v x = I := by dsimp only [v, I]; rw [harg]
    rwa [hvx, harg] at h
  have hK_eq : besselHOKernel α ω τ x y = C₁ * u x * I := by
    have h := hFx_ev.eq_of_nhds
    have hvx : v x = I := by dsimp only [v, I, w]; congr 1; ring
    rw [h, hvx]; ring
  have hC₁u : C₁ * u x = C₀ * a * E := by
    dsimp only [C₁, u, C₀, E]
    rw [Real.mul_rpow hx.le hy.le, Real.rpow_neg hx.le, mul_assoc, ← mul_assoc (Real.exp _),
      mul_comm (Real.exp _) (x ^ α)⁻¹, mul_assoc (x ^ α)⁻¹, ← Real.exp_add,
      show -(b / 2) * y ^ 2 + -(b / 2) * x ^ 2 = -(b / 2) * (x ^ 2 + y ^ 2) by ring]
    field_simp [(Real.rpow_pos_of_pos hx _).ne', (Real.rpow_pos_of_pos hy _).ne']
  have hba : b ^ 2 - a ^ 2 = ω ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq (ω * τ)
    dsimp [a, b]; field_simp [hs.ne']
    have : ω ^ 2 * c ^ 2 - ω ^ 2 = ω ^ 2 * (c ^ 2 - 1) := by ring
    linarith [mul_comm (ω ^ 2) (c ^ 2 - s ^ 2), show ω ^ 2 * (c ^ 2 - s ^ 2) =
      ω ^ 2 by rw [hcs, mul_one]]
  rw [hdt, besselDiffOp_apply, hdx2, hdx1, hK_eq, ← hC₁u]
  have hI_ode' : (a * y * x) ^ 2 * I'' + (a * y * x) * I' - ((a * y * x) ^ 2 + α ^ 2) * I = 0 := by
    simpa [w, mul_assoc, mul_comm, mul_left_comm] using hI_ode
  have hgoal_alg :
      C₁ * u x * ((-b + a ^ 2 / 2 * (x ^ 2 + y ^ 2)) * I - b * (a * x * y) * I') -
      ((1 / 2) * (C₁ * (((α / x ^ 2 - b) * u x + (-α / x - b * x) ^ 2 * u x) * I +
          2 * ((-α / x - b * x) * u x) * (a * y * I') + u x * ((a * y) ^ 2 * I'')) +
        (2 * α + 1) / x * (C₁ * (((-α / x - b * x) * u x) * I + u x * (a * y * I')))) -
        (ω ^ 2 * x ^ 2 / 2) * (C₁ * u x * I)) = 0 := by
    have haux :
        x ^ 2 * (C₁ * u x * ((-b + a ^ 2 / 2 * (x ^ 2 + y ^ 2)) * I - b * (a * x * y) * I') -
        ((1 / 2) * (C₁ * (((α / x ^ 2 - b) * u x + (-α / x - b * x) ^ 2 * u x) * I +
            2 * ((-α / x - b * x) * u x) * (a * y * I') + u x * ((a * y) ^ 2 * I'')) +
          (2 * α + 1) / x * (C₁ * (((-α / x - b * x) * u x) * I + u x * (a * y * I')))) -
          (ω ^ 2 * x ^ 2 / 2) * (C₁ * u x * I))) =
        -(C₁ * u x / 2) * ((a * y * x) ^ 2 * I'' + (a * y * x) * I' - ((a * y * x) ^ 2 +
          α ^ 2) * I) -
        (C₁ * u x * x ^ 4 * I / 2) * (b ^ 2 - a ^ 2 - ω ^ 2) := by
      field_simp [hx.ne']; ring
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hx.ne')
    rw [haux, hI_ode', hba]; ring
  linarith

/-- **Exact discrete-time harmonic oscillator identity** via the hyperbolic recombination trick:
for `-1 < α`, `0 < ω`, `0 < ε`, `1 ≤ n`, letting `θ = arcosh (1 + ω^2 ε^2 / 2)`,
`ω̃ = sinh θ / ε`, `τ̃ = θ / ω̃`, we have
`besselFKIterKernel α ε (fun z ↦ ω^2 z^2 / 2) n x y = besselHOKernel α ω̃ (n * τ̃) x y`. -/
theorem besselFKIterKernel_ho {α ω ε : ℝ} (hα : -1 < α) (hω : 0 < ω) (hε : 0 < ε) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ x y : ℝ,
      let θ : ℝ := Real.arcosh (1 + ω ^ 2 * ε ^ 2 / 2)
      let ω' : ℝ := Real.sinh θ / ε
      let τ' : ℝ := θ / ω'
      besselFKIterKernel α ε (fun z ↦ ω ^ 2 * z ^ 2 / 2) n x y =
        besselHOKernel α ω' ((n : ℝ) * τ') x y
  | 0, hn, _, _ => absurd hn (by decide)
  | 1, _, x, y => by
      dsimp only
      set θ : ℝ := Real.arcosh (1 + ω ^ 2 * ε ^ 2 / 2)
      have h1lt : 1 < 1 + ω ^ 2 * ε ^ 2 / 2 := by nlinarith [sq_pos_of_pos (mul_pos hω hε)]
      have hθ : 0 < θ := Real.arcosh_pos h1lt
      have hsinh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
      set ω' : ℝ := Real.sinh θ / ε
      have hω' : 0 < ω' := div_pos hsinh hε
      set τ' : ℝ := θ / ω'
      have hτ' : 0 < τ' := div_pos hθ hω'
      rw [besselFKIterKernel_one, besselFKStepKernel_def, Nat.cast_one, one_mul,
        besselHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω', hτ'⟩ h,
        show ω' * τ' = θ by dsimp [τ']; exact mul_div_cancel₀ θ hω'.ne',
        show Real.sinh θ / ω' = ε by dsimp [ω']; exact div_div_cancel₀ hsinh.ne',
        Real.cosh_arcosh h1lt.le]
      congr 2; field_simp [hε.ne']; ring
  | n + 2, _, x, y => by
      dsimp only
      set θ : ℝ := Real.arcosh (1 + ω ^ 2 * ε ^ 2 / 2)
      have h1lt : 1 < 1 + ω ^ 2 * ε ^ 2 / 2 := by nlinarith [sq_pos_of_pos (mul_pos hω hε)]
      have hθ : 0 < θ := Real.arcosh_pos h1lt
      have hsinh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
      set ω' : ℝ := Real.sinh θ / ε
      have hω' : 0 < ω' := div_pos hsinh hε
      set τ' : ℝ := θ / ω'
      have hτ' : 0 < τ' := div_pos hθ hω'
      have h1 := besselFKIterKernel_ho hα hω hε (n := 1) le_rfl
      have ih := besselFKIterKernel_ho hα hω hε (n := n + 1) (Nat.succ_le_succ n.zero_le)
      rw [besselFKIterKernel_succ α ε _ (Nat.succ_le_succ n.zero_le) x y]
      have hcongr : ∀ z : ℝ, besselFKStepKernel α ε (fun r ↦ ω ^ 2 * r ^ 2 / 2) x z *
            besselFKIterKernel α ε (fun r ↦ ω ^ 2 * r ^ 2 / 2) (n + 1) z y =
          besselHOKernel α ω' τ' x z * besselHOKernel α ω' (((n + 1 : ℕ) : ℝ) * τ') z y :=
        fun z ↦ by
          have hs1 := h1 x z; dsimp only at hs1
          rw [besselFKIterKernel_one, Nat.cast_one, one_mul] at hs1
          have hsn := ih z y; dsimp only at hsn; rw [hs1, hsn]
      simp_rw [hcongr]
      rw [besselHOKernel_add hα hω' hτ' (mul_pos (Nat.cast_pos.mpr n.succ_pos) hτ') x y]
      congr 1; push_cast; ring

/-- **Exact discrete-time Feynman–Kac convergence for the radial harmonic oscillator
(`\eqref{BesselFKHO}`)** for ALL `-1 < α`, `0 < ω`, `0 < τ`, and ALL `x, y : ℝ`. -/
theorem tendsto_besselFKKernelN_ho {α ω τ : ℝ} (hα : -1 < α) (hω : 0 < ω) (hτ : 0 < τ)
    (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ besselFKKernelN α τ (fun z ↦ ω ^ 2 * z ^ 2 / 2) N x y)
      atTop (𝓝 (besselHOKernel α ω τ x y)) := by
  let ε : ℕ → ℝ := fun N ↦ τ / (N : ℝ)
  let θ : ℕ → ℝ := fun N ↦ Real.arcosh (1 + ω ^ 2 * (ε N) ^ 2 / 2)
  let ω' : ℕ → ℝ := fun N ↦ Real.sinh (θ N) / ε N
  let T' : ℕ → ℝ := fun N ↦ (N : ℝ) * (θ N / ω' N)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul τ
  have hsinh_eq : ∀ N : ℕ, 1 ≤ N →
      Real.sinh (θ N) = ω * ε N * Real.sqrt (1 + ω ^ 2 * (ε N) ^ 2 / 4) := fun N hN ↦ by
    have hεN : 0 < ε N := div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    have h1lt : 1 < 1 + ω ^ 2 * (ε N) ^ 2 / 2 := by nlinarith [sq_pos_of_pos (mul_pos hω hεN)]
    have hs_pos : 0 < Real.sinh (θ N) := Real.sinh_pos_iff.mpr (Real.arcosh_pos h1lt)
    refine (sq_eq_sq₀ hs_pos.le (by positivity)).mp ?_
    rw [Real.sinh_sq, Real.cosh_arcosh h1lt.le, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hω'_lim : Tendsto ω' atTop (𝓝 ω) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + ω ^ 2 * (ε N) ^ 2 / 4) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (((hε0.pow 2).const_mul (ω ^ 2)).div_const 4)
    have hlim : Tendsto (fun N : ℕ ↦ ω * Real.sqrt (1 + ω ^ 2 * (ε N) ^ 2 / 4)) atTop (𝓝 ω) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul ω
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hεN : 0 < ε N := div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    dsimp only [ω']; rw [hsinh_eq N hN]; field_simp [hεN.ne']
  have hθ0 : Tendsto θ atTop (𝓝[>] 0) := by
    have harg : Tendsto (fun N : ℕ ↦ 1 + ω ^ 2 * (ε N) ^ 2 / 2) atTop (𝓝[≥] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add (((hε0.pow 2).const_mul (ω ^ 2)).div_const 2))
        (Eventually.of_forall fun N ↦ le_add_of_nonneg_right (by positivity))
    have hθ_lim : Tendsto θ atTop (𝓝 0) := by
      have hc := (Real.continuousOn_arcosh 1 le_rfl).tendsto.comp harg
      simpa [Function.comp_def, θ, Real.arcosh_zero] using hc
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hεN : 0 < ε N := div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    exact Real.arcosh_pos (by nlinarith [sq_pos_of_pos (mul_pos hω hεN)])
  have hslope : Tendsto (fun N : ℕ ↦ Real.sinh (θ N) / θ N) atTop (𝓝 1) := by
    have hsinh_slope : Tendsto (fun t : ℝ ↦ Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
      rw [Real.cosh_zero] at h
      refine h.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
      simp [slope_def_field, Real.sinh_zero]
    exact hsinh_slope.comp (hθ0.mono_right (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
  have hT'_lim : Tendsto T' atTop (𝓝 τ) := by
    have hq : Tendsto (fun N : ℕ ↦ τ / (Real.sinh (θ N) / θ N)) atTop (𝓝 τ) := by
      have h := (tendsto_const_nhds (x := τ)).div hslope one_ne_zero
      simpa [Pi.div_def, div_one] using h
    refine hq.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hεN : 0 < ε N := div_pos hτ hN_pos
    have hθN : 0 < θ N := Real.arcosh_pos (by nlinarith [sq_pos_of_pos (mul_pos hω hεN)])
    have hsN : 0 < Real.sinh (θ N) := Real.sinh_pos_iff.mpr hθN
    dsimp only [T', ω', ε]; field_simp [hN_pos.ne', hθN.ne', hsN.ne']
  have hker_lim := (continuousAt_besselHOKernel_param α hω hτ x y).tendsto.comp
    (hω'_lim.prodMk_nhds hT'_lim)
  refine hker_lim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hεN : 0 < ε N := div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
  dsimp only [Function.comp_def, ω', T', θ]
  rw [besselFKKernelN_def]
  exact (besselFKIterKernel_ho hα hω hεN hN x y).symm

/-- **Continuous-path Bessel harmonic oscillator Feynman–Kac theorem (`\eqref{BesselFKHO}`)** on
`C(ℝ≥0, ℝ)` for ALL integer dimensions `d ≥ 1` (`α = d / 2 - 1`), `0 < ω`, `0 < τ`, and every
bounded continuous observable `f : ℝ → ℝ`. -/
theorem besselPathFKExpectation_ho {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d))
    {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bd : ∃ M, ∀ z, |f z| ≤ M) :
    besselPathFKExpectation d y τ hτ.le (fun z ↦ ω ^ 2 * z ^ 2 / 2) f =
      ∫ x, besselHOKernel ((d : ℝ) / 2 - 1) ω τ x ‖y‖ * f x
        ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1)) := by
  obtain ⟨M, hM⟩ := hf_bd
  have hα : -1 < (d : ℝ) / 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith
  have hV_cont : Continuous fun z : ℝ ↦ ω ^ 2 * z ^ 2 / 2 := by fun_prop
  have hV_lb : ∀ z : ℝ, (0 : ℝ) ≤ ω ^ 2 * z ^ 2 / 2 := fun z ↦ by positivity
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hlhs := tendsto_besselPathFK_trapezoid d y hτ hV_cont ⟨0, hV_lb⟩ hf_cont ⟨M, hM⟩
  have hint_b : Integrable (fun x : ℝ ↦ besselTransitionDensity ((d : ℝ) / 2 - 1) τ ‖y‖ x)
      (besselSpeedMeasure ((d : ℝ) / 2 - 1)) := by
    have h1 := integral_besselTransitionDensity_speedMeasure hα hτ ‖y‖
    by_contra hnot; rw [integral_undef hnot] at h1; exact zero_ne_one h1
  have hdom : Integrable (fun x : ℝ ↦ M * besselTransitionDensity ((d : ℝ) / 2 - 1) τ ‖y‖ x)
      (besselSpeedMeasure ((d : ℝ) / 2 - 1)) := hint_b.const_mul M
  have hrhs : Tendsto (fun N : ℕ ↦
        ∫ x, besselFKKernelN ((d : ℝ) / 2 - 1) τ (fun z ↦ ω ^ 2 * z ^ 2 / 2) N x ‖y‖ * f x
          ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1)))
      atTop (𝓝 (∫ x, besselHOKernel ((d : ℝ) / 2 - 1) ω τ x ‖y‖ * f x
        ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1)))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x ↦ M * besselTransitionDensity ((d : ℝ) / 2 - 1) τ ‖y‖ x) ?_ hdom ?_ ?_
    · intro N
      rcases eq_or_ne N 0 with rfl | hN0
      · simp only [besselFKKernelN_def, besselFKIterKernel_zero, zero_mul]
        exact aestronglyMeasurable_const
      · have hε : 0 < τ / (N : ℝ) := div_pos hτ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
        have hfn : (fun x ↦ besselFKKernelN ((d : ℝ) / 2 - 1) τ (fun z ↦ ω ^ 2 * z ^ 2 / 2) N x
            ‖y‖ * f x) =
            fun x ↦ besselFKIterKernel ((d : ℝ) / 2 - 1) (τ / N) (fun z ↦ ω ^ 2 * z ^ 2 / 2) N x
              ‖y‖ * f x := funext fun x ↦ by rw [besselFKKernelN_def]
        rw [hfn]
        have hm1 : Measurable fun x : ℝ ↦
            besselFKIterKernel ((d : ℝ) / 2 - 1) (τ / N) (fun z ↦ ω ^ 2 * z ^ 2 / 2) N x ‖y‖ :=
          (measurable_besselFKIterKernel hα hε hV_cont.measurable N).comp
            (measurable_id.prodMk (measurable_const (a := ‖y‖)))
        exact (hm1.mul hf_cont.measurable).aestronglyMeasurable
    · intro N; refine ae_of_all _ fun x ↦ ?_
      rcases eq_or_ne N 0 with rfl | hN0
      · simp only [besselFKKernelN_def, besselFKIterKernel_zero, zero_mul, norm_zero]
        exact mul_nonneg hM0 (besselTransitionDensity_nonneg hα τ ‖y‖ x)
      · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
        rw [Real.norm_eq_abs, abs_mul, besselFKKernelN_def,
          abs_of_nonneg (besselFKIterKernel_nonneg hα (τ / N) _ N x ‖y‖)]
        have hle := besselFKKernelN_le hα hτ hV_cont.measurable hV_lb hN1 x ‖y‖
        simp only [besselFKKernelN_def, mul_zero, Real.exp_zero, one_mul] at hle
        rw [besselTransitionDensity_comm _ τ ‖y‖ x, mul_comm M]
        exact mul_le_mul hle (hM x) (abs_nonneg _) (besselTransitionDensity_nonneg hα τ x ‖y‖)
    · exact ae_of_all _ fun x ↦ (tendsto_besselFKKernelN_ho hα hω hτ x ‖y‖).mul tendsto_const_nhds
  have heq : (fun N : ℕ ↦
      ∫ γ, f (γ ⟨τ, hτ.le⟩) * Real.exp (-trapezoidPathSum τ (fun z ↦ ω ^ 2 * z ^ 2 / 2) N γ)
        ∂(besselPathLaw d y)) =ᶠ[atTop]
      fun N : ℕ ↦
        ∫ x, besselFKKernelN ((d : ℝ) / 2 - 1) τ (fun z ↦ ω ^ 2 * z ^ 2 / 2) N x ‖y‖ * f x
          ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1)) :=
    eventually_atTop.mpr ⟨1, fun N hN ↦
      besselPathLaw_trapezoid_eq_integral hd y hτ hV_cont.measurable ⟨0, hV_lb⟩
        hf_cont.measurable ⟨M, hM⟩ hN⟩
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

/-! ### 4. Change-of-Index Formula, Erratum #8 Counterexample, and Sharp Dirichlet Repair
(`\eqref{BesselFK2}`, `\eqref{BesselFK3}`) -/

/-- Speed-measure prefactor identity (Appendix A):
`(m_{B^{(β)}}(x) / m_{B^{(α)}}(x)) * (x / y)^{α - β} = (x * y)^{β - α}` for `x, y > 0`. -/
theorem besselSpeedRatio_mul_pow (α β : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (2 * x ^ (2 * β + 1)) / (2 * x ^ (2 * α + 1)) * (x / y) ^ (α - β) =
      (x * y) ^ (β - α) := by
  rw [mul_div_mul_left _ _ two_ne_zero, ← Real.rpow_sub hx, Real.div_rpow hx.le hy.le,
    Real.mul_rpow hx.le hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le, ← mul_assoc,
    ← Real.rpow_add hx]
  congr 1 <;> congr 1 <;> ring

/-- **Erratum #8 counterexample (`\eqref{BesselFK2}`)**: the unrestricted index-change formula
fails when one process can hit `0` (reflecting `α = -1/2` vs. transient/Dirichlet `β = 1/2`):
at `V = 0, τ = 1, x = 1, y = 1`, `α^2 - β^2 = 0` yet `b_1^{(-1/2)}(1, 1) - b_1^{(1/2)}(1, 1) =
(√(2π))⁻¹ exp (-2) > 0`. -/
theorem erratum_bessel_change_of_index_counterexample :
    ((-1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 0) ∧
      besselTransitionDensity (-1 / 2) 1 1 1 -
          (1 * 1 : ℝ) ^ ((1 / 2 : ℝ) - (-1 / 2 : ℝ)) * besselTransitionDensity (1 / 2) 1 1 1 =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) ∧
      0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) ∧
      besselTransitionDensity (-1 / 2) 1 1 1 ≠
        (1 * 1 : ℝ) ^ ((1 / 2 : ℝ) - (-1 / 2 : ℝ)) * besselTransitionDensity (1 / 2) 1 1 1 := by
  have h1 := besselTransitionDensity_neg_one_half zero_lt_one 1 1
  have h2 := mul_besselTransitionDensity_one_half zero_lt_one 1 1
  have hdiff : besselTransitionDensity (-1 / 2) 1 1 1 -
      (1 * 1 : ℝ) ^ ((1 / 2 : ℝ) - (-1 / 2 : ℝ)) * besselTransitionDensity (1 / 2) 1 1 1 =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
    rw [show (1 * 1 : ℝ) ^ ((1 / 2 : ℝ) - (-1 / 2 : ℝ)) = 1 by norm_num, one_mul,
      show besselTransitionDensity (1 / 2) 1 1 1 =
        1 * 1 * besselTransitionDensity (1 / 2) 1 1 1 by ring, h1, h2]
    norm_num; ring
  have hpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by positivity
  exact ⟨by norm_num, hdiff, hpos, fun h ↦ by linarith⟩

/-- Reflection-principle comparison at `ν = 0` (`α = -1/2` vs. `β = 1/2`): for all `τ > 0` and
`x, y : ℝ`, the Dirichlet/killed-at-`0` kernel `x * y * b_τ^{(1/2)}(x, y)` is strictly smaller
than the reflecting kernel `b_τ^{(-1/2)}(x, y)`, with explicit reflection defect. -/
theorem mul_besselTransitionDensity_one_half_lt_neg_one_half {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    besselTransitionDensity (-1 / 2) τ x y - x * y * besselTransitionDensity (1 / 2) τ x y =
        (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(x + y) ^ 2 / (2 * τ)) ∧
      x * y * besselTransitionDensity (1 / 2) τ x y < besselTransitionDensity (-1 / 2) τ x y := by
  have hdiff : besselTransitionDensity (-1 / 2) τ x y -
      x * y * besselTransitionDensity (1 / 2) τ x y =
      (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(x + y) ^ 2 / (2 * τ)) := by
    rw [besselTransitionDensity_neg_one_half hτ x y, mul_besselTransitionDensity_one_half hτ x y]
    ring
  have hpos : 0 < (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(x + y) ^ 2 / (2 * τ)) := by
    positivity
  exact ⟨hdiff, by linarith⟩

/-- **Sharp Dirichlet/odd gauge semigroup identity (`\eqref{BesselFK3}`, free case)**:
`p_τ^D(x, y) := x * y * b_τ^{(ν + 1/2)}(x, y)` satisfies Chapman–Kolmogorov under
`besselSpeedMeasure (ν - 1/2)` for all `-1/2 < ν` and `0 < τ₁, τ₂`. -/
theorem besselDirichletKernel_add {ν τ₁ τ₂ : ℝ} (hν : -1 / 2 < ν)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x y : ℝ) :
    ∫ z, (x * z * besselTransitionDensity (ν + 1 / 2) τ₂ x z) *
        (z * y * besselTransitionDensity (ν + 1 / 2) τ₁ z y) ∂(besselSpeedMeasure (ν - 1 / 2)) =
      x * y * besselTransitionDensity (ν + 1 / 2) (τ₁ + τ₂) x y := by
  rw [integral_besselSpeedMeasure_eq_setIntegral,
    besselTransitionDensity_add (by linarith : -1 < ν + 1 / 2) hτ₁ hτ₂ x y,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  have hpow : z ^ (2 * (ν + 1 / 2) + 1) = z ^ (2 * (ν - 1 / 2) + 1) * z ^ 2 := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz]; congr 1; push_cast; ring
  rw [smul_eq_mul, hpow]; ring

/-- **Sharp Dirichlet/odd gauge semigroup identity (`\eqref{BesselFK3}`, general `V`)**:
`x * y * besselFKIterKernel (ν + 1/2) ε V n x y` composes under `besselSpeedMeasure (ν - 1/2)`. -/
theorem besselDirichletFKIterKernel_add {ν ε : ℝ} (hν : -1 / 2 < ν) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x y : ℝ) :
    ∫ z, (x * z * besselFKIterKernel (ν + 1 / 2) ε V m x z) *
        (z * y * besselFKIterKernel (ν + 1 / 2) ε V n z y) ∂(besselSpeedMeasure (ν - 1 / 2)) =
      x * y * besselFKIterKernel (ν + 1 / 2) ε V (m + n) x y := by
  rw [integral_besselSpeedMeasure_eq_setIntegral,
    ← besselFKIterKernel_add (by linarith : -1 < ν + 1 / 2) hε hV_meas hV_lb hm hn x y,
    integral_besselSpeedMeasure_eq_setIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  have hpow : z ^ (2 * (ν + 1 / 2) + 1) = z ^ (2 * (ν - 1 / 2) + 1) * z ^ 2 := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz]; congr 1; push_cast; ring
  rw [smul_eq_mul, smul_eq_mul, hpow]; ring

/-- **Sharp Dirichlet/odd gauge semigroup identity (`\eqref{BesselFK3}`, harmonic oscillator)**:
`x * y * besselHOKernel (ν + 1/2) ω τ x y` composes under `besselSpeedMeasure (ν - 1/2)`. -/
theorem besselDirichletHOKernel_add {ν ω τ₁ τ₂ : ℝ} (hν : -1 / 2 < ν) (hω : 0 < ω)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x y : ℝ) :
    ∫ z, (x * z * besselHOKernel (ν + 1 / 2) ω τ₁ x z) *
        (z * y * besselHOKernel (ν + 1 / 2) ω τ₂ z y) ∂(besselSpeedMeasure (ν - 1 / 2)) =
      x * y * besselHOKernel (ν + 1 / 2) ω (τ₁ + τ₂) x y := by
  rw [integral_besselSpeedMeasure_eq_setIntegral,
    ← besselHOKernel_add (by linarith : -1 < ν + 1 / 2) hω hτ₁ hτ₂ x y,
    integral_besselSpeedMeasure_eq_setIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  have hpow : z ^ (2 * (ν + 1 / 2) + 1) = z ^ (2 * (ν - 1 / 2) + 1) * z ^ 2 := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz]; congr 1; push_cast; ring
  rw [smul_eq_mul, smul_eq_mul, hpow]; ring

/-- **Dirichlet/odd harmonic oscillator PDE (`\eqref{BesselFK3}` + `\eqref{BesselFKHO}`)**:
`p_τ^D(x, y) := x * y * besselHOKernel (ν + 1/2) ω τ x y` solves
`∂_τ p^D = (L_B^{(ν - 1/2)} - ν / x^2 - ω^2 x^2 / 2) p^D` for `0 < ω, τ, x, y`. -/
theorem besselDirichletHO_pde (ν : ℝ) {ω τ x y : ℝ} (hω : 0 < ω) (hτ : 0 < τ)
    (hx : 0 < x) (hy : 0 < y) :
    deriv (fun t ↦ x * y * besselHOKernel (ν + 1 / 2) ω t x y) τ =
      besselDiffOp (ν - 1 / 2) (fun z ↦ z * y * besselHOKernel (ν + 1 / 2) ω τ z y) x -
        (ν / x ^ 2 + ω ^ 2 * x ^ 2 / 2) * (x * y * besselHOKernel (ν + 1 / 2) ω τ x y) := by
  have hC2 : ContDiffAt ℝ 2 (fun z ↦ y * besselHOKernel (ν + 1 / 2) ω τ z y) x := by
    let s := Real.sinh (ω * τ); let c := Real.cosh (ω * τ)
    have hs : 0 < s := Real.sinh_pos_iff.mpr (mul_pos hω hτ)
    let a := ω / s; let b := ω * c / s
    have hI_cd : ContDiffAt ℝ 2 (Real.besselI (ν + 1 / 2)) (a * y * x) := by
      have hw : 0 < a * y * x := by positivity
      have han : AnalyticAt ℂ (Complex.besselI ((ν + 1 / 2 : ℝ) : ℂ)) ((a * y * x : ℝ) : ℂ) :=
        Complex.analyticAt_besselI _ (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa)))
      have hre : ContDiffAt ℝ 2 (fun r : ℝ ↦
          (Complex.besselI ((ν + 1 / 2 : ℝ) : ℂ) (r : ℂ)).re) (a * y * x) :=
        Complex.reCLM.contDiff.contDiffAt.comp _
          ((han.contDiffAt.restrict_scalars ℝ).comp _ Complex.ofRealCLM.contDiff.contDiffAt)
      exact hre.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds hw] with r _
        exact (Complex.besselI_ofReal_re (ν + 1 / 2) r).symm)
    have hev : (fun z ↦ y * besselHOKernel (ν + 1 / 2) ω τ z y) =ᶠ[𝓝 x] fun z ↦
        y * ((2 * y ^ (ν + 1 / 2))⁻¹ * a * Real.exp (-(b / 2) * y ^ 2)) *
          (z ^ (-(ν + 1 / 2)) * Real.exp (-(b / 2) * z ^ 2) *
            Real.besselI (ν + 1 / 2) (a * y * z)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with z (hz : 0 < z)
      rw [besselHOKernel_eq_besselI (ν + 1 / 2) hω hτ hz hy, Real.coth_def,
        Real.mul_rpow hz.le hy.le, Real.rpow_neg hz.le,
        show -(ω / 2) * (z ^ 2 + y ^ 2) * (c / s) = -(b / 2) * y ^ 2 + -(b / 2) * z ^ 2 by
          dsimp [b]; ring, Real.exp_add, show ω * z * y / s = a * y * z by dsimp [a]; ring]
      dsimp only [a, s]; field_simp [(Real.rpow_pos_of_pos hz _).ne', hs.ne']
    exact (contDiffAt_const.mul (((contDiffAt_id.rpow_const_of_ne hx.ne').mul
      (Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul (contDiffAt_id.pow 2)))).mul
      (hI_cd.comp _ (contDiffAt_const.mul contDiffAt_id)))).congr_of_eventuallyEq hev
  have hgc := besselDiffOp_gauge_conjugation ν hx.ne' hC2
  have hlin : besselDiffOp (ν + 1 / 2) (fun z ↦ y * besselHOKernel (ν + 1 / 2) ω τ z y) x =
      y * besselDiffOp (ν + 1 / 2) (fun z ↦ besselHOKernel (ν + 1 / 2) ω τ z y) x := by
    have hd1 : deriv (fun z ↦ y * besselHOKernel (ν + 1 / 2) ω τ z y) =
        fun z ↦ y * deriv (fun w ↦ besselHOKernel (ν + 1 / 2) ω τ w y) z :=
      funext fun z ↦ deriv_const_mul_field y (v := fun w ↦ besselHOKernel (ν + 1 / 2) ω τ w y)
    have hd2 : deriv (fun z ↦ y * deriv (fun w ↦ besselHOKernel (ν + 1 / 2) ω τ w y) z) x =
        y * deriv (deriv (fun w ↦ besselHOKernel (ν + 1 / 2) ω τ w y)) x :=
      deriv_const_mul_field y (v := deriv (fun w ↦ besselHOKernel (ν + 1 / 2) ω τ w y))
    rw [besselDiffOp_apply, besselDiffOp_apply, hd1, hd2]; ring
  have hfn : (fun z ↦ z * (y * besselHOKernel (ν + 1 / 2) ω τ z y)) =
      fun z ↦ z * y * besselHOKernel (ν + 1 / 2) ω τ z y := funext fun z ↦ by ring
  rw [hfn] at hgc
  have hdt : deriv (fun t ↦ x * y * besselHOKernel (ν + 1 / 2) ω t x y) τ =
      x * y * deriv (fun t ↦ besselHOKernel (ν + 1 / 2) ω t x y) τ :=
    deriv_const_mul_field (x * y) (v := fun t ↦ besselHOKernel (ν + 1 / 2) ω t x y)
  rw [hdt, besselHO_pde (ν + 1 / 2) hω hτ hx hy]
  linear_combination -hgc - x * hlin

/-- Girsanov drift-exponent identity linking Bessel indices `α` and `β`:
`(α - β) * β + (α - β)^2 / 2 = (α^2 - β^2) / 2`. -/
private lemma besselGirsanov_exponent_algebra (α β : ℝ) :
    (α - β) * β + (α - β) ^ 2 / 2 = (α ^ 2 - β ^ 2) / 2 := by ring

/-- **Positive-path Radon–Nikodym weight identity (`\eqref{BesselFK2}`)**: on any `C^1` strictly
positive path `z : ℝ → ℝ` on `[0, τ]` from `z 0 = y > 0` to `z τ = x > 0`, the Girsanov
exponential weight combined with the speed-measure ratio `m_{B^{(β)}}(x) / m_{B^{(α)}}(x)` equals
`(x * y)^{β - α} exp (-∫_0^τ ((α^2 - β^2) / (2 z(s)^2)) ds)`. -/
theorem besselGirsanovWeight_eq (α β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {z : ℝ → ℝ}
    (hz_pos : ∀ s ∈ Set.Icc (0 : ℝ) τ, 0 < z s)
    (hz_diff : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt z (deriv z s) s)
    (hz'_cont : ContinuousOn (deriv z) (Set.Icc (0 : ℝ) τ)) :
    (2 * (z τ) ^ (2 * β + 1)) / (2 * (z τ) ^ (2 * α + 1)) *
      Real.exp ((α - β) * (∫ s in (0 : ℝ)..τ, deriv z s / z s) -
        ((α ^ 2 - β ^ 2) / 2) * ∫ s in (0 : ℝ)..τ, (z s ^ 2)⁻¹) =
      (z τ * z 0) ^ (β - α) *
        Real.exp (-∫ s in (0 : ℝ)..τ, (α ^ 2 - β ^ 2) / (2 * z s ^ 2)) := by
  have hz0 : 0 < z 0 := hz_pos 0 ⟨le_rfl, hτ⟩
  have hzτ : 0 < z τ := hz_pos τ ⟨hτ, le_rfl⟩
  have hz_cont : ContinuousOn z (Set.Icc (0 : ℝ) τ) := fun s hs ↦
    (hz_diff s hs).continuousAt.continuousWithinAt
  have hlog_int : IntervalIntegrable (fun s ↦ deriv z s / z s) volume 0 τ :=
    (hz'_cont.div hz_cont fun s hs ↦ (hz_pos s hs).ne').intervalIntegrable_of_Icc hτ
  have hftc : ∫ s in (0 : ℝ)..τ, deriv z s / z s = Real.log (z τ / z 0) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.log (z s))
      (fun s hs ↦ by
        rw [Set.uIcc_of_le hτ] at hs; exact (hz_diff s hs).log (hz_pos s hs).ne') hlog_int,
      Real.log_div hzτ.ne' hz0.ne']
  have hpot : ((α ^ 2 - β ^ 2) / 2) * ∫ s in (0 : ℝ)..τ, (z s ^ 2)⁻¹ =
      ∫ s in (0 : ℝ)..τ, (α ^ 2 - β ^ 2) / (2 * z s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hftc, hpot, Real.exp_sub, mul_comm (α - β), ← Real.rpow_def_of_pos (div_pos hzτ hz0),
    div_eq_mul_inv ((z τ / z 0) ^ (α - β)), ← Real.exp_neg, ← mul_assoc,
    besselSpeedRatio_mul_pow α β hzτ hz0]

end Papers.arxiv_2312_12895

end
