module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, Christof Schütte, "Understanding
   recent deep-learning techniques for identifying collective variables of molecular dynamics",
   arXiv:2307.00365 (v1), https://arxiv.org/abs/2307.00365v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ReversibleDiffusion.Basic
public import PaperLib.Probability.ReversibleDiffusion.Ergodicity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Reversible Transfer Operator, Energy Identity, and Spectral Expansion

Formalization under standard Lean axioms of the reversible transfer operator framework from
Section 2.1, Section 2.2, and Appendix A of Zhang and Schütte (`arXiv:2307.00365v1`):

1. **Transition densities and detailed balance**: `IsTransitionDensity` and `IsDetailedBalance`,
   together with bridges from `ProbabilityTheory.HasReversibleTransitionDensity` at lag time
   $\tau > 0$.
2. **Transfer operator and semigroup/conditional-expectation representations**: `transferOp`,
   reduction to the forward transition integral `transferOp_eq_integral` under detailed balance,
   continuous-time diffusion expectation representation `transferOp_eq_expectation_diffusion`, and
   discrete-time stationary Markov conditional expectation `condExp_comp_ae_eq_transferOp`.
3. **Hilbert-space transfer operator on $L^2(\mu)$**: `constOneLp` and the continuous linear
   operator `transferCLM` on `Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)`, with
   almost-everywhere representation `coeFn_transferCLM`, operator-norm contractivity
   `norm_transferCLM_le_one`, symmetry `inner_transferCLM_eq`, self-adjointness
   `isSelfAdjoint_transferCLM`, and unit-constant invariance `transferCLM_one`.
4. **Transfer Dirichlet energy and energy identity**: `transferEnergy`, function-level and
   $L^2(\mu)$ energy identities `transferEnergy_eq_integral_sub` and
   `transferEnergy_lp_eq_inner_sub`, nonnegativity `transferEnergy_nonneg`, and the eigenvalue
   upper bound `eigenvalue_le_one`.
5. **Spectral expansions**: orthonormal eigenbasis expansions `hasSum_transferCLM_pow_sub_mean` for
   $\mathcal{T}^n f - \mathbb{E}_\mu[f]\,\varphi_0$ and `hasSum_transferEnergy_eq` for
   $\mathcal{E}_\tau(f)$.
6. **One-dimensional Gaussian Ornstein–Uhlenbeck witness**: `ouGaussianDensity` and
   `ouTransitionDensity`, certifying `IsTransitionDensity`, `IsDetailedBalance`, and exact
   evaluation of `transferOp` and `transferEnergy` on the first coordinate observable.

## Main declarations

* `Papers.arxiv_2307_00365.IsTransitionDensity`,
  `Papers.arxiv_2307_00365.IsDetailedBalance`,
  `Papers.arxiv_2307_00365.HasReversibleTransitionDensity.isTransitionDensity`,
  `Papers.arxiv_2307_00365.HasReversibleTransitionDensity.isDetailedBalance`.
* `Papers.arxiv_2307_00365.transferOp`,
  `Papers.arxiv_2307_00365.transferOp_eq_integral`,
  `Papers.arxiv_2307_00365.transferOp_eq_expectation_diffusion`,
  `Papers.arxiv_2307_00365.condExp_comp_ae_eq_transferOp`.
* `Papers.arxiv_2307_00365.constOneLp`, `Papers.arxiv_2307_00365.transferCLM`,
  `Papers.arxiv_2307_00365.coeFn_transferCLM`,
  `Papers.arxiv_2307_00365.norm_transferCLM_le_one`,
  `Papers.arxiv_2307_00365.inner_transferCLM_eq`,
  `Papers.arxiv_2307_00365.isSelfAdjoint_transferCLM`,
  `Papers.arxiv_2307_00365.transferCLM_one`.
* `Papers.arxiv_2307_00365.transferEnergy`,
  `Papers.arxiv_2307_00365.transferEnergy_eq_integral_sub`,
  `Papers.arxiv_2307_00365.transferEnergy_lp_eq_inner_sub`,
  `Papers.arxiv_2307_00365.transferEnergy_nonneg`,
  `Papers.arxiv_2307_00365.eigenvalue_le_one`.
* `Papers.arxiv_2307_00365.hasSum_transferCLM_pow_sub_mean`,
  `Papers.arxiv_2307_00365.hasSum_transferEnergy_eq`.
* `Papers.arxiv_2307_00365.ouGaussianDensity`,
  `Papers.arxiv_2307_00365.ouTransitionDensity`,
  `Papers.arxiv_2307_00365.isTransitionDensity_ouTransitionDensity`,
  `Papers.arxiv_2307_00365.isDetailedBalance_ouTransitionDensity`,
  `Papers.arxiv_2307_00365.transferOp_ouTransitionDensity_coord`,
  `Papers.arxiv_2307_00365.transferEnergy_ouTransitionDensity_coord`.

## Source correspondence

`draft.tex`:
* `\label{subsec-operators}`:
  `IsTransitionDensity`, `IsDetailedBalance`, `transferOp`, `transferOp_eq_integral`,
  `transferOp_eq_expectation_diffusion`, `condExp_comp_ae_eq_transferOp`, `transferCLM`,
  `coeFn_transferCLM`, `norm_transferCLM_le_one`, `inner_transferCLM_eq`,
  `isSelfAdjoint_transferCLM`, `transferCLM_one`, `transferEnergy`,
  `transferEnergy_eq_integral_sub`, `transferEnergy_lp_eq_inner_sub`, `transferEnergy_nonneg`,
  `eigenvalue_le_one`.
* `\label{subsec-motivations}`: `hasSum_transferCLM_pow_sub_mean`, `hasSum_transferEnergy_eq`.
* `\label{appsec-proofs}`: proofs of `transferEnergy_eq_integral_sub` and
  `transferEnergy_lp_eq_inner_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_00365

/-! ### 1. Transition Densities and Detailed Balance -/

section TransitionAndDetailedBalance

variable {d : ℕ}

/-- A Markov transition density $p(y \mid x)$ on $\mathbb{R}^d$: pointwise nonnegative,
jointly measurable, and integrating to $1$ in the target variable $y$ for every source state
$x$. -/
def IsTransitionDensity (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ Measurable (Function.uncurry p) ∧ ∀ x, ∫ y, p y x = 1

/-- Definitional unfolding of `IsTransitionDensity`. -/
theorem isTransitionDensity_def (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTransitionDensity p =
      ((∀ x y, 0 ≤ p x y) ∧ Measurable (Function.uncurry p) ∧ ∀ x, ∫ y, p y x = 1) := rfl

/-- Characterization of `IsTransitionDensity`. -/
@[simp, grind =]
theorem isTransitionDensity_iff {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTransitionDensity p ↔
      (∀ x y, 0 ≤ p x y) ∧ Measurable (Function.uncurry p) ∧ ∀ x, ∫ y, p y x = 1 := Iff.rfl

/-- Pointwise nonnegativity from `IsTransitionDensity`. -/
theorem IsTransitionDensity.nonneg {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ p x y := hp.1 x y

/-- Joint measurability of `Function.uncurry p` from `IsTransitionDensity`. -/
theorem IsTransitionDensity.measurable_uncurry
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) : Measurable (Function.uncurry p) := hp.2.1

/-- Unit integral normalization in the target variable from `IsTransitionDensity`. -/
theorem IsTransitionDensity.integral_eq_one
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (x : EuclideanSpace ℝ (Fin d)) : ∫ y, p y x = 1 := hp.2.2 x

/-- Lebesgue integrability of $y \mapsto p(y \mid x)$ from `IsTransitionDensity`. -/
theorem IsTransitionDensity.integrable
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ p y x) volume := by
  by_contra hint
  have h0 := hp.integral_eq_one x
  rw [integral_undef hint] at h0
  exact zero_ne_one h0

/-- Detailed balance condition $p(y \mid x)\,\pi(x) = p(x \mid y)\,\pi(y)$ for a transition
density $p$ with respect to a reference density $\pi$ on $\mathbb{R}^d$. -/
def IsDetailedBalance (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y, p y x * π x = p x y * π y

/-- Definitional unfolding of `IsDetailedBalance`. -/
theorem isDetailedBalance_def (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDetailedBalance p π = ∀ x y, p y x * π x = p x y * π y := rfl

/-- Characterization of `IsDetailedBalance`. -/
@[simp, grind =]
theorem isDetailedBalance_iff {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDetailedBalance p π ↔ ∀ x y, p y x * π x = p x y * π y := Iff.rfl

/-- Bridge from `ProbabilityTheory.HasReversibleTransitionDensity` to `IsDetailedBalance` at
lag time $\tau > 0$ in target-then-source order $(y, x) \mapsto \mathrm{tdens}\,\tau\,x\,y$. -/
theorem HasReversibleTransitionDensity.isDetailedBalance {Ω : Type*} [MeasurableSpace Ω]
    {π : EuclideanSpace ℝ (Fin d) → ℝ} {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdens : ProbabilityTheory.HasReversibleTransitionDensity π P X tdens)
    {τ : ℝ} (hτ : 0 < τ) : IsDetailedBalance (fun y x ↦ tdens τ x y) π :=
  fun x y ↦ hdens.2.2.2.2 τ hτ x y

/-- Bridge from `ProbabilityTheory.HasReversibleTransitionDensity` to `IsTransitionDensity` at
lag time $\tau > 0$. -/
theorem HasReversibleTransitionDensity.isTransitionDensity {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {π a : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ProbabilityTheory.IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : ProbabilityTheory.HasReversibleTransitionDensity π P X tdens)
    {τ : ℝ} (hτ : 0 < τ) : IsTransitionDensity (fun y x ↦ tdens τ x y) := by
  refine ⟨fun x y ↦ (hdens.2.1 τ hτ y x).le, ?_, fun x ↦ ?_⟩
  · exact ((hdens.continuous_at_time hτ).comp continuous_swap).measurable
  · have hlin := hdens.lintegral_tdens_eq_one hdiff hτ x
    have hmeas : AEStronglyMeasurable (fun y ↦ tdens τ x y) volume :=
      (hdens.continuous_snd hτ x).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume] fun y ↦ tdens τ x y :=
      ae_of_all volume fun y ↦ (hdens.2.1 τ hτ x y).le
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hlin, ENNReal.toReal_one]

end TransitionAndDetailedBalance

/-! ### 2. Transfer Operator and Conditional Expectation Representations -/

section TransferOperatorDef

variable {d : ℕ}

/-- Transfer operator
$(\mathcal{T} u)(x) = \pi(x)^{-1} \int_{\mathbb{R}^d} p(x \mid y)\,u(y)\,\pi(y)\,\mathrm{d}y$
associated with transition density $p$ and reference density $\pi$. -/
def transferOp (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (π x)⁻¹ * ∫ y, p x y * u y * π y

/-- Definitional unfolding of `transferOp`. -/
theorem transferOp_def (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π u : EuclideanSpace ℝ (Fin d) → ℝ) :
    transferOp p π u = fun x ↦ (π x)⁻¹ * ∫ y, p x y * u y * π y := rfl

/-- Pointwise evaluation of `transferOp`. -/
@[simp, grind =]
theorem transferOp_apply (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    transferOp p π u x = (π x)⁻¹ * ∫ y, p x y * u y * π y := rfl

/-- Under detailed balance $p(y \mid x)\,\pi(x) = p(x \mid y)\,\pi(y)$, whenever $\pi(x) \ne 0$,
the transfer operator reduces to the forward kernel integral
$(\mathcal{T} u)(x) = \int_{\mathbb{R}^d} p(y \mid x)\,u(y)\,\mathrm{d}y$. -/
theorem transferOp_eq_integral {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hdb : IsDetailedBalance p π)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hπx : π x ≠ 0) :
    transferOp p π u x = ∫ y, p y x * u y := by
  rw [transferOp_apply]
  have hint : (fun y ↦ p x y * u y * π y) = fun y ↦ π x * (p y x * u y) := by
    ext y
    have h := (hdb x y).symm
    calc p x y * u y * π y = (p x y * π y) * u y := by ring
      _ = (p y x * π x) * u y := by rw [h]
      _ = π x * (p y x * u y) := by ring
  rw [hint, integral_const_mul, inv_mul_cancel_left₀ hπx]

/-- Path-expectation representation of the transfer operator for a reversible diffusion: at lag
time $\tau > 0$ and state $x$ with $\pi(x) > 0$, for every measurable observable $u$,
$(\mathcal{T} u)(x) = \int u(X_\tau(\omega))\,\mathrm{d}P_x(\omega)$. -/
theorem transferOp_eq_expectation_diffusion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {π a : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ProbabilityTheory.IsLocalDivFormDiffusion π a ℱ P X)
    (hdens : ProbabilityTheory.HasReversibleTransitionDensity π P X tdens)
    {τ : ℝ} (hτ : 0 < τ) {x : EuclideanSpace ℝ (Fin d)} (hπx : 0 < π x)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable u) :
    transferOp (fun y x ↦ tdens τ x y) π u x = ∫ ω, u (X τ ω) ∂P x := by
  rw [transferOp_eq_integral (HasReversibleTransitionDensity.isDetailedBalance hdens hτ) u hπx.ne']
  have hker := hdens.kernel_eq_withDensity hdiff.measurable_prob hdiff.measurable_X hτ x
  rw [diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X hτ.le] at hker
  rw [← integral_map (hdiff.measurable_X τ).aemeasurable hu.aestronglyMeasurable, hker,
    TauCeti.Probability.integral_withDensity_ofReal
      (hdens.continuous_snd hτ x).measurable.aemeasurable
      (ae_of_all volume fun y ↦ (hdens.2.1 τ hτ x y).le)]
  exact integral_congr_ae (ae_of_all volume fun y ↦ smul_eq_mul _ _)

end TransferOperatorDef

/-! ### 3. Measure Helpers and $L^2(\mu)$ Transfer Operator -/

section MeasureAndL2Helpers

variable {d : ℕ}

/-- Strict positivity of $\int \pi$ for any everywhere strictly positive, integrable density $\pi$
on $\mathbb{R}^d$. -/
theorem integral_pos_of_measurable_pos {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) : 0 < ∫ x, π x := by
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ (hπ_pos x).le) (fun h0 ↦ ?_)
  have hae : π =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all volume fun x ↦ (hπ_pos x).le) hπ_int).mp h0.symm
  have huniv : volume (univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    have hsub : (univ : Set (EuclideanSpace ℝ (Fin d))) = {x | ¬ π x = 0} := by
      ext x; simp [(hπ_pos x).ne']
    rw [hsub]
    exact ae_iff.mp hae
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    (measure_mono_null (subset_univ _) huniv)

/-- `ProbabilityTheory.lebesgueDensityMeasure π` is a probability measure whenever $\pi$ is
everywhere strictly positive and Lebesgue integrable. -/
theorem isProbabilityMeasure_lebesgueDensityMeasure_of_measurable
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    IsProbabilityMeasure (ProbabilityTheory.lebesgueDensityMeasure π) := by
  have hZ : 0 < ∫ y, π y := integral_pos_of_measurable_pos hπ_pos hπ_int
  constructor
  rw [ProbabilityTheory.lebesgueDensityMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint_norm : Integrable (fun x ↦ (∫ y, π y)⁻¹ * π x) volume := hπ_int.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_norm
    (ae_of_all volume fun x ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (hπ_pos x).le),
    integral_const_mul, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

lemma integrable_lebesgueDensityMeasure_iff {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    Integrable g (ProbabilityTheory.lebesgueDensityMeasure π) ↔
      Integrable (fun x ↦ g x * ((∫ y, π y)⁻¹ * π x)) volume := by
  have hZ : 0 < ∫ y, π y := integral_pos_of_measurable_pos hπ_pos hπ_int
  have hρ_meas : Measurable (fun x ↦ (∫ y, π y)⁻¹ * π x) := hπ_meas.const_mul _
  have hρ_nn : ∀ x, 0 ≤ (∫ y, π y)⁻¹ * π x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hZ.le) (hπ_pos x).le
  rw [ProbabilityTheory.lebesgueDensityMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_meas.aemeasurable
      (ae_of_all volume hρ_nn)]
  exact integrable_congr (ae_of_all volume fun x ↦ by simp only [smul_eq_mul, mul_comm])

lemma integral_lebesgueDensityMeasure_eq {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, g x ∂(ProbabilityTheory.lebesgueDensityMeasure π) =
      ∫ x, g x * ((∫ y, π y)⁻¹ * π x) := by
  have hZ : 0 < ∫ y, π y := integral_pos_of_measurable_pos hπ_pos hπ_int
  have hρ_meas : Measurable (fun x ↦ (∫ y, π y)⁻¹ * π x) := hπ_meas.const_mul _
  have hρ_nn : ∀ x, 0 ≤ (∫ y, π y)⁻¹ * π x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hZ.le) (hπ_pos x).le
  rw [ProbabilityTheory.lebesgueDensityMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable
      (ae_of_all volume hρ_nn)]
  exact integral_congr_ae (ae_of_all volume fun x ↦ by simp only [smul_eq_mul, mul_comm])

lemma ae_volume_of_ae_lebesgueDensityMeasure {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : f =ᵐ[ProbabilityTheory.lebesgueDensityMeasure π] g) : f =ᵐ[volume] g := by
  have hZ : 0 < ∫ y, π y := integral_pos_of_measurable_pos hπ_pos hπ_int
  have hac : volume ≪ ProbabilityTheory.lebesgueDensityMeasure π := by
    rw [ProbabilityTheory.lebesgueDensityMeasure_def]
    exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
      (hπ_meas.const_mul _).aemeasurable
      (ae_of_all volume fun x ↦ mul_pos (inv_pos.mpr hZ) (hπ_pos x))
  exact hac.ae_eq hfg

private lemma transferOp_congr_ae {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : f =ᵐ[ProbabilityTheory.lebesgueDensityMeasure π] g) :
    transferOp p π f = transferOp p π g := by
  have hvol : f =ᵐ[volume] g := ae_volume_of_ae_lebesgueDensityMeasure hπ_meas hπ_pos hπ_int hfg
  ext x
  rw [transferOp_apply, transferOp_apply]
  congr 1
  exact integral_congr_ae (hvol.mono fun y hy ↦ by dsimp only; rw [hy])

private lemma measurable_transferOp
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (ProbabilityTheory.lebesgueDensityMeasure π)) :
    Measurable (transferOp p π f) := by
  let f_m : EuclideanSpace ℝ (Fin d) → ℝ := hf.mk f
  have hf_m_meas : Measurable f_m := hf.stronglyMeasurable_mk.measurable
  rw [transferOp_congr_ae hπ_meas hπ_pos hπ_int hf.ae_eq_mk]
  have hsm_prod : StronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p q.1 q.2 * f_m q.2 * π q.2) :=
    ((hp.measurable_uncurry.mul (hf_m_meas.comp measurable_snd)).mul
      (hπ_meas.comp measurable_snd)).stronglyMeasurable
  exact hπ_meas.inv.mul hsm_prod.integral_prod_right'.measurable

private lemma integrable_prod_kernel_mul_density
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h (ProbabilityTheory.lebesgueDensityMeasure π)) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p q.2 q.1 * h q.2 * ((∫ z, π z)⁻¹ * π q.1)) (volume.prod volume) := by
  have hZ : 0 < ∫ z, π z := integral_pos_of_measurable_pos hπ_pos hπ_int
  let c : ℝ := (∫ z, π z)⁻¹
  have hh_vol : Integrable (fun y ↦ h y * (c * π y)) volume :=
    (integrable_lebesgueDensityMeasure_iff hπ_meas hπ_pos hπ_int).mp hh_int
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ p q.2 q.1 * h q.2 * (c * π q.1)
  have hF_eq : F = fun q ↦ p q.1 q.2 * (h q.2 * (c * π q.2)) := by
    ext ⟨x, y⟩
    dsimp only [F]
    have hxy := hdb x y
    calc p y x * h y * (c * π x) = c * (p y x * π x) * h y := by ring
      _ = c * (p x y * π y) * h y := by rw [hxy]
      _ = p x y * (h y * (c * π y)) := by ring
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (((hp.measurable_uncurry.comp measurable_swap).mul (hh_meas.comp measurable_snd)).mul
      ((hπ_meas.comp measurable_fst).const_mul c)).aestronglyMeasurable
  rw [integrable_prod_iff' hF_meas]
  refine ⟨ae_of_all volume fun y ↦ ?_, ?_⟩
  · have hslice : (fun x ↦ F (x, y)) = fun x ↦ p x y * (h y * (c * π y)) := funext fun x ↦
      congrFun hF_eq (x, y)
    rw [hslice]
    exact (hp.integrable y).mul_const (h y * (c * π y))
  · have hnorm_eq : (fun y ↦ ∫ x, ‖F (x, y)‖) = fun y ↦ ‖h y * (c * π y)‖ := by
      ext y
      have hrew : (fun x ↦ ‖F (x, y)‖) = fun x ↦ p x y * ‖h y * (c * π y)‖ := by
        ext x
        rw [congrFun hF_eq (x, y), norm_mul, Real.norm_of_nonneg (hp.nonneg x y)]
      rw [hrew, integral_mul_const, hp.integral_eq_one y, one_mul]
    rw [hnorm_eq]
    exact hh_vol.norm

private lemma integrable_kernel_sq_and_integral
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    (∀ᵐ x ∂(ProbabilityTheory.lebesgueDensityMeasure π),
      Integrable (fun y ↦ p y x * f y ^ 2) volume) ∧
    Integrable (fun x ↦ ∫ y, p y x * f y ^ 2) (ProbabilityTheory.lebesgueDensityMeasure π) ∧
    ∫ x, (∫ y, p y x * f y ^ 2) ∂(ProbabilityTheory.lebesgueDensityMeasure π) =
      ∫ y, f y ^ 2 ∂(ProbabilityTheory.lebesgueDensityMeasure π) := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  have hZ : 0 < ∫ z, π z := integral_pos_of_measurable_pos hπ_pos hπ_int
  let c : ℝ := (∫ z, π z)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hZ
  let f_m : EuclideanSpace ℝ (Fin d) → ℝ := hf.aestronglyMeasurable.mk f
  have hf_m_meas : Measurable f_m := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae_μ : f =ᵐ[μ] f_m := hf.aestronglyMeasurable.ae_eq_mk
  have hf_ae_vol : f =ᵐ[volume] f_m :=
    ae_volume_of_ae_lebesgueDensityMeasure hπ_meas hπ_pos hπ_int hf_ae_μ
  have hf_m_sq_μ : Integrable (fun y ↦ f_m y ^ 2) μ :=
    hf.integrable_sq.congr (hf_ae_μ.mono fun y hy ↦ by dsimp only; rw [hy])
  have hF_prod := integrable_prod_kernel_mul_density hp hdb hπ_meas hπ_pos hπ_int
    (hf_m_meas.pow_const 2) hf_m_sq_μ
  have hae_x_vol : ∀ᵐ x ∂volume, Integrable (fun y ↦ p y x * f y ^ 2) volume := by
    filter_upwards [hF_prod.prod_right_ae] with x hx
    have hcx_ne : (∫ z, π z)⁻¹ * π x ≠ 0 := (mul_pos hc_pos (hπ_pos x)).ne'
    refine (hx.const_mul ((∫ z, π z)⁻¹ * π x)⁻¹).congr (hf_ae_vol.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy]
    field_simp [hcx_ne, (hπ_pos x).ne']
  have hae_x_μ : ∀ᵐ x ∂μ, Integrable (fun y ↦ p y x * f y ^ 2) volume :=
    (withDensity_absolutelyContinuous volume _).ae_le hae_x_vol
  have hint_x_vol : Integrable (fun x ↦ (∫ y, p y x * f y ^ 2) * (c * π x)) volume := by
    refine hF_prod.integral_prod_left.congr (ae_of_all volume fun x ↦ ?_)
    dsimp only [c]
    rw [← integral_mul_const ((∫ z, π z)⁻¹ * π x) (fun y ↦ p y x * f y ^ 2)]
    exact integral_congr_ae (hf_ae_vol.mono fun y hy ↦ by dsimp only; rw [hy])
  have hint_x_μ : Integrable (fun x ↦ ∫ y, p y x * f y ^ 2) μ :=
    (integrable_lebesgueDensityMeasure_iff hπ_meas hπ_pos hπ_int).mpr hint_x_vol
  have heq : ∫ x, (∫ y, p y x * f y ^ 2) ∂μ = ∫ y, f y ^ 2 ∂μ := by
    rw [integral_lebesgueDensityMeasure_eq hπ_meas hπ_pos hπ_int,
      integral_lebesgueDensityMeasure_eq hπ_meas hπ_pos hπ_int]
    have h1 : ∫ x, (∫ y, p y x * f y ^ 2) * (c * π x) =
        ∫ x, ∫ y, p y x * f_m y ^ 2 * ((∫ z, π z)⁻¹ * π x) := by
      refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
      dsimp only [c]
      rw [← integral_mul_const ((∫ z, π z)⁻¹ * π x) (fun y ↦ p y x * f y ^ 2)]
      exact integral_congr_ae (hf_ae_vol.mono fun y hy ↦ by dsimp only; rw [hy])
    have h2 : ∫ y, ∫ x, p y x * f_m y ^ 2 * ((∫ z, π z)⁻¹ * π x) =
        ∫ y, f_m y ^ 2 * ((∫ z, π z)⁻¹ * π y) := by
      refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
      have hrew : (fun x ↦ p y x * f_m y ^ 2 * ((∫ z, π z)⁻¹ * π x)) =
          fun x ↦ p x y * (f_m y ^ 2 * ((∫ z, π z)⁻¹ * π y)) := by
        ext x
        have hxy := hdb x y
        calc p y x * f_m y ^ 2 * ((∫ z, π z)⁻¹ * π x)
            = (∫ z, π z)⁻¹ * (p y x * π x) * f_m y ^ 2 := by ring
          _ = (∫ z, π z)⁻¹ * (p x y * π y) * f_m y ^ 2 := by rw [hxy]
          _ = p x y * (f_m y ^ 2 * ((∫ z, π z)⁻¹ * π y)) := by ring
      simp_rw [hrew]
      rw [integral_mul_const (f_m y ^ 2 * ((∫ z, π z)⁻¹ * π y)) (fun x ↦ p x y),
        hp.integral_eq_one y, one_mul]
    rw [h1, (integral_prod _ hF_prod).symm, integral_prod_symm _ hF_prod, h2]
    exact integral_congr_ae (hf_ae_vol.mono fun y hy ↦ by dsimp only; rw [hy])
  exact ⟨hae_x_μ, hint_x_μ, heq⟩

lemma integrable_kernel_mul_of_memLp
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    ∀ᵐ x ∂(ProbabilityTheory.lebesgueDensityMeasure π),
      Integrable (fun y ↦ p y x * f y) volume := by
  obtain ⟨hsq, _, _⟩ := integrable_kernel_sq_and_integral hp hdb hπ_meas hπ_pos hπ_int hf
  have hf_vol : f =ᵐ[volume] hf.aestronglyMeasurable.mk f :=
    ae_volume_of_ae_lebesgueDensityMeasure hπ_meas hπ_pos hπ_int
      hf.aestronglyMeasurable.ae_eq_mk
  have hf_meas_vol : AEStronglyMeasurable f volume :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable.congr hf_vol.symm
  filter_upwards [hsq] with x hx
  have hmeas : AEStronglyMeasurable (fun y ↦ p y x * f y) volume :=
    ((hp.measurable_uncurry.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mul
      hf_meas_vol
  refine (((hp.integrable x).const_mul (1 / 2)).add (hx.const_mul (1 / 2))).mono' hmeas
    (ae_of_all volume fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  have hpy : 0 ≤ p y x := hp.nonneg y x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpy]
  have h2 : 2 * |f y| ≤ 1 + f y ^ 2 := by
    nlinarith [sq_nonneg (|f y| - 1), sq_abs (f y)]
  linarith [mul_le_mul_of_nonneg_left h2 hpy]

private lemma sq_integral_kernel_mul_le
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h1 : Integrable (fun y ↦ p y x * f y) volume)
    (h2 : Integrable (fun y ↦ p y x * f y ^ 2) volume) :
    (∫ y, p y x * f y) ^ 2 ≤ ∫ y, p y x * f y ^ 2 := by
  let m : ℝ := ∫ y, p y x * f y
  have h0 : Integrable (fun y ↦ p y x) volume := hp.integrable x
  have hnn : 0 ≤ ∫ y, (p y x * f y ^ 2 - 2 * m * (p y x * f y) + m ^ 2 * p y x) := by
    refine integral_nonneg fun y ↦ ?_
    have hid : p y x * f y ^ 2 - 2 * m * (p y x * f y) + m ^ 2 * p y x =
        p y x * (f y - m) ^ 2 := by ring
    rw [hid]
    exact mul_nonneg (hp.nonneg y x) (sq_nonneg _)
  have heq : ∫ y, (p y x * f y ^ 2 - 2 * m * (p y x * f y) + m ^ 2 * p y x) =
      (∫ y, p y x * f y ^ 2) - m ^ 2 := by
    rw [integral_add (f := fun y ↦ p y x * f y ^ 2 - 2 * m * (p y x * f y))
        (g := fun y ↦ m ^ 2 * p y x) (h2.sub (h1.const_mul _)) (h0.const_mul _),
      integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const_mul,
      hp.integral_eq_one x]
    dsimp only [m]
    ring
  linarith

lemma memLp_and_norm_sq_transferOp_le
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    MemLp (transferOp p π f) 2 (ProbabilityTheory.lebesgueDensityMeasure π) ∧
    ∫ x, transferOp p π f x ^ 2 ∂(ProbabilityTheory.lebesgueDensityMeasure π) ≤
      ∫ y, f y ^ 2 ∂(ProbabilityTheory.lebesgueDensityMeasure π) := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  obtain ⟨hsq_ae, hsq_int, hsq_eq⟩ :=
    integrable_kernel_sq_and_integral hp hdb hπ_meas hπ_pos hπ_int hf
  have h1_ae := integrable_kernel_mul_of_memLp hp hdb hπ_meas hπ_pos hπ_int hf
  have hmeas : AEStronglyMeasurable (transferOp p π f) μ :=
    (measurable_transferOp hp hπ_meas hπ_pos hπ_int hf.aestronglyMeasurable).aestronglyMeasurable
  have hle_ae : ∀ᵐ x ∂μ, transferOp p π f x ^ 2 ≤ ∫ y, p y x * f y ^ 2 := by
    filter_upwards [h1_ae, hsq_ae] with x h1 h2
    rw [transferOp_eq_integral hdb f (hπ_pos x).ne']
    exact sq_integral_kernel_mul_le hp h1 h2
  have hsq_op_int : Integrable (fun x ↦ transferOp p π f x ^ 2) μ := by
    refine hsq_int.mono' (hmeas.pow 2) ?_
    filter_upwards [hle_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hmem : MemLp (transferOp p π f) 2 μ :=
    (memLp_two_iff_integrable_sq hmeas).mpr hsq_op_int
  have hint_le : ∫ x, transferOp p π f x ^ 2 ∂μ ≤ ∫ y, f y ^ 2 ∂μ := by
    rw [← hsq_eq]
    exact integral_mono_ae hsq_op_int hsq_int hle_ae
  exact ⟨hmem, hint_le⟩

end MeasureAndL2Helpers

/-! ### 4. Conditional Expectation Representation for Stationary Markov Pairs -/

section ConditionalExpectation

variable {d : ℕ}

/-- Conditional-expectation representation of the transfer operator for a stationary Markov pair
$(X_0, X_1)$ whose joint law has transition density $p(y \mid x)$ over
$\mu = \mathrm{lebesgueDensityMeasure}\,\pi$: for every measurable $\mu$-integrable observable
$u$, $\mathbb{E}[u(X_1) \mid X_0] = (\mathcal{T} u)(X_0)$ almost surely. -/
theorem condExp_comp_ae_eq_transferOp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {X₀ X₁ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hjoint : P.map (fun ω ↦ (X₀ ω, X₁ ω)) =
      ((ProbabilityTheory.lebesgueDensityMeasure π).prod volume).withDensity
        (fun q ↦ ENNReal.ofReal (p q.2 q.1)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u)
    (hu_int : Integrable u (ProbabilityTheory.lebesgueDensityMeasure π)) :
    P[u ∘ X₁ | MeasurableSpace.comap X₀ inferInstance] =ᵐ[P] (transferOp p π u) ∘ X₀ := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_lebesgueDensityMeasure_of_measurable hπ_pos hπ_int
  have hZ : 0 < ∫ z, π z := integral_pos_of_measurable_pos hπ_pos hπ_int
  let c : ℝ := (∫ z, π z)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hZ
  have hm₀ : MeasurableSpace.comap X₀ inferInstance ≤ ‹MeasurableSpace Ω› := hX₀.comap_le
  have hp_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p q.2 q.1) := hp.measurable_uncurry.comp measurable_swap
  have hmap_X₀ : P.map X₀ = μ := by
    have hcomp : X₀ = Prod.fst ∘ (fun ω ↦ (X₀ ω, X₁ ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (hX₀.prodMk hX₁), hjoint]
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply measurable_fst hB,
      withDensity_apply _ (measurable_fst hB),
      ← lintegral_indicator (measurable_fst hB),
      lintegral_prod _ (hp_meas.ennreal_ofReal.indicator (measurable_fst hB)).aemeasurable]
    have hslice : ∀ x, (∫⁻ y, (Prod.fst ⁻¹' B).indicator
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (p q.2 q.1)) (x, y) ∂volume) = B.indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ B
      · simp only [hx, mem_preimage, indicator_of_mem, Pi.one_apply]
        have h1 := ofReal_integral_eq_lintegral_ofReal (hp.integrable x)
          (ae_of_all volume fun y ↦ hp.nonneg y x)
        rw [← h1, hp.integral_eq_one x, ENNReal.ofReal_one]
      · simp [hx]
    simp_rw [hslice, lintegral_indicator_one hB]
    rfl
  have hG_prod := integrable_prod_kernel_mul_density hp hdb hπ_meas hπ_pos hπ_int hu_meas hu_int
  have hG_μ_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.2 * p q.2 q.1) (μ.prod volume) := by
    have hmeas_q : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.2 * p q.2 q.1)
        (μ.prod volume) :=
      ((hu_meas.comp measurable_snd).mul hp_meas).aestronglyMeasurable
    rw [integrable_prod_iff hmeas_q]
    have hae_x : ∀ᵐ x ∂volume, Integrable (fun y ↦ u y * p y x) volume := by
      filter_upwards [hG_prod.prod_right_ae] with x hx
      have hcx_ne : (∫ z, π z)⁻¹ * π x ≠ 0 := (mul_pos hc_pos (hπ_pos x)).ne'
      refine (hx.const_mul ((∫ z, π z)⁻¹ * π x)⁻¹).congr (ae_of_all volume fun y ↦ ?_)
      dsimp only
      field_simp [hcx_ne, (hπ_pos x).ne']
    refine ⟨(withDensity_absolutelyContinuous volume _).ae_le hae_x, ?_⟩
    have hint_norm_vol : Integrable (fun x ↦ (∫ y, ‖u y * p y x‖) * (c * π x)) volume := by
      refine hG_prod.integral_norm_prod_left.congr (ae_of_all volume fun x ↦ ?_)
      dsimp only [c]
      rw [← integral_mul_const ((∫ z, π z)⁻¹ * π x) (fun y ↦ ‖u y * p y x‖)]
      refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
      dsimp only
      have hcx_nn : 0 ≤ (∫ z, π z)⁻¹ * π x := mul_nonneg (inv_nonneg.mpr hZ.le) (hπ_pos x).le
      rw [norm_mul, Real.norm_of_nonneg hcx_nn, mul_comm (p y x)]
    exact (integrable_lebesgueDensityMeasure_iff hπ_meas hπ_pos hπ_int).mpr hint_norm_vol
  have huX₁_int : Integrable (u ∘ X₁) P := by
    have hcomp : u ∘ X₁ = (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.2) ∘
        (fun ω ↦ (X₀ ω, X₁ ω)) := rfl
    have hu2_ae : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u q.2)
        (P.map (fun ω ↦ (X₀ ω, X₁ ω))) :=
      (hu_meas.comp measurable_snd).aestronglyMeasurable
    rw [hcomp, ← integrable_map_measure hu2_ae (hX₀.prodMk hX₁).aemeasurable,
      hjoint, TauCeti.Probability.integrable_withDensity_ofReal_iff hp_meas.aemeasurable
        (ae_of_all (μ.prod volume) fun q ↦ hp.nonneg q.2 q.1)]
    exact hG_μ_prod.congr (ae_of_all (μ.prod volume) fun q ↦ by simp only [smul_eq_mul, mul_comm])
  have hTu_meas : Measurable (transferOp p π u) :=
    measurable_transferOp hp hπ_meas hπ_pos hπ_int hu_meas.aestronglyMeasurable
  have hTu_int : Integrable (transferOp p π u) μ := by
    have hint_vol : Integrable (fun x ↦ transferOp p π u x * (c * π x)) volume := by
      refine hG_prod.integral_prod_left.congr (ae_of_all volume fun x ↦ ?_)
      dsimp only [c]
      rw [transferOp_eq_integral hdb u (hπ_pos x).ne',
        ← integral_mul_const ((∫ z, π z)⁻¹ * π x) (fun y ↦ p y x * u y)]
    exact (integrable_lebesgueDensityMeasure_iff hπ_meas hπ_pos hπ_int).mpr hint_vol
  have hTu_map_int : Integrable (transferOp p π u) (P.map X₀) := by
    rw [hmap_X₀]; exact hTu_int
  have hTuX₀_int : Integrable ((transferOp p π u) ∘ X₀) P :=
    (integrable_map_measure hTu_map_int.aestronglyMeasurable hX₀.aemeasurable).mp hTu_map_int
  have hX₀_comap : @Measurable Ω (EuclideanSpace ℝ (Fin d))
      (MeasurableSpace.comap X₀ inferInstance) inferInstance X₀ :=
    measurable_iff_comap_le.mpr le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀ huX₁_int
    (fun s _ _ ↦ hTuX₀_int.integrableOn) ?_
    (hTu_meas.comp hX₀_comap).stronglyMeasurable.aestronglyMeasurable).symm
  intro s hs _
  obtain ⟨B, hB, rfl⟩ := hs
  have hlhs : ∫ ω in X₀ ⁻¹' B, ((transferOp p π u) ∘ X₀) ω ∂P =
      ∫ x in B, transferOp p π u x ∂μ := by
    change ∫ ω in X₀ ⁻¹' B, transferOp p π u (X₀ ω) ∂P = ∫ x in B, transferOp p π u x ∂μ
    rw [← setIntegral_map hB hTu_map_int.aestronglyMeasurable hX₀.aemeasurable, hmap_X₀]
  have hrhs : ∫ ω in X₀ ⁻¹' B, (u ∘ X₁) ω ∂P = ∫ x in B, transferOp p π u x ∂μ := by
    have hind_pre : (X₀ ⁻¹' B).indicator (u ∘ X₁) =
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B.indicator (fun _ ↦ (1 : ℝ)) q.1 * u q.2) ∘ (fun ω ↦ (X₀ ω, X₁ ω)) := by
      ext ω
      by_cases hω : X₀ ω ∈ B <;> simp [hω]
    have hm_ind : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) q.1 * u q.2) :=
      ((measurable_const.indicator hB).comp measurable_fst).mul (hu_meas.comp measurable_snd)
    have hm_ind_ae : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B.indicator (fun _ ↦ (1 : ℝ)) q.1 * u q.2)
        (P.map (fun ω ↦ (X₀ ω, X₁ ω))) :=
      hm_ind.aestronglyMeasurable
    rw [← integral_indicator (hB.preimage hX₀), hind_pre]
    change ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X₀ ω, X₁ ω).1 * u (X₀ ω, X₁ ω).2 ∂P =
      ∫ x in B, transferOp p π u x ∂μ
    rw [← integral_map (hX₀.prodMk hX₁).aemeasurable hm_ind_ae,
      hjoint, TauCeti.Probability.integral_withDensity_ofReal hp_meas.aemeasurable
        (ae_of_all (μ.prod volume) fun q ↦ hp.nonneg q.2 q.1)]
    have hcongr_q : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p q.2 q.1 • (B.indicator (fun _ ↦ (1 : ℝ)) q.1 * u q.2)) =
        fun q ↦ B.indicator (fun _ ↦ (1 : ℝ)) q.1 * (u q.2 * p q.2 q.1) := by
      ext q; rw [smul_eq_mul]; ring
    rw [hcongr_q]
    have hm_prod_B : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) q.1 * (u q.2 * p q.2 q.1)) :=
      ((measurable_const.indicator hB).comp measurable_fst).mul
        ((hu_meas.comp measurable_snd).mul hp_meas)
    have hprod_B : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) q.1 * (u q.2 * p q.2 q.1)) (μ.prod volume) := by
      refine hG_μ_prod.norm.mono' hm_prod_B.aestronglyMeasurable
        (ae_of_all (μ.prod volume) fun q ↦ ?_)
      by_cases hq : q.1 ∈ B
      · rw [Set.indicator_of_mem hq, one_mul]
      · rw [Set.indicator_of_notMem hq, zero_mul, norm_zero]
        exact norm_nonneg _
    rw [integral_prod _ hprod_B, ← integral_indicator hB]
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    by_cases hx : x ∈ B
    · simp only [hx, indicator_of_mem, one_mul]
      rw [transferOp_eq_integral hdb u (hπ_pos x).ne']
      exact integral_congr_ae (ae_of_all volume fun y ↦ mul_comm _ _)
    · simp [hx]
  exact hlhs.trans hrhs.symm

end ConditionalExpectation

/-! ### 5. Transfer Operator on $L^2(\mu)$ -/

section TransferCLM

variable {d : ℕ}

/-- The constant function $1$ as an element of $L^2(\mu)$ where
$\mu = \mathrm{lebesgueDensityMeasure}\,\pi$. -/
def constOneLp (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π) :=
  have : IsProbabilityMeasure (ProbabilityTheory.lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure_of_measurable hπ_pos hπ_int
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)

/-- Almost-everywhere evaluation of `constOneLp`. -/
theorem coeFn_constOneLp (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    (constOneLp π hπ_pos hπ_int : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      ProbabilityTheory.lebesgueDensityMeasure π] fun _ ↦ 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.lebesgueDensityMeasure π) :=
    isProbabilityMeasure_lebesgueDensityMeasure_of_measurable hπ_pos hπ_int
  exact (memLp_const (1 : ℝ)).coeFn_toLp

/-- Norm of `constOneLp` in $L^2(\mu)$ equals $1$. -/
@[simp]
theorem norm_constOneLp (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    ‖constOneLp π hπ_pos hπ_int‖ = 1 := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_lebesgueDensityMeasure_of_measurable hπ_pos hπ_int
  rw [constOneLp, Lp.norm_toLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (memLp_const 1),
    eLpNorm_const (1 : ℝ) two_ne_zero (IsProbabilityMeasure.ne_zero μ)]
  simp [measure_univ]

/-- Inner product with `constOneLp` computes the expectation $\int f\,\mathrm{d}\mu$. -/
theorem inner_constOneLp_left (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (f : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    ⟪constOneLp π hπ_pos hπ_int, f⟫ =
      ∫ x, f x ∂(ProbabilityTheory.lebesgueDensityMeasure π) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constOneLp π hπ_pos hπ_int] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_one]

/-- Bounded linear transfer operator $\mathcal{T} : L^2(\mu) \to L^2(\mu)$ on
$\mu = \mathrm{lebesgueDensityMeasure}\,\pi$. -/
def transferCLM
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π) →L[ℝ]
      Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦
        (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp f)).1.toLp (transferOp p π f)
       map_add' := fun f g ↦ by
        let μ := ProbabilityTheory.lebesgueDensityMeasure π
        rw [Lp.ext_iff]
        have h1 := (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp (f + g))).1.coeFn_toLp
        have h2 := (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp f)).1.coeFn_toLp
        have h3 := (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp g)).1.coeFn_toLp
        have hf_int := integrable_kernel_mul_of_memLp hp hdb hπ_meas hπ_pos hπ_int (Lp.memLp f)
        have hg_int := integrable_kernel_mul_of_memLp hp hdb hπ_meas hπ_pos hπ_int (Lp.memLp g)
        have hadd_coe := Lp.coeFn_add
          ((memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
            (Lp.memLp f)).1.toLp (transferOp p π f))
          ((memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
            (Lp.memLp g)).1.toLp (transferOp p π g))
        filter_upwards [h1, h2, h3, hadd_coe, hf_int, hg_int] with
          x hx1 hx2 hx3 hadd hfx hgx
        rw [hx1, hadd, Pi.add_apply, hx2, hx3,
          transferOp_eq_integral hdb _ (hπ_pos x).ne',
          transferOp_eq_integral hdb _ (hπ_pos x).ne',
          transferOp_eq_integral hdb _ (hπ_pos x).ne']
        have hcongr : (fun y ↦ p y x * (f + g : Lp ℝ 2 μ) y) =ᵐ[volume]
            fun y ↦ p y x * f y + p y x * g y := by
          filter_upwards [ae_volume_of_ae_lebesgueDensityMeasure hπ_meas hπ_pos hπ_int
            (Lp.coeFn_add f g)] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr, integral_add hfx hgx]
       map_smul' := fun c f ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        have h1 := (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp (c • f))).1.coeFn_toLp
        have h2 := (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp f)).1.coeFn_toLp
        have hsmul_coe := Lp.coeFn_smul c
          ((memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
            (Lp.memLp f)).1.toLp (transferOp p π f))
        filter_upwards [h1, h2, hsmul_coe] with x hx1 hx2 hsmul
        rw [hx1, hsmul, Pi.smul_apply, hx2, smul_eq_mul,
          transferOp_eq_integral hdb _ (hπ_pos x).ne',
          transferOp_eq_integral hdb _ (hπ_pos x).ne', ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_volume_of_ae_lebesgueDensityMeasure hπ_meas hπ_pos hπ_int
          (Lp.coeFn_smul c f)] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring } : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π) →ₗ[ℝ]
        Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π))
    1 fun f ↦ by
      let μ := ProbabilityTheory.lebesgueDensityMeasure π
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      have hcoe := (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
        (Lp.memLp f)).2
      have h1 := (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
        (Lp.memLp f)).1.coeFn_toLp
      have hlhs : ∫ x, ⟪((memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp f)).1.toLp (transferOp p π f) : Lp ℝ 2 μ) x,
          ((memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp f)).1.toLp (transferOp p π f) : Lp ℝ 2 μ) x⟫ ∂μ =
          ∫ x, transferOp p π f x ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h1] with x hx
        rw [hx, RCLike.inner_apply, RCLike.conj_to_real, sq]
      have hrhs : ∫ x, ⟪(f : Lp ℝ 2 μ) x, (f : Lp ℝ 2 μ) x⟫ ∂μ = ∫ x, f x ^ 2 ∂μ := by
        refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, RCLike.conj_to_real, sq]
      change ∫ x, ⟪((memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp f)).1.toLp (transferOp p π f) : Lp ℝ 2 μ) x,
          ((memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int
          (Lp.memLp f)).1.toLp (transferOp p π f) : Lp ℝ 2 μ) x⟫ ∂μ ≤
          ∫ x, ⟪(f : Lp ℝ 2 μ) x, (f : Lp ℝ 2 μ) x⟫ ∂μ
      rw [hlhs, hrhs]
      exact hcoe

/-- Almost-everywhere pointwise action of `transferCLM` agrees with `transferOp`. -/
theorem coeFn_transferCLM
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (f : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    (transferCLM p π hp hdb hπ_meas hπ_pos hπ_int f :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ProbabilityTheory.lebesgueDensityMeasure π]
      transferOp p π f := by
  dsimp only [transferCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int (Lp.memLp f)).1.coeFn_toLp

/-- Operator-norm contractivity $\|\mathcal{T}\| \le 1$ on $L^2(\mu)$. -/
theorem norm_transferCLM_le_one (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    ‖transferCLM p π hp hdb hπ_meas hπ_pos hπ_int‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Symmetry of `transferCLM` in the real $L^2(\mu)$ inner product:
$\langle \mathcal{T} f, g \rangle_\mu = \langle f, \mathcal{T} g \rangle_\mu$. -/
theorem inner_transferCLM_eq (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (f g : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    ⟪transferCLM p π hp hdb hπ_meas hπ_pos hπ_int f, g⟫ =
      ⟪f, transferCLM p π hp hdb hπ_meas hπ_pos hπ_int g⟫ := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  have hZ : 0 < ∫ z, π z := integral_pos_of_measurable_pos hπ_pos hπ_int
  let c : ℝ := (∫ z, π z)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hZ
  let f_m : EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable f).mk f
  let g_m : EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hf_m_meas : Measurable f_m := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hg_m_meas : Measurable g_m := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hf_vol : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f_m :=
    ae_volume_of_ae_lebesgueDensityMeasure hπ_meas hπ_pos hπ_int
      (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_vol : (g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g_m :=
    ae_volume_of_ae_lebesgueDensityMeasure hπ_meas hπ_pos hπ_int
      (Lp.aestronglyMeasurable g).ae_eq_mk
  have hf_sq_μ : Integrable (fun y ↦ f_m y ^ 2) μ :=
    (Lp.memLp f).integrable_sq.congr
      ((Lp.aestronglyMeasurable f).ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy])
  have hg_sq_μ : Integrable (fun x ↦ g_m x ^ 2) μ :=
    (Lp.memLp g).integrable_sq.congr
      ((Lp.aestronglyMeasurable g).ae_eq_mk.mono fun x hx ↦ by dsimp only; rw [hx])
  have hB1 := integrable_prod_kernel_mul_density hp hdb hπ_meas hπ_pos hπ_int
    (hf_m_meas.pow_const 2) hf_sq_μ
  have hB2 := (integrable_prod_kernel_mul_density hp hdb hπ_meas hπ_pos hπ_int
    (hg_m_meas.pow_const 2) hg_sq_μ).swap
  let H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ p q.2 q.1 * f_m q.2 * g_m q.1 * (c * π q.1)
  have hH_symm : ∀ x y, H (x, y) = p x y * g_m x * f_m y * (c * π y) := fun x y ↦ by
    dsimp only [H]
    have h := hdb x y
    calc p y x * f_m y * g_m x * (c * π x)
        = c * (p y x * π x) * f_m y * g_m x := by ring
      _ = c * (p x y * π y) * f_m y * g_m x := by rw [h]
      _ = p x y * g_m x * f_m y * (c * π y) := by ring
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
    ((((hp.measurable_uncurry.comp measurable_swap).mul (hf_m_meas.comp measurable_snd)).mul
      (hg_m_meas.comp measurable_fst)).mul
      ((hπ_meas.comp measurable_fst).const_mul c)).aestronglyMeasurable
  have hH_prod : Integrable H (volume.prod volume) := by
    refine ((hB1.add hB2).const_mul (1 / 2)).mono' hH_meas (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Pi.add_apply, Prod.swap, H]
    have hpy : 0 ≤ p y x := hp.nonneg y x
    have hcx : 0 ≤ c * π x := mul_nonneg hc_pos.le (hπ_pos x).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpy, abs_of_nonneg hcx]
    have hfg : 2 * (|f_m y| * |g_m x|) ≤ f_m y ^ 2 + g_m x ^ 2 := by
      nlinarith [sq_nonneg (|f_m y| - |g_m x|), sq_abs (f_m y), sq_abs (g_m x)]
    have h1 : p y x * |f_m y| * |g_m x| * (c * π x) =
        (1 / 2) * (2 * (|f_m y| * |g_m x|)) * (p y x * (c * π x)) := by ring
    have h2 : (1 / 2) * (f_m y ^ 2 + g_m x ^ 2) * (p y x * (c * π x)) =
        (1 / 2) * (p y x * f_m y ^ 2 * ((∫ z, π z)⁻¹ * π x) +
          p x y * g_m x ^ 2 * ((∫ z, π z)⁻¹ * π y)) := by
      have hxy := hdb x y
      dsimp only [c]
      calc (1 / 2) * (f_m y ^ 2 + g_m x ^ 2) * (p y x * ((∫ z, π z)⁻¹ * π x))
          = (1 / 2) * (p y x * f_m y ^ 2 * ((∫ z, π z)⁻¹ * π x) +
              g_m x ^ 2 * ((∫ z, π z)⁻¹ * (p y x * π x))) := by ring
        _ = (1 / 2) * (p y x * f_m y ^ 2 * ((∫ z, π z)⁻¹ * π x) +
              g_m x ^ 2 * ((∫ z, π z)⁻¹ * (p x y * π y))) := by rw [hxy]
        _ = (1 / 2) * (p y x * f_m y ^ 2 * ((∫ z, π z)⁻¹ * π x) +
              p x y * g_m x ^ 2 * ((∫ z, π z)⁻¹ * π y)) := by ring
    dsimp only [Function.comp_def, Prod.swap]
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfg (by norm_num))
      (mul_nonneg hpy hcx)
  have hlhs : ⟪transferCLM p π hp hdb hπ_meas hπ_pos hπ_int f, g⟫ = ∫ x, ∫ y, H (x, y) := by
    rw [MeasureTheory.L2.inner_def]
    have h1 : ∫ x, ⟪(transferCLM p π hp hdb hπ_meas hπ_pos hπ_int f : Lp ℝ 2 μ) x,
        (g : Lp ℝ 2 μ) x⟫ ∂μ = ∫ x, transferOp p π f x * g x ∂μ := by
      refine integral_congr_ae ((coeFn_transferCLM p π hp hdb hπ_meas hπ_pos hπ_int f).mono
        fun x hx ↦ ?_)
      dsimp only
      rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [h1, integral_lebesgueDensityMeasure_eq hπ_meas hπ_pos hπ_int]
    refine integral_congr_ae (hg_vol.mono fun x hx ↦ ?_)
    dsimp only
    rw [transferOp_eq_integral hdb (f : EuclideanSpace ℝ (Fin d) → ℝ) (hπ_pos x).ne', hx,
      ← integral_mul_const (g_m x) (fun y ↦ p y x * f y),
      ← integral_mul_const ((∫ z, π z)⁻¹ * π x) (fun y ↦ p y x * f y * g_m x)]
    exact integral_congr_ae (hf_vol.mono fun y hy ↦ by dsimp only [H, c]; rw [hy])
  have hrhs : ⟪f, transferCLM p π hp hdb hπ_meas hπ_pos hπ_int g⟫ = ∫ y, ∫ x, H (x, y) := by
    rw [MeasureTheory.L2.inner_def]
    have h1 : ∫ y, ⟪(f : Lp ℝ 2 μ) y,
        (transferCLM p π hp hdb hπ_meas hπ_pos hπ_int g : Lp ℝ 2 μ) y⟫ ∂μ =
        ∫ y, transferOp p π g y * f y ∂μ := by
      refine integral_congr_ae ((coeFn_transferCLM p π hp hdb hπ_meas hπ_pos hπ_int g).mono
        fun y hy ↦ ?_)
      dsimp only
      rw [hy, RCLike.inner_apply, RCLike.conj_to_real]
    rw [h1, integral_lebesgueDensityMeasure_eq hπ_meas hπ_pos hπ_int]
    refine integral_congr_ae (hf_vol.mono fun y hy ↦ ?_)
    dsimp only
    rw [transferOp_eq_integral hdb (g : EuclideanSpace ℝ (Fin d) → ℝ) (hπ_pos y).ne', hy,
      ← integral_mul_const (f_m y) (fun x ↦ p x y * g x),
      ← integral_mul_const ((∫ z, π z)⁻¹ * π y) (fun x ↦ p x y * g x * f_m y)]
    exact integral_congr_ae (hg_vol.mono fun x hx ↦ by dsimp only [c]; rw [hH_symm x y, hx])
  rw [hlhs, hrhs, (integral_prod _ hH_prod).symm, integral_prod_symm _ hH_prod]

/-- Self-adjointness of `transferCLM` on $L^2(\mu)$. -/
theorem isSelfAdjoint_transferCLM (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    IsSelfAdjoint (transferCLM p π hp hdb hπ_meas hπ_pos hπ_int) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (inner_transferCLM_eq p π hp hdb hπ_meas hπ_pos hπ_int)

/-- The constant function $1 \in L^2(\mu)$ is fixed by `transferCLM`. -/
theorem transferCLM_one (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    transferCLM p π hp hdb hπ_meas hπ_pos hπ_int (constOneLp π hπ_pos hπ_int) =
      constOneLp π hπ_pos hπ_int := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  rw [Lp.ext_iff]
  have h1 := coeFn_transferCLM p π hp hdb hπ_meas hπ_pos hπ_int (constOneLp π hπ_pos hπ_int)
  have h2 := coeFn_constOneLp π hπ_pos hπ_int
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, transferOp_eq_integral hdb _ (hπ_pos x).ne']
  have hcongr : (fun y ↦ p y x * (constOneLp π hπ_pos hπ_int : Lp ℝ 2 μ) y) =ᵐ[volume]
      fun y ↦ p y x := by
    filter_upwards [ae_volume_of_ae_lebesgueDensityMeasure hπ_meas hπ_pos hπ_int h2] with y hy
    rw [hy, mul_one]
  rw [integral_congr_ae hcongr, hp.integral_eq_one x]

end TransferCLM

/-! ### 6. Transfer Dirichlet Energy and Energy Identity -/

section TransferEnergy

variable {d : ℕ}

/-- Transfer-operator Dirichlet energy
$\mathcal{E}_\tau(f) = \frac{1}{2} \int_{\mathbb{R}^d} \int_{\mathbb{R}^d}
(f(y) - f(x))^2\,p(y \mid x)\,\mathrm{d}y\,\mathrm{d}\mu(x)$. -/
def transferEnergy (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∫ x, (∫ y, (f y - f x) ^ 2 * p y x)
    ∂(ProbabilityTheory.lebesgueDensityMeasure π)

/-- Definitional unfolding of `transferEnergy`. -/
theorem transferEnergy_def (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π f : EuclideanSpace ℝ (Fin d) → ℝ) :
    transferEnergy p π f =
      (2 : ℝ)⁻¹ * ∫ x, (∫ y, (f y - f x) ^ 2 * p y x)
        ∂(ProbabilityTheory.lebesgueDensityMeasure π) := rfl

/-- Energy identity for $L^2(\mu)$ functions:
$\mathcal{E}_\tau(f) = \int_{\mathbb{R}^d} (f(x) - \mathcal{T} f(x))\,f(x)\,\mathrm{d}\mu(x)$. -/
theorem transferEnergy_eq_integral_sub
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    transferEnergy p π f =
      ∫ x, (f x - transferOp p π f x) * f x ∂(ProbabilityTheory.lebesgueDensityMeasure π) := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  obtain ⟨hsq_ae, hsq_int, hsq_eq⟩ :=
    integrable_kernel_sq_and_integral hp hdb hπ_meas hπ_pos hπ_int hf
  have h1_ae := integrable_kernel_mul_of_memLp hp hdb hπ_meas hπ_pos hπ_int hf
  obtain ⟨hop_mem, _⟩ := memLp_and_norm_sq_transferOp_le hp hdb hπ_meas hπ_pos hπ_int hf
  have hf_sq_int : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have hf_op_int : Integrable (fun x ↦ f x * transferOp p π f x) μ :=
    memLp_one_iff_integrable.mp (hf.mul hop_mem)
  have h2op : Integrable (fun x ↦ 2 * f x * transferOp p π f x) μ := by
    simpa only [mul_assoc] using hf_op_int.const_mul 2
  have hslice_eq : ∀ᵐ x ∂μ,
      (∫ y, (f y - f x) ^ 2 * p y x) =
        (∫ y, p y x * f y ^ 2) - 2 * f x * transferOp p π f x + f x ^ 2 := by
    filter_upwards [h1_ae, hsq_ae] with x h1 h2
    have h0 := hp.integrable x
    have hrew : (fun y ↦ (f y - f x) ^ 2 * p y x) =
        fun y ↦ p y x * f y ^ 2 - 2 * f x * (p y x * f y) + f x ^ 2 * p y x := by ext y; ring
    rw [hrew, integral_add (f := fun y ↦ p y x * f y ^ 2 - 2 * f x * (p y x * f y))
        (g := fun y ↦ f x ^ 2 * p y x) (h2.sub (h1.const_mul _)) (h0.const_mul _),
      integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const_mul,
      hp.integral_eq_one x, ← transferOp_eq_integral hdb f (hπ_pos x).ne']
    ring
  have houter_eq :
      ∫ x, (∫ y, (f y - f x) ^ 2 * p y x) ∂μ =
        ∫ x, ((∫ y, p y x * f y ^ 2) - 2 * f x * transferOp p π f x + f x ^ 2) ∂μ :=
    integral_congr_ae hslice_eq
  have h2eq : (∫ x, 2 * f x * transferOp p π f x ∂μ) = 2 * ∫ x, f x * transferOp p π f x ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all μ fun x ↦ by ring)
  rw [transferEnergy_def, houter_eq,
    integral_add (f := fun x ↦ (∫ y, p y x * f y ^ 2) - 2 * f x * transferOp p π f x)
      (g := fun x ↦ f x ^ 2) (hsq_int.sub h2op) hf_sq_int,
    integral_sub hsq_int h2op, h2eq, hsq_eq]
  have hsub_eq :
      ∫ x, (f x - transferOp p π f x) * f x ∂μ =
        (∫ x, f x ^ 2 ∂μ) - ∫ x, f x * transferOp p π f x ∂μ := by
    have hrew : (fun x ↦ (f x - transferOp p π f x) * f x) =
        fun x ↦ f x ^ 2 - f x * transferOp p π f x := by ext x; ring
    rw [hrew, integral_sub hf_sq_int hf_op_int]
  rw [hsub_eq]; ring

/-- Inner-product energy identity on $L^2(\mu)$:
$\mathcal{E}_\tau(f) = \langle f - \mathcal{T} f, f \rangle_\mu$. -/
theorem transferEnergy_lp_eq_inner_sub
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (f : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    transferEnergy p π f = ⟪f - transferCLM p π hp hdb hπ_meas hπ_pos hπ_int f, f⟫ := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  rw [transferEnergy_eq_integral_sub hp hdb hπ_meas hπ_pos hπ_int (Lp.memLp f),
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have h1 := Lp.coeFn_sub f (transferCLM p π hp hdb hπ_meas hπ_pos hπ_int f)
  have h2 := coeFn_transferCLM p π hp hdb hπ_meas hπ_pos hπ_int f
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, Pi.sub_apply, hx2, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- Nonnegativity of the transfer-operator Dirichlet energy $\mathcal{E}_\tau(f) \ge 0$. -/
theorem transferEnergy_nonneg {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (π f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ transferEnergy p π f := by
  rw [transferEnergy_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun x ↦ integral_nonneg fun y ↦
    mul_nonneg (sq_nonneg _) (hp_nn y x))

/-- Every real eigenvalue $\nu$ of `transferCLM` satisfies $\nu \le 1$. -/
theorem eigenvalue_le_one {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {φ : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)} {ν : ℝ}
    (hφ_eig : transferCLM p π hp hdb hπ_meas hπ_pos hπ_int φ = ν • φ)
    (hφ_norm : ‖φ‖ = 1) : ν ≤ 1 := by
  have hnn : 0 ≤ transferEnergy p π φ := transferEnergy_nonneg hp.nonneg π φ
  have hsub : φ - ν • φ = (1 - ν) • φ := by rw [sub_smul, one_smul]
  rw [transferEnergy_lp_eq_inner_sub p π hp hdb hπ_meas hπ_pos hπ_int φ, hφ_eig, hsub,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hφ_norm, one_pow,
    mul_one] at hnn
  linarith

end TransferEnergy

/-! ### 7. Spectral Expansion of $\mathcal{T}^n f$ and $\mathcal{E}_\tau(f)$ -/

section SpectralExpansion

variable {d : ℕ}

/-- In an orthonormal eigenbasis $(\varphi_k)_{k \in \mathbb{N}}$ of $L^2(\mu)$ with
$\varphi_0 = \mathbf{1}$, the eigenvalue $\nu_0$ associated with $\varphi_0$ equals $1$. -/
theorem nu_zero_eq_one (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)))
    (hφ0 : φ 0 = constOneLp π hπ_pos hπ_int) {ν₀ : ℝ}
    (heig0 : transferCLM p π hp hdb hπ_meas hπ_pos hπ_int (φ 0) = ν₀ • φ 0) : ν₀ = 1 := by
  have h1 : ν₀ • constOneLp π hπ_pos hπ_int = (1 : ℝ) • constOneLp π hπ_pos hπ_int := by
    calc ν₀ • constOneLp π hπ_pos hπ_int
        = ν₀ • φ 0 := by rw [hφ0]
      _ = transferCLM p π hp hdb hπ_meas hπ_pos hπ_int (φ 0) := heig0.symm
      _ = transferCLM p π hp hdb hπ_meas hπ_pos hπ_int (constOneLp π hπ_pos hπ_int) := by rw [hφ0]
      _ = constOneLp π hπ_pos hπ_int := transferCLM_one p π hp hdb hπ_meas hπ_pos hπ_int
      _ = (1 : ℝ) • constOneLp π hπ_pos hπ_int := (one_smul ℝ _).symm
  have hne : constOneLp π hπ_pos hπ_int ≠ 0 := by
    intro hz
    have hn := norm_constOneLp π hπ_pos hπ_int
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  exact smul_left_injective ℝ hne h1

private lemma inner_eigenbasis_pow_eq
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    {ψ : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)} {ν : ℝ}
    (heig : transferCLM p π hp hdb hπ_meas hπ_pos hπ_int ψ = ν • ψ)
    (f : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)) (n : ℕ) :
    ⟪ψ, (transferCLM p π hp hdb hπ_meas hπ_pos hπ_int ^ n) f⟫ = ⟪ψ, f⟫ * ν ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change ⟪ψ, (transferCLM p π hp hdb hπ_meas hπ_pos hπ_int)
      ((transferCLM p π hp hdb hπ_meas hπ_pos hπ_int ^ n) f)⟫ = ⟪ψ, f⟫ * ν ^ (n + 1)
    rw [← inner_transferCLM_eq p π hp hdb hπ_meas hπ_pos hπ_int ψ _, heig,
      inner_smul_left, RCLike.conj_to_real, ih, pow_succ']
    ring

/-- Spectral expansion of $\mathcal{T}^n f - \mathbb{E}_\mu[f]\,\varphi_0$ in an orthonormal
eigenbasis $(\varphi_k)_{k \in \mathbb{N}}$ of $L^2(\mu)$ with $\varphi_0 = \mathbf{1}$ and
$\mathcal{T}\varphi_k = \nu_k \varphi_k$. -/
theorem hasSum_transferCLM_pow_sub_mean
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)))
    (hφ0 : φ 0 = constOneLp π hπ_pos hπ_int) (nu : ℕ → ℝ)
    (heig : ∀ k : ℕ, transferCLM p π hp hdb hπ_meas hπ_pos hπ_int (φ k) = nu k • φ k)
    (f : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)) (n : ℕ) :
    HasSum
      (fun i : ℕ ↦ (⟪φ (i + 1), f⟫ * nu (i + 1) ^ n) • φ (i + 1))
      ((transferCLM p π hp hdb hπ_meas hπ_pos hπ_int ^ n) f -
        (∫ x, f x ∂(ProbabilityTheory.lebesgueDensityMeasure π)) • φ 0) := by
  let T := transferCLM p π hp hdb hπ_meas hπ_pos hπ_int
  have hnu0 : nu 0 = 1 := nu_zero_eq_one p π hp hdb hπ_meas hπ_pos hπ_int φ hφ0 (heig 0)
  have hrepr : HasSum (fun k : ℕ ↦ (⟪φ k, f⟫ * nu k ^ n) • φ k) ((T ^ n) f) := by
    have hr := φ.hasSum_repr ((T ^ n) f)
    refine hr.congr_fun fun k ↦ ?_
    rw [φ.repr_apply_apply, inner_eigenbasis_pow_eq p π hp hdb hπ_meas hπ_pos hπ_int (heig k) f n]
  have hshift := (hasSum_nat_add_iff' 1).mpr hrepr
  have h0 : (⟪φ 0, f⟫ * nu 0 ^ n) • φ 0 =
      (∫ x, f x ∂(ProbabilityTheory.lebesgueDensityMeasure π)) • φ 0 := by
    rw [hnu0, one_pow, mul_one, hφ0, inner_constOneLp_left]
  simpa [Finset.sum_range_one, h0] using hshift

/-- Spectral expansion of the transfer Dirichlet energy $\mathcal{E}_\tau(f)$ in an orthonormal
eigenbasis $(\varphi_k)_{k \in \mathbb{N}}$ of $L^2(\mu)$ with $\varphi_0 = \mathbf{1}$ and
$\mathcal{T}\varphi_k = \nu_k \varphi_k$. -/
theorem hasSum_transferEnergy_eq
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)))
    (hφ0 : φ 0 = constOneLp π hπ_pos hπ_int) (nu : ℕ → ℝ)
    (heig : ∀ k : ℕ, transferCLM p π hp hdb hπ_meas hπ_pos hπ_int (φ k) = nu k • φ k)
    (f : Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)) :
    HasSum
      (fun i : ℕ ↦ (1 - nu (i + 1)) * ⟪φ (i + 1), f⟫ ^ 2)
      (transferEnergy p π f) := by
  let μ := ProbabilityTheory.lebesgueDensityMeasure π
  let T := transferCLM p π hp hdb hπ_meas hπ_pos hπ_int
  have hnu0 : nu 0 = 1 := nu_zero_eq_one p π hp hdb hπ_meas hπ_pos hπ_int φ hφ0 (heig 0)
  rw [transferEnergy_lp_eq_inner_sub p π hp hdb hπ_meas hπ_pos hπ_int f]
  have hrepr : HasSum (fun k : ℕ ↦ ⟪φ k, f - T f⟫ • φ k) (f - T f) := by
    have hr := φ.hasSum_repr (f - T f)
    refine hr.congr_fun fun k ↦ ?_
    rw [φ.repr_apply_apply]
  have hinner_sum : HasSum (fun k : ℕ ↦ (1 - nu k) * ⟪φ k, f⟫ ^ 2) ⟪f - T f, f⟫ := by
    have hL := ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)) f).hasSum hrepr
    have hlim : ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)) f) (f - T f) = ⟪f - T f, f⟫ := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hlim] at hL
    refine hL.congr_fun fun k ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_comm f (φ k),
      inner_sub_right, ← inner_transferCLM_eq p π hp hdb hπ_meas hπ_pos hπ_int (φ k) f,
      heig k, inner_smul_left, RCLike.conj_to_real, real_inner_comm (φ k) f]
    ring
  have hshift := (hasSum_nat_add_iff' 1).mpr hinner_sum
  have h0 : (1 - nu 0) * ⟪φ 0, f⟫ ^ 2 = 0 := by rw [hnu0, sub_self, zero_mul]
  simpa [Finset.sum_range_one, h0] using hshift

end SpectralExpansion

/-! ### 8. Concrete 1D Gaussian Ornstein–Uhlenbeck Transition Kernel Witness -/

section OrnsteinUhlenbeckWitness

/-- Unnormalized standard Gaussian stationary density $\pi(x) = \exp(-x_0^2 / 2)$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def ouGaussianDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.exp (-(x 0 ^ 2) / 2)

/-- Definitional unfolding of `ouGaussianDensity`. -/
theorem ouGaussianDensity_def (x : EuclideanSpace ℝ (Fin 1)) :
    ouGaussianDensity x = Real.exp (-(x 0 ^ 2) / 2) := rfl

/-- Pointwise evaluation of `ouGaussianDensity`. -/
@[simp, grind =]
theorem ouGaussianDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    ouGaussianDensity x = Real.exp (-(x 0 ^ 2) / 2) := rfl

/-- One-dimensional Ornstein–Uhlenbeck transition density at lag time $\tau > 0$:
$$p_\tau(y \mid x) = \frac{1}{\sqrt{2\pi(1 - e^{-2\tau})}}
\exp\!\left(-\frac{(y_0 - e^{-\tau} x_0)^2}{2(1 - e^{-2\tau})}\right)$$
for $\tau > 0$, and $0$ for $\tau \le 0$. -/
def ouTransitionDensity (τ : ℝ) (y x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 < τ then
    (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * τ))))⁻¹ *
      Real.exp (-((y 0 - Real.exp (-τ) * x 0) ^ 2) / (2 * (1 - Real.exp (-2 * τ))))
  else 0

/-- Definitional unfolding of `ouTransitionDensity`. -/
theorem ouTransitionDensity_def (τ : ℝ) (y x : EuclideanSpace ℝ (Fin 1)) :
    ouTransitionDensity τ y x =
      if 0 < τ then
        (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * τ))))⁻¹ *
          Real.exp (-((y 0 - Real.exp (-τ) * x 0) ^ 2) / (2 * (1 - Real.exp (-2 * τ))))
      else 0 := rfl

/-- Pointwise evaluation of `ouTransitionDensity` for $\tau > 0$. -/
@[simp]
theorem ouTransitionDensity_of_pos {τ : ℝ} (hτ : 0 < τ)
    (y x : EuclideanSpace ℝ (Fin 1)) :
    ouTransitionDensity τ y x =
      (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * τ))))⁻¹ *
        Real.exp (-((y 0 - Real.exp (-τ) * x 0) ^ 2) / (2 * (1 - Real.exp (-2 * τ)))) := by
  simp [ouTransitionDensity_def, hτ]

private def realToFin1Equiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma measurePreserving_realToFin1Equiv :
    MeasurePreserving realToFin1Equiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma integral_fin1_eq (g : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 1), g (x 0)) = ∫ t : ℝ, g t := by
  rw [← measurePreserving_realToFin1Equiv.integral_comp']
  rfl

private lemma ouGaussianDensity_eq_gaussianPDFReal (t : ℝ) :
    Real.exp (-(t ^ 2) / 2) = √(2 * Real.pi) * gaussianPDFReal 0 1 t := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

private lemma ouTransitionDensity_eq_gaussianPDFReal {τ : ℝ} (hτ : 0 < τ)
    (y x : EuclideanSpace ℝ (Fin 1)) :
    ouTransitionDensity τ y x =
      gaussianPDFReal (Real.exp (-τ) * x 0) (Real.toNNReal (1 - Real.exp (-2 * τ))) (y 0) := by
  have hvar : 0 ≤ 1 - Real.exp (-2 * τ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  rw [ouTransitionDensity_of_pos hτ, gaussianPDFReal_def, Real.coe_toNNReal _ hvar]

/-- Continuity and measurability of `ouGaussianDensity`. -/
theorem continuous_ouGaussianDensity : Continuous ouGaussianDensity := by
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact Real.continuous_exp.comp ((hcoord.pow 2).neg.div_const 2)

/-- Lebesgue integrability and exact total mass $\int \mathrm{ouGaussianDensity} = \sqrt{2\pi}$. -/
theorem integrable_and_integral_ouGaussianDensity :
    Integrable ouGaussianDensity volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 1), ouGaussianDensity x = √(2 * Real.pi) := by
  have hint : Integrable ouGaussianDensity volume := by
    rw [← measurePreserving_realToFin1Equiv.integrable_comp_emb
      realToFin1Equiv.measurableEmbedding]
    refine ((integrable_gaussianPDFReal 0 1).const_mul √(2 * Real.pi)).congr
      (ae_of_all volume fun t ↦ ?_)
    simp only [Function.comp_def, ouGaussianDensity_apply]
    have h0 : (realToFin1Equiv t) 0 = t := rfl
    rw [h0, ouGaussianDensity_eq_gaussianPDFReal]
  refine ⟨hint, ?_⟩
  rw [show (∫ x : EuclideanSpace ℝ (Fin 1), ouGaussianDensity x) =
      ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-(x 0 ^ 2) / 2) from rfl,
    integral_fin1_eq (fun t ↦ Real.exp (-(t ^ 2) / 2))]
  simp_rw [ouGaussianDensity_eq_gaussianPDFReal]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]

/-- For every $\tau > 0$, `ouTransitionDensity τ` is a valid Markov transition density on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isTransitionDensity_ouTransitionDensity {τ : ℝ} (hτ : 0 < τ) :
    IsTransitionDensity (ouTransitionDensity τ) := by
  have hvar_pos : 0 < 1 - Real.exp (-2 * τ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hv_ne : Real.toNNReal (1 - Real.exp (-2 * τ)) ≠ 0 :=
    mt Real.toNNReal_eq_zero.mp (not_le.mpr hvar_pos)
  refine ⟨fun x y ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [ouTransitionDensity_of_pos hτ]; positivity
  · have hcont : Continuous (Function.uncurry (ouTransitionDensity τ)) := by
      have hfst : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          q.1 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
      have hsnd : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          q.2 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
      have heq : Function.uncurry (ouTransitionDensity τ) = fun q :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * τ))))⁻¹ *
            Real.exp (-((q.1 0 - Real.exp (-τ) * q.2 0) ^ 2) /
              (2 * (1 - Real.exp (-2 * τ)))) := by
        ext q; exact ouTransitionDensity_of_pos hτ q.1 q.2
      rw [heq]
      exact continuous_const.mul (Real.continuous_exp.comp
        (((hfst.sub (continuous_const.mul hsnd)).pow 2).neg.div_const _))
    exact hcont.measurable
  · have hrew : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ouTransitionDensity τ y x) =
        fun y ↦ gaussianPDFReal (Real.exp (-τ) * x 0)
          (Real.toNNReal (1 - Real.exp (-2 * τ))) (y 0) :=
      funext fun y ↦ ouTransitionDensity_eq_gaussianPDFReal hτ y x
    rw [hrew, integral_fin1_eq (gaussianPDFReal (Real.exp (-τ) * x 0) _),
      integral_gaussianPDFReal_eq_one _ hv_ne]

/-- For every $\tau > 0$, `ouTransitionDensity τ` satisfies detailed balance with respect to
`ouGaussianDensity`. -/
theorem isDetailedBalance_ouTransitionDensity {τ : ℝ} (hτ : 0 < τ) :
    IsDetailedBalance (ouTransitionDensity τ) ouGaussianDensity := by
  intro x y
  have hvar_ne : 1 - Real.exp (-2 * τ) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  rw [ouTransitionDensity_of_pos hτ, ouTransitionDensity_of_pos hτ,
    ouGaussianDensity_apply, ouGaussianDensity_apply]
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  have hexp2 : Real.exp (-(τ * 2)) = Real.exp (-τ) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hvar_ne' : 1 - Real.exp (-(τ * 2)) ≠ 0 := by simpa [mul_comm] using hvar_ne
  field_simp [hvar_ne']
  rw [hexp2]; ring

/-- On the first coordinate observable $f(x) = x_0$, the Ornstein–Uhlenbeck transfer operator
acts as multiplication by $e^{-\tau}$: $(\mathcal{T} f)(x) = e^{-\tau} x_0$. -/
theorem transferOp_ouTransitionDensity_coord {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    transferOp (ouTransitionDensity τ) ouGaussianDensity (fun y ↦ y 0) x =
      Real.exp (-τ) * x 0 := by
  have hdb := isDetailedBalance_ouTransitionDensity hτ
  rw [transferOp_eq_integral hdb _ (Real.exp_pos _).ne']
  have hvar_pos : 0 < 1 - Real.exp (-2 * τ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let v : ℝ≥0 := Real.toNNReal (1 - Real.exp (-2 * τ))
  have hv_ne : v ≠ 0 := mt Real.toNNReal_eq_zero.mp (not_le.mpr hvar_pos)
  have hrew : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ouTransitionDensity τ y x * y 0) =
      fun y ↦ gaussianPDFReal (Real.exp (-τ) * x 0) v (y 0) * y 0 :=
    funext fun y ↦ by rw [ouTransitionDensity_eq_gaussianPDFReal hτ y x]
  rw [hrew, integral_fin1_eq (fun t : ℝ ↦ gaussianPDFReal (Real.exp (-τ) * x 0) v t * t)]
  have hgauss_int : (∫ t : ℝ, t ∂gaussianReal (Real.exp (-τ) * x 0) v) =
      ∫ t : ℝ, gaussianPDFReal (Real.exp (-τ) * x 0) v t * t := by
    rw [gaussianReal_of_var_ne_zero _ hv_ne, gaussianPDF_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_gaussianPDFReal _ _).aemeasurable
        (ae_of_all volume (gaussianPDFReal_nonneg _ _))]
    exact integral_congr_ae (ae_of_all volume fun t ↦ smul_eq_mul _ _)
  rw [← hgauss_int, integral_id_gaussianReal]

/-- The first coordinate observable $f(x) = x_0$ belongs to $L^2(\mu)$ for the one-dimensional
Gaussian stationary measure $\mu = \mathrm{lebesgueDensityMeasure}\,\mathrm{ouGaussianDensity}$. -/
theorem memLp_coord_ouGaussianDensity :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2
      (ProbabilityTheory.lebesgueDensityMeasure ouGaussianDensity) := by
  obtain ⟨hπ_int, hπ_Z⟩ := integrable_and_integral_ouGaussianDensity
  have hπ_meas := continuous_ouGaussianDensity.measurable
  have hπ_pos : ∀ x, 0 < ouGaussianDensity x := fun x ↦ Real.exp_pos _
  have hcoord_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  refine (memLp_two_iff_integrable_sq hcoord_meas.aestronglyMeasurable).mpr ?_
  rw [integrable_lebesgueDensityMeasure_iff hπ_meas hπ_pos hπ_int,
    ← measurePreserving_realToFin1Equiv.integrable_comp_emb
      realToFin1Equiv.measurableEmbedding]
  have hid2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_gaussianPDFReal 0 1).aemeasurable
      (ae_of_all volume (gaussianPDFReal_nonneg 0 1))] at hid2
  refine hid2.congr (ae_of_all volume fun t ↦ ?_)
  have hZ' : (∫ y : EuclideanSpace ℝ (Fin 1), Real.exp (-y 0 ^ 2 / 2)) = √(2 * Real.pi) := hπ_Z
  simp only [Function.comp_def, ouGaussianDensity_apply, smul_eq_mul]
  have h0 : (realToFin1Equiv t) 0 = t := rfl
  have hneg_div : -t ^ 2 / 2 = -(t ^ 2) / 2 := by ring
  rw [h0, hZ', hneg_div, ouGaussianDensity_eq_gaussianPDFReal,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_comm]

/-- On the first coordinate observable $f(x) = x_0$, the Ornstein–Uhlenbeck transfer energy
equals $1 - e^{-\tau}$. -/
theorem transferEnergy_ouTransitionDensity_coord {τ : ℝ} (hτ : 0 < τ) :
    transferEnergy (ouTransitionDensity τ) ouGaussianDensity (fun x ↦ x 0) =
      1 - Real.exp (-τ) := by
  obtain ⟨hπ_int, hπ_Z⟩ := integrable_and_integral_ouGaussianDensity
  have hπ_meas := continuous_ouGaussianDensity.measurable
  have hπ_pos : ∀ x, 0 < ouGaussianDensity x := fun x ↦ Real.exp_pos _
  rw [transferEnergy_eq_integral_sub (isTransitionDensity_ouTransitionDensity hτ)
    (isDetailedBalance_ouTransitionDensity hτ) hπ_meas hπ_pos hπ_int
    memLp_coord_ouGaussianDensity]
  have hop : ∀ x, ((x 0 - transferOp (ouTransitionDensity τ) ouGaussianDensity
      (fun y ↦ y 0) x) * x 0) = (1 - Real.exp (-τ)) * x 0 ^ 2 := fun x ↦ by
    rw [transferOp_ouTransitionDensity_coord hτ x]; ring
  simp_rw [hop, integral_const_mul,
    integral_lebesgueDensityMeasure_eq hπ_meas hπ_pos hπ_int (fun x ↦ x 0 ^ 2)]
  have hsq_int : (∫ x : EuclideanSpace ℝ (Fin 1),
      x 0 ^ 2 * ((∫ y, ouGaussianDensity y)⁻¹ * ouGaussianDensity x)) = 1 := by
    have h1 : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        x 0 ^ 2 * ((∫ y, ouGaussianDensity y)⁻¹ * ouGaussianDensity x)) =
        fun x ↦ gaussianPDFReal 0 1 (x 0) * x 0 ^ 2 := by
      ext x
      rw [ouGaussianDensity_apply, hπ_Z, ouGaussianDensity_eq_gaussianPDFReal,
        inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_comm]
    rw [h1, integral_fin1_eq (fun t : ℝ ↦ gaussianPDFReal 0 1 t * t ^ 2)]
    have hmom := TauCeti.Probability.integral_sq_gaussianReal 0 1
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_gaussianPDFReal 0 1).aemeasurable
        (ae_of_all volume (gaussianPDFReal_nonneg 0 1))] at hmom
    simpa [smul_eq_mul] using hmom
  rw [hsq_int, mul_one]

end OrnsteinUhlenbeckWitness

end Papers.arxiv_2307_00365

end
