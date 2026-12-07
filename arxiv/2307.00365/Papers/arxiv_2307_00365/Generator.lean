module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, Christof Schütte, "Understanding
   recent deep-learning techniques for identifying collective variables of molecular dynamics",
   arXiv:2307.00365 (v2), https://arxiv.org/abs/2307.00365v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ReversibleDiffusion.Basic
public import PaperLib.Probability.ReversibleDiffusion.Ergodicity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Overdamped Langevin Generator, Gibbs Invariant Measure, and Bochner Hessian Identity

Formalization under standard Lean axioms of the overdamped Langevin diffusion generator, its
invariant Gibbs probability distribution, whole-space integration by parts / Dirichlet energy, and
the Bochner Hessian identity (`arXiv:2307.00365v2`, Section 2.1 and Appendix A):

1. **Invariant Gibbs distribution**: unnormalized Boltzmann–Gibbs weight `gibbsDensity`, partition
   function `gibbsPartition`, normalized density `normalizedGibbsDensity`, probability measure
   `gibbsMeasure`, positivity of `gibbsPartition`, probability-measure certification, expectation
   formula, and ergodic invariance under `HasReversibleTransitionDensity`.
2. **Infinitesimal generator of overdamped Langevin dynamics**: `langevinGenerator`, equivalence
   with `ProbabilityTheory.divFormGenerator` and divergence-form identity
   `langevinGenerator_eq_eucDiv`.
3. **Whole-space divergence theorem, self-adjointness, and Dirichlet energy**: whole-space
   divergence integration by parts `integral_eucDiv_mul_eq_neg_integral_inner_eucGrad`,
   coordinate-integrable and $L^2(\mu)$ Hilbert-space integration by parts
   `integral_neg_langevinGenerator_mul_eq` via smooth radial cutoffs, symmetry
   `integral_neg_langevinGenerator_mul_symm`, stationarity `integral_langevinGenerator_eq_zero`,
   and Dirichlet form identity `integral_neg_langevinGenerator_mul_self` for `generatorEnergy`.
4. **Bochner Hessian identity**: Hessian bilinear form `eucHessianBil`, squared Frobenius norm
   `eucHessianFrobSq`, symmetry of Euclidean Hessians `eucHessian_symm`, Bochner's pointwise
   identity `eucLaplacian_norm_sq_eucGrad`, commutator identity `inner_eucGrad_langevinGenerator`,
   and the $L^2(\mu)$ squared-generator identity `integral_sq_langevinGenerator_eq`.
5. **Concrete 1D Ornstein–Uhlenbeck witness**: explicit verification on $d = 1$,
   $V(x) = \frac{1}{2} x^2$, $\beta = 1$, $f(x) = x$.

## Main declarations

* `Papers.arxiv_2307_00365.gibbsDensity`, `Papers.arxiv_2307_00365.gibbsPartition`,
  `Papers.arxiv_2307_00365.normalizedGibbsDensity`, `Papers.arxiv_2307_00365.gibbsMeasure`,
  `Papers.arxiv_2307_00365.gibbsPartition_pos`,
  `Papers.arxiv_2307_00365.isProbabilityMeasure_gibbsMeasure`,
  `Papers.arxiv_2307_00365.integral_gibbsMeasure_eq`,
  `Papers.arxiv_2307_00365.hasReversibleTransitionDensity_invariant_gibbsMeasure`.
* `Papers.arxiv_2307_00365.langevinGenerator`,
  `Papers.arxiv_2307_00365.langevinGenerator_eq_divFormGenerator`,
  `Papers.arxiv_2307_00365.langevinGenerator_eq_eucDiv`.
* `Papers.arxiv_2307_00365.generatorEnergy`,
  `Papers.arxiv_2307_00365.integral_eucDiv_mul_eq_neg_integral_inner_eucGrad`,
  `Papers.arxiv_2307_00365.integral_neg_langevinGenerator_mul_eq_of_integrable`,
  `Papers.arxiv_2307_00365.integral_neg_langevinGenerator_mul_eq`,
  `Papers.arxiv_2307_00365.integral_neg_langevinGenerator_mul_symm`,
  `Papers.arxiv_2307_00365.integral_langevinGenerator_eq_zero`,
  `Papers.arxiv_2307_00365.integral_neg_langevinGenerator_mul_self`.
* `Papers.arxiv_2307_00365.eucHessianBil`, `Papers.arxiv_2307_00365.eucHessianFrobSq`,
  `Papers.arxiv_2307_00365.eucHessian_symm`,
  `Papers.arxiv_2307_00365.eucLaplacian_norm_sq_eucGrad`,
  `Papers.arxiv_2307_00365.inner_eucGrad_langevinGenerator`,
  `Papers.arxiv_2307_00365.integral_sq_langevinGenerator_eq`.
* `Papers.arxiv_2307_00365.ouPotential`, `Papers.arxiv_2307_00365.ouObservable`,
  `Papers.arxiv_2307_00365.ou_bochner_hessian_witness`.

## Source correspondence

`draft.tex` (`arXiv:2307.00365v2`):
* Section 2.1:
  * Eq. (2): `gibbsDensity`, `gibbsPartition`, `normalizedGibbsDensity`,
    `gibbsMeasure`, `gibbsPartition_pos`, `isProbabilityMeasure_gibbsMeasure`,
    `integral_gibbsMeasure_eq`, `hasReversibleTransitionDensity_invariant_gibbsMeasure`.
  * Eq. (3): `langevinGenerator`, `langevinGenerator_eq_divFormGenerator`,
    `langevinGenerator_eq_eucDiv`.
  * Eqs. (4)–(5): `generatorEnergy`,
    `integral_eucDiv_mul_eq_neg_integral_inner_eucGrad`,
    `integral_neg_langevinGenerator_mul_eq_of_integrable`,
    `integral_neg_langevinGenerator_mul_eq`, `integral_neg_langevinGenerator_mul_symm`,
    `integral_langevinGenerator_eq_zero`, `integral_neg_langevinGenerator_mul_self`.
* Section 2.2 & Appendix A:
  * `eucHessianBil`, `eucHessianFrobSq`, `eucHessian_symm`, `eucLaplacian_norm_sq_eucGrad`,
    `inner_eucGrad_langevinGenerator`, `integral_sq_langevinGenerator_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff

namespace Papers.arxiv_2307_00365

/-! ### 1. Invariant Gibbs Distribution -/

section GibbsMeasure

variable {d : ℕ}

/-- Unnormalized Boltzmann–Gibbs weight $\exp(-\beta V(x))$ on `EuclideanSpace ℝ (Fin d)`. -/
def gibbsDensity (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-β * V x)

/-- Definitional unfolding of `gibbsDensity`. -/
theorem gibbsDensity_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    gibbsDensity V β = fun x ↦ Real.exp (-β * V x) := rfl

/-- Pointwise evaluation of `gibbsDensity`. -/
@[simp, grind =]
theorem gibbsDensity_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gibbsDensity V β x = Real.exp (-β * V x) := rfl

/-- Strict positivity of `gibbsDensity`. -/
theorem gibbsDensity_pos (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gibbsDensity V β x := Real.exp_pos _

/-- Non-vanishing of `gibbsDensity`. -/
theorem gibbsDensity_ne_zero (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gibbsDensity V β x ≠ 0 := Real.exp_ne_zero _

/-- Continuity of `gibbsDensity V β` for continuous potentials `V`. -/
theorem continuous_gibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hV : Continuous V) :
    Continuous (gibbsDensity V β) := Real.continuous_exp.comp (continuous_const.mul hV)

/-- Smoothness of `gibbsDensity V β` for `ContDiff ℝ n V`. -/
theorem contDiff_gibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} {n : ℕ∞ω}
    (hV : ContDiff ℝ n V) : ContDiff ℝ n (gibbsDensity V β) :=
  Real.contDiff_exp.comp (contDiff_const.mul hV)

/-- Normalizing partition function $Z = \int_{\mathbb{R}^d} \exp(-\beta V(x))\,\mathrm{d}x$. -/
def gibbsPartition (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : ℝ := ∫ x, gibbsDensity V β x

/-- Definitional unfolding of `gibbsPartition`. -/
theorem gibbsPartition_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    gibbsPartition V β = ∫ x, gibbsDensity V β x := rfl

/-- Nonnegativity of `gibbsPartition`. -/
theorem gibbsPartition_nonneg (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    0 ≤ gibbsPartition V β := integral_nonneg fun x ↦ (gibbsDensity_pos V β x).le

/-- Strict positivity of the normalizing partition function `gibbsPartition V β` when `V` is
continuous and `gibbsDensity V β` is Lebesgue-integrable. -/
theorem gibbsPartition_pos {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    0 < gibbsPartition V β :=
  ProbabilityTheory.integral_pos_of_continuous_pos
    (continuous_gibbsDensity hV) (gibbsDensity_pos V β) h_int

/-- Normalized Gibbs probability density $\pi(x) = Z^{-1} \exp(-\beta V(x))$. -/
def normalizedGibbsDensity (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (gibbsPartition V β)⁻¹ * gibbsDensity V β x

/-- Definitional unfolding of `normalizedGibbsDensity`. -/
theorem normalizedGibbsDensity_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    normalizedGibbsDensity V β = fun x ↦ (gibbsPartition V β)⁻¹ * gibbsDensity V β x := rfl

/-- Pointwise evaluation of `normalizedGibbsDensity`. -/
@[simp, grind =]
theorem normalizedGibbsDensity_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    normalizedGibbsDensity V β x = (gibbsPartition V β)⁻¹ * gibbsDensity V β x := rfl

/-- Nonnegativity of `normalizedGibbsDensity`. -/
theorem normalizedGibbsDensity_nonneg (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ normalizedGibbsDensity V β x :=
  mul_nonneg (inv_nonneg.mpr (gibbsPartition_nonneg V β)) (gibbsDensity_pos V β x).le

/-- Strict positivity of `normalizedGibbsDensity` when `V` is continuous and `gibbsDensity V β`
is integrable. -/
theorem normalizedGibbsDensity_pos {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < normalizedGibbsDensity V β x :=
  mul_pos (inv_pos.mpr (gibbsPartition_pos hV h_int)) (gibbsDensity_pos V β x)

/-- Continuity of `normalizedGibbsDensity V β` for continuous `V`. -/
theorem continuous_normalizedGibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) : Continuous (normalizedGibbsDensity V β) :=
  continuous_const.mul (continuous_gibbsDensity hV)

/-- Total integral of `normalizedGibbsDensity` equals `1` when `V` is continuous and
`gibbsDensity V β` is integrable. -/
theorem integral_normalizedGibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    ∫ x, normalizedGibbsDensity V β x = 1 := by
  have hZ : gibbsPartition V β ≠ 0 := (gibbsPartition_pos hV h_int).ne'
  simp only [normalizedGibbsDensity_def, integral_const_mul]
  exact inv_mul_cancel₀ hZ

/-- Invariant Gibbs probability measure $\mathrm{d}\mu(x) = Z^{-1} \exp(-\beta V(x))\,\mathrm{d}x$
on `EuclideanSpace ℝ (Fin d)`. -/
def gibbsMeasure (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.lebesgueDensityMeasure (gibbsDensity V β)

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    gibbsMeasure V β = ProbabilityTheory.lebesgueDensityMeasure (gibbsDensity V β) := rfl

/-- `gibbsMeasure V β` is a probability measure whenever `V` is continuous and
`gibbsDensity V β` is Lebesgue-integrable. -/
theorem isProbabilityMeasure_gibbsMeasure {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    IsProbabilityMeasure (gibbsMeasure V β) :=
  ProbabilityTheory.isProbabilityMeasure_lebesgueDensityMeasure
    (continuous_gibbsDensity hV) (gibbsDensity_pos V β) h_int

/-- Expectation with respect to `gibbsMeasure V β` expressed as a Lebesgue integral weighted by
`normalizedGibbsDensity V β`. -/
theorem integral_gibbsMeasure_eq {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂(gibbsMeasure V β) = ∫ x, normalizedGibbsDensity V β x * f x := by
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun x ↦ (normalizedGibbsDensity V β x).toNNReal
  have hρ_meas : Measurable ρ := (continuous_normalizedGibbsDensity hV).measurable.real_toNNReal
  have hwith : gibbsMeasure V β = volume.withDensity (fun x ↦ (ρ x : ℝ≥0∞)) := rfl
  rw [hwith, integral_withDensity_eq_integral_smul hρ_meas f]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact congrArg (· * f x) (Real.coe_toNNReal _ (normalizedGibbsDensity_nonneg V β x))

/-- Stationarity of `gibbsMeasure V β` under any reversible diffusion transition density with
target weight `gibbsDensity V β`. -/
theorem hasReversibleTransitionDensity_invariant_gibbsMeasure
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ} {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ProbabilityTheory.IsLocalDivFormDiffusion (gibbsDensity V β) a ℱ P X)
    (hdens : ProbabilityTheory.HasReversibleTransitionDensity (gibbsDensity V β) P X tdens)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.diffusionTransitionKernel
      P X hdiff.measurable_prob hdiff.measurable_X t).Invariant (gibbsMeasure V β) :=
  hdens.invariant_lebesgueDensityMeasure hdiff
    (continuous_gibbsDensity hV) (gibbsDensity_pos V β) h_int ht

end GibbsMeasure

/-! ### 2. Infinitesimal Generator of Overdamped Langevin Dynamics -/

section LangevinGenerator

variable {d : ℕ}

/-- Infinitesimal generator of overdamped Langevin dynamics:
$\mathcal{L} f(x) = -\langle \nabla V(x), \nabla f(x) \rangle + \beta^{-1} \Delta f(x)$. -/
def langevinGenerator (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪ProbabilityTheory.eucGrad V x, ProbabilityTheory.eucGrad f x⟫_ℝ +
    β⁻¹ * ProbabilityTheory.eucLaplacian f x

/-- Definitional unfolding of `langevinGenerator`. -/
theorem langevinGenerator_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinGenerator V β f =
      fun x ↦ -⟪ProbabilityTheory.eucGrad V x, ProbabilityTheory.eucGrad f x⟫_ℝ +
        β⁻¹ * ProbabilityTheory.eucLaplacian f x := rfl

/-- Pointwise evaluation of `langevinGenerator`. -/
@[simp, grind =]
theorem langevinGenerator_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinGenerator V β f x =
      -⟪ProbabilityTheory.eucGrad V x, ProbabilityTheory.eucGrad f x⟫_ℝ +
        β⁻¹ * ProbabilityTheory.eucLaplacian f x := rfl

/-- Constant functions lie in the kernel of `langevinGenerator`. -/
theorem langevinGenerator_const (V : EuclideanSpace ℝ (Fin d) → ℝ) (β c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : langevinGenerator V β (fun _ ↦ c) x = 0 := by
  simp [langevinGenerator]

private lemma contDiff_eucPartial {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin d) :
    ContDiff ℝ n (ProbabilityTheory.eucPartial i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hf.fderiv_right (by norm_num))

private lemma contDiff_eucGrad {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (ProbabilityTheory.eucGrad f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
    (hf.fderiv_right (by norm_num))

private lemma contDiff_eucLaplacian {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 2 : ℕ) f) : ContDiff ℝ n (ProbabilityTheory.eucLaplacian f) := by
  have hsum : ProbabilityTheory.eucLaplacian f =
      fun x ↦ ∑ i : Fin d, ProbabilityTheory.eucPartial i (ProbabilityTheory.eucPartial i f) x :=
    rfl
  rw [hsum]
  exact ContDiff.sum (s := Finset.univ) fun i _ ↦ contDiff_eucPartial (contDiff_eucPartial hf i) i

/-- `ContDiff ℝ n` regularity of `langevinGenerator V β f` when `V` is `C^{n+1}` and `f` is
`C^{n+2}`. -/
theorem contDiff_langevinGenerator {V f : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} {n : ℕ}
    (hV : ContDiff ℝ (n + 1 : ℕ) V) (hf : ContDiff ℝ (n + 2 : ℕ) f) :
    ContDiff ℝ n (langevinGenerator V β f) :=
  ((contDiff_eucGrad hV).inner ℝ
    (contDiff_eucGrad (hf.of_le (by exact_mod_cast Nat.le_succ (n + 1))))).neg.add
    (contDiff_const.mul (contDiff_eucLaplacian hf))

/-- Continuity of `langevinGenerator V β f` for `C^1` potential `V` and `C^2` test function `f`. -/
theorem continuous_langevinGenerator {V f : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 2 f) : Continuous (langevinGenerator V β f) :=
  (contDiff_langevinGenerator (n := 0) hV hf).continuous

private lemma fderiv_const_mul_apply (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x w : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    (fderiv ℝ (fun y ↦ c * u y) x) w = c * (fderiv ℝ u x) w := by
  have h : fderiv ℝ (fun y ↦ c * u y) x = c • fderiv ℝ u x := (hu.hasFDerivAt.const_mul c).fderiv
  rw [h, smul_apply, smul_eq_mul]

private lemma fderiv_mul_apply {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x w : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    (fderiv ℝ (fun y ↦ u y * v y) x) w = (fderiv ℝ u x) w * v x + u x * (fderiv ℝ v x) w := by
  have h : fderiv ℝ (fun y ↦ u y * v y) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  rw [h, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma fderiv_finset_sum_apply {ι : Type*} (s : Finset ι)
    (G : ι → EuclideanSpace ℝ (Fin d) → ℝ) (x w : EuclideanSpace ℝ (Fin d))
    (hG : ∀ i ∈ s, DifferentiableAt ℝ (G i) x) :
    (fderiv ℝ (fun y ↦ ∑ i ∈ s, G i y) x) w = ∑ i ∈ s, (fderiv ℝ (G i) x) w := by
  have hfun : (fun y ↦ ∑ i ∈ s, G i y) = ∑ i ∈ s, G i := by ext y; simp
  rw [hfun, fderiv_sum hG, sum_apply]

private lemma eucGrad_gibbsDensity (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) :
    ProbabilityTheory.eucGrad (gibbsDensity V β) x =
      (-β * gibbsDensity V β x) • ProbabilityTheory.eucGrad V x := by
  have hcomp : ProbabilityTheory.eucGrad (fun y ↦ Real.exp (-β * V y)) x =
      Real.exp (-β * V x) • ProbabilityTheory.eucGrad (fun y ↦ -β * V y) x := by
    simpa [Real.deriv_exp] using ProbabilityTheory.eucGrad_comp_scalar
      (Real.differentiableAt_exp (x := -β * V x)) (hV.const_mul (-β))
  have hlin : ProbabilityTheory.eucGrad (fun y ↦ -β * V y) x =
      (-β) • ProbabilityTheory.eucGrad V x := by
    apply ext_inner_right ℝ; intro v
    rw [ProbabilityTheory.inner_eucGrad, fderiv_const_mul_apply (-β) hV,
      inner_smul_left, ProbabilityTheory.inner_eucGrad]
    simp
  rw [gibbsDensity_def, hcomp, hlin, smul_smul]
  congr 1; ring

/-- Equivalence between `ProbabilityTheory.divFormGenerator (gibbsDensity V β) (fun _ ↦ β⁻¹)`
and `langevinGenerator V β`. -/
theorem langevinGenerator_eq_divFormGenerator
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hβ : β ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V x) :
    ProbabilityTheory.divFormGenerator (gibbsDensity V β) (fun _ ↦ β⁻¹) f x =
      langevinGenerator V β f x := by
  rw [ProbabilityTheory.divFormGenerator_apply, ProbabilityTheory.divFormDrift_apply,
    ProbabilityTheory.eucGrad_const, add_zero, eucGrad_gibbsDensity V β hV, smul_smul]
  have hpi : gibbsDensity V β x ≠ 0 := gibbsDensity_ne_zero V β x
  have hcoeff : (β⁻¹ / gibbsDensity V β x) * (-β * gibbsDensity V β x) = -1 := by
    field_simp [hβ, hpi]
  rw [hcoeff, neg_one_smul, inner_neg_left, langevinGenerator_apply]

private lemma eucDiv_const_smul (c : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    ProbabilityTheory.eucDiv (fun y ↦ c • F y) x = c * ProbabilityTheory.eucDiv F x := by
  simp only [ProbabilityTheory.eucDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.eucPartial_apply, ProbabilityTheory.eucPartial_apply]
  exact fderiv_const_mul_apply c (hF i)

/-- Symmetric divergence-form representation of `langevinGenerator`:
$\mathcal{L} f(x) = \beta^{-1} e^{\beta V(x)} \mathrm{div}(e^{-\beta V} \nabla f)(x)$. -/
theorem langevinGenerator_eq_eucDiv
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hβ : β ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) :
    langevinGenerator V β f x =
      β⁻¹ * Real.exp (β * V x) *
        ProbabilityTheory.eucDiv
          (fun y ↦ Real.exp (-β * V y) • ProbabilityTheory.eucGrad f y) x := by
  rw [← langevinGenerator_eq_divFormGenerator hβ f hV]
  have hpi_diff : DifferentiableAt ℝ (gibbsDensity V β) x :=
    (Real.differentiableAt_exp (x := -β * V x)).comp x (hV.const_mul (-β))
  rw [ProbabilityTheory.divFormGenerator_eq_eucDiv
    (gibbsDensity_ne_zero V β x) hpi_diff (differentiableAt_const _) hf]
  have hF_diff : ∀ i : Fin d, DifferentiableAt ℝ
      (fun y ↦ (Real.exp (-β * V y) • ProbabilityTheory.eucGrad f y) i) x := by
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul]
    simp_rw [ProbabilityTheory.eucGrad_coord f _ i]
    exact hpi_diff.mul
      (((contDiff_eucPartial hf i).contDiffAt (x := x)).differentiableAt one_ne_zero)
  have hfun : (fun y ↦ (gibbsDensity V β y * β⁻¹) • ProbabilityTheory.eucGrad f y) =
      fun y ↦ β⁻¹ • (Real.exp (-β * V y) • ProbabilityTheory.eucGrad f y) := by
    ext y i; simp [gibbsDensity_apply, smul_smul, mul_comm]
  rw [hfun, eucDiv_const_smul β⁻¹ _ hF_diff, gibbsDensity_apply, ← Real.exp_neg, neg_mul, neg_neg]
  ring

end LangevinGenerator

/-! ### 3. Whole-Space Divergence Theorem, Self-Adjointness, and Dirichlet Energy -/

section SelfAdjointness

variable {d : ℕ}

/-- Dirichlet energy $\mathcal{E}(f) = \beta^{-1} \int_{\mathbb{R}^d} \|\nabla f\|^2\,\mathrm{d}\mu$
associated with `langevinGenerator`. -/
def generatorEnergy (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  β⁻¹ * ∫ x, ‖ProbabilityTheory.eucGrad f x‖ ^ 2 ∂(gibbsMeasure V β)

/-- Definitional unfolding of `generatorEnergy`. -/
theorem generatorEnergy_def (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    generatorEnergy V β f =
      β⁻¹ * ∫ x, ‖ProbabilityTheory.eucGrad f x‖ ^ 2 ∂(gibbsMeasure V β) := rfl

/-- Nonnegativity of `generatorEnergy` for `0 ≤ β`. -/
theorem generatorEnergy_nonneg (V : EuclideanSpace ℝ (Fin d) → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ generatorEnergy V β f :=
  mul_nonneg (inv_nonneg.mpr hβ) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Whole-space divergence integration by parts on `EuclideanSpace ℝ (Fin d)`:
$\int_{\mathbb{R}^d} (\mathrm{div}\,F)(x)\,u(x)\,\mathrm{d}x =
-\int_{\mathbb{R}^d} \langle \nabla u(x), F(x) \rangle\,\mathrm{d}x$. -/
theorem integral_eucDiv_mul_eq_neg_integral_inner_eucGrad
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_diff : ∀ i : Fin d, ∀ x, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hu_diff : ∀ x, DifferentiableAt ℝ u x)
    (hFu_int : ∀ i : Fin d, Integrable (fun x ↦ F x i * u x) volume)
    (hdFu_int : ∀ i : Fin d, Integrable
      (fun x ↦ ProbabilityTheory.eucPartial i (fun y ↦ F y i) x * u x) volume)
    (hFdu_int : ∀ i : Fin d, Integrable
      (fun x ↦ F x i * ProbabilityTheory.eucPartial i u x) volume) :
    ∫ x, ProbabilityTheory.eucDiv F x * u x =
      - ∫ x, ⟪ProbabilityTheory.eucGrad u x, F x⟫_ℝ := by
  have hibp : ∀ i : Fin d,
      ∫ x, ProbabilityTheory.eucPartial i (fun y ↦ F y i) x * u x =
        - ∫ x, F x i * ProbabilityTheory.eucPartial i u x := fun i ↦ by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (v := EuclideanSpace.single i (1 : ℝ))
      (hdFu_int i) (hFdu_int i) (hFu_int i) (fun x _ ↦ hF_diff i x) (fun x _ ↦ hu_diff x)
    simpa [ProbabilityTheory.eucPartial_apply] using neg_eq_iff_eq_neg.mp h.symm
  have hsum_lhs : ∫ x, ProbabilityTheory.eucDiv F x * u x =
      ∑ i : Fin d, ∫ x, ProbabilityTheory.eucPartial i (fun y ↦ F y i) x * u x := by
    simp_rw [ProbabilityTheory.eucDiv_apply, Finset.sum_mul]
    exact integral_finsetSum Finset.univ fun i _ ↦ hdFu_int i
  have hsum_rhs : ∫ x, ⟪ProbabilityTheory.eucGrad u x, F x⟫_ℝ =
      ∑ i : Fin d, ∫ x, F x i * ProbabilityTheory.eucPartial i u x := by
    have hinner : (fun x ↦ ⟪ProbabilityTheory.eucGrad u x, F x⟫_ℝ) =
        fun x ↦ ∑ i : Fin d, F x i * ProbabilityTheory.eucPartial i u x := by
      ext x; rw [ProbabilityTheory.inner_eucGrad_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner]; exact integral_finsetSum Finset.univ fun i _ ↦ hFdu_int i
  rw [hsum_lhs, hsum_rhs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hibp i

/-- Whole-space integration by parts for `langevinGenerator` under direct coordinate
integrability conditions. -/
theorem integral_neg_langevinGenerator_mul_eq_of_integrable
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hβ : β ≠ 0) (hV : Differentiable ℝ V)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hg : Differentiable ℝ g)
    (h1 : ∀ i : Fin d, Integrable
      (fun x ↦ gibbsDensity V β x * ProbabilityTheory.eucPartial i f x * g x) volume)
    (h2 : ∀ i : Fin d, Integrable
      (fun x ↦ ProbabilityTheory.eucPartial i
        (fun y ↦ gibbsDensity V β y * ProbabilityTheory.eucPartial i f y) x * g x) volume)
    (h3 : ∀ i : Fin d, Integrable
      (fun x ↦ gibbsDensity V β x * ProbabilityTheory.eucPartial i f x *
        ProbabilityTheory.eucPartial i g x) volume) :
    ∫ x, (-langevinGenerator V β f x) * g x ∂(gibbsMeasure V β) =
      β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x, ProbabilityTheory.eucGrad g x⟫_ℝ
        ∂(gibbsMeasure V β) := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ gibbsDensity V β y • ProbabilityTheory.eucGrad f y
  have hF_coord : ∀ i : Fin d, (fun y ↦ F y i) =
      fun y ↦ gibbsDensity V β y * ProbabilityTheory.eucPartial i f y := fun i ↦ by
    ext y; simp [F, ProbabilityTheory.eucGrad_coord]
  have hF_diff : ∀ i : Fin d, ∀ x, DifferentiableAt ℝ (fun y ↦ F y i) x := fun i x ↦ by
    rw [hF_coord i]
    exact ((Real.differentiableAt_exp (x := -β * V x)).comp x ((hV x).const_mul (-β))).mul
      (((contDiff_eucPartial hf i).contDiffAt (x := x)).differentiableAt one_ne_zero)
  have hibp := integral_eucDiv_mul_eq_neg_integral_inner_eucGrad hF_diff hg
    (fun i ↦ (h1 i).congr (Eventually.of_forall fun _ ↦ by simp [F]))
    (fun i ↦ by simpa only [hF_coord i] using h2 i)
    (fun i ↦ (h3 i).congr (Eventually.of_forall fun _ ↦ by simp [F]))
  rw [integral_gibbsMeasure_eq hV.continuous, integral_gibbsMeasure_eq hV.continuous]
  have hlhs_congr :
      (fun x ↦ normalizedGibbsDensity V β x * ((-langevinGenerator V β f x) * g x)) =
        fun x ↦ (-(gibbsPartition V β)⁻¹ * β⁻¹) * (ProbabilityTheory.eucDiv F x * g x) := by
    ext x; rw [normalizedGibbsDensity_apply, langevinGenerator_eq_eucDiv hβ hf (hV x)]
    have hexp : gibbsDensity V β x * Real.exp (β * V x) = 1 := by
      rw [gibbsDensity_apply, ← Real.exp_add]; simp
    calc (gibbsPartition V β)⁻¹ * gibbsDensity V β x *
          (-(β⁻¹ * Real.exp (β * V x) * ProbabilityTheory.eucDiv F x) * g x)
        = (-(gibbsPartition V β)⁻¹ * β⁻¹) *
            ((gibbsDensity V β x * Real.exp (β * V x)) *
              (ProbabilityTheory.eucDiv F x * g x)) := by ring
      _ = (-(gibbsPartition V β)⁻¹ * β⁻¹) * (ProbabilityTheory.eucDiv F x * g x) := by
          rw [hexp, one_mul]
  have hrhs_congr :
      (fun x ↦ normalizedGibbsDensity V β x *
          ⟪ProbabilityTheory.eucGrad f x, ProbabilityTheory.eucGrad g x⟫_ℝ) =
        fun x ↦ (gibbsPartition V β)⁻¹ * ⟪ProbabilityTheory.eucGrad g x, F x⟫_ℝ := by
    ext x; rw [normalizedGibbsDensity_apply, inner_smul_right,
      real_inner_comm (ProbabilityTheory.eucGrad f x)]; ring
  rw [hlhs_congr, hrhs_congr, integral_const_mul, integral_const_mul, hibp]; ring

private noncomputable def radialBump (d : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

@[simp]
private lemma radialBump_rIn (d : ℕ) : (radialBump d).rIn = 1 := rfl

@[simp]
private lemma radialBump_rOut (d : ℕ) : (radialBump d).rOut = 2 := rfl

private noncomputable def radialScale (d R : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (((R : ℝ) + 1)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))

private noncomputable def radialCutoff (d R : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  radialBump d (radialScale d R x)

private lemma radialCutoff_contDiff (d R : ℕ) : ContDiff ℝ ∞ (radialCutoff d R) :=
  ((radialBump d).contDiff (n := ⊤)).comp (radialScale d R).contDiff

private lemma radialCutoff_nonneg (d R : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialCutoff d R x := ContDiffBump.nonneg _

private lemma radialCutoff_le_one (d R : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    radialCutoff d R x ≤ 1 := ContDiffBump.le_one _

private lemma radialCutoff_eq_one (d R : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ (R : ℝ) + 1) : radialCutoff d R x = 1 := by
  refine (radialBump d).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, radialScale, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (R : ℝ) + 1),
    radialBump_rIn]
  exact inv_mul_le_one_of_le₀ hx (by positivity)

private lemma radialCutoff_eq_zero (d R : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * ((R : ℝ) + 1) ≤ ‖x‖) : radialCutoff d R x = 0 := by
  refine (radialBump d).zero_of_le_dist ?_
  rw [dist_zero_right, radialScale, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (R : ℝ) + 1),
    radialBump_rOut]
  exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (R : ℝ) + 1)).mpr (by linarith)

private lemma radialCutoff_hasCompactSupport (d R : ℕ) :
    HasCompactSupport (radialCutoff d R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ((R : ℝ) + 1))) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]; by_contra! hlt; exact hx (radialCutoff_eq_zero d R hlt.le)

private lemma tendsto_radialCutoff (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun R : ℕ ↦ radialCutoff d R x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with R hR
  exact (radialCutoff_eq_one d R
    ((Nat.le_ceil ‖x‖).trans ((Nat.cast_le.mpr hR).trans (by linarith)))).symm

private lemma exists_bound_eucGrad_radialCutoff (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ‖ProbabilityTheory.eucGrad (radialCutoff d R) x‖ ≤ ((R : ℝ) + 1)⁻¹ * M := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).exists_bound_of_continuousOn
      (((radialBump d).contDiff (n := ⊤)).continuous_fderiv (by simp)).norm.continuousOn
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun R x ↦ ?_⟩
  have hfderiv : fderiv ℝ (radialCutoff d R) x =
      (fderiv ℝ (radialBump d) (radialScale d R x)).comp (radialScale d R) := by
    rw [show radialCutoff d R = radialBump d ∘ radialScale d R from rfl,
      fderiv_comp x (((radialBump d).contDiffAt (n := ⊤)).differentiableAt (by simp))
        (radialScale d R).differentiableAt,
      (radialScale d R).fderiv]
  have hnorm_eq : ‖ProbabilityTheory.eucGrad (radialCutoff d R) x‖ =
      ((R : ℝ) + 1)⁻¹ * ‖fderiv ℝ (radialBump d) (radialScale d R x)‖ := by
    rw [ProbabilityTheory.norm_eucGrad, hfderiv]
    have hT : (fderiv ℝ (radialBump d) (radialScale d R x)).comp (radialScale d R) =
        (((R : ℝ) + 1)⁻¹ : ℝ) • fderiv ℝ (radialBump d) (radialScale d R x) := by
      ext v; simp [radialScale]
    rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hy : ‖radialScale d R x‖ ≤ 2
  · exact (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸
        hM₀ (radialScale d R x) (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left M₀ 0))
  · push Not at hy
    have hχ0 : (radialBump d : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 (radialScale d R x)] 0 :=
      eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hy) fun z hz ↦
          (radialBump d).zero_of_le_dist (by simpa [dist_zero_right] using hz.le)
    rw [hχ0.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
    exact le_max_right M₀ 0

private lemma eucGrad_mul {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ProbabilityTheory.eucGrad (fun y ↦ u y * v y) x =
      v x • ProbabilityTheory.eucGrad u x + u x • ProbabilityTheory.eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad, fderiv_mul_apply hu hv, inner_add_left, inner_smul_left,
    inner_smul_left, ProbabilityTheory.inner_eucGrad, ProbabilityTheory.inner_eucGrad]
  simp; ring

private lemma integrable_mul_of_memLp_two {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : α → E} {v : α → F} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ :=
  memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hu.norm hv.norm)

/-- Whole-space Hilbert-space integration by parts for `langevinGenerator` in $L^2(\mu)$:
$\int_{\mathbb{R}^d} (-\mathcal{L} f)\,g\,\mathrm{d}\mu =
\beta^{-1} \int_{\mathbb{R}^d} \langle \nabla f, \nabla g \rangle\,\mathrm{d}\mu$. -/
theorem integral_neg_langevinGenerator_mul_eq
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β))
    (hf_gen : MemLp (langevinGenerator V β f) 2 (gibbsMeasure V β))
    (hg_mem : MemLp g 2 (gibbsMeasure V β))
    (hg_grad : MemLp (ProbabilityTheory.eucGrad g) 2 (gibbsMeasure V β)) :
    ∫ x, (-langevinGenerator V β f x) * g x ∂(gibbsMeasure V β) =
      β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x, ProbabilityTheory.eucGrad g x⟫_ℝ
        ∂(gibbsMeasure V β) := by
  set μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV.continuous h_int
  have hV_diff : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have h_ibp_R : ∀ R : ℕ,
      ∫ x, (-langevinGenerator V β f x) * (radialCutoff d R x * g x) ∂μ =
        β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (fun y ↦ radialCutoff d R y * g y) x⟫_ℝ ∂μ := by
    intro R
    let gR : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ radialCutoff d R y * g y
    have hgR_cd : ContDiff ℝ 1 gR := ((radialCutoff_contDiff d R).of_le (by simp)).mul hg
    have hgR_supp : HasCompactSupport gR := (radialCutoff_hasCompactSupport d R).mul_right
    refine integral_neg_langevinGenerator_mul_eq_of_integrable hβ.ne' hV_diff hf
      (hgR_cd.differentiable one_ne_zero) ?_ ?_ ?_
    · intro i
      exact (((continuous_gibbsDensity hV.continuous).mul
        (ProbabilityTheory.continuous_eucPartial (hf.of_le one_le_two) i)).mul
        hgR_cd.continuous).integrable_of_hasCompactSupport hgR_supp.mul_left
    · intro i
      have hcd1 : ContDiff ℝ 1 (fun y ↦ gibbsDensity V β y * ProbabilityTheory.eucPartial i f y) :=
        (contDiff_gibbsDensity (hV.of_le one_le_two)).mul (contDiff_eucPartial hf i)
      exact ((ProbabilityTheory.continuous_eucPartial hcd1 i).mul
        hgR_cd.continuous).integrable_of_hasCompactSupport hgR_supp.mul_left
    · intro i
      have hsupp_p : HasCompactSupport (ProbabilityTheory.eucPartial i gR) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ((R : ℝ) + 1))) fun x hx ↦ ?_
        rw [mem_closedBall_zero_iff]; by_contra! hlt
        have hgR0 : gR =ᶠ[𝓝 x] 0 := eventuallyEq_of_mem
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt) fun y hy ↦ by
            simp [gR, radialCutoff_eq_zero d R hy.le]
        exact hx (by rw [ProbabilityTheory.eucPartial_apply, hgR0.fderiv_eq]; simp)
      exact (((continuous_gibbsDensity hV.continuous).mul
        (ProbabilityTheory.continuous_eucPartial (hf.of_le one_le_two) i)).mul
        (ProbabilityTheory.continuous_eucPartial hgR_cd i)).integrable_of_hasCompactSupport
        hsupp_p.mul_left
  have hlhs_tendsto :
      Tendsto (fun R : ℕ ↦ ∫ x, (-langevinGenerator V β f x) * (radialCutoff d R x * g x) ∂μ)
        atTop (𝓝 (∫ x, (-langevinGenerator V β f x) * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖langevinGenerator V β f x‖ * ‖g x‖)
      (fun R ↦ ((continuous_langevinGenerator (hV.of_le one_le_two) hf).neg.mul
        ((radialCutoff_contDiff d R).continuous.mul hg.continuous)).aestronglyMeasurable)
      (integrable_mul_of_memLp_two hf_gen hg_mem)
      (fun R ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ by
        simpa using (tendsto_const_nhds.mul ((tendsto_radialCutoff d x).mul tendsto_const_nhds)))
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (radialCutoff_nonneg d R x)]
    calc |langevinGenerator V β f x| * (radialCutoff d R x * |g x|)
        ≤ |langevinGenerator V β f x| * (1 * |g x|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (radialCutoff_le_one d R x) (abs_nonneg _)) (abs_nonneg _)
      _ = ‖langevinGenerator V β f x‖ * ‖g x‖ := by simp [Real.norm_eq_abs]
  obtain ⟨M, hM_nonneg, hM_bound⟩ := exists_bound_eucGrad_radialCutoff d
  have hrhs_tendsto :
      Tendsto (fun R : ℕ ↦ β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (fun y ↦ radialCutoff d R y * g y) x⟫_ℝ ∂μ)
        atTop (𝓝 (β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad g x⟫_ℝ ∂μ)) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (M + 1) * (‖g x‖ * ‖ProbabilityTheory.eucGrad f x‖ +
        ‖ProbabilityTheory.eucGrad f x‖ * ‖ProbabilityTheory.eucGrad g x‖))
      (fun R ↦ ((ProbabilityTheory.continuous_eucGrad (hf.of_le one_le_two)).inner
        (ProbabilityTheory.continuous_eucGrad
          (((radialCutoff_contDiff d R).of_le (by simp)).mul hg))).aestronglyMeasurable)
      (((integrable_mul_of_memLp_two hg_mem hf_grad).add
        (integrable_mul_of_memLp_two hf_grad hg_grad)).const_mul (M + 1))
      (fun R ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · have hχ_diff : DifferentiableAt ℝ (radialCutoff d R) x :=
        ((radialCutoff_contDiff d R).of_le (by simp)).differentiable one_ne_zero x
      rw [eucGrad_mul hχ_diff (hg_diff x), inner_add_right, inner_smul_right, inner_smul_right]
      have hgrad_le : ‖ProbabilityTheory.eucGrad (radialCutoff d R) x‖ ≤ M :=
        (hM_bound R x).trans (mul_le_of_le_one_left hM_nonneg (inv_le_one_of_one_le₀ (by linarith)))
      have hterm1 : |g x * ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (radialCutoff d R) x⟫_ℝ| ≤
          (M + 1) * (‖g x‖ * ‖ProbabilityTheory.eucGrad f x‖) := by
        rw [abs_mul]
        calc |g x| * |⟪ProbabilityTheory.eucGrad f x,
                ProbabilityTheory.eucGrad (radialCutoff d R) x⟫_ℝ|
            ≤ ‖g x‖ * (‖ProbabilityTheory.eucGrad f x‖ * M) :=
              mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left hgrad_le (norm_nonneg _)))
                (abs_nonneg _)
          _ ≤ (M + 1) * (‖g x‖ * ‖ProbabilityTheory.eucGrad f x‖) := by
              rw [show ‖g x‖ * (‖ProbabilityTheory.eucGrad f x‖ * M) =
                M * (‖g x‖ * ‖ProbabilityTheory.eucGrad f x‖) by ring]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hterm2 : |radialCutoff d R x * ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad g x⟫_ℝ| ≤
          (M + 1) * (‖ProbabilityTheory.eucGrad f x‖ * ‖ProbabilityTheory.eucGrad g x‖) := by
        rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg d R x)]
        calc radialCutoff d R x *
                |⟪ProbabilityTheory.eucGrad f x, ProbabilityTheory.eucGrad g x⟫_ℝ|
            ≤ 1 * (‖ProbabilityTheory.eucGrad f x‖ * ‖ProbabilityTheory.eucGrad g x‖) :=
              mul_le_mul (radialCutoff_le_one d R x) (abs_real_inner_le_norm _ _)
                (abs_nonneg _) zero_le_one
          _ ≤ (M + 1) * (‖ProbabilityTheory.eucGrad f x‖ * ‖ProbabilityTheory.eucGrad g x‖) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [Real.norm_eq_abs, mul_add]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    · have hχ_diff : ∀ R : ℕ, DifferentiableAt ℝ (radialCutoff d R) x := fun R ↦
        ((radialCutoff_contDiff d R).of_le (by simp)).differentiable one_ne_zero x
      have hgrad_zero :
          Tendsto (fun R : ℕ ↦ ProbabilityTheory.eucGrad (radialCutoff d R) x) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun R ↦ norm_nonneg _) (fun R ↦ hM_bound R x) (by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const M)
      have heq :
          (fun R : ℕ ↦ ⟪ProbabilityTheory.eucGrad f x,
            ProbabilityTheory.eucGrad (fun y ↦ radialCutoff d R y * g y) x⟫_ℝ) =
          fun R : ℕ ↦
            g x * ⟪ProbabilityTheory.eucGrad f x,
              ProbabilityTheory.eucGrad (radialCutoff d R) x⟫_ℝ +
            radialCutoff d R x *
              ⟪ProbabilityTheory.eucGrad f x, ProbabilityTheory.eucGrad g x⟫_ℝ := by
        ext R
        rw [eucGrad_mul (hχ_diff R) (hg_diff x), inner_add_right, inner_smul_right,
          inner_smul_right]
      rw [heq]
      have hin1 : Tendsto (fun R : ℕ ↦ ⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (radialCutoff d R) x⟫_ℝ) atTop (𝓝 0) := by
        simp_rw [ProbabilityTheory.inner_eucGrad]
        simpa only [Function.comp_def, map_zero] using
          ((fderiv ℝ f x).continuous.tendsto 0).comp hgrad_zero
      simpa using (tendsto_const_nhds.mul hin1).add
        ((tendsto_radialCutoff d x).mul tendsto_const_nhds)
  exact tendsto_nhds_unique hlhs_tendsto (hrhs_tendsto.congr fun R ↦ (h_ibp_R R).symm)

/-- Symmetry (self-adjointness in $L^2(\mu)$) of `langevinGenerator`:
$\langle (-\mathcal{L}) f, g \rangle_\mu = \langle f, (-\mathcal{L}) g \rangle_\mu$. -/
theorem integral_neg_langevinGenerator_mul_symm
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf_mem : MemLp f 2 (gibbsMeasure V β))
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β))
    (hf_gen : MemLp (langevinGenerator V β f) 2 (gibbsMeasure V β))
    (hg_mem : MemLp g 2 (gibbsMeasure V β))
    (hg_grad : MemLp (ProbabilityTheory.eucGrad g) 2 (gibbsMeasure V β))
    (hg_gen : MemLp (langevinGenerator V β g) 2 (gibbsMeasure V β)) :
    ∫ x, (-langevinGenerator V β f x) * g x ∂(gibbsMeasure V β) =
      ∫ x, f x * (-langevinGenerator V β g x) ∂(gibbsMeasure V β) := by
  rw [integral_neg_langevinGenerator_mul_eq hV hβ h_int hf (hg.of_le one_le_two)
    hf_grad hf_gen hg_mem hg_grad]
  have hsym := integral_neg_langevinGenerator_mul_eq hV hβ h_int hg (hf.of_le one_le_two)
    hg_grad hg_gen hf_mem hf_grad
  have hcomm :
      ∫ x, ⟪ProbabilityTheory.eucGrad f x, ProbabilityTheory.eucGrad g x⟫_ℝ ∂(gibbsMeasure V β) =
        ∫ x, ⟪ProbabilityTheory.eucGrad g x, ProbabilityTheory.eucGrad f x⟫_ℝ
          ∂(gibbsMeasure V β) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  rw [hcomm, ← hsym]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Stationarity of `gibbsMeasure V β` for `langevinGenerator`:
$\int_{\mathbb{R}^d} \mathcal{L} f\,\mathrm{d}\mu = 0$. -/
theorem integral_langevinGenerator_eq_zero
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β))
    (hf_gen : MemLp (langevinGenerator V β f) 2 (gibbsMeasure V β)) :
    ∫ x, langevinGenerator V β f x ∂(gibbsMeasure V β) = 0 := by
  have : IsProbabilityMeasure (gibbsMeasure V β) :=
    isProbabilityMeasure_gibbsMeasure hV.continuous h_int
  have h1_grad : MemLp (ProbabilityTheory.eucGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))
      2 (gibbsMeasure V β) := by
    rw [show ProbabilityTheory.eucGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 from
      funext (ProbabilityTheory.eucGrad_const 1)]
    exact memLp_const 0
  have hibp := integral_neg_langevinGenerator_mul_eq hV hβ h_int hf contDiff_const
    hf_grad hf_gen (memLp_const 1) h1_grad
  simp only [mul_one, ProbabilityTheory.eucGrad_const, inner_zero_right, integral_zero,
    mul_zero, integral_neg, neg_eq_zero] at hibp
  exact hibp

/-- Dirichlet energy identity $\int_{\mathbb{R}^d} (-\mathcal{L} f)\,f\,\mathrm{d}\mu =
\mathcal{E}(f)$. -/
theorem integral_neg_langevinGenerator_mul_self
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_mem : MemLp f 2 (gibbsMeasure V β))
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β))
    (hf_gen : MemLp (langevinGenerator V β f) 2 (gibbsMeasure V β)) :
    ∫ x, (-langevinGenerator V β f x) * f x ∂(gibbsMeasure V β) =
      generatorEnergy V β f := by
  rw [integral_neg_langevinGenerator_mul_eq hV hβ h_int hf (hf.of_le one_le_two)
    hf_grad hf_gen hf_mem hf_grad, generatorEnergy_def]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)

end SelfAdjointness

/-! ### 4. Bochner Hessian Identity -/

section BochnerIdentity

variable {d : ℕ}

/-- Hessian bilinear form $\mathrm{Hess}\,V(x)(u, v) =
\sum_{i, j} \partial_i \partial_j V(x)\,u_i\,v_j$. -/
def eucHessianBil (V : EuclideanSpace ℝ (Fin d) → ℝ) (x u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ProbabilityTheory.eucHessian i j V x * u i * v j

/-- Definitional unfolding of `eucHessianBil`. -/
theorem eucHessianBil_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucHessianBil V =
      fun x u v ↦ ∑ i : Fin d, ∑ j : Fin d, ProbabilityTheory.eucHessian i j V x * u i * v j := rfl

/-- Pointwise evaluation of `eucHessianBil`. -/
@[simp, grind =]
theorem eucHessianBil_apply (V : EuclideanSpace ℝ (Fin d) → ℝ) (x u v : EuclideanSpace ℝ (Fin d)) :
    eucHessianBil V x u v =
      ∑ i : Fin d, ∑ j : Fin d, ProbabilityTheory.eucHessian i j V x * u i * v j := rfl

/-- Squared Frobenius norm of the Euclidean Hessian:
$|\nabla^2 f(x)|_F^2 = \sum_{i, j} (\partial_i \partial_j f(x))^2$. -/
def eucHessianFrobSq (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ProbabilityTheory.eucHessian i j f x ^ 2

/-- Definitional unfolding of `eucHessianFrobSq`. -/
theorem eucHessianFrobSq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucHessianFrobSq f =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ProbabilityTheory.eucHessian i j f x ^ 2 := rfl

/-- Pointwise evaluation of `eucHessianFrobSq`. -/
@[simp, grind =]
theorem eucHessianFrobSq_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianFrobSq f x =
      ∑ i : Fin d, ∑ j : Fin d, ProbabilityTheory.eucHessian i j f x ^ 2 := rfl

/-- Nonnegativity of `eucHessianFrobSq`. -/
theorem eucHessianFrobSq_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ eucHessianFrobSq f x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Symmetry of mixed second partial derivatives $\partial_i \partial_j f(x) =
\partial_j \partial_i f(x)$ for $C^2$ functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem eucHessian_symm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucHessian i j f x = ProbabilityTheory.eucHessian j i f x := by
  have hsecond : ∀ a b : Fin d, ProbabilityTheory.eucHessian a b f x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (by norm_num) |>.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hcomp : fderiv ℝ (ProbabilityTheory.eucPartial b f) x =
        ev.comp (fderiv ℝ (fderiv ℝ f) x) := (ev.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    rw [ProbabilityTheory.eucHessian_apply, ProbabilityTheory.eucPartial_apply, hcomp]
    simp [ev]
  rw [hsecond i j, hsecond j i]
  exact (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) _ _

private lemma eucPartial_norm_sq_eucGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucPartial i (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x =
      ∑ j : Fin d,
        2 * ProbabilityTheory.eucPartial j f x * ProbabilityTheory.eucHessian i j f x := by
  have hsum_fn : (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) =
      fun y ↦ ∑ j : Fin d, ProbabilityTheory.eucPartial j f y ^ 2 :=
    funext (ProbabilityTheory.norm_sq_eucGrad_eq_sum f)
  have hd : ∀ j : Fin d, DifferentiableAt ℝ (ProbabilityTheory.eucPartial j f) x := fun j ↦
    ((contDiff_eucPartial hf j).contDiffAt (x := x)).differentiableAt one_ne_zero
  rw [hsum_fn, ProbabilityTheory.eucPartial_apply,
    fderiv_finset_sum_apply Finset.univ (fun j y ↦ ProbabilityTheory.eucPartial j f y ^ 2) x _
      fun j _ ↦ (hd j).pow 2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : (fun y ↦ ProbabilityTheory.eucPartial j f y ^ 2) =
      fun y ↦ ProbabilityTheory.eucPartial j f y * ProbabilityTheory.eucPartial j f y :=
    funext fun _ ↦ sq _
  rw [hsq, fderiv_mul_apply (hd j) (hd j),
    ← ProbabilityTheory.eucPartial_apply, ← ProbabilityTheory.eucHessian_apply]
  ring

/-- Pointwise Bochner Hessian identity on `EuclideanSpace ℝ (Fin d)`:
$\frac{1}{2}\Delta|\nabla f|^2 = \langle \nabla(\Delta f), \nabla f \rangle + |\nabla^2 f|_F^2$. -/
theorem eucLaplacian_norm_sq_eucGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin d)) :
    (2 : ℝ)⁻¹ * ProbabilityTheory.eucLaplacian
      (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x =
      ⟪ProbabilityTheory.eucGrad (ProbabilityTheory.eucLaplacian f) x,
        ProbabilityTheory.eucGrad f x⟫_ℝ + eucHessianFrobSq f x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hp_eq : ∀ i : Fin d,
      ProbabilityTheory.eucPartial i (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) =
        fun y ↦ ∑ j : Fin d,
          2 * ProbabilityTheory.eucPartial j f y * ProbabilityTheory.eucHessian i j f y :=
    fun i ↦ funext (eucPartial_norm_sq_eucGrad hf2 i)
  have hhess_diag : ∀ i : Fin d,
      ProbabilityTheory.eucHessian i i (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x =
        ∑ j : Fin d, (2 * ProbabilityTheory.eucHessian i j f x ^ 2 +
          2 * ProbabilityTheory.eucPartial j f x *
            ProbabilityTheory.eucPartial i (ProbabilityTheory.eucHessian i j f) x) := by
    intro i
    have hd1 : ∀ j : Fin d, DifferentiableAt ℝ (ProbabilityTheory.eucPartial j f) x := fun j ↦
      ((contDiff_eucPartial hf2 j).contDiffAt (x := x)).differentiableAt one_ne_zero
    have hd2 : ∀ j : Fin d, DifferentiableAt ℝ (ProbabilityTheory.eucHessian i j f) x := fun j ↦
      ((contDiff_eucPartial (contDiff_eucPartial hf j) i).contDiffAt
        (x := x)).differentiableAt one_ne_zero
    rw [ProbabilityTheory.eucHessian_apply, hp_eq i, ProbabilityTheory.eucPartial_apply,
      fderiv_finset_sum_apply Finset.univ
        (fun j y ↦ 2 * ProbabilityTheory.eucPartial j f y * ProbabilityTheory.eucHessian i j f y)
        x _ fun j _ ↦ ((hd1 j).const_mul 2).mul (hd2 j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_mul_apply ((hd1 j).const_mul 2) (hd2 j), fderiv_const_mul_apply 2 (hd1 j),
      ← ProbabilityTheory.eucPartial_apply, ← ProbabilityTheory.eucHessian_apply,
      ← ProbabilityTheory.eucPartial_apply]
    ring
  have hlap_expand :
      (2 : ℝ)⁻¹ * ProbabilityTheory.eucLaplacian
        (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x =
        eucHessianFrobSq f x + ∑ i : Fin d, ∑ j : Fin d,
          ProbabilityTheory.eucPartial j f x *
            ProbabilityTheory.eucPartial i (ProbabilityTheory.eucHessian i j f) x := by
    rw [ProbabilityTheory.eucLaplacian_apply]
    simp only [hhess_diag, Finset.sum_add_distrib]
    rw [mul_add, eucHessianFrobSq_apply]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  have hcomm_third : ∀ i j : Fin d,
      ProbabilityTheory.eucPartial i (ProbabilityTheory.eucHessian i j f) x =
        ProbabilityTheory.eucPartial j (ProbabilityTheory.eucHessian i i f) x := fun i j ↦ by
    rw [show ProbabilityTheory.eucHessian i j f = ProbabilityTheory.eucHessian j i f from
      funext (eucHessian_symm hf2 i j)]
    exact eucHessian_symm (contDiff_eucPartial hf i) i j x
  have hgrad_lap :
      ⟪ProbabilityTheory.eucGrad (ProbabilityTheory.eucLaplacian f) x,
        ProbabilityTheory.eucGrad f x⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d,
          ProbabilityTheory.eucPartial j f x *
            ProbabilityTheory.eucPartial i (ProbabilityTheory.eucHessian i j f) x := by
    rw [ProbabilityTheory.inner_eucGrad_eq_sum]
    have hpartial_lap : ∀ j : Fin d,
        ProbabilityTheory.eucPartial j (ProbabilityTheory.eucLaplacian f) x =
          ∑ i : Fin d, ProbabilityTheory.eucPartial j (ProbabilityTheory.eucHessian i i f) x := by
      intro j
      rw [show ProbabilityTheory.eucLaplacian f =
        fun y ↦ ∑ i : Fin d, ProbabilityTheory.eucHessian i i f y from rfl,
        ProbabilityTheory.eucPartial_apply,
        fderiv_finset_sum_apply Finset.univ (fun i y ↦ ProbabilityTheory.eucHessian i i f y)
          x _ fun i _ ↦
            ((contDiff_eucPartial (contDiff_eucPartial hf i) i).contDiffAt
              (x := x)).differentiableAt one_ne_zero]
      rfl
    simp_rw [hpartial_lap, ProbabilityTheory.eucGrad_coord, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcomm_third i j, mul_comm]
  rw [hlap_expand, hgrad_lap, add_comm]

private lemma eucPartial_langevinGenerator
    {V f : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 3 f) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucPartial j (langevinGenerator V β f) x =
      -(∑ i : Fin d,
        (ProbabilityTheory.eucHessian j i V x * ProbabilityTheory.eucPartial i f x +
          ProbabilityTheory.eucPartial i V x * ProbabilityTheory.eucHessian j i f x)) +
      β⁻¹ * ProbabilityTheory.eucPartial j (ProbabilityTheory.eucLaplacian f) x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hgen_eq : langevinGenerator V β f =
      fun y ↦ -(∑ i : Fin d, ProbabilityTheory.eucPartial i V y *
        ProbabilityTheory.eucPartial i f y) + β⁻¹ * ProbabilityTheory.eucLaplacian f y := by
    ext y; rw [langevinGenerator_apply, ProbabilityTheory.inner_eucGrad_eq_sum]
    refine congrArg (· + _) (congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [ProbabilityTheory.eucGrad_coord]
  have hdV : ∀ i : Fin d, DifferentiableAt ℝ (ProbabilityTheory.eucPartial i V) x := fun i ↦
    ((contDiff_eucPartial hV i).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hdf : ∀ i : Fin d, DifferentiableAt ℝ (ProbabilityTheory.eucPartial i f) x := fun i ↦
    ((contDiff_eucPartial hf2 i).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hsum_der : DifferentiableAt ℝ
      (fun y ↦ ∑ i : Fin d, ProbabilityTheory.eucPartial i V y *
        ProbabilityTheory.eucPartial i f y) x :=
    DifferentiableAt.fun_sum fun i _ ↦ (hdV i).mul (hdf i)
  have hlap_der : DifferentiableAt ℝ (ProbabilityTheory.eucLaplacian f) x :=
    ((contDiff_eucLaplacian hf).contDiffAt (x := x)).differentiableAt one_ne_zero
  have hfd_add : fderiv ℝ
      (fun y ↦ -(∑ i : Fin d, ProbabilityTheory.eucPartial i V y *
        ProbabilityTheory.eucPartial i f y) + β⁻¹ * ProbabilityTheory.eucLaplacian f y) x =
      -fderiv ℝ (fun y ↦ ∑ i : Fin d, ProbabilityTheory.eucPartial i V y *
        ProbabilityTheory.eucPartial i f y) x +
        fderiv ℝ (fun y ↦ β⁻¹ * ProbabilityTheory.eucLaplacian f y) x :=
    (fderiv_add hsum_der.neg (hlap_der.const_mul β⁻¹)).trans (congrArg (· + _) fderiv_neg)
  rw [hgen_eq, ProbabilityTheory.eucPartial_apply, hfd_add, add_apply, neg_apply,
    fderiv_finset_sum_apply Finset.univ
      (fun i y ↦ ProbabilityTheory.eucPartial i V y * ProbabilityTheory.eucPartial i f y)
      x _ fun i _ ↦ (hdV i).mul (hdf i),
    fderiv_const_mul_apply β⁻¹ hlap_der, ← ProbabilityTheory.eucPartial_apply]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_mul_apply (hdV i) (hdf i), ← ProbabilityTheory.eucPartial_apply,
    ← ProbabilityTheory.eucPartial_apply, ← ProbabilityTheory.eucHessian_apply,
    ← ProbabilityTheory.eucHessian_apply]

/-- Pointwise gradient commutator identity for `langevinGenerator`:
$-\langle \nabla f, \nabla(\mathcal{L} f) \rangle =
\mathrm{Hess}\,V(\nabla f, \nabla f) - \frac{1}{2}\mathcal{L}(|\nabla f|^2) +
\beta^{-1} |\nabla^2 f|_F^2$. -/
theorem inner_eucGrad_langevinGenerator
    {V f : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin d)) :
    -⟪ProbabilityTheory.eucGrad f x,
      ProbabilityTheory.eucGrad (langevinGenerator V β f) x⟫_ℝ =
      eucHessianBil V x (ProbabilityTheory.eucGrad f x) (ProbabilityTheory.eucGrad f x) -
        (2 : ℝ)⁻¹ * langevinGenerator V β
          (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x +
        β⁻¹ * eucHessianFrobSq f x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [real_inner_comm, ProbabilityTheory.inner_eucGrad_eq_sum, ← Finset.sum_neg_distrib]
  simp_rw [eucPartial_langevinGenerator hV hf _ x, ProbabilityTheory.eucGrad_coord]
  have hsplit :
      (∑ j : Fin d,
        -((-(∑ i : Fin d,
          (ProbabilityTheory.eucHessian j i V x * ProbabilityTheory.eucPartial i f x +
            ProbabilityTheory.eucPartial i V x * ProbabilityTheory.eucHessian j i f x)) +
          β⁻¹ * ProbabilityTheory.eucPartial j (ProbabilityTheory.eucLaplacian f) x) *
        ProbabilityTheory.eucPartial j f x)) =
      (∑ j : Fin d, ∑ i : Fin d,
        ProbabilityTheory.eucHessian j i V x * ProbabilityTheory.eucPartial i f x *
          ProbabilityTheory.eucPartial j f x) +
      (∑ j : Fin d, ∑ i : Fin d,
        ProbabilityTheory.eucPartial i V x * ProbabilityTheory.eucPartial j f x *
          ProbabilityTheory.eucHessian j i f x) -
      β⁻¹ * (∑ j : Fin d,
        ProbabilityTheory.eucPartial j (ProbabilityTheory.eucLaplacian f) x *
          ProbabilityTheory.eucPartial j f x) := by
    simp only [neg_add, neg_neg, add_mul, neg_mul, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.mul_sum]
    rw [sub_eq_add_neg]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg Neg.neg ?_)
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  have hpiece1 :
      (∑ j : Fin d, ∑ i : Fin d,
        ProbabilityTheory.eucHessian j i V x * ProbabilityTheory.eucPartial i f x *
          ProbabilityTheory.eucPartial j f x) =
        eucHessianBil V x (ProbabilityTheory.eucGrad f x) (ProbabilityTheory.eucGrad f x) := by
    rw [Finset.sum_comm, eucHessianBil_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eucHessian_symm hV j i x, ProbabilityTheory.eucGrad_coord, ProbabilityTheory.eucGrad_coord]
  have hpiece2 :
      (∑ j : Fin d, ∑ i : Fin d,
        ProbabilityTheory.eucPartial i V x * ProbabilityTheory.eucPartial j f x *
          ProbabilityTheory.eucHessian j i f x) =
        (2 : ℝ)⁻¹ * ⟪ProbabilityTheory.eucGrad V x,
          ProbabilityTheory.eucGrad (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x⟫_ℝ := by
    rw [Finset.sum_comm, ProbabilityTheory.inner_eucGrad_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ProbabilityTheory.eucGrad_coord, eucPartial_norm_sq_eucGrad hf2 i x, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eucHessian_symm hf2 j i x]; ring
  have hpiece3 :
      (∑ j : Fin d,
        ProbabilityTheory.eucPartial j (ProbabilityTheory.eucLaplacian f) x *
          ProbabilityTheory.eucPartial j f x) =
        (2 : ℝ)⁻¹ * ProbabilityTheory.eucLaplacian
          (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x - eucHessianFrobSq f x := by
    have hgrad_lap :
        (∑ j : Fin d,
          ProbabilityTheory.eucPartial j (ProbabilityTheory.eucLaplacian f) x *
            ProbabilityTheory.eucPartial j f x) =
          ⟪ProbabilityTheory.eucGrad (ProbabilityTheory.eucLaplacian f) x,
            ProbabilityTheory.eucGrad f x⟫_ℝ := by
      rw [ProbabilityTheory.inner_eucGrad_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ProbabilityTheory.eucGrad_coord]
    rw [hgrad_lap]; linarith [eucLaplacian_norm_sq_eucGrad hf x]
  rw [hsplit, hpiece1, hpiece2, hpiece3, langevinGenerator_apply]; ring

private lemma contDiff_norm_sq_eucGrad {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) := by
  have hsum_fn : (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) =
      fun y ↦ ∑ i : Fin d, ProbabilityTheory.eucPartial i f y ^ 2 :=
    funext (ProbabilityTheory.norm_sq_eucGrad_eq_sum f)
  rw [hsum_fn]
  exact ContDiff.sum (s := Finset.univ) fun i _ ↦ (contDiff_eucPartial hf i).pow 2

/-- Bochner Hessian $L^2(\mu)$ identity for the squared overdamped Langevin generator:
$\int_{\mathbb{R}^d} (\mathcal{L} f)^2\,\mathrm{d}\mu =
\beta^{-1} \int_{\mathbb{R}^d}
\big[\mathrm{Hess}\,V(\nabla f, \nabla f) + \beta^{-1} |\nabla^2 f|_F^2\big]\,\mathrm{d}\mu$. -/
theorem integral_sq_langevinGenerator_eq
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β))
    (hf_gen : MemLp (langevinGenerator V β f) 2 (gibbsMeasure V β))
    (hf_grad_gen : MemLp (ProbabilityTheory.eucGrad (langevinGenerator V β f)) 2
      (gibbsMeasure V β))
    (hf_grad_sq_grad : MemLp
      (ProbabilityTheory.eucGrad (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2)) 2
      (gibbsMeasure V β))
    (hf_grad_sq_gen : MemLp
      (langevinGenerator V β (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2)) 2
      (gibbsMeasure V β)) :
    ∫ x, langevinGenerator V β f x ^ 2 ∂(gibbsMeasure V β) =
      β⁻¹ * ∫ x,
        (eucHessianBil V x (ProbabilityTheory.eucGrad f x) (ProbabilityTheory.eucGrad f x) +
          β⁻¹ * eucHessianFrobSq f x) ∂(gibbsMeasure V β) := by
  set μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV.continuous h_int
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hibp1 := integral_neg_langevinGenerator_mul_eq hV hβ h_int hf2
    (contDiff_langevinGenerator (n := 1) hV hf3) hf_grad hf_gen hf_gen hf_grad_gen
  have hlhs_sq :
      ∫ x, langevinGenerator V β f x ^ 2 ∂μ =
        - ∫ x, (-langevinGenerator V β f x) * langevinGenerator V β f x ∂μ := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hstep1 :
      ∫ x, langevinGenerator V β f x ^ 2 ∂μ =
        β⁻¹ * ∫ x, (-⟪ProbabilityTheory.eucGrad f x,
          ProbabilityTheory.eucGrad (langevinGenerator V β f) x⟫_ℝ) ∂μ := by
    rw [hlhs_sq, hibp1]
    change -(β⁻¹ * ∫ x, ⟪ProbabilityTheory.eucGrad f x,
      ProbabilityTheory.eucGrad (langevinGenerator V β f) x⟫_ℝ ∂μ) = _
    rw [← mul_neg, ← integral_neg]
  have hzero :
      ∫ x, langevinGenerator V β (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x ∂μ = 0 :=
    integral_langevinGenerator_eq_zero hV hβ h_int (contDiff_norm_sq_eucGrad (n := 2) hf3)
      hf_grad_sq_grad hf_grad_sq_gen
  have hint_inner :
      Integrable (fun x ↦ -⟪ProbabilityTheory.eucGrad f x,
        ProbabilityTheory.eucGrad (langevinGenerator V β f) x⟫_ℝ) μ :=
    (integrable_mul_of_memLp_two hf_grad hf_grad_gen).mono'
      ((ProbabilityTheory.continuous_eucGrad (hf.of_le (by norm_num))).inner
        (ProbabilityTheory.continuous_eucGrad
          (contDiff_langevinGenerator (n := 1) hV hf3))).neg.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [norm_neg, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hint_gen_sq :
      Integrable (fun x ↦ (2 : ℝ)⁻¹ *
        langevinGenerator V β (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x) μ :=
    (hf_grad_sq_gen.integrable one_le_two).const_mul (2 : ℝ)⁻¹
  have hpoint :
      (fun x ↦ eucHessianBil V x (ProbabilityTheory.eucGrad f x) (ProbabilityTheory.eucGrad f x) +
        β⁻¹ * eucHessianFrobSq f x) =
      fun x ↦ -⟪ProbabilityTheory.eucGrad f x,
        ProbabilityTheory.eucGrad (langevinGenerator V β f) x⟫_ℝ +
        (2 : ℝ)⁻¹ * langevinGenerator V β (fun y ↦ ‖ProbabilityTheory.eucGrad f y‖ ^ 2) x := by
    ext x; linarith [inner_eucGrad_langevinGenerator β hV hf3 x]
  rw [hstep1, hpoint, integral_add hint_inner hint_gen_sq, integral_const_mul, hzero, mul_zero,
    add_zero]

end BochnerIdentity

/-! ### 5. Concrete 1D Ornstein–Uhlenbeck Witness -/

section OrnsteinUhlenbeckWitness

/-- Harmonic potential $V(x) = \frac{1}{2} x_0^2$ of the 1D Ornstein–Uhlenbeck process. -/
def ouPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (2 : ℝ)⁻¹ * x 0 ^ 2

/-- Definitional unfolding of `ouPotential`. -/
theorem ouPotential_def : ouPotential = fun x : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ)⁻¹ * x 0 ^ 2 :=
  rfl

/-- Pointwise evaluation of `ouPotential`. -/
@[simp, grind =]
theorem ouPotential_apply (x : EuclideanSpace ℝ (Fin 1)) : ouPotential x = (2 : ℝ)⁻¹ * x 0 ^ 2 :=
  rfl

/-- Linear coordinate observable $f(x) = x_0$ on `EuclideanSpace ℝ (Fin 1)`. -/
def ouObservable (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

/-- Definitional unfolding of `ouObservable`. -/
theorem ouObservable_def : ouObservable = fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := rfl

/-- Pointwise evaluation of `ouObservable`. -/
@[simp, grind =]
theorem ouObservable_apply (x : EuclideanSpace ℝ (Fin 1)) : ouObservable x = x 0 := rfl

private lemma contDiff_coord0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff

/-- Smoothness (`ContDiff ℝ ⊤`) of `ouPotential`. -/
theorem contDiff_ouPotential : ContDiff ℝ ⊤ ouPotential :=
  contDiff_const.mul (contDiff_coord0.pow 2)

/-- Smoothness (`ContDiff ℝ ⊤`) of `ouObservable`. -/
theorem contDiff_ouObservable : ContDiff ℝ ⊤ ouObservable := contDiff_coord0

private noncomputable def fin1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := t • EuclideanSpace.single 0 1
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp
  map_add' a b := add_smul a b _
  map_smul' c a := mul_smul c a _
  norm_map' t := by simp [norm_smul]

private lemma integral_fin1_eq (g : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), g (x 0) = ∫ t : ℝ, g t := by
  have hemp : MeasurableEmbedding (fin1Equiv.symm : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    fin1Equiv.symm.toHomeomorph.measurableEmbedding
  have hmap : (volume : Measure ℝ) = Measure.map fin1Equiv.symm volume :=
    fin1Equiv.symm.measurePreserving.map_eq.symm
  conv_rhs => rw [hmap]
  rw [hemp.integral_map]; rfl

private lemma integrable_fin1_iff (g : ℝ → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) volume ↔ Integrable g volume := by
  have hemp : MeasurableEmbedding (fin1Equiv.symm : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    fin1Equiv.symm.toHomeomorph.measurableEmbedding
  have hmap : (volume : Measure ℝ) = Measure.map fin1Equiv.symm volume :=
    fin1Equiv.symm.measurePreserving.map_eq.symm
  conv_rhs => rw [hmap]
  rw [hemp.integrable_map_iff]; rfl

/-- Integrability of the 1D Ornstein–Uhlenbeck Gibbs density $\exp(-x_0^2 / 2)$. -/
theorem integrable_gibbsDensity_ouPotential :
    Integrable (gibbsDensity ouPotential 1) volume := by
  have hfn : gibbsDensity ouPotential 1 =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(2 : ℝ)⁻¹ * x 0 ^ 2) := by
    ext x; simp [gibbsDensity_apply, ouPotential_apply]
  rw [hfn]
  exact (integrable_fin1_iff (fun t : ℝ ↦ Real.exp (-(2 : ℝ)⁻¹ * t ^ 2))).mpr
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹))

/-- The 1D Ornstein–Uhlenbeck Gibbs distribution is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure_ou :
    IsProbabilityMeasure (gibbsMeasure ouPotential 1) :=
  isProbabilityMeasure_gibbsMeasure contDiff_ouPotential.continuous
    integrable_gibbsDensity_ouPotential

/-- Gradient of `ouObservable` is the constant unit basis vector $e_0$. -/
theorem eucGrad_ouObservable (x : EuclideanSpace ℝ (Fin 1)) :
    ProbabilityTheory.eucGrad ouObservable x = EuclideanSpace.single 0 1 := by
  apply ext_inner_right ℝ; intro v
  rw [ProbabilityTheory.inner_eucGrad, EuclideanSpace.inner_single_left]
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    ContinuousLinearMap.hasFDerivAt
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) |>.fderiv
  rw [ouObservable_def, hfd]; simp

/-- Gradient of `ouPotential` at $x$ equals $x$. -/
theorem eucGrad_ouPotential (x : EuclideanSpace ℝ (Fin 1)) :
    ProbabilityTheory.eucGrad ouPotential x = x := by
  apply ext_inner_right ℝ; intro v
  rw [ProbabilityTheory.inner_eucGrad, PiLp.inner_apply, Fin.sum_univ_one, real_inner_eq_re_inner]
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    ContinuousLinearMap.hasFDerivAt
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
  have hdou := ((hd0.pow 2).const_mul (2 : ℝ)⁻¹).fderiv
  rw [ouPotential_def, hdou]; simp; ring

/-- Second partial derivative of `ouPotential` equals `1`. -/
theorem eucHessian_ouPotential (x : EuclideanSpace ℝ (Fin 1)) :
    ProbabilityTheory.eucHessian 0 0 ouPotential x = 1 := by
  have hp : ProbabilityTheory.eucPartial 0 ouPotential = fun y ↦ y 0 := by
    ext y; rw [← ProbabilityTheory.eucGrad_coord, eucGrad_ouPotential]
  have hobs : ProbabilityTheory.eucGrad (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x =
      EuclideanSpace.single 0 1 := eucGrad_ouObservable x
  rw [ProbabilityTheory.eucHessian_apply, hp, ← ProbabilityTheory.eucGrad_coord, hobs]; simp

/-- Second partial derivative of `ouObservable` equals `0`. -/
theorem eucHessian_ouObservable (x : EuclideanSpace ℝ (Fin 1)) :
    ProbabilityTheory.eucHessian 0 0 ouObservable x = 0 := by
  have hp : ProbabilityTheory.eucPartial 0 ouObservable = fun _ ↦ 1 := by
    ext y; rw [← ProbabilityTheory.eucGrad_coord, eucGrad_ouObservable]; simp
  rw [ProbabilityTheory.eucHessian_apply, hp]; simp [ProbabilityTheory.eucPartial_apply]

/-- Action of the 1D Ornstein–Uhlenbeck generator on `ouObservable`:
$\mathcal{L} f(x) = -x_0$. -/
theorem langevinGenerator_ouObservable (x : EuclideanSpace ℝ (Fin 1)) :
    langevinGenerator ouPotential 1 ouObservable x = -x 0 := by
  rw [langevinGenerator_apply, eucGrad_ouPotential, eucGrad_ouObservable,
    EuclideanSpace.inner_single_right]
  have hlap : ProbabilityTheory.eucLaplacian ouObservable x = 0 := by
    rw [ProbabilityTheory.eucLaplacian_apply, Fin.sum_univ_one, eucHessian_ouObservable]
  rw [hlap]; simp

private lemma gaussian_second_moment_eq :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)) volume ∧
      ∫ t : ℝ, t ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) =
        ∫ t : ℝ, Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) := by
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      (by norm_num : (-1 : ℝ) < 2)
    refine h.congr (Eventually.of_forall fun t ↦ ?_); dsimp only; rw [← Real.rpow_two]
  have hint0 : Integrable (fun t : ℝ ↦ Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hint1 : Integrable (fun t : ℝ ↦ t * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)) volume := by
    refine (hint0.add hint2).mono'
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    calc |t| * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)
        ≤ (1 + t ^ 2) * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) + t ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) := by ring
  refine ⟨hint2, ?_⟩
  let u : ℝ → ℝ := fun t ↦ t
  let v : ℝ → ℝ := fun t ↦ -Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (t * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 : ℝ)⁻¹ * s ^ 2) (-t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (-(2 : ℝ)⁻¹) using 1; ring
    convert h1.exp.neg using 1; ring
  have hfv : ∀ t : ℝ, (fderiv ℝ v t) 1 = t * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) := fun t ↦ by
    rw [(hv_deriv t).hasFDerivAt.fderiv]; simp
  have hfu : ∀ t : ℝ, (fderiv ℝ u t) 1 = 1 := fun t ↦ by
    have h : fderiv ℝ u t = ContinuousLinearMap.id ℝ ℝ := fderiv_fun_id
    rw [h]; simp
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := (1 : ℝ)) (f := u) (g := v)
    (hint0.neg.congr (Eventually.of_forall fun t ↦ by simp [u, v, neg_mul]))
    (hint2.congr (Eventually.of_forall fun t ↦ by simp [u, hfv t, neg_mul]; ring))
    (hint1.neg.congr (Eventually.of_forall fun t ↦ by simp [u, v, neg_mul]))
    (fun _ _ ↦ differentiableAt_id) (fun t _ ↦ (hv_deriv t).differentiableAt)
  have hlhs : ∫ t : ℝ, u t * (fderiv ℝ v t) 1 =
      ∫ t : ℝ, t ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by simp [u, hfv t, neg_mul]; ring)
  have hrhs : - ∫ t : ℝ, (fderiv ℝ u t) 1 * v t =
      ∫ t : ℝ, Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [v, hfu t])
  rw [← hlhs, hibp, hrhs]

/-- Concrete 1D Ornstein–Uhlenbeck verification of the Bochner Hessian identity: both the
$L^2(\mu)$ squared generator integral and the Hessian–Frobenius right-hand side equal `1`, and
`integral_sq_langevinGenerator_eq` applies directly to `(ouPotential, 1, ouObservable)`. -/
theorem ou_bochner_hessian_witness :
    ∫ x, langevinGenerator ouPotential 1 ouObservable x ^ 2
      ∂(gibbsMeasure ouPotential 1) = 1 ∧
    (1 : ℝ)⁻¹ * ∫ x,
      (eucHessianBil ouPotential x
        (ProbabilityTheory.eucGrad ouObservable x)
        (ProbabilityTheory.eucGrad ouObservable x) +
        (1 : ℝ)⁻¹ * eucHessianFrobSq ouObservable x)
      ∂(gibbsMeasure ouPotential 1) = 1 := by
  have : IsProbabilityMeasure (gibbsMeasure ouPotential 1) := isProbabilityMeasure_gibbsMeasure_ou
  have hf_grad : MemLp (ProbabilityTheory.eucGrad ouObservable) 2 (gibbsMeasure ouPotential 1) := by
    rw [show ProbabilityTheory.eucGrad ouObservable = fun _ ↦ EuclideanSpace.single 0 1 from
      funext eucGrad_ouObservable]
    exact memLp_const _
  have hf_gen :
      MemLp (langevinGenerator ouPotential 1 ouObservable) 2 (gibbsMeasure ouPotential 1) := by
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal ((∫ y, gibbsDensity ouPotential 1 y)⁻¹ * gibbsDensity ouPotential 1 x)) :=
      (continuous_const.mul (continuous_gibbsDensity contDiff_ouPotential.continuous)).measurable
        |>.ennreal_ofReal
    rw [memLp_two_iff_integrable_sq
      ((continuous_langevinGenerator (contDiff_ouPotential.of_le (by norm_num))
        (contDiff_ouObservable.of_le (by norm_num))).aestronglyMeasurable),
      gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def,
      integrable_withDensity_iff hmeas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr :
        (fun x ↦ langevinGenerator ouPotential 1 ouObservable x ^ 2 *
          (ENNReal.ofReal ((∫ y, gibbsDensity ouPotential 1 y)⁻¹ *
            gibbsDensity ouPotential 1 x)).toReal) =
        fun x ↦ (gibbsPartition ouPotential 1)⁻¹ *
          (x 0 ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * x 0 ^ 2)) := by
      ext x
      rw [ENNReal.toReal_ofReal (mul_nonneg
        (inv_nonneg.mpr (integral_nonneg fun y ↦ (gibbsDensity_pos _ _ y).le))
        (gibbsDensity_pos _ _ _).le), ← gibbsPartition_def, langevinGenerator_ouObservable,
        gibbsDensity_apply, ouPotential_apply, neg_one_mul, neg_mul]
      ring
    rw [hcongr]
    refine Integrable.const_mul ?_ _
    rw [integrable_fin1_iff (fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2))]
    exact gaussian_second_moment_eq.1
  have hf_grad_gen :
      MemLp (ProbabilityTheory.eucGrad (langevinGenerator ouPotential 1 ouObservable)) 2
        (gibbsMeasure ouPotential 1) := by
    have hconst : ProbabilityTheory.eucGrad (langevinGenerator ouPotential 1 ouObservable) =
        fun _ ↦ -EuclideanSpace.single 0 1 := by
      refine funext fun x ↦ ?_
      apply ext_inner_right ℝ; intro v
      rw [ProbabilityTheory.inner_eucGrad, inner_neg_left, EuclideanSpace.inner_single_left]
      have heq : langevinGenerator ouPotential 1 ouObservable = fun y ↦ -ouObservable y :=
        funext langevinGenerator_ouObservable
      have hfd : fderiv ℝ (fun y ↦ -ouObservable y) x = -fderiv ℝ ouObservable x := fderiv_neg
      rw [heq, hfd, neg_apply, ← ProbabilityTheory.inner_eucGrad, eucGrad_ouObservable,
        EuclideanSpace.inner_single_left]
    rw [hconst]; exact memLp_const _
  have hnorm_sq_const :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖ProbabilityTheory.eucGrad ouObservable y‖ ^ 2) =
        fun _ ↦ (1 : ℝ) := by
    ext y; rw [eucGrad_ouObservable]; simp
  have hf_grad_sq_grad :
      MemLp (ProbabilityTheory.eucGrad
          (fun y ↦ ‖ProbabilityTheory.eucGrad ouObservable y‖ ^ 2)) 2
        (gibbsMeasure ouPotential 1) := by
    rw [hnorm_sq_const, show ProbabilityTheory.eucGrad
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = 0 from
      funext (ProbabilityTheory.eucGrad_const 1)]
    exact memLp_const 0
  have hf_grad_sq_gen :
      MemLp (langevinGenerator ouPotential 1
          (fun y ↦ ‖ProbabilityTheory.eucGrad ouObservable y‖ ^ 2)) 2
        (gibbsMeasure ouPotential 1) := by
    rw [hnorm_sq_const, show langevinGenerator ouPotential 1
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = 0 from
      funext (langevinGenerator_const ouPotential 1 1)]
    exact memLp_const 0
  have hid := integral_sq_langevinGenerator_eq
    (contDiff_ouPotential.of_le (by norm_num)) zero_lt_one
    integrable_gibbsDensity_ouPotential (contDiff_ouObservable.of_le (by norm_num))
    hf_grad hf_gen hf_grad_gen hf_grad_sq_grad hf_grad_sq_gen
  have hlhs :
      ∫ x, langevinGenerator ouPotential 1 ouObservable x ^ 2
        ∂(gibbsMeasure ouPotential 1) = 1 := by
    rw [integral_gibbsMeasure_eq contDiff_ouPotential.continuous]
    have hcongr :
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          normalizedGibbsDensity ouPotential 1 x *
            langevinGenerator ouPotential 1 ouObservable x ^ 2) =
        fun x ↦ (gibbsPartition ouPotential 1)⁻¹ *
          (x 0 ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * x 0 ^ 2)) := by
      ext x; rw [normalizedGibbsDensity_apply, gibbsDensity_apply, ouPotential_apply,
        langevinGenerator_ouObservable, neg_one_mul, neg_mul]; ring
    have hpart : gibbsPartition ouPotential 1 = ∫ t : ℝ, Real.exp (-(2 : ℝ)⁻¹ * t ^ 2) := by
      rw [gibbsPartition_def, ← integral_fin1_eq]; simp [gibbsDensity_apply, ouPotential_apply]
    rw [hcongr, integral_const_mul,
      integral_fin1_eq (fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 : ℝ)⁻¹ * t ^ 2)),
      gaussian_second_moment_eq.2, ← hpart]
    exact inv_mul_cancel₀
      (gibbsPartition_pos contDiff_ouPotential.continuous
        integrable_gibbsDensity_ouPotential).ne'
  exact ⟨hlhs, hid.symm.trans hlhs⟩

end OrnsteinUhlenbeckWitness

end Papers.arxiv_2307_00365

end
