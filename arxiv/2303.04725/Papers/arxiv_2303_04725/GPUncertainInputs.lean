module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Bethge, Maik Pfefferkorn, Alexander
   Rose, Jan Peters, Rolf Findeisen, "Model Predictive Control with Gaussian-Process-Supported
   Dynamical Constraints for Autonomous Vehicles", arXiv:2303.04725 (v1),
   https://arxiv.org/abs/2303.04725v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2303_04725.GPRegression
public import TauCeti.Probability.Distributions.Gaussian.Transforms
public import TauCeti.Probability.Moments.Mixture

/-!
# Gaussian Process Predictions at Uncertain Inputs and Taylor Linearization

Formalization of Subsection 3.3 (`GPModelling.tex:49-82`) of Johanna Bethge, Maik Pfefferkorn,
Alexander Rose, Jan Peters, and Rolf Findeisen, *Model Predictive Control with
Gaussian-Process-Supported Dynamical Constraints for Autonomous Vehicles*, `arXiv:2303.04725v1`,
under standard Lean axioms:

1. **Exact Uncertain-Input Predictive Distribution and Moments (Eqs. (6a)–(6b))**:
   exact Gaussian mixture law `gpUncertainPredictiveLaw` (`Measure.bind` of `gaussianReal`),
   Fubini / law of iterated expectations (`integral_id_gpUncertainPredictiveLaw`), law of total
   variance via `TauCeti.Probability.variance_bind` (`variance_id_gpUncertainPredictiveLaw`), and
   additive residual decomposition (`gpUncertainExactVar_additive_decomposition`).
2. **First-Order Taylor Linearization with Actual Fréchet Gradients (Eqs. (7a)–(7b))**:
   linearized posterior mean `gpLinearizedMeanFun`, predictive mean `gpLinearizedPredMean`, and
   predictive variance `gpLinearizedPredVar` using Mathlib's Fréchet `gradient` on
   `EuclideanSpace ℝ (Fin d)` (zero detached gradient parameters), exact derivation of
   Eqs. (7a)–(7b) from Eqs. (6a)–(6b), and exact Gaussian distribution of the linearized
   uncertain-input prediction (`hasLaw_gpLinearizedUncertain`).

## Main declarations

- `Papers.arxiv_2303_04725.gpUncertainPredictiveKernel`,
  `Papers.arxiv_2303_04725.gpUncertainPredictiveLaw`,
  `Papers.arxiv_2303_04725.gpUncertainExactMean`,
  `Papers.arxiv_2303_04725.gpUncertainExactVar`,
  `Papers.arxiv_2303_04725.integral_id_gpUncertainPredictiveLaw`,
  `Papers.arxiv_2303_04725.variance_id_gpUncertainPredictiveLaw`,
  `Papers.arxiv_2303_04725.gpUncertainExactVar_additive_decomposition`
- `Papers.arxiv_2303_04725.gpLinearizedMeanFun`,
  `Papers.arxiv_2303_04725.gpLinearizedPredMean`,
  `Papers.arxiv_2303_04725.gpLinearizedPredVar`,
  `Papers.arxiv_2303_04725.gpUncertainExactMean_linearized_eq`,
  `Papers.arxiv_2303_04725.gpUncertainExactVar_linearized_eq`,
  `Papers.arxiv_2303_04725.hasLaw_gpLinearizedUncertain`

## Source correspondence

In `GPModelling.tex`:
- Subsection 3.3 (`GPModelling.tex:49-82`), exact mixture integral (`GPModelling.tex:57`),
  Equations (6a)–(6b),
  Equations (7a)–(7b), and Gaussian law of the linearized model
  (`GPModelling.tex:81`): `gpUncertainPredictiveKernel` through `hasLaw_gpLinearizedUncertain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04725

open Matrix MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace NNReal

/-! ## Exact Uncertain-Input Predictive Distribution and Moments (Eqs. (6a)–(6b)) -/

section UncertainInputs

variable {Ω E : Type*}

/-- Conditional Gaussian posterior kernel $x \mapsto \mathcal{N}(m^+(x), \kappa^+(x))$ used to
form the exact uncertain-input predictive mixture (`GPModelling.tex:57`). -/
noncomputable def gpUncertainPredictiveKernel (mPlus κPlus : E → ℝ) (x : E) : Measure ℝ :=
  gaussianReal (mPlus x) (κPlus x).toNNReal

/-- Unfolding equation for `gpUncertainPredictiveKernel`. -/
theorem gpUncertainPredictiveKernel_def (mPlus κPlus : E → ℝ) (x : E) :
    gpUncertainPredictiveKernel mPlus κPlus x =
      gaussianReal (mPlus x) (κPlus x).toNNReal := rfl

/-- Measurability of `gpUncertainPredictiveKernel` when `mPlus` and `κPlus` are measurable. -/
theorem measurable_gpUncertainPredictiveKernel [MeasurableSpace E] {mPlus κPlus : E → ℝ}
    (hm : Measurable mPlus) (hκ : Measurable κPlus) :
    Measurable (gpUncertainPredictiveKernel mPlus κPlus) :=
  measurable_gaussianReal.comp (hm.prodMk hκ.real_toNNReal)

/-- Exact uncertain-input predictive distribution (`GPModelling.tex:57`):
$$p(\varphi(\zeta_*) \mid \mu_*, \Sigma_*, Z, \gamma) =
\int p(\varphi(\zeta_*) \mid \zeta_*, Z, \gamma)\, p(\zeta_*)\, d\zeta_*,$$
modeled canonically as the kernel pushforward `(P.map ζ_star).bind (gpUncertainPredictiveKernel
mPlus κPlus)`. -/
noncomputable def gpUncertainPredictiveLaw [MeasurableSpace Ω] [MeasurableSpace E]
    (mPlus κPlus : E → ℝ) (ζ_star : Ω → E) (P : Measure Ω) : Measure ℝ :=
  (P.map ζ_star).bind (gpUncertainPredictiveKernel mPlus κPlus)

/-- Unfolding equation for `gpUncertainPredictiveLaw`. -/
theorem gpUncertainPredictiveLaw_def [MeasurableSpace Ω] [MeasurableSpace E]
    (mPlus κPlus : E → ℝ) (ζ_star : Ω → E) (P : Measure Ω) :
    gpUncertainPredictiveLaw mPlus κPlus ζ_star P =
      (P.map ζ_star).bind (gpUncertainPredictiveKernel mPlus κPlus) := rfl

/-- Exact predictive mean at an uncertain input $\zeta_* : \Omega \to E$ (Eq. (6a),
): $\mu_{\varphi_*} = \mathbb{E}_{\zeta_*}[m^+(\zeta_*)]$. -/
noncomputable def gpUncertainExactMean [MeasurableSpace Ω]
    (mPlus : E → ℝ) (ζ_star : Ω → E) (P : Measure Ω) : ℝ :=
  ∫ ω, mPlus (ζ_star ω) ∂P

/-- Unfolding equation for `gpUncertainExactMean`. -/
theorem gpUncertainExactMean_def [MeasurableSpace Ω]
    (mPlus : E → ℝ) (ζ_star : Ω → E) (P : Measure Ω) :
    gpUncertainExactMean mPlus ζ_star P = ∫ ω, mPlus (ζ_star ω) ∂P := rfl

/-- Exact predictive variance at an uncertain input $\zeta_* : \Omega \to E$ (Eq. (6b),
):
$\sigma_{\varphi_*}^2 = \mathbb{E}_{\zeta_*}[\kappa^+(\zeta_*)] +
\mathrm{Var}_{\zeta_*}[m^+(\zeta_*)]$. -/
noncomputable def gpUncertainExactVar [MeasurableSpace Ω]
    (mPlus κPlus : E → ℝ) (ζ_star : Ω → E) (P : Measure Ω) : ℝ :=
  (∫ ω, κPlus (ζ_star ω) ∂P) + Var[mPlus ∘ ζ_star; P]

/-- Unfolding equation for `gpUncertainExactVar`. -/
theorem gpUncertainExactVar_def [MeasurableSpace Ω]
    (mPlus κPlus : E → ℝ) (ζ_star : Ω → E) (P : Measure Ω) :
    gpUncertainExactVar mPlus κPlus ζ_star P =
      (∫ ω, κPlus (ζ_star ω) ∂P) + Var[mPlus ∘ ζ_star; P] := rfl

/-- **Eq. (6a) via Fubini / law of iterated expectations (`GPModelling.tex:60-63`)**:
The mean of the exact uncertain-input predictive mixture `gpUncertainPredictiveLaw` equals
`gpUncertainExactMean mPlus ζ_star P`. -/
theorem integral_id_gpUncertainPredictiveLaw [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {mPlus κPlus : E → ℝ} {ζ_star : Ω → E}
    (hm : Measurable mPlus) (hκ : Measurable κPlus) (hζ : Measurable ζ_star)
    (hint : Integrable id (gpUncertainPredictiveLaw mPlus κPlus ζ_star P)) :
    ∫ y, y ∂gpUncertainPredictiveLaw mPlus κPlus ζ_star P =
      gpUncertainExactMean mPlus ζ_star P := by
  have hK : Measurable (gpUncertainPredictiveKernel mPlus κPlus) :=
    measurable_gpUncertainPredictiveKernel hm hκ
  rw [gpUncertainPredictiveLaw_def, gpUncertainExactMean_def]
  change ∫ y, id y ∂((P.map ζ_star).bind (gpUncertainPredictiveKernel mPlus κPlus)) = _
  rw [Measure.integral_bind hK.aemeasurable hint]
  have hmean : ∀ x : E, ∫ y, id y ∂gpUncertainPredictiveKernel mPlus κPlus x = mPlus x := fun x ↦ by
    simp [gpUncertainPredictiveKernel_def]
  simp_rw [hmean]
  exact integral_map hζ.aemeasurable hm.aestronglyMeasurable

/-- **Eq. (6b) via the law of total variance (`GPModelling.tex:60-65`)**:
The variance of the exact uncertain-input predictive mixture `gpUncertainPredictiveLaw` equals
`gpUncertainExactVar mPlus κPlus ζ_star P` whenever `κPlus` is pointwise nonnegative. -/
theorem variance_id_gpUncertainPredictiveLaw [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {mPlus κPlus : E → ℝ} {ζ_star : Ω → E}
    (hm : Measurable mPlus) (hκ : Measurable κPlus) (hζ : Measurable ζ_star)
    (hκ_nn : ∀ x, 0 ≤ κPlus x)
    (hmem : MemLp id 2 (gpUncertainPredictiveLaw mPlus κPlus ζ_star P)) :
    Var[id; gpUncertainPredictiveLaw mPlus κPlus ζ_star P] =
      gpUncertainExactVar mPlus κPlus ζ_star P := by
  have hK : Measurable (gpUncertainPredictiveKernel mPlus κPlus) :=
    measurable_gpUncertainPredictiveKernel hm hκ
  have _ : IsProbabilityMeasure (P.map ζ_star) :=
    ⟨by rw [Measure.map_apply hζ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob : ∀ᵐ x ∂P.map ζ_star,
      IsProbabilityMeasure (gpUncertainPredictiveKernel mPlus κPlus x) :=
    Filter.Eventually.of_forall fun x ↦ by
      rw [gpUncertainPredictiveKernel_def]; infer_instance
  rw [gpUncertainPredictiveLaw_def, gpUncertainExactVar_def,
    TauCeti.Probability.variance_bind hK hprob hmem]
  have h1 : (∫ x, Var[id; gpUncertainPredictiveKernel mPlus κPlus x] ∂P.map ζ_star) =
      ∫ ω, κPlus (ζ_star ω) ∂P := by
    simp_rw [gpUncertainPredictiveKernel_def, variance_id_gaussianReal,
      Real.coe_toNNReal _ (hκ_nn _)]
    exact integral_map hζ.aemeasurable hκ.aestronglyMeasurable
  have h2 : Var[fun x ↦ ∫ y, id y ∂gpUncertainPredictiveKernel mPlus κPlus x; P.map ζ_star] =
      Var[mPlus ∘ ζ_star; P] := by
    have hfun : (fun x ↦ ∫ y, id y ∂gpUncertainPredictiveKernel mPlus κPlus x) = mPlus := by
      ext x; simp [gpUncertainPredictiveKernel_def]
    rw [hfun, variance_map hm.aemeasurable hζ.aemeasurable]
  rw [h1, h2]

/-- **Additive residual decomposition of Eq. (6b)**: if a latent output $\varphi_* = m^+(\zeta_*) +
\varepsilon$ has uncorrelated residual $\varepsilon$ with variance $\mathbb{E}[\kappa^+(\zeta_*)]$,
then $\mathrm{Var}[\varphi_*] = \mathrm{gpUncertainExactVar}(m^+, \kappa^+, \zeta_*, P)$. -/
theorem gpUncertainExactVar_additive_decomposition [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {mPlus κPlus : E → ℝ} {ζ_star : Ω → E} {ε : Ω → ℝ}
    (hm : MemLp (mPlus ∘ ζ_star) 2 P) (hε : MemLp ε 2 P)
    (hcov : cov[mPlus ∘ ζ_star, ε; P] = 0)
    (hvarε : Var[ε; P] = ∫ ω, κPlus (ζ_star ω) ∂P) :
    Var[fun ω ↦ mPlus (ζ_star ω) + ε ω; P] = gpUncertainExactVar mPlus κPlus ζ_star P := by
  have hadd : Var[fun ω ↦ mPlus (ζ_star ω) + ε ω; P] =
      Var[mPlus ∘ ζ_star; P] + 2 * cov[mPlus ∘ ζ_star, ε; P] + Var[ε; P] :=
    variance_add hm hε
  rw [gpUncertainExactVar_def, hadd, hcov, hvarε]; ring

/-! ## First-Order Taylor Linearization Using Actual Fréchet Gradients (Eqs. (7a)–(7b)) -/

/-- First-order Taylor linearization of a posterior mean function $m^+ : \mathrm{EuclideanSpace}\;
\mathbb{R}\; (\mathrm{Fin}\; d) \to \mathbb{R}$ around $\mu_*$ using Mathlib's Fréchet
`gradient`:
$$\tilde{m}^+(\zeta) = m^+(\mu_*) + \langle \nabla m^+(\mu_*),\, \zeta - \mu_* \rangle.$$ -/
noncomputable def gpLinearizedMeanFun {d : ℕ}
    (mPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star ζ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mPlus μ_star + ⟪gradient mPlus μ_star, ζ - μ_star⟫

/-- Unfolding equation for `gpLinearizedMeanFun`. -/
theorem gpLinearizedMeanFun_def {d : ℕ}
    (mPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d)) :
    gpLinearizedMeanFun mPlus μ_star =
      fun ζ ↦ mPlus μ_star + ⟪gradient mPlus μ_star, ζ - μ_star⟫ := rfl

/-- Pointwise evaluation of `gpLinearizedMeanFun`. -/
@[simp, grind =]
theorem gpLinearizedMeanFun_apply {d : ℕ}
    (mPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star ζ : EuclideanSpace ℝ (Fin d)) :
    gpLinearizedMeanFun mPlus μ_star ζ =
      mPlus μ_star + ⟪gradient mPlus μ_star, ζ - μ_star⟫ := rfl

/-- Linearized uncertain-input predictive mean (Eq. (7a), ):
$\tilde{\mu}_{\varphi_*} = m^+(\mu_*)$. -/
def gpLinearizedPredMean {d : ℕ}
    (mPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mPlus μ_star

/-- Unfolding equation for `gpLinearizedPredMean`. -/
theorem gpLinearizedPredMean_def {d : ℕ}
    (mPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d)) :
    gpLinearizedPredMean mPlus μ_star = mPlus μ_star := rfl

/-- Pointwise evaluation of `gpLinearizedPredMean`. -/
@[simp, grind =]
theorem gpLinearizedPredMean_apply {d : ℕ}
    (mPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d)) :
    gpLinearizedPredMean mPlus μ_star = mPlus μ_star := rfl

/-- Linearized uncertain-input predictive variance (Eq. (7b), ):
$$\tilde{\sigma}^2_{\varphi_*} = \kappa^+(\mu_*) +
\nabla_{\zeta_*}^\top m^+(\mu_*)\, \Sigma_*\, \nabla_{\zeta_*} m^+(\mu_*),$$
computed directly from the actual Fréchet `gradient mPlus μ_star`. -/
noncomputable def gpLinearizedPredVar {d : ℕ}
    (mPlus κPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d))
    (S_star : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  κPlus μ_star + (gradient mPlus μ_star).ofLp ⬝ᵥ (S_star *ᵥ (gradient mPlus μ_star).ofLp)

/-- Unfolding equation for `gpLinearizedPredVar`. -/
theorem gpLinearizedPredVar_def {d : ℕ}
    (mPlus κPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d))
    (S_star : Matrix (Fin d) (Fin d) ℝ) :
    gpLinearizedPredVar mPlus κPlus μ_star S_star =
      κPlus μ_star + (gradient mPlus μ_star).ofLp ⬝ᵥ (S_star *ᵥ (gradient mPlus μ_star).ofLp) := rfl

/-- Pointwise evaluation of `gpLinearizedPredVar`. -/
@[simp, grind =]
theorem gpLinearizedPredVar_apply {d : ℕ}
    (mPlus κPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d))
    (S_star : Matrix (Fin d) (Fin d) ℝ) :
    gpLinearizedPredVar mPlus κPlus μ_star S_star =
      κPlus μ_star + (gradient mPlus μ_star).ofLp ⬝ᵥ (S_star *ᵥ (gradient mPlus μ_star).ofLp) := rfl

/-- **Exact derivation of Eq. (7a) from Eq. (6a)**: applying `gpUncertainExactMean` to the
first-order Taylor linearization `gpLinearizedMeanFun mPlus μ_star` for any random input vector
$\zeta_*$ with coordinatewise mean $\mu_*$ yields `gpLinearizedPredMean mPlus μ_star`. -/
theorem gpUncertainExactMean_linearized_eq [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (mPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d))
    {ζ_star : Ω → EuclideanSpace ℝ (Fin d)}
    (hζ_int : ∀ i : Fin d, Integrable (fun ω ↦ ζ_star ω i) P)
    (hμ : ∀ i : Fin d, ∫ ω, ζ_star ω i ∂P = μ_star i) :
    gpUncertainExactMean (gpLinearizedMeanFun mPlus μ_star) ζ_star P =
      gpLinearizedPredMean mPlus μ_star := by
  let g := gradient mPlus μ_star
  rw [gpUncertainExactMean_def, gpLinearizedPredMean_def]
  have hterm (i : Fin d) : Integrable (fun ω ↦ g i * (ζ_star ω i - μ_star i)) P :=
    ((hζ_int i).sub (integrable_const (μ_star i))).const_mul (g i)
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin d, g i * (ζ_star ω i - μ_star i)) P :=
    integrable_finsetSum _ fun i _ ↦ hterm i
  have hfun : (fun ω ↦ gpLinearizedMeanFun mPlus μ_star (ζ_star ω)) =
      fun ω ↦ mPlus μ_star + ∑ i : Fin d, g i * (ζ_star ω i - μ_star i) := by
    ext ω
    simp only [gpLinearizedMeanFun_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, PiLp.sub_apply, g]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hfun, integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ ↦ hterm i]
  have hzero : (∑ i : Fin d, ∫ ω, g i * (ζ_star ω i - μ_star i) ∂P) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_sub (hζ_int i) (integrable_const _), hμ i,
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  rw [hzero, add_zero]

/-- **Exact derivation of Eq. (7b) from Eq. (6b)**: applying `gpUncertainExactVar` to the
first-order Taylor linearization `gpLinearizedMeanFun mPlus μ_star` and zero-order posterior
variance `fun _ ↦ κPlus μ_star` for any square-integrable random vector $\zeta_*$ with covariance
matrix $\Sigma_*$ yields `gpLinearizedPredVar mPlus κPlus μ_star S_star`. -/
theorem gpUncertainExactVar_linearized_eq [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (mPlus κPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d))
    (S_star : Matrix (Fin d) (Fin d) ℝ) {ζ_star : Ω → EuclideanSpace ℝ (Fin d)}
    (hζ_lp : ∀ i : Fin d, MemLp (fun ω ↦ ζ_star ω i) 2 P)
    (hS : ∀ i j : Fin d, S_star i j = cov[fun ω ↦ ζ_star ω i, fun ω ↦ ζ_star ω j; P]) :
    gpUncertainExactVar (gpLinearizedMeanFun mPlus μ_star) (fun _ ↦ κPlus μ_star) ζ_star P =
      gpLinearizedPredVar mPlus κPlus μ_star S_star := by
  let g := gradient mPlus μ_star
  rw [gpUncertainExactVar_def, gpLinearizedPredVar_def, integral_const, probReal_univ, one_smul]
  congr 1
  have hdecomp : (gpLinearizedMeanFun mPlus μ_star ∘ ζ_star) =
      fun ω ↦ (mPlus μ_star - ⟪g, μ_star⟫) + ∑ i : Fin d, g i * ζ_star ω i := by
    ext ω
    simp only [Function.comp_apply, gpLinearizedMeanFun_apply, inner_sub_right, g]
    have hinner : ⟪g, ζ_star ω⟫ = ∑ i : Fin d, g i * ζ_star ω i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct] using Finset.sum_congr rfl fun i _ ↦ mul_comm (ζ_star ω i) (g i)
    rw [hinner]; ring
  have hsum_meas : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin d, g i * ζ_star ω i) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hζ_lp i).aestronglyMeasurable.const_mul _
  rw [hdecomp, variance_const_add hsum_meas,
    variance_fun_sum fun i ↦ (hζ_lp i).const_mul (g i)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, g]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, ← hS i j]; ring

/-- Nonnegativity of `gpLinearizedPredVar` whenever $\kappa^+(\mu_*) \ge 0$ and
$\Sigma_* \succeq 0$. -/
theorem gpLinearizedPredVar_nonneg {d : ℕ}
    {mPlus κPlus : EuclideanSpace ℝ (Fin d) → ℝ} {μ_star : EuclideanSpace ℝ (Fin d)}
    (hκ : 0 ≤ κPlus μ_star) {S_star : Matrix (Fin d) (Fin d) ℝ} (hS : S_star.PosSemidef) :
    0 ≤ gpLinearizedPredVar mPlus κPlus μ_star S_star :=
  add_nonneg hκ (by simpa using hS.dotProduct_mulVec_nonneg (gradient mPlus μ_star).ofLp)

/-- Input uncertainty never decreases the linearized predictive variance when
$\Sigma_* \succeq 0$. -/
theorem le_gpLinearizedPredVar {d : ℕ}
    (mPlus κPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d))
    {S_star : Matrix (Fin d) (Fin d) ℝ} (hS : S_star.PosSemidef) :
    κPlus μ_star ≤ gpLinearizedPredVar mPlus κPlus μ_star S_star :=
  le_add_of_nonneg_right (by simpa using hS.dotProduct_mulVec_nonneg (gradient mPlus μ_star).ofLp)

/-- At zero input covariance $\Sigma_* = 0$, `gpLinearizedPredVar` reduces to $\kappa^+(\mu_*)$. -/
@[grind =]
theorem gpLinearizedPredVar_zero_cov {d : ℕ}
    (mPlus κPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d)) :
    gpLinearizedPredVar mPlus κPlus μ_star 0 = κPlus μ_star := by
  simp [gpLinearizedPredVar_apply]

/-- **Gaussian distribution of the linearized uncertain-input GP (`GPModelling.tex:81`)**:
When $\zeta_* \sim \mathcal{N}(\mu_*, \Sigma_*)$ ($\Sigma_* \succeq 0$) and the posterior residual
$\varepsilon_* \sim \mathcal{N}(0, \kappa^+(\mu_*))$ ($\kappa^+(\mu_*) \ge 0$) are independent, the
linearized prediction $\tilde{\varphi}_* = \tilde{m}^+(\zeta_*) + \varepsilon_*$ is Gaussian with
mean $\tilde{\mu}_{\varphi_*}$ and variance $\tilde{\sigma}_{\varphi_*}^2$. -/
theorem hasLaw_gpLinearizedUncertain [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω}
    (mPlus κPlus : EuclideanSpace ℝ (Fin d) → ℝ) (μ_star : EuclideanSpace ℝ (Fin d))
    {S_star : Matrix (Fin d) (Fin d) ℝ} (hS : S_star.PosSemidef) (hκ : 0 ≤ κPlus μ_star)
    {ζ_star : Ω → EuclideanSpace ℝ (Fin d)} {ε_star : Ω → ℝ}
    (hζ : HasLaw ζ_star (multivariateGaussian μ_star S_star) P)
    (hε : HasLaw ε_star (gaussianReal 0 (κPlus μ_star).toNNReal) P)
    (hindep : IndepFun ζ_star ε_star P) :
    HasLaw (fun ω ↦ gpLinearizedMeanFun mPlus μ_star (ζ_star ω) + ε_star ω)
      (gaussianReal (gpLinearizedPredMean mPlus μ_star)
        (gpLinearizedPredVar mPlus κPlus μ_star S_star).toNNReal) P := by
  let g := gradient mPlus μ_star
  have hQuad_eq : ⟪g, S_star.toEuclideanLin g⟫ = g.ofLp ⬝ᵥ (S_star *ᵥ g.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hmul : (S_star.toEuclideanLin g).ofLp = S_star *ᵥ g.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S_star g
    rw [hmul]; exact dotProduct_comm _ _
  have hQuad_nn : 0 ≤ g.ofLp ⬝ᵥ (S_star *ᵥ g.ofLp) := by
    simpa using hS.dotProduct_mulVec_nonneg g.ofLp
  have hinner_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪g, z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hinner_law : HasLaw (fun ω ↦ ⟪g, ζ_star ω⟫)
      (gaussianReal ⟪g, μ_star⟫ (g.ofLp ⬝ᵥ (S_star *ᵥ g.ofLp)).toNNReal) P := by
    refine ⟨hinner_meas.comp_aemeasurable hζ.aemeasurable, ?_⟩
    change P.map ((fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪g, z⟫) ∘ ζ_star) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hinner_meas.aemeasurable hζ.aemeasurable,
      hζ.map_eq, TauCeti.Probability.map_inner_multivariateGaussian μ_star g hS, hQuad_eq]
  have hshift_law : HasLaw (fun ω ↦ gpLinearizedMeanFun mPlus μ_star (ζ_star ω))
      (gaussianReal (mPlus μ_star) (g.ofLp ⬝ᵥ (S_star *ᵥ g.ofLp)).toNNReal) P := by
    have hfun : (fun ω ↦ gpLinearizedMeanFun mPlus μ_star (ζ_star ω)) =
        fun ω ↦ ⟪g, ζ_star ω⟫ + (mPlus μ_star - ⟪g, μ_star⟫) := by
      ext ω; simp only [gpLinearizedMeanFun_apply, inner_sub_right, g]; ring
    rw [hfun]
    simpa [add_sub_cancel] using gaussianReal_add_const hinner_law (mPlus μ_star - ⟪g, μ_star⟫)
  have hlin_meas : Measurable (gpLinearizedMeanFun mPlus μ_star) :=
    (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).measurable
  have hindep' : IndepFun (fun ω ↦ gpLinearizedMeanFun mPlus μ_star (ζ_star ω)) ε_star P :=
    hindep.comp hlin_meas measurable_id
  have hsum := hindep'.hasLaw_add hshift_law hε
  rw [gaussianReal_conv_gaussianReal, add_zero] at hsum
  have hvar_eq : (g.ofLp ⬝ᵥ (S_star *ᵥ g.ofLp)).toNNReal + (κPlus μ_star).toNNReal =
      (gpLinearizedPredVar mPlus κPlus μ_star S_star).toNNReal := by
    rw [gpLinearizedPredVar_apply, ← Real.toNNReal_add hQuad_nn hκ, add_comm]
  rw [hvar_eq] at hsum
  exact hsum

end UncertainInputs

end Papers.arxiv_2303_04725
