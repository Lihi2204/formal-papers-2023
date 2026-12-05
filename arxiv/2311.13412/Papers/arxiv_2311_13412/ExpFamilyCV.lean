module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiushi Bu, Hua Liang, Xinyu Zhang, Jiahui
   Zou, "Improving tensor regression by optimal model averaging", arXiv:2311.13412 (v1),
   https://arxiv.org/abs/2311.13412v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Papers.arxiv_2311_13412.TensorCP

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Canonical Exponential Family, Kullback–Leibler Loss, and J-Fold Cross-Validation

Formalizes the canonical exponential-family generalized linear tensor regression model of Section
2.2 (eq. (1)), the Kullback–Leibler loss $\mathrm{KL}(\mathbf{w})$ of Section 2.3 (eq. (3)), the
$J$-fold cross-validation weight selection criterion $\mathrm{CV}_J(\mathbf{w})$ (eq. (4)),
existence of optimal simplex weights $\widehat{\mathbf{w}} \in \argmin_{\mathbf{w} \in \mathcal{W}}
\mathrm{CV}_J(\mathbf{w})$, and the exact error decomposition of $\mathrm{CV}_J(\mathbf{w})$
around $\mathrm{KL}(\mathbf{w})$ for Bu, Liang, Zhang, and Zou (2023), *Improving tensor regression
by optimal model averaging* (`arXiv:2311.13412v1`).

## Main declarations

* `CanonicalExpFamily`, `cumulantFn`, `tiltedLaw`, `canonicalMean`, `canonicalVar`: canonical
  exponential family with dispersion $\phi > 0$ and cumulant function $b(\theta) = \phi \psi(\theta
  / \phi)$, together with mean $b'(\theta) = \mathbb{E}_{P_\theta}[Y]$, variance $\phi b''(\theta) =
  \mathrm{Var}_{P_\theta}(Y)$, single-observation Bregman KL identity, and $n$-fold product KL
  tensorization (`two_mul_toReal_klDiv_pi_eq`).
* `WeightSimplex`, `modelAvgTensor`, `klLossTensor`, `klLoss`, `klLossStar`, `xiInf`, `foldIdx`,
  `cvCriterion`: model-averaged tensor $\widehat{\mathcal{B}}(\mathbf{w}) = \sum_{s=1}^S w_s
  \widehat{\mathcal{B}}_{(s)}$, KL loss $\mathrm{KL}(\mathbf{w})$, quasi-true KL loss
  $\mathrm{KL}^*(\mathbf{w})$, minimum quasi-true loss $\xi_n = \inf_{\mathbf{w} \in \mathcal{W}}
  \mathrm{KL}^*(\mathbf{w})$, and $J$-fold cross-validation objective $\mathrm{CV}_J(\mathbf{w})$.
* `exists_isMinOn_cvCriterion`: compactness of the standard simplex $\mathcal{W}$ guarantees
  existence of a minimizer $\widehat{\mathbf{w}} \in \mathcal{W}$ of $\mathrm{CV}_J(\mathbf{w})$.
* `cvCriterion_sub_const_eq_klLoss_add`: exact decomposition separating $\mathrm{KL}(\mathbf{w})$,
  the CV-estimation discrepancy `cvPlugInRemainder`, and the centered noise inner product.

## Source correspondence

* Section 2.2 (`The CP tensor regression model`, eq. `\eqref{eq:model}`): `CanonicalExpFamily`,
  `cumulantFn`, `tiltedLaw`, `canonicalMean_eq_integral`, `canonicalVar_eq_variance`.
* Section 2.3 (`Model averaging estimation`, eqs. `\eqref{klw}`–`\eqref{weight}`):
  `WeightSimplex`, `modelAvgTensor`, `klLoss`, `two_mul_toReal_klDiv_pi_eq`, `foldIdx`,
  `cvCriterion`, `exists_isMinOn_cvCriterion`.
* Section 3.1 (eq. for $\mathrm{KL}^*(\mathbf{w})$ and $\xi_n$, line 216): `klLossStar`, `xiInf`,
  `cvCriterion_sub_const_eq_klLoss_add`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_13412

/-! ### 1. Canonical Exponential Family with Dispersion $\phi > 0$ -/

section ExpFamily

/-- A canonical one-parameter exponential family
$\Pr(y \mid \theta, \phi) = \exp\{(y\theta - b(\theta))/\phi + c(y, \phi)\}$ represented via
exponential tilting of a nonzero base measure `baseMeasure` on `ℝ` at canonical parameter domain
`paramSet` with dispersion `phi > 0`. -/
structure CanonicalExpFamily where
  /-- Base reference measure absorbing $\exp(c(y, \phi))$. -/
  baseMeasure : Measure ℝ
  /-- The base measure is nonzero. -/
  hbase : baseMeasure ≠ 0
  /-- Dispersion parameter $\phi > 0$. -/
  phi : ℝ
  /-- Positivity of the dispersion parameter. -/
  hphi : 0 < phi
  /-- Open convex canonical parameter domain for $\theta$. -/
  paramSet : Set ℝ
  /-- Openness of `paramSet`. -/
  hopen : IsOpen paramSet
  /-- Convexity of `paramSet`. -/
  hconv : Convex ℝ paramSet
  /-- Every scaled parameter $\theta / \phi$ lies in the interior of the exponential-integrability
  set of `id` under `baseMeasure`. -/
  hsubset : ∀ θ ∈ paramSet, θ / phi ∈ interior (integrableExpSet id baseMeasure)

instance (fam : CanonicalExpFamily) : NeZero fam.baseMeasure := ⟨fam.hbase⟩

/-- Cumulant function $b(\theta) = \phi \, \psi(\theta / \phi)$ of the exponential family. -/
noncomputable def CanonicalExpFamily.cumulantFn (fam : CanonicalExpFamily) (θ : ℝ) : ℝ :=
  fam.phi * cgf id fam.baseMeasure (θ / fam.phi)

/-- Definitional expansion of `CanonicalExpFamily.cumulantFn`. -/
theorem CanonicalExpFamily.cumulantFn_def (fam : CanonicalExpFamily) (θ : ℝ) :
    fam.cumulantFn θ = fam.phi * cgf id fam.baseMeasure (θ / fam.phi) := rfl

/-- Tilted probability distribution $P_\theta = \mu.\mathrm{tilted}((\theta / \phi) y)$ at
canonical parameter `θ`. -/
noncomputable def CanonicalExpFamily.tiltedLaw (fam : CanonicalExpFamily) (θ : ℝ) : Measure ℝ :=
  fam.baseMeasure.tilted ((θ / fam.phi) * id ·)

/-- Definitional expansion of `CanonicalExpFamily.tiltedLaw`. -/
theorem CanonicalExpFamily.tiltedLaw_def (fam : CanonicalExpFamily) (θ : ℝ) :
    fam.tiltedLaw θ = fam.baseMeasure.tilted ((θ / fam.phi) * id ·) := rfl

/-- Canonical mean function $\mu(\theta) = b'(\theta)$. -/
noncomputable def CanonicalExpFamily.canonicalMean (fam : CanonicalExpFamily) (θ : ℝ) : ℝ :=
  deriv fam.cumulantFn θ

/-- Definitional expansion of `CanonicalExpFamily.canonicalMean`. -/
theorem CanonicalExpFamily.canonicalMean_def (fam : CanonicalExpFamily) (θ : ℝ) :
    fam.canonicalMean θ = deriv fam.cumulantFn θ := rfl

/-- Canonical variance function $V(\theta) = \phi \, b''(\theta)$. -/
noncomputable def CanonicalExpFamily.canonicalVar (fam : CanonicalExpFamily) (θ : ℝ) : ℝ :=
  fam.phi * iteratedDeriv 2 fam.cumulantFn θ

/-- Definitional expansion of `CanonicalExpFamily.canonicalVar`. -/
theorem CanonicalExpFamily.canonicalVar_def (fam : CanonicalExpFamily) (θ : ℝ) :
    fam.canonicalVar θ = fam.phi * iteratedDeriv 2 fam.cumulantFn θ := rfl

/-- At every $\theta \in \mathrm{paramSet}$, `fam.tiltedLaw θ` is a probability measure. -/
theorem CanonicalExpFamily.isProbabilityMeasure_tiltedLaw (fam : CanonicalExpFamily) {θ : ℝ}
    (hθ : θ ∈ fam.paramSet) : IsProbabilityMeasure (fam.tiltedLaw θ) :=
  isProbabilityMeasure_tilted_mul (fam.hsubset θ hθ)

/-- First derivative of `fam.cumulantFn` at $\theta \in \mathrm{paramSet}$. -/
theorem CanonicalExpFamily.hasDerivAt_cumulantFn (fam : CanonicalExpFamily) {θ : ℝ}
    (hθ : θ ∈ fam.paramSet) :
    HasDerivAt fam.cumulantFn (deriv (cgf id fam.baseMeasure) (θ / fam.phi)) θ := by
  have hcgf : HasDerivAt (cgf id fam.baseMeasure)
      (deriv (cgf id fam.baseMeasure) (θ / fam.phi)) (θ / fam.phi) :=
    (analyticAt_cgf (fam.hsubset θ hθ)).differentiableAt.hasDerivAt
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / fam.phi) fam.phi⁻¹ θ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const fam.phi⁻¹
  have hcomp : HasDerivAt fam.cumulantFn
      (fam.phi * (deriv (cgf id fam.baseMeasure) (θ / fam.phi) * fam.phi⁻¹)) θ :=
    (HasDerivAt.comp (h₂ := cgf id fam.baseMeasure) θ hcgf hdiv).const_mul fam.phi
  convert hcomp using 1
  field_simp [fam.hphi.ne']

/-- On `fam.paramSet`, `fam.cumulantFn` is continuous. -/
theorem CanonicalExpFamily.continuousOn_cumulantFn (fam : CanonicalExpFamily) :
    ContinuousOn fam.cumulantFn fam.paramSet := fun _ hθ ↦
  (fam.hasDerivAt_cumulantFn hθ).continuousAt.continuousWithinAt

/-- On `fam.paramSet`, `canonicalMean fam θ` equals `deriv (cgf id fam.baseMeasure) (θ / fam.phi)`.
-/
theorem CanonicalExpFamily.canonicalMean_eq_deriv_cgf (fam : CanonicalExpFamily) {θ : ℝ}
    (hθ : θ ∈ fam.paramSet) :
    fam.canonicalMean θ = deriv (cgf id fam.baseMeasure) (θ / fam.phi) :=
  (fam.hasDerivAt_cumulantFn hθ).deriv

/-- Expected response identity $\mathbb{E}_{P_\theta}[Y] = b'(\theta)$ for $\theta \in
\mathrm{paramSet}$. -/
theorem CanonicalExpFamily.canonicalMean_eq_integral (fam : CanonicalExpFamily) {θ : ℝ}
    (hθ : θ ∈ fam.paramSet) :
    fam.canonicalMean θ = ∫ y, y ∂(fam.tiltedLaw θ) := by
  rw [fam.canonicalMean_eq_deriv_cgf hθ]
  exact (integral_tilted_mul_self (fam.hsubset θ hθ)).symm

/-- First derivative of `fam.canonicalMean` at $\theta \in \mathrm{paramSet}$. -/
theorem CanonicalExpFamily.hasDerivAt_canonicalMean (fam : CanonicalExpFamily) {θ : ℝ}
    (hθ : θ ∈ fam.paramSet) :
    HasDerivAt fam.canonicalMean
      (iteratedDeriv 2 (cgf id fam.baseMeasure) (θ / fam.phi) * fam.phi⁻¹) θ := by
  have hd2 : HasDerivAt (deriv (cgf id fam.baseMeasure))
      (iteratedDeriv 2 (cgf id fam.baseMeasure) (θ / fam.phi)) (θ / fam.phi) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticOnNhd_cgf.deriv (θ / fam.phi) (fam.hsubset θ hθ)).differentiableAt.hasDerivAt
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / fam.phi) fam.phi⁻¹ θ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const fam.phi⁻¹
  refine (hd2.comp θ hdiv).congr_of_eventuallyEq ?_
  filter_upwards [fam.hopen.mem_nhds hθ] with t ht
  exact fam.canonicalMean_eq_deriv_cgf ht

/-- Second iterated derivative of `fam.cumulantFn` equals `deriv fam.canonicalMean`. -/
theorem CanonicalExpFamily.iteratedDeriv_two_cumulantFn_eq (fam : CanonicalExpFamily) (θ : ℝ) :
    iteratedDeriv 2 fam.cumulantFn θ = deriv fam.canonicalMean θ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rfl

/-- Variance identity $\mathrm{Var}_{P_\theta}(Y) = \phi b''(\theta)$ for $\theta \in
\mathrm{paramSet}$. -/
theorem CanonicalExpFamily.canonicalVar_eq_variance (fam : CanonicalExpFamily) {θ : ℝ}
    (hθ : θ ∈ fam.paramSet) :
    fam.canonicalVar θ = variance id (fam.tiltedLaw θ) := by
  have h2 : iteratedDeriv 2 fam.cumulantFn θ =
      iteratedDeriv 2 (cgf id fam.baseMeasure) (θ / fam.phi) * fam.phi⁻¹ := by
    rw [fam.iteratedDeriv_two_cumulantFn_eq]
    exact (fam.hasDerivAt_canonicalMean hθ).deriv
  rw [CanonicalExpFamily.canonicalVar_def, h2, CanonicalExpFamily.tiltedLaw_def,
    variance_tilted_mul (fam.hsubset θ hθ)]
  field_simp [fam.hphi.ne']

/-- Nonnegativity of `iteratedDeriv 2 fam.cumulantFn θ` on `fam.paramSet`. -/
theorem CanonicalExpFamily.iteratedDeriv_two_cumulantFn_nonneg (fam : CanonicalExpFamily) {θ : ℝ}
    (hθ : θ ∈ fam.paramSet) : 0 ≤ iteratedDeriv 2 fam.cumulantFn θ := by
  have h := fam.canonicalVar_eq_variance hθ
  have hv : 0 ≤ variance id (fam.tiltedLaw θ) := variance_nonneg _ _
  rw [CanonicalExpFamily.canonicalVar_def] at h
  have hmul : 0 ≤ fam.phi * iteratedDeriv 2 fam.cumulantFn θ := h ▸ hv
  exact nonneg_of_mul_nonneg_right hmul fam.hphi

/-- Single-observation Kullback–Leibler divergence identity:
$D_{\mathrm{KL}}(P_{\theta_0} \Vert P_\theta) = \phi^{-1}(b(\theta) - b(\theta_0) - b'(\theta_0)
(\theta - \theta_0))$. -/
theorem CanonicalExpFamily.toReal_klDiv_tiltedLaw (fam : CanonicalExpFamily) {θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ fam.paramSet) (hθ : θ ∈ fam.paramSet) :
    (klDiv (fam.tiltedLaw θ₀) (fam.tiltedLaw θ)).toReal =
      fam.phi⁻¹ * (fam.cumulantFn θ - fam.cumulantFn θ₀ - fam.canonicalMean θ₀ * (θ - θ₀)) := by
  rw [CanonicalExpFamily.tiltedLaw_def, CanonicalExpFamily.tiltedLaw_def,
    toReal_klDiv_tilted_mul (fam.hsubset θ₀ hθ₀) (fam.hsubset θ hθ),
    CanonicalExpFamily.cumulantFn_def, CanonicalExpFamily.cumulantFn_def,
    fam.canonicalMean_eq_deriv_cgf hθ₀]
  field_simp [fam.hphi.ne']

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at h
  simpa using h

private lemma CanonicalExpFamily.klDiv_pi_ne_top (fam : CanonicalExpFamily) {n : ℕ}
    {θ₀ θ : Fin n → ℝ} (hθ₀ : ∀ i, θ₀ i ∈ fam.paramSet) (hθ : ∀ i, θ i ∈ fam.paramSet) :
    klDiv (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ₀ i))
        (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ i)) ≠ ⊤ := by
  induction n with
  | zero =>
    have : ∀ i : Fin 0, IsProbabilityMeasure (fam.tiltedLaw (θ i)) := fun i ↦ Fin.elim0 i
    have heq : (fun i : Fin 0 ↦ fam.tiltedLaw (θ₀ i)) = fun i : Fin 0 ↦ fam.tiltedLaw (θ i) :=
      funext fun i ↦ Fin.elim0 i
    rw [heq, klDiv_self]
    exact ENNReal.zero_ne_top
  | succ n ih =>
    have : ∀ i, IsProbabilityMeasure (fam.tiltedLaw (θ₀ i)) :=
      fun i ↦ fam.isProbabilityMeasure_tiltedLaw (hθ₀ i)
    have : ∀ i, IsProbabilityMeasure (fam.tiltedLaw (θ i)) :=
      fun i ↦ fam.isProbabilityMeasure_tiltedLaw (hθ i)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmap0 : (Measure.pi fun i : Fin (n + 1) ↦ fam.tiltedLaw (θ₀ i)).map e =
        (fam.tiltedLaw (θ₀ 0)).prod
          (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ₀ i.succ)) :=
      (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ fam.tiltedLaw (θ₀ i)) 0).map_eq
    have hmap1 : (Measure.pi fun i : Fin (n + 1) ↦ fam.tiltedLaw (θ i)).map e =
        (fam.tiltedLaw (θ 0)).prod
          (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ i.succ)) :=
      (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ fam.tiltedLaw (θ i)) 0).map_eq
    rw [← klDiv_map_measurableEquiv _ _ e, hmap0, hmap1, TauCeti.klDiv_prod_prod]
    exact ENNReal.add_ne_top.mpr
      ⟨klDiv_tilted_mul_ne_top (fam.hsubset _ (hθ₀ 0)) (fam.hsubset _ (hθ 0)),
       ih (fun i ↦ hθ₀ i.succ) (fun i ↦ hθ i.succ)⟩

/-- **Tensorization of KL loss over $n$ independent observations**:
$2 D_{\mathrm{KL}}(\bigotimes_{i=1}^n P_{\theta_{0i}} \Vert \bigotimes_{i=1}^n P_{\theta_i}) =
2 \phi^{-1} \sum_{i=1}^n (b(\theta_i) - b(\theta_{0i}) - b'(\theta_{0i})(\theta_i - \theta_{0i}))$,
matching eq. `\eqref{klw}` of the paper. -/
theorem CanonicalExpFamily.two_mul_toReal_klDiv_pi_eq (fam : CanonicalExpFamily) {n : ℕ}
    {θ₀ θ : Fin n → ℝ} (hθ₀ : ∀ i, θ₀ i ∈ fam.paramSet) (hθ : ∀ i, θ i ∈ fam.paramSet) :
    2 * (klDiv (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ₀ i))
          (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ i))).toReal =
      2 * fam.phi⁻¹ * ∑ i : Fin n,
        (fam.cumulantFn (θ i) - fam.cumulantFn (θ₀ i) -
          fam.canonicalMean (θ₀ i) * (θ i - θ₀ i)) := by
  have hsum : (klDiv (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ₀ i))
        (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ i))).toReal =
      ∑ i : Fin n, (klDiv (fam.tiltedLaw (θ₀ i)) (fam.tiltedLaw (θ i))).toReal := by
    induction n with
    | zero =>
      have : ∀ i : Fin 0, IsProbabilityMeasure (fam.tiltedLaw (θ i)) := fun i ↦ Fin.elim0 i
      have heq : (fun i : Fin 0 ↦ fam.tiltedLaw (θ₀ i)) = fun i : Fin 0 ↦ fam.tiltedLaw (θ i) :=
        funext fun i ↦ Fin.elim0 i
      rw [heq, klDiv_self]
      simp
    | succ n ih =>
      have : ∀ i, IsProbabilityMeasure (fam.tiltedLaw (θ₀ i)) :=
        fun i ↦ fam.isProbabilityMeasure_tiltedLaw (hθ₀ i)
      have : ∀ i, IsProbabilityMeasure (fam.tiltedLaw (θ i)) :=
        fun i ↦ fam.isProbabilityMeasure_tiltedLaw (hθ i)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmap0 : (Measure.pi fun i : Fin (n + 1) ↦ fam.tiltedLaw (θ₀ i)).map e =
          (fam.tiltedLaw (θ₀ 0)).prod
            (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ₀ i.succ)) :=
        (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ fam.tiltedLaw (θ₀ i)) 0).map_eq
      have hmap1 : (Measure.pi fun i : Fin (n + 1) ↦ fam.tiltedLaw (θ i)).map e =
          (fam.tiltedLaw (θ 0)).prod
            (Measure.pi fun i : Fin n ↦ fam.tiltedLaw (θ i.succ)) :=
        (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ fam.tiltedLaw (θ i)) 0).map_eq
      have h0 : klDiv (fam.tiltedLaw (θ₀ 0)) (fam.tiltedLaw (θ 0)) ≠ ⊤ :=
        klDiv_tilted_mul_ne_top (fam.hsubset _ (hθ₀ 0)) (fam.hsubset _ (hθ 0))
      rw [← klDiv_map_measurableEquiv _ _ e, hmap0, hmap1, TauCeti.klDiv_prod_prod,
        ENNReal.toReal_add h0
          (fam.klDiv_pi_ne_top (fun i ↦ hθ₀ i.succ) (fun i ↦ hθ i.succ)),
        ih (fun i ↦ hθ₀ i.succ) (fun i ↦ hθ i.succ), Fin.sum_univ_succ]
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fam.toReal_klDiv_tiltedLaw (hθ₀ i) (hθ i)]
  ring

end ExpFamily

/-! ### 2. Model Averaging Simplex, KL Loss, and J-Fold Cross-Validation -/

section ModelAveraging

/-- The probability simplex $\mathcal{W} = \{\mathbf{w} \in [0, 1]^S : \sum_{s=1}^S w_s = 1\}$ of
model-averaging weights over $S$ candidate models. -/
abbrev WeightSimplex (S : ℕ) := Convexity.StdSimplex ℝ (Fin S)

/-- Model-averaged coefficient tensor $\widehat{\mathcal{B}}(\mathbf{w}) = \sum_{s=1}^S w_s
\widehat{\mathcal{B}}_{(s)}$ for candidate estimators `B_hat : Fin S → Tensor` and weight vector
`w : WeightSimplex S`. -/
def modelAvgTensor {D S : ℕ} {p : Fin D → ℕ}
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) (w : WeightSimplex S) :
    ((d : Fin D) → Fin (p d)) → ℝ :=
  ∑ s : Fin S, w.weights s • B_hat s

/-- Definitional expansion of `modelAvgTensor`. -/
theorem modelAvgTensor_def {D S : ℕ} {p : Fin D → ℕ}
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) (w : WeightSimplex S) :
    modelAvgTensor B_hat w = ∑ s : Fin S, w.weights s • B_hat s := rfl

/-- Evaluating `modelAvgTensor` at a point-mass simplex weight `StdSimplex.single s₀` recovers
`B_hat s₀`. -/
@[simp]
theorem modelAvgTensor_single {D S : ℕ} {p : Fin D → ℕ}
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) (s₀ : Fin S) :
    modelAvgTensor B_hat (Convexity.StdSimplex.single s₀) = B_hat s₀ := by
  ext idx
  simp [modelAvgTensor_def, Convexity.StdSimplex.single, Finsupp.single_apply, ite_apply]

/-- Continuity of `w ↦ modelAvgTensor B_hat w` on `WeightSimplex S`. -/
theorem continuous_modelAvgTensor {D S : ℕ} {p : Fin D → ℕ}
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) :
    Continuous (modelAvgTensor B_hat) := by
  unfold modelAvgTensor
  have hterm : ∀ s : Fin S, Continuous (fun w : WeightSimplex S ↦ w.weights s • B_hat s) := fun s ↦
    ((continuous_apply s).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin S)).continuous).smul
      continuous_const
  induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih

/-- Tensor-level Kullback–Leibler loss
$2 \phi^{-1} \sum_{i=1}^n (b(\langle \mathcal{B}, \mathcal{X}_i \rangle) -
b(\langle \mathcal{B}_0, \mathcal{X}_i \rangle) -
\mu_i (\langle \mathcal{B}, \mathcal{X}_i \rangle - \langle \mathcal{B}_0, \mathcal{X}_i \rangle))$
evaluated at a tensor `B`. -/
noncomputable def klLossTensor (fam : CanonicalExpFamily) {n D : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 B : ((d : Fin D) → Fin (p d)) → ℝ) : ℝ :=
  2 * fam.phi⁻¹ * ∑ i : Fin n,
    (fam.cumulantFn (Matrix.frobeniusInner B (X i)) -
      fam.cumulantFn (Matrix.frobeniusInner B0 (X i)) -
      fam.canonicalMean (Matrix.frobeniusInner B0 (X i)) *
        (Matrix.frobeniusInner B (X i) - Matrix.frobeniusInner B0 (X i)))

/-- Definitional expansion of `klLossTensor`. -/
theorem klLossTensor_def (fam : CanonicalExpFamily) {n D : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 B : ((d : Fin D) → Fin (p d)) → ℝ) :
    klLossTensor fam X B0 B =
      2 * fam.phi⁻¹ * ∑ i : Fin n,
        (fam.cumulantFn (Matrix.frobeniusInner B (X i)) -
          fam.cumulantFn (Matrix.frobeniusInner B0 (X i)) -
          fam.canonicalMean (Matrix.frobeniusInner B0 (X i)) *
            (Matrix.frobeniusInner B (X i) - Matrix.frobeniusInner B0 (X i))) := rfl

/-- At the true tensor `B0`, `klLossTensor fam X B0 B0 = 0`. -/
@[simp]
theorem klLossTensor_self (fam : CanonicalExpFamily) {n D : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ) :
    klLossTensor fam X B0 B0 = 0 := by
  simp [klLossTensor_def]

/-- Model-averaging Kullback–Leibler loss $\mathrm{KL}(\mathbf{w}) =
\mathrm{klLossTensor}(\widehat{\mathcal{B}}(\mathbf{w}))$ (eq. `\eqref{klw}`). -/
noncomputable def klLoss (fam : CanonicalExpFamily) {n D S : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) (w : WeightSimplex S) : ℝ :=
  klLossTensor fam X B0 (modelAvgTensor B_hat w)

/-- Definitional expansion of `klLoss`. -/
theorem klLoss_def (fam : CanonicalExpFamily) {n D S : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) (w : WeightSimplex S) :
    klLoss fam X B0 B_hat w = klLossTensor fam X B0 (modelAvgTensor B_hat w) := rfl

/-- Quasi-true Kullback–Leibler loss $\mathrm{KL}^*(\mathbf{w}) =
\mathrm{klLossTensor}(\mathcal{B}^*(\mathbf{w}))$ (line 216 of the paper). -/
noncomputable def klLossStar (fam : CanonicalExpFamily) {n D S : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_star : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) (w : WeightSimplex S) : ℝ :=
  klLossTensor fam X B0 (modelAvgTensor B_star w)

/-- Definitional expansion of `klLossStar`. -/
theorem klLossStar_def (fam : CanonicalExpFamily) {n D S : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_star : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) (w : WeightSimplex S) :
    klLossStar fam X B0 B_star w = klLossTensor fam X B0 (modelAvgTensor B_star w) := rfl

/-- Minimum quasi-true Kullback–Leibler loss $\xi_n = \inf_{\mathbf{w} \in \mathcal{W}}
\mathrm{KL}^*(\mathbf{w})$ (line 217 of the paper). -/
noncomputable def xiInf (fam : CanonicalExpFamily) {n D S : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_star : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) : ℝ :=
  sInf (Set.range (klLossStar fam X B0 B_star))

/-- Definitional expansion of `xiInf`. -/
theorem xiInf_def (fam : CanonicalExpFamily) {n D S : ℕ} {p : Fin D → ℕ}
    (X : Fin n → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_star : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) :
    xiInf fam X B0 B_star = sInf (Set.range (klLossStar fam X B0 B_star)) := rfl

/-- Bijection mapping fold index `(j : Fin J, i : Fin n0)` to the global observation index
`(j - 1) n0 + i` (in 0-based `Fin (J * n0)`). -/
def foldIdx (J n0 : ℕ) (j : Fin J) (i : Fin n0) : Fin (J * n0) :=
  finProdFinEquiv (j, i)

/-- Definitional expansion of `foldIdx`. -/
theorem foldIdx_def (J n0 : ℕ) (j : Fin J) (i : Fin n0) :
    foldIdx J n0 j i = finProdFinEquiv (j, i) := rfl

/-- The $J$-fold cross-validation weight selection criterion
$\mathrm{CV}_J(\mathbf{w}) = 2 \phi^{-1} \widetilde{B}\{\widetilde{\mathcal{B}}(\mathbf{w})\} -
2 \phi^{-1} \mathbf{y}^\top \widetilde{\boldsymbol{\theta}}\{\widetilde{\mathcal{B}}(\mathbf{w})\}$
(Section 2.3, eq. `\eqref{weight}`). -/
noncomputable def cvCriterion (fam : CanonicalExpFamily) (J n0 : ℕ) {D S : ℕ} {p : Fin D → ℕ}
    (X : Fin (J * n0) → ((d : Fin D) → Fin (p d)) → ℝ)
    (y : Fin (J * n0) → ℝ)
    (B_cv : Fin J → Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (w : WeightSimplex S) : ℝ :=
  2 * fam.phi⁻¹ * (∑ j : Fin J, ∑ i : Fin n0,
    fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
      (X (foldIdx J n0 j i)))) -
  2 * fam.phi⁻¹ * (∑ j : Fin J, ∑ i : Fin n0,
    y (foldIdx J n0 j i) * Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
      (X (foldIdx J n0 j i)))

/-- Definitional expansion of `cvCriterion`. -/
theorem cvCriterion_def (fam : CanonicalExpFamily) (J n0 : ℕ) {D S : ℕ} {p : Fin D → ℕ}
    (X : Fin (J * n0) → ((d : Fin D) → Fin (p d)) → ℝ)
    (y : Fin (J * n0) → ℝ)
    (B_cv : Fin J → Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (w : WeightSimplex S) :
    cvCriterion fam J n0 X y B_cv w =
      2 * fam.phi⁻¹ * (∑ j : Fin J, ∑ i : Fin n0,
        fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
          (X (foldIdx J n0 j i)))) -
      2 * fam.phi⁻¹ * (∑ j : Fin J, ∑ i : Fin n0,
        y (foldIdx J n0 j i) * Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
          (X (foldIdx J n0 j i))) := rfl

/-- **Attainment of optimal CV weights (eq. `\eqref{weight}`)**: when `0 < S` and all CV link
predictors lie in `fam.paramSet` across `WeightSimplex S`, `cvCriterion` attains its global minimum
on `WeightSimplex S`. -/
theorem exists_isMinOn_cvCriterion (fam : CanonicalExpFamily) (J n0 : ℕ) {D S : ℕ} (hS : 0 < S)
    {p : Fin D → ℕ}
    (X : Fin (J * n0) → ((d : Fin D) → Fin (p d)) → ℝ)
    (y : Fin (J * n0) → ℝ)
    (B_cv : Fin J → Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (hdom : ∀ (w : WeightSimplex S) (j : Fin J) (i : Fin n0),
      Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
        (X (foldIdx J n0 j i)) ∈ fam.paramSet) :
    ∃ w_hat : WeightSimplex S,
      ∀ w : WeightSimplex S,
        cvCriterion fam J n0 X y B_cv w_hat ≤ cvCriterion fam J n0 X y B_cv w := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  have hsum_cont : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (f : ι → WeightSimplex S → ℝ), (∀ a ∈ s, Continuous (f a)) →
      Continuous (fun w ↦ ∑ a ∈ s, f a w) := by
    intro ι _ s f hf
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  have hlin_cont : ∀ (j : Fin J) (i : Fin n0),
      Continuous (fun w : WeightSimplex S ↦
        Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w) (X (foldIdx J n0 j i))) := by
    intro j i
    simp_rw [Matrix.frobeniusInner_def]
    refine hsum_cont Finset.univ _ fun idx _ ↦ ?_
    have heval : Continuous (fun w : WeightSimplex S ↦
        modelAvgTensor (fun s ↦ B_cv j s) w idx) :=
      (continuous_apply idx).comp (continuous_modelAvgTensor (fun s ↦ B_cv j s))
    exact heval.mul continuous_const
  have hcont : Continuous (cvCriterion fam J n0 X y B_cv) := by
    unfold cvCriterion
    refine Continuous.sub ?_ ?_
    · refine continuous_const.mul (hsum_cont Finset.univ
        (fun j w ↦ ∑ i : Fin n0, fam.cumulantFn (Matrix.frobeniusInner
          (modelAvgTensor (fun s ↦ B_cv j s) w) (X (foldIdx J n0 j i)))) fun j _ ↦
        hsum_cont Finset.univ _ fun i _ ↦ ?_)
      exact fam.continuousOn_cumulantFn.comp_continuous (hlin_cont j i) fun w ↦ hdom w j i
    · refine continuous_const.mul (hsum_cont Finset.univ
        (fun j w ↦ ∑ i : Fin n0, y (foldIdx J n0 j i) * Matrix.frobeniusInner
          (modelAvgTensor (fun s ↦ B_cv j s) w) (X (foldIdx J n0 j i))) fun j _ ↦
        hsum_cont Finset.univ _ fun i _ ↦ ?_)
      exact continuous_const.mul (hlin_cont j i)
  obtain ⟨w_hat, -, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α := WeightSimplex S)) hcont.continuousOn
  exact ⟨w_hat, fun w ↦ hmin (Set.mem_univ w)⟩

/-- CV plug-in discrepancy term $R_{1,n}(\mathbf{w}) =
2\phi^{-1}(\widetilde{B}\{\widetilde{\mathcal{B}}(\mathbf{w})\} -
B\{\widehat{\mathcal{B}}(\mathbf{w})\}) - 2\phi^{-1}\boldsymbol{\mu}^\top
(\widetilde{\boldsymbol{\theta}}\{\widetilde{\mathcal{B}}(\mathbf{w})\} -
\boldsymbol{\theta}\{\widehat{\mathcal{B}}(\mathbf{w})\})$ comparing leave-fold-out and
full-sample estimators. -/
noncomputable def cvPlugInRemainder (fam : CanonicalExpFamily) (J n0 : ℕ) {D S : ℕ} {p : Fin D → ℕ}
    (X : Fin (J * n0) → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (B_cv : Fin J → Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (w : WeightSimplex S) : ℝ :=
  2 * fam.phi⁻¹ * ∑ j : Fin J, ∑ i : Fin n0,
    ((fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
        (X (foldIdx J n0 j i))) -
      fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor B_hat w)
        (X (foldIdx J n0 j i)))) -
      fam.canonicalMean (Matrix.frobeniusInner B0 (X (foldIdx J n0 j i))) *
        (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w) (X (foldIdx J n0 j i)) -
          Matrix.frobeniusInner (modelAvgTensor B_hat w) (X (foldIdx J n0 j i))))

/-- Definitional expansion of `cvPlugInRemainder`. -/
theorem cvPlugInRemainder_def (fam : CanonicalExpFamily) (J n0 : ℕ) {D S : ℕ} {p : Fin D → ℕ}
    (X : Fin (J * n0) → ((d : Fin D) → Fin (p d)) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (B_cv : Fin J → Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (w : WeightSimplex S) :
    cvPlugInRemainder fam J n0 X B0 B_hat B_cv w =
      2 * fam.phi⁻¹ * ∑ j : Fin J, ∑ i : Fin n0,
        ((fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
            (X (foldIdx J n0 j i))) -
          fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor B_hat w)
            (X (foldIdx J n0 j i)))) -
          fam.canonicalMean (Matrix.frobeniusInner B0 (X (foldIdx J n0 j i))) *
            (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w) (X (foldIdx J n0 j i)) -
              Matrix.frobeniusInner (modelAvgTensor B_hat w) (X (foldIdx J n0 j i)))) := rfl

/-- **Exact algebraic decomposition of $\mathrm{CV}_J(\mathbf{w})$**: subtracting the
$\mathbf{w}$-independent baseline terms separates $\mathrm{CV}_J(\mathbf{w})$ into
$\mathrm{KL}(\mathbf{w}) + R_{1,n}(\mathbf{w}) - 2\phi^{-1} \sum_{j, i} \epsilon_{j, i}
(\theta_{j, i}\{\widehat{\mathcal{B}}^{[-j]}(\mathbf{w})\} - \theta_{0,(j, i)})$, where
$\epsilon_k = y_k - \mu_k$. -/
theorem cvCriterion_sub_const_eq_klLoss_add (fam : CanonicalExpFamily) (J n0 : ℕ) {D S : ℕ}
    {p : Fin D → ℕ}
    (X : Fin (J * n0) → ((d : Fin D) → Fin (p d)) → ℝ)
    (y : Fin (J * n0) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (B_cv : Fin J → Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (w : WeightSimplex S) :
    let eps : Fin (J * n0) → ℝ :=
      fun k ↦ y k - fam.canonicalMean (Matrix.frobeniusInner B0 (X k))
    let c0 : ℝ := 2 * fam.phi⁻¹ * ∑ k : Fin (J * n0),
      (fam.cumulantFn (Matrix.frobeniusInner B0 (X k)) -
        y k * Matrix.frobeniusInner B0 (X k))
    cvCriterion fam J n0 X y B_cv w - c0 =
      klLoss fam X B0 B_hat w +
        cvPlugInRemainder fam J n0 X B0 B_hat B_cv w -
        2 * fam.phi⁻¹ * ∑ j : Fin J, ∑ i : Fin n0,
          eps (foldIdx J n0 j i) *
            (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
              (X (foldIdx J n0 j i)) -
              Matrix.frobeniusInner B0 (X (foldIdx J n0 j i))) := by
  dsimp only
  have hsum_fold : ∀ f : Fin (J * n0) → ℝ,
      (∑ k : Fin (J * n0), f k) = ∑ j : Fin J, ∑ i : Fin n0, f (foldIdx J n0 j i) := by
    intro f
    rw [← (finProdFinEquiv (m := J) (n := n0)).sum_comp, Fintype.sum_prod_type]
    rfl
  unfold cvCriterion klLoss klLossTensor cvPlugInRemainder
  rw [hsum_fold (fun k ↦ fam.cumulantFn (Matrix.frobeniusInner B0 (X k)) -
      y k * Matrix.frobeniusInner B0 (X k)),
    hsum_fold (fun k ↦ fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor B_hat w) (X k)) -
      fam.cumulantFn (Matrix.frobeniusInner B0 (X k)) -
      fam.canonicalMean (Matrix.frobeniusInner B0 (X k)) *
        (Matrix.frobeniusInner (modelAvgTensor B_hat w) (X k) -
          Matrix.frobeniusInner B0 (X k)))]
  simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end ModelAveraging

end Papers.arxiv_2311_13412
