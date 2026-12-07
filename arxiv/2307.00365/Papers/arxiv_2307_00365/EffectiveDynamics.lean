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

public import PaperLib.Analysis.Spectral.HilbertKyFan
public import Papers.arxiv_2307_00365.Generator
public import Papers.arxiv_2307_00365.WeightedSobolev
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Density

/-!
# Effective Dynamics, Conditional Generator Identity, and Eigenvalue Comparison

Formalization under standard Lean axioms of the effective Markovian collective-variable (CV)
dynamics and eigenvalue comparison theory (`arXiv:2307.00365v2`, Section 2.2, Eqs. (11)–(13) and
Proposition 2):

1. **Conditional level-set measures and effective coefficients**: regular conditional probability
   kernel `condLevelMeasure`, pushforward marginal measure `effectiveMeasure`, effective drift
   `effectiveDrift`, effective diffusion matrix `effectiveDiffMatrix`, effective generator
   `effectiveGenerator`, and effective Dirichlet energy `effectiveDirichletEnergy`.
2. **Chain rule and conditional-expectation generator identity**: pointwise chain rule
   `langevinGenerator_comp_eq`, conditional-expectation representation
   `effectiveGenerator_comp_ae_eq_condExp` proving
   $(\widetilde{\mathcal{L}} g) \circ \xi =_{\text{a.e. }\mu}
   \mathbb{E}_\mu[\mathcal{L}(g \circ \xi) \mid \sigma(\xi)]$, and Dirichlet energy matching
   `effectiveDirichletEnergy_eq_dirichletEnergy`.
3. **Eigenvalue comparison**: $L^2$-pullback linear isometry `pullbackLp`, lower bound
   `effective_eigenvalue_ge` ($\lambda_i \le \widetilde{\lambda}_i$), quantitative upper error
   bound `effective_eigenvalue_le_add_energy`
   ($\widetilde{\lambda}_i \le \lambda_i +
   \mathcal{E}(\varphi_i - \widetilde{\varphi}_i \circ \xi)$),
   and exact spectral matching `effective_eigenvalue_eq_of_eigenmap` when $\xi$ spans the leading
   $k$ nontrivial eigenfunctions (Proposition 2).

## Main declarations

* `Papers.arxiv_2307_00365.condLevelMeasure`, `Papers.arxiv_2307_00365.effectiveMeasure`,
  `Papers.arxiv_2307_00365.isProbabilityMeasure_effectiveMeasure`,
  `Papers.arxiv_2307_00365.effectiveDrift`, `Papers.arxiv_2307_00365.effectiveDiffMatrix`,
  `Papers.arxiv_2307_00365.effectiveGenerator`,
  `Papers.arxiv_2307_00365.effectiveDirichletEnergy`.
* `Papers.arxiv_2307_00365.langevinGenerator_comp_eq`,
  `Papers.arxiv_2307_00365.effectiveGenerator_comp_ae_eq_condExp`,
  `Papers.arxiv_2307_00365.effectiveDirichletEnergy_eq_dirichletEnergy`.
* `Papers.arxiv_2307_00365.pullbackLp`, `Papers.arxiv_2307_00365.pullbackLp_inner`,
  `Papers.arxiv_2307_00365.effective_eigenvalue_ge`,
  `Papers.arxiv_2307_00365.effective_eigenvalue_le_add_energy`,
  `Papers.arxiv_2307_00365.effective_eigenvalue_eq_of_eigenmap`.

## Source correspondence

`draft.tex` (`arXiv:2307.00365v2`, Section 2.2
`\label{subsec-motivations}`):
* Eqs. (11)–(12): `condLevelMeasure`,
  `effectiveMeasure`, `effectiveDrift`, `effectiveDiffMatrix`, `effectiveGenerator`,
  `effectiveDirichletEnergy`, `langevinGenerator_comp_eq`,
  `effectiveGenerator_comp_ae_eq_condExp`, `effectiveDirichletEnergy_eq_dirichletEnergy`.
* Eq. (13) and Proposition 2: `pullbackLp`,
  `effective_eigenvalue_ge`, `effective_eigenvalue_le_add_energy`,
  `effective_eigenvalue_eq_of_eigenmap`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff

namespace Papers.arxiv_2307_00365

/-! ### 1. Conditional Level-Set Measures and Effective Diffusion Coefficients -/

section EffectiveCoefficients

/-- Conditional probability distribution $\mu_z$ on level sets $\Sigma_z = \{x \mid \xi(x) = z\}$
(`arXiv:2307.00365v2`, Eq. (12)). -/
def condLevelMeasure {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) → Measure (EuclideanSpace ℝ (Fin d)) :=
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
  ProbabilityTheory.condDistrib id ξ (gibbsMeasure V β)

/-- Definitional unfolding of `condLevelMeasure`. -/
theorem condLevelMeasure_def {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    condLevelMeasure V β hV h_int ξ =
      have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
      ProbabilityTheory.condDistrib id ξ (gibbsMeasure V β) :=
  rfl

/-- Effective invariant probability measure $\widetilde{\mu} = \xi_\# \mu$ on $\mathbb{R}^k$
(`arXiv:2307.00365v2`, Eq. (12)). -/
def effectiveMeasure {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    Measure (EuclideanSpace ℝ (Fin k)) :=
  (gibbsMeasure V β).map ξ

/-- Definitional unfolding of `effectiveMeasure`. -/
theorem effectiveMeasure_def {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    effectiveMeasure V β ξ = (gibbsMeasure V β).map ξ :=
  rfl

/-- `effectiveMeasure V β ξ` is a probability measure whenever `ξ` is measurable. -/
theorem isProbabilityMeasure_effectiveMeasure {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hξ : Measurable ξ) :
    IsProbabilityMeasure (effectiveMeasure V β ξ) := by
  have : IsProbabilityMeasure (gibbsMeasure V β) := isProbabilityMeasure_gibbsMeasure hV h_int
  exact ⟨by rw [effectiveMeasure, Measure.map_apply hξ MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

/-- Effective drift vector field $\widetilde{b}(z) \in \mathbb{R}^k$ with components
$\widetilde{b}_l(z) = \mathbf{E}_{\mu_z}(\mathcal{L}\xi_l)$ (`arXiv:2307.00365v2`, Eq. (11)). -/
def effectiveDrift {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∑ l : Fin k,
    (∫ x, langevinGenerator V β (fun y ↦ ξ y l) x ∂(condLevelMeasure V β hV h_int ξ z)) •
      EuclideanSpace.single l (1 : ℝ)

/-- Definitional unfolding of `effectiveDrift`. -/
theorem effectiveDrift_def {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    effectiveDrift V β hV h_int ξ = fun z ↦
      ∑ l : Fin k,
        (∫ x, langevinGenerator V β (fun y ↦ ξ y l) x ∂(condLevelMeasure V β hV h_int ξ z)) •
          EuclideanSpace.single l (1 : ℝ) :=
  rfl

/-- Coordinate evaluation of `effectiveDrift`. -/
@[simp, grind =]
theorem effectiveDrift_coord {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin k)) (l : Fin k) :
    effectiveDrift V β hV h_int ξ z l =
      ∫ x, langevinGenerator V β (fun y ↦ ξ y l) x ∂(condLevelMeasure V β hV h_int ξ z) := by
  classical
  have h1 : ∀ s : Finset (Fin k),
      (∑ i ∈ s,
        (∫ x, langevinGenerator V β (fun y ↦ ξ y i) x ∂(condLevelMeasure V β hV h_int ξ z)) •
          EuclideanSpace.single i (1 : ℝ)) l =
      if l ∈ s then
        ∫ x, langevinGenerator V β (fun y ↦ ξ y l) x ∂(condLevelMeasure V β hV h_int ξ z)
      else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
      have hsingle : (EuclideanSpace.single i (1 : ℝ)) l = if l = i then 1 else 0 :=
        PiLp.single_apply 2 ℝ i (1 : ℝ) l
      rw [hsingle]
      by_cases hli : l = i
      · subst hli; simp [his]
      · simp [hli]
  simpa [effectiveDrift] using h1 Finset.univ

/-- Effective diffusion covariance matrix $(\widetilde{\sigma}\widetilde{\sigma}^\top)(z) =
\mathbf{E}_{\mu_z}(\nabla\xi\,\nabla\xi^\top)$ (`arXiv:2307.00365v2`, Eq. (11)). -/
def effectiveDiffMatrix {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun l m ↦
    ∫ x, ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
      ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ ∂(condLevelMeasure V β hV h_int ξ z)

/-- Definitional unfolding of `effectiveDiffMatrix`. -/
theorem effectiveDiffMatrix_def {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) :
    effectiveDiffMatrix V β hV h_int ξ = fun z ↦
      Matrix.of fun l m ↦
        ∫ x, ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
          ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ ∂(condLevelMeasure V β hV h_int ξ z) :=
  rfl

/-- Pointwise entry of `effectiveDiffMatrix`. -/
@[simp, grind =]
theorem effectiveDiffMatrix_apply {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin k)) (l m : Fin k) :
    effectiveDiffMatrix V β hV h_int ξ z l m =
      ∫ x, ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
        ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ ∂(condLevelMeasure V β hV h_int ξ z) :=
  rfl

/-- Infinitesimal generator $\widetilde{\mathcal{L}}$ of the effective Markovian dynamics on
$\mathbb{R}^k$ (`arXiv:2307.00365v2`, Eq. (11)):
$\widetilde{\mathcal{L}} g(z) = \langle \widetilde{b}(z), \nabla_z g(z) \rangle +
\beta^{-1} \sum_{l, m} (\widetilde{\sigma}\widetilde{\sigma}^\top)_{l m}(z)\,
\partial_l \partial_m g(z)$. -/
def effectiveGenerator {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k) → ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ⟪effectiveDrift V β hV h_int ξ z, ProbabilityTheory.eucGrad g z⟫_ℝ +
    β⁻¹ * ∑ l : Fin k, ∑ m : Fin k,
      effectiveDiffMatrix V β hV h_int ξ z l m * ProbabilityTheory.eucHessian l m g z

/-- Definitional unfolding of `effectiveGenerator`. -/
theorem effectiveGenerator_def {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k) → ℝ) :
    effectiveGenerator V β hV h_int ξ g = fun z ↦
      ⟪effectiveDrift V β hV h_int ξ z, ProbabilityTheory.eucGrad g z⟫_ℝ +
        β⁻¹ * ∑ l : Fin k, ∑ m : Fin k,
          effectiveDiffMatrix V β hV h_int ξ z l m * ProbabilityTheory.eucHessian l m g z :=
  rfl

/-- Pointwise evaluation of `effectiveGenerator`. -/
@[simp, grind =]
theorem effectiveGenerator_apply {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k) → ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    effectiveGenerator V β hV h_int ξ g z =
      ⟪effectiveDrift V β hV h_int ξ z, ProbabilityTheory.eucGrad g z⟫_ℝ +
        β⁻¹ * ∑ l : Fin k, ∑ m : Fin k,
          effectiveDiffMatrix V β hV h_int ξ z l m * ProbabilityTheory.eucHessian l m g z :=
  rfl

/-- Effective Dirichlet energy $\widetilde{\mathcal{E}}(g) = \beta^{-1} \int_{\mathbb{R}^k}
\sum_{l, m} (\widetilde{\sigma}\widetilde{\sigma}^\top)_{l m}(z)\,\partial_l g(z)\,
\partial_m g(z)\,\mathrm{d}\widetilde{\mu}(z)$. -/
def effectiveDirichletEnergy {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  β⁻¹ * ∫ z, (∑ l : Fin k, ∑ m : Fin k,
    effectiveDiffMatrix V β hV h_int ξ z l m *
      ProbabilityTheory.eucPartial l g z * ProbabilityTheory.eucPartial m g z)
    ∂(effectiveMeasure V β ξ)

/-- Definitional unfolding of `effectiveDirichletEnergy`. -/
theorem effectiveDirichletEnergy_def {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k) → ℝ) :
    effectiveDirichletEnergy V β hV h_int ξ g =
      β⁻¹ * ∫ z, (∑ l : Fin k, ∑ m : Fin k,
        effectiveDiffMatrix V β hV h_int ξ z l m *
          ProbabilityTheory.eucPartial l g z * ProbabilityTheory.eucPartial m g z)
        ∂(effectiveMeasure V β ξ) :=
  rfl

end EffectiveCoefficients

/-! ### 2. Chain Rule and Conditional-Expectation Generator Identity -/

section ConditionalGeneratorIdentity

private lemma contDiff_coord_eff {d k : ℕ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {n : ℕ∞} (hξ : ContDiff ℝ n ξ) (l : Fin k) :
    ContDiff ℝ n (fun y ↦ ξ y l) :=
  (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.comp hξ

private lemma contDiff_eucPartial_eff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin d) :
    ContDiff ℝ n (ProbabilityTheory.eucPartial i f) := by
  rw [ProbabilityTheory.eucPartial_def]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private lemma fderiv_finset_sum_euc {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (F : ι → E → ℝ) (x v : E)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, F i y) x v = ∑ i ∈ s, fderiv ℝ (F i) x v := by
  have hfn : (fun y ↦ ∑ i ∈ s, F i y) = ∑ i ∈ s, F i := by
    ext y
    simp
  rw [hfn, (HasFDerivAt.sum fun i hi ↦ (hF i hi).hasFDerivAt).fderiv, sum_apply]

private lemma integrable_finset_sum_eff {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma condExp_finset_sum_comap {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ξ : α → β) {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun x ↦ ∑ i ∈ s, f i x | MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, μ[f i | MeasurableSpace.comap ξ inferInstance] x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Filter.EventuallyEq.of_eq condExp_zero
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := integrable_finset_sum_eff s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun x ↦ f i x + ∑ j ∈ s, f j x) = f i + fun y ↦ ∑ j ∈ s, f j y := rfl
    rw [hfun]
    filter_upwards [condExp_add (μ := μ) (m := MeasurableSpace.comap ξ inferInstance) h1 h2,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)] with x hadd hih
    rw [hadd, Pi.add_apply, hih]

private lemma eucPartial_comp {d k : ℕ} {g : EuclideanSpace ℝ (Fin k) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hg : ContDiff ℝ 1 g) (hξ : ContDiff ℝ 1 ξ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucPartial i (fun y ↦ g (ξ y)) x =
      ∑ l : Fin k, ProbabilityTheory.eucPartial l g (ξ x) *
        ProbabilityTheory.eucPartial i (fun y ↦ ξ y l) x := by
  have hfd : fderiv ℝ (fun y ↦ g (ξ y)) x = (fderiv ℝ g (ξ x)).comp (fderiv ℝ ξ x) :=
    fderiv_comp x ((hg.contDiffAt (x := ξ x)).differentiableAt one_ne_zero)
      ((hξ.contDiffAt (x := x)).differentiableAt one_ne_zero)
  rw [ProbabilityTheory.eucPartial_apply, hfd, ContinuousLinearMap.comp_apply]
  set w : EuclideanSpace ℝ (Fin k) := fderiv ℝ ξ x (EuclideanSpace.single i 1)
  have hw : w = ∑ l : Fin k, w l • EuclideanSpace.single l (1 : ℝ) := by
    apply ext_inner_right ℝ
    intro v
    rw [sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
  have hwl : ∀ l : Fin k, w l = ProbabilityTheory.eucPartial i (fun y ↦ ξ y l) x := fun l ↦ by
    let πl : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj l
    have hfdl : fderiv ℝ (fun y ↦ ξ y l) x = πl.comp (fderiv ℝ ξ x) :=
      (πl.hasFDerivAt.comp x
        ((hξ.contDiffAt (x := x)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rw [ProbabilityTheory.eucPartial_apply, hfdl, ContinuousLinearMap.comp_apply]
    rfl
  conv_lhs => rw [hw, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← ProbabilityTheory.eucPartial_apply, hwl l, mul_comm]

private lemma eucLaplacian_comp {d k : ℕ} {g : EuclideanSpace ℝ (Fin k) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hg : ContDiff ℝ 2 g) (hξ : ContDiff ℝ 2 ξ) (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.eucLaplacian (fun y ↦ g (ξ y)) x =
      ∑ l : Fin k, ProbabilityTheory.eucPartial l g (ξ x) *
        ProbabilityTheory.eucLaplacian (fun y ↦ ξ y l) x +
      ∑ l : Fin k, ∑ m : Fin k, ProbabilityTheory.eucHessian l m g (ξ x) *
        ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
          ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hξ1 : ContDiff ℝ 1 ξ := hξ.of_le one_le_two
  have hpart_fn : ∀ i : Fin d,
      ProbabilityTheory.eucPartial i (fun y ↦ g (ξ y)) =
        fun y ↦ ∑ l : Fin k, ProbabilityTheory.eucPartial l g (ξ y) *
          ProbabilityTheory.eucPartial i (fun z ↦ ξ z l) y :=
    fun i ↦ funext (eucPartial_comp hg1 hξ1 i)
  have hhess_ii : ∀ i : Fin d,
      ProbabilityTheory.eucHessian i i (fun y ↦ g (ξ y)) x =
        ∑ l : Fin k,
          ((∑ m : Fin k, ProbabilityTheory.eucHessian m l g (ξ x) *
              ProbabilityTheory.eucPartial i (fun z ↦ ξ z m) x) *
            ProbabilityTheory.eucPartial i (fun z ↦ ξ z l) x +
          ProbabilityTheory.eucPartial l g (ξ x) *
            ProbabilityTheory.eucHessian i i (fun z ↦ ξ z l) x) := by
    intro i
    have hd1 : ∀ l : Fin k,
        DifferentiableAt ℝ (fun y ↦ ProbabilityTheory.eucPartial l g (ξ y)) x := fun l ↦
      (((contDiff_eucPartial_eff hg l).comp hξ1).contDiffAt (x := x)).differentiableAt one_ne_zero
    have hd2 : ∀ l : Fin k,
        DifferentiableAt ℝ (ProbabilityTheory.eucPartial i (fun z ↦ ξ z l)) x := fun l ↦
      ((contDiff_eucPartial_eff (contDiff_coord_eff hξ l) i).contDiffAt
        (x := x)).differentiableAt one_ne_zero
    rw [ProbabilityTheory.eucHessian_apply, hpart_fn i, ProbabilityTheory.eucPartial_apply,
      fderiv_finset_sum_euc Finset.univ
        (fun l y ↦ ProbabilityTheory.eucPartial l g (ξ y) *
          ProbabilityTheory.eucPartial i (fun z ↦ ξ z l) y)
        x _ fun l _ ↦ (hd1 l).mul (hd2 l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul := ((hd1 l).hasFDerivAt.mul (hd2 l).hasFDerivAt).fderiv
    change (fderiv ℝ ((fun y ↦ ProbabilityTheory.eucPartial l g (ξ y)) *
        ProbabilityTheory.eucPartial i (fun z ↦ ξ z l)) x)
      (EuclideanSpace.single i 1) = _
    rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← ProbabilityTheory.eucPartial_apply, ← ProbabilityTheory.eucPartial_apply,
      ← ProbabilityTheory.eucHessian_apply,
      eucPartial_comp (contDiff_eucPartial_eff hg l) hξ1 i x]
    simp_rw [ProbabilityTheory.eucHessian_apply]
    ring
  rw [ProbabilityTheory.eucLaplacian_apply]
  simp_rw [hhess_ii, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ProbabilityTheory.eucLaplacian_apply, Finset.mul_sum]
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eucHessian_symm hg m l (ξ x), ProbabilityTheory.inner_eucGrad_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ProbabilityTheory.eucGrad_coord]
    ring

/-- Pointwise chain rule for the overdamped Langevin generator composed with a CV map $\xi$:
$\mathcal{L}(g \circ \xi)(x) = \sum_l \partial_l g(\xi(x)) (\mathcal{L}\xi_l)(x) +
\beta^{-1} \sum_{l, m} \partial_l \partial_m g(\xi(x)) \langle \nabla\xi_l(x), \nabla\xi_m(x)
\rangle$. -/
theorem langevinGenerator_comp_eq {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hg : ContDiff ℝ 2 g) (hξ : ContDiff ℝ 2 ξ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinGenerator V β (fun y ↦ g (ξ y)) x =
      ∑ l : Fin k, ProbabilityTheory.eucPartial l g (ξ x) *
        langevinGenerator V β (fun y ↦ ξ y l) x +
      β⁻¹ * ∑ l : Fin k, ∑ m : Fin k, ProbabilityTheory.eucHessian l m g (ξ x) *
        ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
          ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hξ1 : ContDiff ℝ 1 ξ := hξ.of_le one_le_two
  have hep : ∀ i : Fin d, ProbabilityTheory.eucPartial i (fun y ↦ g (ξ y)) x =
      ∑ l : Fin k, ProbabilityTheory.eucPartial l g (ξ x) *
        ProbabilityTheory.eucPartial i (fun y ↦ ξ y l) x :=
    fun i ↦ eucPartial_comp hg1 hξ1 i x
  rw [langevinGenerator_apply, eucLaplacian_comp hg hξ x]
  have hinner :
      ⟪ProbabilityTheory.eucGrad V x, ProbabilityTheory.eucGrad (fun y ↦ g (ξ y)) x⟫_ℝ =
      ∑ l : Fin k, ProbabilityTheory.eucPartial l g (ξ x) *
        ⟪ProbabilityTheory.eucGrad V x, ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x⟫_ℝ := by
    rw [ProbabilityTheory.inner_eucGrad_eq_sum]
    simp_rw [ProbabilityTheory.eucGrad_coord, hep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ProbabilityTheory.inner_eucGrad_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ProbabilityTheory.eucGrad_coord]
    ring
  rw [hinner, mul_add, ← add_assoc, ← Finset.sum_neg_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [langevinGenerator_apply]
  ring

/-- Conditional-expectation representation of the effective generator $\widetilde{\mathcal{L}}$:
$(\widetilde{\mathcal{L}} g) \circ \xi =_{\text{a.e. }\mu}
\mathbb{E}_\mu[\mathcal{L}(g \circ \xi) \mid \sigma(\xi)]$. -/
theorem effectiveGenerator_comp_ae_eq_condExp
    {d k : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hg : ContDiff ℝ 2 g) (hξ : ContDiff ℝ 2 ξ)
    (h_int_gen : ∀ l, Integrable (langevinGenerator V β (fun y ↦ ξ y l)) (gibbsMeasure V β))
    (h_int_prod_drift : ∀ l,
      Integrable (fun x ↦ ProbabilityTheory.eucPartial l g (ξ x) *
        langevinGenerator V β (fun y ↦ ξ y l) x) (gibbsMeasure V β))
    (h_int_diff : ∀ l m,
      Integrable (fun x ↦ ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
        ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ) (gibbsMeasure V β))
    (h_int_prod_diff : ∀ l m,
      Integrable (fun x ↦ ProbabilityTheory.eucHessian l m g (ξ x) *
        ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
          ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ) (gibbsMeasure V β)) :
    (gibbsMeasure V β)[langevinGenerator V β (fun y ↦ g (ξ y)) |
        MeasurableSpace.comap ξ inferInstance] =ᵐ[gibbsMeasure V β]
      (effectiveGenerator V β hV h_int ξ g) ∘ ξ := by
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV h_int
  have hξ_meas : Measurable ξ := hξ.continuous.measurable
  have hpull : ∀ (h : EuclideanSpace ℝ (Fin k) → ℝ) (hh : Continuous h)
      (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : Integrable u μ)
      (hhu : Integrable (fun x ↦ h (ξ x) * u x) μ),
      μ[fun x ↦ h (ξ x) * u x | MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
        fun x ↦ h (ξ x) * ∫ y, u y ∂(condLevelMeasure V β hV h_int ξ (ξ x)) := by
    intro h hh u hu hhu
    have hsm : StronglyMeasurable[MeasurableSpace.comap ξ inferInstance] (fun x ↦ h (ξ x)) :=
      (hh.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have h1 := condExp_mul_of_stronglyMeasurable_left hsm hhu hu
    have h2 := condExp_ae_eq_integral_condDistrib_id (μ := μ) hξ_meas hu
    filter_upwards [h1, h2] with x hx1 hx2
    change μ[(fun x ↦ h (ξ x)) * u | MeasurableSpace.comap ξ inferInstance] x = _
    rw [hx1]
    dsimp only [Pi.mul_apply]
    rw [hx2]
    rfl
  let F₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ l : Fin k, ProbabilityTheory.eucPartial l g (ξ x) *
      langevinGenerator V β (fun y ↦ ξ y l) x
  let F₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ l : Fin k, ∑ m' : Fin k, ProbabilityTheory.eucHessian l m' g (ξ x) *
      ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
        ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ
  have hsum1 : μ[F₁ | MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
      fun x ↦ ∑ l : Fin k, ProbabilityTheory.eucPartial l g (ξ x) *
        effectiveDrift V β hV h_int ξ (ξ x) l := by
    have hce := condExp_finset_sum_comap ξ (μ := μ) Finset.univ
      (fun l x ↦ ProbabilityTheory.eucPartial l g (ξ x) *
        langevinGenerator V β (fun y ↦ ξ y l) x)
      fun l _ ↦ h_int_prod_drift l
    have hterm : ∀ l : Fin k,
        μ[fun x ↦ ProbabilityTheory.eucPartial l g (ξ x) *
          langevinGenerator V β (fun y ↦ ξ y l) x |
          MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
        fun x ↦ ProbabilityTheory.eucPartial l g (ξ x) *
          effectiveDrift V β hV h_int ξ (ξ x) l := fun l ↦ by
      refine (hpull _ (ProbabilityTheory.continuous_eucPartial (hg.of_le one_le_two) l)
        _ (h_int_gen l) (h_int_prod_drift l)).mono fun x hx ↦ ?_
      dsimp only at hx ⊢
      rw [hx, effectiveDrift_coord]
    filter_upwards [hce, ae_all_iff.mpr hterm] with x hcx htx
    exact hcx.trans (Finset.sum_congr rfl fun l _ ↦ htx l)
  have hsum2 : μ[F₂ | MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
      fun x ↦ ∑ l : Fin k, ∑ m' : Fin k,
        effectiveDiffMatrix V β hV h_int ξ (ξ x) l m' *
          ProbabilityTheory.eucHessian l m' g (ξ x) := by
    have hce1 := condExp_finset_sum_comap ξ (μ := μ) Finset.univ
      (fun l x ↦ ∑ m' : Fin k, ProbabilityTheory.eucHessian l m' g (ξ x) *
        ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
          ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ)
      fun l _ ↦ integrable_finset_sum_eff Finset.univ
        (fun m' x ↦ ProbabilityTheory.eucHessian l m' g (ξ x) *
          ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
            ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ)
        fun m' _ ↦ h_int_prod_diff l m'
    have hterm : ∀ l m' : Fin k,
        μ[fun x ↦ ProbabilityTheory.eucHessian l m' g (ξ x) *
          ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
            ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ |
          MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
        fun x ↦ effectiveDiffMatrix V β hV h_int ξ (ξ x) l m' *
          ProbabilityTheory.eucHessian l m' g (ξ x) := fun l m' ↦ by
      refine (hpull _ (contDiff_eucPartial_eff (contDiff_eucPartial_eff hg m') l).continuous
        _ (h_int_diff l m') (h_int_prod_diff l m')).mono fun x hx ↦ ?_
      dsimp only at hx ⊢
      simp_rw [ProbabilityTheory.eucHessian_apply]
      rw [hx, effectiveDiffMatrix_apply, mul_comm]
    have hrow : ∀ l : Fin k,
        μ[fun x ↦ ∑ m' : Fin k, ProbabilityTheory.eucHessian l m' g (ξ x) *
          ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
            ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ |
          MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
        fun x ↦ ∑ m' : Fin k, effectiveDiffMatrix V β hV h_int ξ (ξ x) l m' *
          ProbabilityTheory.eucHessian l m' g (ξ x) := fun l ↦ by
      have hce2 := condExp_finset_sum_comap ξ (μ := μ) Finset.univ
        (fun m' x ↦ ProbabilityTheory.eucHessian l m' g (ξ x) *
          ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
            ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ)
        fun m' _ ↦ h_int_prod_diff l m'
      filter_upwards [hce2, ae_all_iff.mpr (hterm l)] with x hcx htx
      exact hcx.trans (Finset.sum_congr rfl fun m' _ ↦ htx m')
    filter_upwards [hce1, ae_all_iff.mpr hrow] with x hcx hrx
    exact hcx.trans (Finset.sum_congr rfl fun l _ ↦ hrx l)
  have hint1 : Integrable F₁ μ :=
    integrable_finset_sum_eff Finset.univ
      (fun l x ↦ ProbabilityTheory.eucPartial l g (ξ x) *
        langevinGenerator V β (fun y ↦ ξ y l) x)
      fun l _ ↦ h_int_prod_drift l
  have hint2 : Integrable (β⁻¹ • F₂) μ :=
    (integrable_finset_sum_eff Finset.univ
      (fun l x ↦ ∑ m' : Fin k, ProbabilityTheory.eucHessian l m' g (ξ x) *
        ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
          ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ)
      fun l _ ↦ integrable_finset_sum_eff Finset.univ
        (fun m' x ↦ ProbabilityTheory.eucHessian l m' g (ξ x) *
          ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
            ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ)
        fun m' _ ↦ h_int_prod_diff l m').smul β⁻¹
  have hcomp_eq : langevinGenerator V β (fun y ↦ g (ξ y)) = F₁ + β⁻¹ • F₂ := by
    ext x
    exact langevinGenerator_comp_eq V β hg hξ x
  rw [hcomp_eq]
  have hadd := condExp_add (μ := μ) (m := MeasurableSpace.comap ξ inferInstance) hint1 hint2
  have hsmul := condExp_smul (μ := μ) (m := MeasurableSpace.comap ξ inferInstance) β⁻¹ F₂
  filter_upwards [hadd, hsum1, hsmul, hsum2] with x ha hs1 hsm hs2
  rw [ha, Pi.add_apply, hs1, hsm, Pi.smul_apply, smul_eq_mul, hs2]
  dsimp only [Function.comp_apply]
  rw [effectiveGenerator_apply, real_inner_comm, ProbabilityTheory.inner_eucGrad_eq_sum]

/-- Effective Dirichlet energy agrees with the full-space Dirichlet energy of $g \circ \xi$:
$\widetilde{\mathcal{E}}(g) =
\beta^{-1} \int_{\mathbb{R}^d} |\nabla(g \circ \xi)|^2\,\mathrm{d}\mu$. -/
theorem effectiveDirichletEnergy_eq_dirichletEnergy
    {d k : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hg : ContDiff ℝ 1 g) (hξ : ContDiff ℝ 1 ξ)
    (h_int_diff : ∀ l m,
      Integrable (fun x ↦ ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
        ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ) (gibbsMeasure V β))
    (h_int_prod : ∀ l m,
      Integrable (fun x ↦ (ProbabilityTheory.eucPartial l g (ξ x) *
        ProbabilityTheory.eucPartial m g (ξ x)) *
        ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
          ProbabilityTheory.eucGrad (fun y ↦ ξ y m) x⟫_ℝ) (gibbsMeasure V β))
    (h_int_eff : Integrable (fun z ↦ ∑ l : Fin k, ∑ m : Fin k,
      effectiveDiffMatrix V β hV h_int ξ z l m *
        ProbabilityTheory.eucPartial l g z * ProbabilityTheory.eucPartial m g z)
      (effectiveMeasure V β ξ)) :
    effectiveDirichletEnergy V β hV h_int ξ g =
      β⁻¹ * ∫ x, ‖ProbabilityTheory.eucGrad (fun y ↦ g (ξ y)) x‖ ^ 2 ∂(gibbsMeasure V β) := by
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV h_int
  have hξ_meas : Measurable ξ := hξ.continuous.measurable
  rw [effectiveDirichletEnergy_def]
  congr 1
  let Φ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦
    ∑ l : Fin k, ∑ m' : Fin k, effectiveDiffMatrix V β hV h_int ξ z l m' *
      ProbabilityTheory.eucPartial l g z * ProbabilityTheory.eucPartial m' g z
  have hint_map : ∫ z, Φ z ∂(effectiveMeasure V β ξ) = ∫ x, Φ (ξ x) ∂μ :=
    MeasureTheory.integral_map hξ_meas.aemeasurable h_int_eff.aestronglyMeasurable
  change ∫ z, Φ z ∂(effectiveMeasure V β ξ) = _
  rw [hint_map]
  have hce :
      μ[fun x ↦ ∑ l : Fin k, ∑ m' : Fin k,
        (ProbabilityTheory.eucPartial l g (ξ x) * ProbabilityTheory.eucPartial m' g (ξ x)) *
          ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
            ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ |
        MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
      fun x ↦ Φ (ξ x) := by
    have hce1 := condExp_finset_sum_comap ξ (μ := μ) Finset.univ
      (fun l x ↦ ∑ m' : Fin k,
        (ProbabilityTheory.eucPartial l g (ξ x) * ProbabilityTheory.eucPartial m' g (ξ x)) *
          ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
            ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ)
      fun l _ ↦ integrable_finset_sum_eff Finset.univ
        (fun m' x ↦
          (ProbabilityTheory.eucPartial l g (ξ x) * ProbabilityTheory.eucPartial m' g (ξ x)) *
            ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
              ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ)
        fun m' _ ↦ h_int_prod l m'
    have hterm : ∀ l m' : Fin k,
        μ[fun x ↦ (ProbabilityTheory.eucPartial l g (ξ x) *
            ProbabilityTheory.eucPartial m' g (ξ x)) *
          ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
            ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ |
          MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
        fun x ↦ effectiveDiffMatrix V β hV h_int ξ (ξ x) l m' *
          ProbabilityTheory.eucPartial l g (ξ x) * ProbabilityTheory.eucPartial m' g (ξ x) := by
      intro l m'
      have hsm : StronglyMeasurable[MeasurableSpace.comap ξ inferInstance]
          (fun x ↦ ProbabilityTheory.eucPartial l g (ξ x) *
            ProbabilityTheory.eucPartial m' g (ξ x)) :=
        (((ProbabilityTheory.continuous_eucPartial hg l).mul
          (ProbabilityTheory.continuous_eucPartial hg m')).measurable.comp
          (Measurable.of_comap_le le_rfl)).stronglyMeasurable
      have h1 := condExp_mul_of_stronglyMeasurable_left hsm (h_int_prod l m') (h_int_diff l m')
      have h2 := condExp_ae_eq_integral_condDistrib_id (μ := μ) hξ_meas (h_int_diff l m')
      filter_upwards [h1, h2] with x hx1 hx2
      change μ[(fun x ↦ ProbabilityTheory.eucPartial l g (ξ x) *
          ProbabilityTheory.eucPartial m' g (ξ x)) *
        (fun x ↦ ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
          ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ) |
        MeasurableSpace.comap ξ inferInstance] x = _
      rw [hx1]
      dsimp only [Pi.mul_apply]
      rw [hx2]
      change (ProbabilityTheory.eucPartial l g (ξ x) * ProbabilityTheory.eucPartial m' g (ξ x)) *
          effectiveDiffMatrix V β hV h_int ξ (ξ x) l m' = _
      ring
    have hrow : ∀ l : Fin k,
        μ[fun x ↦ ∑ m' : Fin k,
          (ProbabilityTheory.eucPartial l g (ξ x) * ProbabilityTheory.eucPartial m' g (ξ x)) *
            ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
              ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ |
          MeasurableSpace.comap ξ inferInstance] =ᵐ[μ]
        fun x ↦ ∑ m' : Fin k, effectiveDiffMatrix V β hV h_int ξ (ξ x) l m' *
          ProbabilityTheory.eucPartial l g (ξ x) * ProbabilityTheory.eucPartial m' g (ξ x) := by
      intro l
      have hce2 := condExp_finset_sum_comap ξ (μ := μ) Finset.univ
        (fun m' x ↦
          (ProbabilityTheory.eucPartial l g (ξ x) * ProbabilityTheory.eucPartial m' g (ξ x)) *
            ⟪ProbabilityTheory.eucGrad (fun y ↦ ξ y l) x,
              ProbabilityTheory.eucGrad (fun y ↦ ξ y m') x⟫_ℝ)
        fun m' _ ↦ h_int_prod l m'
      filter_upwards [hce2, ae_all_iff.mpr (hterm l)] with x hcx htx
      exact hcx.trans (Finset.sum_congr rfl fun m' _ ↦ htx m')
    filter_upwards [hce1, ae_all_iff.mpr hrow] with x hcx hrx
    exact hcx.trans (Finset.sum_congr rfl fun l _ ↦ hrx l)
  rw [← integral_congr_ae hce, integral_condExp hξ_meas.comap_le]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [ProbabilityTheory.norm_sq_eucGrad_eq_sum]
  simp_rw [sq, eucPartial_comp hg hξ _ x, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin d)) (t := Finset.univ (α := Fin k))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin d)) (t := Finset.univ (α := Fin k))]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [ProbabilityTheory.inner_eucGrad_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.eucGrad_coord]
  ring

end ConditionalGeneratorIdentity

/-! ### 3. $L^2$-Pullback Isometry and Eigenvalue Comparison (Proposition 2) -/

section EigenvalueComparison

/-- Isometric $L^2$-pullback $\iota_\xi : L^2(\widetilde{\mu}) \to_{\mathrm{li}} L^2(\mu)$
induced by a measurable CV map $\xi : \mathbb{R}^d \to \mathbb{R}^k$. -/
def pullbackLp {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (hξ : Measurable ξ) :
    Lp ℝ 2 (effectiveMeasure V β ξ) →ₗᵢ[ℝ] Lp ℝ 2 (gibbsMeasure V β) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ ξ ⟨hξ, rfl⟩

/-- Definitional unfolding of `pullbackLp`. -/
theorem pullbackLp_def {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (hξ : Measurable ξ) :
    pullbackLp V β ξ hξ = MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ ξ ⟨hξ, rfl⟩ :=
  rfl

/-- `pullbackLp` preserves the $L^2$ inner product. -/
theorem pullbackLp_inner {d k : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (hξ : Measurable ξ)
    (u v : Lp ℝ 2 (effectiveMeasure V β ξ)) :
    ⟪pullbackLp V β ξ hξ u, pullbackLp V β ξ hξ v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (pullbackLp V β ξ hξ).inner_map_map u v

/-- **Effective dynamics eigenvalue lower bound** (`arXiv:2307.00365v2`, Proposition 2):
for every $i \ge 1$, the $i$-th nontrivial eigenvalue $\widetilde{\lambda}_i$ of the effective
dynamics is at least the $i$-th true eigenvalue $\lambda_i$ of $-\mathcal{L}$. -/
theorem effective_eigenvalue_ge
    {d k : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (hξ : Measurable ξ)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β))) {lam : ℕ → ℝ} (hlam : Monotone lam)
    (φ_eff : HilbertBasis ℕ ℝ (Lp ℝ 2 (effectiveMeasure V β ξ)))
    {lam_eff : ℕ → ℝ} (hlam_eff : Monotone lam_eff)
    (h_zero : pullbackLp V β ξ hξ (φ_eff 0) = φ 0)
    (h_energy : ∀ v : Lp ℝ 2 (effectiveMeasure V β ξ),
      φ_eff.HasFiniteSpectralEnergy lam_eff v →
      φ.HasFiniteSpectralEnergy lam (pullbackLp V β ξ hξ v) ∧
        φ.spectralEnergy lam (pullbackLp V β ξ hξ v) = φ_eff.spectralEnergy lam_eff v)
    {i : ℕ} (hi : 1 ≤ i) :
    lam i ≤ lam_eff i :=
  φ.eigenvalue_le_of_isometry_spectralEnergy hlam φ_eff hlam_eff
    (pullbackLp V β ξ hξ).toLinearMap (pullbackLp_inner V β ξ hξ) h_zero h_energy hi

/-- **Effective dynamics quantitative eigenvalue upper bound** (`arXiv:2307.00365v2`,
Proposition 2): for every $i \in \mathbb{N}$,
$\widetilde{\lambda}_i \le \lambda_i + \mathcal{E}(\varphi_i - \widetilde{\varphi}_i \circ \xi)$.
-/
theorem effective_eigenvalue_le_add_energy
    {d k : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (hξ : Measurable ξ)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β)))
    {lam : ℕ → ℝ} (hlam_nn : ∀ n, 0 ≤ lam n)
    (φ_eff : HilbertBasis ℕ ℝ (Lp ℝ 2 (effectiveMeasure V β ξ)))
    (lam_eff : ℕ → ℝ)
    (h_energy : ∀ v : Lp ℝ 2 (effectiveMeasure V β ξ),
      φ_eff.HasFiniteSpectralEnergy lam_eff v →
      φ.HasFiniteSpectralEnergy lam (pullbackLp V β ξ hξ v) ∧
        φ.spectralEnergy lam (pullbackLp V β ξ hξ v) = φ_eff.spectralEnergy lam_eff v)
    (i : ℕ) :
    lam_eff i ≤ lam i + φ.spectralEnergy lam (φ i - pullbackLp V β ξ hξ (φ_eff i)) :=
  φ.eigenvalue_le_add_spectralEnergy_sub hlam_nn φ_eff
    (pullbackLp V β ξ hξ).toLinearMap (pullbackLp_inner V β ξ hξ) h_energy i

/-- **Exact spectral matching for eigenfunction collective variables** (`arXiv:2307.00365v2`,
Proposition 2): when the CV coordinates span the leading $k$ nontrivial eigenfunctions
$\varphi_1, \dots, \varphi_k$ via pullback, $\widetilde{\lambda}_i = \lambda_i$ for all
$1 \le i \le k$. -/
theorem effective_eigenvalue_eq_of_eigenmap
    {d k : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (hξ : Measurable ξ)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β))) {lam : ℕ → ℝ} (hlam : Monotone lam)
    (φ_eff : HilbertBasis ℕ ℝ (Lp ℝ 2 (effectiveMeasure V β ξ)))
    {lam_eff : ℕ → ℝ} (hlam_eff : Monotone lam_eff)
    (h_zero : pullbackLp V β ξ hξ (φ_eff 0) = φ 0)
    (h_energy : ∀ v : Lp ℝ 2 (effectiveMeasure V β ξ),
      φ_eff.HasFiniteSpectralEnergy lam_eff v →
      φ.HasFiniteSpectralEnergy lam (pullbackLp V β ξ hξ v) ∧
        φ.spectralEnergy lam (pullbackLp V β ξ hξ v) = φ_eff.spectralEnergy lam_eff v)
    {u : Fin k → Lp ℝ 2 (effectiveMeasure V β ξ)}
    (hu_eq : ∀ j : Fin k, pullbackLp V β ξ hξ (u j) = φ (j.1 + 1))
    (hu_en : ∀ j : Fin k, φ_eff.HasFiniteSpectralEnergy lam_eff (u j))
    (i : Fin k) :
    lam_eff (i.1 + 1) = lam (i.1 + 1) :=
  φ.eigenvalue_eq_of_range_subset hlam φ_eff hlam_eff
    (pullbackLp V β ξ hξ).toLinearMap (pullbackLp_inner V β ξ hξ) h_zero h_energy hu_eq hu_en i

end EigenvalueComparison

end Papers.arxiv_2307_00365

end
