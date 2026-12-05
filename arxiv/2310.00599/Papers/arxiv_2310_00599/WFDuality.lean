module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2310_00599.Defs
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Wright–Fisher Diffusion, Moran Dual Process, and Generator Duality

Wright–Fisher (WF) diffusion generator, Dirichlet reversible prior in simplex chart coordinates,
Moran particle jump generator and finite-slice continuous-time Markov semigroup, exact WF–Moran
generator duality, and the multinomial-Dirichlet slice kernel recursion and reversibility from
Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate
filtering via discrete dual processes* (`arXiv:2310.00599`, Section 5). All results in this
module are proved under standard Lean axioms.

## Main declarations

* `wfSimplex`, `wfOpenSimplex`, `wfBaseMeasure`, `wfDirichletDensity`: $K$-simplex $\Delta_K$,
  open simplex $\Delta_K^\circ$, chart Lebesgue dominating measure, and Dirichlet density bridged
  to `TauCeti.Probability.dirichletMeasure` (`withDensity_wfDirichletDensity_eq_dirichletMeasure`)
  and satisfying the resampling mixture identity (`sum_wfDirichletDensity_shift_eq`).
* `wfDrift`, `wfCovMatrix`, `wfGenerator`, `wfDecr`, `wfDualityFun`: Wright–Fisher diffusion
  generator on `ProbabilityTheory.multivariateDiffusionGenerator` and normalized monomial duality
  function.
* `moranStep`, `moranGenerator`, `MoranSlice`, `moranSliceRate`, `moranTransitionProb`: Moran
  model with parent-independent mutation and finite-slice semigroup on
  `ProbabilityTheory.jumpSemigroup`.
* `wf_generator_duality`, `wfSliceKernel`, `wfGenerator_wfSliceKernel`,
  `wfSliceKernel_symm_mul_dirichlet`, `integral_wfSliceKernel_eq_one`: exact generator-level
  duality, multinomial-Dirichlet slice generator recursion, Dirichlet detailed balance, and unit
  slice mass.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 5, L802–905):
  - Simplex display (L808), `\eqref{Dirichlet distribution}` (L817), and baseline resampling
    mixture (L905): `wfSimplex`, `wfOpenSimplex`, `wfBaseMeasure`, `wfDirichletDensity`,
    `withDensity_wfDirichletDensity_eq_dirichletMeasure`, `sum_wfDirichletDensity_shift_eq`,
    `sum_dirichletMeasure_shift_eq`.
  - `\eqref{WF generator}` (L812–813) & `\eqref{kingman's rate}` (L828): `wfDrift`, `wfCovMatrix`,
    `wfGenerator`, `wfSliceKernel`, `wfGenerator_wfSliceKernel`,
    `wfSliceKernel_symm_mul_dirichlet`, `integral_wfSliceKernel_eq_one`.
  - `\eqref{moran generator}` (L835–837), `\eqref{eq: duality function Moran-WF}` (L846), and
    generator proof of Proposition `\ref{prop: WF duality}` (L852–887): `moranStep`,
    `moranGenerator`, `MoranSlice`, `moranSliceRate`, `moranTransitionProb`, `wfDualityFun`,
    `wf_generator_duality`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_00599

/-! ### Simplex, chart dominating measure, and Dirichlet density -/

section SimplexAndDirichlet

/-- Closed probability simplex
$\Delta_K = \{x \in [0, 1]^K : \sum_{i=1}^K x_i = 1\} \subseteq \mathbb{R}^K$. -/
def wfSimplex (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
/-- Definitional equality for `wfSimplex`. -/
lemma wfSimplex_def (K : ℕ) : wfSimplex K = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by rfl
/-- Membership characterization for `wfSimplex`. -/
@[simp, grind =] lemma mem_wfSimplex_iff {K : ℕ} {x : EuclideanSpace ℝ (Fin K)} :
    x ∈ wfSimplex K ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by rfl

/-- Strictly positive open probability simplex
$\Delta_K^\circ = \{x \in \mathbb{R}^K : (\forall i,\, 0 < x_i) \wedge \sum_{i=1}^K x_i = 1\}$. -/
def wfOpenSimplex (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}
/-- Definitional equality for `wfOpenSimplex`. -/
lemma wfOpenSimplex_def (K : ℕ) : wfOpenSimplex K = {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1} := by rfl
/-- Membership characterization for `wfOpenSimplex`. -/
@[simp, grind =] lemma mem_wfOpenSimplex_iff {K : ℕ} {x : EuclideanSpace ℝ (Fin K)} :
    x ∈ wfOpenSimplex K ↔ (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by rfl

/-- Every point of `wfOpenSimplex` lies in `wfSimplex`. -/
lemma wfOpenSimplex_subset_wfSimplex (K : ℕ) : wfOpenSimplex K ⊆ wfSimplex K :=
  fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2⟩

/-- Every coordinate of a point in `wfSimplex` is at most `1`. -/
lemma wfSimplex_coord_le_one {K : ℕ} {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K)
    (i : Fin K) : x i ≤ 1 :=
  hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

private lemma continuous_coord_fin {K : ℕ} (i : Fin K) :
    Continuous (fun x : EuclideanSpace ℝ (Fin K) ↦ x i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin K ↦ ℝ))

/-- Measurability of the closed simplex `wfSimplex`. -/
lemma measurableSet_wfSimplex (K : ℕ) : MeasurableSet (wfSimplex K) := by
  rw [wfSimplex_def]
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin K) | ∀ i, 0 ≤ x i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_coord_fin i)
  exact (h1.inter (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_coord_fin i)
    continuous_const)).measurableSet

/-- Measurability of the open simplex `wfOpenSimplex`. -/
lemma measurableSet_wfOpenSimplex (K : ℕ) : MeasurableSet (wfOpenSimplex K) := by
  rw [wfOpenSimplex_def]
  have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin K) | ∀ i, 0 < x i} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const (continuous_coord_fin i).measurable
  exact h1.inter (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_coord_fin i)
    continuous_const).measurableSet

/-- Last coordinate index $K - 1 \in \mathrm{Fin}\,K$ used as the simplex chart pivot. -/
def wfLastIdx (K : ℕ) [NeZero K] : Fin K := ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos⟩
/-- Definitional equality for `wfLastIdx`. -/
lemma wfLastIdx_def (K : ℕ) [NeZero K] :
    wfLastIdx K = ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos⟩ := by rfl
/-- Underlying natural number of `wfLastIdx`. -/
@[simp, grind =] lemma wfLastIdx_val (K : ℕ) [NeZero K] : (wfLastIdx K).val = K - 1 := by rfl

/-- Simplex dominating measure on $\Delta_K$, defined as the pushforward under
`TauCeti.Probability.dirichletChart` of `(K - 1)`-dimensional Lebesgue measure restricted to
`TauCeti.Probability.dirichletChartRegion`. -/
def wfBaseMeasure (K : ℕ) [NeZero K] : Measure (EuclideanSpace ℝ (Fin K)) :=
  ((volume : Measure ({i : Fin K // i ≠ wfLastIdx K} → ℝ)).restrict
    (TauCeti.Probability.dirichletChartRegion (wfLastIdx K))).map
    (TauCeti.Probability.dirichletChart (wfLastIdx K))
/-- Definitional equality for `wfBaseMeasure`. -/
lemma wfBaseMeasure_def (K : ℕ) [NeZero K] :
    wfBaseMeasure K =
      ((volume : Measure ({i : Fin K // i ≠ wfLastIdx K} → ℝ)).restrict
        (TauCeti.Probability.dirichletChartRegion (wfLastIdx K))).map
        (TauCeti.Probability.dirichletChart (wfLastIdx K)) := by rfl

/-- Almost every point under `wfBaseMeasure` lies in `wfOpenSimplex`. -/
lemma ae_mem_wfOpenSimplex_wfBaseMeasure (K : ℕ) [NeZero K] :
    ∀ᵐ x ∂wfBaseMeasure K, x ∈ wfOpenSimplex K := by
  rw [wfBaseMeasure_def]
  refine (ae_map_iff TauCeti.Probability.measurable_dirichletChart.aemeasurable
    (measurableSet_wfOpenSimplex K)).mpr ?_
  filter_upwards [ae_restrict_mem
    (TauCeti.Probability.measurableSet_dirichletChartRegion (wfLastIdx K))] with u hu
  exact ⟨TauCeti.Probability.dirichletChart_pos hu,
    TauCeti.Probability.sum_dirichletChart (wfLastIdx K) u⟩

/-- Dirichlet probability density $\pi_\alpha(x) =
\frac{\Gamma(\sum_i \alpha_i)}{\prod_i \Gamma(\alpha_i)} \prod_{i=1}^K x_i^{\alpha_i - 1}$ on
$\Delta_K^\circ$ with respect to `wfBaseMeasure`, extended by `0` outside $\Delta_K^\circ$. -/
def wfDirichletDensity {K : ℕ} (α : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (wfOpenSimplex K).indicator
    (fun y ↦ (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) * ∏ i, y i ^ (α i - 1)) x
/-- Definitional equality for `wfDirichletDensity`. -/
lemma wfDirichletDensity_def {K : ℕ} (α : Fin K → ℝ) :
    wfDirichletDensity α = (wfOpenSimplex K).indicator
      (fun y ↦ (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) * ∏ i, y i ^ (α i - 1)) := by rfl
/-- Pointwise evaluation of `wfDirichletDensity`. -/
@[simp, grind =] lemma wfDirichletDensity_apply {K : ℕ} (α : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    wfDirichletDensity α x = (wfOpenSimplex K).indicator
      (fun y ↦ (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) * ∏ i, y i ^ (α i - 1)) x := by rfl

/-- Formula for `wfDirichletDensity` on `wfOpenSimplex`. -/
lemma wfDirichletDensity_of_mem_openSimplex {K : ℕ} (α : Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfOpenSimplex K) :
    wfDirichletDensity α x =
      (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) * ∏ i, x i ^ (α i - 1) := by
  rw [wfDirichletDensity_apply, Set.indicator_of_mem hx]
/-- Outside `wfOpenSimplex`, `wfDirichletDensity` vanishes. -/
lemma wfDirichletDensity_of_notMem_openSimplex {K : ℕ} (α : Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∉ wfOpenSimplex K) :
    wfDirichletDensity α x = 0 := by rw [wfDirichletDensity_apply, Set.indicator_of_notMem hx]
/-- Outside `wfSimplex`, `wfDirichletDensity` vanishes. -/
lemma wfDirichletDensity_eq_zero_of_notMem {K : ℕ} (α : Fin K → ℝ)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∉ wfSimplex K) :
    wfDirichletDensity α x = 0 :=
  wfDirichletDensity_of_notMem_openSimplex α fun h ↦ hx (wfOpenSimplex_subset_wfSimplex K h)

/-- Measurability of `wfDirichletDensity`. -/
@[fun_prop]
lemma measurable_wfDirichletDensity {K : ℕ} (α : Fin K → ℝ) :
    Measurable (wfDirichletDensity α) := by
  rw [wfDirichletDensity_def]
  refine (measurable_const.mul ?_).indicator (measurableSet_wfOpenSimplex K)
  exact Finset.measurable_prod _ fun i _ ↦ (continuous_coord_fin i).measurable.pow_const _

/-- Strict positivity of `wfDirichletDensity` on `wfOpenSimplex` for positive parameters. -/
lemma wfDirichletDensity_pos {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfOpenSimplex K) :
    0 < wfDirichletDensity α x := by
  rw [wfDirichletDensity_of_mem_openSimplex α hx]
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := by
    by_contra hempty; have hsum := hx.2
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hΓ : 0 < Real.Gamma (∑ i, α i) :=
    Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hα i) hne)
  have hΓ' : 0 < ∏ i, Real.Gamma (α i) := Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
  have hp : 0 < ∏ i, x i ^ (α i - 1) := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx.1 i) _
  positivity

/-- Nonnegativity of `wfDirichletDensity` for positive concentration parameters. -/
lemma wfDirichletDensity_nonneg {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (x : EuclideanSpace ℝ (Fin K)) : 0 ≤ wfDirichletDensity α x := by
  by_cases hx : x ∈ wfOpenSimplex K
  · exact (wfDirichletDensity_pos hα hx).le
  · rw [wfDirichletDensity_of_notMem_openSimplex α hx]

/-- Pullback of `wfDirichletDensity` along `TauCeti.Probability.dirichletChart` coincides with
`TauCeti.Probability.dirichletChartPDFReal`. -/
theorem wfDirichletDensity_chart {K : ℕ} [NeZero K] (α : Fin K → ℝ)
    (u : {i : Fin K // i ≠ wfLastIdx K} → ℝ) :
    wfDirichletDensity α (TauCeti.Probability.dirichletChart (wfLastIdx K) u) =
      TauCeti.Probability.dirichletChartPDFReal α (wfLastIdx K) u := by
  by_cases hu : u ∈ TauCeti.Probability.dirichletChartRegion (wfLastIdx K)
  · have hx : TauCeti.Probability.dirichletChart (wfLastIdx K) u ∈ wfOpenSimplex K :=
      ⟨TauCeti.Probability.dirichletChart_pos hu,
        TauCeti.Probability.sum_dirichletChart (wfLastIdx K) u⟩
    rw [wfDirichletDensity_of_mem_openSimplex α hx,
      TauCeti.Probability.dirichletChartPDFReal_of_mem α hu,
      Fintype.prod_eq_mul_prod_subtype_ne
        (fun i ↦ TauCeti.Probability.dirichletChart (wfLastIdx K) u i ^ (α i - 1)) (wfLastIdx K)]
    simp only [TauCeti.Probability.dirichletChart_apply_self,
      TauCeti.Probability.dirichletChart_apply_coe]; ring
  · have hx : TauCeti.Probability.dirichletChart (wfLastIdx K) u ∉ wfOpenSimplex K := fun hmem ↦
      hu (TauCeti.Probability.mem_dirichletChartRegion_iff.mpr
        ⟨fun j ↦ by simpa [TauCeti.Probability.dirichletChart_apply_coe] using hmem.1 j, by
          have hi₀ := hmem.1 (wfLastIdx K)
          rw [TauCeti.Probability.dirichletChart_apply_self] at hi₀; linarith⟩)
    rw [wfDirichletDensity_of_notMem_openSimplex α hx,
      TauCeti.Probability.dirichletChartPDFReal_of_notMem α hu]

/-- Weighting `wfBaseMeasure` by `wfDirichletDensity α` recovers the canonical Dirichlet measure
`TauCeti.Probability.dirichletMeasure α`. -/
theorem withDensity_wfDirichletDensity_eq_dirichletMeasure {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) :
    (wfBaseMeasure K).withDensity (fun x ↦ ENNReal.ofReal (wfDirichletDensity α x)) =
      TauCeti.Probability.dirichletMeasure α := by
  rw [wfBaseMeasure_def,
    ← MeasureTheory.Measure.map_withDensity_comp TauCeti.Probability.measurable_dirichletChart
      (measurable_wfDirichletDensity α).ennreal_ofReal,
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF hα (wfLastIdx K)]
  congr 1
  have hcomp : ((fun x ↦ ENNReal.ofReal (wfDirichletDensity α x)) ∘
      TauCeti.Probability.dirichletChart (wfLastIdx K)) =
      TauCeti.Probability.dirichletChartPDF α (wfLastIdx K) := by
    ext u; rw [Function.comp_apply, wfDirichletDensity_chart,
      TauCeti.Probability.dirichletChartPDF_eq_ofReal]
  rw [hcomp]; ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    Set.inter_comm, ← Measure.restrict_restrict
      (TauCeti.Probability.measurableSet_dirichletChartRegion (wfLastIdx K)),
    ← lintegral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion (wfLastIdx K))]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ TauCeti.Probability.dirichletChartRegion (wfLastIdx K)
  · exact Set.indicator_of_mem hu _
  · rw [Set.indicator_of_notMem hu, TauCeti.Probability.dirichletChartPDF_of_notMem α hu]

/-- Integrating an observable against `wfDirichletDensity α` on `wfBaseMeasure` agrees with
integrating against `TauCeti.Probability.dirichletMeasure α`. -/
theorem integral_wfBaseMeasure_mul_wfDirichletDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (g : EuclideanSpace ℝ (Fin K) → ℝ) :
    ∫ x, g x * wfDirichletDensity α x ∂wfBaseMeasure K =
      ∫ x, g x ∂TauCeti.Probability.dirichletMeasure α := by
  rw [← withDensity_wfDirichletDensity_eq_dirichletMeasure hα]
  let ρ : EuclideanSpace ℝ (Fin K) → ℝ≥0 := fun x ↦ Real.toNNReal (wfDirichletDensity α x)
  have hρ_coe : (fun x ↦ (ρ x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (wfDirichletDensity α x) := rfl
  rw [← hρ_coe, integral_withDensity_eq_integral_smul
    (measurable_wfDirichletDensity α).real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change g x * wfDirichletDensity α x = (Real.toNNReal (wfDirichletDensity α x) : ℝ) * g x
  rw [Real.coe_toNNReal _ (wfDirichletDensity_nonneg hα x), mul_comm]

/-- Integrability of `wfDirichletDensity` against `wfBaseMeasure` for positive parameters. -/
theorem integrable_wfDirichletDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) : Integrable (wfDirichletDensity α) (wfBaseMeasure K) := by
  have : Nonempty (Fin K) := ⟨wfLastIdx K⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
  refine ⟨(measurable_wfDirichletDensity α).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (wfDirichletDensity_nonneg hα))]
  have hmass : (wfBaseMeasure K).withDensity
      (fun x ↦ ENNReal.ofReal (wfDirichletDensity α x)) univ = 1 := by
    rw [withDensity_wfDirichletDensity_eq_dirichletMeasure hα, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  exact hmass ▸ ENNReal.one_lt_top

/-- Unit total mass of `wfDirichletDensity` on `wfBaseMeasure` for positive parameters. -/
theorem integral_wfDirichletDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) : ∫ x, wfDirichletDensity α x ∂wfBaseMeasure K = 1 := by
  have : Nonempty (Fin K) := ⟨wfLastIdx K⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hα
  simpa using integral_wfBaseMeasure_mul_wfDirichletDensity hα (fun _ ↦ (1 : ℝ))

/-- Single-coordinate shift identity for `wfDirichletDensity`: multiplying the shifted Dirichlet
density at $\alpha + e_j$ by $\alpha_j / \sum_i \alpha_i$ yields $x_j \pi_\alpha(x)$. -/
theorem mul_wfDirichletDensity_shift_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (j : Fin K) (x : EuclideanSpace ℝ (Fin K)) :
    (α j / ∑ i, α i) * wfDirichletDensity (α + Pi.single j 1) x =
      x j * wfDirichletDensity α x := by
  let β : Fin K → ℝ := α + Pi.single j 1
  change (α j / ∑ i, α i) * wfDirichletDensity β x = x j * wfDirichletDensity α x
  by_cases hx : x ∈ wfOpenSimplex K
  · rw [wfDirichletDensity_of_mem_openSimplex _ hx, wfDirichletDensity_of_mem_openSimplex _ hx]
    have hsum_pos : 0 < ∑ i, α i :=
      Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
    have hΓ_num : Real.Gamma (∑ i, β i) = (∑ i, α i) * Real.Gamma (∑ i, α i) := by
      have hs : (∑ i, β i) = (∑ i, α i) + 1 := by simp [β, Pi.add_apply, Finset.sum_add_distrib]
      rw [hs, Real.Gamma_add_one hsum_pos.ne']
    have hΓ_den : (∏ i, Real.Gamma (β i)) = α j * ∏ i, Real.Gamma (α i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.Gamma (α i)) (Finset.mem_univ j)]
      have hj : β j = α j + 1 := by simp [β]
      have hr : ∏ i ∈ Finset.univ.erase j, Real.Gamma (β i) =
          ∏ i ∈ Finset.univ.erase j, Real.Gamma (α i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [β, Finset.ne_of_mem_erase hi]
      rw [hj, Real.Gamma_add_one (hα j).ne', hr, mul_assoc]
    have hpow : (∏ i, x i ^ (β i - 1)) = x j * ∏ i, x i ^ (α i - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ (α i - 1)) (Finset.mem_univ j)]
      have hj : x j ^ (β j - 1) = x j * x j ^ (α j - 1) := by
        have hexp : β j - 1 = (α j - 1) + 1 := by simp [β]
        rw [hexp, Real.rpow_add_one (hx.1 j).ne', mul_comm]
      have hr : ∏ i ∈ Finset.univ.erase j, x i ^ (β i - 1) =
          ∏ i ∈ Finset.univ.erase j, x i ^ (α i - 1) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [β, Finset.ne_of_mem_erase hi]
      rw [hj, hr, mul_assoc]
    have hΓ_ne : (∏ i, Real.Gamma (α i)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)).ne'
    have hαj_ne : α j ≠ 0 := (hα j).ne'
    have hsum_ne : (∑ i, α i) ≠ 0 := hsum_pos.ne'
    rw [hΓ_num, hΓ_den, hpow]; field_simp
  · rw [wfDirichletDensity_of_notMem_openSimplex _ hx,
      wfDirichletDensity_of_notMem_openSimplex _ hx, mul_zero, mul_zero]

/-- Dirichlet baseline resampling mixture identity:
$\sum_{j=1}^K \frac{\alpha_j}{\sum_{i=1}^K \alpha_i} \pi_{\alpha + e_j}(x) = \pi_\alpha(x)$
for every $x \in \mathbb{R}^K$. -/
theorem sum_wfDirichletDensity_shift_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (x : EuclideanSpace ℝ (Fin K)) :
    (∑ j : Fin K, (α j / ∑ i, α i) * wfDirichletDensity (α + Pi.single j 1) x) =
      wfDirichletDensity α x := by
  simp_rw [mul_wfDirichletDensity_shift_eq hα, ← Finset.sum_mul]
  by_cases hx : x ∈ wfOpenSimplex K
  · rw [hx.2, one_mul]
  · rw [wfDirichletDensity_of_notMem_openSimplex α hx, mul_zero]

/-- Measure-level Dirichlet baseline resampling mixture identity on
`TauCeti.Probability.dirichletMeasure`. -/
theorem sum_dirichletMeasure_shift_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) :
    (∑ j : Fin K, ENNReal.ofReal (α j / ∑ i, α i) •
      TauCeti.Probability.dirichletMeasure (α + Pi.single j 1)) =
      TauCeti.Probability.dirichletMeasure α := by
  have hshift : ∀ j i : Fin K, 0 < (α + Pi.single j 1 : Fin K → ℝ) i := fun j i ↦ by
    rcases eq_or_ne i j with rfl | hij <;> simp [*]; linarith [hα i]
  have hsum_pos : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  ext s hs
  rw [sum_apply, ← withDensity_wfDirichletDensity_eq_dirichletMeasure hα,
    withDensity_apply _ hs]
  have hterm : ∀ j : Fin K, (ENNReal.ofReal (α j / ∑ i, α i) •
      TauCeti.Probability.dirichletMeasure (α + Pi.single j 1)) s =
      ∫⁻ x in s, ENNReal.ofReal ((α j / ∑ i, α i) *
        wfDirichletDensity (α + Pi.single j 1) x) ∂wfBaseMeasure K := fun j ↦ by
    rw [smul_apply, smul_eq_mul,
      ← withDensity_wfDirichletDensity_eq_dirichletMeasure (hshift j), withDensity_apply _ hs,
      ← lintegral_const_mul _ (measurable_wfDirichletDensity _).ennreal_ofReal]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (div_nonneg (hα j).le hsum_pos.le)).symm
  simp_rw [hterm]
  have hsum_lint : ∀ t : Finset (Fin K),
      (∑ j ∈ t, ∫⁻ x in s, ENNReal.ofReal
        ((α j / ∑ i, α i) * wfDirichletDensity (α + Pi.single j 1) x) ∂wfBaseMeasure K) =
      ∫⁻ x in s, (∑ j ∈ t, ENNReal.ofReal
        ((α j / ∑ i, α i) * wfDirichletDensity (α + Pi.single j 1) x)) ∂wfBaseMeasure K := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, ih, ← lintegral_add_left
        (((measurable_wfDirichletDensity _).const_mul _).ennreal_ofReal)]
      exact lintegral_congr fun x ↦ by rw [Finset.sum_insert ha]
  rw [hsum_lint]; refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hα j).le hsum_pos.le)
    (wfDirichletDensity_nonneg (hshift j) x), sum_wfDirichletDensity_shift_eq hα x]

end SimplexAndDirichlet

/-! ### Wright–Fisher diffusion generator, Moran CTMC, and generator duality -/

section GeneratorDuality

/-- Coordinate drift $b_i(x) = \frac{1}{2}(\alpha_i - (\sum_k \alpha_k) x_i)$ of the
$K$-dimensional Wright–Fisher diffusion. -/
def wfDrift {K : ℕ} (α : Fin K → ℝ) (x : Fin K → ℝ) (i : Fin K) : ℝ :=
  (1 / 2 : ℝ) * (α i - (∑ k, α k) * x i)
/-- Definitional equality for `wfDrift`. -/
lemma wfDrift_def {K : ℕ} (α : Fin K → ℝ) :
    wfDrift α = fun x i ↦ (1 / 2 : ℝ) * (α i - (∑ k, α k) * x i) := by rfl
/-- Pointwise evaluation of `wfDrift`. -/
@[simp, grind =] lemma wfDrift_apply {K : ℕ} (α : Fin K → ℝ) (x : Fin K → ℝ) (i : Fin K) :
    wfDrift α x i = (1 / 2 : ℝ) * (α i - (∑ k, α k) * x i) := by rfl

/-- Wright–Fisher covariance matrix $A_{ij}(x) = x_i(\delta_{ij} - x_j)$ on $\mathbb{R}^K$. -/
def wfCovMatrix {K : ℕ} (x : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ x i * ((if i = j then (1 : ℝ) else 0) - x j)
/-- Definitional equality for `wfCovMatrix`. -/
lemma wfCovMatrix_def {K : ℕ} (x : Fin K → ℝ) :
    wfCovMatrix x = Matrix.of fun i j ↦ x i * ((if i = j then (1 : ℝ) else 0) - x j) := by rfl
/-- Entrywise evaluation of `wfCovMatrix`. -/
@[simp, grind =] lemma wfCovMatrix_apply {K : ℕ} (x : Fin K → ℝ) (i j : Fin K) :
    wfCovMatrix x i j = x i * ((if i = j then (1 : ℝ) else 0) - x j) := by rfl

/-- Infinitesimal generator $\mathcal{A}$ of the $K$-dimensional Wright–Fisher diffusion with
mutation vector $\alpha$, expressed via `ProbabilityTheory.multivariateDiffusionGenerator`. -/
def wfGenerator {K : ℕ} (α : Fin K → ℝ) (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ProbabilityTheory.multivariateDiffusionGenerator (wfDrift α) wfCovMatrix
    (fun y ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y)) (EuclideanSpace.equiv (Fin K) ℝ x)
/-- Definitional equality for `wfGenerator`. -/
lemma wfGenerator_def {K : ℕ} (α : Fin K → ℝ) (f : EuclideanSpace ℝ (Fin K) → ℝ) :
    wfGenerator α f = fun x ↦
      ProbabilityTheory.multivariateDiffusionGenerator (wfDrift α) wfCovMatrix
        (fun y ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y))
        (EuclideanSpace.equiv (Fin K) ℝ x) := by rfl
/-- Pointwise evaluation of `wfGenerator`. -/
@[simp, grind =] lemma wfGenerator_apply {K : ℕ} (α : Fin K → ℝ)
    (f : EuclideanSpace ℝ (Fin K) → ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    wfGenerator α f x =
      ProbabilityTheory.multivariateDiffusionGenerator (wfDrift α) wfCovMatrix
        (fun y ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y))
        (EuclideanSpace.equiv (Fin K) ℝ x) := by rfl

/-- Scalar homogeneity of `wfGenerator`. -/
lemma wfGenerator_const_mul {K : ℕ} (α : Fin K → ℝ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin K) → ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    wfGenerator α (fun y ↦ c * f y) x = c * wfGenerator α f x := by
  rw [wfGenerator_apply, wfGenerator_apply]
  exact ProbabilityTheory.multivariateDiffusionGenerator_const_mul (wfDrift α) wfCovMatrix c _ _

/-- Finite-sum linearity of `wfGenerator` on $C^2$ observables. -/
lemma wfGenerator_finset_sum {K : ℕ} {ι : Type*} (α : Fin K → ℝ) (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin K) → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ 2 (fun y ↦ f a ((EuclideanSpace.equiv (Fin K) ℝ).symm y)))
    (x : EuclideanSpace ℝ (Fin K)) :
    wfGenerator α (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, wfGenerator α (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, wfGenerator_apply]
    rw [ProbabilityTheory.multivariateDiffusionGenerator_const, Pi.zero_apply]
  | @insert b s hb ih =>
    have hb2 := hf b (Finset.mem_insert_self b s)
    have hs2 : ContDiff ℝ 2 (fun y ↦ ∑ a ∈ s, f a ((EuclideanSpace.equiv (Fin K) ℝ).symm y)) :=
      ContDiff.sum fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    have hadd := ProbabilityTheory.multivariateDiffusionGenerator_add (wfDrift α) wfCovMatrix
      hb2 hs2 (EuclideanSpace.equiv (Fin K) ℝ x)
    simp only [Finset.sum_insert hb]
    rw [wfGenerator_apply]
    have hfun : (fun y ↦ f b ((EuclideanSpace.equiv (Fin K) ℝ).symm y) +
        ∑ a ∈ s, f a ((EuclideanSpace.equiv (Fin K) ℝ).symm y)) =
        (fun y ↦ f b ((EuclideanSpace.equiv (Fin K) ℝ).symm y)) +
          fun y ↦ ∑ a ∈ s, f a ((EuclideanSpace.equiv (Fin K) ℝ).symm y) := rfl
    rw [hfun, hadd, ← wfGenerator_apply (f := f b),
      ← wfGenerator_apply (f := fun z ↦ ∑ a ∈ s, f a z),
      ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)]

/-- Single-coordinate decrement `Function.update n i (n i - 1)` of a multi-index. -/
def wfDecr {K : ℕ} (n : MultiIndex K) (i : Fin K) : MultiIndex K := Function.update n i (n i - 1)
/-- Definitional equality for `wfDecr`. -/
lemma wfDecr_def {K : ℕ} (n : MultiIndex K) (i : Fin K) :
    wfDecr n i = Function.update n i (n i - 1) := by rfl
/-- Evaluation of `wfDecr` at the decremented coordinate. -/
@[simp, grind =] lemma wfDecr_self {K : ℕ} (n : MultiIndex K) (i : Fin K) :
    wfDecr n i i = n i - 1 := by simp [wfDecr]
/-- Evaluation of `wfDecr` away from the decremented coordinate. -/
@[simp, grind =] lemma wfDecr_of_ne {K : ℕ} (n : MultiIndex K) {i k : Fin K} (h : k ≠ i) :
    wfDecr n i k = n k := by simp [wfDecr, h]

private lemma euclideanSpace_equiv_apply {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace.equiv (Fin K) ℝ x = x.ofLp := by
  rw [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]

private lemma euclideanSpace_equiv_symm_apply {K : ℕ} (y : Fin K → ℝ) (k : Fin K) :
    ((EuclideanSpace.equiv (Fin K) ℝ).symm y) k = y k := by
  rw [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply]

private def wfMonom {K : ℕ} (n : MultiIndex K) (y : Fin K → ℝ) : ℝ := ∏ k, y k ^ n k

private lemma contDiff_wfMonom {K : ℕ} {m : WithTop ℕ∞} (n : MultiIndex K) :
    ContDiff ℝ m (wfMonom n) := by
  unfold wfMonom
  suffices ∀ s : Finset (Fin K), ContDiff ℝ m (fun y : Fin K → ℝ ↦ ∏ k ∈ s, y k ^ n k) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp_rw [Finset.prod_empty]; exact contDiff_const
  | @insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    exact ((contDiff_apply ℝ (fun _ : Fin K ↦ ℝ) k).pow (n k)).mul ih

private lemma deriv_pow_mul_const (m : ℕ) (r c : ℝ) :
    deriv (fun t : ℝ ↦ t ^ m * c) r = (m : ℝ) * r ^ (m - 1) * c := by
  rcases m with _ | m <;> simp [mul_assoc]

private lemma coordPartial_wfMonom {K : ℕ} (n : MultiIndex K) (i : Fin K) (y : Fin K → ℝ) :
    ProbabilityTheory.coordPartial i (wfMonom n) y =
      (n i : ℝ) * y i ^ (n i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ n k := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  have hfun : (fun t : ℝ ↦ wfMonom n (Function.update y i t)) =
      fun t : ℝ ↦ t ^ n i * ∏ k ∈ Finset.univ.erase i, y k ^ n k := by
    ext t; simp only [wfMonom]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [hfun, deriv_pow_mul_const]

private lemma mul_coordPartial_self_wfMonom {K : ℕ} (n : MultiIndex K) (i : Fin K)
    (y : Fin K → ℝ) :
    y i * ProbabilityTheory.coordPartial i (ProbabilityTheory.coordPartial i (wfMonom n)) y =
      (n i : ℝ) * ((n i : ℝ) - 1) *
        (y i ^ (n i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ n k) := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  have hfun : (fun t : ℝ ↦ ProbabilityTheory.coordPartial i (wfMonom n)
      (Function.update y i t)) = fun t : ℝ ↦
        t ^ (n i - 1) * ((n i : ℝ) * ∏ k ∈ Finset.univ.erase i, y k ^ n k) := by
    ext t; rw [coordPartial_wfMonom, Function.update_self]
    have hr : ∏ k ∈ Finset.univ.erase i, Function.update y i t k ^ n k =
        ∏ k ∈ Finset.univ.erase i, y k ^ n k :=
      Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [hr]; ring
  rw [hfun, deriv_pow_mul_const]
  rcases hni : n i with _ | _ | m; · simp
  · simp
  · push_cast; rw [pow_succ]; ring

private lemma mul_coordPartial_ne_wfMonom {K : ℕ} (n : MultiIndex K) {i j : Fin K}
    (hij : j ≠ i) (y : Fin K → ℝ) :
    y i * y j * ProbabilityTheory.coordPartial i
      (ProbabilityTheory.coordPartial j (wfMonom n)) y =
      (n i : ℝ) * (n j : ℝ) * wfMonom n y := by
  rw [ProbabilityTheory.coordPartial_eq_deriv_update]
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i⟩
  have hfun : (fun t : ℝ ↦ ProbabilityTheory.coordPartial j (wfMonom n)
      (Function.update y i t)) = fun t : ℝ ↦ t ^ n i *
        ((n j : ℝ) * y j ^ (n j - 1) * ∏ k ∈ (Finset.univ.erase j).erase i, y k ^ n k) := by
    ext t; rw [coordPartial_wfMonom, Function.update_of_ne hij,
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem, Function.update_self]
    have hr : ∏ k ∈ (Finset.univ.erase j).erase i, Function.update y i t k ^ n k =
        ∏ k ∈ (Finset.univ.erase j).erase i, y k ^ n k :=
      Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [hr]; ring
  rw [hfun, deriv_pow_mul_const]
  have hprod : wfMonom n y = y j ^ n j * (y i ^ n i *
      ∏ k ∈ (Finset.univ.erase j).erase i, y k ^ n k) := by
    simp only [wfMonom]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem]
  have hyi : (n i : ℝ) * (y i * y i ^ (n i - 1)) = (n i : ℝ) * y i ^ n i := by
    rcases n i with _ | m <;> simp [pow_succ']
  have hyj : (n j : ℝ) * (y j * y j ^ (n j - 1)) = (n j : ℝ) * y j ^ n j := by
    rcases n j with _ | m <;> simp [pow_succ']
  rw [hprod]
  calc y i * y j * ((n i : ℝ) * y i ^ (n i - 1) *
        ((n j : ℝ) * y j ^ (n j - 1) * ∏ k ∈ (Finset.univ.erase j).erase i, y k ^ n k))
      = ((n i : ℝ) * (y i * y i ^ (n i - 1))) * ((n j : ℝ) * (y j * y j ^ (n j - 1))) *
          ∏ k ∈ (Finset.univ.erase j).erase i, y k ^ n k := by ring
    _ = (n i : ℝ) * (n j : ℝ) * (y j ^ n j * (y i ^ n i *
          ∏ k ∈ (Finset.univ.erase j).erase i, y k ^ n k)) := by rw [hyi, hyj]; ring

/-- Action of `wfGenerator` on a pure monomial $\prod_k x_k^{n_k}$ in Kingman death-rate form. -/
theorem wfGenerator_monom_eq {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K)
    (x : EuclideanSpace ℝ (Fin K)) :
    wfGenerator α (fun z ↦ ∏ k, z k ^ n k) x =
      (1 / 2 : ℝ) * (∑ i : Fin K, (n i : ℝ) * (α i + (n i : ℝ) - 1) *
        (∏ k, x k ^ wfDecr n i k) -
        (multiIndexTotal n : ℝ) * ((∑ i, α i) + (multiIndexTotal n : ℝ) - 1) *
          ∏ k, x k ^ n k) := by
  set y : Fin K → ℝ := x.ofLp
  have hsub : ∀ i : Fin K, (n i : ℝ) * (y i ^ (n i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ n k) =
      (n i : ℝ) * wfMonom (wfDecr n i) y := fun i ↦ by
    rcases hni : n i with _ | m; · simp
    · congr 1; simp only [wfMonom]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), wfDecr_self, hni,
        Nat.add_sub_cancel]
      exact congrArg (y i ^ m * ·)
        (Finset.prod_congr rfl fun k hk ↦ by rw [wfDecr_of_ne n (Finset.ne_of_mem_erase hk)])
  have hy_mul : ∀ i : Fin K, y i * ProbabilityTheory.coordPartial i (wfMonom n) y =
      (n i : ℝ) * wfMonom n y := fun i ↦ by
    rw [coordPartial_wfMonom]
    rcases hni : n i with _ | m; · simp
    · simp only [wfMonom]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hni]
      simp [pow_succ']; ring
  have hcov : ∀ i : Fin K, (∑ j : Fin K, wfCovMatrix y i j *
      ProbabilityTheory.coordPartial i (ProbabilityTheory.coordPartial j (wfMonom n)) y) =
      (n i : ℝ) * ((n i : ℝ) - 1) * wfMonom (wfDecr n i) y -
        (n i : ℝ) * (multiIndexTotal n - 1 : ℝ) * wfMonom n y := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : wfCovMatrix y i i *
        ProbabilityTheory.coordPartial i (ProbabilityTheory.coordPartial i (wfMonom n)) y =
        (n i : ℝ) * ((n i : ℝ) - 1) * wfMonom (wfDecr n i) y -
          (n i : ℝ) * ((n i : ℝ) - 1) * wfMonom n y := by
      simp only [wfCovMatrix_apply, ↓reduceIte]
      have h1 := mul_coordPartial_self_wfMonom n i y
      have h3 : y i * ((n i : ℝ) * (y i ^ (n i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ n k)) =
          (n i : ℝ) * wfMonom n y := by simpa [coordPartial_wfMonom, mul_assoc] using hy_mul i
      calc y i * (1 - y i) *
            ProbabilityTheory.coordPartial i (ProbabilityTheory.coordPartial i (wfMonom n)) y
          = (1 - y i) * ((n i : ℝ) * ((n i : ℝ) - 1) *
              (y i ^ (n i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ n k)) := by
              rw [← h1]; ring
        _ = ((n i : ℝ) - 1) * ((n i : ℝ) * (y i ^ (n i - 1) *
              ∏ k ∈ Finset.univ.erase i, y k ^ n k)) -
              ((n i : ℝ) - 1) * (y i * ((n i : ℝ) * (y i ^ (n i - 1) *
                ∏ k ∈ Finset.univ.erase i, y k ^ n k))) := by ring
        _ = (n i : ℝ) * ((n i : ℝ) - 1) * wfMonom (wfDecr n i) y -
              (n i : ℝ) * ((n i : ℝ) - 1) * wfMonom n y := by rw [h3, hsub i]; ring
    have hoff : ∑ j ∈ Finset.univ.erase i, wfCovMatrix y i j *
        ProbabilityTheory.coordPartial i (ProbabilityTheory.coordPartial j (wfMonom n)) y =
        -∑ j ∈ Finset.univ.erase i, (n i : ℝ) * (n j : ℝ) * wfMonom n y := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      rw [wfCovMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij]
      calc y i * (0 - y j) *
            ProbabilityTheory.coordPartial i (ProbabilityTheory.coordPartial j (wfMonom n)) y
          = -(y i * y j * ProbabilityTheory.coordPartial i
              (ProbabilityTheory.coordPartial j (wfMonom n)) y) := by ring
        _ = -((n i : ℝ) * (n j : ℝ) * wfMonom n y) := by rw [mul_coordPartial_ne_wfMonom n hij y]
    have htot : (multiIndexTotal n : ℝ) = (n i : ℝ) + ∑ j ∈ Finset.univ.erase i, (n j : ℝ) := by
      rw [multiIndexTotal_apply, Nat.cast_sum,
        ← Finset.add_sum_erase Finset.univ (fun k ↦ (n k : ℝ)) (Finset.mem_univ i)]
    rw [hdiag, hoff, htot, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hdrift : (∑ i : Fin K, wfDrift α y i * ProbabilityTheory.coordPartial i (wfMonom n) y) =
      (1 / 2 : ℝ) * (∑ i : Fin K, α i * (n i : ℝ) * wfMonom (wfDecr n i) y -
        (multiIndexTotal n : ℝ) * (∑ k, α k) * wfMonom n y) := by
    have hterm : ∀ i : Fin K, wfDrift α y i * ProbabilityTheory.coordPartial i (wfMonom n) y =
        (1 / 2 : ℝ) * (α i * (n i : ℝ) * wfMonom (wfDecr n i) y -
          (n i : ℝ) * (∑ k, α k) * wfMonom n y) := fun i ↦ by
      rw [wfDrift_apply]
      have h1 : ProbabilityTheory.coordPartial i (wfMonom n) y =
          (n i : ℝ) * wfMonom (wfDecr n i) y := by
        rw [coordPartial_wfMonom, mul_assoc, hsub i]
      calc (1 / 2 : ℝ) * (α i - (∑ k, α k) * y i) *
            ProbabilityTheory.coordPartial i (wfMonom n) y
          = (1 / 2 : ℝ) * (α i * ProbabilityTheory.coordPartial i (wfMonom n) y -
              (∑ k, α k) * (y i * ProbabilityTheory.coordPartial i (wfMonom n) y)) := by ring
        _ = (1 / 2 : ℝ) * (α i * (n i : ℝ) * wfMonom (wfDecr n i) y -
              (n i : ℝ) * (∑ k, α k) * wfMonom n y) := by rw [hy_mul i, h1]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have htot : ∑ i : Fin K, (n i : ℝ) * (∑ k, α k) * wfMonom n y =
        (multiIndexTotal n : ℝ) * (∑ k, α k) * wfMonom n y := by
      simp_rw [mul_assoc, ← Finset.sum_mul, multiIndexTotal_apply, Nat.cast_sum]
    rw [htot]
  have hy_eq : EuclideanSpace.equiv (Fin K) ℝ x = y := euclideanSpace_equiv_apply x
  have hmon_fun : (fun z : Fin K → ℝ ↦ ∏ k, ((EuclideanSpace.equiv (Fin K) ℝ).symm z) k ^ n k) =
      wfMonom n := by ext z; simp only [wfMonom, euclideanSpace_equiv_symm_apply]
  have hrhs : (1 / 2 : ℝ) * (∑ i : Fin K, (n i : ℝ) * (α i + (n i : ℝ) - 1) *
        (∏ k, x k ^ wfDecr n i k) -
        (multiIndexTotal n : ℝ) * ((∑ i, α i) + (multiIndexTotal n : ℝ) - 1) * ∏ k, x k ^ n k) =
      (1 / 2 : ℝ) * (∑ i : Fin K, (n i : ℝ) * (α i + (n i : ℝ) - 1) * wfMonom (wfDecr n i) y -
        (multiIndexTotal n : ℝ) * ((∑ i, α i) + (multiIndexTotal n : ℝ) - 1) * wfMonom n y) := rfl
  rw [wfGenerator_apply, hy_eq, hmon_fun, hrhs,
    ProbabilityTheory.multivariateDiffusionGenerator_apply, hdrift]
  simp_rw [hcov, Finset.sum_sub_distrib]
  have htot2 : ∑ i : Fin K, (n i : ℝ) * ((multiIndexTotal n : ℝ) - 1) * wfMonom n y =
      (multiIndexTotal n : ℝ) * ((multiIndexTotal n : ℝ) - 1) * wfMonom n y := by
    simp_rw [mul_assoc, ← Finset.sum_mul, multiIndexTotal_apply, Nat.cast_sum]
  have hsum1 : (∑ i : Fin K, α i * (n i : ℝ) * wfMonom (wfDecr n i) y) =
      (∑ i : Fin K, (n i : ℝ) * (α i + (n i : ℝ) - 1) * wfMonom (wfDecr n i) y) -
        ∑ i : Fin K, (n i : ℝ) * ((n i : ℝ) - 1) * wfMonom (wfDecr n i) y := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [htot2, hsum1]; ring

/-- Normalized monomial duality function
$h(x, \mathbf{n}) = \frac{\Gamma(\theta + |\mathbf{n}|)}{\Gamma(\theta)}
\prod_{i=1}^K \frac{\Gamma(\alpha_i)}{\Gamma(\alpha_i + n_i)} x_i^{n_i}$
for the Wright–Fisher diffusion and Moran model. -/
def wfDualityFun {K : ℕ} (α : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K))
    (n : MultiIndex K) : ℝ :=
  (Real.Gamma ((∑ i, α i) + multiIndexTotal n) / Real.Gamma (∑ i, α i)) *
    ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + n i)) * x i ^ n i
/-- Definitional equality for `wfDualityFun`. -/
lemma wfDualityFun_def {K : ℕ} (α : Fin K → ℝ) :
    wfDualityFun α = fun x n ↦
      (Real.Gamma ((∑ i, α i) + multiIndexTotal n) / Real.Gamma (∑ i, α i)) *
        ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + n i)) * x i ^ n i := by rfl
/-- Pointwise evaluation of `wfDualityFun`. -/
@[simp, grind =] lemma wfDualityFun_apply {K : ℕ} (α : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (n : MultiIndex K) :
    wfDualityFun α x n =
      (Real.Gamma ((∑ i, α i) + multiIndexTotal n) / Real.Gamma (∑ i, α i)) *
        ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + n i)) * x i ^ n i := by rfl

private def wfDualityConst {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K) : ℝ :=
  (Real.Gamma ((∑ i, α i) + multiIndexTotal n) / Real.Gamma (∑ i, α i)) *
    ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + n i))

private lemma wfDualityFun_eq_const_mul_monom {K : ℕ} (α : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (n : MultiIndex K) :
    wfDualityFun α x n = wfDualityConst α n * ∏ i, x i ^ n i := by
  rw [wfDualityFun_apply, wfDualityConst, Finset.prod_mul_distrib, mul_assoc]

private lemma wfDualityConst_pos {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (n : MultiIndex K) : 0 < wfDualityConst α n := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  have h1 := Real.Gamma_pos_of_pos
    (add_pos_of_pos_of_nonneg hsum (Nat.cast_nonneg (multiIndexTotal n)))
  have h2 := Real.Gamma_pos_of_pos hsum
  have h3 : 0 < ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + n i)) :=
    Finset.prod_pos fun i _ ↦ div_pos (Real.Gamma_pos_of_pos (hα i))
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg (n i))))
  exact mul_pos (div_pos h1 h2) h3

/-- At the origin multi-index, `wfDualityFun` equals `1`. -/
lemma wfDualityFun_origin {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (x : EuclideanSpace ℝ (Fin K)) :
    wfDualityFun α x (multiIndexOrigin K) = 1 := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  rw [wfDualityFun_apply, multiIndexTotal_origin, Nat.cast_zero, add_zero,
    div_self (Real.Gamma_pos_of_pos hsum).ne', one_mul]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [multiIndexOrigin_apply, Nat.cast_zero, add_zero, pow_zero, mul_one,
    div_self (Real.Gamma_pos_of_pos (hα i)).ne']

/-- Nonnegativity of `wfDualityFun` on `wfSimplex`. -/
lemma wfDualityFun_nonneg {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) (n : MultiIndex K) :
    0 ≤ wfDualityFun α x n := by
  rw [wfDualityFun_eq_const_mul_monom]
  exact mul_nonneg (wfDualityConst_pos hα n).le
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx.1 i) _)

/-- Uniform upper bound on `wfDualityFun` over `wfSimplex`. -/
lemma wfDualityFun_le {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) (n : MultiIndex K) :
    wfDualityFun α x n ≤
      (Real.Gamma ((∑ i, α i) + multiIndexTotal n) / Real.Gamma (∑ i, α i)) *
        ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + n i)) := by
  rw [wfDualityFun_eq_const_mul_monom]
  have hpow : (∏ i, x i ^ n i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hx.1 i) _)
      fun i _ ↦ pow_le_one₀ (hx.1 i) (wfSimplex_coord_le_one hx i)
  exact (mul_le_mul_of_nonneg_left hpow (wfDualityConst_pos hα n).le).trans
    (by simp [wfDualityConst])

/-- Measurability of `x ↦ wfDualityFun α x n`. -/
@[fun_prop]
lemma measurable_wfDualityFun {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K) :
    Measurable (fun x ↦ wfDualityFun α x n) := by
  simp_rw [wfDualityFun_eq_const_mul_monom]
  exact measurable_const.mul
    (Finset.measurable_prod _ fun i _ ↦ (continuous_coord_fin i).measurable.pow_const _)

/-- Multiplying `wfDualityFun α x n` by the prior `wfDirichletDensity α x` yields the posterior
Dirichlet density `wfDirichletDensity (fun i ↦ α i + n i) x` everywhere on $\mathbb{R}^K$. -/
theorem wfDualityFun_mul_prior_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (n : MultiIndex K) (x : EuclideanSpace ℝ (Fin K)) :
    wfDualityFun α x n * wfDirichletDensity α x =
      wfDirichletDensity (fun i ↦ α i + n i) x := by
  by_cases hx : x ∈ wfOpenSimplex K
  · rw [wfDualityFun_eq_const_mul_monom, wfDirichletDensity_of_mem_openSimplex _ hx,
      wfDirichletDensity_of_mem_openSimplex _ hx]
    have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
    have htot : (∑ i, (α i + (n i : ℝ))) = (∑ i, α i) + multiIndexTotal n := by
      rw [Finset.sum_add_distrib, multiIndexTotal_apply, Nat.cast_sum]
    have hpow : (∏ i, x i ^ n i) * (∏ i, x i ^ (α i - 1)) =
        ∏ i, x i ^ (α i + (n i : ℝ) - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast (x i) (n i), ← Real.rpow_add (hx.1 i)]
      congr 1; ring
    have hΓ_ne : Real.Gamma (∑ i, α i) ≠ 0 := (Real.Gamma_pos_of_pos hsum).ne'
    have hΓ_prod_ne : (∏ i, Real.Gamma (α i)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)).ne'
    have hΓ_shift_ne : (∏ i, Real.Gamma (α i + n i)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos
        (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).ne'
    simp only [wfDualityConst, Finset.prod_div_distrib, htot]
    calc ((Real.Gamma ((∑ i, α i) + multiIndexTotal n) / Real.Gamma (∑ i, α i)) *
            ((∏ i, Real.Gamma (α i)) / ∏ i, Real.Gamma (α i + n i)) * ∏ i, x i ^ n i) *
            ((Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) * ∏ i, x i ^ (α i - 1))
        = ((Real.Gamma ((∑ i, α i) + multiIndexTotal n) / Real.Gamma (∑ i, α i)) *
            ((∏ i, Real.Gamma (α i)) / ∏ i, Real.Gamma (α i + n i)) *
            (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i))) *
            ((∏ i, x i ^ n i) * ∏ i, x i ^ (α i - 1)) := by ring
      _ = (Real.Gamma ((∑ i, α i) + multiIndexTotal n) / ∏ i, Real.Gamma (α i + n i)) *
            ∏ i, x i ^ (α i + (n i : ℝ) - 1) := by
          rw [hpow]; congr 1; field_simp
  · rw [wfDirichletDensity_of_notMem_openSimplex _ hx,
      wfDirichletDensity_of_notMem_openSimplex _ hx, mul_zero]

/-- Elementary Moran replacement transition removing one type-$i$ individual and adding one
type-$j$ individual (`n - e_i + e_j` when `1 ≤ n i` and `i ≠ j`). -/
def moranStep {K : ℕ} (n : MultiIndex K) (i j : Fin K) : MultiIndex K :=
  Function.update (Function.update n i (n i - 1)) j ((Function.update n i (n i - 1)) j + 1)
/-- Definitional equality for `moranStep`. -/
lemma moranStep_def {K : ℕ} (n : MultiIndex K) (i j : Fin K) :
    moranStep n i j =
      Function.update (Function.update n i (n i - 1)) j
        ((Function.update n i (n i - 1)) j + 1) := by rfl
/-- Coordinatewise evaluation of `moranStep`. -/
@[simp, grind =] lemma moranStep_apply {K : ℕ} (n : MultiIndex K) (i j k : Fin K) :
    moranStep n i j k =
      Function.update (Function.update n i (n i - 1)) j
        ((Function.update n i (n i - 1)) j + 1) k := by rfl

/-- Total population size is conserved by `moranStep` whenever `1 ≤ n i`. -/
lemma multiIndexTotal_moranStep {K : ℕ} {n : MultiIndex K} {i : Fin K} (hi : 1 ≤ n i)
    (j : Fin K) : multiIndexTotal (moranStep n i j) = multiIndexTotal n := by
  rw [multiIndexTotal_apply, multiIndexTotal_apply]
  rcases eq_or_ne j i with rfl | hij
  · have hsame : moranStep n j j = n := by
      ext k; rcases eq_or_ne k j with rfl | hkj
      · simp [moranStep_apply]; omega
      · simp [moranStep_apply, hkj]
    rw [hsame]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i⟩),
      ← Finset.add_sum_erase Finset.univ n (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) n
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i⟩)]
    have hj : moranStep n i j j = n j + 1 := by simp [moranStep_apply, hij]
    have hi' : moranStep n i j i = n i - 1 := by simp [moranStep_apply, hij.symm]
    have hr : ∑ k ∈ (Finset.univ.erase j).erase i, moranStep n i j k =
        ∑ k ∈ (Finset.univ.erase j).erase i, n k :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [moranStep_apply, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1,
          (Finset.mem_erase.mp hk).1]
    rw [hj, hi', hr]; omega

/-- Infinitesimal jump generator $\mathcal{B}$ of the $K$-type Moran model with mutation vector
$\alpha$: from $\mathbf{n}$, an individual of type $i$ is replaced by one of type $j \neq i$ at
rate $\frac{1}{2} n_i (\alpha_j + n_j)$. -/
def moranGenerator {K : ℕ} (α : Fin K → ℝ) (g : MultiIndex K → ℝ) (n : MultiIndex K) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
    (n i : ℝ) * (α j + n j) * (g (moranStep n i j) - g n)
/-- Definitional equality for `moranGenerator`. -/
lemma moranGenerator_def {K : ℕ} (α : Fin K → ℝ) (g : MultiIndex K → ℝ) :
    moranGenerator α g = fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      (n i : ℝ) * (α j + n j) * (g (moranStep n i j) - g n) := by rfl
/-- Pointwise evaluation of `moranGenerator`. -/
@[simp, grind =] lemma moranGenerator_apply {K : ℕ} (α : Fin K → ℝ)
    (g : MultiIndex K → ℝ) (n : MultiIndex K) :
    moranGenerator α g n = (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      (n i : ℝ) * (α j + n j) * (g (moranStep n i j) - g n) := by rfl

/-- Finite population-size slice $\mathcal{M}_N = \{\mathbf{n} \in \mathbb{Z}_+^K : |\mathbf{n}|
= N\}$ invariant under the Moran model. -/
abbrev MoranSlice (K N : ℕ) : Type := {n : MultiIndex K // multiIndexTotal n = N}

/-- Finite-type instance on `MoranSlice K N` via `Finset.piAntidiag`. -/
instance instFintypeMoranSlice (K N : ℕ) : Fintype (MoranSlice K N) :=
  @Fintype.ofEquiv _ _
    (Finset.fintypeCoeSort (Finset.piAntidiag (Finset.univ : Finset (Fin K)) N))
    (Equiv.subtypeEquivRight fun m ↦ by simp [Finset.mem_piAntidiag, multiIndexTotal_apply])

/-- Jump rate kernel of the Moran model restricted to the finite slice `MoranSlice K N`. -/
def moranSliceRate {K : ℕ} (α : Fin K → ℝ) (N : ℕ) (m n : MoranSlice K N) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
    if moranStep m.1 i j = n.1 then (m.1 i : ℝ) * (α j + m.1 j) else 0
/-- Definitional equality for `moranSliceRate`. -/
lemma moranSliceRate_def {K : ℕ} (α : Fin K → ℝ) (N : ℕ) :
    moranSliceRate α N = fun m n ↦ (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      if moranStep m.1 i j = n.1 then (m.1 i : ℝ) * (α j + m.1 j) else 0 := by rfl
/-- Pointwise evaluation of `moranSliceRate`. -/
@[simp, grind =] lemma moranSliceRate_apply {K : ℕ} (α : Fin K → ℝ) (N : ℕ)
    (m n : MoranSlice K N) :
    moranSliceRate α N m n = (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      if moranStep m.1 i j = n.1 then (m.1 i : ℝ) * (α j + m.1 j) else 0 := by rfl

/-- Nonnegativity of off-diagonal jump rates of `moranSliceRate` for positive parameters. -/
lemma hasNonnegOffDiag_moranSliceRate {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) (N : ℕ) :
    ProbabilityTheory.HasNonnegOffDiag (moranSliceRate α N) := by
  refine ProbabilityTheory.hasNonnegOffDiag_of_nonneg fun m n ↦ ?_
  rw [moranSliceRate_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hα j).le (Nat.cast_nonneg _))
  · exact le_rfl

/-- `ProbabilityTheory.jumpGenerator` of `moranSliceRate` agrees with `moranGenerator` on every
slice state. -/
theorem jumpGenerator_moranSliceRate_eq {K : ℕ} (α : Fin K → ℝ) (N : ℕ)
    (g : MultiIndex K → ℝ) (m : MoranSlice K N) :
    ProbabilityTheory.jumpGenerator (moranSliceRate α N) (fun u ↦ g u.1) m =
      moranGenerator α g m.1 := by
  rw [ProbabilityTheory.jumpGenerator_apply, moranGenerator_apply]
  have hlhs : (∑ y : MoranSlice K N, moranSliceRate α N m y * (g y.1 - g m.1)) =
      (1 / 2 : ℝ) * ∑ y : MoranSlice K N,
        (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
          if moranStep m.1 i j = y.1 then (m.1 i : ℝ) * (α j + m.1 j) else 0) *
        (g y.1 - g m.1) := by simp_rw [moranSliceRate_apply, mul_assoc, ← Finset.mul_sum]
  rw [hlhs]; congr 1
  simp_rw [Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rcases Nat.eq_zero_or_pos (m.1 i) with hi0 | hipos
  · simp [hi0]
  · let n₀ : MoranSlice K N := ⟨moranStep m.1 i j, (multiIndexTotal_moranStep hipos j).trans m.2⟩
    rw [Finset.sum_eq_single n₀]
    · simp [n₀]
    · intro u _ hu; rw [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hu, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ n₀) hmem

/-- Transition probabilities $p_{\mathbf{m}, \mathbf{n}}(t)$ of the $K$-type Moran CTMC, defined
via `ProbabilityTheory.jumpSemigroup` on the conserved slice $|\mathbf{n}| = |\mathbf{m}|$ and
`0` across distinct slices. -/
def moranTransitionProb {K : ℕ} (α : Fin K → ℝ) (t : ℝ) (m n : MultiIndex K) : ℝ :=
  if multiIndexTotal m = multiIndexTotal n then
    ProbabilityTheory.jumpSemigroup (moranSliceRate α (multiIndexTotal m)) t
      (fun u ↦ if u.1 = n then 1 else 0) ⟨m, rfl⟩ else 0
/-- Definitional equality for `moranTransitionProb`. -/
lemma moranTransitionProb_def {K : ℕ} (α : Fin K → ℝ) (t : ℝ) :
    moranTransitionProb α t = fun m n ↦ if multiIndexTotal m = multiIndexTotal n then
      ProbabilityTheory.jumpSemigroup (moranSliceRate α (multiIndexTotal m)) t
        (fun u ↦ if u.1 = n then 1 else 0) ⟨m, rfl⟩ else 0 := by rfl
/-- Pointwise evaluation of `moranTransitionProb`. -/
@[simp, grind =] lemma moranTransitionProb_apply {K : ℕ} (α : Fin K → ℝ) (t : ℝ)
    (m n : MultiIndex K) :
    moranTransitionProb α t m n = if multiIndexTotal m = multiIndexTotal n then
      ProbabilityTheory.jumpSemigroup (moranSliceRate α (multiIndexTotal m)) t
        (fun u ↦ if u.1 = n then 1 else 0) ⟨m, rfl⟩ else 0 := by rfl

/-- `moranTransitionProb` vanishes whenever total multiplicities differ. -/
lemma moranTransitionProb_eq_zero_of_total_ne {K : ℕ} (α : Fin K → ℝ) (t : ℝ)
    {m n : MultiIndex K} (hne : multiIndexTotal m ≠ multiIndexTotal n) :
    moranTransitionProb α t m n = 0 := by
  rw [moranTransitionProb_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Nonnegativity of `moranTransitionProb` for `t ≥ 0` and positive mutation rates. -/
lemma moranTransitionProb_nonneg {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {t : ℝ} (ht : 0 ≤ t) (m n : MultiIndex K) :
    0 ≤ moranTransitionProb α t m n := by
  rw [moranTransitionProb_apply]; split_ifs with h
  · exact ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_moranSliceRate hα _) ht
      (fun u ↦ by split_ifs <;> norm_num) ⟨m, rfl⟩
  · exact le_rfl

/-- Summability of `n ↦ moranTransitionProb α t m n * g n` for every observable `g`. -/
lemma summable_moranTransitionProb_mul {K : ℕ} (α : Fin K → ℝ) (t : ℝ) (m : MultiIndex K)
    (g : MultiIndex K → ℝ) : Summable (fun n ↦ moranTransitionProb α t m n * g n) := by
  refine summable_of_ne_finset_zero (s := Finset.piAntidiag Finset.univ (multiIndexTotal m))
    fun n hn ↦ ?_
  have hne : multiIndexTotal m ≠ multiIndexTotal n := fun heq ↦ hn (Finset.mem_piAntidiag.mpr
    ⟨by simpa [multiIndexTotal_apply] using heq.symm, fun _ _ ↦ Finset.mem_univ _⟩)
  rw [moranTransitionProb_eq_zero_of_total_ne α t hne, zero_mul]

/-- Summability of `moranTransitionProb α t m`. -/
lemma summable_moranTransitionProb {K : ℕ} (α : Fin K → ℝ) (t : ℝ) (m : MultiIndex K) :
    Summable (fun n ↦ moranTransitionProb α t m n) := by
  simpa using summable_moranTransitionProb_mul α t m (fun _ ↦ 1)

/-- Expectation under `moranTransitionProb` coincides with `ProbabilityTheory.jumpSemigroup` on
`MoranSlice K (multiIndexTotal m)`. -/
theorem tsum_moranTransitionProb_mul {K : ℕ} (α : Fin K → ℝ) (t : ℝ) (m : MultiIndex K)
    (g : MultiIndex K → ℝ) :
    (∑' n, moranTransitionProb α t m n * g n) =
      ProbabilityTheory.jumpSemigroup (moranSliceRate α (multiIndexTotal m)) t
        (fun u ↦ g u.1) ⟨m, rfl⟩ := by
  set N := multiIndexTotal m
  rw [tsum_eq_sum (s := Finset.piAntidiag Finset.univ N) fun n hn ↦ by
    have hne : N ≠ multiIndexTotal n := fun heq ↦ hn (Finset.mem_piAntidiag.mpr
      ⟨by simpa [multiIndexTotal_apply] using heq.symm, fun _ _ ↦ Finset.mem_univ _⟩)
    rw [moranTransitionProb_eq_zero_of_total_ne α t hne, zero_mul]]
  have hbij : (∑ n ∈ Finset.piAntidiag Finset.univ N, moranTransitionProb α t m n * g n) =
      ∑ v : MoranSlice K N, moranTransitionProb α t m v.1 * g v.1 :=
    (Finset.sum_bij (fun (v : MoranSlice K N) _ ↦ v.1)
      (fun v _ ↦ Finset.mem_piAntidiag.mpr
        ⟨by simpa [multiIndexTotal_apply] using v.2, fun _ _ ↦ Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun n hn ↦ ⟨⟨n, by simpa [multiIndexTotal_apply] using (Finset.mem_piAntidiag.mp hn).1⟩,
        Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl).symm
  rw [hbij]
  have hdecomp : (fun u : MoranSlice K N ↦ g u.1) = ∑ v : MoranSlice K N,
      g v.1 • (fun u : MoranSlice K N ↦ if u.1 = v.1 then (1 : ℝ) else 0) := by
    ext u; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; rw [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hvu, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ u) hmem
  conv_rhs => rw [hdecomp]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, Pi.smul_apply, smul_eq_mul, moranTransitionProb_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd v.2.symm h, mul_comm]

/-- Unit total probability mass of `moranTransitionProb`. -/
theorem tsum_moranTransitionProb_eq_one {K : ℕ} (α : Fin K → ℝ) (t : ℝ) (m : MultiIndex K) :
    (∑' n, moranTransitionProb α t m n) = 1 := by
  simpa [ProbabilityTheory.jumpSemigroup_const] using
    tsum_moranTransitionProb_mul α t m (fun _ ↦ 1)

/-- Continuity of the Moran semigroup expectation in time. -/
theorem continuous_moranSemigroup {K : ℕ} (α : Fin K → ℝ) (m : MultiIndex K)
    (g : MultiIndex K → ℝ) :
    Continuous (fun t ↦ ∑' n, moranTransitionProb α t m n * g n) := by
  simp_rw [tsum_moranTransitionProb_mul]
  exact ProbabilityTheory.continuous_jumpSemigroup_eval _ _ _

/-- Forward-form Kolmogorov time derivative of the Moran semigroup expectation. -/
theorem hasDerivAt_moranSemigroup {K : ℕ} (α : Fin K → ℝ) (m : MultiIndex K)
    (g : MultiIndex K → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∑' n, moranTransitionProb α t m n * g n)
      (moranGenerator α (fun k ↦ ∑' n, moranTransitionProb α t₀ k n * g n) m) t₀ := by
  have hfun : (fun t ↦ ∑' n, moranTransitionProb α t m n * g n) =
      fun t ↦ ProbabilityTheory.jumpSemigroup (moranSliceRate α (multiIndexTotal m)) t
        (fun u ↦ g u.1) ⟨m, rfl⟩ := funext fun t ↦ tsum_moranTransitionProb_mul α t m g
  rw [hfun]
  have hd := ProbabilityTheory.hasDerivAt_jumpSemigroup
    (moranSliceRate α (multiIndexTotal m)) (fun u ↦ g u.1) ⟨m, rfl⟩ t₀
  have hcast : ∀ (N : ℕ) (k : MultiIndex K) (hk : multiIndexTotal k = N),
      ProbabilityTheory.jumpSemigroup (moranSliceRate α (multiIndexTotal k)) t₀
        (fun v ↦ g v.1) ⟨k, rfl⟩ =
      ProbabilityTheory.jumpSemigroup (moranSliceRate α N) t₀
        (fun v ↦ g v.1) ⟨k, hk⟩ := by rintro _ k rfl; rfl
  have hG : (fun u : MoranSlice K (multiIndexTotal m) ↦
      ∑' n, moranTransitionProb α t₀ u.1 n * g n) =
      ProbabilityTheory.jumpSemigroup (moranSliceRate α (multiIndexTotal m)) t₀
        (fun u ↦ g u.1) := by
    ext ⟨k, hk⟩; rw [tsum_moranTransitionProb_mul, hcast (multiIndexTotal m) k hk]
  have hgen := jumpGenerator_moranSliceRate_eq α (multiIndexTotal m)
    (fun k ↦ ∑' n, moranTransitionProb α t₀ k n * g n) ⟨m, rfl⟩
  rw [hG] at hgen; rwa [hgen] at hd

/-- Backward-form Kolmogorov time derivative of the Moran semigroup expectation. -/
theorem hasDerivAt_moranSemigroup_backward {K : ℕ} (α : Fin K → ℝ) (m : MultiIndex K)
    (g : MultiIndex K → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∑' n, moranTransitionProb α t m n * g n)
      (∑' n, moranTransitionProb α t₀ m n * moranGenerator α g n) t₀ := by
  simp_rw [tsum_moranTransitionProb_mul]
  have hd := ProbabilityTheory.hasDerivAt_jumpSemigroup_backward
    (moranSliceRate α (multiIndexTotal m)) (fun u ↦ g u.1) ⟨m, rfl⟩ t₀
  have hgen : (fun u : MoranSlice K (multiIndexTotal m) ↦ moranGenerator α g u.1) =
      ProbabilityTheory.jumpGenerator (moranSliceRate α (multiIndexTotal m)) (fun u ↦ g u.1) := by
    ext u; exact (jumpGenerator_moranSliceRate_eq α (multiIndexTotal m) g u).symm
  rwa [← hgen] at hd

private lemma prod_eq_mul_mul_erase_two {K : ℕ} {M : Type*} [CommMonoid M] (f : Fin K → M)
    {i j : Fin K} (hij : j ≠ i) :
    ∏ k, f k = f j * (f i * ∏ k ∈ (Finset.univ.erase j).erase i, f k) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i⟩)]

/-- **Exact Wright–Fisher / Moran generator duality**: for positive mutation rates $\alpha$ and
any coordinate vector $x$ with $\sum_{i=1}^K x_i = 1$,
$(\mathcal{A} h(\cdot, \mathbf{n}))(x) = (\mathcal{B} h(x, \cdot))(\mathbf{n})$. -/
theorem wf_generator_duality {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    (n : MultiIndex K) {x : EuclideanSpace ℝ (Fin K)} (hx : ∑ i, x i = 1) :
    wfGenerator α (fun y ↦ wfDualityFun α y n) x =
      moranGenerator α (fun m ↦ wfDualityFun α x m) n := by
  simp_rw [wfDualityFun_eq_const_mul_monom]
  rw [wfGenerator_const_mul, wfGenerator_monom_eq]
  have hstep_monom : ∀ i : Fin K,
      (n i : ℝ) * (α i + (n i : ℝ) - 1) * (∏ k, x k ^ wfDecr n i k) =
      (n i : ℝ) * (α i + (n i : ℝ) - 1) * (∏ k, x k ^ n k) +
        ∑ j ∈ Finset.univ.erase i,
          (n i : ℝ) * (α i + (n i : ℝ) - 1) * ∏ k, x k ^ moranStep n i j k := fun i ↦ by
    rcases Nat.eq_zero_or_pos (n i) with hi0 | hipos
    · simp [hi0]
    · set c := (n i : ℝ) * (α i + (n i : ℝ) - 1)
      have hx_erase : x i + ∑ j ∈ Finset.univ.erase i, x j = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ i), hx]
      have hsplit_lhs : c * (∏ k, x k ^ wfDecr n i k) =
          c * (x i * ∏ k, x k ^ wfDecr n i k) +
            ∑ j ∈ Finset.univ.erase i, c * (x j * ∏ k, x k ^ wfDecr n i k) := by
        calc c * (∏ k, x k ^ wfDecr n i k)
            = c * ((x i + ∑ j ∈ Finset.univ.erase i, x j) * ∏ k, x k ^ wfDecr n i k) := by
                rw [hx_erase, one_mul]
          _ = c * (x i * ∏ k, x k ^ wfDecr n i k) +
                c * ((∑ j ∈ Finset.univ.erase i, x j) * ∏ k, x k ^ wfDecr n i k) := by ring
          _ = _ := by rw [Finset.sum_mul, Finset.mul_sum]
      rw [hsplit_lhs]; congr 1
      · congr 1
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ x k ^ n k) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ x k ^ wfDecr n i k) (Finset.mem_univ i),
          wfDecr_self]
        have hr : ∏ k ∈ Finset.univ.erase i, x k ^ wfDecr n i k =
            ∏ k ∈ Finset.univ.erase i, x k ^ n k :=
          Finset.prod_congr rfl fun k hk ↦ by rw [wfDecr_of_ne n (Finset.ne_of_mem_erase hk)]
        rw [hr]
        rcases hni : n i with _ | m; · omega
        · simp [pow_succ']; ring
      · refine Finset.sum_congr rfl fun j hj ↦ congrArg (c * ·) ?_
        have hij : j ≠ i := Finset.ne_of_mem_erase hj
        rw [prod_eq_mul_mul_erase_two (fun k ↦ x k ^ wfDecr n i k) hij,
          prod_eq_mul_mul_erase_two (fun k ↦ x k ^ moranStep n i j k) hij]
        have hj1 : moranStep n i j j = n j + 1 := by simp [moranStep_apply, hij]
        have hi1 : moranStep n i j i = n i - 1 := by simp [moranStep_apply, hij.symm]
        have hr : ∏ k ∈ (Finset.univ.erase j).erase i, x k ^ moranStep n i j k =
            ∏ k ∈ (Finset.univ.erase j).erase i, x k ^ wfDecr n i k :=
          Finset.prod_congr rfl fun k hk ↦ by
            simp [moranStep_apply, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1,
              (Finset.mem_erase.mp hk).1]
        rw [hj1, hi1, wfDecr_of_ne n hij, wfDecr_self, hr, pow_succ']; ring
  have hdiag_cancel : (∑ i : Fin K, (n i : ℝ) * (α i + (n i : ℝ) - 1)) -
      (multiIndexTotal n : ℝ) * ((∑ i, α i) + (multiIndexTotal n : ℝ) - 1) =
      -∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (n i : ℝ) * (α j + (n j : ℝ)) := by
    have hsplit : ∀ i : Fin K, ((∑ k, α k) + (multiIndexTotal n : ℝ) - 1) =
        (α i + (n i : ℝ) - 1) + ∑ j ∈ Finset.univ.erase i, (α j + (n j : ℝ)) := fun i ↦ by
      rw [multiIndexTotal_apply, Nat.cast_sum,
        ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ (n k : ℝ)) (Finset.mem_univ i),
        Finset.sum_add_distrib]; ring
    have htot : (multiIndexTotal n : ℝ) * ((∑ i, α i) + (multiIndexTotal n : ℝ) - 1) =
        ∑ i : Fin K, (n i : ℝ) * ((∑ k, α k) + (multiIndexTotal n : ℝ) - 1) := by
      rw [← Finset.sum_mul, multiIndexTotal_apply, Nat.cast_sum]
    rw [htot, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsplit i, mul_add, Finset.mul_sum]; ring
  have hconst_step : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i,
      wfDualityConst α n * ((n i : ℝ) * (α i + (n i : ℝ) - 1)) =
      (n i : ℝ) * (α j + (n j : ℝ)) * wfDualityConst α (moranStep n i j) := by
    intro i j hj
    have hij : j ≠ i := Finset.ne_of_mem_erase hj
    rcases Nat.eq_zero_or_pos (n i) with hi0 | hipos
    · simp [hi0]
    · simp only [wfDualityConst, multiIndexTotal_moranStep hipos j]
      rw [prod_eq_mul_mul_erase_two (fun k ↦ Real.Gamma (α k) / Real.Gamma (α k + n k)) hij,
        prod_eq_mul_mul_erase_two
          (fun k ↦ Real.Gamma (α k) / Real.Gamma (α k + moranStep n i j k)) hij]
      have hj1 : moranStep n i j j = n j + 1 := by simp [moranStep_apply, hij]
      have hi1 : moranStep n i j i = n i - 1 := by simp [moranStep_apply, hij.symm]
      have hr : ∏ k ∈ (Finset.univ.erase j).erase i,
            (Real.Gamma (α k) / Real.Gamma (α k + moranStep n i j k)) =
          ∏ k ∈ (Finset.univ.erase j).erase i, (Real.Gamma (α k) / Real.Gamma (α k + n k)) :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [moranStep_apply, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1,
            (Finset.mem_erase.mp hk).1]
      have hΓj : Real.Gamma (α j + (n j + 1 : ℕ)) =
          (α j + (n j : ℝ)) * Real.Gamma (α j + (n j : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
          Real.Gamma_add_one (add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _)).ne']
      have hΓi : Real.Gamma (α i + (n i : ℝ)) =
          (α i + (n i : ℝ) - 1) * Real.Gamma (α i + ((n i - 1 : ℕ) : ℝ)) := by
        have hsub_cast : ((n i - 1 : ℕ) : ℝ) + 1 = (n i : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hipos
        have hpos : 0 < α i + ((n i - 1 : ℕ) : ℝ) :=
          add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
        calc Real.Gamma (α i + (n i : ℝ))
            = Real.Gamma ((α i + ((n i - 1 : ℕ) : ℝ)) + 1) := by rw [add_assoc, hsub_cast]
          _ = (α i + ((n i - 1 : ℕ) : ℝ)) * Real.Gamma (α i + ((n i - 1 : ℕ) : ℝ)) :=
              Real.Gamma_add_one hpos.ne'
          _ = (α i + (n i : ℝ) - 1) * Real.Gamma (α i + ((n i - 1 : ℕ) : ℝ)) := by
              congr 1; linarith
      have hne_i : α i + (n i : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hipos
        linarith [hα i]
      have hne_j : α j + (n j : ℝ) ≠ 0 :=
        (add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _)).ne'
      have hΓi_ne : Real.Gamma (α i + ((n i - 1 : ℕ) : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _))).ne'
      have hΓj_ne : Real.Gamma (α j + (n j : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα j) (Nat.cast_nonneg _))).ne'
      rw [hj1, hi1, hr, hΓj, hΓi]; field_simp
  simp_rw [hstep_monom, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hrew : (∑ i : Fin K, (n i : ℝ) * (α i + (n i : ℝ) - 1)) * (∏ k, x k ^ n k) +
      (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        (n i : ℝ) * (α i + (n i : ℝ) - 1) * ∏ k, x k ^ moranStep n i j k) -
      (multiIndexTotal n : ℝ) * ((∑ i, α i) + (multiIndexTotal n : ℝ) - 1) * (∏ k, x k ^ n k) =
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        ((n i : ℝ) * (α i + (n i : ℝ) - 1) * (∏ k, x k ^ moranStep n i j k) -
          (n i : ℝ) * (α j + (n j : ℝ)) * ∏ k, x k ^ n k) := by
    calc _ = (((∑ i : Fin K, (n i : ℝ) * (α i + (n i : ℝ) - 1)) -
              (multiIndexTotal n : ℝ) * ((∑ i, α i) + (multiIndexTotal n : ℝ) - 1)) *
              ∏ k, x k ^ n k) +
            ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
              (n i : ℝ) * (α i + (n i : ℝ) - 1) * ∏ k, x k ^ moranStep n i j k := by ring
      _ = (-∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (n i : ℝ) * (α j + (n j : ℝ))) *
            (∏ k, x k ^ n k) +
            ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
              (n i : ℝ) * (α i + (n i : ℝ) - 1) * ∏ k, x k ^ moranStep n i j k := by
          rw [hdiag_cancel]
      _ = _ := by simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  rw [hrew, moranGenerator_apply]
  have hpush : wfDualityConst α n * ((1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      ((n i : ℝ) * (α i + (n i : ℝ) - 1) * (∏ k, x k ^ moranStep n i j k) -
        (n i : ℝ) * (α j + (n j : ℝ)) * ∏ k, x k ^ n k)) =
      (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        wfDualityConst α n * ((n i : ℝ) * (α i + (n i : ℝ) - 1) *
          (∏ k, x k ^ moranStep n i j k) -
          (n i : ℝ) * (α j + (n j : ℝ)) * ∏ k, x k ^ n k) := by
    rw [← mul_assoc, mul_comm (wfDualityConst α n) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _)
  rw [hpush]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  calc wfDualityConst α n * ((n i : ℝ) * (α i + (n i : ℝ) - 1) * (∏ k, x k ^ moranStep n i j k) -
        (n i : ℝ) * (α j + (n j : ℝ)) * ∏ k, x k ^ n k)
      = (wfDualityConst α n * ((n i : ℝ) * (α i + (n i : ℝ) - 1))) *
          (∏ k, x k ^ moranStep n i j k) -
          (n i : ℝ) * (α j + (n j : ℝ)) * (wfDualityConst α n * ∏ k, x k ^ n k) := by ring
    _ = (n i : ℝ) * (α j + (n j : ℝ)) *
          (wfDualityConst α (moranStep n i j) * (∏ k, x k ^ moranStep n i j k) -
            wfDualityConst α n * ∏ k, x k ^ n k) := by rw [hconst_step i j hj]; ring

/-- Restriction of `wf_generator_duality` to `x ∈ wfSimplex K`. -/
theorem wf_generator_duality_of_mem_simplex {K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (n : MultiIndex K) {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) :
    wfGenerator α (fun y ↦ wfDualityFun α y n) x =
      moranGenerator α (fun m ↦ wfDualityFun α x m) n :=
  wf_generator_duality hα n hx.2

/-- Multinomial-Dirichlet slice kernel
$K_m(x, x') = \sum_{|\mathbf{k}| = m} \binom{m}{k_1, \dots, k_K} (\prod_i x_i^{k_i})
\pi_{\alpha + \mathbf{k}}(x')$ appearing in the Wright–Fisher transition density expansion. -/
def wfSliceKernel {K : ℕ} (α : Fin K → ℝ) (m : ℕ) (x x' : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ k ∈ Finset.piAntidiag Finset.univ m,
    ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
      wfDirichletDensity (fun i ↦ α i + k i) x'
/-- Definitional equality for `wfSliceKernel`. -/
lemma wfSliceKernel_def {K : ℕ} (α : Fin K → ℝ) (m : ℕ) :
    wfSliceKernel α m = fun x x' ↦ ∑ k ∈ Finset.piAntidiag Finset.univ m,
      ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x' := by rfl
/-- Pointwise evaluation of `wfSliceKernel`. -/
@[simp, grind =] lemma wfSliceKernel_apply {K : ℕ} (α : Fin K → ℝ) (m : ℕ)
    (x x' : EuclideanSpace ℝ (Fin K)) :
    wfSliceKernel α m x x' = ∑ k ∈ Finset.piAntidiag Finset.univ m,
      ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x' := by rfl

/-- Action of `wfGenerator` on the multinomial-Dirichlet slice kernel `wfSliceKernel`:
for $m \ge 1$, $\mathcal{A}(y \mapsto K_m(y, x'))(x) =
\frac{m(\theta + m - 1)}{2}(K_{m-1}(x, x') - K_m(x, x'))$. -/
theorem wfGenerator_wfSliceKernel {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {m : ℕ} (hm : 1 ≤ m) (x x' : EuclideanSpace ℝ (Fin K)) :
    wfGenerator α (fun y ↦ wfSliceKernel α m y x') x =
      ((m : ℝ) * ((∑ i, α i) + (m : ℝ) - 1) / 2) *
        (wfSliceKernel α (m - 1) x x' - wfSliceKernel α m x x') := by
  simp_rw [wfSliceKernel_apply]
  have hcd : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
      ContDiff ℝ 2 (fun y ↦ ((Nat.multinomial Finset.univ k : ℝ) *
        ∏ i, ((EuclideanSpace.equiv (Fin K) ℝ).symm y) i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x') := by
    intro k _
    have hfun : (fun y : Fin K → ℝ ↦ ((Nat.multinomial Finset.univ k : ℝ) *
        ∏ i, ((EuclideanSpace.equiv (Fin K) ℝ).symm y) i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x') =
        fun y ↦ ((Nat.multinomial Finset.univ k : ℝ) * wfMonom k y) *
          wfDirichletDensity (fun i ↦ α i + k i) x' := by
      ext y; simp only [wfMonom, euclideanSpace_equiv_symm_apply]
    rw [hfun]; exact (contDiff_const.mul (contDiff_wfMonom k)).mul contDiff_const
  rw [wfGenerator_finset_sum α _ hcd]
  have hterm : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
      wfGenerator α (fun y ↦ ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, y i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x') x =
      (1 / 2 : ℝ) * ∑ i : Fin K, (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) *
          (α i + (k i : ℝ) - 1) * (∏ r, x r ^ wfDecr k i r) *
          wfDirichletDensity (fun r ↦ α r + k r) x' -
        ((m : ℝ) * ((∑ i, α i) + (m : ℝ) - 1) / 2) *
          (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
            wfDirichletDensity (fun i ↦ α i + k i) x') := by
    intro k hk
    have hk_tot : multiIndexTotal k = m := by
      simpa [multiIndexTotal_apply] using (Finset.mem_piAntidiag.mp hk).1
    set m_k : ℝ := (Nat.multinomial Finset.univ k : ℝ)
    set d_k : ℝ := wfDirichletDensity (fun i ↦ α i + k i) x'
    have hlin : (fun y : EuclideanSpace ℝ (Fin K) ↦ (m_k * ∏ i, y i ^ k i) * d_k) =
        fun y ↦ (m_k * d_k) * ∏ i, y i ^ k i := by ext y; ring
    rw [hlin, wfGenerator_const_mul, wfGenerator_monom_eq, hk_tot]
    have hdist : (m_k * d_k) *
        ∑ i : Fin K, (k i : ℝ) * (α i + (k i : ℝ) - 1) * ∏ r, x r ^ wfDecr k i r =
        ∑ i : Fin K, m_k * (k i : ℝ) * (α i + (k i : ℝ) - 1) *
          (∏ r, x r ^ wfDecr k i r) * d_k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc (m_k * d_k) * ((1 / 2 : ℝ) * (∑ i : Fin K, (k i : ℝ) * (α i + (k i : ℝ) - 1) *
            (∏ r, x r ^ wfDecr k i r) - (m : ℝ) * ((∑ i, α i) + (m : ℝ) - 1) * ∏ r, x r ^ k r))
        = (1 / 2 : ℝ) * ((m_k * d_k) * ∑ i : Fin K, (k i : ℝ) * (α i + (k i : ℝ) - 1) *
            ∏ r, x r ^ wfDecr k i r) -
          ((m : ℝ) * ((∑ i, α i) + (m : ℝ) - 1) / 2) * ((m_k * ∏ i, x i ^ k i) * d_k) := by ring
      _ = _ := by rw [hdist]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hreindex : ∀ i : Fin K,
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
        (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) * (α i + (k i : ℝ) - 1) *
          (∏ r, x r ^ wfDecr k i r) * wfDirichletDensity (fun r ↦ α r + k r) x') =
      ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (m - 1),
        (m : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (α i + (l i : ℝ)) *
          (∏ r, x r ^ l r) *
          wfDirichletDensity ((fun r ↦ α r + l r) + Pi.single i 1) x' := fun i ↦ by
    have hsplit : (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) m,
        (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) * (α i + (k i : ℝ) - 1) *
          (∏ r, x r ^ wfDecr k i r) * wfDirichletDensity (fun r ↦ α r + k r) x') =
        ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin K)) m).filter (fun k ↦ 1 ≤ k i),
          (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) * (α i + (k i : ℝ) - 1) *
            (∏ r, x r ^ wfDecr k i r) * wfDirichletDensity (fun r ↦ α r + k r) x' := by
      refine (Finset.sum_filter_of_ne fun k _ hne ↦ ?_).symm
      by_contra hlt; push Not at hlt; exact hne (by simp [Nat.lt_one_iff.mp hlt])
    rw [hsplit]
    have hupd_sum : ∀ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (m - 1),
        ∑ r : Fin K, Function.update l i (l i + 1) r = m := fun l hl ↦ by
      have hl_sum := (Finset.mem_piAntidiag.mp hl).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      rw [← Finset.add_sum_erase Finset.univ l (Finset.mem_univ i)] at hl_sum
      have hr : ∑ r ∈ Finset.univ.erase i, Function.update l i (l i + 1) r =
          ∑ r ∈ Finset.univ.erase i, l r :=
        Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
      rw [hr]; omega
    refine (Finset.sum_bij (fun (l : MultiIndex K) _ ↦ Function.update l i (l i + 1))
      ?_ ?_ ?_ ?_).symm
    · exact fun l hl ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_piAntidiag.mpr ⟨hupd_sum l hl, fun _ _ ↦ Finset.mem_univ _⟩, by simp⟩
    · intro l₁ _ l₂ _ h; ext r; have hr := congrFun h r
      rcases eq_or_ne r i with rfl | hri
      · simp only [Function.update_self] at hr; omega
      · simpa [Function.update_of_ne hri] using hr
    · intro k hk; obtain ⟨hk_mem, hki⟩ := Finset.mem_filter.mp hk
      have hk_sum := (Finset.mem_piAntidiag.mp hk_mem).1
      refine ⟨wfDecr k i, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), wfDecr_self]
        rw [← Finset.add_sum_erase Finset.univ k (Finset.mem_univ i)] at hk_sum
        have hr : ∑ r ∈ Finset.univ.erase i, wfDecr k i r = ∑ r ∈ Finset.univ.erase i, k r :=
          Finset.sum_congr rfl fun r hr ↦ wfDecr_of_ne k (Finset.ne_of_mem_erase hr)
        rw [hr]; omega
      · ext r; rcases eq_or_ne r i with rfl | hri
        · simp [Function.update_self]; omega
        · simp [Function.update_of_ne hri, wfDecr_of_ne k hri]
    · intro l hl
      set l' : MultiIndex K := Function.update l i (l i + 1)
      have hl_sum := (Finset.mem_piAntidiag.mp hl).1
      have hl'_sum : ∑ r : Fin K, l' r = m := hupd_sum l hl
      have hsub : wfDecr l' i = l := by
        ext r; rcases eq_or_ne r i with rfl | hri <;> simp [l', *]
      have hshift : (fun r ↦ α r + (l' r : ℝ)) =
          (fun r ↦ α r + (l r : ℝ)) + Pi.single i 1 := by
        ext r; rcases eq_or_ne r i with rfl | hri
        · simp [l', Pi.add_apply]; ring
        · simp [l', Pi.add_apply, hri]
      have hmn : (Nat.multinomial Finset.univ l' : ℝ) * ((l i + 1 : ℕ) : ℝ) =
          (m : ℝ) * (Nat.multinomial Finset.univ l : ℝ) := by
        have h1 : (∏ r : Fin K, (l' r).factorial) * Nat.multinomial Finset.univ l' =
            m.factorial := by simpa [hl'_sum] using Nat.multinomial_spec Finset.univ l'
        have h2 : (∏ r : Fin K, (l r).factorial) * Nat.multinomial Finset.univ l =
            (m - 1).factorial := by simpa [hl_sum] using Nat.multinomial_spec Finset.univ l
        have hpfac : (∏ r : Fin K, (l' r).factorial) =
            (l i + 1) * ∏ r : Fin K, (l r).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun r ↦ (l r).factorial) (Finset.mem_univ i)]
          have hi : (l' i).factorial = (l i + 1) * (l i).factorial := by
            simp only [l', Function.update_self, Nat.factorial_succ]
          have hr : ∏ r ∈ Finset.univ.erase i, (l' r).factorial =
              ∏ r ∈ Finset.univ.erase i, (l r).factorial := Finset.prod_congr rfl fun r hr ↦ by
            simp only [l', Function.update_of_ne (Finset.ne_of_mem_erase hr)]
          rw [hi, hr, mul_assoc]
        have hmfac : m.factorial = m * (m - 1).factorial := by
          rcases m with _ | m' <;> [omega; simp [Nat.factorial_succ]]
        have hnat : Nat.multinomial Finset.univ l' * (l i + 1) =
            m * Nat.multinomial Finset.univ l := by
          apply Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun r _ ↦ Nat.factorial_pos (l r))
          calc Nat.multinomial Finset.univ l' * (l i + 1) * ∏ r : Fin K, (l r).factorial
              = ((l i + 1) * ∏ r : Fin K, (l r).factorial) *
                  Nat.multinomial Finset.univ l' := by ring
            _ = m * ((∏ r : Fin K, (l r).factorial) * Nat.multinomial Finset.univ l) := by
                rw [← hpfac, h1, hmfac, h2]
            _ = (m * Nat.multinomial Finset.univ l) * ∏ r : Fin K, (l r).factorial := by ring
        exact_mod_cast hnat
      have hli : l' i = l i + 1 := Function.update_self i (l i + 1) l
      rw [hsub, hshift, hli]
      set d_li : ℝ := wfDirichletDensity ((fun r ↦ α r + (l r : ℝ)) + Pi.single i 1) x'
      exact (calc (Nat.multinomial Finset.univ l' : ℝ) * ((l i + 1 : ℕ) : ℝ) *
            (α i + ((l i + 1 : ℕ) : ℝ) - 1) * (∏ r, x r ^ l r) * d_li
          = (m : ℝ) * (Nat.multinomial Finset.univ l : ℝ) *
              (α i + ((l i + 1 : ℕ) : ℝ) - 1) * (∏ r, x r ^ l r) * d_li := by rw [hmn]
        _ = (m : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (α i + (l i : ℝ)) *
              (∏ r, x r ^ l r) * d_li := by push_cast; ring).symm
  rw [Finset.sum_comm]; simp_rw [hreindex]; rw [Finset.sum_comm]
  have hcollapse : ∀ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (m - 1),
      (∑ i : Fin K, (m : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (α i + (l i : ℝ)) *
        (∏ r, x r ^ l r) *
        wfDirichletDensity ((fun r ↦ α r + (l r : ℝ)) + Pi.single i 1) x') =
      (m : ℝ) * ((∑ i, α i) + (m : ℝ) - 1) *
        (((Nat.multinomial Finset.univ l : ℝ) * ∏ r, x r ^ l r) *
          wfDirichletDensity (fun r ↦ α r + (l r : ℝ)) x') := by
    intro l hl
    set β : Fin K → ℝ := fun r ↦ α r + (l r : ℝ)
    have hβ : ∀ r, 0 < β r := fun r ↦ add_pos_of_pos_of_nonneg (hα r) (Nat.cast_nonneg _)
    have hβ_sum : ∑ r, β r = (∑ i, α i) + (m : ℝ) - 1 := by
      have hl_sum := (Finset.mem_piAntidiag.mp hl).1
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_pred hm
      simp only [β, Finset.sum_add_distrib, ← Nat.cast_sum, hl_sum, hcast]; ring
    have hsum_ne : (∑ r, β r) ≠ 0 :=
      (Finset.sum_pos (fun r _ ↦ hβ r) ⟨wfLastIdx K, Finset.mem_univ _⟩).ne'
    have hpull : (∑ i : Fin K, (m : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * β i *
        (∏ r, x r ^ l r) * wfDirichletDensity (β + Pi.single i 1) x') =
        (m : ℝ) * (∑ r, β r) * ((Nat.multinomial Finset.univ l : ℝ) * ∏ r, x r ^ l r) *
          ∑ i : Fin K, (β i / ∑ r, β r) * wfDirichletDensity (β + Pi.single i 1) x' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp
    rw [hpull, sum_wfDirichletDensity_shift_eq hβ x', hβ_sum]; ring
  rw [Finset.sum_congr rfl hcollapse, ← Finset.mul_sum]; ring

/-- Detailed-balance symmetry of `wfSliceKernel` with respect to `wfDirichletDensity`:
$\pi_\alpha(x) K_m(x, x') = \pi_\alpha(x') K_m(x', x)$ for all $x, x' \in \mathbb{R}^K$. -/
theorem wfSliceKernel_symm_mul_dirichlet {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : ℕ) (x x' : EuclideanSpace ℝ (Fin K)) :
    wfDirichletDensity α x * wfSliceKernel α m x x' =
      wfDirichletDensity α x' * wfSliceKernel α m x' x := by
  simp_rw [wfSliceKernel_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc_ne : wfDualityConst α k ≠ 0 := (wfDualityConst_pos hα k).ne'
  have hz_eq : ∀ z : EuclideanSpace ℝ (Fin K), wfDirichletDensity α z * ∏ i, z i ^ k i =
      (wfDualityConst α k)⁻¹ * wfDirichletDensity (fun i ↦ α i + k i) z := fun z ↦ by
    rw [← wfDualityFun_mul_prior_eq hα k z, wfDualityFun_eq_const_mul_monom,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, mul_comm]
  set d_x' : ℝ := wfDirichletDensity (fun i ↦ α i + k i) x'
  set d_x : ℝ := wfDirichletDensity (fun i ↦ α i + k i) x
  calc wfDirichletDensity α x * (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) * d_x')
      = (Nat.multinomial Finset.univ k : ℝ) * (wfDirichletDensity α x * ∏ i, x i ^ k i) *
          d_x' := by ring
    _ = (Nat.multinomial Finset.univ k : ℝ) * (wfDirichletDensity α x' * ∏ i, x' i ^ k i) *
          d_x := by rw [hz_eq x, hz_eq x']; ring
    _ = wfDirichletDensity α x' * (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x' i ^ k i) *
          d_x) := by ring

/-- Unit integral of `wfSliceKernel α m x` with respect to `wfBaseMeasure K` for every
`x ∈ wfSimplex K`. -/
theorem integral_wfSliceKernel_eq_one {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : ℕ) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) :
    ∫ x', wfSliceKernel α m x x' ∂wfBaseMeasure K = 1 := by
  simp_rw [wfSliceKernel_apply]
  have hint_sum : ∀ s : Finset (MultiIndex K),
      Integrable (fun x' ↦ ∑ k ∈ s, ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x') (wfBaseMeasure K) ∧
      (∫ x', (∑ k ∈ s, ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x') ∂wfBaseMeasure K) =
      ∑ k ∈ s, ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hk_int := (integrable_wfDirichletDensity fun i ↦
        add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg (k i))).const_mul
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i)
      simp_rw [Finset.sum_insert hk]
      exact ⟨hk_int.add ih.1, by
        rw [integral_add hk_int ih.1, integral_const_mul, integral_wfDirichletDensity fun i ↦
          add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg (k i)), mul_one, ih.2]⟩
  rw [(hint_sum _).2, ← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ x i) m,
    hx.2, one_pow]

end GeneratorDuality

end Papers.arxiv_2310_00599

end
