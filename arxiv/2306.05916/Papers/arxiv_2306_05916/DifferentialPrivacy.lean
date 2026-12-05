module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad B. Ebrahimi, Alireza Tofighi
   Mohammadi, Fatemeh Kermani, "Differentially Private All-Pairs Shortest Distances for Low
   Tree-Width Graphs", arXiv:2306.05916, https://arxiv.org/abs/2306.05916. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Differential Privacy Foundations for Graph Edge-Weight Queries

This module formalizes the differential privacy definitions and propositions from Section 4.2
of Ebrahimi, Tofighi Mohammadi, and Kermani, *Differentially Private All-Pairs Shortest Distances
for Low Tree-Width Graphs* (`arXiv:2306.05916`):

* `NeighboringWeights`: `ℓ₁`-neighboring non-negative edge-weight functions on a finite graph.
* `IsDifferentiallyPrivate`: `(ε, δ)`-differential privacy for measure-valued randomized
  mechanisms, together with a bridge to `Cslib.Privacy.DifferentiallyPrivate` for discrete `PMF`
  mechanisms.
* `HasL1Sensitivity` and `l1Sensitivity`: `ℓ₁`-sensitivity `Δ₁ f` of vector-valued queries
  `f : A → ι → ℝ`.
* `laplaceMechanism`: the multi-dimensional continuous Laplace mechanism built on
  `TauCeti.Probability.laplaceMeasure` and `MeasureTheory.Measure.pi`.
* `laplaceMechanism_isDifferentiallyPrivate` (Proposition 3): `ε`-DP of the Laplace mechanism.
* `postProcessing_measurable` and `postProcessing_kernel` (Proposition 4): post-processing
  invariance under deterministic measurable maps and arbitrary Markov kernels.
* `laplaceMeasure_tail_abs_le`, `piLaplaceMeasure_tail_union_bound`, and
  `piLaplaceMeasure_good_event_ge`: tail and union bounds for the continuous Laplace mechanism.
* `dp_gamma_uniform_impossibility_pathThree`: packing lower bound on the 3-vertex path showing
  that a bare `C * log (1 / γ)` error factor cannot hold uniformly over all `γ ∈ (0, 1)` as
  `γ → 1⁻`.
-/

public section

namespace Papers.arxiv_2306_05916

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

section GraphWeights

variable {V : Type*} [Fintype V]

/-- Two edge-weight functions `w₁, w₂ : Sym2 V → ℝ` on a finite simple graph `G` are
*neighboring* if both are non-negative on `G.edgeSet` and their `ℓ₁`-distance over
`G.edgeFinset` is at most `1`. -/
def NeighboringWeights (G : SimpleGraph V) [DecidableRel G.Adj] (w₁ w₂ : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeSet, 0 ≤ w₁ e) ∧
  (∀ e ∈ G.edgeSet, 0 ≤ w₂ e) ∧
  ∑ e ∈ G.edgeFinset, |w₁ e - w₂ e| ≤ 1

lemma NeighboringWeights.symm {G : SimpleGraph V} [DecidableRel G.Adj] {w₁ w₂ : Sym2 V → ℝ}
    (h : NeighboringWeights G w₁ w₂) : NeighboringWeights G w₂ w₁ := by
  refine ⟨h.2.1, h.1, ?_⟩
  simpa [abs_sub_comm] using h.2.2

lemma NeighboringWeights.refl {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) : NeighboringWeights G w w := by
  refine ⟨hw, hw, ?_⟩
  simp

lemma NeighboringWeights.nonneg_left {G : SimpleGraph V} [DecidableRel G.Adj] {w₁ w₂ : Sym2 V → ℝ}
    (h : NeighboringWeights G w₁ w₂) {e : Sym2 V} (he : e ∈ G.edgeSet) : 0 ≤ w₁ e :=
  h.1 e he

lemma NeighboringWeights.nonneg_right {G : SimpleGraph V} [DecidableRel G.Adj]
    {w₁ w₂ : Sym2 V → ℝ} (h : NeighboringWeights G w₁ w₂) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    0 ≤ w₂ e :=
  h.2.1 e he

lemma NeighboringWeights.l1_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {w₁ w₂ : Sym2 V → ℝ}
    (h : NeighboringWeights G w₁ w₂) : ∑ e ∈ G.edgeFinset, |w₁ e - w₂ e| ≤ 1 :=
  h.2.2

lemma neighboringWeights_iff {G : SimpleGraph V} [DecidableRel G.Adj] {w₁ w₂ : Sym2 V → ℝ} :
    NeighboringWeights G w₁ w₂ ↔
      (∀ e ∈ G.edgeSet, 0 ≤ w₁ e) ∧
      (∀ e ∈ G.edgeSet, 0 ≤ w₂ e) ∧
      ∑ e ∈ G.edgeFinset, |w₁ e - w₂ e| ≤ 1 := by
  rw [NeighboringWeights]

end GraphWeights

section DifferentialPrivacyDefs

variable {A R : Type*}

/-- A measure-valued randomized mechanism `M : A → Measure R` is `(ε, δ)`-differentially private
with respect to adjacency relation `Adj` if each `M x` is a probability measure and for all
neighboring inputs `Adj x y` and every measurable event `S`,
`M x S ≤ exp(ε) * M y S + δ`. -/
def IsDifferentiallyPrivate [MeasurableSpace R] (Adj : A → A → Prop) (M : A → Measure R)
    (ε δ : ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧
  ∀ ⦃x y : A⦄, Adj x y → ∀ ⦃S : Set R⦄, MeasurableSet S →
    M x S ≤ ENNReal.ofReal (Real.exp ε) * M y S + ENNReal.ofReal δ

/-- Pure `ε`-differential privacy (`δ = 0`). -/
abbrev IsPureDP [MeasurableSpace R] (Adj : A → A → Prop) (M : A → Measure R) (ε : ℝ) : Prop :=
  IsDifferentiallyPrivate Adj M ε 0

/-- Bridge from discrete `Cslib.Privacy.DifferentiallyPrivate` on `PMF` to measure-theoretic
`IsDifferentiallyPrivate`. -/
theorem isDifferentiallyPrivate_toMeasure_of_cslib [MeasurableSpace R]
    {Adj : A → A → Prop} {M : A → PMF R} {ε δ : ℝ}
    (h : Cslib.Privacy.DifferentiallyPrivate Adj M ε (ENNReal.ofReal δ)) :
    IsDifferentiallyPrivate Adj (fun x => (M x).toMeasure) ε δ := by
  refine ⟨fun x => PMF.toMeasure.isProbabilityMeasure (M x), fun x y hxy S hS => ?_⟩
  rw [PMF.toMeasure_apply (M x) hS, PMF.toMeasure_apply (M y) hS]
  have htsum := h.tsum_mul_le hxy (g := S.indicator 1) (fun r => by
    by_cases hr : r ∈ S <;> simp [hr])
  have hind : ∀ p : PMF R, ∑' r, S.indicator p r = ∑' r, p r * S.indicator 1 r := fun p =>
    tsum_congr fun r => by by_cases hr : r ∈ S <;> simp [hr]
  rw [hind (M x), hind (M y)]
  exact htsum

/-- A vector-valued query `f : A → ι → ℝ` has `ℓ₁`-sensitivity at most `Δ` with respect to `Adj`. -/
def HasL1Sensitivity {ι : Type*} [Fintype ι] (Adj : A → A → Prop) (f : A → ι → ℝ) (Δ : ℝ) :
    Prop :=
  ∀ ⦃x y : A⦄, Adj x y → ∑ i : ι, |f x i - f y i| ≤ Δ

lemma hasL1Sensitivity_iff {ι : Type*} [Fintype ι] {Adj : A → A → Prop} {f : A → ι → ℝ} {Δ : ℝ} :
    HasL1Sensitivity Adj f Δ ↔ ∀ ⦃x y : A⦄, Adj x y → ∑ i : ι, |f x i - f y i| ≤ Δ := by
  rw [HasL1Sensitivity]

lemma isDifferentiallyPrivate_iff [MeasurableSpace R] {Adj : A → A → Prop} {M : A → Measure R}
    {ε δ : ℝ} :
    IsDifferentiallyPrivate Adj M ε δ ↔
      (∀ x, IsProbabilityMeasure (M x)) ∧
      ∀ ⦃x y : A⦄, Adj x y → ∀ ⦃S : Set R⦄, MeasurableSet S →
        M x S ≤ ENNReal.ofReal (Real.exp ε) * M y S + ENNReal.ofReal δ := by
  rw [IsDifferentiallyPrivate]

/-- The exact `ℓ₁`-sensitivity `Δ₁ f = sup_{x ~ y} ‖f(x) - f(y)‖₁` of `f : A → ι → ℝ`. -/
noncomputable def l1Sensitivity {ι : Type*} [Fintype ι] (Adj : A → A → Prop) (f : A → ι → ℝ) :
    ℝ :=
  sSup {r : ℝ | ∃ x y : A, Adj x y ∧ r = ∑ i : ι, |f x i - f y i|}

theorem l1Sensitivity_le {ι : Type*} [Fintype ι] {Adj : A → A → Prop} {f : A → ι → ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hf : HasL1Sensitivity Adj f Δ) :
    l1Sensitivity Adj f ≤ Δ := by
  unfold l1Sensitivity
  by_cases hne : ({r : ℝ | ∃ x y : A, Adj x y ∧ r = ∑ i : ι, |f x i - f y i|}).Nonempty
  · exact csSup_le hne (by rintro r ⟨x, y, hxy, rfl⟩; exact hf hxy)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hΔ

theorem hasL1Sensitivity_of_le {ι : Type*} [Fintype ι] {Adj : A → A → Prop} {f : A → ι → ℝ}
    {Δ Δ' : ℝ} (h : HasL1Sensitivity Adj f Δ) (hle : Δ ≤ Δ') : HasL1Sensitivity Adj f Δ' :=
  fun _ _ hxy => (h hxy).trans hle

theorem le_l1Sensitivity_of_neighboring {ι : Type*} [Fintype ι] {Adj : A → A → Prop}
    {f : A → ι → ℝ} {Δ : ℝ} (hΔ : HasL1Sensitivity Adj f Δ) {x y : A} (hxy : Adj x y) :
    ∑ i : ι, |f x i - f y i| ≤ l1Sensitivity Adj f := by
  unfold l1Sensitivity
  exact le_csSup ⟨Δ, by rintro r ⟨a, b, hab, rfl⟩; exact hΔ hab⟩ ⟨x, y, hxy, rfl⟩

end DifferentialPrivacyDefs

section LaplaceMechanism

variable {A ι : Type*} [Fintype ι]

/-- Product of independent 1D continuous Laplace measures centered at `μ i` with common scale `b`.
Uses `TauCeti.Probability.laplaceMeasure`. -/
noncomputable def piLaplaceMeasure (μ : ι → ℝ) (b : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => TauCeti.Probability.laplaceMeasure (μ i) b

theorem isProbabilityMeasure_piLaplaceMeasure (μ : ι → ℝ) {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (piLaplaceMeasure μ b) := by
  have : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i => TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ i)
  unfold piLaplaceMeasure
  infer_instance

/-- The continuous multi-dimensional Laplace mechanism `M_L(x, f, ε)` adding i.i.d. `Lap(Δ / ε)`
noise to each coordinate of `f x : ι → ℝ`. -/
noncomputable def laplaceMechanism (f : A → ι → ℝ) (Δ ε : ℝ) (x : A) : Measure (ι → ℝ) :=
  piLaplaceMeasure (f x) (Δ / ε)

lemma laplaceMechanism_apply (f : A → ι → ℝ) (Δ ε : ℝ) (x : A) :
    laplaceMechanism f Δ ε x = piLaplaceMeasure (f x) (Δ / ε) := by
  rw [laplaceMechanism]

private lemma laplacePDF_ratio_le {b : ℝ} (hb : 0 < b) (μ₁ μ₂ x : ℝ) :
    TauCeti.Probability.laplacePDF μ₁ b x ≤
      ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / b)) * TauCeti.Probability.laplacePDF μ₂ b x := by
  rw [TauCeti.Probability.laplacePDF_of_pos hb, TauCeti.Probability.laplacePDF_of_pos hb,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have htri : |x - μ₂| ≤ |x - μ₁| + |μ₁ - μ₂| := by
    have h1 : x - μ₂ = (x - μ₁) + (μ₁ - μ₂) := by ring
    rw [h1]
    exact abs_add_le (x - μ₁) (μ₁ - μ₂)
  have hexp : -|x - μ₁| / b ≤ |μ₁ - μ₂| / b + -|x - μ₂| / b := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  calc (2 * b)⁻¹ * Real.exp (-|x - μ₁| / b)
      ≤ (2 * b)⁻¹ * Real.exp (|μ₁ - μ₂| / b + -|x - μ₂| / b) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = Real.exp (|μ₁ - μ₂| / b) * ((2 * b)⁻¹ * Real.exp (-|x - μ₂| / b)) := by
        rw [Real.exp_add]; ring

private lemma piLaplaceMeasure_eq_withDensity (μ : ι → ℝ) {b : ℝ} (hb : 0 < b) :
    piLaplaceMeasure μ b =
      (Measure.pi fun _ : ι => (volume : Measure ℝ)).withDensity
        (fun x => ∏ i : ι, TauCeti.Probability.laplacePDF (μ i) b (x i)) := by
  have h1 : (fun i => TauCeti.Probability.laplaceMeasure (μ i) b) =
      (fun i => (volume : Measure ℝ).withDensity (TauCeti.Probability.laplacePDF (μ i) b)) := by
    funext i
    exact TauCeti.Probability.laplaceMeasure_eq_withDensity (μ i) b
  unfold piLaplaceMeasure
  rw [h1]
  have : ∀ i : ι, SigmaFinite
      ((volume : Measure ℝ).withDensity (TauCeti.Probability.laplacePDF (μ i) b)) := by
    intro i
    rw [← TauCeti.Probability.laplaceMeasure_eq_withDensity]
    have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ i)
    infer_instance
  exact TauCeti.pi_withDensity (fun _ : ι => (volume : Measure ℝ))
    (fun i => TauCeti.Probability.measurable_laplacePDF (μ i) b)

/-- Pointwise measure ratio bound between two product Laplace distributions centered at `μ₁, μ₂`. -/
theorem piLaplaceMeasure_le_exp_mul (μ₁ μ₂ : ι → ℝ) {b : ℝ} (hb : 0 < b) :
    piLaplaceMeasure μ₁ b ≤
      ENNReal.ofReal (Real.exp ((∑ i : ι, |μ₁ i - μ₂ i|) / b)) • piLaplaceMeasure μ₂ b := by
  rw [piLaplaceMeasure_eq_withDensity μ₁ hb, piLaplaceMeasure_eq_withDensity μ₂ hb]
  have hmeas : Measurable (fun x : ι → ℝ =>
      ∏ i : ι, TauCeti.Probability.laplacePDF (μ₂ i) b (x i)) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    exact (TauCeti.Probability.measurable_laplacePDF (μ₂ i) b).comp (measurable_pi_apply i)
  rw [← withDensity_smul _ hmeas]
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
  change ∏ i : ι, TauCeti.Probability.laplacePDF (μ₁ i) b (x i) ≤
    ENNReal.ofReal (Real.exp ((∑ i : ι, |μ₁ i - μ₂ i|) / b)) *
      ∏ i : ι, TauCeti.Probability.laplacePDF (μ₂ i) b (x i)
  calc ∏ i : ι, TauCeti.Probability.laplacePDF (μ₁ i) b (x i)
      ≤ ∏ i : ι, (ENNReal.ofReal (Real.exp (|μ₁ i - μ₂ i| / b)) *
          TauCeti.Probability.laplacePDF (μ₂ i) b (x i)) :=
        Finset.prod_le_prod fun i _ => laplacePDF_ratio_le hb (μ₁ i) (μ₂ i) (x i)
    _ = (∏ i : ι, ENNReal.ofReal (Real.exp (|μ₁ i - μ₂ i| / b))) *
          ∏ i : ι, TauCeti.Probability.laplacePDF (μ₂ i) b (x i) :=
        Finset.prod_mul_distrib
    _ = ENNReal.ofReal (Real.exp ((∑ i : ι, |μ₁ i - μ₂ i|) / b)) *
          ∏ i : ι, TauCeti.Probability.laplacePDF (μ₂ i) b (x i) := by
        congr 1
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _),
          ← Real.exp_sum, ← Finset.sum_div]

/-- **Proposition 3** (`Proposition:laplace-is-e-private`): The continuous Laplace mechanism
`laplaceMechanism f Δ ε` is `ε`-differentially private whenever `f` has `ℓ₁`-sensitivity at most
`Δ > 0` and `ε > 0`. -/
theorem laplaceMechanism_isDifferentiallyPrivate {Adj : A → A → Prop} {f : A → ι → ℝ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hf : HasL1Sensitivity Adj f Δ) :
    IsPureDP Adj (laplaceMechanism f Δ ε) ε := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  refine ⟨fun x => isProbabilityMeasure_piLaplaceMeasure (f x) hb, fun x y hxy S _ => ?_⟩
  simp only [ENNReal.ofReal_zero, add_zero]
  have hle := piLaplaceMeasure_le_exp_mul (f x) (f y) hb S
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
  unfold laplaceMechanism
  refine hle.trans ?_
  gcongr
  rw [div_div_eq_mul_div, div_le_iff₀ hΔ]
  have h1 := hf hxy
  nlinarith

/-- **Proposition 4 (deterministic form)** (`Post-Processing-proposition`): Post-processing an
`(ε, δ)`-differentially private mechanism by any measurable function preserves `(ε, δ)`-DP. -/
theorem postProcessing_measurable {R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {Adj : A → A → Prop} {M : A → Measure R} {ε δ : ℝ}
    (hM : IsDifferentiallyPrivate Adj M ε δ) {g : R → R'} (hg : Measurable g) :
    IsDifferentiallyPrivate Adj (fun x => (M x).map g) ε δ := by
  refine ⟨fun x => ?_, fun x y hxy S hS => ?_⟩
  · have := hM.1 x
    exact ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  · rw [Measure.map_apply hg hS, Measure.map_apply hg hS]
    exact hM.2 hxy (hg hS)

private lemma lintegral_toReal_eq_Ioc {R : Type*} [MeasurableSpace R] (μ : Measure R)
    {f : R → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ r, 0 ≤ f r) (hf_le : ∀ r, f r ≤ 1) :
    ∫⁻ r, ENNReal.ofReal (f r) ∂μ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {r | t < f r} := by
  rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hf_nn) hf_meas.aemeasurable]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h1 : t ≤ 1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr (not_le.mp h1)
    · rintro (⟨ht, _⟩ | ht) <;> linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => by
      simp only [Set.mem_Ioc, Set.mem_Ioi] at ht1 ht2
      linarith
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  have hzero : ∫⁻ t in Set.Ioi (1 : ℝ), μ {r | t < f r} = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi fun t ht => ?_
    have hemp : {r | t < f r} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hf_le r).trans (le_of_lt ht)
    simp [hemp]
  rw [hzero, add_zero]

/-- **Proposition 4 (randomized Markov kernel form)** (`Post-Processing-proposition`):
Post-processing an `(ε, δ)`-differentially private mechanism by an arbitrary Markov kernel
`K : Kernel R R'` preserves `(ε, δ)`-DP. -/
theorem postProcessing_kernel {R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {Adj : A → A → Prop} {M : A → Measure R} {ε δ : ℝ}
    (hM : IsDifferentiallyPrivate Adj M ε δ) (K : Kernel R R') [IsMarkovKernel K] :
    IsDifferentiallyPrivate Adj (fun x => (M x).bind K) ε δ := by
  refine ⟨fun x => ?_, fun x y hxy S hS => ?_⟩
  · have := hM.1 x
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]
    simp [measure_univ]
  · have hbind : ∀ z, (M z).bind K S = ∫⁻ r, K r S ∂(M z) :=
      fun z => Measure.bind_apply hS K.measurable.aemeasurable
    rw [hbind x, hbind y]
    let f : R → ℝ := fun r => (K r S).toReal
    have hf_meas : Measurable f := (Kernel.measurable_coe K hS).ennreal_toReal
    have hf_nn : ∀ r, 0 ≤ f r := fun _ => ENNReal.toReal_nonneg
    have hf_le_one : ∀ r, f r ≤ 1 := fun r => by
      have h1 : K r S ≤ 1 := (measure_mono (Set.subset_univ S)).trans_eq measure_univ
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have hf_eq : ∀ r, ENNReal.ofReal (f r) = K r S := fun r =>
      ENNReal.ofReal_toReal (measure_ne_top (K r) S)
    have hrewrite : ∀ z, ∫⁻ r, K r S ∂(M z) = ∫⁻ t in Set.Ioc (0 : ℝ) 1, M z {r | t < f r} := by
      intro z
      simp_rw [← hf_eq]
      exact lintegral_toReal_eq_Ioc (M z) hf_meas hf_nn hf_le_one
    rw [hrewrite x, hrewrite y]
    have hstep : ∀ t, M x {r | t < f r} ≤
        ENNReal.ofReal (Real.exp ε) * M y {r | t < f r} + ENNReal.ofReal δ :=
      fun t => hM.2 hxy (measurableSet_lt measurable_const hf_meas)
    calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, M x {r | t < f r}
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (Real.exp ε) * M y {r | t < f r} + ENNReal.ofReal δ) :=
          lintegral_mono hstep
      _ = (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp ε) * M y {r | t < f r}) +
            ∫⁻ _t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal δ :=
          lintegral_add_right _ measurable_const
      _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Set.Ioc (0 : ℝ) 1, M y {r | t < f r}) +
            ENNReal.ofReal δ * volume (Set.Ioc (0 : ℝ) 1) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Set.Ioc (0 : ℝ) 1, M y {r | t < f r}) +
            ENNReal.ofReal δ := by
          rw [Real.volume_Ioc]
          norm_num

/-- Two-sided tail bound for a 1D Laplace distribution:
`P(|X - μ| > t) ≤ exp(-t / b)` for all `t ≥ 0` and `b > 0`. -/
theorem laplaceMeasure_tail_abs_le (μ : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    TauCeti.Probability.laplaceMeasure μ b {y : ℝ | t < |y - μ|} ≤
      ENNReal.ofReal (Real.exp (-t / b)) := by
  have := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
  have hsub : {y : ℝ | t < |y - μ|} ⊆ Set.Iic (μ - t) ∪ Set.Ioi (μ + t) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, lt_abs] at hy
    rcases hy with h1 | h2
    · exact Or.inr (by simp only [Set.mem_Ioi]; linarith)
    · exact Or.inl (by simp only [Set.mem_Iic]; linarith)
  calc TauCeti.Probability.laplaceMeasure μ b {y : ℝ | t < |y - μ|}
      ≤ TauCeti.Probability.laplaceMeasure μ b (Set.Iic (μ - t) ∪ Set.Ioi (μ + t)) :=
        measure_mono hsub
    _ ≤ TauCeti.Probability.laplaceMeasure μ b (Set.Iic (μ - t)) +
          TauCeti.Probability.laplaceMeasure μ b (Set.Ioi (μ + t)) :=
        measure_union_le _ _
    _ = ENNReal.ofReal ((TauCeti.Probability.laplaceMeasure μ b).real (Set.Iic (μ - t))) +
          ENNReal.ofReal ((TauCeti.Probability.laplaceMeasure μ b).real (Set.Ioi (μ + t))) := by
        simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal (Real.exp (-t / b) / 2) + ENNReal.ofReal (Real.exp (-t / b) / 2) := by
        rw [TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith),
          TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (by linarith)]
        have h1 : μ - t - μ = -t := by ring
        have h2 : -(μ + t - μ) = -t := by ring
        rw [h1, h2]
    _ = ENNReal.ofReal (Real.exp (-t / b)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- Union tail bound for the multi-dimensional continuous Laplace distribution:
`P(∃ i, |x i - μ i| > t) ≤ |ι| * exp(-t / b)`. -/
theorem piLaplaceMeasure_tail_union_bound (μ : ι → ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    piLaplaceMeasure μ b {x : ι → ℝ | ∃ i : ι, t < |x i - μ i|} ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t / b)) := by
  have : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i => TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ i)
  have hset : {x : ι → ℝ | ∃ i : ι, t < |x i - μ i|} =
      ⋃ i ∈ (Finset.univ : Finset ι), (Function.eval i) ⁻¹' {y : ℝ | t < |y - μ i|} := by
    ext x; simp
  rw [hset]
  calc piLaplaceMeasure μ b
        (⋃ i ∈ (Finset.univ : Finset ι), (Function.eval i) ⁻¹' {y : ℝ | t < |y - μ i|})
      ≤ ∑ i : ι, piLaplaceMeasure μ b ((Function.eval i) ⁻¹' {y : ℝ | t < |y - μ i|}) :=
        measure_biUnion_finset_le _ _
    _ = ∑ i : ι, TauCeti.Probability.laplaceMeasure (μ i) b {y : ℝ | t < |y - μ i|} := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmp : MeasurePreserving (Function.eval i) (piLaplaceMeasure μ b)
            (TauCeti.Probability.laplaceMeasure (μ i) b) :=
          measurePreserving_eval (fun j => TauCeti.Probability.laplaceMeasure (μ j) b) i
        have hmeas : MeasurableSet {y : ℝ | t < |y - μ i|} :=
          measurableSet_lt measurable_const (by fun_prop)
        exact hmp.measure_preimage hmeas.nullMeasurableSet
    _ ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (-t / b)) :=
        Finset.sum_le_sum fun i _ => laplaceMeasure_tail_abs_le (μ i) hb ht
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t / b)) := by
        simp [Finset.sum_const]

/-- High-probability coordinatewise bound for `piLaplaceMeasure`: when `|ι| ≥ 1`, `b > 0`, and
`γ ∈ (0, 1)`, all coordinates satisfy `|x i - μ i| ≤ b * log(|ι| / γ)` with probability at least
`1 - γ`. -/
theorem piLaplaceMeasure_good_event_ge (μ : ι → ℝ) [Nonempty ι] {b γ : ℝ} (hb : 0 < b)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ENNReal.ofReal (1 - γ) ≤
      piLaplaceMeasure μ b
        {x : ι → ℝ | ∀ i : ι, |x i - μ i| ≤ b * Real.log ((Fintype.card ι : ℝ) / γ)} := by
  have := isProbabilityMeasure_piLaplaceMeasure μ hb
  let t : ℝ := b * Real.log ((Fintype.card ι : ℝ) / γ)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdiv_ge_one : 1 ≤ (Fintype.card ι : ℝ) / γ := by
    rw [one_le_div hγ0]
    linarith
  have ht : 0 ≤ t := mul_nonneg hb.le (Real.log_nonneg hdiv_ge_one)
  let G : Set (ι → ℝ) := {x : ι → ℝ | ∀ i : ι, |x i - μ i| ≤ t}
  have hG_meas : MeasurableSet G := by
    have hEq : G = ⋂ i : ι, {x : ι → ℝ | |x i - μ i| ≤ t} := by ext x; simp [G]
    rw [hEq]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hcompl : Gᶜ = {x : ι → ℝ | ∃ i : ι, t < |x i - μ i|} := by
    ext x; simp [G]
  have hbad : piLaplaceMeasure μ b Gᶜ ≤ ENNReal.ofReal γ := by
    rw [hcompl]
    calc piLaplaceMeasure μ b {x : ι → ℝ | ∃ i : ι, t < |x i - μ i|}
        ≤ (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t / b)) :=
          piLaplaceMeasure_tail_union_bound μ hb ht
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.exp (-t / b)) := by
          rw [ENNReal.ofReal_mul hcard_pos.le, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal γ := by
          congr 1
          have hexp : -t / b = -Real.log ((Fintype.card ι : ℝ) / γ) := by
            simp only [t]; field_simp [hb.ne']
          rw [hexp, Real.exp_neg, Real.exp_log (div_pos hcard_pos hγ0), inv_div]
          field_simp [hcard_pos.ne']
  have hsum : piLaplaceMeasure μ b G + piLaplaceMeasure μ b Gᶜ = 1 := by
    rw [measure_add_measure_compl hG_meas, measure_univ]
  have h1 : ENNReal.ofReal (1 - γ) + ENNReal.ofReal γ = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hγ0.le]
    norm_num
  have h2 : ENNReal.ofReal (1 - γ) + ENNReal.ofReal γ ≤
      piLaplaceMeasure μ b G + ENNReal.ofReal γ := by
    calc ENNReal.ofReal (1 - γ) + ENNReal.ofReal γ
        = piLaplaceMeasure μ b G + piLaplaceMeasure μ b Gᶜ := by rw [h1, hsum]
      _ ≤ piLaplaceMeasure μ b G + ENNReal.ofReal γ := add_le_add_right hbad _
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2

end LaplaceMechanism

section GammaPackingCounterexample

/-- Two-dimensional packing counterexample on the 3-vertex path `P_3` (two edges `Fin 2`):
no `ε`-differentially private mechanism can uniformly achieve error `≤ K * log(1 / γ)` with
probability `≥ 1 - γ` simultaneously for all `γ ∈ (0, 1)` (regardless of the constant `K > 0`).
In particular, Theorem 1's literal `O(log(1/γ) * p^2 * log^4(|V|) / ε)` simplification cannot hold
uniformly as `γ → 1⁻`, whereas the paper's actual proof bound `O(log(|V|/γ) * p^2 * log^3(|V|) / ε)`
holds for all `γ ∈ (0, 1)` and implies `O(log(1/γ) * p^2 * log^4(|V|) / ε)` for `γ ∈ (0, 1/2]`. -/
theorem dp_gamma_uniform_impossibility_pathThree
    {ε K : ℝ} (hK : 0 < K)
    (M : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ))
    (hDP : IsPureDP (fun w₁ w₂ => (∀ i, 0 ≤ w₁ i) ∧ (∀ i, 0 ≤ w₂ i) ∧
      ∑ i : Fin 2, |w₁ i - w₂ i| ≤ 1) M ε) :
    ¬ (∀ γ : ℝ, 0 < γ → γ < 1 → ∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) →
        ENNReal.ofReal (1 - γ) ≤
          M w {y : Fin 2 → ℝ | ∀ i : Fin 2, |y i - w i| ≤ K * Real.log (1 / γ)}) := by
  intro hAcc
  let m : ℕ := Nat.ceil (1 / (6 * K) + 12 * K * Real.exp ε) + 2
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_gt : 1 / (6 * K) + 12 * K * Real.exp ε < (m : ℝ) := by
    have h1 := Nat.le_ceil (1 / (6 * K) + 12 * K * Real.exp ε)
    have h2 : (m : ℝ) = (Nat.ceil (1 / (6 * K) + 12 * K * Real.exp ε) : ℝ) + 2 := by
      simp [m]
    linarith
  have hm_gt_inv : 1 / (6 * K) < (m : ℝ) := by
    have : 0 < 12 * K * Real.exp ε := by positivity
    linarith
  have hm_gt_exp : 12 * K * Real.exp ε < (m : ℝ) := by
    have : 0 < 1 / (6 * K) := by positivity
    linarith
  let η : ℝ := 1 / (12 * K * (m : ℝ))
  have hη_pos : 0 < η := by positivity
  have hη_lt_half : η < 1 / 2 := by
    have hdenom : 2 < 12 * K * (m : ℝ) := by
      have h1 : 1 < 6 * K * (m : ℝ) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * K)).mp hm_gt_inv
        linarith
      linarith
    have hpos : 0 < 12 * K * (m : ℝ) := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let γ : ℝ := 1 - η
  have hγ_pos : 0 < γ := by linarith
  have hγ_lt_one : γ < 1 := by linarith
  have hγ_ge_half : (1 : ℝ) / 2 < γ := by linarith
  let r : ℝ := K * Real.log (1 / γ)
  have hr_le : r ≤ 1 / (6 * (m : ℝ)) := by
    have hlog : Real.log (1 / γ) ≤ 2 * η := by
      have h1 : Real.log (1 / γ) ≤ 1 / γ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / γ - 1 = η / γ := by
        have : γ = 1 - η := rfl
        field_simp [hγ_pos.ne']
        linarith
      have h3 : η / γ ≤ 2 * η := by
        rw [div_le_iff₀ hγ_pos]
        nlinarith
      linarith
    have hmul : r ≤ K * (2 * η) := mul_le_mul_of_nonneg_left hlog hK.le
    have hcalc : K * (2 * η) = 1 / (6 * (m : ℝ)) := by
      simp only [η]
      field_simp [hK.ne', hm_pos.ne']
      ring
    linarith
  let w : Fin m × Fin m → Fin 2 → ℝ := fun p i =>
    if i = 0 then (p.1 : ℝ) / (2 * (m : ℝ)) else (p.2 : ℝ) / (2 * (m : ℝ))
  let B : Fin m × Fin m → Set (Fin 2 → ℝ) := fun p =>
    {y : Fin 2 → ℝ | ∀ i : Fin 2, |y i - w p i| ≤ r}
  have hB_meas : ∀ p, MeasurableSet (B p) := fun p => by
    have hEq : B p = ⋂ i : Fin 2, {y : Fin 2 → ℝ | |y i - w p i| ≤ r} := by ext y; simp [B]
    rw [hEq]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hB_disj : Pairwise fun p q => Disjoint (B p) (B q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro y hyp hyq
    have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h
      push Not at h
      exact hpq (Prod.ext h.1 h.2)
    have hsep : ∀ (a b : Fin m), a ≠ b →
        (1 : ℝ) / (2 * (m : ℝ)) ≤ |(a : ℝ) / (2 * (m : ℝ)) - (b : ℝ) / (2 * (m : ℝ))| := by
      intro a b hab
      have hnat : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
        have hne' : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m)]
      exact div_le_div_of_nonneg_right hnat (by positivity)
    have hsum6 : (1 : ℝ) / (6 * (m : ℝ)) + 1 / (6 * (m : ℝ)) = 1 / (3 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    rcases hne with h1 | h2
    · have hdist := hsep p.1 q.1 h1
      have h0p := hyp 0
      have h0q := hyq 0
      simp only [w, ite_true] at h0p h0q
      have htri : |(p.1 : ℝ) / (2 * (m : ℝ)) - (q.1 : ℝ) / (2 * (m : ℝ))| ≤
          |y 0 - (p.1 : ℝ) / (2 * (m : ℝ))| + |y 0 - (q.1 : ℝ) / (2 * (m : ℝ))| := by
        have hsub : (p.1 : ℝ) / (2 * (m : ℝ)) - (q.1 : ℝ) / (2 * (m : ℝ)) =
            -((y 0 - (p.1 : ℝ) / (2 * (m : ℝ)))) + (y 0 - (q.1 : ℝ) / (2 * (m : ℝ))) := by ring
        rw [hsub]
        calc |-((y 0 - (p.1 : ℝ) / (2 * (m : ℝ)))) + (y 0 - (q.1 : ℝ) / (2 * (m : ℝ)))|
            ≤ |-((y 0 - (p.1 : ℝ) / (2 * (m : ℝ))))| + |y 0 - (q.1 : ℝ) / (2 * (m : ℝ))| :=
              abs_add_le _ _
          _ = |y 0 - (p.1 : ℝ) / (2 * (m : ℝ))| + |y 0 - (q.1 : ℝ) / (2 * (m : ℝ))| := by
              rw [abs_neg]
      have h3 : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 / (3 * (m : ℝ)) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
      linarith
    · have hdist := hsep p.2 q.2 h2
      have h1p := hyp 1
      have h1q := hyq 1
      simp only [w, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false] at h1p h1q
      have htri : |(p.2 : ℝ) / (2 * (m : ℝ)) - (q.2 : ℝ) / (2 * (m : ℝ))| ≤
          |y 1 - (p.2 : ℝ) / (2 * (m : ℝ))| + |y 1 - (q.2 : ℝ) / (2 * (m : ℝ))| := by
        have hsub : (p.2 : ℝ) / (2 * (m : ℝ)) - (q.2 : ℝ) / (2 * (m : ℝ)) =
            -((y 1 - (p.2 : ℝ) / (2 * (m : ℝ)))) + (y 1 - (q.2 : ℝ) / (2 * (m : ℝ))) := by ring
        rw [hsub]
        calc |-((y 1 - (p.2 : ℝ) / (2 * (m : ℝ)))) + (y 1 - (q.2 : ℝ) / (2 * (m : ℝ)))|
            ≤ |-((y 1 - (p.2 : ℝ) / (2 * (m : ℝ))))| + |y 1 - (q.2 : ℝ) / (2 * (m : ℝ))| :=
              abs_add_le _ _
          _ = |y 1 - (p.2 : ℝ) / (2 * (m : ℝ))| + |y 1 - (q.2 : ℝ) / (2 * (m : ℝ))| := by
              rw [abs_neg]
      have h3 : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 / (3 * (m : ℝ)) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
      linarith
  have hw_nonneg : ∀ p i, 0 ≤ w p i := fun p i => by
    dsimp [w]; split_ifs <;> positivity
  have hw_adj : ∀ p, (∀ i, 0 ≤ w p i) ∧ (∀ i, 0 ≤ (0 : Fin 2 → ℝ) i) ∧
      ∑ i : Fin 2, |w p i - (0 : Fin 2 → ℝ) i| ≤ 1 := by
    intro p
    refine ⟨hw_nonneg p, fun _ => le_rfl, ?_⟩
    rw [Fin.sum_univ_two]
    simp only [w, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, Pi.zero_apply,
      sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) / (2 * m)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.2 : ℝ) / (2 * m))]
    have h1 : (p.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast p.1.isLt.le
    have h2 : (p.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast p.2.isLt.le
    rw [← add_div, div_le_one (by positivity)]
    linarith
  have hlower : ∀ p : Fin m × Fin m,
      ENNReal.ofReal (η * Real.exp (-ε)) ≤ M 0 (B p) := by
    intro p
    have hacc_p := hAcc γ hγ_pos hγ_lt_one (w p) (hw_nonneg p)
    have hdp_p := hDP.2 (hw_adj p) (hB_meas p)
    simp only [ENNReal.ofReal_zero, add_zero] at hdp_p
    have h1 : ENNReal.ofReal η ≤ ENNReal.ofReal (Real.exp ε) * M 0 (B p) := by
      have h1γ : 1 - γ = η := by simp [γ]
      rw [h1γ] at hacc_p
      exact hacc_p.trans hdp_p
    have hmul : ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal η ≤
        ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * M 0 (B p)) := by
      gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one, one_mul, mul_comm (Real.exp (-ε)) η] at hmul
    exact hmul
  have := hDP.1 0
  have hsum_le : ∑ p : Fin m × Fin m, M 0 (B p) ≤ 1 := by
    rw [← measure_biUnion_finset (s := Finset.univ)
      (fun p _ q _ hpq => hB_disj hpq) (fun p _ => hB_meas p)]
    calc M 0 (⋃ p ∈ (Finset.univ : Finset (Fin m × Fin m)), B p)
        ≤ M 0 Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hcard : (Fintype.card (Fin m × Fin m) : ℝ) = (m : ℝ) ^ 2 := by
    simp [sq]
  have hbot : ENNReal.ofReal ((m : ℝ) ^ 2 * (η * Real.exp (-ε))) ≤ 1 := by
    calc ENNReal.ofReal ((m : ℝ) ^ 2 * (η * Real.exp (-ε)))
        = (Fintype.card (Fin m × Fin m) : ℝ≥0∞) * ENNReal.ofReal (η * Real.exp (-ε)) := by
          rw [← hcard, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ = ∑ _p : Fin m × Fin m, ENNReal.ofReal (η * Real.exp (-ε)) := by
          simp [Finset.sum_const]
      _ ≤ ∑ p : Fin m × Fin m, M 0 (B p) := Finset.sum_le_sum fun p _ => hlower p
      _ ≤ 1 := hsum_le
  have hreal : (m : ℝ) ^ 2 * (η * Real.exp (-ε)) ≤ 1 := by
    have h1 := @ENNReal.ofReal_le_ofReal_iff ((m : ℝ) ^ 2 * (η * Real.exp (-ε))) 1 zero_le_one
    rw [ENNReal.ofReal_one] at h1
    exact h1.mp hbot
  have hgt_one : 1 < (m : ℝ) ^ 2 * (η * Real.exp (-ε)) := by
    have hcalc : (m : ℝ) ^ 2 * (η * Real.exp (-ε)) = (m : ℝ) / (12 * K * Real.exp ε) := by
      simp only [η, Real.exp_neg]
      field_simp [hK.ne', hm_pos.ne', (Real.exp_pos ε).ne']
    rw [hcalc, one_lt_div (by positivity)]
    exact hm_gt_exp
  linarith

end GammaPackingCounterexample

end Papers.arxiv_2306_05916
