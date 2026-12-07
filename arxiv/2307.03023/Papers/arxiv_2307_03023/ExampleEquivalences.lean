module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.ExampleCosts
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Convex.Integral

/-!
# Section 5 Cost Equivalences, Support Dimension, and Agueh–Carlier $W_2$ Barycenters

This module completes the Section 5 (`\label{sec:examples}`) equivalence and characterization
claims of Nenna and Pegon (2024, `arXiv:2307.03023v3`):

* **Marginal-shift and positive-scaling equivalences**: `motZero_add_sum_marginal`,
  `motEps_add_sum_marginal`, `motEps_sub_motZero_add_sum_marginal`, `motZero_const_mul`,
  `motEps_const_mul`, together with exact minimizer equivalences.
* **Example 5.3 finite-second-moment equivalence**:
  `negativeHarmonicCost_sq_motZero_eq_neg_pairwise`,
  `negativeHarmonicCost_sq_motEps_eq_neg_pairwise`, and optimal-coupling equivalences between
  `negativeHarmonicCost (fun z ↦ ‖z‖^2)` and `-∑_{i < j} ‖x_i - x_j‖^2` under finite second
  moments of the marginals.
* **Example 5.3 hyperplane support characterization and $(m - 1) d$-dimensional witness**:
  `integral_negativeHarmonicCost_ge_and_eq_iff`,
  `isOptimal_negativeHarmonicCost_iff_support_subset`, and
  `exists_optimal_negativeHarmonicCost_full_support_dim`.
* **Example 5.4 concave quadratic equivalence, uniform barycenter equivalence, and
  Agueh–Carlier $W_2$ barycenter equivalence**: `gangboSwiechCost_motZero_eq_neg_norm_sum_sq`,
  `weightedBarycenterCost_uniform_motZero_eq`, `unweightedBarycenterCost_uniform_motZero_eq`,
  `weightedBarycenterCost_motZero_eq_iInf_wassersteinEDist`,
  `isMinOn_wassersteinBarycenter_map_of_isMinOn_motZero`, and
  `isFrechetBarycenter_two_iff_isMinOn_motZero`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

/-! ### General Marginal-Shift and Positive-Scaling Equivalences -/

section MarginalShiftAndScaling

private lemma integrable_eval_of_coupling {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {f : ∀ i, X i → ℝ}
    (hf : ∀ i, Integrable (f i) (μ i)) (i : Fin m) :
    Integrable (fun x : ∀ j, X j ↦ f i (x i)) γ := by
  have h1 : Integrable (f i) (γ.map (Function.eval i)) := hγ.marginal_eq i ▸ hf i
  exact (integrable_map_measure h1.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 h1

private lemma integrable_sum_eval_of_coupling {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {f : ∀ i, X i → ℝ}
    (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x : ∀ j, X j ↦ ∑ i, f i (x i)) γ :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_of_coupling hγ hf i

private lemma integrable_sum_eval_vec {m : ℕ} {X : Fin m → Type*} {E : Type*}
    [NormedAddCommGroup E] [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {f : ∀ i, X i → E}
    (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x : ∀ j, X j ↦ ∑ i, f i (x i)) γ :=
  integrable_finsetSum Finset.univ fun i _ ↦ by
    have h1 : Integrable (f i) (γ.map (Function.eval i)) := hγ.marginal_eq i ▸ hf i
    exact (integrable_map_measure h1.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).1 h1

private lemma integral_sum_eval_of_coupling {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {f : ∀ i, X i → ℝ}
    (hf : ∀ i, Integrable (f i) (μ i)) :
    (∫ x : ∀ j, X j, ∑ i, f i (x i) ∂γ) = ∑ i, ∫ y, f i y ∂μ i := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_eval_of_coupling hγ hf i]
  exact Finset.sum_congr rfl fun i _ ↦ hγ.integral_comp_eval i (hf i).aestronglyMeasurable

private lemma integral_sum_eval_vec {m : ℕ} {X : Fin m → Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {f : ∀ i, X i → E}
    (hf : ∀ i, Integrable (f i) (μ i)) :
    (∫ x : ∀ j, X j, ∑ i, f i (x i) ∂γ) = ∑ i, ∫ y, f i y ∂μ i := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    have h1 : Integrable (f i) (γ.map (Function.eval i)) := hγ.marginal_eq i ▸ hf i
    exact (integrable_map_measure h1.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).1 h1]
  exact Finset.sum_congr rfl fun i _ ↦ hγ.integral_comp_eval i (hf i).aestronglyMeasurable

private lemma sInf_add_shift {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) (a : ℝ) :
    sInf {w : ℝ | ∃ v ∈ S, w = v + a} = sInf S + a := by
  obtain ⟨b, hb⟩ := hbdd
  have hne' : {w : ℝ | ∃ v ∈ S, w = v + a}.Nonempty := by
    rcases hne with ⟨v, hv⟩
    exact ⟨v + a, v, hv, rfl⟩
  have hbdd' : BddBelow {w : ℝ | ∃ v ∈ S, w = v + a} :=
    ⟨b + a, by rintro _ ⟨v, hv, rfl⟩; linarith [hb hv]⟩
  have h1 : sInf {w : ℝ | ∃ v ∈ S, w = v + a} - a ≤ sInf S :=
    le_csInf hne fun v hv ↦ sub_le_iff_le_add.2 (csInf_le hbdd' ⟨v, hv, rfl⟩)
  have h2 : sInf S + a ≤ sInf {w : ℝ | ∃ v ∈ S, w = v + a} :=
    le_csInf hne' fun w ⟨v, hv, hw⟩ ↦ by subst hw; linarith [csInf_le ⟨b, hb⟩ hv]
  linarith

private lemma sInf_mul_pos_shift {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S)
    {a : ℝ} (ha : 0 < a) :
    sInf {w : ℝ | ∃ v ∈ S, w = a * v} = a * sInf S := by
  obtain ⟨b, hb⟩ := hbdd
  have hne' : {w : ℝ | ∃ v ∈ S, w = a * v}.Nonempty := by
    rcases hne with ⟨v, hv⟩
    exact ⟨a * v, v, hv, rfl⟩
  have hbdd' : BddBelow {w : ℝ | ∃ v ∈ S, w = a * v} :=
    ⟨a * b, by rintro _ ⟨v, hv, rfl⟩; exact mul_le_mul_of_nonneg_left (hb hv) ha.le⟩
  have h1 : sInf {w : ℝ | ∃ v ∈ S, w = a * v} / a ≤ sInf S :=
    le_csInf hne fun v hv ↦ (div_le_iff₀ ha).2 (by
      simpa only [mul_comm] using csInf_le hbdd' ⟨v, hv, rfl⟩)
  have h2 : a * sInf S ≤ sInf {w : ℝ | ∃ v ∈ S, w = a * v} :=
    le_csInf hne' fun w ⟨v, hv, hw⟩ ↦ by
      subst hw
      exact mul_le_mul_of_nonneg_left (csInf_le ⟨b, hb⟩ hv) ha.le
  have h1' : sInf {w : ℝ | ∃ v ∈ S, w = a * v} ≤ a * sInf S :=
    (div_le_iff₀ ha).1 h1 |>.trans_eq (mul_comm _ _)
  exact le_antisymm h1' h2

/-- Adding integrable marginal potentials `∑ i, f i (x i)` bounds the `motZero` objective set
below whenever the original cost `c` is bounded below by an integrable marginal sum. -/
theorem bddBelow_motZero_of_le {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ} (g : ∀ i, X i → ℝ)
    (hg : ∀ i, Integrable (g i) (μ i)) (hle : ∀ x, ∑ i, g i (x i) ≤ c x) :
    BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ} := by
  refine ⟨∑ i, ∫ y, g i y ∂μ i, ?_⟩
  rintro _ ⟨γ, hγ, hcγ, rfl⟩
  rw [← integral_sum_eval_of_coupling hγ hg]
  exact integral_mono (integrable_sum_eval_of_coupling hγ hg) hcγ hle

/-- Adding integrable marginal terms `∑ i, f i (x i)` shifts `motZero c μ` by
`∑ i, ∫ y, f i y ∂μ i`. -/
theorem motZero_add_sum_marginal {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ}
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}) :
    motZero (fun x ↦ c x + ∑ i, f i (x i)) μ = motZero c μ + ∑ i, ∫ y, f i y ∂μ i := by
  let S : Set ℝ := {v : ℝ | ∃ γ : Measure (∀ i, X i),
    TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}
  let A : ℝ := ∑ i, ∫ y, f i y ∂μ i
  have hneS : S.Nonempty := let ⟨γ, hγ, h⟩ := hne; ⟨∫ x, c x ∂γ, γ, hγ, h, rfl⟩
  have hset : {v : ℝ | ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable (fun x ↦ c x + ∑ i, f i (x i)) γ ∧
      v = ∫ x, (c x + ∑ i, f i (x i)) ∂γ} = {w : ℝ | ∃ v ∈ S, w = v + A} := by
    ext w
    constructor
    · rintro ⟨γ, hγ, hint, rfl⟩
      have hsf := integrable_sum_eval_of_coupling hγ hf
      have hc : Integrable c γ := (hint.sub hsf).congr
        (Eventually.of_forall fun x ↦ add_sub_cancel_right (c x) (∑ i, f i (x i)))
      refine ⟨∫ x, c x ∂γ, ⟨γ, hγ, hc, rfl⟩, ?_⟩
      rw [integral_add hc hsf, integral_sum_eval_of_coupling hγ hf]
    · rintro ⟨_, ⟨γ, hγ, hc, rfl⟩, rfl⟩
      have hsf := integrable_sum_eval_of_coupling hγ hf
      refine ⟨γ, hγ, hc.add hsf, ?_⟩
      rw [integral_add hc hsf, integral_sum_eval_of_coupling hγ hf]
  rw [motZero_def, motZero_def, hset]
  exact sInf_add_shift hneS hbdd A

/-- Optimal multi-marginal couplings for `motZero` are invariant under adding integrable
marginal terms `∑ i, f i (x i)`. -/
theorem isMinOn_motZero_add_sum_marginal_iff {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ}
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ})
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hc : Integrable c γ) :
    (Integrable (fun x ↦ c x + ∑ i, f i (x i)) γ ∧
      ∫ x, (c x + ∑ i, f i (x i)) ∂γ = motZero (fun x ↦ c x + ∑ i, f i (x i)) μ) ↔
      ∫ x, c x ∂γ = motZero c μ := by
  have hsf := integrable_sum_eval_of_coupling hγ hf
  have hint' : Integrable (fun x ↦ c x + ∑ i, f i (x i)) γ := hc.add hsf
  have heq : ∫ x, (c x + ∑ i, f i (x i)) ∂γ = ∫ x, c x ∂γ + ∑ i, ∫ y, f i y ∂μ i := by
    rw [integral_add hc hsf, integral_sum_eval_of_coupling hγ hf]
  rw [motZero_add_sum_marginal f hf hne hbdd, heq]
  constructor
  · intro ⟨_, h⟩; linarith
  · intro h; exact ⟨hint', by linarith⟩

/-- Adding integrable marginal terms `∑ i, f i (x i)` shifts `motEps c ε μ` by
`∑ i, ∫ y, f i y ∂μ i` for any `0 ≤ ε`. -/
theorem motEps_add_sum_marginal {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ}
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Integrable (f i) (μ i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable c γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}) :
    motEps (fun x ↦ c x + ∑ i, f i (x i)) ε μ = motEps c ε μ + ∑ i, ∫ y, f i y ∂μ i := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [motEps_zero, motEps_zero]
    exact motZero_add_sum_marginal f hf ⟨hne.choose, hne.choose_spec.1, hne.choose_spec.2.1⟩ hbdd
  · let S : Set ℝ := {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
      InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
      v = ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal}
    let A : ℝ := ∑ i, ∫ y, f i y ∂μ i
    have hneS : S.Nonempty := let ⟨γ, hγ, h, hkl⟩ := hne
      ⟨∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal, γ, hγ, h, hkl, rfl⟩
    obtain ⟨b, hb⟩ := hbdd
    have hbddS : BddBelow S := ⟨b, by
      rintro _ ⟨γ, hγ, hint, -, rfl⟩
      exact (hb ⟨γ, hγ, hint, rfl⟩).trans
        (le_add_of_nonneg_right (mul_nonneg hε_pos.le ENNReal.toReal_nonneg))⟩
    have hset : {v : ℝ | ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
        Integrable (fun x ↦ c x + ∑ i, f i (x i)) γ ∧
        InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
        v = ∫ x, (c x + ∑ i, f i (x i)) ∂γ +
          ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal} =
        {w : ℝ | ∃ v ∈ S, w = v + A} := by
      ext w
      constructor
      · rintro ⟨γ, hγ, hint, hkl, rfl⟩
        have hsf := integrable_sum_eval_of_coupling hγ hf
        have hc : Integrable c γ := (hint.sub hsf).congr
          (Eventually.of_forall fun x ↦ add_sub_cancel_right (c x) (∑ i, f i (x i)))
        refine ⟨_, ⟨γ, hγ, hc, hkl, rfl⟩, ?_⟩
        rw [integral_add hc hsf, integral_sum_eval_of_coupling hγ hf]
        dsimp only [A]
        ring
      · rintro ⟨_, ⟨γ, hγ, hc, hkl, rfl⟩, rfl⟩
        have hsf := integrable_sum_eval_of_coupling hγ hf
        refine ⟨γ, hγ, hc.add hsf, hkl, ?_⟩
        rw [integral_add hc hsf, integral_sum_eval_of_coupling hγ hf]
        dsimp only [A]
        ring
    rw [motEps_of_pos hε_pos, motEps_of_pos hε_pos, hset]
    exact sInf_add_shift hneS hbddS A

/-- Optimal entropic couplings for `motEps` are invariant under adding integrable marginal terms
`∑ i, f i (x i)`. -/
theorem isMinOn_motEps_add_sum_marginal_iff {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ}
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Integrable (f i) (μ i)) {ε : ℝ} (hε : 0 < ε)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable c γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ})
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) (hc : Integrable c γ) :
    ∫ x, (c x + ∑ i, f i (x i)) ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal =
      motEps (fun x ↦ c x + ∑ i, f i (x i)) ε μ ↔
      ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal = motEps c ε μ := by
  have hsf := integrable_sum_eval_of_coupling hγ hf
  have heq : ∫ x, (c x + ∑ i, f i (x i)) ∂γ = ∫ x, c x ∂γ + ∑ i, ∫ y, f i y ∂μ i := by
    rw [integral_add hc hsf, integral_sum_eval_of_coupling hγ hf]
  rw [motEps_add_sum_marginal f hf hε.le hne hbdd, heq]
  constructor <;> intro h <;> linarith

/-- The entropic convergence gap `motEps c ε μ - motZero c μ` is invariant under adding
integrable marginal terms `∑ i, f i (x i)`. -/
theorem motEps_sub_motZero_add_sum_marginal {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ}
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Integrable (f i) (μ i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable c γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}) :
    motEps (fun x ↦ c x + ∑ i, f i (x i)) ε μ -
        motZero (fun x ↦ c x + ∑ i, f i (x i)) μ =
      motEps c ε μ - motZero c μ := by
  rw [motEps_add_sum_marginal f hf hε hne hbdd,
    motZero_add_sum_marginal f hf ⟨hne.choose, hne.choose_spec.1, hne.choose_spec.2.1⟩ hbdd]
  ring

/-- Multiplying a cost `c` by a positive scalar `a > 0` multiplies `motZero c μ` by `a`. -/
theorem motZero_const_mul {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ} {a : ℝ} (ha : 0 < a)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}) :
    motZero (fun x ↦ a * c x) μ = a * motZero c μ := by
  let S : Set ℝ := {v : ℝ | ∃ γ : Measure (∀ i, X i),
    TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}
  have hneS : S.Nonempty := let ⟨γ, hγ, h⟩ := hne; ⟨∫ x, c x ∂γ, γ, hγ, h, rfl⟩
  have hset : {v : ℝ | ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable (fun x ↦ a * c x) γ ∧ v = ∫ x, a * c x ∂γ} =
      {w : ℝ | ∃ v ∈ S, w = a * v} := by
    ext w
    constructor
    · rintro ⟨γ, hγ, hint, rfl⟩
      have hc : Integrable c γ := (integrable_const_mul_iff ha.ne'.isUnit c).1 hint
      exact ⟨∫ x, c x ∂γ, ⟨γ, hγ, hc, rfl⟩, integral_const_mul a c⟩
    · rintro ⟨_, ⟨γ, hγ, hc, rfl⟩, rfl⟩
      exact ⟨γ, hγ, hc.const_mul a, (integral_const_mul a c).symm⟩
  rw [motZero_def, motZero_def, hset]
  exact sInf_mul_pos_shift hneS hbdd ha

/-- Optimal multi-marginal couplings for `motZero` are invariant under multiplying `c` by
`a > 0`. -/
theorem isMinOn_motZero_const_mul_iff {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ} {a : ℝ} (ha : 0 < a)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ})
    {γ : Measure (∀ i, X i)} :
    (Integrable (fun x ↦ a * c x) γ ∧ ∫ x, a * c x ∂γ = motZero (fun x ↦ a * c x) μ) ↔
      (Integrable c γ ∧ ∫ x, c x ∂γ = motZero c μ) := by
  rw [integrable_const_mul_iff ha.ne'.isUnit c, integral_const_mul a c,
    motZero_const_mul ha hne hbdd]
  exact and_congr_right fun _ ↦ mul_right_inj' ha.ne'

/-- Multiplying `c` by `a > 0` satisfies `motEps (a * c) ε μ = a * motEps c (ε / a) μ`
for `0 ≤ ε`. -/
theorem motEps_const_mul {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ} {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 ≤ ε)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable c γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ}) :
    motEps (fun x ↦ a * c x) ε μ = a * motEps c (ε / a) μ := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · rw [zero_div, motEps_zero, motEps_zero]
    exact motZero_const_mul ha ⟨hne.choose, hne.choose_spec.1, hne.choose_spec.2.1⟩ hbdd
  · have hεa : 0 < ε / a := div_pos hε_pos ha
    let S : Set ℝ := {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
      InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
      v = ∫ x, c x ∂γ + (ε / a) * (InformationTheory.klDiv γ (Measure.pi μ)).toReal}
    have hneS : S.Nonempty := let ⟨γ, hγ, h, hkl⟩ := hne
      ⟨∫ x, c x ∂γ + (ε / a) * (InformationTheory.klDiv γ (Measure.pi μ)).toReal,
        γ, hγ, h, hkl, rfl⟩
    obtain ⟨b, hb⟩ := hbdd
    have hbddS : BddBelow S := ⟨b, by
      rintro _ ⟨γ, hγ, hint, -, rfl⟩
      exact (hb ⟨γ, hγ, hint, rfl⟩).trans
        (le_add_of_nonneg_right (mul_nonneg hεa.le ENNReal.toReal_nonneg))⟩
    have hset : {v : ℝ | ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
        Integrable (fun x ↦ a * c x) γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤ ∧
        v = ∫ x, a * c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal} =
        {w : ℝ | ∃ v ∈ S, w = a * v} := by
      ext w
      constructor
      · rintro ⟨γ, hγ, hint, hkl, rfl⟩
        have hc : Integrable c γ := (integrable_const_mul_iff ha.ne'.isUnit c).1 hint
        refine ⟨_, ⟨γ, hγ, hc, hkl, rfl⟩, ?_⟩
        rw [integral_const_mul a c]
        field_simp [ha.ne']
      · rintro ⟨_, ⟨γ, hγ, hc, hkl, rfl⟩, rfl⟩
        refine ⟨γ, hγ, hc.const_mul a, hkl, ?_⟩
        rw [integral_const_mul a c]
        field_simp [ha.ne']
    rw [motEps_of_pos hε_pos, motEps_of_pos hεa, hset]
    exact sInf_mul_pos_shift hneS hbddS ha

/-- Optimal entropic couplings satisfy `∫ (a * c) + ε KL = motEps (a * c) ε μ` if and only if
`∫ c + (ε / a) KL = motEps c (ε / a) μ` for `0 < a` and `0 < ε`. -/
theorem isMinOn_motEps_const_mul_iff {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {c : (∀ i, X i) → ℝ} {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε)
    (hne : ∃ γ : Measure (∀ i, X i), TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable c γ ∧ InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤)
    (hbdd : BddBelow {v : ℝ | ∃ γ : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧ v = ∫ x, c x ∂γ})
    {γ : Measure (∀ i, X i)} :
    (Integrable (fun x ↦ a * c x) γ ∧
      ∫ x, a * c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal =
        motEps (fun x ↦ a * c x) ε μ) ↔
      (Integrable c γ ∧
        ∫ x, c x ∂γ + (ε / a) * (InformationTheory.klDiv γ (Measure.pi μ)).toReal =
          motEps c (ε / a) μ) := by
  rw [integrable_const_mul_iff ha.ne'.isUnit c, integral_const_mul a c,
    motEps_const_mul ha hε.le hne hbdd]
  refine and_congr_right fun _ ↦ ?_
  have hmul : a * ∫ x, c x ∂γ + ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal =
      a * (∫ x, c x ∂γ + (ε / a) * (InformationTheory.klDiv γ (Measure.pi μ)).toReal) := by
    field_simp [ha.ne']
  rw [hmul]
  exact mul_right_inj' ha.ne'

end MarginalShiftAndScaling

/-! ### Example 5.3: Finite-Second-Moment Equivalence and Support Characterization -/

section Example53Equivalence

private lemma integrable_negativeHarmonicCost_sq {m d : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    Integrable (negativeHarmonicCost (m := m) (d := d) fun z ↦ ‖z‖ ^ 2) γ := by
  have hdom : Integrable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
      (m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2) γ :=
    (integrable_sum_eval_of_coupling hγ h2nd).const_mul (m : ℝ)
  have hcont : Continuous (negativeHarmonicCost (m := m) (d := d) fun z ↦ ‖z‖ ^ 2) := by
    rw [negativeHarmonicCost_def]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i).norm.pow 2
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by rw [negativeHarmonicCost_apply]; positivity),
    negativeHarmonicCost_apply, norm_sum_sq_eq]
  linarith [gangboSwiechCost_nonneg x, show gangboSwiechCost x =
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ‖x i - x j‖ ^ 2 from gangboSwiechCost_apply x]

private lemma neg_pairwise_eq_negativeHarmonicCost_sq {m d : ℕ} :
    (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
        -∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2) =
      fun x ↦ negativeHarmonicCost (fun z ↦ ‖z‖ ^ 2) x +
        ∑ i : Fin m, (-(m : ℝ) * ‖x i‖ ^ 2) := by
  ext x
  rw [← gangboSwiechCost_eq_sum_lt x, gangboSwiechCost_eq_sub_norm_sum_sq x,
    negativeHarmonicCost_apply, ← Finset.mul_sum]
  ring

private lemma bddBelow_negativeHarmonicCost_sq {m d : ℕ}
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    BddBelow {v : ℝ | ∃ γ : Measure (Fin m → EuclideanSpace ℝ (Fin d)),
      TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable (negativeHarmonicCost (m := m) (d := d) fun z ↦ ‖z‖ ^ 2) γ ∧
      v = ∫ x, negativeHarmonicCost (fun z ↦ ‖z‖ ^ 2) x ∂γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, _, _, rfl⟩
  exact integral_nonneg fun x ↦ show 0 ≤ negativeHarmonicCost (fun z ↦ ‖z‖ ^ 2) x by
    rw [negativeHarmonicCost_apply]; positivity

/-- **Example 5.3 finite-second-moment equivalence (`motZero`)**: when all marginals `μ i` have
finite second moments, `negativeHarmonicCost (fun z ↦ ‖z‖^2)` equals
`-∑_{i < j} ‖x_i - x_j‖^2 + m ∑_i ‖x_i‖^2`, shifting `motZero` by `m ∑_i ∫ ‖y‖^2 dμ_i`. -/
theorem negativeHarmonicCost_sq_motZero_eq_neg_pairwise {m d : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i)) :
    motZero (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
        -∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2) μ =
      motZero (negativeHarmonicCost fun z ↦ ‖z‖ ^ 2) μ -
        (m : ℝ) * ∑ i : Fin m, ∫ y, ‖y‖ ^ 2 ∂μ i := by
  let f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ y ↦ -(m : ℝ) * ‖y‖ ^ 2
  have hf : ∀ i, Integrable (f i) (μ i) := fun i ↦ (h2nd i).const_mul _
  have hpi := integrable_negativeHarmonicCost_sq h2nd (TauCeti.Measure.isMultiCoupling_pi μ)
  rw [neg_pairwise_eq_negativeHarmonicCost_sq, motZero_add_sum_marginal f hf
    ⟨Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ, hpi⟩
    (bddBelow_negativeHarmonicCost_sq μ)]
  have hf_sum : ∑ i : Fin m, ∫ y, f i y ∂μ i = -(m : ℝ) * ∑ i : Fin m, ∫ y, ‖y‖ ^ 2 ∂μ i := by
    simp_rw [f, integral_const_mul, ← Finset.mul_sum]
  rw [hf_sum]
  ring

/-- **Example 5.3 finite-second-moment equivalence (`motEps`)**: under finite second moments and
`0 ≤ ε`, `motEps` for `-∑_{i < j} ‖x_i - x_j‖^2` equals `motEps` for
`negativeHarmonicCost (fun z ↦ ‖z‖^2)` minus `m ∑_i ∫ ‖y‖^2 dμ_i`. -/
theorem negativeHarmonicCost_sq_motEps_eq_neg_pairwise {m d : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    motEps (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
        -∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2) ε μ =
      motEps (negativeHarmonicCost fun z ↦ ‖z‖ ^ 2) ε μ -
        (m : ℝ) * ∑ i : Fin m, ∫ y, ‖y‖ ^ 2 ∂μ i := by
  let f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ y ↦ -(m : ℝ) * ‖y‖ ^ 2
  have hf : ∀ i, Integrable (f i) (μ i) := fun i ↦ (h2nd i).const_mul _
  have hpi := integrable_negativeHarmonicCost_sq h2nd (TauCeti.Measure.isMultiCoupling_pi μ)
  rw [neg_pairwise_eq_negativeHarmonicCost_sq, motEps_add_sum_marginal f hf hε
    ⟨Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ, hpi, by simp⟩
    (bddBelow_negativeHarmonicCost_sq μ)]
  have hf_sum : ∑ i : Fin m, ∫ y, f i y ∂μ i = -(m : ℝ) * ∑ i : Fin m, ∫ y, ‖y‖ ^ 2 ∂μ i := by
    simp_rw [f, integral_const_mul, ← Finset.mul_sum]
  rw [hf_sum]
  ring

/-- **Example 5.3 optimal coupling equivalence**: under finite second moments, a coupling `γ`
minimizes `motZero` for `-∑_{i < j} ‖x_i - x_j‖^2` if and only if it minimizes `motZero` for
`negativeHarmonicCost (fun z ↦ ‖z‖^2)`. -/
theorem isMinOn_negativeHarmonicCost_sq_iff_neg_pairwise {m d : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    ∫ x, (-∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2) ∂γ =
        motZero (fun x ↦
          -∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖x i - x j‖ ^ 2) μ ↔
      ∫ x, negativeHarmonicCost (fun z ↦ ‖z‖ ^ 2) x ∂γ =
        motZero (negativeHarmonicCost fun z ↦ ‖z‖ ^ 2) μ := by
  let f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ y ↦ -(m : ℝ) * ‖y‖ ^ 2
  have hf : ∀ i, Integrable (f i) (μ i) := fun i ↦ (h2nd i).const_mul _
  have hc₀γ := integrable_negativeHarmonicCost_sq h2nd hγ
  have hpi := integrable_negativeHarmonicCost_sq h2nd (TauCeti.Measure.isMultiCoupling_pi μ)
  rw [neg_pairwise_eq_negativeHarmonicCost_sq]
  have hiff := isMinOn_motZero_add_sum_marginal_iff f hf
    ⟨Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ, hpi⟩
    (bddBelow_negativeHarmonicCost_sq μ) hγ hc₀γ
  exact ⟨fun h ↦ hiff.1 ⟨hc₀γ.add (integrable_sum_eval_of_coupling hγ hf), h⟩,
    fun h ↦ (hiff.2 h).2⟩

/-- **Strict Jensen characterization for Example 5.3**: for `h ∈ C^2(ℝ^d)` with `D^2 h > 0`
and integrable-mean probability marginals `μ i`, every coupling `γ` integrating
`negativeHarmonicCost h` satisfies `h (∑ i, ∫ y, y ∂μ i) ≤ ∫ negativeHarmonicCost h ∂γ`, with
equality if and only if `γ.support ⊆ {x | ∑ i, x i = ∑ i, ∫ y, y ∂μ i}`. -/
theorem integral_negativeHarmonicCost_ge_and_eq_iff {m d : ℕ} [NeZero m]
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h1st : ∀ i, Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (μ i))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_pos : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) z u u)
    {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hint : Integrable (negativeHarmonicCost h) γ) :
    h (∑ i : Fin m, ∫ y, y ∂μ i) ≤ ∫ x, negativeHarmonicCost h x ∂γ ∧
      (∫ x, negativeHarmonicCost h x ∂γ = h (∑ i : Fin m, ∫ y, y ∂μ i) ↔
        γ.support ⊆ {x : Fin m → EuclideanSpace ℝ (Fin d) |
          ∑ i : Fin m, x i = ∑ i : Fin m, ∫ y, y ∂μ i}) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hsconv : StrictConvexOn ℝ Set.univ h :=
    Convex.strictConvexOn_of_hessian_pos isOpen_univ convex_univ hh.contDiffOn fun z _ ↦ hh_pos z
  have hsum_int : Integrable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ i, x i) γ :=
    integrable_sum_eval_vec hγ (f := fun _ ↦ id) h1st
  have hmean : ∫ x : Fin m → EuclideanSpace ℝ (Fin d), (∑ i, x i) ∂γ = ∑ i, ∫ y, y ∂μ i :=
    integral_sum_eval_vec hγ (f := fun _ ↦ id) h1st
  have havg : ⨍ x : Fin m → EuclideanSpace ℝ (Fin d), (∑ i, x i) ∂γ = ∑ i, ∫ y, y ∂μ i := by
    rw [average_eq_integral, hmean]
  have havg_h :
      ⨍ x, h (∑ i, x i) ∂γ = ∫ x, negativeHarmonicCost h x ∂γ := by
    rw [average_eq_integral]
    simp only [negativeHarmonicCost_apply]
  have hjensen := hsconv.convexOn.map_integral_le hh.continuous.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hsum_int hint
  rw [hmean] at hjensen
  refine ⟨hjensen, ?_⟩
  let S : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {x | ∑ i : Fin m, x i = ∑ i : Fin m, ∫ y, y ∂μ i}
  have hS_closed : IsClosed S := isClosed_eq
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
  constructor
  · intro heq
    have hstrict := hsconv.ae_eq_const_or_map_average_lt hh.continuous.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hsum_int hint
    rw [havg, havg_h] at hstrict
    have hae : (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ i, x i) =ᵐ[γ]
        Function.const _ (∑ i, ∫ y, y ∂μ i) := by
      rcases hstrict with hae | hlt
      · exact hae
      · exact absurd heq hlt.ne'
    have hnull : γ Sᶜ = 0 := by
      simpa only [Set.compl_def, Set.mem_ofPred_eq, S, Function.const_apply] using ae_iff.1 hae
    intro x hx
    by_contra hxS
    exact (Measure.notMem_support_iff.2
      (Filter.eventually_smallSets.2 ⟨Sᶜ, hS_closed.isOpen_compl.mem_nhds hxS,
        fun V hV ↦ measure_mono_null hV hnull⟩)) hx
  · intro hsupp
    have hae : ∀ᵐ x ∂γ, ∑ i : Fin m, x i = ∑ i : Fin m, ∫ y, y ∂μ i :=
      (ae_iff.2 (measure_mono_null (Set.compl_subset_compl.mpr hsupp)
        Measure.measure_compl_support)).mono fun x hx ↦ hx
    have hae_cost : negativeHarmonicCost h =ᵐ[γ] fun _ ↦ h (∑ i, ∫ y, y ∂μ i) :=
      hae.mono fun x hx ↦ by rw [negativeHarmonicCost_apply, hx]
    rw [integral_congr_ae hae_cost, integral_const, probReal_univ, one_smul]

/-- **Hyperplane support optimality characterization (Example 5.3)**: if `μ i` are compactly
supported on `K i` and admit at least one coupling `γ_const` supported on `{x | ∑ i, x i = l}`,
then `motZero (negativeHarmonicCost h) μ = h l`, and any coupling `γ` is optimal for
`motZero (negativeHarmonicCost h) μ` if and only if `γ.support ⊆ {x | ∑ i, x i = l}`. -/
theorem isOptimal_negativeHarmonicCost_iff_support_subset {m d : ℕ} [NeZero m]
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_pos : ∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) z u u)
    {l : EuclideanSpace ℝ (Fin d)}
    {γ_const : Measure (Fin m → EuclideanSpace ℝ (Fin d))}
    (hγ_const : TauCeti.Measure.IsMultiCoupling γ_const μ)
    (hγ_supp : γ_const.support ⊆ {x : Fin m → EuclideanSpace ℝ (Fin d) | ∑ i, x i = l}) :
    l = ∑ i : Fin m, ∫ y, y ∂μ i ∧
      motZero (negativeHarmonicCost h) μ = h l ∧
      ∀ {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))},
        TauCeti.Measure.IsMultiCoupling γ μ →
        (Integrable (negativeHarmonicCost h) γ ∧
          ∫ x, negativeHarmonicCost h x ∂γ = motZero (negativeHarmonicCost h) μ ↔
          γ.support ⊆ {x : Fin m → EuclideanSpace ℝ (Fin d) | ∑ i, x i = l}) := by
  have h1st : ∀ i, Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (μ i) := by
    intro i
    obtain ⟨B, hB⟩ := (hK i).exists_bound_of_continuousOn continuous_id.continuousOn
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (hμK i))]
    exact Integrable.of_bound continuous_id.aestronglyMeasurable (max B 0)
      ((ae_restrict_mem (hK i).isClosed.measurableSet).mono fun y hy ↦
        (hB y hy).trans (le_max_left _ _))
  have hc_cont : Continuous (negativeHarmonicCost (m := m) (d := d) h) := by
    rw [negativeHarmonicCost_def]
    exact hh.continuous.comp (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
  have hhint : ∀ {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))},
      TauCeti.Measure.IsMultiCoupling γ μ → Integrable (negativeHarmonicCost h) γ :=
    fun hγ ↦ integrable_of_continuousOn_support hK hμK hc_cont.continuousOn hγ
  have : IsProbabilityMeasure γ_const := hγ_const.isProbabilityMeasure 0
  have hae_const : ∀ᵐ x ∂γ_const, ∑ i : Fin m, x i = l :=
    (ae_iff.2 (measure_mono_null (Set.compl_subset_compl.mpr hγ_supp)
      Measure.measure_compl_support)).mono fun x hx ↦ hx
  have hl_eq : l = ∑ i : Fin m, ∫ y, y ∂μ i := by
    have hsum := integral_sum_eval_vec hγ_const (f := fun _ ↦ id) h1st
    have hae_id : (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ i, id (x i)) =ᵐ[γ_const]
        fun _ ↦ l := hae_const
    rw [integral_congr_ae hae_id, integral_const, probReal_univ, one_smul] at hsum
    simpa only [id_eq] using hsum
  have hmot_eq : motZero (negativeHarmonicCost h) μ = h l := by
    refine le_antisymm ?_ (le_csInf ?_ ?_)
    · have hle := motZero_le_integral_of_continuousOn hK hμK hc_cont.continuousOn hγ_const
      have hae_val : negativeHarmonicCost h =ᵐ[γ_const] fun _ ↦ h l :=
        hae_const.mono fun x hx ↦ by rw [negativeHarmonicCost_apply, hx]
      rw [integral_congr_ae hae_val, integral_const, probReal_univ, one_smul] at hle
      exact hle
    · exact ⟨_, γ_const, hγ_const, hhint hγ_const, rfl⟩
    · rintro _ ⟨γ, hγ, hintγ, rfl⟩
      rw [hl_eq]
      exact (integral_negativeHarmonicCost_ge_and_eq_iff h1st hh hh_pos hγ hintγ).1
  refine ⟨hl_eq, hmot_eq, fun {γ} hγ ↦ ?_⟩
  have hiff := (integral_negativeHarmonicCost_ge_and_eq_iff h1st hh hh_pos hγ (hhint hγ)).2
  rw [← hl_eq, ← hmot_eq] at hiff
  exact ⟨fun ⟨_, heq⟩ ↦ hiff.1 heq, fun hsub ↦ ⟨hhint hγ, hiff.2 hsub⟩⟩

/-- **Example 5.3 $(m - 1) d$-dimensional optimal coupling witness**: for every `2 ≤ m` and `d : ℕ`,
there exist compactly supported probability marginals `μ i` on `ℝ^d` and an optimal coupling `γ₀`
supported on `{x | ∑ i, x i = 0}` with Hausdorff dimension `dimH (γ₀.support) = (m - 1) * d` for
every strictly convex `h ∈ C^2(ℝ^d)`. -/
theorem exists_optimal_negativeHarmonicCost_full_support_dim {m d : ℕ} (hm : 2 ≤ m) :
    ∃ (K : Fin m → Set (EuclideanSpace ℝ (Fin d)))
      (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
      (γ₀ : Measure (Fin m → EuclideanSpace ℝ (Fin d))),
      (∀ i, IsCompact (K i)) ∧ (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i, μ i (K i)ᶜ = 0) ∧ TauCeti.Measure.IsMultiCoupling γ₀ μ ∧
      (∀ x ∈ γ₀.support, ∑ i : Fin m, x i = 0) ∧
      dimH γ₀.support = (((m - 1) * d : ℕ) : ℝ≥0∞) ∧
      (∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 h →
        (∀ z u : EuclideanSpace ℝ (Fin d), u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) z u u) →
        Integrable (negativeHarmonicCost h) γ₀ ∧
          ∫ x, negativeHarmonicCost h x ∂γ₀ = motZero (negativeHarmonicCost h) μ) := by
  have : NeZero m := ⟨by omega⟩
  let E := Fin (m - 1) → EuclideanSpace ℝ (Fin d)
  let F := Fin m → EuclideanSpace ℝ (Fin d)
  let T_lin : E →ₗ[ℝ] F :=
    { toFun := fun y i ↦ if hi : i.1 < m - 1 then y ⟨i.1, hi⟩ else -∑ j : Fin (m - 1), y j
      map_add' := fun y₁ y₂ ↦ by
        funext i
        dsimp only [E, F]
        by_cases hi : i.1 < m - 1
        · simp [hi]
        · simp [hi, Finset.sum_add_distrib, add_comm]
      map_smul' := fun r y ↦ by
        funext i
        dsimp only [E, F]
        by_cases hi : i.1 < m - 1
        · simp [hi]
        · simp [hi, Finset.smul_sum] }
  let P_lin : F →ₗ[ℝ] E :=
    { toFun := fun x j ↦ x ⟨j.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T : E →L[ℝ] F := LinearMap.toContinuousLinearMap T_lin
  let P : F →L[ℝ] E := LinearMap.toContinuousLinearMap P_lin
  have hPT : ∀ y : E, P (T y) = y := fun y ↦ by
    ext ⟨j, hj⟩ k
    simp [P, T, P_lin, T_lin, hj]
  have hsumT : ∀ y : E, ∑ i : Fin m, T y i = 0 := by
    intro y
    let last : Fin m := ⟨m - 1, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
    have hlast : T y last = -∑ j : Fin (m - 1), y j := by
      simp [T, T_lin, last]
    have hrest : ∑ i ∈ Finset.univ.erase last, T y i = ∑ j : Fin (m - 1), y j := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
          have hne := (Finset.mem_erase.mp hi).1
          have : i.1 ≠ m - 1 := fun hval ↦ hne (Fin.ext hval)
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) hab))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr
          ⟨fun hval ↦ by have := congrArg Fin.val hval; simp [last] at this; omega,
            Finset.mem_univ _⟩, rfl⟩)
        (fun i hi ↦ by
          have hne := (Finset.mem_erase.mp hi).1
          have hi_lt : i.1 < m - 1 := by
            have : i.1 ≠ m - 1 := fun hval ↦ hne (Fin.ext hval)
            omega
          simp [T, T_lin, hi_lt])
    rw [hlast, hrest, neg_add_cancel]
  let ν : Measure E := Measure.pi fun _ : Fin (m - 1) ↦ uniformUnitBallMeasure d
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let B_E : Set E := Set.univ.pi fun _ : Fin (m - 1) ↦ Metric.closedBall 0 1
  have hB_E_comp : IsCompact B_E := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hB_E_null : ν B_Eᶜ = 0 := by
    have hmeas : MeasurableSet B_E :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
    rw [MeasureTheory.prob_compl_eq_zero_iff hmeas]
    dsimp only [ν, B_E]
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun _ _ ↦
      (MeasureTheory.prob_compl_eq_zero_iff measurableSet_closedBall).1
        (uniformUnitBallMeasure_compl_closedBall_eq_zero d)
  have hsupp_ν_sub : ν.support ⊆ B_E :=
    support_subset_univ_pi_of_isClosed (fun _ ↦ Metric.isClosed_closedBall) hB_E_null
  have hopen_ball : Set.univ.pi (fun _ : Fin (m - 1) ↦ Metric.ball 0 (1 : ℝ)) ⊆ ν.support := by
    intro y hy
    by_contra hy_nsupp
    rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hy_nsupp
    obtain ⟨U0, hU0_nhds, hU0_null⟩ := hy_nsupp
    obtain ⟨U, hU_sub, hU, hyU⟩ := mem_nhds_iff.mp hU0_nhds
    have hU_null : ν U = 0 := hU0_null U hU_sub
    have hopenU : IsOpen (U ∩ Set.univ.pi fun _ : Fin (m - 1) ↦ Metric.ball 0 (1 : ℝ)) :=
      hU.inter (isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball)
    have hyU' : y ∈ U ∩ Set.univ.pi fun _ : Fin (m - 1) ↦ Metric.ball 0 (1 : ℝ) := ⟨hyU, hy⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenU y hyU'
    have hbox_sub : Set.univ.pi (fun i ↦ Metric.ball (y i) r) ⊆
        U ∩ Set.univ.pi fun _ : Fin (m - 1) ↦ Metric.ball 0 (1 : ℝ) := fun z hz ↦
      hr_sub ((dist_pi_lt_iff hr_pos).mpr fun i ↦ hz i (Set.mem_univ i))
    have hpos_ball : ∀ i : Fin (m - 1),
        0 < uniformUnitBallMeasure d (Metric.ball (y i) r ∩ Metric.ball 0 1) := by
      intro i
      have hne : (Metric.ball (y i) r ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
        ⟨y i, Metric.mem_ball_self hr_pos, hy i (Set.mem_univ i)⟩
      have hopen_int :
          IsOpen (Metric.ball (y i) r ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      have hvol_pos :
          0 < volume (Metric.ball (y i) r ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        hopen_int.measure_pos volume hne
      rw [uniformUnitBallMeasure_apply, Measure.restrict_apply hopen_int.measurableSet]
      have hsub : Metric.ball (y i) r ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
          (Metric.ball (y i) r ∩ Metric.ball 0 1) ∩ Metric.closedBall 0 1 := fun z hz ↦
        ⟨hz, Metric.ball_subset_closedBall hz.2⟩
      have hvol_pos' :
          0 < volume ((Metric.ball (y i) r ∩ Metric.ball 0 1) ∩ Metric.closedBall 0 1) :=
        lt_of_lt_of_le hvol_pos (measure_mono hsub)
      have hinv_pos : 0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ :=
        ENNReal.inv_pos.mpr
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
      exact pos_iff_ne_zero.mpr (mul_ne_zero hinv_pos.ne' hvol_pos'.ne')
    have hpi_pos : 0 < ν (Set.univ.pi fun i ↦ Metric.ball (y i) r ∩ Metric.ball 0 1) := by
      dsimp only [ν]
      rw [Measure.pi_pi]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos_ball i).ne')
    have hbox_le : Set.univ.pi (fun i ↦ Metric.ball (y i) r ∩ Metric.ball 0 1) ⊆ U :=
      fun z hz ↦ (hbox_sub fun i _ ↦ (hz i (Set.mem_univ i)).1).1
    exact (lt_of_lt_of_le hpi_pos (measure_mono hbox_le)).ne' hU_null
  have hsupp_ν_eq : ν.support = B_E := by
    refine le_antisymm hsupp_ν_sub fun y hy ↦ ?_
    have hcl : y ∈ closure (Set.univ.pi fun _ : Fin (m - 1) ↦
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [closure_pi_set]
      intro i _
      have hcb := closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero
      rw [hcb]
      exact hy i (Set.mem_univ i)
    exact Measure.isClosed_support.closure_subset_iff.mpr hopen_ball hcl
  let γ₀ : Measure F := ν.map T
  let K : Fin m → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    if i.1 < m - 1 then Metric.closedBall 0 1 else Metric.closedBall 0 (m - 1 : ℝ)
  let μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ γ₀.map (Function.eval i)
  have hγ₀_prob : IsProbabilityMeasure γ₀ := ⟨by
    rw [Measure.map_apply T.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ ⟨by
    rw [Measure.map_apply (continuous_apply i).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hK_comp : ∀ i, IsCompact (K i) := fun i ↦ by
    by_cases hi : i.1 < m - 1 <;> simp [K, hi, isCompact_closedBall]
  have hT_mem_K : ∀ y ∈ B_E, T y ∈ Set.univ.pi K := fun y hy i _ ↦ by
    by_cases hi : i.1 < m - 1
    · simpa [K, hi, T, T_lin] using hy ⟨i.1, hi⟩ (Set.mem_univ _)
    · simp only [hi, ↓reduceIte, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, ↓reduceDIte, Metric.mem_closedBall, dist_zero_right, norm_neg, K, T, T_lin]
      calc ‖∑ j : Fin (m - 1), y j‖
          ≤ ∑ j : Fin (m - 1), ‖y j‖ := norm_sum_le Finset.univ y
        _ ≤ ∑ _j : Fin (m - 1), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [Metric.mem_closedBall, dist_zero_right] using hy j (Set.mem_univ _)
        _ = (m - 1 : ℝ) := by
            simp [Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ m)]
  have hγ₀K : γ₀ (Set.univ.pi K)ᶜ = 0 := by
    rw [Measure.map_apply T.continuous.measurable
      (MeasurableSet.univ_pi fun i ↦ (hK_comp i).measurableSet).compl]
    exact measure_mono_null (fun y hy ↦ fun hyB ↦ hy (hT_mem_K y hyB)) hB_E_null
  have hμK : ∀ i, μ i (K i)ᶜ = 0 := fun i ↦ by
    rw [Measure.map_apply (measurable_pi_apply i) (hK_comp i).measurableSet.compl]
    exact measure_mono_null
      (show Function.eval i ⁻¹' (K i)ᶜ ⊆ (Set.univ.pi K)ᶜ from
        fun x hx hxpi ↦ hx (hxpi i (Set.mem_univ _)))
      hγ₀K
  have hsupp_γ₀ : γ₀.support = T '' B_E := by
    have hclosed_TB : IsClosed (T '' B_E) := (hB_E_comp.image T.continuous).isClosed
    have hγ₀_TB : γ₀ (T '' B_E)ᶜ = 0 := by
      rw [Measure.map_apply T.continuous.measurable hclosed_TB.isOpen_compl.measurableSet]
      exact measure_mono_null
        (show T ⁻¹' (T '' B_E)ᶜ ⊆ B_Eᶜ from fun y hy hyB ↦ hy ⟨y, hyB, rfl⟩)
        hB_E_null
    refine le_antisymm ?_ ?_
    · intro x hx
      by_contra hxTB
      exact (Measure.notMem_support_iff.2
        (Filter.eventually_smallSets.2 ⟨(T '' B_E)ᶜ, hclosed_TB.isOpen_compl.mem_nhds hxTB,
          fun V hV ↦ measure_mono_null hV hγ₀_TB⟩)) hx
    · rintro _ ⟨y, hyB, rfl⟩
      by_contra hy_nsupp
      rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hy_nsupp
      obtain ⟨U0, hU0_nhds, hU0_null⟩ := hy_nsupp
      obtain ⟨U, hU_sub, hU, hyU⟩ := mem_nhds_iff.mp hU0_nhds
      have hU_null : γ₀ U = 0 := hU0_null U hU_sub
      have hpre_open : IsOpen (T ⁻¹' U) := hU.preimage T.continuous
      have hsupp_y : y ∈ ν.support := hsupp_ν_eq ▸ hyB
      rw [Measure.mem_support_iff, Filter.frequently_smallSets] at hsupp_y
      obtain ⟨V, hVU, hV_pos⟩ := hsupp_y (T ⁻¹' U) (hpre_open.mem_nhds hyU)
      have hpre_pos : 0 < ν (T ⁻¹' U) := lt_of_lt_of_le hV_pos (measure_mono hVU)
      rw [Measure.map_apply T.continuous.measurable hU.measurableSet] at hU_null
      exact hpre_pos.ne' hU_null
  have hγ₀_sum : ∀ x ∈ γ₀.support, ∑ i : Fin m, x i = 0 := by
    intro x hx
    rcases hsupp_γ₀ ▸ hx with ⟨y, _, rfl⟩
    exact hsumT y
  have hdim_BE : dimH B_E = (((m - 1) * d : ℕ) : ℝ≥0∞) := by
    have hint : (interior B_E).Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset ((isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball).mem_nhds
        fun _ _ ↦ Metric.mem_ball_self zero_lt_one)
        (Set.pi_mono fun _ _ _ hy ↦ Metric.ball_subset_closedBall hy))⟩
    rw [Real.dimH_of_nonempty_interior hint, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      finrank_euclideanSpace, Fintype.card_fin]
  have hdim_γ₀ : dimH γ₀.support = (((m - 1) * d : ℕ) : ℝ≥0∞) := by
    rw [hsupp_γ₀]
    refine le_antisymm ?_ ?_
    · exact (T.lipschitzWith.dimH_image_le B_E).trans_eq hdim_BE
    · have hP : P '' (T '' B_E) = B_E := by
        ext y
        simp only [Set.mem_image, exists_exists_and_eq_and, hPT, exists_eq_right]
      calc (((m - 1) * d : ℕ) : ℝ≥0∞) = dimH B_E := hdim_BE.symm
        _ = dimH (P '' (T '' B_E)) := by rw [hP]
        _ ≤ dimH (T '' B_E) := P.lipschitzWith.dimH_image_le (T '' B_E)
  refine ⟨K, μ, γ₀, hK_comp, hμ_prob, hμK, ⟨fun _ ↦ rfl⟩, hγ₀_sum, hdim_γ₀, ?_⟩
  intro h hh hh_pos
  exact ((isOptimal_negativeHarmonicCost_iff_support_subset hK_comp hμK hh hh_pos
    ⟨fun _ ↦ rfl⟩ hγ₀_sum).2.2 ⟨fun _ ↦ rfl⟩).2 hγ₀_sum

end Example53Equivalence

/-! ### Example 5.4: Concave Sum, Uniform Barycenter & Agueh–Carlier $W_2$ Equivalence -/

section Example54Equivalence

/-- **Example 5.4 concave quadratic equivalence (`motZero`)**: under finite second moments,
`gangboSwiechCost x = negativeHarmonicCost (fun z ↦ -‖z‖^2) x + m ∑_i ‖x_i‖^2`, relating
`motZero` values and minimizers cleanly. -/
theorem gangboSwiechCost_motZero_eq_neg_norm_sum_sq {m d : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i)) :
    motZero (gangboSwiechCost (m := m) (d := d)) μ =
      motZero (negativeHarmonicCost fun z ↦ -‖z‖ ^ 2) μ +
        (m : ℝ) * ∑ i : Fin m, ∫ y, ‖y‖ ^ 2 ∂μ i := by
  have hfun : (gangboSwiechCost (m := m) (d := d)) = fun x ↦
      negativeHarmonicCost (fun z ↦ -‖z‖ ^ 2) x + ∑ i : Fin m, (m : ℝ) * ‖x i‖ ^ 2 := by
    ext x
    rw [gangboSwiechCost_eq_sub_norm_sum_sq x, negativeHarmonicCost_apply, ← Finset.mul_sum]
    ring
  have hc_neg_int : ∀ {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))},
      TauCeti.Measure.IsMultiCoupling γ μ →
      Integrable (negativeHarmonicCost (m := m) (d := d) fun z ↦ -‖z‖ ^ 2) γ := by
    intro γ hγ
    have heq : negativeHarmonicCost (m := m) (d := d) (fun z ↦ -‖z‖ ^ 2) =
        fun x ↦ -(negativeHarmonicCost (fun z ↦ ‖z‖ ^ 2) x) := by
      ext x; simp [negativeHarmonicCost_apply]
    rw [heq]
    exact (integrable_negativeHarmonicCost_sq h2nd hγ).neg
  have hbdd : BddBelow {v : ℝ | ∃ γ : Measure (Fin m → EuclideanSpace ℝ (Fin d)),
      TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable (negativeHarmonicCost (m := m) (d := d) fun z ↦ -‖z‖ ^ 2) γ ∧
      v = ∫ x, negativeHarmonicCost (fun z ↦ -‖z‖ ^ 2) x ∂γ} := by
    refine bddBelow_motZero_of_le (fun _ y ↦ -(m : ℝ) * ‖y‖ ^ 2)
      (fun i ↦ (h2nd i).const_mul _) fun x ↦ ?_
    rw [negativeHarmonicCost_apply, ← Finset.mul_sum, norm_sum_sq_eq]
    linarith [gangboSwiechCost_nonneg x, show gangboSwiechCost x =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ‖x i - x j‖ ^ 2 from gangboSwiechCost_apply x]
  rw [hfun, motZero_add_sum_marginal (fun _ y ↦ (m : ℝ) * ‖y‖ ^ 2)
    (fun i ↦ (h2nd i).const_mul _)
    ⟨Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ,
      hc_neg_int (TauCeti.Measure.isMultiCoupling_pi μ)⟩ hbdd]
  have hf_sum : ∑ i : Fin m, ∫ y, (m : ℝ) * ‖y‖ ^ 2 ∂μ i =
      (m : ℝ) * ∑ i : Fin m, ∫ y, ‖y‖ ^ 2 ∂μ i := by
    simp_rw [integral_const_mul, ← Finset.mul_sum]
  rw [hf_sum]

private lemma exists_pi_integrable_and_bddBelow_gangboSwiech {m d : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i)) :
    (∃ γ : Measure (Fin m → EuclideanSpace ℝ (Fin d)),
      TauCeti.Measure.IsMultiCoupling γ μ ∧
      Integrable (gangboSwiechCost (m := m) (d := d)) γ ∧
      InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤) ∧
      BddBelow {v : ℝ | ∃ γ : Measure (Fin m → EuclideanSpace ℝ (Fin d)),
        TauCeti.Measure.IsMultiCoupling γ μ ∧
        Integrable (gangboSwiechCost (m := m) (d := d)) γ ∧
        v = ∫ x, gangboSwiechCost x ∂γ} := by
  have hint : Integrable (gangboSwiechCost (m := m) (d := d)) (Measure.pi μ) := by
    have hcont := contDiff_gangboSwiechCost (m := m) (d := d) (n := 2).continuous
    have hdom : Integrable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
        (m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2) (Measure.pi μ) :=
      (integrable_sum_eval_of_coupling (TauCeti.Measure.isMultiCoupling_pi μ) h2nd).const_mul _
    refine Integrable.mono' hdom hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gangboSwiechCost_nonneg x),
      gangboSwiechCost_eq_sub_norm_sum_sq x]
    linarith [sq_nonneg ‖∑ i : Fin m, x i‖]
  refine ⟨⟨Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ, hint, by simp⟩, ⟨0, ?_⟩⟩
  rintro _ ⟨γ, _, _, rfl⟩
  exact integral_nonneg gangboSwiechCost_nonneg

/-- **Example 5.4 uniform weighted barycenter `motZero` equivalence**: for uniform weights
`lam _ = 1 / m`, `motZero (weightedBarycenterCost lam) μ = (1 / m^2) * motZero gangboSwiechCost μ`,
with identical optimal couplings. -/
theorem weightedBarycenterCost_uniform_motZero_eq {m d : ℕ} (hm : 2 ≤ m)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {lam : Fin m → ℝ} (hlam : ∀ i, lam i = 1 / (m : ℝ)) :
    motZero (weightedBarycenterCost lam) μ =
      (1 / (m : ℝ) ^ 2) * motZero (gangboSwiechCost (m := m) (d := d)) μ := by
  obtain ⟨hne, hbdd⟩ := exists_pi_integrable_and_bddBelow_gangboSwiech h2nd
  have hm_pos : (0 : ℝ) < m := by positivity
  have ha : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
  have hfun : weightedBarycenterCost (d := d) lam =
      fun x ↦ (1 / (m : ℝ) ^ 2) * gangboSwiechCost x :=
    funext (weightedBarycenterCost_uniform_eq hlam)
  rw [hfun]
  exact motZero_const_mul ha ⟨hne.choose, hne.choose_spec.1, hne.choose_spec.2.1⟩ hbdd

/-- **Example 5.4 uniform weighted barycenter `motEps` equivalence**: for `lam _ = 1 / m`,
`motEps (weightedBarycenterCost lam) ε μ = (1 / m^2) * motEps gangboSwiechCost (m^2 * ε) μ`. -/
theorem weightedBarycenterCost_uniform_motEps_eq {m d : ℕ} (hm : 2 ≤ m)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {lam : Fin m → ℝ} (hlam : ∀ i, lam i = 1 / (m : ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    motEps (weightedBarycenterCost lam) ε μ =
      (1 / (m : ℝ) ^ 2) * motEps (gangboSwiechCost (m := m) (d := d)) ((m : ℝ) ^ 2 * ε) μ := by
  obtain ⟨hne, hbdd⟩ := exists_pi_integrable_and_bddBelow_gangboSwiech h2nd
  have hm_pos : (0 : ℝ) < m := by positivity
  have ha : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
  have hfun : weightedBarycenterCost (d := d) lam =
      fun x ↦ (1 / (m : ℝ) ^ 2) * gangboSwiechCost x :=
    funext (weightedBarycenterCost_uniform_eq hlam)
  rw [hfun, motEps_const_mul ha hε hne hbdd]
  have hdiv : ε / (1 / (m : ℝ) ^ 2) = (m : ℝ) ^ 2 * ε := by
    field_simp [hm_pos.ne']
  rw [hdiv]

private lemma unweightedBarycenterCost_uniform_setup {m d : ℕ} (hm : 2 ≤ m)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {lam : Fin m → ℝ} (hlam : ∀ i, lam i = 1 / (m : ℝ)) :
    unweightedBarycenterCost (d := d) lam = (fun x ↦ (1 / (m : ℝ)) * gangboSwiechCost x) ∧
      (0 : ℝ) < 1 / (m : ℝ) ∧
      (∃ γ : Measure (Fin m → EuclideanSpace ℝ (Fin d)),
        TauCeti.Measure.IsMultiCoupling γ μ ∧
        Integrable (gangboSwiechCost (m := m) (d := d)) γ ∧
        InformationTheory.klDiv γ (Measure.pi μ) ≠ ⊤) ∧
      BddBelow {v : ℝ | ∃ γ : Measure (Fin m → EuclideanSpace ℝ (Fin d)),
        TauCeti.Measure.IsMultiCoupling γ μ ∧
        Integrable (gangboSwiechCost (m := m) (d := d)) γ ∧
        v = ∫ x, gangboSwiechCost (m := m) (d := d) x ∂γ} :=
  ⟨funext (unweightedBarycenterCost_uniform_eq hlam),
    one_div_pos.mpr (Nat.cast_pos.mpr (by omega)),
    exists_pi_integrable_and_bddBelow_gangboSwiech h2nd⟩

/-- **Example 5.4 uniform unweighted barycenter `motZero` equivalence**: for `lam _ = 1 / m`,
`motZero (unweightedBarycenterCost lam) μ = (1 / m) * motZero gangboSwiechCost μ`. -/
theorem unweightedBarycenterCost_uniform_motZero_eq {m d : ℕ} (hm : 2 ≤ m)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {lam : Fin m → ℝ} (hlam : ∀ i, lam i = 1 / (m : ℝ)) :
    motZero (unweightedBarycenterCost lam) μ =
      (1 / (m : ℝ)) * motZero (gangboSwiechCost (m := m) (d := d)) μ := by
  obtain ⟨hfun, ha, hne, hbdd⟩ := unweightedBarycenterCost_uniform_setup hm h2nd hlam
  rw [hfun]
  exact motZero_const_mul ha ⟨hne.choose, hne.choose_spec.1, hne.choose_spec.2.1⟩ hbdd

/-- **Example 5.4 uniform unweighted barycenter `motEps` equivalence**: for `lam _ = 1 / m`,
`motEps (unweightedBarycenterCost lam) ε μ = (1 / m) * motEps gangboSwiechCost (m * ε) μ`. -/
theorem unweightedBarycenterCost_uniform_motEps_eq {m d : ℕ} (hm : 2 ≤ m)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {lam : Fin m → ℝ} (hlam : ∀ i, lam i = 1 / (m : ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    motEps (unweightedBarycenterCost lam) ε μ =
      (1 / (m : ℝ)) * motEps (gangboSwiechCost (m := m) (d := d)) ((m : ℝ) * ε) μ := by
  obtain ⟨hfun, ha, hne, hbdd⟩ := unweightedBarycenterCost_uniform_setup hm h2nd hlam
  rw [hfun, motEps_const_mul ha hε hne hbdd,
    show ε / (1 / (m : ℝ)) = (m : ℝ) * ε by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp]

/-- Optimal coupling equivalence between uniform barycenter costs and `gangboSwiechCost`. -/
theorem isMinOn_uniform_barycenter_iff_gangboSwiech {m d : ℕ} (hm : 2 ≤ m)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μ i))
    {lam : Fin m → ℝ} (hlam : ∀ i, lam i = 1 / (m : ℝ))
    {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))} :
    (Integrable (unweightedBarycenterCost lam) γ ∧
        ∫ x, unweightedBarycenterCost lam x ∂γ = motZero (unweightedBarycenterCost lam) μ) ↔
      (Integrable (gangboSwiechCost (m := m) (d := d)) γ ∧
        ∫ x, gangboSwiechCost x ∂γ = motZero (gangboSwiechCost (m := m) (d := d)) μ) := by
  obtain ⟨hfun, ha, hne, hbdd⟩ := unweightedBarycenterCost_uniform_setup hm h2nd hlam
  rw [hfun]
  exact isMinOn_motZero_const_mul_iff ha
    ⟨hne.choose, hne.choose_spec.1, hne.choose_spec.2.1⟩ hbdd

private lemma ofReal_weightedBarycenterCost_eq_sum_edist_sq {m d : ℕ} (w : Fin m → ℝ≥0)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (weightedBarycenterCost (fun i ↦ (w i : ℝ)) x) =
      ∑ i : Fin m, (w i : ℝ≥0∞) * edist (∑ j : Fin m, (w j : ℝ) • x j) (x i) ^ 2 := by
  rw [weightedBarycenterCost_apply,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (w i).coe_nonneg (sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_mul (w i).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    edist_comm, eDist_eq_eNorm_sub, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]

private lemma ofReal_integral_weightedBarycenterCost_eq {m d : ℕ} (w : Fin m → ℝ≥0)
    {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (weightedBarycenterCost fun i ↦ (w i : ℝ)) γ) :
    ENNReal.ofReal (∫ x, weightedBarycenterCost (fun i ↦ (w i : ℝ)) x ∂γ) =
      ∫⁻ x, ∑ i : Fin m, (w i : ℝ≥0∞) * edist (∑ j : Fin m, (w j : ℝ) • x j) (x i) ^ 2 ∂γ := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (weightedBarycenterCost_nonneg (d := d) fun i ↦ (w i).coe_nonneg))]
  refine lintegral_congr fun x ↦ ofReal_weightedBarycenterCost_eq_sum_edist_sq w x

/-- **Agueh–Carlier $W_2$ Wasserstein barycenter value equivalence (Example 5.4)**: for compactly
supported probability marginals `μ i` on `ℝ^d` and nonnegative weights `w : Fin m → ℝ≥0` summing to
`1`, `motZero (weightedBarycenterCost (fun i ↦ (w i : ℝ))) μ` coincides with the minimal weighted
quadratic Wasserstein cost `⨅ ν, ∑ i, w i * wassersteinEDist 2 ν (μ i) ^ 2`. -/
theorem weightedBarycenterCost_motZero_eq_iInf_wassersteinEDist {m d : ℕ} [NeZero m]
    {w : Fin m → ℝ≥0} (hw : ∑ i : Fin m, w i = 1)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    ENNReal.ofReal (motZero (weightedBarycenterCost fun i ↦ (w i : ℝ)) μ) =
      ⨅ (ν : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure ν),
        ∑ i : Fin m, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ν (μ i) ^ 2 := by
  let lam : Fin m → ℝ := fun i ↦ (w i : ℝ)
  have hc_cont := (contDiff_weightedBarycenterCost (d := d) (n := 2) lam).continuous
  have hc_nn : ∀ x, 0 ≤ weightedBarycenterCost (d := d) lam x :=
    weightedBarycenterCost_nonneg (d := d) fun i ↦ (w i).coe_nonneg
  obtain ⟨γ₀, hγ₀, _, hint₀, hopt₀⟩ := exists_isMinOn_motZero hK hμK hc_cont hc_nn
  rw [TauCeti.iInf_sum_mul_wassersteinEDist_sq_eq hw μ]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun γ hγ ↦ ?_
    have hintγ : Integrable (weightedBarycenterCost lam) γ :=
      integrable_of_continuousOn_support hK hμK hc_cont.continuousOn hγ
    rw [← ofReal_integral_weightedBarycenterCost_eq w hintγ]
    exact ENNReal.ofReal_le_ofReal (motZero_le_integral hc_nn hγ hintγ)
  · rw [← hopt₀, ofReal_integral_weightedBarycenterCost_eq w hint₀]
    exact iInf₂_le γ₀ hγ₀

/-- Real-valued version of `weightedBarycenterCost_motZero_eq_iInf_wassersteinEDist`. -/
theorem weightedBarycenterCost_motZero_eq_iInf_wassersteinEDist_toReal {m d : ℕ} [NeZero m]
    {w : Fin m → ℝ≥0} (hw : ∑ i : Fin m, w i = 1)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    motZero (weightedBarycenterCost fun i ↦ (w i : ℝ)) μ =
      (⨅ (ν : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure ν),
        ∑ i : Fin m, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ν (μ i) ^ 2).toReal := by
  have h := weightedBarycenterCost_motZero_eq_iInf_wassersteinEDist hw hK hμK
  rw [← h, ENNReal.toReal_ofReal (motZero_nonneg
    (weightedBarycenterCost_nonneg (d := d) fun i ↦ (w i).coe_nonneg) μ)]

/-- **Agueh–Carlier optimal pushforward (Example 5.4)**: for any `motZero`-optimal coupling `γ₀` of
`weightedBarycenterCost (fun i ↦ (w i : ℝ))` with compactly supported marginals `μ i`, the
barycentric pushforward `ν₀ = γ₀.map (fun x ↦ ∑ j, (w j : ℝ) • x j)` is a probability measure
minimizing `ν ↦ ∑ i, w i * wassersteinEDist 2 ν (μ i) ^ 2`. -/
theorem isMinOn_wassersteinBarycenter_map_of_isMinOn_motZero {m d : ℕ} [NeZero m]
    {w : Fin m → ℝ≥0} (hw : ∑ i : Fin m, w i = 1)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {γ₀ : Measure (Fin m → EuclideanSpace ℝ (Fin d))}
    (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    (hopt : ∫ x, weightedBarycenterCost (fun i ↦ (w i : ℝ)) x ∂γ₀ =
      motZero (weightedBarycenterCost fun i ↦ (w i : ℝ)) μ) :
    IsProbabilityMeasure (γ₀.map fun x ↦ ∑ j : Fin m, (w j : ℝ) • x j) ∧
      IsMinOn (fun ν ↦ ∑ i : Fin m, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ν (μ i) ^ 2)
        {ν | IsProbabilityMeasure ν}
        (γ₀.map fun x ↦ ∑ j : Fin m, (w j : ℝ) • x j) := by
  let lam : Fin m → ℝ := fun i ↦ (w i : ℝ)
  have hc_cont := (contDiff_weightedBarycenterCost (d := d) (n := 2) lam).continuous
  have hc_nn : ∀ x, 0 ≤ weightedBarycenterCost (d := d) lam x :=
    weightedBarycenterCost_nonneg (d := d) fun i ↦ (w i).coe_nonneg
  have hint₀ : Integrable (weightedBarycenterCost lam) γ₀ :=
    integrable_of_continuousOn_support hK hμK hc_cont.continuousOn hγ₀
  have hmin_lint : IsMinOn
      (fun γ' ↦ ∫⁻ x, ∑ i : Fin m, (w i : ℝ≥0∞) *
        edist (∑ j : Fin m, (w j : ℝ) • x j) (x i) ^ 2 ∂γ')
      {γ' | TauCeti.Measure.IsMultiCoupling γ' μ} γ₀ := by
    intro γ' (hγ' : TauCeti.Measure.IsMultiCoupling γ' μ)
    have hint' : Integrable (weightedBarycenterCost lam) γ' :=
      integrable_of_continuousOn_support hK hμK hc_cont.continuousOn hγ'
    change (∫⁻ x, ∑ i : Fin m, (w i : ℝ≥0∞) *
        edist (∑ j : Fin m, (w j : ℝ) • x j) (x i) ^ 2 ∂γ₀) ≤
      ∫⁻ x, ∑ i : Fin m, (w i : ℝ≥0∞) *
        edist (∑ j : Fin m, (w j : ℝ) • x j) (x i) ^ 2 ∂γ'
    rw [← ofReal_integral_weightedBarycenterCost_eq w hint₀,
      ← ofReal_integral_weightedBarycenterCost_eq w hint']
    exact ENNReal.ofReal_le_ofReal (hopt ▸ motZero_le_integral hc_nn hγ' hint')
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have hmeas_T : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin m, (w j : ℝ) • x j) :=
    (continuous_finsetSum Finset.univ fun j _ ↦
      Continuous.smul
        (continuous_const : Continuous fun _ : Fin m → EuclideanSpace ℝ (Fin d) ↦ (w j : ℝ))
        (continuous_apply j)).measurable
  exact ⟨⟨by rw [Measure.map_apply hmeas_T MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩,
    TauCeti.isMinOn_sum_mul_wassersteinEDist_sq_map hw hγ₀ hmin_lint⟩

/-- Existence of a `motZero`-optimal multi-marginal coupling `γ₀` whose pushforward under the
Euclidean barycenter map `T(x) = ∑ j, w j • x j` attains the Wasserstein barycenter problem. -/
theorem exists_isMinOn_motZero_and_wassersteinBarycenter {m d : ℕ} [NeZero m]
    {w : Fin m → ℝ≥0} (hw : ∑ i : Fin m, w i = 1)
    {K : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ i, IsCompact (K i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    ∃ γ₀ : Measure (Fin m → EuclideanSpace ℝ (Fin d)),
      TauCeti.Measure.IsMultiCoupling γ₀ μ ∧ γ₀ (Set.univ.pi K)ᶜ = 0 ∧
      Integrable (weightedBarycenterCost fun i ↦ (w i : ℝ)) γ₀ ∧
      ∫ x, weightedBarycenterCost (fun i ↦ (w i : ℝ)) x ∂γ₀ =
        motZero (weightedBarycenterCost fun i ↦ (w i : ℝ)) μ ∧
      IsMinOn (fun ν ↦ ∑ i : Fin m, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ν (μ i) ^ 2)
        {ν | IsProbabilityMeasure ν}
        (γ₀.map fun x ↦ ∑ j : Fin m, (w j : ℝ) • x j) := by
  let lam : Fin m → ℝ := fun i ↦ (w i : ℝ)
  have hc_cont := (contDiff_weightedBarycenterCost (d := d) (n := 2) lam).continuous
  have hc_nn : ∀ x, 0 ≤ weightedBarycenterCost (d := d) lam x :=
    weightedBarycenterCost_nonneg (d := d) fun i ↦ (w i).coe_nonneg
  obtain ⟨γ₀, hγ₀, hγ₀K, hint₀, hopt₀⟩ := exists_isMinOn_motZero hK hμK hc_cont hc_nn
  have hmin := (isMinOn_wassersteinBarycenter_map_of_isMinOn_motZero hw hK hμK hγ₀ hopt₀).2
  exact ⟨γ₀, hγ₀, hγ₀K, hint₀, hopt₀, hmin⟩

private lemma integrable_norm_sq_of_hasFiniteMoment {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hfin : TauCeti.HasFiniteMoment 2 μ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) μ := by
  have hlt := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num)
    (by norm_num) (0 : EuclideanSpace ℝ (Fin d)) μ).1 hfin
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, lt_top_iff_ne_top.2 ?_⟩
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖‖y‖ ^ 2‖ₑ) =
      fun y ↦ edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ≥0∞).toReal := by
    ext y
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofNat, ENNReal.rpow_two,
      edist_zero_left, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, eNorm_eq_nnNorm]
  change (∫⁻ y, ‖‖y‖ ^ 2‖ₑ ∂μ) ≠ ⊤
  rw [hfn]
  exact hlt

/-- **Agueh–Carlier Fréchet barycenter equivalence in `P_2(ℝ^d)`**: for `μ : Fin m → P_2(ℝ^d)`
and weights `w` summing to `1`, `ν` is a quadratic Fréchet barycenter of `∑ i, w i • δ_{μ i}` if
and only if `ν` is the pushforward `(fun x ↦ ∑ j, (w j : ℝ) • x j)_♯ γ₀` of a `motZero`-optimal
multi-marginal coupling `γ₀` for `weightedBarycenterCost (fun i ↦ (w i : ℝ))`. -/
theorem isFrechetBarycenter_two_iff_isMinOn_motZero {m d : ℕ}
    {w : Fin m → ℝ≥0} (hw : ∑ i : Fin m, w i = 1)
    (μ : Fin m → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    TauCeti.IsFrechetBarycenter 2 (∑ i : Fin m, w i • Measure.dirac (μ i)) ν ↔
      ∃ γ : Measure (Fin m → EuclideanSpace ℝ (Fin d)),
        TauCeti.Measure.IsMultiCoupling γ
          (fun i ↦ ((μ i : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))) ∧
        Integrable (weightedBarycenterCost fun i ↦ (w i : ℝ)) γ ∧
        ∫ x, weightedBarycenterCost (fun i ↦ (w i : ℝ)) x ∂γ =
          motZero (weightedBarycenterCost fun i ↦ (w i : ℝ))
            (fun i ↦ ((μ i : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d)))) ∧
        γ.map (fun x ↦ ∑ j : Fin m, (w j : ℝ) • x j) =
          ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))) := by
  let μm : Fin m → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ ((μ i : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
  let lam : Fin m → ℝ := fun i ↦ (w i : ℝ)
  have h2nd : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (μm i) := fun i ↦
    integrable_norm_sq_of_hasFiniteMoment (TauCeti.WassersteinSpace.hasFiniteMoment (μ i))
  have hc_nn : ∀ x, 0 ≤ weightedBarycenterCost (d := d) lam x :=
    weightedBarycenterCost_nonneg (d := d) fun i ↦ (w i).coe_nonneg
  have hcont : Continuous (weightedBarycenterCost (d := d) lam) :=
    (contDiff_weightedBarycenterCost (d := d) (n := 2) lam).continuous
  have hsum_lam : ∑ i : Fin m, lam i = 1 := by
    simpa [lam] using congrArg NNReal.toReal hw
  have hint_of_coup : ∀ {γ : Measure (Fin m → EuclideanSpace ℝ (Fin d))},
      TauCeti.Measure.IsMultiCoupling γ μm → Integrable (weightedBarycenterCost lam) γ := by
    intro γ hγ
    have hdom : Integrable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin m, lam i * ‖x i‖ ^ 2) γ :=
      integrable_sum_eval_of_coupling hγ fun i ↦ (h2nd i).const_mul (lam i)
    refine Integrable.mono' hdom hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hc_nn x),
      weightedBarycenterCost_eq_sub_norm_sq hsum_lam x]
    linarith [sq_nonneg ‖∑ i : Fin m, lam i • x i‖]
  rw [TauCeti.isFrechetBarycenter_two_iff_exists_isMinOn_lintegral_map_eq hw μ ν]
  refine exists_congr fun γ ↦ ?_
  constructor
  · rintro ⟨hγ, hmin, hmap⟩
    refine ⟨hγ, hint_of_coup hγ, le_antisymm (le_csInf
      ⟨∫ x, weightedBarycenterCost lam x ∂Measure.pi μm, Measure.pi μm,
        TauCeti.Measure.isMultiCoupling_pi μm,
        hint_of_coup (TauCeti.Measure.isMultiCoupling_pi μm), rfl⟩ ?_)
      (motZero_le_integral hc_nn hγ (hint_of_coup hγ)), hmap⟩
    rintro _ ⟨γ', hγ', hint', rfl⟩
    have hle := isMinOn_iff.1 hmin γ' hγ'
    rw [← ofReal_integral_weightedBarycenterCost_eq w (hint_of_coup hγ),
      ← ofReal_integral_weightedBarycenterCost_eq w hint',
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg hc_nn)] at hle
    exact hle
  · rintro ⟨hγ, hintγ, hopt, hmap⟩
    refine ⟨hγ, fun γ' (hγ' : TauCeti.Measure.IsMultiCoupling γ' μm) ↦ ?_, hmap⟩
    change (∫⁻ x, ∑ i : Fin m, (w i : ℝ≥0∞) *
        edist (∑ j : Fin m, (w j : ℝ) • x j) (x i) ^ 2 ∂γ) ≤
      ∫⁻ x, ∑ i : Fin m, (w i : ℝ≥0∞) *
        edist (∑ j : Fin m, (w j : ℝ) • x j) (x i) ^ 2 ∂γ'
    rw [← ofReal_integral_weightedBarycenterCost_eq w hintγ,
      ← ofReal_integral_weightedBarycenterCost_eq w (hint_of_coup hγ')]
    exact ENNReal.ofReal_le_ofReal (hopt ▸ motZero_le_integral hc_nn hγ' (hint_of_coup hγ'))

end Example54Equivalence

end Papers.arxiv_2307_03023
