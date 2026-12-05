module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Alvarez, Cristine Pinto, "A maximal
   inequality for local empirical processes under weak dependence", arXiv:2307.01328 (v1),
   https://arxiv.org/abs/2307.01328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01328.Defs
public import Papers.arxiv_2307_01328.TreeBallVC
public import PaperLib.Combinatorics.SpectralGraph.HighGirthExpander
public import PaperLib.Statistics.TimeSeries.MarkovAlphaMixing
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.EmpiricalProcess.VCCovering
import TauCeti.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lazy Expander Random Walk Counterexample Process

Constructs the stationary lazy random walk on a high-girth bounded-degree expander graph coupled
with an independent i.i.d. $\mathrm{Unif}[0, 1]$ coordinate process, and verifies that this
construction jointly inhabits every standing hypothesis of `Lemma 1` and `Theorem 1` in Luis
Alvarez and Cristine Pinto, *"A maximal inequality for local empirical processes under weak
dependence"* (`arXiv:2307.01328v1`).

## Main declarations

- `graphWalkPMF`, `graphWalkKernel`, `isReversible_graphWalkKernel`,
  `bottleneckRatio_graphWalkKernel_ge`: degree-$20$-padded random walk Markov kernel on `Fin m`
  with uniform stationary law and bottleneck conductance $\Phi_* \ge 1/40$ under
  `(1 / 2)`-expansion.
- `walkSpaceMeasure`, `walkCoord`, `unifCoord`, `hasExpAlphaMixing_walkSpace`: stationary lazy walk
  coupled with i.i.d. $\mathrm{Unif}[0, 1]$ coordinates (`HasExpAlphaMixing` with $c = 1/12800$).
- `ae_exists_closedBall_all_one`, `ae_forall_lt_pos_unifCoord`: a.s. $r$-ball containment of the
  first $2r$ walk steps and positivity of `unifCoord`.
- `ballIndicatorClass`, `uniformLqCoveringNumber_ballIndicatorClass_le_card`,
  `uniformLqCoveringNumber_ballIndicatorClass_le_poly`: pointwise measurable closed $r$-ball
  indicator class with finite and polynomial uniform $L^2$ covering bounds for
  $\mathrm{egirth}(G) > 6r$.
- `integral_indicator_mul_ball_le`, `exists_standing_hypotheses_witness`: product expectation
  bounds and joint non-vacuity witness for `Lemma 1` and `Theorem 1`.

## Source correspondence

- `document.tex` (`\label{theorem_main}`, lines 95–114;
  `\label{lemma_maximal}`, lines 189–205): standing hypotheses inhabited by
  `exists_standing_hypotheses_witness`.

## Formalization Notes

See `README.md#formalization-notes`. This module provides the counterexample process used to
refute `\label{lemma_maximal}` (lines 189–205) and `\label{theorem_main}` (lines 95–114).
-/

public section

open Filter Finset MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2307_01328

section GraphWalkKernel

private lemma uniformOn_fin_singleton {m : ℕ} (x : Fin m) :
    uniformOn (Set.univ : Set (Fin m)) {x} = (m : ℝ≥0∞)⁻¹ := by
  rw [ProbabilityTheory.uniformOn_univ, Fintype.card_fin, Measure.count_singleton, one_div]

private lemma uniformOn_fin_real_singleton {m : ℕ} (x : Fin m) :
    (uniformOn (Set.univ : Set (Fin m))).real {x} = (m : ℝ)⁻¹ := by
  rw [Measure.real_def, uniformOn_fin_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma uniformOn_fin_real_eq {m : ℕ} (A : Set (Fin m)) :
    (uniformOn (Set.univ : Set (Fin m))).real A = (A.ncard : ℝ) / (m : ℝ) := by
  classical
  have hfin : A.Finite := Set.toFinite A
  rw [Measure.real_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
    Measure.count_apply_finite A hfin, ← Set.ncard_eq_toFinset_card A hfin,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma isProbabilityMeasure_uniformOn_fin {m : ℕ} [Nonempty (Fin m)] :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private lemma graphWalkPMF_sum_eq_one {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (x : Fin m) :
    ∑ y : Fin m, (if G.Adj x y then (1 / 20 : ℝ≥0∞)
      else if y = x then ((20 - G.degree x : ℕ) : ℝ≥0∞) / 20 else 0) = 1 := by
  have hsplit : ∀ y : Fin m, (if G.Adj x y then (1 / 20 : ℝ≥0∞)
      else if y = x then ((20 - G.degree x : ℕ) : ℝ≥0∞) / 20 else 0) =
      (if y ∈ G.neighborFinset x then (1 / 20 : ℝ≥0∞) else 0) +
        (if y = x then ((20 - G.degree x : ℕ) : ℝ≥0∞) / 20 else 0) := fun y ↦ by
    by_cases hadj : G.Adj x y <;> [simp [hadj, hadj.ne']; simp [hadj]]
  have h1 : (∑ y : Fin m, if y ∈ G.neighborFinset x then (1 / 20 : ℝ≥0∞) else 0) =
      (G.degree x : ℝ≥0∞) / 20 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one_div]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [h1, show (∑ y : Fin m, if y = x then ((20 - G.degree x : ℕ) : ℝ≥0∞) / 20 else 0) =
      ((20 - G.degree x : ℕ) : ℝ≥0∞) / 20 by simp,
    ← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_of_le (hdeg x)]
  norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Degree-20 padded transition `PMF` of the simple random walk on a finite simple graph `G`
with maximum degree at most `20`. -/
noncomputable def graphWalkPMF {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (x : Fin m) : PMF (Fin m) :=
  PMF.ofFintype (fun y : Fin m ↦ if G.Adj x y then (1 / 20 : ℝ≥0∞)
    else if y = x then ((20 - G.degree x : ℕ) : ℝ≥0∞) / 20 else 0)
    (graphWalkPMF_sum_eq_one G hdeg x)

/-- Definitional expansion of `graphWalkPMF`. -/
theorem graphWalkPMF_def {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (x : Fin m) :
    ∃ hsum, graphWalkPMF G hdeg x = PMF.ofFintype (fun y : Fin m ↦
      if G.Adj x y then (1 / 20 : ℝ≥0∞)
      else if y = x then ((20 - G.degree x : ℕ) : ℝ≥0∞) / 20 else 0) hsum :=
  ⟨graphWalkPMF_sum_eq_one G hdeg x, by rw [graphWalkPMF]⟩

/-- Pointwise evaluation of `graphWalkPMF`. -/
@[simp] theorem graphWalkPMF_apply {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (x y : Fin m) :
    graphWalkPMF G hdeg x y = if G.Adj x y then (1 / 20 : ℝ≥0∞)
      else if y = x then ((20 - G.degree x : ℕ) : ℝ≥0∞) / 20 else 0 := by
  obtain ⟨_, hdef⟩ := graphWalkPMF_def G hdeg x; rw [hdef]; simp [PMF.ofFintype_apply]

/-- Markov kernel of the degree-20 padded random walk on `G`. -/
noncomputable def graphWalkKernel {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) : Kernel (Fin m) (Fin m) :=
  Kernel.ofPMF (graphWalkPMF G hdeg)

/-- Definitional expansion of `graphWalkKernel`. -/
theorem graphWalkKernel_def {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    graphWalkKernel G hdeg = Kernel.ofPMF (graphWalkPMF G hdeg) := by rw [graphWalkKernel]

/-- `graphWalkKernel G hdeg` is a Markov kernel. -/
instance isMarkovKernel_graphWalkKernel {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) : IsMarkovKernel (graphWalkKernel G hdeg) := by
  rw [graphWalkKernel_def]; infer_instance

/-- Singleton evaluation of `graphWalkKernel`. -/
@[simp] theorem graphWalkKernel_apply_singleton {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (x y : Fin m) :
    graphWalkKernel G hdeg x {y} = graphWalkPMF G hdeg x y := by
  rw [graphWalkKernel_def, Kernel.ofPMF_apply_singleton]

/-- Reversibility of `graphWalkKernel G hdeg` with respect to the uniform distribution on
`Fin m`. -/
theorem isReversible_graphWalkKernel {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    (graphWalkKernel G hdeg).IsReversible (uniformOn (Set.univ : Set (Fin m))) := by
  rw [Kernel.isReversible_iff_singleton]; intro x y
  rw [uniformOn_fin_singleton, uniformOn_fin_singleton, graphWalkKernel_apply_singleton,
    graphWalkKernel_apply_singleton, graphWalkPMF_apply, graphWalkPMF_apply]
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hadj : G.Adj x y <;> simp [hadj, G.adj_comm, hxy, Ne.symm hxy]

/-- Quantitative conductance lower bound: if `m ≥ 2` and `G` is a `(1 / 2)`-edge-expander of
maximum degree at most `20`, then `graphWalkKernel G hdeg` has bottleneck conductance at least
`1 / 40` with respect to the uniform stationary distribution. -/
theorem bottleneckRatio_graphWalkKernel_ge {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    (hexp : G.IsEdgeExpander (1 / 2)) :
    (1 / 40 : ℝ) ≤
      (graphWalkKernel G hdeg).bottleneckRatio (uniformOn (Set.univ : Set (Fin m))) := by
  classical
  let μ₀ : Measure (Fin m) := uniformOn (Set.univ : Set (Fin m))
  let κ : Kernel (Fin m) (Fin m) := graphWalkKernel G hdeg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hne : {A : Set (Fin m) | 0 < μ₀.real A ∧ μ₀.real A ≤ 1 / 2}.Nonempty :=
    ⟨{⟨0, by omega⟩}, by rw [uniformOn_fin_real_singleton]; positivity, by
      rw [uniformOn_fin_real_singleton, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)⟩
  obtain ⟨A, ⟨hApos, hAhalf⟩, hbot⟩ :=
    Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio κ μ₀ hne
  rw [← hbot, Kernel.conductanceRatio_def, le_div_iff₀ hApos]
  let S : Finset (Fin m) := A.toFinset
  have hpiA : μ₀.real A = (#S : ℝ) / (m : ℝ) := by
    rw [uniformOn_fin_real_eq, Set.ncard_eq_toFinset_card' A]
  have hSpos : 0 < #S := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [hpiA, h0, Nat.cast_zero, zero_div] at hApos; exact lt_irrefl 0 hApos
  have hShalf : 2 * #S ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have hdiv : (#S : ℝ) / (m : ℝ) ≤ 1 / 2 := hpiA ▸ hAhalf
    rw [div_le_iff₀ hm_pos] at hdiv; exact_mod_cast (by linarith : (2 : ℝ) * (#S : ℝ) ≤ (m : ℝ))
  have hexpS : (1 / 2 : ℝ) * (#S : ℝ) ≤ (#(G.edgeBoundaryFinset S) : ℝ) := hexp S hSpos hShalf
  have hterm : ∀ x ∈ S, ∀ y ∈ G.neighborFinset x \ S,
      Aᶜ.indicator (fun y ↦ μ₀.real {x} * (κ x).real {y}) y = (m : ℝ)⁻¹ * (1 / 20 : ℝ) := by
    intro x _ y hy
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    rw [Set.indicator_of_mem (by simpa [S] using hy.2 : y ∈ Aᶜ), uniformOn_fin_real_singleton]
    congr 1; rw [Measure.real_def, graphWalkKernel_apply_singleton, graphWalkPMF_apply]; simp [hy.1]
  have hflow_ge : (#(G.edgeBoundaryFinset S) : ℝ) * ((m : ℝ)⁻¹ * (1 / 20 : ℝ)) ≤
      κ.edgeFlow μ₀ A Aᶜ := by
    rw [show (#(G.edgeBoundaryFinset S) : ℝ) = ∑ x ∈ S, ((G.neighborFinset x \ S).card : ℝ) from by
      exact_mod_cast G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff S,
      Finset.sum_mul, Kernel.edgeFlow_def]
    rw [show ∑ x : Fin m, ∑ y : Fin m,
          A.indicator (fun x ↦ Aᶜ.indicator (fun y ↦ μ₀.real {x} * (κ x).real {y}) y) x =
        ∑ x ∈ S, ∑ y : Fin m, Aᶜ.indicator (fun y ↦ μ₀.real {x} * (κ x).real {y}) y from by
      rw [show S = Finset.univ.filter (· ∈ A) from by ext x; simp [S], Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hrow : ((G.neighborFinset x \ S).card : ℝ) * ((m : ℝ)⁻¹ * (1 / 20 : ℝ)) =
        ∑ y ∈ G.neighborFinset x \ S, Aᶜ.indicator (fun y ↦ μ₀.real {x} * (κ x).real {y}) y := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun y hy ↦ (hterm x hx y hy).symm
    exact hrow.trans_le <| Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg) _
  rw [show (1 / 40 : ℝ) * μ₀.real A = ((1 / 2 : ℝ) * (#S : ℝ)) * ((m : ℝ)⁻¹ * (1 / 20 : ℝ))
    from by rw [hpiA, inv_eq_one_div]; ring]
  exact (mul_le_mul_of_nonneg_right hexpS (by positivity)).trans hflow_ge

/-- The lazy walk kernel assigns probability zero to transitions of graph distance strictly
greater than `1`. -/
theorem graphWalkKernel_stdLazyKernel_apply_singleton_eq_zero {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) {x y : Fin m}
    (hdist : 1 < G.edist x y) :
    (graphWalkKernel G hdeg).stdLazyKernel x {y} = 0 := by
  have hne : x ≠ y := by rintro rfl; simp at hdist
  have hnadj : ¬ G.Adj x y := fun hadj ↦
    not_le_of_gt hdist (by simpa using (SimpleGraph.Walk.cons hadj .nil).edist_le)
  rw [Kernel.stdLazyKernel_apply_singleton_of_ne _ hne, graphWalkKernel_apply_singleton,
    graphWalkPMF_apply]; simp [hnadj, hne.symm]

end GraphWalkKernel

section ProductWalkSpace

/-- Canonical product measure on `(ℕ → Fin m) × (ℕ → ℝ)` coupling the stationary lazy random
walk on `G` with an independent i.i.d. `Unif[0, 1]` sequence. -/
noncomputable def walkSpaceMeasure {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) : Measure ((ℕ → Fin m) × (ℕ → ℝ)) :=
  (TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin m)))
    (graphWalkKernel G hdeg).stdLazyKernel).prod
    (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)

/-- Definitional expansion of `walkSpaceMeasure`. -/
theorem walkSpaceMeasure_def {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    walkSpaceMeasure G hdeg =
      (TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin m)))
        (graphWalkKernel G hdeg).stdLazyKernel).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  rw [walkSpaceMeasure]

/-- `walkSpaceMeasure G hdeg` is a probability measure whenever `Fin m` is nonempty. -/
instance isProbabilityMeasure_walkSpaceMeasure {m : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    IsProbabilityMeasure (walkSpaceMeasure G hdeg) := by
  have := isProbabilityMeasure_uniformOn_fin (m := m); rw [walkSpaceMeasure_def]; infer_instance

/-- Time-`i` vertex coordinate `Z_i` of the coupled walk space `(ℕ → Fin m) × (ℕ → ℝ)`. -/
def walkCoord {m : ℕ} (i : ℕ) (ω : (ℕ → Fin m) × (ℕ → ℝ)) : Fin m := ω.1 i

/-- Definitional expansion of `walkCoord`. -/
theorem walkCoord_def {m : ℕ} (i : ℕ) : walkCoord (m := m) i = fun ω ↦ ω.1 i := by
  ext ω; rw [walkCoord]

/-- Evaluation of `walkCoord`. -/
@[simp] theorem walkCoord_apply {m : ℕ} (i : ℕ) (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    walkCoord i ω = ω.1 i := by rw [walkCoord]

/-- Measurability of `walkCoord i`. -/
theorem measurable_walkCoord {m : ℕ} (i : ℕ) : Measurable (walkCoord (m := m) i) := by
  rw [walkCoord_def]; exact (measurable_pi_apply i).comp measurable_fst

/-- Time-`i` uniform coordinate `U_i` of the coupled walk space `(ℕ → Fin m) × (ℕ → ℝ)`. -/
def unifCoord {m : ℕ} (i : ℕ) (ω : (ℕ → Fin m) × (ℕ → ℝ)) : ℝ := ω.2 i

/-- Definitional expansion of `unifCoord`. -/
theorem unifCoord_def {m : ℕ} (i : ℕ) : unifCoord (m := m) i = fun ω ↦ ω.2 i := by
  ext ω; rw [unifCoord]

/-- Evaluation of `unifCoord`. -/
@[simp] theorem unifCoord_apply {m : ℕ} (i : ℕ) (ω : (ℕ → Fin m) × (ℕ → ℝ)) :
    unifCoord i ω = ω.2 i := by rw [unifCoord]

/-- Measurability of `unifCoord i`. -/
theorem measurable_unifCoord {m : ℕ} (i : ℕ) : Measurable (unifCoord (m := m) i) := by
  rw [unifCoord_def]; exact (measurable_pi_apply i).comp measurable_snd

/-- Measure preservation of `unifCoord i` under `walkSpaceMeasure`. -/
private lemma measurePreserving_unifCoord {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (i : ℕ) :
    MeasurePreserving (unifCoord (m := m) i) (walkSpaceMeasure G hdeg)
      (TauCeti.Probability.uniformMeasure 0 1) := by
  have := isProbabilityMeasure_uniformOn_fin (m := m)
  rw [← (by ext ω; simp : (fun y : ℕ → ℝ ↦ y i) ∘ Prod.snd = unifCoord (m := m) i)]
  exact (measurePreserving_eval_infinitePi _ i).comp
    (show MeasurePreserving Prod.snd (walkSpaceMeasure G hdeg) _ from by
      rw [walkSpaceMeasure_def]; exact measurePreserving_snd)

/-- Each coordinate `unifCoord i` has law `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem hasLaw_unifCoord {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (i : ℕ) :
    HasLaw (unifCoord (m := m) i) (TauCeti.Probability.uniformMeasure 0 1)
      (walkSpaceMeasure G hdeg) :=
  (measurePreserving_unifCoord G hdeg i).hasLaw

/-- The sequence `{unifCoord i}_{i ∈ ℕ}` is mutually independent under `walkSpaceMeasure`. -/
theorem iIndepFun_unifCoord {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    ProbabilityTheory.iIndepFun (unifCoord (m := m)) (walkSpaceMeasure G hdeg) := by
  have := isProbabilityMeasure_uniformOn_fin (m := m)
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map measurable_unifCoord]
  have hmap_snd : (walkSpaceMeasure G hdeg).map (fun ω (i : ℕ) ↦ unifCoord (m := m) i ω) =
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1 := by
    rw [show (fun ω (i : ℕ) ↦ unifCoord (m := m) i ω) = Prod.snd from by ext ω i; simp,
      walkSpaceMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  rw [hmap_snd, show (fun i ↦ (walkSpaceMeasure G hdeg).map (unifCoord (m := m) i)) =
    fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1 from
      funext fun i ↦ (hasLaw_unifCoord G hdeg i).map_eq]

/-- Each coordinate `unifCoord i` has a Lebesgue probability density function. -/
theorem hasPDF_unifCoord {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (i : ℕ) :
    MeasureTheory.HasPDF (unifCoord (m := m) i) (walkSpaceMeasure G hdeg) volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure (hasLaw_unifCoord G hdeg i)

/-- The pushforward law of `unifCoord i` equals `volume.withDensity` with respect to
`TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem map_unifCoord_eq_withDensity {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (i : ℕ) :
    (walkSpaceMeasure G hdeg).map (unifCoord (m := m) i) =
      volume.withDensity fun t ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 t) := by
  rw [(hasLaw_unifCoord G hdeg i).map_eq, TauCeti.Probability.uniformMeasure_eq_withDensity]
  simp_rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]

/-- Nonnegativity of `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem uniformPDFReal_zero_one_nonneg (t : ℝ) : 0 ≤ TauCeti.Probability.uniformPDFReal 0 1 t := by
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · rw [TauCeti.Probability.uniformPDFReal_of_mem ht]; norm_num
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem ht]

/-- Pointwise bound `|uniformPDFReal 0 1 t| ≤ 1`. -/
theorem abs_uniformPDFReal_zero_one_le (t : ℝ) :
    |TauCeti.Probability.uniformPDFReal 0 1 t| ≤ 1 := by
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;>
    [rw [TauCeti.Probability.uniformPDFReal_of_mem ht];
     rw [TauCeti.Probability.uniformPDFReal_of_notMem ht]] <;> norm_num

/-- Supremum norm `⨆ t : ℝ, |uniformPDFReal 0 1 t| = 1`. -/
theorem iSup_abs_uniformPDFReal_zero_one_eq :
    (⨆ t : ℝ, |TauCeti.Probability.uniformPDFReal 0 1 t|) = 1 := by
  refine le_antisymm (ciSup_le abs_uniformPDFReal_zero_one_le) ?_
  have h1 : |TauCeti.Probability.uniformPDFReal 0 1 1| = 1 := by
    rw [TauCeti.Probability.uniformPDFReal_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1)]
    norm_num
  exact h1.ge.trans (le_ciSup ⟨1, Set.forall_mem_range.mpr abs_uniformPDFReal_zero_one_le⟩ 1)

/-- Measurability of `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem measurable_uniformPDFReal_zero_one : Measurable (TauCeti.Probability.uniformPDFReal 0 1) :=
  TauCeti.Probability.measurable_uniformPDFReal

/-- The sequence `{walkCoord n}_{n ∈ ℕ}` has the canonical stationary lazy Markov chain law. -/
theorem hasLaw_walkCoord_process {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    HasLaw (fun ω n ↦ walkCoord (m := m) n ω)
      (TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin m)))
        (graphWalkKernel G hdeg).stdLazyKernel) (walkSpaceMeasure G hdeg) := by
  rw [show (fun ω (n : ℕ) ↦ walkCoord (m := m) n ω) = Prod.fst from by ext ω n; simp]
  exact ⟨measurable_fst.aemeasurable,
    by rw [walkSpaceMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩

/-- Stationarity of the vertex marginals: every `walkCoord i` has uniform law on `Fin m`. -/
theorem hasLaw_walkCoord_marginal {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (i : ℕ) :
    HasLaw (walkCoord (m := m) i) (uniformOn (Set.univ : Set (Fin m)))
      (walkSpaceMeasure G hdeg) := by
  have := isProbabilityMeasure_uniformOn_fin (m := m)
  have hlaw := ProbabilityTheory.HasLaw.eval_markovChainLaw
    (uniformOn (Set.univ : Set (Fin m))) (graphWalkKernel G hdeg).stdLazyKernel
    (hasLaw_walkCoord_process G hdeg) i
  rwa [(isReversible_graphWalkKernel G hdeg).invariant.stdLazyKernel.pow_comp i] at hlaw

private lemma natProcessAlphaMixing_prod_swap {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂] (X : ℕ → Ω → E₁) (Y : ℕ → Ω → E₂)
    (μ : Measure Ω) (k : ℕ) :
    ProbabilityTheory.natProcessAlphaMixing (fun i ω ↦ (X i ω, Y i ω)) μ k =
      ProbabilityTheory.natProcessAlphaMixing (fun i ω ↦ (Y i ω, X i ω)) μ k := by
  have hcomap : ∀ i : ℕ, MeasurableSpace.comap (fun ω ↦ (X i ω, Y i ω)) inferInstance =
      MeasurableSpace.comap (fun ω ↦ (Y i ω, X i ω)) inferInstance := fun i ↦
    le_antisymm
      (by rw [show (fun ω ↦ (X i ω, Y i ω)) = Prod.swap ∘ (fun ω ↦ (Y i ω, X i ω)) from rfl,
          ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_swap.comap_le)
      (by rw [show (fun ω ↦ (Y i ω, X i ω)) = Prod.swap ∘ (fun ω ↦ (X i ω, Y i ω)) from rfl,
          ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_swap.comap_le)
  simp_rw [natProcessAlphaMixing_def, natPastSigma_def, natFutureSigma_def, hcomap]

/-- Exponential strong ($\alpha$-) mixing of `(unifCoord, walkCoord)` under `walkSpaceMeasure`
with rate `c = 1 / 12800`. -/
theorem hasExpAlphaMixing_walkSpace {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    (hexp : G.IsEdgeExpander (1 / 2)) :
    HasExpAlphaMixing (walkSpaceMeasure G hdeg) (unifCoord (m := m)) (walkCoord (m := m))
      (1 / 12800) := by
  have := isProbabilityMeasure_uniformOn_fin (m := m)
  refine ⟨by norm_num, fun k ↦ ?_⟩
  let μ₁ := TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin m)))
    (graphWalkKernel G hdeg).stdLazyKernel
  let μ₂ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let X₁ : ℕ → (ℕ → Fin m) → Fin m := fun i x ↦ x i
  let Y₁ : ℕ → (ℕ → ℝ) → ℝ := fun i y ↦ y i
  have hbot := bottleneckRatio_graphWalkKernel_ge hm G hdeg hexp
  have hmix1 : ∀ j : ℕ, natProcessAlphaMixing X₁ μ₁ j ≤
      (1 / 4 : ℝ) * Real.exp (-(1 / 6400 : ℝ) * (j : ℝ)) := fun j ↦ by
    refine ((isReversible_graphWalkKernel G hdeg).natProcessAlphaMixing_stdLazyKernel_le_exp
      j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hsq : (1 / 6400 : ℝ) ≤ ((graphWalkKernel G hdeg).bottleneckRatio
        (uniformOn (Set.univ : Set (Fin m)))) ^ 2 / 4 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
  have hindep : iIndepFun Y₁ μ₂ := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map measurable_pi_apply,
      show μ₂.map (fun y (i : ℕ) ↦ Y₁ i y) = μ₂ from Measure.map_id,
      show (fun i ↦ μ₂.map (Y₁ i)) = fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1 from
        funext fun i ↦ (measurePreserving_eval_infinitePi _ i).map_eq]
  have hprod := natProcessAlphaMixing_prod_iid_le_exp_of_bound (μ₁ := μ₁) (μ₂ := μ₂)
    measurable_pi_apply measurable_pi_apply hindep hmix1 k
  rw [natProcessAlphaMixing_prod_swap, show (fun i ω ↦ (walkCoord (m := m) i ω,
      unifCoord (m := m) i ω)) = fun i (ω : (ℕ → Fin m) × (ℕ → ℝ)) ↦ (X₁ i ω.1, Y₁ i ω.2)
      from by ext i ω <;> simp [X₁, Y₁], walkSpaceMeasure_def]
  exact hprod.trans <| (mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (Real.exp_pos _).le).trans_eq (by ring_nf)

end ProductWalkSpace

section PathAndBallVC

/-- Almost surely, every consecutive step of `walkCoord` changes by graph distance at most `1`. -/
theorem ae_forall_edist_walkCoord_succ_le_one {m : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) :
    ∀ᵐ ω ∂(walkSpaceMeasure G hdeg),
      ∀ i : ℕ, G.edist (walkCoord i ω) (walkCoord (i + 1) ω) ≤ 1 := by
  have := isProbabilityMeasure_uniformOn_fin (m := m)
  rw [ae_all_iff]; intro i
  let μ₀ := uniformOn (Set.univ : Set (Fin m))
  let L := (graphWalkKernel G hdeg).stdLazyKernel
  let μ₁ := TauCeti.Probability.markovChainLaw μ₀ L
  let B : Set (Fin m × Fin m) := {p | 1 < G.edist p.1 p.2}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hpair_zero : (μ₁.map fun x : ℕ → Fin m ↦ (x i, x (i + 1))) B = 0 := by
    rw [TauCeti.Probability.markovChainLaw_map_pair_succ μ₀ L i, Measure.compProd_apply hB]
    have hzero : ∀ u : Fin m, L u (Prod.mk u ⁻¹' B) = 0 := fun u ↦ by
      rw [show L u (Prod.mk u ⁻¹' B) = ∑ v ∈ Finset.univ.filter (fun v ↦ 1 < G.edist u v),
          L u {v} from by
        rw [show Prod.mk u ⁻¹' B =
          (Finset.univ.filter (fun v ↦ 1 < G.edist u v) : Set (Fin m)) from by ext v; simp [B]]
        simp]
      exact Finset.sum_eq_zero fun v hv ↦
        graphWalkKernel_stdLazyKernel_apply_singleton_eq_zero G hdeg (Finset.mem_filter.mp hv).2
    simp [hzero]
  have hae₁ : ∀ᵐ x ∂μ₁, G.edist (x i) (x (i + 1)) ≤ 1 := by
    rw [ae_iff, show {x : ℕ → Fin m | ¬ G.edist (x i) (x (i + 1)) ≤ 1} =
        (fun x : ℕ → Fin m ↦ (x i, x (i + 1))) ⁻¹' B from by ext x; simp [B],
      ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))) hB]
    exact hpair_zero
  simpa using (show MeasurePreserving Prod.fst (walkSpaceMeasure G hdeg) μ₁ from by
    rw [walkSpaceMeasure_def]; exact measurePreserving_fst).quasiMeasurePreserving.ae hae₁

private lemma edist_walkCoord_add_le {m : ℕ} (G : SimpleGraph (Fin m))
    (ω : (ℕ → Fin m) × (ℕ → ℝ))
    (hstep : ∀ i : ℕ, G.edist (walkCoord i ω) (walkCoord (i + 1) ω) ≤ 1) (a k : ℕ) :
    G.edist (walkCoord a ω) (walkCoord (a + k) ω) ≤ (k : ℕ∞) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact (G.edist_triangle.trans (add_le_add ih (hstep (a + k)))).trans_eq (by norm_cast)

/-- Almost surely, the first `2 * r` walk coordinates lie inside a single closed `r`-ball
centered at `walkCoord r ω`. -/
theorem ae_exists_closedBall_all_one {m r : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (hr : 1 ≤ r) :
    ∀ᵐ ω ∂(walkSpaceMeasure G hdeg),
      ∃ v : Fin m, ∀ i < 2 * r, G.edist v (walkCoord i ω) ≤ (r : ℕ∞) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  filter_upwards [ae_forall_edist_walkCoord_succ_le_one G hdeg] with ω hstep
  refine ⟨walkCoord (k + 1) ω, fun i hi ↦ ?_⟩
  rcases le_or_gt i (k + 1) with hir | hri
  · have h1 := edist_walkCoord_add_le G ω hstep i (k + 1 - i)
    rw [SimpleGraph.edist_comm, Nat.add_sub_cancel' hir] at h1
    exact h1.trans (Nat.cast_le.mpr (Nat.sub_le (k + 1) i))
  · have h1 := edist_walkCoord_add_le G ω hstep (k + 1) (i - (k + 1))
    rw [Nat.add_sub_cancel' hri.le] at h1
    exact h1.trans (Nat.cast_le.mpr (by omega))

/-- Almost surely, every coordinate `unifCoord i` for `i < n` is strictly positive. -/
theorem ae_forall_lt_pos_unifCoord {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (n : ℕ) :
    ∀ᵐ ω ∂(walkSpaceMeasure G hdeg), ∀ i < n, 0 < unifCoord i ω := by
  have hIoc : ∀ᵐ ω ∂(walkSpaceMeasure G hdeg), ∀ i : ℕ, unifCoord i ω ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_unifCoord G hdeg i).quasiMeasurePreserving.ae
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [hIoc] with ω hω i _; exact (hω i).1

/-- Indicator function class of closed `r`-balls in `G`. -/
noncomputable def ballIndicatorClass {m : ℕ} (G : SimpleGraph (Fin m)) (r : ℕ) : Set (Fin m → ℝ) :=
  ProbabilityTheory.indicatorClass (closedBallFamily G r)

/-- Definitional expansion of `ballIndicatorClass`. -/
theorem ballIndicatorClass_def {m : ℕ} (G : SimpleGraph (Fin m)) (r : ℕ) :
    ballIndicatorClass G r = ProbabilityTheory.indicatorClass (closedBallFamily G r) := by
  rw [ballIndicatorClass]

/-- Membership characterization for `ballIndicatorClass`. -/
@[simp, grind =] theorem mem_ballIndicatorClass_iff {m : ℕ} {G : SimpleGraph (Fin m)} {r : ℕ}
    {f : Fin m → ℝ} :
    f ∈ ballIndicatorClass G r ↔
      ∃ v : Fin m, ({w : Fin m | G.edist v w ≤ (r : ℕ∞)}).indicator (1 : Fin m → ℝ) = f := by
  rw [ballIndicatorClass_def, ProbabilityTheory.mem_indicatorClass_iff]
  exact ⟨fun ⟨_, hC, h⟩ ↦ let ⟨v, hv⟩ := mem_closedBallFamily_iff.mp hC; ⟨v, hv ▸ h⟩,
    fun ⟨v, hv⟩ ↦ ⟨_, mem_closedBallFamily_iff.mpr ⟨v, rfl⟩, hv⟩⟩

private lemma ballIndicatorClass_eq_range {m : ℕ} (G : SimpleGraph (Fin m)) (r : ℕ) :
    ballIndicatorClass G r = Set.range fun v : Fin m ↦
      ({w : Fin m | G.edist v w ≤ (r : ℕ∞)}).indicator (1 : Fin m → ℝ) := by
  ext f; simp [mem_ballIndicatorClass_iff]

/-- Nonemptiness of `ballIndicatorClass G r` when `0 < m`. -/
theorem ballIndicatorClass_nonempty {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m)) (r : ℕ) :
    (ballIndicatorClass G r).Nonempty := by
  rw [ballIndicatorClass_def, ProbabilityTheory.indicatorClass_nonempty_iff]
  exact ⟨_, mem_closedBallFamily_iff.mpr ⟨⟨0, hm⟩, rfl⟩⟩

/-- Finiteness of `ballIndicatorClass G r`. -/
theorem ballIndicatorClass_finite {m : ℕ} (G : SimpleGraph (Fin m)) (r : ℕ) :
    (ballIndicatorClass G r).Finite :=
  ballIndicatorClass_eq_range G r ▸ Set.finite_range _

/-- Pointwise measurability of `ballIndicatorClass G r`: there exists a countable subset
`ℱ₀ ⊆ ballIndicatorClass G r` of measurable functions approximating every member pointwise. -/
theorem ballIndicatorClass_pointwiseMeasurable {m : ℕ} (G : SimpleGraph (Fin m)) (r : ℕ) :
    ∃ ℱ₀ : Set (Fin m → ℝ), ℱ₀ ⊆ ballIndicatorClass G r ∧ ℱ₀.Countable ∧
      (∀ g ∈ ℱ₀, Measurable g) ∧
      ∀ f ∈ ballIndicatorClass G r, ∃ seq : ℕ → Fin m → ℝ,
        (∀ k : ℕ, seq k ∈ ℱ₀) ∧
          ∀ z : Fin m, Filter.Tendsto (fun k ↦ seq k z) Filter.atTop (nhds (f z)) :=
  ⟨ballIndicatorClass G r, Set.Subset.rfl, (ballIndicatorClass_finite G r).countable,
    fun _ _ ↦ Measurable.of_discrete,
    fun f hf ↦ ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩⟩

/-- Nonnegativity of functions in `ballIndicatorClass G r`. -/
theorem ballIndicatorClass_nonneg {m : ℕ} {G : SimpleGraph (Fin m)} {r : ℕ}
    {f : Fin m → ℝ} (hf : f ∈ ballIndicatorClass G r) (z : Fin m) : 0 ≤ f z :=
  (ProbabilityTheory.mem_Icc_of_mem_indicatorClass hf z).1

/-- Measurability of functions in `ballIndicatorClass G r`. -/
theorem ballIndicatorClass_measurable {m : ℕ} {G : SimpleGraph (Fin m)} {r : ℕ}
    {f : Fin m → ℝ} (hf : f ∈ ballIndicatorClass G r) : Measurable f :=
  ProbabilityTheory.measurable_of_mem_indicatorClass (fun _ _ ↦ MeasurableSet.of_discrete) hf

/-- Uniform bound `|f z| ≤ 1` for functions in `ballIndicatorClass G r`. -/
theorem ballIndicatorClass_abs_le_one {m : ℕ} {G : SimpleGraph (Fin m)} {r : ℕ}
    {f : Fin m → ℝ} (hf : f ∈ ballIndicatorClass G r) (z : Fin m) : |f z| ≤ 1 :=
  ProbabilityTheory.abs_le_one_of_mem_indicatorClass hf z

/-- The constant envelope `κ := fun _ ↦ 1` bounds `ballIndicatorClass G r`, is measurable, and has
supremum `1`. -/
theorem ballIndicatorClass_sup_envelope_eq_one {m : ℕ} [Nonempty (Fin m)]
    (G : SimpleGraph (Fin m)) (r : ℕ) :
    let κ : Fin m → ℝ := fun _ ↦ 1
    (∀ f ∈ ballIndicatorClass G r, ∀ z : Fin m, |f z| ≤ κ z) ∧
      Measurable κ ∧ (⨆ z : Fin m, κ z) = 1 :=
  ⟨fun _ hf z ↦ ballIndicatorClass_abs_le_one hf z, measurable_const, ciSup_const⟩

/-- Cardinality upper bound on uniform $L^2$ covering numbers of `ballIndicatorClass G r` for every
`ε : ℝ` (including `ε = 0`). -/
theorem uniformLqCoveringNumber_ballIndicatorClass_le_card {m : ℕ}
    (G : SimpleGraph (Fin m)) (r : ℕ) (ε : ℝ) :
    uniformLqCoveringNumber 2 1 (ballIndicatorClass G r) ε ≤ (m : ℕ∞) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [uniformLqCoveringNumber_def]; refine iSup_le fun P ↦ ?_
  let ι := toLqFun 2 (P : Measure (Fin m))
  have hcov : Metric.IsCover (Real.toNNReal (2 * ε * 1)) (ι '' ballIndicatorClass G r)
      (ι '' ballIndicatorClass G r) := fun x hx ↦ ⟨x, hx, by simp⟩
  refine (hcov.coveringNumber_le_encard Set.Subset.rfl).trans ?_
  calc (ι '' ballIndicatorClass G r).encard
      ≤ (ballIndicatorClass G r).encard := Set.encard_image_le _ _
    _ ≤ (Set.univ : Set (Fin m)).encard := by
        rw [ballIndicatorClass_eq_range G r, ← Set.image_univ]; exact Set.encard_image_le _ _
    _ = (m : ℕ∞) := by simp

/-- Finiteness of `uniformLqCoveringNumber 2 1 (ballIndicatorClass G r) ε` for every `ε : ℝ`. -/
theorem uniformLqCoveringNumber_ballIndicatorClass_ne_top {m : ℕ}
    (G : SimpleGraph (Fin m)) (r : ℕ) (ε : ℝ) :
    uniformLqCoveringNumber 2 1 (ballIndicatorClass G r) ε ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top m)
    (uniformLqCoveringNumber_ballIndicatorClass_le_card G r ε)

/-- Polynomial uniform $L^2$ covering-number bound for `ballIndicatorClass G r` when
`(6 * r : ℕ∞) < G.egirth` and `0 < ε ≤ 1 / 2`. -/
theorem uniformLqCoveringNumber_ballIndicatorClass_le_poly {m : ℕ}
    (G : SimpleGraph (Fin m)) (r : ℕ) (hgirth : (6 * r : ℕ∞) < G.egirth)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ((uniformLqCoveringNumber 2 1 (ballIndicatorClass G r) ε).toNat : ℝ) ≤
      (141 : ℝ) ^ 2 * (1 / ε) ^ (8 : ℕ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let δ : ℝ≥0 := Real.toNNReal (2 * ε * 1)
  have hδ_coe : (δ : ℝ) = 2 * ε := by simp [δ, max_eq_left (by positivity : (0 : ℝ) ≤ 2 * ε)]
  have hδ0 : 0 < δ := by rw [← NNReal.coe_pos, hδ_coe]; positivity
  have hδ1 : (δ : ℝ) ≤ 1 := by rw [hδ_coe]; linarith
  have hvc := hasVCDimLe_closedBallFamily_two G r hgirth
  let N : ℕ := Nat.floor ((141 : ℝ) ^ 2 * (1 / ε) ^ (8 : ℕ))
  have hcov_all : uniformLqCoveringNumber 2 1 (ballIndicatorClass G r) ε ≤ (N : ℕ∞) := by
    rw [uniformLqCoveringNumber_def]
    refine iSup_le fun P ↦ (hvc.coveringNumber_image_indicatorClass_le (P : Measure (Fin m))
      (fun _ _ ↦ MeasurableSet.of_discrete) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by simp)
      (toLqFun 2 (P : Measure (Fin m))) (fun _ _ _ _ ↦ rfl) hδ0 hδ1).trans ?_
    rw [Nat.cast_le]; refine Nat.floor_mono ?_
    rw [show (35 * ((2 : ℕ) : ℝ) ^ 2 + 1) ^ (2 : ℕ) = (141 : ℝ) ^ 2 by norm_num,
      show (2 * ((2 : ℕ) : ℝ) * (2 : ℝ≥0∞).toReal) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, hδ_coe]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) hε0 (by linarith)) 8) (by positivity)
  exact (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hcov_all)).trans
    (Nat.floor_le (by positivity))

end PathAndBallVC

section ProductExpectationAndWitness

/-- Factorization of the product expectation for `S.indicator 1 (unifCoord i) * f (walkCoord i)`
under `walkSpaceMeasure`. -/
theorem integral_indicator_mul_ball_eq {m : ℕ} [Nonempty (Fin m)] (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20) (f : Fin m → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (i : ℕ) :
    ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω) * f (walkCoord i ω)
        ∂(walkSpaceMeasure G hdeg) =
      (TauCeti.Probability.uniformMeasure 0 1).real S *
        ∫ z : Fin m, f z ∂(uniformOn (Set.univ : Set (Fin m))) := by
  have := isProbabilityMeasure_uniformOn_fin (m := m)
  let μ₁ := TauCeti.Probability.markovChainLaw (uniformOn (Set.univ : Set (Fin m)))
    (graphWalkKernel G hdeg).stdLazyKernel
  let μ₂ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  rw [show (fun ω : (ℕ → Fin m) × (ℕ → ℝ) ↦
      S.indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω) * f (walkCoord i ω)) =
      fun ω ↦ f (ω.1 i) * S.indicator (fun _ ↦ (1 : ℝ)) (ω.2 i) from by ext ω; simp [mul_comm],
    walkSpaceMeasure_def, MeasureTheory.integral_prod_mul (μ := μ₁) (ν := μ₂)
    (fun x : ℕ → Fin m ↦ f (x i)) (fun y : ℕ → ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (y i))]
  have hmap₁ : μ₁.map (fun x : ℕ → Fin m ↦ x i) = uniformOn (Set.univ : Set (Fin m)) := by
    rw [← show (μ₁.prod μ₂).map Prod.fst = μ₁ from by
        rw [Measure.map_fst_prod, measure_univ, one_smul],
      Measure.map_map (measurable_pi_apply i) measurable_fst,
      ← (by ext ω; simp : walkCoord (m := m) i = (fun x : ℕ → Fin m ↦ x i) ∘ Prod.fst),
      ← walkSpaceMeasure_def, (hasLaw_walkCoord_marginal G hdeg i).map_eq]
  have h1 : ∫ x : ℕ → Fin m, f (x i) ∂μ₁ =
      ∫ z : Fin m, f z ∂(uniformOn (Set.univ : Set (Fin m))) := by
    rw [← hmap₁, MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
  have h2 : ∫ y : ℕ → ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (y i) ∂μ₂ =
      (TauCeti.Probability.uniformMeasure 0 1).real S := by
    rw [← integral_indicator_one hS,
      ← (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) i).map_eq,
      MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        (measurable_const.indicator hS).aestronglyMeasurable]; rfl
  rw [h1, h2, mul_comm]

/-- Product expectation upper bound `≤ (uniformMeasure 0 1).real S * (1 / 10)` when
`10 * 21 ^ r ≤ m`. -/
theorem integral_indicator_mul_ball_le {m : ℕ} [Nonempty (Fin m)] {r : ℕ} (hm : 10 * 21 ^ r ≤ m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hdeg : ∀ v : Fin m, G.degree v ≤ 20)
    {f : Fin m → ℝ} (hf : f ∈ ballIndicatorClass G r) {S : Set ℝ} (hS : MeasurableSet S)
    (i : ℕ) :
    ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (unifCoord i ω) * f (walkCoord i ω)
        ∂(walkSpaceMeasure G hdeg) ≤
      (TauCeti.Probability.uniformMeasure 0 1).real S * (1 / 10 : ℝ) := by
  rw [integral_indicator_mul_ball_eq G hdeg f hS i]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  obtain ⟨v, rfl⟩ := mem_ballIndicatorClass_iff.mp hf
  rw [integral_indicator_one MeasurableSet.of_discrete, uniformOn_fin_real_eq,
    div_le_iff₀ (Nat.cast_pos.mpr (Fin.pos (Classical.arbitrary (Fin m))))]
  linarith [show (({w : Fin m | G.edist v w ≤ (r : ℕ∞)} : Set (Fin m)).ncard : ℝ) ≤ (21 : ℝ) ^ r
    from by exact_mod_cast SimpleGraph.ncard_setOf_edist_le_of_degree_le G hdeg v r,
    show (10 : ℝ) * (21 : ℝ) ^ r ≤ (m : ℝ) from by exact_mod_cast hm]

/-- Existence of a high-girth bounded-degree `(1 / 2)`-edge-expander graph on `Fin m` satisfying
`m ≥ 10 * 21 ^ r`, `m ≥ 2`, and `G.egirth > 6 * r`. -/
theorem exists_expanderWalk_counterexample_graph (r : ℕ) (hr : 1 ≤ r) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      10 * 21 ^ r ≤ m ∧ 2 ≤ m ∧ (6 * r : ℕ∞) < G.egirth ∧
        (∀ [DecidableRel G.Adj] (v : Fin m), G.degree v ≤ 20) ∧
        (∀ [DecidableRel G.Adj], G.IsEdgeExpander (1 / 2)) := by
  obtain ⟨m, G, hm, hgirth, hdeg, hexp⟩ :=
    SimpleGraph.exists_highGirth_isEdgeExpander (6 * r) (10 * 21 ^ r)
  have h21 : 21 ≤ 21 ^ r := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 21) hr
  exact ⟨m, G, hm, by omega, hgirth, fun v ↦ (hdeg v).2, hexp⟩

/-- Joint non-vacuity witness showing that all standing hypotheses of both `Lemma 1`
(`lemma_maximal`, lines 189–205) and `Theorem 1` (`theorem_main`, lines 95–114) are jointly
satisfied by the lazy expander walk coupled with i.i.d. `Unif[0, 1]` coordinates and the closed
`r`-ball indicator class. -/
theorem exists_standing_hypotheses_witness (r : ℕ) (hr : 1 ≤ r) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      let _inst : DecidableRel G.Adj := Classical.decRel G.Adj
      ∃ (hdeg : ∀ v : Fin m, G.degree v ≤ 20),
        let P := walkSpaceMeasure G hdeg
        let U := unifCoord (m := m)
        let Z := walkCoord (m := m)
        let ℱ := ballIndicatorClass G r
        let κ : Fin m → ℝ := fun _ ↦ 1
        let g : ℝ → ℝ := TauCeti.Probability.uniformPDFReal 0 1
        10 * 21 ^ r ≤ m ∧ 2 ≤ m ∧ (6 * r : ℕ∞) < G.egirth ∧ IsProbabilityMeasure P ∧
          (∀ i : ℕ, Measurable (U i)) ∧ (∀ i : ℕ, Measurable (Z i)) ∧
          HasExpAlphaMixing P U Z (1 / 12800) ∧
          (∀ i : ℕ, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
          (∀ i : ℕ, P.map (U i) = volume.withDensity fun t ↦ ENNReal.ofReal (g t)) ∧
          (Measurable g ∧ (∀ t : ℝ, 0 ≤ g t ∧ |g t| ≤ 1) ∧ (⨆ t : ℝ, |g t|) = 1) ∧
          ℱ.Nonempty ∧ (∀ f ∈ ℱ, ∀ z : Fin m, 0 ≤ f z ∧ |f z| ≤ κ z) ∧
          Measurable κ ∧ (⨆ z : Fin m, κ z) = 1 ∧
          (∃ ℱ₀ ⊆ ℱ, ℱ₀.Countable ∧ (∀ h ∈ ℱ₀, Measurable h) ∧
            ∀ f ∈ ℱ, ∃ seq : ℕ → Fin m → ℝ, (∀ k : ℕ, seq k ∈ ℱ₀) ∧
              ∀ z : Fin m, Filter.Tendsto (fun k ↦ seq k z) Filter.atTop (nhds (f z))) ∧
          (∀ ε : ℝ, uniformLqCoveringNumber 2 1 ℱ ε ≤ (m : ℕ∞) ∧
            uniformLqCoveringNumber 2 1 ℱ ε ≠ ⊤) ∧
          (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
            ((uniformLqCoveringNumber 2 1 ℱ ε).toNat : ℝ) ≤ (141 : ℝ) ^ 2 * (1 / ε) ^ (8 : ℕ)) := by
  classical
  obtain ⟨m, G, hm, hm2, hgirth, hdeg_all, hexp_all⟩ :=
    exists_expanderWalk_counterexample_graph r hr
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let _inst : DecidableRel G.Adj := Classical.decRel G.Adj
  refine ⟨m, G, hdeg_all, hm, hm2, hgirth, isProbabilityMeasure_walkSpaceMeasure G hdeg_all,
    measurable_unifCoord, measurable_walkCoord,
    hasExpAlphaMixing_walkSpace hm2 G hdeg_all hexp_all,
    hasLaw_unifCoord G hdeg_all, map_unifCoord_eq_withDensity G hdeg_all,
    ⟨measurable_uniformPDFReal_zero_one,
      fun t ↦ ⟨uniformPDFReal_zero_one_nonneg t, abs_uniformPDFReal_zero_one_le t⟩,
      iSup_abs_uniformPDFReal_zero_one_eq⟩,
    ballIndicatorClass_nonempty (by omega) G r,
    fun f hf z ↦ ⟨ballIndicatorClass_nonneg hf z, ballIndicatorClass_abs_le_one hf z⟩,
    measurable_const, ciSup_const, ballIndicatorClass_pointwiseMeasurable G r,
    fun ε ↦ ⟨uniformLqCoveringNumber_ballIndicatorClass_le_card G r ε,
      uniformLqCoveringNumber_ballIndicatorClass_ne_top G r ε⟩,
    fun hε0 hε1 ↦ uniformLqCoveringNumber_ballIndicatorClass_le_poly G r hgirth hε0 hε1⟩

end ProductExpectationAndWitness

end Papers.arxiv_2307_01328
