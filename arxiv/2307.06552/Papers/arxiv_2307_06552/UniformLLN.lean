module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Continuous Mapping and Uniform Convergence in Probability for LAGO Trials

This module formalizes the Continuous Mapping Theorem, stage-wise uniform intervention
convergence, Chebyshev weak laws of large numbers for triangular arrays, and uniform
convergence in probability of LAGO estimating equations over compact parameter sets from
Bing, Spiegelman, Nevo, and Lok (`arXiv:2307.06552v1`).

## Main declarations

* `Papers.arxiv_2307_06552.tendsto_measureReal_dist_ge_of_continuousAt`: Continuous Mapping
  Theorem for convergence in probability along any filter.
* `Papers.arxiv_2307_06552.tendsto_measureReal_sup_dist_ge`: uniform convergence in probability
  of center-wise actual interventions `hAdh j (X n j)` to `hAdh j (xLim j)` across finitely many
  centers.
* `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_norm_ge_of_lipschitzInProb_of_isCompact` and
  `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_norm_ge_of_lipschitz_of_isCompact`: uniform
  convergence in probability on compact subsets of metric spaces under stochastic and deterministic
  Lipschitz bounds.
* `Papers.arxiv_2307_06552.tendsto_measureReal_inv_mul_sum_norm_ge_of_indep`: Chebyshev weak law
  of large numbers for triangular arrays of independent bounded mean-zero Hilbert-space vectors.
* `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_weightedErrorSum_of_compact_ge`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_weightedErrorSum_ge`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_deterministicDrift_ge`, and
  `Papers.arxiv_2307_06552.tendsto_measureReal_sSup_estimatingEq_ge`: uniform convergence
  in probability of weighted stage-center-patient error sums, deterministic design drifts, and
  LAGO estimating equations over compact parameter sets.

## Source correspondence

From `arXiv:2307.06552v1` (`main.tex`):

* Appendix B, Lemma B.1 and Appendix D, Lemma D.1:
  `tendsto_measureReal_dist_ge_of_continuousAt` and `tendsto_measureReal_sup_dist_ge`.
* Section 4, Equation `\label{consistency_main_body}`, Appendix B.1, Equations
  `\label{U-u separation}`--`\label{G5_term_general}`, and Appendix D, Theorem
  `\label{K>2 thm}`:
  `tendsto_measureReal_sSup_norm_ge_of_lipschitzInProb_of_isCompact`,
  `tendsto_measureReal_sSup_norm_ge_of_lipschitz_of_isCompact`,
  `tendsto_measureReal_inv_mul_sum_norm_ge_of_indep`,
  `tendsto_measureReal_sSup_weightedErrorSum_of_compact_ge`,
  `tendsto_measureReal_sSup_weightedErrorSum_ge`,
  `tendsto_measureReal_sSup_deterministicDrift_ge`, and
  `tendsto_measureReal_sSup_estimatingEq_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2307_06552

/-! ### 1. Continuous Mapping Theorem and Stage-wise Uniform Intervention Convergence -/

section ContinuousMapping

/-- **Continuous Mapping Theorem for convergence in probability.** If `X n` converges in
`(P n).real`-probability to `x₀` along a filter `l` and `f` is continuous at `x₀`, then
`f ∘ X n` converges in `(P n).real`-probability to `f x₀` along `l`. -/
theorem tendsto_measureReal_dist_ge_of_continuousAt
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {X : ∀ n, Ω n → α} {x₀ : α} {f : α → β}
    (hX : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω) x₀}) l (𝓝 0))
    (hf : ContinuousAt f x₀) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ dist (f (X n ω)) (f x₀)}) l (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hCont⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδ)
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_ (measure_ne_top (P n) _)
  intro ω hω
  by_contra hlt
  exact (not_le_of_gt (hCont (lt_of_not_ge hlt))) hω

/-- Equivalence between thresholding the finite fold of `max` above `0` and an existential
witness over a finset when the threshold `ε` is strictly positive. -/
private lemma le_finset_fold_max_iff {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ε ≤ s.fold max 0 g ↔ ∃ j ∈ s, ε ≤ g j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [not_le_of_gt hε]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, le_max_iff, ih]
    simp

/-- Finite union bound in `(P n).real`-probability for the maximum over a finset of random
nonnegative deviations. -/
private lemma tendsto_measureReal_finset_fold_max_ge
    {κ ι : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {l : Filter κ}
    (s : Finset ι) (f : ι → ∀ n, Ω n → ℝ)
    (hf : ∀ j ∈ s, ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ f j n ω}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ s.fold max 0 (fun j ↦ f j n ω)}) l (𝓝 0) := by
  intro ε hε
  have hSub : ∀ n, {ω | ε ≤ s.fold max 0 (fun j ↦ f j n ω)} =
      ⋃ j ∈ s, {ω | ε ≤ f j n ω} := fun n ↦ by
    ext ω
    simp [le_finset_fold_max_iff s (fun j ↦ f j n ω) hε]
  simp_rw [hSub]
  have hSum : Tendsto (fun n ↦ ∑ j ∈ s, (P n).real {ω | ε ≤ f j n ω}) l (𝓝 0) := by
    simpa using tendsto_finsetSum s fun j hj ↦ hf j hj ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_biUnion_finset_le s _

/-- **Uniform convergence in probability of center-wise actual interventions.** If for each
center `j : Fin M`, the recommended intervention `X n j` converges in `(P n).real`-probability to
`xLim j` and the adherence map `hAdh j` is continuous at `xLim j`, then the maximum distance
`max_{j < M} dist (hAdh j (X n j ω)) (hAdh j (xLim j))` converges in probability to `0`. -/
theorem tendsto_measureReal_sup_dist_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {M : ℕ} (X : ∀ n, Fin M → Ω n → α) (xLim : Fin M → α) (hAdh : Fin M → α → β)
    (hX : ∀ (j : Fin M) (δ : ℝ), 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X n j ω) (xLim j)}) l (𝓝 0))
    (hCont : ∀ j : Fin M, ContinuousAt (hAdh j) (xLim j)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ Finset.univ.fold max 0 fun j ↦
        dist (hAdh j (X n j ω)) (hAdh j (xLim j))}) l (𝓝 0) := by
  refine tendsto_measureReal_finset_fold_max_ge Finset.univ
    (fun j n ω ↦ dist (hAdh j (X n j ω)) (hAdh j (xLim j))) fun j _ ↦ ?_
  exact tendsto_measureReal_dist_ge_of_continuousAt (hX j) (hCont j)

end ContinuousMapping

/-! ### 2. Uniform Convergence in Probability on Compact Sets and Chebyshev LLN -/

section UniformLLN

/-- **Uniform convergence in probability on a compact set under stochastic Lipschitz control.**
On a compact nonempty subset `B` of a pseudometric space `E`, if `Z n : Ω n → E → F` is
Lipschitz on `B` with random Lipschitz constant `L n ω` such that `(P n).real {M₀ ≤ L n} → 0`
for some `M₀ > 0`, and `‖Z n ω β‖ → 0` in `(P n).real`-probability for every `β ∈ B`, then
`sup_{β ∈ B} ‖Z n ω β‖` converges in `(P n).real`-probability to `0`. -/
theorem tendsto_measureReal_sSup_norm_ge_of_lipschitzInProb_of_isCompact
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {B : Set E} (hB : IsCompact B) (hBne : B.Nonempty)
    (Z : ∀ n, Ω n → E → F) (L : ∀ n, Ω n → ℝ)
    (hLip : ∀ n ω, ∀ β₁ ∈ B, ∀ β₂ ∈ B,
      ‖Z n ω β₁ - Z n ω β₂‖ ≤ L n ω * dist β₁ β₂)
    {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hL : Tendsto (fun n ↦ (P n).real {ω | M₀ ≤ L n ω}) l (𝓝 0))
    (hPt : ∀ β ∈ B, ∀ δ > 0,
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ ‖Z n ω β‖}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ sSup ((fun β : B ↦ ‖Z n ω β.1‖) '' Set.univ)}) l (𝓝 0) := by
  intro ε hε
  let δ : ℝ := ε / (3 * M₀)
  have hδ : 0 < δ := by positivity
  have hCov : B ⊆ ⋃ c ∈ B, Metric.ball c δ :=
    fun β hβ ↦ Set.mem_biUnion hβ (Metric.mem_ball_self hδ)
  obtain ⟨F_set, hFB_set, hFfin, hFcov_set⟩ :=
    hB.elim_finite_subcover_image (fun c _ ↦ Metric.isOpen_ball) hCov
  let F : Finset E := hFfin.toFinset
  have hFB : ∀ c ∈ F, c ∈ B := fun c hc ↦ hFB_set (hFfin.mem_toFinset.mp hc)
  have hFcov : B ⊆ ⋃ c ∈ F, Metric.ball c δ := fun β hβ ↦ by
    obtain ⟨c, hcF, hβc⟩ := Set.mem_iUnion₂.mp (hFcov_set hβ)
    exact Set.mem_iUnion₂.mpr ⟨c, hFfin.mem_toFinset.mpr hcF, hβc⟩
  obtain ⟨β₀, hβ₀⟩ := hBne
  have hEventSub : ∀ n,
      {ω | ε ≤ sSup ((fun β : B ↦ ‖Z n ω β.1‖) '' Set.univ)} ⊆
      {ω | M₀ ≤ L n ω} ∪ ⋃ c ∈ F, {ω | ε / 3 ≤ ‖Z n ω c‖} := by
    intro n ω hω
    by_contra hNot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_le] at hNot
    rcases hNot with ⟨hLω, hFω⟩
    have hS_ne : ((fun ab : B ↦ ‖Z n ω ab.1‖) '' Set.univ).Nonempty :=
      ⟨‖Z n ω β₀‖, ⟨β₀, hβ₀⟩, Set.mem_univ _, rfl⟩
    have hSup_le : sSup ((fun ab : B ↦ ‖Z n ω ab.1‖) '' Set.univ) ≤ 2 * ε / 3 := by
      refine csSup_le hS_ne ?_
      rintro y ⟨⟨β, hβ⟩, _, rfl⟩
      obtain ⟨c, hcF, hβc⟩ := Set.mem_iUnion₂.mp (hFcov hβ)
      have hcB : c ∈ B := hFB c hcF
      have hdist : dist β c < δ := Metric.mem_ball.mp hβc
      have h1 : ‖Z n ω β - Z n ω c‖ ≤ M₀ * δ := by
        calc ‖Z n ω β - Z n ω c‖
            ≤ L n ω * dist β c := hLip n ω β hβ c hcB
          _ ≤ M₀ * dist β c := mul_le_mul_of_nonneg_right hLω.le dist_nonneg
          _ ≤ M₀ * δ := mul_le_mul_of_nonneg_left hdist.le hM₀.le
      have hM₀δ : M₀ * δ = ε / 3 := by dsimp only [δ]; field_simp
      have h2 : ‖Z n ω c‖ < ε / 3 := hFω c hcF
      calc ‖Z n ω β‖
          = ‖(Z n ω β - Z n ω c) + Z n ω c‖ := by simp
        _ ≤ ‖Z n ω β - Z n ω c‖ + ‖Z n ω c‖ := norm_add_le _ _
        _ ≤ M₀ * δ + ε / 3 := add_le_add h1 h2.le
        _ = 2 * ε / 3 := by linarith
    have hω' : ε ≤ sSup ((fun ab : B ↦ ‖Z n ω ab.1‖) '' Set.univ) := hω
    linarith
  have hRHS : Tendsto
      (fun n ↦ (P n).real {ω | M₀ ≤ L n ω} + ∑ c ∈ F, (P n).real {ω | ε / 3 ≤ ‖Z n ω c‖})
      l (𝓝 0) := by
    have hFin : Tendsto (fun n ↦ ∑ c ∈ F, (P n).real {ω | ε / 3 ≤ ‖Z n ω c‖}) l (𝓝 0) := by
      simpa using tendsto_finsetSum F fun c hc ↦ hPt c (hFB c hc) (ε / 3) (by positivity)
    simpa using hL.add hFin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  calc (P n).real {ω | ε ≤ sSup ((fun ab : B ↦ ‖Z n ω ab.1‖) '' Set.univ)}
      ≤ (P n).real ({ω | M₀ ≤ L n ω} ∪ ⋃ c ∈ F, {ω | ε / 3 ≤ ‖Z n ω c‖}) :=
        measureReal_mono (hEventSub n) (measure_ne_top (P n) _)
    _ ≤ (P n).real {ω | M₀ ≤ L n ω} + (P n).real (⋃ c ∈ F, {ω | ε / 3 ≤ ‖Z n ω c‖}) :=
        measureReal_union_le _ _
    _ ≤ (P n).real {ω | M₀ ≤ L n ω} + ∑ c ∈ F, (P n).real {ω | ε / 3 ≤ ‖Z n ω c‖} :=
        add_le_add le_rfl (measureReal_biUnion_finset_le F _)

/-- **Uniform convergence in probability on a compact set under a uniform Lipschitz bound.**
On a compact nonempty subset `B` of a pseudometric space `E`, if `S n : Ω n → E → F` is
uniformly Lipschitz on `B` and converges pointwise in `(P n).real`-probability to `0` at every
`β ∈ B`, then `sup_{β ∈ B} ‖S n ω β‖` converges in `(P n).real`-probability to `0`. -/
theorem tendsto_measureReal_sSup_norm_ge_of_lipschitz_of_isCompact
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {B : Set E} (hB : IsCompact B) (hBne : B.Nonempty)
    (S : ∀ n, Ω n → E → F)
    (hLip : ∃ L ≥ 0, ∀ n ω, ∀ β₁ ∈ B, ∀ β₂ ∈ B,
      ‖S n ω β₁ - S n ω β₂‖ ≤ L * dist β₁ β₂)
    (hPt : ∀ β ∈ B, ∀ δ > 0,
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ ‖S n ω β‖}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ sSup ((fun β : B ↦ ‖S n ω β.1‖) '' Set.univ)}) l (𝓝 0) := by
  obtain ⟨L, _, hLip'⟩ := hLip
  refine tendsto_measureReal_sSup_norm_ge_of_lipschitzInProb_of_isCompact
    hB hBne S (fun _ _ ↦ L) hLip' (by linarith : 0 < L + 1) ?_ hPt
  have hEmpty : ∀ n, {ω : Ω n | L + 1 ≤ L} = ∅ := fun n ↦ by ext ω; simp
  simp_rw [hEmpty, measureReal_empty]
  exact tendsto_const_nhds

/-- **Chebyshev weak law of large numbers for triangular arrays of independent bounded mean-zero
Hilbert-space vectors.** If `X n 0, ..., X n (m n - 1)` are mutually independent, measurable,
mean-zero, uniformly bounded in norm by `C`, and `m n → ∞` along `l`, then
`(m n : ℝ)⁻¹ • ∑ i : Fin (m n), X n i ω` converges in `(P n).real`-probability to `0`. -/
theorem tendsto_measureReal_inv_mul_sum_norm_ge_of_indep
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {m : κ → ℕ} (hm : Tendsto m l atTop)
    (X : ∀ n, Fin (m n) → Ω n → F)
    (hMeas : ∀ n i, Measurable (X n i))
    (hIndep : ∀ n, iIndepFun (X n) (P n))
    (hMean : ∀ n i, ∫ ω, X n i ω ∂(P n) = 0)
    {C : ℝ} (hBdd : ∀ n i ω, ‖X n i ω‖ ≤ C) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ ‖(m n : ℝ)⁻¹ • ∑ i : Fin (m n), X n i ω‖}) l (𝓝 0) := by
  intro ε hε
  have hEv : ∀ᶠ n in l,
      (P n).real {ω | ε ≤ ‖(m n : ℝ)⁻¹ • ∑ i : Fin (m n), X n i ω‖} ≤
      C ^ 2 / ((m n : ℝ) * ε ^ 2) := by
    filter_upwards [hm (eventually_ge_atTop 1)] with n hn
    have hmPos : (0 : ℝ) < m n := Nat.cast_pos.mpr hn
    let S : Ω n → F := fun ω ↦ (m n : ℝ)⁻¹ • ∑ i : Fin (m n), X n i ω
    have hMemLp : ∀ i : Fin (m n), MemLp (X n i) 2 (P n) := fun i ↦
      MemLp.of_bound (hMeas n i).aestronglyMeasurable C (.of_forall (hBdd n i))
    have hSMemLp : MemLp S 2 (P n) := by
      refine ((memLp_finsetSum' Finset.univ fun i _ ↦ hMemLp i).const_smul
        (m n : ℝ)⁻¹).ae_eq (.of_forall fun ω ↦ ?_)
      simp [S]
    have hSInt : Integrable (fun ω ↦ ‖S ω‖ ^ 2) (P n) :=
      (memLp_two_iff_integrable_sq_norm hSMemLp.aestronglyMeasurable).mp hSMemLp
    have hCheb : (P n).real {ω | ε ≤ ‖S ω‖} ≤ (∫ ω, ‖S ω‖ ^ 2 ∂(P n)) / ε ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        (TauCeti.meas_ge_le_integral_norm_sq_div_sq hSInt hε)
    have hVar : ∫ ω, ‖S ω‖ ^ 2 ∂(P n) =
        ((m n : ℝ)⁻¹) ^ 2 * ∑ i : Fin (m n), ∫ ω, ‖X n i ω‖ ^ 2 ∂(P n) := by
      have hNormSq : (fun ω ↦ ‖S ω‖ ^ 2) =
          fun ω ↦ ((m n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin (m n), X n i ω‖ ^ 2 := by
        ext ω; simp [S, norm_smul, mul_pow]
      rw [hNormSq, integral_const_mul]
      congr 1
      exact TauCeti.integral_norm_sum_sq_of_pairwise_indepFun
        (fun i _ ↦ hMemLp i) (fun i _ ↦ hMean n i)
        (fun i _ j _ hij ↦ (hIndep n).indepFun hij)
    have hTermBdd : ∀ i : Fin (m n), ∫ ω, ‖X n i ω‖ ^ 2 ∂(P n) ≤ C ^ 2 := fun i ↦ by
      calc ∫ ω, ‖X n i ω‖ ^ 2 ∂(P n)
          ≤ ∫ _ : Ω n, C ^ 2 ∂(P n) :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
              (integrable_const _) (.of_forall fun ω ↦ pow_le_pow_left₀ (norm_nonneg _)
                (hBdd n i ω) 2)
        _ = C ^ 2 := by simp
    have hBound : (∫ ω, ‖S ω‖ ^ 2 ∂(P n)) / ε ^ 2 ≤ C ^ 2 / ((m n : ℝ) * ε ^ 2) := by
      rw [hVar]
      have hSumLe : ∑ i : Fin (m n), ∫ ω, ‖X n i ω‖ ^ 2 ∂(P n) ≤ (m n : ℝ) * C ^ 2 := by
        calc ∑ i : Fin (m n), ∫ ω, ‖X n i ω‖ ^ 2 ∂(P n)
            ≤ ∑ _i : Fin (m n), C ^ 2 := Finset.sum_le_sum fun i _ ↦ hTermBdd i
          _ = (m n : ℝ) * C ^ 2 := by simp
      have h1 : ((m n : ℝ)⁻¹) ^ 2 * ∑ i : Fin (m n), ∫ ω, ‖X n i ω‖ ^ 2 ∂(P n) ≤
          ((m n : ℝ)⁻¹) ^ 2 * ((m n : ℝ) * C ^ 2) :=
        mul_le_mul_of_nonneg_left hSumLe (sq_nonneg _)
      have h2 : ((m n : ℝ)⁻¹) ^ 2 * ((m n : ℝ) * C ^ 2) = C ^ 2 / (m n : ℝ) := by field_simp
      calc (((m n : ℝ)⁻¹) ^ 2 * ∑ i : Fin (m n), ∫ ω, ‖X n i ω‖ ^ 2 ∂(P n)) / ε ^ 2
          ≤ (C ^ 2 / (m n : ℝ)) / ε ^ 2 := by gcongr; exact h1.trans_eq h2
        _ = C ^ 2 / ((m n : ℝ) * ε ^ 2) := by ring
    exact hCheb.trans hBound
  have hLim : Tendsto (fun n ↦ C ^ 2 / ((m n : ℝ) * ε ^ 2)) l (𝓝 0) := by
    have hmReal : Tendsto (fun n ↦ (m n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
    have hDenom : Tendsto (fun n ↦ (m n : ℝ) * ε ^ 2) l atTop :=
      Tendsto.atTop_mul_const (sq_pos_of_pos hε) hmReal
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hDenom)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hEv

private lemma continuous_eval_param {p q : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F]
    (φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → F)
    (hφ : Continuous (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E ↦
      φ x.1.1 x.1.2 x.2))
    (a : EuclideanSpace ℝ (Fin p)) (z₀ : EuclideanSpace ℝ (Fin q)) :
    Continuous (fun β : E ↦ φ a z₀ β) :=
  hφ.comp (((continuous_const (X := E)).prodMk (continuous_const (X := E))).prodMk continuous_id)

private lemma tendsto_measureReal_sSup_empty {κ : Type*} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (l : Filter κ)
    {α : Type*} [IsEmpty α] (f : ∀ n, Ω n → α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ sSup ((f n ω) '' Set.univ)}) l (𝓝 0) := by
  have hEmpty : ∀ n, {ω | ε ≤ sSup ((f n ω) '' Set.univ)} = ∅ := fun n ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hImg : (f n ω) '' Set.univ = ∅ :=
      Set.image_eq_empty.mpr (Set.eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim x)
    rw [hImg, Real.sSup_empty]
    exact hε
  simp_rw [hEmpty, measureReal_empty]
  exact tendsto_const_nhds

/-- Subadditivity in probability for `sSup` over a compact set `B` of a finite sum of
continuous functions. -/
private lemma tendsto_measureReal_sSup_sum_ge
    {κ ι : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {B : Set E} (hB : IsCompact B) (s : Finset ι) (S : ι → ∀ n, Ω n → E → F)
    (hCont : ∀ idx ∈ s, ∀ n ω, ContinuousOn (S idx n ω) B)
    (hTend : ∀ idx ∈ s, ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ sSup ((fun β : B ↦ ‖S idx n ω β.1‖) '' Set.univ)}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ sSup ((fun β : B ↦ ‖∑ idx ∈ s, S idx n ω β.1‖) '' Set.univ)}) l (𝓝 0) := by
  intro ε hε
  rcases B.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
  · have : IsEmpty ↥(∅ : Set E) := ⟨fun x ↦ x.2⟩
    exact tendsto_measureReal_sSup_empty P l _ hε
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · have hEmpty : ∀ n,
        {ω | ε ≤ sSup ((fun β : B ↦ ‖∑ idx ∈ (∅ : Finset ι), S idx n ω β.1‖) '' Set.univ)} =
        ∅ := fun n ↦ by
      ext ω
      simp only [Finset.sum_empty, norm_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]
      have hIm : (fun _ : B ↦ (0 : ℝ)) '' Set.univ = {0} := by
        ext r
        simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff, Subtype.exists]
        exact ⟨fun ⟨x, hx, h⟩ ↦ h.symm, fun h ↦ ⟨β₀, hβ₀, h.symm⟩⟩
      rw [hIm, csSup_singleton]
      exact hε
    simp_rw [hEmpty, measureReal_empty]
    exact tendsto_const_nhds
  have hMpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hsne.card_pos
  have hSub : ∀ n,
      {ω | ε ≤ sSup ((fun β : B ↦ ‖∑ idx ∈ s, S idx n ω β.1‖) '' Set.univ)} ⊆
      ⋃ idx ∈ s, {ω | ε / s.card ≤ sSup ((fun β : B ↦ ‖S idx n ω β.1‖) '' Set.univ)} := by
    intro n ω hω
    by_contra hNot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hNot
    have hS_ne : ((fun β : B ↦ ‖∑ idx ∈ s, S idx n ω β.1‖) '' Set.univ).Nonempty :=
      ⟨‖∑ idx ∈ s, S idx n ω β₀‖, ⟨β₀, hβ₀⟩, Set.mem_univ _, rfl⟩
    have hPointLe : sSup ((fun β : B ↦ ‖∑ idx ∈ s, S idx n ω β.1‖) '' Set.univ) ≤
        ∑ idx ∈ s, sSup ((fun β' : B ↦ ‖S idx n ω β'.1‖) '' Set.univ) := by
      refine csSup_le hS_ne ?_
      rintro y ⟨⟨β, hβ⟩, _, rfl⟩
      calc ‖∑ idx ∈ s, S idx n ω β‖
          ≤ ∑ idx ∈ s, ‖S idx n ω β‖ := norm_sum_le s _
        _ ≤ ∑ idx ∈ s, sSup ((fun β' : B ↦ ‖S idx n ω β'.1‖) '' Set.univ) := by
            refine Finset.sum_le_sum fun idx hidx ↦ ?_
            have hImEq : (fun β' : B ↦ ‖S idx n ω β'.1‖) '' Set.univ =
                (fun x : E ↦ ‖S idx n ω x‖) '' B := by ext r; simp
            rw [hImEq]
            exact le_csSup (hB.bddAbove_image (hCont idx hidx n ω).norm)
              (Set.mem_image_of_mem _ hβ)
    have hSumLt : ∑ idx ∈ s, sSup ((fun β' : B ↦ ‖S idx n ω β'.1‖) '' Set.univ) < ε := by
      calc ∑ idx ∈ s, sSup ((fun β' : B ↦ ‖S idx n ω β'.1‖) '' Set.univ)
          < ∑ _idx ∈ s, (ε / s.card) :=
            Finset.sum_lt_sum_of_nonempty hsne fun idx hidx ↦ hNot idx hidx
        _ = ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_div_cancel₀ ε hMpos.ne'
    exact (not_le_of_gt (hPointLe.trans_lt hSumLt)) hω
  have hSum : Tendsto (fun n ↦ ∑ idx ∈ s,
      (P n).real {ω | ε / s.card ≤ sSup ((fun β : B ↦ ‖S idx n ω β.1‖) '' Set.univ)}) l (𝓝 0) := by
    simpa using tendsto_finsetSum s fun idx hidx ↦ hTend idx hidx (ε / s.card) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ ↦ measureReal_nonneg) fun n ↦
      (measureReal_mono (hSub n) (measure_ne_top (P n) _)).trans
        (measureReal_biUnion_finset_le s _)

/-- Core uniform convergence in probability over a compact product `K_a × B` for a single
center's average of independent mean-zero bounded terms. -/
private lemma tendsto_measureReal_exists_prod_errorSum_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F_err F_out : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F_err]
    [MeasurableSpace F_err] [OpensMeasurableSpace F_err]
    [NormedAddCommGroup F_out] [InnerProductSpace ℝ F_out] [CompleteSpace F_out]
    [MeasurableSpace F_out] [BorelSpace F_out] [SecondCountableTopology F_out]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {p q : ℕ} {K_a : Set (EuclideanSpace ℝ (Fin p))} (hKa : IsCompact K_a)
    {B : Set E} (hB : IsCompact B)
    {K_err : Set F_err} (hKε : IsCompact K_err)
    (Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → F_err → F_out)
    (hΦ : Continuous (fun x :
      ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E) × F_err ↦
      Φ x.1.1.1 x.1.1.2 x.1.2 x.2))
    (z_kj : EuclideanSpace ℝ (Fin q))
    (N_kj : κ → ℕ) (totalN : κ → ℕ)
    (htotalN : ∀ n, N_kj n ≤ totalN n)
    (hN : Tendsto N_kj l atTop)
    (ε_kj : ∀ n, Fin (N_kj n) → Ω n → F_err)
    (hε_mem : ∀ n i ω, ε_kj n i ω ∈ K_err)
    (hε_meas : ∀ n i, Measurable (ε_kj n i))
    (hε_indep : ∀ n, iIndepFun (ε_kj n) (P n))
    (hΦ_mean : ∀ n i a β, a ∈ K_a → β ∈ B →
      ∫ ω, Φ a z_kj β (ε_kj n i ω) ∂(P n) = 0) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | ∃ a ∈ K_a, ∃ β ∈ B, δ ≤
        ‖(totalN n : ℝ)⁻¹ • ∑ i : Fin (N_kj n), Φ a z_kj β (ε_kj n i ω)‖}) l (𝓝 0) := by
  intro δ hδ
  let P_ab : Set (EuclideanSpace ℝ (Fin p) × E) := K_a ×ˢ B
  have hPab : IsCompact P_ab := hKa.prod hB
  let g : (EuclideanSpace ℝ (Fin p) × E) × F_err → F_out :=
    fun x ↦ Φ x.1.1 z_kj x.1.2 x.2
  have hg_cont : Continuous g := by
    have hEmb : Continuous (fun x : (EuclideanSpace ℝ (Fin p) × E) × F_err ↦
        (((x.1.1, z_kj), x.1.2), x.2)) :=
      (((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    exact hΦ.comp hEmb
  have hg_uc : UniformContinuousOn g (P_ab ×ˢ K_err) :=
    (hPab.prod hKε).uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨η, hη, hUnif⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (δ / 3) (by positivity)
  have hCov : P_ab ⊆ ⋃ c ∈ P_ab, Metric.ball c η :=
    fun ab hab ↦ Set.mem_biUnion hab (Metric.mem_ball_self hη)
  obtain ⟨F_set, hFP_set, hFfin, hFcov_set⟩ :=
    hPab.elim_finite_subcover_image (fun c _ ↦ Metric.isOpen_ball) hCov
  let F : Finset (EuclideanSpace ℝ (Fin p) × E) := hFfin.toFinset
  have hFP : ∀ c ∈ F, c ∈ P_ab := fun c hc ↦ hFP_set (hFfin.mem_toFinset.mp hc)
  have hFcov : P_ab ⊆ ⋃ c ∈ F, Metric.ball c η := fun ab hab ↦ by
    obtain ⟨c, hcF, habc⟩ := Set.mem_iUnion₂.mp (hFcov_set hab)
    exact Set.mem_iUnion₂.mpr ⟨c, hFfin.mem_toFinset.mpr hcF, habc⟩
  let S : ∀ n, Ω n → EuclideanSpace ℝ (Fin p) × E → F_out :=
    fun n ω ab ↦ (totalN n : ℝ)⁻¹ • ∑ i : Fin (N_kj n), Φ ab.1 z_kj ab.2 (ε_kj n i ω)
  have hEventSub : ∀ n,
      {ω | ∃ a ∈ K_a, ∃ β ∈ B, δ ≤ ‖S n ω (a, β)‖} ⊆
      ⋃ c ∈ F, {ω | 2 * δ / 3 ≤ ‖S n ω c‖} := by
    intro n ω ⟨a, ha, β, hβ, hω⟩
    have hab : (a, β) ∈ P_ab := ⟨ha, hβ⟩
    obtain ⟨c, hcF, habc⟩ := Set.mem_iUnion₂.mp (hFcov hab)
    refine Set.mem_iUnion₂.mpr ⟨c, hcF, ?_⟩
    have hcP : c ∈ P_ab := hFP c hcF
    have hDiff : ‖S n ω c - S n ω (a, β)‖ ≤ δ / 3 := by
      rcases Nat.eq_zero_or_pos (N_kj n) with hN0 | hNpos
      · have hEmptyUniv : (Finset.univ : Finset (Fin (N_kj n))) = ∅ :=
          Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ Nat.not_lt_zero i.1 (hN0 ▸ i.isLt)⟩
        have hS0 : ∀ x, S n ω x = 0 := fun x ↦ by
          dsimp [S]; rw [hEmptyUniv, Finset.sum_empty, smul_zero]
        rw [hS0 c, hS0 (a, β), sub_self, norm_zero]
        positivity
      · have hTotPos : (0 : ℝ) < totalN n := Nat.cast_pos.mpr (lt_of_lt_of_le hNpos (htotalN n))
        have hRatioLe : (N_kj n : ℝ) * (totalN n : ℝ)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hTotPos]
          exact Nat.cast_le.mpr (htotalN n)
        have hTerm : ∀ i : Fin (N_kj n),
            ‖Φ c.1 z_kj c.2 (ε_kj n i ω) - Φ a z_kj β (ε_kj n i ω)‖ ≤ δ / 3 := by
          intro i
          rw [← dist_eq_norm]
          refine (hUnif (c, ε_kj n i ω) ⟨hcP, hε_mem n i ω⟩
            ((a, β), ε_kj n i ω) ⟨⟨ha, hβ⟩, hε_mem n i ω⟩ ?_).le
          simpa [Prod.dist_eq, hη, dist_comm] using Metric.mem_ball.mp habc
        calc ‖S n ω c - S n ω (a, β)‖
            = ‖(totalN n : ℝ)⁻¹ • ∑ i : Fin (N_kj n),
                (Φ c.1 z_kj c.2 (ε_kj n i ω) - Φ a z_kj β (ε_kj n i ω))‖ := by
              simp only [S, ← smul_sub, ← Finset.sum_sub_distrib]
          _ = (totalN n : ℝ)⁻¹ * ‖∑ i : Fin (N_kj n),
                (Φ c.1 z_kj c.2 (ε_kj n i ω) - Φ a z_kj β (ε_kj n i ω))‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          _ ≤ (totalN n : ℝ)⁻¹ * ∑ i : Fin (N_kj n),
                ‖Φ c.1 z_kj c.2 (ε_kj n i ω) - Φ a z_kj β (ε_kj n i ω)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ ≤ (totalN n : ℝ)⁻¹ * ∑ _i : Fin (N_kj n), (δ / 3) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hTerm i)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = ((N_kj n : ℝ) * (totalN n : ℝ)⁻¹) * (δ / 3) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ 1 * (δ / 3) := mul_le_mul_of_nonneg_right hRatioLe (by positivity)
          _ = δ / 3 := one_mul _
    change 2 * δ / 3 ≤ ‖S n ω c‖
    have hTri : ‖S n ω (a, β)‖ ≤ ‖S n ω c‖ + ‖S n ω (a, β) - S n ω c‖ := by
      calc ‖S n ω (a, β)‖ = ‖S n ω c + (S n ω (a, β) - S n ω c)‖ := by simp
        _ ≤ ‖S n ω c‖ + ‖S n ω (a, β) - S n ω c‖ := norm_add_le _ _
    have hSymm : ‖S n ω (a, β) - S n ω c‖ ≤ δ / 3 := by simpa [norm_sub_rev] using hDiff
    linarith
  have hPtCenter : ∀ c ∈ F, Tendsto (fun n ↦ (P n).real {ω | 2 * δ / 3 ≤ ‖S n ω c‖}) l (𝓝 0) := by
    intro c hcF
    have hcP : c ∈ P_ab := hFP c hcF
    obtain ⟨C_c, hCc⟩ := hKε.bddAbove_image
      (hg_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn
    let Y : ∀ n, Fin (N_kj n) → Ω n → F_out := fun n i ω ↦ Φ c.1 z_kj c.2 (ε_kj n i ω)
    have hY_meas : ∀ n i, Measurable (Y n i) := fun n i ↦
      (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp (hε_meas n i)
    have hY_indep : ∀ n, iIndepFun (Y n) (P n) := fun n ↦
      (hε_indep n).comp (fun _ e ↦ Φ c.1 z_kj c.2 e)
        (fun _ ↦ (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable)
    have hY_mean : ∀ n i, ∫ ω, Y n i ω ∂(P n) = 0 := fun n i ↦ hΦ_mean n i c.1 c.2 hcP.1 hcP.2
    have hY_bdd : ∀ n i ω, ‖Y n i ω‖ ≤ C_c := fun n i ω ↦
      hCc (Set.mem_image_of_mem _ (hε_mem n i ω))
    have hAvg := tendsto_measureReal_inv_mul_sum_norm_ge_of_indep
      hN Y hY_meas hY_indep hY_mean hY_bdd (2 * δ / 3) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAvg
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_ (measure_ne_top (P n) _)
    intro ω hω
    rcases Nat.eq_zero_or_pos (N_kj n) with hN0 | hNpos
    · have hEmptyUniv : (Finset.univ : Finset (Fin (N_kj n))) = ∅ :=
        Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ Nat.not_lt_zero i.1 (hN0 ▸ i.isLt)⟩
      have hS0 : S n ω c = 0 := by
        dsimp [S]; rw [hEmptyUniv, Finset.sum_empty, smul_zero]
      change 2 * δ / 3 ≤ ‖S n ω c‖ at hω
      rw [hS0, norm_zero] at hω
      linarith
    · have hTotPos : (0 : ℝ) < totalN n := Nat.cast_pos.mpr (lt_of_lt_of_le hNpos (htotalN n))
      have hRatioLe : (N_kj n : ℝ) * (totalN n : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hTotPos]; exact Nat.cast_le.mpr (htotalN n)
      have hEq : S n ω c =
          ((N_kj n : ℝ) * (totalN n : ℝ)⁻¹) • ((N_kj n : ℝ)⁻¹ • ∑ i : Fin (N_kj n), Y n i ω) := by
        have hNne : (N_kj n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNpos).ne'
        simp only [S, Y, smul_smul]; congr 1; field_simp
      have hNormLe : ‖S n ω c‖ ≤ ‖(N_kj n : ℝ)⁻¹ • ∑ i : Fin (N_kj n), Y n i ω‖ := by
        rw [hEq, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) hRatioLe
      exact hω.trans hNormLe
  have hSum : Tendsto (fun n ↦ ∑ c ∈ F, (P n).real {ω | 2 * δ / 3 ≤ ‖S n ω c‖}) l (𝓝 0) := by
    simpa using tendsto_finsetSum F hPtCenter
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ ↦ measureReal_nonneg) fun n ↦
      (measureReal_mono (hEventSub n) (measure_ne_top (P n) _)).trans
        (measureReal_biUnion_finset_le F _)

/-- **Master uniform convergence in probability for weighted error sums (compact action set).**
For a jointly continuous family `φ` on `(a, z, β)` and compact subsets `K_a` (containing all
realized interventions `A n k j ω`) and `B` (parameter space), if the stage-center-patient
errors `ε n k j i` are mutually independent within each `(n, k, j)`, mean zero, and uniformly
bounded by `C_err`, and `N n k j → ∞` along `l`, then the normalized sum over `(k, j, i)`
converges uniformly in probability on `B` to `0`. -/
theorem tendsto_measureReal_sSup_weightedErrorSum_of_compact_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {p q : ℕ} {ι : Type*} [Fintype ι]
    (φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → EuclideanSpace ℝ ι)
    (hφ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E ↦
      φ x.1.1 x.1.2 x.2))
    {K_a : Set (EuclideanSpace ℝ (Fin p))} (hKa : IsCompact K_a) (_hKa_ne : K_a.Nonempty)
    {B : Set E} (hB : IsCompact B)
    {K : ℕ} {J : Fin K → ℕ}
    (N : κ → ∀ k : Fin K, Fin (J k) → ℕ) (totalN : κ → ℕ)
    (htotalN : ∀ n k j, N n k j ≤ totalN n)
    (hN : ∀ k j, Tendsto (fun n ↦ N n k j) l atTop)
    (z : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin q))
    (A : ∀ n (k : Fin K), Fin (J k) → Ω n → EuclideanSpace ℝ (Fin p))
    (hA_mem : ∀ n k j ω, A n k j ω ∈ K_a)
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (hε_indep : ∀ n k j, iIndepFun (ε n k j) (P n))
    (hε_mean : ∀ n k j i, ∫ ω, ε n k j i ω ∂(P n) = 0)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ sSup ((fun β : B ↦
        ‖(totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • φ (A n k j ω) (z k j) β.1‖) '' Set.univ)}) l (𝓝 0) := by
  intro δ hδ
  rcases B.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
  · exact tendsto_measureReal_sSup_empty P l _ hδ
  let C' : ℝ := max C_err 0
  have hKε : IsCompact (Set.Icc (-C') C') := isCompact_Icc
  let Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → ℝ → EuclideanSpace ℝ ι :=
    fun a z₀ β e ↦ e • φ a z₀ β
  have hΦ : Continuous (fun x :
      ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E) × ℝ ↦
      Φ x.1.1.1 x.1.1.2 x.1.2 x.2) :=
    continuous_snd.smul (hφ.comp continuous_fst)
  let Z : (Σ k : Fin K, Fin (J k)) → ∀ n, Ω n → E → EuclideanSpace ℝ ι :=
    fun kj n ω β ↦ (totalN n : ℝ)⁻¹ • ∑ i : Fin (N n kj.1 kj.2),
      ε n kj.1 kj.2 i ω • φ (A n kj.1 kj.2 ω) (z kj.1 kj.2) β
  have hZ_eq : ∀ n ω β,
      (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
        ε n k j i ω • φ (A n k j ω) (z k j) β =
      ∑ kj : (Σ k : Fin K, Fin (J k)), Z kj n ω β := by
    intro n ω β
    rw [← Fintype.sum_sigma', Finset.smul_sum]
  simp_rw [hZ_eq]
  refine tendsto_measureReal_sSup_sum_ge hB Finset.univ Z ?_ ?_ δ hδ
  · intro kj _ n ω
    refine Continuous.continuousOn ?_
    change Continuous (fun β : E ↦ (totalN n : ℝ)⁻¹ • ∑ i : Fin (N n kj.1 kj.2),
      ε n kj.1 kj.2 i ω • φ (A n kj.1 kj.2 ω) (z kj.1 kj.2) β)
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_eval_param φ hφ (A n kj.1 kj.2 ω) (z kj.1 kj.2)).const_smul
        (ε n kj.1 kj.2 i ω)).const_smul (totalN n : ℝ)⁻¹
  · intro kj _ η hη
    have hProd := tendsto_measureReal_exists_prod_errorSum_ge
      hKa hB hKε Φ hΦ (z kj.1 kj.2) (fun n ↦ N n kj.1 kj.2) totalN
      (fun n ↦ htotalN n kj.1 kj.2) (hN kj.1 kj.2) (fun n ↦ ε n kj.1 kj.2)
      (fun n i ω ↦ Set.mem_Icc.mpr ⟨by
        linarith [neg_abs_le (ε n kj.1 kj.2 i ω), hε_bdd n kj.1 kj.2 i ω, le_max_left C_err 0],
        (le_abs_self _).trans ((hε_bdd n kj.1 kj.2 i ω).trans (le_max_left C_err 0))⟩)
      (fun n i ↦ hε_meas n kj.1 kj.2 i) (fun n ↦ hε_indep n kj.1 kj.2)
      (fun n i a β _ _ ↦ by simp [Φ, integral_smul_const, hε_mean n kj.1 kj.2 i]) (η / 2)
      (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hProd
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_ (measure_ne_top (P n) _)
    intro ω hω
    have hExistsBeta : ∃ β ∈ B, η / 2 ≤ ‖Z kj n ω β‖ := by
      by_contra hNot
      push Not at hNot
      have hS_ne : ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ).Nonempty :=
        ⟨‖Z kj n ω β₀‖, ⟨β₀, hβ₀⟩, Set.mem_univ _, rfl⟩
      have hLe : sSup ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ) ≤ η / 2 := by
        refine csSup_le hS_ne ?_
        rintro _ ⟨⟨β, hβ⟩, _, rfl⟩
        exact (hNot β hβ).le
      have hω' : η ≤ sSup ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ) := hω
      linarith
    obtain ⟨β, hβ, hZβ⟩ := hExistsBeta
    exact ⟨A n kj.1 kj.2 ω, hA_mem n kj.1 kj.2 ω, β, hβ, hZβ⟩

/-- **Master uniform convergence in probability for weighted error sums (convergent
interventions).** For a jointly continuous family `φ` on `(a, z, β)` and a compact parameter set
`B`, if the actual interventions `A n k j` converge in `(P n).real`-probability to `aLim k j`,
the errors `ε n k j i` are mutually independent within each `(n, k, j)`, mean zero, and uniformly
bounded by `C_err`, and `N n k j → ∞` along `l`, then the normalized sum over `(k, j, i)`
converges uniformly in probability on `B` to `0`. -/
theorem tendsto_measureReal_sSup_weightedErrorSum_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {p q : ℕ} {ι : Type*} [Fintype ι]
    (φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → EuclideanSpace ℝ ι)
    (hφ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E ↦
      φ x.1.1 x.1.2 x.2))
    {B : Set E} (hB : IsCompact B)
    {K : ℕ} {J : Fin K → ℕ}
    (N : κ → ∀ k : Fin K, Fin (J k) → ℕ) (totalN : κ → ℕ)
    (htotalN : ∀ n k j, N n k j ≤ totalN n)
    (hN : ∀ k j, Tendsto (fun n ↦ N n k j) l atTop)
    (z : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin q))
    (A : ∀ n (k : Fin K), Fin (J k) → Ω n → EuclideanSpace ℝ (Fin p))
    (aLim : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hA : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (A n k j ω) (aLim k j)}) l (𝓝 0))
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (hε_indep : ∀ n k j, iIndepFun (ε n k j) (P n))
    (hε_mean : ∀ n k j i, ∫ ω, ε n k j i ω ∂(P n) = 0)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ sSup ((fun β : B ↦
        ‖(totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • φ (A n k j ω) (z k j) β.1‖) '' Set.univ)}) l (𝓝 0) := by
  intro δ hδ
  rcases B.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
  · exact tendsto_measureReal_sSup_empty P l _ hδ
  let C' : ℝ := max C_err 0
  have hKε : IsCompact (Set.Icc (-C') C') := isCompact_Icc
  let Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → ℝ → EuclideanSpace ℝ ι :=
    fun a z₀ β e ↦ e • φ a z₀ β
  have hΦ : Continuous (fun x :
      ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E) × ℝ ↦
      Φ x.1.1.1 x.1.1.2 x.1.2 x.2) :=
    continuous_snd.smul (hφ.comp continuous_fst)
  let Z : (Σ k : Fin K, Fin (J k)) → ∀ n, Ω n → E → EuclideanSpace ℝ ι :=
    fun kj n ω β ↦ (totalN n : ℝ)⁻¹ • ∑ i : Fin (N n kj.1 kj.2),
      ε n kj.1 kj.2 i ω • φ (A n kj.1 kj.2 ω) (z kj.1 kj.2) β
  have hZ_eq : ∀ n ω β,
      (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
        ε n k j i ω • φ (A n k j ω) (z k j) β =
      ∑ kj : (Σ k : Fin K, Fin (J k)), Z kj n ω β := by
    intro n ω β
    rw [← Fintype.sum_sigma', Finset.smul_sum]
  simp_rw [hZ_eq]
  refine tendsto_measureReal_sSup_sum_ge hB Finset.univ Z ?_ ?_ δ hδ
  · intro kj _ n ω
    refine Continuous.continuousOn ?_
    change Continuous (fun β : E ↦ (totalN n : ℝ)⁻¹ • ∑ i : Fin (N n kj.1 kj.2),
      ε n kj.1 kj.2 i ω • φ (A n kj.1 kj.2 ω) (z kj.1 kj.2) β)
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_eval_param φ hφ (A n kj.1 kj.2 ω) (z kj.1 kj.2)).const_smul
        (ε n kj.1 kj.2 i ω)).const_smul (totalN n : ℝ)⁻¹
  · intro kj _ η hη
    let K_a : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall (aLim kj.1 kj.2) 1
    have hKa : IsCompact K_a := isCompact_closedBall _ _
    have hProd := tendsto_measureReal_exists_prod_errorSum_ge
      hKa hB hKε Φ hΦ (z kj.1 kj.2) (fun n ↦ N n kj.1 kj.2) totalN
      (fun n ↦ htotalN n kj.1 kj.2) (hN kj.1 kj.2) (fun n ↦ ε n kj.1 kj.2)
      (fun n i ω ↦ Set.mem_Icc.mpr ⟨by
        linarith [neg_abs_le (ε n kj.1 kj.2 i ω), hε_bdd n kj.1 kj.2 i ω, le_max_left C_err 0],
        (le_abs_self _).trans ((hε_bdd n kj.1 kj.2 i ω).trans (le_max_left C_err 0))⟩)
      (fun n i ↦ hε_meas n kj.1 kj.2 i) (fun n ↦ hε_indep n kj.1 kj.2)
      (fun n i a β _ _ ↦ by simp [Φ, integral_smul_const, hε_mean n kj.1 kj.2 i]) (η / 2)
      (by positivity)
    have hBall : Tendsto
        (fun n ↦ (P n).real {ω | 1 ≤ dist (A n kj.1 kj.2 ω) (aLim kj.1 kj.2)}) l (𝓝 0) :=
      hA kj.1 kj.2 1 zero_lt_one
    have hRHS : Tendsto (fun n ↦
        (P n).real {ω | 1 ≤ dist (A n kj.1 kj.2 ω) (aLim kj.1 kj.2)} +
        (P n).real {ω | ∃ a ∈ K_a, ∃ β ∈ B, η / 2 ≤
          ‖(totalN n : ℝ)⁻¹ • ∑ i : Fin (N n kj.1 kj.2),
            Φ a (z kj.1 kj.2) β (ε n kj.1 kj.2 i ω)‖}) l (𝓝 0) := by
      simpa using hBall.add hProd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hSub :
        {ω | η ≤ sSup ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ)} ⊆
        {ω | 1 ≤ dist (A n kj.1 kj.2 ω) (aLim kj.1 kj.2)} ∪
        {ω | ∃ a ∈ K_a, ∃ β ∈ B, η / 2 ≤
          ‖(totalN n : ℝ)⁻¹ • ∑ i : Fin (N n kj.1 kj.2),
            Φ a (z kj.1 kj.2) β (ε n kj.1 kj.2 i ω)‖} := by
      intro ω hω
      by_cases hDist : 1 ≤ dist (A n kj.1 kj.2 ω) (aLim kj.1 kj.2)
      · exact Or.inl hDist
      · right
        have hMemKa : A n kj.1 kj.2 ω ∈ K_a := Metric.mem_closedBall.mpr (le_of_not_ge hDist)
        have hExistsBeta : ∃ β ∈ B, η / 2 ≤ ‖Z kj n ω β‖ := by
          by_contra hNot
          push Not at hNot
          have hS_ne : ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ).Nonempty :=
            ⟨‖Z kj n ω β₀‖, ⟨β₀, hβ₀⟩, Set.mem_univ _, rfl⟩
          have hLe : sSup ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ) ≤ η / 2 := by
            refine csSup_le hS_ne ?_
            rintro _ ⟨⟨β, hβ⟩, _, rfl⟩
            exact (hNot β hβ).le
          have hω' : η ≤ sSup ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ) := hω
          linarith
        obtain ⟨β, hβ, hZβ⟩ := hExistsBeta
        exact ⟨A n kj.1 kj.2 ω, hMemKa, β, hβ, hZβ⟩
    exact (measureReal_mono hSub (measure_ne_top (P n) _)).trans (measureReal_union_le _ _)

/-- **Master uniform convergence in probability for deterministic-design drift.** For a jointly
continuous family `ψ` on `(a, z, β)` and a compact parameter set `B`, if the actual interventions
`A n k j` converge in `(P n).real`-probability to `aLim k j` and the center sample-size ratios
`(N n k j : ℝ) / (totalN n : ℝ)` converge to `α k j` along `l`, then the empirical design-weighted
average converges uniformly in probability on `B` to the limiting design-weighted average. -/
theorem tendsto_measureReal_sSup_deterministicDrift_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {B : Set E} (hB : IsCompact B)
    {p q : ℕ} (ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → F)
    (hψ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E ↦
      ψ x.1.1 x.1.2 x.2))
    {K : ℕ} {J : Fin K → ℕ}
    (N : κ → ∀ k : Fin K, Fin (J k) → ℕ) (totalN : κ → ℕ)
    (α : ∀ k : Fin K, Fin (J k) → ℝ)
    (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalN n : ℝ)) l (𝓝 (α k j)))
    (z : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin q))
    (A : ∀ n (k : Fin K), Fin (J k) → Ω n → EuclideanSpace ℝ (Fin p))
    (aLim : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hA : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (A n k j ω) (aLim k j)}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ sSup ((fun β : B ↦
        ‖(totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k),
            (N n k j : ℝ) • ψ (A n k j ω) (z k j) β.1 -
          ∑ k : Fin K, ∑ j : Fin (J k),
            α k j • ψ (aLim k j) (z k j) β.1‖) '' Set.univ)}) l (𝓝 0) := by
  intro ε hε
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact tendsto_measureReal_sSup_empty P l _ hε
  obtain ⟨β₀, hβ₀⟩ := hBne
  let Z : (Σ k : Fin K, Fin (J k)) → ∀ n, Ω n → E → F :=
    fun kj n ω β ↦
      ((N n kj.1 kj.2 : ℝ) / (totalN n : ℝ)) • ψ (A n kj.1 kj.2 ω) (z kj.1 kj.2) β -
      α kj.1 kj.2 • ψ (aLim kj.1 kj.2) (z kj.1 kj.2) β
  have hZ_eq : ∀ n ω β,
      (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k),
          (N n k j : ℝ) • ψ (A n k j ω) (z k j) β -
        ∑ k : Fin K, ∑ j : Fin (J k),
          α k j • ψ (aLim k j) (z k j) β =
      ∑ kj : (Σ k : Fin K, Fin (J k)), Z kj n ω β := by
    intro n ω β
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum, smul_smul, inv_mul_eq_div, ← Finset.sum_sub_distrib,
      ← Fintype.sum_sigma']
    rfl
  simp_rw [hZ_eq]
  refine tendsto_measureReal_sSup_sum_ge hB Finset.univ Z ?_ ?_ ε hε
  · intro kj _ n ω
    refine Continuous.continuousOn ?_
    have h1 : Continuous (fun β : E ↦ ψ (A n kj.1 kj.2 ω) (z kj.1 kj.2) β) :=
      hψ.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
    have h2 : Continuous (fun β : E ↦ ψ (aLim kj.1 kj.2) (z kj.1 kj.2) β) :=
      hψ.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
    exact (h1.const_smul _).sub (h2.const_smul _)
  · intro kj _ η hη
    let k := kj.1
    let j := kj.2
    let r : κ → ℝ := fun n ↦ (N n k j : ℝ) / (totalN n : ℝ)
    have hr : Tendsto r l (𝓝 (α k j)) := hRatio k j
    let R_a : ℝ := |α k j| + 1
    have hRa_pos : 0 < R_a := by positivity
    have hrBdd : ∀ᶠ n in l, |r n| ≤ R_a := by
      filter_upwards [Metric.tendsto_nhds.mp hr 1 zero_lt_one] with n hn
      rw [Real.dist_eq] at hn
      linarith [abs_sub_abs_le_abs_sub (r n) (α k j)]
    have hContLim : Continuous (fun β : E ↦ ‖ψ (aLim k j) (z k j) β‖) :=
      (hψ.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)).norm
    obtain ⟨M_ψ, hMψ⟩ := hB.bddAbove_image hContLim.continuousOn
    have hMψ_nn : 0 ≤ M_ψ :=
      (norm_nonneg _).trans (hMψ (Set.mem_image_of_mem _ hβ₀))
    let M' : ℝ := max M_ψ 1
    have hM'_pos : 0 < M' := by positivity
    have hrDiff : ∀ᶠ n in l, |r n - α k j| * M' < η / 2 := by
      have hMul : Tendsto (fun n ↦ |r n - α k j| * M') l (𝓝 0) := by
        have hDist : Tendsto (fun n ↦ dist (r n) (α k j)) l (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hr
        simpa [Real.dist_eq] using hDist.mul_const M'
      exact hMul (Iio_mem_nhds (by positivity))
    let K_a : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall (aLim k j) 1
    have hKa : IsCompact K_a := isCompact_closedBall _ _
    let g : EuclideanSpace ℝ (Fin p) × E → F := fun ab ↦ ψ ab.1 (z k j) ab.2
    have hg_cont : Continuous g :=
      hψ.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    have hg_uc : UniformContinuousOn g (K_a ×ˢ B) :=
      (hKa.prod hB).uniformContinuousOn_of_continuous hg_cont.continuousOn
    obtain ⟨δ₁, hδ₁, hUnif⟩ :=
      Metric.uniformContinuousOn_iff.mp hg_uc (η / (2 * R_a)) (by positivity)
    let δ : ℝ := min δ₁ 1
    have hδ : 0 < δ := lt_min hδ₁ zero_lt_one
    have hEv : ∀ᶠ n in l,
        (P n).real {ω | η ≤ sSup ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ)} ≤
        (P n).real {ω | δ ≤ dist (A n k j ω) (aLim k j)} := by
      filter_upwards [hrBdd, hrDiff] with n hrn hrDn
      refine measureReal_mono ?_ (measure_ne_top (P n) _)
      intro ω hω
      by_contra hDist
      have hDistLt : dist (A n k j ω) (aLim k j) < δ := lt_of_not_ge hDist
      have hMemKa : A n k j ω ∈ K_a :=
        Metric.mem_closedBall.mpr (hDistLt.le.trans (min_le_right _ _))
      have hLimKa : aLim k j ∈ K_a := Metric.mem_closedBall_self zero_le_one
      have hS_ne : ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ).Nonempty :=
        ⟨‖Z kj n ω β₀‖, ⟨β₀, hβ₀⟩, Set.mem_univ _, rfl⟩
      have hLe : sSup ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ) ≤ η / 2 + |r n - α k j| * M' := by
        refine csSup_le hS_ne ?_
        rintro y ⟨⟨β, hβ⟩, _, rfl⟩
        have hSplit : Z kj n ω β =
            r n • (ψ (A n k j ω) (z k j) β - ψ (aLim k j) (z k j) β) +
            (r n - α k j) • ψ (aLim k j) (z k j) β := by
          simp only [Z, r, smul_sub, sub_smul]; abel
        have hProdDist : dist (A n k j ω, β) (aLim k j, β) < δ₁ := by
          simpa [Prod.dist_eq] using hDistLt.trans_le (min_le_left _ _)
        have hDiffPsi : ‖ψ (A n k j ω) (z k j) β - ψ (aLim k j) (z k j) β‖ < η / (2 * R_a) := by
          rw [← dist_eq_norm]
          exact hUnif (A n k j ω, β) ⟨hMemKa, hβ⟩ (aLim k j, β) ⟨hLimKa, hβ⟩ hProdDist
        have h1 : ‖r n • (ψ (A n k j ω) (z k j) β - ψ (aLim k j) (z k j) β)‖ ≤
            R_a * (η / (2 * R_a)) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hrn hDiffPsi.le (norm_nonneg _) hRa_pos.le
        have hRaEq : R_a * (η / (2 * R_a)) = η / 2 := by field_simp
        have h2 : ‖(r n - α k j) • ψ (aLim k j) (z k j) β‖ ≤ |r n - α k j| * M' := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            ((hMψ (Set.mem_image_of_mem _ hβ)).trans (le_max_left _ _)) (abs_nonneg _)
        change ‖Z kj n ω β‖ ≤ η / 2 + |r n - α k j| * M'
        rw [hSplit]
        exact (norm_add_le _ _).trans (add_le_add (h1.trans_eq hRaEq) h2)
      have hω' : η ≤ sSup ((fun β : B ↦ ‖Z kj n ω β.1‖) '' Set.univ) := hω
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hA k j δ hδ)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hEv

/-- **Uniform convergence in probability of LAGO estimating equations.** Combines the weighted
error-sum and deterministic-drift uniform convergence lemmas into the full uniform convergence
`sup_{β ∈ B} ‖U_n(β) - u(β)‖ →_P 0` on compact parameter sets. -/
theorem tendsto_measureReal_sSup_estimatingEq_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {p q : ℕ} {ι : Type*} [Fintype ι]
    (φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → EuclideanSpace ℝ ι)
    (hφ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E ↦
      φ x.1.1 x.1.2 x.2))
    (ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → E → EuclideanSpace ℝ ι)
    (hψ : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × E ↦
      ψ x.1.1 x.1.2 x.2))
    {B : Set E} (hB : IsCompact B)
    {K : ℕ} {J : Fin K → ℕ}
    (N : κ → ∀ k : Fin K, Fin (J k) → ℕ) (totalN : κ → ℕ)
    (htotalN : ∀ n k j, N n k j ≤ totalN n)
    (hN : ∀ k j, Tendsto (fun n ↦ N n k j) l atTop)
    (α : ∀ k : Fin K, Fin (J k) → ℝ)
    (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalN n : ℝ)) l (𝓝 (α k j)))
    (z : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin q))
    (A : ∀ n (k : Fin K), Fin (J k) → Ω n → EuclideanSpace ℝ (Fin p))
    (aLim : ∀ k : Fin K, Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hA : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (A n k j ω) (aLim k j)}) l (𝓝 0))
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (hε_indep : ∀ n k j, iIndepFun (ε n k j) (P n))
    (hε_mean : ∀ n k j i, ∫ ω, ε n k j i ω ∂(P n) = 0)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ sSup ((fun β : B ↦
        ‖((totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
            ε n k j i ω • φ (A n k j ω) (z k j) β.1 +
          (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k),
            (N n k j : ℝ) • ψ (A n k j ω) (z k j) β.1) -
          ∑ k : Fin K, ∑ j : Fin (J k),
            α k j • ψ (aLim k j) (z k j) β.1‖) '' Set.univ)}) l (𝓝 0) := by
  intro δ hδ
  have h1 := tendsto_measureReal_sSup_weightedErrorSum_ge
    φ hφ hB N totalN htotalN hN z A aLim hA ε hε_meas hε_indep hε_mean hε_bdd
  have h2 := tendsto_measureReal_sSup_deterministicDrift_ge
    hB ψ hψ N totalN α hRatio z A aLim hA
  let Z : Bool → ∀ n, Ω n → E → EuclideanSpace ℝ ι
    | true, n, ω, β => (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
        ε n k j i ω • φ (A n k j ω) (z k j) β
    | false, n, ω, β =>
        (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k),
          (N n k j : ℝ) • ψ (A n k j ω) (z k j) β -
        ∑ k : Fin K, ∑ j : Fin (J k),
          α k j • ψ (aLim k j) (z k j) β
  have hEq : ∀ n ω β,
      ((totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • φ (A n k j ω) (z k j) β +
        (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k),
          (N n k j : ℝ) • ψ (A n k j ω) (z k j) β) -
        ∑ k : Fin K, ∑ j : Fin (J k),
          α k j • ψ (aLim k j) (z k j) β =
      ∑ b : Bool, Z b n ω β := by
    intro n ω β; simp only [Fintype.sum_bool, Z]; abel
  simp_rw [hEq]
  refine tendsto_measureReal_sSup_sum_ge hB Finset.univ Z ?_ ?_ δ hδ
  · rintro (Bool.false | Bool.true) _ n ω
    · refine Continuous.continuousOn ?_
      change Continuous (fun β : E ↦
        (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k),
          (N n k j : ℝ) • ψ (A n k j ω) (z k j) β -
        ∑ k : Fin K, ∑ j : Fin (J k), α k j • ψ (aLim k j) (z k j) β)
      exact ((continuous_finsetSum Finset.univ fun k _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_eval_param ψ hψ (A n k j ω) (z k j)).const_smul
          (N n k j : ℝ)).const_smul (totalN n : ℝ)⁻¹).sub
        (continuous_finsetSum Finset.univ fun k _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_eval_param ψ hψ (aLim k j) (z k j)).const_smul (α k j))
    · refine Continuous.continuousOn ?_
      change Continuous (fun β : E ↦ (totalN n : ℝ)⁻¹ • ∑ k : Fin K, ∑ j : Fin (J k),
        ∑ i : Fin (N n k j), ε n k j i ω • φ (A n k j ω) (z k j) β)
      exact (continuous_finsetSum Finset.univ fun k _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_eval_param φ hφ (A n k j ω) (z k j)).const_smul
            (ε n k j i ω)).const_smul (totalN n : ℝ)⁻¹
  · rintro (Bool.false | Bool.true) _ η hη
    · exact h2 η hη
    · exact h1 η hη

end UniformLLN

end Papers.arxiv_2307_06552
