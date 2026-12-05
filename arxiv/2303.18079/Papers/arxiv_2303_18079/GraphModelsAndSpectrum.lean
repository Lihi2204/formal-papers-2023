module

/- Source paper attribution (adapted work):
Title: Dispersion entropy: A Measure of Irregularity for Graph Signals
Authors: John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
Source: arXiv:2303.18079 (https://arxiv.org/abs/2303.18079)
Copyright: Copyright © 2023 John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors/licensors do not endorse this formalization or its creators. -/

public import Papers.arxiv_2303_18079.DispersionEntropy
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Graph Models, $\mathrm{MIX}_G(p)$, and Laplacian Spectrum

Formalization of the random geometric graph ($\mathrm{RGG}$) model, the $\mathrm{MIX}_G(p)$
stochastic signal process, and normalized Laplacian smoothness with spectral multiplicity
discrimination for $\mathrm{DE}_G$, adapted from Fabila-Carrasco, Tan, and Escudero,
*Dispersion entropy: A Measure of Irregularity for Graph Signals* (`arXiv:2303.18079`), declared
inside `namespace Papers.arxiv_2303_18079`.

## Main declarations

- **Random geometric graphs and $\mathrm{MIX}_G(p)$**: `rggGraph`, `instDecidableRelRggGraphAdj`,
  `rggGraph_def`, `rggGraph_adj`, `rggGraph_mono`, `rggGraph_edgeFinset_mono`,
  `rggGraph_card_edgeFinset_mono`, `rggGraph_eq_bot_of_nonpos`, `rggGraph_comp_isometry`,
  `rggGraph_smul`, `ae_rggGraph_dist_ne_unitCube`, `sinusoidSignal`, `sinusoidSignal_def`,
  `sinusoidSignal_apply`, `sinusoidSignal_zero_freq`, `mixSignal`, `mixSignal_def`,
  `mixSignal_apply`, `mixBoolSignal`, `mixBoolSignal_def`, `mixBoolSignal_apply`,
  `mixNoiseMeasure`, `mixNoiseMeasure_def`, `isProbabilityMeasure_mixNoiseMeasure`,
  `integral_mixNoiseMeasure`, `variance_mixNoiseMeasure`, `integral_sq_mixNoiseMeasure`,
  `mixProcessMeasure`, `mixProcessMeasure_def`, `isProbabilityMeasure_mixProcessMeasure`,
  `mixProcess_ae_eq_sinusoid_of_zero`, `mixProcess_ae_eq_noise_of_one`,
  `ae_graphDispersionEntropy_mixProcess_zero`, `integral_mixProcess_eval`,
  `integral_mixProcess_eval_sq`, `variance_mixProcess_eval`, `rggMixProcessMeasure`,
  `rggMixProcessMeasure_def`, `isProbabilityMeasure_rggMixProcessMeasure`, `rggMixSignal`,
  `rggMixSignal_def`, `rggMixSignal_apply`, `map_fst_rggMixProcessMeasure`,
  `map_snd_rggMixProcessMeasure`, `measurable_sinusoidSignal_eval`, `measurable_rggMixSignal_eval`,
  `integrable_rggMixSignal_eval`, `integrable_rggMixSignal_eval_sq`,
  `rggMixProcess_ae_eq_sinusoid_of_zero`, `rggMixProcess_ae_eq_noise_of_one`,
  `ae_graphDispersionEntropy_rggMixProcess_zero`, `integral_rggMixSignal_given_coord`,
  `integral_rggMixSignal_sq_given_coord`, `integral_rggMixSignal_eval`,
  `integral_rggMixSignal_eval_sq`, `exists_rggGraph_edge_card_lt_and_entropy_ne`,
  `exists_rggGraph_freq_lt_and_entropy_lt`.
- **Normalized Laplacian smoothness and spectral multiplicity**: `normalizedLaplacianSmoothness`,
  `normalizedLaplacianSmoothness_def`, `normalizedLaplacianSmoothness_nonneg`,
  `normalizedLaplacianSmoothness_of_mulVec_eq_smul`, `laplacianSmoothness_eq_of_mulVec_eq_smul`,
  `normalizedLaplacianSmoothness_mem_Icc_of_mulVec_eq_smul`,
  `laplacianSmoothness_le_of_mulVec_eq_smul`,
  `normalizedLaplacianSmoothness_le_of_mulVec_eq_smul`,
  `laplacianSmoothness_eq_of_same_eigenvalue`,
  `exists_cycleFour_eigenvectors_eq_smoothness_ne_graphDispersionEntropy`,
  `exists_orthogonal_eigenvectors_eq_smoothness_ne_graphDispersionEntropy`.

## Source correspondence

Corresponds to `Dispersion_Entropy_Arxiv.tex` (`arXiv:2303.18079`):
- Lines 158 and 208–246 (`\label{eq:mix}`, $\mathrm{RGG}$ and $\mathrm{MIX}_G(p)$).
- Lines 248–263 (normalized Laplacian smoothness and spectral multiplicity).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_18079

open Matrix MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Shared Finite-Graph and Pattern Helpers -/

section Helpers

private lemma graphDispersionEntropy_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂)
    (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G₁ X m L c = graphDispersionEntropy G₂ X m L c := by
  let e : G₁ ≃g G₂ := ⟨Equiv.refl V, fun {u v} ↦ by rw [h]; rfl⟩
  exact (Iso.graphDispersionEntropy_eq e X m L c).symm

private lemma fin2_pair_eq (π : Fin 2 → Fin 2) : ∃ a b : Fin 2, π = ![a, b] :=
  ⟨π 0, π 1, funext fun k ↦ by fin_cases k <;> rfl⟩

private lemma neg_sum_fin2_de {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : V → ℝ) (p : (Fin 2 → Fin 2) → ℝ)
    (hp : ∀ π, patternFreq (matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1)
      Finset.univ π = p π) :
    graphDispersionEntropy G X 2 1 2 =
      -(p ![0, 0] * Real.log (p ![0, 0]) + p ![0, 1] * Real.log (p ![0, 1]) +
        p ![1, 0] * Real.log (p ![1, 0]) + p ![1, 1] * Real.log (p ![1, 1])) /
        (2 * Real.log 2) := by
  have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext π; obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> decide
  have hcard : Real.log (Fintype.card (Fin 2 → Fin 2)) = 2 * Real.log 2 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [graphDispersionEntropy_def, graphDispersionEntropyWith_def,
    normalizedPatternEntropy_eq_neg_sum, huniv, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hcard]
  simp only [hp]; ring

private lemma de_lt_half_of_three_quarter_quarter {a b c d : ℝ}
    (hsum : a * Real.log a + b * Real.log b + c * Real.log c + d * Real.log d =
      (3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4)) :
    -(a * Real.log a + b * Real.log b + c * Real.log c + d * Real.log d) / (2 * Real.log 2) <
      1 / 2 := by
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hineq : Real.log 2 < (3 / 4 : ℝ) * Real.log 3 := by
    have h16 : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h16; push_cast at h16; linarith
  rw [hsum, div_lt_iff₀ (by linarith)]; norm_num [hlog34, hlog14]; linarith

private lemma de_eq_half_of_half_half {a b c d : ℝ}
    (hsum : a * Real.log a + b * Real.log b + c * Real.log c + d * Real.log d =
      (1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2 : ℝ) * Real.log (1 / 2)) :
    -(a * Real.log a + b * Real.log b + c * Real.log c + d * Real.log d) / (2 * Real.log 2) =
      1 / 2 := by
  have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hsum]; norm_num [hlog12]; field_simp [hlog2]; ring

private lemma matrixPatternRow_two_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : V → ℝ} (hstd : 0 < signalStd X) (v : V) :
    matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v =
      ![if X v < signalMean X then 0 else 1,
        if embeddingCol (G.adjMatrix ℝ) X 1 1 v < signalMean X then 0 else 1] := by
  funext k; fin_cases k
  · simp only [matrixPatternRow_apply, embeddingRow_apply, embeddingCol_zero]
    change signalNcdfMap X 2 (X v) = if X v < signalMean X then 0 else 1
    split_ifs with h
    · exact signalNcdfMap_two_lt_mean hstd (X v) h
    · exact signalNcdfMap_two_ge_mean hstd (X v) (not_lt.mp h)
  · simp only [matrixPatternRow_apply, embeddingRow_apply]
    change signalNcdfMap X 2 (embeddingCol (G.adjMatrix ℝ) X 1 1 v) =
      if embeddingCol (G.adjMatrix ℝ) X 1 1 v < signalMean X then 0 else 1
    split_ifs with h
    · exact signalNcdfMap_two_lt_mean hstd (embeddingCol (G.adjMatrix ℝ) X 1 1 v) h
    · exact signalNcdfMap_two_ge_mean hstd (embeddingCol (G.adjMatrix ℝ) X 1 1 v) (not_lt.mp h)

private lemma cycleFour_walkRowSum_one_eq_two (i : Fin 4) :
    walkRowSum ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) 1 i = 2 := by
  rw [walkRowSum_one]
  simp only [SimpleGraph.adjMatrix_apply, ← SimpleGraph.degree_eq_sum_if_adj]
  exact_mod_cast SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)

private lemma cycleFour_embeddingCol_one (X : Fin 4 → ℝ) (i : Fin 4) :
    embeddingCol ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) X 1 1 i =
      (X (i - 1) + X (i + 1)) / 2 := by
  rw [embeddingCol_apply, one_mul, pow_one, cycleFour_walkRowSum_one_eq_two]
  have hsum : ∑ j : Fin 4, (SimpleGraph.cycleGraph 4).adjMatrix ℝ i j * X j =
      X (i - 1) + X (i + 1) := by
    simp only [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun j : Fin 4 ↦ (SimpleGraph.cycleGraph 4).Adj i j) =
        {i - 1, i + 1} := by
      ext j; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, ← SimpleGraph.mem_neighborSet,
        SimpleGraph.cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [hfilt, Finset.sum_pair (by fin_cases i <;> decide)]
  rw [hsum]; ring

end Helpers

/-! ### 1. Random Geometric Graphs (`RGG`) and $\mathrm{MIX}_G(p)$ Process -/

section RggAndMix

/-- Random geometric graph on `V` with coordinates `coord : V → X` and strict threshold `r`:
distinct vertices `u ≠ v` are adjacent iff `Dist.dist (coord u) (coord v) < r`. -/
def rggGraph {V X : Type*} [PseudoMetricSpace X] (coord : V → X) (r : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Dist.dist (coord u) (coord v) < r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Classical decidability of adjacency in `Papers.arxiv_2303_18079.rggGraph`. -/
noncomputable instance instDecidableRelRggGraphAdj {V X : Type*} [PseudoMetricSpace X]
    (coord : V → X) (r : ℝ) : DecidableRel (rggGraph coord r).Adj := Classical.decRel _

/-- Definitional expansion of `Papers.arxiv_2303_18079.rggGraph`. -/
lemma rggGraph_def {V X : Type*} [PseudoMetricSpace X] (coord : V → X) (r : ℝ) :
    rggGraph coord r =
      { Adj := fun u v ↦ u ≠ v ∧ Dist.dist (coord u) (coord v) < r
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `Papers.arxiv_2303_18079.rggGraph`. -/
@[simp, grind =]
theorem rggGraph_adj {V X : Type*} [PseudoMetricSpace X] (coord : V → X) (r : ℝ) (u v : V) :
    (rggGraph coord r).Adj u v ↔ u ≠ v ∧ Dist.dist (coord u) (coord v) < r := by rfl

/-- `Papers.arxiv_2303_18079.rggGraph` is monotone in the distance threshold `r`. -/
theorem rggGraph_mono {V X : Type*} [PseudoMetricSpace X] (coord : V → X) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : rggGraph coord r₁ ≤ rggGraph coord r₂ := fun _ _ h ↦ ⟨h.1, h.2.trans_le hr⟩

/-- The edge finset of `rggGraph coord r` grows monotonically with `r`. -/
theorem rggGraph_edgeFinset_mono {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (coord : V → X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (rggGraph coord r₁).edgeFinset ⊆ (rggGraph coord r₂).edgeFinset := fun _ he ↦ by
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono (rggGraph_mono coord hr) he

/-- The number of edges of `rggGraph coord r` is monotone in `r`. -/
theorem rggGraph_card_edgeFinset_mono {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    (coord : V → X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (rggGraph coord r₁).edgeFinset.card ≤ (rggGraph coord r₂).edgeFinset.card :=
  Finset.card_le_card (rggGraph_edgeFinset_mono coord hr)

/-- At nonpositive threshold `r ≤ 0`, `rggGraph coord r` is the edgeless graph. -/
theorem rggGraph_eq_bot_of_nonpos {V X : Type*} [PseudoMetricSpace X] (coord : V → X) {r : ℝ}
    (hr : r ≤ 0) : rggGraph coord r = ⊥ := by
  ext u v; simp only [rggGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_lt]
  exact fun _ ↦ hr.trans dist_nonneg

/-- Composing coordinates with an isometry preserves `rggGraph`. -/
@[simp, grind =] theorem rggGraph_comp_isometry {V X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (coord : V → X) (r : ℝ) :
    rggGraph (f ∘ coord) r = rggGraph coord r := by ext u v; simp [hf.dist_eq]

/-- Positive scalar rescaling of normed-space coordinates and radius preserves `rggGraph`. -/
theorem rggGraph_smul {V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : V → E) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    rggGraph (fun v ↦ c • coord v) (c * r) = rggGraph coord r := by
  ext u v
  simp only [rggGraph_adj, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le,
    mul_lt_mul_iff_right₀ hc]

/-- Almost surely under i.i.d. uniform sampling on `[0, 1]^d` (`d ≥ 1`), no two distinct vertices
lie at exact distance `r`, so strict `< r` and nonstrict `≤ r` RGG thresholds agree a.s. -/
theorem ae_rggGraph_dist_ne_unitCube (V : Type*) [Fintype V] (d : ℕ) [NeZero d] (r : ℝ) :
    ∀ᵐ coord ∂Measure.pi (fun _ : V ↦ EuclideanSpace.unitCubeMeasure d),
      ∀ u v : V, u ≠ v → dist (coord u) (coord v) ≠ r := by
  classical
  simp only [ae_all_iff]
  intro u v huv
  let E := EuclideanSpace ℝ (Fin d)
  let ν : Measure E := EuclideanSpace.unitCubeMeasure d
  let bad : Set (E × E) := {p | dist p.1 p.2 = r}
  have hbad_meas : MeasurableSet bad := measurableSet_eq_fun (by fun_prop) measurable_const
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : V ↦ ν) huv
  rw [ae_iff]
  have hpre : (fun coord : V → E ↦ (coord u, coord v)) ⁻¹' bad =
      {coord : V → E | ¬ dist (coord u) (coord v) ≠ r} := by ext coord; simp [bad]
  change (Measure.pi fun _ : V ↦ ν) {coord : V → E | ¬ dist (coord u) (coord v) ≠ r} = 0
  rw [← hpre, hmp.measure_preimage hbad_meas.nullMeasurableSet, Measure.prod_apply hbad_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad_meas)).2
    (ae_of_all _ fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' bad = Metric.sphere x r := by
    ext y; simp [bad, dist_eq_norm, norm_sub_rev]
  dsimp only; rw [hslice]
  rw [show ν = EuclideanSpace.unitCubeMeasure d from rfl, EuclideanSpace.unitCubeMeasure_def]
  exact le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq
    (Measure.addHaar_sphere volume x r))

/-- Sinusoidal graph signal $S_i = \sum_{j=1}^d \sin(f \cdot x_i^j)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sinusoidSignal {V : Type*} {d : ℕ} (coord : V → EuclideanSpace ℝ (Fin d))
    (f : ℝ) (i : V) : ℝ := ∑ j : Fin d, Real.sin (f * coord i j)

/-- Definitional expansion of `Papers.arxiv_2303_18079.sinusoidSignal`. -/
lemma sinusoidSignal_def {V : Type*} {d : ℕ} (coord : V → EuclideanSpace ℝ (Fin d)) (f : ℝ) :
    sinusoidSignal coord f = fun i ↦ ∑ j : Fin d, Real.sin (f * coord i j) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_18079.sinusoidSignal`. -/
@[simp, grind =] theorem sinusoidSignal_apply {V : Type*} {d : ℕ}
    (coord : V → EuclideanSpace ℝ (Fin d)) (f : ℝ) (i : V) :
    sinusoidSignal coord f i = ∑ j : Fin d, Real.sin (f * coord i j) := by rfl

/-- At zero frequency, `Papers.arxiv_2303_18079.sinusoidSignal` vanishes everywhere. -/
theorem sinusoidSignal_zero_freq {V : Type*} {d : ℕ} (coord : V → EuclideanSpace ℝ (Fin d))
    (i : V) : sinusoidSignal coord 0 i = 0 := by simp [sinusoidSignal_apply]

/-- Convex mixture signal `(1 - R i) * S i + R i * W i`. -/
def mixSignal {V : Type*} (R S W : V → ℝ) (i : V) : ℝ := (1 - R i) * S i + R i * W i
/-- Definitional expansion of `Papers.arxiv_2303_18079.mixSignal`. -/
lemma mixSignal_def {V : Type*} (R S W : V → ℝ) :
    mixSignal R S W = fun i ↦ (1 - R i) * S i + R i * W i := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2303_18079.mixSignal`. -/
@[simp, grind =] theorem mixSignal_apply {V : Type*} (R S W : V → ℝ) (i : V) :
    mixSignal R S W i = (1 - R i) * S i + R i * W i := by rfl

/-- Boolean-indexed $\mathrm{MIX}_G(p)$ signal `(1 - R i) * S i + R i * W i`. -/
def mixBoolSignal {V : Type*} (R : V → Bool) (S W : V → ℝ) (i : V) : ℝ :=
  mixSignal (fun v ↦ if R v then 1 else 0) S W i
/-- Definitional expansion of `Papers.arxiv_2303_18079.mixBoolSignal`. -/
lemma mixBoolSignal_def {V : Type*} (R : V → Bool) (S W : V → ℝ) :
    mixBoolSignal R S W = fun i ↦ mixSignal (fun v ↦ if R v then 1 else 0) S W i := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2303_18079.mixBoolSignal`. -/
@[simp, grind =] theorem mixBoolSignal_apply {V : Type*} (R : V → Bool) (S W : V → ℝ) (i : V) :
    mixBoolSignal R S W i = (if R i then 0 else 1) * S i + (if R i then 1 else 0) * W i := by
  cases h : R i <;> simp [mixBoolSignal_def, mixSignal_apply, h]

/-- Uniform white-noise law on $[-\sqrt{3}, \sqrt{3}]$ with mean `0` and variance `1`, defined via
the canonical `TauCeti.Probability.uniformMeasure`. -/
noncomputable def mixNoiseMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)
/-- Definitional expansion of `Papers.arxiv_2303_18079.mixNoiseMeasure`. -/
lemma mixNoiseMeasure_def :
    mixNoiseMeasure = TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3) := by
  rfl

private lemma neg_sqrt_three_lt_sqrt_three : -Real.sqrt 3 < Real.sqrt 3 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- `Papers.arxiv_2303_18079.mixNoiseMeasure` is a probability measure. -/
instance isProbabilityMeasure_mixNoiseMeasure : IsProbabilityMeasure mixNoiseMeasure := by
  rw [mixNoiseMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure neg_sqrt_three_lt_sqrt_three

/-- The uniform noise law on $[-\sqrt{3}, \sqrt{3}]$ has mean `0`. -/
@[simp] theorem integral_mixNoiseMeasure : ∫ w, w ∂mixNoiseMeasure = 0 := by
  rw [mixNoiseMeasure_def,
    TauCeti.Probability.integral_id_uniformMeasure neg_sqrt_three_lt_sqrt_three]
  ring

/-- The uniform noise law on $[-\sqrt{3}, \sqrt{3}]$ has variance `1`. -/
@[simp] theorem variance_mixNoiseMeasure : variance id mixNoiseMeasure = 1 := by
  rw [mixNoiseMeasure_def,
    TauCeti.Probability.variance_id_uniformMeasure neg_sqrt_three_lt_sqrt_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (Real.sqrt 3 - -Real.sqrt 3) ^ 2 / 12 = 4 * Real.sqrt 3 ^ 2 / 12 := by ring
    _ = 4 * 3 / 12 := by rw [hsq]
    _ = 1 := by norm_num

/-- The uniform noise law on $[-\sqrt{3}, \sqrt{3}]$ has second moment `1`. -/
@[simp] theorem integral_sq_mixNoiseMeasure : ∫ w, w ^ 2 ∂mixNoiseMeasure = 1 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mixNoiseMeasure_def,
    TauCeti.Probability.integral_uniformMeasure neg_sqrt_three_lt_sqrt_three.le,
    smul_eq_mul, integral_pow]
  have hnum : (Real.sqrt 3 ^ (2 + 1) - (-Real.sqrt 3) ^ (2 + 1)) / ((2 : ℝ) + 1) =
      2 * Real.sqrt 3 := by
    calc (Real.sqrt 3 ^ (2 + 1) - (-Real.sqrt 3) ^ (2 + 1)) / ((2 : ℝ) + 1)
        = (2 * Real.sqrt 3 ^ 2 * Real.sqrt 3) / 3 := by ring
      _ = (2 * 3 * Real.sqrt 3) / 3 := by rw [hsq]
      _ = 2 * Real.sqrt 3 := by ring
  push_cast
  rw [hnum, show Real.sqrt 3 - -Real.sqrt 3 = 2 * Real.sqrt 3 by ring,
    inv_mul_cancel₀ (by linarith)]

/-- Joint probability measure of the $\mathrm{MIX}_G(p)$ process on `(V → Bool) × (V → ℝ)`. -/
noncomputable def mixProcessMeasure (V : Type*) [Fintype V] (p : I) :
    Measure ((V → Bool) × (V → ℝ)) :=
  (Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false p).prod
    (Measure.pi fun _ : V ↦ mixNoiseMeasure)
/-- Definitional expansion of `Papers.arxiv_2303_18079.mixProcessMeasure`. -/
lemma mixProcessMeasure_def (V : Type*) [Fintype V] (p : I) :
    mixProcessMeasure V p =
      (Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false p).prod
        (Measure.pi fun _ : V ↦ mixNoiseMeasure) := by rfl
/-- `Papers.arxiv_2303_18079.mixProcessMeasure V p` is a probability measure. -/
instance isProbabilityMeasure_mixProcessMeasure (V : Type*) [Fintype V] (p : I) :
    IsProbabilityMeasure (mixProcessMeasure V p) := by rw [mixProcessMeasure_def]; infer_instance

private lemma ae_eval_mixProcessMeasure_bool (V : Type*) [Fintype V] (p : I) (b : Bool)
    (hb : ProbabilityTheory.bernoulliMeasure true false p = Measure.dirac b) :
    ∀ᵐ ω ∂mixProcessMeasure V p, ∀ i : V, ω.1 i = b := by
  have hR : ∀ᵐ R ∂(Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false p),
      ∀ i : V, R i = b := by
    rw [ae_all_iff]; intro i
    refine (measurePreserving_eval
      (fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false p) i).quasiMeasurePreserving.ae
      (p := fun x ↦ x = b) ?_
    rw [hb, ae_dirac_iff (measurableSet_singleton b)]
  rw [mixProcessMeasure_def]
  exact MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae hR

/-- At `p = 0`, the $\mathrm{MIX}_G(0)$ signal almost surely coincides with `S`. -/
theorem mixProcess_ae_eq_sinusoid_of_zero {V : Type*} [Fintype V] (S : V → ℝ) :
    ∀ᵐ ω ∂mixProcessMeasure V 0, ∀ i : V, mixBoolSignal ω.1 S ω.2 i = S i := by
  filter_upwards [ae_eval_mixProcessMeasure_bool V 0 false (bernoulliMeasure_zero true false)] with
    ω hω i; simp [hω i]

/-- At `p = 1`, the $\mathrm{MIX}_G(1)$ signal almost surely coincides with white noise `ω.2`. -/
theorem mixProcess_ae_eq_noise_of_one {V : Type*} [Fintype V] (S : V → ℝ) :
    ∀ᵐ ω ∂mixProcessMeasure V 1, ∀ i : V, mixBoolSignal ω.1 S ω.2 i = ω.2 i := by
  filter_upwards [ae_eval_mixProcessMeasure_bool V 1 true (bernoulliMeasure_one true false)] with
    ω hω i; simp [hω i]

/-- At `p = 0`, the graph dispersion entropy of $\mathrm{MIX}_G(0)$ almost surely equals that of
the deterministic signal `S`. -/
theorem ae_graphDispersionEntropy_mixProcess_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → ℝ) (m L c : ℕ) [NeZero c] :
    ∀ᵐ ω ∂mixProcessMeasure V 0,
      graphDispersionEntropy G (mixBoolSignal ω.1 S ω.2) m L c =
        graphDispersionEntropy G S m L c := by
  filter_upwards [mixProcess_ae_eq_sinusoid_of_zero S] with ω hω
  rw [show mixBoolSignal ω.1 S ω.2 = S from funext hω]

private lemma ae_mixNoise_eval_mem_Icc (V : Type*) [Fintype V] (i : V) :
    ∀ᵐ W ∂(Measure.pi fun _ : V ↦ mixNoiseMeasure),
      W i ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) := by
  have hae : ∀ᵐ x ∂mixNoiseMeasure, x ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) := by
    rw [mixNoiseMeasure_def]
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact Set.Ioc_subset_Icc_self hx
  exact (measurePreserving_eval (fun _ : V ↦ mixNoiseMeasure) i).quasiMeasurePreserving.ae hae

private lemma integrable_mixNoise_eval_pow (V : Type*) [Fintype V] (i : V) (k : ℕ) :
    Integrable (fun W : V → ℝ ↦ W i ^ k) (Measure.pi fun _ : V ↦ mixNoiseMeasure) := by
  refine Integrable.of_bound ((measurable_pi_apply i).pow_const k).aestronglyMeasurable
    ((Real.sqrt 3) ^ k) ?_
  filter_upwards [ae_mixNoise_eval_mem_Icc V i] with W hW
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hW) k

private lemma integral_mixNoise_eval_pow (V : Type*) [Fintype V] (i : V) (k : ℕ) :
    ∫ W : V → ℝ, W i ^ k ∂(Measure.pi fun _ : V ↦ mixNoiseMeasure) =
      ∫ w : ℝ, w ^ k ∂mixNoiseMeasure := by
  have hmp := measurePreserving_eval (fun _ : V ↦ mixNoiseMeasure) i
  have him := integral_map (μ := Measure.pi fun _ : V ↦ mixNoiseMeasure)
    (measurable_pi_apply i).aemeasurable (measurable_id.pow_const k).aestronglyMeasurable
  rw [hmp.map_eq] at him; exact him.symm

private lemma integral_bernoulli_eval_bool (V : Type*) [Fintype V] (p : I) (i : V)
    (f : Bool → ℝ) :
    ∫ R : V → Bool, f (R i) ∂(Measure.pi fun _ : V ↦ bernoulliMeasure true false p) =
      (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  have hmp := measurePreserving_eval (fun _ : V ↦ bernoulliMeasure true false p) i
  have him := integral_map (μ := Measure.pi fun _ : V ↦ bernoulliMeasure true false p)
    (measurable_pi_apply i).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [hmp.map_eq, integral_bernoulliMeasure] at him; simpa [smul_eq_mul] using him.symm

private lemma integral_mixProcess_indicator_sum {V : Type*} [Fintype V] (p : I) (i : V)
    (c₀ : ℝ) (k : ℕ) :
    ∫ ω : (V → Bool) × (V → ℝ),
      ((if ω.1 i then 0 else 1) * c₀ + (if ω.1 i then 1 else 0) * ω.2 i ^ k)
        ∂mixProcessMeasure V p =
      (1 - (p : ℝ)) * c₀ + (p : ℝ) * ∫ w : ℝ, w ^ k ∂mixNoiseMeasure := by
  let μR : Measure (V → Bool) := Measure.pi fun _ : V ↦ bernoulliMeasure true false p
  let μW : Measure (V → ℝ) := Measure.pi fun _ : V ↦ mixNoiseMeasure
  let f₁ : (V → Bool) → ℝ := fun R ↦ (if R i then 0 else 1) * c₀
  let f₂ : (V → Bool) → ℝ := fun R ↦ if R i then 1 else 0
  have hf₁ : Integrable f₁ μR := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    |c₀| (ae_of_all _ fun R ↦ by cases hc : R i <;> simp [f₁, hc])
  have hf₂ : Integrable f₂ μR := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    1 (ae_of_all _ fun R ↦ by cases hc : R i <;> simp [f₂, hc])
  have hsplit : (fun ω : (V → Bool) × (V → ℝ) ↦
        (if ω.1 i then 0 else 1) * c₀ + (if ω.1 i then 1 else 0) * ω.2 i ^ k) =
      fun ω ↦ f₁ ω.1 * (1 : ℝ) + f₂ ω.1 * (ω.2 i ^ k) := by funext ω; simp [f₁, f₂]
  rw [mixProcessMeasure_def, hsplit,
    integral_add (hf₁.mul_prod (integrable_const 1))
      (hf₂.mul_prod (integrable_mixNoise_eval_pow V i k)),
    integral_prod_mul f₁ (fun _ : V → ℝ ↦ (1 : ℝ)),
    integral_prod_mul f₂ (fun W : V → ℝ ↦ W i ^ k),
    integral_mixNoise_eval_pow V i k, integral_const, probReal_univ, one_smul, mul_one]
  have hR1 : ∫ R : V → Bool, f₁ R ∂μR = (1 - (p : ℝ)) * c₀ := by
    simpa [f₁] using integral_bernoulli_eval_bool V p i fun b ↦ (if b then 0 else 1) * c₀
  have hR2 : ∫ R : V → Bool, f₂ R ∂μR = (p : ℝ) := by
    simpa [f₂] using integral_bernoulli_eval_bool V p i fun b ↦ if b then 1 else 0
  rw [hR1, hR2]

/-- Expected vertex value of $\mathrm{MIX}_G(p)$ at vertex `i` equals `(1 - p) * S i`. -/
theorem integral_mixProcess_eval {V : Type*} [Fintype V] (p : I) (S : V → ℝ) (i : V) :
    ∫ ω, mixBoolSignal ω.1 S ω.2 i ∂mixProcessMeasure V p = (1 - (p : ℝ)) * S i := by
  have h := integral_mixProcess_indicator_sum p i (S i) 1
  simp only [pow_one, integral_mixNoiseMeasure, mul_zero, add_zero] at h
  simpa [mixBoolSignal_apply] using h

/-- Expected squared value of $\mathrm{MIX}_G(p)$ at vertex `i` equals `(1 - p) * (S i)^2 + p`. -/
theorem integral_mixProcess_eval_sq {V : Type*} [Fintype V] (p : I) (S : V → ℝ) (i : V) :
    ∫ ω, (mixBoolSignal ω.1 S ω.2 i) ^ 2 ∂mixProcessMeasure V p =
      (1 - (p : ℝ)) * (S i) ^ 2 + (p : ℝ) := by
  have h := integral_mixProcess_indicator_sum p i ((S i) ^ 2) 2
  simp only [integral_sq_mixNoiseMeasure, mul_one] at h
  have hfun : (fun ω : (V → Bool) × (V → ℝ) ↦ (mixBoolSignal ω.1 S ω.2 i) ^ 2) =
      fun ω ↦ (if ω.1 i then 0 else 1) * (S i) ^ 2 + (if ω.1 i then 1 else 0) * ω.2 i ^ 2 := by
    funext ω; cases hc : ω.1 i <;> simp [hc]
  rw [hfun]; exact h

/-- Variance of $\mathrm{MIX}_G(p)$ at vertex `i` equals `p * (1 - p) * (S i)^2 + p`. -/
theorem variance_mixProcess_eval {V : Type*} [Fintype V] (p : I) (S : V → ℝ) (i : V) :
    ∫ ω, (mixBoolSignal ω.1 S ω.2 i - (1 - (p : ℝ)) * S i) ^ 2 ∂mixProcessMeasure V p =
      (p : ℝ) * (1 - (p : ℝ)) * (S i) ^ 2 + (p : ℝ) := by
  let μ : ℝ := (1 - (p : ℝ)) * S i
  have hmeas : Measurable fun ω : (V → Bool) × (V → ℝ) ↦ mixBoolSignal ω.1 S ω.2 i := by
    have hR : Measurable fun ω : (V → Bool) × (V → ℝ) ↦ ω.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    have hW : Measurable fun ω : (V → Bool) × (V → ℝ) ↦ ω.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have hfun : (fun ω : (V → Bool) × (V → ℝ) ↦ mixBoolSignal ω.1 S ω.2 i) =
        fun ω ↦ (if ω.1 i then (0 : ℝ) else 1) * S i + (if ω.1 i then (1 : ℝ) else 0) * ω.2 i := by
      funext ω; exact mixBoolSignal_apply ω.1 S ω.2 i
    rw [hfun]
    exact ((Measurable.ite (measurableSet_singleton true) measurable_const measurable_const).comp hR
      |>.mul measurable_const).add
      (((Measurable.ite (measurableSet_singleton true)
        measurable_const measurable_const).comp hR).mul hW)
  have hae_bound : ∀ᵐ ω ∂mixProcessMeasure V p,
      |mixBoolSignal ω.1 S ω.2 i| ≤ max |S i| (Real.sqrt 3) := by
    have haeW : ∀ᵐ ω ∂mixProcessMeasure V p, ω.2 i ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) := by
      rw [mixProcessMeasure_def]
      exact MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae
        (ae_mixNoise_eval_mem_Icc V i)
    filter_upwards [haeW] with ω hW
    cases hc : ω.1 i <;> simp only [mixBoolSignal_apply, hc, Bool.false_eq_true, ↓reduceIte,
      one_mul, zero_mul, add_zero, zero_add]
    · exact le_max_left _ _
    · exact (abs_le.mpr hW).trans (le_max_right _ _)
  have hint1 : Integrable (fun ω ↦ mixBoolSignal ω.1 S ω.2 i) (mixProcessMeasure V p) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (max |S i| (Real.sqrt 3))
      (by simpa [Real.norm_eq_abs] using hae_bound)
  have hint2 : Integrable (fun ω ↦ (mixBoolSignal ω.1 S ω.2 i) ^ 2) (mixProcessMeasure V p) :=
    Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (max |S i| (Real.sqrt 3) ^ 2)
      (by filter_upwards [hae_bound] with ω hω; rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hint12 : Integrable
      (fun ω ↦ (mixBoolSignal ω.1 S ω.2 i) ^ 2 - 2 * μ * mixBoolSignal ω.1 S ω.2 i)
      (mixProcessMeasure V p) := hint2.sub (hint1.const_mul (2 * μ))
  have hexp : (fun ω : (V → Bool) × (V → ℝ) ↦ (mixBoolSignal ω.1 S ω.2 i - μ) ^ 2) =
      fun ω ↦ ((mixBoolSignal ω.1 S ω.2 i) ^ 2 - 2 * μ * mixBoolSignal ω.1 S ω.2 i) +
        μ ^ 2 := by funext ω; ring
  rw [hexp, integral_add hint12 (integrable_const (μ ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * μ)), integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_mixProcess_eval_sq, integral_mixProcess_eval]
  dsimp [μ]; ring

/-- Joint two-stage probability measure on
`(V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ))` coupling i.i.d. uniform vertex
coordinates in `[0, 1]^d` with the independent $\mathrm{MIX}_G(p)$ Bernoulli–white-noise process
`mixProcessMeasure V p`. -/
noncomputable def rggMixProcessMeasure (V : Type*) [Fintype V] (d : ℕ) (p : I) :
    Measure ((V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ))) :=
  (Measure.pi fun _ : V ↦ EuclideanSpace.unitCubeMeasure d).prod (mixProcessMeasure V p)

/-- Definitional expansion of `Papers.arxiv_2303_18079.rggMixProcessMeasure`. -/
lemma rggMixProcessMeasure_def (V : Type*) [Fintype V] (d : ℕ) (p : I) :
    rggMixProcessMeasure V d p =
      (Measure.pi fun _ : V ↦ EuclideanSpace.unitCubeMeasure d).prod
        (mixProcessMeasure V p) := by rfl

/-- `Papers.arxiv_2303_18079.rggMixProcessMeasure V d p` is a probability measure. -/
instance isProbabilityMeasure_rggMixProcessMeasure (V : Type*) [Fintype V] (d : ℕ) (p : I) :
    IsProbabilityMeasure (rggMixProcessMeasure V d p) := by
  rw [rggMixProcessMeasure_def]; infer_instance

/-- Joint two-stage $\mathrm{MIX}_G(p)$ graph signal on a sample `ω = (coord, (R, W))`, mixing
the coordinate-dependent sinusoidal signal `sinusoidSignal coord f` with white noise `W`. -/
noncomputable def rggMixSignal {V : Type*} {d : ℕ} (f : ℝ)
    (ω : (V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ))) (i : V) : ℝ :=
  mixBoolSignal ω.2.1 (sinusoidSignal (d := d) ω.1 f) ω.2.2 i

/-- Definitional expansion of `Papers.arxiv_2303_18079.rggMixSignal`. -/
lemma rggMixSignal_def {V : Type*} {d : ℕ} (f : ℝ)
    (ω : (V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ))) :
    rggMixSignal f ω =
      fun i ↦ mixBoolSignal ω.2.1 (sinusoidSignal (d := d) ω.1 f) ω.2.2 i := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_18079.rggMixSignal`. -/
@[simp, grind =] theorem rggMixSignal_apply {V : Type*} {d : ℕ} (f : ℝ)
    (ω : (V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ))) (i : V) :
    rggMixSignal f ω i =
      (if ω.2.1 i then 0 else 1) * sinusoidSignal ω.1 f i +
        (if ω.2.1 i then 1 else 0) * ω.2.2 i := by
  exact mixBoolSignal_apply ω.2.1 (sinusoidSignal ω.1 f) ω.2.2 i

/-- The spatial-coordinate marginal of `rggMixProcessMeasure V d p` is i.i.d. uniform on
`[0, 1]^d`. -/
theorem map_fst_rggMixProcessMeasure (V : Type*) [Fintype V] (d : ℕ) (p : I) :
    Measure.map Prod.fst (rggMixProcessMeasure V d p) =
      Measure.pi (fun _ : V ↦ EuclideanSpace.unitCubeMeasure d) := by
  rw [rggMixProcessMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- The Bernoulli–noise marginal of `rggMixProcessMeasure V d p` is `mixProcessMeasure V p`. -/
theorem map_snd_rggMixProcessMeasure (V : Type*) [Fintype V] (d : ℕ) (p : I) :
    Measure.map Prod.snd (rggMixProcessMeasure V d p) = mixProcessMeasure V p := by
  rw [rggMixProcessMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

private lemma measurable_sinusoidPoint {d : ℕ} (f : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, Real.sin (f * x j) :=
  Finset.measurable_sum Finset.univ fun j _ ↦
    Real.continuous_sin.measurable.comp
      (measurable_const.mul (EuclideanSpace.proj j).continuous.measurable)

private lemma abs_sinusoidSignal_le {V : Type*} {d : ℕ} (coord : V → EuclideanSpace ℝ (Fin d))
    (f : ℝ) (i : V) : |sinusoidSignal coord f i| ≤ (d : ℝ) := by
  rw [sinusoidSignal_apply]
  calc |∑ j : Fin d, Real.sin (f * coord i j)|
      ≤ ∑ j : Fin d, |Real.sin (f * coord i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ Real.abs_sin_le_one _
    _ = d := by simp

/-- Coordinate-to-signal evaluation `coord ↦ sinusoidSignal coord f i` is measurable. -/
theorem measurable_sinusoidSignal_eval {V : Type*} {d : ℕ} (f : ℝ) (i : V) :
    Measurable fun coord : V → EuclideanSpace ℝ (Fin d) ↦ sinusoidSignal coord f i :=
  (measurable_sinusoidPoint f).comp (measurable_pi_apply i)

/-- The two-stage signal evaluation `ω ↦ rggMixSignal f ω i` is measurable. -/
theorem measurable_rggMixSignal_eval {V : Type*} {d : ℕ} (f : ℝ) (i : V) :
    Measurable fun ω : (V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ)) ↦
      rggMixSignal f ω i := by
  have hR : Measurable fun ω : (V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ)) ↦
      ω.2.1 i := (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hW : Measurable fun ω : (V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ)) ↦
      ω.2.2 i := (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hS : Measurable fun ω : (V → EuclideanSpace ℝ (Fin d)) × ((V → Bool) × (V → ℝ)) ↦
      sinusoidSignal ω.1 f i := (measurable_sinusoidSignal_eval f i).comp measurable_fst
  simp_rw [rggMixSignal_apply]
  exact ((Measurable.ite (measurableSet_singleton true)
    measurable_const measurable_const).comp hR |>.mul hS).add
    (((Measurable.ite (measurableSet_singleton true)
      measurable_const measurable_const).comp hR).mul hW)

private lemma ae_abs_rggMixSignal_le {V : Type*} [Fintype V] {d : ℕ} (p : I) (f : ℝ) (i : V) :
    ∀ᵐ ω ∂rggMixProcessMeasure V d p, |rggMixSignal f ω i| ≤ max (d : ℝ) (Real.sqrt 3) := by
  have haeW_mix : ∀ᵐ η ∂mixProcessMeasure V p,
      η.2 i ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) := by
    rw [mixProcessMeasure_def]
    exact MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_mixNoise_eval_mem_Icc V i)
  have haeW : ∀ᵐ ω ∂rggMixProcessMeasure V d p,
      ω.2.2 i ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) := by
    rw [rggMixProcessMeasure_def]
    exact MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae haeW_mix
  filter_upwards [haeW] with ω hW
  cases hc : ω.2.1 i <;> simp only [rggMixSignal_apply, hc, Bool.false_eq_true, ↓reduceIte,
    one_mul, zero_mul, add_zero, zero_add]
  · exact (abs_sinusoidSignal_le ω.1 f i).trans (le_max_left _ _)
  · exact (abs_le.mpr hW).trans (le_max_right _ _)

/-- `ω ↦ rggMixSignal f ω i` is integrable under `rggMixProcessMeasure V d p`. -/
theorem integrable_rggMixSignal_eval {V : Type*} [Fintype V] {d : ℕ} (p : I) (f : ℝ) (i : V) :
    Integrable (fun ω ↦ rggMixSignal f ω i) (rggMixProcessMeasure V d p) :=
  Integrable.of_bound (measurable_rggMixSignal_eval f i).aestronglyMeasurable
    (max (d : ℝ) (Real.sqrt 3)) (by simpa [Real.norm_eq_abs] using ae_abs_rggMixSignal_le p f i)

/-- `ω ↦ (rggMixSignal f ω i)^2` is integrable under `rggMixProcessMeasure V d p`. -/
theorem integrable_rggMixSignal_eval_sq {V : Type*} [Fintype V] {d : ℕ} (p : I) (f : ℝ) (i : V) :
    Integrable (fun ω ↦ (rggMixSignal f ω i) ^ 2) (rggMixProcessMeasure V d p) :=
  Integrable.of_bound ((measurable_rggMixSignal_eval f i).pow_const 2).aestronglyMeasurable
    (max (d : ℝ) (Real.sqrt 3) ^ 2) (by
      filter_upwards [ae_abs_rggMixSignal_le p f i] with ω hω
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)

/-- At `p = 0`, the joint two-stage signal almost surely equals `sinusoidSignal ω.1 f`. -/
theorem rggMixProcess_ae_eq_sinusoid_of_zero {V : Type*} [Fintype V] {d : ℕ} (f : ℝ) :
    ∀ᵐ ω ∂rggMixProcessMeasure V d 0, ∀ i : V, rggMixSignal f ω i = sinusoidSignal ω.1 f i := by
  have hR : ∀ᵐ ω ∂rggMixProcessMeasure V d 0, ∀ i : V, ω.2.1 i = false := by
    rw [rggMixProcessMeasure_def]
    exact MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_eval_mixProcessMeasure_bool V 0 false (bernoulliMeasure_zero true false))
  filter_upwards [hR] with ω hω i; simp [hω i]

/-- At `p = 1`, the joint two-stage signal almost surely equals the white noise `ω.2.2`. -/
theorem rggMixProcess_ae_eq_noise_of_one {V : Type*} [Fintype V] {d : ℕ} (f : ℝ) :
    ∀ᵐ ω ∂rggMixProcessMeasure V d 1, ∀ i : V, rggMixSignal f ω i = ω.2.2 i := by
  have hR : ∀ᵐ ω ∂rggMixProcessMeasure V d 1, ∀ i : V, ω.2.1 i = true := by
    rw [rggMixProcessMeasure_def]
    exact MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_eval_mixProcessMeasure_bool V 1 true (bernoulliMeasure_one true false))
  filter_upwards [hR] with ω hω i; simp [hω i]

/-- At `p = 0`, the graph dispersion entropy of the joint two-stage RGG + $\mathrm{MIX}_G(0)$
sample almost surely equals that of `sinusoidSignal ω.1 f` on `rggGraph ω.1 r`. -/
theorem ae_graphDispersionEntropy_rggMixProcess_zero {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (r f : ℝ) (m L c : ℕ) [NeZero c] :
    ∀ᵐ ω ∂rggMixProcessMeasure V d 0,
      graphDispersionEntropy (rggGraph ω.1 r) (rggMixSignal f ω) m L c =
        graphDispersionEntropy (rggGraph ω.1 r) (sinusoidSignal ω.1 f) m L c := by
  filter_upwards [rggMixProcess_ae_eq_sinusoid_of_zero f] with ω hω
  rw [show rggMixSignal f ω = sinusoidSignal ω.1 f from funext hω]

/-- Conditional (fixed-coordinate fiber) expectation of `rggMixSignal f (coord, ·) i` given
vertex coordinates `coord` equals `(1 - p) * sinusoidSignal coord f i`. -/
theorem integral_rggMixSignal_given_coord {V : Type*} [Fintype V] {d : ℕ} (p : I) (f : ℝ)
    (coord : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    ∫ η, rggMixSignal f (coord, η) i ∂mixProcessMeasure V p =
      (1 - (p : ℝ)) * sinusoidSignal coord f i :=
  integral_mixProcess_eval p (sinusoidSignal coord f) i

/-- Conditional (fixed-coordinate fiber) second moment of `rggMixSignal f (coord, ·) i` given
vertex coordinates `coord` equals `(1 - p) * (sinusoidSignal coord f i)^2 + p`. -/
theorem integral_rggMixSignal_sq_given_coord {V : Type*} [Fintype V] {d : ℕ} (p : I) (f : ℝ)
    (coord : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    ∫ η, (rggMixSignal f (coord, η) i) ^ 2 ∂mixProcessMeasure V p =
      (1 - (p : ℝ)) * (sinusoidSignal coord f i) ^ 2 + (p : ℝ) :=
  integral_mixProcess_eval_sq p (sinusoidSignal coord f) i

/-- Marginal expectation of `rggMixSignal f ω i` under the joint two-stage measure
`rggMixProcessMeasure V d p`, integrating out both `(R, W)` and random coordinates in `[0, 1]^d`. -/
theorem integral_rggMixSignal_eval {V : Type*} [Fintype V] {d : ℕ} (p : I) (f : ℝ) (i : V) :
    ∫ ω, rggMixSignal f ω i ∂rggMixProcessMeasure V d p =
      (1 - (p : ℝ)) *
        ∫ x, (∑ j : Fin d, Real.sin (f * x j)) ∂EuclideanSpace.unitCubeMeasure d := by
  rw [rggMixProcessMeasure_def, integral_prod _ (integrable_rggMixSignal_eval p f i)]
  simp_rw [integral_rggMixSignal_given_coord, integral_const_mul]
  congr 1
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : V ↦ EuclideanSpace.unitCubeMeasure d) i
  have him := integral_map (μ := Measure.pi fun _ : V ↦ EuclideanSpace.unitCubeMeasure d)
    (measurable_pi_apply i).aemeasurable (measurable_sinusoidPoint (d := d) f).aestronglyMeasurable
  rw [hmp.map_eq] at him
  simpa [sinusoidSignal_apply] using him.symm

/-- Marginal second moment of `rggMixSignal f ω i` under the joint two-stage measure
`rggMixProcessMeasure V d p`. -/
theorem integral_rggMixSignal_eval_sq {V : Type*} [Fintype V] {d : ℕ} (p : I) (f : ℝ) (i : V) :
    ∫ ω, (rggMixSignal f ω i) ^ 2 ∂rggMixProcessMeasure V d p =
      (1 - (p : ℝ)) *
        (∫ x, (∑ j : Fin d, Real.sin (f * x j)) ^ 2 ∂EuclideanSpace.unitCubeMeasure d) +
        (p : ℝ) := by
  rw [rggMixProcessMeasure_def, integral_prod _ (integrable_rggMixSignal_eval_sq p f i)]
  simp_rw [integral_rggMixSignal_sq_given_coord]
  have hint : Integrable (fun coord : V → EuclideanSpace ℝ (Fin d) ↦
      (1 - (p : ℝ)) * (sinusoidSignal coord f i) ^ 2)
      (Measure.pi fun _ : V ↦ EuclideanSpace.unitCubeMeasure d) :=
    (Integrable.of_bound ((measurable_sinusoidSignal_eval f i).pow_const 2).aestronglyMeasurable
      ((d : ℝ) ^ 2) (ae_of_all _ fun coord ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sinusoidSignal_le coord f i) 2)).const_mul _
  rw [integral_add hint (integrable_const (p : ℝ)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  congr 2
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : V ↦ EuclideanSpace.unitCubeMeasure d) i
  have him := integral_map (μ := Measure.pi fun _ : V ↦ EuclideanSpace.unitCubeMeasure d)
    (measurable_pi_apply i).aemeasurable
    ((measurable_sinusoidPoint (d := d) f).pow_const 2).aestronglyMeasurable
  rw [hmp.map_eq] at him
  simpa [sinusoidSignal_apply] using him.symm

private lemma cycleFour_zero_three_de :
    graphDispersionEntropy (SimpleGraph.cycleGraph 4) ![0, 1, 2, 3] 2 1 2 = 1 := by
  let X : Fin 4 → ℝ := ![0, 1, 2, 3]
  have hmean : signalMean X = 3 / 2 := by rw [signalMean_def, Fin.sum_univ_four]; norm_num [X]
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by norm_num [X]⟩
  have hrow : ∀ v : Fin 4, matrixPatternRow ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) X
      (signalNcdfMap X 2) 2 1 v =
      (![ ![0, 1], ![0, 0], ![1, 1], ![1, 0] ] : Fin 4 → Fin 2 → Fin 2) v := by
    intro v; rw [matrixPatternRow_two_apply _ hstd v]
    fin_cases v <;> rw [cycleFour_embeddingCol_one, hmean] <;> norm_num [X]
  rw [graphDispersionEntropy_def,
    graphDispersionEntropyWith_eq_one_iff _ _ _ (by norm_num) (by norm_num) 1]
  intro π
  have hcard : (Finset.univ.filter fun v : Fin 4 ↦
      matrixPatternRow ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) X
        (signalNcdfMap X 2) 2 1 v = π).card = 1 := by
    simp_rw [hrow]; obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> decide
  rw [patternFreq_def, hcard, Finset.card_univ, Fintype.card_fin]; norm_num

/-- Concrete `Fin 4` geometric-graph witness in `[0, 1]^2` where increasing the radius `r` strictly
increases the edge count (`0 < 4`) and changes `graphDispersionEntropy`. -/
theorem exists_rggGraph_edge_card_lt_and_entropy_ne :
    ∃ (coord : Fin 4 → EuclideanSpace ℝ (Fin 2)) (X : Fin 4 → ℝ) (r₁ r₂ : ℝ),
      (∀ v, coord v ∈ EuclideanSpace.unitCube 2) ∧
      0 < r₁ ∧ r₁ < r₂ ∧
      (rggGraph coord r₁).edgeFinset.card < (rggGraph coord r₂).edgeFinset.card ∧
      graphDispersionEntropy (rggGraph coord r₁) X 2 1 2 ≠
        graphDispersionEntropy (rggGraph coord r₂) X 2 1 2 := by
  let pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]
  let coord : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt 0 0, pt 1 0, pt 1 1, pt 0 1]
  let X : Fin 4 → ℝ := ![0, 1, 2, 3]
  have hsq : ∀ v : Fin 4, coord v ∈ EuclideanSpace.unitCube 2 := fun v ↦ by
    rw [EuclideanSpace.mem_unitCube_iff]; intro j
    fin_cases j <;> fin_cases v <;> simp [coord, pt]
  have hdist : ∀ u v : Fin 4, u ≠ v →
      dist (coord u) (coord v) = if (SimpleGraph.cycleGraph 4).Adj u v then 1 else Real.sqrt 2 := by
    intro u v huv; fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl huv
      | (rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
         simp [coord, pt, EuclideanSpace.dist_eq, Fin.sum_univ_two])
      | (rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
         simp [coord, pt, EuclideanSpace.dist_eq, Fin.sum_univ_two]; norm_num)
  have hlt_sqrt2 : (6 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hG₁ : rggGraph coord (1 / 2) = ⊥ := by
    ext u v; rw [rggGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_lt]
    intro huv; rw [hdist u v huv]
    split_ifs <;> [norm_num; exact le_trans (by norm_num) hlt_sqrt2.le]
  have hG₂ : rggGraph coord (6 / 5) = SimpleGraph.cycleGraph 4 := by
    ext u v; rw [rggGraph_adj]
    by_cases huv : u = v
    · subst huv; simp
    · rw [hdist u v huv]
      by_cases hadj : (SimpleGraph.cycleGraph 4).Adj u v <;>
        simp [hadj, huv, hlt_sqrt2.not_gt]; norm_num
  have hcard_lt :
      (rggGraph coord (1 / 2)).edgeFinset.card < (rggGraph coord (6 / 5)).edgeFinset.card := by
    have hef₁ : (rggGraph coord (1 / 2)).edgeFinset = ∅ := by
      ext e; rw [SimpleGraph.mem_edgeFinset, hG₁]; simp
    have hef₂ : (rggGraph coord (6 / 5)).edgeFinset = (SimpleGraph.cycleGraph 4).edgeFinset := by
      ext e; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, hG₂]
    have h4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by
      have hsum := (SimpleGraph.cycleGraph 4).sum_degrees_eq_twice_card_edges
      have hdeg : ∑ v : Fin 4, (SimpleGraph.cycleGraph 4).degree v = 8 := by
        simp only [SimpleGraph.cycleGraph_degree_three_le (n := 1)]; norm_num
      omega
    rw [hef₁, hef₂, Finset.card_empty, h4]; norm_num
  have hde₁ : graphDispersionEntropy (rggGraph coord (1 / 2)) X 2 1 2 ≠ 1 := by
    rw [graphDispersionEntropy_congr_eq hG₁ X 2 1 2]
    have hmean : signalMean X = 3 / 2 := by rw [signalMean_def, Fin.sum_univ_four]; norm_num [X]
    have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by norm_num [X]⟩
    rw [ne_eq, graphDispersionEntropy_def,
      graphDispersionEntropyWith_eq_one_iff _ _ _ (by norm_num) (by norm_num) 1]
    intro hunif
    have havoid : ∀ v ∈ (Finset.univ : Finset (Fin 4)),
        matrixPatternRow ((⊥ : SimpleGraph (Fin 4)).adjMatrix ℝ) X
          (signalNcdfMap X 2) 2 1 v ≠ ![1, 1] := fun v _ hv ↦ by
      have hv1 := congrFun hv 1
      rw [matrixPatternRow_apply, embeddingRow_apply, Fin.val_one, embeddingCol_apply, one_mul,
        pow_one, walkRowSum_one] at hv1
      simp only [SimpleGraph.adjMatrix_bot] at hv1; norm_num at hv1
      rw [signalNcdfMap_two_lt_mean hstd (x := 0) (by rw [hmean]; norm_num)] at hv1
      exact Fin.zero_ne_one hv1
    have h0 := (patternFreq_eq_zero_iff _ Finset.univ_nonempty ![1, 1]).mpr havoid
    have h1 := hunif ![1, 1]; rw [h0] at h1; norm_num at h1
  refine ⟨coord, X, 1 / 2, 6 / 5, hsq, by norm_num, by norm_num, hcard_lt, ?_⟩
  rw [graphDispersionEntropy_congr_eq hG₂ X 2 1 2, cycleFour_zero_three_de]; exact hde₁

private def pathFour : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

private instance instDecidableRelPathFour : DecidableRel pathFour.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma pathFour_embeddingCol_one (X : Fin 4 → ℝ) (i : Fin 4) :
    embeddingCol (pathFour.adjMatrix ℝ) X 1 1 i =
      (![X 1, (X 0 + X 2) / 2, (X 1 + X 3) / 2, X 2] : Fin 4 → ℝ) i := by
  rw [embeddingCol_apply, one_mul, pow_one, walkRowSum_one, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [SimpleGraph.adjMatrix_apply]
  fin_cases i <;> simp [pathFour] <;> ring

/-- Concrete geometric-graph witness in `EuclideanSpace.unitCube 1` where increasing the frequency
`0 < f₁ < f₂` of `sinusoidSignal` strictly increases `graphDispersionEntropy` (`< 1 / 2` to
`= 1 / 2`). -/
theorem exists_rggGraph_freq_lt_and_entropy_lt :
    ∃ (coord : Fin 4 → EuclideanSpace ℝ (Fin 1)) (r f₁ f₂ : ℝ),
      (∀ v, coord v ∈ EuclideanSpace.unitCube 1) ∧
      0 < r ∧
      0 < f₁ ∧ f₁ < f₂ ∧
      graphDispersionEntropy (rggGraph coord r) (sinusoidSignal coord f₁) 2 1 2 <
        graphDispersionEntropy (rggGraph coord r) (sinusoidSignal coord f₂) 2 1 2 := by
  let pt (x : ℝ) : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![x]
  let coord : Fin 4 → EuclideanSpace ℝ (Fin 1) := ![pt 0, pt (1 / 6), pt (1 / 2), pt (5 / 6)]
  have hcube : ∀ v : Fin 4, coord v ∈ EuclideanSpace.unitCube 1 := fun v ↦ by
    rw [EuclideanSpace.mem_unitCube_iff]; intro j; fin_cases j
    fin_cases v <;> simp [coord, pt] <;> norm_num
  have hG : rggGraph coord (2 / 5) = pathFour := by
    ext u v; rw [rggGraph_adj]
    fin_cases u <;> fin_cases v <;>
      simp [coord, pt, pathFour, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs] <;>
      norm_num
  have hX₁ : sinusoidSignal coord Real.pi = ![0, 1 / 2, 1, 1 / 2] := by
    ext i; rw [sinusoidSignal_apply, Fin.sum_univ_one]
    fin_cases i <;> dsimp [coord, pt]
    · norm_num
    · rw [show Real.pi * (1 / 6) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    · rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    · rw [show Real.pi * (5 / 6) = Real.pi - Real.pi / 6 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_six]
  have hX₂ : sinusoidSignal coord (3 * Real.pi) = ![0, 1, -1, 1] := by
    ext i; rw [sinusoidSignal_apply, Fin.sum_univ_one]
    fin_cases i <;> dsimp [coord, pt]
    · norm_num
    · rw [show 3 * Real.pi * (1 / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    · rw [show 3 * Real.pi * (1 / 2) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    · rw [show 3 * Real.pi * (5 / 6) = Real.pi / 2 + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi_div_two]
  have hde₁ : graphDispersionEntropy pathFour (![0, 1 / 2, 1, 1 / 2] : Fin 4 → ℝ) 2 1 2 <
      1 / 2 := by
    let X : Fin 4 → ℝ := ![0, 1 / 2, 1, 1 / 2]
    have hmean : signalMean X = 1 / 2 := by rw [signalMean_def, Fin.sum_univ_four]; norm_num [X]
    have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 2, by norm_num [X]⟩
    have hrows : ∀ v : Fin 4, matrixPatternRow (pathFour.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v =
        (![ ![0, 1], ![1, 1], ![1, 1], ![1, 1] ] : Fin 4 → Fin 2 → Fin 2) v := fun v ↦ by
      rw [matrixPatternRow_two_apply _ hstd v]
      fin_cases v <;> rw [pathFour_embeddingCol_one, hmean] <;> norm_num [X]
    have hfreq : ∀ π : Fin 2 → Fin 2,
        patternFreq (matrixPatternRow (pathFour.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1)
          Finset.univ π =
          if π = ![1, 1] then 3 / 4 else if π = ![0, 1] then 1 / 4 else 0 := fun π ↦ by
      rw [patternFreq_def, Finset.card_filter, Fin.sum_univ_four, hrows 0, hrows 1, hrows 2,
        hrows 3, Finset.card_univ, Fintype.card_fin]
      obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> norm_num
    rw [neg_sum_fin2_de pathFour X _ hfreq]
    exact de_lt_half_of_three_quarter_quarter (by norm_num [hfreq]; ring)
  have hde₂ : graphDispersionEntropy pathFour (![0, 1, -1, 1] : Fin 4 → ℝ) 2 1 2 = 1 / 2 := by
    let X : Fin 4 → ℝ := ![0, 1, -1, 1]
    have hmean : signalMean X = 1 / 4 := by rw [signalMean_def, Fin.sum_univ_four]; norm_num [X]
    have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by norm_num [X]⟩
    have hrows : ∀ v : Fin 4, matrixPatternRow (pathFour.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v =
        (![ ![0, 1], ![1, 0], ![0, 1], ![1, 0] ] : Fin 4 → Fin 2 → Fin 2) v := fun v ↦ by
      rw [matrixPatternRow_two_apply _ hstd v]
      fin_cases v <;> rw [pathFour_embeddingCol_one, hmean] <;> norm_num [X]
    have hfreq : ∀ π : Fin 2 → Fin 2,
        patternFreq (matrixPatternRow (pathFour.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1)
          Finset.univ π =
          if π = ![0, 1] then 1 / 2 else if π = ![1, 0] then 1 / 2 else 0 := fun π ↦ by
      rw [patternFreq_def, Finset.card_filter, Fin.sum_univ_four, hrows 0, hrows 1, hrows 2,
        hrows 3, Finset.card_univ, Fintype.card_fin]
      obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> norm_num
    rw [neg_sum_fin2_de pathFour X _ hfreq]
    exact de_eq_half_of_half_half (by norm_num [hfreq])
  refine ⟨coord, 2 / 5, Real.pi, 3 * Real.pi, hcube, by norm_num, Real.pi_pos,
    by linarith [Real.pi_pos], ?_⟩
  rw [graphDispersionEntropy_congr_eq hG _ 2 1 2, graphDispersionEntropy_congr_eq hG _ 2 1 2,
    hX₁, hX₂, hde₂]
  exact hde₁

end RggAndMix

/-! ### 2. Normalized Laplacian Smoothness and Spectral Multiplicity Discrimination -/

section NormalizedSmoothness

/-- Normalized combinatorial Laplacian smoothness `lamMax⁻¹ * laplacianSmoothness G X`. -/
noncomputable def normalizedLaplacianSmoothness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamMax : ℝ) (X : V → ℝ) : ℝ :=
  lamMax⁻¹ * laplacianSmoothness G X

/-- Definitional expansion of `Papers.arxiv_2303_18079.normalizedLaplacianSmoothness`. -/
lemma normalizedLaplacianSmoothness_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lamMax : ℝ) (X : V → ℝ) :
    normalizedLaplacianSmoothness G lamMax X = lamMax⁻¹ * laplacianSmoothness G X := by rfl

/-- When `0 ≤ lamMax`, `Papers.arxiv_2303_18079.normalizedLaplacianSmoothness` is nonnegative. -/
theorem normalizedLaplacianSmoothness_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lamMax : ℝ} (hmax : 0 ≤ lamMax) (X : V → ℝ) :
    0 ≤ normalizedLaplacianSmoothness G lamMax X := by
  rw [normalizedLaplacianSmoothness_def]
  exact mul_nonneg (inv_nonneg.mpr hmax) (laplacianSmoothness_nonneg G X)

/-- For an eigenvector `X` of `G.lapMatrix ℝ` with eigenvalue `lam`,
`normalizedLaplacianSmoothness G lamMax X = lamMax⁻¹ * (lam * (X ⬝ᵥ X))`. -/
theorem normalizedLaplacianSmoothness_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (lamMax : ℝ) {X : V → ℝ} {lam : ℝ}
    (h : G.lapMatrix ℝ *ᵥ X = lam • X) :
    normalizedLaplacianSmoothness G lamMax X = lamMax⁻¹ * (lam * dotProduct X X) := by
  rw [normalizedLaplacianSmoothness_def, laplacianSmoothness_of_mulVec_eq_smul h]

/-- For a unit eigenvector `X` (`X ⬝ᵥ X = 1`) of `G.lapMatrix ℝ` with eigenvalue `lam`, the
combinatorial Laplacian smoothness `Xᵀ Δ X` equals `lam`. -/
theorem laplacianSmoothness_eq_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} {lam : ℝ}
    (h : G.lapMatrix ℝ *ᵥ X = lam • X) (hx : dotProduct X X = 1) :
    laplacianSmoothness G X = lam := by
  rw [laplacianSmoothness_of_mulVec_eq_smul h, hx, mul_one]

/-- For a unit eigenvector `X` of `G.lapMatrix ℝ` with eigenvalue `lam ≤ lamMax` and `0 < lamMax`,
the normalized smoothness `lamMax⁻¹ * (Xᵀ Δ X)` lies in `[0, 1]` (nonnegativity `0 ≤ lam` follows
automatically from positive semidefiniteness of `G.lapMatrix ℝ`). -/
theorem normalizedLaplacianSmoothness_mem_Icc_of_mulVec_eq_smul {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {lamMax : ℝ} (hmax : 0 < lamMax)
    {X : V → ℝ} {lam : ℝ} (h : G.lapMatrix ℝ *ᵥ X = lam • X) (hx : dotProduct X X = 1)
    (hle : lam ≤ lamMax) :
    normalizedLaplacianSmoothness G lamMax X ∈ Set.Icc 0 1 := by
  refine ⟨normalizedLaplacianSmoothness_nonneg G hmax.le X, ?_⟩
  rw [normalizedLaplacianSmoothness_def, laplacianSmoothness_eq_of_mulVec_eq_smul h hx]
  exact (inv_mul_le_iff₀ hmax).mpr (by simpa using hle)

/-- Monotonicity of `laplacianSmoothness` along Laplacian eigenvectors of equal Euclidean norm:
from `Xᵢᵀ Δ Xᵢ = lamᵢ * (Xᵢ ⬝ᵥ Xᵢ)`, `X₁ ⬝ᵥ X₁ = X₂ ⬝ᵥ X₂` (in particular unit norm `= 1`), and
`lam₁ ≤ lam₂`, we have `X₁ᵀ Δ X₁ ≤ X₂ᵀ Δ X₂`. Each hypothesis is mathematically necessary:
eigenvector equations evaluate `Xᵢᵀ Δ Xᵢ`, equal norm prevents rescaling `X₁` to overtake `X₂`,
and `lam₁ ≤ lam₂` orders the eigenvalues. -/
theorem laplacianSmoothness_le_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X₁ X₂ : V → ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : G.lapMatrix ℝ *ᵥ X₁ = lam₁ • X₁) (h₂ : G.lapMatrix ℝ *ᵥ X₂ = lam₂ • X₂)
    (hnorm : dotProduct X₁ X₁ = dotProduct X₂ X₂) (hlam : lam₁ ≤ lam₂) :
    laplacianSmoothness G X₁ ≤ laplacianSmoothness G X₂ := by
  rw [laplacianSmoothness_of_mulVec_eq_smul h₁, laplacianSmoothness_of_mulVec_eq_smul h₂, ← hnorm]
  exact mul_le_mul_of_nonneg_right hlam (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Monotonicity of `normalizedLaplacianSmoothness` along Laplacian eigenvectors of equal Euclidean
norm for `0 ≤ lamMax`: multiplying `laplacianSmoothness_le_of_mulVec_eq_smul` by `lamMax⁻¹ ≥ 0`
preserves the order. Each hypothesis is necessary: `0 ≤ lamMax` prevents sign reversal, the
eigenvector equations link `Xᵢᵀ Δ Xᵢ` to `lamᵢ * (Xᵢ ⬝ᵥ Xᵢ)`, `hnorm` eliminates rescaling, and
`lam₁ ≤ lam₂` orders the eigenvalues. -/
theorem normalizedLaplacianSmoothness_le_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lamMax : ℝ} (hmax : 0 ≤ lamMax)
    {X₁ X₂ : V → ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : G.lapMatrix ℝ *ᵥ X₁ = lam₁ • X₁) (h₂ : G.lapMatrix ℝ *ᵥ X₂ = lam₂ • X₂)
    (hnorm : dotProduct X₁ X₁ = dotProduct X₂ X₂) (hlam : lam₁ ≤ lam₂) :
    normalizedLaplacianSmoothness G lamMax X₁ ≤ normalizedLaplacianSmoothness G lamMax X₂ := by
  rw [normalizedLaplacianSmoothness_def, normalizedLaplacianSmoothness_def]
  exact mul_le_mul_of_nonneg_left
    (laplacianSmoothness_le_of_mulVec_eq_smul h₁ h₂ hnorm hlam) (inv_nonneg.mpr hmax)

/-- Any two equal-norm eigenvectors of `G.lapMatrix ℝ` sharing the same eigenvalue `lam` have
identical combinatorial Laplacian smoothness (and hence identical normalized smoothness). -/
theorem laplacianSmoothness_eq_of_same_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X₁ X₂ : V → ℝ} {lam : ℝ}
    (h₁ : G.lapMatrix ℝ *ᵥ X₁ = lam • X₁) (h₂ : G.lapMatrix ℝ *ᵥ X₂ = lam • X₂)
    (hnorm : dotProduct X₁ X₁ = dotProduct X₂ X₂) :
    laplacianSmoothness G X₁ = laplacianSmoothness G X₂ := by
  rw [laplacianSmoothness_of_mulVec_eq_smul h₁, laplacianSmoothness_of_mulVec_eq_smul h₂, hnorm]

private lemma cycleFour_lapMatrix_mulVec_apply (f : Fin 4 → ℝ) (i : Fin 4) :
    ((SimpleGraph.cycleGraph 4).lapMatrix ℝ *ᵥ f) i =
      2 * f i - (f (i - 1) + f (i + 1)) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i),
    SimpleGraph.cycleGraph_neighborFinset, Finset.sum_pair (by fin_cases i <;> decide)]
  norm_num

private lemma cycleFour_f1_de_lt :
    let G := SimpleGraph.cycleGraph 4
    let f₁ : Fin 4 → ℝ := ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2, 0]
    graphDispersionEntropy G f₁ 2 1 2 < 1 / 2 := by
  intro G f₁
  have hsum_nb₁ : ∀ i : Fin 4, f₁ (i - 1) + f₁ (i + 1) = 0 := fun i ↦ by
    fin_cases i <;> simp [f₁] <;> ring
  have hmean₁ : signalMean f₁ = 0 := by rw [signalMean_def, Fin.sum_univ_four]; simp [f₁]; ring
  have hstd₁ : 0 < signalStd f₁ := (signalStd_pos_iff f₁).mpr ⟨0, 1, by simp [f₁]⟩
  have hrows₁ : ∀ v : Fin 4, matrixPatternRow (G.adjMatrix ℝ) f₁ (signalNcdfMap f₁ 2) 2 1 v =
      (![ ![1, 1], ![1, 1], ![0, 1], ![1, 1] ] : Fin 4 → Fin 2 → Fin 2) v := fun v ↦ by
    have h2n : (-1 : ℝ) / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    rw [matrixPatternRow_two_apply _ hstd₁ v]
    fin_cases v <;> rw [cycleFour_embeddingCol_one, hsum_nb₁, zero_div, hmean₁] <;>
      simp [f₁, h2n]
  have hfreq₁ : ∀ π : Fin 2 → Fin 2,
      patternFreq (matrixPatternRow (G.adjMatrix ℝ) f₁ (signalNcdfMap f₁ 2) 2 1) Finset.univ π =
        if π = ![1, 1] then 3 / 4 else if π = ![0, 1] then 1 / 4 else 0 := fun π ↦ by
    rw [patternFreq_def, Finset.card_filter, Fin.sum_univ_four, hrows₁ 0, hrows₁ 1, hrows₁ 2,
      hrows₁ 3, Finset.card_univ, Fintype.card_fin]
    obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> norm_num
  rw [neg_sum_fin2_de G f₁ _ hfreq₁]
  exact de_lt_half_of_three_quarter_quarter (by norm_num [hfreq₁]; ring)

private lemma cycleFour_f2_de_eq :
    let G := SimpleGraph.cycleGraph 4
    let f₂ : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
    graphDispersionEntropy G f₂ 2 1 2 = 1 / 2 := by
  intro G f₂
  have hsum_nb₂ : ∀ i : Fin 4, f₂ (i - 1) + f₂ (i + 1) = 0 := fun i ↦ by
    fin_cases i <;> simp [f₂] <;> norm_num
  have hmean₂ : signalMean f₂ = 0 := by rw [signalMean_def, Fin.sum_univ_four]; simp [f₂]; norm_num
  have hstd₂ : 0 < signalStd f₂ := (signalStd_pos_iff f₂).mpr ⟨0, 2, by simp [f₂]; norm_num⟩
  have hrows₂ : ∀ v : Fin 4, matrixPatternRow (G.adjMatrix ℝ) f₂ (signalNcdfMap f₂ 2) 2 1 v =
      (![ ![1, 1], ![1, 1], ![0, 1], ![0, 1] ] : Fin 4 → Fin 2 → Fin 2) v := fun v ↦ by
    rw [matrixPatternRow_two_apply _ hstd₂ v]
    fin_cases v <;> rw [cycleFour_embeddingCol_one, hsum_nb₂, zero_div, hmean₂] <;> norm_num [f₂]
  have hfreq₂ : ∀ π : Fin 2 → Fin 2,
      patternFreq (matrixPatternRow (G.adjMatrix ℝ) f₂ (signalNcdfMap f₂ 2) 2 1) Finset.univ π =
        if π = ![1, 1] then 1 / 2 else if π = ![0, 1] then 1 / 2 else 0 := fun π ↦ by
    rw [patternFreq_def, Finset.card_filter, Fin.sum_univ_four, hrows₂ 0, hrows₂ 1, hrows₂ 2,
      hrows₂ 3, Finset.card_univ, Fintype.card_fin]
    obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> norm_num
  rw [neg_sum_fin2_de G f₂ _ hfreq₂]
  exact de_eq_half_of_half_half (by norm_num [hfreq₂])

/-- **Spectral multiplicity discrimination on `C₄`**: the two linearly independent unit eigenvectors
`f₁ = ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2, 0]` and `f₂ = ![1 / 2, 1 / 2, -1 / 2, -1 / 2]` for
the repeated eigenvalue `2` of `(SimpleGraph.cycleGraph 4).lapMatrix ℝ` have identical Laplacian
smoothness `2` and normalized smoothness `1 / 2` (with `lamMax = 4`), yet distinct graph dispersion
entropies (`graphDispersionEntropy G f₁ 2 1 2 < 1 / 2 = graphDispersionEntropy G f₂ 2 1 2`). -/
theorem exists_cycleFour_eigenvectors_eq_smoothness_ne_graphDispersionEntropy :
    let G := SimpleGraph.cycleGraph 4
    let f₁ : Fin 4 → ℝ := ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2, 0]
    let f₂ : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
    G.lapMatrix ℝ *ᵥ f₁ = (2 : ℝ) • f₁ ∧
    G.lapMatrix ℝ *ᵥ f₂ = (2 : ℝ) • f₂ ∧
    LinearIndependent ℝ ![f₁, f₂] ∧
    dotProduct f₁ f₁ = 1 ∧
    dotProduct f₂ f₂ = 1 ∧
    laplacianSmoothness G f₁ = 2 ∧
    laplacianSmoothness G f₂ = 2 ∧
    normalizedLaplacianSmoothness G 4 f₁ = 1 / 2 ∧
    normalizedLaplacianSmoothness G 4 f₂ = 1 / 2 ∧
    graphDispersionEntropy G f₂ 2 1 2 = 1 / 2 ∧
    graphDispersionEntropy G f₁ 2 1 2 < 1 / 2 ∧
    graphDispersionEntropy G f₁ 2 1 2 ≠ graphDispersionEntropy G f₂ 2 1 2 := by
  intro G f₁ f₂
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heig₁ : G.lapMatrix ℝ *ᵥ f₁ = (2 : ℝ) • f₁ := by
    ext i; rw [cycleFour_lapMatrix_mulVec_apply]; fin_cases i <;> simp [f₁] <;> ring
  have heig₂ : G.lapMatrix ℝ *ᵥ f₂ = (2 : ℝ) • f₂ := by
    ext i; rw [cycleFour_lapMatrix_mulVec_apply]; fin_cases i <;> simp [f₂] <;> norm_num
  have hli : LinearIndependent ℝ ![f₁, f₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f₁, f₂] at h0 h1
    have hc1 : c 1 = 0 := by linarith
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.mp (by linarith : c 0 * (1 / Real.sqrt 2) = 0)).resolve_right (by positivity)
    fin_cases i <;> [exact hc0; exact hc1]
  have hdot₁ : dotProduct f₁ f₁ = 1 := by
    simp only [dotProduct, Fin.sum_univ_four, f₁, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [inv_pow, hsq2]; norm_num
  have hdot₂ : dotProduct f₂ f₂ = 1 := by simp [dotProduct, Fin.sum_univ_four, f₂]; norm_num
  have hsmooth₁ : laplacianSmoothness G f₁ = 2 := by
    rw [laplacianSmoothness_of_mulVec_eq_smul heig₁, hdot₁, mul_one]
  have hsmooth₂ : laplacianSmoothness G f₂ = 2 := by
    rw [laplacianSmoothness_of_mulVec_eq_smul heig₂, hdot₂, mul_one]
  exact ⟨heig₁, heig₂, hli, hdot₁, hdot₂, hsmooth₁, hsmooth₂,
    by rw [normalizedLaplacianSmoothness_def, hsmooth₁]; norm_num,
    by rw [normalizedLaplacianSmoothness_def, hsmooth₂]; norm_num,
    cycleFour_f2_de_eq, cycleFour_f1_de_lt,
    cycleFour_f1_de_lt.ne.trans_eq cycleFour_f2_de_eq.symm⟩

private lemma completeThree_col1 (g : Fin 3 → ℝ) (hg : ∑ i : Fin 3, g i = 0) (i : Fin 3) :
    embeddingCol ((SimpleGraph.cycleGraph 3).adjMatrix ℝ) g 1 1 i = -(g i) / 2 := by
  have hw : walkRowSum ((SimpleGraph.cycleGraph 3).adjMatrix ℝ) 1 i = 2 := by
    rw [walkRowSum_one]
    simp only [SimpleGraph.adjMatrix_apply, ← SimpleGraph.degree_eq_sum_if_adj]
    exact_mod_cast SimpleGraph.cycleGraph_degree_three_le (n := 0) (v := i)
  rw [embeddingCol_apply, one_mul, pow_one, hw]
  have hsum : ∑ j : Fin 3, (SimpleGraph.cycleGraph 3).adjMatrix ℝ i j * g j =
      (∑ j : Fin 3, g j) - g i := by
    simp only [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ (SimpleGraph.cycleGraph 3).Adj i j) =
        Finset.univ.erase i := by
      ext j; rw [Finset.mem_filter, Finset.mem_erase]
      simp [SimpleGraph.cycleGraph_three_eq_top, ne_comm]
    rw [hfilt, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  rw [hsum, hg, zero_sub]; ring

private lemma completeThree_g1_de :
    let G := SimpleGraph.cycleGraph 3
    let g₁ : Fin 3 → ℝ := ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0]
    graphDispersionEntropy G g₁ 2 1 2 = Real.log 3 / (2 * Real.log 2) := by
  intro G g₁
  have hsum1 : ∑ i : Fin 3, g₁ i = 0 := by rw [Fin.sum_univ_three]; simp [g₁]; ring
  have hmean₁ : signalMean g₁ = 0 := by rw [signalMean_def, hsum1, zero_div]
  have hstd₁ : 0 < signalStd g₁ := (signalStd_pos_iff g₁).mpr ⟨0, 2, by simp [g₁]⟩
  have hrows₁ : ∀ v : Fin 3, matrixPatternRow (G.adjMatrix ℝ) g₁ (signalNcdfMap g₁ 2) 2 1 v =
      (![ ![1, 0], ![0, 1], ![1, 1] ] : Fin 3 → Fin 2 → Fin 2) v := fun v ↦ by
    have h0n : -(Real.sqrt 2)⁻¹ / 2 < 0 := by
      linarith [show (0 : ℝ) < (Real.sqrt 2)⁻¹ / 2 by positivity]
    have h1n : (-1 : ℝ) / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    rw [matrixPatternRow_two_apply _ hstd₁ v]
    fin_cases v <;> rw [completeThree_col1 g₁ hsum1, hmean₁]
    · simp [g₁, h0n]
    · have hp : 0 ≤ -(-1 / Real.sqrt 2) / 2 := by
        linarith [show (0 : ℝ) < (1 / Real.sqrt 2) / 2 by positivity]
      simp [g₁, h1n, hp]
    · simp [g₁]
  have hfreq₁ : ∀ π : Fin 2 → Fin 2,
      patternFreq (matrixPatternRow (G.adjMatrix ℝ) g₁ (signalNcdfMap g₁ 2) 2 1) Finset.univ π =
        if π = ![1, 0] ∨ π = ![0, 1] ∨ π = ![1, 1] then 1 / 3 else 0 := fun π ↦ by
    rw [patternFreq_def, Finset.card_filter, Fin.sum_univ_three, hrows₁ 0, hrows₁ 1, hrows₁ 2,
      Finset.card_univ, Fintype.card_fin]
    obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> norm_num
  rw [neg_sum_fin2_de G g₁ _ hfreq₁]
  have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  norm_num [hlog13]; ring

private lemma completeThree_g2_de :
    let G := SimpleGraph.cycleGraph 3
    let g₂ : Fin 3 → ℝ := ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6]
    graphDispersionEntropy G g₂ 2 1 2 =
      (Real.log 3 - (2 / 3 : ℝ) * Real.log 2) / (2 * Real.log 2) := by
  intro G g₂
  have hsum2 : ∑ i : Fin 3, g₂ i = 0 := by rw [Fin.sum_univ_three]; simp [g₂]; ring
  have hmean₂ : signalMean g₂ = 0 := by rw [signalMean_def, hsum2, zero_div]
  have hstd₂ : 0 < signalStd g₂ := (signalStd_pos_iff g₂).mpr ⟨0, 2, by
    have hs : 0 < (Real.sqrt 6)⁻¹ := by positivity
    simp [g₂, div_eq_mul_inv]; linarith⟩
  have hrows₂ : ∀ v : Fin 3, matrixPatternRow (G.adjMatrix ℝ) g₂ (signalNcdfMap g₂ 2) 2 1 v =
      (![ ![1, 0], ![1, 0], ![0, 1] ] : Fin 3 → Fin 2 → Fin 2) v := fun v ↦ by
    have h0n : -(Real.sqrt 6)⁻¹ / 2 < 0 := by
      linarith [show (0 : ℝ) < (Real.sqrt 6)⁻¹ / 2 by positivity]
    have h2n : (-2 : ℝ) / Real.sqrt 6 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    rw [matrixPatternRow_two_apply _ hstd₂ v]
    fin_cases v <;> rw [completeThree_col1 g₂ hsum2, hmean₂]
    · simp [g₂, h0n]
    · simp [g₂, h0n]
    · have hp : 0 ≤ -(-2 / Real.sqrt 6) / 2 := by
        linarith [show (0 : ℝ) < (2 / Real.sqrt 6) / 2 by positivity]
      simp [g₂, h2n, hp]
  have hfreq₂ : ∀ π : Fin 2 → Fin 2,
      patternFreq (matrixPatternRow (G.adjMatrix ℝ) g₂ (signalNcdfMap g₂ 2) 2 1) Finset.univ π =
        if π = ![1, 0] then 2 / 3 else if π = ![0, 1] then 1 / 3 else 0 := fun π ↦ by
    rw [patternFreq_def, Finset.card_filter, Fin.sum_univ_three, hrows₂ 0, hrows₂ 1, hrows₂ 2,
      Finset.card_univ, Fintype.card_fin]
    obtain ⟨a, b, rfl⟩ := fin2_pair_eq π; fin_cases a <;> fin_cases b <;> norm_num
  rw [neg_sum_fin2_de G g₂ _ hfreq₂]
  have hlog23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  norm_num [hlog23, hlog13]; ring

/-- Orthogonal spectral multiplicity discrimination on `K₃ = SimpleGraph.cycleGraph 3`:
two orthogonal unit eigenvectors `g₁` and `g₂` for eigenvalue `3` have equal Laplacian smoothness
`3` and normalized smoothness `1`, yet distinct graph dispersion entropies. -/
theorem exists_orthogonal_eigenvectors_eq_smoothness_ne_graphDispersionEntropy :
    let G := SimpleGraph.cycleGraph 3
    let g₁ : Fin 3 → ℝ := ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0]
    let g₂ : Fin 3 → ℝ := ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6]
    G.lapMatrix ℝ *ᵥ g₁ = (3 : ℝ) • g₁ ∧
    G.lapMatrix ℝ *ᵥ g₂ = (3 : ℝ) • g₂ ∧
    dotProduct g₁ g₁ = 1 ∧
    dotProduct g₂ g₂ = 1 ∧
    dotProduct g₁ g₂ = 0 ∧
    laplacianSmoothness G g₁ = 3 ∧
    laplacianSmoothness G g₂ = 3 ∧
    normalizedLaplacianSmoothness G 3 g₁ = 1 ∧
    normalizedLaplacianSmoothness G 3 g₂ = 1 ∧
    graphDispersionEntropy G g₁ 2 1 2 ≠ graphDispersionEntropy G g₂ 2 1 2 := by
  intro G g₁ g₂
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hlap_top : ∀ g : Fin 3 → ℝ, (∑ i : Fin 3, g i = 0) → G.lapMatrix ℝ *ᵥ g = (3 : ℝ) • g := by
    intro g hg; ext i
    rw [SimpleGraph.lapMatrix_mulVec_apply,
      SimpleGraph.cycleGraph_degree_three_le (n := 0) (v := i)]
    have hnb : ∑ u ∈ G.neighborFinset i, g u = (∑ u : Fin 3, g u) - g i := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      congr 1; ext u
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset]
      dsimp [G]; rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj, ne_comm]
    rw [hnb, hg, zero_sub, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have heig₁ := hlap_top g₁ (by rw [Fin.sum_univ_three]; simp [g₁]; ring)
  have heig₂ := hlap_top g₂ (by rw [Fin.sum_univ_three]; simp [g₂]; ring)
  have hdot₁ : dotProduct g₁ g₁ = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, g₁, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [inv_pow, hsq2]; norm_num
  have hdot₂ : dotProduct g₂ g₂ = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, g₂, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring_nf; rw [inv_pow, hsq6]; norm_num
  have hdot12 : dotProduct g₁ g₂ = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, g₁, g₂, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hsmooth₁ : laplacianSmoothness G g₁ = 3 := by
    rw [laplacianSmoothness_of_mulVec_eq_smul heig₁, hdot₁, mul_one]
  have hsmooth₂ : laplacianSmoothness G g₂ = 3 := by
    rw [laplacianSmoothness_of_mulVec_eq_smul heig₂, hdot₂, mul_one]
  refine ⟨heig₁, heig₂, hdot₁, hdot₂, hdot12, hsmooth₁, hsmooth₂,
    by rw [normalizedLaplacianSmoothness_def, hsmooth₁]; norm_num,
    by rw [normalizedLaplacianSmoothness_def, hsmooth₂]; norm_num, ?_⟩
  rw [completeThree_g1_de, completeThree_g2_de]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ne_of_gt (div_lt_div_of_pos_right (by linarith) (by linarith))

end NormalizedSmoothness

end Papers.arxiv_2303_18079

end
