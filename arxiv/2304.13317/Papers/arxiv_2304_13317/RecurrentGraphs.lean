module
/- Source paper attribution (adapted work):
   Adapted from Agelos Georgakopoulos, Alex Wendland (https://arxiv.org/abs/2304.13317v1);
   copyright (c) 2023 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2304_13317/README.md. -/
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Agelos Georgakopoulos and Alex Wendland, "A study of 2-ended graphs via harmonic functions",
arXiv:2304.13317 (v1), https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023
Agelos Georgakopoulos and Alex Wendland, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_13317/README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicSpace
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams
public import PaperLib.Probability.RandomWalk.GraphGreenKernel
import PaperLib.Probability.MarkovChain.StochasticOperator
/-!
# Recurrent Simple Graphs, Positive Harmonic Liouville Theorem, and Two-Ended Structure

Formalization under standard Lean axioms of the recurrence, harmonic Liouville, and coarse
two-ended structure foundations from Agelos Georgakopoulos and Alex Wendland, *"A study of
2-ended graphs via harmonic functions"* (`arXiv:2304.13317v1`,
<https://arxiv.org/abs/2304.13317v1>):

1. **Recurrence of locally finite simple graphs (`SimpleGraph.IsRecurrent`)**: unit edge
   conductances `SimpleGraph.unitConductanceInf`, simple random walk kernel
   `SimpleGraph.unitConductanceKernel`, isomorphism invariance `SimpleGraph.Iso.isRecurrent_iff`,
   countability `SimpleGraph.countable_of_connected_locallyFinite`, Nash–Williams characterization
   `(isRecurrent_iff_effectiveConductanceInf_eq_zero (G := SimpleGraph))`, and witnesses
   `SimpleGraph.isRecurrent_hasse_int` vs `SimpleGraph.not_isRecurrent_latticeGraph_three`.
2. **Bounded-below harmonic Liouville theorem** (Woess, Theorem 1.16):
   `SimpleGraph.eq_const_of_isRecurrent_of_isHarmonic_of_bddBelow`,
   `SimpleGraph.eq_const_of_isRecurrent_of_isHarmonic_of_nonneg`, and
   `SimpleGraph.unbounded_above_and_below_of_isRecurrent_of_isHarmonic_of_nonconst`.
3. **Recurrence of bounded-degree graphs quasi-isometric to `ℝ`**:
   `SimpleGraph.isRecurrent_of_bddDegree_of_isQuasiIsometric_real`.
4. **Coarse `ℝ`-structure and recurrence of two-ended symmetric graphs**:
   `SimpleGraph.exists_degree_le_of_isQuasiTransitive`,
   `IsEdgeTransitive.isQuasiTransitive_of_connected`,
   `SimpleGraph.isQuasiIsometric_real_of_endCount_eq_two_of_isQuasiTransitive`, and its recurrence
   and vertex- and edge-transitive corollaries.

## Main declarations

* `unitConductanceInf`, `isLocallyFiniteConductance_unitConductanceInf`,
  `conductanceSupportGraph_unitConductanceInf`, `infVertexConductance_unitConductanceInf`,
  `unitConductanceKernel`.
* `SimpleGraph.IsRecurrent`, `SimpleGraph.Iso.isRecurrent_iff`,
  `SimpleGraph.countable_of_connected_locallyFinite`,
  `(isRecurrent_iff_effectiveConductanceInf_eq_zero (G := SimpleGraph))`,
  `SimpleGraph.not_isRecurrent_latticeGraph_three`, `SimpleGraph.isRecurrent_hasse_int`.
* `SimpleGraph.eq_const_of_isRecurrent_of_isHarmonic_of_bddBelow`,
  `SimpleGraph.eq_const_of_isRecurrent_of_isHarmonic_of_nonneg`,
  `SimpleGraph.unbounded_above_and_below_of_isRecurrent_of_isHarmonic_of_nonconst`.
* `SimpleGraph.isRecurrent_of_bddDegree_of_isQuasiIsometric_real`,
  `SimpleGraph.exists_degree_le_of_isQuasiTransitive`,
  `IsEdgeTransitive.isQuasiTransitive_of_connected`,
  `SimpleGraph.isQuasiIsometric_real_of_endCount_eq_two_of_isQuasiTransitive`,
  `SimpleGraph.isRecurrent_of_endCount_eq_two_of_isQuasiTransitive`,
  `SimpleGraph.isQuasiIsometric_real_of_endCount_eq_two_of_isVertexTransitive`,
  `SimpleGraph.isRecurrent_of_endCount_eq_two_of_isVertexTransitive`,
  `SimpleGraph.isQuasiIsometric_real_of_endCount_eq_two_of_isEdgeTransitive`,
  `SimpleGraph.isRecurrent_of_endCount_eq_two_of_isEdgeTransitive`.

## Source correspondence

Anchored to `2-ended.tex` (`arXiv:2304.13317v1`):
* Bounded-degree recurrence remark (`2-ended.tex:71-79`, `2-ended.tex:328-331`).
* Positive harmonic Liouville principle (`2-ended.tex:78`, `2-ended.tex:286`, Woess Theorem 1.16).
* Two-ended coarse `ℝ`-structure and recurrence (`2-ended.tex:80-84`, `2-ended.tex:107-109`,
  `2-ended.tex:340-372`).

## Formalization Notes

None.
-/

set_option linter.style.longFile 1700

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_13317
open SimpleGraph
/-! ### 1. Unit Conductance Network and Recurrence of Locally Finite Simple Graphs -/

section UnitConductance

variable {V : Type*}
/-- The unit edge-conductance network `c_G : V → V → ℝ≥0` of a simple graph `G`, assigning
conductance `1` to adjacent vertex pairs and `0` otherwise. -/
noncomputable def unitConductanceInf (G : SimpleGraph V) (x y : V) : NNReal :=
  @ite NNReal (G.Adj x y) (Classical.propDecidable _) 1 0
/-- Definitional expansion of `SimpleGraph.unitConductanceInf`. -/
theorem unitConductanceInf_def (G : SimpleGraph V) (x y : V) :
    (unitConductanceInf G) x y = @ite NNReal (G.Adj x y) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
theorem unitConductanceInf_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    (unitConductanceInf G) x y = 1 := by
  classical rw [unitConductanceInf_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

@[simp, grind =]
theorem unitConductanceInf_of_not_adj {G : SimpleGraph V} {x y : V} (h : ¬ G.Adj x y) :
    (unitConductanceInf G) x y = 0 := by
  classical rw [unitConductanceInf_def]; exact ite_eq_right_iff.mpr fun ha ↦ absurd ha h

private lemma support_unitConductanceInf_subset_neighborFinset (G : SimpleGraph V)
    [G.LocallyFinite] (x : V) :
    Function.support ((unitConductanceInf G) x) ⊆ (G.neighborFinset x : Set V) := fun y hy ↦ by
  rw [Finset.mem_coe, G.mem_neighborFinset]
  by_contra hnot; exact hy ((unitConductanceInf_of_not_adj (G := G)) hnot)
/-- On any locally finite simple graph `G`, `G.unitConductanceInf` is a locally finite conductance
network. -/
theorem isLocallyFiniteConductance_unitConductanceInf (G : SimpleGraph V) [G.LocallyFinite] :
    ProbabilityTheory.IsLocallyFiniteConductance (unitConductanceInf G) := by
  rw [ProbabilityTheory.isLocallyFiniteConductance_iff, ProbabilityTheory.isConductanceNetwork_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ (G.neighborFinset x).finite_toSet.subset
    ((support_unitConductanceInf_subset_neighborFinset (G := G)) x)⟩
  by_cases h : G.Adj x y
  · rw [(unitConductanceInf_of_adj (G := G)) h, (unitConductanceInf_of_adj (G := G)) h.symm]
  · rw [unitConductanceInf_of_not_adj h, unitConductanceInf_of_not_adj fun hyx ↦ h hyx.symm]

/-- The conductance support graph of `G.unitConductanceInf` coincides with `G`. -/
@[simp, grind =]
theorem conductanceSupportGraph_unitConductanceInf (G : SimpleGraph V) :
    ProbabilityTheory.conductanceSupportGraph (unitConductanceInf G) = G := by
  ext x y; rw [ProbabilityTheory.conductanceSupportGraph_adj]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_,
    fun hadj ↦ ⟨hadj.ne, Or.inl (by rw [unitConductanceInf_of_adj hadj]; exact zero_lt_one)⟩⟩
  by_contra hnot
  rw [(unitConductanceInf_of_not_adj (G := G)) hnot,
    (unitConductanceInf_of_not_adj (G := G)) fun hyx ↦ hnot hyx.symm] at hpos
  rcases hpos with h | h <;> exact lt_irrefl 0 h

/-- At every vertex `x` of a locally finite graph `G`, the total vertex conductance of
`G.unitConductanceInf` equals `(G.degree x : ℝ)`. -/
@[simp, grind =]
theorem infVertexConductance_unitConductanceInf (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    ProbabilityTheory.infVertexConductance (unitConductanceInf G) x = (G.degree x : ℝ) := by
  rw [ProbabilityTheory.infVertexConductance_eq_sum (unitConductanceInf G) x
    ((support_unitConductanceInf_subset_neighborFinset (G := G)) x)]
  have h1 : ∀ y ∈ G.neighborFinset x, ((unitConductanceInf G) x y : ℝ) = 1 := fun y hy ↦ by
    rw [(unitConductanceInf_of_adj (G := G)) ((G.mem_neighborFinset x y).mp hy), NNReal.coe_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_one]

/-- Every connected locally finite simple graph has a countable vertex type. -/
theorem countable_of_connected_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) : Countable V := by
  obtain ⟨o⟩ := hconn.nonempty
  have huniv : (Set.univ : Set V) = ⋃ n : ℕ, {v : V | G.dist o v ≤ n} := by
    ext v; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨G.dist o v, le_rfl⟩
  exact Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion fun n ↦
    (hconn.finite_dist_le o n).countable)

end UnitConductance

section DiscreteKernelHelpers

variable {V W : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  [MeasurableSpace W] [DiscreteMeasurableSpace W]

/-- Simple random walk Markov kernel of a locally finite graph `G` on a discrete measurable space:
at vertices of positive degree it transitions uniformly to `G.neighborFinset x`, and at isolated
vertices it stays at `x` via `Measure.dirac x`. -/
noncomputable def discreteUnitConductanceKernel (G : SimpleGraph V) [G.LocallyFinite] :
    Kernel V V where
  toFun x :=
    if 0 < G.degree x then
      Measure.sum fun y : V ↦
        ENNReal.ofReal (((unitConductanceInf G) x y : ℝ) / (G.degree x : ℝ)) • Measure.dirac y
    else Measure.dirac x
  measurable' := Measurable.of_discrete

private lemma discreteUnitConductanceKernel_apply (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    discreteUnitConductanceKernel G x =
      if 0 < G.degree x then
        Measure.sum fun y : V ↦
          ENNReal.ofReal (((unitConductanceInf G) x y : ℝ) / (G.degree x : ℝ)) • Measure.dirac y
      else Measure.dirac x := rfl

/-- `SimpleGraph.discreteUnitConductanceKernel G` is a Markov kernel. -/
instance instIsMarkovKernelDiscreteUnitConductanceKernel (G : SimpleGraph V) [G.LocallyFinite] :
    IsMarkovKernel (discreteUnitConductanceKernel G) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [discreteUnitConductanceKernel_apply]
  split_ifs with hdeg
  · have hd_pos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr hdeg
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [tsum_eq_sum (s := G.neighborFinset x) fun y hy ↦ by
      rw [unitConductanceInf_of_not_adj (by rwa [← G.mem_neighborFinset]), NNReal.coe_zero,
        zero_div, ENNReal.ofReal_zero]]
    have hterm : ∀ y ∈ G.neighborFinset x,
        ENNReal.ofReal (((unitConductanceInf G) x y : ℝ) / (G.degree x : ℝ)) =
          ENNReal.ofReal ((G.degree x : ℝ)⁻¹) := fun y hy ↦ by
      rw [unitConductanceInf_of_adj ((G.mem_neighborFinset x y).mp hy), NNReal.coe_one, one_div]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
      Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_inv_cancel₀ hd_pos.ne', ENNReal.ofReal_one]
  · simp

private lemma discreteUnitConductanceKernel_eq_infConductanceKernel [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] [Countable V] :
    discreteUnitConductanceKernel G =
      ProbabilityTheory.infConductanceKernel (unitConductanceInf G) := by
  ext x s hs
  rw [discreteUnitConductanceKernel_apply, ProbabilityTheory.infConductanceKernel_apply,
    (infVertexConductance_unitConductanceInf (G := G)) x]
  have hfin : (Function.support ((unitConductanceInf G) x)).Finite :=
    (isLocallyFiniteConductance_unitConductanceInf (G := G)).finite_support x
  classical
  have hcond : (0 < G.degree x) ↔
      ((Function.support ((unitConductanceInf G) x)).Finite ∧ (0 : ℝ) < G.degree x) :=
    ⟨fun h ↦ ⟨hfin, Nat.cast_pos.mpr h⟩, fun ⟨_, h⟩ ↦ Nat.cast_pos.mp h⟩
  by_cases h1 : 0 < G.degree x
  · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hcond.mpr h1)]

private lemma isRecurrent_discrete_iff_infConductanceKernel [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] [Countable V] :
    (∀ x : V, (discreteUnitConductanceKernel G).IsRecurrent x) ↔
      ∀ x : V, (ProbabilityTheory.infConductanceKernel (unitConductanceInf G)).IsRecurrent x := by
  simp only [ProbabilityTheory.Kernel.isRecurrent_iff,
    discreteUnitConductanceKernel_eq_infConductanceKernel]

private lemma isRecurrent_discrete_iff_effectiveConductanceInf [MeasurableSingletonClass V]
    (G : SimpleGraph V) [Nontrivial V] [G.LocallyFinite] (hconn : G.Connected) :
    (∀ x : V, (discreteUnitConductanceKernel G).IsRecurrent x) ↔
      ∀ a : V, ProbabilityTheory.effectiveConductanceInf (unitConductanceInf G) a = 0 := by
  have : Countable V := countable_of_connected_locallyFinite hconn
  rw [isRecurrent_discrete_iff_infConductanceKernel G]
  exact forall_congr' fun a ↦
    ProbabilityTheory.isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero
      (isLocallyFiniteConductance_unitConductanceInf (G := G))
      (by rwa [(conductanceSupportGraph_unitConductanceInf (G := G))]) a

private lemma discreteUnitConductanceKernel_apply_singleton_of_pos [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite] {x : V} (hdeg : 0 < G.degree x) (y : V) :
    discreteUnitConductanceKernel G x {y} =
      ENNReal.ofReal (((unitConductanceInf G) x y : ℝ) / (G.degree x : ℝ)) := by
  rw [discreteUnitConductanceKernel_apply, ite_eq_left hdeg,
    Measure.sum_apply _ (measurableSet_singleton y),
    tsum_eq_single y fun z hzy ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton y), hzy]]
  simp [Measure.dirac_apply' _ (measurableSet_singleton y)]

private lemma discreteUnitConductanceKernel_pow_succ_singleton [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (n : ℕ) (x y : V) :
    ((discreteUnitConductanceKernel G ^ (n + 1)) x) {y} =
      if 0 < G.degree x then
        ∑ z ∈ G.neighborFinset x,
          ENNReal.ofReal ((G.degree x : ℝ)⁻¹) * ((discreteUnitConductanceKernel G ^ n) z) {y}
      else ((discreteUnitConductanceKernel G ^ n) x) {y} := by
  rw [ProbabilityTheory.Kernel.pow_add (discreteUnitConductanceKernel G) n 1, pow_one,
    ProbabilityTheory.Kernel.comp_apply' _ _ _ (measurableSet_singleton y),
    discreteUnitConductanceKernel_apply]
  split_ifs with hdeg
  · rw [lintegral_sum_measure]
    have hval : ∀ z : V,
        (∫⁻ w, ((discreteUnitConductanceKernel G ^ n) w) {y} ∂
          (ENNReal.ofReal ((unitConductanceInf G x z : ℝ) / (G.degree x : ℝ)) • Measure.dirac z)) =
          ENNReal.ofReal (((unitConductanceInf G) x z : ℝ) / (G.degree x : ℝ)) *
            ((discreteUnitConductanceKernel G ^ n) z) {y} := fun z ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul]
    simp_rw [hval]
    rw [tsum_eq_sum (s := G.neighborFinset x) fun z hz ↦ by
      rw [unitConductanceInf_of_not_adj (by rwa [← G.mem_neighborFinset]), NNReal.coe_zero,
        zero_div, ENNReal.ofReal_zero, zero_mul]]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [unitConductanceInf_of_adj ((G.mem_neighborFinset x z).mp hz), NNReal.coe_one, one_div]
  · rw [lintegral_dirac' _ Measurable.of_discrete]

private lemma discreteUnitConductanceKernel_pow_iso [MeasurableSingletonClass V]
    [MeasurableSingletonClass W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (n : ℕ) (x y : V) :
    ((discreteUnitConductanceKernel H ^ n) (e x)) {e y} =
      ((discreteUnitConductanceKernel G ^ n) x) {y} := by
  induction n generalizing x y with
  | zero =>
    change (ProbabilityTheory.Kernel.id (e x)) {e y} = (ProbabilityTheory.Kernel.id x) {y}
    rw [ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hex : e x ≠ e y := fun h ↦ hxy (e.injective h)
      simp [hxy, hex]
  | succ n ih =>
    rw [discreteUnitConductanceKernel_pow_succ_singleton H n (e x) (e y),
      discreteUnitConductanceKernel_pow_succ_singleton G n x y, e.degree_eq x]
    split_ifs with hdeg
    · refine Finset.sum_bij (fun z _ ↦ e.symm z) ?_ ?_ ?_ ?_
      · intro z hz
        rw [G.mem_neighborFinset]
        have hadj := e.symm.map_rel_iff.mpr ((H.mem_neighborFinset (e x) z).mp hz)
        rwa [e.symm_apply_apply] at hadj
      · intro z₁ _ z₂ _ h; exact e.symm.injective h
      · intro z hz
        refine ⟨e z, (H.mem_neighborFinset _ _).mpr
          (e.map_rel_iff.mpr ((G.mem_neighborFinset x z).mp hz)), e.symm_apply_apply z⟩
      · intro z _; rw [← ih (e.symm z) y, e.apply_symm_apply]
    · exact ih x y

private lemma isRecurrent_discrete_iff_iso [MeasurableSingletonClass V]
    [MeasurableSingletonClass W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    (∀ x : V, (discreteUnitConductanceKernel G).IsRecurrent x) ↔
      (∀ w : W, (discreteUnitConductanceKernel H).IsRecurrent w) := by
  simp_rw [ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top]
  refine ⟨fun hG w ↦ ?_, fun hH x ↦ ?_⟩
  · simpa [e.apply_symm_apply] using
      (tsum_congr fun n ↦ discreteUnitConductanceKernel_pow_iso e n (e.symm w) (e.symm w)).trans
        (hG (e.symm w))
  · exact (tsum_congr fun n ↦ (discreteUnitConductanceKernel_pow_iso e n x x).symm).trans
      (hH (e x))

private lemma isIrreducible_count_discreteUnitConductanceKernel [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite] [Nontrivial V] (hconn : G.Connected) :
    ProbabilityTheory.Kernel.IsIrreducible Measure.count (discreteUnitConductanceKernel G) := by
  have hdeg : ∀ z : V, 0 < G.degree z := fun z ↦ hconn.preconnected.degree_pos_of_nontrivial z
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  obtain ⟨p⟩ := hconn x y
  induction p with
  | nil => exact ProbabilityTheory.Kernel.Reaches.refl _
  | @cons u v w hadj q ih =>
    have hpos : 0 < discreteUnitConductanceKernel G u {v} := by
      rw [discreteUnitConductanceKernel_apply_singleton_of_pos (hdeg u) v,
        (unitConductanceInf_of_adj (G := G)) hadj, NNReal.coe_one]
      exact ENNReal.ofReal_pos.mpr (div_pos one_pos (Nat.cast_pos.mpr (hdeg u)))
    exact (ProbabilityTheory.Kernel.reaches_of_pos hpos).trans ih

private lemma eq_const_of_isRecurrent_discrete [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite] [Nontrivial V] (hconn : G.Connected)
    (hrec : ∀ x : V, (discreteUnitConductanceKernel G).IsRecurrent x) {h : V → ℝ}
    (hharm : G.IsHarmonic h) (hbdd : ∃ c : ℝ, ∀ x : V, c ≤ h x) (x y : V) :
    h x = h y := by
  have hirr := isIrreducible_count_discreteUnitConductanceKernel hconn
  have hdeg : ∀ z : V, 0 < G.degree z := fun z ↦ hconn.preconnected.degree_pos_of_nontrivial z
  have htoReal : ∀ z w : V,
      (discreteUnitConductanceKernel G z {w}).toReal =
        ((unitConductanceInf G) z w : ℝ) / (G.degree z : ℝ) := fun z w ↦ by
    rw [discreteUnitConductanceKernel_apply_singleton_of_pos (hdeg z) w,
      ENNReal.toReal_ofReal (div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _))]
  have hv_sum : ∀ z : V,
      Summable fun w : V ↦ (discreteUnitConductanceKernel G z {w}).toReal * h w :=
    fun z ↦ summable_of_ne_finset_zero (s := G.neighborFinset z) fun w hw ↦ by
      rw [htoReal z w, (unitConductanceInf_of_not_adj (G := G)) (by rwa [← G.mem_neighborFinset]),
        NNReal.coe_zero, zero_div, zero_mul]
  have hsup : ∀ z : V, (∑' w : V, (discreteUnitConductanceKernel G z {w}).toReal * h w) ≤ h z :=
    fun z ↦ by
      rw [tsum_eq_sum (s := G.neighborFinset z) fun w hw ↦ by
        rw [htoReal z w, (unitConductanceInf_of_not_adj (G := G)) (by rwa [← G.mem_neighborFinset]),
          NNReal.coe_zero, zero_div, zero_mul]]
      have hterm : ∀ w ∈ G.neighborFinset z,
          (discreteUnitConductanceKernel G z {w}).toReal * h w =
            (G.degree z : ℝ)⁻¹ * h w := fun w hw ↦ by
        rw [htoReal z w, (unitConductanceInf_of_adj (G := G)) ((G.mem_neighborFinset z w).mp hw),
          NNReal.coe_one, one_div]
      have hd_ne : (G.degree z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg z).ne'
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hharm z, inv_mul_cancel_left₀ hd_ne]
  exact ProbabilityTheory.Kernel.eq_const_of_superharmonic_real_of_bddBelow (hrec x) hbdd
    hv_sum hsup x y

private lemma not_isRecurrent_discrete_of_isTransientChain [MeasurableSingletonClass V]
    [Countable V] {G : SimpleGraph V} [G.LocallyFinite] (hdeg : ∀ v : V, 0 < G.degree v)
    (htr : ProbabilityTheory.Kernel.IsTransientChain G.srwMatrix) (x₀ : V) :
    ¬ ∀ x : V, (discreteUnitConductanceKernel G).IsRecurrent x := by
  intro hrec
  have hP : ProbabilityTheory.Kernel.IsStochasticMatrix G.srwMatrix :=
    G.isStochasticMatrix_srwMatrix hdeg
  have hpow : ∀ (n : ℕ) (x y : V), ((discreteUnitConductanceKernel G ^ n) x) {y} =
      ENNReal.ofReal (ProbabilityTheory.Kernel.matrixPow G.srwMatrix n x y) := by
    intro n; induction n with
    | zero =>
      intro x y
      change (ProbabilityTheory.Kernel.id x) {y} = _
      rw [ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)]
      by_cases hxy : x = y
      · subst hxy; simp [ProbabilityTheory.Kernel.matrixPow_zero_self]
      · simp [hxy, ProbabilityTheory.Kernel.matrixPow_zero_of_ne _ hxy]
    | succ n ih =>
      intro x y
      rw [discreteUnitConductanceKernel_pow_succ_singleton G n x y, ite_eq_left (hdeg x),
        ProbabilityTheory.Kernel.matrixPow_succ_left hP n x y,
        G.tsum_srwMatrix_mul (fun z ↦ ProbabilityTheory.Kernel.matrixPow G.srwMatrix n z y) x,
        Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg (by positivity)
          (ProbabilityTheory.Kernel.matrixPow_nonneg G.srwMatrix n z y)]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [ih z y, ENNReal.ofReal_mul (by positivity)]
  have htop := (ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top).mp (hrec x₀)
  have hgreen : (∑' n : ℕ, ((discreteUnitConductanceKernel G ^ n) x₀) {x₀}) =
      ProbabilityTheory.Kernel.greenFunENNReal G.srwMatrix x₀ x₀ := by
    rw [ProbabilityTheory.Kernel.greenFunENNReal_def]
    exact tsum_congr fun n ↦ by
      rw [hpow n x₀ x₀, ProbabilityTheory.Kernel.ofReal_matrixPow hP n x₀ x₀]
  exact (htr x₀).ne (hgreen ▸ htop)

end DiscreteKernelHelpers

section RecurrenceAPI

variable {V W : Type*}

/-- Simple random walk Markov kernel of a locally finite graph `G` on `(V, ⊤)`. -/
noncomputable def unitConductanceKernel (G : SimpleGraph V) [G.LocallyFinite] :
    @ProbabilityTheory.Kernel V V ⊤ ⊤ :=
  @discreteUnitConductanceKernel V ⊤ (@DiscreteMeasurableSpace.mk V ⊤ fun _ ↦ trivial) G _

/-- `SimpleGraph.unitConductanceKernel G` is unconditionally a Markov kernel on `(V, ⊤)`. -/
instance instIsMarkovKernelUnitConductanceKernel (G : SimpleGraph V) [G.LocallyFinite] :
    @ProbabilityTheory.IsMarkovKernel V V ⊤ ⊤ (unitConductanceKernel G) :=
  @instIsMarkovKernelDiscreteUnitConductanceKernel V ⊤
    (@DiscreteMeasurableSpace.mk V ⊤ fun _ ↦ trivial) G _

/-- On a countable vertex type, `G.unitConductanceKernel` coincides with
`ProbabilityTheory.infConductanceKernel G.unitConductanceInf` on `(V, ⊤)`. -/
theorem unitConductanceKernel_eq_infConductanceKernel (G : SimpleGraph V) [G.LocallyFinite]
    [Countable V] :
    (unitConductanceKernel G) =
      @ProbabilityTheory.infConductanceKernel V ‹_› ⊤
        (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) (unitConductanceInf G) :=
  @discreteUnitConductanceKernel_eq_infConductanceKernel V ⊤
    (@DiscreteMeasurableSpace.mk V ⊤ fun _ ↦ trivial)
    (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G _ ‹_›

/-- A locally finite simple graph `G` is **recurrent** if every vertex `x : V` is recurrent for the
simple random walk kernel `G.unitConductanceKernel` on `(V, ⊤)`. -/
def IsRecurrent (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∀ x : V, @ProbabilityTheory.Kernel.IsRecurrent V ⊤ (unitConductanceKernel G)
    (instIsMarkovKernelUnitConductanceKernel G) x

/-- Definitional expansion of `SimpleGraph.IsRecurrent`. -/
theorem isRecurrent_def (G : SimpleGraph V) [G.LocallyFinite] :
    (IsRecurrent G) = ∀ x : V, @ProbabilityTheory.Kernel.IsRecurrent V ⊤ (unitConductanceKernel G)
      (instIsMarkovKernelUnitConductanceKernel G) x := rfl

@[simp, grind =]
theorem isRecurrent_iff {G : SimpleGraph V} [G.LocallyFinite] :
    (IsRecurrent G) ↔ ∀ x : V, @ProbabilityTheory.Kernel.IsRecurrent V ⊤ (unitConductanceKernel G)
      (instIsMarkovKernelUnitConductanceKernel G) x := Iff.rfl

/-- On a countable vertex type, `G.IsRecurrent` holds if and only if every vertex is recurrent for
`ProbabilityTheory.infConductanceKernel G.unitConductanceInf` on `(V, ⊤)`. -/
theorem isRecurrent_iff_infConductanceKernel {G : SimpleGraph V} [G.LocallyFinite] [Countable V] :
    (IsRecurrent G) ↔ ∀ x : V, @ProbabilityTheory.Kernel.IsRecurrent V ⊤
      (@ProbabilityTheory.infConductanceKernel V ‹_› ⊤
        (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) (unitConductanceInf G))
      (@ProbabilityTheory.instIsMarkovKernelInfConductanceKernel V ‹_› ⊤
        (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) (unitConductanceInf G)) x :=
  @isRecurrent_discrete_iff_infConductanceKernel V ⊤
    (@DiscreteMeasurableSpace.mk V ⊤ fun _ ↦ trivial)
    (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G _ ‹_›

/-- Graph isomorphism invariance of `SimpleGraph.IsRecurrent`. -/
theorem Iso.isRecurrent_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    (IsRecurrent G) ↔ (IsRecurrent H) :=
  @isRecurrent_discrete_iff_iso V W ⊤ (@DiscreteMeasurableSpace.mk V ⊤ fun _ ↦ trivial)
    ⊤ (@DiscreteMeasurableSpace.mk W ⊤ fun _ ↦ trivial)
    (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial)
    (@MeasurableSingletonClass.mk W ⊤ fun _ ↦ trivial) G H _ _ e

/-- **Nash–Williams recurrence characterization for simple graphs.** On a nontrivial connected
locally finite simple graph `G`, simple random walk is recurrent (`G.IsRecurrent`) if and only if
the effective conductance to infinity vanishes at every vertex `a : V`. -/
theorem isRecurrent_iff_effectiveConductanceInf_eq_zero {G : SimpleGraph V}
    [Nontrivial V] [G.LocallyFinite] (hconn : G.Connected) :
    (IsRecurrent G) ↔
      ∀ a : V, ProbabilityTheory.effectiveConductanceInf (unitConductanceInf G) a = 0 :=
  @isRecurrent_discrete_iff_effectiveConductanceInf V ⊤
    (@DiscreteMeasurableSpace.mk V ⊤ fun _ ↦ trivial)
    (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G ‹_› _ hconn

private lemma isRecurrent_iff_discrete (m : MeasurableSpace V) (hd : @DiscreteMeasurableSpace V m)
    (G : SimpleGraph V) [G.LocallyFinite] :
    (IsRecurrent G) ↔ ∀ x : V, @ProbabilityTheory.Kernel.IsRecurrent V m
      (@discreteUnitConductanceKernel V m hd G _)
      (@instIsMarkovKernelDiscreteUnitConductanceKernel V m hd G _) x := by
  have hm : m = ⊤ :=
    MeasurableSpace.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ hd.forall_measurableSet s⟩
  subst hm
  rfl

/-- Negative `[Nontrivial]` recurrence witness: the 3-dimensional integer lattice graph
`SimpleGraph.latticeGraph 3` is not recurrent. -/
theorem not_isRecurrent_latticeGraph_three : ¬ (IsRecurrent (latticeGraph 3)) := by
  rw [isRecurrent_iff_discrete inferInstance inferInstance (latticeGraph 3)]
  exact not_isRecurrent_discrete_of_isTransientChain
    (fun v ↦ by rw [degree_latticeGraph]; omega) isTransientChain_srwMatrix_latticeGraph_three 0

end RecurrenceAPI

/-! ### 2. Bounded-Below Harmonic Liouville Theorem on Recurrent Graphs -/

section HarmonicLiouville

variable {V : Type*}

/-- **Bounded-below harmonic Liouville theorem on recurrent graphs** (Woess, Theorem 1.16).
Every harmonic function bounded below on a connected locally finite recurrent simple graph is
constant. -/
theorem eq_const_of_isRecurrent_of_isHarmonic_of_bddBelow {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hrec : (IsRecurrent G)) {h : V → ℝ} (hharm : G.IsHarmonic h)
    (hbdd : ∃ c : ℝ, ∀ x : V, c ≤ h x) (x y : V) :
    h x = h y := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact Subsingleton.elim x y ▸ rfl
  · exact @eq_const_of_isRecurrent_discrete V ⊤
      (@DiscreteMeasurableSpace.mk V ⊤ fun _ ↦ trivial)
      (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G _ hnt hconn hrec h hharm hbdd x y

/-- Every nonnegative harmonic function on a connected locally finite recurrent simple graph is
constant. -/
theorem eq_const_of_isRecurrent_of_isHarmonic_of_nonneg {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hrec : (IsRecurrent G)) {h : V → ℝ} (hharm : G.IsHarmonic h)
    (hnn : ∀ x : V, 0 ≤ h x) (x y : V) :
    h x = h y :=
  eq_const_of_isRecurrent_of_isHarmonic_of_bddBelow hconn hrec hharm ⟨0, hnn⟩ x y

/-- Every non-constant harmonic function on a connected locally finite recurrent simple graph is
unbounded both above and below (`2-ended.tex:286`). -/
theorem unbounded_above_and_below_of_isRecurrent_of_isHarmonic_of_nonconst {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hrec : (IsRecurrent G)) {h : V → ℝ}
    (hharm : G.IsHarmonic h) (hnc : ∃ x y : V, h x ≠ h y) (M : ℝ) :
    (∃ u : V, M < h u) ∧ (∃ v : V, h v < -M) := by
  obtain ⟨x₀, y₀, hxy₀⟩ := hnc
  refine ⟨by by_contra hle; push Not at hle
             have heq := eq_const_of_isRecurrent_of_isHarmonic_of_bddBelow hconn hrec
               (isHarmonic_smul (-1 : ℝ) hharm)
               ⟨-M, fun u ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linarith [hle u]⟩ x₀ y₀
             simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_inj] at heq
             exact hxy₀ heq,
    by by_contra hge; push Not at hge
       exact hxy₀ (eq_const_of_isRecurrent_of_isHarmonic_of_bddBelow hconn hrec hharm
         ⟨-M, hge⟩ x₀ y₀)⟩
end HarmonicLiouville

/-! ### 3. Bounded-Degree Graphs Quasi-Isometric to `ℝ` are Recurrent -/

section BoundedDegreeQIReal

variable {V : Type*}

private lemma ncard_ball_le_pow_of_degree_le {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D) (z : V) :
    ∀ r : ℕ, {x : V | G.dist z x ≤ r}.ncard ≤ (D + 1) ^ r
  | 0 => by
    have hsub : {x : V | G.dist z x ≤ 0} ⊆ {z} := fun x hx ↦ by
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist z x
      exact (Walk.eq_of_length_eq_zero (hp.trans (Nat.le_zero.mp hx))).symm
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton z)
  | r + 1 => by
    classical
    let Br : Finset V := (hconn.finite_dist_le z r).toFinset
    let T : Finset V := Br.biUnion fun y ↦ insert y (G.neighborFinset y)
    have hsub : {x : V | G.dist z x ≤ r + 1} ⊆ (T : Set V) := by
      intro x hx
      have hx_le : G.dist z x ≤ r + 1 := hx
      rw [Finset.mem_coe]
      by_cases hle : G.dist z x ≤ r
      · exact Finset.mem_biUnion.mpr ⟨x, (hconn.finite_dist_le z r).mem_toFinset.mpr hle,
          Finset.mem_insert_self x _⟩
      · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist z x
        have hnil : ¬ p.reverse.Nil := by
          rw [Walk.not_nil_iff_lt_length, Walk.length_reverse]; omega
        let y : V := p.reverse.snd
        have hadj : G.Adj y x := (p.reverse.adj_snd hnil).symm
        let q : G.Walk z y := p.reverse.tail.reverse
        have hzy : G.dist z y ≤ r := by
          have ht := p.reverse.length_tail_add_one hnil
          rw [Walk.length_reverse] at ht
          have hq_len : q.length = p.reverse.tail.length := Walk.length_reverse _
          exact (G.dist_le q).trans (by omega)
        exact Finset.mem_biUnion.mpr ⟨y, (hconn.finite_dist_le z r).mem_toFinset.mpr hzy,
          Finset.mem_insert_of_mem ((G.mem_neighborFinset y x).mpr hadj)⟩
    have hcard_T : T.card ≤ Br.card * (D + 1) :=
      Finset.card_biUnion_le_card_mul Br (fun y ↦ insert y (G.neighborFinset y)) (D + 1)
        fun y _ ↦ (Finset.card_insert_le y (G.neighborFinset y)).trans
          (by have := hD y; rw [G.card_neighborFinset_eq_degree]; omega)
    have hBr : Br.card ≤ (D + 1) ^ r := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact ncard_ball_le_pow_of_degree_le hconn hD z r
    calc {x : V | G.dist z x ≤ r + 1}.ncard
        ≤ (T : Set V).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ Br.card * (D + 1) := hcard_T
      _ ≤ (D + 1) ^ r * (D + 1) := Nat.mul_le_mul_right (D + 1) hBr
      _ = (D + 1) ^ (r + 1) := (pow_succ (D + 1) r).symm

private lemma linear_ball_growth_of_bddDegree_of_qi_real {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D) {L C : ℝ}
    {q : G.WithGraphDist → ℝ} (hq : Metric.IsQuasiIsometry L C q) (a : V) :
    ∃ K : ℕ, ∀ r : ℕ, {x : V | G.dist a x ≤ r}.ncard ≤ K * (r + 1) := by
  classical
  have hconn : G.Connected := Fact.out
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hq.1.one_le
  let R₀ : ℕ := ⌈L * (1 + C)⌉₊
  let F₀ : ℕ := (D + 1) ^ R₀
  let A₀ : ℕ := 2 * ⌈L⌉₊ + 2 * ⌈C⌉₊ + 1
  refine ⟨A₀ * F₀, fun r ↦ ?_⟩
  let Br : Finset V := (hconn.finite_dist_le a r).toFinset
  let M : ℕ := ⌈L⌉₊ * r + ⌈C⌉₊
  let φ : V → ℤ := fun x ↦ ⌊q (.ofVert x) - q (.ofVert a)⌋
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcov : Br ⊆ I.biUnion (fun k ↦ Br.filter fun x ↦ φ x = k) := by
    intro x hx
    have hdist_r : G.dist a x ≤ r := (hconn.finite_dist_le a r).mem_toFinset.mp hx
    have hhi := hq.1.dist_le (.ofVert x) (.ofVert a)
    rw [dist_withGraphDist, SimpleGraph.realDist_comm, SimpleGraph.realDist_def, Real.dist_eq]
      at hhi
    have hM_bound : |q (.ofVert x) - q (.ofVert a)| ≤ (M : ℝ) := by
      calc |q (.ofVert x) - q (.ofVert a)|
          ≤ L * (G.dist a x : ℝ) + C := hhi
        _ ≤ (⌈L⌉₊ : ℝ) * (r : ℝ) + (⌈C⌉₊ : ℝ) :=
            add_le_add (mul_le_mul (Nat.le_ceil L) (Nat.cast_le.mpr hdist_r) (Nat.cast_nonneg _)
              (Nat.cast_nonneg _)) (Nat.le_ceil C)
        _ = (M : ℝ) := by push_cast [M]; ring
    have hlo_q : (Int.cast (-(M : ℤ)) : ℝ) ≤ q (.ofVert x) - q (.ofVert a) := by
      rw [Int.cast_neg, Int.cast_natCast]; exact (abs_le.mp hM_bound).1
    have hhi_q : q (.ofVert x) - q (.ofVert a) < (Int.cast ((M : ℤ) + 1) : ℝ) := by
      push_cast; linarith [(abs_le.mp hM_bound).2]
    have hkI : φ x ∈ I := Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hlo_q,
      Int.lt_add_one_iff.mp ((Int.floor_lt).mpr hhi_q)⟩
    exact Finset.mem_biUnion.mpr ⟨φ x, hkI, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hfib : ∀ k ∈ I, (Br.filter fun x ↦ φ x = k).card ≤ F₀ := fun k _ ↦ by
    by_cases hne : (Br.filter fun x ↦ φ x = k).Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hu_k : φ u = k := (Finset.mem_filter.mp hu).2
      have hsub : ((Br.filter fun x ↦ φ x = k) : Set V) ⊆ {v : V | G.dist u v ≤ R₀} := by
        intro v hv
        have hv_k : φ v = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        have hu1 : (k : ℝ) ≤ q (.ofVert u) - q (.ofVert a) := hu_k ▸ Int.floor_le _
        have hu2 : q (.ofVert u) - q (.ofVert a) < (k : ℝ) + 1 := hu_k ▸ Int.lt_floor_add_one _
        have hv1 : (k : ℝ) ≤ q (.ofVert v) - q (.ofVert a) := hv_k ▸ Int.floor_le _
        have hv2 : q (.ofVert v) - q (.ofVert a) < (k : ℝ) + 1 := hv_k ▸ Int.lt_floor_add_one _
        have hdiff : Dist.dist (q (.ofVert u)) (q (.ofVert v)) ≤ 1 := by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith
        have hlo := (hq.1.le_dist (.ofVert u) (.ofVert v)).trans hdiff
        rw [dist_withGraphDist, SimpleGraph.realDist_def] at hlo
        have hmul : L * (L⁻¹ * (G.dist u v : ℝ)) ≤ L * (1 + C) :=
          mul_le_mul_of_nonneg_left (by linarith) hLpos.le
        rw [mul_inv_cancel_left₀ hLpos.ne'] at hmul
        exact Nat.cast_le.mp (hmul.trans (Nat.le_ceil _))
      calc (Br.filter fun x ↦ φ x = k).card
          = ((Br.filter fun x ↦ φ x = k) : Set V).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ {v : V | G.dist u v ≤ R₀}.ncard :=
            Set.ncard_le_ncard hsub (hconn.finite_dist_le u R₀)
        _ ≤ F₀ := ncard_ball_le_pow_of_degree_le hconn hD u R₀
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hI_card : I.card ≤ A₀ * (r + 1) := by
    have hc : I.card = 2 * M + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
    rw [hc]; dsimp only [A₀, M]; nlinarith
  have hBr_card : Br.card ≤ A₀ * F₀ * (r + 1) := by
    calc Br.card
        ≤ (I.biUnion fun k ↦ Br.filter fun x ↦ φ x = k).card := Finset.card_le_card hcov
      _ ≤ I.card * F₀ := Finset.card_biUnion_le_card_mul I _ F₀ hfib
      _ ≤ (A₀ * (r + 1)) * F₀ := Nat.mul_le_mul_right F₀ hI_card
      _ = A₀ * F₀ * (r + 1) := by ring
  simpa [Br, ← Set.ncard_coe_finset] using hBr_card

/-- Every connected locally finite bounded-degree graph whose edge-path metric space is
quasi-isometric to `ℝ` is recurrent (`2-ended.tex:76`). -/
theorem isRecurrent_of_bddDegree_of_isQuasiIsometric_real {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hbdd : ∃ D : ℕ, ∀ v : V, G.degree v ≤ D)
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ) :
    (IsRecurrent G) := by
  classical
  have hconn : G.Connected := Fact.out
  obtain ⟨D, hD⟩ := hbdd
  obtain ⟨L, C, q, hq⟩ := hqi
  have hnt : Nontrivial V := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hbdG : BoundedSpace G.WithGraphDist := Metric.boundedSpace_iff.mpr ⟨0, fun x y ↦ by
      rw [WithGraphDist.ext (Subsingleton.elim x.toVert y.toVert), _root_.dist_self]⟩
    obtain ⟨B, hB⟩ := Metric.boundedSpace_iff.mp (hq.boundedSpace_iff.mp hbdG)
    have hpos : 0 < |B| + 1 := by positivity
    have hd := hB (|B| + 1) 0
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hd
    linarith [le_abs_self B]
  rw [(isRecurrent_iff_effectiveConductanceInf_eq_zero (G := G)) hconn]
  intro a
  obtain ⟨K, hK⟩ := linear_ball_growth_of_bddDegree_of_qi_real hD hq a
  let f : ℕ → V → ℝ := fun n x ↦ max 0 (1 - (G.dist a x : ℝ) / (n + 1 : ℝ))
  have hfa : ∀ n : ℕ, f n a = 1 := fun n ↦ by simp [f]
  have hsupp_ball : ∀ n : ℕ, Function.support (f n) ⊆ {x : V | G.dist a x ≤ n} := by
    intro n x hx
    simp only [Function.mem_support, f, ne_eq] at hx
    by_contra hgt
    simp only [Set.mem_ofPred_eq, not_le] at hgt
    have hge : (n + 1 : ℝ) ≤ (G.dist a x : ℝ) := by exact_mod_cast hgt
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    exact hx (max_eq_left (by rw [sub_nonpos, le_div_iff₀ hpos, one_mul]; exact hge))
  have hfin : ∀ n : ℕ, (Function.support (f n)).Finite := fun n ↦
    (hconn.finite_dist_le a n).subset (hsupp_ball n)
  have henergy_le : ∀ n : ℕ,
      ProbabilityTheory.infNetworkEnergy (unitConductanceInf G) (f n) ≤
        (K * D : ℝ) * (1 / (n + 1 : ℝ)) := fun n ↦ by
    let S : Finset V := (hconn.finite_dist_le a (n + 1)).toFinset
    have hS_supp : Function.support (f n) ⊆ (S : Set V) := fun x hx ↦
      Finset.mem_coe.mpr ((hconn.finite_dist_le a (n + 1)).mem_toFinset.mpr
        ((hsupp_ball n hx).trans (Nat.le_succ n)))
    have hS_nb : ∀ x ∈ Function.support (f n),
        Function.support ((unitConductanceInf G) x) ⊆ (S : Set V) := fun x hx y hy ↦ by
      have hdx : G.dist a x ≤ n := hsupp_ball n hx
      have hadj : G.Adj x y :=
        (G.mem_neighborFinset x y).mp (support_unitConductanceInf_subset_neighborFinset G x hy)
      have hdy : G.dist a y ≤ n + 1 := by
        have htri := hconn.dist_triangle (u := a) (v := x) (w := y)
        rw [dist_eq_one_iff_adj.mpr hadj] at htri; omega
      exact Finset.mem_coe.mpr ((hconn.finite_dist_le a (n + 1)).mem_toFinset.mpr hdy)
    rw [ProbabilityTheory.infNetworkEnergy_eq_half_sum_of_support_subset
      (isLocallyFiniteConductance_unitConductanceInf (G := G)) hS_supp hS_nb]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hrow : ∀ x ∈ S,
        ∑ y ∈ S, ((unitConductanceInf G) x y : ℝ) * (f n x - f n y) ^ 2 ≤
          (D : ℝ) * (1 / (n + 1 : ℝ)) ^ 2 := fun x _ ↦ by
      have hterm : ∀ y ∈ S,
          ((unitConductanceInf G) x y : ℝ) * (f n x - f n y) ^ 2 ≤
            (if y ∈ G.neighborFinset x then (1 : ℝ) else 0) * (1 / (n + 1 : ℝ)) ^ 2 :=
        fun y _ ↦ by
          by_cases hadj : G.Adj x y
          · rw [(unitConductanceInf_of_adj (G := G)) hadj, NNReal.coe_one, one_mul,
              ite_eq_left ((G.mem_neighborFinset x y).mpr hadj), one_mul]
            have htri1 := hconn.dist_triangle (u := a) (v := x) (w := y)
            have htri2 := hconn.dist_triangle (u := a) (v := y) (w := x)
            rw [dist_eq_one_iff_adj.mpr hadj] at htri1
            rw [dist_eq_one_iff_adj.mpr hadj.symm] at htri2
            have h1R : (G.dist a y : ℝ) ≤ (G.dist a x : ℝ) + 1 := by exact_mod_cast htri1
            have h2R : (G.dist a x : ℝ) ≤ (G.dist a y : ℝ) + 1 := by exact_mod_cast htri2
            have habs_dist : |(G.dist a y : ℝ) - (G.dist a x : ℝ)| ≤ 1 :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            have hlip : |f n x - f n y| ≤ 1 / (n + 1 : ℝ) := by
              dsimp only [f]
              have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v ↦
                abs_le.mpr ⟨by cases le_total 0 u <;> cases le_total 0 v <;>
                    simp only [max_eq_left, max_eq_right, *] <;>
                    linarith [le_abs_self (u - v), neg_le_abs (u - v)],
                  by cases le_total 0 u <;> cases le_total 0 v <;>
                    simp only [max_eq_left, max_eq_right, *] <;>
                    linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
              refine (hmax _ _).trans ?_
              rw [show (1 - (G.dist a x : ℝ) / (n + 1 : ℝ)) -
                    (1 - (G.dist a y : ℝ) / (n + 1 : ℝ)) =
                  ((G.dist a y : ℝ) - (G.dist a x : ℝ)) / (n + 1 : ℝ) by ring,
                abs_div, abs_of_pos hpos]
              exact div_le_div_of_nonneg_right habs_dist hpos.le
            exact sq_le_sq.mpr (by rw [abs_of_pos (div_pos one_pos hpos)]; exact hlip)
          · rw [(unitConductanceInf_of_not_adj (G := G)) hadj, NNReal.coe_zero, zero_mul,
              ite_eq_right (fun h ↦ hadj ((G.mem_neighborFinset x y).mp h)), zero_mul]
      have hcnt : (∑ y ∈ S, if y ∈ G.neighborFinset x then (1 : ℝ) else 0) ≤ (D : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_one]
        exact Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_right).trans
          (G.card_neighborFinset_eq_degree x ▸ hD x))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hcnt (sq_nonneg _)
    have hS_card : (S.card : ℝ) ≤ 2 * (K : ℝ) * (n + 1 : ℝ) := by
      have h1 : S.card ≤ K * (n + 2) := by simpa [S, ← Set.ncard_coe_finset] using hK (n + 1)
      exact_mod_cast h1.trans (by nlinarith : K * (n + 2) ≤ 2 * K * (n + 1))
    calc (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, ((unitConductanceInf G) x y : ℝ) * (f n x - f n y) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ _x ∈ S, (D : ℝ) * (1 / (n + 1 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (by positivity)
      _ = (1 / 2 : ℝ) * ((S.card : ℝ) * ((D : ℝ) * (1 / (n + 1 : ℝ)) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / 2 : ℝ) * ((2 * (K : ℝ) * (n + 1 : ℝ)) * ((D : ℝ) * (1 / (n + 1 : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS_card (by positivity)) (by positivity)
      _ = (K * D : ℝ) * (1 / (n + 1 : ℝ)) := by field_simp [hpos.ne']
  have ht := (tendsto_const_nhds (x := (K * D : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at ht
  exact ProbabilityTheory.effectiveConductanceInf_eq_zero_of_tendsto (unitConductanceInf G) hfa hfin
    (squeeze_zero (fun n ↦ ProbabilityTheory.infNetworkEnergy_nonneg _ _) henergy_le ht)

end BoundedDegreeQIReal

/-! ### 4. Structure Theorem and Recurrence for Two-Ended Symmetric Graphs -/

section TwoEndedStructure

variable {V : Type*}

/-- Every locally finite quasi-transitive simple graph has uniformly bounded vertex degrees. -/
theorem exists_degree_le_of_isQuasiTransitive {G : SimpleGraph V} [G.LocallyFinite]
    (hqt : G.IsQuasiTransitive) : ∃ D : ℕ, ∀ v : V, G.degree v ≤ D := by
  classical
  have hfin : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let fQ : Fintype (MulAction.orbitRel.Quotient (G ≃g G) V) := Fintype.ofFinite _
  refine ⟨fQ.elems.sup fun q ↦ G.degree q.out, fun v ↦ ?_⟩
  let q : MulAction.orbitRel.Quotient (G ≃g G) V := Quotient.mk _ v
  obtain ⟨φ, hφ⟩ := Quotient.exact (Quotient.out_eq q)
  change φ v = q.out at hφ
  have hdeg : G.degree v = G.degree q.out := by rw [← hφ]; exact (φ.degree_eq v).symm
  exact hdeg ▸ Finset.le_sup (f := fun r ↦ G.degree r.out) (fQ.complete q)

/-- Every connected edge-transitive simple graph on a nontrivial vertex type is quasi-transitive
(with at most two automorphism orbits on vertices). -/
theorem IsEdgeTransitive.isQuasiTransitive_of_connected {G : SimpleGraph V} [Nontrivial V]
    (hconn : G.Connected) (het : G.IsEdgeTransitive) : G.IsQuasiTransitive := by
  obtain ⟨u₀, v₁, huv₁⟩ := exists_pair_ne V
  obtain ⟨w₀⟩ := hconn u₀ v₁
  cases w₀ with
  | nil => exact absurd rfl huv₁
  | @cons _ w₀ _ hadj₀ _ =>
    let f : Bool → MulAction.orbitRel.Quotient (G ≃g G) V :=
      fun b ↦ Quotient.mk _ (if b then u₀ else w₀)
    refine Finite.of_surjective f (Quotient.ind fun x ↦ ?_)
    obtain ⟨y, hyx⟩ := exists_ne x
    obtain ⟨wx⟩ := hconn x y
    cases wx with
    | nil => exact absurd rfl hyx.symm
    | @cons _ z _ hadjx _ =>
      obtain ⟨σ, hσ⟩ := het hadj₀ hadjx
      rcases Sym2.eq_iff.mp hσ with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact ⟨true, Quotient.sound ⟨σ⁻¹, by change σ.symm x = u₀; rw [← h1, σ.symm_apply_apply]⟩⟩
      · exact ⟨false, Quotient.sound ⟨σ⁻¹, by change σ.symm x = w₀; rw [← h2, σ.symm_apply_apply]⟩⟩

private def finsetPreimageIso {G : SimpleGraph V} (φ : G ≃g G) (K : Finset V) : Finset V :=
  K.map φ.symm.toEquiv.toEmbedding

private lemma mem_finsetPreimageIso {G : SimpleGraph V} (φ : G ≃g G) (K : Finset V) (v : V) :
    v ∈ finsetPreimageIso φ K ↔ φ v ∈ K := by
  simp only [finsetPreimageIso, Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨?_, fun h ↦ ⟨φ v, h, φ.symm_apply_apply v⟩⟩
  rintro ⟨a, ha, rfl⟩
  change φ (φ.symm a) ∈ K
  rwa [φ.apply_symm_apply]

private noncomputable def isoPushComponentCompl {G : SimpleGraph V} (φ : G ≃g G) (K : Finset V)
    (C : G.ComponentCompl ((finsetPreimageIso φ K : Finset V) : Set V)) :
    G.ComponentCompl (K : Set V) :=
  G.componentComplMk (v := φ C.nonempty.some) fun hmem ↦
    C.notMem_of_mem C.nonempty.choose_spec
      (Finset.mem_coe.mpr ((mem_finsetPreimageIso φ K _).mpr hmem))

private lemma isoPushComponentCompl_supp {G : SimpleGraph V} (φ : G ≃g G) (K : Finset V)
    (C : G.ComponentCompl ((finsetPreimageIso φ K : Finset V) : Set V)) :
    (isoPushComponentCompl φ K C : Set V) = φ '' (C : Set V) := by
  let x := C.nonempty.some
  have hxC : x ∈ C := C.nonempty.choose_spec
  have hφxK : φ x ∉ (K : Set V) := fun hmem ↦
    C.notMem_of_mem hxC (Finset.mem_coe.mpr ((mem_finsetPreimageIso φ K x).mpr hmem))
  change (G.componentComplMk hφxK : Set V) = φ '' (C : Set V)
  ext w
  constructor
  · intro hw
    obtain ⟨p, hp⟩ := (G.componentComplMk hφxK).exists_walk_avoiding
      (G.componentComplMk_mem hφxK) hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    exact ComponentCompl.mem_of_walk_avoiding hxC
      ((p.map φ.symm.toHom).copy (φ.symm_apply_apply x) rfl) fun z hz hzK ↦ by
        rw [Walk.support_copy, Walk.support_map] at hz
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
        exact hp u hu (by
          simpa [φ.apply_symm_apply] using (mem_finsetPreimageIso φ K (φ.symm u)).mp hzK)
  · rintro ⟨u, huC, rfl⟩
    obtain ⟨q, hq⟩ := C.exists_walk_avoiding hxC huC
    exact ComponentCompl.mem_of_walk_avoiding (G.componentComplMk_mem hφxK) (q.map φ.toHom)
      fun z hz hzK ↦ by
        rw [Walk.support_map] at hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact hq y hy (Finset.mem_coe.mpr ((mem_finsetPreimageIso φ K y).mpr hzK))

private noncomputable def isoMapEnd {G : SimpleGraph V} (φ : G ≃g G) (e : G.end) : G.end :=
  ⟨fun K ↦ isoPushComponentCompl φ K.unop («end».component e (finsetPreimageIso φ K.unop)),
    fun {K₂ K₁} hom ↦ by
      have hsub : K₁.unop ⊆ K₂.unop := CategoryTheory.le_of_op_hom hom
      have hsub_pre : finsetPreimageIso φ K₁.unop ⊆ finsetPreimageIso φ K₂.unop := fun v hv ↦
        (mem_finsetPreimageIso φ K₂.unop v).mpr (hsub ((mem_finsetPreimageIso φ K₁.unop v).mp hv))
      obtain ⟨z, hz₂⟩ := («end».component e (finsetPreimageIso φ K₂.unop)).nonempty
      have hz₁ : z ∈ «end».component e (finsetPreimageIso φ K₁.unop) :=
        «end».component_subset_of_subset e hsub_pre hz₂
      refine (ComponentCompl.hom_eq_iff_not_disjoint
        (isoPushComponentCompl φ K₂.unop («end».component e (finsetPreimageIso φ K₂.unop)))
        (Finset.coe_subset.mpr hsub)
        (isoPushComponentCompl φ K₁.unop («end».component e (finsetPreimageIso φ K₁.unop)))).mpr
        (Set.not_disjoint_iff.mpr ⟨φ z, ?_, ?_⟩)
      · rw [isoPushComponentCompl_supp]; exact ⟨z, hz₂, rfl⟩
      · rw [isoPushComponentCompl_supp]; exact ⟨z, hz₁, rfl⟩⟩

private lemma isoMapEnd_component_supp {G : SimpleGraph V} (φ : G ≃g G) (e : G.end) (K : Finset V) :
    («end».component (isoMapEnd φ e) K : Set V) =
      φ '' («end».component e (finsetPreimageIso φ K) : Set V) :=
  isoPushComponentCompl_supp φ K _

private lemma isoMapEnd_one {G : SimpleGraph V} (e : G.end) :
    isoMapEnd (1 : G ≃g G) e = e := by
  refine «end».ext fun K ↦ ComponentCompl.coe_inj.mp ?_
  have hmap : finsetPreimageIso (1 : G ≃g G) K = K := by ext v; rw [mem_finsetPreimageIso]; rfl
  have h1 : (((1 : G ≃g G) : V → V)) = id := rfl
  rw [isoMapEnd_component_supp, hmap, h1, Set.image_id]

private lemma isoMapEnd_mul {G : SimpleGraph V} (φ ψ : G ≃g G) (e : G.end) :
    isoMapEnd (φ * ψ) e = isoMapEnd φ (isoMapEnd ψ e) := by
  refine «end».ext fun K ↦ ComponentCompl.coe_inj.mp ?_
  have hmap : finsetPreimageIso (φ * ψ) K = finsetPreimageIso ψ (finsetPreimageIso φ K) := by
    ext v; rw [mem_finsetPreimageIso, mem_finsetPreimageIso, mem_finsetPreimageIso]; rfl
  rw [isoMapEnd_component_supp, isoMapEnd_component_supp, isoMapEnd_component_supp,
    Set.image_image, hmap]
  rfl

private lemma finite_of_avoids_ends {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Preconnected]
    (K : Finset V) {A : Set V}
    (havoid : ∀ e : G.end, Disjoint A («end».component e K : Set V)) :
    A.Finite := by
  classical
  have : Finite (G.ComponentCompl (K : Set V)) := G.componentCompl_finite K
  have hfin_union : ((K : Set V) ∪ ⋃ C : G.ComponentCompl (K : Set V),
      if (C : Set V).Finite then (C : Set V) else ∅).Finite :=
    K.finite_toSet.union (Set.finite_iUnion fun C ↦ by
      by_cases hCf : (C : Set V).Finite <;> simp [hCf])
  refine hfin_union.subset fun v hvA ↦ ?_
  by_cases hvK : v ∈ (K : Set V)
  · exact Or.inl hvK
  · right
    refine Set.mem_iUnion.mpr ⟨G.componentComplMk hvK, ?_⟩
    have hCf : (G.componentComplMk hvK : Set V).Finite := by
      by_contra hinf
      obtain ⟨e, he⟩ := eval_end_surjective_infinite_componentCompl G K
        ⟨G.componentComplMk hvK, hinf⟩
      have he_val : «end».component e K = G.componentComplMk hvK := by
        simpa using congrArg Subtype.val he
      have hmem_e : v ∈ «end».component e K := by
        rw [he_val]; exact G.componentComplMk_mem hvK
      exact Set.disjoint_left.mp (havoid e) hvA hmem_e
    rw [ite_eq_left hCf]
    exact G.componentComplMk_mem hvK

private lemma exists_nat_transition {P : ℕ → Prop} (h0 : P 0) :
    ∀ M : ℕ, ¬ P M → ∃ m : ℕ, P m ∧ ¬ P (m + 1)
  | 0, hM => absurd h0 hM
  | M + 1, hM1 => by
    by_cases hPM : P M
    · exact ⟨M, hPM, hM1⟩
    · exact exists_nat_transition h0 M hPM

private lemma exists_end_fixing_finset_reps {G : SimpleGraph V} (hqt : G.IsQuasiTransitive)
    {e_neg e_pos : G.end} (he_ne : e_neg ≠ e_pos)
    (he_exhaust : ∀ e : G.end, e = e_neg ∨ e = e_pos) :
    ∃ F_rep : Finset V, ∀ v : V, ∃ s ∈ F_rep, ∃ τ : G ≃g G,
      isoMapEnd τ e_pos = e_pos ∧ isoMapEnd τ e_neg = e_neg ∧ τ s = v := by
  classical
  have hiso_inj : ∀ φ : G ≃g G, Function.Injective (isoMapEnd φ) := fun φ a b hab ↦ by
    have h1 := congrArg (isoMapEnd φ⁻¹) hab
    rwa [← isoMapEnd_mul, ← isoMapEnd_mul, inv_mul_cancel, isoMapEnd_one, isoMapEnd_one] at h1
  have hfix_both : ∀ φ : G ≃g G, isoMapEnd φ e_pos = e_pos → isoMapEnd φ e_neg = e_neg :=
    fun φ hpos ↦ (he_exhaust (isoMapEnd φ e_neg)).resolve_right fun hneg ↦
      he_ne (hiso_inj φ (hneg.trans hpos.symm))
  have hswap_of_ne : ∀ φ : G ≃g G, isoMapEnd φ e_pos ≠ e_pos →
      isoMapEnd φ e_pos = e_neg ∧ isoMapEnd φ e_neg = e_pos := fun φ hnp ↦ by
    have hp : isoMapEnd φ e_pos = e_neg := (he_exhaust (isoMapEnd φ e_pos)).resolve_right hnp
    exact ⟨hp, (he_exhaust (isoMapEnd φ e_neg)).resolve_left fun hn ↦
      he_ne (hiso_inj φ (hn.trans hp.symm))⟩
  have hfinQ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let fQ : Fintype (MulAction.orbitRel.Quotient (G ≃g G) V) := Fintype.ofFinite _
  let Reps : Finset V := (@Finset.univ _ fQ).image Quotient.out
  have hReps : ∀ v : V, ∃ r ∈ Reps, ∃ φ : G ≃g G, φ r = v := fun v ↦ by
    let q : MulAction.orbitRel.Quotient (G ≃g G) V := Quotient.mk _ v
    obtain ⟨φ, hφ⟩ := Quotient.exact (Quotient.out_eq q)
    change φ v = q.out at hφ
    refine ⟨q.out, Finset.mem_image.mpr ⟨q, fQ.complete q, rfl⟩, φ⁻¹, ?_⟩
    change φ.symm q.out = v; rw [← hφ, φ.symm_apply_apply]
  by_cases hswap_ex : ∃ α : G ≃g G, isoMapEnd α e_pos ≠ e_pos
  · obtain ⟨α₀, hα₀⟩ := hswap_ex
    refine ⟨Reps ∪ Reps.image α₀, fun v ↦ ?_⟩
    obtain ⟨r, hr, φ, rfl⟩ := hReps v
    by_cases hφ : isoMapEnd φ e_pos = e_pos
    · exact ⟨r, Finset.mem_union_left _ hr, φ, hφ, hfix_both φ hφ, rfl⟩
    · have hτ_pos : isoMapEnd (φ * α₀⁻¹) e_pos = e_pos := by
        rw [isoMapEnd_mul]
        have h1 := congrArg (isoMapEnd α₀⁻¹) (hswap_of_ne α₀ hα₀).2
        rw [← isoMapEnd_mul, inv_mul_cancel, isoMapEnd_one] at h1
        rw [← h1, (hswap_of_ne φ hφ).2]
      exact ⟨α₀ r, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩),
        φ * α₀⁻¹, hτ_pos, hfix_both _ hτ_pos,
        by change φ (α₀.symm (α₀ r)) = φ r; rw [α₀.symm_apply_apply]⟩
  · push Not at hswap_ex
    refine ⟨Reps, fun v ↦ ?_⟩
    obtain ⟨r, hr, φ, rfl⟩ := hReps v
    exact ⟨r, hr, φ, hswap_ex φ, hfix_both φ (hswap_ex φ), rfl⟩

private lemma exists_connected_two_end_separator {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {e_neg e_pos : G.end} (he_ne : e_neg ≠ e_pos)
    (he_exhaust : ∀ e : G.end, e = e_neg ∨ e = e_pos) (F_rep : Finset V) :
    ∃ (o : V) (S₀ : Finset V),
      let U_neg : Set V := («end».component e_neg S₀ : Set V)
      let U_pos : Set V := («end».component e_pos S₀ : Set V)
      o ∈ S₀ ∧ F_rep ⊆ S₀ ∧ Disjoint U_neg U_pos ∧
        (S₀ : Set V) = (U_neg ∪ U_pos)ᶜ ∧
        (∀ u ∈ U_neg, ∀ v ∈ U_pos, ¬ G.Adj u v) ∧
        (∀ s ∈ (S₀ : Set V), ∃ p : G.Walk o s, ∀ w ∈ p.support, w ∈ (S₀ : Set V)) ∧
        (∀ z ∈ U_neg ∪ (S₀ : Set V),
          ∃ p : G.Walk o z, ∀ w ∈ p.support, w ∈ U_neg ∪ (S₀ : Set V)) := by
  classical
  have hprec : Fact G.Preconnected := ⟨hconn.preconnected⟩
  have hsep_ex : ∃ K_sep : Finset V, «end».component e_neg K_sep ≠ «end».component e_pos K_sep := by
    by_contra hall; push Not at hall; exact he_ne («end».ext hall)
  obtain ⟨K_sep, hK_sep⟩ := hsep_ex
  let o : V := hconn.nonempty.some
  let F₀ : Finset V := insert o (F_rep ∪ K_sep)
  let R₀ : ℕ := F₀.sup fun v ↦ G.dist o v
  let B₀ : Finset V := (hconn.finite_dist_le o R₀).toFinset
  have hF₀_sub_B₀ : F₀ ⊆ B₀ := fun v hv ↦
    (hconn.finite_dist_le o R₀).mem_toFinset.mpr (Finset.le_sup (f := fun u ↦ G.dist o u) hv)
  have ho_B₀ : o ∈ B₀ := hF₀_sub_B₀ (Finset.mem_insert_self o _)
  have hFrep_B₀ : F_rep ⊆ B₀ := Finset.Subset.trans Finset.subset_union_left
    (Finset.Subset.trans (Finset.subset_insert o _) hF₀_sub_B₀)
  have hKsep_B₀ : K_sep ⊆ B₀ := Finset.Subset.trans Finset.subset_union_right
    (Finset.Subset.trans (Finset.subset_insert o _) hF₀_sub_B₀)
  have hcomp_B₀_ne : «end».component e_neg B₀ ≠ «end».component e_pos B₀ := fun heq ↦ by
    have hhom := congrArg (ComponentCompl.hom (Finset.coe_subset.mpr hKsep_B₀)) heq
    rw [«end».hom_component e_neg hKsep_B₀, «end».hom_component e_pos hKsep_B₀] at hhom
    exact hK_sep hhom
  let U_neg₀ : Set V := («end».component e_neg B₀ : Set V)
  let U_pos₀ : Set V := («end».component e_pos B₀ : Set V)
  have hdisj_U₀ : Disjoint U_neg₀ U_pos₀ := ComponentCompl.pairwise_disjoint hcomp_B₀_ne
  have hno_edge_U₀ : ∀ u ∈ U_neg₀, ∀ v ∈ U_pos₀, ¬ G.Adj u v := fun u hu v hv hadj ↦
    Set.disjoint_left.mp hdisj_U₀
      (ComponentCompl.mem_of_adj u v hu ((«end».component e_pos B₀).notMem_of_mem hv) hadj) hv
  have hS₀_fin : ((U_neg₀ ∪ U_pos₀)ᶜ : Set V).Finite :=
    finite_of_avoids_ends (G := G) B₀ fun e ↦ Set.disjoint_left.mpr fun v hv hve ↦ by
      rcases he_exhaust e with he | he <;> rw [he] at hve
      · exact hv (Or.inl hve)
      · exact hv (Or.inr hve)
  let S₀ : Finset V := hS₀_fin.toFinset
  have hS₀_coe : (S₀ : Set V) = (U_neg₀ ∪ U_pos₀)ᶜ := Set.Finite.coe_toFinset hS₀_fin
  have hB₀_sub_S₀ : B₀ ⊆ S₀ := fun v hv ↦ by
    rw [← Finset.mem_coe, hS₀_coe, Set.mem_compl_iff, Set.mem_union]
    exact fun h ↦ h.elim (fun hn ↦ («end».component e_neg B₀).notMem_of_mem hn hv)
      fun hp ↦ («end».component e_pos B₀).notMem_of_mem hp hv
  have hend_eq : ∀ e : G.end, ((«end».component e B₀ : Set V) ⊆ U_neg₀ ∪ U_pos₀) →
      («end».component e S₀ : Set V) = («end».component e B₀ : Set V) := fun e hsub_U ↦ by
    apply Set.Subset.antisymm («end».component_subset_of_subset e hB₀_sub_S₀)
    obtain ⟨u₀, hu₀⟩ := («end».component e S₀).nonempty
    intro u hu
    obtain ⟨p, hp⟩ := («end».component e B₀).exists_walk_mem
      («end».component_subset_of_subset e hB₀_sub_S₀ hu₀) hu
    exact ComponentCompl.mem_of_walk_avoiding hu₀ p fun w hw hwS₀ ↦
      (hS₀_coe ▸ hwS₀) (hsub_U (hp w hw))
  have hend_S₀_neg : («end».component e_neg S₀ : Set V) = U_neg₀ :=
    hend_eq e_neg Set.subset_union_left
  have hend_S₀_pos : («end».component e_pos S₀ : Set V) = U_pos₀ :=
    hend_eq e_pos Set.subset_union_right
  have hwalk_B₀ : ∀ b ∈ B₀, ∃ p : G.Walk o b, ∀ w ∈ p.support, w ∈ (B₀ : Set V) := fun b hb ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o b
    refine ⟨p, fun w hw ↦ (hconn.finite_dist_le o R₀).mem_toFinset.mpr ?_⟩
    exact (G.dist_le (p.takeUntil w hw)).trans ((p.length_takeUntil_le_length hw).trans
      (hp.trans_le ((hconn.finite_dist_le o R₀).mem_toFinset.mp hb)))
  have hwalk_comp : ∀ (C : G.ComponentCompl (B₀ : Set V)) {z : V}, z ∈ C →
      ∃ p : G.Walk o z, ∀ w ∈ p.support, w ∈ (C : Set V) ∪ (S₀ : Set V) := fun C {z} hz ↦ by
    obtain ⟨⟨c, k⟩, hcC, hkB, hadj_ck⟩ :=
      ComponentCompl.exists_adj_boundary_pair hconn.preconnected ⟨o, ho_B₀⟩ C
    obtain ⟨p_ok, hp_ok⟩ := hwalk_B₀ k hkB
    obtain ⟨p_cz, hp_cz⟩ := C.exists_walk_mem hcC hz
    refine ⟨(p_ok.append (.cons hadj_ck.symm .nil)).append p_cz, fun w hw ↦ ?_⟩
    simp only [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hw1 | (rfl | rfl)) | hw2
    · exact Or.inr (Finset.mem_coe.mpr (hB₀_sub_S₀ (Finset.mem_coe.mp (hp_ok w hw1))))
    · exact Or.inr (Finset.mem_coe.mpr (hB₀_sub_S₀ hkB))
    · exact Or.inl hcC
    · exact Or.inl (hp_cz w hw2)
  have hwalk_S₀ : ∀ s ∈ (S₀ : Set V), ∃ p : G.Walk o s, ∀ w ∈ p.support, w ∈ (S₀ : Set V) := by
    intro s hs
    by_cases hsB : s ∈ B₀
    · obtain ⟨p, hp⟩ := hwalk_B₀ s hsB
      exact ⟨p, fun w hw ↦ Finset.mem_coe.mpr (hB₀_sub_S₀ (Finset.mem_coe.mp (hp w hw)))⟩
    · have hsB' : s ∉ (B₀ : Set V) := hsB
      let C := G.componentComplMk hsB'
      obtain ⟨p, hp⟩ := hwalk_comp C (G.componentComplMk_mem hsB')
      refine ⟨p, fun w hw ↦ (hp w hw).elim (fun hwC ↦ ?_) id⟩
      rw [hS₀_coe]
      have hs_C : s ∈ C := G.componentComplMk_mem hsB'
      rintro (hn | hp')
      · rw [ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨w, hwC, hn⟩)] at hs_C
        exact (hS₀_coe ▸ hs) (Or.inl hs_C)
      · rw [ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨w, hwC, hp'⟩)] at hs_C
        exact (hS₀_coe ▸ hs) (Or.inr hs_C)
  refine ⟨o, S₀, hB₀_sub_S₀ ho_B₀, Finset.Subset.trans hFrep_B₀ hB₀_sub_S₀,
    by rwa [hend_S₀_neg, hend_S₀_pos], by rw [hend_S₀_neg, hend_S₀_pos, hS₀_coe],
    by rw [hend_S₀_neg, hend_S₀_pos]; exact hno_edge_U₀, hwalk_S₀, ?_⟩
  rw [hend_S₀_neg]
  intro z hz
  exact hz.elim (fun hzU ↦ hwalk_comp («end».component e_neg B₀) hzU) fun hzS ↦
    let ⟨p, hp⟩ := hwalk_S₀ z hzS; ⟨p, fun w hw ↦ Or.inr (hp w hw)⟩

private lemma exists_hyperbolic_end_translation {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {e_neg e_pos : G.end} (he_exhaust : ∀ e : G.end, e = e_neg ∨ e = e_pos)
    {F_rep S₀ : Finset V} {o : V}
    (hF_rep : ∀ v : V, ∃ s ∈ F_rep, ∃ τ : G ≃g G,
      isoMapEnd τ e_pos = e_pos ∧ isoMapEnd τ e_neg = e_neg ∧ τ s = v)
    (hFrep_S₀ : F_rep ⊆ S₀)
    (hdisj_U : Disjoint («end».component e_neg S₀ : Set V) («end».component e_pos S₀ : Set V))
    (hS₀_coe : (S₀ : Set V) =
      ((«end».component e_neg S₀ : Set V) ∪ («end».component e_pos S₀ : Set V))ᶜ)
    (hwalk_S₀ : ∀ s ∈ (S₀ : Set V), ∃ p : G.Walk o s, ∀ w ∈ p.support, w ∈ (S₀ : Set V))
    (hwalk_Uneg_S₀ : ∀ z ∈ («end».component e_neg S₀ : Set V) ∪ (S₀ : Set V),
      ∃ p : G.Walk o z,
        ∀ w ∈ p.support, w ∈ («end».component e_neg S₀ : Set V) ∪ (S₀ : Set V)) :
    ∃ τ : G ≃g G,
      τ '' ((S₀ : Set V) ∪ («end».component e_pos S₀ : Set V)) ⊆
        («end».component e_pos S₀ : Set V) ∧
      (((S₀ : Set V) ∪ («end».component e_pos S₀ : Set V)) \
        (τ '' ((S₀ : Set V) ∪ («end».component e_pos S₀ : Set V)))).Finite := by
  classical
  have hprec : Fact G.Preconnected := ⟨hconn.preconnected⟩
  let U_neg : Set V := («end».component e_neg S₀ : Set V)
  let U_pos : Set V := («end».component e_pos S₀ : Set V)
  have hS₀_compl : (S₀ : Set V)ᶜ = U_neg ∪ U_pos := by rw [hS₀_coe, compl_compl]
  let D₀ : ℕ := S₀.sup fun v ↦ G.dist o v
  have hfar_ex : (U_pos \ {v : V | G.dist o v ≤ 3 * D₀ + 2}).Nonempty := by
    by_contra hemp
    refine («end».component_infinite e_pos S₀)
      ((hconn.finite_dist_le o (3 * D₀ + 2)).subset fun v hv ↦ ?_)
    by_contra hnot
    exact hemp ⟨v, hv, hnot⟩
  obtain ⟨x_far, hx_Upos, hx_dist⟩ := hfar_ex
  have hx_gt : 3 * D₀ + 2 < G.dist o x_far := by
    simpa only [Set.mem_ofPred_eq, not_le] using hx_dist
  obtain ⟨s_rep, hs_Frep, τ, hτ_pos, hτ_neg, hτ_s⟩ := hF_rep x_far
  have hs_S₀ : s_rep ∈ S₀ := hFrep_S₀ hs_Frep
  let S₁ : Finset V := finsetPreimageIso τ⁻¹ S₀
  have hS₁_coe : (S₁ : Set V) = τ '' (S₀ : Set V) := by
    ext v; simp only [S₁, Finset.mem_coe, mem_finsetPreimageIso, Set.mem_image]
    exact ⟨fun hv ↦ ⟨τ.symm v, hv, τ.apply_symm_apply v⟩,
      fun ⟨s, hs, heq⟩ ↦ by change τ.symm v ∈ S₀; rwa [← heq, τ.symm_apply_apply]⟩
  have hdisj_S₀_S₁ : Disjoint (S₀ : Set V) (S₁ : Set V) := by
    rw [Set.disjoint_left]
    intro v hv0 hv1; rw [hS₁_coe] at hv1; obtain ⟨s, hs0, rfl⟩ := hv1
    have hd_vo : G.dist o (τ s) ≤ D₀ := Finset.le_sup (f := fun w ↦ G.dist o w) hv0
    have hd_ss : G.dist s_rep s ≤ 2 * D₀ := by
      have ht := hconn.dist_triangle (u := s_rep) (v := o) (w := s)
      rw [SimpleGraph.dist_comm (u := s_rep) (v := o)] at ht
      have h1 : G.dist o s_rep ≤ D₀ := Finset.le_sup (f := fun w ↦ G.dist o w) hs_S₀
      have h2 : G.dist o s ≤ D₀ := Finset.le_sup (f := fun w ↦ G.dist o w) (Finset.mem_coe.mp hs0)
      omega
    have hd_xs : G.dist x_far (τ s) ≤ 2 * D₀ := by rw [← hτ_s, τ.dist_eq s_rep s]; exact hd_ss
    have htri := hconn.dist_triangle (u := o) (v := τ s) (w := x_far)
    rw [SimpleGraph.dist_comm (u := τ s) (v := x_far)] at htri; omega
  have hS₁_sub_Upos : (S₁ : Set V) ⊆ U_pos := by
    rw [hS₁_coe]; rintro _ ⟨s, hs0, rfl⟩
    obtain ⟨p_os₁, hp_os₁⟩ := hwalk_S₀ s_rep hs_S₀
    obtain ⟨p_os₂, hp_os₂⟩ := hwalk_S₀ s hs0
    let p : G.Walk s_rep s := p_os₁.reverse.append p_os₂
    have hp_S₀ : ∀ w ∈ p.support, w ∈ (S₀ : Set V) := fun w hw ↦ by
      rcases (Walk.mem_support_append_iff _ _).mp hw with h1 | h2
      · exact hp_os₁ w (List.mem_reverse.mp (Walk.support_reverse p_os₁ ▸ h1))
      · exact hp_os₂ w h2
    exact ComponentCompl.mem_of_walk_avoiding hx_Upos ((p.map τ.toHom).copy hτ_s rfl)
      fun w hw hwS₀ ↦ by
        rw [Walk.support_copy, Walk.support_map] at hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact Set.disjoint_left.mp hdisj_S₀_S₁ hwS₀ (hS₁_coe ▸ ⟨u, hp_S₀ u hu, rfl⟩)
  have hpre_S₁ : finsetPreimageIso τ S₁ = S₀ := by
    ext v; rw [mem_finsetPreimageIso, mem_finsetPreimageIso]
    change τ.symm (τ v) ∈ S₀ ↔ v ∈ S₀; rw [τ.symm_apply_apply]
  have hend_S₁_neg : («end».component e_neg S₁ : Set V) = τ '' U_neg := by
    calc («end».component e_neg S₁ : Set V)
        = («end».component (isoMapEnd τ e_neg) S₁ : Set V) := by rw [hτ_neg]
      _ = τ '' U_neg := by rw [isoMapEnd_component_supp, hpre_S₁]
  have hend_S₁_pos : («end».component e_pos S₁ : Set V) = τ '' U_pos := by
    calc («end».component e_pos S₁ : Set V)
        = («end».component (isoMapEnd τ e_pos) S₁ : Set V) := by rw [hτ_pos]
      _ = τ '' U_pos := by rw [isoMapEnd_component_supp, hpre_S₁]
  have hUneg_S₀_sub_τUneg : U_neg ∪ (S₀ : Set V) ⊆ τ '' U_neg := by
    rw [← hend_S₁_neg]
    obtain ⟨z₀, hz₀⟩ := («end».component e_neg (S₀ ∪ S₁)).nonempty
    have hz₀_S₀ : z₀ ∈ U_neg :=
      «end».component_subset_of_subset e_neg Finset.subset_union_left hz₀
    have hz₀_S₁ : z₀ ∈ «end».component e_neg S₁ :=
      «end».component_subset_of_subset e_neg Finset.subset_union_right hz₀
    intro y hy
    obtain ⟨p_oz, hp_oz⟩ := hwalk_Uneg_S₀ z₀ (Or.inl hz₀_S₀)
    obtain ⟨p_oy, hp_oy⟩ := hwalk_Uneg_S₀ y hy
    exact ComponentCompl.mem_of_walk_avoiding hz₀_S₁ (p_oz.reverse.append p_oy) fun w hw hwS₁ ↦ by
      have hw_mem : w ∈ U_neg ∪ (S₀ : Set V) := by
        rcases (Walk.mem_support_append_iff _ _).mp hw with h1 | h2
        · exact hp_oz w (List.mem_reverse.mp (Walk.support_reverse p_oz ▸ h1))
        · exact hp_oy w h2
      rcases hw_mem with hwU | hwS
      · exact Set.disjoint_left.mp hdisj_U hwU (hS₁_sub_Upos hwS₁)
      · exact (hS₀_coe ▸ hwS) (Or.inr (hS₁_sub_Upos hwS₁))
  have hτ_nest : τ '' ((S₀ : Set V) ∪ U_pos) ⊆ U_pos := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra hnot_pos
    have hτu_mem : τ u ∈ U_neg ∪ (S₀ : Set V) := by
      by_cases hS : τ u ∈ (S₀ : Set V)
      · exact Or.inr hS
      · have hc : τ u ∈ (S₀ : Set V)ᶜ := hS; rw [hS₀_compl] at hc
        exact Or.inl (hc.resolve_right hnot_pos)
    obtain ⟨w, hw_neg, hw_eq⟩ := hUneg_S₀_sub_τUneg hτu_mem
    have hwu : w = u := τ.injective hw_eq
    subst hwu
    exact hu.elim (fun huS ↦ (hS₀_coe ▸ huS) (Or.inl hw_neg))
      fun huP ↦ Set.disjoint_left.mp hdisj_U hw_neg huP
  refine ⟨τ, hτ_nest,
    finite_of_avoids_ends (G := G) (S₀ ∪ S₁) fun e ↦ Set.disjoint_left.mpr fun v hv hve ↦ ?_⟩
  rcases he_exhaust e with he | he <;> rw [he] at hve
  · have hv_neg : v ∈ U_neg := «end».component_subset_of_subset e_neg Finset.subset_union_left hve
    exact hv.1.elim (fun hvS ↦ (hS₀_coe ▸ hvS) (Or.inl hv_neg))
      fun hvP ↦ Set.disjoint_left.mp hdisj_U hv_neg hvP
  · have hv_S₁ : v ∈ τ '' U_pos := hend_S₁_pos ▸
      «end».component_subset_of_subset e_pos Finset.subset_union_right hve
    rcases hv_S₁ with ⟨u, huP, rfl⟩
    exact hv.2 ⟨u, Or.inr huP, rfl⟩

/-- **Two-ended quasi-transitive graph structure theorem.** Every connected locally finite
two-ended quasi-transitive simple graph has edge-path metric space quasi-isometric to `ℝ`. -/
theorem isQuasiIsometric_real_of_endCount_eq_two_of_isQuasiTransitive {G : SimpleGraph V}
    [G.LocallyFinite] [Fact G.Connected] (hends : G.endCount = 2)
    (hqt : G.IsQuasiTransitive) :
    Metric.IsQuasiIsometric G.WithGraphDist ℝ := by
  classical
  have hconn : G.Connected := Fact.out
  have hprec : Fact G.Preconnected := ⟨hconn.preconnected⟩
  have hcard_end : ENat.card G.end = 2 := G.endCount_eq_enatCard_end.symm.trans hends
  have hfin_end : Finite G.end := ENat.card_lt_top.mp (hcard_end ▸ ENat.natCast_lt_top 2)
  let fEnd : Fintype G.end := Fintype.ofFinite G.end
  have hfcard : @Fintype.card G.end fEnd = 2 := by
    have hc := @ENat.card_eq_coe_fintype_card G.end fEnd
    rw [hcard_end] at hc; exact_mod_cast hc.symm
  let equivEnd : Fin 2 ≃ G.end :=
    @Fintype.equivOfCardEq (Fin 2) G.end inferInstance fEnd (by simp [hfcard])
  let e_neg : G.end := equivEnd 0
  let e_pos : G.end := equivEnd 1
  have he_ne : e_neg ≠ e_pos := fun h ↦ absurd (equivEnd.injective h) (by decide)
  have he_exhaust : ∀ e : G.end, e = e_neg ∨ e = e_pos := fun e ↦ by
    obtain ⟨i, rfl⟩ := equivEnd.surjective e; fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  obtain ⟨F_rep, hF_rep⟩ := exists_end_fixing_finset_reps hqt he_ne he_exhaust
  obtain ⟨o, S₀, ho_S₀, hFrep_S₀, hdisj_U, hS₀_coe, hno_edge_U, hwalk_S₀, hwalk_Uneg_S₀⟩ :=
    exists_connected_two_end_separator hconn he_ne he_exhaust F_rep
  let U_neg : Set V := («end».component e_neg S₀ : Set V)
  let U_pos : Set V := («end».component e_pos S₀ : Set V)
  have hS₀_compl : (S₀ : Set V)ᶜ = U_neg ∪ U_pos := by rw [hS₀_coe, compl_compl]
  obtain ⟨τ, hτ_nest, hW₀_fin⟩ := exists_hyperbolic_end_translation hconn he_exhaust hF_rep
    hFrep_S₀ hdisj_U hS₀_coe hwalk_S₀ hwalk_Uneg_S₀
  let A : ℤ → Set V := fun n ↦ ((τ ^ n : G ≃g G) : V → V) '' ((S₀ : Set V) ∪ U_pos)
  let S : ℤ → Set V := fun n ↦ ((τ ^ n : G ≃g G) : V → V) '' (S₀ : Set V)
  have hS_sub_A : ∀ n : ℤ, S n ⊆ A n := fun n ↦ Set.image_mono Set.subset_union_left
  have hA_succ_sub_diff : ∀ n : ℤ, A (n + 1) ⊆ A n \ S n := fun n v hv ↦ by
    have hvU : v ∈ ((τ ^ n : G ≃g G) : V → V) '' U_pos := by
      dsimp only [A] at hv
      rw [zpow_add_one,
        show ((τ ^ n * τ : G ≃g G) : V → V) = ((τ ^ n : G ≃g G) : V → V) ∘ τ from rfl,
        Set.image_comp] at hv
      exact Set.image_mono hτ_nest hv
    rcases hvU with ⟨u, hu, rfl⟩
    refine ⟨⟨u, Or.inr hu, rfl⟩, fun ⟨s, hs, heq⟩ ↦ ?_⟩
    exact (hS₀_coe ▸ hs) (Or.inr ((τ ^ n).injective heq ▸ hu))
  have hA_anti : Antitone A := by
    intro m n hmn
    have hstep : ∀ d : ℕ, A (m + d) ⊆ A m :=
      Nat.rec (by simp) fun d ih ↦ by
        rw [Nat.cast_succ, ← add_assoc]
        exact (Set.Subset.trans (hA_succ_sub_diff (m + d)) Set.sdiff_subset).trans ih
    have heq : m + ((n - m).toNat : ℤ) = n := by omega
    rw [← heq]; exact hstep (n - m).toNat
  have hS_disj : Pairwise fun m n : ℤ ↦ Disjoint (S m) (S n) := by
    have hlt : ∀ {m n : ℤ}, m < n → Disjoint (S m) (S n) := fun {m n} hmn ↦
      Set.disjoint_left.mpr fun v hvm hvn ↦
        (hA_succ_sub_diff m (hA_anti (by omega : m + 1 ≤ n) (hS_sub_A n hvn))).2 hvm
    exact fun m n hne ↦ (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm
  have hsep_walk : ∀ (n : ℤ) {u v : V} (p : G.Walk u v),
      u ∉ A n → v ∈ A (n + 1) → ∃ w ∈ p.support, w ∈ S n := by
    intro n u v p hu hv
    obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ :=
      p.exists_boundary_dart (A n)ᶜ hu (not_not.mpr (hA_succ_sub_diff n hv).1)
    refine ⟨d.snd, p.dart_snd_mem_support_of_mem_darts hd_mem, ?_⟩
    rcases not_not.mp hd_snd with ⟨s, hsS | hsP, heq_snd⟩
    · exact ⟨s, hsS, heq_snd⟩
    · exfalso
      let u₀ : V := (τ ^ n).symm d.fst
      have hu₀_not : u₀ ∉ (S₀ : Set V) ∪ U_pos := fun h ↦
        hd_fst ⟨u₀, h, (τ ^ n).apply_symm_apply d.fst⟩
      have hu₀_neg : u₀ ∈ U_neg := by
        by_cases hS : u₀ ∈ (S₀ : Set V)
        · exact absurd (Or.inl hS) hu₀_not
        · have hc : u₀ ∈ (S₀ : Set V)ᶜ := hS; rw [hS₀_compl] at hc
          exact hc.resolve_right fun hP ↦ hu₀_not (Or.inr hP)
      exact hno_edge_U u₀ hu₀_neg s hsP
        ((τ ^ n).map_rel_iff.mp (by rw [(τ ^ n).apply_symm_apply, heq_snd]; exact d.adj))
  have hcard_sep_le_length : ∀ {u v : V} (p : G.Walk u v) (J : Finset ℤ),
      (∀ j ∈ J, ∃ w ∈ p.support, w ∈ S j) → (∀ j ∈ J, v ∉ S j) → J.card ≤ p.length := by
    intro u v p J hhit hv_not
    have hhit' : ∀ j : J, ∃ w ∈ p.support, w ∈ S j.1 := fun j ↦ hhit j.1 j.2
    choose w hw_supp hw_S using hhit'
    have hinj : Function.Injective w := fun j₁ j₂ hw_eq ↦ by
      by_contra hne
      have hne_val : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
      have h2 : w j₁ ∈ S j₂.1 := by rw [hw_eq]; exact hw_S j₂
      exact Set.disjoint_left.mp (hS_disj hne_val) (hw_S j₁) h2
    have hv_not_img : v ∉ J.attach.image w := by
      rintro hv_mem; obtain ⟨j, -, hwv⟩ := Finset.mem_image.mp hv_mem
      exact hv_not j.1 j.2 (hwv ▸ hw_S j)
    have himg : insert v (J.attach.image w) ⊆ p.support.toFinset := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact List.mem_toFinset.mpr p.end_mem_support
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz'
        exact List.mem_toFinset.mpr (hw_supp j)
    have hle : J.card + 1 ≤ p.length + 1 := by
      have hc : (insert v (J.attach.image w)).card = J.card + 1 := by
        rw [Finset.card_insert_of_notMem hv_not_img, Finset.card_image_of_injective _ hinj,
          J.card_attach]
      rw [← p.length_support, ← hc]
      exact (Finset.card_le_card himg).trans (List.toFinset_card_le p.support)
    omega
  have ho_S0 : o ∈ S 0 := ⟨o, ho_S₀, by simp⟩
  have hdist_lower_nat : ∀ (k : ℕ) {v : V}, v ∈ A k → k ≤ G.dist o v := by
    intro k v hv
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Nat.zero_le _
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o v
      let J : Finset ℤ := Finset.Icc 0 ((k : ℤ) - 1)
      have hhit : ∀ j ∈ J, ∃ w ∈ p.support, w ∈ S j := fun j hj ↦ by
        obtain ⟨hj0, hjk⟩ := Finset.mem_Icc.mp hj
        by_cases hj_zero : j = 0
        · subst hj_zero; exact ⟨o, p.start_mem_support, ho_S0⟩
        · exact hsep_walk j p
            (fun hoA ↦ (hA_succ_sub_diff 0 (hA_anti (by omega : (1 : ℤ) ≤ j) hoA)).2 ho_S0)
            (hA_anti (by omega) hv)
      have hv_not : ∀ j ∈ J, v ∉ S j := fun j hj hvS ↦
        (hA_succ_sub_diff j (hA_anti (by linarith [(Finset.mem_Icc.mp hj).2]) hv)).2 hvS
      have hJcard : J.card = k := by dsimp [J]; rw [Int.card_Icc]; omega
      have hle := hcard_sep_le_length p J hhit hv_not
      rwa [hJcard, hp] at hle
  let W₀ : Set V := ((S₀ : Set V) ∪ U_pos) \ (τ '' ((S₀ : Set V) ∪ U_pos))
  have hslab_cover : ∀ v : V, ∃ n : ℤ, v ∈ ((τ ^ n : G ≃g G) : V → V) '' W₀ := fun v ↦ by
    have hA_inter_empty : ∃ k : ℕ, v ∉ A k := ⟨G.dist o v + 1, fun hv ↦ by
      have := hdist_lower_nat (G.dist o v + 1) hv; omega⟩
    have hA_union_univ : ∃ k : ℕ, v ∈ A (-(k : ℤ)) := by
      by_contra hnone; push Not at hnone
      obtain ⟨p, -⟩ := hconn.exists_walk_length_eq_dist v o
      let M : ℕ := p.length + 1
      let J : Finset ℤ := Finset.Icc (-(M : ℤ)) (-1)
      have hhit : ∀ j ∈ J, ∃ w ∈ p.support, w ∈ S j := fun j hj ↦ by
        obtain ⟨_, hj_hi⟩ := Finset.mem_Icc.mp hj
        have hneg_eq : j = -((-j).toNat : ℤ) := by omega
        exact hsep_walk j p (hneg_eq ▸ hnone (-j).toNat)
          (hA_anti (by omega : j + 1 ≤ 0) (hS_sub_A 0 ho_S0))
      have ho_not : ∀ j ∈ J, o ∉ S j := fun j hj hoS ↦
        Set.disjoint_left.mp (hS_disj (by linarith [(Finset.mem_Icc.mp hj).2] : (0 : ℤ) ≠ j))
          ho_S0 hoS
      have hJcard : J.card = M := by dsimp [J]; rw [Int.card_Icc]; omega
      have hle := hcard_sep_le_length p J hhit ho_not
      rw [hJcard] at hle; omega
    obtain ⟨k₀, hk₀⟩ := hA_union_univ
    obtain ⟨k₁, hk₁⟩ := hA_inter_empty
    let P : ℕ → Prop := fun m ↦ v ∈ A (-(k₀ : ℤ) + (m : ℤ))
    have hPM : ¬ P (k₀ + k₁) := by
      have heq : -(k₀ : ℤ) + ((k₀ + k₁ : ℕ) : ℤ) = (k₁ : ℤ) := by push_cast; omega
      simpa [P, heq] using hk₁
    obtain ⟨m, hm1, hm2⟩ := exists_nat_transition (by simpa [P] using hk₀) (k₀ + k₁) hPM
    let n : ℤ := -(k₀ : ℤ) + (m : ℤ)
    have hvn2 : v ∉ A (n + 1) := by
      have heq : -(k₀ : ℤ) + ((m + 1 : ℕ) : ℤ) = n + 1 := by dsimp [n]; omega
      exact heq ▸ hm2
    refine ⟨n, (τ ^ n).symm v, ⟨?_, ?_⟩, (τ ^ n).apply_symm_apply v⟩
    · obtain ⟨u, hu, heq⟩ := hm1; rwa [← heq, (τ ^ n).symm_apply_apply]
    · rintro ⟨u, hu, heq⟩
      refine hvn2 ⟨u, hu, ?_⟩
      rw [zpow_add_one]; change (τ ^ n) (τ u) = v; rw [heq, (τ ^ n).apply_symm_apply]
  let d₁ : ℕ := G.dist o (τ o)
  have hd₁_pos : 1 ≤ d₁ := hdist_lower_nat 1 (by
    change τ o ∈ ((τ ^ (1 : ℤ) : G ≃g G) : V → V) '' ((S₀ : Set V) ∪ U_pos)
    rw [zpow_one]; exact ⟨o, Or.inl ho_S₀, rfl⟩)
  have hdist_upper_nat : ∀ k : ℕ, G.dist o ((τ ^ (k : ℤ)) o) ≤ d₁ * k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have htri := hconn.dist_triangle (u := o) (v := τ o) (w := (τ ^ ((k + 1 : ℕ) : ℤ)) o)
      have hstep : G.dist (τ o) ((τ ^ ((k + 1 : ℕ) : ℤ)) o) = G.dist o ((τ ^ (k : ℤ)) o) := by
        have heq : (τ ^ ((k + 1 : ℕ) : ℤ)) o = τ ((τ ^ (k : ℤ)) o) := by
          rw [Nat.cast_succ, add_comm, zpow_add, zpow_one]; rfl
        rw [heq, τ.dist_eq]
      rw [hstep] at htri
      exact htri.trans ((Nat.add_le_add_left ih d₁).trans_eq (by ring))
  have hdist_orbit_bounds : ∀ m n : ℤ,
      (n - m).natAbs ≤ G.dist ((τ ^ m) o) ((τ ^ n) o) ∧
        G.dist ((τ ^ m) o) ((τ ^ n) o) ≤ d₁ * (n - m).natAbs := by
    have hshift : ∀ a b : ℤ, G.dist ((τ ^ a) o) ((τ ^ b) o) = G.dist o ((τ ^ (b - a)) o) :=
      fun a b ↦ by
        have h1 : (τ ^ (-a) : G ≃g G) ((τ ^ a) o) = o := by
          change ((τ ^ (-a) * τ ^ a : G ≃g G) o) = o
          rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
        have h2 : (τ ^ (-a) : G ≃g G) ((τ ^ b) o) = (τ ^ (b - a)) o := by
          change ((τ ^ (-a) * τ ^ b : G ≃g G) o) = (τ ^ (b - a)) o
          rw [← zpow_add, show -a + b = b - a by omega]
        rw [← (τ ^ (-a)).dist_eq ((τ ^ a) o) ((τ ^ b) o), h1, h2]
    intro m n
    rcases le_total m n with hle | hge
    · let k : ℕ := (n - m).natAbs
      have hk_eq : (k : ℤ) = n - m := Int.natAbs_of_nonneg (by omega)
      rw [hshift m n, ← hk_eq]
      exact ⟨hdist_lower_nat k ⟨o, Or.inl ho_S₀, rfl⟩, hdist_upper_nat k⟩
    · let k : ℕ := (m - n).natAbs
      have hk_eq : (k : ℤ) = m - n := Int.natAbs_of_nonneg (by omega)
      have habs : (n - m).natAbs = k := by dsimp [k]; rw [← Int.natAbs_neg, neg_sub]
      rw [SimpleGraph.dist_comm, hshift n m, ← hk_eq, habs]
      exact ⟨hdist_lower_nat k ⟨o, Or.inl ho_S₀, rfl⟩, hdist_upper_nat k⟩
  let C_slab : ℕ := hW₀_fin.toFinset.sup fun w ↦ G.dist o w
  let f : ℤ → G.WithGraphDist := fun n ↦ .ofVert ((τ ^ n) o)
  have hf_qi : Metric.IsQuasiIsometry (d₁ : ℝ) (C_slab : ℝ) f := by
    rw [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff]
    have hd₁R : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁_pos
    have hd₁_inv : (d₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd₁R
    refine ⟨⟨hd₁R, Nat.cast_nonneg C_slab, fun m n ↦ ?_⟩, fun y ↦ ?_⟩
    · obtain ⟨hlo, hhi⟩ := hdist_orbit_bounds m n
      have hdist_int : Dist.dist m n = ((n - m).natAbs : ℝ) := by
        rw [Int.dist_eq]
        rcases le_total m n with h | h
        · have hr := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (by omega : 0 ≤ n - m))
          simp only [Int.cast_natCast, Int.cast_sub] at hr
          rw [_root_.abs_sub_comm, ← hr]; exact abs_of_nonneg (Nat.cast_nonneg _)
        · have hz : (((n - m).natAbs : ℕ) : ℤ) = m - n := by omega
          have hr := congrArg (Int.cast : ℤ → ℝ) hz
          simp only [Int.cast_natCast, Int.cast_sub] at hr
          rw [← hr]; exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [dist_withGraphDist, SimpleGraph.realDist_def, hdist_int]
      change (d₁ : ℝ)⁻¹ * ((n - m).natAbs : ℝ) - (C_slab : ℝ) ≤
          (G.dist ((τ ^ m) o) ((τ ^ n) o) : ℝ) ∧
        (G.dist ((τ ^ m) o) ((τ ^ n) o) : ℝ) ≤ (d₁ : ℝ) * ((n - m).natAbs : ℝ) + (C_slab : ℝ)
      have hloR : ((n - m).natAbs : ℝ) ≤ (G.dist ((τ ^ m) o) ((τ ^ n) o) : ℝ) := Nat.cast_le.mpr hlo
      have hhiR : (G.dist ((τ ^ m) o) ((τ ^ n) o) : ℝ) ≤ (d₁ : ℝ) * ((n - m).natAbs : ℝ) := by
        exact_mod_cast hhi
      have hinv_le : (d₁ : ℝ)⁻¹ * ((n - m).natAbs : ℝ) ≤ ((n - m).natAbs : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) hd₁_inv
      have hC_nn : (0 : ℝ) ≤ (C_slab : ℝ) := Nat.cast_nonneg C_slab
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨n, w, hwW, hvw⟩ := hslab_cover y.toVert
      refine ⟨n, ?_⟩
      rw [dist_withGraphDist, SimpleGraph.realDist_def]
      change (G.dist ((τ ^ n) o) y.toVert : ℝ) ≤ (C_slab : ℝ)
      rw [← hvw, (τ ^ n).dist_eq o w]
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun z ↦ G.dist o z)
        (hW₀_fin.mem_toFinset.mpr hwW))
  exact hf_qi.isQuasiIsometric.symm.trans Metric.isQuasiIsometric_int_real

/-- Every connected locally finite two-ended quasi-transitive simple graph is recurrent. -/
theorem isRecurrent_of_endCount_eq_two_of_isQuasiTransitive {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hends : G.endCount = 2) (hqt : G.IsQuasiTransitive) :
    (IsRecurrent G) :=
  isRecurrent_of_bddDegree_of_isQuasiIsometric_real (exists_degree_le_of_isQuasiTransitive hqt)
    (isQuasiIsometric_real_of_endCount_eq_two_of_isQuasiTransitive hends hqt)

private lemma infinite_of_endCount_eq_two {G : SimpleGraph V} (hends : G.endCount = 2) :
    Infinite V := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  exact absurd (hends.symm.trans (endCount_eq_zero_of_finite G)) (by decide)

/-- Every connected locally finite two-ended vertex-transitive simple graph has edge-path metric
space quasi-isometric to `ℝ`. -/
theorem isQuasiIsometric_real_of_endCount_eq_two_of_isVertexTransitive {G : SimpleGraph V}
    [G.LocallyFinite] [Fact G.Connected] (hends : G.endCount = 2) (hvt : G.IsVertexTransitive) :
    Metric.IsQuasiIsometric G.WithGraphDist ℝ :=
  isQuasiIsometric_real_of_endCount_eq_two_of_isQuasiTransitive hends hvt.isQuasiTransitive

/-- Every connected locally finite two-ended vertex-transitive simple graph is recurrent. -/
theorem isRecurrent_of_endCount_eq_two_of_isVertexTransitive {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hends : G.endCount = 2) (hvt : G.IsVertexTransitive) :
    (IsRecurrent G) :=
  isRecurrent_of_endCount_eq_two_of_isQuasiTransitive hends hvt.isQuasiTransitive

/-- Positive `[Nontrivial]` recurrence witness: the bi-infinite integer line `SimpleGraph.hasse ℤ`
is recurrent. -/
theorem isRecurrent_hasse_int : (IsRecurrent (hasse ℤ)) :=
  have : Fact (hasse ℤ).Connected := ⟨isTree_hasse_int.connected⟩
  isRecurrent_of_endCount_eq_two_of_isVertexTransitive endCount_hasse_int
    isVertexTransitive_hasse_int

/-- Every connected locally finite two-ended edge-transitive simple graph has edge-path metric
space quasi-isometric to `ℝ`. -/
theorem isQuasiIsometric_real_of_endCount_eq_two_of_isEdgeTransitive {G : SimpleGraph V}
    [G.LocallyFinite] [Fact G.Connected] (hends : G.endCount = 2) (het : G.IsEdgeTransitive) :
    Metric.IsQuasiIsometric G.WithGraphDist ℝ :=
  have := infinite_of_endCount_eq_two hends
  isQuasiIsometric_real_of_endCount_eq_two_of_isQuasiTransitive hends
    (IsEdgeTransitive.isQuasiTransitive_of_connected Fact.out het)

/-- Every connected locally finite two-ended edge-transitive simple graph is recurrent. -/
theorem isRecurrent_of_endCount_eq_two_of_isEdgeTransitive {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hends : G.endCount = 2) (het : G.IsEdgeTransitive) :
    (IsRecurrent G) :=
  have := infinite_of_endCount_eq_two hends
  isRecurrent_of_bddDegree_of_isQuasiIsometric_real
    (exists_degree_le_of_isQuasiTransitive
    (IsEdgeTransitive.isQuasiTransitive_of_connected Fact.out het))
    (isQuasiIsometric_real_of_endCount_eq_two_of_isEdgeTransitive hends het)
end TwoEndedStructure
end Papers.arxiv_2304_13317
end
