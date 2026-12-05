module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.KallenbergSimple.Basic
public import Papers.arxiv_2301_10113.ClusterGeometry

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Cluster Counting Processes, Proximity Partitions, Coupling, and Remark 4.1

Formalizes exceedance sets, box-cluster and proximity-cluster counting processes (`L_n`, `N_n`,
`\tilde L_n`, `\tilde N_n`), their canonical `LocallyFiniteMeasure (Fin d → ℝ)` representatives,
deterministic coupling under `NoAdjacentBoxExceedance`, weak-convergence transfer under vanishing
disagreement probability, and the scaled-set geometry remark (Section 4, Remark 4.1) from Mads
Stehr and Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*
(`arXiv:2301.10113v1`).

Corresponds to `StehrRonnNielsenStochasticVol.tex` Section 4
(lines 678–786) and Section 5 (lines 1179–1239).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal Pointwise Topology

namespace Papers.arxiv_2301_10113

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma sum_dirac_apply {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ)
    (A : Set (Fin d → ℝ)) :
    (∑ i ∈ s, Measure.dirac (f i)) A = (by classical exact ((s.filter fun i ↦ f i ∈ A).card :
      ℝ≥0∞)) := by
  classical
  rw [measure_finset_sum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply _ A]; by_cases h : f i ∈ A <;> simp [h]

private lemma sum_dirac_compl_eq_zero {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ)
    {C : Set (Fin d → ℝ)} (hf : ∀ i ∈ s, f i ∈ C) : (∑ i ∈ s, Measure.dirac (f i)) Cᶜ = 0 := by
  rw [measure_finset_sum_apply, Finset.sum_eq_zero]
  intro i hi; rw [Measure.dirac_apply _ Cᶜ]; simp [hf i hi]

/-! ### 1. Exceedance Sets, Rescaled Points, and Canonical Cluster Representatives -/

section ExceedanceAndRep

variable {d : ℕ}

/-- Exceedance set `\Phi = \{v \in D : X_v > u\}` of indices in `D` where `X` exceeds `u`. -/
def exceedanceSet (D : Finset (Fin d → ℤ)) (X : (Fin d → ℤ) → ℝ) (u : ℝ) : Finset (Fin d → ℤ) := by
  classical exact D.filter fun v ↦ u < X v
/-- Definitional unfolding of `exceedanceSet`. -/
lemma exceedanceSet_def (D : Finset (Fin d → ℤ)) (X : (Fin d → ℤ) → ℝ) (u : ℝ) :
    exceedanceSet D X u = (by classical exact D.filter fun v ↦ u < X v) := by rfl
@[simp, grind =]
lemma mem_exceedanceSet_iff {D : Finset (Fin d → ℤ)} {X : (Fin d → ℤ) → ℝ} {u : ℝ}
    {v : Fin d → ℤ} : v ∈ exceedanceSet D X u ↔ v ∈ D ∧ u < X v := by
  classical simp [exceedanceSet_def]
/-- `exceedanceSet D X u` is always a subset of `D`. -/
lemma exceedanceSet_subset (D : Finset (Fin d → ℤ)) (X : (Fin d → ℤ) → ℝ) (u : ℝ) :
    exceedanceSet D X u ⊆ D := by classical exact Finset.filter_subset _ _
/-- Nonemptiness of `(exceedanceSet D X u) ∩ S`. -/
lemma exceedanceSet_inter_nonempty_iff {D S : Finset (Fin d → ℤ)} {X : (Fin d → ℤ) → ℝ} {u : ℝ} :
    (exceedanceSet D X u ∩ S).Nonempty ↔ ∃ v ∈ D ∩ S, u < X v := by
  simp only [Finset.Nonempty, Finset.mem_inter, mem_exceedanceSet_iff]; tauto
/-- For `S ⊆ D`, `{ω | exceedanceSet D (X · ω) u = S}` is measurable whenever `X v` is measurable
for every `v ∈ D`. -/
lemma measurableSet_exceedanceSet_eq {Ω : Type*} [MeasurableSpace Ω] {D S : Finset (Fin d → ℤ)}
    (hSD : S ⊆ D) {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ v ∈ D, Measurable (X v)) (u : ℝ) :
    MeasurableSet {ω : Ω | exceedanceSet D (fun v ↦ X v ω) u = S} := by
  have heq : {ω : Ω | exceedanceSet D (fun v ↦ X v ω) u = S} =
      (⋂ v ∈ S, X v ⁻¹' Set.Ioi u) ∩ (⋂ v ∈ D \ S, (X v ⁻¹' Set.Ioi u)ᶜ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_exceedanceSet_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨fun v hv ↦ ((h v).mpr hv).2,
        fun v ⟨hvD, hvS⟩ hgt ↦ hvS ((h v).mp ⟨hvD, hgt⟩)⟩,
      fun ⟨h1, h2⟩ v ↦ ⟨fun ⟨hvD, hgt⟩ ↦ by_contra fun hvS ↦ h2 v ⟨hvD, hvS⟩ hgt,
        fun hvS ↦ ⟨hSD hvS, h1 v hvS⟩⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter S fun v hv ↦ hX v (hSD hv) measurableSet_Ioi).inter
    (Finset.measurableSet_biInter (D \ S) fun v hv ↦
      (hX v (Finset.mem_sdiff.mp hv).1 measurableSet_Ioi).compl)
/-- Any event determined solely by `exceedanceSet D (X · ω) u` is measurable when every `X v`
(`v ∈ D`) is measurable. -/
theorem measurableSet_pred_exceedanceSet {Ω : Type*} [MeasurableSpace Ω] {D : Finset (Fin d → ℤ)}
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ v ∈ D, Measurable (X v)) (u : ℝ)
    (P : Finset (Fin d → ℤ) → Prop) :
    MeasurableSet {ω : Ω | P (exceedanceSet D (fun v ↦ X v ω) u)} := by
  classical
  have heq : {ω : Ω | P (exceedanceSet D (fun v ↦ X v ω) u)} =
      ⋃ S ∈ D.powerset.filter P, {ω : Ω | exceedanceSet D (fun v ↦ X v ω) u = S} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hP ↦ ⟨_, ⟨exceedanceSet_subset D _ u, hP⟩, rfl⟩,
      fun ⟨_, ⟨_, hPS⟩, hEq⟩ ↦ hEq ▸ hPS⟩
  rw [heq]; exact Finset.measurableSet_biUnion _ fun S hS ↦
    measurableSet_exceedanceSet_eq (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hX u
/-- Any function `g` composed with `ω ↦ exceedanceSet D (X · ω) u` is measurable into any
measurable space `α`, whenever every coordinate `X v` (`v ∈ D`) is measurable. -/
theorem measurable_comp_exceedanceSet {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {D : Finset (Fin d → ℤ)} {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ v ∈ D, Measurable (X v))
    (u : ℝ) (g : Finset (Fin d → ℤ) → α) :
    Measurable fun ω ↦ g (exceedanceSet D (fun v ↦ X v ω) u) := fun U _ ↦
  measurableSet_pred_exceedanceSet hX u fun S ↦ g S ∈ U
/-- Coordinatewise rescaled lattice point `c⁻¹ v = (v_l / c_l)_l ∈ ℝ^d`. -/
def rescaledPoint (c : Fin d → ℝ) (v : Fin d → ℤ) : Fin d → ℝ := fun l ↦ (v l : ℝ) / c l
/-- Definitional unfolding of `rescaledPoint`. -/
lemma rescaledPoint_def (c : Fin d → ℝ) (v : Fin d → ℤ) :
    rescaledPoint c v = fun l ↦ (v l : ℝ) / c l := by rfl
@[simp, grind =]
lemma rescaledPoint_apply (c : Fin d → ℝ) (v : Fin d → ℤ) (l : Fin d) :
    rescaledPoint c v l = (v l : ℝ) / c l := by rfl
/-- When `∀ l, c l ≠ 0`, `rescaledPoint c v ∈ A` iff `(v : ℝ^d) ∈ coordScale c A`. -/
lemma rescaledPoint_mem_iff_of_ne_zero {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0)
    {A : Set (Fin d → ℝ)} {v : Fin d → ℤ} :
    rescaledPoint c v ∈ A ↔ (fun l ↦ (v l : ℝ)) ∈ coordScale c A :=
  (mem_coordScale_iff_of_ne_zero hc).symm
/-- For bounded `A` and `∀ l, c l ≠ 0`, `v ∈ scaledLatticeFinset c A ↔ rescaledPoint c v ∈ A`. -/
lemma mem_scaledLatticeFinset_iff_rescaledPoint {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0)
    {A : Set (Fin d → ℝ)} (hA : Bornology.IsBounded A) {v : Fin d → ℤ} :
    v ∈ scaledLatticeFinset c A ↔ rescaledPoint c v ∈ A :=
  mem_scaledLatticeFinset_iff_of_ne_zero hc hA
/-- Canonical representative of a finite cluster `K ⊆ ℤ^d`: its lexicographic minimum when `K` is
nonempty, and `0` otherwise. -/
def clusterRep (K : Finset (Fin d → ℤ)) : Fin d → ℤ :=
  if h : K.Nonempty then @Finset.min' (Fin d → ℤ) lexLinearOrder K h else 0
/-- Definitional unfolding of `clusterRep`. -/
lemma clusterRep_def (K : Finset (Fin d → ℤ)) :
    clusterRep K = if h : K.Nonempty then @Finset.min' (Fin d → ℤ) lexLinearOrder K h else 0 := by
  rfl
/-- For nonempty `K`, `clusterRep K ∈ K`. -/
lemma clusterRep_mem {K : Finset (Fin d → ℤ)} (hK : K.Nonempty) : clusterRep K ∈ K := by
  rw [clusterRep_def]; split_ifs; exact @Finset.min'_mem (Fin d → ℤ) lexLinearOrder K hK
/-- For every `v ∈ K`, `clusterRep K` is lexicographically at most `v`. -/
lemma clusterRep_le {K : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ K) :
    (lexLinearOrder (d := d)).le (clusterRep K) v := by
  have hK : K.Nonempty := ⟨v, hv⟩
  rw [clusterRep_def]; split_ifs; exact @Finset.min'_le (Fin d → ℤ) lexLinearOrder K v hv

end ExceedanceAndRep

/-! ### 2. Box-Cluster Counting Functions and Canonical Point Measure (`L_n`, `N_n`) -/

section BoxClusters

variable {d : ℕ}

/-- Original-scale box-cluster counting function
`L_n(A) = ∑_{z ∈ ℤ^d} 1_{J_z^{t,x} ∩ Φ ∩ A ≠ ∅}`. -/
def boxClusterCount (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ A : Finset (Fin d → ℤ)) : ℕ := by
  classical exact ((outerBoxIndices t x Φ).filter fun z ↦ (gridBox t x z ∩ Φ ∩ A).Nonempty).card
/-- Definitional unfolding of `boxClusterCount`. -/
lemma boxClusterCount_def (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ A : Finset (Fin d → ℤ)) :
    boxClusterCount t x Φ A = (by classical
      exact ((outerBoxIndices t x Φ).filter fun z ↦ (gridBox t x z ∩ Φ ∩ A).Nonempty).card) := by
  rfl
/-- Indicator-sum formula for `boxClusterCount`. -/
lemma boxClusterCount_eq_sum (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ A : Finset (Fin d → ℤ)) :
    boxClusterCount t x Φ A =
      ∑ z ∈ outerBoxIndices t x Φ, if (gridBox t x z ∩ Φ ∩ A).Nonempty then 1 else 0 := by
  classical simp [boxClusterCount_def, Finset.sum_boole]
/-- `boxClusterCount t x Φ A` equals the cardinality of `outerBoxIndices t x (Φ ∩ A)`. -/
lemma boxClusterCount_eq_card_outerBoxIndices_inter (t : Fin d → ℕ) (x : Fin d → ℝ)
    (Φ A : Finset (Fin d → ℤ)) : boxClusterCount t x Φ A = (outerBoxIndices t x (Φ ∩ A)).card := by
  rw [boxClusterCount_def]; congr 1; ext z
  simp only [Finset.mem_filter, mem_outerBoxIndices_iff, Finset.inter_assoc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mono (Finset.inter_subset_inter_left Finset.inter_subset_left), h⟩⟩
/-- When `∀ l, 0 < t l`, `boxClusterCount t x Φ A = 0` iff `Φ` and `A` are disjoint. -/
lemma boxClusterCount_eq_zero_iff {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (Φ A : Finset (Fin d → ℤ)) : boxClusterCount t x Φ A = 0 ↔ Disjoint Φ A := by
  rw [boxClusterCount_eq_card_outerBoxIndices_inter, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, Finset.disjoint_iff_inter_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  simp only [mem_outerBoxIndices_iff, Finset.not_nonempty_iff_eq_empty]
  refine ⟨fun h v hv ↦ ?_, fun h _ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    h v (Finset.mem_inter.mp hv).2⟩
  have hmem : v ∈ gridBox t x (gridBoxIndex t x v) ∩ (Φ ∩ A) :=
    Finset.mem_inter.mpr ⟨(mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl, hv⟩
  rw [h (gridBoxIndex t x v)] at hmem; exact Finset.notMem_empty v hmem
/-- Discrete `P_n(A)` / `Q_n(A)` sandwich for `boxClusterCount`. -/
theorem boxClusterCount_sandwich {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (Φ A : Finset (Fin d → ℤ)) :
    (by classical exact ((innerBoxIndices t x A).filter fun z ↦
        (gridBox t x z ∩ Φ).Nonempty).card) ≤ boxClusterCount t x Φ A ∧
      boxClusterCount t x Φ A ≤
        (by classical exact ((outerBoxIndices t x A).filter fun z ↦
          (gridBox t x z ∩ Φ).Nonempty).card) := by
  rw [boxClusterCount_eq_card_outerBoxIndices_inter]
  refine ⟨Finset.card_le_card fun z hz ↦ ?_, Finset.card_le_card fun z hz ↦ ?_⟩
  · rcases Finset.mem_filter.mp hz with ⟨hzP, ⟨v, hv⟩⟩
    rcases Finset.mem_inter.mp hv with ⟨hvJ, hvΦ⟩
    exact mem_outerBoxIndices_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨hvJ, Finset.mem_inter.mpr
      ⟨hvΦ, (mem_innerBoxIndices_iff ht).mp hzP hvJ⟩⟩⟩
  · rcases mem_outerBoxIndices_iff.mp hz with ⟨v, hv⟩
    rcases Finset.mem_inter.mp hv with ⟨hvJ, hvΦA⟩; rcases Finset.mem_inter.mp hvΦA with ⟨hvΦ, hvA⟩
    exact Finset.mem_filter.mpr ⟨mem_outerBoxIndices_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨hvJ, hvA⟩⟩,
      ⟨v, Finset.mem_inter.mpr ⟨hvJ, hvΦ⟩⟩⟩
/-- Literal rescaled box-cluster counting set function (Section 4, L704):
`N_n(A) = ∑_{z ∈ ℤ^d} 1_{J_z^{t,x} ∩ Φ ∩ c A ≠ ∅}`. -/
def boxClusterSetCount (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) : ℕ := by
  classical exact ((outerBoxIndices t x Φ).filter fun z ↦
    ∃ v ∈ gridBox t x z ∩ Φ, (fun l ↦ (v l : ℝ)) ∈ coordScale c A).card
/-- Definitional unfolding of `boxClusterSetCount`. -/
lemma boxClusterSetCount_def (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    boxClusterSetCount t x Φ c A = (by classical
      exact ((outerBoxIndices t x Φ).filter fun z ↦
        ∃ v ∈ gridBox t x z ∩ Φ, (fun l ↦ (v l : ℝ)) ∈ coordScale c A).card) := by rfl
/-- Indicator-sum formula for `boxClusterSetCount`. -/
lemma boxClusterSetCount_eq_sum (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    boxClusterSetCount t x Φ c A = (by classical
      exact ∑ z ∈ outerBoxIndices t x Φ,
        if ∃ v ∈ gridBox t x z ∩ Φ, (fun l ↦ (v l : ℝ)) ∈ coordScale c A then 1 else 0) := by
  classical simp [boxClusterSetCount_def, Finset.sum_boole]
/-- For bounded `A ⊆ ℝ^d`, `boxClusterSetCount t x Φ c A = boxClusterCount t x Φ (c A ∩ ℤ^d)`. -/
lemma boxClusterSetCount_eq_boxClusterCount (t : Fin d → ℕ) (x : Fin d → ℝ)
    (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ) {A : Set (Fin d → ℝ)} (hA : Bornology.IsBounded A) :
    boxClusterSetCount t x Φ c A = boxClusterCount t x Φ (scaledLatticeFinset c A) := by
  classical
  rw [boxClusterSetCount_def, boxClusterCount_def]; congr 1; ext z
  simp only [Finset.mem_filter, Finset.Nonempty, Finset.mem_inter, mem_scaledLatticeFinset_iff hA]
/-- When `∀ l, 0 < t l`, `boxClusterSetCount t x Φ c A = 0` iff no point of `Φ` lies in `c A`. -/
lemma boxClusterSetCount_eq_zero_iff {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    boxClusterSetCount t x Φ c A = 0 ↔ ∀ v ∈ Φ, (fun l ↦ (v l : ℝ)) ∉ coordScale c A := by
  rw [boxClusterSetCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter, mem_outerBoxIndices_iff, not_and, not_exists]
  refine ⟨fun h v hvΦ hvA ↦ ?_, fun h _ _ v hv hvA ↦ h v (Finset.mem_inter.mp hv).2 hvA⟩
  have hvJ : v ∈ gridBox t x (gridBoxIndex t x v) := (mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl
  exact h _ ⟨v, Finset.mem_inter.mpr ⟨hvJ, hvΦ⟩⟩ v (Finset.mem_inter.mpr ⟨hvJ, hvΦ⟩) hvA
/-- `P_n(A)` / `Q_n(A)` sandwich (Section 5, L1217–1219) for `boxClusterSetCount`. -/
theorem boxClusterSetCount_sandwich {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ) {A : Set (Fin d → ℝ)} (hA : Bornology.IsBounded A) :
    (by classical exact ((innerBoxIndices t x (scaledLatticeFinset c A)).filter fun z ↦
        (gridBox t x z ∩ Φ).Nonempty).card) ≤ boxClusterSetCount t x Φ c A ∧
      boxClusterSetCount t x Φ c A ≤
        (by classical exact ((outerBoxIndices t x (scaledLatticeFinset c A)).filter fun z ↦
          (gridBox t x z ∩ Φ).Nonempty).card) := by
  rw [boxClusterSetCount_eq_boxClusterCount t x Φ c hA]
  exact boxClusterCount_sandwich ht x Φ (scaledLatticeFinset c A)
/-- Canonical `LocallyFiniteMeasure (Fin d → ℝ)` representative of `N_n`: places a unit Dirac
mass at `c⁻¹ (clusterRep (J_z ∩ Φ))` for every occupied grid box `z ∈ outerBoxIndices t x Φ`. -/
def boxClusterMeasure (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) : LocallyFiniteMeasure (Fin d → ℝ) :=
  ∑ z ∈ outerBoxIndices t x Φ,
    LocallyFiniteMeasure.dirac (rescaledPoint c (clusterRep (gridBox t x z ∩ Φ)))
/-- Definitional unfolding of `boxClusterMeasure`. -/
lemma boxClusterMeasure_def (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) :
    boxClusterMeasure t x Φ c =
      ∑ z ∈ outerBoxIndices t x Φ,
        LocallyFiniteMeasure.dirac (rescaledPoint c (clusterRep (gridBox t x z ∩ Φ))) := by rfl
/-- Underlying `Measure (Fin d → ℝ)` of `boxClusterMeasure`. -/
lemma toMeasure_boxClusterMeasure (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) :
    ((boxClusterMeasure t x Φ c : LocallyFiniteMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) =
      ∑ z ∈ outerBoxIndices t x Φ,
        Measure.dirac (rescaledPoint c (clusterRep (gridBox t x z ∩ Φ))) := by
  rw [boxClusterMeasure_def, LocallyFiniteMeasure.toMeasure_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ LocallyFiniteMeasure.toMeasure_dirac _
/-- Evaluation of `boxClusterMeasure` on any set `A ⊆ ℝ^d` in `ℝ≥0∞`. -/
lemma boxClusterMeasure_apply (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)) A = (by classical
      exact (((outerBoxIndices t x Φ).filter fun z ↦
        rescaledPoint c (clusterRep (gridBox t x z ∩ Φ)) ∈ A).card : ℝ≥0∞)) := by
  rw [toMeasure_boxClusterMeasure]; exact sum_dirac_apply _ _ A
/-- Real-valued evaluation of `boxClusterMeasure` on any set `A ⊆ ℝ^d`. -/
lemma boxClusterMeasure_real_apply (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)).real A = (by classical
      exact (((outerBoxIndices t x Φ).filter fun z ↦
        rescaledPoint c (clusterRep (gridBox t x z ∩ Φ)) ∈ A).card : ℝ)) := by
  rw [Measure.real, boxClusterMeasure_apply, ENNReal.toReal_natCast]
/-- `boxClusterMeasure` is integer-valued on half-open boxes (`IsIntValuedOnBoxes`). -/
theorem isIntValuedOnBoxes_boxClusterMeasure (t : Fin d → ℕ) (x : Fin d → ℝ)
    (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ) :
    IsIntValuedOnBoxes (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)) := by
  rw [toMeasure_boxClusterMeasure]; exact isIntValuedOnBoxes_sum_dirac _ _
/-- When `Φ ⊆ c C ∩ ℤ^d` (`C` bounded, `∀ l, c l ≠ 0`), `boxClusterMeasure` is supported on `C`. -/
theorem boxClusterMeasure_compl_eq_zero {t : Fin d → ℕ} {x : Fin d → ℝ} {Φ : Finset (Fin d → ℤ)}
    {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0) {C : Set (Fin d → ℝ)} (hC : Bornology.IsBounded C)
    (hΦ : Φ ⊆ scaledLatticeFinset c C) :
    (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)) Cᶜ = 0 := by
  rw [toMeasure_boxClusterMeasure]
  exact sum_dirac_compl_eq_zero _ _ fun z hz ↦ (mem_scaledLatticeFinset_iff_rescaledPoint hc hC).mp
    (hΦ (Finset.mem_inter.mp (clusterRep_mem (mem_outerBoxIndices_iff.mp hz))).2)
/-- Measurability of `ω ↦ boxClusterMeasure t x (exceedanceSet D (X · ω) u) c`. -/
theorem measurable_boxClusterMeasure {Ω : Type*} [MeasurableSpace Ω] (t : Fin d → ℕ)
    (x : Fin d → ℝ) {D : Finset (Fin d → ℤ)} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : ∀ v ∈ D, Measurable (X v)) (u : ℝ) (c : Fin d → ℝ) :
    Measurable fun ω ↦ boxClusterMeasure t x (exceedanceSet D (fun v ↦ X v ω) u) c :=
  measurable_comp_exceedanceSet hX u fun Φ ↦ boxClusterMeasure t x Φ c
/-- `boxClusterMeasure` is bounded above by the literal set count `boxClusterSetCount`. -/
theorem boxClusterMeasure_le_boxClusterSetCount {t : Fin d → ℕ} (x : Fin d → ℝ)
    (Φ : Finset (Fin d → ℤ)) {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0) (A : Set (Fin d → ℝ)) :
    (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)).real A ≤
      (boxClusterSetCount t x Φ c A : ℝ) := by
  classical
  rw [boxClusterMeasure_real_apply, boxClusterSetCount_def]
  exact_mod_cast Finset.card_le_card fun z hz ↦ by
    rcases Finset.mem_filter.mp hz with ⟨hzQ, hzA⟩
    exact Finset.mem_filter.mpr ⟨hzQ, clusterRep (gridBox t x z ∩ Φ),
      clusterRep_mem (mem_outerBoxIndices_iff.mp hzQ), (rescaledPoint_mem_iff_of_ne_zero hc).mp hzA⟩
/-- `ℝ≥0∞`-valued `P_n(A)` / `Q_n(A)` sandwich (Section 5, L1217–1219) for `boxClusterMeasure`. -/
theorem boxClusterMeasure_sandwich_ennreal {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (Φ : Finset (Fin d → ℤ)) {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0) {A : Set (Fin d → ℝ)}
    (hA : Bornology.IsBounded A) :
    (by classical exact (((innerBoxIndices t x (scaledLatticeFinset c A)).filter fun z ↦
        (gridBox t x z ∩ Φ).Nonempty).card : ℝ≥0∞)) ≤
        (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)) A ∧
      (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)) A ≤
        (by classical exact (((outerBoxIndices t x (scaledLatticeFinset c A)).filter fun z ↦
          (gridBox t x z ∩ Φ).Nonempty).card : ℝ≥0∞)) := by
  classical
  rw [boxClusterMeasure_apply]
  refine ⟨Nat.cast_le.mpr (Finset.card_le_card fun z hz ↦ ?_),
    Nat.cast_le.mpr (Finset.card_le_card fun z hz ↦ ?_)⟩
  · rcases Finset.mem_filter.mp hz with ⟨hzP, hne⟩
    exact Finset.mem_filter.mpr ⟨mem_outerBoxIndices_iff.mpr hne,
      (mem_scaledLatticeFinset_iff_rescaledPoint hc hA).mp
        ((mem_innerBoxIndices_iff ht).mp hzP (Finset.mem_inter.mp (clusterRep_mem hne)).1)⟩
  · rcases Finset.mem_filter.mp hz with ⟨hzQ, hzA⟩
    have hne := mem_outerBoxIndices_iff.mp hzQ
    exact Finset.mem_filter.mpr ⟨mem_outerBoxIndices_iff.mpr ⟨clusterRep (gridBox t x z ∩ Φ),
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (clusterRep_mem hne)).1,
        (mem_scaledLatticeFinset_iff_rescaledPoint hc hA).mpr hzA⟩⟩, hne⟩
/-- Real-valued `P_n(A)` / `Q_n(A)` sandwich (Section 5, L1217–1219) for `boxClusterMeasure`. -/
theorem boxClusterMeasure_sandwich {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (Φ : Finset (Fin d → ℤ)) {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0) {A : Set (Fin d → ℝ)}
    (hA : Bornology.IsBounded A) :
    (by classical exact (((innerBoxIndices t x (scaledLatticeFinset c A)).filter fun z ↦
        (gridBox t x z ∩ Φ).Nonempty).card : ℝ)) ≤
        (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)).real A ∧
      (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)).real A ≤
        (by classical exact (((outerBoxIndices t x (scaledLatticeFinset c A)).filter fun z ↦
          (gridBox t x z ∩ Φ).Nonempty).card : ℝ)) := by
  rcases boxClusterMeasure_sandwich_ennreal ht x Φ hc hA with ⟨hlo, hhi⟩
  rw [boxClusterMeasure_apply] at hlo hhi; rw [boxClusterMeasure_real_apply]
  exact ⟨Nat.cast_le.mpr (Nat.cast_le.mp hlo), Nat.cast_le.mpr (Nat.cast_le.mp hhi)⟩
/-- Void-event upper implication: if no outer box `z ∈ Q_n(A)` meets `Φ`, then
`boxClusterMeasure` assigns mass `0` to `A`. -/
lemma boxClusterMeasure_eq_zero_of_forall_outerBox_empty {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ)) {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0)
    {A : Set (Fin d → ℝ)} (hA : Bornology.IsBounded A)
    (hempty : ∀ z ∈ outerBoxIndices t x (scaledLatticeFinset c A), gridBox t x z ∩ Φ = ∅) :
    (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)) A = 0 := by
  have hhi := (boxClusterMeasure_sandwich_ennreal ht x Φ hc hA).2
  have hzero : ((outerBoxIndices t x (scaledLatticeFinset c A)).filter fun z ↦
      (gridBox t x z ∩ Φ).Nonempty).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z hz; simp [hempty z hz]
  rw [hzero, Nat.cast_zero] at hhi; exact le_antisymm hhi bot_le
/-- Void-event lower implication: if `boxClusterMeasure` assigns mass `0` to `A`, then no inner
box `z ∈ P_n(A)` meets `Φ`. -/
lemma forall_innerBox_empty_of_boxClusterMeasure_eq_zero {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ)) {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0)
    {A : Set (Fin d → ℝ)} (hA : Bornology.IsBounded A)
    (hzero : (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)) A = 0) :
    ∀ z ∈ innerBoxIndices t x (scaledLatticeFinset c A), gridBox t x z ∩ Φ = ∅ := by
  have hlo := (boxClusterMeasure_sandwich_ennreal ht x Φ hc hA).1
  rw [hzero, nonpos_iff_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at hlo
  intro z hz; exact Finset.not_nonempty_iff_eq_empty.mp (hlo hz)
/-- Whenever no boundary box `z ∈ Q_n(A) \ P_n(A)` intersects `Φ`, `boxClusterMeasure` and
`boxClusterSetCount` coincide on `A`. -/
theorem boxClusterMeasure_eq_boxClusterSetCount_of_no_boundary {t : Fin d → ℕ}
    (ht : ∀ l, 0 < t l) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ)) {c : Fin d → ℝ}
    (hc : ∀ l, c l ≠ 0) {A : Set (Fin d → ℝ)} (hA : Bornology.IsBounded A)
    (hbdry : ∀ z ∈ outerBoxIndices t x (scaledLatticeFinset c A) \
      innerBoxIndices t x (scaledLatticeFinset c A), ¬ (gridBox t x z ∩ Φ).Nonempty) :
    (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)).real A =
      (boxClusterSetCount t x Φ c A : ℝ) := by
  let D_A := scaledLatticeFinset c A
  have heq : ((innerBoxIndices t x D_A).filter fun z ↦ (gridBox t x z ∩ Φ).Nonempty) =
      ((outerBoxIndices t x D_A).filter fun z ↦ (gridBox t x z ∩ Φ).Nonempty) := by
    ext z; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hzP, hne⟩ ↦ ⟨innerBoxIndices_subset_outerBoxIndices t x D_A hzP, hne⟩,
      fun ⟨hzQ, hne⟩ ↦ ⟨by_contra fun hznotP ↦
        hbdry z (Finset.mem_sdiff.mpr ⟨hzQ, hznotP⟩) hne, hne⟩⟩
  rcases boxClusterMeasure_sandwich ht x Φ hc hA with ⟨hmlo, hmhi⟩
  rcases boxClusterSetCount_sandwich ht x Φ c hA with ⟨hslo, hshi⟩
  have hcard : (((innerBoxIndices t x D_A).filter fun z ↦
      (gridBox t x z ∩ Φ).Nonempty).card : ℝ) = (((outerBoxIndices t x D_A).filter fun z ↦
      (gridBox t x z ∩ Φ).Nonempty).card : ℝ) := by exact_mod_cast congrArg Finset.card heq
  have hslo' : (((innerBoxIndices t x D_A).filter fun z ↦
      (gridBox t x z ∩ Φ).Nonempty).card : ℝ) ≤ (boxClusterSetCount t x Φ c A : ℝ) := by
    exact_mod_cast hslo
  have hshi' : (boxClusterSetCount t x Φ c A : ℝ) ≤ (((outerBoxIndices t x D_A).filter fun z ↦
      (gridBox t x z ∩ Φ).Nonempty).card : ℝ) := by exact_mod_cast hshi
  linarith

end BoxClusters

/-! ### 3. Proximity-Cluster Partition, Counting Functions, and Measure -/

section ProximityClusters

variable {d : ℕ}

/-- Proximity adjacency relation `|u_l - v_l| < t_l` for all `l` (equivalently
`‖t⁻¹ (u - v)‖ < 1` when `∀ l, 0 < t l`). -/
def IsProxAdj (t : Fin d → ℕ) (u v : Fin d → ℤ) : Prop := ∀ l : Fin d, |u l - v l| < (t l : ℤ)
/-- Definitional unfolding of `IsProxAdj`. -/
lemma isProxAdj_def (t : Fin d → ℕ) (u v : Fin d → ℤ) :
    IsProxAdj t u v = ∀ l : Fin d, |u l - v l| < (t l : ℤ) := by rfl
@[simp, grind =]
lemma isProxAdj_iff {t : Fin d → ℕ} {u v : Fin d → ℤ} :
    IsProxAdj t u v ↔ ∀ l : Fin d, |u l - v l| < (t l : ℤ) := by rfl
/-- `IsProxAdj t u v` is equivalent to `‖t⁻¹ (u - v)‖ < 1` whenever `∀ l, 0 < t l`. -/
theorem isProxAdj_iff_norm_lt_one {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) {u v : Fin d → ℤ} :
    IsProxAdj t u v ↔ ‖(fun l : Fin d ↦ ((u l - v l : ℤ) : ℝ) / (t l : ℝ))‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one, isProxAdj_iff]; refine forall_congr' fun l ↦ ?_
  have htp : (0 : ℝ) < (t l : ℝ) := Nat.cast_pos.mpr (ht l)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos htp, div_lt_one htp]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
/-- Reflexivity of `IsProxAdj t` when `∀ l, 0 < t l`. -/
lemma IsProxAdj.refl {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (u : Fin d → ℤ) : IsProxAdj t u u :=
  fun l ↦ by simpa using ht l
/-- Symmetry of `IsProxAdj t`. -/
lemma IsProxAdj.symm {t : Fin d → ℕ} {u v : Fin d → ℤ} (h : IsProxAdj t u v) : IsProxAdj t v u :=
  fun l ↦ by simpa [abs_sub_comm] using h l
/-- Any two lattice points in the same grid box `gridBox t x z` are proximity-adjacent. -/
lemma isProxAdj_of_mem_gridBox {t : Fin d → ℕ} {x : Fin d → ℝ} {z u v : Fin d → ℤ}
    (hu : u ∈ gridBox t x z) (hv : v ∈ gridBox t x z) : IsProxAdj t u v := fun l ↦ by
  exact_mod_cast abs_sub_lt_of_mem_gridBox hu hv l
/-- Any point proximity-adjacent to `v ∈ gridBox t x z` lies in
`gridBox t x z ∪ neighborBoxUnion t x z`. -/
lemma mem_gridBox_or_neighborBoxUnion_of_isProxAdj {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    {x : Fin d → ℝ} {z v u : Fin d → ℤ} (hv : v ∈ gridBox t x z) (huv : IsProxAdj t u v) :
    u ∈ gridBox t x z ∪ neighborBoxUnion t x z :=
  mem_gridBox_or_neighborBoxUnion_of_norm_le ht hv fun l ↦ (huv l).le
private lemma reflTransGen_isProxAdj_symm {t : Fin d → ℕ} {Φ : Finset (Fin d → ℤ)}
    {a b : {v // v ∈ Φ}}
    (h : Relation.ReflTransGen (fun x y : {v // v ∈ Φ} ↦ IsProxAdj t x.1 y.1) a b) :
    Relation.ReflTransGen (fun x y : {v // v ∈ Φ} ↦ IsProxAdj t x.1 y.1) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih
/-- Connected-component equivalence relation on `{v // v ∈ Φ}` generated by `IsProxAdj t`. -/
def ProxEquiv (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) : Setoid {v // v ∈ Φ} where
  r a b := Relation.ReflTransGen (fun x y : {v // v ∈ Φ} ↦ IsProxAdj t x.1 y.1) a b
  iseqv := ⟨fun _ ↦ Relation.ReflTransGen.refl, fun h ↦ reflTransGen_isProxAdj_symm h,
    fun h₁ h₂ ↦ Relation.ReflTransGen.trans h₁ h₂⟩
/-- Definitional unfolding of the relation underlying `ProxEquiv`. -/
lemma proxEquiv_rel_def (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (a b : {v // v ∈ Φ}) :
    (ProxEquiv t Φ).r a b =
      Relation.ReflTransGen (fun x y : {v // v ∈ Φ} ↦ IsProxAdj t x.1 y.1) a b := by rfl
/-- The proximity connected component of `u` inside `Φ` (empty if `u ∉ Φ`). -/
def proxComponent (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (u : Fin d → ℤ) :
    Finset (Fin d → ℤ) := by
  classical exact if hu : u ∈ Φ then
    (Φ.attach.filter fun v ↦ (ProxEquiv t Φ).r ⟨u, hu⟩ v).map ⟨Subtype.val, Subtype.val_injective⟩
  else ∅
/-- Definitional unfolding of `proxComponent`. -/
lemma proxComponent_def (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (u : Fin d → ℤ) :
    proxComponent t Φ u = (by classical exact if hu : u ∈ Φ then
      (Φ.attach.filter fun v ↦ (ProxEquiv t Φ).r ⟨u, hu⟩ v).map ⟨Subtype.val, Subtype.val_injective⟩
    else ∅) := by rfl
/-- Membership in `proxComponent t Φ u` for `u ∈ Φ`. -/
lemma mem_proxComponent_iff {t : Fin d → ℕ} {Φ : Finset (Fin d → ℤ)} {u v : Fin d → ℤ}
    (hu : u ∈ Φ) :
    v ∈ proxComponent t Φ u ↔ ∃ hv : v ∈ Φ, (ProxEquiv t Φ).r ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [proxComponent_def]; split_ifs; rw [Finset.mem_map]
  simp only [Finset.mem_filter, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨_, hw⟩, hr, hwv⟩ ↦ hwv ▸ ⟨hw, hr⟩, fun ⟨hv, hr⟩ ↦ ⟨⟨v, hv⟩, hr, rfl⟩⟩
/-- Every `u ∈ Φ` belongs to its own proximity component `proxComponent t Φ u`. -/
lemma self_mem_proxComponent {t : Fin d → ℕ} {Φ : Finset (Fin d → ℤ)} {u : Fin d → ℤ}
    (hu : u ∈ Φ) : u ∈ proxComponent t Φ u :=
  (mem_proxComponent_iff hu).mpr ⟨hu, (ProxEquiv t Φ).iseqv.refl _⟩
/-- Every proximity component is a subset of `Φ`. -/
lemma proxComponent_subset (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (u : Fin d → ℤ) :
    proxComponent t Φ u ⊆ Φ := by
  by_cases hu : u ∈ Φ
  · exact fun _ hv ↦ ((mem_proxComponent_iff hu).mp hv).1
  · rw [proxComponent_def]; split_ifs; exact Finset.empty_subset _
/-- Finite partition `proxClusters t Φ = {𝒞_1, ..., 𝒞_Γ}` of `Φ` into proximity connected
components (Section 4, L709–719). -/
def proxClusters (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) : Finset (Finset (Fin d → ℤ)) := by
  classical exact Φ.image (proxComponent t Φ)
/-- Definitional unfolding of `proxClusters`. -/
lemma proxClusters_def (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) :
    proxClusters t Φ = (by classical exact Φ.image (proxComponent t Φ)) := by rfl
@[simp]
lemma proxClusters_empty (t : Fin d → ℕ) : proxClusters t ∅ = ∅ := by
  classical simp [proxClusters_def]
/-- Property (a): every cluster `K ∈ proxClusters t Φ` is nonempty and satisfies `K ⊆ Φ`. -/
theorem proxClusters_nonempty_and_subset {t : Fin d → ℕ} {Φ K : Finset (Fin d → ℤ)}
    (hK : K ∈ proxClusters t Φ) : K.Nonempty ∧ K ⊆ Φ := by
  rcases Finset.mem_image.mp hK with ⟨u, hu, rfl⟩
  exact ⟨⟨u, self_mem_proxComponent hu⟩, proxComponent_subset t Φ u⟩
/-- Property (b1): distinct proximity clusters are pairwise disjoint. -/
theorem proxClusters_pairwise_disjoint (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) :
    ∀ K₁ ∈ proxClusters t Φ, ∀ K₂ ∈ proxClusters t Φ, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
  intro K₁ hK₁ K₂ hK₂ hne
  rcases Finset.mem_image.mp hK₁ with ⟨u₁, hu₁, rfl⟩
  rcases Finset.mem_image.mp hK₂ with ⟨u₂, hu₂, rfl⟩
  rw [Finset.disjoint_left]; intro w hwu₁ hwu₂
  rcases (mem_proxComponent_iff hu₁).mp hwu₁ with ⟨_, hr₁⟩
  rcases (mem_proxComponent_iff hu₂).mp hwu₂ with ⟨_, hr₂⟩
  have h12 := (ProxEquiv t Φ).iseqv.trans hr₁ ((ProxEquiv t Φ).iseqv.symm hr₂)
  apply hne; ext z; rw [mem_proxComponent_iff hu₁, mem_proxComponent_iff hu₂]
  exact ⟨fun ⟨hz, hr⟩ ↦ ⟨hz, (ProxEquiv t Φ).iseqv.trans ((ProxEquiv t Φ).iseqv.symm h12) hr⟩,
    fun ⟨hz, hr⟩ ↦ ⟨hz, (ProxEquiv t Φ).iseqv.trans h12 hr⟩⟩
/-- Property (b2): the union of all proximity clusters equals `Φ`. -/
theorem biUnion_proxClusters (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) :
    (proxClusters t Φ).biUnion id = Φ := by
  ext v; simp only [Finset.mem_biUnion, id_eq, proxClusters_def, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨u, _, rfl⟩, hv⟩ ↦ proxComponent_subset t Φ u hv,
    fun hv ↦ ⟨proxComponent t Φ v, ⟨v, hv, rfl⟩, self_mem_proxComponent hv⟩⟩
/-- Property (c): any `u ∈ K ∈ proxClusters t Φ` and `v ∈ Φ \ K` satisfy
`∃ l, (t l : ℤ) ≤ |u l - v l|`. -/
theorem proxClusters_separated {t : Fin d → ℕ} {Φ K : Finset (Fin d → ℤ)}
    (hK : K ∈ proxClusters t Φ) {u v : Fin d → ℤ} (hu : u ∈ K) (hv : v ∈ Φ \ K) :
    ∃ l : Fin d, (t l : ℤ) ≤ |u l - v l| := by
  rcases Finset.mem_image.mp hK with ⟨w, hw, rfl⟩
  rcases (mem_proxComponent_iff hw).mp hu with ⟨_, hwu⟩
  rcases Finset.mem_sdiff.mp hv with ⟨hvΦ, hvnot⟩; by_contra hlt; push Not at hlt
  exact hvnot ((mem_proxComponent_iff hw).mpr
    ⟨hvΦ, (ProxEquiv t Φ).iseqv.trans hwu (Relation.ReflTransGen.single hlt)⟩)
/-- Norm version of property (c) (L715): `1 ≤ ‖t⁻¹ (u - v)‖` for `u ∈ K` and `v ∈ Φ \ K`. -/
theorem proxClusters_separated_norm {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    {Φ K : Finset (Fin d → ℤ)} (hK : K ∈ proxClusters t Φ) {u v : Fin d → ℤ} (hu : u ∈ K)
    (hv : v ∈ Φ \ K) : 1 ≤ ‖(fun l : Fin d ↦ ((u l - v l : ℤ) : ℝ) / (t l : ℝ))‖ := by
  by_contra hlt; push Not at hlt; obtain ⟨l, hl⟩ := proxClusters_separated hK hu hv
  exact not_lt.mpr hl ((isProxAdj_iff_norm_lt_one ht).mpr hlt l)
/-- Property (d): every cluster `K ∈ proxClusters t Φ` is connected by `IsProxAdj t` chains
staying inside `K`. -/
theorem proxClusters_connected {t : Fin d → ℕ} {Φ K : Finset (Fin d → ℤ)}
    (hK : K ∈ proxClusters t Φ) {u v : Fin d → ℤ} (hu : u ∈ K) (hv : v ∈ K) :
    Relation.ReflTransGen (fun a b : {w // w ∈ K} ↦ IsProxAdj t a.1 b.1) ⟨u, hu⟩ ⟨v, hv⟩ := by
  rcases Finset.mem_image.mp hK with ⟨w, hw, rfl⟩
  rcases (mem_proxComponent_iff hw).mp hu with ⟨huΦ, hwu⟩
  rcases (mem_proxComponent_iff hw).mp hv with ⟨hvΦ, hwv⟩
  have hlift : ∀ {b : {z // z ∈ Φ}}, (ProxEquiv t Φ).r ⟨u, huΦ⟩ b →
      ∀ hbK : b.1 ∈ proxComponent t Φ w,
        Relation.ReflTransGen (fun x y : {z // z ∈ proxComponent t Φ w} ↦ IsProxAdj t x.1 y.1)
          ⟨u, hu⟩ ⟨b.1, hbK⟩ := by
    intro b hpath; induction hpath with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail b c hpath_ub hstep ih =>
      intro hcK; exact Relation.ReflTransGen.tail
        (ih ((mem_proxComponent_iff hw).mpr ⟨b.2, (ProxEquiv t Φ).iseqv.trans hwu hpath_ub⟩)) hstep
  exact hlift ((ProxEquiv t Φ).iseqv.trans ((ProxEquiv t Φ).iseqv.symm hwu) hwv) hv
/-- Uniqueness of the proximity-cluster partition (Section 4, L719). -/
theorem proxClusters_unique {t : Fin d → ℕ} {Φ : Finset (Fin d → ℤ)}
    {𝒞 : Finset (Finset (Fin d → ℤ))}
    (hne_sub : ∀ K ∈ 𝒞, K.Nonempty ∧ K ⊆ Φ) (hunion : 𝒞.biUnion id = Φ)
    (hsep : ∀ K ∈ 𝒞, ∀ u ∈ K, ∀ v ∈ Φ \ K, ¬ IsProxAdj t u v)
    (hconn : ∀ K ∈ 𝒞, ∀ u (hu : u ∈ K), ∀ v (hv : v ∈ K),
      Relation.ReflTransGen (fun a b : {w // w ∈ K} ↦ IsProxAdj t a.1 b.1) ⟨u, hu⟩ ⟨v, hv⟩) :
    𝒞 = proxClusters t Φ := by
  have hK_eq : ∀ K ∈ 𝒞, ∀ u ∈ K, K = proxComponent t Φ u := by
    intro K hK u hu; have hKsub := (hne_sub K hK).2; have huΦ := hKsub hu
    ext v; rw [mem_proxComponent_iff huΦ]; constructor
    · intro hvK; refine ⟨hKsub hvK, ?_⟩
      have hmap : ∀ {a b : {w // w ∈ K}},
          Relation.ReflTransGen (fun x y : {w // w ∈ K} ↦ IsProxAdj t x.1 y.1) a b →
            (ProxEquiv t Φ).r ⟨a.1, hKsub a.2⟩ ⟨b.1, hKsub b.2⟩ := by
        intro _ _ hp; induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep
      exact hmap (hconn K hK u hu v hvK)
    · rintro ⟨_, hrel⟩
      have hind : ∀ {b : {w // w ∈ Φ}}, (ProxEquiv t Φ).r ⟨u, huΦ⟩ b → b.1 ∈ K := by
        intro _ hp; induction hp with
        | refl => exact hu
        | @tail b c _ hstep ih =>
          by_contra hcnot
          exact hsep K hK b.1 ih c.1 (Finset.mem_sdiff.mpr ⟨c.2, hcnot⟩) hstep
      exact hind hrel
  ext K; constructor
  · intro hK; obtain ⟨u, hu⟩ := (hne_sub K hK).1
    rw [hK_eq K hK u hu, proxClusters_def]; exact Finset.mem_image.mpr ⟨u, (hne_sub K hK).2 hu, rfl⟩
  · intro hK; rcases Finset.mem_image.mp hK with ⟨u, huΦ, rfl⟩
    rcases Finset.mem_biUnion.mp (hunion.symm ▸ huΦ) with ⟨K', hK', huK'⟩
    rwa [← hK_eq K' hK' u huK']
/-- Original-scale proximity-cluster counting function
`\tilde L_n(A) = ∑_{K ∈ proxClusters t Φ} 1_{K ∩ A ≠ ∅}` (Section 4, L753). -/
def proxClusterCount (t : Fin d → ℕ) (Φ A : Finset (Fin d → ℤ)) : ℕ := by
  classical exact ((proxClusters t Φ).filter fun K ↦ (K ∩ A).Nonempty).card
/-- Definitional unfolding of `proxClusterCount`. -/
lemma proxClusterCount_def (t : Fin d → ℕ) (Φ A : Finset (Fin d → ℤ)) :
    proxClusterCount t Φ A =
      (by classical exact ((proxClusters t Φ).filter fun K ↦ (K ∩ A).Nonempty).card) := by rfl
/-- Indicator-sum formula for `proxClusterCount`. -/
lemma proxClusterCount_eq_sum (t : Fin d → ℕ) (Φ A : Finset (Fin d → ℤ)) :
    proxClusterCount t Φ A =
      ∑ K ∈ proxClusters t Φ, if (K ∩ A).Nonempty then 1 else 0 := by
  classical simp [proxClusterCount_def, Finset.sum_boole]
/-- `proxClusterCount t Φ A = 0` iff `Φ` and `A` are disjoint. -/
lemma proxClusterCount_eq_zero_iff (t : Fin d → ℕ) (Φ A : Finset (Fin d → ℤ)) :
    proxClusterCount t Φ A = 0 ↔ Disjoint Φ A := by
  rw [proxClusterCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.disjoint_left]
  exact ⟨fun h v hvΦ hvA ↦ h (Finset.mem_image.mpr ⟨v, hvΦ, rfl⟩)
      ⟨v, Finset.mem_inter.mpr ⟨self_mem_proxComponent hvΦ, hvA⟩⟩,
    fun h _ hK ⟨v, hv⟩ ↦ h ((proxClusters_nonempty_and_subset hK).2 (Finset.mem_inter.mp hv).1)
      (Finset.mem_inter.mp hv).2⟩
/-- Deterministic bound `\tilde L_n(A) ≤ L_n(A)` whenever `∀ l, 0 < t l`. -/
theorem proxClusterCount_le_boxClusterCount {t : Fin d → ℕ} (ht : ∀ l, 0 < t l) (x : Fin d → ℝ)
    (Φ A : Finset (Fin d → ℤ)) : proxClusterCount t Φ A ≤ boxClusterCount t x Φ A := by
  rw [proxClusterCount_def, boxClusterCount_def]
  let f : Finset (Fin d → ℤ) → Fin d → ℤ := fun K ↦ gridBoxIndex t x (clusterRep (K ∩ A))
  refine Finset.card_le_card_of_injOn f (fun K hK ↦ ?_) (fun K₁ hK₁ K₂ hK₂ hEq ↦ ?_)
  · rcases Finset.mem_filter.mp hK with ⟨hKC, hne⟩
    rcases Finset.mem_inter.mp (clusterRep_mem hne) with ⟨hvK, hvA⟩
    have hvΦ := (proxClusters_nonempty_and_subset hKC).2 hvK
    have hvJ : clusterRep (K ∩ A) ∈ gridBox t x (f K) :=
      (mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl
    exact Finset.mem_filter.mpr ⟨mem_outerBoxIndices_iff.mpr ⟨_, Finset.mem_inter.mpr ⟨hvJ, hvΦ⟩⟩,
      ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvJ, hvΦ⟩, hvA⟩⟩⟩
  · rcases Finset.mem_filter.mp hK₁ with ⟨hK₁C, hne₁⟩
    rcases Finset.mem_filter.mp hK₂ with ⟨hK₂C, hne₂⟩; by_contra hne
    have hv₁ := Finset.mem_inter.mp (clusterRep_mem hne₁)
    have hv₂ := Finset.mem_inter.mp (clusterRep_mem hne₂)
    have hJ₂ : clusterRep (K₂ ∩ A) ∈ gridBox t x (f K₁) :=
      hEq ▸ (mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl
    have hadj := isProxAdj_of_mem_gridBox ((mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl) hJ₂
    obtain ⟨l, hl⟩ := proxClusters_separated hK₁C hv₁.1 (Finset.mem_sdiff.mpr
      ⟨(proxClusters_nonempty_and_subset hK₂C).2 hv₂.1,
       Finset.disjoint_right.mp (proxClusters_pairwise_disjoint t Φ K₁ hK₁C K₂ hK₂C hne) hv₂.1⟩)
    exact not_lt.mpr hl (hadj l)
/-- Literal rescaled proximity-cluster counting set function (Section 4, L722):
`\tilde N_n(A) = ∑_{K ∈ proxClusters t Φ} 1_{K ∩ c A ≠ ∅}`. -/
def proxClusterSetCount (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ)
    (A : Set (Fin d → ℝ)) : ℕ := by
  classical exact ((proxClusters t Φ).filter fun K ↦
    ∃ v ∈ K, (fun l ↦ (v l : ℝ)) ∈ coordScale c A).card
/-- Definitional unfolding of `proxClusterSetCount`. -/
lemma proxClusterSetCount_def (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ)
    (A : Set (Fin d → ℝ)) :
    proxClusterSetCount t Φ c A = (by classical
      exact ((proxClusters t Φ).filter fun K ↦
        ∃ v ∈ K, (fun l ↦ (v l : ℝ)) ∈ coordScale c A).card) := by rfl
/-- Indicator-sum formula for `proxClusterSetCount`. -/
lemma proxClusterSetCount_eq_sum (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ)
    (A : Set (Fin d → ℝ)) :
    proxClusterSetCount t Φ c A = (by classical
      exact ∑ K ∈ proxClusters t Φ,
        if ∃ v ∈ K, (fun l ↦ (v l : ℝ)) ∈ coordScale c A then 1 else 0) := by
  classical simp [proxClusterSetCount_def, Finset.sum_boole]
/-- For bounded `A ⊆ ℝ^d`, `proxClusterSetCount t Φ c A = proxClusterCount t Φ (c A ∩ ℤ^d)`. -/
lemma proxClusterSetCount_eq_proxClusterCount (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) {A : Set (Fin d → ℝ)} (hA : Bornology.IsBounded A) :
    proxClusterSetCount t Φ c A = proxClusterCount t Φ (scaledLatticeFinset c A) := by
  classical
  rw [proxClusterSetCount_def, proxClusterCount_def]; congr 1; ext K
  simp only [Finset.mem_filter, Finset.Nonempty, Finset.mem_inter, mem_scaledLatticeFinset_iff hA]
/-- `proxClusterSetCount t Φ c A = 0` iff no point of `Φ` lies in `c A`. -/
lemma proxClusterSetCount_eq_zero_iff (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ)
    (A : Set (Fin d → ℝ)) :
    proxClusterSetCount t Φ c A = 0 ↔ ∀ v ∈ Φ, (fun l ↦ (v l : ℝ)) ∉ coordScale c A := by
  classical
  rw [proxClusterSetCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h v hvΦ hvA ↦
      h (Finset.mem_image.mpr ⟨v, hvΦ, rfl⟩) ⟨v, self_mem_proxComponent hvΦ, hvA⟩,
    fun h _ hK ⟨v, hvK, hvA⟩ ↦ h v ((proxClusters_nonempty_and_subset hK).2 hvK) hvA⟩
/-- Deterministic bound `\tilde N_n(A) ≤ N_n(A)` whenever `∀ l, 0 < t l`. -/
theorem proxClusterSetCount_le_boxClusterSetCount {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    proxClusterSetCount t Φ c A ≤ boxClusterSetCount t x Φ c A := by
  classical
  let A_Φ : Finset (Fin d → ℤ) := Φ.filter fun v ↦ (fun l ↦ (v l : ℝ)) ∈ coordScale c A
  have h1 : proxClusterSetCount t Φ c A = proxClusterCount t Φ A_Φ := by
    rw [proxClusterSetCount_def, proxClusterCount_def]; congr 1; ext K
    simp only [Finset.mem_filter, Finset.Nonempty, Finset.mem_inter, A_Φ]
    exact and_congr_right fun hK ↦
      ⟨fun ⟨v, hvK, hvA⟩ ↦ ⟨v, hvK, (proxClusters_nonempty_and_subset hK).2 hvK, hvA⟩,
       fun ⟨v, hvK, _, hvA⟩ ↦ ⟨v, hvK, hvA⟩⟩
  have h2 : boxClusterSetCount t x Φ c A = boxClusterCount t x Φ A_Φ := by
    rw [boxClusterSetCount_def, boxClusterCount_def]; congr 1; ext z
    simp only [Finset.mem_filter, Finset.Nonempty, Finset.mem_inter, A_Φ]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨v, ⟨hvJ, hvΦ⟩, hvA⟩ ↦ ⟨v, ⟨hvJ, hvΦ⟩, hvΦ, hvA⟩,
       fun ⟨v, ⟨hvJ, hvΦ⟩, _, hvA⟩ ↦ ⟨v, ⟨hvJ, hvΦ⟩, hvA⟩⟩
  rw [h1, h2]; exact proxClusterCount_le_boxClusterCount ht x Φ A_Φ
/-- Canonical `LocallyFiniteMeasure (Fin d → ℝ)` representative of `\tilde N_n`: places a unit
Dirac mass at `c⁻¹ (clusterRep K)` for each `K ∈ proxClusters t Φ`. -/
def proxClusterMeasure (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ) :
    LocallyFiniteMeasure (Fin d → ℝ) :=
  ∑ K ∈ proxClusters t Φ, LocallyFiniteMeasure.dirac (rescaledPoint c (clusterRep K))
/-- Definitional unfolding of `proxClusterMeasure`. -/
lemma proxClusterMeasure_def (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ) :
    proxClusterMeasure t Φ c =
      ∑ K ∈ proxClusters t Φ, LocallyFiniteMeasure.dirac (rescaledPoint c (clusterRep K)) := by rfl
/-- Underlying `Measure (Fin d → ℝ)` of `proxClusterMeasure`. -/
lemma toMeasure_proxClusterMeasure (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ) :
    ((proxClusterMeasure t Φ c : LocallyFiniteMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) =
      ∑ K ∈ proxClusters t Φ, Measure.dirac (rescaledPoint c (clusterRep K)) := by
  rw [proxClusterMeasure_def, LocallyFiniteMeasure.toMeasure_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ LocallyFiniteMeasure.toMeasure_dirac _
/-- Evaluation of `proxClusterMeasure` on any set `A ⊆ ℝ^d` in `ℝ≥0∞`. -/
lemma proxClusterMeasure_apply (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ)
    (A : Set (Fin d → ℝ)) :
    (proxClusterMeasure t Φ c : Measure (Fin d → ℝ)) A = (by classical
      exact (((proxClusters t Φ).filter fun K ↦ rescaledPoint c (clusterRep K) ∈ A).card :
        ℝ≥0∞)) := by
  rw [toMeasure_proxClusterMeasure]; exact sum_dirac_apply _ _ A
/-- Real-valued evaluation of `proxClusterMeasure` on any set `A ⊆ ℝ^d`. -/
lemma proxClusterMeasure_real_apply (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ)) (c : Fin d → ℝ)
    (A : Set (Fin d → ℝ)) :
    (proxClusterMeasure t Φ c : Measure (Fin d → ℝ)).real A = (by classical
      exact (((proxClusters t Φ).filter fun K ↦ rescaledPoint c (clusterRep K) ∈ A).card : ℝ)) := by
  rw [Measure.real, proxClusterMeasure_apply, ENNReal.toReal_natCast]
/-- `proxClusterMeasure` is integer-valued on half-open boxes (`IsIntValuedOnBoxes`). -/
theorem isIntValuedOnBoxes_proxClusterMeasure (t : Fin d → ℕ) (Φ : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) :
    IsIntValuedOnBoxes (proxClusterMeasure t Φ c : Measure (Fin d → ℝ)) := by
  rw [toMeasure_proxClusterMeasure]; exact isIntValuedOnBoxes_sum_dirac _ _
/-- When `Φ ⊆ c C ∩ ℤ^d` (`C` bounded, `∀ l, c l ≠ 0`), `proxClusterMeasure` is supported on `C`. -/
theorem proxClusterMeasure_compl_eq_zero {t : Fin d → ℕ} {Φ : Finset (Fin d → ℤ)}
    {c : Fin d → ℝ} (hc : ∀ l, c l ≠ 0) {C : Set (Fin d → ℝ)} (hC : Bornology.IsBounded C)
    (hΦ : Φ ⊆ scaledLatticeFinset c C) :
    (proxClusterMeasure t Φ c : Measure (Fin d → ℝ)) Cᶜ = 0 := by
  rw [toMeasure_proxClusterMeasure]
  exact sum_dirac_compl_eq_zero _ _ fun K hK ↦
    let ⟨hne, hsub⟩ := proxClusters_nonempty_and_subset hK
    (mem_scaledLatticeFinset_iff_rescaledPoint hc hC).mp (hΦ (hsub (clusterRep_mem hne)))
/-- Measurability of `ω ↦ proxClusterMeasure t (exceedanceSet D (X · ω) u) c`. -/
theorem measurable_proxClusterMeasure {Ω : Type*} [MeasurableSpace Ω] (t : Fin d → ℕ)
    {D : Finset (Fin d → ℤ)} {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ v ∈ D, Measurable (X v))
    (u : ℝ) (c : Fin d → ℝ) :
    Measurable fun ω ↦ proxClusterMeasure t (exceedanceSet D (fun v ↦ X v ω) u) c :=
  measurable_comp_exceedanceSet hX u fun Φ ↦ proxClusterMeasure t Φ c

end ProximityClusters

/-! ### 4. Single-Box Isolation Coupling and Vague-Convergence Transfer -/

section CouplingAndTransfer

variable {d : ℕ}

/-- Isolation event `E_n`: no occupied grid box `J_z^{t,x}` (`z ∈ outerBoxIndices t x Φ`) has a
neighboring grid box in `\overline B_z^n` that also contains an exceedance in `Φ`. -/
def NoAdjacentBoxExceedance (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ)) : Prop :=
  ∀ z ∈ outerBoxIndices t x Φ,
    ¬ ((gridBox t x z ∩ Φ).Nonempty ∧ (neighborBoxUnion t x z ∩ Φ).Nonempty)
/-- Definitional unfolding of `NoAdjacentBoxExceedance`. -/
lemma noAdjacentBoxExceedance_def (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ)) :
    NoAdjacentBoxExceedance t x Φ =
      ∀ z ∈ outerBoxIndices t x Φ,
        ¬ ((gridBox t x z ∩ Φ).Nonempty ∧ (neighborBoxUnion t x z ∩ Φ).Nonempty) := by rfl
@[simp, grind =]
lemma noAdjacentBoxExceedance_iff {t : Fin d → ℕ} {x : Fin d → ℝ} {Φ : Finset (Fin d → ℤ)} :
    NoAdjacentBoxExceedance t x Φ ↔
      ∀ z ∈ outerBoxIndices t x Φ,
        ¬ ((gridBox t x z ∩ Φ).Nonempty ∧ (neighborBoxUnion t x z ∩ Φ).Nonempty) := by rfl
/-- Equivalent disjointness characterization of `NoAdjacentBoxExceedance`. -/
lemma noAdjacentBoxExceedance_iff_disjoint {t : Fin d → ℕ} {x : Fin d → ℝ}
    {Φ : Finset (Fin d → ℤ)} :
    NoAdjacentBoxExceedance t x Φ ↔
      ∀ z ∈ outerBoxIndices t x Φ, Disjoint (neighborBoxUnion t x z) Φ := by
  simp only [noAdjacentBoxExceedance_iff, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.not_nonempty_iff_eq_empty]
  exact forall_congr' fun z ↦ ⟨fun h hz hne ↦ h hz ⟨mem_outerBoxIndices_iff.mp hz, hne⟩,
    fun h hz ⟨_, hne⟩ ↦ h hz hne⟩
private lemma boxClusterMap_injOn (t : Fin d → ℕ) (x : Fin d → ℝ) (Φ : Finset (Fin d → ℤ)) :
    Set.InjOn (fun z ↦ gridBox t x z ∩ Φ) (outerBoxIndices t x Φ) := by
  intro z₁ hz₁ z₂ hz₂ hEq; dsimp only at hEq
  obtain ⟨u, hu₁⟩ := mem_outerBoxIndices_iff.mp hz₁; have hu₂ : u ∈ gridBox t x z₂ ∩ Φ := hEq ▸ hu₁
  by_contra hne
  exact (pairwise_disjoint_gridBox t x hne).notMem_of_mem_left_finset
    (Finset.mem_inter.mp hu₁).1 (Finset.mem_inter.mp hu₂).1
/-- Deterministic coupling (a): under `NoAdjacentBoxExceedance`, the proximity clusters of `Φ`
are precisely the nonempty grid-box intersections `J_z^{t,x} ∩ Φ` for `z ∈ outerBoxIndices`. -/
theorem proxClusters_eq_boxClusters_of_noAdjacentBoxExceedance {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    {x : Fin d → ℝ} {Φ : Finset (Fin d → ℤ)} (hno : NoAdjacentBoxExceedance t x Φ) :
    proxClusters t Φ =
      (by classical exact (outerBoxIndices t x Φ).image fun z ↦ gridBox t x z ∩ Φ) := by
  symm; refine proxClusters_unique ?_ ?_ ?_ ?_
  · intro K hK; rcases Finset.mem_image.mp hK with ⟨z, hz, rfl⟩
    exact ⟨mem_outerBoxIndices_iff.mp hz, Finset.inter_subset_right⟩
  · ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    refine ⟨fun ⟨_, ⟨_, _, rfl⟩, hv⟩ ↦ (Finset.mem_inter.mp hv).2, fun hvΦ ↦ ?_⟩
    have hvJ : v ∈ gridBox t x (gridBoxIndex t x v) := (mem_gridBox_iff_eq_gridBoxIndex ht).mpr rfl
    exact ⟨gridBox t x (gridBoxIndex t x v) ∩ Φ,
      ⟨_, mem_outerBoxIndices_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨hvJ, hvΦ⟩⟩, rfl⟩,
      Finset.mem_inter.mpr ⟨hvJ, hvΦ⟩⟩
  · intro K hK u hu v hv hadj
    rcases Finset.mem_image.mp hK with ⟨z, hz, rfl⟩
    rcases Finset.mem_inter.mp hu with ⟨huJ, huΦ⟩; rcases Finset.mem_sdiff.mp hv with ⟨hvΦ, hvnot⟩
    rcases Finset.mem_union.mp (mem_gridBox_or_neighborBoxUnion_of_isProxAdj ht huJ hadj.symm) with
      hvJ | hvnb
    · exact hvnot (Finset.mem_inter.mpr ⟨hvJ, hvΦ⟩)
    · exact hno z hz ⟨⟨u, Finset.mem_inter.mpr ⟨huJ, huΦ⟩⟩, ⟨v, Finset.mem_inter.mpr ⟨hvnb, hvΦ⟩⟩⟩
  · intro K hK u hu v hv; rcases Finset.mem_image.mp hK with ⟨_, _, rfl⟩
    exact Relation.ReflTransGen.single
      (isProxAdj_of_mem_gridBox (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1)
/-- Deterministic coupling (b): under `NoAdjacentBoxExceedance`, `\tilde L_n(A) = L_n(A)`. -/
theorem proxClusterCount_eq_boxClusterCount_of_noAdjacentBoxExceedance {t : Fin d → ℕ}
    (ht : ∀ l, 0 < t l) {x : Fin d → ℝ} {Φ : Finset (Fin d → ℤ)}
    (hno : NoAdjacentBoxExceedance t x Φ) (A : Finset (Fin d → ℤ)) :
    proxClusterCount t Φ A = boxClusterCount t x Φ A := by
  rw [proxClusterCount_def, boxClusterCount_def,
    proxClusters_eq_boxClusters_of_noAdjacentBoxExceedance ht hno, Finset.filter_image]
  exact Finset.card_image_of_injOn ((boxClusterMap_injOn t x Φ).mono (Finset.filter_subset _ _))
/-- Deterministic coupling (c): under `NoAdjacentBoxExceedance`, `\tilde N_n(A) = N_n(A)`. -/
theorem proxClusterSetCount_eq_boxClusterSetCount_of_noAdjacentBoxExceedance {t : Fin d → ℕ}
    (ht : ∀ l, 0 < t l) {x : Fin d → ℝ} {Φ : Finset (Fin d → ℤ)}
    (hno : NoAdjacentBoxExceedance t x Φ) (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) :
    proxClusterSetCount t Φ c A = boxClusterSetCount t x Φ c A := by
  classical
  rw [proxClusterSetCount_def, boxClusterSetCount_def,
    proxClusters_eq_boxClusters_of_noAdjacentBoxExceedance ht hno, Finset.filter_image]
  exact Finset.card_image_of_injOn ((boxClusterMap_injOn t x Φ).mono (Finset.filter_subset _ _))
/-- Deterministic coupling (d): under `NoAdjacentBoxExceedance`,
`proxClusterMeasure t Φ c = boxClusterMeasure t x Φ c` as `LocallyFiniteMeasure (Fin d → ℝ)`. -/
theorem proxClusterMeasure_eq_boxClusterMeasure_of_noAdjacentBoxExceedance {t : Fin d → ℕ}
    (ht : ∀ l, 0 < t l) {x : Fin d → ℝ} {Φ : Finset (Fin d → ℤ)}
    (hno : NoAdjacentBoxExceedance t x Φ) (c : Fin d → ℝ) :
    proxClusterMeasure t Φ c = boxClusterMeasure t x Φ c := by
  rw [proxClusterMeasure_def, boxClusterMeasure_def,
    proxClusters_eq_boxClusters_of_noAdjacentBoxExceedance ht hno]
  exact Finset.sum_image fun _ hz₁ _ hz₂ hEq ↦ boxClusterMap_injOn t x Φ hz₁ hz₂ hEq
/-- Weak-convergence transfer under vanishing disagreement probability: if `ξ n` and `ξ' n` are
measurable random elements in a topological measurable space `Y` (e.g.,
`LocallyFiniteMeasure (Fin d → ℝ)`) with `(P n).real {ω | ξ n ω ≠ ξ' n ω} → 0` and the laws of
`ξ n` converge weakly to `μ`, then the laws of `ξ' n` also converge weakly to `μ`. -/
theorem tendsto_law_of_ae_ne_tendsto_zero {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ ξ' : (n : ℕ) → Ω n → Y} (hξ : ∀ n, Measurable (ξ n)) (hξ' : ∀ n, Measurable (ξ' n))
    {μ : ProbabilityMeasure Y}
    (hlim : Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) : ProbabilityMeasure Y))
      atTop (𝓝 μ))
    (hne : Tendsto (fun n ↦ (P n).real {ω | ξ n ω ≠ ξ' n ω}) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ' n) : ProbabilityMeasure Y))
      atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim ⊢; intro f
  have hmap (n : ℕ) :
      ∫ y, f y ∂(ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) : Measure Y) =
        ∫ ω, f (ξ n ω) ∂(P n) :=
    integral_map (hξ n).aemeasurable f.continuous.aestronglyMeasurable
  have hmap' (n : ℕ) :
      ∫ y, f y ∂(ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ' n) : Measure Y) =
        ∫ ω, f (ξ' n ω) ∂(P n) :=
    integral_map (hξ' n).aemeasurable f.continuous.aestronglyMeasurable
  have hf_lim := (hlim f).congr hmap; simp_rw [hmap']
  have hdiff : Tendsto (fun n ↦ (∫ ω, f (ξ' n ω) ∂(P n)) - ∫ ω, f (ξ n ω) ∂(P n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := 2 * ‖f‖)).mul hne)
    have hi₁ : Integrable (fun ω ↦ f (ξ n ω)) (P n) :=
      Integrable.of_bound (f.continuous.measurable.comp (hξ n)).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun ω ↦ f.norm_coe_le_norm (ξ n ω))
    have hi₂ : Integrable (fun ω ↦ f (ξ' n ω)) (P n) :=
      Integrable.of_bound (f.continuous.measurable.comp (hξ' n)).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun ω ↦ f.norm_coe_le_norm (ξ' n ω))
    rw [← integral_sub hi₂ hi₁]
    have hpt (ω : Ω n) : ENNReal.ofReal |f (ξ' n ω) - f (ξ n ω)| ≤
        {ω' | ξ n ω' ≠ ξ' n ω'}.indicator (fun _ ↦ ENNReal.ofReal (2 * ‖f‖)) ω := by
      by_cases hEq : ξ n ω = ξ' n ω
      · simp [hEq]
      · rw [Set.indicator_of_mem hEq]; refine ENNReal.ofReal_le_ofReal ?_
        have hle₁ : |f (ξ n ω)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
        have hle₂ : |f (ξ' n ω)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
        linarith [abs_sub (f (ξ' n ω)) (f (ξ n ω))]
    have hlint := (lintegral_mono (μ := P n) hpt).trans (lintegral_indicator_const_le _ _)
    have hint_abs : Integrable (fun ω ↦ |f (ξ' n ω) - f (ξ n ω)|) (P n) := (hi₂.sub hi₁).abs
    rw [← ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _)] at hlint
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P n) _)) hlint
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * ‖f‖)] at hto
    exact abs_integral_le_integral_abs.trans hto
  simpa using hf_lim.add hdiff

end CouplingAndTransfer

/-! ### 5. Section 4 Remark (L783–786): Cluster-Box Geometry for Scaled Sets -/

section ScaledClusterBoxGeometry

variable {d : ℕ}

private def clusterCube (k : ℕ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  coordScale (fun _ ↦ ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹)
    (Set.univ.pi fun l ↦ Set.Ico (z l : ℝ) ((z l : ℝ) + 1))
private lemma mem_clusterCube_iff {k : ℕ} (hk : 0 < k) {z : Fin d → ℤ} {y : Fin d → ℝ} :
    y ∈ clusterCube k z ↔
      ∀ l, (z l : ℝ) / (k : ℝ) ^ ((d : ℝ)⁻¹) ≤ y l ∧
        y l < ((z l : ℝ) + 1) / (k : ℝ) ^ ((d : ℝ)⁻¹) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
  rw [clusterCube, mem_coordScale_iff_of_ne_zero (fun _ ↦ inv_ne_zero hkpos.ne')]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico, div_inv_eq_mul]
  exact forall_congr' fun l ↦ and_congr (by rw [div_le_iff₀ hkpos, mul_comm])
    (by rw [lt_div_iff₀ hkpos, mul_comm])
private lemma volume_clusterCube [NeZero d] {k : ℕ} (hk : 0 < k) (z : Fin d → ℤ) :
    volume (clusterCube (d := d) k z) = ENNReal.ofReal ((k : ℝ)⁻¹) := by
  rw [clusterCube, volume_coordScale, coordProd_def, Finset.prod_const, Finset.card_fin,
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), Real.rpow_one,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)), Real.volume_pi_Ico]
  simp [add_sub_cancel_left]
private lemma volume_real_biUnion_clusterCube [NeZero d] {k : ℕ} (hk : 0 < k)
    (S : Finset (Fin d → ℤ)) :
    volume.real (⋃ z ∈ S, clusterCube (d := d) k z) = (S.card : ℝ) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
  have hdisj : Pairwise (Disjoint on (clusterCube (d := d) k)) := fun z₁ z₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂; apply hne; ext l
    have h1 := (mem_clusterCube_iff hk).mp hy₁ l; have h2 := (mem_clusterCube_iff hk).mp hy₂ l
    have hz1 : z₁ l < z₂ l + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hkpos).mp (h1.1.trans_lt h2.2)
    have hz2 : z₂ l < z₁ l + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hkpos).mp (h2.1.trans_lt h1.2)
    omega
  rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne)
      (fun _ _ ↦ measurableSet_coordScale (fun _ ↦ inv_ne_zero hkpos.ne')
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico))
      (fun z _ ↦ by rw [volume_clusterCube hk z]; exact ENNReal.ofReal_ne_top)]
  simp_rw [Measure.real, volume_clusterCube hk,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg k)),
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
private lemma dist_div_lt_of_mem_clusterCube {k : ℕ} (hk : 0 < k) {z : Fin d → ℤ}
    {x y s : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (hs_lo : ∀ l, r / 2 ≤ s l)
    (hx : x ∈ clusterCube k z) (hy : y ∈ clusterCube k z) :
    dist (fun l ↦ x l / s l) (fun l ↦ y l / s l) < (2 / r) * ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
  rw [dist_pi_lt_iff (by positivity)]; intro l
  have hxl := (mem_clusterCube_iff hk).mp hx l; have hyl := (mem_clusterCube_iff hk).mp hy l
  have hsl : 0 < s l := by linarith [hs_lo l]
  have hstep : ((z l : ℝ) + 1) / (k : ℝ) ^ ((d : ℝ)⁻¹) - (z l : ℝ) / (k : ℝ) ^ ((d : ℝ)⁻¹) =
      ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹ := by rw [← sub_div, add_sub_cancel_left, one_div]
  have hxy : |x l - y l| < ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹ := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hsl]
  calc |x l - y l| / s l < ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹ / s l := div_lt_div_of_pos_right hxy hsl
    _ ≤ ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹ / (r / 2) :=
        div_le_div_of_nonneg_left (inv_nonneg.mpr hkpos.le) (by positivity) (hs_lo l)
    _ = (2 / r) * ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹ := by ring
private lemma rescaledPoint_mem_clusterCube_iff {c : Fin d → ℝ} (hc : ∀ l, 0 < c l) {k : ℕ}
    (hk : 0 < k) {z u : Fin d → ℤ} :
    u ∈ clusterBox c k z ↔ rescaledPoint c u ∈ clusterCube k z := by
  rw [mem_clusterBox_iff, mem_clusterCube_iff hk]; refine forall_congr' fun l ↦ ?_
  rw [clusterSideLength_def, rescaledPoint_apply, le_div_iff₀ (hc l), div_lt_iff₀ (hc l)]
  have h1 : c l / (k : ℝ) ^ ((d : ℝ)⁻¹) * (z l : ℝ) =
      (z l : ℝ) / (k : ℝ) ^ ((d : ℝ)⁻¹) * c l := by ring
  have h2 : c l / (k : ℝ) ^ ((d : ℝ)⁻¹) * ((z l : ℝ) + 1) =
      ((z l : ℝ) + 1) / (k : ℝ) ^ ((d : ℝ)⁻¹) * c l := by ring
  rw [h1, h2]
private lemma volume_real_coordScale_pos {s : Fin d → ℝ} (hs : ∀ l, 0 < s l) (E : Set (Fin d → ℝ)) :
    volume.real (coordScale s E) = coordProd s * volume.real E := by
  rw [Measure.real, Measure.real, volume_coordScale, abs_of_pos (coordProd_pos hs),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (coordProd_pos hs).le]
private lemma volume_eq_interior_closure_of_frontier_zero {B : Set (Fin d → ℝ)}
    (hBfr : volume (frontier B) = 0) :
    volume (interior B) = volume B ∧ volume (closure B) = volume B := by
  have hcl : volume (closure B) ≤ volume (interior B) := calc
    volume (closure B) ≤ volume (interior B ∪ frontier B) := measure_mono fun x hx ↦ by
      by_cases hi : x ∈ interior B <;> [exact Or.inl hi; exact Or.inr ⟨hx, hi⟩]
    _ ≤ volume (interior B) + volume (frontier B) := measure_union_le _ _
    _ = volume (interior B) := by rw [hBfr, add_zero]
  exact ⟨le_antisymm (measure_mono interior_subset) ((measure_mono subset_closure).trans hcl),
    le_antisymm (hcl.trans (measure_mono interior_subset)) (measure_mono subset_closure)⟩
private lemma tendsto_volume_real_of_mono_iInter {s : ℝ → Set (Fin d → ℝ)} {T : Set (Fin d → ℝ)}
    (hmeas : ∀ r, MeasurableSet (s r)) (hmono : ∀ ⦃a b : ℝ⦄, a ≤ b → s a ⊆ s b)
    (hfin : volume (s 1) < ∞) (hTsub : ∀ r > 0, T ⊆ s r)
    (hinter : (⋂ m : ℕ, s (1 / ((m : ℝ) + 1))) = T)
    {δ : ℕ → ℝ} (hδpos : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ volume.real (s (δ k))) atTop (𝓝 (volume.real T)) := by
  have hanti : Antitone fun m : ℕ ↦ s (1 / ((m : ℝ) + 1)) := fun m₁ m₂ hmn ↦
    hmono (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hlim := tendsto_measure_iInter_atTop (fun _ ↦ (hmeas _).nullMeasurableSet) hanti
    ⟨0, by simpa using hfin.ne⟩
  rw [hinter] at hlim
  have hTfin : volume T < ∞ := (measure_mono (hTsub 1 zero_lt_one)).trans_lt hfin
  have hmono_lim : Tendsto (fun m : ℕ ↦ volume.real (s (1 / ((m : ℝ) + 1)))) atTop
      (𝓝 (volume.real T)) := ((ENNReal.tendsto_toReal hTfin.ne).comp hlim).congr fun _ ↦ rfl
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := (hmono_lim.eventually (gt_mem_nhds (by linarith :
    volume.real T < volume.real T + ε))).exists
  filter_upwards [hδ0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))]
    with k hk
  have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hupper := measureReal_mono (hmono hk.le) ((measure_mono (hmono hle1)).trans_lt hfin).ne
  have hlower := measureReal_mono (hTsub (δ k) (hδpos k))
    ((measure_mono (hmono (hk.le.trans hle1))).trans_lt hfin).ne
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
/-- General asymptotic cluster-box count for scaled Jordan-measurable sets `B_n = b_n B ∩ ℤ^d`
under `c_n`-scaled cluster boxes `\tilde J_z^{n,k}` when `0 < b_n ≤ c_n` and `b_n* / c_n* → r > 0`.
Both `liminf_n |clusterInnerBoxes|` and `limsup_n |clusterOuterBoxes|` are asymptotically
`r * vol(B) * k` as `k → ∞`. -/
theorem tendsto_clusterBoxes_scaledLatticeFinset [NeZero d] {B : Set (Fin d → ℝ)}
    (hBb : Bornology.IsBounded B) (hBint : (interior B).Nonempty) (hBfr : volume (frontier B) = 0)
    {c b : ℕ → Fin d → ℝ} (hc : TendstoCoordAtTop c)
    (hb_pos : ∀ n l, 0 < b n l) (hbc : ∀ n l, b n l ≤ c n l)
    {r : ℝ} (hr_pos : 0 < r)
    (hr : Tendsto (fun n ↦ coordProd (b n) / coordProd (c n)) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ ↦
        Filter.liminf (fun n ↦ ((clusterInnerBoxes (c n) k (scaledLatticeFinset (b n) B)).card :
          ℝ≥0∞)) atTop / ENNReal.ofReal (r * volume.real B * (k : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun k : ℕ ↦
        Filter.limsup (fun n ↦ ((clusterOuterBoxes (c n) k (scaledLatticeFinset (b n) B)).card :
          ℝ≥0∞)) atTop / ENNReal.ofReal (r * volume.real B * (k : ℝ))) atTop (𝓝 1) := by
  have hc_pos (n : ℕ) (l : Fin d) : 0 < c n l := (hb_pos n l).trans_le (hbc n l)
  have hvol := volume_eq_interior_closure_of_frontier_zero hBfr
  have hBpos : 0 < volume.real B := ENNReal.toReal_pos
    ((hvol.1 ▸ isOpen_interior.measure_pos volume hBint).ne')
    ((measure_mono subset_closure).trans_lt hBb.closure.measure_lt_top).ne
  let s (n : ℕ) (l : Fin d) : ℝ := b n l / c n l
  have hs_pos (n : ℕ) (l : Fin d) : 0 < s n l := div_pos (hb_pos n l) (hc_pos n l)
  have hs_prod (n : ℕ) : coordProd (s n) = coordProd (b n) / coordProd (c n) := by
    simp [coordProd_def, s, Finset.prod_div_distrib]
  have hs_lower : ∀ᶠ n in atTop, ∀ l, r / 2 ≤ s n l := by
    filter_upwards [hr.eventually (lt_mem_nhds (half_lt_self hr_pos))] with n hn l
    have hpe : ∏ j ∈ Finset.univ.erase l, s n j ≤ 1 := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ.erase l) (g := fun _ ↦ (1 : ℝ))
        (fun j _ ↦ (hs_pos n j).le) (fun j _ ↦ (div_le_one (hc_pos n j)).mpr (hbc n j))
    have hple : coordProd (s n) ≤ s n l := by
      rw [coordProd_def, ← Finset.mul_prod_erase Finset.univ (s n) (Finset.mem_univ l)]
      exact mul_le_of_le_one_right (hs_pos n l).le hpe
    rw [hs_prod n] at hple; linarith
  let δ (k : ℕ) : ℝ := (2 / r) * (((k + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹))⁻¹
  have hδ_pos (k : ℕ) : 0 < δ k :=
    mul_pos (by positivity) (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_atTop (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [δ] using (tendsto_const_nhds (x := 2 / r)).mul (tendsto_inv_atTop_zero.comp hpow)
  let upper (k : ℕ) : ℝ := volume.real (Metric.thickening ((2 / r) * ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹)
    (closure B)) / volume.real B
  let lower (k : ℕ) : ℝ := volume.real (interior B \ Metric.thickening
    ((2 / r) * ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹) (interior B)ᶜ) / volume.real B
  have hupper_lim : Tendsto upper atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 1).mp <| by
    have hcl_lim : Tendsto (fun k ↦ volume.real (Metric.thickening (δ k) (closure B))) atTop
        (𝓝 (volume.real B)) := by
      rw [Measure.real, ← hvol.2, ← Measure.real]
      refine tendsto_volume_real_of_mono_iInter (fun _ ↦ Metric.isOpen_thickening.measurableSet)
        (fun _ _ h ↦ Metric.thickening_mono h _) (hBb.closure.thickening (δ := 1)).measure_lt_top
        (fun _ h ↦ Metric.self_subset_thickening h _) ?_ hδ_pos hδ_zero
      refine Set.Subset.antisymm (fun x hx ↦ ?_) fun _ hx ↦
        Set.mem_iInter.mpr fun _ ↦ Metric.self_subset_thickening (by positivity) _ hx
      rw [← isClosed_closure.closure_eq, Metric.mem_closure_iff]; intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨y, hy, hyx⟩ := Metric.mem_thickening_iff.mp ((Set.mem_iInter.mp hx) m)
      exact ⟨y, hy, hyx.trans hm⟩
    have h1 := hcl_lim.div_const (volume.real B); rwa [div_self hBpos.ne'] at h1
  have hlower_lim : Tendsto lower atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 1).mp <| by
    have hI_fin : volume (interior B) < ∞ :=
      (measure_mono interior_subset_closure).trans_lt hBb.closure.measure_lt_top
    have hint_lim : Tendsto (fun k ↦
        volume.real (interior B ∩ Metric.thickening (δ k) (interior B)ᶜ)) atTop (𝓝 0) := by
      rw [← measureReal_empty (μ := (volume : Measure (Fin d → ℝ)))]
      refine tendsto_volume_real_of_mono_iInter
        (fun _ ↦ (isOpen_interior.inter Metric.isOpen_thickening).measurableSet)
        (fun _ _ h ↦ Set.inter_subset_inter_right _ (Metric.thickening_mono h _))
        ((measure_mono Set.inter_subset_left).trans_lt hI_fin) (fun _ _ ↦ Set.empty_subset _)
        ?_ hδ_pos hδ_zero
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro hx; obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x (hx 0).1
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
      obtain ⟨y, hyc, hyx⟩ := Metric.mem_thickening_iff.mp (hx m).2
      exact hyc (hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact hyx.trans hm)))
    have hsub_lim : Tendsto (fun k ↦
        volume.real B - volume.real (interior B ∩ Metric.thickening (δ k) (interior B)ᶜ))
        atTop (𝓝 (volume.real B)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := volume.real B)).sub hint_lim
    have hdiff_lim : Tendsto (fun k ↦ volume.real (interior B \ Metric.thickening (δ k)
        (interior B)ᶜ)) atTop (𝓝 (volume.real B)) := hsub_lim.congr fun k ↦ by
      have hsplit := measureReal_union (s₁ := interior B \ Metric.thickening (δ k) (interior B)ᶜ)
        (s₂ := interior B ∩ Metric.thickening (δ k) (interior B)ᶜ) disjoint_sdiff_inter
        (isOpen_interior.inter Metric.isOpen_thickening).measurableSet
        ((measure_mono Set.sdiff_subset).trans_lt hI_fin).ne
        ((measure_mono Set.inter_subset_left).trans_lt hI_fin).ne
      rw [Set.sdiff_union_inter, Measure.real, hvol.1, ← Measure.real] at hsplit; linarith
    have h1 := hdiff_lim.div_const (volume.real B); rwa [div_self hBpos.ne'] at h1
  have hmem_Bn (n : ℕ) (u : Fin d → ℤ) :
      u ∈ scaledLatticeFinset (b n) B ↔ rescaledPoint (c n) u ∈ coordScale (s n) B := by
    rw [mem_scaledLatticeFinset_iff_rescaledPoint (fun l ↦ (hb_pos n l).ne') hBb,
      mem_coordScale_iff_of_ne_zero (fun l ↦ (hs_pos n l).ne')]
    have heq : (fun l ↦ rescaledPoint (c n) u l / s n l) = rescaledPoint (b n) u := by
      ext l; simp only [rescaledPoint_apply, s]; field_simp [(hc_pos n l).ne', (hb_pos n l).ne']
    rw [heq]
  have hlim_bounds (k : ℕ) (hk : 0 < k) :
      ENNReal.ofReal (lower k) ≤
        Filter.liminf (fun n ↦ ((clusterInnerBoxes (c n) k (scaledLatticeFinset (b n) B)).card :
          ℝ≥0∞)) atTop / ENNReal.ofReal (r * volume.real B * (k : ℝ)) ∧
      Filter.limsup (fun n ↦ ((clusterOuterBoxes (c n) k (scaledLatticeFinset (b n) B)).card :
          ℝ≥0∞)) atTop / ENNReal.ofReal (r * volume.real B * (k : ℝ)) ≤
        ENNReal.ofReal (upper k) := by
    let δk : ℝ := (2 / r) * ((k : ℝ) ^ ((d : ℝ)⁻¹))⁻¹
    have hkpos : (0 : ℝ) < (k : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
    have hden_pos : 0 < r * volume.real B * (k : ℝ) := by positivity
    have houter_ev : ∀ᶠ n in atTop,
        (((clusterOuterBoxes (c n) k (scaledLatticeFinset (b n) B)).card : ℝ)) ≤
          coordProd (s n) * volume.real (Metric.thickening δk (closure B)) * (k : ℝ) := by
      filter_upwards [hs_lower] with n hsn
      have hU_sub : (⋃ z ∈ clusterOuterBoxes (c n) k (scaledLatticeFinset (b n) B),
          clusterCube k z) ⊆ coordScale (s n) (Metric.thickening δk (closure B)) := by
        intro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨z, hz, hyz⟩
        rcases (mem_clusterOuterBoxes_iff fun l ↦ clusterSideLength_pos (hc_pos n) hk l).mp hz
          with ⟨u, hu⟩; rcases Finset.mem_inter.mp hu with ⟨huJ, huB⟩
        have hu_sB := (hmem_Bn n u).mp huB
        rw [mem_coordScale_iff_of_ne_zero (fun l ↦ (hs_pos n l).ne')] at hu_sB ⊢
        exact Metric.mem_thickening_iff.mpr ⟨_, subset_closure hu_sB,
          dist_div_lt_of_mem_clusterCube hk hr_pos hsn hyz
            ((rescaledPoint_mem_clusterCube_iff (hc_pos n) hk).mp huJ)⟩
      have hfin : volume (coordScale (s n) (Metric.thickening δk (closure B))) < ∞ := by
        rw [volume_coordScale]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (hBb.closure.thickening (δ := δk)).measure_lt_top
      have hvol' := measureReal_mono hU_sub hfin.ne
      rw [volume_real_biUnion_clusterCube hk, volume_real_coordScale_pos (hs_pos n)] at hvol'
      exact (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp hvol'
    have hinner_ev : ∀ᶠ n in atTop,
        coordProd (s n) * volume.real (interior B \ Metric.thickening δk (interior B)ᶜ) * (k : ℝ) ≤
          (((clusterInnerBoxes (c n) k (scaledLatticeFinset (b n) B)).card : ℝ)) := by
      have hc_big : ∀ᶠ n in atTop, ∀ l, 1 ≤ clusterSideLength (c n) k l :=
        eventually_all.mpr fun l ↦
          ((tendstoCoordAtTop_iff.mp hc) l).eventually_ge_atTop ((k : ℝ) ^ ((d : ℝ)⁻¹)) |>.mono
            fun _ hn ↦ by rw [clusterSideLength_def, one_le_div hkpos]; exact hn
      filter_upwards [hs_lower, hc_big] with n hsn hc1
      have hsub_U : coordScale (s n) (interior B \ Metric.thickening δk (interior B)ᶜ) ⊆
          ⋃ z ∈ clusterInnerBoxes (c n) k (scaledLatticeFinset (b n) B), clusterCube k z := by
        intro x hx; let z : Fin d → ℤ := fun l ↦ ⌊(k : ℝ) ^ ((d : ℝ)⁻¹) * x l⌋
        have hxz : x ∈ clusterCube k z := (mem_clusterCube_iff hk).mpr fun l ↦
          ⟨(div_le_iff₀ hkpos).mpr (by rw [mul_comm]; exact Int.floor_le _),
           (lt_div_iff₀ hkpos).mpr (by rw [mul_comm]; exact Int.lt_floor_add_one _)⟩
        refine Set.mem_iUnion₂.mpr ⟨z, (mem_clusterInnerBoxes_iff hc1).mpr fun u huJ ↦ ?_, hxz⟩
        rw [hmem_Bn n u, mem_coordScale_iff_of_ne_zero (fun l ↦ (hs_pos n l).ne')]
        have hx' := (mem_coordScale_iff_of_ne_zero (fun l ↦ (hs_pos n l).ne')).mp hx
        exact interior_subset (by_contra fun hnot ↦ hx'.2 (Metric.mem_thickening_iff.mpr
          ⟨_, hnot, dist_div_lt_of_mem_clusterCube hk hr_pos hsn hxz
            ((rescaledPoint_mem_clusterCube_iff (hc_pos n) hk).mp huJ)⟩))
      have hfin : volume (⋃ z ∈ clusterInnerBoxes (c n) k (scaledLatticeFinset (b n) B),
          clusterCube k z) < ∞ :=
        (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun z _ ↦ by
          rw [volume_clusterCube hk z]; exact ENNReal.ofReal_lt_top)
      have hvol' := measureReal_mono hsub_U hfin.ne
      rw [volume_real_biUnion_clusterCube hk, volume_real_coordScale_pos (hs_pos n)] at hvol'
      exact (le_div_iff₀ (Nat.cast_pos.mpr hk)).mp hvol'
    have hscale_lim (v : ℝ) : Tendsto (fun n ↦ ENNReal.ofReal (coordProd (s n) * v * (k : ℝ)))
        atTop (𝓝 (ENNReal.ofReal (r * v * (k : ℝ)))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hr.congr fun n ↦ (hs_prod n).symm).mul_const v).mul_const (k : ℝ))).congr fun _ ↦ rfl
    have hdiv_cancel (v : ℝ) : ENNReal.ofReal (v / volume.real B) =
        ENNReal.ofReal (r * v * (k : ℝ)) / ENNReal.ofReal (r * volume.real B * (k : ℝ)) := by
      rw [← ENNReal.ofReal_div_of_pos hden_pos]; congr 1
      field_simp [hr_pos.ne', hBpos.ne', (Nat.cast_pos.mpr hk).ne']
    refine ⟨?_, ?_⟩
    · rw [show ENNReal.ofReal (lower k) = _ from hdiv_cancel _]
      refine ENNReal.div_le_div_right ?_ _; rw [← (hscale_lim _).liminf_eq]
      exact Filter.liminf_le_liminf (hinner_ev.mono fun _ hn ↦ by
        simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hn)
    · rw [show ENNReal.ofReal (upper k) = _ from hdiv_cancel _]
      refine ENNReal.div_le_div_right ?_ _; rw [← (hscale_lim _).limsup_eq]
      exact Filter.limsup_le_limsup (houter_ev.mono fun _ hn ↦ by
        simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hn)
  have hlow_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (lower k)) atTop (𝓝 1) := by
    have h := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlower_lim).congr fun _ ↦ rfl
    rwa [ENNReal.ofReal_one] at h
  have hup_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (upper k)) atTop (𝓝 1) := by
    have h := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hupper_lim).congr fun _ ↦ rfl
    rwa [ENNReal.ofReal_one] at h
  have hin_le_out (k : ℕ) :
      Filter.liminf (fun n ↦ ((clusterInnerBoxes (c n) k (scaledLatticeFinset (b n) B)).card :
          ℝ≥0∞)) atTop / ENNReal.ofReal (r * volume.real B * (k : ℝ)) ≤
        Filter.limsup (fun n ↦ ((clusterOuterBoxes (c n) k (scaledLatticeFinset (b n) B)).card :
          ℝ≥0∞)) atTop / ENNReal.ofReal (r * volume.real B * (k : ℝ)) :=
    ENNReal.div_le_div_right (le_trans Filter.liminf_le_limsup (Filter.limsup_le_limsup
      (Eventually.of_forall fun _ ↦ Nat.cast_le.mpr
        (Finset.card_le_card (clusterInnerBoxes_subset_clusterOuterBoxes _ _ _))))) _
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_enn hup_enn
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hlim_bounds k hk).1⟩)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hin_le_out k).trans (hlim_bounds k hk).2⟩),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_enn hup_enn
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hlim_bounds k hk).1.trans (hin_le_out k)⟩)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hlim_bounds k hk).2⟩)⟩
/-- Helper for verifying `B_n ⊆ D_n` in Section 4 Remark 4.1: if `C` contains every coordinatewise
contraction of `x ∈ B` by `(0, 1]^d`, then `scaledLatticeFinset b B ⊆ scaledLatticeFinset c C`
whenever `0 < b ≤ c`. -/
lemma scaledLatticeFinset_subset_of_coordStar {B C : Set (Fin d → ℝ)}
    (hBb : Bornology.IsBounded B) (hCb : Bornology.IsBounded C)
    (hstar : ∀ x ∈ B, ∀ s : Fin d → ℝ, (∀ l, 0 < s l ∧ s l ≤ 1) → (fun l ↦ s l * x l) ∈ C)
    {b c : Fin d → ℝ} (hb : ∀ l, 0 < b l) (hbc : ∀ l, b l ≤ c l) :
    scaledLatticeFinset b B ⊆ scaledLatticeFinset c C := by
  intro v hv; have hc : ∀ l, 0 < c l := fun l ↦ (hb l).trans_le (hbc l)
  rw [mem_scaledLatticeFinset_iff_rescaledPoint (fun l ↦ (hc l).ne') hCb]
  have hs := hstar (rescaledPoint b v)
    ((mem_scaledLatticeFinset_iff_rescaledPoint (fun l ↦ (hb l).ne') hBb).mp hv)
    (fun l ↦ b l / c l) (fun l ↦ ⟨div_pos (hb l) (hc l), (div_le_one (hc l)).mpr (hbc l)⟩)
  convert hs using 1; ext l; simp only [rescaledPoint_apply]; field_simp [(hb l).ne', (hc l).ne']
/-- **Section 4 Remark (L783–786)**: under the Section 4 standing assumption `vol(C) = 1`, if
`C, B ⊆ ℝ^d` are bounded with `vol(∂C) = vol(∂B) = 0`, `(interior B).Nonempty`, `c_n → ∞`,
`b_n → ∞`, `0 < b_n ≤ c_n`, `b_n* / c_n* → r`, and `b_n B ∩ ℤ^d ⊆ c_n C ∩ ℤ^d` for all `n`,
then `B_n = b_n B ∩ ℤ^d` satisfies Assumption 3 (`IsClusterBoxGeometry`) with asymptotic volume
fraction `r * (vol(B) / vol(C)) = r * vol(B)`. -/
theorem isClusterBoxGeometry_scaledLatticeFinset [NeZero d] {C B : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hBb : Bornology.IsBounded B) (hBint : (interior B).Nonempty) (hBfr : volume (frontier B) = 0)
    {c b : ℕ → Fin d → ℝ} (hc : TendstoCoordAtTop c) (hb : TendstoCoordAtTop b)
    (hb_pos : ∀ n l, 0 < b n l) (hbc : ∀ n l, b n l ≤ c n l)
    (hsub : ∀ n, scaledLatticeFinset (b n) B ⊆ scaledLatticeFinset (c n) C)
    {r : ℝ} (hr : Tendsto (fun n ↦ coordProd (b n) / coordProd (c n)) atTop (𝓝 r)) :
    IsClusterBoxGeometry c (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n ↦ scaledLatticeFinset (b n) B) (r * (volume.real B / volume.real C)) := by
  have hc_pos (n : ℕ) (l : Fin d) : 0 < c n l := (hb_pos n l).trans_le (hbc n l)
  have hr_nonneg : 0 ≤ r := ge_of_tendsto' hr fun n ↦
    div_nonneg (coordProd_pos (hb_pos n)).le (coordProd_pos (hc_pos n)).le
  have hBpos : 0 < volume.real B := ENNReal.toReal_pos
    (((volume_eq_interior_closure_of_frontier_zero hBfr).1 ▸
      isOpen_interior.measure_pos volume hBint).ne')
    ((measure_mono subset_closure).trans_lt hBb.closure.measure_lt_top).ne
  have hCpos : 0 < volume.real C := by linarith
  have hcard_ratio : Tendsto
      (fun n ↦ ((scaledLatticeFinset (b n) B).card : ℝ) /
        ((scaledLatticeFinset (c n) C).card : ℝ))
      atTop (𝓝 (r * (volume.real B / volume.real C))) := by
    refine (hr.mul ((tendsto_card_scaledLatticeFinset_div hBb hBfr hb).div
      (tendsto_card_scaledLatticeFinset_div hCb hCfr hc) hCpos.ne')).congr fun n ↦ ?_
    dsimp [Pi.div_apply]
    field_simp [(coordProd_pos (hb_pos n)).ne', (coordProd_pos (hc_pos n)).ne']
  rw [isClusterBoxGeometry_iff]
  refine ⟨hsub, by positivity, hcard_ratio, fun hpos ↦ ?_⟩
  rw [hCvol, div_one] at hpos ⊢
  exact tendsto_clusterBoxes_scaledLatticeFinset hBb hBint hBfr hc hb_pos hbc
    (pos_of_mul_pos_left hpos hBpos.le) hr

end ScaledClusterBoxGeometry

end Papers.arxiv_2301_10113
