module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Model, Two-Layer Map, and Constrained First-Layer Measure

Tree combinatorics, Bernoulli product field `bernoulliField`, the non-isolation projection
`removeIsolated`, the second-layer space `secondLayerSpace` and measure `secondLayerMeasure`,
the alternating ground states `groundState0` and `groundState1`, the configuration `omegaStar`,
Bernoulli weights `bernoulliWeight`, the conditioned first-layer measure
`constrainedFirstLayerMeasure`, and partition functions `constrainedPartition` under standard
Lean axioms.

## Source correspondence

Formalizes Section 2 (`sec: Definitions`, `eq: Transformation T`) and the constrained first-layer
objects (`eq: Ground states`, `nu_{B_R}`, `\omega^*`, `W(\omega_\Lambda)`, `Z_\Lambda`) of
`main.tex` (`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter
open scoped ENNReal NNReal unitInterval

section TreeHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Every locally finite tree has a countable vertex set. -/
theorem countable_of_boundedTree (hG : G.IsTree) [G.LocallyFinite] : Countable V :=
  hG.countable_of_locallyFinite

/-- Every tree in which every vertex has degree at least `3` is infinite. -/
theorem infinite_of_degree_ge_three (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (hdeg : ∀ x, 3 ≤ G.degree x) : Infinite V := by
  have hρ_pos : 0 < (G.neighborFinset ρ).card := by
    rw [G.card_neighborFinset_eq_degree]; have := hdeg ρ; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hρ_pos
  have : Nontrivial V := ⟨⟨y, ρ, ((G.mem_neighborFinset ρ y).mp hy).ne'⟩⟩
  refine hG.infinite_of_hasNoTerminalVertices fun v ⟨u, _, huniq⟩ ↦ ?_
  have hsub : G.neighborFinset v ⊆ {u} := fun w hw ↦
    Finset.mem_singleton.mpr (huniq w ((G.mem_neighborFinset v w).mp hw))
  have hcard : G.degree v ≤ 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton u)
  have := hdeg v; omega

/-- Minimal branching parameter `dMin = inf_x (deg(x) - 1)` on a locally finite graph. -/
noncomputable def dMin (G : SimpleGraph V) [G.LocallyFinite] : ℕ :=
  sInf ((fun x : V ↦ G.degree x - 1) '' Set.univ)
/-- Definitional unfolding of `dMin`. -/
theorem dMin_def (G : SimpleGraph V) [G.LocallyFinite] :
    dMin G = sInf ((fun x : V ↦ G.degree x - 1) '' Set.univ) := by rfl
/-- For every vertex `x`, `dMin G ≤ G.degree x - 1`. -/
theorem dMin_le_degree_sub_one [G.LocallyFinite] (x : V) : dMin G ≤ G.degree x - 1 := by
  rw [dMin_def]; exact Nat.sInf_le ⟨x, Set.mem_univ x, rfl⟩
/-- If every vertex has degree at least `3`, then `2 ≤ dMin G`. -/
theorem two_le_dMin [G.LocallyFinite] [Nonempty V] (hdeg : ∀ x, 3 ≤ G.degree x) :
    2 ≤ dMin G := by
  rw [dMin_def]; obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y, _, hy⟩ := Nat.sInf_mem (⟨G.degree x - 1, x, Set.mem_univ x, rfl⟩ :
    ((fun z : V ↦ G.degree z - 1) '' Set.univ).Nonempty)
  have hdy : 2 ≤ G.degree y - 1 := by have := hdeg y; omega
  exact hdy.trans_eq hy
/-- If every vertex has degree at least `3`, then `dMin G + 1 ≤ G.degree x` for every `x`. -/
theorem dMin_add_one_le_degree [G.LocallyFinite] (hdeg : ∀ x, 3 ≤ G.degree x) (x : V) :
    dMin G + 1 ≤ G.degree x := by
  have h1 := dMin_le_degree_sub_one (G := G) x; have h2 := hdeg x; omega

/-- In a rooted tree `(G, ρ)`, the root has `G.degree ρ` children. -/
theorem childrenFinset_card_root (hG : G.IsTree) [G.LocallyFinite] (ρ : V) :
    (hG.childrenFinset ρ ρ).card = G.degree ρ := by
  have heq : hG.childrenFinset ρ ρ = G.neighborFinset ρ := by
    ext v; rw [hG.mem_childrenFinset_iff, hG.isChild_def, G.mem_neighborFinset]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hG.isAncestor_root ρ v⟩⟩
  rw [heq, G.card_neighborFinset_eq_degree]

/-- In a rooted tree `(G, ρ)`, every non-root vertex `x ≠ ρ` has `G.degree x - 1` children. -/
theorem childrenFinset_card_ne_root (hG : G.IsTree) [G.LocallyFinite] {ρ x : V}
    (hx : x ≠ ρ) : (hG.childrenFinset ρ x).card = G.degree x - 1 := by
  classical
  have heq : hG.childrenFinset ρ x = (G.neighborFinset x).erase (hG.treeParent ρ x) := by
    ext v; rw [hG.mem_childrenFinset_iff, Finset.mem_erase, G.mem_neighborFinset]
    refine ⟨fun hv ↦ ⟨?_, hv.adj⟩, fun ⟨hne, hadj⟩ ↦ ?_⟩
    · rintro rfl; have h1 := hv.vertexLength_eq
      have h2 := (hG.isChild_treeParent hx).vertexLength_eq; omega
    · rcases (hG.adj_iff_isChild_or_isChild (o := ρ)).mp hadj with hc | hp
      · exact hc
      · exact (hne ((hG.treeParent_eq_iff hx).mpr hp).symm).elim
  have hpar : hG.treeParent ρ x ∈ G.neighborFinset x :=
    (G.mem_neighborFinset x (hG.treeParent ρ x)).mpr (hG.adj_treeParent hx).symm
  rw [heq, Finset.card_erase_of_mem hpar, G.card_neighborFinset_eq_degree]

/-- Every non-root vertex in a locally finite rooted tree has at least `dMin G` children. -/
theorem dMin_le_card_childrenFinset (hG : G.IsTree) [G.LocallyFinite] {ρ x : V} (hx : x ≠ ρ) :
    dMin G ≤ (hG.childrenFinset ρ x).card := by
  rw [childrenFinset_card_ne_root hG hx]; exact dMin_le_degree_sub_one x

/-- If every vertex has degree at most `dMax + 1`, every non-root vertex has at most `dMax`
children. -/
theorem card_childrenFinset_le (hG : G.IsTree) [G.LocallyFinite] {ρ x : V} {dMax : ℕ}
    (hdeg : ∀ v, G.degree v ≤ dMax + 1) (hx : x ≠ ρ) : (hG.childrenFinset ρ x).card ≤ dMax := by
  rw [childrenFinset_card_ne_root hG hx]; have := hdeg x; omega

/-- Closed `2`-ball in a tree of maximum degree `dMax + 1` has at most `1 + (dMax + 1)^2`
vertices. -/
theorem card_ballFinset_two_le (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {dMax : ℕ}
    (hdeg : ∀ x, G.degree x ≤ dMax + 1) : (hG.ballFinset ρ 2).card ≤ 1 + (dMax + 1) ^ 2 := by
  classical
  let C1 := hG.childrenFinset ρ ρ; let U := C1 ∪ C1.biUnion (hG.childrenFinset ρ)
  have hsub : hG.ballFinset ρ 2 ⊆ insert ρ U := by
    intro v hv; rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def] at hv
    rcases Nat.lt_or_eq_of_le hv with hlt | heq2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
      · have hv0 : G.vertexLength ρ v = 0 := by rw [SimpleGraph.vertexLength_def]; omega
        rw [hG.vertexLength_eq_zero_iff.mp hv0]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        rw [hG.mem_childrenFinset_iff, hG.isChild_iff_adj_and_dist_eq]
        exact ⟨SimpleGraph.dist_eq_one_iff_adj.mp heq1, by simp [heq1]⟩
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_))
      have hv_ne : v ≠ ρ := by rintro rfl; simp at heq2
      let y := hG.treeParent ρ v; have hy_child := hG.isChild_treeParent hv_ne
      have hy_dist : G.dist ρ y = 1 := by
        have hlen := hy_child.vertexLength_eq
        simp only [SimpleGraph.vertexLength_def] at hlen; dsimp only [y]; omega
      refine ⟨y, ?_, (hG.mem_childrenFinset_iff).mpr hy_child⟩
      rw [hG.mem_childrenFinset_iff, hG.isChild_iff_adj_and_dist_eq]
      exact ⟨SimpleGraph.dist_eq_one_iff_adj.mp hy_dist, by simp [hy_dist]⟩
  have hcu : U.card ≤ C1.card + ∑ y ∈ C1, (hG.childrenFinset ρ y).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hcs : ∑ y ∈ C1, (hG.childrenFinset ρ y).card ≤ C1.card * dMax :=
    (Finset.sum_le_sum fun y hy ↦
      card_childrenFinset_le hG hdeg ((hG.mem_childrenFinset_iff).mp hy).ne_root).trans_eq
      (by simp [C1])
  have hcr : C1.card ≤ dMax + 1 := by
    dsimp [C1]; rw [childrenFinset_card_root hG ρ]; exact hdeg ρ
  have hins := Finset.card_insert_le ρ U; have hcb := Finset.card_le_card hsub
  have hmul : C1.card * dMax ≤ (dMax + 1) * dMax := Nat.mul_le_mul_right dMax hcr
  have hsq : 1 + ((dMax + 1) + (dMax + 1) * dMax) = 1 + (dMax + 1) ^ 2 := by ring
  omega

/-- Adjacent vertices in a tree differ in distance to any root `ρ` by `1`. -/
theorem adj_dist_cases (hG : G.IsTree) {ρ x y : V} (hadj : G.Adj x y) :
    G.dist ρ y = G.dist ρ x + 1 ∨ G.dist ρ x = G.dist ρ y + 1 := by
  rcases (hG.adj_iff_isChild_or_isChild (o := ρ)).mp hadj with hxy | hyx
  · exact Or.inl (by simpa [SimpleGraph.vertexLength_def] using hxy.vertexLength_eq)
  · exact Or.inr (by simpa [SimpleGraph.vertexLength_def] using hyx.vertexLength_eq)

end TreeHelpers

section BernoulliAndRemoval

/-- Clamp a real number `p` into `[0, 1]` as an `ℝ≥0`. -/
noncomputable def unitClampNN (p : ℝ) : ℝ≥0 := ⟨max 0 (min p 1), le_max_left _ _⟩
/-- Definitional unfolding of `unitClampNN`. -/
theorem unitClampNN_def (p : ℝ) :
    unitClampNN p = ⟨max 0 (min p 1), le_max_left _ _⟩ := by rfl
@[simp] theorem coe_unitClampNN (p : ℝ) : (unitClampNN p : ℝ) = max 0 (min p 1) := by rfl
/-- `unitClampNN p` is always at most `1`. -/
theorem unitClampNN_le_one (p : ℝ) : unitClampNN p ≤ 1 :=
  NNReal.coe_le_coe.mp (max_le zero_le_one (min_le_right p 1))
/-- On `[0, 1]`, `unitClampNN p` coerces back to `p`. -/
theorem unitClampNN_eq_of_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (unitClampNN p : ℝ) = p := by simp [hp.1, hp.2]

/-- Clamp a real number `p` into `unitInterval`. -/
noncomputable def unitClamp (p : ℝ) : unitInterval :=
  ⟨(unitClampNN p : ℝ), (unitClampNN p).2, unitClampNN_le_one p⟩
/-- Definitional unfolding of `unitClamp`. -/
theorem unitClamp_def (p : ℝ) :
    unitClamp p = ⟨(unitClampNN p : ℝ), (unitClampNN p).2, unitClampNN_le_one p⟩ := by rfl
@[simp] theorem coe_unitClamp (p : ℝ) : (unitClamp p : ℝ) = max 0 (min p 1) := by rfl
/-- On `[0, 1]`, `unitClamp p` coerces back to `p`. -/
theorem unitClamp_eq_of_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (unitClamp p : ℝ) = p := by simp [hp.1, hp.2]
@[simp] theorem toNNReal_unitClamp (p : ℝ) :
    unitInterval.toNNReal (unitClamp p) = unitClampNN p := by rfl

/-- The i.i.d. Bernoulli-`p` product measure on `V → Bool`. -/
noncomputable def bernoulliField (V : Type*) (p : ℝ) : Measure (V → Bool) :=
  Measure.infinitePi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false (unitClamp p)
/-- Definitional unfolding of `bernoulliField`. -/
theorem bernoulliField_def (V : Type*) (p : ℝ) : bernoulliField V p =
    Measure.infinitePi fun _ : V ↦
      ProbabilityTheory.bernoulliMeasure true false (unitClamp p) := by rfl
/-- `bernoulliField V p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliField (V : Type*) (p : ℝ) :
    IsProbabilityMeasure (bernoulliField V p) := by rw [bernoulliField_def]; infer_instance

/-- Bernoulli weight $\prod_{x \in \Lambda} p^{\omega_x}(1-p)^{1-\omega_x}$. -/
noncomputable def bernoulliWeight {V : Type*} (p : ℝ) (Λ : Finset V) (ω : V → Bool) : ℝ :=
  ∏ x ∈ Λ, if ω x then p else 1 - p
/-- Definitional unfolding of `bernoulliWeight`. -/
theorem bernoulliWeight_def {V : Type*} (p : ℝ) (Λ : Finset V) (ω : V → Bool) :
    bernoulliWeight p Λ ω = ∏ x ∈ Λ, if ω x then p else 1 - p := by rfl
@[simp] theorem bernoulliWeight_empty {V : Type*} (p : ℝ) (ω : V → Bool) :
    bernoulliWeight p ∅ ω = 1 := by simp [bernoulliWeight_def]
/-- `bernoulliWeight` depends only on the values of `ω` on `Λ`. -/
theorem bernoulliWeight_congr {V : Type*} (p : ℝ) {Λ : Finset V} {ω₁ ω₂ : V → Bool}
    (h : ∀ x ∈ Λ, ω₁ x = ω₂ x) : bernoulliWeight p Λ ω₁ = bernoulliWeight p Λ ω₂ := by
  simp only [bernoulliWeight_def]; exact Finset.prod_congr rfl fun x hx ↦ by rw [h x hx]
/-- For `p ∈ [0, 1]`, `bernoulliWeight p Λ ω` is nonnegative. -/
theorem bernoulliWeight_nonneg {V : Type*} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Finset V) (ω : V → Bool) : 0 ≤ bernoulliWeight p Λ ω := by
  rw [bernoulliWeight_def]
  exact Finset.prod_nonneg fun x _ ↦ by split_ifs <;> linarith [hp.1, hp.2]
/-- For `p ∈ (0, 1)`, `bernoulliWeight p Λ ω` is strictly positive. -/
theorem bernoulliWeight_pos {V : Type*} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (Λ : Finset V) (ω : V → Bool) : 0 < bernoulliWeight p Λ ω := by
  rw [bernoulliWeight_def]; exact Finset.prod_pos fun x _ ↦ by split_ifs <;> linarith [hp.1, hp.2]
/-- Multiplicativity of `bernoulliWeight` across disjoint finite sets. -/
theorem bernoulliWeight_union {V : Type*} [DecidableEq V] (p : ℝ) {Λ₁ Λ₂ : Finset V}
    (hdisj : Disjoint Λ₁ Λ₂) (ω : V → Bool) :
    bernoulliWeight p (Λ₁ ∪ Λ₂) ω = bernoulliWeight p Λ₁ ω * bernoulliWeight p Λ₂ ω := by
  simp only [bernoulliWeight_def]; exact Finset.prod_union hdisj
/-- The sum of `bernoulliWeight` over all configurations on `Λ` equals `1`. -/
theorem sum_bernoulliWeight_eq_one {V : Type*} [DecidableEq V] (p : ℝ) (Λ : Finset V)
    (η : V → Bool) : ∑ ω : Λ → Bool,
      bernoulliWeight p Λ (fun x ↦ if hx : x ∈ Λ then ω ⟨x, hx⟩ else η x) = 1 := by
  have hprod : ∀ ω : Λ → Bool,
      bernoulliWeight p Λ (fun x ↦ if hx : x ∈ Λ then ω ⟨x, hx⟩ else η x) =
        ∏ x : Λ, if ω x then p else 1 - p := fun ω ↦ by
    rw [bernoulliWeight_def, ← Finset.prod_coe_sort Λ]
    exact Finset.prod_congr rfl fun x _ ↦ by simp [x.2]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Λ) (b : Bool) ↦ if b then p else 1 - p)]; simp

/-- Cylinder probability under `bernoulliField` in `ℝ≥0∞`. -/
theorem bernoulliField_cylinder_eq {V : Type*} (p : ℝ) (Λ : Finset V) (η : V → Bool) :
    bernoulliField V p {ω | ∀ x ∈ Λ, ω x = η x} = ∏ x ∈ Λ,
      if η x then (unitClampNN p : ℝ≥0∞) else ((1 - unitClampNN p : ℝ≥0) : ℝ≥0∞) := by
  have hset : {ω : V → Bool | ∀ x ∈ Λ, ω x = η x} = (Λ : Set V).pi fun x ↦ {η x} := by ext ω; simp
  rw [bernoulliField_def, hset, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_; cases hη : η x
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    have hnn : unitInterval.toNNReal (σ (unitClamp p)) = 1 - unitClampNN p := by
      ext; simp [unitInterval.coe_symm_eq, unitClampNN_le_one p]
    simp [hnn]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]; simp

/-- Cylinder probability under `bernoulliField` for `p ∈ [0, 1]`, via `bernoulliWeight`. -/
theorem bernoulliField_cylinder_eq_of_mem {V : Type*} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Finset V) (η : V → Bool) :
    bernoulliField V p {ω | ∀ x ∈ Λ, ω x = η x} = ENNReal.ofReal (bernoulliWeight p Λ η) := by
  rw [bernoulliField_cylinder_eq, bernoulliWeight_def]
  have hterm : ∀ x ∈ Λ,
      (if η x then (unitClampNN p : ℝ≥0∞) else ((1 - unitClampNN p : ℝ≥0) : ℝ≥0∞)) =
        ENNReal.ofReal (if η x then p else 1 - p) := fun x _ ↦ by
    cases hη : η x
    · have h1 : (1 - p) = ((1 - unitClampNN p : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub (unitClampNN_le_one p), NNReal.coe_one, unitClampNN_eq_of_mem hp]
      simp [h1]
    · simp only [↓reduceIte, ENNReal.ofReal_eq_coe_nnreal hp.1, ENNReal.coe_inj]
      exact Subtype.ext (unitClampNN_eq_of_mem hp)
  rw [Finset.prod_congr rfl hterm, ← ENNReal.ofReal_prod_of_nonneg]
  intro x _; split_ifs <;> linarith [hp.1, hp.2]

/-- Real-valued cylinder probability under `bernoulliField` for `p ∈ [0, 1]`. -/
theorem bernoulliField_real_cylinder_eq {V : Type*} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Finset V) (η : V → Bool) :
    (bernoulliField V p).real {ω | ∀ x ∈ Λ, ω x = η x} = bernoulliWeight p Λ η := by
  rw [measureReal_def, bernoulliField_cylinder_eq_of_mem hp,
    ENNReal.toReal_ofReal (bernoulliWeight_nonneg hp Λ η)]

/-- Every finite cylinder event has strictly positive `bernoulliField` measure for `p ∈ (0, 1)`.
-/
theorem bernoulliField_cylinder_pos {V : Type*} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (Λ : Finset V) (η : V → Bool) : 0 < bernoulliField V p {ω | ∀ x ∈ Λ, ω x = η x} := by
  rw [bernoulliField_cylinder_eq_of_mem (Set.Ioo_subset_Icc_self hp)]
  exact ENNReal.ofReal_pos.mpr (bernoulliWeight_pos hp Λ η)

/-- Deterministic removal `T` of isolated occupied sites on a locally finite graph `G`. -/
noncomputable def removeIsolated {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (ω : V → Bool) : V → Bool :=
  fun x ↦ @decide (ω x = true ∧ ∃ y ∈ G.neighborFinset x, ω y = true) (Classical.propDecidable _)
/-- Definitional unfolding of `removeIsolated`. -/
theorem removeIsolated_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (ω : V → Bool) :
    removeIsolated G ω = fun x ↦ @decide (ω x = true ∧ ∃ y ∈ G.neighborFinset x, ω y = true)
      (Classical.propDecidable _) := by rfl
@[simp, grind =] theorem removeIsolated_apply_eq_true {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (ω : V → Bool) (x : V) :
    removeIsolated G ω x = true ↔ ω x = true ∧ ∃ y, G.Adj x y ∧ ω y = true := by
  rw [removeIsolated_def]; simp only [decide_eq_true_eq, G.mem_neighborFinset]
@[simp, grind =] theorem removeIsolated_apply_eq_false {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (ω : V → Bool) (x : V) :
    removeIsolated G ω x = false ↔ ω x = false ∨ ∀ y, G.Adj x y → ω y = false := by
  have hnot := not_congr (removeIsolated_apply_eq_true G ω x)
  rw [Bool.not_eq_true] at hnot; refine hnot.trans ?_; push Not; simp only [Bool.not_eq_true]
  exact ⟨fun h ↦ (em (ω x = false)).imp_right fun hx ↦ h (Bool.eq_true_of_not_eq_false hx),
    fun h hx y hadj ↦ h.elim (fun hf ↦ by simp [hf] at hx) (fun hy ↦ hy y hadj)⟩

/-- `removeIsolated G` is measurable with respect to the product `σ`-algebra on `V → Bool`. -/
theorem measurable_removeIsolated {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    Measurable (removeIsolated G) := by
  refine measurable_pi_iff.mpr fun x ↦ measurable_to_countable' fun b ↦ ?_
  have htrue : MeasurableSet {ω : V → Bool | removeIsolated G ω x = true} := by
    rw [show {ω : V → Bool | removeIsolated G ω x = true} = {ω : V → Bool | ω x = true} ∩
        ⋃ y ∈ G.neighborFinset x, {ω : V → Bool | ω y = true} from by ext ω; simp]
    exact ((measurableSet_singleton true).preimage (measurable_pi_apply x)).inter
      (Finset.measurableSet_biUnion (G.neighborFinset x) fun y _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply y))
  cases b
  · rw [show (fun ω ↦ removeIsolated G ω x) ⁻¹' {false} =
        {ω : V → Bool | removeIsolated G ω x = true}ᶜ from by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]; exact Bool.eq_false_iff]
    exact htrue.compl
  · exact htrue

/-- `(removeIsolated G ω) x` depends only on `ω` on `insert x (G.neighborFinset x)`. -/
theorem removeIsolated_depends_on_closedNeighbor {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {ω₁ ω₂ : V → Bool} {x : V}
    (h : ∀ y ∈ insert x (G.neighborFinset x), ω₁ y = ω₂ y) :
    removeIsolated G ω₁ x = removeIsolated G ω₂ x := by
  have hx : ω₁ x = ω₂ x := h x (Finset.mem_insert_self _ _)
  have hnb : ∀ y ∈ G.neighborFinset x, ω₁ y = ω₂ y := fun y hy ↦ h y (Finset.mem_insert_of_mem hy)
  cases h1 : removeIsolated G ω₁ x <;> symm
  · rw [removeIsolated_apply_eq_false] at h1 ⊢
    exact h1.elim (fun h1x ↦ Or.inl (hx ▸ h1x)) fun h1y ↦ Or.inr fun y hadj ↦ by
      rw [← hnb y ((G.mem_neighborFinset x y).mpr hadj)]; exact h1y y hadj
  · rw [removeIsolated_apply_eq_true] at h1 ⊢; obtain ⟨h1x, y, hadj, hy⟩ := h1
    exact ⟨hx ▸ h1x, y, hadj, by rw [← hnb y ((G.mem_neighborFinset x y).mpr hadj)]; exact hy⟩

/-- Image space `secondLayerSpace G = T(Ω)` of configurations without isolated occupied sites.
-/
def secondLayerSpace {V : Type*} (G : SimpleGraph V) : Set (V → Bool) :=
  {ω' | ∀ x, ω' x = true → ∃ y, G.Adj x y ∧ ω' y = true}
/-- Definitional unfolding of `secondLayerSpace`. -/
theorem secondLayerSpace_def {V : Type*} (G : SimpleGraph V) :
    secondLayerSpace G = {ω' | ∀ x, ω' x = true → ∃ y, G.Adj x y ∧ ω' y = true} := by rfl
@[simp, grind =] theorem mem_secondLayerSpace_iff {V : Type*} {G : SimpleGraph V}
    {ω' : V → Bool} :
    ω' ∈ secondLayerSpace G ↔ ∀ x, ω' x = true → ∃ y, G.Adj x y ∧ ω' y = true := by rfl
/-- The all-false configuration lies in `secondLayerSpace G`. -/
theorem zero_mem_secondLayerSpace {V : Type*} (G : SimpleGraph V) :
    (fun _ : V ↦ false) ∈ secondLayerSpace G := by simp
/-- Every output of `removeIsolated G` lies in `secondLayerSpace G`. -/
theorem removeIsolated_mem_secondLayerSpace {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (ω : V → Bool) : removeIsolated G ω ∈ secondLayerSpace G := by
  rw [mem_secondLayerSpace_iff]; intro x hx; rw [removeIsolated_apply_eq_true] at hx
  obtain ⟨hxω, y, hxy, hyω⟩ := hx
  exact ⟨y, hxy, (removeIsolated_apply_eq_true G ω y).mpr ⟨hyω, x, hxy.symm, hxω⟩⟩
/-- `removeIsolated G` fixes every element of `secondLayerSpace G`. -/
theorem removeIsolated_eq_self_of_mem {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {ω' : V → Bool} (hω' : ω' ∈ secondLayerSpace G) : removeIsolated G ω' = ω' := by
  ext x; cases hx : ω' x
  · exact (removeIsolated_apply_eq_false G ω' x).mpr (Or.inl hx)
  · exact (removeIsolated_apply_eq_true G ω' x).mpr ⟨hx, hω' x hx⟩
/-- The range of `removeIsolated G` equals `secondLayerSpace G`. -/
theorem range_removeIsolated_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    Set.range (removeIsolated G) = secondLayerSpace G := by
  ext ω'; exact ⟨fun ⟨ω, h⟩ ↦ h ▸ removeIsolated_mem_secondLayerSpace G ω,
    fun h ↦ ⟨ω', removeIsolated_eq_self_of_mem G h⟩⟩

private lemma secondLayerSpace_eq_iInter {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    secondLayerSpace G = ⋂ x : V, ({ω' : V → Bool | ω' x = false} ∪
      ⋃ y ∈ G.neighborFinset x, {ω' : V → Bool | ω' y = true}) := by
  ext ω'; simp only [mem_secondLayerSpace_iff, Set.mem_iInter, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_iUnion, G.mem_neighborFinset]
  exact forall_congr' fun x ↦ by cases hx : ω' x <;> simp
/-- `secondLayerSpace G` is closed in the product topology on `V → Bool`. -/
theorem isClosed_secondLayerSpace {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    IsClosed (secondLayerSpace G) := by
  rw [secondLayerSpace_eq_iInter]
  exact isClosed_iInter fun x ↦ (isClosed_singleton.preimage (continuous_apply x)).union
    (isClosed_biUnion_finset fun y _ ↦ isClosed_singleton.preimage (continuous_apply y))
/-- On a countable locally finite graph, `secondLayerSpace G` is measurable. -/
theorem measurableSet_secondLayerSpace {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [Countable V] : MeasurableSet (secondLayerSpace G) := by
  rw [secondLayerSpace_eq_iInter]
  exact MeasurableSet.iInter fun x ↦
    ((measurableSet_singleton false).preimage (measurable_pi_apply x)).union
      (Finset.measurableSet_biUnion (G.neighborFinset x) fun y _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply y))

/-- The non-isolation map `T` viewed as a map into the subtype `secondLayerSpace G`. -/
noncomputable def removeIsolatedMap {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    (V → Bool) → secondLayerSpace G :=
  fun ω ↦ ⟨removeIsolated G ω, removeIsolated_mem_secondLayerSpace G ω⟩
/-- Definitional unfolding of `removeIsolatedMap`. -/
theorem removeIsolatedMap_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    removeIsolatedMap G =
      fun ω ↦ ⟨removeIsolated G ω, removeIsolated_mem_secondLayerSpace G ω⟩ := by rfl
@[simp] theorem coe_removeIsolatedMap {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (ω : V → Bool) : (removeIsolatedMap G ω : V → Bool) = removeIsolated G ω := by rfl
/-- `removeIsolatedMap G` is measurable into the subspace `secondLayerSpace G`. -/
theorem measurable_removeIsolatedMap {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    Measurable (removeIsolatedMap G) := (measurable_removeIsolated G).subtype_mk

/-- The second-layer measure $\mu'_p = \mu_p \circ T^{-1}$ on `secondLayerSpace G`. -/
noncomputable def secondLayerMeasure {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : ℝ) : Measure (secondLayerSpace G) := (bernoulliField V p).map (removeIsolatedMap G)
/-- Definitional unfolding of `secondLayerMeasure`. -/
theorem secondLayerMeasure_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (p : ℝ) :
    secondLayerMeasure G p = (bernoulliField V p).map (removeIsolatedMap G) := by rfl
/-- `secondLayerMeasure G p` is a probability measure. -/
instance instIsProbabilityMeasureSecondLayerMeasure {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (p : ℝ) : IsProbabilityMeasure (secondLayerMeasure G p) := by
  rw [secondLayerMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_removeIsolatedMap G).aemeasurable).mpr
    inferInstance
/-- Evaluation of `secondLayerMeasure G p` on measurable subsets of `secondLayerSpace G`. -/
theorem secondLayerMeasure_apply {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (p : ℝ)
    {s : Set (secondLayerSpace G)} (hs : MeasurableSet s) :
    secondLayerMeasure G p s = bernoulliField V p (removeIsolatedMap G ⁻¹' s) := by
  rw [secondLayerMeasure_def, Measure.map_apply (measurable_removeIsolatedMap G) hs]
/-- Real evaluation of `secondLayerMeasure G p` on measurable subsets of `secondLayerSpace G`. -/
theorem secondLayerMeasure_real_apply {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (p : ℝ)
    {s : Set (secondLayerSpace G)} (hs : MeasurableSet s) :
    (secondLayerMeasure G p).real s = (bernoulliField V p).real (removeIsolatedMap G ⁻¹' s) := by
  rw [measureReal_def, measureReal_def, secondLayerMeasure_apply G p hs]

end BernoulliAndRemoval

section GroundStatesAndConstrainedModel

variable {V : Type*} {G : SimpleGraph V}

/-- The type-`0` alternating ground state $\omega^0_x = 1_{\text{odd}(d(\rho, x))}$. -/
noncomputable def groundState0 (G : SimpleGraph V) (ρ : V) : V → Bool :=
  fun x ↦ @decide (Odd (G.dist ρ x)) (Classical.propDecidable _)
/-- Definitional unfolding of `groundState0`. -/
theorem groundState0_def (G : SimpleGraph V) (ρ : V) :
    groundState0 G ρ = fun x ↦ @decide (Odd (G.dist ρ x)) (Classical.propDecidable _) := by rfl
@[simp] theorem groundState0_apply_eq_true (G : SimpleGraph V) (ρ x : V) :
    groundState0 G ρ x = true ↔ Odd (G.dist ρ x) := by rw [groundState0_def]; simp
@[simp] theorem groundState0_apply_eq_false (G : SimpleGraph V) (ρ x : V) :
    groundState0 G ρ x = false ↔ Even (G.dist ρ x) := by
  rw [groundState0_def]; simp [Nat.not_odd_iff_even]
@[simp] theorem groundState0_root (G : SimpleGraph V) (ρ : V) :
    groundState0 G ρ ρ = false := by simp

/-- The type-`1` alternating ground state $\omega^1_x = 1_{\text{even}(d(\rho, x))}$. -/
noncomputable def groundState1 (G : SimpleGraph V) (ρ : V) : V → Bool :=
  fun x ↦ @decide (Even (G.dist ρ x)) (Classical.propDecidable _)
/-- Definitional unfolding of `groundState1`. -/
theorem groundState1_def (G : SimpleGraph V) (ρ : V) :
    groundState1 G ρ = fun x ↦ @decide (Even (G.dist ρ x)) (Classical.propDecidable _) := by rfl
@[simp] theorem groundState1_apply_eq_true (G : SimpleGraph V) (ρ x : V) :
    groundState1 G ρ x = true ↔ Even (G.dist ρ x) := by rw [groundState1_def]; simp
@[simp] theorem groundState1_apply_eq_false (G : SimpleGraph V) (ρ x : V) :
    groundState1 G ρ x = false ↔ Odd (G.dist ρ x) := by
  rw [groundState1_def]; simp [Nat.not_even_iff_odd]
@[simp] theorem groundState1_root (G : SimpleGraph V) (ρ : V) :
    groundState1 G ρ ρ = true := by simp

/-- `groundState0` and `groundState1` are bitwise complements of each other. -/
theorem groundState0_eq_not_groundState1 (G : SimpleGraph V) (ρ x : V) :
    groundState0 G ρ x = !(groundState1 G ρ x) := by
  cases h : groundState1 G ρ x <;>
    [rw [groundState1_apply_eq_false] at h; rw [groundState1_apply_eq_true] at h] <;> simp [h]
/-- `groundState0 G ρ` and `groundState1 G ρ` are distinct. -/
theorem groundState0_ne_groundState1 (G : SimpleGraph V) (ρ : V) :
    groundState0 G ρ ≠ groundState1 G ρ := by
  intro h; have hρ := congrFun h ρ; simp at hρ
/-- On a tree, `groundState0 G ρ` has no non-isolated occupied sites. -/
theorem groundState0_mem_isolated (hG : G.IsTree) [G.LocallyFinite] (ρ : V) :
    removeIsolated G (groundState0 G ρ) = fun _ ↦ false := by
  ext x; rw [removeIsolated_apply_eq_false]
  cases hx : groundState0 G ρ x
  · exact Or.inl rfl
  · rw [groundState0_apply_eq_true] at hx; refine Or.inr fun y hadj ↦ ?_
    rw [groundState0_apply_eq_false]; rcases adj_dist_cases hG hadj with h | h
    · rw [h]; simpa [Nat.even_add_one] using hx
    · rw [h] at hx; simpa [Nat.odd_add_one, Nat.not_odd_iff_even] using hx
/-- On a tree, `groundState1 G ρ` has no non-isolated occupied sites. -/
theorem groundState1_mem_isolated (hG : G.IsTree) [G.LocallyFinite] (ρ : V) :
    removeIsolated G (groundState1 G ρ) = fun _ ↦ false := by
  ext x; rw [removeIsolated_apply_eq_false]
  cases hx : groundState1 G ρ x
  · exact Or.inl rfl
  · rw [groundState1_apply_eq_true] at hx; refine Or.inr fun y hadj ↦ ?_
    rw [groundState1_apply_eq_false]; rcases adj_dist_cases hG hadj with h | h
    · rw [h]; simpa [Nat.odd_add_one] using hx
    · rw [h] at hx; simpa [Nat.even_add_one, Nat.not_even_iff_odd] using hx

/-- The configuration $\omega^*$ supported on the closed unit ball $B_1(\rho)$. -/
noncomputable def omegaStar (G : SimpleGraph V) (ρ : V) : V → Bool :=
  fun x ↦ @decide (G.dist ρ x ≤ 1) (Nat.decLe _ _)
/-- Definitional unfolding of `omegaStar`. -/
theorem omegaStar_def (G : SimpleGraph V) (ρ : V) :
    omegaStar G ρ = fun x ↦ @decide (G.dist ρ x ≤ 1) (Nat.decLe _ _) := by rfl
@[simp] theorem omegaStar_apply_eq_true (G : SimpleGraph V) (ρ x : V) :
    omegaStar G ρ x = true ↔ G.dist ρ x ≤ 1 := by rw [omegaStar_def]; simp
@[simp] theorem omegaStar_apply_eq_false (G : SimpleGraph V) (ρ x : V) :
    omegaStar G ρ x = false ↔ 1 < G.dist ρ x := by rw [omegaStar_def]; simp
@[simp] theorem omegaStar_root (G : SimpleGraph V) (ρ : V) : omegaStar G ρ ρ = true := by simp
/-- In a tree where `ρ` has at least one neighbor, `omegaStar G ρ` lies in
`secondLayerSpace G`. -/
theorem omegaStar_mem_secondLayerSpace (hG : G.IsTree) [G.LocallyFinite] {ρ : V}
    (hdeg : 1 ≤ G.degree ρ) : omegaStar G ρ ∈ secondLayerSpace G := by
  rw [mem_secondLayerSpace_iff]; intro x hx; rw [omegaStar_apply_eq_true] at hx
  rcases Nat.lt_or_eq_of_le hx with hlt | heq
  · have hx0 : G.vertexLength ρ x = 0 := by rw [SimpleGraph.vertexLength_def]; omega
    have hxρ : x = ρ := hG.vertexLength_eq_zero_iff.mp hx0; subst hxρ
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg)
    have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    exact ⟨y, hadj, (omegaStar_apply_eq_true G x y).mpr
      (le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr hadj))⟩
  · exact ⟨ρ, (SimpleGraph.dist_eq_one_iff_adj.mp heq).symm, by simp⟩

/-- First-layer isolation event $\{T_{B_R}(\sigma_{B_R} 1_{B_R^c}) = 0'_{B_R}\}$ on $B_R(\rho)$
with all-occupied external boundary condition. -/
noncomputable def constrainedFirstLayerEvent (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (R : ℕ) : Set (V → Bool) :=
  {ω | ∀ x ∈ hG.ballFinset ρ R, removeIsolated G
    (ProbabilityTheory.spliceConfig (hG.ballFinset ρ R) ω (fun _ ↦ true)) x = false}
/-- Definitional unfolding of `constrainedFirstLayerEvent`. -/
theorem constrainedFirstLayerEvent_def (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) :
    constrainedFirstLayerEvent hG ρ R = {ω | ∀ x ∈ hG.ballFinset ρ R, removeIsolated G
      (ProbabilityTheory.spliceConfig (hG.ballFinset ρ R) ω (fun _ ↦ true)) x = false} := by rfl
@[simp] theorem mem_constrainedFirstLayerEvent_iff (hG : G.IsTree) [G.LocallyFinite]
    {ρ : V} {R : ℕ} {ω : V → Bool} :
    ω ∈ constrainedFirstLayerEvent hG ρ R ↔ ∀ x ∈ hG.ballFinset ρ R, removeIsolated G
      (ProbabilityTheory.spliceConfig (hG.ballFinset ρ R) ω (fun _ ↦ true)) x = false := by rfl
/-- Membership in `constrainedFirstLayerEvent hG ρ R` depends only on coordinates in
`hG.ballFinset ρ R`. -/
theorem constrainedFirstLayerEvent_congr (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {R : ℕ}
    {ω₁ ω₂ : V → Bool} (h : ∀ x ∈ hG.ballFinset ρ R, ω₁ x = ω₂ x) :
    ω₁ ∈ constrainedFirstLayerEvent hG ρ R ↔ ω₂ ∈ constrainedFirstLayerEvent hG ρ R := by
  have hsp : ProbabilityTheory.spliceConfig (hG.ballFinset ρ R) ω₁ (fun _ ↦ true) =
      ProbabilityTheory.spliceConfig (hG.ballFinset ρ R) ω₂ (fun _ ↦ true) := by
    ext y; by_cases hy : y ∈ hG.ballFinset ρ R <;> simp [hy, h]
  simp only [mem_constrainedFirstLayerEvent_iff, hsp]
/-- `constrainedFirstLayerEvent hG ρ R` is measurable. -/
theorem measurableSet_constrainedFirstLayerEvent (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (R : ℕ) : MeasurableSet (constrainedFirstLayerEvent hG ρ R) := by
  rw [show constrainedFirstLayerEvent hG ρ R = ⋂ x ∈ hG.ballFinset ρ R, {ω : V → Bool |
      removeIsolated G (ProbabilityTheory.spliceConfig (hG.ballFinset ρ R) ω
        (fun _ ↦ true)) x = false} from by ext ω; simp]
  refine Finset.measurableSet_biInter (hG.ballFinset ρ R) fun x _ ↦ ?_
  have hs : Measurable fun ω : V → Bool ↦
      ProbabilityTheory.spliceConfig (hG.ballFinset ρ R) ω (fun _ ↦ true) :=
    (ProbabilityTheory.measurable_uncurry_spliceConfig (hG.ballFinset ρ R)).comp
      (measurable_id.prodMk measurable_const)
  exact ((measurable_pi_apply x).comp ((measurable_removeIsolated G).comp hs))
    (measurableSet_singleton false)
/-- For `p ∈ (0, 1)`, `constrainedFirstLayerEvent hG ρ R` has strictly positive `bernoulliField`
measure. -/
theorem bernoulliField_constrainedFirstLayerEvent_pos (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ) :
    0 < bernoulliField V p (constrainedFirstLayerEvent hG ρ R) := by
  have hsub : {ω : V → Bool | ∀ x ∈ hG.ballFinset ρ R, ω x = false} ⊆
      constrainedFirstLayerEvent hG ρ R := fun ω hω x hx ↦
    (removeIsolated_apply_eq_false G _ x).mpr (Or.inl (by simp [hx, hω x hx]))
  exact lt_of_lt_of_le
    (bernoulliField_cylinder_pos hp (hG.ballFinset ρ R) (fun _ ↦ false)) (measure_mono hsub)

/-- Constrained first-layer measure $\nu_{B_R}$ conditioned on isolation on $B_R(\rho)$ with
all-occupied boundary condition outside $B_R(\rho)$. -/
noncomputable def constrainedFirstLayerMeasure (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (p : ℝ) (R : ℕ) : Measure (V → Bool) :=
  ProbabilityTheory.cond (bernoulliField V p) (constrainedFirstLayerEvent hG ρ R)
/-- Definitional unfolding of `constrainedFirstLayerMeasure`. -/
theorem constrainedFirstLayerMeasure_def (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (p : ℝ) (R : ℕ) : constrainedFirstLayerMeasure hG ρ p R =
      ProbabilityTheory.cond (bernoulliField V p) (constrainedFirstLayerEvent hG ρ R) := by rfl
/-- For `p ∈ (0, 1)`, `constrainedFirstLayerMeasure hG ρ p R` is a probability measure. -/
theorem isProbabilityMeasure_constrainedFirstLayerMeasure (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ) :
    IsProbabilityMeasure (constrainedFirstLayerMeasure hG ρ p R) := by
  rw [constrainedFirstLayerMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure
    (bernoulliField_constrainedFirstLayerEvent_pos hG ρ hp R).ne'
/-- Evaluation of `constrainedFirstLayerMeasure` on any event `A`. -/
theorem constrainedFirstLayerMeasure_apply (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (p : ℝ) (R : ℕ) (A : Set (V → Bool)) :
    constrainedFirstLayerMeasure hG ρ p R A =
      (bernoulliField V p (constrainedFirstLayerEvent hG ρ R))⁻¹ *
        bernoulliField V p (constrainedFirstLayerEvent hG ρ R ∩ A) := by
  rw [constrainedFirstLayerMeasure_def,
    ProbabilityTheory.cond_apply (measurableSet_constrainedFirstLayerEvent hG ρ R)]

/-- Extend a finite configuration `ω : Λ → Bool` by `false` on `B_R \ Λ` and `true` outside
`B_R`. -/
noncomputable def constrainedExtend (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ)
    (Λ : Finset V) (ω : Λ → Bool) : V → Bool :=
  fun x ↦ @dite Bool (x ∈ Λ) (Classical.propDecidable _) (fun h ↦ ω ⟨x, h⟩)
    (fun _ ↦ @ite Bool (x ∈ hG.ballFinset ρ R) (Classical.propDecidable _) false true)
/-- Definitional unfolding of `constrainedExtend`. -/
theorem constrainedExtend_def (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ)
    (Λ : Finset V) (ω : Λ → Bool) : constrainedExtend hG ρ R Λ ω =
      fun x ↦ @dite Bool (x ∈ Λ) (Classical.propDecidable _) (fun h ↦ ω ⟨x, h⟩)
        (fun _ ↦ @ite Bool (x ∈ hG.ballFinset ρ R) (Classical.propDecidable _) false true) := by
  rfl
@[simp] theorem constrainedExtend_of_mem (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {R : ℕ}
    {Λ : Finset V} (ω : Λ → Bool) {x : V} (hx : x ∈ Λ) :
    constrainedExtend hG ρ R Λ ω x = ω ⟨x, hx⟩ := by rw [constrainedExtend_def]; simp [hx]
@[simp] theorem constrainedExtend_of_notMem_mem (hG : G.IsTree) [G.LocallyFinite] {ρ : V}
    {R : ℕ} {Λ : Finset V} (ω : Λ → Bool) {x : V} (hx : x ∉ Λ) (hxB : x ∈ hG.ballFinset ρ R) :
    constrainedExtend hG ρ R Λ ω x = false := by rw [constrainedExtend_def]; simp [hx, hxB]
@[simp] theorem constrainedExtend_of_notMem_notMem (hG : G.IsTree) [G.LocallyFinite] {ρ : V}
    {R : ℕ} {Λ : Finset V} (ω : Λ → Bool) {x : V} (hx : x ∉ Λ) (hxB : x ∉ hG.ballFinset ρ R) :
    constrainedExtend hG ρ R Λ ω x = true := by rw [constrainedExtend_def]; simp [hx, hxB]
/-- Extending `(hG.ballFinset ρ R).restrict ω` matches splicing `ω` with `fun _ ↦ true` on
`hG.ballFinset ρ R`. -/
theorem constrainedExtend_ballFinset_eq_spliceConfig (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (R : ℕ) (ω : V → Bool) :
    constrainedExtend hG ρ R (hG.ballFinset ρ R) ((hG.ballFinset ρ R).restrict ω) =
      ProbabilityTheory.spliceConfig (hG.ballFinset ρ R) ω (fun _ ↦ true) := by
  ext x; by_cases hx : x ∈ hG.ballFinset ρ R <;> simp [hx]

/-- Constrained partition function $Z_\Lambda$ summing Bernoulli weights over configurations on
`Λ` whose extension by `0` on `B_R \ Λ` and `1` outside `B_R` is isolated on `B_R`. -/
noncomputable def constrainedPartition (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (p : ℝ) (R : ℕ) (Λ : Finset V) : ℝ := by
  classical
  exact ∑ ω : Λ → Bool, ({ω : Λ → Bool | ∀ x ∈ hG.ballFinset ρ R,
      removeIsolated G (constrainedExtend hG ρ R Λ ω) x = false}.indicator
    (fun ω ↦ bernoulliWeight p Λ (constrainedExtend hG ρ R Λ ω))) ω
/-- Definitional unfolding of `constrainedPartition`. -/
theorem constrainedPartition_def [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (p : ℝ) (R : ℕ) (Λ : Finset V) : constrainedPartition hG ρ p R Λ =
      ∑ ω : Λ → Bool, ({ω : Λ → Bool | ∀ x ∈ hG.ballFinset ρ R,
          removeIsolated G (constrainedExtend hG ρ R Λ ω) x = false}.indicator
        (fun ω ↦ bernoulliWeight p Λ (constrainedExtend hG ρ R Λ ω))) ω := by
  classical
  rw [constrainedPartition]
  exact congrArg (Finset.sum · _) (congrArg (@Finset.univ (Λ → Bool)) (Subsingleton.elim _ _))
/-- For `p ∈ [0, 1]`, `constrainedPartition hG ρ p R Λ` is nonnegative. -/
theorem constrainedPartition_nonneg (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (R : ℕ) (Λ : Finset V) :
    0 ≤ constrainedPartition hG ρ p R Λ := by
  classical
  rw [constrainedPartition_def]
  exact Finset.sum_nonneg fun ω _ ↦
    Set.indicator_nonneg (fun _ _ ↦ bernoulliWeight_nonneg hp Λ _) _
/-- For `p ∈ (0, 1)`, `constrainedPartition hG ρ p R Λ` is strictly positive. -/
theorem constrainedPartition_pos (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ) (Λ : Finset V) :
    0 < constrainedPartition hG ρ p R Λ := by
  classical
  rw [constrainedPartition_def]
  let ω₀ : Λ → Bool := fun _ ↦ false
  have hω₀ : ω₀ ∈ {ω : Λ → Bool | ∀ x ∈ hG.ballFinset ρ R,
      removeIsolated G (constrainedExtend hG ρ R Λ ω) x = false} := fun x hx ↦
    (removeIsolated_apply_eq_false G _ x).mpr
      (Or.inl (by by_cases hxΛ : x ∈ Λ <;> simp [ω₀, hxΛ, hx]))
  have hterm : 0 < ({ω : Λ → Bool | ∀ x ∈ hG.ballFinset ρ R,
      removeIsolated G (constrainedExtend hG ρ R Λ ω) x = false}.indicator
        (fun ω ↦ bernoulliWeight p Λ (constrainedExtend hG ρ R Λ ω))) ω₀ := by
    rw [Set.indicator_of_mem hω₀]; exact bernoulliWeight_pos hp Λ _
  refine lt_of_lt_of_le hterm (Finset.single_le_sum (fun ω _ ↦ ?_) (Finset.mem_univ ω₀))
  exact Set.indicator_nonneg (fun _ _ ↦ bernoulliWeight_nonneg (Set.Ioo_subset_Icc_self hp) Λ _) _

private lemma constrainedFirstLayerEvent_eq_preimage_restrict (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (R : ℕ) : constrainedFirstLayerEvent hG ρ R = (hG.ballFinset ρ R).restrict ⁻¹'
      {ω | ∀ x ∈ hG.ballFinset ρ R,
        removeIsolated G (constrainedExtend hG ρ R (hG.ballFinset ρ R) ω) x = false} := by
  ext x; simp only [mem_constrainedFirstLayerEvent_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [constrainedExtend_ballFinset_eq_spliceConfig]

/-- Real `bernoulliField` probability of any event depending only on the ball `B_R`. -/
theorem bernoulliField_real_preimage_restrict [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (R : ℕ)
    (A : Set (hG.ballFinset ρ R → Bool)) :
    (bernoulliField V p).real ((hG.ballFinset ρ R).restrict ⁻¹' A) =
      ∑ ω : hG.ballFinset ρ R → Bool, A.indicator (fun ω ↦
        bernoulliWeight p (hG.ballFinset ρ R)
          (constrainedExtend hG ρ R (hG.ballFinset ρ R) ω)) ω := by
  classical
  let B := hG.ballFinset ρ R; let res : (V → Bool) → (B → Bool) := B.restrict
  have hsing : ∀ ω : B → Bool,
      (Measure.pi fun _ : B ↦ ProbabilityTheory.bernoulliMeasure true false (unitClamp p)) {ω} =
        ENNReal.ofReal (bernoulliWeight p B (constrainedExtend hG ρ R B ω)) := fun ω ↦ by
    have hcyl : {x : V → Bool | ∀ v ∈ B, x v = constrainedExtend hG ρ R B ω v} =
        res ⁻¹' ({ω} : Set (B → Bool)) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Subtype.forall, res]
      exact forall₂_congr fun v hv ↦ by
        change x v = constrainedExtend hG ρ R B ω v ↔ x v = ω ⟨v, hv⟩
        rw [constrainedExtend_of_mem hG ω hv]
    have hlhs := bernoulliField_cylinder_eq_of_mem hp B (constrainedExtend hG ρ R B ω)
    rwa [hcyl, bernoulliField_def, ← Measure.map_apply (Finset.measurable_restrict B)
      MeasurableSet.of_discrete, Measure.infinitePi_map_restrict] at hlhs
  have hmeas : bernoulliField V p (res ⁻¹' A) = ∑ ω ∈ Finset.univ.filter (· ∈ A),
      ENNReal.ofReal (bernoulliWeight p B (constrainedExtend hG ρ R B ω)) := by
    rw [bernoulliField_def, ← Measure.map_apply (Finset.measurable_restrict B)
      MeasurableSet.of_discrete, Measure.infinitePi_map_restrict]
    conv_lhs => rw [show A = ⋃ ω ∈ Finset.univ.filter (· ∈ A), ({ω} : Set (B → Bool))
      from by ext ω; simp]
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ by simpa [Set.disjoint_singleton] using hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    exact Finset.sum_congr rfl fun ω _ ↦ hsing ω
  rw [measureReal_def, hmeas, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ A
  · simp only [hω, ↓reduceIte, Set.indicator_of_mem,
      ENNReal.toReal_ofReal (bernoulliWeight_nonneg hp B _), B]
  · simp [hω]

/-- For `p ∈ [0, 1]`, `(bernoulliField V p).real (constrainedFirstLayerEvent hG ρ R)` equals
`constrainedPartition hG ρ p R (hG.ballFinset ρ R)`. -/
theorem bernoulliField_real_constrainedFirstLayerEvent_eq (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (R : ℕ) :
    (bernoulliField V p).real (constrainedFirstLayerEvent hG ρ R) =
      constrainedPartition hG ρ p R (hG.ballFinset ρ R) := by
  classical
  rw [constrainedFirstLayerEvent_eq_preimage_restrict,
    bernoulliField_real_preimage_restrict hG ρ hp R, constrainedPartition_def]

/-- Real `constrainedFirstLayerMeasure` of any event depending only on the ball `B_R`. -/
theorem constrainedFirstLayerMeasure_real_preimage_restrict [DecidableEq V]
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ)
    (A : Set (hG.ballFinset ρ R → Bool)) :
    (constrainedFirstLayerMeasure hG ρ p R).real ((hG.ballFinset ρ R).restrict ⁻¹' A) =
      (∑ ω : hG.ballFinset ρ R → Bool, (A ∩ {ω : hG.ballFinset ρ R → Bool |
        ∀ x ∈ hG.ballFinset ρ R, removeIsolated G
          (constrainedExtend hG ρ R (hG.ballFinset ρ R) ω) x = false}).indicator
        (fun ω ↦ bernoulliWeight p (hG.ballFinset ρ R)
          (constrainedExtend hG ρ R (hG.ballFinset ρ R) ω)) ω) /
      constrainedPartition hG ρ p R (hG.ballFinset ρ R) := by
  let B := hG.ballFinset ρ R
  let S : Set (B → Bool) :=
    {ω | ∀ x ∈ B, removeIsolated G (constrainedExtend hG ρ R B ω) x = false}
  have hinter : constrainedFirstLayerEvent hG ρ R ∩ (B.restrict ⁻¹' A) =
      B.restrict ⁻¹' (A ∩ S) := by
    rw [constrainedFirstLayerEvent_eq_preimage_restrict]; ext x; simp [S, B, and_comm]
  rw [measureReal_def, constrainedFirstLayerMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div, hinter]
  change (bernoulliField V p).real (B.restrict ⁻¹' (A ∩ S)) /
      (bernoulliField V p).real (constrainedFirstLayerEvent hG ρ R) = _
  rw [bernoulliField_real_preimage_restrict hG ρ (Set.Ioo_subset_Icc_self hp) R (A ∩ S),
    bernoulliField_real_constrainedFirstLayerEvent_eq hG ρ (Set.Ioo_subset_Icc_self hp) R]

/-- Exact Boltzmann-weight formula for `constrainedFirstLayerMeasure` on full-ball cylinder events
$\{\sigma_{B_R} = \eta_{B_R}\}$. -/
theorem constrainedFirstLayerMeasure_apply_eq_div_partition (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ) (η : V → Bool) :
    (constrainedFirstLayerMeasure hG ρ p R).real
        {ω | ∀ x ∈ hG.ballFinset ρ R, ω x = η x} =
      @ite ℝ (η ∈ constrainedFirstLayerEvent hG ρ R) (Classical.propDecidable _)
        (bernoulliWeight p (hG.ballFinset ρ R) η /
          constrainedPartition hG ρ p R (hG.ballFinset ρ R)) 0 := by
  classical
  let B := hG.ballFinset ρ R; let E := constrainedFirstLayerEvent hG ρ R
  rw [measureReal_def, constrainedFirstLayerMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div]
  change (bernoulliField V p).real (E ∩ {ω | ∀ x ∈ B, ω x = η x}) /
      (bernoulliField V p).real E = _
  rw [bernoulliField_real_constrainedFirstLayerEvent_eq hG ρ (Set.Ioo_subset_Icc_self hp) R]
  by_cases hη : η ∈ E
  · have hinter : E ∩ {ω | ∀ x ∈ B, ω x = η x} = {ω | ∀ x ∈ B, ω x = η x} :=
      Set.inter_eq_right.mpr fun ω hω ↦ (constrainedFirstLayerEvent_congr hG hω).mpr hη
    rw [hinter, bernoulliField_real_cylinder_eq (Set.Ioo_subset_Icc_self hp) B η,
      ite_eq_left_iff.mpr fun h ↦ absurd hη h]
  · have hinter : E ∩ {ω | ∀ x ∈ B, ω x = η x} = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hωE, hω⟩; exact hη ((constrainedFirstLayerEvent_congr hG hω).mp hωE)
    rw [hinter, measureReal_empty, zero_div, ite_eq_right_iff.mpr fun h ↦ absurd h hη]

end GroundStatesAndConstrainedModel

end Papers.arxiv_2304_03102
