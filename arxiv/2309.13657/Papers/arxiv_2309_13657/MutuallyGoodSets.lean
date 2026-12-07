module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Probabilistic
   Model for Data Redundancy in the Feature Domain", arXiv:2309.13657 (v1),
   https://arxiv.org/abs/2309.13657. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13657.Defs

/-!
# Mutually Good Sets, Constraints, and Graph Independent-Set Theory (`arXiv:2309.13657v1`)

This module develops the deterministic theory of mutually good `B`-constrained sets from
Ghurumuruhan Ganesan, *"A Probabilistic Model for Data Redundancy in the Feature Domain"*
(`arXiv:2309.13657v1`, lines 353–434), under standard Lean axioms:

1. **Goodness functions (`Definition 1`)**: empty-set image, antitonicity,
   singleton symmetry, `IsGoodnessFunction.mem_iff_forall_singleton`, and disjointness under
   `IsIrreflexiveGoodness`.
2. **Mutually good subsets & extension (displays `(2.16)`–`(2.19)`, `main.tex`, lines 413–434)**:
   hereditary closure,
   pairwise characterization `IsGoodnessFunction.isMutuallyGood_iff_pairwise`, and insertion lemma
   `IsGoodnessFunction.isMutuallyGood_insert`.
3. **Constraint and exteriority helpers**: singleton constraint characterization and sufficient
   conditions for `IsExteriorGoodnessConstraint`.
4. **Graph independent-set instances**: verification that `graphGoodness G`,
   `graphExteriorGoodness G`, and `graphConstraint G` characterize `G.IsIndepSet`, and
   step-extensibility of `graphConstraint G`.
5. **Fraction identities**: `goodFractionAll_zero` and `goodFractionConstrained_zero`.
-/

public section

namespace Papers.arxiv_2309_13657

open Finset

variable {U E : Type*}

/-! ### Section 1: Goodness Functions (`Definition 1`) -/

/-- Property `(i)` of a goodness function: `S₁ ⊆ f S₂ ↔ S₂ ⊆ f S₁`. -/
lemma IsGoodnessFunction.subset_iff [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) (S₁ S₂ : Finset U) :
    S₁ ⊆ f S₂ ↔ S₂ ⊆ f S₁ :=
  (isGoodnessFunction_def f).mp hf |>.1 S₁ S₂

/-- Property `(ii)` of a goodness function: `f (S₁ ∪ S₂) = f S₁ ∩ f S₂`. -/
lemma IsGoodnessFunction.map_union [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) (S₁ S₂ : Finset U) :
    f (S₁ ∪ S₂) = f S₁ ∩ f S₂ :=
  (isGoodnessFunction_def f).mp hf |>.2 S₁ S₂

/-- Any goodness function on a finite universe maps the empty set to `Finset.univ`. -/
lemma IsGoodnessFunction.map_empty [Fintype U] [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) :
    f ∅ = Finset.univ :=
  Finset.univ_subset_iff.mp ((hf.subset_iff Finset.univ ∅).mpr (Finset.empty_subset _))

/-- A goodness function is antitone with respect to subset inclusion. -/
lemma IsGoodnessFunction.antitone [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) :
    Antitone f := by
  intro S₁ S₂ h
  rw [← Finset.union_eq_right.mpr h, hf.map_union]
  exact Finset.inter_subset_left

/-- Pointwise symmetry of a goodness function on singletons: `x ∈ f {y} ↔ y ∈ f {x}`. -/
lemma IsGoodnessFunction.mem_singleton_comm [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) {x y : U} :
    x ∈ f {y} ↔ y ∈ f {x} := by
  rw [← Finset.singleton_subset_iff, hf.subset_iff, Finset.singleton_subset_iff]

/-- An element `x` belongs to `f S` if and only if `x ∈ f {y}` for every `y ∈ S`. -/
lemma IsGoodnessFunction.mem_iff_forall_singleton [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) {S : Finset U} {x : U} :
    x ∈ f S ↔ ∀ y ∈ S, x ∈ f {y} := by
  rw [← Finset.singleton_subset_iff, hf.subset_iff]
  exact ⟨fun h y hy ↦ hf.mem_singleton_comm.mp (h hy),
    fun h y hy ↦ hf.mem_singleton_comm.mp (h y hy)⟩

/-- If a goodness function `f` is irreflexive, then `S` and `f S` are disjoint for every set
`S`. -/
lemma IsGoodnessFunction.disjoint_of_isIrreflexiveGoodness [DecidableEq U]
    {f : Finset U → Finset U} (hf : IsGoodnessFunction f) (hirr : IsIrreflexiveGoodness f)
    (S : Finset U) :
    Disjoint S (f S) :=
  Finset.disjoint_left.mpr fun x hxS hxfS ↦
    ((isIrreflexiveGoodness_def f).mp hirr x) ((hf.mem_iff_forall_singleton.mp hxfS) x hxS)

/-! ### Section 2: Mutually Good Sets and Inductive Extension (displays `(2.16)`–`(2.19)`) -/

/-- Every singleton subset `{x}` is mutually good with respect to any goodness function `f`. -/
lemma IsGoodnessFunction.isMutuallyGood_singleton [DecidableEq U]
    {f : Finset U → Finset U} (hf : IsGoodnessFunction f) (x : U) :
    IsMutuallyGood f {x} := by
  rw [isMutuallyGood_def]
  intro I hI
  rcases Finset.subset_singleton_iff.mp hI with rfl | rfl
  · rw [Finset.sdiff_empty, hf.subset_iff]
    exact Finset.empty_subset _
  · rw [Finset.sdiff_self]
    exact Finset.empty_subset _

/-- Mutual goodness is hereditary under taking subsets. -/
lemma IsMutuallyGood.subset [DecidableEq U] {f : Finset U → Finset U} {S T : Finset U}
    (hT : IsMutuallyGood f T) (hST : S ⊆ T) :
    IsMutuallyGood f S := by
  rw [isMutuallyGood_def] at hT ⊢
  exact fun I hI ↦ (Finset.sdiff_subset_sdiff hST Subset.rfl).trans (hT I (hI.trans hST))

/-- Mutual goodness is equivalent to checking `S \ I ⊆ f I` over strict subsets `I ⊂ S`
(`main.tex`, line 360). -/
lemma isMutuallyGood_iff_ssubset [DecidableEq U] {f : Finset U → Finset U} {S : Finset U} :
    IsMutuallyGood f S ↔ ∀ I ⊂ S, S \ I ⊆ f I := by
  rw [isMutuallyGood_def]
  refine ⟨fun h I hI ↦ h I hI.1, fun h I hI ↦ ?_⟩
  rcases hI.eq_or_ssubset with rfl | hss
  · simp
  · exact h I hss

/-- For a goodness function `f`, a set `S` is mutually good if and only if every pair of distinct
elements `u, v ∈ S` satisfies `u ∈ f {v}`. -/
lemma IsGoodnessFunction.isMutuallyGood_iff_pairwise [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) {S : Finset U} :
    IsMutuallyGood f S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ∈ f {v} := by
  rw [isMutuallyGood_def]
  constructor
  · intro hS u hu v hv huv
    have hsub : {v} ⊆ S := Finset.singleton_subset_iff.mpr hv
    exact hS {v} hsub (Finset.mem_sdiff.mpr ⟨hu, by simp [huv]⟩)
  · intro hpair I hI u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huS, huI⟩
    exact hf.mem_iff_forall_singleton.mpr fun v hvI ↦
      hpair u huS v (hI hvI) (ne_of_mem_of_not_mem hvI huI).symm

/-- Inductive extension step (Case 1a): if `x ∈ f S`, `I ⊆ insert x S`, and
`x ∉ I`, then `x ∈ f I`. -/
lemma IsGoodnessFunction.mem_of_notMem_of_subset_insert [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) {S I : Finset U} {x : U} (hx : x ∈ f S)
    (hI : I ⊆ insert x S) (hxI : x ∉ I) :
    x ∈ f I :=
  hf.antitone ((Finset.subset_insert_iff_of_notMem hxI).mp hI) hx

/-- Inductive extension step (Case 1b): if `S` is mutually good, `I ⊆ insert x S`,
and `x ∉ I`, then `(insert x S) \ (I ∪ {x}) ⊆ f I`. -/
lemma IsMutuallyGood.sdiff_union_singleton_subset [DecidableEq U] {f : Finset U → Finset U}
    {S I : Finset U} {x : U} (hS : IsMutuallyGood f S)
    (hI : I ⊆ insert x S) (hxI : x ∉ I) :
    (insert x S) \ (I ∪ {x}) ⊆ f I := by
  rw [isMutuallyGood_def] at hS
  have hIS : I ⊆ S := (Finset.subset_insert_iff_of_notMem hxI).mp hI
  refine Subset.trans ?_ (hS I hIS)
  intro y hy
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
    Finset.mem_singleton, not_or] at hy ⊢
  exact ⟨hy.1.resolve_left hy.2.2, hy.2.1⟩

/-- Inductive extension step (Case 2a): if `x ∈ f S` and `x ∈ I`, then
`(insert x S) \ I ⊆ f {x}`. -/
lemma IsGoodnessFunction.insert_sdiff_subset_singleton [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) {S I : Finset U} {x : U} (hx : x ∈ f S) (hxI : x ∈ I) :
    (insert x S) \ I ⊆ f {x} := by
  have hSx : S ⊆ f {x} := (hf.subset_iff {x} S).mp (Finset.singleton_subset_iff.mpr hx)
  refine Subset.trans ?_ hSx
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hy_ins, hyI⟩
  rcases Finset.mem_insert.mp hy_ins with rfl | hyS
  · exact (hyI hxI).elim
  · exact hyS

/-- Inductive extension step (Case 2b): if `S` is mutually good, `I ⊆ insert x S`,
and `x ∈ I`, then `(insert x S) \ I ⊆ f (I.erase x)`. -/
lemma IsMutuallyGood.insert_sdiff_subset_erase [DecidableEq U] {f : Finset U → Finset U}
    {S I : Finset U} {x : U} (hS : IsMutuallyGood f S) (hI : I ⊆ insert x S) (hxI : x ∈ I) :
    (insert x S) \ I ⊆ f (I.erase x) := by
  rw [isMutuallyGood_def] at hS
  have h_erase : I.erase x ⊆ S := by
    intro y hy
    rcases Finset.mem_erase.mp hy with ⟨hyx, hyI⟩
    exact (Finset.mem_insert.mp (hI hyI)).resolve_left hyx
  refine Subset.trans ?_ (hS (I.erase x) h_erase)
  intro y hy
  rcases Finset.mem_sdiff.mp hy with ⟨hy_ins, hyI⟩
  rcases Finset.mem_insert.mp hy_ins with rfl | hyS
  · exact (hyI hxI).elim
  · exact Finset.mem_sdiff.mpr ⟨hyS, fun h ↦ hyI (Finset.mem_of_mem_erase h)⟩

/-- Adjoining an element `x ∈ f S` to a mutually good set `S` produces a mutually good set
`insert x S` (`main.tex`, lines 412–434). -/
theorem IsGoodnessFunction.isMutuallyGood_insert [DecidableEq U] {f : Finset U → Finset U}
    (hf : IsGoodnessFunction f) {S : Finset U} {x : U} (hS : IsMutuallyGood f S)
    (hx : x ∈ f S) :
    IsMutuallyGood f (insert x S) := by
  rw [isMutuallyGood_def]
  intro I hI
  by_cases hxI : x ∈ I
  · have h_union : f I = f (I.erase x) ∩ f {x} := by
      conv_lhs => rw [← Finset.insert_erase hxI, Finset.insert_eq, Finset.union_comm]
      exact hf.map_union (I.erase x) {x}
    rw [h_union]
    exact Finset.subset_inter (hS.insert_sdiff_subset_erase hI hxI)
      (hf.insert_sdiff_subset_singleton hx hxI)
  · intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_ins, hyI⟩
    rcases Finset.mem_insert.mp hy_ins with rfl | hyS
    · exact hf.mem_of_notMem_of_subset_insert hx hI hxI
    · by_cases hyx : y = x
      · subst hyx
        exact hf.mem_of_notMem_of_subset_insert hx hI hxI
      · apply hS.sdiff_union_singleton_subset hI hxI
        simp [hyS, hyI, hyx]

/-! ### Section 3: Constraint and Exteriority Helpers -/

/-- A singleton `{x}` is `B`-constrained if and only if `x ∉ constraintViolationSet g B ∅`. -/
lemma isConstrainedSet_singleton_iff [Fintype U] [DecidableEq U] {g : U → Finset U → E}
    {B : Set E} {x : U} :
    IsConstrainedSet g B {x} ↔ x ∉ constraintViolationSet g B ∅ := by
  simp [isConstrainedSet_def]

/-- Any irreflexive goodness function satisfies `IsExteriorGoodnessConstraint` with respect to
arbitrary constraints `(g, B)`. -/
lemma IsGoodnessFunction.isExteriorGoodnessConstraint_of_isIrreflexiveGoodness
    [Fintype U] [DecidableEq U] {f : Finset U → Finset U} (hf : IsGoodnessFunction f)
    (hirr : IsIrreflexiveGoodness f) (g : U → Finset U → E) (B : Set E) :
    IsExteriorGoodnessConstraint f g B := by
  rw [isExteriorGoodnessConstraint_def]
  exact fun I ↦ (hf.disjoint_of_isIrreflexiveGoodness hirr I).mono_right Finset.sdiff_subset

/-- If every element of `I` belongs to `constraintViolationSet g B I`, then
`IsExteriorGoodnessConstraint f g B` holds for any `f`. -/
lemma isExteriorGoodnessConstraint_of_subset_constraintViolationSet [Fintype U] [DecidableEq U]
    (f : Finset U → Finset U) {g : U → Finset U → E} {B : Set E}
    (h : ∀ I : Finset U, I ⊆ constraintViolationSet g B I) :
    IsExteriorGoodnessConstraint f g B := by
  rw [isExteriorGoodnessConstraint_def]
  exact fun I ↦ Finset.disjoint_left.mpr fun _ hxI hxs ↦ (Finset.mem_sdiff.mp hxs).2 (h I hxI)

/-! ### Section 4: Graph Independent-Set Examples (`main.tex`, lines 362 and 370) -/

section GraphExamples

variable [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj]

/-- The non-adjacency map `graphGoodness G` is a goodness function. -/
theorem isGoodnessFunction_graphGoodness : IsGoodnessFunction (graphGoodness G) := by
  rw [isGoodnessFunction_def]
  refine ⟨fun S₁ S₂ ↦ ?_, fun S₁ S₂ ↦ ?_⟩
  · simp only [Finset.subset_iff, mem_graphGoodness_iff]
    exact ⟨fun h v hv u hu hadj ↦ h hu v hv hadj.symm,
      fun h u hu v hv hadj ↦ h hv u hu hadj.symm⟩
  · ext u
    simp only [mem_graphGoodness_iff, Finset.mem_union, Finset.mem_inter]
    aesop

/-- The exterior non-adjacency map `graphExteriorGoodness G` is a goodness function. -/
theorem isGoodnessFunction_graphExteriorGoodness :
    IsGoodnessFunction (graphExteriorGoodness G) := by
  rw [isGoodnessFunction_def]
  refine ⟨fun S₁ S₂ ↦ ?_, fun S₁ S₂ ↦ ?_⟩
  · simp only [Finset.subset_iff, mem_graphExteriorGoodness_iff]
    constructor
    · intro h v hv
      refine ⟨fun hv₁ ↦ (h hv₁).1 hv, fun u hu hadj ↦ (h hu).2 v hv hadj.symm⟩
    · intro h u hu
      refine ⟨fun hu₂ ↦ (h hu₂).1 hu, fun v hv hadj ↦ (h hv).2 u hu hadj.symm⟩
  · ext u
    simp only [mem_graphExteriorGoodness_iff, Finset.mem_union, Finset.mem_inter]
    aesop

/-- The exterior graph goodness function is irreflexive. -/
theorem isIrreflexiveGoodness_graphExteriorGoodness :
    IsIrreflexiveGoodness (graphExteriorGoodness G) := by
  rw [isIrreflexiveGoodness_def]
  intro x
  simp

/-- The exterior graph goodness function satisfies `IsExteriorGoodnessConstraint` for every
constraint `(g, B)`. -/
theorem isExteriorGoodnessConstraint_graphExteriorGoodness (g : U → Finset U → E) (B : Set E) :
    IsExteriorGoodnessConstraint (graphExteriorGoodness G) g B :=
  (isGoodnessFunction_graphExteriorGoodness G).isExteriorGoodnessConstraint_of_isIrreflexiveGoodness
    (isIrreflexiveGoodness_graphExteriorGoodness G) g B

/-- A finite vertex set `S` is mutually good with respect to `graphGoodness G` if and only if `S`
is an independent set in `G`. -/
theorem isMutuallyGood_graphGoodness_iff_isIndepSet (S : Finset U) :
    IsMutuallyGood (graphGoodness G) S ↔ G.IsIndepSet (S : Set U) := by
  rw [(isGoodnessFunction_graphGoodness G).isMutuallyGood_iff_pairwise, SimpleGraph.isIndepSet_iff]
  simp [Set.Pairwise]

/-- A finite vertex set `S` is mutually good with respect to `graphExteriorGoodness G` if and only
if `S` is an independent set in `G`. -/
theorem isMutuallyGood_graphExteriorGoodness_iff_isIndepSet (S : Finset U) :
    IsMutuallyGood (graphExteriorGoodness G) S ↔ G.IsIndepSet (S : Set U) := by
  rw [(isGoodnessFunction_graphExteriorGoodness G).isMutuallyGood_iff_pairwise,
    SimpleGraph.isIndepSet_iff]
  simp only [mem_graphExteriorGoodness_iff, Finset.mem_singleton, forall_eq, Set.Pairwise,
    Finset.mem_coe]
  aesop

/-- A finite vertex set `I` is `{1}`-constrained under `graphConstraint G` if and only if `I` is an
independent set in `G`. -/
theorem isConstrainedSet_graphConstraint_iff_isIndepSet (I : Finset U) :
    IsConstrainedSet (graphConstraint G) ({1} : Set ℕ) I ↔ G.IsIndepSet (I : Set U) := by
  simp only [isConstrainedSet_def, Set.mem_singleton_iff, graphConstraint_eq_one_iff,
    Finset.mem_erase, SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe]
  exact ⟨fun h u hu v hv huv ↦ h u hu v ⟨huv.symm, hv⟩,
    fun h u hu v ⟨hvu, hv⟩ ↦ h hu hv hvu.symm⟩

/-- Under `graphConstraint G` with target `{1}`, the violation set `h(I)` consists of all vertices
adjacent to at least one vertex in `I`. -/
theorem mem_constraintViolationSet_graphConstraint_iff (I : Finset U) (x : U) :
    x ∈ constraintViolationSet (graphConstraint G) ({1} : Set ℕ) I ↔ ∃ v ∈ I, G.Adj x v := by
  simp

/-- The graph independent-set constraint `graphConstraint G` with target `{1}` is
step-extensible. -/
theorem isStepExtensibleConstraint_graphConstraint :
    IsStepExtensibleConstraint (graphConstraint G) ({1} : Set ℕ) := by
  rw [isStepExtensibleConstraint_def]
  intro I x hI hx_viol hxI
  rw [isConstrainedSet_graphConstraint_iff_isIndepSet] at hI ⊢
  rw [mem_constraintViolationSet_graphConstraint_iff, not_exists] at hx_viol
  intro u hu v hv huv
  simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
  rcases hu with rfl | huI <;> rcases hv with rfl | hvI
  · exact (huv rfl).elim
  · exact fun hadj ↦ hx_viol v ⟨hvI, hadj⟩
  · exact fun hadj ↦ hx_viol u ⟨huI, hadj.symm⟩
  · exact hI huI hvI huv

end GraphExamples

/-! ### Section 5: Boundary Fraction Identities at Index `0` -/

/-- At index `0` (the empty set), the unrestricted good fraction equals `1`. -/
theorem goodFractionAll_zero [Fintype U] [DecidableEq U] [Nonempty U]
    {f : Finset U → Finset U} (hf : IsGoodnessFunction f) :
    goodFractionAll f 0 = 1 := by
  refine le_antisymm ?_ ?_
  · calc
      goodFractionAll f 0 ≤ (#(f ∅) : ℝ) / (Fintype.card U : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
          exact goodFractionAll_mul_card_le (by simp)
      _ = 1 := by
          rw [hf.map_empty, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · rw [le_goodFractionAll_iff]
    intro I hI
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hI)
    rw [hI0, hf.map_empty, Finset.card_univ, one_mul]

/-- At index `0` (the empty set), the constrained good fraction equals `1`. -/
theorem goodFractionConstrained_zero [Fintype U] [DecidableEq U] [Nonempty U]
    {f : Finset U → Finset U} (hf : IsGoodnessFunction f) (g : U → Finset U → E) (B : Set E) :
    goodFractionConstrained f g B 0 = 1 :=
  goodFractionConstrained_zero_of_map_empty hf.map_empty g B

end Papers.arxiv_2309_13657
