module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louisa F. Barnsley, Michael F. Barnsley,
   "Blowups and Tops of Overlapping Iterated Function Systems", arXiv:2302.10372,
   https://arxiv.org/abs/2302.10372v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Preliminaries on Iterated Function Systems, Addresses, Disjunctive Points, and Reverse IFS

This module formalizes under standard Lean axioms the foundational definitions and structural
identities from the preliminaries and reverse iterated function system setup of Louisa F. Barnsley
and Michael F. Barnsley, *Blowups and Tops of Overlapping Iterated Function Systems*
(`arXiv:2302.10372v1`):

1. **Invariant sets of an IFS**: set-level invariance `IsInvariantSet F S` ($S = \bigcup_i f_i(S)$),
   closure under arbitrary unions, empty and surjective-universe invariance, and invariance and
   uniqueness of the compact Hutchinson attractor.
2. **Invertible IFS maps and inverse composite maps**: branch inverses `invBranch` and composite
   inverse word maps `invWordMap` ($f_{-\mathbf{j}|n} = f_{j_1}^{-1} \circ \dots \circ
   f_{j_n}^{-1}$), reversal duality with `Dynamics.wordMap`, preimage characterizations, and right
   letter cancellation $f_{-(w ++ [i])}(f_i(x)) = f_{-w}(x)$.
3. **Symbolic address space metric**: the ultrametric `addressDist` on $\Sigma = (\mathbb{N} \to
   \iota)$ given by $2^{-\max\{n \mid \forall m < n,\, j_m = k_m\}}$ for $\mathbf{j} \ne
   \mathbf{k}$, cylinder characterizations, and compactness and completeness under discrete
   alphabet topology.
4. **Nonempty forward orbits and periodic points**: nonempty semigroup forward orbits `forwardOrbit`
   and composite fixed points `periodicPointSet`, equivalence with infinite-sequence prefix
   restrictions, the self-orbit fixed-point criterion, and invariance of forward orbits of periodic
   points.
5. **Symbolic coding map and uniform convergence**: the unique coding surjection `ifsCodingMap`
   onto the attractor $A$, continuity, independence of initial point $x$ in the pointwise limit
   $\pi(\mathbf{j}) = \lim_{N \to \infty} f_{\mathbf{j}|N}(x)$, joint uniform convergence over
   $\Sigma \times K$ for bounded or compact subsets $K$, and shift/prepend intertwining identities.
6. **Disjunctive addresses and disjunctive points**: disjunctive symbolic sequences
   `IsDisjunctiveSeq` and `disjunctiveSeqSet`, nonemptiness via countable word concatenation, total
   shift invariance $\sigma(\Sigma_{\mathrm{dis}}) = \Sigma_{\mathrm{dis}}$, invariance of
   `disjunctivePointSet`, and containment in $\mathrm{int}(A)$ under open branch maps when
   $\mathrm{int}(A) \ne \emptyset$.
7. **Open Set Condition and expansive / reverse IFS predicates**: equivalence between the
   unbounded Open Set Condition `SatisfiesUnboundedOSC` and the bounded `Dynamics.SatisfiesOSC`
   (including attractor containment $A \subseteq \overline{U}$) for hyperbolic open-branch systems,
   together with `IsExpansiveWith`, `IsExpansive`, and `IsReverseIFS` and injectivity and fixed
   point uniqueness of expansive maps.

## Main declarations

- `Papers.arxiv_2302_10372.IsInvariantSet`,
  `Papers.arxiv_2302_10372.isInvariantSet_univ_of_surjective`,
  `Papers.arxiv_2302_10372.isInvariantSet_iUnion`,
  `Papers.arxiv_2302_10372.isInvariantSet_sUnion`,
  `Papers.arxiv_2302_10372.isInvariantSet_attractor`
- `Papers.arxiv_2302_10372.invBranch`, `Papers.arxiv_2302_10372.invWordMap`,
  `Papers.arxiv_2302_10372.wordMap_reverse_invWordMap`,
  `Papers.arxiv_2302_10372.invWordMap_wordMap_reverse`,
  `Papers.arxiv_2302_10372.mem_image_invWordMap_iff`,
  `Papers.arxiv_2302_10372.invWordMap_append_singleton_F_apply`,
  `Papers.arxiv_2302_10372.image_invWordMap_append_singleton_image_F`
- `Papers.arxiv_2302_10372.addressDist`,
  `Papers.arxiv_2302_10372.addressDist_eq_two_zpow_neg_firstDiff`,
  `Papers.arxiv_2302_10372.isGreatest_prefix_eq_firstDiff`,
  `Papers.arxiv_2302_10372.addressMetricSpace`,
  `Papers.arxiv_2302_10372.compactSpace_addressMetricSpace`
- `Papers.arxiv_2302_10372.forwardOrbit`,
  `Papers.arxiv_2302_10372.forwardOrbit_eq_seqRestrict`,
  `Papers.arxiv_2302_10372.mem_forwardOrbit_self_iff`,
  `Papers.arxiv_2302_10372.periodicPointSet`,
  `Papers.arxiv_2302_10372.isInvariantSet_forwardOrbit_of_mem_periodicPointSet`,
  `Papers.arxiv_2302_10372.forwardOrbit_subset_of_isInvariantSet`
- `Papers.arxiv_2302_10372.ifsCodingMap`,
  `Papers.arxiv_2302_10372.continuous_ifsCodingMap`,
  `Papers.arxiv_2302_10372.tendsto_wordMap_seqRestrict_ifsCodingMap`,
  `Papers.arxiv_2302_10372.tendstoUniformlyOn_wordMap_seqRestrict_ifsCodingMap`,
  `Papers.arxiv_2302_10372.ifsCodingMap_seqPrepend`,
  `Papers.arxiv_2302_10372.ifsCodingMap_seqAppendWord`,
  `Papers.arxiv_2302_10372.ifsCodingMap_seqShift`
- `Papers.arxiv_2302_10372.IsDisjunctiveSeq`,
  `Papers.arxiv_2302_10372.disjunctiveSeqSet`,
  `Papers.arxiv_2302_10372.nonempty_disjunctiveSeqSet`,
  `Papers.arxiv_2302_10372.image_seqShift_disjunctiveSeqSet`,
  `Papers.arxiv_2302_10372.disjunctivePointSet`,
  `Papers.arxiv_2302_10372.isInvariantSet_disjunctivePointSet`,
  `Papers.arxiv_2302_10372.disjunctivePointSet_subset_interior_attractor`
- `Papers.arxiv_2302_10372.SatisfiesUnboundedOSC`,
  `Papers.arxiv_2302_10372.satisfiesOSC_of_satisfiesUnboundedOSC`,
  `Papers.arxiv_2302_10372.exists_bounded_open_attractor_subset_closure_of_satisfiesUnboundedOSC`,
  `Papers.arxiv_2302_10372.IsExpansiveWith`, `Papers.arxiv_2302_10372.IsExpansive`,
  `Papers.arxiv_2302_10372.IsReverseIFS`,
  `Papers.arxiv_2302_10372.IsExpansive.injective`,
  `Papers.arxiv_2302_10372.IsExpansive.subsingleton_fixedPoints`

## Source correspondence

- `strichartz-barnsleyF1.tex`:
  - Section 2 (`\label{preliminaries}`, lines 150–236): IFS invariant sets, symbolic addresses and
    inverse composite maps $f_{-\mathbf{j}|n}$, address metric $(\Sigma, d)$, forward orbits and
    composite fixed points, coding map $\pi : \Sigma \to A$ with pointwise and uniform convergence
    and shift/prepend identities, disjunctive addresses $\Sigma_{\mathrm{dis}}$ and interior
    containment of disjunctive points, and the Open Set Condition.
  - Section 3 (`\label{reversesec}`, lines 240–252, 260): expansive maps, reverse iterated function
    systems, injectivity and fixed-point uniqueness of expansive maps, and periodic point set $P$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10372

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

/-! ### 1. Invariant Sets of an Iterated Function System -/

section InvariantSets

variable {ι X : Type*}

/-- A subset $S \subseteq X$ is invariant under an indexed family of maps $F : \iota \to X \to X$
if $F(S) = \bigcup_{i \in \iota} F_i(S) = S$. -/
def IsInvariantSet (F : ι → X → X) (S : Set X) : Prop := Dynamics.setHutchinsonOp F S = S

lemma isInvariantSet_def (F : ι → X → X) (S : Set X) :
    IsInvariantSet F S = (Dynamics.setHutchinsonOp F S = S) := rfl
@[simp, grind =] lemma isInvariantSet_iff {F : ι → X → X} {S : Set X} :
    IsInvariantSet F S ↔ (⋃ i : ι, F i '' S) = S := by
  rw [isInvariantSet_def, Dynamics.setHutchinsonOp_apply]
lemma isInvariantSet_iff_setHutchinsonOp {F : ι → X → X} {S : Set X} :
    IsInvariantSet F S ↔ Dynamics.setHutchinsonOp F S = S := Iff.rfl
lemma IsInvariantSet.setHutchinsonOp_eq {F : ι → X → X} {S : Set X} (hS : IsInvariantSet F S) :
    Dynamics.setHutchinsonOp F S = S := hS
lemma IsInvariantSet.iUnion_image_eq {F : ι → X → X} {S : Set X} (hS : IsInvariantSet F S) :
    (⋃ i : ι, F i '' S) = S := isInvariantSet_iff.mp hS

/-- Every branch image $F_i(S)$ of an invariant set $S$ is contained in $S$. -/
theorem IsInvariantSet.image_subset {F : ι → X → X} {S : Set X}
    (hS : IsInvariantSet F S) (i : ι) : F i '' S ⊆ S :=
  (Dynamics.image_subset_setHutchinsonOp F S i).trans hS.subset

lemma IsInvariantSet.mapsTo {F : ι → X → X} {S : Set X} (hS : IsInvariantSet F S) (i : ι) :
    MapsTo (F i) S S := mapsTo_iff_image_subset.mpr (hS.image_subset i)
lemma IsInvariantSet.wordMap_image_subset {F : ι → X → X} {S : Set X}
    (hS : IsInvariantSet F S) (w : Dynamics.Word ι) : Dynamics.wordMap F w '' S ⊆ S := by
  simpa only [← Dynamics.ifsCell_def] using Dynamics.ifsCell_subset_of_mapsTo hS.image_subset w

/-- The empty set is invariant under every IFS. -/
theorem isInvariantSet_empty (F : ι → X → X) : IsInvariantSet F (∅ : Set X) := by simp

/-- If the index set is nonempty and every branch $F_i$ is surjective, then `univ` is invariant. -/
theorem isInvariantSet_univ_of_surjective [Nonempty ι] {F : ι → X → X}
    (hsurj : ∀ i : ι, Function.Surjective (F i)) : IsInvariantSet F (univ : Set X) := by
  rw [isInvariantSet_iff]
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨y, rfl⟩ := hsurj i₀ x
  exact mem_iUnion.mpr ⟨i₀, y, mem_univ y, rfl⟩

/-- Binary union of invariant sets is invariant. -/
theorem IsInvariantSet.union {F : ι → X → X} {S₁ S₂ : Set X}
    (h₁ : IsInvariantSet F S₁) (h₂ : IsInvariantSet F S₂) : IsInvariantSet F (S₁ ∪ S₂) := by
  rw [isInvariantSet_iff]
  simp_rw [image_union, iUnion_union_distrib, h₁.iUnion_image_eq, h₂.iUnion_image_eq]

/-- Arbitrary indexed union of invariant sets is invariant. -/
theorem isInvariantSet_iUnion {α : Sort*} {F : ι → X → X} {S : α → Set X}
    (hS : ∀ a : α, IsInvariantSet F (S a)) : IsInvariantSet F (⋃ a : α, S a) := by
  rw [isInvariantSet_iff]
  calc (⋃ i : ι, F i '' ⋃ a : α, S a) = ⋃ i : ι, ⋃ a : α, F i '' S a := by simp_rw [image_iUnion]
    _ = ⋃ a : α, ⋃ i : ι, F i '' S a := iUnion_comm _
    _ = ⋃ a : α, S a := iUnion_congr fun a ↦ (hS a).iUnion_image_eq

/-- Union of any collection of invariant sets is invariant. -/
theorem isInvariantSet_sUnion {F : ι → X → X} {𝒞 : Set (Set X)}
    (h𝒞 : ∀ S ∈ 𝒞, IsInvariantSet F S) : IsInvariantSet F (⋃₀ 𝒞) := by
  rw [sUnion_eq_biUnion]
  exact isInvariantSet_iUnion fun S ↦ isInvariantSet_iUnion fun hS ↦ h𝒞 S hS

/-- The Hutchinson attractor of a finite nonempty hyperbolic IFS on a nonempty complete metric
space is an invariant set. -/
theorem isInvariantSet_attractor [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    IsInvariantSet F (hw.attractor : Set X) :=
  isInvariantSet_iff.mpr (Dynamics.iUnion_image_attractor hw)

/-- Any nonempty compact invariant set of a finite nonempty hyperbolic IFS on a nonempty complete
metric space coincides with the Hutchinson attractor. -/
theorem eq_attractor_of_isCompact_of_isInvariantSet [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F)
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_inv : IsInvariantSet F K) :
    K = (hw.attractor : Set X) := by
  let B : NonemptyCompacts X := ⟨⟨K, hK_comp⟩, hK_ne⟩
  exact congr_arg SetLike.coe
    (Dynamics.eq_attractor_of_iUnion_image_eq hw (B := B) hK_inv.iUnion_image_eq)

end InvariantSets

/-! ### 2. Invertible IFS Maps and Inverse Composite Maps -/

section InvertibleIFS

variable {ι X : Type*}

/-- The inverse map $f_i^{-1} : X \to X$ of the $i$-th branch of a bijective IFS
$F : \iota \to X \to X$. -/
noncomputable def invBranch {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (i : ι) : X → X := (Equiv.ofBijective (F i) (hinv i)).symm

lemma invBranch_def {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) :
    invBranch hinv i = ⇑(Equiv.ofBijective (F i) (hinv i)).symm := rfl
lemma F_invBranch_apply {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (i : ι) (x : X) : F i (invBranch hinv i x) = x := by
  simpa only [invBranch_def, Equiv.ofBijective_apply] using
    (Equiv.ofBijective (F i) (hinv i)).apply_symm_apply x
@[simp] lemma invBranch_F_apply {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (i : ι) (x : X) : invBranch hinv i (F i x) = x := by
  simpa only [invBranch_def, Equiv.ofBijective_apply] using
    (Equiv.ofBijective (F i) (hinv i)).symm_apply_apply x
@[simp] lemma comp_invBranch {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) :
    F i ∘ invBranch hinv i = id := funext (F_invBranch_apply hinv i)
@[simp] lemma invBranch_comp {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) :
    invBranch hinv i ∘ F i = id := funext (invBranch_F_apply hinv i)
lemma invBranch_apply_eq_iff {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    {i : ι} {x y : X} : invBranch hinv i x = y ↔ F i y = x :=
  ⟨fun h ↦ by rw [← h, F_invBranch_apply hinv], fun h ↦ by rw [← h, invBranch_F_apply]⟩

/-- Every inverse branch `invBranch hinv i` is bijective. -/
theorem bijective_invBranch {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) :
    Function.Bijective (invBranch hinv i) :=
  (Equiv.ofBijective (F i) (hinv i)).symm.bijective

/-- Image under an inverse branch coincides with preimage under the forward branch:
$f_i^{-1}(S) = \{x \mid f_i(x) \in S\}$. -/
theorem image_invBranch_eq_preimage {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (i : ι) (S : Set X) : invBranch hinv i '' S = F i ⁻¹' S := by
  ext y; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← (invBranch_apply_eq_iff hinv).mp hxy] at hx,
    fun hy ↦ ⟨F i y, hy, invBranch_F_apply hinv i y⟩⟩

@[simp] lemma image_F_image_invBranch {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (i : ι) (S : Set X) : F i '' (invBranch hinv i '' S) = S := by
  rw [← image_comp, comp_invBranch, image_id]
@[simp] lemma image_invBranch_image_F {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (i : ι) (S : Set X) : invBranch hinv i '' (F i '' S) = S := by
  rw [← image_comp, invBranch_comp, image_id]

/-- The composite inverse word map $f_{-w} = f_{j_1}^{-1} \circ \dots \circ f_{j_n}^{-1}$
associated with a finite word $w = [j_1, \dots, j_n]$ and a bijective IFS $F$. -/
noncomputable def invWordMap {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (w : Dynamics.Word ι) : X → X := Dynamics.wordMap (invBranch hinv) w

lemma invWordMap_def {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (w : Dynamics.Word ι) : invWordMap hinv w = Dynamics.wordMap (invBranch hinv) w := rfl
@[simp, grind =] lemma invWordMap_nil {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i)) :
    invWordMap hinv [] = id := Dynamics.wordMap_nil (invBranch hinv)
@[simp, grind =] lemma invWordMap_cons {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (i : ι) (w : Dynamics.Word ι) :
    invWordMap hinv (i :: w) = invBranch hinv i ∘ invWordMap hinv w :=
  Dynamics.wordMap_cons (invBranch hinv) i w
@[grind =] lemma invWordMap_singleton {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (i : ι) :
    invWordMap hinv [i] = invBranch hinv i := Dynamics.wordMap_singleton (invBranch hinv) i
@[simp, grind =] lemma invWordMap_append {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (w₁ w₂ : Dynamics.Word ι) :
    invWordMap hinv (w₁ ++ w₂) = invWordMap hinv w₁ ∘ invWordMap hinv w₂ :=
  Dynamics.wordMap_append (invBranch hinv) w₁ w₂

/-- Every forward composite word map of a bijective IFS is bijective. -/
theorem bijective_wordMap {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (w : Dynamics.Word ι) : Function.Bijective (Dynamics.wordMap F w) := by
  induction w with
  | nil => rw [Dynamics.wordMap_nil]; exact Function.bijective_id
  | cons i u ih => rw [Dynamics.wordMap_cons]; exact (hinv i).comp ih

/-- Every inverse composite word map `invWordMap hinv w` is bijective. -/
theorem bijective_invWordMap {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (w : Dynamics.Word ι) : Function.Bijective (invWordMap hinv w) :=
  bijective_wordMap (bijective_invBranch hinv) w

/-- Reversal cancellation identity $f_{w^{\mathrm{rev}}}(f_{-w}(x)) = x$, expressing that
$(f_{j_n} \circ \dots \circ f_{j_1})(f_{j_1}^{-1} \circ \dots \circ f_{j_n}^{-1}(x)) = x$. -/
@[simp, grind =] theorem wordMap_reverse_invWordMap {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (w : Dynamics.Word ι) (x : X) :
    Dynamics.wordMap F w.reverse (invWordMap hinv w x) = x := by
  induction w generalizing x with
  | nil => simp
  | cons i u ih =>
    rw [List.reverse_cons, Dynamics.wordMap_append, invWordMap_cons, Function.comp_apply,
      Function.comp_apply, Dynamics.wordMap_singleton, F_invBranch_apply hinv, ih]

/-- Reversal cancellation identity $f_{-w}(f_{w^{\mathrm{rev}}}(x)) = x$, expressing that
$(f_{j_1}^{-1} \circ \dots \circ f_{j_n}^{-1})(f_{j_n} \circ \dots \circ f_{j_1}(x)) = x$. -/
@[simp, grind =] theorem invWordMap_wordMap_reverse {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (w : Dynamics.Word ι) (x : X) :
    invWordMap hinv w (Dynamics.wordMap F w.reverse x) = x := by
  induction w generalizing x with
  | nil => simp
  | cons i u ih =>
    rw [List.reverse_cons, Dynamics.wordMap_append, invWordMap_cons, Function.comp_apply,
      Function.comp_apply, Dynamics.wordMap_singleton, ih, invBranch_F_apply]

@[simp] lemma wordMap_invWordMap_reverse {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (w : Dynamics.Word ι) (x : X) : Dynamics.wordMap F w (invWordMap hinv w.reverse x) = x := by
  simpa only [List.reverse_reverse] using wordMap_reverse_invWordMap hinv w.reverse x
@[simp] lemma invWordMap_reverse_wordMap {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (w : Dynamics.Word ι) (x : X) : invWordMap hinv w.reverse (Dynamics.wordMap F w x) = x := by
  simpa only [List.reverse_reverse] using invWordMap_wordMap_reverse hinv w.reverse x

/-- Membership in an inverse word-map image is equivalent to reversed forward word-map membership:
$y \in f_{-w}(S) \iff f_{w^{\mathrm{rev}}}(y) \in S$. -/
@[grind =] theorem mem_image_invWordMap_iff {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) {w : Dynamics.Word ι} {S : Set X} {y : X} :
    y ∈ invWordMap hinv w '' S ↔ Dynamics.wordMap F w.reverse y ∈ S := by
  refine ⟨?_, fun hy ↦ ⟨Dynamics.wordMap F w.reverse y, hy, invWordMap_wordMap_reverse hinv w y⟩⟩
  rintro ⟨x, hx, rfl⟩; rwa [wordMap_reverse_invWordMap]

/-- Set-level preimage identity $f_{-w}(S) = f_{w^{\mathrm{rev}}}^{-1}(S)$. -/
theorem image_invWordMap_eq_preimage {F : ι → X → X} (hinv : ∀ i : ι, Function.Bijective (F i))
    (w : Dynamics.Word ι) (S : Set X) :
    invWordMap hinv w '' S = Dynamics.wordMap F w.reverse ⁻¹' S :=
  ext fun _ ↦ mem_image_invWordMap_iff hinv

/-- Right-appended letter cancellation $f_{-(w ++ [i])}(f_i(x)) = f_{-w}(x)$. -/
@[simp] theorem invWordMap_append_singleton_F_apply {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (w : Dynamics.Word ι) (i : ι) (x : X) :
    invWordMap hinv (w ++ [i]) (F i x) = invWordMap hinv w x := by
  rw [invWordMap_append, Function.comp_apply, invWordMap_singleton, invBranch_F_apply]

/-- Set-level right-appended letter cancellation $f_{-(w ++ [i])}(f_i(S)) = f_{-w}(S)$. -/
theorem image_invWordMap_append_singleton_image_F {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (w : Dynamics.Word ι) (i : ι) (S : Set X) :
    invWordMap hinv (w ++ [i]) '' (F i '' S) = invWordMap hinv w '' S := by
  rw [← image_comp]
  have hcomp : invWordMap hinv (w ++ [i]) ∘ F i = invWordMap hinv w :=
    funext (invWordMap_append_singleton_F_apply hinv w i)
  rw [hcomp]

/-- Prefix-step cancellation along an infinite address:
$f_{-\mathbf{k}|(n+1)}(f_{k_n}(x)) = f_{-\mathbf{k}|n}(x)$. -/
theorem invWordMap_seqRestrict_succ_F_apply {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (k : ℕ → ι) (n : ℕ) (x : X) :
    invWordMap hinv (Dynamics.seqRestrict k (n + 1)) (F (k n) x) =
      invWordMap hinv (Dynamics.seqRestrict k n) x := by
  rw [Dynamics.seqRestrict_succ_append, invWordMap_append_singleton_F_apply]

/-- Set-level prefix-step cancellation along an infinite address:
$f_{-\mathbf{k}|(n+1)}(f_{k_n}(S)) = f_{-\mathbf{k}|n}(S)$. -/
theorem image_invWordMap_seqRestrict_succ_image_F {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (k : ℕ → ι) (n : ℕ) (S : Set X) :
    invWordMap hinv (Dynamics.seqRestrict k (n + 1)) '' (F (k n) '' S) =
      invWordMap hinv (Dynamics.seqRestrict k n) '' S := by
  rw [Dynamics.seqRestrict_succ_append, image_invWordMap_append_singleton_image_F]

/-- Monotonicity of inverse prefix images $f_{-\mathbf{k}|n}(S) \subseteq f_{-\mathbf{k}|(n+1)}(S)$
for any invariant set $S$ (yielding the blowup nesting $A_0 \subseteq A_1 \subseteq A_2
\subseteq \dots$). -/
theorem monotone_image_invWordMap_seqRestrict {F : ι → X → X}
    (hinv : ∀ i : ι, Function.Bijective (F i)) (k : ℕ → ι) {S : Set X} (hS : IsInvariantSet F S) :
    Monotone (fun n : ℕ ↦ invWordMap hinv (Dynamics.seqRestrict k n) '' S) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [← image_invWordMap_seqRestrict_succ_image_F hinv k n S]
  exact image_mono (hS.image_subset (k n))

end InvertibleIFS

/-! ### 3. Symbolic Address Space Metric -/

section AddressSpace

variable {ι : Type*}

/-- Combinatorial ultrametric $d(\mathbf{j}, \mathbf{k})$ on the infinite address space
$\Sigma = (\mathbb{N} \to \iota)$, equal to $0$ when $\mathbf{j} = \mathbf{k}$ and
$2^{-\mathrm{firstDiff}(\mathbf{j}, \mathbf{k})}$ when $\mathbf{j} \ne \mathbf{k}$. -/
noncomputable def addressDist (j k : ℕ → ι) : ℝ := @Dist.dist (ℕ → ι) PiNat.dist j k

lemma addressDist_def (j k : ℕ → ι) : addressDist j k = @Dist.dist (ℕ → ι) PiNat.dist j k := rfl
@[simp, grind =] lemma addressDist_self (j : ℕ → ι) : addressDist j j = 0 := PiNat.dist_self j
lemma addressDist_comm (j k : ℕ → ι) : addressDist j k = addressDist k j := PiNat.dist_comm j k
lemma addressDist_nonneg (j k : ℕ → ι) : 0 ≤ addressDist j k := PiNat.dist_nonneg j k
lemma addressDist_le_one (j k : ℕ → ι) : addressDist j k ≤ 1 := PiNat.dist_le_one j k
lemma addressDist_triangle_nonarch (j k l : ℕ → ι) :
    addressDist j l ≤ max (addressDist j k) (addressDist k l) :=
  PiNat.dist_triangle_nonarch j k l
lemma addressDist_triangle (j k l : ℕ → ι) :
    addressDist j l ≤ addressDist j k + addressDist k l := PiNat.dist_triangle j k l
@[simp] lemma addressDist_eq_zero_iff {j k : ℕ → ι} : addressDist j k = 0 ↔ j = k :=
  ⟨PiNat.eq_of_dist_eq_zero j k, fun h ↦ h ▸ addressDist_self j⟩

/-- For distinct addresses $\mathbf{j} \ne \mathbf{k}$, `addressDist j k` equals
$(1/2)^{\mathrm{firstDiff}(\mathbf{j}, \mathbf{k})}$. -/
theorem addressDist_eq_of_ne {j k : ℕ → ι} (h : j ≠ k) :
    addressDist j k = (1 / 2 : ℝ) ^ PiNat.firstDiff j k := PiNat.dist_eq_of_ne h

/-- For distinct addresses $\mathbf{j} \ne \mathbf{k}$, `addressDist j k` equals
$2^{-\mathrm{firstDiff}(\mathbf{j}, \mathbf{k})}$. -/
theorem addressDist_eq_two_zpow_neg_firstDiff {j k : ℕ → ι} (h : j ≠ k) :
    addressDist j k = (2 : ℝ) ^ (-(PiNat.firstDiff j k : ℤ)) := by
  rw [addressDist_eq_of_ne h, one_div, inv_pow, zpow_neg, zpow_natCast]

/-- For distinct addresses $\mathbf{j} \ne \mathbf{k}$, `PiNat.firstDiff j k` is the greatest
length $n \in \mathbb{N}$ of a common prefix on which $\mathbf{j}$ and $\mathbf{k}$ agree
($j_m = k_m$ for all $m < n$), matching
$d(\mathbf{j}, \mathbf{k}) = 2^{-\max\{n \mid \forall m < n,\, j_m = k_m\}}$. -/
theorem isGreatest_prefix_eq_firstDiff {j k : ℕ → ι} (h : j ≠ k) :
    IsGreatest {n : ℕ | ∀ m < n, j m = k m} (PiNat.firstDiff j k) :=
  ⟨fun _ hm ↦ PiNat.apply_eq_of_lt_firstDiff hm,
    fun n hn ↦ (PiNat.mem_cylinder_iff_le_firstDiff h n).mp hn⟩

/-- Equality of length-$n$ prefixes `Dynamics.seqRestrict` is equivalent to coordinatewise
agreement on $\{0, \dots, n - 1\}$. -/
theorem seqRestrict_eq_seqRestrict_iff {j k : ℕ → ι} {n : ℕ} :
    Dynamics.seqRestrict j n = Dynamics.seqRestrict k n ↔ ∀ m < n, j m = k m := by
  induction n generalizing j k with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_succ, List.cons.injEq, ih]
    refine ⟨fun ⟨h0, htail⟩ m hm ↦ ?_, fun h ↦ ⟨h 0 (Nat.zero_lt_succ n), fun m hm ↦ ?_⟩⟩
    · cases m with
      | zero => exact h0
      | succ m => exact htail m (Nat.succ_lt_succ_iff.mp hm)
    · exact h (m + 1) (Nat.succ_lt_succ hm)

lemma mem_cylinder_iff_seqRestrict_eq {j k : ℕ → ι} {n : ℕ} :
    k ∈ PiNat.cylinder j n ↔ Dynamics.seqRestrict k n = Dynamics.seqRestrict j n :=
  seqRestrict_eq_seqRestrict_iff.symm

/-- Two addresses lie at distance $\le (1/2)^n$ if and only if their length-$n$ prefix restrictions
coincide. -/
theorem addressDist_le_iff_seqRestrict_eq {j k : ℕ → ι} {n : ℕ} :
    addressDist k j ≤ (1 / 2 : ℝ) ^ n ↔ Dynamics.seqRestrict k n = Dynamics.seqRestrict j n :=
  PiNat.mem_cylinder_iff_dist_le.symm.trans mem_cylinder_iff_seqRestrict_eq

/-- Metric space structure on $\Sigma = (\mathbb{N} \to \iota)$ induced by `addressDist` when
$\iota$ carries the discrete topology, with underlying topology definitionally equal to the product
topology `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def addressMetricSpace (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι] :
    MetricSpace (ℕ → ι) := PiNat.metricSpace

lemma addressMetricSpace_dist_eq (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι] :
    (addressMetricSpace ι).toDist.dist = addressDist := rfl
lemma addressMetricSpace_topologicalSpace_eq (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι] :
    (addressMetricSpace ι).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := rfl

/-- Completeness of the symbolic address space $(\mathbb{N} \to \iota, d)$ for any discrete
alphabet $\iota$. -/
theorem completeSpace_addressMetricSpace (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι] :
    @CompleteSpace (ℕ → ι) (addressMetricSpace ι).toUniformSpace := PiNat.completeSpace

/-- Compactness of the symbolic address space $(\mathbb{N} \to \iota, d)$ over a finite discrete
alphabet $\iota$. -/
theorem compactSpace_addressMetricSpace (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι]
    [Finite ι] : @CompactSpace (ℕ → ι) (addressMetricSpace ι).toUniformSpace.toTopologicalSpace :=
  Pi.compactSpace

end AddressSpace

/-! ### 4. Nonempty Forward Orbits and Periodic Points -/

section ForwardOrbitsAndPeriodicPoints

variable {ι X : Type*}

/-- The nonempty semigroup forward orbit $\{f_w(x) \mid w \in \iota^+,\, w \ne []\}$ of a point
$x \in X$ under an IFS $F : \iota \to X \to X$. -/
def forwardOrbit (F : ι → X → X) (x : X) : Set X :=
  {y : X | ∃ w : Dynamics.Word ι, w ≠ [] ∧ Dynamics.wordMap F w x = y}

lemma forwardOrbit_def (F : ι → X → X) (x : X) :
    forwardOrbit F x = {y : X | ∃ w : Dynamics.Word ι, w ≠ [] ∧ Dynamics.wordMap F w x = y} := rfl
@[simp, grind =] lemma mem_forwardOrbit_iff {F : ι → X → X} {x y : X} :
    y ∈ forwardOrbit F x ↔ ∃ w : Dynamics.Word ι, w ≠ [] ∧ Dynamics.wordMap F w x = y := Iff.rfl
lemma F_mem_forwardOrbit (F : ι → X → X) (i : ι) (x : X) : F i x ∈ forwardOrbit F x :=
  ⟨[i], List.cons_ne_nil i [], rfl⟩
lemma wordMap_mem_forwardOrbit (F : ι → X → X) {w : Dynamics.Word ι} (hw : w ≠ []) (x : X) :
    Dynamics.wordMap F w x ∈ forwardOrbit F x := ⟨w, hw, rfl⟩
lemma F_mem_forwardOrbit_of_mem {F : ι → X → X} {x y : X} (hy : y ∈ forwardOrbit F x) (i : ι) :
    F i y ∈ forwardOrbit F x := by
  rcases hy with ⟨w, _, rfl⟩; exact ⟨i :: w, List.cons_ne_nil i w, rfl⟩
lemma forwardOrbit_trans {F : ι → X → X} {x y z : X}
    (hy : y ∈ forwardOrbit F x) (hz : z ∈ forwardOrbit F y) : z ∈ forwardOrbit F x := by
  rcases hy with ⟨w₁, _, rfl⟩; rcases hz with ⟨w₂, hw₂, rfl⟩
  exact ⟨w₂ ++ w₁, List.append_ne_nil_of_left_ne_nil hw₂ w₁,
    by rw [Dynamics.wordMap_append, Function.comp_apply]⟩

/-- Equivalence between the nonempty-word definition of `forwardOrbit` and the
infinite-sequence prefix characterization $\{f_{\mathbf{j}|n}(x) \mid \mathbf{j} \in \Sigma,\,
n \ge 1\}$ over a nonempty alphabet $\iota$. -/
theorem forwardOrbit_eq_seqRestrict [Nonempty ι] (F : ι → X → X) (x : X) :
    forwardOrbit F x =
      {y : X | ∃ (j : ℕ → ι) (n : ℕ), 1 ≤ n ∧
        Dynamics.wordMap F (Dynamics.seqRestrict j n) x = y} := by
  ext y; simp only [mem_forwardOrbit_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨Dynamics.seqAppendWord w (fun _ ↦ i₀), w.length, List.length_pos_of_ne_nil hw, ?_⟩
    rw [Dynamics.seqRestrict_seqAppendWord]
  · rintro ⟨j, n, hn, rfl⟩
    refine ⟨Dynamics.seqRestrict j n, fun hnil ↦ ?_, rfl⟩
    have hlen : (Dynamics.seqRestrict j n).length = 0 := by rw [hnil]; rfl
    rw [Dynamics.length_seqRestrict] at hlen; omega

/-- A point $x$ belongs to its own forward orbit under $F$ if and only if $x$ is a fixed point of
at least one nonempty composite word map $f_w$. -/
theorem mem_forwardOrbit_self_iff {F : ι → X → X} {x : X} :
    x ∈ forwardOrbit F x ↔
      ∃ w : Dynamics.Word ι, w ≠ [] ∧ Function.IsFixedPt (Dynamics.wordMap F w) x := Iff.rfl

/-- The set $P$ of periodic points of $F$: fixed points of nonempty composite word maps $f_w$
($w \ne []$). -/
def periodicPointSet (F : ι → X → X) : Set X :=
  {x : X | ∃ w : Dynamics.Word ι, w ≠ [] ∧ Function.IsFixedPt (Dynamics.wordMap F w) x}

lemma periodicPointSet_def (F : ι → X → X) :
    periodicPointSet F =
      {x : X | ∃ w : Dynamics.Word ι, w ≠ [] ∧ Function.IsFixedPt (Dynamics.wordMap F w) x} := rfl
@[simp, grind =] lemma mem_periodicPointSet_iff {F : ι → X → X} {x : X} :
    x ∈ periodicPointSet F ↔
      ∃ w : Dynamics.Word ι, w ≠ [] ∧ Function.IsFixedPt (Dynamics.wordMap F w) x := Iff.rfl
lemma mem_periodicPointSet_iff_mem_forwardOrbit_self {F : ι → X → X} {x : X} :
    x ∈ periodicPointSet F ↔ x ∈ forwardOrbit F x := Iff.rfl

/-- Sequence-prefix characterization of `periodicPointSet` over a nonempty alphabet:
$P = \{x \mid \exists \mathbf{j} \in \Sigma,\, \exists k \ge 1,\, f_{\mathbf{j}|k}(x) = x\}$. -/
theorem periodicPointSet_eq_seqRestrict [Nonempty ι] (F : ι → X → X) :
    periodicPointSet F =
      {x : X | ∃ (j : ℕ → ι) (k : ℕ), 1 ≤ k ∧
        Function.IsFixedPt (Dynamics.wordMap F (Dynamics.seqRestrict j k)) x} := by
  ext x; rw [mem_periodicPointSet_iff_mem_forwardOrbit_self, forwardOrbit_eq_seqRestrict]; rfl

/-- Every periodic point $p \in P$ belongs to its own forward orbit, and `forwardOrbit F p` is an
invariant set of $F$. -/
theorem isInvariantSet_forwardOrbit_of_mem_periodicPointSet {F : ι → X → X} {p : X}
    (hp : p ∈ periodicPointSet F) :
    p ∈ forwardOrbit F p ∧ IsInvariantSet F (forwardOrbit F p) := by
  have hp_mem : p ∈ forwardOrbit F p := hp
  refine ⟨hp_mem, isInvariantSet_iff.mpr (Subset.antisymm ?_ ?_)⟩
  · refine iUnion_subset fun i ↦ ?_; rintro _ ⟨y, hy, rfl⟩; exact F_mem_forwardOrbit_of_mem hy i
  · rintro y ⟨w, hw, rfl⟩
    cases w with
    | nil => exact (hw rfl).elim
    | cons i u =>
      rw [Dynamics.wordMap_cons, Function.comp_apply]
      cases u with
      | nil => rw [Dynamics.wordMap_nil, id_eq]; exact mem_iUnion.mpr ⟨i, p, hp_mem, rfl⟩
      | cons a v =>
        exact mem_iUnion.mpr
          ⟨i, Dynamics.wordMap F (a :: v) p, ⟨a :: v, List.cons_ne_nil a v, rfl⟩, rfl⟩

/-- If $S$ is forward-invariant under every branch $F_i$ and $x \in S$, then
`forwardOrbit F x ⊆ S`. -/
theorem forwardOrbit_subset_of_mapsTo {F : ι → X → X} {S : Set X}
    (hmaps : ∀ i : ι, MapsTo (F i) S S) {x : X} (hx : x ∈ S) : forwardOrbit F x ⊆ S := by
  rintro _ ⟨w, _, rfl⟩
  have himg : Dynamics.wordMap F w '' S ⊆ S := by
    simpa only [← Dynamics.ifsCell_def] using
      Dynamics.ifsCell_subset_of_mapsTo (fun i ↦ (hmaps i).image_subset) w
  exact himg ⟨x, hx, rfl⟩

/-- If $S$ is an invariant set of $F$ and $x \in S$, then `forwardOrbit F x ⊆ S`. -/
theorem forwardOrbit_subset_of_isInvariantSet {F : ι → X → X} {S : Set X}
    (hS : IsInvariantSet F S) {x : X} (hx : x ∈ S) : forwardOrbit F x ⊆ S :=
  forwardOrbit_subset_of_mapsTo hS.mapsTo hx

end ForwardOrbitsAndPeriodicPoints

/-! ### 5. Symbolic Coding Map and Pointwise / Uniform Convergence -/

section CodingMap

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- The unique symbolic coding map $\pi : (\mathbb{N} \to \iota) \to X$ onto the attractor
`(hw.attractor : Set X)` of a finite nonempty hyperbolic IFS $F$ on a nonempty complete metric
space $X$. -/
noncomputable def ifsCodingMap {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) : (ℕ → ι) → X :=
  (Dynamics.existsUnique_codingMap hw.choose_spec).choose

lemma ifsCodingMap_def {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    ifsCodingMap hw = (Dynamics.existsUnique_codingMap hw.choose_spec).choose := rfl

/-- `ifsCodingMap hw` satisfies `Dynamics.IsCodingMap` for `(F, hw.attractor)`. -/
theorem isCodingMap_ifsCodingMap {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    Dynamics.IsCodingMap F (hw.attractor : Set X) (ifsCodingMap hw) := by
  rw [Dynamics.IsHyperbolicIFS.attractor_def]
  exact (Dynamics.existsUnique_codingMap hw.choose_spec).choose_spec.1

lemma eq_ifsCodingMap_of_isCodingMap {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F)
    {π : (ℕ → ι) → X} (hπ : Dynamics.IsCodingMap F (hw.attractor : Set X) π) :
    π = ifsCodingMap hw := hπ.eq_of_isCodingMap (isCodingMap_ifsCodingMap hw)

/-- The range of `ifsCodingMap hw` is the attractor `(hw.attractor : Set X)`. -/
@[simp] theorem range_ifsCodingMap {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    range (ifsCodingMap hw) = (hw.attractor : Set X) := (isCodingMap_ifsCodingMap hw).range_eq

/-- Every coded point $\pi(\mathbf{j})$ lies in `(hw.attractor : Set X)`. -/
theorem ifsCodingMap_mem_attractor {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) (j : ℕ → ι) :
    ifsCodingMap hw j ∈ (hw.attractor : Set X) := (isCodingMap_ifsCodingMap hw).mem_attractor j

lemma ifsCodingMap_mem_ifsCell_seqRestrict {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F)
    (j : ℕ → ι) (n : ℕ) :
    ifsCodingMap hw j ∈ Dynamics.ifsCell F (hw.attractor : Set X) (Dynamics.seqRestrict j n) :=
  (isCodingMap_ifsCodingMap hw).mem_ifsCell_seqRestrict j n

/-- Corestriction of `ifsCodingMap hw` to `(hw.attractor : Set X)` is surjective. -/
theorem surjective_ifsCodingMap_onto_attractor {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    Function.Surjective
      (Set.codRestrict (ifsCodingMap hw) (hw.attractor : Set X)
        (ifsCodingMap_mem_attractor hw)) := by
  rintro ⟨a, ha⟩; rw [← range_ifsCodingMap hw] at ha; rcases ha with ⟨j, rfl⟩; exact ⟨j, rfl⟩

/-- Prepending a symbol $i \in \iota$ intertwines with branch application:
$\pi(i\mathbf{j}) = f_i(\pi(\mathbf{j}))$. -/
@[simp, grind =] theorem ifsCodingMap_seqPrepend {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F)
    (i : ι) (j : ℕ → ι) : ifsCodingMap hw (Dynamics.seqPrepend i j) = F i (ifsCodingMap hw j) :=
  (isCodingMap_ifsCodingMap hw).map_seqPrepend i j

/-- Prepending a finite word $w \in \iota^*$ intertwines with `Dynamics.wordMap`:
$\pi(w\mathbf{j}) = f_w(\pi(\mathbf{j}))$. -/
theorem ifsCodingMap_seqAppendWord {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F)
    (w : Dynamics.Word ι) (j : ℕ → ι) :
    ifsCodingMap hw (Dynamics.seqAppendWord w j) = Dynamics.wordMap F w (ifsCodingMap hw j) :=
  (isCodingMap_ifsCodingMap hw).map_seqAppendWord w j

/-- Shift identity for invertible IFS branches:
$\pi(\sigma(\mathbf{j})) = f_{j_0}^{-1}(\pi(\mathbf{j}))$. -/
theorem ifsCodingMap_seqShift {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (j : ℕ → ι) :
    ifsCodingMap hw (Dynamics.seqShift j) = invBranch hinv (j 0) (ifsCodingMap hw j) := by
  apply (hinv (j 0)).1
  rw [F_invBranch_apply hinv, ← ifsCodingMap_seqPrepend hw, Dynamics.seqPrepend_zero_seqShift]

/-- Iterated shift identity for invertible IFS branches:
$\pi(\sigma^n(\mathbf{j})) = f_{-(\mathbf{j}|n)^{\mathrm{rev}}}(\pi(\mathbf{j}))$. -/
theorem ifsCodingMap_seqShift_iterate {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (n : ℕ) (j : ℕ → ι) :
    ifsCodingMap hw (Dynamics.seqShift^[n] j) =
      invWordMap hinv (Dynamics.seqRestrict j n).reverse (ifsCodingMap hw j) := by
  have hsplit : ifsCodingMap hw j =
      Dynamics.wordMap F (Dynamics.seqRestrict j n)
        (ifsCodingMap hw (Dynamics.seqShift^[n] j)) := by
    conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift j n]
    exact ifsCodingMap_seqAppendWord hw (Dynamics.seqRestrict j n) (Dynamics.seqShift^[n] j)
  rw [hsplit, invWordMap_reverse_wordMap]

private lemma dist_wordMap_seqRestrict_ifsCodingMap_le {r : ℝ≥0} {F : ι → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (j : ℕ → ι) (x : X) (N : ℕ) :
    dist (Dynamics.wordMap F (Dynamics.seqRestrict j N) x) (ifsCodingMap hr.isHyperbolicIFS j) ≤
      (r : ℝ) ^ N * dist x (ifsCodingMap hr.isHyperbolicIFS (Dynamics.seqShift^[N] j)) := by
  have hsplit : ifsCodingMap hr.isHyperbolicIFS j =
      Dynamics.wordMap F (Dynamics.seqRestrict j N)
        (ifsCodingMap hr.isHyperbolicIFS (Dynamics.seqShift^[N] j)) := by
    conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift j N]
    exact ifsCodingMap_seqAppendWord hr.isHyperbolicIFS (Dynamics.seqRestrict j N)
      (Dynamics.seqShift^[N] j)
  rw [hsplit]
  have hlip := Dynamics.lipschitzWith_wordMap hr.lipschitzWith (Dynamics.seqRestrict j N)
  simpa only [NNReal.coe_pow, Dynamics.length_seqRestrict] using
    hlip.dist_le_mul x (ifsCodingMap hr.isHyperbolicIFS (Dynamics.seqShift^[N] j))

/-- Continuity of the symbolic coding map $\pi : (\mathbb{N} \to \iota) \to X$ when $\iota$ carries
the discrete topology. -/
theorem continuous_ifsCodingMap [TopologicalSpace ι] [DiscreteTopology ι] {F : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS F) : Continuous (ifsCodingMap hw) := by
  let r : ℝ≥0 := hw.choose
  have hr : Dynamics.IsHyperbolicIFSWith r F := hw.choose_spec
  have hA_bdd : Bornology.IsBounded (hw.attractor : Set X) := hw.attractor.isCompact.isBounded
  rw [continuous_iff_continuousAt]; intro j; rw [Metric.continuousAt_iff']; intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ (r : ℝ) ^ N * Metric.diam (hw.attractor : Set X))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (Metric.diam (hw.attractor : Set X))
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  filter_upwards [(PiNat.isOpen_cylinder (fun _ ↦ ι) j N).mem_nhds (PiNat.self_mem_cylinder j N)]
    with k hk
  have hreq : Dynamics.seqRestrict k N = Dynamics.seqRestrict j N :=
    mem_cylinder_iff_seqRestrict_eq.mp hk
  have hk_split : ifsCodingMap hw k =
      Dynamics.wordMap F (Dynamics.seqRestrict j N)
        (ifsCodingMap hw (Dynamics.seqShift^[N] k)) := by
    rw [← hreq]; conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift k N]
    exact ifsCodingMap_seqAppendWord hw (Dynamics.seqRestrict k N) (Dynamics.seqShift^[N] k)
  have hj_split : ifsCodingMap hw j =
      Dynamics.wordMap F (Dynamics.seqRestrict j N)
        (ifsCodingMap hw (Dynamics.seqShift^[N] j)) := by
    conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift j N]
    exact ifsCodingMap_seqAppendWord hw (Dynamics.seqRestrict j N) (Dynamics.seqShift^[N] j)
  have hlip := Dynamics.lipschitzWith_wordMap hr.lipschitzWith (Dynamics.seqRestrict j N)
  calc dist (ifsCodingMap hw k) (ifsCodingMap hw j)
      ≤ (r : ℝ) ^ N * dist (ifsCodingMap hw (Dynamics.seqShift^[N] k))
          (ifsCodingMap hw (Dynamics.seqShift^[N] j)) := by
        rw [hk_split, hj_split]
        simpa only [NNReal.coe_pow, Dynamics.length_seqRestrict] using
          hlip.dist_le_mul (ifsCodingMap hw (Dynamics.seqShift^[N] k))
            (ifsCodingMap hw (Dynamics.seqShift^[N] j))
    _ ≤ (r : ℝ) ^ N * Metric.diam (hw.attractor : Set X) :=
        mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem hA_bdd
            (ifsCodingMap_mem_attractor hw _) (ifsCodingMap_mem_attractor hw _))
          (pow_nonneg r.coe_nonneg N)
    _ < ε := hN

/-- Pointwise convergence $\lim_{N \to \infty} f_{\mathbf{j}|N}(x) = \pi(\mathbf{j})$, independent
of the starting point $x \in X$. -/
theorem tendsto_wordMap_seqRestrict_ifsCodingMap {F : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS F) (j : ℕ → ι) (x : X) :
    Tendsto (fun N : ℕ ↦ Dynamics.wordMap F (Dynamics.seqRestrict j N) x)
      atTop (𝓝 (ifsCodingMap hw j)) := by
  let r : ℝ≥0 := hw.choose
  have hr : Dynamics.IsHyperbolicIFSWith r F := hw.choose_spec
  have hwhr : ifsCodingMap hr.isHyperbolicIFS = ifsCodingMap hw :=
    eq_ifsCodingMap_of_isCodingMap hw (isCodingMap_ifsCodingMap hr.isHyperbolicIFS)
  obtain ⟨a₀, ha₀⟩ := hw.attractor.nonempty
  have hA_bdd : Bornology.IsBounded (hw.attractor : Set X) := hw.attractor.isCompact.isBounded
  let C : ℝ := dist x a₀ + Metric.diam (hw.attractor : Set X)
  have htend : Tendsto (fun N : ℕ ↦ (r : ℝ) ^ N * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const C
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_) htend)
  rw [← hwhr]
  refine (dist_wordMap_seqRestrict_ifsCodingMap_le hr j x N).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r.coe_nonneg N)
  rw [hwhr]
  exact (dist_triangle _ a₀ _).trans
    (add_le_add_right (Metric.dist_le_diam_of_mem hA_bdd ha₀ (ifsCodingMap_mem_attractor hw _)) _)

/-- Explicit `Filter.limUnder` formula $\pi(\mathbf{j}) = \lim_{N \to \infty} f_{\mathbf{j}|N}(x)$
for every $x \in X$ and $\mathbf{j} \in \Sigma$. -/
theorem limUnder_wordMap_seqRestrict_eq_ifsCodingMap {F : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS F) (j : ℕ → ι) (x : X) :
    limUnder atTop (fun N : ℕ ↦ Dynamics.wordMap F (Dynamics.seqRestrict j N) x) =
      ifsCodingMap hw j :=
  (tendsto_wordMap_seqRestrict_ifsCodingMap hw j x).limUnder_eq

/-- Joint uniform convergence of $(\mathbf{j}, x) \mapsto f_{\mathbf{j}|N}(x)$ to
$(\mathbf{j}, x) \mapsto \pi(\mathbf{j})$ on $\Sigma \times K$ for any bounded subset
$K \subseteq X$. -/
theorem tendstoUniformlyOn_wordMap_seqRestrict_of_isBounded {F : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS F) {K : Set X} (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn
      (fun N (p : (ℕ → ι) × X) ↦ Dynamics.wordMap F (Dynamics.seqRestrict p.1 N) p.2)
      (fun p ↦ ifsCodingMap hw p.1) atTop (univ ×ˢ K) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [prod_empty]; exact tendstoUniformlyOn_empty
  let r : ℝ≥0 := hw.choose
  have hr : Dynamics.IsHyperbolicIFSWith r F := hw.choose_spec
  have hwhr : ifsCodingMap hr.isHyperbolicIFS = ifsCodingMap hw :=
    eq_ifsCodingMap_of_isCodingMap hw (isCodingMap_ifsCodingMap hr.isHyperbolicIFS)
  obtain ⟨a₀, ha₀⟩ := hw.attractor.nonempty
  have hA_bdd : Bornology.IsBounded (hw.attractor : Set X) := hw.attractor.isCompact.isBounded
  let M : ℝ := Metric.diam K + dist x₀ a₀ + Metric.diam (hw.attractor : Set X)
  have htend : Tendsto (fun N : ℕ ↦ (r : ℝ) ^ N * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const M
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with N hN p ⟨_, hxK⟩
  rw [dist_comm, ← hwhr]
  refine (le_trans (dist_wordMap_seqRestrict_ifsCodingMap_le hr p.1 p.2 N) ?_).trans_lt hN
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r.coe_nonneg N)
  rw [hwhr]
  calc dist p.2 (ifsCodingMap hw (Dynamics.seqShift^[N] p.1))
      ≤ dist p.2 x₀ + dist x₀ a₀ + dist a₀ (ifsCodingMap hw (Dynamics.seqShift^[N] p.1)) :=
        dist_triangle4 _ _ _ _
    _ ≤ Metric.diam K + dist x₀ a₀ + Metric.diam (hw.attractor : Set X) := by
        gcongr
        · exact Metric.dist_le_diam_of_mem hK hxK hx₀
        · exact Metric.dist_le_diam_of_mem hA_bdd ha₀ (ifsCodingMap_mem_attractor hw _)

/-- Joint uniform convergence of $(\mathbf{j}, x) \mapsto f_{\mathbf{j}|N}(x)$ to
$(\mathbf{j}, x) \mapsto \pi(\mathbf{j})$ on $\Sigma \times K$ for any compact subset
$K \subseteq X$. -/
theorem tendstoUniformlyOn_wordMap_seqRestrict_ifsCodingMap {F : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS F) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N (p : (ℕ → ι) × X) ↦ Dynamics.wordMap F (Dynamics.seqRestrict p.1 N) p.2)
      (fun p ↦ ifsCodingMap hw p.1) atTop (univ ×ˢ K) :=
  tendstoUniformlyOn_wordMap_seqRestrict_of_isBounded hw hK.isBounded

end CodingMap

/-! ### 6. Disjunctive Addresses and Disjunctive Points -/

section DisjunctiveAddresses

/-- An infinite address $\mathbf{j} : \mathbb{N} \to \iota$ is disjunctive if every finite word
$w \in \iota^*$ occurs as a contiguous block $[\sigma^l(\mathbf{j})]_{|w|} = w$ at some positive
shift offset $l \ge 1$. -/
def IsDisjunctiveSeq {ι : Type*} (j : ℕ → ι) : Prop :=
  ∀ w : Dynamics.Word ι, ∃ l : ℕ, 1 ≤ l ∧
    Dynamics.seqRestrict (Dynamics.seqShift^[l] j) w.length = w

lemma isDisjunctiveSeq_def {ι : Type*} (j : ℕ → ι) :
    IsDisjunctiveSeq j =
      ∀ w : Dynamics.Word ι, ∃ l : ℕ, 1 ≤ l ∧
        Dynamics.seqRestrict (Dynamics.seqShift^[l] j) w.length = w := rfl
@[grind =] lemma isDisjunctiveSeq_iff {ι : Type*} {j : ℕ → ι} :
    IsDisjunctiveSeq j ↔
      ∀ w : Dynamics.Word ι, ∃ l : ℕ, 1 ≤ l ∧
        Dynamics.seqRestrict (Dynamics.seqShift^[l] j) w.length = w := Iff.rfl

/-- Equivalence between `IsDisjunctiveSeq` ($l \ge 1$) and arbitrary shift offsets ($l \in
\mathbb{N}$). -/
theorem isDisjunctiveSeq_iff_exists_nat {ι : Type*} {j : ℕ → ι} :
    IsDisjunctiveSeq j ↔
      ∀ w : Dynamics.Word ι, ∃ l : ℕ,
        Dynamics.seqRestrict (Dynamics.seqShift^[l] j) w.length = w := by
  refine ⟨fun hj w ↦ let ⟨l, _, hl⟩ := hj w; ⟨l, hl⟩, fun hj w ↦ ?_⟩
  obtain ⟨l, hl⟩ := hj (j 0 :: w)
  rw [List.length_cons, Dynamics.seqRestrict_succ, ← Function.iterate_succ_apply' Dynamics.seqShift]
    at hl
  exact ⟨l + 1, Nat.le_add_left 1 l, (List.cons.inj hl).2⟩

/-- Left shift preserves and reflects disjunctiveness: $\sigma(\mathbf{j})$ is disjunctive if and
only if $\mathbf{j}$ is disjunctive. -/
@[simp] theorem isDisjunctiveSeq_seqShift_iff {ι : Type*} {j : ℕ → ι} :
    IsDisjunctiveSeq (Dynamics.seqShift j) ↔ IsDisjunctiveSeq j := by
  constructor
  · intro hs w; obtain ⟨l, _, hrest⟩ := hs w
    rw [← Function.iterate_succ_apply Dynamics.seqShift l j] at hrest
    exact ⟨l + 1, Nat.le_add_left 1 l, hrest⟩
  · intro hj w; obtain ⟨m, hm, hrest⟩ := hj (j 0 :: w)
    rw [List.length_cons, Dynamics.seqRestrict_succ,
      ← Function.iterate_succ_apply' Dynamics.seqShift,
      Function.iterate_succ_apply Dynamics.seqShift m j] at hrest
    exact ⟨m, hm, (List.cons.inj hrest).2⟩

/-- Prepending any symbol $i \in \iota$ preserves and reflects disjunctiveness. -/
@[simp] theorem isDisjunctiveSeq_seqPrepend_iff {ι : Type*} {i : ι} {j : ℕ → ι} :
    IsDisjunctiveSeq (Dynamics.seqPrepend i j) ↔ IsDisjunctiveSeq j := by
  rw [← isDisjunctiveSeq_seqShift_iff, Dynamics.seqShift_seqPrepend]

/-- The set $\Sigma_{\mathrm{dis}} \subseteq (\mathbb{N} \to \iota)$ of disjunctive addresses. -/
def disjunctiveSeqSet (ι : Type*) : Set (ℕ → ι) := {j : ℕ → ι | IsDisjunctiveSeq j}

lemma disjunctiveSeqSet_def (ι : Type*) : disjunctiveSeqSet ι = {j : ℕ → ι | IsDisjunctiveSeq j} :=
  rfl
@[simp, grind =] lemma mem_disjunctiveSeqSet_iff {ι : Type*} {j : ℕ → ι} :
    j ∈ disjunctiveSeqSet ι ↔ IsDisjunctiveSeq j := Iff.rfl
lemma seqShift_mem_disjunctiveSeqSet_iff {ι : Type*} {j : ℕ → ι} :
    Dynamics.seqShift j ∈ disjunctiveSeqSet ι ↔ j ∈ disjunctiveSeqSet ι :=
  isDisjunctiveSeq_seqShift_iff

/-- Prepending a symbol $i \in \iota$ preserves and reflects membership in `disjunctiveSeqSet`. -/
theorem seqPrepend_mem_disjunctiveSeqSet_iff {ι : Type*} {i : ι} {j : ℕ → ι} :
    Dynamics.seqPrepend i j ∈ disjunctiveSeqSet ι ↔ j ∈ disjunctiveSeqSet ι :=
  isDisjunctiveSeq_seqPrepend_iff

/-- Total shift invariance $\sigma(\Sigma_{\mathrm{dis}}) = \Sigma_{\mathrm{dis}}$ of the set of
disjunctive addresses. -/
theorem image_seqShift_disjunctiveSeqSet (ι : Type*) :
    Dynamics.seqShift '' disjunctiveSeqSet ι = disjunctiveSeqSet ι := by
  refine Subset.antisymm ?_ fun j hj ↦
    ⟨Dynamics.seqPrepend (j 0) j, seqPrepend_mem_disjunctiveSeqSet_iff.mpr hj,
      Dynamics.seqShift_seqPrepend (j 0) j⟩
  rintro _ ⟨j, hj, rfl⟩; exact seqShift_mem_disjunctiveSeqSet_iff.mpr hj

/-- Decomposition of $\Sigma_{\mathrm{dis}}$ into prepended branch copies:
$\bigcup_{i \in \iota} i(\Sigma_{\mathrm{dis}}) = \Sigma_{\mathrm{dis}}$. -/
theorem iUnion_image_seqPrepend_disjunctiveSeqSet (ι : Type*) :
    (⋃ i : ι, Dynamics.seqPrepend i '' disjunctiveSeqSet ι) = disjunctiveSeqSet ι := by
  refine Subset.antisymm (iUnion_subset fun i ↦ ?_) fun k hk ↦ ?_
  · rintro _ ⟨j, hj, rfl⟩; exact seqPrepend_mem_disjunctiveSeqSet_iff.mpr hj
  · exact mem_iUnion.mpr
      ⟨k 0, Dynamics.seqShift k, seqShift_mem_disjunctiveSeqSet_iff.mpr hk,
        Dynamics.seqPrepend_zero_seqShift k⟩

private lemma seqRestrict_eq_of_forall_getElem {ι : Type*} {ω : ℕ → ι} {w : Dynamics.Word ι}
    (h : ∀ (r : ℕ) (hr : r < w.length), ω r = w[r]) : Dynamics.seqRestrict ω w.length = w := by
  induction w generalizing ω with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons, Dynamics.seqRestrict_succ]
    congr 1
    · exact h 0 (Nat.zero_lt_succ u.length)
    · exact ih fun r hr ↦ h (r + 1) (Nat.succ_lt_succ hr)

private def wordPrefixChain {ι : Type*} (B : ℕ → Dynamics.Word ι) : ℕ → Dynamics.Word ι
  | 0 => []
  | n + 1 => wordPrefixChain B n ++ B n

private lemma le_length_wordPrefixChain {ι : Type*} {B : ℕ → Dynamics.Word ι}
    (hB : ∀ n : ℕ, 1 ≤ (B n).length) (n : ℕ) : n ≤ (wordPrefixChain B n).length := by
  induction n with
  | zero => simp [wordPrefixChain]
  | succ n ih => simp only [wordPrefixChain, List.length_append]; have := hB n; omega

private lemma getElem_wordPrefixChain_eq_of_le {ι : Type*} (B : ℕ → Dynamics.Word ι)
    {m n : ℕ} (hmn : m ≤ n) {k : ℕ} (hk : k < (wordPrefixChain B m).length) :
    (wordPrefixChain B m)[k] =
      (wordPrefixChain B n)[k]'(by
        induction hmn with
        | refl => exact hk
        | step _ ih => simp only [wordPrefixChain, List.length_append]; omega) := by
  induction hmn with
  | refl => rfl
  | step _ ih => rw [ih]; simp only [wordPrefixChain]; exact (List.getElem_append_left _).symm

/-- Over any countable nonempty alphabet $\iota$ (in particular any finite nonempty alphabet), the
set $\Sigma_{\mathrm{dis}}$ of disjunctive addresses is nonempty. -/
theorem nonempty_disjunctiveSeqSet (ι : Type*) [Countable ι] [Nonempty ι] :
    (disjunctiveSeqSet ι).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨enumWord, henum⟩ := exists_surjective_nat (Dynamics.Word ι)
  let B : ℕ → Dynamics.Word ι := fun n ↦ i₀ :: enumWord n
  have hB : ∀ n : ℕ, 1 ≤ (B n).length := fun n ↦ by simp [B]
  let ω : ℕ → ι := fun k ↦
    (wordPrefixChain B (k + 1))[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_length_wordPrefixChain hB (k + 1)))
  have hω_eq : ∀ (n k : ℕ) (hk : k < (wordPrefixChain B n).length),
      ω k = (wordPrefixChain B n)[k] := fun n k hk ↦ by
    rcases le_total (k + 1) n with hkn | hnk
    · exact getElem_wordPrefixChain_eq_of_le B hkn _
    · exact (getElem_wordPrefixChain_eq_of_le B hnk hk).symm
  refine ⟨ω, fun w ↦ ?_⟩
  obtain ⟨n, rfl⟩ := henum w
  let L : ℕ := (wordPrefixChain B n).length
  refine ⟨L + 1, Nat.le_add_left 1 L, seqRestrict_eq_of_forall_getElem fun r hr ↦ ?_⟩
  rw [Dynamics.seqShift_iterate]
  have hr_lt : r + (L + 1) < (wordPrefixChain B (n + 1)).length := by
    simp only [wordPrefixChain, List.length_append, B, List.length_cons, L]; omega
  rw [hω_eq (n + 1) (r + (L + 1)) hr_lt]
  have hL_le : (wordPrefixChain B n).length ≤ r + (L + 1) := by omega
  have hidx : r + (L + 1) - (wordPrefixChain B n).length = r + 1 := by omega
  have happ : (wordPrefixChain B (n + 1))[r + (L + 1)]'hr_lt =
      (B n)[r + (L + 1) - (wordPrefixChain B n).length]'(by
        simp only [wordPrefixChain, List.length_append] at hr_lt; omega) :=
    List.getElem_append_right hL_le
  rw [happ]; simp only [B, hidx, List.getElem_cons_succ]

end DisjunctiveAddresses

section DisjunctivePoints

variable {ι X : Type*}

/-- Every finite word composition of open maps is an open map. -/
theorem isOpenMap_wordMap [TopologicalSpace X] {F : ι → X → X}
    (hopen : ∀ i : ι, IsOpenMap (F i)) (w : Dynamics.Word ι) :
    IsOpenMap (Dynamics.wordMap F w) := by
  induction w with
  | nil => rw [Dynamics.wordMap_nil]; exact IsOpenMap.id
  | cons i u ih => rw [Dynamics.wordMap_cons]; exact (hopen i).comp ih

variable [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]

/-- The set of disjunctive points $\pi(\Sigma_{\mathrm{dis}}) \subseteq A$ of a hyperbolic IFS. -/
noncomputable def disjunctivePointSet {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) : Set X :=
  ifsCodingMap hw '' disjunctiveSeqSet ι

lemma disjunctivePointSet_def {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    disjunctivePointSet hw = ifsCodingMap hw '' disjunctiveSeqSet ι := rfl
@[simp, grind =] lemma mem_disjunctivePointSet_iff {F : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS F) {x : X} :
    x ∈ disjunctivePointSet hw ↔ ∃ j ∈ disjunctiveSeqSet ι, ifsCodingMap hw j = x := Iff.rfl

/-- The set of disjunctive points is nonempty. -/
theorem disjunctivePointSet_nonempty {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    (disjunctivePointSet hw).Nonempty := (nonempty_disjunctiveSeqSet ι).image (ifsCodingMap hw)

/-- Every disjunctive point belongs to the attractor `(hw.attractor : Set X)`. -/
theorem disjunctivePointSet_subset_attractor {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    disjunctivePointSet hw ⊆ (hw.attractor : Set X) := by
  rintro _ ⟨j, _, rfl⟩; exact ifsCodingMap_mem_attractor hw j

/-- The set of disjunctive points of a hyperbolic IFS is an invariant set of $F$. -/
theorem isInvariantSet_disjunctivePointSet {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) :
    IsInvariantSet F (disjunctivePointSet hw) := by
  rw [isInvariantSet_iff, disjunctivePointSet_def]
  calc (⋃ i : ι, F i '' (ifsCodingMap hw '' disjunctiveSeqSet ι))
      = ⋃ i : ι, ifsCodingMap hw '' (Dynamics.seqPrepend i '' disjunctiveSeqSet ι) := by
        refine iUnion_congr fun i ↦ ?_
        rw [image_image, image_image]; simp_rw [ifsCodingMap_seqPrepend]
    _ = ifsCodingMap hw '' ⋃ i : ι, Dynamics.seqPrepend i '' disjunctiveSeqSet ι :=
        image_iUnion.symm
    _ = ifsCodingMap hw '' disjunctiveSeqSet ι := by rw [iUnion_image_seqPrepend_disjunctiveSeqSet]

/-- If every branch $F_i$ is an open map and the attractor $A$ has nonempty interior, then every
disjunctive point belongs to $\mathrm{int}(A)$. -/
theorem disjunctivePointSet_subset_interior_attractor {F : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS F) (hopen : ∀ i : ι, IsOpenMap (F i))
    (hint : (interior (hw.attractor : Set X)).Nonempty) :
    disjunctivePointSet hw ⊆ interior (hw.attractor : Set X) := by
  let r : ℝ≥0 := hw.choose
  have hr : Dynamics.IsHyperbolicIFSWith r F := hw.choose_spec
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hx₀_range : x₀ ∈ range (ifsCodingMap hw) := by
    rw [range_ifsCodingMap]; exact interior_subset hx₀
  rcases hx₀_range with ⟨ω, rfl⟩
  set A : Set X := (hw.attractor : Set X)
  have hA_bdd : Bornology.IsBounded A := hw.attractor.isCompact.isBounded
  have hA_inv : IsInvariantSet F A := isInvariantSet_attractor hw
  have htend : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * Metric.diam A) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (Metric.diam A)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  set w : Dynamics.Word ι := Dynamics.seqRestrict ω n
  have hw_sub : Dynamics.wordMap F w '' A ⊆ interior A := fun y hy ↦ hball <| Metric.mem_ball.mpr <|
    calc dist y (ifsCodingMap hw ω)
        ≤ Metric.diam (Dynamics.ifsCell F A w) :=
          Metric.dist_le_diam_of_mem
            (Dynamics.isCompact_ifsCell hw.continuous hw.attractor.isCompact w).isBounded
            hy (ifsCodingMap_mem_ifsCell_seqRestrict hw ω n)
      _ ≤ (r : ℝ) ^ w.length * Metric.diam A := Dynamics.diam_ifsCell_le hr hA_bdd w
      _ = (r : ℝ) ^ n * Metric.diam A := by rw [Dynamics.length_seqRestrict]
      _ < ε := hn
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨l, _, hl⟩ := hj w
  let u : Dynamics.Word ι := Dynamics.seqRestrict j l
  let τ : ℕ → ι := Dynamics.seqShift^[w.length] (Dynamics.seqShift^[l] j)
  have hj_eq : j = Dynamics.seqAppendWord u (Dynamics.seqAppendWord w τ) := by
    calc j = Dynamics.seqAppendWord u (Dynamics.seqShift^[l] j) :=
          (Dynamics.seqAppendWord_seqRestrict_seqShift j l).symm
      _ = Dynamics.seqAppendWord u
            (Dynamics.seqAppendWord (Dynamics.seqRestrict (Dynamics.seqShift^[l] j) w.length) τ) :=
          congr_arg (Dynamics.seqAppendWord u)
            (Dynamics.seqAppendWord_seqRestrict_seqShift (Dynamics.seqShift^[l] j) w.length).symm
      _ = Dynamics.seqAppendWord u (Dynamics.seqAppendWord w τ) := by rw [hl]
  rw [hj_eq, ifsCodingMap_seqAppendWord, ifsCodingMap_seqAppendWord]
  exact interior_maximal ((image_mono interior_subset).trans (hA_inv.wordMap_image_subset u))
    (isOpenMap_wordMap hopen u _ isOpen_interior)
    ⟨_, hw_sub ⟨ifsCodingMap hw τ, ifsCodingMap_mem_attractor hw τ, rfl⟩, rfl⟩

end DisjunctivePoints

/-! ### 7. Open Set Condition and Expansive / Reverse IFS Base Predicates -/

section OpenSetCondition

variable {ι X : Type*}

/-- The Open Set Condition without an upfront boundedness requirement: there exists a nonempty open
set $O \subseteq X$ such that $\bigcup_{i \in \iota} F_i(O) \subseteq O$ and $F_i(O) \cap F_j(O) =
\emptyset$ for $i \ne j$. -/
def SatisfiesUnboundedOSC [TopologicalSpace X] (F : ι → X → X) : Prop :=
  ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧
    (∀ i : ι, F i '' O ⊆ O) ∧ Pairwise (fun i j ↦ Disjoint (F i '' O) (F j '' O))

lemma satisfiesUnboundedOSC_def [TopologicalSpace X] (F : ι → X → X) :
    SatisfiesUnboundedOSC F =
      (∃ O : Set X, IsOpen O ∧ O.Nonempty ∧
        (∀ i : ι, F i '' O ⊆ O) ∧ Pairwise (fun i j ↦ Disjoint (F i '' O) (F j '' O))) := rfl
@[simp, grind =] lemma satisfiesUnboundedOSC_iff [TopologicalSpace X] {F : ι → X → X} :
    SatisfiesUnboundedOSC F ↔
      ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧
        (∀ i : ι, F i '' O ⊆ O) ∧ Pairwise (fun i j ↦ Disjoint (F i '' O) (F j '' O)) := Iff.rfl

/-- `Dynamics.SatisfiesOSC` (with bounded open set) immediately implies `SatisfiesUnboundedOSC`. -/
theorem satisfiesUnboundedOSC_of_satisfiesOSC [PseudoMetricSpace X] {F : ι → X → X}
    (h : Dynamics.SatisfiesOSC F) : SatisfiesUnboundedOSC F := by
  rcases Dynamics.satisfiesOSC_iff.mp h with ⟨U, hU_open, _, hU_ne, hU_maps, hU_disj⟩
  exact ⟨U, hU_open, hU_ne, hU_maps, hU_disj⟩

/-- Under OSC-style forward invariance and pairwise branch disjointness of injective maps on $O$,
equal-length composite images $F_{w_1}(O)$ and $F_{w_2}(O)$ are disjoint whenever $w_1 \ne w_2$. -/
theorem disjoint_wordMap_image_of_length_eq {F : ι → X → X} {O : Set X}
    (hmaps : ∀ i : ι, F i '' O ⊆ O)
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i '' O) (F j '' O)))
    (hinj : ∀ i : ι, Function.Injective (F i))
    {w₁ w₂ : Dynamics.Word ι} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint (Dynamics.wordMap F w₁ '' O) (Dynamics.wordMap F w₂ '' O) := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
  | cons a u₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b u₂ =>
      rw [Dynamics.wordMap_cons, Dynamics.wordMap_cons, image_comp, image_comp]
      by_cases hab : a = b
      · subst hab
        exact disjoint_image_of_injective (hinj a)
          (ih (Nat.succ.inj hlen) fun hu ↦ hne (congr_arg (a :: ·) hu))
      · have hu₁ : Dynamics.wordMap F u₁ '' O ⊆ O := by
          simpa only [← Dynamics.ifsCell_def] using Dynamics.ifsCell_subset_of_mapsTo hmaps u₁
        have hu₂ : Dynamics.wordMap F u₂ '' O ⊆ O := by
          simpa only [← Dynamics.ifsCell_def] using Dynamics.ifsCell_subset_of_mapsTo hmaps u₂
        exact (hdisj hab).mono (image_mono hu₁) (image_mono hu₂)

private theorem exists_isBounded_open_subset_of_satisfiesUnboundedOSC [MetricSpace X] [Finite ι]
    {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) (hopen : ∀ i : ι, IsOpenMap (F i))
    {O : Set X} (hO_open : IsOpen O) (hO_ne : O.Nonempty) (hO_maps : ∀ i : ι, F i '' O ⊆ O)
    (hO_disj : Pairwise (fun i j ↦ Disjoint (F i '' O) (F j '' O))) :
    ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧ U ⊆ O ∧
      (∀ i : ι, F i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (F i '' U) (F j '' U)) := by
  rcases hw with ⟨r, hr⟩; obtain ⟨x₀, hx₀⟩ := hO_ne
  obtain ⟨C, hC⟩ := (Set.finite_range fun i : ι ↦ dist (F i x₀) x₀).bddAbove
  have h1r_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hr.lt_one)
  let R : ℝ := max 1 (max 0 C / (1 - (r : ℝ)))
  have hK_maps : ∀ i : ι, F i '' Metric.closedBall x₀ R ⊆ Metric.closedBall x₀ R := by
    rintro i _ ⟨y, hy, rfl⟩; rw [Metric.mem_closedBall] at hy ⊢
    have hCi : dist (F i x₀) x₀ ≤ R * (1 - (r : ℝ)) :=
      (hC (mem_range_self i)).trans
        ((le_max_right 0 C).trans ((div_le_iff₀ h1r_pos).mp (le_max_right _ _)))
    calc dist (F i y) x₀ ≤ dist (F i y) (F i x₀) + dist (F i x₀) x₀ := dist_triangle _ _ _
      _ ≤ (r : ℝ) * dist y x₀ + R * (1 - (r : ℝ)) := add_le_add (hr.dist_le_mul i y x₀) hCi
      _ ≤ (r : ℝ) * R + R * (1 - (r : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hy r.coe_nonneg) le_rfl
      _ = R := by ring
  let B : Set X := Metric.ball x₀ 1 ∩ O
  let U : Set X := ⋃ w : Dynamics.Word ι, Dynamics.wordMap F w '' B
  have hU_sub_O : U ⊆ O := iUnion_subset fun w ↦ (image_mono inter_subset_right).trans <| by
    simpa only [← Dynamics.ifsCell_def] using Dynamics.ifsCell_subset_of_mapsTo hO_maps w
  have hU_sub_K : U ⊆ Metric.closedBall x₀ R := iUnion_subset fun w ↦
    (image_mono (inter_subset_left.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (le_max_left _ _))))).trans <| by
      simpa only [← Dynamics.ifsCell_def] using Dynamics.ifsCell_subset_of_mapsTo hK_maps w
  refine ⟨U, isOpen_iUnion fun w ↦ isOpenMap_wordMap hopen w B (Metric.isOpen_ball.inter hO_open),
    Metric.isBounded_closedBall.subset hU_sub_K,
    ⟨x₀, mem_iUnion.mpr ⟨[], x₀, ⟨Metric.mem_ball_self zero_lt_one, hx₀⟩, rfl⟩⟩, hU_sub_O, ?_, ?_⟩
  · rintro i _ ⟨z, hz, rfl⟩; rcases mem_iUnion.mp hz with ⟨w, b, hb, rfl⟩
    exact mem_iUnion.mpr ⟨i :: w, b, hb, rfl⟩
  · intro i j hij; exact (hO_disj hij).mono (image_mono hU_sub_O) (image_mono hU_sub_O)

/-- On a metric space with finite alphabet, any hyperbolic IFS of open maps satisfying
`SatisfiesUnboundedOSC` satisfies the bounded Open Set Condition `Dynamics.SatisfiesOSC`. -/
theorem satisfiesOSC_of_satisfiesUnboundedOSC [MetricSpace X] [Finite ι]
    {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) (hopen : ∀ i : ι, IsOpenMap (F i))
    (hosc : SatisfiesUnboundedOSC F) : Dynamics.SatisfiesOSC F := by
  rcases hosc with ⟨O, hO_open, hO_ne, hO_maps, hO_disj⟩
  obtain ⟨U, hU_open, hU_bdd, hU_ne, _, hU_maps, hU_disj⟩ :=
    exists_isBounded_open_subset_of_satisfiesUnboundedOSC hw hopen hO_open hO_ne hO_maps hO_disj
  exact ⟨U, hU_open, hU_bdd, hU_ne, hU_maps, hU_disj⟩

/-- For any nonempty set $U \subseteq X$ mapped into itself by all branches of a hyperbolic IFS,
the attractor `(hw.attractor : Set X)` is contained in $\overline{U}$. -/
theorem attractor_subset_closure_of_image_subset [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F)
    {U : Set X} (hU_ne : U.Nonempty) (hU_maps : ∀ i : ι, F i '' U ⊆ U) :
    (hw.attractor : Set X) ⊆ closure U := by
  refine Dynamics.attractor_subset_of_mapsTo hw isClosed_closure hU_ne.closure fun i ↦ ?_
  rw [mapsTo_iff_image_subset]
  exact (image_closure_subset_closure_image (hw.continuous i)).trans (closure_mono (hU_maps i))

/-- Upgraded Open Set Condition witness for a hyperbolic IFS of open maps: `SatisfiesUnboundedOSC`
yields a bounded nonempty open set $U$ with $F_i(U) \subseteq U$, pairwise disjoint branch images
$F_i(U)$, and attractor containment $A \subseteq \overline{U}$. -/
theorem exists_bounded_open_attractor_subset_closure_of_satisfiesUnboundedOSC
    [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
    {F : ι → X → X} (hw : Dynamics.IsHyperbolicIFS F) (hopen : ∀ i : ι, IsOpenMap (F i))
    (hosc : SatisfiesUnboundedOSC F) :
    ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
      (∀ i : ι, F i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (F i '' U) (F j '' U)) ∧
      (hw.attractor : Set X) ⊆ closure U := by
  rcases hosc with ⟨O, hO_open, hO_ne, hO_maps, hO_disj⟩
  obtain ⟨U, hU_open, hU_bdd, hU_ne, _, hU_maps, hU_disj⟩ :=
    exists_isBounded_open_subset_of_satisfiesUnboundedOSC hw hopen hO_open hO_ne hO_maps hO_disj
  exact ⟨U, hU_open, hU_bdd, hU_ne, hU_maps, hU_disj,
    attractor_subset_closure_of_image_subset hw hU_ne hU_maps⟩

end OpenSetCondition

section ExpansiveAndReverseIFS

/-- A self-map $t : M \to M$ on a pseudometric space is expansive with expansion factor $r \in
\mathbb{R}$ if $1 < r$ and $r\, \mathrm{dist}(x, y) \le \mathrm{dist}(t(x), t(y))$ for all $x \ne y$
in $M$. -/
def IsExpansiveWith {M : Type*} [PseudoMetricSpace M] (r : ℝ) (t : M → M) : Prop :=
  1 < r ∧ ∀ x y : M, x ≠ y → r * dist x y ≤ dist (t x) (t y)

lemma isExpansiveWith_def {M : Type*} [PseudoMetricSpace M] (r : ℝ) (t : M → M) :
    IsExpansiveWith r t = (1 < r ∧ ∀ x y : M, x ≠ y → r * dist x y ≤ dist (t x) (t y)) := rfl
@[simp, grind =] lemma isExpansiveWith_iff {M : Type*} [PseudoMetricSpace M] {r : ℝ} {t : M → M} :
    IsExpansiveWith r t ↔ 1 < r ∧ ∀ x y : M, x ≠ y → r * dist x y ≤ dist (t x) (t y) := Iff.rfl
lemma IsExpansiveWith.one_lt {M : Type*} [PseudoMetricSpace M] {r : ℝ} {t : M → M}
    (h : IsExpansiveWith r t) : 1 < r := h.1
lemma IsExpansiveWith.pos {M : Type*} [PseudoMetricSpace M] {r : ℝ} {t : M → M}
    (h : IsExpansiveWith r t) : 0 < r := zero_lt_one.trans h.1
lemma IsExpansiveWith.mul_dist_le {M : Type*} [PseudoMetricSpace M] {r : ℝ} {t : M → M}
    (h : IsExpansiveWith r t) {x y : M} (hxy : x ≠ y) : r * dist x y ≤ dist (t x) (t y) :=
  h.2 x y hxy
lemma IsExpansiveWith.mul_dist_le_all {M : Type*} [PseudoMetricSpace M] {r : ℝ} {t : M → M}
    (h : IsExpansiveWith r t) (x y : M) : r * dist x y ≤ dist (t x) (t y) := by
  rcases eq_or_ne x y with rfl | hxy; · simp
  exact h.mul_dist_le hxy

/-- A self-map $t : M \to M$ on a pseudometric space is expansive if it is expansive with some
factor $r > 1$. -/
def IsExpansive {M : Type*} [PseudoMetricSpace M] (t : M → M) : Prop := ∃ r : ℝ, IsExpansiveWith r t

lemma isExpansive_def {M : Type*} [PseudoMetricSpace M] (t : M → M) :
    IsExpansive t = ∃ r : ℝ, IsExpansiveWith r t := rfl
@[simp, grind =] lemma isExpansive_iff {M : Type*} [PseudoMetricSpace M] {t : M → M} :
    IsExpansive t ↔ ∃ r : ℝ, IsExpansiveWith r t := Iff.rfl
lemma IsExpansiveWith.isExpansive {M : Type*} [PseudoMetricSpace M] {r : ℝ} {t : M → M}
    (h : IsExpansiveWith r t) : IsExpansive t := ⟨r, h⟩

/-- Every map satisfying `IsExpansiveWith r t` on a metric space $M$ is injective. -/
theorem IsExpansiveWith.injective {M : Type*} [MetricSpace M] {r : ℝ} {t : M → M}
    (h : IsExpansiveWith r t) : Function.Injective t := by
  intro x y htxy; by_contra hxy
  have hpos : 0 < r * dist x y := mul_pos h.pos (dist_pos.mpr hxy)
  have hle : r * dist x y ≤ 0 := by simpa only [htxy, dist_self] using h.mul_dist_le hxy
  exact hpos.not_ge hle

/-- Every expansive map on a metric space $M$ is injective. -/
theorem IsExpansive.injective {M : Type*} [MetricSpace M] {t : M → M} (h : IsExpansive t) :
    Function.Injective t := let ⟨_, hr⟩ := h; hr.injective

/-- Every map satisfying `IsExpansiveWith r t` on a metric space $M$ has at most one fixed point. -/
theorem IsExpansiveWith.subsingleton_fixedPoints {M : Type*} [MetricSpace M] {r : ℝ} {t : M → M}
    (h : IsExpansiveWith r t) : (Function.fixedPoints t).Subsingleton := by
  intro x hx y hy; by_contra hxy
  have hlt : dist x y < r * dist x y := lt_mul_of_one_lt_left (dist_pos.mpr hxy) h.one_lt
  have hle : r * dist x y ≤ dist x y :=
    calc r * dist x y ≤ dist (t x) (t y) := h.mul_dist_le hxy
      _ = dist x y := by rw [(Function.mem_fixedPoints.mp hx).eq,
          (Function.mem_fixedPoints.mp hy).eq]
  exact hlt.not_ge hle

/-- Every expansive map on a metric space $M$ has at most one fixed point. -/
theorem IsExpansive.subsingleton_fixedPoints {M : Type*} [MetricSpace M] {t : M → M}
    (h : IsExpansive t) : (Function.fixedPoints t).Subsingleton :=
  let ⟨_, hr⟩ := h; hr.subsingleton_fixedPoints

/-- Composition of expansive maps with factors $r_1, r_2 > 1$ on a metric space is expansive with
factor $r_1 r_2 > 1$. -/
theorem IsExpansiveWith.comp {M : Type*} [MetricSpace M] {r₁ r₂ : ℝ} {t₁ t₂ : M → M}
    (h₁ : IsExpansiveWith r₁ t₁) (h₂ : IsExpansiveWith r₂ t₂) :
    IsExpansiveWith (r₁ * r₂) (t₁ ∘ t₂) := by
  refine ⟨by nlinarith [h₁.one_lt, h₂.one_lt], fun x y hxy ↦ ?_⟩
  rw [Function.comp_apply, Function.comp_apply, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h₂.mul_dist_le hxy) h₁.pos.le).trans
    (h₁.mul_dist_le (h₂.injective.ne hxy))

/-- Composition of two expansive maps on a metric space is expansive. -/
theorem IsExpansive.comp {M : Type*} [MetricSpace M] {t₁ t₂ : M → M}
    (h₁ : IsExpansive t₁) (h₂ : IsExpansive t₂) : IsExpansive (t₁ ∘ t₂) := by
  rcases h₁ with ⟨r₁, hr₁⟩; rcases h₂ with ⟨r₂, hr₂⟩; exact (hr₁.comp hr₂).isExpansive

/-- Every nonempty finite word composition of expansive maps on a metric space is expansive. -/
theorem isExpansive_wordMap {ι M : Type*} [MetricSpace M] {T : ι → M → M}
    (hexp : ∀ i : ι, IsExpansive (T i)) {w : Dynamics.Word ι} (hw : w ≠ []) :
    IsExpansive (Dynamics.wordMap T w) := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons i u ih =>
    cases u with
    | nil => simpa only [Dynamics.wordMap_singleton] using hexp i
    | cons j v => rw [Dynamics.wordMap_cons]; exact (hexp i).comp (ih (List.cons_ne_nil j v))

/-- A family $T : \mathrm{Fin}\,m \to M \to M$ on a pseudometric space $M$ is a reverse iterated
function system (r.i.f.s.) if $m > 1$ and each map $T_i$ is expansive. -/
def IsReverseIFS {M : Type*} [PseudoMetricSpace M] {m : ℕ} (T : Fin m → M → M) : Prop :=
  1 < m ∧ ∀ i : Fin m, IsExpansive (T i)

lemma isReverseIFS_def {M : Type*} [PseudoMetricSpace M] {m : ℕ} (T : Fin m → M → M) :
    IsReverseIFS T = (1 < m ∧ ∀ i : Fin m, IsExpansive (T i)) := rfl
@[simp, grind =] lemma isReverseIFS_iff {M : Type*} [PseudoMetricSpace M] {m : ℕ}
    {T : Fin m → M → M} : IsReverseIFS T ↔ 1 < m ∧ ∀ i : Fin m, IsExpansive (T i) := Iff.rfl
lemma IsReverseIFS.one_lt {M : Type*} [PseudoMetricSpace M] {m : ℕ} {T : Fin m → M → M}
    (h : IsReverseIFS T) : 1 < m := h.1
lemma IsReverseIFS.isExpansive {M : Type*} [PseudoMetricSpace M] {m : ℕ} {T : Fin m → M → M}
    (h : IsReverseIFS T) (i : Fin m) : IsExpansive (T i) := h.2 i

/-- Every nonempty composite word map of a reverse IFS on a metric space has at most one fixed
point. -/
theorem IsReverseIFS.subsingleton_fixedPoints_wordMap {M : Type*} [MetricSpace M] {m : ℕ}
    {T : Fin m → M → M} (h : IsReverseIFS T) {w : Dynamics.Word (Fin m)} (hw : w ≠ []) :
    (Function.fixedPoints (Dynamics.wordMap T w)).Subsingleton :=
  (isExpansive_wordMap h.isExpansive hw).subsingleton_fixedPoints

end ExpansiveAndReverseIFS

end Papers.arxiv_2302_10372
