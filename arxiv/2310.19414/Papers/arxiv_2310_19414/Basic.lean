module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "Semigroups
   of transformations whose characters belong to a given semigroup", arXiv:2310.19414,
   https://arxiv.org/abs/2310.19414. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.EquivalenceTransformation
public import PaperLib.GroupTheory.Semigroup.Regular
public import PaperLib.GroupTheory.Semigroup.TransformationGreen

/-!
# Partition-Preserving Transformation Semigroups with Constrained Characters

Foundational theory for the semigroup $T_{\mathbb{S}(I)}(X, \mathcal{P})$ of transformations on a
type $X$ preserving an indexed partition $\mathcal{P} = \{P_i \mid i \in I\}$ whose induced
character $\chi^{(f)} : I \to I$ belongs to a given subsemigroup (or submonoid) $\mathbb{S}(I)$ of
$(\mathrm{End}(I))^{\mathrm{op}}$ (with diagram-order composition).

## Main declarations

- `nonempty_of_indexedPartition`, `block_mem_classes`,
  `Papers.arxiv_2310_19414.mem_equivPreserving_setoid_iff`,
  `Papers.arxiv_2310_19414.mem_equivPreserving_setoid_iff_rel`:
  partition setup and characterizations of $T(X, \mathcal{P})$.
- `Papers.arxiv_2310_19414.partitionChar`, `Papers.arxiv_2310_19414.partitionChar_eq_iff`,
  `Papers.arxiv_2310_19414.image_subset_of_partitionChar`,
  `Papers.arxiv_2310_19414.apply_mem_block_of_partitionChar`,
  `Papers.arxiv_2310_19414.partitionChar_one`, `Papers.arxiv_2310_19414.partitionChar_mul`,
  `Papers.arxiv_2310_19414.partitionCharHom`:
  character $\chi^{(f)}$ and its monoid homomorphism property.
- `Papers.arxiv_2310_19414.charSubsemigroup`, `Papers.arxiv_2310_19414.charSubsemigroup_top`,
  `Papers.arxiv_2310_19414.charSubsemigroupTopMulEquiv`,
  `Papers.arxiv_2310_19414.one_mem_charSubsemigroup_iff`,
  `charSubsemigroupEnd`, `charSubsemigroupEndMulEquiv`,
  `Papers.arxiv_2310_19414.charSubmonoid`, `Papers.arxiv_2310_19414.toSubsemigroup_charSubmonoid`,
  `Papers.arxiv_2310_19414.charSubmonoid_top`, `Papers.arxiv_2310_19414.charSubmonoidTopMulEquiv`,
  `Papers.arxiv_2310_19414.charHom`, `Papers.arxiv_2310_19414.charHom_surjective`,
  `Papers.arxiv_2310_19414.charMonoidHom`, `Papers.arxiv_2310_19414.charMonoidHom_surjective`:
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$ (inside $T(X, \mathcal{P})$, `(Function.End X)ᵐᵒᵖ`, and monoid
  form) and the character epimorphism onto $\mathbb{S}(I)$.
- `Papers.arxiv_2310_19414.IsTrivialPartition`,
  `Papers.arxiv_2310_19414.isTrivialPartition_iff_setoid_eq_bot_or_top`,
  `Papers.arxiv_2310_19414.equivPreserving_eq_top_of_isTrivialPartition`,
  `Papers.arxiv_2310_19414.equivPreservingMulEquivEndOpOfIsTrivialPartition`,
  `Papers.arxiv_2310_19414.not_isTrivialPartition_iff`,
  `Papers.arxiv_2310_19414.charHom_bijective_of_forall_subsingleton`,
  `Papers.arxiv_2310_19414.charSubsemigroupMulEquivOfSubsingleton`,
  `charSubsemigroup_eq_top_of_subsingleton`: trivial partitions and extreme cases.
- `Papers.arxiv_2310_19414.IsInducedBlockFamily`, `Papers.arxiv_2310_19414.inducedBlockMap`,
  `Papers.arxiv_2310_19414.mem_equivPreserving_iff_existsUnique_blockFamily`,
  `Papers.arxiv_2310_19414.existsUnique_blockFamily_of_mem_charSubsemigroup`,
  `Papers.arxiv_2310_19414.mem_charSubsemigroupEnd_iff_existsUnique_blockFamily_and_mem`,
  `Papers.arxiv_2310_19414.mem_charSubsemigroup_iff_existsUnique_blockFamily_and_mem`,
  `exists_mem_equivPreserving_existsUnique_blockFamily_not_mem_charSubsemigroup`:
  block mappings, unique block-family characterizations, and counterexample.
- `Papers.arxiv_2310_19414.image_block_eq_of_isUnit_equivPreserving`,
  `Papers.arxiv_2310_19414.image_block_mem_classes_of_isUnit_equivPreserving`,
  `Papers.arxiv_2310_19414.isUnit_equivPreserving_iff_forall_bijective_blockMap_and_bijective_char`,
  `Papers.arxiv_2310_19414.isUnit_charSubmonoid_iff`,
  `Papers.arxiv_2310_19414.exists_unitEquiv_charSubmonoid_of_bijective`,
  `exists_isUnit_equivPreserving_not_isUnit_charSubmonoid`: unit characterizations,
  unit constructor, and infinite-set unit-group counterexample.

## Source correspondence

- `main.tex`:
  - Sections 1–2: `mem_equivPreserving_setoid_iff`, `mem_equivPreserving_setoid_iff_rel`,
    `partitionChar`, `charSubsemigroup`, `charSubsemigroupEnd`, `charSubmonoid`,
    `IsTrivialPartition`, `charHom_bijective_of_forall_subsingleton`,
    `charSubsemigroup_eq_top_of_subsingleton`
  - Lemma `\label{rak-lemma-2.3}`: `partitionChar_mul`
  - Proposition `\label{epimorphism}`: `charHom`, `charHom_surjective`, `charMonoidHom`,
    `charMonoidHom_surjective`
  - Lemma `\label{block-lemma}`: `mem_equivPreserving_iff_existsUnique_blockFamily`,
    `existsUnique_blockFamily_of_mem_charSubsemigroup`,
    `mem_charSubsemigroupEnd_iff_existsUnique_blockFamily_and_mem`,
    `mem_charSubsemigroup_iff_existsUnique_blockFamily_and_mem`
  - Lemma `\label{lem-bij-image-block}`: `image_block_eq_of_isUnit_equivPreserving`,
    `image_block_mem_classes_of_isUnit_equivPreserving`
  - Lemma `\label{tm-char-of-ele-of-S(X, P)}`:
    `isUnit_equivPreserving_iff_forall_bijective_blockMap_and_bijective_char`
  - Section 4 unit group: `isUnit_charSubmonoid_iff`, `exists_unitEquiv_charSubmonoid_of_bijective`
-/

@[expose] public section

namespace Papers.arxiv_2310_19414

open Semigroup

section PartitionSetup

variable {X I : Type*} {P : I → Set X}

/-- A nonempty type equipped with an indexed partition has a nonempty index type. -/
theorem nonempty_of_indexedPartition [Nonempty X] (hs : IndexedPartition P) : Nonempty I :=
  Nonempty.map hs.index inferInstance

/-- Every block `P i` of an indexed partition `hs` belongs to `hs.setoid.classes`. -/
theorem block_mem_classes (hs : IndexedPartition P) (i : I) : P i ∈ hs.setoid.classes := by
  have heq : {x : X | hs.setoid x (hs.some i)} = P i := by
    ext x; change hs.index x = hs.index (hs.some i) ↔ x ∈ P i
    rw [hs.index_some, hs.mem_iff_index_eq]
  exact heq ▸ hs.setoid.mem_classes (hs.some i)

/-- Membership in $T(X, \mathcal{P})$ via block preservation: for every $i \in I$ there exists
$j \in I$ with $f(P_i) \subseteq P_j$. -/
theorem mem_equivPreserving_setoid_iff (hs : IndexedPartition P) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ equivPreserving hs.setoid ↔ ∀ i : I, ∃ j : I, f.unop '' P i ⊆ P j := by
  rw [mem_equivPreserving_iff]
  refine ⟨fun hf i ↦ ⟨hs.index (f.unop (hs.some i)), ?_⟩, fun hf x y hxy ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hs.mem_iff_index_eq.mpr (hf ((hs.mem_iff_index_eq.mp hx).trans (hs.index_some i).symm))
  · obtain ⟨j, hj⟩ := hf (hs.index x)
    exact (hs.mem_iff_index_eq.mp (hj ⟨x, hs.mem_index x, rfl⟩)).trans
      (hs.mem_iff_index_eq.mp (hj ⟨y, hs.mem_iff_index_eq.mpr hxy.symm, rfl⟩)).symm

/-- Membership in $T(X, \mathcal{P})$ via preservation of the equivalence relation `hs.setoid`. -/
theorem mem_equivPreserving_setoid_iff_rel (hs : IndexedPartition P) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ equivPreserving hs.setoid ↔
      ∀ ⦃x y : X⦄, hs.setoid x y → hs.setoid (f.unop x) (f.unop y) :=
  mem_equivPreserving_iff

end PartitionSetup

section PartitionChar

variable {X I : Type*} {P : I → Set X}

/-- The character $\chi^{(f)} \in (\mathrm{End}(I))^{\mathrm{op}}$ of a partition-preserving
transformation $f \in T(X, \mathcal{P})$, sending each index $i \in I$ to the unique $j \in I$ such
that $f(P_i) \subseteq P_j$. -/
def partitionChar (hs : IndexedPartition P) (f : equivPreserving hs.setoid) :
    (Function.End I)ᵐᵒᵖ :=
  MulOpposite.op fun i ↦ hs.index (equivPreservingFun f (hs.some i))

/-- Definitional unfolding of `Semigroup.partitionChar`. -/
lemma partitionChar_def (hs : IndexedPartition P) (f : equivPreserving hs.setoid) :
    partitionChar hs f =
      MulOpposite.op fun i ↦ hs.index (equivPreservingFun f (hs.some i)) := rfl

/-- Pointwise evaluation of `Semigroup.partitionChar`. -/
@[simp, grind =] theorem partitionChar_apply (hs : IndexedPartition P)
    (f : equivPreserving hs.setoid) (i : I) :
    (partitionChar hs f).unop i = hs.index (equivPreservingFun f (hs.some i)) := rfl

/-- Block-inclusion characterization of `Semigroup.partitionChar`: $\chi^{(f)}(i) = j$ iff
$f(P_i) \subseteq P_j$. -/
theorem partitionChar_eq_iff (hs : IndexedPartition P) {f : equivPreserving hs.setoid}
    {i j : I} :
    (partitionChar hs f).unop i = j ↔ equivPreservingFun f '' P i ⊆ P j := by
  refine ⟨fun h _ ⟨x, hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hrel : hs.setoid x (hs.some i) :=
      (hs.mem_iff_index_eq.mp hx).trans (hs.index_some i).symm
    exact hy ▸ hs.mem_iff_index_eq.mpr
      ((equivPreservingFun_rel f hrel).trans (by simpa only [partitionChar_apply] using h))
  · exact hs.mem_iff_index_eq.mp (h ⟨hs.some i, hs.some_mem i, rfl⟩)

/-- For every $f \in T(X, \mathcal{P})$ and $i \in I$, $f(P_i) \subseteq P_{\chi^{(f)}(i)}$. -/
theorem image_subset_of_partitionChar (hs : IndexedPartition P) (f : equivPreserving hs.setoid)
    (i : I) : equivPreservingFun f '' P i ⊆ P ((partitionChar hs f).unop i) :=
  (partitionChar_eq_iff hs).mp rfl

/-- If $x \in P_i$ and $f \in T(X, \mathcal{P})$, then $f(x) \in P_{\chi^{(f)}(i)}$. -/
theorem apply_mem_block_of_partitionChar (hs : IndexedPartition P) (f : equivPreserving hs.setoid)
    {i : I} {x : X} (hx : x ∈ P i) :
    equivPreservingFun f x ∈ P ((partitionChar hs f).unop i) :=
  image_subset_of_partitionChar hs f i ⟨x, hx, rfl⟩

/-- The character of the identity transformation is the identity on $I$. -/
@[simp, grind =] theorem partitionChar_one (hs : IndexedPartition P) : partitionChar hs 1 = 1 :=
  MulOpposite.unop_injective (funext fun i ↦ by
    simp only [partitionChar_apply, equivPreservingFun_one, hs.index_some]; rfl)

/-- The character map $\chi$ preserves diagram-order multiplication:
$\chi^{(fg)} = \chi^{(f)} \chi^{(g)}$. -/
@[simp, grind =] theorem partitionChar_mul (hs : IndexedPartition P)
    (f g : equivPreserving hs.setoid) :
    partitionChar hs (f * g) = partitionChar hs f * partitionChar hs g :=
  MulOpposite.unop_injective (funext fun i ↦ by
    simp only [partitionChar_apply, equivPreservingFun_mul, MulOpposite.unop_mul]
    exact equivPreservingFun_rel g (hs.some_index _).symm)

/-- The character map $\chi : T(X, \mathcal{P}) \to (\mathrm{End}(I))^{\mathrm{op}}$ as a
monoid homomorphism. -/
def partitionCharHom (hs : IndexedPartition P) :
    equivPreserving hs.setoid →* (Function.End I)ᵐᵒᵖ where
  toFun := partitionChar hs
  map_one' := partitionChar_one hs
  map_mul' := partitionChar_mul hs

/-- Evaluation of `Semigroup.partitionCharHom`. -/
@[simp, grind =] theorem partitionCharHom_apply (hs : IndexedPartition P)
    (f : equivPreserving hs.setoid) : partitionCharHom hs f = partitionChar hs f := rfl

end PartitionChar

section CharSubsemigroup

variable {X I : Type*} {P : I → Set X}

/-- The subsemigroup $T_{\mathbb{S}(I)}(X, \mathcal{P}) = \{f \in T(X, \mathcal{P}) \mid
\chi^{(f)} \in \mathbb{S}(I)\}$ associated with a subsemigroup $\mathbb{S}(I) \le
(\mathrm{End}(I))^{\mathrm{op}}$. -/
def charSubsemigroup (hs : IndexedPartition P) (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    Subsemigroup (equivPreserving hs.setoid) where
  carrier := {f | partitionChar hs f ∈ S}
  mul_mem' hf hg := by rw [Set.mem_ofPred_eq, partitionChar_mul]; exact S.mul_mem hf hg

/-- Definitional unfolding of `Semigroup.charSubsemigroup`. -/
lemma charSubsemigroup_def (hs : IndexedPartition P) (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    (charSubsemigroup hs S : Set (equivPreserving hs.setoid)) = {f | partitionChar hs f ∈ S} := rfl

/-- Membership characterization for `Semigroup.charSubsemigroup`. -/
@[simp, grind =] theorem mem_charSubsemigroup_iff {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f : equivPreserving hs.setoid} :
    f ∈ charSubsemigroup hs S ↔ partitionChar hs f ∈ S := Iff.rfl

/-- When $\mathbb{S}(I) = \top$, $T_{\top}(X, \mathcal{P})$ equals $T(X, \mathcal{P})$. -/
@[simp, grind =] theorem charSubsemigroup_top (hs : IndexedPartition P) :
    charSubsemigroup hs ⊤ = ⊤ := by
  ext f; simp only [mem_charSubsemigroup_iff, Subsemigroup.mem_top]

/-- Multiplicative equivalence $T_{\top}(X, \mathcal{P}) \simeq^* T(X, \mathcal{P})$. -/
def charSubsemigroupTopMulEquiv (hs : IndexedPartition P) :
    charSubsemigroup hs ⊤ ≃* equivPreserving hs.setoid where
  toFun f := f.1
  invFun f := ⟨f, by simp only [mem_charSubsemigroup_iff, Subsemigroup.mem_top]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem charSubsemigroupTopMulEquiv_apply (hs : IndexedPartition P)
    (f : charSubsemigroup hs ⊤) : charSubsemigroupTopMulEquiv hs f = f.1 := rfl

@[simp, grind =] theorem charSubsemigroupTopMulEquiv_symm_apply
    (hs : IndexedPartition P) (f : equivPreserving hs.setoid) :
    ((charSubsemigroupTopMulEquiv hs).symm f : equivPreserving hs.setoid) = f := rfl

/-- The identity $\mathrm{id}_X$ belongs to $T_{\mathbb{S}(I)}(X, \mathcal{P})$ iff
$\mathrm{id}_I \in \mathbb{S}(I)$. -/
theorem one_mem_charSubsemigroup_iff (hs : IndexedPartition P)
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} :
    (1 : equivPreserving hs.setoid) ∈ charSubsemigroup hs S ↔ (1 : (Function.End I)ᵐᵒᵖ) ∈ S := by
  rw [mem_charSubsemigroup_iff, partitionChar_one]

/-- The semigroup $T_{\mathbb{S}(I)}(X, \mathcal{P})$ realized directly as a subsemigroup of
$(\mathrm{End}(X))^{\mathrm{op}}$. -/
def charSubsemigroupEnd (hs : IndexedPartition P) (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    Subsemigroup (Function.End X)ᵐᵒᵖ where
  carrier := {f | ∃ h : f ∈ equivPreserving hs.setoid, partitionChar hs ⟨f, h⟩ ∈ S}
  mul_mem' := by
    rintro f g ⟨hf, hfS⟩ ⟨hg, hgS⟩
    have hfg : f * g ∈ equivPreserving hs.setoid := (equivPreserving hs.setoid).mul_mem hf hg
    have hmul : (⟨f * g, hfg⟩ : equivPreserving hs.setoid) = ⟨f, hf⟩ * ⟨g, hg⟩ := rfl
    refine ⟨hfg, ?_⟩; rw [hmul, partitionChar_mul]; exact S.mul_mem hfS hgS

/-- Definitional unfolding of `Semigroup.charSubsemigroupEnd`. -/
lemma charSubsemigroupEnd_def (hs : IndexedPartition P) (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    (charSubsemigroupEnd hs S : Set (Function.End X)ᵐᵒᵖ) =
      {f | ∃ h : f ∈ equivPreserving hs.setoid, partitionChar hs ⟨f, h⟩ ∈ S} := rfl

/-- Membership characterization for `Semigroup.charSubsemigroupEnd`. -/
@[simp, grind =] theorem mem_charSubsemigroupEnd_iff {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ charSubsemigroupEnd hs S ↔
      ∃ h : f ∈ equivPreserving hs.setoid, partitionChar hs ⟨f, h⟩ ∈ S := Iff.rfl

/-- Multiplicative equivalence identifying `Semigroup.charSubsemigroupEnd` with
`Semigroup.charSubsemigroup`. -/
def charSubsemigroupEndMulEquiv (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    charSubsemigroupEnd hs S ≃* charSubsemigroup hs S where
  toFun f := ⟨⟨f.1, f.2.1⟩, f.2.2⟩
  invFun f := ⟨f.1.1, f.1.2, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem charSubsemigroupEndMulEquiv_apply (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) (f : charSubsemigroupEnd hs S) :
    ((charSubsemigroupEndMulEquiv hs S f : charSubsemigroup hs S) :
      equivPreserving hs.setoid).1 = f.1 := rfl

@[simp, grind =] theorem charSubsemigroupEndMulEquiv_symm_apply (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) (f : charSubsemigroup hs S) :
    ((charSubsemigroupEndMulEquiv hs S).symm f : (Function.End X)ᵐᵒᵖ) = f.1.1 := rfl

/-- The submonoid $T_{\mathbb{S}(I)}(X, \mathcal{P})$ associated with a submonoid
$\mathbb{S}(I) \le (\mathrm{End}(I))^{\mathrm{op}}$. -/
def charSubmonoid (hs : IndexedPartition P) (S : Submonoid (Function.End I)ᵐᵒᵖ) :
    Submonoid (equivPreserving hs.setoid) where
  carrier := {f | partitionChar hs f ∈ S}
  one_mem' := by rw [Set.mem_ofPred_eq, partitionChar_one]; exact S.one_mem
  mul_mem' hf hg := by rw [Set.mem_ofPred_eq, partitionChar_mul]; exact S.mul_mem hf hg

/-- Definitional unfolding of `Semigroup.charSubmonoid`. -/
lemma charSubmonoid_def (hs : IndexedPartition P) (S : Submonoid (Function.End I)ᵐᵒᵖ) :
    (charSubmonoid hs S : Set (equivPreserving hs.setoid)) = {f | partitionChar hs f ∈ S} := rfl

/-- Membership characterization for `Semigroup.charSubmonoid`. -/
@[simp, grind =] theorem mem_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f : equivPreserving hs.setoid} :
    f ∈ charSubmonoid hs S ↔ partitionChar hs f ∈ S := Iff.rfl

/-- The underlying subsemigroup of `Semigroup.charSubmonoid` agrees with
`Semigroup.charSubsemigroup`. -/
theorem toSubsemigroup_charSubmonoid (hs : IndexedPartition P)
    (S : Submonoid (Function.End I)ᵐᵒᵖ) :
    (charSubmonoid hs S).toSubsemigroup = charSubsemigroup hs S.toSubsemigroup := rfl

/-- When $\mathbb{S}(I) = \top$, the monoid $T_{\top}(X, \mathcal{P})$ equals $\top$. -/
@[simp, grind =] theorem charSubmonoid_top (hs : IndexedPartition P) :
    charSubmonoid hs ⊤ = ⊤ := by
  ext f; simp only [mem_charSubmonoid_iff, Submonoid.mem_top]

/-- Multiplicative equivalence $T_{\top}(X, \mathcal{P}) \simeq^* T(X, \mathcal{P})$ for
the monoid variant. -/
def charSubmonoidTopMulEquiv (hs : IndexedPartition P) :
    charSubmonoid hs ⊤ ≃* equivPreserving hs.setoid where
  toFun f := f.1
  invFun f := ⟨f, by simp only [mem_charSubmonoid_iff, Submonoid.mem_top]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem charSubmonoidTopMulEquiv_apply (hs : IndexedPartition P)
    (f : charSubmonoid hs ⊤) : charSubmonoidTopMulEquiv hs f = f.1 := rfl

@[simp, grind =] theorem charSubmonoidTopMulEquiv_symm_apply
    (hs : IndexedPartition P) (f : equivPreserving hs.setoid) :
    ((charSubmonoidTopMulEquiv hs).symm f : equivPreserving hs.setoid) = f := rfl

/-- The semigroup homomorphism $T_{\mathbb{S}(I)}(X, \mathcal{P}) \to \mathbb{S}(I)$ sending
$f$ to $\chi^{(f)}$. -/
def charHom (hs : IndexedPartition P) (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    charSubsemigroup hs S →ₙ* S where
  toFun f := ⟨partitionChar hs f.1, f.2⟩
  map_mul' f g := Subtype.ext (partitionChar_mul hs f.1 g.1)

/-- Underlying transformation of `Semigroup.charHom`. -/
@[simp, grind =] theorem coe_charHom_apply (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) (f : charSubsemigroup hs S) :
    ((charHom hs S f : S) : (Function.End I)ᵐᵒᵖ) = partitionChar hs f.1 := rfl

private lemma exists_preimage_partitionChar (hs : IndexedPartition P)
    (α : (Function.End I)ᵐᵒᵖ) :
    ∃ f : equivPreserving hs.setoid, partitionChar hs f = α := by
  let h : X → X := fun x ↦ hs.some (α.unop (hs.index x))
  have hrel : ∀ ⦃x y : X⦄, hs.setoid x y → hs.setoid (h x) (h y) := fun x y hxy ↦ by
    change hs.index (h x) = hs.index (h y)
    simp only [h, hs.index_some]; exact congrArg α.unop hxy
  refine ⟨mkEquivPreserving hs.setoid h hrel, MulOpposite.unop_injective (funext fun i ↦ ?_)⟩
  simp only [partitionChar_apply, equivPreservingFun_mkEquivPreserving, h, hs.index_some]

/-- The character homomorphism `Semigroup.charHom` is surjective onto $\mathbb{S}(I)$. -/
theorem charHom_surjective (hs : IndexedPartition P) (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    Function.Surjective (charHom hs S) := fun α ↦
  let ⟨f, hf⟩ := exists_preimage_partitionChar hs α.1
  ⟨⟨f, mem_charSubsemigroup_iff.mpr (hf.symm ▸ α.2)⟩, Subtype.ext hf⟩

/-- The monoid homomorphism $T_{\mathbb{S}(I)}(X, \mathcal{P}) \to \mathbb{S}(I)$ sending
$f$ to $\chi^{(f)}$ when $\mathbb{S}(I)$ is a submonoid. -/
def charMonoidHom (hs : IndexedPartition P) (S : Submonoid (Function.End I)ᵐᵒᵖ) :
    charSubmonoid hs S →* S where
  toFun f := ⟨partitionChar hs f.1, f.2⟩
  map_one' := Subtype.ext (partitionChar_one hs)
  map_mul' f g := Subtype.ext (partitionChar_mul hs f.1 g.1)

/-- Underlying transformation of `Semigroup.charMonoidHom`. -/
@[simp, grind =] theorem coe_charMonoidHom_apply (hs : IndexedPartition P)
    (S : Submonoid (Function.End I)ᵐᵒᵖ) (f : charSubmonoid hs S) :
    ((charMonoidHom hs S f : S) : (Function.End I)ᵐᵒᵖ) = partitionChar hs f.1 := rfl

/-- The character monoid homomorphism `Semigroup.charMonoidHom` is surjective onto
$\mathbb{S}(I)$. -/
theorem charMonoidHom_surjective (hs : IndexedPartition P) (S : Submonoid (Function.End I)ᵐᵒᵖ) :
    Function.Surjective (charMonoidHom hs S) := fun α ↦
  let ⟨f, hf⟩ := exists_preimage_partitionChar hs α.1
  ⟨⟨f, mem_charSubmonoid_iff.mpr (hf.symm ▸ α.2)⟩, Subtype.ext hf⟩

end CharSubsemigroup

section TrivialPartitions

variable {X I : Type*} {P : I → Set X}

/-- A partition is *trivial* if every block is a subsingleton (discrete) or the index set is a
subsingleton (single block). -/
def IsTrivialPartition (_hs : IndexedPartition P) : Prop :=
  (∀ i : I, (P i).Subsingleton) ∨ Subsingleton I

/-- Definitional unfolding of `Semigroup.IsTrivialPartition`. -/
lemma isTrivialPartition_def (_hs : IndexedPartition P) :
    IsTrivialPartition _hs = ((∀ i : I, (P i).Subsingleton) ∨ Subsingleton I) := rfl

/-- Simp characterization of `Semigroup.IsTrivialPartition`. -/
@[simp, grind =] theorem isTrivialPartition_iff {hs : IndexedPartition P} :
    IsTrivialPartition hs ↔ (∀ i : I, (P i).Subsingleton) ∨ Subsingleton I := Iff.rfl

/-- A partition is trivial iff its induced equivalence relation `hs.setoid` equals $\bot$ or
$\top$. -/
theorem isTrivialPartition_iff_setoid_eq_bot_or_top {hs : IndexedPartition P} :
    IsTrivialPartition hs ↔ hs.setoid = ⊥ ∨ hs.setoid = ⊤ := by
  rw [isTrivialPartition_iff]
  refine or_congr ⟨fun h ↦ Setoid.ext fun x y ↦ ?_, fun h i x hx y hy ↦ ?_⟩
    ⟨fun h ↦ Setoid.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩, fun h ↦ ⟨fun i j ↦ ?_⟩⟩
  · refine ⟨fun hxy ↦ h (hs.index x) (hs.mem_index x) (hs.mem_iff_index_eq.mpr hxy.symm),
      fun hxy ↦ hxy ▸ hs.setoid.refl x⟩
  · have hxy : hs.setoid x y := (hs.mem_iff_index_eq.mp hx).trans (hs.mem_iff_index_eq.mp hy).symm
    rw [h] at hxy; exact hxy
  · exact @Subsingleton.elim I h (hs.index x) (hs.index y)
  · have hrel : hs.setoid (hs.some i) (hs.some j) := h ▸ trivial
    change hs.index (hs.some i) = hs.index (hs.some j) at hrel
    simpa only [hs.index_some] using hrel

/-- When `hs` is trivial, every transformation on $X$ preserves `hs.setoid`. -/
theorem equivPreserving_eq_top_of_isTrivialPartition {hs : IndexedPartition P}
    (htriv : IsTrivialPartition hs) : equivPreserving hs.setoid = ⊤ := by
  ext f; simp only [Submonoid.mem_top, iff_true, mem_equivPreserving_iff]
  rcases isTrivialPartition_iff_setoid_eq_bot_or_top.mp htriv with hbot | htop
  · rw [hbot]; exact fun _ _ hxy ↦ congrArg f.unop hxy
  · rw [htop]; exact fun _ _ _ ↦ trivial

/-- Multiplicative equivalence $T(X, \mathcal{P}) \simeq^* (\mathrm{End}(X))^{\mathrm{op}}$
for a trivial partition. -/
def equivPreservingMulEquivEndOpOfIsTrivialPartition {hs : IndexedPartition P}
    (htriv : IsTrivialPartition hs) :
    equivPreserving hs.setoid ≃* (Function.End X)ᵐᵒᵖ where
  toFun f := f.1
  invFun f := ⟨f, (equivPreserving_eq_top_of_isTrivialPartition htriv).symm ▸ Submonoid.mem_top f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem equivPreservingMulEquivEndOpOfIsTrivialPartition_apply
    {hs : IndexedPartition P} (htriv : IsTrivialPartition hs) (f : equivPreserving hs.setoid) :
    equivPreservingMulEquivEndOpOfIsTrivialPartition htriv f = f.1 := rfl

@[simp, grind =] theorem equivPreservingMulEquivEndOpOfIsTrivialPartition_symm_apply
    {hs : IndexedPartition P} (htriv : IsTrivialPartition hs) (f : (Function.End X)ᵐᵒᵖ) :
    ((equivPreservingMulEquivEndOpOfIsTrivialPartition htriv).symm f : (Function.End X)ᵐᵒᵖ) = f :=
  rfl

/-- Characterization of non-trivial partitions: some block contains two distinct elements and the
index type is nontrivial. -/
theorem not_isTrivialPartition_iff {hs : IndexedPartition P} :
    ¬ IsTrivialPartition hs ↔ (∃ i : I, ∃ x ∈ P i, ∃ y ∈ P i, x ≠ y) ∧ Nontrivial I := by
  rw [isTrivialPartition_iff, not_or, not_forall]
  refine and_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, x, hx, y, hy, hne⟩ ↦ ⟨i, fun hsub ↦ ?_⟩⟩
    not_subsingleton_iff_nontrivial
  · by_contra h; push Not at h; exact hi h
  · exact hne (hsub hx hy)

/-- If every block of `hs` is a subsingleton, then `Semigroup.charHom hs S` is bijective. -/
theorem charHom_bijective_of_forall_subsingleton (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) (hsub : ∀ i : I, (P i).Subsingleton) :
    Function.Bijective (charHom hs S) := by
  refine ⟨fun f g hfg ↦ Subtype.ext (equivPreserving_ext fun x ↦ ?_), charHom_surjective hs S⟩
  have hchar : partitionChar hs f.1 = partitionChar hs g.1 := congrArg Subtype.val hfg
  have hgx := apply_mem_block_of_partitionChar hs g.1 (hs.mem_index x)
  rw [← hchar] at hgx
  exact hsub _ (apply_mem_block_of_partitionChar hs f.1 (hs.mem_index x)) hgx

/-- When every block is a subsingleton, $T_{\mathbb{S}(I)}(X, \mathcal{P}) \simeq^* \mathbb{S}(I)$.
-/
noncomputable def charSubsemigroupMulEquivOfSubsingleton (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) (hsub : ∀ i : I, (P i).Subsingleton) :
    charSubsemigroup hs S ≃* S :=
  MulEquiv.ofBijective (charHom hs S) (charHom_bijective_of_forall_subsingleton hs S hsub)

/-- When the index set is a subsingleton and $\mathrm{id}_I \in \mathbb{S}(I)$,
$T_{\mathbb{S}(I)}(X, \mathcal{P}) = \top$ in $T(X, \mathcal{P})$. -/
theorem charSubsemigroup_eq_top_of_subsingleton (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) [Subsingleton I]
    (h1 : (1 : (Function.End I)ᵐᵒᵖ) ∈ S) : charSubsemigroup hs S = ⊤ := by
  ext f; simp only [mem_charSubsemigroup_iff, Subsemigroup.mem_top, iff_true]
  exact (MulOpposite.unop_injective (funext fun _ ↦ Subsingleton.elim _ _) :
    partitionChar hs f = 1) ▸ h1

end TrivialPartitions

section BlockMappings

variable {X I : Type*} {P : I → Set X}

/-- Predicate stating that an indexed family `B : ∀ i : I, Σ j : I, P i → P j` of block mappings
is induced by the transformation `f : Function.End X`. -/
def IsInducedBlockFamily (_hs : IndexedPartition P) (f : Function.End X)
    (B : ∀ i : I, Σ j : I, P i → P j) : Prop :=
  ∀ (i : I) (x : P i), ((B i).2 x : X) = f x.1

/-- Definitional unfolding of `Semigroup.IsInducedBlockFamily`. -/
lemma isInducedBlockFamily_def (_hs : IndexedPartition P) (f : Function.End X)
    (B : ∀ i : I, Σ j : I, P i → P j) :
    IsInducedBlockFamily _hs f B = ∀ (i : I) (x : P i), ((B i).2 x : X) = f x.1 := rfl

/-- Simp characterization of `Semigroup.IsInducedBlockFamily`. -/
@[simp, grind =] theorem isInducedBlockFamily_iff {hs : IndexedPartition P} {f : Function.End X}
    {B : ∀ i : I, Σ j : I, P i → P j} :
    IsInducedBlockFamily hs f B ↔ ∀ (i : I) (x : P i), ((B i).2 x : X) = f x.1 := Iff.rfl

private lemma eq_of_isInducedBlockFamily {hs : IndexedPartition P} {f : Function.End X}
    {B₁ B₂ : ∀ i : I, Σ j : I, P i → P j}
    (h₁ : IsInducedBlockFamily hs f B₁) (h₂ : IsInducedBlockFamily hs f B₂) :
    B₁ = B₂ := by
  funext i; rcases b1 : B₁ i with ⟨j₁, φ₁⟩; rcases b2 : B₂ i with ⟨j₂, φ₂⟩
  have hmem₁ : f (hs.some i) ∈ P j₁ := by
    have hx := h₁ i ⟨hs.some i, hs.some_mem i⟩; rw [b1] at hx
    exact hx ▸ (φ₁ ⟨hs.some i, hs.some_mem i⟩).2
  have hmem₂ : f (hs.some i) ∈ P j₂ := by
    have hx := h₂ i ⟨hs.some i, hs.some_mem i⟩; rw [b2] at hx
    exact hx ▸ (φ₂ ⟨hs.some i, hs.some_mem i⟩).2
  have hj : j₁ = j₂ := hs.eq_of_mem hmem₁ hmem₂; subst hj
  refine Sigma.ext rfl (heq_of_eq (funext fun x ↦ Subtype.ext ?_))
  have hx₁ := h₁ i x; have hx₂ := h₂ i x; rw [b1] at hx₁; rw [b2] at hx₂
  exact hx₁.trans hx₂.symm

/-- The block mapping $f_{\upharpoonright P_i} : P_i \to P_{\chi^{(f)}(i)}$ induced by
$f \in T(X, \mathcal{P})$. -/
def inducedBlockMap (hs : IndexedPartition P) (f : equivPreserving hs.setoid) (i : I) :
    P i → P ((partitionChar hs f).unop i) :=
  fun x ↦ ⟨equivPreservingFun f x.1, apply_mem_block_of_partitionChar hs f x.2⟩

/-- Definitional unfolding of `Semigroup.inducedBlockMap`. -/
lemma inducedBlockMap_def (hs : IndexedPartition P) (f : equivPreserving hs.setoid) (i : I) :
    inducedBlockMap hs f i =
      fun x ↦ ⟨equivPreservingFun f x.1, apply_mem_block_of_partitionChar hs f x.2⟩ := rfl

/-- Coercion to $X$ of `Semigroup.inducedBlockMap`. -/
@[simp, grind =] theorem coe_inducedBlockMap (hs : IndexedPartition P)
    (f : equivPreserving hs.setoid) (i : I) (x : P i) :
    (inducedBlockMap hs f i x : X) = equivPreservingFun f x.1 := rfl

/-- Exact block-mapping characterization of $T(X, \mathcal{P})$:
$f \in (\mathrm{End}(X))^{\mathrm{op}}$ lies in $T(X, \mathcal{P})$ iff it induces a unique
indexed family of block mappings. -/
theorem mem_equivPreserving_iff_existsUnique_blockFamily (hs : IndexedPartition P)
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ equivPreserving hs.setoid ↔
      ∃! B : ∀ i : I, Σ j : I, P i → P j, IsInducedBlockFamily hs f.unop B := by
  refine ⟨fun hf ↦ ?_, fun ⟨B, hB, _⟩ ↦ ?_⟩
  · let f' : equivPreserving hs.setoid := ⟨f, hf⟩
    let B : ∀ i : I, Σ j : I, P i → P j :=
      fun i ↦ ⟨(partitionChar hs f').unop i, inducedBlockMap hs f' i⟩
    refine ⟨B, fun i x ↦ ?_, fun B' hB' ↦ eq_of_isInducedBlockFamily hB' fun i x ↦ ?_⟩
    · simp only [B, coe_inducedBlockMap, equivPreservingFun_def, f']
    · simp only [B, coe_inducedBlockMap, equivPreservingFun_def, f']
  · rw [mem_equivPreserving_setoid_iff]
    exact fun i ↦ ⟨(B i).1, by rintro _ ⟨x, hx, rfl⟩; exact (hB i ⟨x, hx⟩) ▸ ((B i).2 ⟨x, hx⟩).2⟩

/-- Forward block-mapping implication for $T_{\mathbb{S}(I)}(X, \mathcal{P})$: every element of
$T_{\mathbb{S}(I)}(X, \mathcal{P})$ induces a unique indexed family of block mappings. -/
theorem existsUnique_blockFamily_of_mem_charSubsemigroup {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f : (Function.End X)ᵐᵒᵖ}
    (hf : f ∈ charSubsemigroupEnd hs S) :
    ∃! B : ∀ i : I, Σ j : I, P i → P j, IsInducedBlockFamily hs f.unop B :=
  (mem_equivPreserving_iff_existsUnique_blockFamily hs).mp
    ((mem_charSubsemigroupEnd_iff.mp hf).1)

/-- Sharp repaired characterization of $T_{\mathbb{S}(I)}(X, \mathcal{P})$ via block mappings:
$f \in (\mathrm{End}(X))^{\mathrm{op}}$ lies in `charSubsemigroupEnd hs S` iff it induces a
unique indexed family of block mappings whose index map lies in $\mathbb{S}(I)$. -/
theorem mem_charSubsemigroupEnd_iff_existsUnique_blockFamily_and_mem (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ charSubsemigroupEnd hs S ↔
      ∃! B : ∀ i : I, Σ j : I, P i → P j,
        IsInducedBlockFamily hs f.unop B ∧ MulOpposite.op (fun i ↦ (B i).1) ∈ S := by
  refine ⟨fun hfS ↦ ?_, fun ⟨B, ⟨hB, hBS⟩, _⟩ ↦ ?_⟩
  · obtain ⟨hf, hfS'⟩ := mem_charSubsemigroupEnd_iff.mp hfS
    let f' : equivPreserving hs.setoid := ⟨f, hf⟩
    let B : ∀ i : I, Σ j : I, P i → P j :=
      fun i ↦ ⟨(partitionChar hs f').unop i, inducedBlockMap hs f' i⟩
    refine ⟨B, ⟨fun i x ↦ ?_, hfS'⟩, fun B' ⟨hB', _⟩ ↦ eq_of_isInducedBlockFamily hB' fun i x ↦ ?_⟩
    · simp only [B, coe_inducedBlockMap, equivPreservingFun_def, f']
    · simp only [B, coe_inducedBlockMap, equivPreservingFun_def, f']
  · have hf : f ∈ equivPreserving hs.setoid :=
      (mem_equivPreserving_iff_existsUnique_blockFamily hs).mpr
        ⟨B, hB, fun B' hB' ↦ eq_of_isInducedBlockFamily hB' hB⟩
    refine mem_charSubsemigroupEnd_iff.mpr ⟨hf, ?_⟩
    have hchar : partitionChar hs ⟨f, hf⟩ = MulOpposite.op (fun i ↦ (B i).1) :=
      MulOpposite.unop_injective (funext fun i ↦ by
        rw [partitionChar_apply]
        have hx : equivPreservingFun (⟨f, hf⟩ : equivPreserving hs.setoid) (hs.some i) =
            ((B i).2 ⟨hs.some i, hs.some_mem i⟩ : X) :=
          (equivPreservingFun_def _ _).trans (hB i ⟨hs.some i, hs.some_mem i⟩).symm
        exact hs.mem_iff_index_eq.mp (hx ▸ ((B i).2 ⟨hs.some i, hs.some_mem i⟩).2))
    exact hchar ▸ hBS

/-- Sharp repaired characterization of `charSubsemigroup` membership via block mappings. -/
theorem mem_charSubsemigroup_iff_existsUnique_blockFamily_and_mem (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) {f : (Function.End X)ᵐᵒᵖ} :
    (∃ h : f ∈ equivPreserving hs.setoid,
        (⟨f, h⟩ : equivPreserving hs.setoid) ∈ charSubsemigroup hs S) ↔
      ∃! B : ∀ i : I, Σ j : I, P i → P j,
        IsInducedBlockFamily hs f.unop B ∧ MulOpposite.op (fun i ↦ (B i).1) ∈ S :=
  (mem_charSubsemigroupEnd_iff (hs := hs)).symm.trans
    (mem_charSubsemigroupEnd_iff_existsUnique_blockFamily_and_mem hs S)

private def singletonPartition (X : Type*) : IndexedPartition (fun x : X ↦ ({x} : Set X)) where
  eq_of_mem h1 h2 := h1.symm.trans h2
  some := id
  some_mem _ := rfl
  index := id
  mem_index _ := rfl

/-- Counterexample refuting the unguarded converse of the block-mapping lemma for proper
subsemigroups $\mathbb{S}(I) \subsetneq T(I)$ on `Fin 2`. -/
theorem exists_mem_equivPreserving_existsUnique_blockFamily_not_mem_charSubsemigroup :
    ∃ (P : Fin 2 → Set (Fin 2)) (hs : IndexedPartition P)
      (S : Subsemigroup (Function.End (Fin 2))ᵐᵒᵖ) (f : (Function.End (Fin 2))ᵐᵒᵖ),
      (∃! B : ∀ i : Fin 2, Σ j : Fin 2, P i → P j, IsInducedBlockFamily hs f.unop B) ∧
        f ∉ charSubsemigroupEnd hs S := by
  let hs := singletonPartition (Fin 2)
  let S : Subsemigroup (Function.End (Fin 2))ᵐᵒᵖ :=
    (⊥ : Submonoid (Function.End (Fin 2))ᵐᵒᵖ).toSubsemigroup
  let f : (Function.End (Fin 2))ᵐᵒᵖ := MulOpposite.op (fun _ ↦ (0 : Fin 2))
  have hf : f ∈ equivPreserving hs.setoid :=
    (mem_equivPreserving_setoid_iff hs).mpr fun _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; rfl⟩
  refine ⟨_, hs, S, f, (mem_equivPreserving_iff_existsUnique_blockFamily hs).mp hf, fun hmem ↦ ?_⟩
  obtain ⟨h, hfS⟩ := mem_charSubsemigroupEnd_iff.mp hmem
  have h01 := congrArg (fun γ : (Function.End (Fin 2))ᵐᵒᵖ ↦ γ.unop 1)
    (Submonoid.mem_bot.mp hfS : partitionChar hs ⟨f, h⟩ = 1)
  change (0 : Fin 2) = 1 at h01; exact absurd h01 (by decide)

end BlockMappings

section Units

variable {X I : Type*} {P : I → Set X}

/-- If $f \in U(T(X, \mathcal{P}))$, then for every $i \in I$, $f(P_i) = P_{\chi^{(f)}(i)}$. -/
theorem image_block_eq_of_isUnit_equivPreserving (hs : IndexedPartition P)
    {f : equivPreserving hs.setoid} (hf : IsUnit f) (i : I) :
    equivPreservingFun f '' P i = P ((partitionChar hs f).unop i) := by
  refine subset_antisymm (image_subset_of_partitionChar hs f i) fun y hy ↦ ?_
  obtain ⟨hdouble, hbij⟩ := isUnit_equivPreserving_iff_double_and_bijective.mp hf
  obtain ⟨x, rfl⟩ := hbij.2 y
  refine ⟨x, hs.mem_iff_index_eq.mpr ?_, rfl⟩
  have hfx : hs.setoid (equivPreservingFun f x) (equivPreservingFun f (hs.some i)) :=
    (hs.mem_iff_index_eq.mp hy).trans (partitionChar_apply hs f i).symm
  exact ((mem_doubleEquivPreserving_iff.mp hdouble).mpr hfx).trans (hs.index_some i)

/-- If $f \in U(T(X, \mathcal{P}))$, then $f(P_i)$ is an equivalence class of `hs.setoid` for
every $i \in I$. -/
theorem image_block_mem_classes_of_isUnit_equivPreserving (hs : IndexedPartition P)
    {f : equivPreserving hs.setoid} (hf : IsUnit f) (i : I) :
    equivPreservingFun f '' P i ∈ hs.setoid.classes := by
  rw [image_block_eq_of_isUnit_equivPreserving hs hf i]; exact block_mem_classes hs _

/-- Characterization of units of $T(X, \mathcal{P})$: $f \in U(T(X, \mathcal{P}))$ iff every
induced block mapping $f_{\upharpoonright P_i}$ is bijective and the character $\chi^{(f)}$ is
bijective. -/
theorem isUnit_equivPreserving_iff_forall_bijective_blockMap_and_bijective_char
    (hs : IndexedPartition P) {f : equivPreserving hs.setoid} :
    IsUnit f ↔
      (∀ i : I, Function.Bijective (inducedBlockMap hs f i)) ∧
        Function.Bijective (partitionChar hs f).unop := by
  refine ⟨fun hf ↦ ⟨fun i ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩, ?_⟩, fun ⟨hblock, hchar⟩ ↦ ?_⟩
  · obtain ⟨_, hbij⟩ := isUnit_equivPreserving_iff_double_and_bijective.mp hf
    exact Subtype.ext (hbij.1 (congrArg Subtype.val hxy))
  · have hy : y.1 ∈ equivPreservingFun f '' P i :=
      (image_block_eq_of_isUnit_equivPreserving hs hf i).symm ▸ y.2
    obtain ⟨x, hx, hxy⟩ := hy; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · rw [← isUnit_endOp_iff_bijective, MulOpposite.op_unop]; exact hf.map (partitionCharHom hs)
  · rw [isUnit_equivPreserving_iff_double_and_bijective]
    have hidx : ∀ z : X,
        hs.index (equivPreservingFun f z) = (partitionChar hs f).unop (hs.index z) :=
      fun z ↦ hs.mem_iff_index_eq.mp (apply_mem_block_of_partitionChar hs f (hs.mem_index z))
    refine ⟨fun x y ↦ ⟨fun hxy ↦ equivPreservingFun_rel f hxy, fun hxy ↦ ?_⟩, fun x y hxy ↦ ?_,
        fun y ↦ ?_⟩
    · exact hchar.1 ((hidx x).symm.trans (hxy.trans (hidx y)))
    · have hi : hs.index x = hs.index y :=
        hchar.1 ((hidx x).symm.trans ((congrArg hs.index hxy).trans (hidx y)))
      exact congrArg Subtype.val ((hblock (hs.index x)).1 (Subtype.ext hxy :
        inducedBlockMap hs f (hs.index x) ⟨x, hs.mem_index x⟩ =
          inducedBlockMap hs f (hs.index x) ⟨y, hs.mem_iff_index_eq.mpr hi.symm⟩))
    · obtain ⟨i, hi⟩ := hchar.2 (hs.index y)
      obtain ⟨x, hx⟩ := (hblock i).2 ⟨y, hi ▸ hs.mem_index y⟩
      exact ⟨x.1, congrArg Subtype.val hx⟩

/-- Exact characterization of units in $T_{\mathbb{S}(I)}(X, \mathcal{P})$ when
$\mathbb{S}(I)$ is a submonoid: $f \in U(T_{\mathbb{S}(I)}(X, \mathcal{P}))$ iff $f$ is a unit
in $T(X, \mathcal{P})$ and $\chi^{(f)}$ is a unit in $\mathbb{S}(I)$. -/
theorem isUnit_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f : charSubmonoid hs S} :
    IsUnit f ↔ IsUnit f.1 ∧ IsUnit (charMonoidHom hs S f) := by
  refine ⟨fun hf ↦ ⟨hf.map (charSubmonoid hs S).subtype, hf.map (charMonoidHom hs S)⟩, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have hv_val : ((v : S) : (Function.End I)ᵐᵒᵖ) = partitionChar hs f.1 := by
    simpa only [coe_charMonoidHom_apply] using congrArg Subtype.val hv
  have hmul : partitionChar hs (↑u⁻¹ : equivPreserving hs.setoid) * partitionChar hs f.1 = 1 := by
    rw [← partitionChar_mul, ← hu, u.inv_mul, partitionChar_one]
  have hinv_char : partitionChar hs (↑u⁻¹ : equivPreserving hs.setoid) =
      ((↑v⁻¹ : S) : (Function.End I)ᵐᵒᵖ) := by
    have hone : ((v : S) : (Function.End I)ᵐᵒᵖ) * ((↑v⁻¹ : S) : (Function.End I)ᵐᵒᵖ) = 1 := by
      rw [← Submonoid.coe_mul, v.mul_inv, OneMemClass.coe_one]
    calc partitionChar hs (↑u⁻¹ : equivPreserving hs.setoid)
        = partitionChar hs (↑u⁻¹ : equivPreserving hs.setoid) *
            (((v : S) : (Function.End I)ᵐᵒᵖ) * ((↑v⁻¹ : S) : (Function.End I)ᵐᵒᵖ)) := by
          rw [hone, mul_one]
      _ = ((↑v⁻¹ : S) : (Function.End I)ᵐᵒᵖ) := by rw [← mul_assoc, hv_val, hmul, one_mul]
  have hmem : (↑u⁻¹ : equivPreserving hs.setoid) ∈ charSubmonoid hs S := by
    rw [mem_charSubmonoid_iff, hinv_char]; exact (↑v⁻¹ : S).2
  refine ⟨{ val := f, inv := ⟨↑u⁻¹, hmem⟩
            val_inv := Subtype.ext (by change f.1 * ↑u⁻¹ = 1; rw [← hu, u.mul_inv])
            inv_val := Subtype.ext (by change ↑u⁻¹ * f.1 = 1; rw [← hu, u.inv_mul]) }, rfl⟩

/-- Constructs a unit in $T_{\mathbb{S}(I)}(X, \mathcal{P})$ from $\alpha \in U(\mathbb{S}(I))$
and block equivalences $P_i \simeq P_{i\alpha}$, with character equal to $\alpha$. -/
theorem exists_unitEquiv_charSubmonoid_of_bijective (hs : IndexedPartition P)
    {S : Submonoid (Function.End I)ᵐᵒᵖ} (α : Sˣ)
    (e : ∀ i : I, P i ≃ P ((α.1 : (Function.End I)ᵐᵒᵖ).unop i)) :
    ∃ u : (charSubmonoid hs S)ˣ,
      (∀ (i : I) (x : P i),
        equivPreservingFun (u : charSubmonoid hs S).1 x.1 = (e i x : X)) ∧
        partitionChar hs (u : charSubmonoid hs S).1 = (α.1 : (Function.End I)ᵐᵒᵖ) := by
  let β : (Function.End I)ᵐᵒᵖ := (α.1 : (Function.End I)ᵐᵒᵖ)
  let g : X → X := fun x ↦ (e (hs.index x) ⟨x, hs.mem_index x⟩ : X)
  have hg_eval : ∀ (i : I) (x : P i), g x.1 = (e i x : X) := fun i x ↦ by
    have haux : ∀ (j : I) (hj : hs.index x.1 = j) (hx : x.1 ∈ P j),
        (e (hs.index x.1) ⟨x.1, hs.mem_index x.1⟩ : X) = (e j ⟨x.1, hx⟩ : X) := by
      rintro _ rfl _; rfl
    exact haux i (hs.mem_iff_index_eq.mp x.2) x.2
  have hg_mem : ∀ x : X, g x ∈ P (β.unop (hs.index x)) :=
    fun x ↦ (e (hs.index x) ⟨x, hs.mem_index x⟩).2
  have hg_rel : ∀ ⦃x y : X⦄, hs.setoid x y → hs.setoid (g x) (g y) := fun x y hxy ↦ by
    change hs.index (g x) = hs.index (g y)
    rw [hs.mem_iff_index_eq.mp (hg_mem x), hs.mem_iff_index_eq.mp (hg_mem y)]
    exact congrArg β.unop hxy
  let f : equivPreserving hs.setoid := mkEquivPreserving hs.setoid g hg_rel
  have hf_char : partitionChar hs f = β := MulOpposite.unop_injective (funext fun i ↦ by
    rw [partitionChar_apply, equivPreservingFun_mkEquivPreserving]
    simpa only [hs.index_some] using hs.mem_iff_index_eq.mp (hg_mem (hs.some i)))
  have hfS : f ∈ charSubmonoid hs S := by rw [mem_charSubmonoid_iff, hf_char]; exact α.1.2
  have hblock : ∀ i : I, Function.Bijective (inducedBlockMap hs f i) := fun i ↦ by
    have hf_unop : (partitionChar hs f).unop i = (α.1 : (Function.End I)ᵐᵒᵖ).unop i :=
      congrArg (fun γ : (Function.End I)ᵐᵒᵖ ↦ γ.unop i) hf_char
    let invFun : P ((partitionChar hs f).unop i) → P i := fun y ↦ (e i).symm ⟨y.1, hf_unop ▸ y.2⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨invFun, fun x ↦ ?_, fun y ↦ ?_⟩
    · have hx : (⟨(inducedBlockMap hs f i x : X), hf_unop ▸ (inducedBlockMap hs f i x).2⟩ :
          P ((α.1 : (Function.End I)ᵐᵒᵖ).unop i)) = e i x :=
        Subtype.ext ((coe_inducedBlockMap hs f i x).trans
          ((equivPreservingFun_mkEquivPreserving _ _ _).trans (hg_eval i x)))
      exact (congrArg (e i).symm hx).trans ((e i).symm_apply_apply x)
    · refine Subtype.ext ?_; change g (invFun y).1 = y.1; rw [hg_eval i (invFun y)]
      exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y.1, hf_unop ▸ y.2⟩)
  have hchar_bij : Function.Bijective (partitionChar hs f).unop := by
    rw [hf_char, ← isUnit_endOp_iff_bijective, MulOpposite.op_unop]; exact α.isUnit.map S.subtype
  have hf_unit : IsUnit f :=
    (isUnit_equivPreserving_iff_forall_bijective_blockMap_and_bijective_char hs).mpr
      ⟨hblock, hchar_bij⟩
  obtain ⟨u, hu⟩ := isUnit_charSubmonoid_iff.mpr
    ⟨hf_unit, (Subtype.ext hf_char : charMonoidHom hs S ⟨f, hfS⟩ = α.1) ▸ α.isUnit⟩
  have hu1 : (u : charSubmonoid hs S).1 = f := congrArg Subtype.val hu
  refine ⟨u, fun i x ↦ ?_, hu1 ▸ hf_char⟩
  rw [hu1, equivPreservingFun_mkEquivPreserving]; exact hg_eval i x

/-- Infinite-set counterexample showing $U(T_{\mathbb{S}(I)}(X, \mathcal{P})) \subsetneq
T_{\mathbb{S}(I)}(X, \mathcal{P}) \cap S(X, \mathcal{P})$ on $\mathbb{Z}$. -/
theorem exists_isUnit_equivPreserving_not_isUnit_charSubmonoid :
    ∃ (P : ℤ → Set ℤ) (hs : IndexedPartition P) (S : Submonoid (Function.End ℤ)ᵐᵒᵖ)
      (f : charSubmonoid hs S), IsUnit f.1 ∧ ¬ IsUnit f := by
  let hs := singletonPartition ℤ
  let S : Submonoid (Function.End ℤ)ᵐᵒᵖ :=
    { carrier := {α | ∃ k : ℕ, α.unop = fun n : ℤ ↦ n + (k : ℤ)}
      one_mem' := ⟨0, funext fun n ↦ by change id n = n + (0 : ℤ); simp⟩
      mul_mem' := by
        rintro a b ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩; refine ⟨k₁ + k₂, funext fun n ↦ ?_⟩
        change b.unop (a.unop n) = n + ↑(k₁ + k₂); rw [hk₁, hk₂]; dsimp only; omega }
  let shift : ℤ → ℤ := fun n ↦ n + 1
  let f₀ : equivPreserving hs.setoid :=
    mkEquivPreserving hs.setoid shift fun _ _ hxy ↦ congrArg shift hxy
  have hf₀ (z : ℤ) : equivPreservingFun f₀ z = z + 1 := equivPreservingFun_mkEquivPreserving _ _ _
  have hfS : f₀ ∈ charSubmonoid hs S := by
    rw [mem_charSubmonoid_iff]; refine ⟨1, funext fun n ↦ ?_⟩
    rw [partitionChar_apply, hf₀]; rfl
  let f : charSubmonoid hs S := ⟨f₀, hfS⟩
  refine ⟨_, hs, S, f, ?_, fun hunit ↦ ?_⟩
  · rw [isUnit_equivPreserving_iff_double_and_bijective]
    refine ⟨fun x y ↦ ?_, ⟨fun x y h ↦ ?_, fun y ↦ ⟨y - 1, ?_⟩⟩⟩
    · change hs.index x = hs.index y ↔
        hs.index (equivPreservingFun f₀ x) = hs.index (equivPreservingFun f₀ y)
      rw [hf₀, hf₀]; exact (add_left_inj 1).symm
    · change equivPreservingFun f₀ x = equivPreservingFun f₀ y at h
      rw [hf₀, hf₀] at h; exact (add_left_inj 1).mp h
    · change equivPreservingFun f₀ (y - 1) = y; rw [hf₀]; exact sub_add_cancel y 1
  · obtain ⟨_, v, hv⟩ := isUnit_charSubmonoid_iff.mp hunit
    obtain ⟨k, hk⟩ := (↑v⁻¹ : S).2
    have hmul : ((charMonoidHom hs S f : S) : (Function.End ℤ)ᵐᵒᵖ) *
        ((↑v⁻¹ : S) : (Function.End ℤ)ᵐᵒᵖ) = 1 := by
      rw [← hv, ← Submonoid.coe_mul, v.mul_inv, OneMemClass.coe_one]
    have h0 := congrArg (fun γ : (Function.End ℤ)ᵐᵒᵖ ↦ γ.unop 0) hmul
    have hleft : ((charMonoidHom hs S f : S) : (Function.End ℤ)ᵐᵒᵖ).unop 0 = 1 := rfl
    change (↑v⁻¹ : S).1.unop (((charMonoidHom hs S f : S) : (Function.End ℤ)ᵐᵒᵖ).unop 0) = 0 at h0
    rw [hleft, hk] at h0; dsimp only at h0; omega

end Units

end Papers.arxiv_2310_19414
