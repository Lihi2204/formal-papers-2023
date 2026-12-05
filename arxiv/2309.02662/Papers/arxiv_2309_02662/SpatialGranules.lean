module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liquan Zhao, Yiyu Yao, "Subsethood Measures
   of Spatial Granules", arXiv:2309.02662 (v1), https://arxiv.org/abs/2309.02662. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Relation
public import Mathlib.Order.Partition.Finpartition

/-!
# A Model of Spatial Granules (`Papers.arxiv_2309_02662.SpatialGranules`)

Formalizes Subsection II-A and Definition 2.3 of Zhao and Yao,
*Subsethood Measures of Spatial Granules* (`arXiv:2309.02662v1`):

- **Equivalence granules and partial equivalence relations** (`EquivGranule`, `IsPartialEquivRel`,
  `EquivGranule.rel`, `EquivGranule.ofPartialEquivRel`, `EquivGranule.equivPartialEquivRel`):
  partitions of subsets of a universe $X$ into nonempty pairwise-disjoint atomic granules and their
  one-to-one correspondence with equivalence relations on subsets of $X$, together with canonical
  equivalences to Mathlib's `Finpartition` and `Setoid`.
- **Meet, join, quotient meet, and quotient join** (`EquivGranule.meet`, `EquivGranule.joinRel`,
  `EquivGranule.quotientMeet`, `EquivGranule.quotientJoin`, `EquivGranule.quotientMeet_eq_meet`,
  `EquivGranule.joinRel_ne_quotientJoinRel_fin3`): Definition 2.1, the identity $A \wedge_t B =
  A \wedge B$ for equivalence
  granules, and a `Fin 3` witness showing $R_A \cup R_B \neq t(R_A \cup R_B)$.
- **Coarse-fine partial order and bounded lattice** (`EquivGranule.IsFiner`,
  `EquivGranule.IsCoarser`, `EquivGranule.IsStrictlyFiner`, `EquivGranule.instPartialOrder`,
  `EquivGranule.instSemilatticeInf`, `EquivGranule.instLattice`): Definition 2.3 (coarse-fine
  relation $B \succeq A$) and bounded lattice structure on $\Pi_0(\sigma(X))$.

## Main declarations

- `Papers.arxiv_2309_02662.EquivGranule`: equivalence granule on $X$ (a partition of a subset of
  $X$ into nonempty pairwise-disjoint atomic granules).
- `Papers.arxiv_2309_02662.EquivGranule.equivPartialEquivRel`: bijection between equivalence
  granules on $X$ and equivalence relations on subsets of $X$.
- `Papers.arxiv_2309_02662.EquivGranule.equivSigmaFinpartition`,
  `quotientEquivFinpartitionUniv`, `quotientEquivSetoid`: canonical bridges to Mathlib's
  `Finpartition` and `Setoid`.
- `Papers.arxiv_2309_02662.EquivGranule.meet`, `quotientMeet`, `quotientJoin`, `joinRel`:
  granule operations $A \wedge B$, $A \wedge_t B$, $A \vee_t B$, and $R_A \cup R_B$
  (Definition 2.1).
- `Papers.arxiv_2309_02662.EquivGranule.quotientMeet_eq_meet`: $A \wedge_t B = A \wedge B$ for
  equivalence granules (proved from the transitive-closure definition of $A \wedge_t B$).
- `Papers.arxiv_2309_02662.EquivGranule.IsFiner`, `IsStrictlyFiner`: coarse-fine order
  $A \preceq B$ ($B \succeq A$) and strict refinement $A \prec B$ (Definition 2.3).

## Source correspondence

- `Subsethood_Measures_of_Spatial_Granules.tex`
  (`arXiv:2309.02662v1`):
  `\label{section_model}` Subsection II-A, `\label{def_quotient-meet-join}` (Definition 2.1,
  lines 69–79), and Definition 2.3 (lines 101–108).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_02662

open Finset

variable {X : Type*}

/-- An equivalence relation on a subset of $X$ (equivalently, a symmetric and transitive binary
relation on $X$, reflexive on its support $\{x \in X \mid R(x, x)\}$). -/
def IsPartialEquivRel (R : X → X → Prop) : Prop :=
  (∀ ⦃x y : X⦄, R x y → R y x) ∧ (∀ ⦃x y z : X⦄, R x y → R y z → R x z)

lemma isPartialEquivRel_iff {R : X → X → Prop} :
    IsPartialEquivRel R ↔
      (∀ ⦃x y : X⦄, R x y → R y x) ∧ (∀ ⦃x y z : X⦄, R x y → R y z → R x z) := Iff.rfl

lemma IsPartialEquivRel.symm {R : X → X → Prop} (hR : IsPartialEquivRel R) {x y : X}
    (h : R x y) : R y x :=
  hR.1 h

lemma IsPartialEquivRel.trans {R : X → X → Prop} (hR : IsPartialEquivRel R) {x y z : X}
    (hxy : R x y) (hyz : R y z) : R x z :=
  hR.2 hxy hyz

lemma IsPartialEquivRel.refl_left {R : X → X → Prop} (hR : IsPartialEquivRel R) {x y : X}
    (h : R x y) : R x x :=
  hR.trans h (hR.symm h)

lemma IsPartialEquivRel.refl_right {R : X → X → Prop} (hR : IsPartialEquivRel R) {x y : X}
    (h : R x y) : R y y :=
  hR.trans (hR.symm h) h

/-- An equivalence granule on a universe $X$ is a finite family of nonempty pairwise-disjoint
subsets of $X$ (its atomic granules / equivalence classes), partitioning a subset of $X$. -/
@[ext]
structure EquivGranule (X : Type*) where
  /-- The atomic granules (equivalence classes) of the equivalence granule. -/
  parts : Finset (Finset X)
  /-- Every atomic granule in `parts` is nonempty. -/
  nonempty_of_mem : ∀ {a : Finset X}, a ∈ parts → a.Nonempty
  /-- Distinct atomic granules in `parts` are pairwise disjoint. -/
  pairwiseDisjoint : (parts : Set (Finset X)).PairwiseDisjoint id

instance [DecidableEq X] : DecidableEq (EquivGranule X) :=
  fun A B ↦ decidable_of_iff (A.parts = B.parts) EquivGranule.ext_iff.symm

namespace EquivGranule

lemma empty_notMem_parts (A : EquivGranule X) : (∅ : Finset X) ∉ A.parts := by
  intro h
  exact (A.nonempty_of_mem h).ne_empty rfl

lemma eq_of_mem_parts_of_mem {A : EquivGranule X} {a b : Finset X}
    (ha : a ∈ A.parts) (hb : b ∈ A.parts) {x : X} (hxa : x ∈ a) (hxb : x ∈ b) : a = b := by
  by_contra hab
  exact Finset.disjoint_left.mp (A.pairwiseDisjoint ha hb hab) hxa hxb

lemma eq_of_mem_parts_of_not_disjoint {A : EquivGranule X} {a b : Finset X}
    (ha : a ∈ A.parts) (hb : b ∈ A.parts) (h : ¬Disjoint a b) : a = b := by
  by_contra hab
  exact h (A.pairwiseDisjoint ha hb hab)

/-- The underlying set $\bigcup A \subseteq X$ partitioned by an equivalence granule $A$. -/
noncomputable def supp (A : EquivGranule X) : Finset X := by
  classical
  exact A.parts.biUnion id

lemma supp_def [DecidableEq X] (A : EquivGranule X) :
    A.supp = A.parts.biUnion id := by
  ext x
  simp [supp]

@[simp]
lemma mem_supp {A : EquivGranule X} {x : X} :
    x ∈ A.supp ↔ ∃ a ∈ A.parts, x ∈ a := by
  classical
  simp [supp_def]

lemma subset_supp_of_mem_parts {A : EquivGranule X} {a : Finset X} (ha : a ∈ A.parts) :
    a ⊆ A.supp := by
  intro x hx
  exact mem_supp.mpr ⟨a, ha, hx⟩

lemma card_supp (A : EquivGranule X) :
    A.supp.card = ∑ a ∈ A.parts, a.card := by
  classical
  rw [supp_def, Finset.card_biUnion]
  · rfl
  · intro a ha b hb hab
    exact A.pairwiseDisjoint ha hb hab

/-- The binary equivalence relation $R_A$ on subsets of $X$ corresponding to an equivalence granule
$A$: two elements are related if and only if they belong to the same atomic granule of $A$. -/
def rel (A : EquivGranule X) (x y : X) : Prop :=
  ∃ a ∈ A.parts, x ∈ a ∧ y ∈ a

lemma rel_def (A : EquivGranule X) (x y : X) :
    A.rel x y ↔ ∃ a ∈ A.parts, x ∈ a ∧ y ∈ a := Iff.rfl

lemma rel_symm (A : EquivGranule X) {x y : X} (h : A.rel x y) : A.rel y x := by
  rcases h with ⟨a, ha, hx, hy⟩
  exact ⟨a, ha, hy, hx⟩

lemma rel_trans (A : EquivGranule X) {x y z : X} (hxy : A.rel x y) (hyz : A.rel y z) :
    A.rel x z := by
  rcases hxy with ⟨a, ha, hx, hy⟩
  rcases hyz with ⟨b, hb, hy', hz⟩
  have hab : a = b := eq_of_mem_parts_of_mem ha hb hy hy'
  subst hab
  exact ⟨a, ha, hx, hz⟩

lemma rel_isPartialEquivRel (A : EquivGranule X) : IsPartialEquivRel A.rel :=
  ⟨fun _ _ ↦ A.rel_symm, fun _ _ _ ↦ A.rel_trans⟩

@[simp]
lemma rel_self_iff_mem_supp {A : EquivGranule X} {x : X} :
    A.rel x x ↔ x ∈ A.supp := by
  simp [rel, mem_supp]

lemma ext_rel {A B : EquivGranule X} (h : ∀ x y : X, A.rel x y ↔ B.rel x y) :
    A = B := by
  ext a
  constructor
  · intro ha
    rcases A.nonempty_of_mem ha with ⟨x, hxa⟩
    rcases (h x x).mp ⟨a, ha, hxa, hxa⟩ with ⟨b, hb, hxb, _⟩
    have hab : a = b := by
      ext y
      constructor
      · intro hya
        rcases (h x y).mp ⟨a, ha, hxa, hya⟩ with ⟨b', hb', hxb', hyb'⟩
        have hbb' : b = b' := eq_of_mem_parts_of_mem hb hb' hxb hxb'
        rwa [hbb']
      · intro hyb
        rcases (h x y).mpr ⟨b, hb, hxb, hyb⟩ with ⟨a', ha', hxa', hya'⟩
        have haa' : a = a' := eq_of_mem_parts_of_mem ha ha' hxa hxa'
        rwa [haa']
    rwa [hab]
  · intro hb
    rcases B.nonempty_of_mem hb with ⟨x, hxb⟩
    rcases (h x x).mpr ⟨a, hb, hxb, hxb⟩ with ⟨b, ha, hxa, _⟩
    have hab : a = b := by
      ext y
      constructor
      · intro hya
        rcases (h x y).mpr ⟨a, hb, hxb, hya⟩ with ⟨b', hb', hxb', hyb'⟩
        have hbb' : b = b' := eq_of_mem_parts_of_mem ha hb' hxa hxb'
        rwa [hbb']
      · intro hyb
        rcases (h x y).mp ⟨b, ha, hxa, hyb⟩ with ⟨a', ha', hxa', hya'⟩
        have haa' : a = a' := eq_of_mem_parts_of_mem hb ha' hxb hxa'
        rwa [haa']
    rwa [hab]

/-- Constructs the equivalence granule on a finite universe $X$ corresponding to a partial
equivalence relation $R$ on $X$. -/
noncomputable def ofPartialEquivRel [Fintype X] (R : X → X → Prop)
    (hR : IsPartialEquivRel R) : EquivGranule X := by
  classical
  refine
    { parts := (Finset.univ.filter (fun x : X ↦ R x x)).image
        (fun x : X ↦ Finset.univ.filter (R x))
      nonempty_of_mem := ?_
      pairwiseDisjoint := ?_ }
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    have hxx : R x x := (Finset.mem_filter.mp hx).2
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxx⟩⟩
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
    change Disjoint (Finset.univ.filter (R x)) (Finset.univ.filter (R y))
    rw [Finset.disjoint_left]
    intro z hzx hzy
    apply hab
    have hxz : R x z := (Finset.mem_filter.mp hzx).2
    have hyz : R y z := (Finset.mem_filter.mp hzy).2
    have hxy : R x y := hR.trans hxz (hR.symm hyz)
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxw ↦ hR.trans (hR.symm hxy) hxw, fun hyw ↦ hR.trans hxy hyw⟩

@[simp]
lemma rel_ofPartialEquivRel [Fintype X] (R : X → X → Prop) (hR : IsPartialEquivRel R)
    (x y : X) : (ofPartialEquivRel R hR).rel x y ↔ R x y := by
  classical
  constructor
  · rintro ⟨a, ha, hxa, hya⟩
    rcases Finset.mem_image.mp ha with ⟨z, _, rfl⟩
    have hzx : R z x := (Finset.mem_filter.mp hxa).2
    have hzy : R z y := (Finset.mem_filter.mp hya).2
    exact hR.trans (hR.symm hzx) hzy
  · intro hxy
    have hxx : R x x := hR.refl_left hxy
    refine ⟨Finset.univ.filter (R x), ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxx⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxx⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩

@[simp]
lemma ofPartialEquivRel_rel [Fintype X] (A : EquivGranule X) :
    ofPartialEquivRel A.rel A.rel_isPartialEquivRel = A := by
  apply ext_rel
  intro x y
  exact rel_ofPartialEquivRel A.rel A.rel_isPartialEquivRel x y

/-- The one-to-one correspondence between equivalence granules on $X$ and equivalence relations on
subsets of $X$. -/
noncomputable def equivPartialEquivRel [Fintype X] :
    EquivGranule X ≃ {R : X → X → Prop // IsPartialEquivRel R} where
  toFun A := ⟨A.rel, A.rel_isPartialEquivRel⟩
  invFun R := ofPartialEquivRel R.1 R.2
  left_inv A := ofPartialEquivRel_rel A
  right_inv R := by
    ext x y
    exact rel_ofPartialEquivRel R.1 R.2 x y

@[simp]
lemma equivPartialEquivRel_apply [Fintype X] (A : EquivGranule X) :
    (equivPartialEquivRel A).1 = A.rel := rfl

@[simp]
lemma equivPartialEquivRel_symm_apply [Fintype X]
    (R : {R : X → X → Prop // IsPartialEquivRel R}) :
    equivPartialEquivRel.symm R = ofPartialEquivRel R.1 R.2 := rfl

/-- The empty granule $\emptyset \in \Pi_0(\sigma(X))$ with no atomic granules. -/
def empty : EquivGranule X where
  parts := ∅
  nonempty_of_mem := by simp
  pairwiseDisjoint := by simp

@[simp]
lemma empty_parts : (empty : EquivGranule X).parts = ∅ := rfl

@[simp]
lemma empty_supp : (empty : EquivGranule X).supp = ∅ := by
  classical
  simp [supp_def, empty]

@[simp]
lemma empty_rel (x y : X) : ¬(empty : EquivGranule X).rel x y := by
  simp [rel, empty]

@[simp]
lemma parts_eq_empty_iff {A : EquivGranule X} : A.parts = ∅ ↔ A = empty := by
  constructor
  · intro h
    ext a
    simp [h]
  · rintro rfl
    rfl

@[simp]
lemma supp_eq_empty_iff {A : EquivGranule X} : A.supp = ∅ ↔ A = empty := by
  constructor
  · intro h
    rw [← parts_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases A.nonempty_of_mem ha with ⟨x, hx⟩
    have hxs : x ∈ A.supp := subset_supp_of_mem_parts ha hx
    rw [h] at hxs
    exact Finset.notMem_empty x hxs
  · rintro rfl
    exact empty_supp

/-- An equivalence granule $A$ on $X$ is a quotient granule if it partitions the entire universe
$X$. -/
def IsQuotient [Fintype X] (A : EquivGranule X) : Prop :=
  A.supp = Finset.univ

lemma isQuotient_def [Fintype X] (A : EquivGranule X) :
    A.IsQuotient ↔ A.supp = Finset.univ := Iff.rfl

lemma isQuotient_iff_card_supp [Fintype X] (A : EquivGranule X) :
    A.IsQuotient ↔ A.supp.card = Fintype.card X := by
  rw [IsQuotient, ← Finset.card_univ]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Finset.eq_of_subset_of_card_le (Finset.subset_univ _) h.ge⟩

lemma isQuotient_iff_forall_mem [Fintype X] (A : EquivGranule X) :
    A.IsQuotient ↔ ∀ x : X, ∃ a ∈ A.parts, x ∈ a := by
  simp only [isQuotient_def, Finset.ext_iff, mem_supp, Finset.mem_univ, iff_true]

lemma isQuotient_iff_rel_refl [Fintype X] (A : EquivGranule X) :
    A.IsQuotient ↔ ∀ x : X, A.rel x x := by
  rw [isQuotient_iff_forall_mem]
  simp [rel]

lemma IsQuotient.supp_eq_univ [Fintype X] {A : EquivGranule X} (hA : A.IsQuotient) :
    A.supp = Finset.univ := hA

lemma IsQuotient.card_supp [Fintype X] {A : EquivGranule X} (hA : A.IsQuotient) :
    A.supp.card = Fintype.card X :=
  (isQuotient_iff_card_supp A).mp hA

lemma IsQuotient.parts_nonempty [Fintype X] [Nonempty X] {A : EquivGranule X}
    (hA : A.IsQuotient) : A.parts.Nonempty := by
  rcases ‹Nonempty X› with ⟨x⟩
  rcases (isQuotient_iff_forall_mem A).mp hA x with ⟨a, ha, _⟩
  exact ⟨a, ha⟩

/-- The indiscrete quotient granule $\{X\}$ with the single atomic granule $X$. -/
def univ [Fintype X] [Nonempty X] : EquivGranule X where
  parts := {Finset.univ}
  nonempty_of_mem := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst ha
    exact Finset.univ_nonempty
  pairwiseDisjoint := by
    simp [Set.PairwiseDisjoint, Set.Pairwise]

@[simp]
lemma univ_parts [Fintype X] [Nonempty X] :
    (univ : EquivGranule X).parts = {Finset.univ} := rfl

@[simp]
lemma univ_supp [Fintype X] [Nonempty X] :
    (univ : EquivGranule X).supp = Finset.univ := by
  classical
  simp [supp_def, univ]

@[simp]
lemma univ_isQuotient [Fintype X] [Nonempty X] :
    (univ : EquivGranule X).IsQuotient :=
  univ_supp

@[simp]
lemma univ_rel [Fintype X] [Nonempty X] (x y : X) :
    (univ : EquivGranule X).rel x y := by
  exact ⟨Finset.univ, by simp [univ]⟩

/-! ### Definition 2.1: Meet, Join, Quotient Meet, and Quotient Join -/

/-- The binary relation $R_A \cap R_B$ of the meet $A \wedge B$. -/
def meetRel (A B : EquivGranule X) (x y : X) : Prop :=
  A.rel x y ∧ B.rel x y

lemma meetRel_def (A B : EquivGranule X) (x y : X) :
    meetRel A B x y ↔ A.rel x y ∧ B.rel x y := Iff.rfl

/-- The binary relation $R_A \cup R_B$ of the join $A \vee B$. -/
def joinRel (A B : EquivGranule X) (x y : X) : Prop :=
  A.rel x y ∨ B.rel x y

/-- The transitive closure $t(R_A \cap R_B)$ of the meet relation. -/
def quotientMeetRel (A B : EquivGranule X) (x y : X) : Prop :=
  Relation.TransGen (meetRel A B) x y

/-- The transitive closure $t(R_A \cup R_B)$ of the join relation. -/
def quotientJoinRel (A B : EquivGranule X) (x y : X) : Prop :=
  Relation.TransGen (joinRel A B) x y

lemma meetRel_isPartialEquivRel (A B : EquivGranule X) :
    IsPartialEquivRel (meetRel A B) :=
  ⟨fun _ _ h ↦ ⟨A.rel_symm h.1, B.rel_symm h.2⟩,
    fun _ _ _ hxy hyz ↦ ⟨A.rel_trans hxy.1 hyz.1, B.rel_trans hxy.2 hyz.2⟩⟩

@[simp]
lemma quotientMeetRel_iff_meetRel (A B : EquivGranule X) (x y : X) :
    quotientMeetRel A B x y ↔ meetRel A B x y := by
  constructor
  · intro h
    induction h with
    | single hxy => exact hxy
    | tail _ hyz ih => exact (meetRel_isPartialEquivRel A B).trans ih hyz
  · exact Relation.TransGen.single

lemma quotientMeetRel_eq_meetRel (A B : EquivGranule X) :
    quotientMeetRel A B = meetRel A B := by
  funext x y
  exact propext (quotientMeetRel_iff_meetRel A B x y)

lemma joinRel_symm (A B : EquivGranule X) {x y : X} (h : joinRel A B x y) :
    joinRel A B y x :=
  h.elim (fun hA ↦ Or.inl (A.rel_symm hA)) (fun hB ↦ Or.inr (B.rel_symm hB))

lemma quotientJoinRel_isPartialEquivRel (A B : EquivGranule X) :
    IsPartialEquivRel (quotientJoinRel A B) := by
  refine ⟨?_, fun _ _ _ ↦ Relation.TransGen.trans⟩
  intro x y h
  induction h with
  | single hxy => exact Relation.TransGen.single (joinRel_symm A B hxy)
  | tail _ hyz ih =>
    exact Relation.TransGen.trans (Relation.TransGen.single (joinRel_symm A B hyz)) ih

/-- The meet $A \wedge B$ of two equivalence granules $A$ and $B$, whose atomic granules are the
nonempty pairwise intersections $a \cap b$ for $a \in A$ and $b \in B$. -/
noncomputable def meet (A B : EquivGranule X) : EquivGranule X := by
  classical
  refine
    { parts := (A.parts ×ˢ B.parts).biUnion
        (fun p ↦ if (p.1 ∩ p.2).Nonempty then {p.1 ∩ p.2} else ∅)
      nonempty_of_mem := ?_
      pairwiseDisjoint := ?_ }
  · intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨⟨a, b⟩, _, hcab⟩
    split_ifs at hcab with hne
    · rw [Finset.mem_singleton] at hcab
      rwa [hcab]
    · exact (Finset.notMem_empty c hcab).elim
  · intro c₁ hc₁ c₂ hc₂ hcne
    rcases Finset.mem_biUnion.mp hc₁ with ⟨⟨a₁, b₁⟩, hp₁, hc₁'⟩
    rcases Finset.mem_biUnion.mp hc₂ with ⟨⟨a₂, b₂⟩, hp₂, hc₂'⟩
    rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
    split_ifs at hc₁' with hne₁
    · split_ifs at hc₂' with hne₂
      · rw [Finset.mem_singleton] at hc₁' hc₂'
        subst hc₁' hc₂'
        change Disjoint (a₁ ∩ b₁) (a₂ ∩ b₂)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_inter.mp hx₁ with ⟨hxa₁, hxb₁⟩
        rcases Finset.mem_inter.mp hx₂ with ⟨hxa₂, hxb₂⟩
        have haeq : a₁ = a₂ := eq_of_mem_parts_of_mem ha₁ ha₂ hxa₁ hxa₂
        have hbeq : b₁ = b₂ := eq_of_mem_parts_of_mem hb₁ hb₂ hxb₁ hxb₂
        exact hcne (by rw [haeq, hbeq])
      · exact (Finset.notMem_empty c₂ hc₂').elim
    · exact (Finset.notMem_empty c₁ hc₁').elim

@[simp]
lemma mem_meet_parts [DecidableEq X] {A B : EquivGranule X} {c : Finset X} :
    c ∈ (A.meet B).parts ↔
      ∃ a ∈ A.parts, ∃ b ∈ B.parts, (a ∩ b).Nonempty ∧ c = a ∩ b := by
  unfold meet
  simp only [Finset.mem_biUnion, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hc⟩
    split_ifs at hc with hne
    · rw [Finset.mem_singleton] at hc
      have hne' : (a ∩ b).Nonempty := by convert hne
      refine ⟨a, ha, b, hb, hne', ?_⟩
      convert hc
    · exact (Finset.notMem_empty c hc).elim
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    refine ⟨a, b, ⟨ha, hb⟩, ?_⟩
    split_ifs with hne'
    · rw [Finset.mem_singleton]
      congr!
    · exfalso
      apply hne'
      convert hne

@[simp]
lemma rel_meet (A B : EquivGranule X) (x y : X) :
    (A.meet B).rel x y ↔ meetRel A B x y := by
  classical
  constructor
  · rintro ⟨c, hc, hxc, hyc⟩
    rcases mem_meet_parts.mp hc with ⟨a, ha, b, hb, _, rfl⟩
    rcases Finset.mem_inter.mp hxc with ⟨hxa, hxb⟩
    rcases Finset.mem_inter.mp hyc with ⟨hya, hyb⟩
    exact ⟨⟨a, ha, hxa, hya⟩, ⟨b, hb, hxb, hyb⟩⟩
  · rintro ⟨⟨a, ha, hxa, hya⟩, ⟨b, hb, hxb, hyb⟩⟩
    refine ⟨a ∩ b, mem_meet_parts.mpr ⟨a, ha, b, hb, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩, rfl⟩,
      Finset.mem_inter.mpr ⟨hxa, hxb⟩, Finset.mem_inter.mpr ⟨hya, hyb⟩⟩

@[simp]
lemma supp_meet [DecidableEq X] (A B : EquivGranule X) :
    (A.meet B).supp = A.supp ∩ B.supp := by
  ext x
  simp only [ ← rel_self_iff_mem_supp, rel_meet, meetRel, Finset.mem_inter]

lemma quotientMeetRel_isPartialEquivRel (A B : EquivGranule X) :
    IsPartialEquivRel (quotientMeetRel A B) := by
  rw [quotientMeetRel_eq_meetRel]
  exact meetRel_isPartialEquivRel A B

/-- The quotient meet $A \wedge_t B$ of two equivalence granules $A$ and $B$, defined as the
equivalence granule corresponding to the transitive closure $t(R_A \cap R_B)$. -/
noncomputable def quotientMeet [Fintype X] (A B : EquivGranule X) : EquivGranule X :=
  ofPartialEquivRel (quotientMeetRel A B) (quotientMeetRel_isPartialEquivRel A B)

lemma rel_quotientMeet [Fintype X] (A B : EquivGranule X) (x y : X) :
    (A.quotientMeet B).rel x y ↔ quotientMeetRel A B x y :=
  rel_ofPartialEquivRel (quotientMeetRel A B) (quotientMeetRel_isPartialEquivRel A B) x y

/-- For equivalence granules, the quotient meet $A \wedge_t B$ coincides with the meet
$A \wedge B$. -/
@[simp]
theorem quotientMeet_eq_meet [Fintype X] (A B : EquivGranule X) :
    A.quotientMeet B = A.meet B := by
  apply ext_rel
  intro x y
  rw [rel_quotientMeet, quotientMeetRel_iff_meetRel, rel_meet]

/-- The quotient join $A \vee_t B$ of two equivalence granules $A$ and $B$, defined as the
equivalence granule corresponding to the transitive closure $t(R_A \cup R_B)$. -/
noncomputable def quotientJoin [Fintype X] (A B : EquivGranule X) : EquivGranule X :=
  ofPartialEquivRel (quotientJoinRel A B) (quotientJoinRel_isPartialEquivRel A B)

@[simp]
lemma rel_quotientJoin [Fintype X] (A B : EquivGranule X) (x y : X) :
    (A.quotientJoin B).rel x y ↔ quotientJoinRel A B x y :=
  rel_ofPartialEquivRel (quotientJoinRel A B) (quotientJoinRel_isPartialEquivRel A B) x y

@[simp]
lemma supp_quotientJoin [Fintype X] [DecidableEq X] (A B : EquivGranule X) :
    (A.quotientJoin B).supp = A.supp ∪ B.supp := by
  ext x
  simp only [← rel_self_iff_mem_supp, rel_quotientJoin, Finset.mem_union]
  constructor
  · intro h
    cases h with
    | single hxx => exact hxx
    | tail _ hyx =>
      exact hyx.elim (fun hA ↦ Or.inl (A.rel_isPartialEquivRel.refl_right hA))
        (fun hB ↦ Or.inr (B.rel_isPartialEquivRel.refl_right hB))
  · intro h
    exact Relation.TransGen.single h

/-! ### Definition 2.3: Coarse-Fine Relation ($B \succeq A$ / $A \preceq B$) -/

/-- Granule $A$ is finer than $B$ (equivalently, $B$ is coarser than $A$, denoted $B \succeq A$ or
$A \preceq B$) if $\forall x, y \in X,\ x R_A y \to x R_B y$. -/
def IsFiner (A B : EquivGranule X) : Prop :=
  ∀ ⦃x y : X⦄, A.rel x y → B.rel x y

/-- Granule $B$ is coarser than $A$ ($B \succeq A$), synonymous with `A.IsFiner B`. -/
def IsCoarser (B A : EquivGranule X) : Prop :=
  A.IsFiner B

/-- Granule $A$ is strictly finer than $B$ ($A \prec B$ or $B \succ A$) if $B \succeq A$ and
$R_A \subsetneq R_B$. -/
def IsStrictlyFiner (A B : EquivGranule X) : Prop :=
  A.IsFiner B ∧ ¬B.IsFiner A

lemma isFiner_def (A B : EquivGranule X) :
    A.IsFiner B ↔ ∀ ⦃x y : X⦄, A.rel x y → B.rel x y := Iff.rfl

@[simp]
lemma isCoarser_iff_isFiner (B A : EquivGranule X) :
    B.IsCoarser A ↔ A.IsFiner B := Iff.rfl

lemma isStrictlyFiner_def (A B : EquivGranule X) :
    A.IsStrictlyFiner B ↔ A.IsFiner B ∧ ¬B.IsFiner A := Iff.rfl

@[refl]
lemma IsFiner.refl (A : EquivGranule X) : A.IsFiner A :=
  fun _ _ h ↦ h

lemma IsFiner.trans {A B C : EquivGranule X} (hAB : A.IsFiner B) (hBC : B.IsFiner C) :
    A.IsFiner C :=
  fun _ _ h ↦ hBC (hAB h)

/-- Blockwise characterization of the coarse-fine relation: $A$ is finer than $B$ if and only if
every atomic granule of $A$ is a subset of some atomic granule of $B$. -/
theorem isFiner_iff_parts {A B : EquivGranule X} :
    A.IsFiner B ↔ ∀ a ∈ A.parts, ∃ b ∈ B.parts, a ⊆ b := by
  constructor
  · intro h a ha
    rcases A.nonempty_of_mem ha with ⟨x, hxa⟩
    rcases h ⟨a, ha, hxa, hxa⟩ with ⟨b, hb, hxb, _⟩
    refine ⟨b, hb, ?_⟩
    intro y hya
    rcases h ⟨a, ha, hxa, hya⟩ with ⟨b', hb', hxb', hyb'⟩
    have hbb' : b = b' := eq_of_mem_parts_of_mem hb hb' hxb hxb'
    rwa [hbb']
  · intro h x y ⟨a, ha, hxa, hya⟩
    rcases h a ha with ⟨b, hb, hab⟩
    exact ⟨b, hb, hab hxa, hab hya⟩

/-- Two equivalence granules $A$ and $B$ are equal if and only if $B \succeq A$ and
$A \succeq B$. -/
theorem IsFiner.antisymm {A B : EquivGranule X} (hAB : A.IsFiner B) (hBA : B.IsFiner A) :
    A = B := by
  ext a
  constructor
  · intro ha
    rcases isFiner_iff_parts.mp hAB a ha with ⟨b, hb, hab⟩
    rcases isFiner_iff_parts.mp hBA b hb with ⟨a', ha', hba'⟩
    rcases A.nonempty_of_mem ha with ⟨x, hxa⟩
    have haa' : a = a' := eq_of_mem_parts_of_mem ha ha' hxa (hba' (hab hxa))
    subst haa'
    have hab_eq : a = b := Finset.Subset.antisymm hab hba'
    rwa [hab_eq]
  · intro hb
    rcases isFiner_iff_parts.mp hBA a hb with ⟨b, hb', hab⟩
    rcases isFiner_iff_parts.mp hAB b hb' with ⟨a', ha', hba'⟩
    rcases B.nonempty_of_mem hb with ⟨x, hxa⟩
    have haa' : a = a' := eq_of_mem_parts_of_mem hb ha' hxa (hba' (hab hxa))
    subst haa'
    have hab_eq : a = b := Finset.Subset.antisymm hab hba'
    rwa [hab_eq]

/-- Partial order on equivalence granules given by the coarse-fine relation $A \preceq B$. -/
instance instPartialOrder : PartialOrder (EquivGranule X) where
  le := IsFiner
  lt := IsStrictlyFiner
  le_refl := IsFiner.refl
  le_trans _ _ _ := IsFiner.trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ := IsFiner.antisymm

@[simp]
lemma le_iff_isFiner {A B : EquivGranule X} : A ≤ B ↔ A.IsFiner B := Iff.rfl

@[simp]
lemma lt_iff_isStrictlyFiner {A B : EquivGranule X} : A < B ↔ A.IsStrictlyFiner B := Iff.rfl

lemma IsFiner.supp_subset {A B : EquivGranule X} (h : A.IsFiner B) :
    A.supp ⊆ B.supp := by
  intro x hx
  rw [← rel_self_iff_mem_supp] at hx ⊢
  exact h hx

lemma IsFiner.card_supp_le {A B : EquivGranule X} (h : A.IsFiner B) :
    A.supp.card ≤ B.supp.card :=
  Finset.card_le_card h.supp_subset

lemma empty_isFiner (A : EquivGranule X) : (empty : EquivGranule X).IsFiner A := by
  intro x y h
  exact (empty_rel x y h).elim

lemma isFiner_univ [Fintype X] [Nonempty X] (A : EquivGranule X) :
    A.IsFiner (univ : EquivGranule X) := by
  intro x y _
  exact univ_rel x y

lemma meet_isFiner_left (A B : EquivGranule X) : (A.meet B).IsFiner A := by
  intro x y h
  exact ((rel_meet A B x y).mp h).1

lemma meet_isFiner_right (A B : EquivGranule X) : (A.meet B).IsFiner B := by
  intro x y h
  exact ((rel_meet A B x y).mp h).2

lemma isFiner_meet_iff {A B C : EquivGranule X} :
    C.IsFiner (A.meet B) ↔ C.IsFiner A ∧ C.IsFiner B := by
  constructor
  · intro h
    exact ⟨h.trans (meet_isFiner_left A B), h.trans (meet_isFiner_right A B)⟩
  · rintro ⟨hCA, hCB⟩ x y hxy
    exact (rel_meet A B x y).mpr ⟨hCA hxy, hCB hxy⟩

lemma isFiner_quotientJoin_left [Fintype X] (A B : EquivGranule X) :
    A.IsFiner (A.quotientJoin B) := by
  intro x y h
  rw [rel_quotientJoin]
  exact Relation.TransGen.single (Or.inl h)

lemma isFiner_quotientJoin_right [Fintype X] (A B : EquivGranule X) :
    B.IsFiner (A.quotientJoin B) := by
  intro x y h
  rw [rel_quotientJoin]
  exact Relation.TransGen.single (Or.inr h)

lemma quotientJoin_isFiner_iff [Fintype X] {A B C : EquivGranule X} :
    (A.quotientJoin B).IsFiner C ↔ A.IsFiner C ∧ B.IsFiner C := by
  constructor
  · intro h
    exact ⟨(isFiner_quotientJoin_left A B).trans h, (isFiner_quotientJoin_right A B).trans h⟩
  · rintro ⟨hAC, hBC⟩ x y hxy
    rw [rel_quotientJoin] at hxy
    induction hxy with
    | single h => exact h.elim (fun hA ↦ hAC hA) (fun hB ↦ hBC hB)
    | tail _ hyz ih =>
      exact C.rel_trans ih (hyz.elim (fun hA ↦ hAC hA) (fun hB ↦ hBC hB))

/-- Meet semilattice structure on equivalence granules $\Pi_0(\sigma(X))$ ordered by the
coarse-fine relation, with meet $\wedge$ as infimum. -/
noncomputable instance instSemilatticeInf : SemilatticeInf (EquivGranule X) where
  inf := meet
  inf_le_left := meet_isFiner_left
  inf_le_right := meet_isFiner_right
  le_inf _ _ _ hCA hCB := isFiner_meet_iff.mpr ⟨hCA, hCB⟩

@[simp]
lemma inf_eq_meet (A B : EquivGranule X) : A ⊓ B = A.meet B := rfl

lemma inf_eq_quotientMeet [Fintype X] (A B : EquivGranule X) : A ⊓ B = A.quotientMeet B :=
  (quotientMeet_eq_meet A B).symm

/-- Bounded lattice structure on equivalence granules $\Pi_0(\sigma(X))$ ordered by the
coarse-fine relation, with meet $\wedge$ ($= \wedge_t$) as infimum and quotient join $\vee_t$ as
supremum. -/
noncomputable instance instLattice [Fintype X] : Lattice (EquivGranule X) where
  __ := instSemilatticeInf
  sup := quotientJoin
  le_sup_left := isFiner_quotientJoin_left
  le_sup_right := isFiner_quotientJoin_right
  sup_le _ _ _ hAC hBC := quotientJoin_isFiner_iff.mpr ⟨hAC, hBC⟩

@[simp]
lemma sup_eq_quotientJoin [Fintype X] (A B : EquivGranule X) : A ⊔ B = A.quotientJoin B := rfl

instance instOrderBot : OrderBot (EquivGranule X) where
  bot := empty
  bot_le := empty_isFiner

instance instOrderTop [Fintype X] [Nonempty X] : OrderTop (EquivGranule X) where
  top := univ
  le_top := isFiner_univ

/-- If $B$ is finer than $C$, every atomic granule $b \in B$ is contained in a unique atomic
granule $c \in C$, so summing any function over $b \in B$ factors over the fibers
$\{b \in B \mid b \subseteq c\}$ for $c \in C$. -/
theorem sum_parts_eq_sum_filter_subset [DecidableEq X] {α : Type*} [AddCommMonoid α]
    {B C : EquivGranule X} (hBC : B.IsFiner C) (f : Finset X → α) :
    ∑ b ∈ B.parts, f b =
      ∑ c ∈ C.parts, ∑ b ∈ B.parts with b ⊆ c, f b := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hb
      rcases isFiner_iff_parts.mp hBC b hb with ⟨c, hc, hbc⟩
      exact ⟨c, hc, hb, hbc⟩
    · rintro ⟨_, _, hb, _⟩
      exact hb
  · intro c₁ hc₁ c₂ hc₂ hcne
    change Disjoint (B.parts.filter (fun b ↦ b ⊆ c₁)) (B.parts.filter (fun b ↦ b ⊆ c₂))
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rcases Finset.mem_filter.mp hb₁ with ⟨hb, hbc₁⟩
    rcases Finset.mem_filter.mp hb₂ with ⟨_, hbc₂⟩
    rcases B.nonempty_of_mem hb with ⟨x, hxb⟩
    exact hcne (eq_of_mem_parts_of_mem hc₁ hc₂ (hbc₁ hxb) (hbc₂ hxb))

/-- For any granule $B$ and subsets $a, c \subseteq X$, the pairwise-disjoint blocks $b \in B$
contained in $c$ satisfy $\sum_{b \in B, b \subseteq c} |a \cap b| \le |a \cap c|$. -/
theorem sum_card_inter_filter_subset_le [DecidableEq X] (B : EquivGranule X)
    (a c : Finset X) :
    (∑ b ∈ B.parts with b ⊆ c, (a ∩ b).card) ≤ (a ∩ c).card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    rw [Finset.biUnion_subset_iff_forall_subset]
    intro b hb
    exact Finset.inter_subset_inter_left (Finset.mem_filter.mp hb).2
  · intro b₁ hb₁ b₂ hb₂ hbne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (B.pairwiseDisjoint (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hbne)

/-- If $B$ is finer than $C$ and $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$ (hence
$\mathrm{supp}(B) = \mathrm{supp}(C)$), every block $c \in C$ is the union of the blocks
$b \in B$ contained in $c$. -/
theorem biUnion_filter_subset_eq_of_isFiner [DecidableEq X] {B C : EquivGranule X}
    (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp) {c : Finset X} (hc : c ∈ C.parts) :
    (B.parts.filter (fun b ↦ b ⊆ c)).biUnion id = c := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨b, ⟨_, hbc⟩, hxb⟩
    exact hbc hxb
  · intro hxc
    have hxB : x ∈ B.supp := hsupp (subset_supp_of_mem_parts hc hxc)
    rcases mem_supp.mp hxB with ⟨b, hb, hxb⟩
    rcases isFiner_iff_parts.mp hBC b hb with ⟨c', hc', hbc'⟩
    have hcc' : c = c' := eq_of_mem_parts_of_mem hc hc' hxc (hbc' hxb)
    subst hcc'
    exact ⟨b, ⟨hb, hbc'⟩, hxb⟩

/-- If $B$ is finer than $C$ and $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, then for every
$c \in C$ and $a \subseteq X$, $\sum_{b \in B, b \subseteq c} |a \cap b| = |a \cap c|$. -/
theorem sum_card_inter_filter_subset_eq [DecidableEq X] {B C : EquivGranule X}
    (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp) (a : Finset X) {c : Finset X}
    (hc : c ∈ C.parts) :
    (∑ b ∈ B.parts with b ⊆ c, (a ∩ b).card) = (a ∩ c).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨b, ⟨_, hbc⟩, hxa, hxb⟩
      exact ⟨hxa, hbc hxb⟩
    · rintro ⟨hxa, hxc⟩
      have hx : x ∈ (B.parts.filter (fun b ↦ b ⊆ c)).biUnion id := by
        rw [biUnion_filter_subset_eq_of_isFiner hBC hsupp hc]
        exact hxc
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨b, hb, hxb⟩
      exact ⟨b, Finset.mem_filter.mp hb, hxa, hxb⟩
  · intro b₁ hb₁ b₂ hb₂ hbne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (B.pairwiseDisjoint (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hbne)

/-- If $B$ is finer than $C$ and $\mathrm{supp}(C) \subseteq \mathrm{supp}(B)$, then for every
$c \in C$, $\sum_{b \in B, b \subseteq c} |b| = |c|$. -/
theorem sum_card_filter_subset_eq [DecidableEq X] {B C : EquivGranule X}
    (hBC : B.IsFiner C) (hsupp : C.supp ⊆ B.supp) {c : Finset X} (hc : c ∈ C.parts) :
    (∑ b ∈ B.parts with b ⊆ c, b.card) = c.card := by
  have h := sum_card_inter_filter_subset_eq hBC hsupp c hc
  rw [Finset.inter_self] at h
  rw [← h]
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [Finset.inter_eq_right.mpr (Finset.mem_filter.mp hb).2]

/-- Converts an equivalence granule $A$ on $X$ to a Mathlib `Finpartition` of its support
`A.supp`. -/
noncomputable def toFinpartition [DecidableEq X] (A : EquivGranule X) : Finpartition A.supp where
  parts := A.parts
  supIndep := A.pairwiseDisjoint.supIndep
  sup_parts := (Finset.sup_eq_biUnion A.parts id).trans A.supp_def.symm
  bot_notMem := A.empty_notMem_parts

@[simp]
lemma toFinpartition_parts [DecidableEq X] (A : EquivGranule X) :
    A.toFinpartition.parts = A.parts := rfl

/-- Converts a Mathlib `Finpartition` of a subset $s \subseteq X$ into an equivalence granule on
$X$. -/
def ofFinpartition [DecidableEq X] {s : Finset X} (P : Finpartition s) : EquivGranule X where
  parts := P.parts
  nonempty_of_mem ha := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot ha)
  pairwiseDisjoint := P.disjoint

@[simp]
lemma ofFinpartition_parts [DecidableEq X] {s : Finset X} (P : Finpartition s) :
    (ofFinpartition P).parts = P.parts := rfl

@[simp]
lemma supp_ofFinpartition [DecidableEq X] {s : Finset X} (P : Finpartition s) :
    (ofFinpartition P).supp = s := by
  rw [supp_def, ← Finset.sup_eq_biUnion, ofFinpartition_parts, P.sup_parts]

/-- Heterogeneous equality between `Finpartition`s with equal carrier elements and equal parts. -/
lemma finpartition_heq {α : Type*} [Lattice α] [OrderBot α] {a b : α}
    {P : Finpartition a} {Q : Finpartition b} (hab : a = b) (hp : P.parts = Q.parts) :
    P ≍ Q := by
  subst hab
  exact heq_of_eq (Finpartition.ext hp)

/-- Canonical equivalence between equivalence granules $\Pi_0(\sigma(X))$ and dependent pairs
$(s, P)$ where $s \subseteq X$ and $P$ is a `Finpartition s`. -/
noncomputable def equivSigmaFinpartition [DecidableEq X] :
    EquivGranule X ≃ Σ s : Finset X, Finpartition s where
  toFun A := ⟨A.supp, A.toFinpartition⟩
  invFun p := ofFinpartition p.2
  left_inv A := by ext; rfl
  right_inv := fun ⟨_, P⟩ ↦ Sigma.ext (supp_ofFinpartition P)
    (finpartition_heq (supp_ofFinpartition P) rfl)

/-- Canonical equivalence between quotient granules on $X$ and `Finpartition (Finset.univ)` on a
finite universe $X$. -/
noncomputable def quotientEquivFinpartitionUniv [Fintype X] [DecidableEq X] :
    {A : EquivGranule X // A.IsQuotient} ≃ Finpartition (Finset.univ : Finset X) where
  toFun A := A.1.toFinpartition.copy A.2
  invFun P := ⟨ofFinpartition P, supp_ofFinpartition P⟩
  left_inv A := by ext; rfl
  right_inv P := by ext; rfl

/-- A quotient granule $A$ on a finite universe $X$ induces an equivalence relation (`Setoid X`) on
all of $X$. -/
def IsQuotient.toSetoid [Fintype X] {A : EquivGranule X} (hA : A.IsQuotient) : Setoid X where
  r := A.rel
  iseqv :=
    ⟨fun x ↦ (isQuotient_iff_rel_refl A).mp hA x,
     fun h ↦ A.rel_symm h,
     fun h₁ h₂ ↦ A.rel_trans h₁ h₂⟩

@[simp]
lemma IsQuotient.toSetoid_rel [Fintype X] {A : EquivGranule X} (hA : A.IsQuotient) (x y : X) :
    hA.toSetoid x y ↔ A.rel x y := Iff.rfl

/-- Constructs the quotient granule on a finite universe $X$ corresponding to a `Setoid X`. -/
noncomputable def ofSetoid [Fintype X] (s : Setoid X) : EquivGranule X :=
  ofPartialEquivRel s ⟨fun _ _ h ↦ s.symm h, fun _ _ _ h₁ h₂ ↦ s.trans h₁ h₂⟩

@[simp]
lemma rel_ofSetoid [Fintype X] (s : Setoid X) (x y : X) :
    (ofSetoid s).rel x y ↔ s x y :=
  rel_ofPartialEquivRel s _ x y

lemma ofSetoid_isQuotient [Fintype X] (s : Setoid X) : (ofSetoid s).IsQuotient := by
  rw [isQuotient_iff_rel_refl]
  intro x
  exact (rel_ofSetoid s x x).mpr (s.refl x)

/-- Canonical equivalence between quotient granules on a finite universe $X$ and equivalence
relations (`Setoid X`) on $X$. -/
noncomputable def quotientEquivSetoid [Fintype X] :
    {A : EquivGranule X // A.IsQuotient} ≃ Setoid X where
  toFun A := A.2.toSetoid
  invFun s := ⟨ofSetoid s, ofSetoid_isQuotient s⟩
  left_inv A := by
    apply Subtype.ext
    apply ext_rel
    intro x y
    exact rel_ofSetoid A.2.toSetoid x y
  right_inv s := by
    ext x y
    exact rel_ofSetoid s x y

/-- Witness on `Fin 3` showing that for equivalence granules, the join relation $R_A \cup R_B$
(`joinRel`) is not in general transitive and strictly differs from the quotient join relation
$t(R_A \cup R_B)$ (`quotientJoinRel`), formalizing Section II-A (line 79). -/
theorem joinRel_ne_quotientJoinRel_fin3 :
    ∃ A B : EquivGranule (Fin 3),
      A.IsQuotient ∧ B.IsQuotient ∧
        ¬joinRel A B 0 2 ∧ quotientJoinRel A B 0 2 := by
  let A : EquivGranule (Fin 3) :=
    { parts := {{0, 1}, {2}}
      nonempty_of_mem := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact ⟨0, by decide⟩
        · rw [Finset.mem_singleton.mp ha']
          exact ⟨2, by decide⟩
      pairwiseDisjoint := by
        intro a ha b hb _
        change Disjoint a b
        revert a b
        decide }
  let B : EquivGranule (Fin 3) :=
    { parts := {{0}, {1, 2}}
      nonempty_of_mem := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact ⟨0, by decide⟩
        · rw [Finset.mem_singleton.mp ha']
          exact ⟨1, by decide⟩
      pairwiseDisjoint := by
        intro a ha b hb _
        change Disjoint a b
        revert a b
        decide }
  have hAQ : A.IsQuotient := by
    rw [isQuotient_iff_card_supp, card_supp]
    decide
  have hBQ : B.IsQuotient := by
    rw [isQuotient_iff_card_supp, card_supp]
    decide
  have h01 : A.rel 0 1 := ⟨{0, 1}, by decide, by decide, by decide⟩
  have h12 : B.rel 1 2 := ⟨{1, 2}, by decide, by decide, by decide⟩
  have hnot02 : ¬joinRel A B 0 2 := by
    rintro (⟨a, ha, h0a, h2a⟩ | ⟨b, hb, h0b, h2b⟩)
    · revert a; decide
    · revert b; decide
  have hq02 : quotientJoinRel A B 0 2 :=
    Relation.TransGen.trans (Relation.TransGen.single (Or.inl h01))
      (Relation.TransGen.single (Or.inr h12))
  exact ⟨A, B, hAQ, hBQ, hnot02, hq02⟩

end EquivGranule

end Papers.arxiv_2309_02662
