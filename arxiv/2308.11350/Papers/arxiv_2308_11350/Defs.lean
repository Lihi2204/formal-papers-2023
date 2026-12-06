module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The
   intuitionistic-like logic based on a poset", arXiv:2308.11350,
   https://arxiv.org/abs/2308.11350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Antichain
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.WellFounded

/-!
# Posets with ACC, Maximal Elements, Lower Cones, and Subset Domination

This module formalizes the order-theoretic definitions and basic properties from Section 2 of
Ivan Chajda and Helmut Länger, *"The intuitionistic-like logic based on a poset"*
(`arXiv:2308.11350v1`), on partially ordered sets satisfying the ascending chain condition
(`WellFoundedGT P`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_11350.maxSet`: set of maximal elements $\mathrm{Max}\, A$ of a subset
  $A \subseteq P$.
- `Papers.arxiv_2308_11350.lowerCone`: lower cone
  $L(a, b) = \mathrm{lowerBounds}\, \{a, b\} = \{x \in P \mid x \le a \wedge x \le b\}$.
- `Papers.arxiv_2308_11350.setLowerCone`: subset lower cone
  $\Lambda(A, B) = \bigcup_{x \in A, y \in B} L(x, y)$.
- `Papers.arxiv_2308_11350.setLE`, `Papers.arxiv_2308_11350.setLE1`,
  `Papers.arxiv_2308_11350.setEq1`: strong subset order $A \le B$, domination quasiorder
  $A \le_1 B$, and mutual-domination equivalence $A =_1 B$.
- `Papers.arxiv_2308_11350.IsRelPseudocomplement`,
  `Papers.arxiv_2308_11350.IsPseudocomplement`: relative pseudocomplements $a * b$ and
  pseudocomplements $a^*$ in posets.

## Source correspondence

- `main.tex` (Section 2, lines 82–100): definitions of
  $\mathrm{Max}\, A$, $L(a, b)$, $\Lambda(A, B)$, $A \le B$, $A \le_1 B$, $A =_1 B$, quasiorder
  and equivalence properties (`setLE1_refl`, `setLE1_trans`, `setEq1_equivalence`),
  $A \subseteq B \implies A \le_1 \mathrm{Max}\, B$ (`subset_setLE1_maxSet`),
  $A \le_1 \{b\} \iff A \le \{b\}$ (`setLE1_singleton_right_iff`), relative pseudocomplements
  $a * b$, pseudocomplements $a^*$, and $L(a, a^*) = \{0\}$
  (`lowerCone_eq_singleton_bot_of_isPseudocomplement`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11350

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- The set $\mathrm{Max}\, A$ of all maximal elements of a subset $A \subseteq P$. -/
@[nolint defsWithUnderscore]
def maxSet (A : Set P) : Set P :=
  {x : P | Maximal (· ∈ A) x}

lemma maxSet_def (A : Set P) : maxSet A = {x : P | Maximal (· ∈ A) x} := by rfl

@[simp]
lemma mem_maxSet_iff {A : Set P} {x : P} :
    x ∈ maxSet A ↔ x ∈ A ∧ ∀ ⦃y : P⦄, y ∈ A → x ≤ y → x = y := by
  simp only [maxSet, Set.mem_ofPred_eq, Maximal, and_congr_right_iff]
  intro _
  exact ⟨fun h y hy hxy ↦ le_antisymm hxy (h hy hxy), fun h y hy hxy ↦ (h hy hxy).ge⟩

/-- Every maximal element of `A` belongs to `A`. -/
theorem maxSet_subset (A : Set P) : maxSet A ⊆ A :=
  fun _ hx ↦ (mem_maxSet_iff.mp hx).1

/-- For any subset `A`, `maxSet A` is an antichain. -/
theorem isAntichain_maxSet (A : Set P) : IsAntichain (· ≤ ·) (maxSet A) := by
  intro x hx y hy hne hxy
  exact hne ((mem_maxSet_iff.mp hx).2 (maxSet_subset A hy) hxy)

/-- A subset `A` equals `maxSet A` if and only if `A` is an antichain. -/
theorem maxSet_eq_self_iff_isAntichain {A : Set P} :
    maxSet A = A ↔ IsAntichain (· ≤ ·) A := by
  constructor
  · intro h
    rw [← h]
    exact isAntichain_maxSet A
  · intro hA
    ext x
    simp only [mem_maxSet_iff, and_iff_left_iff_imp]
    intro hx y hy hxy
    by_contra hne
    exact hA hx hy hne hxy

/-- If `A` is an antichain, then `maxSet A = A`. -/
theorem maxSet_eq_self_of_isAntichain {A : Set P} (hA : IsAntichain (· ≤ ·) A) :
    maxSet A = A :=
  maxSet_eq_self_iff_isAntichain.mpr hA

/-- The maximal elements of a singleton `{a}` are `{a}`. -/
@[simp]
theorem maxSet_singleton (a : P) : maxSet ({a} : Set P) = {a} :=
  maxSet_eq_self_of_isAntichain IsAntichain.singleton

/-- If `⊤ ∈ A`, then `maxSet A = {⊤}`. -/
theorem maxSet_eq_singleton_top_of_mem [OrderTop P] {A : Set P} (h : (⊤ : P) ∈ A) :
    maxSet A = {⊤} := by
  ext x
  simp only [mem_maxSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hx⟩
    exact hx h le_top
  · rintro rfl
    exact ⟨h, fun y _ hy ↦ le_antisymm hy le_top⟩

lemma maxSet_singleton_bot [OrderBot P] : maxSet ({⊥} : Set P) = {⊥} :=
  maxSet_singleton ⊥

lemma maxSet_singleton_top [OrderTop P] : maxSet ({⊤} : Set P) = {⊤} :=
  maxSet_singleton ⊤

/-- The maximal elements of `Set.univ` in a poset with top element are `{⊤}`. -/
@[simp]
theorem maxSet_univ [OrderTop P] : maxSet (Set.univ : Set P) = {⊤} :=
  maxSet_eq_singleton_top_of_mem (Set.mem_univ ⊤)

/-- In a poset satisfying the ascending chain condition (`WellFoundedGT P`), every element of a
subset `A` lies below some maximal element of `A`. -/
theorem exists_le_mem_maxSet [WellFoundedGT P] {A : Set P} {a : P} (ha : a ∈ A) :
    ∃ m ∈ maxSet A, a ≤ m := by
  obtain ⟨m, hm⟩ :=
    WellFoundedGT.exists_maximal ‹WellFoundedGT P› {x ∈ A | a ≤ x} ⟨a, ha, le_rfl⟩
  refine ⟨m, mem_maxSet_iff.mpr ⟨hm.1.1, fun y hy hmy ↦ ?_⟩, hm.1.2⟩
  exact le_antisymm hmy (hm.2 ⟨hy, hm.1.2.trans hmy⟩ hmy)

/-- Under the ascending chain condition, `maxSet A` is nonempty whenever `A` is nonempty. -/
theorem maxSet_nonempty [WellFoundedGT P] {A : Set P} (hA : A.Nonempty) :
    (maxSet A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨m, hm, _⟩ := exists_le_mem_maxSet ha
  exact ⟨m, hm⟩

/-- The lower cone $L(a, b) = \mathrm{lowerBounds}\, \{a, b\} = \{x \in P \mid x \le a \wedge
x \le b\}$ of two elements $a, b \in P$. -/
@[nolint defsWithUnderscore]
def lowerCone (a b : P) : Set P :=
  lowerBounds {a, b}

lemma lowerCone_def (a b : P) : lowerCone a b = lowerBounds {a, b} := by rfl

@[simp]
lemma mem_lowerCone_iff {a b x : P} : x ∈ lowerCone a b ↔ x ≤ a ∧ x ≤ b := by
  simp [lowerCone]

/-- Symmetry of the lower cone: $L(a, b) = L(b, a)$. -/
theorem lowerCone_comm (a b : P) : lowerCone a b = lowerCone b a := by
  ext x
  simp [and_comm]

lemma mem_lowerCone_self_iff {a x : P} : x ∈ lowerCone a a ↔ x ≤ a := by
  simp

lemma bot_mem_lowerCone [OrderBot P] (a b : P) : (⊥ : P) ∈ lowerCone a b := by
  simp

/-- Lower cone with `⊥` on the left is `{⊥}`. -/
@[simp]
theorem lowerCone_bot_left [OrderBot P] (a : P) : lowerCone (⊥ : P) a = {⊥} := by
  ext x
  simp only [mem_lowerCone_iff, le_bot_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl
  exact bot_le

/-- Lower cone with `⊥` on the right is `{⊥}`. -/
@[simp]
theorem lowerCone_bot_right [OrderBot P] (a : P) : lowerCone a (⊥ : P) = {⊥} := by
  rw [lowerCone_comm, lowerCone_bot_left]

/-- Lower cone with `⊤` on the left coincides with `lowerCone a a`. -/
@[simp]
theorem lowerCone_top_left [OrderTop P] (a : P) : lowerCone (⊤ : P) a = lowerCone a a := by
  ext x
  simp

/-- Lower cone with `⊤` on the right coincides with `lowerCone a a`. -/
@[simp]
theorem lowerCone_top_right [OrderTop P] (a : P) : lowerCone a (⊤ : P) = lowerCone a a := by
  ext x
  simp

/-- The lower cone $\Lambda(A, B) = \bigcup_{x \in A, y \in B} L(x, y)$ of two subsets $A, B$. -/
@[nolint defsWithUnderscore]
def setLowerCone (A B : Set P) : Set P :=
  ⋃ x ∈ A, ⋃ y ∈ B, lowerCone x y

lemma setLowerCone_def (A B : Set P) :
    setLowerCone A B = ⋃ x ∈ A, ⋃ y ∈ B, lowerCone x y := by rfl

@[simp]
lemma mem_setLowerCone_iff {A B : Set P} {z : P} :
    z ∈ setLowerCone A B ↔ ∃ x ∈ A, ∃ y ∈ B, z ≤ x ∧ z ≤ y := by
  simp only [setLowerCone, Set.mem_iUnion, mem_lowerCone_iff, exists_prop]

/-- Symmetry of `setLowerCone`: $\Lambda(A, B) = \Lambda(B, A)$. -/
theorem setLowerCone_comm (A B : Set P) : setLowerCone A B = setLowerCone B A := by
  ext z
  simp only [mem_setLowerCone_iff]
  exact ⟨fun ⟨x, hx, y, hy, hzx, hzy⟩ ↦ ⟨y, hy, x, hx, hzy, hzx⟩,
    fun ⟨y, hy, x, hx, hzy, hzx⟩ ↦ ⟨x, hx, y, hy, hzx, hzy⟩⟩

@[simp]
lemma setLowerCone_singleton_left (a : P) (B : Set P) :
    setLowerCone ({a} : Set P) B = ⋃ y ∈ B, lowerCone a y := by
  ext z
  simp only [mem_setLowerCone_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_iUnion,
    mem_lowerCone_iff, exists_prop]

@[simp]
lemma setLowerCone_singleton_right (A : Set P) (b : P) :
    setLowerCone A ({b} : Set P) = ⋃ x ∈ A, lowerCone x b := by
  ext z
  simp only [mem_setLowerCone_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_iUnion,
    mem_lowerCone_iff, exists_prop]

/-- `setLowerCone` specialized to singletons on both sides recovers `lowerCone`. -/
theorem setLowerCone_singleton_singleton (a b : P) :
    setLowerCone ({a} : Set P) ({b} : Set P) = lowerCone a b := by
  ext z
  simp

/-- Strong subset order $A \le B$, holding iff $x \le y$ for all $x \in A$ and $y \in B$. -/
@[nolint defsWithUnderscore]
def setLE (A B : Set P) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ≤ y

lemma setLE_def (A B : Set P) : setLE A B ↔ ∀ x ∈ A, ∀ y ∈ B, x ≤ y := by rfl

/-- `setLE A B` holds if and only if `A ⊆ lowerBounds B`. -/
theorem setLE_iff_subset_lowerBounds {A B : Set P} :
    setLE A B ↔ A ⊆ lowerBounds B := by
  simp [setLE, Set.subset_def, lowerBounds]

@[simp]
lemma setLE_singleton_right_iff {A : Set P} {b : P} :
    setLE A ({b} : Set P) ↔ ∀ x ∈ A, x ≤ b := by
  simp [setLE]

@[simp]
lemma setLE_singleton_left_iff {a : P} {B : Set P} :
    setLE ({a} : Set P) B ↔ ∀ y ∈ B, a ≤ y := by
  simp [setLE]

lemma setLE_singleton_singleton_iff {a b : P} :
    setLE ({a} : Set P) ({b} : Set P) ↔ a ≤ b := by
  simp [setLE]

/-- Hoare-type subset domination quasiorder $A \le_1 B$, holding iff every $x \in A$ lies below
some $y \in B$. -/
@[nolint defsWithUnderscore]
def setLE1 (A B : Set P) : Prop :=
  ∀ x ∈ A, ∃ y ∈ B, x ≤ y

lemma setLE1_def (A B : Set P) : setLE1 A B ↔ ∀ x ∈ A, ∃ y ∈ B, x ≤ y := by rfl

/-- Reflexivity of $A \le_1 B$. -/
theorem setLE1_refl (A : Set P) : setLE1 A A :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of $A \le_1 B$. -/
theorem setLE1_trans {A B C : Set P} (hAB : setLE1 A B) (hBC : setLE1 B C) :
    setLE1 A C := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hAB x hx
  obtain ⟨z, hz, hyz⟩ := hBC y hy
  exact ⟨z, hz, hxy.trans hyz⟩

/-- Subset inclusion implies domination: $A \subseteq B \implies A \le_1 B$. -/
theorem setLE1_of_subset {A B : Set P} (h : A ⊆ B) : setLE1 A B :=
  fun x hx ↦ ⟨x, h hx, le_rfl⟩

/-- Domination by a singleton `{b}` is equivalent to strong order $A \le \{b\}$. -/
@[simp]
theorem setLE1_singleton_right_iff {A : Set P} {b : P} :
    setLE1 A ({b} : Set P) ↔ setLE A {b} := by
  simp [setLE1, setLE]

@[simp]
lemma setLE1_singleton_left_iff {a : P} {B : Set P} :
    setLE1 ({a} : Set P) B ↔ ∃ y ∈ B, a ≤ y := by
  simp [setLE1]

lemma setLE1_singleton_singleton_iff {a b : P} :
    setLE1 ({a} : Set P) ({b} : Set P) ↔ a ≤ b := by
  simp [setLE1]

/-- Under the ascending chain condition, $A \subseteq B$ implies $A \le_1 \mathrm{Max}\, B$. -/
theorem subset_setLE1_maxSet [WellFoundedGT P] {A B : Set P} (hAB : A ⊆ B) :
    setLE1 A (maxSet B) :=
  fun _ hx ↦ exists_le_mem_maxSet (hAB hx)

/-- Monotonicity of `setLowerCone` with respect to `setLE1`. -/
theorem setLowerCone_mono_setLE1 {A A' B B' : Set P}
    (hA : setLE1 A A') (hB : setLE1 B B') :
    setLE1 (setLowerCone A B) (setLowerCone A' B') := by
  intro z hz
  obtain ⟨x, hx, y, hy, hzx, hzy⟩ := mem_setLowerCone_iff.mp hz
  obtain ⟨x', hx', hxx'⟩ := hA x hx
  obtain ⟨y', hy', hyy'⟩ := hB y hy
  exact ⟨z, mem_setLowerCone_iff.mpr ⟨x', hx', y', hy', hzx.trans hxx', hzy.trans hyy'⟩, le_rfl⟩

/-- Mutual domination equivalence $A =_1 B \iff A \le_1 B \wedge B \le_1 A$. -/
@[nolint defsWithUnderscore]
def setEq1 (A B : Set P) : Prop :=
  setLE1 A B ∧ setLE1 B A

lemma setEq1_def (A B : Set P) : setEq1 A B ↔ setLE1 A B ∧ setLE1 B A := by rfl

/-- `setEq1` is an equivalence relation on `Set P`. -/
theorem setEq1_equivalence : Equivalence (setEq1 (P := P)) where
  refl A := ⟨setLE1_refl A, setLE1_refl A⟩
  symm h := ⟨h.2, h.1⟩
  trans h1 h2 := ⟨setLE1_trans h1.1 h2.1, setLE1_trans h2.2 h1.2⟩

/-- Two antichains related by $A =_1 B$ are equal. -/
theorem eq_of_isAntichain_of_setEq1 {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A) (hB : IsAntichain (· ≤ ·) B) (hEq : setEq1 A B) :
    A = B := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, hab⟩ := hEq.1 a ha
    obtain ⟨c, hc, hbc⟩ := hEq.2 b hb
    have hac : a = c := by
      by_contra hne
      exact hA ha hc hne (hab.trans hbc)
    subst hac
    have hab_eq : a = b := le_antisymm hab hbc
    rwa [hab_eq]
  · intro hb
    obtain ⟨a', ha', hba'⟩ := hEq.2 a hb
    obtain ⟨c, hc, ha'c⟩ := hEq.1 a' ha'
    have hbc : a = c := by
      by_contra hne
      exact hB hb hc hne (hba'.trans ha'c)
    subst hbc
    have hba'_eq : a = a' := le_antisymm hba' ha'c
    rwa [hba'_eq]

/-- For an antichain $A \subseteq P$, $\mathrm{Max}\{y \in P \mid \{y\} \le_1 A\} = A$. -/
theorem maxSet_setLE1_eq_self_of_isAntichain {A : Set P} (hA : IsAntichain (· ≤ ·) A) :
    maxSet {y : P | setLE1 ({y} : Set P) A} = A := by
  ext z
  rw [mem_maxSet_iff]
  change (setLE1 ({z} : Set P) A ∧
    ∀ ⦃v : P⦄, setLE1 ({v} : Set P) A → z ≤ v → z = v) ↔ z ∈ A
  constructor
  · rintro ⟨hz, hmax⟩
    obtain ⟨u, hu, hzu⟩ := hz z (Set.mem_singleton z)
    have hu_le : setLE1 ({u} : Set P) A :=
      setLE1_singleton_left_iff.mpr ⟨u, hu, le_rfl⟩
    have hzu_eq : z = u := hmax hu_le hzu
    rwa [hzu_eq]
  · intro hz
    refine ⟨setLE1_singleton_left_iff.mpr ⟨z, hz, le_rfl⟩, fun v hv hzv ↦ ?_⟩
    obtain ⟨w, hw, hvw⟩ := hv v (Set.mem_singleton v)
    by_contra hne
    have hzw : z ≠ w := fun h ↦ hne (le_antisymm hzv (h ▸ hvw))
    exact hA hz hw hzw (hzv.trans hvw)

/-- An element $c \in P$ is the *relative pseudocomplement* of $a$ with respect to $b$ ($c = a * b$)
if $c$ is the greatest element $x \in P$ satisfying $L(a, x) \le \{b\}$. -/
@[nolint defsWithUnderscore]
def IsRelPseudocomplement (a b c : P) : Prop :=
  IsGreatest {x : P | setLE (lowerCone a x) {b}} c

lemma isRelPseudocomplement_def (a b c : P) :
    IsRelPseudocomplement a b c ↔ IsGreatest {x : P | setLE (lowerCone a x) {b}} c := by rfl

/-- An element $c \in P$ is the *pseudocomplement* of $a$ ($c = a^*$) if it is the relative
pseudocomplement of $a$ with respect to $\bot$. -/
@[nolint defsWithUnderscore]
def IsPseudocomplement [OrderBot P] (a c : P) : Prop :=
  IsRelPseudocomplement a ⊥ c

lemma isPseudocomplement_def [OrderBot P] (a c : P) :
    IsPseudocomplement a c ↔ IsRelPseudocomplement a ⊥ c := by rfl

/-- If $c$ is the pseudocomplement of $a$, then $L(a, c) = \{\bot\}$. -/
theorem lowerCone_eq_singleton_bot_of_isPseudocomplement [OrderBot P] {a c : P}
    (hc : IsPseudocomplement a c) :
    lowerCone a c = {⊥} := by
  ext x
  simp only [mem_lowerCone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxa, hxc⟩
    exact le_bot_iff.mp (setLE_singleton_right_iff.mp ((isRelPseudocomplement_def a ⊥ c).mp
      ((isPseudocomplement_def a c).mp hc)).1 x (mem_lowerCone_iff.mpr ⟨hxa, hxc⟩))
  · rintro rfl
    exact ⟨bot_le, bot_le⟩

end PartialOrder

end Papers.arxiv_2308_11350
