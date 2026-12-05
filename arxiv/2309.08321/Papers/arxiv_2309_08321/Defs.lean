module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Reset
   thresholds of transformation monoids", arXiv:2309.08321, https://arxiv.org/abs/2309.08321,
   DOI: https://doi.org/10.1007/s10559-024-00660-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Reset Thresholds of Transformation Monoids

Core definitions and foundational API for Sections 3–5 of Rystsov and Szykuła,
*Reset thresholds of transformation monoids* (`arXiv:2309.08321`).

## Main definitions

- `Transform S`: the full transformation monoid `(Function.End S)ᵐᵒᵖ` acting on `S` from the right.
- `eval`, `rightActionHom`: right evaluation `(s)f` and the monoid homomorphism induced by a
  right monoid action (Eq. (1)).
- `imageSet`, `coimageSet`, `kernelRel`, `rank`, `corank`: image, coimage, kernel equivalence,
  rank, and corank of a transformation.
- `IsPermutation`, `IsSingular`, `IsOnePointSingular`, `IsSimpleSingular`, `IsConstant`:
  classification of transformations.
- `IsTransitive`, `IsSynchronizing`: transitivity and synchronizability of transformation monoids
  (Definition 2).
- `MonoidalAutomaton`: monoidal semiautomaton `A = (S, X)` and its transition monoid `⟨X⟩`
  (Definition 3).
- `wordLength`, `resetThreshold`, `monoidResetThreshold`, `zeroResetThreshold`: generator word
  length, reset threshold of automata, reset threshold of transformation monoids (Eq. (4)), and
  reset threshold of monoids with zero.
- `CernyConjectureAutomata`, `CernyConjectureMonoids`: the Černý conjecture for monoidal
  semiautomata (Conjecture 1) and for transformation monoids (Conjecture 2).
- `Augments`, `IsDirectable`, `augmentThresholdSet`, `augmentThreshold`: augmenting maps,
  directable monoids/automata, and augment threshold (Eq. (5)).
-/

public section

namespace Papers.arxiv_2309_08321

universe u v

/-- The full transformation monoid `End_n(S)` acting from the right on `S`:
multiplication satisfies `(s)(f * g) = ((s)f)g`. -/
public abbrev Transform (S : Type u) : Type u :=
  (Function.End S)ᵐᵒᵖ

/-- Apply a transformation `f : Transform S` to a state `s : S` (denoted `(s)f` in the paper). -/
def eval {S : Type u} (f : Transform S) (s : S) : S :=
  f.unop s

/-- Construct a transformation from an underlying function `S → S`. -/
def ofFun {S : Type u} (f : S → S) : Transform S :=
  MulOpposite.op f

@[simp]
theorem eval_one {S : Type u} (s : S) : eval (1 : Transform S) s = s := by
  rfl

@[simp]
theorem eval_mul {S : Type u} (f g : Transform S) (s : S) :
    eval (f * g) s = eval g (eval f s) := by
  rfl

@[simp]
theorem eval_ofFun {S : Type u} (f : S → S) (s : S) : eval (ofFun f) s = f s := by
  rfl

@[simp]
theorem ofFun_eval {S : Type u} (f : Transform S) : ofFun (eval f) = f := by
  rfl

/-- Extensionality for transformations via their action on states. -/
theorem transform_ext {S : Type u} {f g : Transform S} (h : ∀ s, eval f s = eval g s) :
    f = g :=
  MulOpposite.unop_injective (funext h)

@[simp]
theorem eval_list_prod {S : Type u} (w : List (Transform S)) (s : S) :
    eval w.prod s = w.foldl (fun t f ↦ eval f t) s := by
  induction w generalizing s with
  | nil => rfl
  | cons a t ih =>
    simp only [List.prod_cons, eval_mul, List.foldl_cons, ih]

/-- The monoid homomorphism `M →* Transform S` induced by a right monoid action `φ : S → M → S`
satisfying Eq. (1): `φ s (x * y) = φ (φ s x) y` and `φ s 1 = s`. -/
def rightActionHom {S : Type u} {M : Type v} [Monoid M]
    (φ : S → M → S)
    (h_mul : ∀ s x y, φ s (x * y) = φ (φ s x) y)
    (h_one : ∀ s, φ s 1 = s) : M →* Transform S where
  toFun m := ofFun (fun s ↦ φ s m)
  map_one' := transform_ext fun s ↦ h_one s
  map_mul' x y := transform_ext fun s ↦ h_mul s x y

@[simp]
theorem eval_rightActionHom {S : Type u} {M : Type v} [Monoid M]
    (φ : S → M → S)
    (h_mul : ∀ s x y, φ s (x * y) = φ (φ s x) y)
    (h_one : ∀ s, φ s 1 = s) (m : M) (s : S) :
    eval (rightActionHom φ h_mul h_one m) s = φ s m := by
  rfl

/-- The image `im(f) = {(s)f : s ∈ S}` of a transformation `f`. -/
def imageSet {S : Type u} (f : Transform S) : Set S :=
  Set.range (eval f)

/-- The coimage `coim(f) = S \ im(f)` of a transformation `f`. -/
def coimageSet {S : Type u} (f : Transform S) : Set S :=
  (imageSet f)ᶜ

/-- The kernel equivalence relation `ker(f)` on `S`: `s ~ t ↔ (s)f = (t)f`. -/
def kernelRel {S : Type u} (f : Transform S) (s t : S) : Prop :=
  eval f s = eval f t

/-- The rank `rk(f) = |im(f)|` of a transformation `f`. -/
noncomputable def rank {S : Type u} (f : Transform S) : ℕ :=
  (imageSet f).ncard

/-- The corank `crk(f) = |coim(f)|` of a transformation `f`. -/
noncomputable def corank {S : Type u} (f : Transform S) : ℕ :=
  (coimageSet f).ncard

/-- Rank equals the cardinality of the image set. -/
theorem rank_eq_ncard_imageSet {S : Type u} (f : Transform S) :
    rank f = (imageSet f).ncard := by
  rfl

/-- Corank equals the cardinality of the coimage set. -/
theorem corank_eq_ncard_coimageSet {S : Type u} (f : Transform S) :
    corank f = (coimageSet f).ncard := by
  rfl

/-- The coimage set is the complement of the image set. -/
theorem coimageSet_eq_compl_imageSet {S : Type u} (f : Transform S) :
    coimageSet f = (imageSet f)ᶜ := by
  rfl

theorem rank_pos {S : Type u} [Finite S] [Nonempty S] (f : Transform S) :
    0 < rank f := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨eval f s₀, s₀, rfl⟩

theorem mem_imageSet_iff {S : Type u} {f : Transform S} {y : S} :
    y ∈ imageSet f ↔ ∃ s : S, eval f s = y :=
  Iff.rfl

theorem mem_coimageSet_iff {S : Type u} {f : Transform S} {y : S} :
    y ∈ coimageSet f ↔ ∀ s : S, eval f s ≠ y := by
  simp only [coimageSet, Set.mem_compl_iff, mem_imageSet_iff, not_exists]

@[simp]
theorem imageSet_one {S : Type u} : imageSet (1 : Transform S) = Set.univ := by
  ext s
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨s, rfl⟩⟩

@[simp]
theorem imageSet_mul {S : Type u} (f g : Transform S) :
    imageSet (f * g) = eval g '' imageSet f := by
  ext y
  simp only [imageSet, Set.mem_range, Set.mem_image, eval_mul]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨eval f s, ⟨s, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩

theorem preimage_mul {S : Type u} (f g : Transform S) (T : Set S) :
    eval (f * g) ⁻¹' T = eval f ⁻¹' (eval g ⁻¹' T) := by
  rfl

theorem rank_add_corank {S : Type u} [Finite S] (f : Transform S) :
    rank f + corank f = Nat.card S := by
  rw [rank, corank, coimageSet]
  exact Set.ncard_add_ncard_compl (imageSet f)

theorem rank_le_card {S : Type u} [Finite S] (f : Transform S) :
    rank f ≤ Nat.card S :=
  Set.ncard_le_card (imageSet f)

theorem rank_mul_le_left {S : Type u} [Finite S] (f g : Transform S) :
    rank (f * g) ≤ rank f := by
  rw [rank, imageSet_mul]
  exact Set.ncard_image_le (Set.toFinite _)

theorem rank_mul_le_right {S : Type u} [Finite S] (f g : Transform S) :
    rank (f * g) ≤ rank g := by
  rw [rank, imageSet_mul]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro y ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- A transformation is a permutation if it is a bijection on `S`. -/
def IsPermutation {S : Type u} (f : Transform S) : Prop :=
  Function.Bijective (eval f)

/-- A transformation is singular if it is not a permutation. -/
def IsSingular {S : Type u} (f : Transform S) : Prop :=
  ¬ IsPermutation f

/-- A transformation is a one-point singular (kernel type `(k, 1, ..., 1)` with `k ≥ 2`) if it is
singular and all pairs of distinct states merged by `f` map to the same duplicate state `d`. -/
def IsOnePointSingular {S : Type u} (f : Transform S) : Prop :=
  IsSingular f ∧ ∃ d : S, ∀ s t : S, eval f s = eval f t → s ≠ t → eval f s = d

/-- A transformation is a simple singular if its corank is `1` (kernel type `(2, 1, ..., 1)`). -/
def IsSimpleSingular {S : Type u} (f : Transform S) : Prop :=
  corank f = 1

/-- A transformation is constant if it maps all states in `S` to a single state. -/
def IsConstant {S : Type u} (f : Transform S) : Prop :=
  ∃ c : S, ∀ s : S, eval f s = c

/-- The set `End_1(S)` of all constant maps on `S`. -/
def constantMaps (S : Type u) : Set (Transform S) :=
  { f : Transform S | IsConstant f }

theorem isPermutation_iff {S : Type u} {f : Transform S} :
    IsPermutation f ↔ Function.Bijective (eval f) :=
  Iff.rfl

theorem isSingular_iff {S : Type u} {f : Transform S} :
    IsSingular f ↔ ¬ IsPermutation f :=
  Iff.rfl

theorem isOnePointSingular_iff {S : Type u} {f : Transform S} :
    IsOnePointSingular f ↔
      IsSingular f ∧ ∃ d : S, ∀ s t : S, eval f s = eval f t → s ≠ t → eval f s = d :=
  Iff.rfl

theorem isSimpleSingular_iff {S : Type u} {f : Transform S} :
    IsSimpleSingular f ↔ corank f = 1 :=
  Iff.rfl

theorem isConstant_iff {S : Type u} {f : Transform S} :
    IsConstant f ↔ ∃ c : S, ∀ s : S, eval f s = c :=
  Iff.rfl

theorem mem_constantMaps_iff {S : Type u} {f : Transform S} :
    f ∈ constantMaps S ↔ IsConstant f :=
  Iff.rfl

theorem isPermutation_one {S : Type u} : IsPermutation (1 : Transform S) :=
  Function.bijective_id

theorem isPermutation_mul {S : Type u} {f g : Transform S}
    (hf : IsPermutation f) (hg : IsPermutation g) : IsPermutation (f * g) :=
  hg.comp hf

theorem isPermutation_iff_injective {S : Type u} [Finite S] {f : Transform S} :
    IsPermutation f ↔ Function.Injective (eval f) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finite.surjective_of_injective h⟩⟩

theorem isPermutation_iff_surjective {S : Type u} [Finite S] {f : Transform S} :
    IsPermutation f ↔ Function.Surjective (eval f) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨Finite.injective_iff_surjective.mpr h, h⟩⟩

theorem isPermutation_iff_imageSet_eq_univ {S : Type u} [Finite S] {f : Transform S} :
    IsPermutation f ↔ imageSet f = Set.univ := by
  rw [isPermutation_iff_surjective, imageSet, Set.range_eq_univ]

theorem isPermutation_iff_corank_eq_zero {S : Type u} [Finite S] {f : Transform S} :
    IsPermutation f ↔ corank f = 0 := by
  rw [isPermutation_iff_imageSet_eq_univ, corank, coimageSet,
    Set.ncard_eq_zero (Set.toFinite _), Set.compl_empty_iff]

theorem isPermutation_iff_rank_eq_card {S : Type u} [Finite S] {f : Transform S} :
    IsPermutation f ↔ rank f = Nat.card S := by
  rw [isPermutation_iff_corank_eq_zero]
  have h := rank_add_corank f
  omega

theorem isSingular_iff_corank_ne_zero {S : Type u} [Finite S] {f : Transform S} :
    IsSingular f ↔ corank f ≠ 0 := by
  rw [IsSingular, isPermutation_iff_corank_eq_zero]

theorem isSingular_iff_rank_lt_card {S : Type u} [Finite S] {f : Transform S} :
    IsSingular f ↔ rank f < Nat.card S := by
  rw [IsSingular, isPermutation_iff_rank_eq_card]
  have h := rank_le_card f
  omega

theorem isSingular_iff_exists_merge {S : Type u} [Finite S] {f : Transform S} :
    IsSingular f ↔ ∃ s t : S, s ≠ t ∧ eval f s = eval f t := by
  rw [IsSingular, isPermutation_iff_injective, Function.Injective]
  push Not
  constructor
  · rintro ⟨s, t, hst, hne⟩
    exact ⟨s, t, hne, hst⟩
  · rintro ⟨s, t, hne, hst⟩
    exact ⟨s, t, hst, hne⟩

theorem isPermutation_of_isPermutation_mul_left {S : Type u} [Finite S] {f g : Transform S}
    (hfg : IsPermutation (f * g)) : IsPermutation f := by
  rw [isPermutation_iff_rank_eq_card] at hfg ⊢
  have h1 := rank_mul_le_left f g
  have h2 := rank_le_card f
  omega

theorem isPermutation_of_isPermutation_mul_right {S : Type u} [Finite S] {f g : Transform S}
    (hfg : IsPermutation (f * g)) : IsPermutation g := by
  rw [isPermutation_iff_rank_eq_card] at hfg ⊢
  have h1 := rank_mul_le_right f g
  have h2 := rank_le_card g
  omega

theorem isConstant_iff_rank_eq_one {S : Type u} [Nonempty S] {f : Transform S} :
    IsConstant f ↔ rank f = 1 := by
  rw [rank, Set.ncard_eq_one]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext y
    simp only [mem_imageSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl⟩
      exact hc s
    · rintro rfl
      obtain ⟨s₀⟩ := ‹Nonempty S›
      exact ⟨s₀, hc s₀⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, fun s ↦ ?_⟩
    have hs : eval f s ∈ imageSet f := ⟨s, rfl⟩
    rw [hc, Set.mem_singleton_iff] at hs
    exact hs

theorem isConstant_mul_left {S : Type u} {f g : Transform S} (hf : IsConstant f) :
    IsConstant (f * g) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨eval g c, fun s ↦ by rw [eval_mul, hc]⟩

theorem isConstant_mul_right {S : Type u} {f g : Transform S} (hg : IsConstant g) :
    IsConstant (f * g) := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun s ↦ by rw [eval_mul, hc]⟩

/-- Definition 2: a transformation monoid `M` on `S` is transitive if for every pair of states
`s, t ∈ S`, there exists `f ∈ M` such that `(s)f = t`. -/
def IsTransitive {S : Type u} (M : Submonoid (Transform S)) : Prop :=
  ∀ s t : S, ∃ f ∈ M, eval f s = t

/-- Definition 2: a transformation monoid `M` on `S` is synchronizing if `M` contains a constant
map. -/
def IsSynchronizing {S : Type u} (M : Submonoid (Transform S)) : Prop :=
  ∃ c ∈ M, IsConstant c

theorem isTransitive_iff {S : Type u} {M : Submonoid (Transform S)} :
    IsTransitive M ↔ ∀ s t : S, ∃ f ∈ M, eval f s = t :=
  Iff.rfl

theorem isSynchronizing_iff {S : Type u} {M : Submonoid (Transform S)} :
    IsSynchronizing M ↔ ∃ c ∈ M, IsConstant c :=
  Iff.rfl

/-- Definition 3: a monoidal semiautomaton `A = (S, X)` consists of a state set `S` and a set
of generating transformations `X ⊆ End_n(S)`. -/
@[ext]
structure MonoidalAutomaton (S : Type u) where
  /-- The set of generating transformations `X ⊆ End_n(S)`. -/
  generators : Set (Transform S)

/-- The transition monoid `⟨X⟩` of a monoidal semiautomaton `A = (S, X)`. -/
@[expose]
def MonoidalAutomaton.transitionMonoid {S : Type u} (A : MonoidalAutomaton S) :
    Submonoid (Transform S) :=
  Submonoid.closure A.generators

/-- The transition monoid of `MonoidalAutomaton.mk X` is `Submonoid.closure X`. -/
@[simp]
theorem MonoidalAutomaton.transitionMonoid_mk {S : Type u} (X : Set (Transform S)) :
    (MonoidalAutomaton.mk X).transitionMonoid = Submonoid.closure X := by
  rfl

/-- A monoidal semiautomaton is transitive if its transition monoid is transitive. -/
def MonoidalAutomaton.IsTransitive {S : Type u} (A : MonoidalAutomaton S) : Prop :=
  Papers.arxiv_2309_08321.IsTransitive A.transitionMonoid

/-- A monoidal semiautomaton is synchronizing if its transition monoid is synchronizing. -/
def MonoidalAutomaton.IsSynchronizing {S : Type u} (A : MonoidalAutomaton S) : Prop :=
  Papers.arxiv_2309_08321.IsSynchronizing A.transitionMonoid

theorem MonoidalAutomaton.isTransitive_iff {S : Type u} {A : MonoidalAutomaton S} :
    A.IsTransitive ↔ Papers.arxiv_2309_08321.IsTransitive A.transitionMonoid :=
  Iff.rfl

theorem MonoidalAutomaton.isSynchronizing_iff {S : Type u} {A : MonoidalAutomaton S} :
    A.IsSynchronizing ↔ Papers.arxiv_2309_08321.IsSynchronizing A.transitionMonoid :=
  Iff.rfl

/-- Membership in `Submonoid.closure X` characterized by products of lists over `X`. -/
theorem mem_closure_iff_exists_list {M : Type u} [Monoid M] {X : Set M} {f : M} :
    f ∈ Submonoid.closure X ↔ ∃ w : List M, (∀ x ∈ w, x ∈ X) ∧ w.prod = f := by
  constructor
  · intro hf
    refine Submonoid.closure_induction ?_ ?_ ?_ hf
    · intro x hx
      exact ⟨[x], fun y hy ↦ by simp only [List.mem_singleton] at hy; rwa [hy], List.prod_singleton⟩
    · exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
    · rintro x y _ _ ⟨wx, hwx, rfl⟩ ⟨wy, hwy, rfl⟩
      refine ⟨wx ++ wy, ?_, List.prod_append⟩
      intro z hz
      rw [List.mem_append] at hz
      exact hz.elim (hwx z) (hwy z)
  · rintro ⟨w, hw, rfl⟩
    exact Submonoid.list_prod_mem _ fun x hx ↦ Submonoid.subset_closure (hw x hx)

/-- The minimum length `l_X(f)` of a decomposition of `f` as a product of generators from `X`. -/
noncomputable def wordLength {M : Type u} [Monoid M] (X : Set M) (f : M) : ℕ :=
  sInf { n : ℕ | ∃ w : List M, (∀ x ∈ w, x ∈ X) ∧ w.prod = f ∧ w.length = n }

theorem wordLength_le_length {M : Type u} [Monoid M] {X : Set M} {w : List M}
    (hw : ∀ x ∈ w, x ∈ X) :
    wordLength X w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl, rfl⟩

theorem exists_list_of_mem_closure {M : Type u} [Monoid M] {X : Set M} {f : M}
    (hf : f ∈ Submonoid.closure X) :
    ∃ w : List M, (∀ x ∈ w, x ∈ X) ∧ w.prod = f ∧ w.length = wordLength X f := by
  obtain ⟨w, hw, rfl⟩ := mem_closure_iff_exists_list.mp hf
  have hne : { n : ℕ | ∃ u : List M, (∀ x ∈ u, x ∈ X) ∧ u.prod = w.prod ∧ u.length = n }.Nonempty :=
    ⟨w.length, w, hw, rfl, rfl⟩
  exact Nat.sInf_mem hne

@[simp]
theorem wordLength_one {M : Type u} [Monoid M] (X : Set M) :
    wordLength X (1 : M) = 0 :=
  Nat.eq_zero_of_le_zero (wordLength_le_length (w := []) fun _ h ↦ False.elim (List.not_mem_nil h))

theorem wordLength_le_one_of_mem {M : Type u} [Monoid M] {X : Set M} {x : M} (hx : x ∈ X) :
    wordLength X x ≤ 1 := by
  have h := wordLength_le_length (X := X) (w := [x]) (fun y hy ↦ by
    simp only [List.mem_singleton] at hy; rwa [hy])
  simpa only [List.prod_singleton, List.length_singleton] using h

theorem wordLength_pos_of_ne_one {M : Type u} [Monoid M] {X : Set M} {f : M}
    (hf : f ∈ Submonoid.closure X) (hne : f ≠ 1) :
    0 < wordLength X f := by
  obtain ⟨w, _, hprod, hlen⟩ := exists_list_of_mem_closure hf
  rcases w with _ | ⟨a, t⟩
  · exact absurd hprod.symm hne
  · simp only [List.length_cons] at hlen
    omega

theorem wordLength_anti {M : Type u} [Monoid M] {X Y : Set M} (hYX : Y ⊆ X) {f : M}
    (hf : f ∈ Submonoid.closure Y) :
    wordLength X f ≤ wordLength Y f := by
  obtain ⟨w, hw, hprod, hlen⟩ := exists_list_of_mem_closure hf
  rw [← hlen, ← hprod]
  exact wordLength_le_length fun x hx ↦ hYX (hw x hx)

/-- Equation (2): subadditivity of generator length, `l_X(f * g) ≤ l_X(f) + l_X(g)`. -/
theorem wordLength_mul_le {M : Type u} [Monoid M] {X : Set M} {f g : M}
    (hf : f ∈ Submonoid.closure X) (hg : g ∈ Submonoid.closure X) :
    wordLength X (f * g) ≤ wordLength X f + wordLength X g := by
  obtain ⟨wf, hwf, rfl, hlf⟩ := exists_list_of_mem_closure hf
  obtain ⟨wg, hwg, rfl, hlg⟩ := exists_list_of_mem_closure hg
  have hmem : ∀ x ∈ wf ++ wg, x ∈ X := fun x hx ↦ by
    rw [List.mem_append] at hx
    exact hx.elim (hwf x) (hwg x)
  calc
    wordLength X (wf.prod * wg.prod) = wordLength X (wf ++ wg).prod := by rw [List.prod_append]
    _ ≤ (wf ++ wg).length := wordLength_le_length hmem
    _ = wf.length + wg.length := List.length_append
    _ = wordLength X wf.prod + wordLength X wg.prod := by rw [hlf, hlg]

/-- A monoid isomorphism preserves generator word length. -/
theorem wordLength_map_mulEquiv {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (e : M ≃* N) (X : Set M) (f : M) :
    wordLength (e '' X) (e f) = wordLength X f := by
  unfold wordLength
  congr 1
  ext n
  constructor
  · rintro ⟨w, hw, hprod, hlen⟩
    refine ⟨w.map e.symm, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, rfl⟩ := hw y hy
      simpa only [MulEquiv.symm_apply_apply] using hz
    · rw [← map_list_prod e.symm, hprod, MulEquiv.symm_apply_apply]
    · rw [List.length_map, hlen]
  · rintro ⟨w, hw, hprod, hlen⟩
    refine ⟨w.map e, ?_, ?_, ?_⟩
    · intro y hy
      rw [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hw x hx, rfl⟩
    · rw [← map_list_prod e, hprod]
    · rw [List.length_map, hlen]

/-- The reset threshold `rt(A)` of a synchronizing monoidal semiautomaton `A = (S, X)`:
the minimum generator length of a constant map in `⟨X⟩`. -/
noncomputable def resetThreshold {S : Type u} (A : MonoidalAutomaton S) : ℕ :=
  sInf { n : ℕ | ∃ c ∈ A.transitionMonoid, IsConstant c ∧ wordLength A.generators c = n }

theorem resetThreshold_le {S : Type u} {A : MonoidalAutomaton S} {c : Transform S}
    (hc_mem : c ∈ A.transitionMonoid) (hc_const : IsConstant c) :
    resetThreshold A ≤ wordLength A.generators c :=
  Nat.sInf_le ⟨c, hc_mem, hc_const, rfl⟩

theorem exists_constant_wordLength_eq_resetThreshold {S : Type u} {A : MonoidalAutomaton S}
    (hsync : A.IsSynchronizing) :
    ∃ c ∈ A.transitionMonoid, IsConstant c ∧ wordLength A.generators c = resetThreshold A := by
  obtain ⟨c, hc_mem, hc_const⟩ := hsync
  have hne : { n : ℕ | ∃ c ∈ A.transitionMonoid, IsConstant c ∧
      wordLength A.generators c = n }.Nonempty :=
    ⟨wordLength A.generators c, c, hc_mem, hc_const, rfl⟩
  exact Nat.sInf_mem hne

/-- Equation (3): if `Y ⊆ X` and `(S, Y)` is synchronizing, then `rt(S, X) ≤ rt(S, Y)`. -/
theorem resetThreshold_anti {S : Type u} {X Y : Set (Transform S)} (hYX : Y ⊆ X)
    (hsync : (MonoidalAutomaton.mk Y).IsSynchronizing) :
    resetThreshold ⟨X⟩ ≤ resetThreshold ⟨Y⟩ := by
  obtain ⟨c, hc_mem, hc_const, hlen⟩ := exists_constant_wordLength_eq_resetThreshold hsync
  have hcX : c ∈ (MonoidalAutomaton.mk X).transitionMonoid :=
    Submonoid.closure_mono hYX hc_mem
  calc
    resetThreshold ⟨X⟩ ≤ wordLength X c := resetThreshold_le hcX hc_const
    _ ≤ wordLength Y c := wordLength_anti hYX hc_mem
    _ = resetThreshold ⟨Y⟩ := hlen

/-- Equation (4): the reset threshold `rt(M)` of a synchronizing transformation monoid `M` on `S`,
defined as the maximum of `rt(S, X)` over all generating sets `X ⊆ M` with `⟨X⟩ = M`. -/
noncomputable def monoidResetThreshold {S : Type u} (M : Submonoid (Transform S)) : ℕ :=
  sSup { n : ℕ | ∃ X : Set (Transform S), Submonoid.closure X = M ∧ resetThreshold ⟨X⟩ = n }

theorem resetThreshold_le_monoidResetThreshold {S : Type u} [Finite S]
    {M : Submonoid (Transform S)} {X : Set (Transform S)} (hX : Submonoid.closure X = M) :
    resetThreshold ⟨X⟩ ≤ monoidResetThreshold M := by
  have : Finite (Transform S) := Finite.of_equiv (S → S) MulOpposite.opEquiv
  apply le_csSup
  · have hfin : ({ n : ℕ | ∃ Y : Set (Transform S),
        Submonoid.closure Y = M ∧ resetThreshold ⟨Y⟩ = n }).Finite := by
      refine Set.Finite.subset (Set.Finite.image (fun Y : Set (Transform S) ↦ resetThreshold ⟨Y⟩)
        Set.finite_univ) ?_
      rintro n ⟨Y, _, rfl⟩
      exact ⟨Y, trivial, rfl⟩
    exact hfin.bddAbove
  · exact ⟨X, hX, rfl⟩

theorem monoidResetThreshold_le {S : Type u}
    {M : Submonoid (Transform S)} {k : ℕ}
    (hk : ∀ X : Set (Transform S), Submonoid.closure X = M → resetThreshold ⟨X⟩ ≤ k) :
    monoidResetThreshold M ≤ k := by
  apply csSup_le
  · exact ⟨resetThreshold ⟨(M : Set (Transform S))⟩, (M : Set (Transform S)),
      Submonoid.closure_eq M, rfl⟩
  · rintro n ⟨X, hX, rfl⟩
    exact hk X hX

/-- The reset threshold of a monoid with zero (Section 7): the maximum over all generating sets
`X` of `M` of the minimum length `l_X(0)` of the zero element. -/
noncomputable def zeroResetThreshold (M : Type u) [MonoidWithZero M] : ℕ :=
  sSup { n : ℕ | ∃ X : Set M, Submonoid.closure X = ⊤ ∧ wordLength X (0 : M) = n }

theorem wordLength_zero_le_zeroResetThreshold {M : Type u} [MonoidWithZero M] [Finite M]
    {X : Set M} (hX : Submonoid.closure X = ⊤) :
    wordLength X (0 : M) ≤ zeroResetThreshold M := by
  apply le_csSup
  · have hfin : ({ n : ℕ | ∃ Y : Set M, Submonoid.closure Y = ⊤ ∧
        wordLength Y (0 : M) = n }).Finite := by
      refine Set.Finite.subset (Set.Finite.image (fun Y : Set M ↦ wordLength Y (0 : M))
        Set.finite_univ) ?_
      rintro n ⟨Y, _, rfl⟩
      exact ⟨Y, trivial, rfl⟩
    exact hfin.bddAbove
  · exact ⟨X, hX, rfl⟩

theorem zeroResetThreshold_le {M : Type u} [MonoidWithZero M] {k : ℕ}
    (hk : ∀ X : Set M, Submonoid.closure X = ⊤ → wordLength X (0 : M) ≤ k) :
    zeroResetThreshold M ≤ k := by
  apply csSup_le
  · exact ⟨wordLength (Set.univ : Set M) 0, Set.univ, Submonoid.closure_univ, rfl⟩
  · rintro n ⟨X, hX, rfl⟩
    exact hk X hX

/-- Conjecture 1 (Černý conjecture for monoidal semiautomata): for every synchronizing monoidal
semiautomaton `A = (S, X)` on a finite nonempty state set `S`, `rt(A) ≤ (|S| - 1)^2`. -/
def CernyConjectureAutomata : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : MonoidalAutomaton (Fin n)),
    A.IsSynchronizing → resetThreshold A ≤ (n - 1) ^ 2

/-- Conjecture 2 (Černý conjecture for transformation monoids): for every synchronizing
transformation monoid `M` on a finite nonempty state set `S`, `rt(M) ≤ (|S| - 1)^2`. -/
def CernyConjectureMonoids : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (M : Submonoid (Transform (Fin n))),
    IsSynchronizing M → monoidResetThreshold M ≤ (n - 1) ^ 2

/-- Equivalence of Conjecture 1 and Conjecture 2 (Section 4). -/
theorem cernyConjectureAutomata_iff_monoids :
    CernyConjectureAutomata ↔ CernyConjectureMonoids := by
  constructor
  · intro hA n hn M hM
    refine monoidResetThreshold_le fun X hX ↦ ?_
    exact hA n hn ⟨X⟩ (by simpa only [MonoidalAutomaton.IsSynchronizing,
      MonoidalAutomaton.transitionMonoid, hX] using hM)
  · intro hM n hn A hA
    have hle := resetThreshold_le_monoidResetThreshold (M := A.transitionMonoid) (X := A.generators)
      rfl
    exact hle.trans (hM n hn A.transitionMonoid hA)

/-- A map `f` augments a subset `T ⊆ S` if `|(T)f⁻¹| > |T|` (Section 5). -/
def Augments {S : Type u} (f : Transform S) (T : Set S) : Prop :=
  T.ncard < (eval f ⁻¹' T).ncard

theorem augments_iff {S : Type u} {f : Transform S} {T : Set S} :
    Augments f T ↔ T.ncard < (eval f ⁻¹' T).ncard :=
  Iff.rfl

/-- A transformation monoid `M` on `S` is directable if every proper nonempty subset `∅ ⊂ T ⊂ S`
has an augmenting map in `M` (Section 5). -/
def IsDirectable {S : Type u} (M : Submonoid (Transform S)) : Prop :=
  ∀ T : Set S, T.Nonempty → T ≠ Set.univ → ∃ f ∈ M, Augments f T

theorem isDirectable_iff {S : Type u} {M : Submonoid (Transform S)} :
    IsDirectable M ↔ ∀ T : Set S, T.Nonempty → T ≠ Set.univ → ∃ f ∈ M, Augments f T :=
  Iff.rfl

/-- A monoidal semiautomaton is directable if its transition monoid is directable. -/
def MonoidalAutomaton.IsDirectable {S : Type u} (A : MonoidalAutomaton S) : Prop :=
  Papers.arxiv_2309_08321.IsDirectable A.transitionMonoid

theorem MonoidalAutomaton.isDirectable_iff {S : Type u} {A : MonoidalAutomaton S} :
    A.IsDirectable ↔ Papers.arxiv_2309_08321.IsDirectable A.transitionMonoid :=
  Iff.rfl

/-- The minimum generator length `at_A(T)` of a map in `⟨X⟩` augmenting `T` (Section 5). -/
noncomputable def augmentThresholdSet {S : Type u} (A : MonoidalAutomaton S) (T : Set S) : ℕ :=
  sInf { n : ℕ | ∃ f ∈ A.transitionMonoid, Augments f T ∧ wordLength A.generators f = n }

theorem augmentThresholdSet_le {S : Type u} {A : MonoidalAutomaton S} {T : Set S}
    {f : Transform S} (hf : f ∈ A.transitionMonoid) (haug : Augments f T) :
    augmentThresholdSet A T ≤ wordLength A.generators f :=
  Nat.sInf_le ⟨f, hf, haug, rfl⟩

theorem exists_augments_wordLength_eq {S : Type u} {A : MonoidalAutomaton S}
    (hdir : A.IsDirectable) {T : Set S} (hne : T.Nonempty) (hproper : T ≠ Set.univ) :
    ∃ f ∈ A.transitionMonoid, Augments f T ∧
      wordLength A.generators f = augmentThresholdSet A T := by
  obtain ⟨f, hf, haug⟩ := hdir T hne hproper
  have hS : { n : ℕ | ∃ g ∈ A.transitionMonoid, Augments g T ∧
      wordLength A.generators g = n }.Nonempty :=
    ⟨wordLength A.generators f, f, hf, haug, rfl⟩
  exact Nat.sInf_mem hS

/-- Equation (5): the augment threshold `at(A) = max { at_A(T) : ∅ ⊂ T ⊂ S }` of a directable
automaton `A = (S, X)`. -/
noncomputable def augmentThreshold {S : Type u} (A : MonoidalAutomaton S) : ℕ :=
  sSup { n : ℕ | ∃ T : Set S, T.Nonempty ∧ T ≠ Set.univ ∧ augmentThresholdSet A T = n }

theorem augmentThresholdSet_le_augmentThreshold {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} {T : Set S} (hne : T.Nonempty) (hproper : T ≠ Set.univ) :
    augmentThresholdSet A T ≤ augmentThreshold A := by
  apply le_csSup
  · have hfin : ({ n : ℕ | ∃ U : Set S, U.Nonempty ∧ U ≠ Set.univ ∧
        augmentThresholdSet A U = n }).Finite := by
      refine Set.Finite.subset
        (Set.Finite.image (augmentThresholdSet A) Set.finite_univ) ?_
      rintro n ⟨U, _, _, rfl⟩
      exact ⟨U, trivial, rfl⟩
    exact hfin.bddAbove
  · exact ⟨T, hne, hproper, rfl⟩

theorem augmentThreshold_le {S : Type u} {A : MonoidalAutomaton S} {k : ℕ}
    (hk : ∀ T : Set S, T.Nonempty → T ≠ Set.univ → augmentThresholdSet A T ≤ k) :
    augmentThreshold A ≤ k := by
  by_cases hne : ({ n : ℕ | ∃ T : Set S, T.Nonempty ∧ T ≠ Set.univ ∧
      augmentThresholdSet A T = n }).Nonempty
  · refine csSup_le hne ?_
    rintro n ⟨T, hTne, hTprop, rfl⟩
    exact hk T hTne hTprop
  · rw [augmentThreshold, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le k

end Papers.arxiv_2309_08321
