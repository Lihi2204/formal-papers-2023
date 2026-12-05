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

public import Papers.arxiv_2309_08321.Singular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# One-Point and Weakly Singular Automata

Second part of Section 6 of Rystsov and Szykuła, *Reset thresholds of transformation monoids*
(`arXiv:2309.08321`): one-point and weakly singular automata (Definition 4), the chain of
relations `π_m` (Eqs. (7)–(8)), complete reachability (Theorem 7), and quadratic reset threshold
bounds (Lemma 5, Corollary 6, Eq. (9), Lemma 8, Theorem 9, Corollary 10).

## Main definitions

- `IsOnePointAutomaton`, `IsWeaklySingularAutomaton`: Definition 4.
- `singularRelStep`, `singularRel`, `msc`: relations `π_m`, singular relation `π_A = (π_0)G`,
  and strong-connectivity threshold `msc(A)`.
- `IsReachable`, `IsCompletelyReachable`: reachable subsets and complete reachability.

## Main results

- `exists_augments_of_isStronglyConnected_singularRelStep` (Lemma 5) and
  `exists_augments_of_isStronglyConnected_singularRel` (Corollary 6).
- `isCompletelyReachable_of_isWeaklySingular` (Theorem 7): a weakly singular automaton with
  strongly connected `π_A` is completely reachable.
- `augmentThreshold_le_msc_add_one` (Eq. (9)): `at(A) ≤ msc(A) + 1`.
- `exists_cyclicPair_in_singularRelStep` (Lemma 8): existence of cyclic pairs in `π_{n-1}`.
- `msc_le_two_mul_card_sub_three` (Theorem 9): `msc(A) ≤ 2n - 3`.
- `resetThreshold_le_of_isOnePoint_transitive_stronglyConnected` (Corollary 10):
  `rt(A) ≤ 2(n - 1)(n - 2) + 1`.
-/

public section

namespace Papers.arxiv_2309_08321

universe u

section OnePointAutomata

/-- Definition 4: `A = (S, X)` is a one-point automaton with one-point singular `f` and
permutation generators `Y` if `X = {f} ∪ Y`. -/
def IsOnePointAutomaton {S : Type u} (A : MonoidalAutomaton S)
    (f : Transform S) (Y : Set (Transform S)) : Prop :=
  IsOnePointSingular f ∧ (∀ g ∈ Y, IsPermutation g) ∧ A.generators = insert f Y

theorem isOnePointAutomaton_iff {S : Type u} {A : MonoidalAutomaton S}
    {f : Transform S} {Y : Set (Transform S)} :
    IsOnePointAutomaton A f Y ↔
      IsOnePointSingular f ∧ (∀ g ∈ Y, IsPermutation g) ∧ A.generators = insert f Y :=
  Iff.rfl

/-- Definition 4: `A = (S, X)` is a weakly singular automaton if `X = {f} ∪ Y` with `f` a simple
singular and `Y` permutations. -/
def IsWeaklySingularAutomaton {S : Type u} (A : MonoidalAutomaton S)
    (f : Transform S) (Y : Set (Transform S)) : Prop :=
  IsSimpleSingular f ∧ (∀ g ∈ Y, IsPermutation g) ∧ A.generators = insert f Y

theorem isWeaklySingularAutomaton_iff {S : Type u} {A : MonoidalAutomaton S}
    {f : Transform S} {Y : Set (Transform S)} :
    IsWeaklySingularAutomaton A f Y ↔
      IsSimpleSingular f ∧ (∀ g ∈ Y, IsPermutation g) ∧ A.generators = insert f Y :=
  Iff.rfl

theorem IsWeaklySingularAutomaton.toIsOnePointAutomaton {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} {f : Transform S} {Y : Set (Transform S)}
    (hws : IsWeaklySingularAutomaton A f Y) :
    IsOnePointAutomaton A f Y :=
  let ⟨hf, hY, hgen⟩ := isWeaklySingularAutomaton_iff.mp hws
  isOnePointAutomaton_iff.mpr ⟨isOnePointSingular_of_isSimpleSingular hf, hY, hgen⟩

/-- Equation (7): the `m`-th relation `π_m = { ((e)g, (d_f)g) : e ∈ E_f, g ∈ ⟨Y⟩, l_Y(g) ≤ m }`
for a one-point automaton `(S, {f} ∪ Y)`. -/
def singularRelStep {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    (Y : Set (Transform S)) (m : ℕ) (u v : S) : Prop :=
  ∃ e ∈ coimageSet f, ∃ g ∈ Submonoid.closure Y,
    wordLength Y g ≤ m ∧ eval g e = u ∧ eval g (duplicateState hf) = v

theorem singularRelStep_iff {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    {Y : Set (Transform S)} {m : ℕ} {u v : S} :
    singularRelStep hf Y m u v ↔
      ∃ e ∈ coimageSet f, ∃ g ∈ Submonoid.closure Y,
        wordLength Y g ≤ m ∧ eval g e = u ∧ eval g (duplicateState hf) = v :=
  Iff.rfl

/-- The singular relation `π_A = (π_0)G = { ((e)g, (d_f)g) : e ∈ E_f, g ∈ ⟨Y⟩ }` of a one-point
automaton `(S, {f} ∪ Y)`. -/
def singularRel {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    (Y : Set (Transform S)) (u v : S) : Prop :=
  ∃ e ∈ coimageSet f, ∃ g ∈ Submonoid.closure Y,
    eval g e = u ∧ eval g (duplicateState hf) = v

theorem singularRel_iff {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    {Y : Set (Transform S)} {u v : S} :
    singularRel hf Y u v ↔
      ∃ e ∈ coimageSet f, ∃ g ∈ Submonoid.closure Y,
        eval g e = u ∧ eval g (duplicateState hf) = v :=
  Iff.rfl

/-- Base relation `π_0 = E_f × {d_f}`. -/
theorem singularRelStep_zero_iff {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    (Y : Set (Transform S)) (u v : S) :
    singularRelStep hf Y 0 u v ↔ u ∈ coimageSet f ∧ v = duplicateState hf := by
  constructor
  · rintro ⟨e, he, g, hgG, hlen, rfl, rfl⟩
    have hg1 : g = 1 := by
      by_contra hne
      have hpos := wordLength_pos_of_ne_one hgG hne
      omega
    subst hg1
    rw [eval_one, eval_one]
    exact ⟨he, rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u, hu, 1, Submonoid.one_mem _, by rw [wordLength_one], eval_one u,
      eval_one (duplicateState hf)⟩

/-- Equation (8): recurrence `π_{m+1} = (π_m)Y ∪ π_m`. -/
theorem singularRelStep_succ_iff {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    (Y : Set (Transform S)) (m : ℕ) (u v : S) :
    singularRelStep hf Y (m + 1) u v ↔
      relImage (singularRelStep hf Y m) Y u v ∨ singularRelStep hf Y m u v := by
  constructor
  · rintro ⟨e, he, g, hgG, hlen, rfl, rfl⟩
    by_cases hm : wordLength Y g ≤ m
    · exact Or.inr ⟨e, he, g, hgG, hm, rfl, rfl⟩
    · obtain ⟨w, hwY, hprod, hwlen⟩ := exists_list_of_mem_closure hgG
      have hw_ne : w ≠ [] := by
        intro hnil
        subst hnil
        simp only [List.length_nil] at hwlen
        omega
      set w' := w.dropLast
      set y := w.getLast hw_ne
      have hw_eq : w' ++ [y] = w := List.dropLast_append_getLast hw_ne
      have hw'Y : ∀ x ∈ w', x ∈ Y := fun x hx ↦
        hwY x (by rw [← hw_eq]; exact List.mem_append_left _ hx)
      have hyY : y ∈ Y :=
        hwY y (by rw [← hw_eq]; exact List.mem_append_right _ (List.mem_singleton_self y))
      have hw'_mem : w'.prod ∈ Submonoid.closure Y :=
        mem_closure_iff_exists_list.mpr ⟨w', hw'Y, rfl⟩
      have hw'_len : wordLength Y w'.prod ≤ m := by
        have h1 := wordLength_le_length hw'Y
        have hlen_split : w'.length + 1 = w.length := by
          have := congrArg List.length hw_eq
          simpa only [List.length_append, List.length_singleton] using this
        omega
      refine Or.inl (relImage_iff.mpr ⟨eval w'.prod e, eval w'.prod (duplicateState hf),
        ⟨e, he, w'.prod, hw'_mem, hw'_len, rfl, rfl⟩, y, hyY, ?_, ?_⟩)
      · rw [← hprod, ← hw_eq, List.prod_append, List.prod_singleton, eval_mul]
      · rw [← hprod, ← hw_eq, List.prod_append, List.prod_singleton, eval_mul]
  · rintro (himg | hprev)
    · obtain ⟨a, b, ⟨e, he, g, hgG, hlen, rfl, rfl⟩, y, hyY, rfl, rfl⟩ := relImage_iff.mp himg
      have hyG : y ∈ Submonoid.closure Y := Submonoid.subset_closure hyY
      refine ⟨e, he, g * y, Submonoid.mul_mem _ hgG hyG, ?_, eval_mul g y e,
        eval_mul g y (duplicateState hf)⟩
      have hmul := wordLength_mul_le hgG hyG
      have hy1 := wordLength_le_one_of_mem hyY
      omega
    · obtain ⟨e, he, g, hgG, hlen, rfl, rfl⟩ := hprev
      exact ⟨e, he, g, hgG, by omega, rfl, rfl⟩

theorem singularRelStep_mono {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    (Y : Set (Transform S)) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {u v : S}
    (h : singularRelStep hf Y m₁ u v) :
    singularRelStep hf Y m₂ u v :=
  let ⟨e, he, g, hg, hlen, hu, hv⟩ := h
  ⟨e, he, g, hg, hlen.trans hle, hu, hv⟩

theorem singularRelStep_le_singularRel {S : Type u} {f : Transform S}
    (hf : IsOnePointSingular f) (Y : Set (Transform S)) (m : ℕ) {u v : S}
    (h : singularRelStep hf Y m u v) :
    singularRel hf Y u v :=
  let ⟨e, he, g, hg, _, hu, hv⟩ := h
  ⟨e, he, g, hg, hu, hv⟩

/-- The singular relation `π_m` is irreflexive when `Y` consists of permutations. -/
theorem singularRelStep_ne {S : Type u} [Finite S] {f : Transform S}
    (hf : IsOnePointSingular f) {Y : Set (Transform S)} (hY : ∀ g ∈ Y, IsPermutation g)
    {m : ℕ} {u v : S} (h : singularRelStep hf Y m u v) :
    u ≠ v := by
  obtain ⟨e, he, g, hgG, _, rfl, rfl⟩ := h
  intro heq
  have hinj := (isPermutation_iff.mp
    ((isPermSubmonoid_iff.mp (isPermSubmonoid_closure hY)) g hgG)).1
  have hed : e = duplicateState hf := hinj heq
  rw [hed, coimageSet_eq_compl_imageSet, Set.mem_compl_iff] at he
  exact he (duplicateState_mem_imageSet hf)

/-- Walking along a path from `a ∉ T` to `b ∈ T` must cross an arc `(u, v)` with `u ∉ T`
and `v ∈ T`. -/
private theorem exists_crossing_arc {S : Type u} {ρ : S → S → Prop} {T : Set S}
    {a b : S} (hpath : Relation.ReflTransGen ρ a b) (ha : a ∉ T) (hb : b ∈ T) :
    ∃ u v : S, ρ u v ∧ u ∉ T ∧ v ∈ T := by
  induction hpath with
  | refl => exact absurd hb ha
  | @tail x y _ hxy ih =>
    by_cases hx : x ∈ T
    · exact ih hx
    · exact ⟨x, y, hxy, hx, hb⟩

/-- Lemma 5: if `π_m` is strongly connected for a one-point automaton `A = (S, {f} ∪ Y)`,
then for every proper nonempty subset `T ⊂ S`, there exists `g ∈ ⟨Y⟩` with `l_Y(g) ≤ m` such that
`f * g` augments `T`. -/
theorem exists_augments_of_isStronglyConnected_singularRelStep {S : Type u} [Finite S]
    {f : Transform S} (hf : IsOnePointSingular f) {Y : Set (Transform S)}
    (hY : ∀ g ∈ Y, IsPermutation g) {m : ℕ}
    (hsc : IsStronglyConnected (singularRelStep hf Y m))
    {T : Set S} (hTne : T.Nonempty) (hTuniv : T ≠ Set.univ) :
    ∃ g ∈ Submonoid.closure Y, wordLength Y g ≤ m ∧ Augments (f * g) T := by
  obtain ⟨b, hbT⟩ := hTne
  obtain ⟨a, haT⟩ : ∃ a : S, a ∉ T := by
    by_contra hall
    push Not at hall
    apply hTuniv
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩
  obtain ⟨u, v, huv, huT, hvT⟩ :=
    exists_crossing_arc ((isStronglyConnected_iff.mp hsc) a b) haT hbT
  obtain ⟨e, he_co, g, hgG, hglen, rfl, rfl⟩ := (singularRelStep_iff hf).mp huv
  have hg_perm : IsPermutation g := (isPermSubmonoid_iff.mp (isPermSubmonoid_closure hY)) g hgG
  have hd_pre : duplicateState hf ∈ eval g ⁻¹' T := hvT
  have hco_not : ¬ coimageSet f ⊆ eval g ⁻¹' T := fun hsub ↦ huT (hsub he_co)
  have haug_f : Augments f (eval g ⁻¹' T) := augments_of_isOnePointSingular hf hd_pre hco_not
  refine ⟨g, hgG, hglen, ?_⟩
  rw [augments_iff, preimage_mul]
  rw [augments_iff, ncard_preimage_eq_of_isPermutation hg_perm] at haug_f
  exact haug_f

/-- Corollary 6: if the singular relation `π_A` of a one-point automaton `A = (S, {f} ∪ Y)`
is strongly connected, then every proper nonempty subset `T ⊂ S` has an augmenting map of the form
`f * g` with `g ∈ ⟨Y⟩`. -/
theorem exists_augments_of_isStronglyConnected_singularRel {S : Type u} [Finite S]
    {f : Transform S} (hf : IsOnePointSingular f) {Y : Set (Transform S)}
    (hY : ∀ g ∈ Y, IsPermutation g)
    (hsc : IsStronglyConnected (singularRel hf Y))
    {T : Set S} (hTne : T.Nonempty) (hTuniv : T ≠ Set.univ) :
    ∃ g ∈ Submonoid.closure Y, Augments (f * g) T := by
  obtain ⟨b, hbT⟩ := hTne
  obtain ⟨a, haT⟩ : ∃ a : S, a ∉ T := by
    by_contra hall
    push Not at hall
    apply hTuniv
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩
  obtain ⟨u, v, huv, huT, hvT⟩ :=
    exists_crossing_arc ((isStronglyConnected_iff.mp hsc) a b) haT hbT
  obtain ⟨e, he_co, g, hgG, rfl, rfl⟩ := (singularRel_iff hf).mp huv
  have hg_perm : IsPermutation g := (isPermSubmonoid_iff.mp (isPermSubmonoid_closure hY)) g hgG
  have hd_pre : duplicateState hf ∈ eval g ⁻¹' T := hvT
  have hco_not : ¬ coimageSet f ⊆ eval g ⁻¹' T := fun hsub ↦ huT (hsub he_co)
  have haug_f : Augments f (eval g ⁻¹' T) := augments_of_isOnePointSingular hf hd_pre hco_not
  refine ⟨g, hgG, ?_⟩
  rw [augments_iff, preimage_mul]
  rw [augments_iff, ncard_preimage_eq_of_isPermutation hg_perm] at haug_f
  exact haug_f

/-- A one-point automaton with strongly connected `π_A` is directable. -/
theorem isDirectable_of_isStronglyConnected_singularRel {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} {f : Transform S} {Y : Set (Transform S)}
    (hop : IsOnePointAutomaton A f Y)
    (hsc : IsStronglyConnected (singularRel (isOnePointAutomaton_iff.mp hop).1 Y)) :
    A.IsDirectable := by
  obtain ⟨hf, hY, hgen⟩ := isOnePointAutomaton_iff.mp hop
  rw [MonoidalAutomaton.isDirectable_iff, isDirectable_iff]
  intro T hTne hTuniv
  obtain ⟨g, hgG, haug⟩ := exists_augments_of_isStronglyConnected_singularRel hf hY hsc hTne hTuniv
  have hfM : f ∈ A.transitionMonoid :=
    Submonoid.subset_closure (by rw [hgen]; exact Set.mem_insert f Y)
  have hgM : g ∈ A.transitionMonoid :=
    Submonoid.closure_mono (by rw [hgen]; exact Set.subset_insert f Y) hgG
  exact ⟨f * g, A.transitionMonoid.mul_mem hfM hgM, haug⟩

/-- A subset `T ⊆ S` is reachable in `A` if `T = im(h)` for some `h ∈ ⟨X⟩` (Section 6). -/
def IsReachable {S : Type u} (A : MonoidalAutomaton S) (T : Set S) : Prop :=
  ∃ h ∈ A.transitionMonoid, imageSet h = T

theorem isReachable_iff {S : Type u} {A : MonoidalAutomaton S} {T : Set S} :
    IsReachable A T ↔ ∃ h ∈ A.transitionMonoid, imageSet h = T :=
  Iff.rfl

/-- An automaton `A = (S, X)` is completely reachable if every nonempty subset `T ⊆ S` is
reachable (Section 6). -/
def IsCompletelyReachable {S : Type u} (A : MonoidalAutomaton S) : Prop :=
  ∀ T : Set S, T.Nonempty → IsReachable A T

theorem isCompletelyReachable_iff {S : Type u} {A : MonoidalAutomaton S} :
    IsCompletelyReachable A ↔ ∀ T : Set S, T.Nonempty → IsReachable A T :=
  Iff.rfl

private theorem preimage_ncard_le_add_one_of_isSimpleSingular {S : Type u} [Finite S]
    {f : Transform S} (hf : IsSimpleSingular f) (V : Set S) :
    (eval f ⁻¹' V).ncard ≤ V.ncard + 1 := by
  classical
  have hop := isOnePointSingular_of_isSimpleSingular hf
  have hk2 : (eval f ⁻¹' ({duplicateState hop} : Set S)).ncard = 2 := by
    have h := corank_add_one_eq_ncard_preimage_duplicateState hop
    rw [isSimpleSingular_iff] at hf
    omega
  rw [ncard_preimage_eq_sum_fibers f V]
  have hV_fin := Set.toFinite V
  by_cases hd : duplicateState hop ∈ V
  · have hd_mem : duplicateState hop ∈ hV_fin.toFinset := (Set.Finite.mem_toFinset hV_fin).mpr hd
    rw [← Finset.add_sum_erase _ _ hd_mem, hk2]
    have hrest : ∑ y ∈ hV_fin.toFinset.erase (duplicateState hop),
          (eval f ⁻¹' ({y} : Set S)).ncard ≤
        (hV_fin.toFinset.erase (duplicateState hop)).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [Finset.mem_erase] at hy
      by_cases him : y ∈ imageSet f
      · exact le_of_eq (ncard_preimage_singleton_of_mem_injectiveStates hop
          ((mem_injectiveStates_iff hop).mpr ⟨him, hy.1⟩))
      · rw [ncard_preimage_singleton_of_mem_coimageSet
          (by rw [coimageSet_eq_compl_imageSet]; exact him)]
        exact Nat.zero_le 1
    have hcard_er : (hV_fin.toFinset.erase (duplicateState hop)).card + 1 = V.ncard := by
      rw [Finset.card_erase_of_mem hd_mem, Set.ncard_eq_toFinset_card _ hV_fin]
      have hpos : 0 < hV_fin.toFinset.card := Finset.card_pos.mpr ⟨duplicateState hop, hd_mem⟩
      omega
    omega
  · have hsum_le : ∑ y ∈ hV_fin.toFinset, (eval f ⁻¹' ({y} : Set S)).ncard ≤
        hV_fin.toFinset.card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [Set.Finite.mem_toFinset] at hy
      have hne : y ≠ duplicateState hop := fun h ↦ hd (h ▸ hy)
      by_cases him : y ∈ imageSet f
      · exact le_of_eq (ncard_preimage_singleton_of_mem_injectiveStates hop
          ((mem_injectiveStates_iff hop).mpr ⟨him, hne⟩))
      · rw [ncard_preimage_singleton_of_mem_coimageSet
          (by rw [coimageSet_eq_compl_imageSet]; exact him)]
        exact Nat.zero_le 1
    rw [Set.ncard_eq_toFinset_card _ hV_fin]
    omega

private theorem subset_imageSet_of_augments_of_isSimpleSingular {S : Type u} [Finite S]
    {f : Transform S} (hf : IsSimpleSingular f) {V : Set S} (haug : Augments f V) :
    V ⊆ imageSet f := by
  classical
  intro e heV
  by_contra he_notim
  have he_co : e ∈ coimageSet f := by
    rw [coimageSet_eq_compl_imageSet]
    exact he_notim
  have hpre_eq : eval f ⁻¹' V = eval f ⁻¹' (V \ {e}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hx
      refine ⟨hx, fun hxe ↦ ?_⟩
      exact (mem_coimageSet_iff.mp he_co x) hxe
    · exact fun hx ↦ hx.1
  have hle := preimage_ncard_le_add_one_of_isSimpleSingular hf (V \ {e})
  have hsdiff := Set.ncard_sdiff_singleton_add_one heV (Set.toFinite V)
  rw [augments_iff, hpre_eq] at haug
  omega

/-- Theorem 7: every weakly singular automaton `A = (S, {f} ∪ Y)` with strongly connected
singular relation `π_A` is completely reachable. -/
theorem isCompletelyReachable_of_isWeaklySingular {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} {f : Transform S} {Y : Set (Transform S)}
    (hws : IsWeaklySingularAutomaton A f Y)
    (hsc : IsStronglyConnected
      (singularRel (isOnePointAutomaton_iff.mp hws.toIsOnePointAutomaton).1 Y)) :
    IsCompletelyReachable A := by
  obtain ⟨hf_simple, hY, hgen⟩ := isWeaklySingularAutomaton_iff.mp hws
  have hop := isOnePointSingular_of_isSimpleSingular hf_simple
  have hsc' : IsStronglyConnected (singularRel hop Y) := hsc
  have hstep : ∀ k : ℕ, ∀ T : Set S, T.Nonempty → Nat.card S - T.ncard = k → IsReachable A T := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro T hTne hk
      by_cases hTuniv : T = Set.univ
      · exact isReachable_iff.mpr ⟨1, A.transitionMonoid.one_mem, by rw [imageSet_one, hTuniv]⟩
      · obtain ⟨g, hgG, haug⟩ :=
          exists_augments_of_isStronglyConnected_singularRel hop hY hsc' hTne hTuniv
        have hg_perm : IsPermutation g :=
          (isPermSubmonoid_iff.mp (isPermSubmonoid_closure hY)) g hgG
        set V := eval g ⁻¹' T
        set U := eval f ⁻¹' V
        have hV_card : V.ncard = T.ncard := ncard_preimage_eq_of_isPermutation hg_perm T
        have haug_f : Augments f V := by
          rw [augments_iff, preimage_mul] at haug
          rw [augments_iff, hV_card]
          exact haug
        have hU_gt : T.ncard < U.ncard := by
          rw [augments_iff, hV_card] at haug_f
          exact haug_f
        have hT_lt : T.ncard < Nat.card S := by
          have hle := Set.ncard_le_card T
          have hne : T.ncard ≠ Nat.card S := by
            intro heq
            apply hTuniv
            exact Set.eq_of_subset_of_ncard_le (Set.subset_univ T)
              (by rw [Set.ncard_univ, heq]) (Set.toFinite _)
          omega
        have hU_ne : U.Nonempty := by
          rw [← Set.ncard_pos (Set.toFinite _)]
          have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hTne
          omega
        have hlt : Nat.card S - U.ncard < k := by omega
        obtain ⟨h, hhM, hh_im⟩ := isReachable_iff.mp (ih _ hlt U hU_ne rfl)
        have hV_sub : V ⊆ imageSet f :=
          subset_imageSet_of_augments_of_isSimpleSingular hf_simple haug_f
        have hUf : eval f '' U = V := by
          ext y
          simp only [Set.mem_image, U, Set.mem_preimage]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact hx
          · intro hyV
            obtain ⟨x, hx⟩ := mem_imageSet_iff.mp (hV_sub hyV)
            exact ⟨x, hx.symm ▸ hyV, hx⟩
        have hVg : eval g '' V = T := by
          have hbij := isPermutation_iff.mp hg_perm
          exact Set.image_preimage_eq T hbij.2
        have hfM : f ∈ A.transitionMonoid :=
          Submonoid.subset_closure (by rw [hgen]; exact Set.mem_insert f Y)
        have hgM : g ∈ A.transitionMonoid :=
          Submonoid.closure_mono (by rw [hgen]; exact Set.subset_insert f Y) hgG
        refine isReachable_iff.mpr ⟨h * f * g,
          A.transitionMonoid.mul_mem (A.transitionMonoid.mul_mem hhM hfM) hgM, ?_⟩
        rw [imageSet_mul, imageSet_mul, hh_im, hUf, hVg]
  rw [isCompletelyReachable_iff]
  intro T hTne
  exact hstep (Nat.card S - T.ncard) T hTne rfl

/-- The minimum `m` such that `π_m` is strongly connected, denoted `msc(A)` (Section 6). -/
noncomputable def msc {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    (Y : Set (Transform S)) : ℕ :=
  sInf { m : ℕ | IsStronglyConnected (singularRelStep hf Y m) }

theorem msc_le {S : Type u} {f : Transform S} (hf : IsOnePointSingular f)
    {Y : Set (Transform S)} {m : ℕ}
    (hsc : IsStronglyConnected (singularRelStep hf Y m)) :
    msc hf Y ≤ m :=
  Nat.sInf_le hsc

theorem isStronglyConnected_singularRelStep_msc {S : Type u} [Finite S]
    {f : Transform S} (hf : IsOnePointSingular f) {Y : Set (Transform S)}
    (hsc : IsStronglyConnected (singularRel hf Y)) :
    IsStronglyConnected (singularRelStep hf Y (msc hf Y)) := by
  classical
  have : Finite (Transform S) := Finite.of_equiv (S → S) MulOpposite.opEquiv
  set Gset : Set (Transform S) := (Submonoid.closure Y : Set (Transform S))
  set M := (Set.toFinite Gset).toFinset.sup (wordLength Y)
  have hle_M : ∀ u v, singularRel hf Y u v → singularRelStep hf Y M u v := by
    rintro u v ⟨e, he, g, hgG, rfl, rfl⟩
    refine ⟨e, he, g, hgG, ?_, rfl, rfl⟩
    exact Finset.le_sup (f := wordLength Y) ((Set.Finite.mem_toFinset (Set.toFinite Gset)).mpr hgG)
  have hscM : IsStronglyConnected (singularRelStep hf Y M) :=
    isStronglyConnected_mono hle_M hsc
  exact Nat.sInf_mem (s := { m : ℕ | IsStronglyConnected (singularRelStep hf Y m) }) ⟨M, hscM⟩

/-- Equation (9): for a one-point automaton `A = (S, {f} ∪ Y)` with strongly connected `π_A`,
`at(A) ≤ msc(A) + 1`. -/
theorem augmentThreshold_le_msc_add_one {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} {f : Transform S} {Y : Set (Transform S)}
    (hop : IsOnePointAutomaton A f Y)
    (hsc : IsStronglyConnected (singularRel (isOnePointAutomaton_iff.mp hop).1 Y)) :
    augmentThreshold A ≤ msc (isOnePointAutomaton_iff.mp hop).1 Y + 1 := by
  obtain ⟨hf, hY, hgen⟩ := isOnePointAutomaton_iff.mp hop
  have hsc_msc := isStronglyConnected_singularRelStep_msc hf hsc
  refine augmentThreshold_le fun T hTne hTuniv ↦ ?_
  obtain ⟨g, hgG, hglen, haug⟩ :=
    exists_augments_of_isStronglyConnected_singularRelStep hf hY hsc_msc hTne hTuniv
  have hfX : f ∈ A.generators := by
    rw [hgen]
    exact Set.mem_insert f Y
  have hYX : Y ⊆ A.generators := by
    rw [hgen]
    exact Set.subset_insert f Y
  have hfM : f ∈ A.transitionMonoid := Submonoid.subset_closure hfX
  have hgM : g ∈ A.transitionMonoid := Submonoid.closure_mono hYX hgG
  calc
    augmentThresholdSet A T ≤ wordLength A.generators (f * g) :=
        augmentThresholdSet_le (A.transitionMonoid.mul_mem hfM hgM) haug
    _ ≤ wordLength A.generators f + wordLength A.generators g := wordLength_mul_le hfM hgM
    _ ≤ 1 + wordLength Y g :=
        Nat.add_le_add (wordLength_le_one_of_mem hfX) (wordLength_anti hYX hgG)
    _ ≤ msc hf Y + 1 := by omega

/-- In a transitive submonoid `⟨Y⟩` on a finite state set `S`, any state can be reached from any
other state by a word of length at most `|S| - 1`. -/
private theorem exists_wordLength_le_card_sub_one_of_isTransitive {S : Type u} [Finite S]
    {Y : Set (Transform S)} (htrans : IsTransitive (Submonoid.closure Y)) (s t : S) :
    ∃ g ∈ Submonoid.closure Y, wordLength Y g ≤ Nat.card S - 1 ∧ eval g s = t := by
  classical
  have := Fintype.ofFinite S
  have hex : ∃ n : ℕ, ∃ w : List (Transform S), (∀ x ∈ w, x ∈ Y) ∧
      eval w.prod s = t ∧ w.length = n := by
    obtain ⟨g, hgG, hgs⟩ := (isTransitive_iff.mp htrans) s t
    obtain ⟨w, hwY, rfl, _⟩ := exists_list_of_mem_closure hgG
    exact ⟨w.length, w, hwY, hgs, rfl⟩
  set n := Nat.find hex
  obtain ⟨w, hwY, hws, hwlen⟩ := Nat.find_spec hex
  have hn_le : n ≤ Nat.card S - 1 := by
    by_contra hgt
    have hcard_lt : Fintype.card S < n + 1 := by
      rw [Nat.card_eq_fintype_card] at hgt
      omega
    let pos : Fin (n + 1) → S := fun i ↦ eval (w.take i.val).prod s
    have hnotinj : ¬ Function.Injective pos := by
      intro hinj
      have := Fintype.card_le_of_injective pos hinj
      simp only [Fintype.card_fin] at this
      omega
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
    have hcut : ∀ a b : Fin (n + 1), a.val < b.val → pos a = pos b → False := by
      intro a b hab hpos_eq
      set w' := w.take a.val ++ w.drop b.val
      have hw'Y : ∀ x ∈ w', x ∈ Y := by
        intro x hx
        rw [List.mem_append] at hx
        exact hx.elim (fun h ↦ hwY x (List.mem_of_mem_take h))
          (fun h ↦ hwY x (List.mem_of_mem_drop h))
      have hw'eval : eval w'.prod s = t := by
        have hsplit : w = w.take b.val ++ w.drop b.val := (List.take_append_drop b.val w).symm
        calc
          eval w'.prod s = eval (w.drop b.val).prod (eval (w.take a.val).prod s) := by
            rw [List.prod_append, eval_mul]
          _ = eval (w.drop b.val).prod (eval (w.take b.val).prod s) := by
            exact congrArg (eval (w.drop b.val).prod) hpos_eq
          _ = eval w.prod s := by conv_rhs => rw [hsplit, List.prod_append, eval_mul]
          _ = t := hws
      have hw'len : w'.length < n := by
        have ha_le : a.val ≤ w.length := by omega
        have hb_le : b.val ≤ w.length := by omega
        simp only [w', List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left ha_le]
        omega
      exact Nat.find_min hex hw'len ⟨w', hw'Y, hw'eval, rfl⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt'
    · exact hcut i j hlt hij_eq
    · exact hcut j i hgt' hij_eq.symm
  refine ⟨w.prod, mem_closure_iff_exists_list.mpr ⟨w, hwY, rfl⟩, ?_, hws⟩
  calc
    wordLength Y w.prod ≤ w.length := wordLength_le_length hwY
    _ = n := hwlen
    _ ≤ Nat.card S - 1 := hn_le

/-- Lemma 8: for a one-point automaton `A = (S, {f} ∪ Y)` with `n` states and transitive group
`G = ⟨Y⟩`, for every excluded state `e ∈ coim(f)` there exists `g ∈ G` with `l_Y(g) ≤ n - 1`
such that `((e)g, (d_f)g)` is a cyclic pair in `π_{n-1}`. -/
theorem exists_cyclicPair_in_singularRelStep {S : Type u} [Finite S]
    {f : Transform S} (hf : IsOnePointSingular f) {Y : Set (Transform S)}
    (htrans : IsTransitive (Submonoid.closure Y))
    {e : S} (he : e ∈ coimageSet f) :
    ∃ g ∈ Submonoid.closure Y, wordLength Y g ≤ Nat.card S - 1 ∧
      IsCyclicPair (singularRelStep hf Y (Nat.card S - 1))
        (eval g e) (eval g (duplicateState hf)) := by
  classical
  have := Fintype.ofFinite S
  have hstep : ∀ s : S, ∃ g ∈ Submonoid.closure Y,
      wordLength Y g ≤ Nat.card S - 1 ∧ eval g e = s :=
    fun s ↦ exists_wordLength_le_card_sub_one_of_isTransitive htrans e s
  let stepG : S → Transform S := fun s ↦ (hstep s).choose
  have hstepG_mem : ∀ s, stepG s ∈ Submonoid.closure Y := fun s ↦ (hstep s).choose_spec.1
  have hstepG_len : ∀ s, wordLength Y (stepG s) ≤ Nat.card S - 1 :=
    fun s ↦ (hstep s).choose_spec.2.1
  have hstepG_eq : ∀ s, eval (stepG s) e = s := fun s ↦ (hstep s).choose_spec.2.2
  let nxt : S → S := fun s ↦ eval (stepG s) (duplicateState hf)
  have hnxt_rel : ∀ s : S, singularRelStep hf Y (Nat.card S - 1) s (nxt s) := by
    intro s
    exact (singularRelStep_iff hf).mpr
      ⟨e, he, stepG s, hstepG_mem s, hstepG_len s, hstepG_eq s, rfl⟩
  let walk : ℕ → S := fun k ↦ nxt^[k] e
  have hwalk_path : ∀ a b : ℕ, a ≤ b →
      Relation.ReflTransGen (singularRelStep hf Y (Nat.card S - 1)) (walk a) (walk b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simpa only [walk, ← Nat.add_assoc, Function.iterate_succ_apply'] using
        hnxt_rel (nxt^[a + d] e)
  have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card S + 1) ↦ walk i.val) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hpair : ∃ a b : ℕ, a < b ∧ walk a = walk b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, hij_eq⟩
    · exact ⟨j.val, i.val, hgt, hij_eq.symm⟩
  obtain ⟨a, b, hab, hwb⟩ := hpair
  refine ⟨stepG (walk a), hstepG_mem (walk a), hstepG_len (walk a), ?_⟩
  rw [isCyclicPair_iff, hstepG_eq (walk a)]
  refine ⟨hnxt_rel (walk a), ?_⟩
  have hpath : Relation.ReflTransGen (singularRelStep hf Y (Nat.card S - 1))
      (walk (a + 1)) (walk b) := hwalk_path (a + 1) b hab
  rw [← hwb] at hpath
  simpa only [walk, Function.iterate_succ_apply'] using hpath

/-- Setoid of strongly connected components for a cyclic relation `ρ`. -/
private def sccSetoid {S : Type u} {ρ : S → S → Prop} (hρ : IsCyclicRel ρ) : Setoid S :=
  ⟨Relation.ReflTransGen ρ, equivalence_reflTransGen_of_isCyclicRel hρ⟩

/-- Number of strongly connected components of a cyclic relation `ρ`. -/
private noncomputable def sccCount {S : Type u} {ρ : S → S → Prop} (hρ : IsCyclicRel ρ) : ℕ :=
  Nat.card (Quotient (sccSetoid hρ))

private theorem one_le_sccCount {S : Type u} [Finite S] [Nonempty S]
    {ρ : S → S → Prop} (hρ : IsCyclicRel ρ) :
    1 ≤ sccCount hρ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty (Quotient (sccSetoid hρ)) := ⟨Quotient.mk (sccSetoid hρ) s₀⟩
  have : Finite (Quotient (sccSetoid hρ)) := Quotient.finite (sccSetoid hρ)
  exact Nat.card_pos

private theorem sccCount_eq_one_iff {S : Type u} [Finite S] [Nonempty S]
    {ρ : S → S → Prop} (hρ : IsCyclicRel ρ) :
    sccCount hρ = 1 ↔ IsStronglyConnected ρ := by
  have : Finite (Quotient (sccSetoid hρ)) := Quotient.finite (sccSetoid hρ)
  constructor
  · intro h1
    rw [isStronglyConnected_iff]
    intro u v
    have hle1 : Nat.card (Quotient (sccSetoid hρ)) ≤ 1 := by
      rw [sccCount] at h1
      omega
    have heq : Quotient.mk (sccSetoid hρ) u = Quotient.mk (sccSetoid hρ) v := by
      by_contra hne
      have h2 := Set.ncard_le_ncard
        (s := ({Quotient.mk (sccSetoid hρ) u, Quotient.mk (sccSetoid hρ) v} :
          Set (Quotient (sccSetoid hρ))))
        (t := Set.univ) (Set.subset_univ _) (Set.toFinite _)
      rw [Set.ncard_pair hne, Set.ncard_univ] at h2
      omega
    exact Quotient.exact heq
  · intro hsc
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hsub : Subsingleton (Quotient (sccSetoid hρ)) := by
      refine ⟨fun x y ↦ ?_⟩
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b => exact Quotient.sound ((isStronglyConnected_iff.mp hsc) a b)
    have hle : Nat.card (Quotient (sccSetoid hρ)) ≤ 1 := by
      rw [← Set.ncard_univ]
      have huniv : (Set.univ : Set (Quotient (sccSetoid hρ))) =
          {Quotient.mk (sccSetoid hρ) s₀} := by
        ext x
        simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
        exact Subsingleton.elim x _
      rw [huniv, Set.ncard_singleton]
    have hge := one_le_sccCount hρ
    rw [sccCount] at hge ⊢
    omega

private theorem sccCount_le_card_sub_one_of_edge {S : Type u} [Finite S]
    {ρ : S → S → Prop} (hρ : IsCyclicRel ρ) {u v : S} (huv : ρ u v) (hne : u ≠ v) :
    sccCount hρ ≤ Nat.card S - 1 := by
  have : Finite (Quotient (sccSetoid hρ)) := Quotient.finite (sccSetoid hρ)
  have hsurj : Function.Surjective (Quotient.mk (sccSetoid hρ)) := Quotient.mk_surjective
  have hlt : Nat.card (Quotient (sccSetoid hρ)) < Nat.card S := by
    have h1 : (Set.range (Quotient.mk (sccSetoid hρ))).ncard =
        Nat.card (Quotient (sccSetoid hρ)) := by
      rw [Set.range_eq_univ.mpr hsurj, Set.ncard_univ]
    have hsub : Set.range (Quotient.mk (sccSetoid hρ)) =
        (Quotient.mk (sccSetoid hρ)) '' (Set.univ \ {v}) := by
      ext q
      simp only [Set.mem_range, Set.mem_image, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hxv : x = v
        · subst hxv
          exact ⟨u, hne, Quotient.sound (Relation.ReflTransGen.single huv)⟩
        · exact ⟨x, hxv, rfl⟩
      · rintro ⟨x, _, rfl⟩
        exact ⟨x, rfl⟩
    have hle1 : (Set.range (Quotient.mk (sccSetoid hρ))).ncard ≤
        (Set.univ \ ({v} : Set S)).ncard := by
      rw [hsub]
      exact Set.ncard_image_le (Set.toFinite _)
    have hlt2 : (Set.univ \ ({v} : Set S)).ncard < (Set.univ : Set S).ncard :=
      Set.ncard_sdiff_singleton_lt_of_mem (Set.mem_univ v) (Set.toFinite _)
    rw [Set.ncard_univ] at hlt2
    omega
  rw [sccCount]
  omega

private theorem sccCount_le_of_le {S : Type u} [Finite S]
    {ρ₁ ρ₂ : S → S → Prop} (hρ₁ : IsCyclicRel ρ₁) (hρ₂ : IsCyclicRel ρ₂)
    (hle : ∀ u v, ρ₁ u v → ρ₂ u v) :
    sccCount hρ₂ ≤ sccCount hρ₁ := by
  have : Finite (Quotient (sccSetoid hρ₁)) := Quotient.finite (sccSetoid hρ₁)
  have : Finite (Quotient (sccSetoid hρ₂)) := Quotient.finite (sccSetoid hρ₂)
  let φ : Quotient (sccSetoid hρ₁) → Quotient (sccSetoid hρ₂) :=
    Quotient.lift (Quotient.mk (sccSetoid hρ₂)) fun a b hab ↦
      Quotient.sound (Relation.ReflTransGen.mono hle a b hab)
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Quotient.ind with
    | _ a => exact ⟨Quotient.mk (sccSetoid hρ₁) a, rfl⟩
  rw [sccCount, sccCount]
  have h1 : (Set.range φ).ncard = Nat.card (Quotient (sccSetoid hρ₂)) := by
    rw [Set.range_eq_univ.mpr hsurj, Set.ncard_univ]
  have h2 : (Set.range φ).ncard ≤ (Set.univ : Set (Quotient (sccSetoid hρ₁))).ncard := by
    rw [← Set.image_univ]
    exact Set.ncard_image_le (Set.toFinite _)
  rw [Set.ncard_univ] at h2
  omega

private theorem reflTransGen_eq_of_sccCount_eq {S : Type u} [Finite S]
    {ρ₁ ρ₂ : S → S → Prop} (hρ₁ : IsCyclicRel ρ₁) (hρ₂ : IsCyclicRel ρ₂)
    (hle : ∀ u v, ρ₁ u v → ρ₂ u v) (heq : sccCount hρ₂ = sccCount hρ₁) :
    ∀ u v : S, Relation.ReflTransGen ρ₂ u v → Relation.ReflTransGen ρ₁ u v := by
  have : Finite (Quotient (sccSetoid hρ₁)) := Quotient.finite (sccSetoid hρ₁)
  have : Finite (Quotient (sccSetoid hρ₂)) := Quotient.finite (sccSetoid hρ₂)
  let φ : Quotient (sccSetoid hρ₁) → Quotient (sccSetoid hρ₂) :=
    Quotient.lift (Quotient.mk (sccSetoid hρ₂)) fun a b hab ↦
      Quotient.sound (Relation.ReflTransGen.mono hle a b hab)
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Quotient.ind with
    | _ a => exact ⟨Quotient.mk (sccSetoid hρ₁) a, rfl⟩
  have hinj : Function.Injective φ := by
    have hcard : (φ '' (Set.univ : Set (Quotient (sccSetoid hρ₁)))).ncard =
        (Set.univ : Set (Quotient (sccSetoid hρ₁))).ncard := by
      rw [Set.image_univ, Set.range_eq_univ.mpr hsurj, Set.ncard_univ, Set.ncard_univ]
      exact heq
    have hon := Set.injOn_of_ncard_image_eq hcard (Set.toFinite _)
    intro x y hxy
    exact hon (Set.mem_univ x) (Set.mem_univ y) hxy
  intro u v huv
  have hφ : φ (Quotient.mk (sccSetoid hρ₁) u) = φ (Quotient.mk (sccSetoid hρ₁) v) :=
    Quotient.sound huv
  exact Quotient.exact (hinj hφ)

/-- Theorem 9: for a one-point automaton `A = (S, {f} ∪ Y)` with `n` states, transitive
permutation group `G = ⟨Y⟩`, and strongly connected singular relation `π_A`,
`msc(A) ≤ 2n - 3`. -/
theorem msc_le_two_mul_card_sub_three {S : Type u} [Finite S]
    {f : Transform S} (hf : IsOnePointSingular f) {Y : Set (Transform S)}
    (hY : ∀ g ∈ Y, IsPermutation g)
    (htrans : IsTransitive (Submonoid.closure Y))
    (hsc : IsStronglyConnected (singularRel hf Y)) :
    msc hf Y ≤ 2 * Nat.card S - 3 := by
  have h2le : 2 ≤ Nat.card S := two_le_card_of_isOnePointSingular hf
  have : Nonempty S := (Nat.card_pos_iff.mp (by omega)).1
  let ρ : ℕ → S → S → Prop :=
    Nat.rec (cyclicPart (singularRelStep hf Y (Nat.card S - 1)))
      (fun _ r u v ↦ relImage r Y u v ∨ r u v)
  have hρ_cyclic : ∀ j : ℕ, IsCyclicRel (ρ j) := by
    intro j
    induction j with
    | zero => exact isCyclicRel_cyclicPart _
    | succ j ih => exact isCyclicRel_union (isCyclicRel_relImage ih) ih
  have hρ_sub : ∀ j : ℕ, ∀ u v, ρ j u v → singularRelStep hf Y (Nat.card S - 1 + j) u v := by
    intro j
    induction j with
    | zero =>
      intro u v huv
      simpa only [Nat.add_zero] using (isCyclicPair_iff.mp (cyclicPart_iff.mp huv)).1
    | succ j ih =>
      intro u v huv
      rw [show Nat.card S - 1 + (j + 1) = (Nat.card S - 1 + j) + 1 by omega,
        singularRelStep_succ_iff]
      rcases huv with himg | hprev
      · obtain ⟨a, b, hab, y, hyY, rfl, rfl⟩ := relImage_iff.mp himg
        exact Or.inl (relImage_iff.mpr ⟨a, b, ih a b hab, y, hyY, rfl, rfl⟩)
      · exact Or.inr (ih u v hprev)
  have hρ0_sc_G : IsStronglyConnected (relImage (ρ 0) (Submonoid.closure Y)) := by
    refine isStronglyConnected_mono ?_ hsc
    intro u v huv
    obtain ⟨e, he_co, g, hgG, rfl, rfl⟩ := (singularRel_iff hf).mp huv
    obtain ⟨g₁, hg₁G, _, hcyc⟩ := exists_cyclicPair_in_singularRelStep hf htrans he_co
    have hg₁_perm : IsPermutation g₁ :=
      (isPermSubmonoid_iff.mp (isPermSubmonoid_closure hY)) g₁ hg₁G
    have hg₁_inv_mem : permInv hg₁_perm ∈ Submonoid.closure Y :=
      permInv_mem_submonoid hg₁G hg₁_perm
    refine relImage_iff.mpr ⟨eval g₁ e, eval g₁ (duplicateState hf),
      cyclicPart_iff.mpr hcyc,
      permInv hg₁_perm * g, Submonoid.mul_mem _ hg₁_inv_mem hgG, ?_, ?_⟩
    · rw [eval_mul, eval_permInv_eval]
    · rw [eval_mul, eval_permInv_eval]
  have hρ0_edge : ∃ u v : S, ρ 0 u v ∧ u ≠ v := by
    have hco_ne : (coimageSet f).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), ← corank_eq_ncard_coimageSet]
      have hsing := isSingular_iff_corank_ne_zero.mp (isOnePointSingular_iff.mp hf).1
      omega
    obtain ⟨e, he⟩ := hco_ne
    obtain ⟨g₁, _, _, hcyc⟩ := exists_cyclicPair_in_singularRelStep hf htrans he
    exact ⟨eval g₁ e, eval g₁ (duplicateState hf), cyclicPart_iff.mpr hcyc,
      singularRelStep_ne hf hY (isCyclicPair_iff.mp hcyc).1⟩
  have hρ0_count : sccCount (hρ_cyclic 0) ≤ Nat.card S - 1 := by
    obtain ⟨u, v, huv, hne⟩ := hρ0_edge
    exact sccCount_le_card_sub_one_of_edge (hρ_cyclic 0) huv hne
  have hρ0_le : ∀ j : ℕ, ∀ u v, ρ 0 u v → ρ j u v := by
    intro j
    induction j with
    | zero => intro _ _ h; exact h
    | succ j ih => intro u v h; exact Or.inr (ih u v h)
  have hstep_dec : ∀ j : ℕ, 1 < sccCount (hρ_cyclic j) →
      sccCount (hρ_cyclic (j + 1)) < sccCount (hρ_cyclic j) := by
    intro j hgt1
    have hle : sccCount (hρ_cyclic (j + 1)) ≤ sccCount (hρ_cyclic j) :=
      sccCount_le_of_le (hρ_cyclic j) (hρ_cyclic (j + 1)) (fun _ _ h ↦ Or.inr h)
    by_contra hnotlt
    have heq : sccCount (hρ_cyclic (j + 1)) = sccCount (hρ_cyclic j) := by omega
    have hback := reflTransGen_eq_of_sccCount_eq (hρ_cyclic j) (hρ_cyclic (j + 1))
      (fun _ _ h ↦ Or.inr h) heq
    have hY_inv : ∀ y ∈ Y, ∀ a b : S, Relation.ReflTransGen (ρ j) a b →
        Relation.ReflTransGen (ρ j) (eval y a) (eval y b) := by
      intro y hyY a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x z _ hxz ih =>
        have hstep_y : ρ (j + 1) (eval y x) (eval y z) :=
          Or.inl (relImage_iff.mpr ⟨x, z, hxz, y, hyY, rfl, rfl⟩)
        exact ih.trans (hback _ _ (Relation.ReflTransGen.single hstep_y))
    have hG_inv : ∀ g ∈ Submonoid.closure Y, ∀ a b : S, Relation.ReflTransGen (ρ j) a b →
        Relation.ReflTransGen (ρ j) (eval g a) (eval g b) := by
      intro g hgG
      refine Submonoid.closure_induction (fun y hy ↦ hY_inv y hy)
        (fun a b hab ↦ by simpa only [eval_one] using hab)
        (fun x y _ _ ihx ihy a b hab ↦ by
          simpa only [eval_mul] using ihy _ _ (ihx a b hab)) hgG
    have hsc_j : IsStronglyConnected (ρ j) := by
      rw [isStronglyConnected_iff]
      intro a b
      have hpath := (isStronglyConnected_iff.mp hρ0_sc_G) a b
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x z _ hxz ih =>
        obtain ⟨p, q, hpq, g, hgG, rfl, rfl⟩ := relImage_iff.mp hxz
        exact ih.trans (hG_inv g hgG p q (Relation.ReflTransGen.single (hρ0_le j p q hpq)))
    have h1 := (sccCount_eq_one_iff (hρ_cyclic j)).mpr hsc_j
    omega
  have hcount_bound : ∀ j : ℕ, sccCount (hρ_cyclic j) ≤ max 1 (Nat.card S - 1 - j) := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.sub_zero]
      exact le_trans hρ0_count (le_max_right _ _)
    | succ j ih =>
      by_cases h1 : sccCount (hρ_cyclic j) ≤ 1
      · have hle := sccCount_le_of_le (hρ_cyclic j) (hρ_cyclic (j + 1)) (fun _ _ h ↦ Or.inr h)
        have hge := one_le_sccCount (hρ_cyclic (j + 1))
        have : sccCount (hρ_cyclic (j + 1)) = 1 := by omega
        rw [this]
        exact le_max_left _ _
      · have hdec := hstep_dec j (by omega)
        have hge := one_le_sccCount (hρ_cyclic (j + 1))
        omega
  have hfinal_le : sccCount (hρ_cyclic (Nat.card S - 2)) ≤ 1 := by
    have h := hcount_bound (Nat.card S - 2)
    have hsub : Nat.card S - 1 - (Nat.card S - 2) = 1 := by omega
    rw [hsub, max_self] at h
    exact h
  have hfinal_eq : sccCount (hρ_cyclic (Nat.card S - 2)) = 1 :=
    le_antisymm hfinal_le (one_le_sccCount (hρ_cyclic (Nat.card S - 2)))
  have hsc_final : IsStronglyConnected (ρ (Nat.card S - 2)) :=
    (sccCount_eq_one_iff (hρ_cyclic (Nat.card S - 2))).mp hfinal_eq
  have hsc_pi : IsStronglyConnected (singularRelStep hf Y (2 * Nat.card S - 3)) := by
    have heq_idx : Nat.card S - 1 + (Nat.card S - 2) = 2 * Nat.card S - 3 := by omega
    rw [← heq_idx]
    exact isStronglyConnected_mono (hρ_sub (Nat.card S - 2)) hsc_final
  exact msc_le hf hsc_pi

/-- Corollary 10: for a one-point automaton `A = (S, {f} ∪ Y)` with `n` states, transitive
permutation group `G = ⟨Y⟩`, and strongly connected singular relation `π_A`,
`rt(A) ≤ 2(n - 1)(n - 2) + 1`. -/
theorem resetThreshold_le_of_isOnePoint_transitive_stronglyConnected {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} {f : Transform S} {Y : Set (Transform S)}
    (hop : IsOnePointAutomaton A f Y)
    (htrans : IsTransitive (Submonoid.closure Y))
    (hsc : IsStronglyConnected (singularRel (isOnePointAutomaton_iff.mp hop).1 Y)) :
    resetThreshold A ≤ 2 * (Nat.card S - 1) * (Nat.card S - 2) + 1 := by
  obtain ⟨hf, hY, _⟩ := isOnePointAutomaton_iff.mp hop
  have h2le : 2 ≤ Nat.card S := two_le_card_of_isOnePointSingular hf
  have : Nonempty S := (Nat.card_pos_iff.mp (by omega)).1
  have hdir : A.IsDirectable := isDirectable_of_isStronglyConnected_singularRel hop hsc
  have hrt := resetThreshold_le_augmentThreshold_mul hdir
  have hat := augmentThreshold_le_msc_add_one hop hsc
  have hmsc := msc_le_two_mul_card_sub_three hf hY htrans hsc
  have hat_le : augmentThreshold A ≤ 2 * (Nat.card S - 1) := by omega
  calc
    resetThreshold A ≤ augmentThreshold A * (Nat.card S - 2) + 1 := hrt
    _ ≤ 2 * (Nat.card S - 1) * (Nat.card S - 2) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hat_le) 1

end OnePointAutomata

end Papers.arxiv_2309_08321
