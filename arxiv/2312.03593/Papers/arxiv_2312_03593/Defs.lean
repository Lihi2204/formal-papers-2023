module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqi Wang, Gregory Gutin, Yaping Mao,
   Donglei Du, Xiaoyan Zhang, "Streaming Algorithms for the $k$-Submodular Cover Problem",
   arXiv:2312.03593, https://arxiv.org/abs/2312.03593. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the $k$-Submodular Cover Problem

This module defines $k$-sets (`KSet`), their partial order, meet, $k$-submodular join, support,
and weighted cost, together with $k$-submodular functions, marginal gains, orthant submodularity,
pairwise monotonicity, the $k = 1$ equivalence with submodular set functions in `Cslib` and
`TauCeti`, Problem 1 (`Pro1` in `main.tex` of `arXiv:2312.03593`), deterministic `argmax` over
`Fin k`, and the $k$-submodular value-query oracle functor `KValueQuery` over `Cslib.FreeM`.

## Main definitions

* `Papers.arxiv_2312_03593.KSet`: elements of $(k+1)^{\mathcal{X}}$ as functions
  `α → Option (Fin k)`.
* `Papers.arxiv_2312_03593.KSet.kJoin`, `KSet.single`, `KSet.insert`, `KSet.override`,
  `KSet.coord`, `KSet.support`, `KSet.weight`.
* `Papers.arxiv_2312_03593.IsKSubmodular`, `marginalGain`: $k$-submodularity and marginal gain.
* `Papers.arxiv_2312_03593.IsFeasible`, `IsOptimalCover`, `IsBicriteriaApprox`: Problem 1
  (`Pro1`) and $(\alpha, \beta)$-bicriteria approximation.
* `Papers.arxiv_2312_03593.IsStream`: a duplicate-free enumeration of the finite ground set.
* `Papers.arxiv_2312_03593.KValueQuery`: value-oracle query signature for `Cslib.FreeM`.

## Main results

* `Papers.arxiv_2312_03593.IsKSubmodular.orthant_submodular`: orthant submodularity.
* `Papers.arxiv_2312_03593.IsKSubmodular.pairwise_monotone`: pairwise monotonicity.
* `Papers.arxiv_2312_03593.isKSubmodular_one_iff_cslib`,
  `Papers.arxiv_2312_03593.isKSubmodular_one_iff_tauCeti`: $k = 1$ bridge to `Cslib` and
  `TauCeti`.
* `Papers.arxiv_2312_03593.exists_optimalCover`: existence of an optimal solution for Problem 1.
-/

public section

namespace Papers.arxiv_2312_03593

universe u v

/-! ## $k$-sets and their operations -/

/-- A $k$-set over a ground set `α`, representing $k$ pairwise disjoint subsets
`(S₁, ..., S_k)` of `α` via its position map `α → Option (Fin k)`. -/
structure KSet (α : Type u) (k : ℕ) where
  /-- Position assigned to each element of `α`, or `none` if unassigned. -/
  toFun : α → Option (Fin k)

namespace KSet

variable {α : Type u} {k : ℕ}

instance instFunLike : FunLike (KSet α k) α (Option (Fin k)) where
  coe := KSet.toFun
  coe_injective s t h := by
    cases s
    cases t
    congr

/-- Extensionality for $k$-sets: two $k$-sets agree iff they assign every element the same
position. -/
@[ext]
theorem ext {s t : KSet α k} (h : ∀ x, s x = t x) : s = t :=
  DFunLike.ext s t h

@[simp]
theorem mk_apply (f : α → Option (Fin k)) (x : α) : (⟨f⟩ : KSet α k) x = f x := rfl

/-- Equivalence between `KSet α k` and raw position maps `α → Option (Fin k)`. -/
@[expose] def equivFun : KSet α k ≃ (α → Option (Fin k)) where
  toFun s := s.toFun
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [Fintype α] [DecidableEq α] : Fintype (KSet α k) :=
  Fintype.ofEquiv (α → Option (Fin k)) equivFun.symm

instance instDecidableEq [Fintype α] : DecidableEq (KSet α k) :=
  fun s t ↦ decidable_of_iff (∀ x, s x = t x) ⟨KSet.ext, fun h x ↦ congrArg (· x) h⟩

/-- The empty $k$-set `0 = (∅, ..., ∅)`. -/
@[expose] def empty : KSet α k := ⟨fun _ ↦ none⟩

instance instBot : Bot (KSet α k) := ⟨empty⟩

instance instInhabited : Inhabited (KSet α k) := ⟨⊥⟩

@[simp]
theorem bot_apply (x : α) : (⊥ : KSet α k) x = none := rfl

/-- Coordinatewise inclusion `s ⊑ t` on $k$-sets: every pair `(x, i)` in `s` also lies in `t`. -/
instance instPartialOrder : PartialOrder (KSet α k) where
  le s t := ∀ x i, s x = some i → t x = some i
  le_refl _ _ _ h := h
  le_trans _ _ _ hst htu x i h := htu x i (hst x i h)
  le_antisymm s t hst hts := by
    apply KSet.ext
    intro x
    cases hs : s x with
    | none =>
      cases ht : t x with
      | none => rfl
      | some j =>
        have h := hs.symm.trans (hts x j ht)
        cases h
    | some i => exact (hst x i hs).symm

instance instOrderBot : OrderBot (KSet α k) where
  bot := ⊥
  bot_le _ _ _ h := by cases h

/-- Meet `s ⊓ t` of two $k$-sets: retains `(x, i)` iff both `s` and `t` assign `x` to `i`. -/
instance instSemilatticeInf : SemilatticeInf (KSet α k) where
  inf s t := ⟨fun x ↦ if s x = t x then s x else none⟩
  inf_le_left s t x i h := by
    change (if s x = t x then s x else none) = some i at h
    split_ifs at h with heq
    exact h
  inf_le_right s t x i h := by
    change (if s x = t x then s x else none) = some i at h
    split_ifs at h with heq
    exact heq ▸ h
  le_inf s t u hst hsu x i h := by
    have ht := hst x i h
    have hu := hsu x i h
    change (if t x = u x then t x else none) = some i
    simp only [ht, hu, ite_true]

/-- Evaluation of the meet `s ⊓ t` at an element `x`. -/
@[simp]
theorem inf_apply (s t : KSet α k) (x : α) :
    (s ⊓ t) x = if s x = t x then s x else none := rfl

/-- The $k$-submodular join `s ⊔ t`: agrees with whichever argument is non-`none` when they do not
conflict, and clears conflicting coordinates to `none`. -/
@[expose] def kJoin (s t : KSet α k) : KSet α k :=
  ⟨fun x ↦ match s x, t x with
    | none, b => b
    | a, none => a
    | some i, some j => if i = j then some i else none⟩

/-- Evaluation of `s.kJoin t` at an element `x`. -/
theorem kJoin_apply (s t : KSet α k) (x : α) :
    (s.kJoin t) x = match s x, t x with
      | none, b => b
      | a, none => a
      | some i, some j => if i = j then some i else none := rfl

@[simp]
theorem bot_kJoin (s : KSet α k) : (⊥ : KSet α k).kJoin s = s := by
  apply KSet.ext
  intro x
  simp only [kJoin_apply, bot_apply]

@[simp]
theorem kJoin_bot (s : KSet α k) : s.kJoin ⊥ = s := by
  apply KSet.ext
  intro x
  cases hs : s x <;> simp only [kJoin_apply, bot_apply, hs]

/-- Commutativity of `kJoin`. -/
theorem kJoin_comm (s t : KSet α k) : s.kJoin t = t.kJoin s := by
  apply KSet.ext
  intro x
  cases hs : s x <;> cases ht : t x <;> simp only [kJoin_apply, hs, ht]
  split_ifs with h1 h2
  · rw [h1]
  · exact (h2 h1.symm).elim
  · exact (h1 (Eq.symm ‹_›)).elim
  · rfl

/-- Singleton $k$-set `(x, i)`. -/
@[expose] def single [DecidableEq α] (x : α) (i : Fin k) : KSet α k :=
  ⟨fun y ↦ if y = x then some i else none⟩

/-- Evaluation of a singleton $k$-set at `y`. -/
@[simp]
theorem single_apply [DecidableEq α] (x : α) (i : Fin k) (y : α) :
    single x i y = if y = x then some i else none := rfl

/-- Adding `(x, i)` to `s` via the $k$-submodular join `s ⊔ (x, i)`. -/
def insert [DecidableEq α] (s : KSet α k) (x : α) (i : Fin k) : KSet α k :=
  s.kJoin (single x i)

/-- Inserting at `x` leaves all other elements `y ≠ x` unchanged. -/
theorem insert_apply_ne [DecidableEq α] (s : KSet α k) {x y : α} (hy : y ≠ x) (i : Fin k) :
    s.insert x i y = s y := by
  cases hs : s y <;> simp only [insert, kJoin_apply, single_apply, hy, ite_false, hs]

/-- Evaluation of `s.insert x i` when `s x = none`. -/
theorem insert_apply_of_none [DecidableEq α] {s : KSet α k} {x : α} (hx : s x = none)
    (i : Fin k) (y : α) :
    s.insert x i y = if y = x then some i else s y := by
  by_cases hy : y = x
  · subst hy
    simp only [insert, kJoin_apply, single_apply, hx, ite_true]
  · cases hs : s y <;> simp only [insert, kJoin_apply, single_apply, hy, ite_false, hs]

/-- Inserting into an empty $k$-set yields the singleton `(x, i)`. -/
@[simp]
theorem bot_insert [DecidableEq α] (x : α) (i : Fin k) :
    (⊥ : KSet α k).insert x i = single x i := by
  simp only [insert, bot_kJoin]

/-- Insertion of an unassigned element increases a $k$-set in the coordinatewise order. -/
theorem le_insert_of_none [DecidableEq α] {s : KSet α k} {x : α} (hx : s x = none) (i : Fin k) :
    s ≤ s.insert x i := by
  intro y j hy
  rw [insert_apply_of_none hx]
  by_cases hyx : y = x
  · subst hyx
    have h := hx.symm.trans hy
    cases h
  · simp only [hyx, ite_false, hy]

/-- Removing element `x` from `s`. -/
@[expose] def erase [DecidableEq α] (s : KSet α k) (x : α) : KSet α k :=
  ⟨fun y ↦ if y = x then none else s y⟩

/-- Evaluation of `s.erase x` at `y`. -/
@[simp]
theorem erase_apply [DecidableEq α] (s : KSet α k) (x y : α) :
    s.erase x y = if y = x then none else s y := rfl

/-- Erasing an element decreases a $k$-set. -/
theorem erase_le [DecidableEq α] (s : KSet α k) (x : α) : s.erase x ≤ s := by
  intro y i hy
  rw [erase_apply] at hy
  split_ifs at hy with h
  exact hy

/-- Re-inserting `(x, i)` after erasing `x` recovers `s` when `s x = some i`. -/
theorem erase_insert_self [DecidableEq α] {s : KSet α k} {x : α} {i : Fin k}
    (hx : s x = some i) : (s.erase x).insert x i = s := by
  apply KSet.ext
  intro y
  rw [insert_apply_of_none (by simp only [erase_apply, ite_true])]
  by_cases hy : y = x
  · subst hy
    simp only [ite_true, hx]
  · simp only [hy, ite_false, erase_apply]

/-- The override operation `(v ⊔ x) ⊔ x` used in Lemma 3 (`main.tex`, line 467). -/
def override (v s : KSet α k) : KSet α k :=
  (v.kJoin s).kJoin s

/-- Pointwise description of `v.override s`: agrees with `s` on its support and with `v`
elsewhere. -/
theorem override_apply (v s : KSet α k) (x : α) :
    v.override s x = match s x with | some i => some i | none => v x := by
  cases hs : s x with
  | none =>
    cases hv : v x <;> simp only [override, kJoin_apply, hs, hv]
  | some i =>
    cases hv : v x with
    | none => simp only [override, kJoin_apply, hs, hv, ite_true]
    | some j =>
      by_cases hij : j = i
      · subst hij
        simp only [override, kJoin_apply, hs, hv, ite_true]
      · simp only [override, kJoin_apply, hs, hv, hij, ite_false]

@[simp]
theorem override_bot (v : KSet α k) : v.override ⊥ = v := by
  apply KSet.ext
  intro x
  simp only [override_apply, bot_apply]

/-- `s` is always below `v.override s`. -/
theorem le_override_right (v s : KSet α k) : s ≤ v.override s := by
  intro x i hx
  rw [override_apply, hx]

/-- The `i`-th coordinate subset `S_i = { x ∈ α | s x = some i }`. -/
def coord [Fintype α] (s : KSet α k) (i : Fin k) : Finset α :=
  Finset.univ.filter (fun x ↦ s x = some i)

/-- Membership in `s.coord i`. -/
@[simp]
theorem mem_coord [Fintype α] (s : KSet α k) (i : Fin k) (x : α) :
    x ∈ s.coord i ↔ s x = some i := by
  simp only [coord, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct coordinates of a $k$-set are pairwise disjoint. -/
theorem disjoint_coord [Fintype α] (s : KSet α k) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (s.coord i) (s.coord j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_coord] at hxi hxj
  exact hij (Option.some.inj (hxi.symm.trans hxj))

/-- Coordinatewise order agrees with subset inclusion on all `k` coordinates. -/
theorem le_iff_coord_subset [Fintype α] (s t : KSet α k) :
    s ≤ t ↔ ∀ i : Fin k, s.coord i ⊆ t.coord i := by
  constructor
  · intro h i x hx
    rw [mem_coord] at hx ⊢
    exact h x i hx
  · intro h x i hx
    exact (mem_coord t i x).mp (h i ((mem_coord s i x).mpr hx))

/-- Coordinate representation of `s ⊓ t` (`main.tex`, line 298). -/
theorem coord_inf [Fintype α] [DecidableEq α] (s t : KSet α k) (i : Fin k) :
    (s ⊓ t).coord i = s.coord i ∩ t.coord i := by
  ext x
  simp only [mem_coord, inf_apply, Finset.mem_inter]
  constructor
  · intro h
    split_ifs at h with heq
    exact ⟨h, heq.symm.trans h⟩
  · rintro ⟨hs, ht⟩
    simp only [hs, ht, ite_true]

/-- Coordinate representation of `s.kJoin t` (`main.tex`, lines 301–302). -/
theorem coord_kJoin [Fintype α] [DecidableEq α] (s t : KSet α k) (i : Fin k) :
    (s.kJoin t).coord i =
      (s.coord i ∪ t.coord i) \
        (Finset.univ.erase i).biUnion (fun j ↦ s.coord j ∪ t.coord j) := by
  ext x
  simp only [mem_coord, kJoin_apply, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and, not_or]
  cases hs : s x <;> cases ht : t x <;> simp only [Option.some.injEq, reduceCtorEq]
  · simp only [false_or, false_and]
  · constructor
    · rintro rfl
      refine ⟨Or.inr rfl, fun j hj ↦ ⟨False.elim, fun h ↦ hj h.symm⟩⟩
    · rintro ⟨h | h, _⟩
      · exact h.elim
      · exact h
  · constructor
    · rintro rfl
      refine ⟨Or.inl rfl, fun j hj ↦ ⟨fun h ↦ hj h.symm, False.elim⟩⟩
    · rintro ⟨h | h, _⟩
      · exact h
      · exact h.elim
  · rename_i a b
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, Option.some.injEq, or_self]
      constructor
      · rintro rfl
        exact ⟨rfl, fun j hj ↦ ⟨fun h ↦ hj h.symm, fun h ↦ hj h.symm⟩⟩
      · exact And.left
    · simp only [hab, ite_false, reduceCtorEq, false_iff, not_and, not_forall]
      rintro (rfl | rfl)
      · exact ⟨b, fun h ↦ hab h.symm, by simp⟩
      · exact ⟨a, hab, by simp⟩

/-- Support `E(s) = S₁ ∪ ... ∪ S_k` of a $k$-set. -/
def support [Fintype α] (s : KSet α k) : Finset α :=
  Finset.univ.filter (fun x ↦ (s x).isSome)

/-- Membership in `s.support`. -/
@[simp]
theorem mem_support [Fintype α] (s : KSet α k) (x : α) :
    x ∈ s.support ↔ (s x).isSome := by
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Non-membership in `s.support` is equivalent to `s x = none`. -/
theorem not_mem_support_iff [Fintype α] (s : KSet α k) (x : α) :
    x ∉ s.support ↔ s x = none := by
  simp only [mem_support, Option.not_isSome_iff_eq_none]

@[simp]
theorem support_bot [Fintype α] : (⊥ : KSet α k).support = ∅ := by
  ext x
  simp only [mem_support, bot_apply, Option.isSome_none, Finset.notMem_empty, Bool.false_eq_true]

/-- Support is the disjoint union of the `k` coordinates. -/
theorem support_eq_biUnion_coord [Fintype α] [DecidableEq α] (s : KSet α k) :
    s.support = Finset.univ.biUnion s.coord := by
  ext x
  simp only [mem_support, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_coord,
    Option.isSome_iff_exists]

/-- Support of a singleton `(x, i)` is `{x}`. -/
@[simp]
theorem support_single [Fintype α] [DecidableEq α] (x : α) (i : Fin k) :
    (single x i).support = {x} := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp only [mem_support, single_apply, ite_true, Option.isSome_some, Finset.mem_singleton]
  · simp only [mem_support, single_apply, hy, ite_false, Option.isSome_none, Bool.false_eq_true,
      Finset.mem_singleton]

/-- Support of `s.insert x i` when `s x = none`. -/
theorem support_insert_of_none [Fintype α] [DecidableEq α] {s : KSet α k} {x : α}
    (hx : s x = none) (i : Fin k) :
    (s.insert x i).support = Insert.insert x s.support := by
  ext y
  rw [mem_support, insert_apply_of_none hx, Finset.mem_insert, mem_support]
  by_cases hy : y = x
  · subst hy
    simp only [ite_true, Option.isSome_some, true_or]
  · simp only [hy, ite_false, false_or]

/-- Order monotonicity of support. -/
@[gcongr]
theorem support_subset_support [Fintype α] {s t : KSet α k} (h : s ≤ t) :
    s.support ⊆ t.support := by
  intro x hx
  rw [mem_support, Option.isSome_iff_exists] at hx ⊢
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, h x i hi⟩

/-- Cardinality of support never exceeds `Fintype.card α`. -/
theorem card_support_le [Fintype α] (s : KSet α k) : s.support.card ≤ Fintype.card α :=
  Finset.card_le_univ s.support

/-- Weighted cost `w(s) = ∑_{i ∈ [k]} ∑_{x ∈ S_i} w(x)` of a $k$-set (`main.tex`, line 269). -/
def weight [Fintype α] (w : α → ℝ) (s : KSet α k) : ℝ :=
  ∑ i : Fin k, ∑ x ∈ s.coord i, w x

/-- Weighted cost equals the sum of weights over the support `E(s)`. -/
theorem weight_eq_sum_support [Fintype α] (w : α → ℝ) (s : KSet α k) :
    s.weight w = ∑ x ∈ s.support, w x := by
  classical
  rw [weight, support_eq_biUnion_coord, Finset.sum_biUnion]
  intro i _ j _ hij
  exact s.disjoint_coord hij

/-- Weighted cost written as an indicator sum over the full ground set. -/
theorem weight_eq_sum_ite [Fintype α] (w : α → ℝ) (s : KSet α k) :
    s.weight w = ∑ x : α, if (s x).isSome then w x else 0 := by
  rw [weight_eq_sum_support, support, Finset.sum_filter]

@[simp]
theorem weight_bot [Fintype α] (w : α → ℝ) : (⊥ : KSet α k).weight w = 0 := by
  rw [weight_eq_sum_support, support_bot, Finset.sum_empty]

@[simp]
theorem weight_single [Fintype α] [DecidableEq α] (w : α → ℝ) (x : α) (i : Fin k) :
    (single x i).weight w = w x := by
  rw [weight_eq_sum_support, support_single, Finset.sum_singleton]

/-- Inserting an unassigned element adds its weight to `s.weight w`. -/
theorem weight_insert_of_none [Fintype α] [DecidableEq α] (w : α → ℝ) {s : KSet α k} {x : α}
    (hx : s x = none) (i : Fin k) :
    (s.insert x i).weight w = s.weight w + w x := by
  rw [weight_eq_sum_support, weight_eq_sum_support, support_insert_of_none hx,
    Finset.sum_insert ((not_mem_support_iff s x).mpr hx), add_comm]

/-- Weight is non-negative when element weights are non-negative. -/
theorem weight_nonneg [Fintype α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (s : KSet α k) :
    0 ≤ s.weight w := by
  rw [weight_eq_sum_support]
  exact Finset.sum_nonneg fun x _ ↦ hw x

/-- Weight is monotone with respect to `s ≤ t` when `w ≥ 0`. -/
theorem weight_mono [Fintype α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {s t : KSet α k} (h : s ≤ t) :
    s.weight w ≤ t.weight w := by
  rw [weight_eq_sum_support, weight_eq_sum_support]
  exact Finset.sum_le_sum_of_subset_of_nonneg (support_subset_support h) fun x _ _ ↦ hw x

/-- Weight of any element in `E(s)` is at most `s.weight w` when `w ≥ 0`. -/
theorem le_weight_of_mem_support [Fintype α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {s : KSet α k}
    {x : α} (hx : x ∈ s.support) : w x ≤ s.weight w := by
  rw [weight_eq_sum_support]
  exact Finset.single_le_sum (fun y _ ↦ hw y) hx

end KSet

/-! ## $k$-submodular functions, marginal gains, and $k = 1$ bridge -/

section KSubmodular

variable {α : Type u} {k : ℕ}

/-- A function `g : KSet α k → ℝ` is **$k$-submodular** (`main.tex`, lines 305–308) if
`g (s ⊓ t) + g (s.kJoin t) ≤ g s + g t` for all `s, t`. -/
@[expose] def IsKSubmodular (g : KSet α k → ℝ) : Prop :=
  ∀ s t : KSet α k, g (s ⊓ t) + g (s.kJoin t) ≤ g s + g t

/-- Marginal gain `Δ_{x, i} g(s) = g(s ⊔ (x, i)) - g(s)` (`main.tex`, line 312). -/
@[expose] def marginalGain [DecidableEq α] (g : KSet α k → ℝ) (s : KSet α k) (x : α)
    (i : Fin k) : ℝ :=
  g (s.insert x i) - g s

/-- Telescoping law relating `g (s.insert x i)` to `g s` and `marginalGain`. -/
theorem add_marginalGain [DecidableEq α] (g : KSet α k → ℝ) (s : KSet α k) (x : α)
    (i : Fin k) : g s + marginalGain g s x i = g (s.insert x i) :=
  add_sub_cancel (g s) (g (s.insert x i))

/-- Comparing marginal gains at the same base `s` and element `x` compares post-insertion values. -/
theorem marginalGain_le_iff [DecidableEq α] {g : KSet α k → ℝ} {s : KSet α k} {x : α}
    {i j : Fin k} :
    marginalGain g s x i ≤ marginalGain g s x j ↔ g (s.insert x i) ≤ g (s.insert x j) :=
  sub_le_sub_iff_right (g s)

/-- Marginal gain at the empty $k$-set when `g ⊥ = 0`. -/
theorem marginalGain_bot [DecidableEq α] {g : KSet α k → ℝ} (hg0 : g ⊥ = 0) (x : α) (i : Fin k) :
    marginalGain g ⊥ x i = g (KSet.single x i) := by
  simp only [marginalGain, KSet.bot_insert, hg0, sub_zero]

/-- Marginal gain is non-negative for a monotone function when `s x = none`. -/
theorem marginalGain_nonneg_of_monotone [DecidableEq α] {g : KSet α k → ℝ} (hmono : Monotone g)
    {s : KSet α k} {x : α} (hx : s x = none) (i : Fin k) :
    0 ≤ marginalGain g s x i :=
  sub_nonneg.mpr (hmono (KSet.le_insert_of_none hx i))

/-- **Orthant submodularity** (Ward & Živný 2016; `main.tex`, lines 315–318): if `s ≤ t` and
`t x = none`, then `Δ_{x, i} g(t) ≤ Δ_{x, i} g(s)`. -/
theorem IsKSubmodular.orthant_submodular [DecidableEq α] {g : KSet α k → ℝ}
    (hg : IsKSubmodular g) {s t : KSet α k} (hst : s ≤ t) {x : α} (hx : t x = none) (i : Fin k) :
    marginalGain g t x i ≤ marginalGain g s x i := by
  have hsx : s x = none := by
    cases h : s x with
    | none => rfl
    | some j =>
      have h' := hx.symm.trans (hst x j h)
      cases h'
  have hinf : (s.insert x i) ⊓ t = s := by
    apply KSet.ext
    intro y
    rw [KSet.inf_apply, KSet.insert_apply_of_none hsx]
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, hx, reduceCtorEq, ite_false, hsx]
    · simp only [hy, ite_false]
      cases hsy : s y with
      | none => split_ifs <;> rfl
      | some j => simp only [hst y j hsy, ite_true]
  have hjoin : (s.insert x i).kJoin t = t.insert x i := by
    apply KSet.ext
    intro y
    rw [KSet.kJoin_apply, KSet.insert_apply_of_none hsx, KSet.insert_apply_of_none hx]
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, hx]
    · simp only [hy, ite_false]
      cases hsy : s y with
      | none => rfl
      | some j => simp only [hst y j hsy, ite_true]
  have hsub := hg (s.insert x i) t
  rw [hinf, hjoin] at hsub
  simp only [marginalGain]
  linarith

/-- **Pairwise monotonicity** (Ward & Živný 2016; `main.tex`, lines 319–323): if `s x = none` and
`i ≠ j`, then `0 ≤ Δ_{x, i} g(s) + Δ_{x, j} g(s)`. -/
theorem IsKSubmodular.pairwise_monotone [DecidableEq α] {g : KSet α k → ℝ}
    (hg : IsKSubmodular g) {s : KSet α k} {x : α} (hx : s x = none) {i j : Fin k} (hij : i ≠ j) :
    0 ≤ marginalGain g s x i + marginalGain g s x j := by
  have hinf : (s.insert x i) ⊓ (s.insert x j) = s := by
    apply KSet.ext
    intro y
    rw [KSet.inf_apply, KSet.insert_apply_of_none hx, KSet.insert_apply_of_none hx]
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, Option.some.injEq, hij, ite_false, hx]
    · simp only [hy, ite_false, ite_true]
  have hjoin : (s.insert x i).kJoin (s.insert x j) = s := by
    apply KSet.ext
    intro y
    rw [KSet.kJoin_apply, KSet.insert_apply_of_none hx, KSet.insert_apply_of_none hx]
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, hij, ite_false, hx]
    · simp only [hy, ite_false]
      cases s y <;> simp only [ite_true]
  have hsub := hg (s.insert x i) (s.insert x j)
  rw [hinf, hjoin] at hsub
  simp only [marginalGain]
  linarith

/-- For `k = 1`, `KSet α 1` is order-isomorphic to `Finset α` via support. -/
def equivFinsetOne (α : Type u) [Fintype α] [DecidableEq α] : KSet α 1 ≃o Finset α where
  toFun s := s.support
  invFun S := ⟨fun x ↦ if x ∈ S then some 0 else none⟩
  left_inv s := by
    apply KSet.ext
    intro x
    simp only [KSet.mk_apply, KSet.mem_support]
    cases hs : s x with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    | some i =>
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Option.isSome_some, ite_true]
  right_inv S := by
    ext x
    rw [KSet.mem_support, KSet.mk_apply]
    by_cases hx : x ∈ S
    · simp only [hx, ite_true, Option.isSome_some]
    · simp only [hx, ite_false, Option.isSome_none, Bool.false_eq_true]
  map_rel_iff' := by
    intro s t
    constructor
    · intro h x i hi
      have h0 : i = 0 := Fin.eq_zero i
      subst h0
      have hx : x ∈ t.support := h ((KSet.mem_support s x).mpr (by simp only [hi,
        Option.isSome_some]))
      rw [KSet.mem_support, Option.isSome_iff_exists] at hx
      obtain ⟨j, hj⟩ := hx
      rwa [Fin.eq_zero j] at hj
    · exact KSet.support_subset_support

private theorem equivFinsetOne_symm_apply [Fintype α] [DecidableEq α] (S : Finset α) (x : α) :
    (equivFinsetOne α).symm S x = if x ∈ S then some 0 else none := rfl

/-- For `k = 1`, `1`-submodularity coincides with `Cslib.Algorithms.Lean.Submodular.IsSubmodular`
(`main.tex`, line 252). -/
theorem isKSubmodular_one_iff_cslib [Fintype α] [DecidableEq α] (g : KSet α 1 → ℝ) :
    IsKSubmodular g ↔
      Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S : Finset α ↦
        g ((equivFinsetOne α).symm S)) := by
  have hinf : ∀ A B : Finset α,
      (equivFinsetOne α).symm A ⊓ (equivFinsetOne α).symm B =
        (equivFinsetOne α).symm (A ∩ B) := by
    intro A B
    apply KSet.ext
    intro x
    simp only [KSet.inf_apply, equivFinsetOne_symm_apply, Finset.mem_inter]
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  have hjoin : ∀ A B : Finset α,
      ((equivFinsetOne α).symm A).kJoin ((equivFinsetOne α).symm B) =
        (equivFinsetOne α).symm (A ∪ B) := by
    intro A B
    apply KSet.ext
    intro x
    simp only [KSet.kJoin_apply, equivFinsetOne_symm_apply, Finset.mem_union]
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  constructor
  · intro hg A B
    have h := hg ((equivFinsetOne α).symm A) ((equivFinsetOne α).symm B)
    rw [hinf, hjoin, add_comm (g _)] at h
    exact h
  · intro hg s t
    have h := hg (equivFinsetOne α s) (equivFinsetOne α t)
    dsimp only at h
    rw [← hinf, ← hjoin, (equivFinsetOne α).symm_apply_apply,
      (equivFinsetOne α).symm_apply_apply, add_comm] at h
    exact h

/-- For `k = 1`, `1`-submodularity coincides with `TauCeti.IsSubmodular` on `Finset α`
(`main.tex`, line 252). -/
theorem isKSubmodular_one_iff_tauCeti [Fintype α] [DecidableEq α] (g : KSet α 1 → ℝ) :
    IsKSubmodular g ↔
      TauCeti.IsSubmodular (fun S : Finset α ↦ g ((equivFinsetOne α).symm S)) := by
  rw [isKSubmodular_one_iff_cslib, TauCeti.isSubmodular_def]
  rfl

end KSubmodular

/-! ## Problem 1 ($k$-Submodular Cover), bicriteria approximation, and streams -/

section Problem1

variable {α : Type u} {k : ℕ}

/-- Feasibility for Problem 1 (`Pro1` in `main.tex`, lines 270–276): `τ ≤ g s`. -/
@[expose] def IsFeasible (g : KSet α k → ℝ) (τ : ℝ) (s : KSet α k) : Prop :=
  τ ≤ g s

/-- A feasible $k$-set achieves utility at least `τ`. -/
theorem IsFeasible.le {g : KSet α k → ℝ} {τ : ℝ} {s : KSet α k} (h : IsFeasible g τ s) :
    τ ≤ g s := h

/-- Any $k$-set achieving utility at least `τ` is feasible. -/
theorem IsFeasible.of_le {g : KSet α k → ℝ} {τ : ℝ} {s : KSet α k} (h : τ ≤ g s) :
    IsFeasible g τ s := h

/-- A feasible $k$-set for positive threshold `τ` under a normalized objective is non-empty. -/
theorem IsFeasible.ne_bot_of_pos {g : KSet α k → ℝ} {τ : ℝ} {s : KSet α k}
    (hs : IsFeasible g τ s) (hg0 : g ⊥ = 0) (hτ : 0 < τ) : s ≠ ⊥ := by
  intro hbot
  have hle : τ ≤ 0 := by simpa only [hbot, hg0] using hs.le
  linarith

/-- Optimality for Problem 1 (`Pro1` in `main.tex`, lines 270–276, 414–417): `v` is feasible and
minimizes `w(s)` among all feasible $k$-sets. -/
@[expose] def IsOptimalCover [Fintype α] (g : KSet α k → ℝ) (w : α → ℝ) (τ : ℝ)
    (v : KSet α k) : Prop :=
  IsFeasible g τ v ∧ ∀ s : KSet α k, IsFeasible g τ s → v.weight w ≤ s.weight w

/-- Existence of an optimal solution for Problem 1 whenever a feasible $k$-set exists. -/
theorem exists_optimalCover [Fintype α] (g : KSet α k → ℝ) (w : α → ℝ) (τ : ℝ)
    (hfeas : ∃ s : KSet α k, IsFeasible g τ s) :
    ∃ v : KSet α k, IsOptimalCover g w τ v := by
  classical
  let S : Finset (KSet α k) := Finset.univ.filter (fun s ↦ IsFeasible g τ s)
  have hS : S.Nonempty := by
    obtain ⟨s, hs⟩ := hfeas
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S (fun s ↦ s.weight w) hS
  refine ⟨v, (Finset.mem_filter.mp hvS).2, fun s hs ↦ ?_⟩
  exact hvmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

/-- An $(\alpha, \beta)$-bicriteria approximate solution for Problem 1 (`main.tex`, line 284):
cost at most `α * w(v)` for any optimal solution `v` and utility at least `β * τ`. -/
@[expose] def IsBicriteriaApprox [Fintype α] (g : KSet α k → ℝ) (w : α → ℝ) (τ α_ratio β_ratio : ℝ)
    (s : KSet α k) : Prop :=
  (∀ v : KSet α k, IsOptimalCover g w τ v → s.weight w ≤ α_ratio * v.weight w) ∧
    β_ratio * τ ≤ g s

/-- Constructor for `IsBicriteriaApprox`. -/
theorem IsBicriteriaApprox.mk [Fintype α] {g : KSet α k → ℝ} {w : α → ℝ} {τ α_ratio β_ratio : ℝ}
    {s : KSet α k}
    (hw : ∀ v : KSet α k, IsOptimalCover g w τ v → s.weight w ≤ α_ratio * v.weight w)
    (hu : β_ratio * τ ≤ g s) :
    IsBicriteriaApprox g w τ α_ratio β_ratio s :=
  ⟨hw, hu⟩

/-- A stream `xs : List α` enumerating the entire ground set without duplicates. -/
@[expose] def IsStream (xs : List α) : Prop :=
  xs.Nodup ∧ ∀ x : α, x ∈ xs

/-- Any duplicate-free enumeration of a finite type has length equal to `Fintype.card α`. -/
theorem IsStream.length_eq_card [Fintype α] {xs : List α} (hxs : IsStream xs) :
    xs.length = Fintype.card α := by
  classical
  have h1 : xs.toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hxs.2 x
  rw [← Finset.card_univ, ← h1, List.toFinset_card_of_nodup hxs.1]

end Problem1

/-! ## Deterministic `argmax` over `Fin k` -/

section Argmax

/-- Helper fold selecting the first index in `l` maximizing `f : Fin k → ℝ`. -/
private noncomputable def argmaxFinAux {k : ℕ} (f : Fin k → ℝ) : List (Fin k) → Fin k → Fin k
  | [], best => best
  | i :: rest, best => by
    classical
    exact argmaxFinAux f rest (if f best < f i then i else best)

private theorem le_argmaxFinAux {k : ℕ} (f : Fin k → ℝ) (l : List (Fin k)) (best : Fin k) :
    f best ≤ f (argmaxFinAux f l best) ∧
      ∀ i ∈ l, f i ≤ f (argmaxFinAux f l best) := by
  induction l generalizing best with
  | nil => exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
  | cons a rest ih =>
    classical
    simp only [argmaxFinAux]
    set next := if f best < f a then a else best
    have hbest : f best ≤ f next := by
      dsimp only [next]
      split_ifs with h
      · exact le_of_lt h
      · exact le_rfl
    have ha : f a ≤ f next := by
      dsimp only [next]
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    obtain ⟨h1, h2⟩ := ih next
    refine ⟨hbest.trans h1, fun i hi ↦ ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact ha.trans h1
    · exact h2 i hi'

/-- Deterministic `argmax` over `Fin k` (for `0 < k`), scanning `0, 1, ..., k - 1` in order. -/
noncomputable def argmaxFin {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) : Fin k :=
  argmaxFinAux f (List.finRange k) ⟨0, hk⟩

/-- Every coordinate achieves value at most that of `argmaxFin hk f`. -/
theorem le_argmaxFin {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) (i : Fin k) :
    f i ≤ f (argmaxFin hk f) :=
  (le_argmaxFinAux f (List.finRange k) ⟨0, hk⟩).2 i (List.mem_finRange i)

private theorem argmaxFinAux_sub_const {k : ℕ} (f : Fin k → ℝ) (c : ℝ) (l : List (Fin k))
    (best : Fin k) :
    argmaxFinAux (fun i ↦ f i - c) l best = argmaxFinAux f l best := by
  induction l generalizing best with
  | nil => rfl
  | cons i rest ih =>
    classical
    simp only [argmaxFinAux, sub_lt_sub_iff_right]
    exact ih _

/-- Subtracting a constant does not change `argmaxFin`. -/
theorem argmaxFin_sub_const {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) (c : ℝ) :
    argmaxFin hk (fun i ↦ f i - c) = argmaxFin hk f :=
  argmaxFinAux_sub_const f c (List.finRange k) ⟨0, hk⟩

end Argmax

/-! ## Value-query oracle signature for $k$-submodular functions (`Cslib.FreeM`) -/

section ValueQuery

/-- Value-oracle query signature for $k$-submodular functions `KSet α k → β`, mirroring
`Cslib.Query.ValueQuery` (`main.tex`, line 309). -/
inductive KValueQuery (α : Type u) (k : ℕ) (β : Type v) : Type v → Type (max u v) where
  /-- Request the oracle value `g s : β` of a $k$-set `s`. -/
  | value (s : KSet α k) : KValueQuery α k β β

namespace KValueQuery

/-- Query the value of `s : KSet α k` inside `Cslib.FreeM`. -/
abbrev ask {α : Type u} {k : ℕ} {β : Type v} (s : KSet α k) :
    Cslib.FreeM (KValueQuery α k β) β :=
  Cslib.FreeM.lift (.value s)

/-- Interpret a function `g : KSet α k → β` as a `KValueQuery` oracle. -/
@[expose] def oracleOf {α : Type u} {k : ℕ} {β : Type v} (g : KSet α k → β) :
    {ι : Type v} → KValueQuery α k β ι → ι
  | _, .value s => g s

@[simp]
theorem oracleOf_value {α : Type u} {k : ℕ} {β : Type v} (g : KSet α k → β) (s : KSet α k) :
    oracleOf g (.value s) = g s := rfl

@[simp]
theorem eval_ask {α : Type u} {k : ℕ} {β : Type v}
    (oracle : {ι : Type v} → KValueQuery α k β ι → ι) (s : KSet α k) :
    (ask s).eval oracle = oracle (.value s) := rfl

theorem countQueries_ask {α : Type u} {k : ℕ} {β : Type v}
    (oracle : {ι : Type v} → KValueQuery α k β ι → ι) (s : KSet α k) :
    (ask s).countQueries oracle = 1 :=
  Cslib.FreeM.countQueries_lift oracle (.value s)

end KValueQuery

/-- Classical boolean comparison `a < b` on `ℝ`, avoiding dependent `Decidable` rewrites. -/
private noncomputable def realLtBool (a b : ℝ) : Bool := by
  classical
  exact decide (a < b)

private theorem realLtBool_eq_true (a b : ℝ) : realLtBool a b = true ↔ a < b := by
  classical
  simp only [realLtBool, decide_eq_true_eq]

/-- Query-monad helper that scans a list of `(index, k-set)` queries, computing the `argmax` and
recording the maximum value using exactly `l.length` oracle queries. -/
private noncomputable def argmaxQueryAux {α : Type u} {k : ℕ} (cand : Fin k → KSet α k) :
    List (Fin k) → Fin k → ℝ → Cslib.FreeM (KValueQuery α k ℝ) (Fin k × ℝ)
  | [], best, bestVal => pure (best, bestVal)
  | i :: rest, best, bestVal => do
    let v ← KValueQuery.ask (cand i)
    match realLtBool bestVal v with
    | true => argmaxQueryAux cand rest i v
    | false => argmaxQueryAux cand rest best bestVal

private theorem eval_argmaxQueryAux {α : Type u} {k : ℕ} (g : KSet α k → ℝ)
    (cand : Fin k → KSet α k) (l : List (Fin k)) (best : Fin k) :
    (argmaxQueryAux cand l best (g (cand best))).eval (KValueQuery.oracleOf g) =
      (argmaxFinAux (fun i ↦ g (cand i)) l best,
        g (cand (argmaxFinAux (fun i ↦ g (cand i)) l best))) := by
  induction l generalizing best with
  | nil => rfl
  | cons i rest ih =>
    classical
    simp only [argmaxQueryAux, Cslib.FreeM.eval_bind, KValueQuery.eval_ask,
      KValueQuery.oracleOf_value, argmaxFinAux]
    by_cases h : g (cand best) < g (cand i)
    · have hb : realLtBool (g (cand best)) (g (cand i)) = true :=
        (realLtBool_eq_true _ _).mpr h
      simp only [hb, h, ↓reduceIte]
      exact ih i
    · have hb : realLtBool (g (cand best)) (g (cand i)) = false := by
        cases h' : realLtBool (g (cand best)) (g (cand i)) with
        | false => rfl
        | true => exact (h ((realLtBool_eq_true _ _).mp h')).elim
      simp only [hb, h, ↓reduceIte]
      exact ih best

private theorem countQueries_argmaxQueryAux {α : Type u} {k : ℕ}
    (oracle : {ι : Type} → KValueQuery α k ℝ ι → ι)
    (cand : Fin k → KSet α k) (l : List (Fin k)) (best : Fin k) (bestVal : ℝ) :
    (argmaxQueryAux cand l best bestVal).countQueries oracle = l.length := by
  induction l generalizing best bestVal with
  | nil => rfl
  | cons i rest ih =>
    simp only [argmaxQueryAux, Cslib.FreeM.countQueries_bind, KValueQuery.countQueries_ask,
      KValueQuery.eval_ask, List.length_cons]
    cases realLtBool bestVal (oracle (KValueQuery.value (cand i))) <;> rw [ih] <;> omega

private theorem finRange_eq_cons {k : ℕ} (hk : 0 < k) :
    List.finRange k = ⟨0, hk⟩ :: (List.finRange k).tail := by
  cases h : List.finRange k with
  | nil =>
    have := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at this
    omega
  | cons a rest =>
    have ha : a = ⟨0, hk⟩ := by
      have hget : (List.finRange k)[0]'(by simp [hk]) = a := by simp [h]
      simpa using hget.symm
    subst ha
    rfl

/-- Query-monad `argmax` over `Fin k`: queries `cand i` for each `i ∈ Fin k` (total `k` queries)
and returns `(argmaxFin hk (g ∘ cand), max_i g (cand i))`. -/
noncomputable def argmaxQuery {α : Type u} {k : ℕ} (hk : 0 < k) (cand : Fin k → KSet α k) :
    Cslib.FreeM (KValueQuery α k ℝ) (Fin k × ℝ) := do
  let v₀ ← KValueQuery.ask (cand ⟨0, hk⟩)
  argmaxQueryAux cand (List.finRange k).tail ⟨0, hk⟩ v₀

/-- Evaluation of `argmaxQuery` matches `argmaxFin` and its maximum value. -/
theorem eval_argmaxQuery {α : Type u} {k : ℕ} (hk : 0 < k) (g : KSet α k → ℝ)
    (cand : Fin k → KSet α k) :
    (argmaxQuery hk cand).eval (KValueQuery.oracleOf g) =
      (argmaxFin hk (fun i ↦ g (cand i)), g (cand (argmaxFin hk (fun i ↦ g (cand i))))) := by
  unfold argmaxQuery argmaxFin
  rw [finRange_eq_cons hk]
  classical
  simp only [Cslib.FreeM.eval_bind, KValueQuery.eval_ask, KValueQuery.oracleOf_value,
    argmaxFinAux, lt_self_iff_false, ↓reduceIte]
  exact eval_argmaxQueryAux g cand (List.finRange k).tail ⟨0, hk⟩

/-- `argmaxQuery` makes exactly `k` oracle queries. -/
theorem countQueries_argmaxQuery {α : Type u} {k : ℕ} (hk : 0 < k)
    (oracle : {ι : Type} → KValueQuery α k ℝ ι → ι) (cand : Fin k → KSet α k) :
    (argmaxQuery hk cand).countQueries oracle = k := by
  unfold argmaxQuery
  simp only [Cslib.FreeM.countQueries_bind, KValueQuery.countQueries_ask,
    countQueries_argmaxQueryAux, List.length_tail, List.length_finRange]
  omega

end ValueQuery

end Papers.arxiv_2312_03593
