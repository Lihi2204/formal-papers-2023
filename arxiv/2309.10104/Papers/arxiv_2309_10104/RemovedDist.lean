module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Krachun, Rozalina Mirgalimova,
   "Strong greedoid structure of $r$-removed $P$-orderings", arXiv:2309.10104,
   https://arxiv.org/abs/2309.10104. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2309_10104.UltraTriple

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# $r$-Removed Distances on Ultra Triples

This module formalizes $r$-removed point-to-set distances (`removedDist`) for ultra triples,
together with their fundamental algebraic, order-theoretic, and projection properties, anchored to
`main.tex` (Sections 2, 3, and 5). All declarations reside in
`namespace Papers.arxiv_2309_10104.UltraTriple`.

## Main declarations

- **Definition of $r$-removed distance**: `removedDist`, `removedDist_def`,
  `removedDist_of_card_le`, `removedDist_empty`,
  `removedDist_zero`, `removedDist_eq_max'`,
  `le_removedDist_of_subset_card`, `exists_powersetCard_removedDist_eq`,
  `removedDist_symm_of_notMem`, `removedDist_flip_of_notMem`,
  `removedDist_mono_pointwise`.
- **Sorted-list characterization and step-function bridge**: `sort_map_monotone`,
  `removedDist_eq_sum_drop_sort`, `sum_drop_sort_map_monotone`.
- **Projection monotonicity**: `IsUltraTriple.removedDist_isListProj_le`,
  `IsUltraTriple.removedDist_listProj_le`.
- **Property `(S)`**: `removedDist_le_of_forall_le`,
  `IsUltraTriple.removedDist_swap_eq`.
- **Concrete witnesses on `Fin 3`**: `removedDist_finThree_zero`,
  `removedDist_finThree_one`, `removedDist_finThree_two`,
  `witness_finThree_removedDist_swap_eq`,
  `witness_finThree_removedDist_isListProj_lt`,
  `not_removedDist_swap_eq_abs_finThree`.

## Source correspondence

Anchored to `main.tex`:

- Definition 2 (`dist_r`): `removedDist` and its evaluation and extremality API.
- Proposition 3: `IsUltraTriple.removedDist_isListProj_le`
  and `IsUltraTriple.removedDist_listProj_le`.
- Lemma 1 (adjacent-swap identity) / property `(S1)` of Definition 9:
  `IsUltraTriple.removedDist_swap_eq`.
- Property `(S2)` of Definition 9: `removedDist_le_of_forall_le`.
- Lemma 3 step-function bridge: `sort_map_monotone`, `removedDist_eq_sum_drop_sort`, and
  `sum_drop_sort_map_monotone`.
-/

@[expose] public section

namespace Papers.arxiv_2309_10104.UltraTriple

/-! ### 1. Definition and Basic API of `removedDist` -/

section RemovedDist

/-- The $r$-removed distance from `v` to a finite set `C` with respect to `d`: if `C.card ≤ r`,
this is `0`; otherwise it is the maximum of `∑ x ∈ A, d x v` over all `(C.card - r)`-element
subsets `A ⊆ C`. -/
noncomputable def removedDist {E : Type*}
    (d : E → E → ℝ) (r : ℕ) (C : Finset E) (v : E) : ℝ :=
  if C.card ≤ r then 0
  else ((C.powersetCard (C.card - r)).image fun A ↦ ∑ x ∈ A, d x v).max'
    (Finset.image_nonempty.mpr (Finset.powersetCard_nonempty.mpr (Nat.sub_le C.card r)))

/-- Definitional unfolding of `UltraTriple.removedDist`. -/
theorem removedDist_def {E : Type*}
    (d : E → E → ℝ) (r : ℕ) (C : Finset E) (v : E) :
    removedDist d r C v =
      if C.card ≤ r then 0
      else ((C.powersetCard (C.card - r)).image fun A ↦ ∑ x ∈ A, d x v).max'
        (Finset.image_nonempty.mpr (Finset.powersetCard_nonempty.mpr (Nat.sub_le C.card r))) :=
  rfl

/-- When `C.card ≤ r`, the $r$-removed distance `removedDist d r C v` vanishes. -/
@[simp, grind =]
lemma removedDist_of_card_le {E : Type*}
    (d : E → E → ℝ) {r : ℕ} {C : Finset E} (h : C.card ≤ r) (v : E) :
    removedDist d r C v = 0 := by
  simp [removedDist_def, h]

/-- The $r$-removed distance to the empty set is `0`. -/
lemma removedDist_empty {E : Type*}
    (d : E → E → ℝ) (r : ℕ) (v : E) :
    removedDist d r ∅ v = 0 :=
  removedDist_of_card_le d (by simp) v

/-- The $0$-removed distance to `C` is the full sum `∑ x ∈ C, d x v`. -/
@[simp, grind =]
lemma removedDist_zero {E : Type*}
    (d : E → E → ℝ) (C : Finset E) (v : E) :
    removedDist d 0 C v = ∑ x ∈ C, d x v := by
  by_cases hC : C.card ≤ 0
  · rw [removedDist_of_card_le d hC, Finset.card_eq_zero.mp (Nat.le_zero.mp hC), Finset.sum_empty]
  · simp [removedDist_def, hC]

/-- When `r < C.card`, `removedDist d r C v` equals the maximum subset sum over
`C.powersetCard (C.card - r)`. -/
lemma removedDist_eq_max' {E : Type*}
    (d : E → E → ℝ) {r : ℕ} {C : Finset E} (h : r < C.card) (v : E) :
    removedDist d r C v =
      ((C.powersetCard (C.card - r)).image fun A ↦ ∑ x ∈ A, d x v).max'
        (Finset.image_nonempty.mpr (Finset.powersetCard_nonempty.mpr (Nat.sub_le C.card r))) := by
  simp [removedDist_def, h.not_ge]

/-- Every `(C.card - r)`-element subset `A ⊆ C` has sum at most `removedDist d r C v`. -/
theorem le_removedDist_of_subset_card {E : Type*}
    (d : E → E → ℝ) {r : ℕ} {C A : Finset E} (hAC : A ⊆ C) (hcard : A.card = C.card - r)
    (v : E) :
    ∑ x ∈ A, d x v ≤ removedDist d r C v := by
  by_cases hC : C.card ≤ r
  · have hA0 : A.card = 0 := hcard.trans (Nat.sub_eq_zero_of_le hC)
    have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
    subst hAe
    simp [hC]
  · rw [removedDist_eq_max' d (Nat.lt_of_not_ge hC) v]
    refine Finset.le_max' _ _ ?_
    exact Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨hAC, hcard⟩)

/-- There exists a `(C.card - r)`-element subset `A ⊆ C` whose distance sum achieves
`removedDist d r C v`. -/
theorem exists_powersetCard_removedDist_eq {E : Type*}
    (d : E → E → ℝ) (r : ℕ) (C : Finset E) (v : E) :
    ∃ A ∈ C.powersetCard (C.card - r), ∑ x ∈ A, d x v = removedDist d r C v := by
  by_cases hC : C.card ≤ r
  · refine ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset C, ?_⟩, ?_⟩
    · simp [Nat.sub_eq_zero_of_le hC]
    · simp [hC]
  · rw [removedDist_eq_max' d (Nat.lt_of_not_ge hC) v]
    have hmem :
        ((C.powersetCard (C.card - r)).image fun A ↦ ∑ x ∈ A, d x v).max'
            (Finset.image_nonempty.mpr
              (Finset.powersetCard_nonempty.mpr (Nat.sub_le C.card r))) ∈
          (C.powersetCard (C.card - r)).image fun A ↦ ∑ x ∈ A, d x v :=
      Finset.max'_mem _ _
    obtain ⟨A, hA, hsum⟩ := Finset.mem_image.mp hmem
    exact ⟨A, hA, hsum⟩

/-- For an ultra triple distance `d` and a point `v ∉ C`, `removedDist d r C v` is unchanged
upon reversing `d x v` to `d v x` inside the subset-sum maximum. -/
theorem removedDist_symm_of_notMem {E : Type*} {d : E → E → ℝ}
    [IsUltraTriple E d] (r : ℕ) {C : Finset E} {v : E} (hv : v ∉ C) :
    removedDist d r C v =
      if C.card ≤ r then 0
      else ((C.powersetCard (C.card - r)).image fun A ↦ ∑ x ∈ A, d v x).max'
        (Finset.image_nonempty.mpr (Finset.powersetCard_nonempty.mpr (Nat.sub_le C.card r))) := by
  rw [removedDist_def]
  by_cases hC : C.card ≤ r
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    have himg :
        ((C.powersetCard (C.card - r)).image fun A ↦ ∑ x ∈ A, d x v) =
          ((C.powersetCard (C.card - r)).image fun A ↦ ∑ x ∈ A, d v x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_powersetCard]
      constructor <;> rintro ⟨A, ⟨hAC, hcard⟩, rfl⟩ <;> refine ⟨A, ⟨hAC, hcard⟩, ?_⟩
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : v ≠ x := fun h ↦ hv (h.symm ▸ hAC hx)
        exact IsUltraTriple.symm hne
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ v := fun h ↦ hv (h ▸ hAC hx)
        exact IsUltraTriple.symm hne
    congr 1

/-- For an ultra triple distance `d` and a point `v ∉ C`, `removedDist d r C v` equals the
$r$-removed distance with swapped distance arguments `fun a b ↦ d b a`. -/
theorem removedDist_flip_of_notMem {E : Type*} {d : E → E → ℝ}
    [IsUltraTriple E d] (r : ℕ) {C : Finset E} {v : E} (hv : v ∉ C) :
    removedDist d r C v = removedDist (fun a b ↦ d b a) r C v :=
  removedDist_symm_of_notMem r hv

/-- Pointwise monotonicity of `removedDist` across two distance functions and target points. -/
theorem removedDist_mono_pointwise {E : Type*}
    {d₁ d₂ : E → E → ℝ} {r : ℕ} {C : Finset E} {x y : E}
    (hle : ∀ c ∈ C, d₁ c x ≤ d₂ c y) :
    removedDist d₁ r C x ≤ removedDist d₂ r C y := by
  by_cases hC : C.card ≤ r
  · simp [hC]
  · obtain ⟨A, hA, hsum⟩ := exists_powersetCard_removedDist_eq d₁ r C x
    obtain ⟨hAC, hcard⟩ := Finset.mem_powersetCard.mp hA
    calc
      removedDist d₁ r C x = ∑ c ∈ A, d₁ c x := hsum.symm
      _ ≤ ∑ c ∈ A, d₂ c y := Finset.sum_le_sum fun c hc ↦ hle c (hAC hc)
      _ ≤ removedDist d₂ r C y := le_removedDist_of_subset_card d₂ hAC hcard y

/-- Monotonicity of `removedDist d r C` in the target point when distances from points of `C`
increase pointwise. -/
theorem removedDist_le_of_forall_le {E : Type*}
    {d : E → E → ℝ} {r : ℕ} {C : Finset E} {x y : E}
    (hle : ∀ c ∈ C, d c x ≤ d c y) :
    removedDist d r C x ≤ removedDist d r C y :=
  removedDist_mono_pointwise hle

end RemovedDist

/-! ### 2. Sorted-List Characterization and Step-Function Bridge -/

section SortedBridge

/-- Sorting commutes with mapping a monotone function between linear orders. -/
theorem sort_map_monotone {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Multiset α) {g : α → β} (hg : Monotone g) :
    (s.sort (· ≤ ·)).map g = (s.map g).sort (· ≤ ·) := by
  have hp₁ : ((s.sort (· ≤ ·)).map g).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((s.pairwise_sort (· ≤ ·)).imp fun {a b} hab ↦ hg hab)
  have hp₂ : ((s.map g).sort (· ≤ ·)).Pairwise (· ≤ ·) := (s.map g).pairwise_sort (· ≤ ·)
  have hperm : List.Perm ((s.sort (· ≤ ·)).map g) ((s.map g).sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.sort_eq]
  exact hperm.eq_of_pairwise' hp₁ hp₂

private lemma sum_le_sum_drop_of_pairwise :
    ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → ∀ (r : ℕ) (m : Multiset ℝ),
      m ≤ (l : Multiset ℝ) → m.card = l.length - r → m.sum ≤ (l.drop r).sum
  | [], _, r, m, hm, _ => by
    have hm0 : m = 0 := le_bot_iff.mp hm
    simp [hm0]
  | a :: l', hl, 0, m, hm, hcard => by
    have hcard_eq : (a :: l').length ≤ m.card := by simpa using hcard.ge
    have heq : m = ((a :: l' : List ℝ) : Multiset ℝ) :=
      Multiset.eq_of_le_of_card_le hm (by simpa using hcard_eq)
    simp [heq]
  | a :: l', hl, k + 1, m, hm, hcard => by
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.mp hl
    have hcard' : m.card = l'.length - k := by
      simpa [List.length_cons, Nat.succ_sub_succ_eq_sub] using hcard
    by_cases ham : a ∈ m
    · let m' := m.erase a
      have hm_cons : a ::ₘ m' = m := Multiset.cons_erase ham
      have hm'_le : m' ≤ (l' : Multiset ℝ) := by
        have h1 : a ::ₘ m' ≤ a ::ₘ (l' : Multiset ℝ) := by simpa [hm_cons] using hm
        exact (Multiset.cons_le_cons_iff a).mp h1
      have hm'_card : m'.card + 1 = m.card := by
        rw [← Multiset.card_cons a m', hm_cons]
      have hlt_len : m'.card < (l' : Multiset ℝ).card := by
        simp only [Multiset.coe_card]
        omega
      have hne_sub : (l' : Multiset ℝ) - m' ≠ 0 := by
        intro hzero
        have hle : (l' : Multiset ℝ) ≤ m' := tsub_eq_zero_iff_le.mp hzero
        exact hlt_len.not_ge (Multiset.card_le_card hle)
      obtain ⟨b, hb_sub⟩ := Multiset.exists_mem_of_ne_zero hne_sub
      have hb_l' : b ∈ l' := Multiset.mem_of_le (Multiset.sub_le_self _ _) hb_sub
      have hab : a ≤ b := ha b hb_l'
      have hm''_le : b ::ₘ m' ≤ (l' : Multiset ℝ) := by
        rw [← Multiset.singleton_add, ← tsub_add_cancel_of_le hm'_le]
        exact add_le_add (Multiset.singleton_le.mpr hb_sub) le_rfl
      have hm''_card : (b ::ₘ m').card = l'.length - k := by
        rw [Multiset.card_cons, hm'_card, hcard']
      have hsum_le : m.sum ≤ (b ::ₘ m').sum := by
        rw [← hm_cons, Multiset.sum_cons, Multiset.sum_cons]
        exact add_le_add hab le_rfl
      have hrec := sum_le_sum_drop_of_pairwise l' hl' k (b ::ₘ m') hm''_le hm''_card
      exact hsum_le.trans hrec
    · have hm_le' : m ≤ (l' : Multiset ℝ) := by
        have := Multiset.erase_le_erase a hm
        simpa [Multiset.erase_of_notMem ham] using this
      exact sum_le_sum_drop_of_pairwise l' hl' k m hm_le' hcard'

private lemma exists_subset_card_sum_eq_sum_drop_sort {E : Type*}
    (f : E → ℝ) : ∀ (r : ℕ) (C : Finset E),
      ∃ A ∈ C.powersetCard (C.card - r),
        ∑ x ∈ A, f x = (((C.val.map f).sort (· ≤ ·)).drop r).sum
  | 0, C => by
    refine ⟨C, Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, by simp⟩, ?_⟩
    simp only [List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]
    rfl
  | k + 1, C => by
    classical
    by_cases hC : C.Nonempty
    · obtain ⟨c₀, hc₀C, hc₀min⟩ := C.exists_min_image f hC
      let C' := C.erase c₀
      have hc₀C' : c₀ ∉ C' := Finset.notMem_erase c₀ C
      have hC_eq : insert c₀ C' = C := Finset.insert_erase hc₀C
      have hval : C.val = c₀ ::ₘ C'.val := by
        rw [← hC_eq]
        exact Finset.insert_val_of_notMem hc₀C'
      have hmin' : ∀ y ∈ C'.val.map f, f c₀ ≤ y := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        exact hc₀min x (Finset.erase_subset c₀ C hx)
      have hsort :
          ((C.val.map f).sort (· ≤ ·)) = f c₀ :: ((C'.val.map f).sort (· ≤ ·)) := by
        rw [hval, Multiset.map_cons]
        exact Multiset.sort_cons (f c₀) (C'.val.map f) (· ≤ ·) hmin'
      obtain ⟨A, hA, hsum⟩ := exists_subset_card_sum_eq_sum_drop_sort f k C'
      obtain ⟨hAC', hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hcard_C' : C'.card = C.card - 1 := Finset.card_erase_of_mem hc₀C
      refine ⟨A, Finset.mem_powersetCard.mpr ⟨hAC'.trans (Finset.erase_subset _ _), ?_⟩, ?_⟩
      · rw [hAcard, hcard_C', Nat.sub_sub, add_comm 1 k]
      · rw [hsort]
        exact hsum
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      subst hC
      refine ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, by simp⟩, by simp⟩

/-- The $r$-removed distance `removedDist d r C v` equals the sum of all but the `r` smallest
values in the sorted list of `{d x v | x ∈ C}`. -/
theorem removedDist_eq_sum_drop_sort {E : Type*}
    (d : E → E → ℝ) (r : ℕ) (C : Finset E) (v : E) :
    removedDist d r C v = (((C.val.map fun x ↦ d x v).sort (· ≤ ·)).drop r).sum := by
  by_cases hC : C.card ≤ r
  · have hlen : ((C.val.map fun x ↦ d x v).sort (· ≤ ·)).length ≤ r := by
      simpa using hC
    rw [removedDist_of_card_le d hC v, List.drop_of_length_le hlen, List.sum_nil]
  · refine le_antisymm ?_ ?_
    · obtain ⟨A, hA, hsum⟩ := exists_powersetCard_removedDist_eq d r C v
      obtain ⟨hAC, hAcard⟩ := Finset.mem_powersetCard.mp hA
      let l := (C.val.map fun x ↦ d x v).sort (· ≤ ·)
      have hl : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
      have hm_le : A.val.map (fun x ↦ d x v) ≤ (l : Multiset ℝ) := by
        rw [Multiset.sort_eq]
        exact Multiset.map_le_map (Finset.val_le_iff.mpr hAC)
      have hm_card : (A.val.map fun x ↦ d x v).card = l.length - r := by
        simp [l, hAcard]
      have hle := sum_le_sum_drop_of_pairwise l hl r (A.val.map fun x ↦ d x v) hm_le hm_card
      simpa [← hsum] using hle
    · obtain ⟨A, hA, hsum⟩ := exists_subset_card_sum_eq_sum_drop_sort (fun x ↦ d x v) r C
      obtain ⟨hAC, hAcard⟩ := Finset.mem_powersetCard.mp hA
      rw [← hsum]
      exact le_removedDist_of_subset_card d hAC hAcard v

/-- Post-composing the sorted list of distances after dropping the `r` smallest elements by a
monotone function `g : ℝ → ℝ` equals `removedDist (fun a b ↦ g (d a b)) r C v`. -/
theorem sum_drop_sort_map_monotone {E : Type*}
    (d : E → E → ℝ) (r : ℕ) (C : Finset E) (v : E) {g : ℝ → ℝ} (hg : Monotone g) :
    ((((C.val.map fun x ↦ d x v).sort (· ≤ ·)).drop r).map g).sum =
      removedDist (fun a b ↦ g (d a b)) r C v := by
  rw [List.map_drop, sort_map_monotone _ hg, Multiset.map_map]
  exact (removedDist_eq_sum_drop_sort (fun a b ↦ g (d a b)) r C v).symm

end SortedBridge

/-! ### 3. Ordered Projection Monotonicity -/

section ProjMonotonicity

/-- Ordered set projections decrease $r$-removed distances: for an ultra triple distance `d`, a
nodup list `C`, an ordered projection `V` of `C` onto `A`, and any remaining point
`v ∈ A \ V.toFinset`, one has `removedDist d r V.toFinset v ≤ removedDist d r C.toFinset v`. -/
theorem IsUltraTriple.removedDist_isListProj_le {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    [IsUltraTriple E d] (r : ℕ) {C : List E} (hC : C.Nodup) {A : Finset E} {V : List E}
    (hV : IsListProj d C A V) {v : E} (hv : v ∈ A \ V.toFinset) :
    removedDist d r V.toFinset v ≤ removedDist d r C.toFinset v := by
  let n := C.length
  have hVlen : V.length = n := hV.length_eq
  have hVnodup : V.Nodup := hV.nodup
  let gV : Fin n ↪ E :=
    ⟨fun i ↦ V[i.1]'(lt_of_lt_of_eq i.2 hVlen.symm), fun i j hij ↦
      Fin.ext (hVnodup.getElem_inj_iff.mp hij)⟩
  let gC : Fin n ↪ E :=
    ⟨fun i ↦ C[i.1]'i.2, fun i j hij ↦
      Fin.ext (hC.getElem_inj_iff.mp hij)⟩
  have hmapV : (Finset.univ : Finset (Fin n)).map gV = V.toFinset := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, List.mem_toFinset, gV]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem (lt_of_lt_of_eq i.2 hVlen.symm)
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, lt_of_lt_of_eq hi hVlen⟩, rfl⟩
  have hmapC : (Finset.univ : Finset (Fin n)).map gC = C.toFinset := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, List.mem_toFinset, gC]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem i.2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, hi⟩, rfl⟩
  have hcardV : V.toFinset.card = n := by rw [← hmapV, Finset.card_map, Finset.card_fin]
  have hcardC : C.toFinset.card = n := by rw [← hmapC, Finset.card_map, Finset.card_fin]
  by_cases hn : n ≤ r
  · simp [hcardV, hcardC, hn]
  · obtain ⟨S, hS, hsumS⟩ := exists_powersetCard_removedDist_eq d r V.toFinset v
    obtain ⟨hSV, hScard⟩ := Finset.mem_powersetCard.mp hS
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ gV i ∈ S
    have hIS : I.map gV = S := by
      ext x
      simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hiS, rfl⟩
        exact hiS
      · intro hxS
        have hxV : x ∈ (Finset.univ : Finset (Fin n)).map gV := hmapV ▸ hSV hxS
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hxV
        exact ⟨i, hi ▸ hxS, hi⟩
    have hIcard : I.card = n - r := by
      rw [← Finset.card_map gV, hIS, hScard, hcardV]
    let T : Finset E := I.map gC
    have hTC : T ⊆ C.toFinset := by
      rw [← hmapC]
      exact Finset.map_subset_map.mpr (Finset.subset_univ I)
    have hTcard : T.card = C.toFinset.card - r := by
      rw [Finset.card_map, hIcard, hcardC]
    have hle_pt : ∀ i : Fin n, d (gV i) v ≤ d (gC i) v := by
      intro i
      obtain ⟨hvA, hvV⟩ := Finset.mem_sdiff.mp hv
      have hiV : i.1 < V.length := lt_of_lt_of_eq i.2 hVlen.symm
      have hv_take : v ∉ (V.take i.1).toFinset := by
        intro hmem
        exact hvV (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hmem)))
      have hv_sdiff : v ∈ A \ (V.take i.1).toFinset := Finset.mem_sdiff.mpr ⟨hvA, hv_take⟩
      have hne : v ≠ gV i := by
        intro heq
        exact hvV (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hiV))
      exact IsUltraTriple.dist_proj_le' (hV.mem_projSet hiV) hv_sdiff hne
    calc
      removedDist d r V.toFinset v = ∑ x ∈ S, d x v := hsumS.symm
      _ = ∑ i ∈ I, d (gV i) v := by rw [← hIS, Finset.sum_map]
      _ ≤ ∑ i ∈ I, d (gC i) v := Finset.sum_le_sum fun i _ ↦ hle_pt i
      _ = ∑ x ∈ T, d x v := (Finset.sum_map I gC (fun x ↦ d x v)).symm
      _ ≤ removedDist d r C.toFinset v := le_removedDist_of_subset_card d hTC hTcard v

/-- Specialization of `IsUltraTriple.removedDist_isListProj_le` to the canonical ordered
projection `listProj d C A`. -/
theorem IsUltraTriple.removedDist_listProj_le {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    [IsUltraTriple E d] (r : ℕ) {C : List E} (hC : C.Nodup) {A : Finset E}
    (hcard : C.length ≤ A.card) {v : E} (hv : v ∈ A \ (listProj d C A).toFinset) :
    removedDist d r (listProj d C A).toFinset v ≤ removedDist d r C.toFinset v :=
  IsUltraTriple.removedDist_isListProj_le r hC (listProj_isListProj d hcard) hv

end ProjMonotonicity

/-! ### 4. Adjacent-Swap Identity `(S1)` -/

section SwapIdentity

private lemma sort_eq_append_of_filter {E : Type*} [DecidableEq E]
    (C R : Finset E) (hRC : R ⊆ C) (f : E → ℝ) (z : ℝ)
    (hS : ∀ j ∈ C \ R, f j ≤ z) (hR : ∀ j ∈ R, z ≤ f j) :
    (C.val.map f).sort (· ≤ ·) =
      (((C \ R).val.map f).sort (· ≤ ·)) ++ ((R.val.map f).sort (· ≤ ·)) := by
  let lS := ((C \ R).val.map f).sort (· ≤ ·)
  let lR := (R.val.map f).sort (· ≤ ·)
  have hval : C.val = (C \ R).val + R.val := by
    have h1 : C = (C \ R).disjUnion R Finset.sdiff_disjoint := by
      rw [Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hRC]
    exact congrArg Finset.val h1
  have hp : (lS ++ lR).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩
    intro u hu w hw
    rw [Multiset.mem_sort, Multiset.mem_map] at hu hw
    obtain ⟨j₁, hj₁, rfl⟩ := hu
    obtain ⟨j₂, hj₂, rfl⟩ := hw
    exact (hS j₁ hj₁).trans (hR j₂ hj₂)
  have hperm : List.Perm ((C.val.map f).sort (· ≤ ·)) (lS ++ lR) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq,
      Multiset.sort_eq, hval, Multiset.map_add]
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hp

private lemma sort_insert_eq_append_cons {E : Type*} [DecidableEq E]
    (C R : Finset E) (hRC : R ⊆ C) (f : E → ℝ) (x : E) (hx : x ∉ C) (z : ℝ)
    (hfx : f x = z) (hS : ∀ j ∈ C \ R, f j ≤ z) (hR : ∀ j ∈ R, z ≤ f j) :
    ((insert x C).val.map f).sort (· ≤ ·) =
      (((C \ R).val.map f).sort (· ≤ ·)) ++ (z :: ((R.val.map f).sort (· ≤ ·))) := by
  let lS := ((C \ R).val.map f).sort (· ≤ ·)
  let lR := (R.val.map f).sort (· ≤ ·)
  have hvalC : C.val = (C \ R).val + R.val := by
    have h1 : C = (C \ R).disjUnion R Finset.sdiff_disjoint := by
      rw [Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hRC]
    exact congrArg Finset.val h1
  have hp_cons : (z :: lR).Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, Multiset.pairwise_sort _ _⟩
    intro w hw
    rw [Multiset.mem_sort, Multiset.mem_map] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    exact hR j hj
  have hp : (lS ++ (z :: lR)).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, hp_cons, ?_⟩
    intro u hu w hw
    rw [Multiset.mem_sort, Multiset.mem_map] at hu
    obtain ⟨j₁, hj₁, rfl⟩ := hu
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hS j₁ hj₁
    · rw [Multiset.mem_sort, Multiset.mem_map] at hw'
      obtain ⟨j₂, hj₂, rfl⟩ := hw'
      exact (hS j₁ hj₁).trans (hR j₂ hj₂)
  have hperm : List.Perm (((insert x C).val.map f).sort (· ≤ ·)) (lS ++ (z :: lR)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← List.singleton_append (l := lR),
      ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.sort_eq,
      Multiset.sort_eq, Finset.insert_val_of_notMem hx, hvalC, Multiset.map_cons,
      Multiset.map_add, hfx]
    simp only [← Multiset.singleton_add, add_assoc, add_left_comm, add_comm]
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hp

/-- Adjacent-swap identity `(S1)` for $r$-removed distances of an ultra triple: for distinct
points `a, b ∉ C`, the swap sum `removedDist d r C a + removedDist d r (insert a C) b` equals
`removedDist d r C b + removedDist d r (insert b C) a`. -/
theorem IsUltraTriple.removedDist_swap_eq {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    [IsUltraTriple E d] (r : ℕ) {C : Finset E} {a b : E}
    (ha : a ∉ C) (hb : b ∉ C) (hab : a ≠ b) :
    removedDist d r C a + removedDist d r (insert a C) b =
      removedDist d r C b + removedDist d r (insert b C) a := by
  classical
  let z := d a b
  have hz_ba : d b a = z := IsUltraTriple.symm hab.symm
  let R := C.filter fun j ↦ z < d j a ∧ z < d j b
  have hRC : R ⊆ C := Finset.filter_subset _ C
  have hR_eq : ∀ j ∈ R, d j a = d j b := by
    intro j hj
    obtain ⟨hjC, hja, hjb⟩ := Finset.mem_filter.mp hj
    have hj_ne_a : j ≠ a := fun h ↦ ha (h ▸ hjC)
    have hj_ne_b : j ≠ b := fun h ↦ hb (h ▸ hjC)
    have h1 : d j a ≤ max (d j b) (d a b) := IsUltraTriple.ultrametric hj_ne_a hab hj_ne_b
    have h2 : d j b ≤ max (d j a) (d b a) := IsUltraTriple.ultrametric hj_ne_b hab.symm hj_ne_a
    rw [hz_ba] at h2
    have h1' : d j a ≤ d j b := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le_of_gt hja)
    have h2' : d j b ≤ d j a := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h (not_le_of_gt hjb)
    exact le_antisymm h1' h2'
  have hR_ge : ∀ j ∈ R, z ≤ d j a ∧ z ≤ d j b := by
    intro j hj
    obtain ⟨_, hja, hjb⟩ := Finset.mem_filter.mp hj
    exact ⟨hja.le, hjb.le⟩
  have hS_le : ∀ j ∈ C \ R, d j a ≤ z ∧ d j b ≤ z := by
    intro j hj
    obtain ⟨hjC, hjR⟩ := Finset.mem_sdiff.mp hj
    have hnot : ¬ (z < d j a ∧ z < d j b) := fun h ↦ hjR (Finset.mem_filter.mpr ⟨hjC, h⟩)
    have hj_ne_a : j ≠ a := fun h ↦ ha (h ▸ hjC)
    have hj_ne_b : j ≠ b := fun h ↦ hb (h ▸ hjC)
    have h1 : d j a ≤ max (d j b) (d a b) := IsUltraTriple.ultrametric hj_ne_a hab hj_ne_b
    have h2 : d j b ≤ max (d j a) (d b a) := IsUltraTriple.ultrametric hj_ne_b hab.symm hj_ne_a
    rw [hz_ba] at h2
    rcases not_and_or.mp hnot with hle_a | hle_b
    · have hle_a' : d j a ≤ z := not_lt.mp hle_a
      exact ⟨hle_a', h2.trans (max_le hle_a' le_rfl)⟩
    · have hle_b' : d j b ≤ z := not_lt.mp hle_b
      exact ⟨h1.trans (max_le hle_b' le_rfl), hle_b'⟩
  let fa : E → ℝ := fun j ↦ d j a
  let fb : E → ℝ := fun j ↦ d j b
  let lSa := ((C \ R).val.map fa).sort (· ≤ ·)
  let lSb := ((C \ R).val.map fb).sort (· ≤ ·)
  let lRa := (R.val.map fa).sort (· ≤ ·)
  let lRb := (R.val.map fb).sort (· ≤ ·)
  have hR_map : R.val.map fa = R.val.map fb :=
    Multiset.map_congr rfl fun j hj ↦ hR_eq j (Finset.mem_def.mpr hj)
  have hlR : lRa = lRb := by simp [lRa, lRb, hR_map]
  have hs1 : (C.val.map fa).sort (· ≤ ·) = lSa ++ lRa :=
    sort_eq_append_of_filter C R hRC fa z (fun j hj ↦ (hS_le j hj).1) (fun j hj ↦ (hR_ge j hj).1)
  have hs2 : (C.val.map fb).sort (· ≤ ·) = lSb ++ lRb :=
    sort_eq_append_of_filter C R hRC fb z (fun j hj ↦ (hS_le j hj).2) (fun j hj ↦ (hR_ge j hj).2)
  have hs3 : ((insert a C).val.map fb).sort (· ≤ ·) = lSb ++ (z :: lRb) :=
    sort_insert_eq_append_cons C R hRC fb a ha z rfl
      (fun j hj ↦ (hS_le j hj).2) (fun j hj ↦ (hR_ge j hj).2)
  have hs4 : ((insert b C).val.map fa).sort (· ≤ ·) = lSa ++ (z :: lRa) :=
    sort_insert_eq_append_cons C R hRC fa b hb z hz_ba
      (fun j hj ↦ (hS_le j hj).1) (fun j hj ↦ (hR_ge j hj).1)
  rw [removedDist_eq_sum_drop_sort d r C a, removedDist_eq_sum_drop_sort d r (insert a C) b,
    removedDist_eq_sum_drop_sort d r C b, removedDist_eq_sum_drop_sort d r (insert b C) a]
  change (((C.val.map fa).sort (· ≤ ·)).drop r).sum +
      ((((insert a C).val.map fb).sort (· ≤ ·)).drop r).sum =
    (((C.val.map fb).sort (· ≤ ·)).drop r).sum +
      ((((insert b C).val.map fa).sort (· ≤ ·)).drop r).sum
  rw [hs1, hs2, hs3, hs4, ← hlR]
  have hlen_a : lSa.length = (C \ R).card := by simp [lSa, Finset.card_def]
  have hlen_b : lSb.length = (C \ R).card := by simp [lSb, Finset.card_def]
  by_cases hr : r ≤ (C \ R).card
  · simp only [List.drop_append_of_le_length (hlen_a ▸ hr),
      List.drop_append_of_le_length (hlen_b ▸ hr), List.sum_append, List.sum_cons,
      add_assoc, add_left_comm, add_comm]
  · have hlt : (C \ R).card < r := Nat.lt_of_not_ge hr
    have hr1 : lSa.length ≤ r := hlen_a ▸ hlt.le
    have hr2 : lSb.length ≤ r := hlen_b ▸ hlt.le
    rw [List.drop_append, List.drop_of_length_le hr1, List.nil_append,
      List.drop_append, List.drop_of_length_le hr2, List.nil_append,
      List.drop_append, List.drop_of_length_le hr2, List.nil_append,
      List.drop_append, List.drop_of_length_le hr1, List.nil_append,
      hlen_a, hlen_b]

end SwapIdentity

/-! ### 5. Concrete Non-Vacuity Witnesses on `Fin 3` -/

section Witness

/-- Concrete evaluation of `removedDist finThreeUltraDist` at `r = 0` on `{1, 2}` from `0`,
witnessing negative $r$-removed distance `-1`. -/
theorem removedDist_finThree_zero :
    removedDist finThreeUltraDist 0 ({1, 2} : Finset (Fin 3)) 0 = -1 := by
  rw [removedDist_zero]
  have hne : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h10 : finThreeUltraDist 1 0 = -1 := rfl
  have h20 : finThreeUltraDist 2 0 = 0 := rfl
  rw [Finset.sum_insert hne, Finset.sum_singleton, h10, h20]
  norm_num

/-- Concrete evaluation of `removedDist finThreeUltraDist` at `r = 1` on `{1, 2}` from `0`,
removing the smallest distance `-1` to leave `0`. -/
theorem removedDist_finThree_one :
    removedDist finThreeUltraDist 1 ({1, 2} : Finset (Fin 3)) 0 = 0 := by
  have hle : 0 ≤ removedDist finThreeUltraDist 1 ({1, 2} : Finset (Fin 3)) 0 := by
    have hsub : ({2} : Finset (Fin 3)) ⊆ ({1, 2} : Finset (Fin 3)) := by decide
    have hcard : ({2} : Finset (Fin 3)).card = ({1, 2} : Finset (Fin 3)).card - 1 := by decide
    have h20 : finThreeUltraDist 2 0 = 0 := rfl
    simpa [h20] using
      le_removedDist_of_subset_card finThreeUltraDist hsub hcard (0 : Fin 3)
  have hge : removedDist finThreeUltraDist 1 ({1, 2} : Finset (Fin 3)) 0 ≤ 0 := by
    obtain ⟨A, hA, hsum⟩ :=
      exists_powersetCard_removedDist_eq finThreeUltraDist 1 ({1, 2} : Finset (Fin 3)) 0
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    rw [← hsum]
    have hsum_le : ∑ x ∈ A, finThreeUltraDist x 0 ≤ ∑ _x ∈ A, (0 : ℝ) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have h00 : finThreeUltraDist 0 0 = 0 := rfl
      have h10 : finThreeUltraDist 1 0 = -1 := rfl
      have h20 : finThreeUltraDist 2 0 = 0 := rfl
      rcases x with ⟨x, hx⟩
      match x with
      | 0 => exact h00.le
      | 1 =>
        have h1_eq : (⟨1, hx⟩ : Fin 3) = 1 := rfl
        rw [h1_eq, h10]
        norm_num
      | 2 => exact h20.le
      | _ + 3 => omega
    simpa using hsum_le
  exact le_antisymm hge hle

/-- Concrete evaluation of `removedDist finThreeUltraDist` at `r = 2` on `{1, 2}` from `0`,
where `C.card ≤ r` yields `0`. -/
theorem removedDist_finThree_two :
    removedDist finThreeUltraDist 2 ({1, 2} : Finset (Fin 3)) 0 = 0 :=
  removedDist_of_card_le finThreeUltraDist (by decide) 0

/-- Concrete non-vacuity witness instantiating `IsUltraTriple.removedDist_swap_eq` on
`finThreeUltraDist` at `r = 0` and `r = 1`. -/
theorem witness_finThree_removedDist_swap_eq :
    removedDist finThreeUltraDist 0 ({2} : Finset (Fin 3)) 0 +
        removedDist finThreeUltraDist 0 (insert 0 ({2} : Finset (Fin 3))) 1 =
      removedDist finThreeUltraDist 0 ({2} : Finset (Fin 3)) 1 +
        removedDist finThreeUltraDist 0 (insert 1 ({2} : Finset (Fin 3))) 0 ∧
    removedDist finThreeUltraDist 1 ({2} : Finset (Fin 3)) 0 +
        removedDist finThreeUltraDist 1 (insert 0 ({2} : Finset (Fin 3))) 1 =
      removedDist finThreeUltraDist 1 ({2} : Finset (Fin 3)) 1 +
        removedDist finThreeUltraDist 1 (insert 1 ({2} : Finset (Fin 3))) 0 := by
  have hUT : IsUltraTriple (Fin 3) finThreeUltraDist := isUltraTriple_finThreeUltraDist
  refine ⟨?_, ?_⟩ <;>
    exact IsUltraTriple.removedDist_swap_eq _ (by decide) (by decide) (by decide)

/-- Concrete non-vacuity witness instantiating `IsUltraTriple.removedDist_isListProj_le` on
`finThreeUltraDist`, showing strict projection decrease `-1 < 0`. -/
theorem witness_finThree_removedDist_isListProj_lt :
    removedDist finThreeUltraDist 0 ([0] : List (Fin 3)).toFinset 1 ≤
      removedDist finThreeUltraDist 0 ([2] : List (Fin 3)).toFinset 1 ∧
    removedDist finThreeUltraDist 0 ([0] : List (Fin 3)).toFinset 1 <
      removedDist finThreeUltraDist 0 ([2] : List (Fin 3)).toFinset 1 := by
  have hUT : IsUltraTriple (Fin 3) finThreeUltraDist := isUltraTriple_finThreeUltraDist
  have hproj : IsListProj finThreeUltraDist [2] ({0, 1} : Finset (Fin 3)) [0] := by
    simpa using isListProj_finThree_zero_one.take 1
  have hle :
      removedDist finThreeUltraDist 0 ([0] : List (Fin 3)).toFinset 1 ≤
        removedDist finThreeUltraDist 0 ([2] : List (Fin 3)).toFinset 1 :=
    IsUltraTriple.removedDist_isListProj_le 0 (by decide) hproj (by decide)
  refine ⟨hle, ?_⟩
  have h01 : finThreeUltraDist 0 1 = -1 := finThreeUltraDist_zero_one
  have h21 : finThreeUltraDist 2 1 = 0 := rfl
  simp [removedDist_zero, h01, h21]

/-- Euclidean distance `fun a b : Fin 3 ↦ |(a : ℝ) - b|` fails the adjacent-swap identity at
`r = 1`, showing the ultra triple hypothesis on `d` is essential. -/
theorem not_removedDist_swap_eq_abs_finThree :
    let d : Fin 3 → Fin 3 → ℝ := fun a b ↦ |(a : ℝ) - b|
    removedDist d 1 ({2} : Finset (Fin 3)) 0 +
        removedDist d 1 (insert 0 ({2} : Finset (Fin 3))) 1 ≠
      removedDist d 1 ({2} : Finset (Fin 3)) 1 +
        removedDist d 1 (insert 1 ({2} : Finset (Fin 3))) 0 := by
  intro d
  have h1 : removedDist d 1 ({2} : Finset (Fin 3)) 0 = 0 :=
    removedDist_of_card_le d (by decide) 0
  have h2 : removedDist d 1 ({2} : Finset (Fin 3)) 1 = 0 :=
    removedDist_of_card_le d (by decide) 1
  have h3 : removedDist d 1 (insert 0 ({2} : Finset (Fin 3))) 1 = 1 := by
    have hle : 1 ≤ removedDist d 1 (insert 0 ({2} : Finset (Fin 3))) 1 := by
      have hsub : ({0} : Finset (Fin 3)) ⊆ insert 0 ({2} : Finset (Fin 3)) := by decide
      have hcard : ({0} : Finset (Fin 3)).card = (insert 0 ({2} : Finset (Fin 3))).card - 1 := by
        decide
      simpa [d] using le_removedDist_of_subset_card d hsub hcard 1
    have hge : removedDist d 1 (insert 0 ({2} : Finset (Fin 3))) 1 ≤ 1 := by
      obtain ⟨A, hA, hsum⟩ :=
        exists_powersetCard_removedDist_eq d 1 (insert 0 ({2} : Finset (Fin 3))) 1
      obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      rw [← hsum]
      have hsum_le : ∑ x ∈ A, d x 1 ≤ ∑ _x ∈ A, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hx' : x = 0 ∨ x = 2 := by
          have : x ∈ insert (0 : Fin 3) ({2} : Finset (Fin 3)) := hAsub hx
          simpa using this
        rcases hx' with rfl | rfl
        · simp only [d, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
          rw [abs_of_neg (by norm_num), zero_sub, neg_neg]
        · simp only [d, Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one]
          rw [abs_of_pos (by norm_num), sub_le_iff_le_add, one_add_one_eq_two]
      have hA1 : A.card = 1 := by simpa using hAcard
      simpa [hA1] using hsum_le
    exact le_antisymm hge hle
  have h4 : removedDist d 1 (insert 1 ({2} : Finset (Fin 3))) 0 = 2 := by
    have hle : 2 ≤ removedDist d 1 (insert 1 ({2} : Finset (Fin 3))) 0 := by
      have hsub : ({2} : Finset (Fin 3)) ⊆ insert 1 ({2} : Finset (Fin 3)) := by decide
      have hcard : ({2} : Finset (Fin 3)).card = (insert 1 ({2} : Finset (Fin 3))).card - 1 := by
        decide
      have hle' := le_removedDist_of_subset_card d hsub hcard 0
      simp only [Finset.sum_singleton, d, Fin.val_two, Fin.val_zero, Nat.cast_ofNat,
        Nat.cast_zero] at hle'
      rw [abs_of_pos (by norm_num), sub_zero] at hle'
      exact hle'
    have hge : removedDist d 1 (insert 1 ({2} : Finset (Fin 3))) 0 ≤ 2 := by
      obtain ⟨A, hA, hsum⟩ :=
        exists_powersetCard_removedDist_eq d 1 (insert 1 ({2} : Finset (Fin 3))) 0
      obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      rw [← hsum]
      have hsum_le : ∑ x ∈ A, d x 0 ≤ ∑ _x ∈ A, (2 : ℝ) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hx' : x = 1 ∨ x = 2 := by
          have : x ∈ insert (1 : Fin 3) ({2} : Finset (Fin 3)) := hAsub hx
          simpa using this
        rcases hx' with rfl | rfl
        · simp only [d, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero]
          rw [abs_of_pos (by norm_num), sub_zero]
          norm_num
        · simp only [d, Fin.val_two, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero]
          rw [abs_of_pos (by norm_num), sub_zero]
      have hA1 : A.card = 1 := by simpa using hAcard
      simpa [hA1] using hsum_le
    exact le_antisymm hge hle
  rw [h1, h2, h3, h4]
  norm_num

end Witness

end Papers.arxiv_2309_10104.UltraTriple
