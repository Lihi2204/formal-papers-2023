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

public import PaperLib.Combinatorics.Matroid.Greedoid.Strong
public import Papers.arxiv_2309_10104.RemovedDist

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Property `(S)`, Strong Property `(S)`, and General Perimeters

This module axiomatizes Property `(S)` (`IsPropertyS`) and its strengthened equicardinal-pair
form Strong Property `(S)` (`IsStrongPropertyS`), develops ordered and unordered set perimeters
(`orderedPerim`, `setPerim`) and greedy permutations (`IsGreedyPerm`), establishes the general
greedy-maximality, increment-invariance, and strong-greedoid theorems under `IsStrongPropertyS`,
proves that monotone-weighted sorted distance sums satisfy `IsStrongPropertyS`
(`IsStrongPropertyS.sortedSumDist`), and supplies a concrete `Fin 5` counterexample separating
literal `IsPropertyS` from `IsStrongPropertyS`. All declarations reside in
`namespace Papers.arxiv_2309_10104.UltraTriple`.

## Main declarations

- **Property `(S)` and Strong Property `(S)`**: `IsPropertyS`,
  `isPropertyS_def`, `isPropertyS_iff`,
  `IsStrongPropertyS`, `isStrongPropertyS_def`,
  `isStrongPropertyS_iff`, `IsStrongPropertyS.toIsPropertyS`,
  `IsStrongPropertyS.mono_single`, `IsStrongPropertyS.listProj_le`,
  `IsStrongPropertyS.removedDist`.
- **Ordered and set perimeters**: `orderedPerim`, `orderedPerim_def`,
  `orderedPerim_nil`, `orderedPerim_append_singleton`,
  `orderedPerim_eq_sum_w_add_sum_dist`,
  `orderedPerim_eq_sum_toFinset_add_sum_dist`,
  `orderedPerim_eq_of_perm`, `orderedPerim_perm_iff_swap_eq`,
  `setPerim`, `setPerim_def`, `setPerim_empty`,
  `setPerim_singleton`, `orderedPerim_eq_setPerim`,
  `setPerim_insert`, `setPerim_erase_add`.
- **Greedy permutations and general `IsStrongPropertyS` theorems**: `IsGreedyPerm`,
  `isGreedyPerm_def`, `isGreedyPerm_iff`,
  `IsGreedyPerm.take`, `IsGreedyPerm.increment_le`,
  `exists_isGreedyPerm`, `HasMaxSetPerim`,
  `hasMaxSetPerim_def`, `hasMaxSetPerim_iff`,
  `HasMaxSetPerim.empty`, `exists_hasMaxSetPerim`,
  `IsGreedyPerm.hasMaxSetPerim_take`,
  `IsGreedyPerm.setPerim_take_eq_of_isListProj`,
  `IsGreedyPerm.setPerim_take_eq_of_card_eq`,
  `greedy_increment_invariant`,
  `exists_isGreedyPerm_prefix_of_hasMaxSetPerim`,
  `setPerim_swap_ineq`, `isStrongGreedoid_maxSetPerim`,
  `isStrongGreedoid_maxSetPerim_univ`.
- **Sorted distance sums**: `sortedSumDist`, `sortedSumDist_def`,
  `sortedSumDist_empty`, `sortedSumDist_swap_eq`,
  `sorted_pointwise_le_of_pointwise_le`,
  `IsStrongPropertyS.sortedSumDist`.
- **Separation witness on `Fin 5`**: `d5`, `isUltraTriple_d5`,
  `dist5`, `isPropertyS_dist5`,
  `not_isStrongPropertyS_dist5`, `greedy_fin5_not_hasMaxSetPerim`,
  `not_setPerim_swap_ineq_dist5`, `not_isStrongGreedoid_maxSetPerim_dist5`.

## Source correspondence

Anchored to `main.tex`:

- Definition 3: `orderedPerim`, `orderedPerim_eq_sum_toFinset_add_sum_dist`.
- Definition 4: `IsGreedyPerm`, `exists_isGreedyPerm`.
- Lemma 1: `orderedPerim_eq_of_perm`.
- Definition 7: `setPerim`.
- Theorem 1: `IsGreedyPerm.hasMaxSetPerim_take`.
- Remark 2: `IsGreedyPerm.setPerim_take_eq_of_isListProj`,
  `IsGreedyPerm.setPerim_take_eq_of_card_eq`.
- Corollary 1.1: `greedy_increment_invariant`.
- Theorem 2: `exists_isGreedyPerm_prefix_of_hasMaxSetPerim`.
- Lemma 2: `setPerim_swap_ineq`.
- Theorem 3: `isStrongGreedoid_maxSetPerim`, `isStrongGreedoid_maxSetPerim_univ`.
- Definition 9: `IsPropertyS` and equicardinal strengthening `IsStrongPropertyS`.
- Remark 4: `orderedPerim_perm_iff_swap_eq`.
- Lemma 3: `sortedSumDist`, `sortedSumDist_swap_eq`, `IsStrongPropertyS.sortedSumDist`.
-/

@[expose] public section

namespace Papers.arxiv_2309_10104.UltraTriple

/-! ### 1. Property `(S)` and Strong Property `(S)` -/

section PropertyS

/-- Literal Property `(S)`: `(S1)` is the adjacent-swap identity, and `(S2)` is monotonicity
of `dist C x ≤ dist C y` against a fixed set `C` when `d c x ≤ d c y` for all `c ∈ C`. See
`IsStrongPropertyS` for the repaired equicardinal-pair condition. -/
class IsPropertyS {E : Type*} [DecidableEq E] (d : E → E → ℝ) (dist : Finset E → E → ℝ) :
    Prop where
  /-- Adjacent-swap identity `(S1)`. -/
  swap_eq : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
    dist C x + dist (insert x C) y = dist C y + dist (insert y C) x
  /-- Single-set monotonicity `(S2)`. -/
  mono_single : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
    (∀ c ∈ C, d c x ≤ d c y) → dist C x ≤ dist C y

/-- Definitional equality for `UltraTriple.IsPropertyS`. -/
theorem isPropertyS_def {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    (dist : Finset E → E → ℝ) :
    IsPropertyS d dist =
      ((∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
        dist C x + dist (insert x C) y = dist C y + dist (insert y C) x) ∧
      (∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
        (∀ c ∈ C, d c x ≤ d c y) → dist C x ≤ dist C y)) :=
  propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Logical characterization of `UltraTriple.IsPropertyS`. -/
@[simp, grind =]
theorem isPropertyS_iff {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    (dist : Finset E → E → ℝ) :
    IsPropertyS d dist ↔
      (∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
        dist C x + dist (insert x C) y = dist C y + dist (insert y C) x) ∧
      (∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
        (∀ c ∈ C, d c x ≤ d c y) → dist C x ≤ dist C y) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Strong Property `(S)`: `(S1)` together with equicardinal-pair monotonicity `mono_pair`,
allowing `dist` comparisons across two distinct equicardinal sets indexed by `c₁, c₂ : Fin n ↪ E`.
This strengthens `IsPropertyS` across distinct equicardinal sets. -/
class IsStrongPropertyS {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    (dist : Finset E → E → ℝ) : Prop where
  /-- Adjacent-swap identity `(S1)`. -/
  swap_eq : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
    dist C x + dist (insert x C) y = dist C y + dist (insert y C) x
  /-- Equicardinal-pair monotonicity strengthening `(S2)`. -/
  mono_pair : ∀ {n : ℕ} (c₁ c₂ : Fin n ↪ E) {x y : E},
    x ∉ Finset.univ.map c₁ → y ∉ Finset.univ.map c₂ →
    (∀ i : Fin n, d (c₁ i) x ≤ d (c₂ i) y) →
    dist (Finset.univ.map c₁) x ≤ dist (Finset.univ.map c₂) y

/-- Definitional equality for `UltraTriple.IsStrongPropertyS`. -/
theorem isStrongPropertyS_def {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    (dist : Finset E → E → ℝ) :
    IsStrongPropertyS d dist =
      ((∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
        dist C x + dist (insert x C) y = dist C y + dist (insert y C) x) ∧
      (∀ {n : ℕ} (c₁ c₂ : Fin n ↪ E) {x y : E},
        x ∉ Finset.univ.map c₁ → y ∉ Finset.univ.map c₂ →
        (∀ i : Fin n, d (c₁ i) x ≤ d (c₂ i) y) →
        dist (Finset.univ.map c₁) x ≤ dist (Finset.univ.map c₂) y)) :=
  propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Logical characterization of `UltraTriple.IsStrongPropertyS`. -/
@[simp, grind =]
theorem isStrongPropertyS_iff {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    (dist : Finset E → E → ℝ) :
    IsStrongPropertyS d dist ↔
      (∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
        dist C x + dist (insert x C) y = dist C y + dist (insert y C) x) ∧
      (∀ {n : ℕ} (c₁ c₂ : Fin n ↪ E) {x y : E},
        x ∉ Finset.univ.map c₁ → y ∉ Finset.univ.map c₂ →
        (∀ i : Fin n, d (c₁ i) x ≤ d (c₂ i) y) →
        dist (Finset.univ.map c₁) x ≤ dist (Finset.univ.map c₂) y) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

private lemma list_nodup_embedding {E : Type*} [DecidableEq E] {L : List E} (hL : L.Nodup)
    {n : ℕ} (hn : L.length = n) :
    ∃ g : Fin n ↪ E,
      (∀ i : Fin n, g i = L[i.1]'(lt_of_lt_of_eq i.2 hn.symm)) ∧
        (Finset.univ : Finset (Fin n)).map g = L.toFinset := by
  let g : Fin n ↪ E :=
    ⟨fun i ↦ L[i.1]'(lt_of_lt_of_eq i.2 hn.symm), fun i j hij ↦
      Fin.ext (hL.getElem_inj_iff.mp hij)⟩
  refine ⟨g, fun _ ↦ rfl, ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, List.mem_toFinset, g]
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem (lt_of_lt_of_eq i.2 hn.symm)
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i, lt_of_lt_of_eq hi hn⟩, rfl⟩

/-- Strong Property `(S)` implies single-set monotonicity `(S2)`. -/
theorem IsStrongPropertyS.mono_single {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {dist : Finset E → E → ℝ} [IsStrongPropertyS d dist] {C : Finset E} {x y : E}
    (hx : x ∉ C) (hy : y ∉ C) (hle : ∀ c ∈ C, d c x ≤ d c y) :
    dist C x ≤ dist C y := by
  obtain ⟨g, _, hmap⟩ := list_nodup_embedding C.nodup_toList rfl
  have hmap' : (Finset.univ : Finset (Fin C.toList.length)).map g = C := by
    rw [hmap]
    ext z
    simp
  rw [← hmap'] at hx hy ⊢
  refine IsStrongPropertyS.mono_pair (d := d) (dist := dist) g g hx hy fun i ↦ ?_
  have hg_mem : g i ∈ C := by
    have hm := Finset.mem_map_of_mem g (Finset.mem_univ i)
    rwa [hmap'] at hm
  exact hle (g i) hg_mem

/-- Every distance satisfying Strong Property `(S)` satisfies literal Property `(S)`. -/
theorem IsStrongPropertyS.toIsPropertyS {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {dist : Finset E → E → ℝ} [IsStrongPropertyS d dist] : IsPropertyS d dist where
  swap_eq _ _ _ hx hy := IsStrongPropertyS.swap_eq (d := d) (dist := dist) hx hy
  mono_single _ _ _ hx hy hle := IsStrongPropertyS.mono_single hx hy hle

/-- Ordered set projections decrease any distance `dist` satisfying Strong Property `(S)`:
for an ultra triple `d`, a nodup list `C`, an ordered projection `V` of `C` onto `A`, and any
remaining point `v ∈ A \ V.toFinset`, one has `dist V.toFinset v ≤ dist C.toFinset v`. -/
theorem IsStrongPropertyS.listProj_le {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {dist : Finset E → E → ℝ} [IsUltraTriple E d] [IsStrongPropertyS d dist]
    {C : List E} (hC : C.Nodup) {A : Finset E} {V : List E} (hV : IsListProj d C A V)
    {v : E} (hv : v ∈ A \ V.toFinset) :
    dist V.toFinset v ≤ dist C.toFinset v := by
  obtain ⟨gV, hgV, hmapV⟩ := list_nodup_embedding hV.nodup hV.length_eq
  obtain ⟨gC, hgC, hmapC⟩ := list_nodup_embedding hC rfl
  have hvV : v ∉ (Finset.univ : Finset (Fin C.length)).map gV := by
    rw [hmapV]
    exact (Finset.mem_sdiff.mp hv).2
  have hvC : v ∉ (Finset.univ : Finset (Fin C.length)).map gC := by
    rw [hmapC]
    exact Finset.disjoint_left.mp hV.disjoint_sdiff hv
  rw [← hmapV, ← hmapC]
  refine IsStrongPropertyS.mono_pair (d := d) (dist := dist) gV gC hvV hvC fun i ↦ ?_
  obtain ⟨hvA, hvV'⟩ := Finset.mem_sdiff.mp hv
  have hiV : i.1 < V.length := lt_of_lt_of_eq i.2 hV.length_eq.symm
  have hv_take : v ∉ (V.take i.1).toFinset := fun hmem ↦
    hvV' (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hmem)))
  have hne : v ≠ V[i.1] := fun heq ↦
    hvV' (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hiV))
  rw [hgV i, hgC i]
  exact IsUltraTriple.dist_proj_le' (hV.mem_projSet hiV) (Finset.mem_sdiff.mpr ⟨hvA, hv_take⟩) hne

private lemma removedDist_mono_pair {E : Type*} {d : E → E → ℝ} (r : ℕ) {n : ℕ}
    (c₁ c₂ : Fin n ↪ E) {x y : E} (hle : ∀ i : Fin n, d (c₁ i) x ≤ d (c₂ i) y) :
    removedDist d r (Finset.univ.map c₁) x ≤ removedDist d r (Finset.univ.map c₂) y := by
  classical
  let C₁ := (Finset.univ : Finset (Fin n)).map c₁
  let C₂ := (Finset.univ : Finset (Fin n)).map c₂
  have hcard₁ : C₁.card = n := by simp [C₁]
  have hcard₂ : C₂.card = n := by simp [C₂]
  by_cases hn : n ≤ r
  · rw [removedDist_of_card_le d (hcard₁.symm ▸ hn) x,
      removedDist_of_card_le d (hcard₂.symm ▸ hn) y]
  · obtain ⟨S, hS, hsumS⟩ := exists_powersetCard_removedDist_eq d r C₁ x
    obtain ⟨hSC₁, hScard⟩ := Finset.mem_powersetCard.mp hS
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c₁ i ∈ S
    have hIS : I.map c₁ = S := by
      ext z
      simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hiS, rfl⟩
        exact hiS
      · intro hzS
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (hSC₁ hzS)
        exact ⟨i, hi ▸ hzS, hi⟩
    have hTcard : (I.map c₂).card = C₂.card - r := by
      rw [Finset.card_map, ← Finset.card_map c₁, hIS, hScard, hcard₁, hcard₂]
    calc
      removedDist d r C₁ x = ∑ z ∈ S, d z x := hsumS.symm
      _ = ∑ i ∈ I, d (c₁ i) x := by rw [← hIS, Finset.sum_map]
      _ ≤ ∑ i ∈ I, d (c₂ i) y := Finset.sum_le_sum fun i _ ↦ hle i
      _ = ∑ z ∈ I.map c₂, d z y := (Finset.sum_map I c₂ (fun z ↦ d z y)).symm
      _ ≤ removedDist d r C₂ y :=
        le_removedDist_of_subset_card d (Finset.map_subset_map.mpr (Finset.subset_univ I)) hTcard y

/-- For any ultra triple distance `d` and any `r : ℕ`, `removedDist d r` satisfies Strong
Property `(S)`. -/
theorem IsStrongPropertyS.removedDist {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    [IsUltraTriple E d] (r : ℕ) : IsStrongPropertyS d (UltraTriple.removedDist d r) where
  swap_eq C x y hx hy := by
    by_cases hxy : x = y
    · subst hxy
      rfl
    · exact IsUltraTriple.removedDist_swap_eq r hx hy hxy
  mono_pair {n} c₁ c₂ {x y} _ _ hle := removedDist_mono_pair r c₁ c₂ hle

end PropertyS

/-! ### 2. Ordered and Set Perimeters -/

section Perimeters

/-- The ordered perimeter of a list `A : List E` with weight `w` and point-to-set distance
`dist`, given by `∑ i : Fin A.length, (w A[i] + dist (A.take i).toFinset A[i])`. -/
def orderedPerim {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (A : List E) : ℝ :=
  ∑ i : Fin A.length, (w A[i] + dist (A.take i).toFinset A[i])

/-- Definitional unfolding of `UltraTriple.orderedPerim`. -/
theorem orderedPerim_def {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (A : List E) :
    orderedPerim w dist A = ∑ i : Fin A.length, (w A[i] + dist (A.take i).toFinset A[i]) :=
  rfl

/-- The ordered perimeter of the empty list is `0`. -/
@[simp]
lemma orderedPerim_nil {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ) :
    orderedPerim w dist [] = 0 := by
  simp [orderedPerim_def]

/-- Appending a single element `x` to `A` adds `w x + dist A.toFinset x` to `orderedPerim`. -/
theorem orderedPerim_append_singleton {E : Type*} [DecidableEq E] (w : E → ℝ)
    (dist : Finset E → E → ℝ) (A : List E) (x : E) :
    orderedPerim w dist (A ++ [x]) = orderedPerim w dist A + w x + dist A.toFinset x := by
  have hlen : (A ++ [x]).length = A.length + 1 := List.length_append
  rw [orderedPerim_def, ← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_castSucc]
  have hleft :
      (∑ i : Fin A.length,
        (w (A ++ [x])[(finCongr hlen.symm i.castSucc)] +
          dist ((A ++ [x]).take (finCongr hlen.symm i.castSucc)).toFinset
            (A ++ [x])[(finCongr hlen.symm i.castSucc)])) =
        orderedPerim w dist A := by
    rw [orderedPerim_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getElem_append_left i.2, List.take_append_of_le_length i.2.le]
  have hlast :
      (w (A ++ [x])[(finCongr hlen.symm (Fin.last A.length))] +
        dist ((A ++ [x]).take (finCongr hlen.symm (Fin.last A.length))).toFinset
          (A ++ [x])[(finCongr hlen.symm (Fin.last A.length))]) =
        w x + dist A.toFinset x := by
    simp [List.take_append_of_le_length le_rfl]
  rw [hleft, hlast, add_assoc]

/-- Decomposition of `orderedPerim w dist A` into the sum of weights along `A` and the sum of
point-to-prefix distances. -/
theorem orderedPerim_eq_sum_w_add_sum_dist {E : Type*} [DecidableEq E] (w : E → ℝ)
    (dist : Finset E → E → ℝ) (A : List E) :
    orderedPerim w dist A =
      (∑ i : Fin A.length, w A[i]) + ∑ i : Fin A.length, dist (A.take i).toFinset A[i] := by
  rw [orderedPerim_def, Finset.sum_add_distrib]

/-- For a nodup list `A`, `orderedPerim w dist A` splits into `∑ a ∈ A.toFinset, w a` plus the sum
of prefix distances along `A`. -/
theorem orderedPerim_eq_sum_toFinset_add_sum_dist {E : Type*} [DecidableEq E] (w : E → ℝ)
    (dist : Finset E → E → ℝ) {A : List E} (hA : A.Nodup) :
    orderedPerim w dist A =
      (∑ a ∈ A.toFinset, w a) + ∑ i : Fin A.length, dist (A.take i).toFinset A[i] := by
  rw [orderedPerim_eq_sum_w_add_sum_dist]
  congr 1
  obtain ⟨g, hg, hmap⟩ := list_nodup_embedding hA rfl
  rw [← hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg w (hg i).symm

private lemma orderedPerim_reverse_eq_of_perm {E : Type*} [DecidableEq E]
    (w : E → ℝ) {dist : Finset E → E → ℝ}
    (hS1 : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
      dist C x + dist (insert x C) y = dist C y + dist (insert y C) x)
    {r₁ r₂ : List E} (hp : r₁.Perm r₂) :
    r₁.Nodup → r₂.Nodup → orderedPerim w dist r₁.reverse = orderedPerim w dist r₂.reverse := by
  induction hp with
  | nil => intro _ _; rfl
  | @cons a l₁ l₂ hp' ih =>
    intro h₁ h₂
    rw [List.nodup_cons] at h₁ h₂
    simp only [List.reverse_cons, orderedPerim_append_singleton]
    have hto : l₁.reverse.toFinset = l₂.reverse.toFinset := by ext z; simp [hp'.mem_iff]
    rw [ih h₁.2 h₂.2, hto]
  | @swap y x l =>
    intro h₁ _
    rcases List.nodup_cons.mp h₁ with ⟨hx_yl, hy_l⟩
    rw [List.nodup_cons] at hy_l
    have hy : y ∉ l.reverse.toFinset := by simp [hy_l.1]
    have hx : x ∉ l.reverse.toFinset := by
      simp only [List.mem_toFinset, List.mem_reverse]
      exact fun h ↦ hx_yl (List.mem_cons_of_mem _ h)
    simp only [List.reverse_cons, orderedPerim_append_singleton]
    have hfx : (l.reverse ++ [x]).toFinset = insert x l.reverse.toFinset := by ext z; simp
    have hfy : (l.reverse ++ [y]).toFinset = insert y l.reverse.toFinset := by ext z; simp
    rw [hfx, hfy]
    have hswap := hS1 hx hy
    linarith
  | trans hp₁ _ ih₁ ih₂ =>
    intro h₁ h₃
    have h₂ : _ := hp₁.nodup_iff.mp h₁
    exact (ih₁ h₁ h₂).trans (ih₂ h₂ h₃)

/-- Under the adjacent-swap identity `(S1)`, `orderedPerim w dist` is invariant under permutations
of nodup lists. -/
theorem orderedPerim_eq_of_perm {E : Type*} [DecidableEq E] (w : E → ℝ)
    {dist : Finset E → E → ℝ}
    (hS1 : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
      dist C x + dist (insert x C) y = dist C y + dist (insert y C) x)
    {l₁ l₂ : List E} (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup) (hp : l₁.Perm l₂) :
    orderedPerim w dist l₁ = orderedPerim w dist l₂ := by
  have hp_rev : l₁.reverse.Perm l₂.reverse :=
    (List.reverse_perm l₁).trans (hp.trans (List.reverse_perm l₂).symm)
  have h := orderedPerim_reverse_eq_of_perm w hS1 hp_rev
    (List.nodup_reverse.mpr hl₁) (List.nodup_reverse.mpr hl₂)
  simpa using h

/-- Permutation invariance of `orderedPerim w dist` on nodup lists is equivalent to the
adjacent-swap identity `(S1)` for arbitrary fixed weight function `w : E → ℝ`. -/
theorem orderedPerim_perm_iff_swap_eq {E : Type*} [DecidableEq E] (w : E → ℝ)
    (dist : Finset E → E → ℝ) :
    (∀ ⦃l₁ l₂ : List E⦄, l₁.Nodup → l₂.Nodup → l₁.Perm l₂ →
      orderedPerim w dist l₁ = orderedPerim w dist l₂) ↔
    ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
      dist C x + dist (insert x C) y = dist C y + dist (insert y C) x := by
  refine ⟨fun hperm C x y hx hy ↦ ?_,
    fun hS1 _ _ hl₁ hl₂ hp ↦ orderedPerim_eq_of_perm w hS1 hl₁ hl₂ hp⟩
  by_cases hxy : x = y
  · subst hxy; rfl
  · let L := C.toList
    have hL : L.Nodup := C.nodup_toList
    have hxL : x ∉ L := by simp [L, hx]
    have hyL : y ∉ L := by simp [L, hy]
    have hl₁ : (L ++ [x, y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hL, List.nodup_cons.mpr ⟨by simp [hxy], List.nodup_singleton y⟩, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rintro rfl
      rcases hb with rfl | rfl <;> contradiction
    have hl₂ : (L ++ [y, x]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hL, List.nodup_cons.mpr ⟨by simp [Ne.symm hxy], List.nodup_singleton x⟩,
        fun a ha b hb ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rintro rfl
      rcases hb with rfl | rfl <;> contradiction
    have heq := hperm hl₁ hl₂ (List.Perm.append_left L (List.Perm.swap y x []))
    simp only [show L ++ [x, y] = (L ++ [x]) ++ [y] by simp,
      show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, orderedPerim_append_singleton] at heq
    have hLfin : L.toFinset = C := by ext z; simp [L]
    have hLx : (L ++ [x]).toFinset = insert x C := by ext z; simp [L]
    have hLy : (L ++ [y]).toFinset = insert y C := by ext z; simp [L]
    rw [hLfin, hLx, hLy] at heq
    linarith

/-- The unordered set perimeter of `A : Finset E`, defined via `A.toList` and well-defined
independently of ordering whenever `dist` satisfies `(S1)`. -/
noncomputable def setPerim {E : Type*} [DecidableEq E] (w : E → ℝ)
    (dist : Finset E → E → ℝ) (A : Finset E) : ℝ :=
  orderedPerim w dist A.toList

/-- Definitional unfolding of `UltraTriple.setPerim`. -/
theorem setPerim_def {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (A : Finset E) :
    setPerim w dist A = orderedPerim w dist A.toList :=
  rfl

/-- The set perimeter of the empty set is `0`. -/
@[simp]
lemma setPerim_empty {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ) :
    setPerim w dist ∅ = 0 := by
  simp [setPerim_def]

/-- The set perimeter of a singleton `{x}` is `w x + dist ∅ x`. -/
lemma setPerim_singleton {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (x : E) :
    setPerim w dist {x} = w x + dist ∅ x := by
  rw [setPerim_def, Finset.toList_singleton]
  simpa using orderedPerim_append_singleton w dist [] x

/-- For any nodup list `l`, `orderedPerim w dist l` equals `setPerim w dist l.toFinset` under
`(S1)`. -/
theorem orderedPerim_eq_setPerim {E : Type*} [DecidableEq E] (w : E → ℝ)
    {dist : Finset E → E → ℝ}
    (hS1 : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
      dist C x + dist (insert x C) y = dist C y + dist (insert y C) x)
    {l : List E} (hl : l.Nodup) :
    orderedPerim w dist l = setPerim w dist l.toFinset := by
  rw [setPerim_def]
  have hp : l.Perm l.toFinset.toList :=
    (List.perm_ext_iff_of_nodup hl l.toFinset.nodup_toList).mpr fun x ↦ by simp
  exact orderedPerim_eq_of_perm w hS1 hl l.toFinset.nodup_toList hp

/-- Insertion formula for `setPerim` under `(S1)`: for `x ∉ A`,
`setPerim w dist (insert x A) = setPerim w dist A + w x + dist A x`. -/
theorem setPerim_insert {E : Type*} [DecidableEq E] (w : E → ℝ)
    {dist : Finset E → E → ℝ}
    (hS1 : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
      dist C x + dist (insert x C) y = dist C y + dist (insert y C) x)
    {A : Finset E} {x : E} (hx : x ∉ A) :
    setPerim w dist (insert x A) = setPerim w dist A + w x + dist A x := by
  have hnodup : (A.toList ++ [x]).Nodup := by simp [List.nodup_append, A.nodup_toList, hx]
  have hfin : (A.toList ++ [x]).toFinset = insert x A := by ext z; simp
  have hAfin : A.toList.toFinset = A := by ext z; simp
  calc
    setPerim w dist (insert x A) = orderedPerim w dist (A.toList ++ [x]) := by
      rw [← hfin, orderedPerim_eq_setPerim w hS1 hnodup]
    _ = orderedPerim w dist A.toList + w x + dist A.toList.toFinset x :=
      orderedPerim_append_singleton w dist A.toList x
    _ = setPerim w dist A + w x + dist A x := by rw [setPerim_def, hAfin]

/-- Erasure decomposition for `setPerim` under `(S1)`: for `u ∈ A`,
`setPerim w dist A = setPerim w dist (A.erase u) + w u + dist (A.erase u) u`. -/
theorem setPerim_erase_add {E : Type*} [DecidableEq E] (w : E → ℝ)
    {dist : Finset E → E → ℝ}
    (hS1 : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
      dist C x + dist (insert x C) y = dist C y + dist (insert y C) x)
    {A : Finset E} {u : E} (hu : u ∈ A) :
    setPerim w dist A = setPerim w dist (A.erase u) + w u + dist (A.erase u) u := by
  have h := setPerim_insert w hS1 (Finset.notMem_erase u A)
  rwa [Finset.insert_erase hu] at h

end Perimeters

/-! ### 3. Greedy Permutations and General Strong-Property-`(S)` Theorems -/

section GreedyAndMaxPerim

private lemma list_take_succ_eq {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private lemma nodup_append_singleton {α : Type*} {l : List α} {x : α} (hl : l.Nodup)
    (hx : x ∉ l) : (l ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, List.nodup_singleton x, fun a ha b hb ↦ ?_⟩
  rw [List.mem_singleton] at hb
  subst hb
  rintro rfl
  exact hx ha

/-- A greedy permutation `c : List E` of `C : Finset E` with respect to `(w, dist)`: `c` has
distinct elements in `C`, and at each step `i < c.length`, `c[i]` maximizes
`orderedPerim w dist (c.take i ++ [x])` over remaining `x ∈ C \ (c.take i).toFinset`. -/
def IsGreedyPerm {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (C : Finset E) (c : List E) : Prop :=
  c.Nodup ∧ c.toFinset ⊆ C ∧
    ∀ (i : ℕ), i < c.length → ∀ (x : E), x ∈ C \ (c.take i).toFinset →
      orderedPerim w dist (c.take i ++ [x]) ≤ orderedPerim w dist (c.take (i + 1))

/-- Definitional equality for `UltraTriple.IsGreedyPerm`. -/
theorem isGreedyPerm_def {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (C : Finset E) (c : List E) :
    IsGreedyPerm w dist C c =
      (c.Nodup ∧ c.toFinset ⊆ C ∧
        ∀ (i : ℕ), i < c.length → ∀ (x : E), x ∈ C \ (c.take i).toFinset →
          orderedPerim w dist (c.take i ++ [x]) ≤ orderedPerim w dist (c.take (i + 1))) :=
  rfl

/-- Logical characterization of `UltraTriple.IsGreedyPerm`. -/
@[simp, grind =]
theorem isGreedyPerm_iff {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (C : Finset E) (c : List E) :
    IsGreedyPerm w dist C c ↔
      c.Nodup ∧ c.toFinset ⊆ C ∧
        ∀ (i : ℕ), i < c.length → ∀ (x : E), x ∈ C \ (c.take i).toFinset →
          orderedPerim w dist (c.take i ++ [x]) ≤ orderedPerim w dist (c.take (i + 1)) :=
  Iff.rfl

/-- Any prefix `c.take k` of a greedy permutation is itself a greedy permutation. -/
theorem IsGreedyPerm.take {E : Type*} [DecidableEq E] {w : E → ℝ} {dist : Finset E → E → ℝ}
    {C : Finset E} {c : List E} (hc : IsGreedyPerm w dist C c) (k : ℕ) :
    IsGreedyPerm w dist C (c.take k) := by
  refine ⟨hc.1.take, fun x hx ↦
    hc.2.1 (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))), ?_⟩
  intro i hi x hx
  have hik : i < k := lt_of_lt_of_le hi (List.length_take_le k c)
  have hic : i < c.length := lt_of_lt_of_le hi (List.length_take_le' k c)
  have ht1 : (c.take k).take i = c.take i := by rw [List.take_take, Nat.min_eq_left hik.le]
  have ht2 : (c.take k).take (i + 1) = c.take (i + 1) := by rw [List.take_take, Nat.min_eq_left hik]
  rw [ht1, ht2]
  exact hc.2.2 i hic x (ht1 ▸ hx)

/-- Single-step increment inequality of a greedy permutation: for `i < c.length` and
`x ∈ C \ (c.take i).toFinset`,
`w x + dist (c.take i).toFinset x ≤ w c[i] + dist (c.take i).toFinset c[i]`. -/
theorem IsGreedyPerm.increment_le {E : Type*} [DecidableEq E] {w : E → ℝ}
    {dist : Finset E → E → ℝ} {C : Finset E} {c : List E} (hc : IsGreedyPerm w dist C c)
    {i : ℕ} (hi : i < c.length) {x : E} (hx : x ∈ C \ (c.take i).toFinset) :
    w x + dist (c.take i).toFinset x ≤ w c[i] + dist (c.take i).toFinset c[i] := by
  have h := hc.2.2 i hi x hx
  rw [list_take_succ_eq hi, orderedPerim_append_singleton, orderedPerim_append_singleton] at h
  linarith

private lemma exists_isGreedyPerm_ext {E : Type*} [DecidableEq E] (w : E → ℝ)
    (dist : Finset E → E → ℝ) {C : Finset E} :
    ∀ (d : ℕ) {c₀ : List E}, IsGreedyPerm w dist C c₀ → c₀.length + d ≤ C.card →
      ∃ c, IsGreedyPerm w dist C c ∧ c.length = c₀.length + d ∧ c.take c₀.length = c₀
  | 0, c₀, hc₀, _ => ⟨c₀, hc₀, rfl, List.take_length⟩
  | d + 1, c₀, hc₀, hlen => by
    have hcard_lt : c₀.toFinset.card < C.card := by
      rw [List.toFinset_card_of_nodup hc₀.1]
      omega
    have hne : (C \ c₀.toFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hcard_lt.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    obtain ⟨x₀, hx₀, hx₀max⟩ :=
      Finset.exists_max_image (C \ c₀.toFinset) (fun x ↦ orderedPerim w dist (c₀ ++ [x])) hne
    rcases Finset.mem_sdiff.mp hx₀ with ⟨hx₀C, hx₀c₀⟩
    let c₁ := c₀ ++ [x₀]
    have hc₁_nodup : c₁.Nodup :=
      nodup_append_singleton hc₀.1 fun h ↦ hx₀c₀ (List.mem_toFinset.mpr h)
    have hc₁_sub : c₁.toFinset ⊆ C := by
      intro z hz
      simp only [c₁, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hc₀.2.1 (List.mem_toFinset.mpr hz)
      · exact hx₀C
    have hc₁ : IsGreedyPerm w dist C c₁ := by
      refine ⟨hc₁_nodup, hc₁_sub, fun i hi x hx ↦ ?_⟩
      simp only [c₁, List.length_append, List.length_singleton] at hi
      by_cases hic : i < c₀.length
      · have ht1 : c₁.take i = c₀.take i := List.take_append_of_le_length hic.le
        have ht2 : c₁.take (i + 1) = c₀.take (i + 1) := List.take_append_of_le_length hic
        rw [ht1, ht2]
        exact hc₀.2.2 i hic x (ht1 ▸ hx)
      · have hieq : i = c₀.length := by omega
        subst hieq
        have ht1 : c₁.take c₀.length = c₀ := by
          rw [List.take_append_of_le_length le_rfl, List.take_length]
        have ht2 : c₁.take (c₀.length + 1) = c₁ := List.take_of_length_le (by simp [c₁])
        rw [ht1, ht2]
        exact hx₀max x (ht1 ▸ hx)
    have hlen₁ : c₁.length + d ≤ C.card := by
      simp only [c₁, List.length_append, List.length_singleton]; omega
    obtain ⟨c, hc, hclen, hctake⟩ := exists_isGreedyPerm_ext w dist d hc₁ hlen₁
    refine ⟨c, hc, ?_, ?_⟩
    · simp only [c₁, List.length_append, List.length_singleton] at hclen; omega
    · have hc₁len : c₀.length ≤ c₁.length := by simp [c₁]
      have htake_sub : c.take c₀.length = (c.take c₁.length).take c₀.length := by
        rw [List.take_take, Nat.min_eq_left hc₁len]
      rw [htake_sub, hctake, List.take_append_of_le_length le_rfl, List.take_length]

/-- Existence of a greedy permutation of length `m` whenever `m ≤ C.card`. -/
theorem exists_isGreedyPerm {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    {C : Finset E} {m : ℕ} (hm : m ≤ C.card) :
    ∃ c, IsGreedyPerm w dist C c ∧ c.length = m := by
  have hnil : IsGreedyPerm w dist C [] := ⟨List.nodup_nil, by simp, fun _ hi ↦ by simp at hi⟩
  obtain ⟨c, hc, hlen, _⟩ := exists_isGreedyPerm_ext w dist m hnil (by simpa using hm)
  exact ⟨c, hc, by simpa using hlen⟩

/-- `HasMaxSetPerim w dist C A` asserts that `A ⊆ C` maximizes `setPerim w dist` among all
subsets of `C` of cardinality `A.card`. -/
def HasMaxSetPerim {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (C A : Finset E) : Prop :=
  A ⊆ C ∧ ∀ B ⊆ C, B.card = A.card → setPerim w dist B ≤ setPerim w dist A

/-- Definitional equality for `UltraTriple.HasMaxSetPerim`. -/
theorem hasMaxSetPerim_def {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (C A : Finset E) :
    HasMaxSetPerim w dist C A =
      (A ⊆ C ∧ ∀ B ⊆ C, B.card = A.card → setPerim w dist B ≤ setPerim w dist A) :=
  rfl

/-- Logical characterization of `UltraTriple.HasMaxSetPerim`. -/
@[simp, grind =]
theorem hasMaxSetPerim_iff {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (C A : Finset E) :
    HasMaxSetPerim w dist C A ↔
      A ⊆ C ∧ ∀ B ⊆ C, B.card = A.card → setPerim w dist B ≤ setPerim w dist A :=
  Iff.rfl

/-- The empty set always has maximum set perimeter among subsets of cardinality `0`. -/
lemma HasMaxSetPerim.empty {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    (C : Finset E) : HasMaxSetPerim w dist C ∅ := by
  refine ⟨Finset.empty_subset C, fun B _ hBcard ↦ ?_⟩
  have hBe : B = ∅ := Finset.card_eq_zero.mp (by simpa using hBcard)
  subst hBe
  exact le_rfl

/-- For every `k ≤ C.card`, there exists a `k`-element subset `A ⊆ C` having maximum set
perimeter. -/
theorem exists_hasMaxSetPerim {E : Type*} [DecidableEq E] (w : E → ℝ) (dist : Finset E → E → ℝ)
    {C : Finset E} {k : ℕ} (hk : k ≤ C.card) :
    ∃ A, HasMaxSetPerim w dist C A ∧ A.card = k := by
  obtain ⟨A, hA, hmax⟩ :=
    Finset.exists_max_image (C.powersetCard k) (setPerim w dist)
      (Finset.powersetCard_nonempty.mpr hk)
  obtain ⟨hAC, hAcard⟩ := Finset.mem_powersetCard.mp hA
  refine ⟨A, ⟨hAC, fun B hBC hBcard ↦ ?_⟩, hAcard⟩
  exact hmax B (Finset.mem_powersetCard.mpr ⟨hBC, hBcard.trans hAcard⟩)

private lemma setPerim_take_succ_eq {E : Type*} [DecidableEq E] {w : E → ℝ}
    {dist : Finset E → E → ℝ}
    (hS1 : ∀ ⦃C : Finset E⦄ ⦃x y : E⦄, x ∉ C → y ∉ C →
      dist C x + dist (insert x C) y = dist C y + dist (insert y C) x)
    {L : List E} (hL : L.Nodup) {j : ℕ} (hj : j < L.length) :
    setPerim w dist (L.take (j + 1)).toFinset =
      setPerim w dist (L.take j).toFinset + w L[j] + dist (L.take j).toFinset L[j] := by
  rw [← orderedPerim_eq_setPerim w hS1 hL.take, list_take_succ_eq hj,
    orderedPerim_append_singleton, orderedPerim_eq_setPerim w hS1 hL.take]

private lemma isGreedyPerm_listProj_step_le {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {w : E → ℝ} {dist : Finset E → E → ℝ} [IsUltraTriple E d] [IsStrongPropertyS d dist]
    {C : Finset E} {c : List E} (hc : IsGreedyPerm w dist C c) {k j : ℕ} (hjk : j < k)
    (hk : k ≤ c.length) {A : Finset E} (hAC : A ⊆ C) {V : List E}
    (hV : IsListProj d (c.take k) A V) :
    w (V[j]'(lt_of_lt_of_eq hjk (by simp [hV.length_eq, hk]))) +
        dist (V.take j).toFinset (V[j]'(lt_of_lt_of_eq hjk (by simp [hV.length_eq, hk]))) ≤
      w (c[j]'(lt_of_lt_of_le hjk hk)) +
        dist (c.take j).toFinset (c[j]'(lt_of_lt_of_le hjk hk)) := by
  have hjc : j < c.length := lt_of_lt_of_le hjk hk
  have hjV : j < V.length := lt_of_lt_of_eq hjk (by simp [hV.length_eq, hk])
  have hVj_mem : V[j] ∈ A \ (V.take j).toFinset := projSet_subset d _ _ (hV.mem_projSet hjV)
  have hVj_not_c : V[j] ∉ (c.take j).toFinset := by
    have hVj_not := hV.getElem_notMem_take hjV
    have htake : (c.take k).take j = c.take j := by rw [List.take_take, Nat.min_eq_left hjk.le]
    rwa [htake] at hVj_not
  have hVj_sdiff : V[j] ∈ C \ (c.take j).toFinset :=
    Finset.mem_sdiff.mpr ⟨hAC (Finset.mem_sdiff.mp hVj_mem).1, hVj_not_c⟩
  have hproj_j : IsListProj d (c.take j) A (V.take j) := by
    have h := hV.take j
    rwa [List.take_take, Nat.min_eq_left hjk.le] at h
  have hdist_le := IsStrongPropertyS.listProj_le (dist := dist) hc.1.take hproj_j hVj_mem
  have hinc := hc.increment_le hjc hVj_sdiff
  linarith

/-- Every prefix `(c.take k).toFinset` of a greedy permutation `c` of `C` has maximum set
perimeter among all `k`-subsets of `C`. -/
theorem IsGreedyPerm.hasMaxSetPerim_take {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {w : E → ℝ} {dist : Finset E → E → ℝ} [IsUltraTriple E d] [IsStrongPropertyS d dist]
    {C : Finset E} {c : List E} (hc : IsGreedyPerm w dist C c) :
    ∀ {k : ℕ}, k ≤ c.length → HasMaxSetPerim w dist C (c.take k).toFinset
  | 0, _ => by simpa using HasMaxSetPerim.empty w dist C
  | k + 1, hk => by
    have hk_le : k ≤ c.length := Nat.le_of_succ_le hk
    have ih := hc.hasMaxSetPerim_take (d := d) hk_le
    refine ⟨(hc.take (k + 1)).2.1, fun A hAC hAcard ↦ ?_⟩
    have hlen_take : (c.take (k + 1)).length = k + 1 := List.length_take_of_le hk
    have hcard_c : (c.take (k + 1)).toFinset.card = k + 1 := by
      rw [List.toFinset_card_of_nodup hc.1.take, hlen_take]
    have hAcard_k : A.card = k + 1 := hAcard.trans hcard_c
    let V := listProj d (c.take (k + 1)) A
    have hV : IsListProj d (c.take (k + 1)) A V := listProj_isListProj d (by omega)
    have hVlen : V.length = k + 1 := hV.length_eq.trans hlen_take
    have hVA : V.toFinset = A := Finset.eq_of_subset_of_card_le hV.toFinset_subset (by
      rw [hV.card_toFinset, hlen_take, hAcard_k])
    have hVk_sub : (V.take k).toFinset ⊆ C := fun z hz ↦
      hAC (hVA ▸ List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz)))
    have hVk_card : (V.take k).toFinset.card = (c.take k).toFinset.card := by
      rw [List.toFinset_card_of_nodup hV.nodup.take, List.toFinset_card_of_nodup hc.1.take,
        List.length_take_of_le (by omega), List.length_take_of_le hk_le]
    have hper_ih := ih.2 _ hVk_sub hVk_card
    have hstep := isGreedyPerm_listProj_step_le hc (Nat.lt_succ_self k) hk hAC hV
    have hS1 := IsStrongPropertyS.swap_eq (d := d) (dist := dist)
    have hV_eq := setPerim_take_succ_eq (w := w) hS1 hV.nodup (by omega : k < V.length)
    have hc_eq := setPerim_take_succ_eq (w := w) hS1 hc.1 (by omega : k < c.length)
    have hVk1 : (V.take (k + 1)).toFinset = A := by rw [← hVlen, List.take_length, hVA]
    rw [hVk1] at hV_eq
    linarith

private lemma setPerim_take_eq_of_isListProj_aux {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {w : E → ℝ} {dist : Finset E → E → ℝ} [IsUltraTriple E d] [IsStrongPropertyS d dist]
    {C : Finset E} {c : List E} (hc : IsGreedyPerm w dist C c) {k : ℕ} (hk : k ≤ c.length)
    {A : Finset E} (hAC : A ⊆ C) {V : List E} (hV : IsListProj d (c.take k) A V)
    (heq : setPerim w dist V.toFinset = setPerim w dist (c.take k).toFinset) :
    ∀ m ≤ k, setPerim w dist (V.take (k - m)).toFinset = setPerim w dist (c.take (k - m)).toFinset
  | 0, _ => by
    have hVlen : V.length = k := hV.length_eq.trans (List.length_take_of_le hk)
    simpa [Nat.sub_zero, ← hVlen, List.take_length] using heq
  | m + 1, hm => by
    have ih := setPerim_take_eq_of_isListProj_aux hc hk hAC hV heq m (Nat.le_of_succ_le hm)
    let j := k - (m + 1)
    have hjk : j < k := by omega
    have hsucc : k - m = j + 1 := by omega
    rw [hsucc] at ih
    have hVj_sub : (V.take j).toFinset ⊆ C := fun z hz ↦
      hAC (hV.toFinset_subset (List.mem_toFinset.mpr
        (List.mem_of_mem_take (List.mem_toFinset.mp hz))))
    have hVlen : V.length = k := hV.length_eq.trans (List.length_take_of_le hk)
    have hVj_card : (V.take j).toFinset.card = (c.take j).toFinset.card := by
      rw [List.toFinset_card_of_nodup hV.nodup.take, List.toFinset_card_of_nodup hc.1.take,
        List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
    have hmax := (hc.hasMaxSetPerim_take (d := d) (by omega : j ≤ c.length)).2 _ hVj_sub hVj_card
    have hstep := isGreedyPerm_listProj_step_le hc hjk hk hAC hV
    have hS1 := IsStrongPropertyS.swap_eq (d := d) (dist := dist)
    have hV_eq := setPerim_take_succ_eq (w := w) hS1 hV.nodup (by omega : j < V.length)
    have hc_eq := setPerim_take_succ_eq (w := w) hS1 hc.1 (by omega : j < c.length)
    linarith

/-- If an ordered projection `V` of `c.take k` onto `A ⊆ C` achieves the same set perimeter as
`c.take k`, then every prefix `V.take j` (`j ≤ k`) achieves the same set perimeter as
`c.take j`. -/
theorem IsGreedyPerm.setPerim_take_eq_of_isListProj {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {w : E → ℝ} {dist : Finset E → E → ℝ} [IsUltraTriple E d] [IsStrongPropertyS d dist]
    {C : Finset E} {c : List E} (hc : IsGreedyPerm w dist C c) {k : ℕ} (hk : k ≤ c.length)
    {A : Finset E} (hAC : A ⊆ C) {V : List E} (hV : IsListProj d (c.take k) A V)
    (heq : setPerim w dist V.toFinset = setPerim w dist (c.take k).toFinset)
    {j : ℕ} (hj : j ≤ k) :
    setPerim w dist (V.take j).toFinset = setPerim w dist (c.take j).toFinset := by
  have h := setPerim_take_eq_of_isListProj_aux hc hk hAC hV heq (k - j) (Nat.sub_le k j)
  rwa [Nat.sub_sub_self hj] at h

/-- Variant of `IsGreedyPerm.setPerim_take_eq_of_isListProj` assuming `A.card = k` and
`setPerim w dist A = setPerim w dist (c.take k).toFinset`. -/
theorem IsGreedyPerm.setPerim_take_eq_of_card_eq {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {w : E → ℝ} {dist : Finset E → E → ℝ} [IsUltraTriple E d] [IsStrongPropertyS d dist]
    {C : Finset E} {c : List E} (hc : IsGreedyPerm w dist C c) {k : ℕ} (hk : k ≤ c.length)
    {A : Finset E} (hAC : A ⊆ C) (hAcard : A.card = k) {V : List E}
    (hV : IsListProj d (c.take k) A V)
    (heq : setPerim w dist A = setPerim w dist (c.take k).toFinset)
    {j : ℕ} (hj : j ≤ k) :
    setPerim w dist (V.take j).toFinset = setPerim w dist (c.take j).toFinset := by
  have hVA : V.toFinset = A := Finset.eq_of_subset_of_card_le hV.toFinset_subset (by
    rw [hV.card_toFinset, List.length_take_of_le hk, hAcard])
  exact hc.setPerim_take_eq_of_isListProj hk hAC hV (hVA ▸ heq) hj

/-- The sequence of greedy increments `w c[j] + dist (c.take j).toFinset c[j]` is invariant
across all greedy permutations `c` of `C`. -/
theorem greedy_increment_invariant {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {w : E → ℝ} {dist : Finset E → E → ℝ} [IsUltraTriple E d] [IsStrongPropertyS d dist]
    {C : Finset E} {c₁ c₂ : List E} (hc₁ : IsGreedyPerm w dist C c₁)
    (hc₂ : IsGreedyPerm w dist C c₂) {j : ℕ} (hj₁ : j < c₁.length) (hj₂ : j < c₂.length) :
    w c₁[j] + dist (c₁.take j).toFinset c₁[j] =
      w c₂[j] + dist (c₂.take j).toFinset c₂[j] := by
  have hmax₁ := hc₁.hasMaxSetPerim_take (d := d) (Nat.succ_le_of_lt hj₁)
  have hmax₂ := hc₂.hasMaxSetPerim_take (d := d) (Nat.succ_le_of_lt hj₂)
  have hmax₁' := hc₁.hasMaxSetPerim_take (d := d) hj₁.le
  have hmax₂' := hc₂.hasMaxSetPerim_take (d := d) hj₂.le
  have hcard_succ : (c₁.take (j + 1)).toFinset.card = (c₂.take (j + 1)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hc₁.1.take, List.toFinset_card_of_nodup hc₂.1.take,
      List.length_take_of_le (Nat.succ_le_of_lt hj₁),
      List.length_take_of_le (Nat.succ_le_of_lt hj₂)]
  have hcard_j : (c₁.take j).toFinset.card = (c₂.take j).toFinset.card := by
    rw [List.toFinset_card_of_nodup hc₁.1.take, List.toFinset_card_of_nodup hc₂.1.take,
      List.length_take_of_le hj₁.le, List.length_take_of_le hj₂.le]
  have heq_succ :
      setPerim w dist (c₁.take (j + 1)).toFinset = setPerim w dist (c₂.take (j + 1)).toFinset :=
    le_antisymm (hmax₂.2 _ hmax₁.1 hcard_succ) (hmax₁.2 _ hmax₂.1 hcard_succ.symm)
  have heq_j : setPerim w dist (c₁.take j).toFinset = setPerim w dist (c₂.take j).toFinset :=
    le_antisymm (hmax₂'.2 _ hmax₁'.1 hcard_j) (hmax₁'.2 _ hmax₂'.1 hcard_j.symm)
  have hS1 := IsStrongPropertyS.swap_eq (d := d) (dist := dist)
  have h1 := setPerim_take_succ_eq (w := w) hS1 hc₁.1 hj₁
  have h2 := setPerim_take_succ_eq (w := w) hS1 hc₂.1 hj₂
  linarith

/-- Any `k`-subset `A ⊆ C` with maximum set perimeter is the `k`-prefix of some greedy
permutation of length `m` whenever `k ≤ m ≤ C.card`. -/
theorem exists_isGreedyPerm_prefix_of_hasMaxSetPerim {E : Type*} [DecidableEq E]
    {d : E → E → ℝ} (w : E → ℝ) (dist : Finset E → E → ℝ) [IsUltraTriple E d]
    [IsStrongPropertyS d dist] {C A : Finset E} {m k : ℕ} (hm : m ≤ C.card) (hk : k ≤ m)
    (hA : HasMaxSetPerim w dist C A) (hAcard : A.card = k) :
    ∃ c, IsGreedyPerm w dist C c ∧ c.length = m ∧ (c.take k).toFinset = A := by
  obtain ⟨c₀, hc₀, hc₀len⟩ := exists_isGreedyPerm w dist hm
  have hkc₀ : k ≤ c₀.length := hc₀len ▸ hk
  have hlen_le_A : (c₀.take k).length ≤ A.card := by
    rw [List.length_take_of_le hkc₀, hAcard]
  let V := listProj d (c₀.take k) A
  have hV : IsListProj d (c₀.take k) A V := listProj_isListProj d hlen_le_A
  have hVlen : V.length = k := hV.length_eq.trans (List.length_take_of_le hkc₀)
  have hVA : V.toFinset = A := Finset.eq_of_subset_of_card_le hV.toFinset_subset (by
    rw [hV.card_toFinset, List.length_take_of_le hkc₀, hAcard])
  have hmax_c₀k := hc₀.hasMaxSetPerim_take (d := d) hkc₀
  have hcard_eq : A.card = (c₀.take k).toFinset.card := by
    rw [hAcard, List.toFinset_card_of_nodup hc₀.1.take, List.length_take_of_le hkc₀]
  have heq_k : setPerim w dist A = setPerim w dist (c₀.take k).toFinset :=
    le_antisymm (hmax_c₀k.2 A hA.1 hcard_eq) (hA.2 _ hmax_c₀k.1 hcard_eq.symm)
  have heq_all := fun {j : ℕ} (hj : j ≤ k) ↦
    hc₀.setPerim_take_eq_of_card_eq hkc₀ hA.1 hAcard hV heq_k hj
  have hS1 := IsStrongPropertyS.swap_eq (d := d) (dist := dist)
  have hV_greedy : IsGreedyPerm w dist C V := by
    refine ⟨hV.nodup, hVA.symm ▸ hA.1, fun p hp x hx ↦ ?_⟩
    have hpk : p < k := lt_of_lt_of_eq hp hVlen
    have hnodup_px : (V.take p ++ [x]).Nodup :=
      nodup_append_singleton hV.nodup.take fun h ↦
        (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr h)
    have hfin_px : (V.take p ++ [x]).toFinset = insert x (V.take p).toFinset := by ext z; simp
    have hsub_px : insert x (V.take p).toFinset ⊆ C := Finset.insert_subset
      (Finset.mem_sdiff.mp hx).1 (fun z hz ↦ hA.1 (hVA ▸ List.mem_toFinset.mpr
        (List.mem_of_mem_take (List.mem_toFinset.mp hz))))
    have hcard_px : (insert x (V.take p).toFinset).card = (c₀.take (p + 1)).toFinset.card := by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2,
        List.toFinset_card_of_nodup hV.nodup.take, List.length_take_of_le (by omega),
        List.toFinset_card_of_nodup hc₀.1.take, List.length_take_of_le (by omega)]
    have hle_c₀ :=
      (hc₀.hasMaxSetPerim_take (d := d) (by omega : p + 1 ≤ c₀.length)).2 _ hsub_px hcard_px
    have heq_p1 : setPerim w dist (V.take (p + 1)).toFinset =
        setPerim w dist (c₀.take (p + 1)).toFinset :=
      heq_all (by omega : p + 1 ≤ k)
    rw [orderedPerim_eq_setPerim w hS1 hnodup_px, hfin_px,
      orderedPerim_eq_setPerim w hS1 hV.nodup.take, heq_p1]
    exact hle_c₀
  obtain ⟨c, hc, hclen, hctake⟩ := exists_isGreedyPerm_ext w dist (m - k) hV_greedy (by omega)
  refine ⟨c, hc, by omega, ?_⟩
  rw [← hVlen, hctake, hVA]

/-- Exchange inequality under Strong Property `(S)`: if `A.card = B.card + 1`, then there exists
`u ∈ A \ B` with `setPerim w dist A + setPerim w dist B ≤
setPerim w dist (A.erase u) + setPerim w dist (insert u B)`. -/
theorem setPerim_swap_ineq {E : Type*} [DecidableEq E] {d : E → E → ℝ} (w : E → ℝ)
    {dist : Finset E → E → ℝ} [IsUltraTriple E d] [IsStrongPropertyS d dist]
    {A B : Finset E} (hcard : A.card = B.card + 1) :
    ∃ u ∈ A \ B,
      setPerim w dist A + setPerim w dist B ≤
        setPerim w dist (A.erase u) + setPerim w dist (insert u B) := by
  let b := B.toList
  have hb_nodup : b.Nodup := B.nodup_toList
  have hb_fin : b.toFinset = B := by ext z; simp [b]
  have hblen : b.length ≤ A.card := by
    rw [← List.toFinset_card_of_nodup hb_nodup, hb_fin, hcard]; omega
  let V := listProj d b A
  have hV : IsListProj d b A V := listProj_isListProj d hblen
  have hVcard : V.toFinset.card = B.card := by
    rw [hV.card_toFinset, ← List.toFinset_card_of_nodup hb_nodup, hb_fin]
  have hne : (A \ V.toFinset).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨u, hu⟩ := hne
  have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
  have huB : u ∉ B := by
    rw [← hb_fin]
    exact Finset.disjoint_left.mp hV.disjoint_sdiff hu
  have hVerase : V.toFinset = A.erase u := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hz), hV.toFinset_subset hz⟩
    · rw [Finset.card_erase_of_mem huA, hVcard, hcard]; omega
  have hS1 := IsStrongPropertyS.swap_eq (d := d) (dist := dist)
  have hA_eq := setPerim_erase_add w hS1 huA
  have hB_eq := setPerim_insert w hS1 huB
  have hdist : dist (A.erase u) u ≤ dist B u := by
    rw [← hVerase, ← hb_fin]
    exact IsStrongPropertyS.listProj_le hb_nodup hV hu
  refine ⟨u, Finset.mem_sdiff.mpr ⟨huA, huB⟩, ?_⟩
  linarith

/-- The subsets of `C` having maximum set perimeter form a strong greedoid on `C` under
Strong Property `(S)`. -/
theorem isStrongGreedoid_maxSetPerim {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    (w : E → ℝ) (dist : Finset E → E → ℝ) [IsUltraTriple E d] [IsStrongPropertyS d dist]
    (C : Finset E) :
    PaperLib.Greedoid.IsStrongGreedoid C {A : Finset E | HasMaxSetPerim w dist C A} := by
  refine PaperLib.Greedoid.isStrongGreedoid_of_forall_le_card_exists
    (fun _ hX ↦ hX.1) (HasMaxSetPerim.empty w dist C)
    (fun _ hs ↦ exists_hasMaxSetPerim w dist hs) ?_
  intro A B hA hB hcard
  obtain ⟨u, hu, hineq⟩ := setPerim_swap_ineq w (d := d) (dist := dist) hcard
  obtain ⟨huA, huB⟩ := Finset.mem_sdiff.mp hu
  have hins_sub : insert u B ⊆ C := Finset.insert_subset (hA.1 huA) hB.1
  have hins_card : (insert u B).card = A.card := by
    rw [Finset.card_insert_of_notMem huB, hcard]
  have herase_sub : A.erase u ⊆ C := (Finset.erase_subset u A).trans hA.1
  have herase_card : (A.erase u).card = B.card := by
    rw [Finset.card_erase_of_mem huA, hcard]; omega
  have h1 := hA.2 _ hins_sub hins_card
  have h2 := hB.2 _ herase_sub herase_card
  have heq_ins : setPerim w dist (insert u B) = setPerim w dist A := by linarith
  have heq_erase : setPerim w dist (A.erase u) = setPerim w dist B := by linarith
  refine ⟨u, hu, ⟨hins_sub, fun X hXC hXcard ↦ ?_⟩, ⟨herase_sub, fun X hXC hXcard ↦ ?_⟩⟩
  · exact (hA.2 X hXC (hXcard.trans hins_card)).trans_eq heq_ins.symm
  · exact (hB.2 X hXC (hXcard.trans herase_card)).trans_eq heq_erase.symm

/-- Specialization of `isStrongGreedoid_maxSetPerim` to the full ground set `Finset.univ` when
`[Fintype E]`. -/
theorem isStrongGreedoid_maxSetPerim_univ {E : Type*} [DecidableEq E] [Fintype E]
    {d : E → E → ℝ} (w : E → ℝ) (dist : Finset E → E → ℝ) [IsUltraTriple E d]
    [IsStrongPropertyS d dist] :
    PaperLib.Greedoid.IsStrongGreedoid (Finset.univ : Finset E)
      {A : Finset E | HasMaxSetPerim w dist Finset.univ A} :=
  isStrongGreedoid_maxSetPerim (d := d) w dist Finset.univ

end GreedyAndMaxPerim

/-! ### 4. Sorted Distance Sums (`sortedSumDist`) -/

section SortedSumDist

/-- Distance from `x` to `C` defined by sorting `{d c x | c ∈ C}` in non-decreasing order
`(d₁, ..., d_n)` and summing `f (i + 1) d_{i+1}`. -/
noncomputable def sortedSumDist {E : Type*} (d : E → E → ℝ) (f : ℕ → ℝ → ℝ)
    (C : Finset E) (x : E) : ℝ :=
  let l := (C.val.map fun c ↦ d c x).sort (· ≤ ·)
  ∑ i : Fin l.length, f (i.1 + 1) l[i]

/-- Definitional unfolding of `UltraTriple.sortedSumDist`. -/
theorem sortedSumDist_def {E : Type*} (d : E → E → ℝ) (f : ℕ → ℝ → ℝ)
    (C : Finset E) (x : E) :
    sortedSumDist d f C x =
      let l := (C.val.map fun c ↦ d c x).sort (· ≤ ·)
      ∑ i : Fin l.length, f (i.1 + 1) l[i] :=
  rfl

/-- `sortedSumDist` on the empty set is `0`. -/
@[simp]
lemma sortedSumDist_empty {E : Type*} (d : E → E → ℝ) (f : ℕ → ℝ → ℝ) (x : E) :
    sortedSumDist d f ∅ x = 0 := by
  rw [sortedSumDist_def]
  dsimp only
  rw [Finset.sum_eq_zero]
  intro i
  have h := i.2
  simp at h

private lemma sort_eq_append_of_filter {E : Type*} [DecidableEq E]
    (C R : Finset E) (hRC : R ⊆ C) (g : E → ℝ) (z : ℝ)
    (hS : ∀ j ∈ C \ R, g j ≤ z) (hR : ∀ j ∈ R, z ≤ g j) :
    (C.val.map g).sort (· ≤ ·) =
      (((C \ R).val.map g).sort (· ≤ ·)) ++ ((R.val.map g).sort (· ≤ ·)) := by
  let lS := ((C \ R).val.map g).sort (· ≤ ·)
  let lR := (R.val.map g).sort (· ≤ ·)
  have h1 : C = (C \ R).disjUnion R Finset.sdiff_disjoint := by
    rw [Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hRC]
  have hval : C.val = (C \ R).val + R.val := congrArg Finset.val h1
  have hp : (lS ++ lR).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩
    intro u hu w hw
    rw [Multiset.mem_sort, Multiset.mem_map] at hu hw
    obtain ⟨j₁, hj₁, rfl⟩ := hu
    obtain ⟨j₂, hj₂, rfl⟩ := hw
    exact (hS j₁ hj₁).trans (hR j₂ hj₂)
  have hperm : List.Perm ((C.val.map g).sort (· ≤ ·)) (lS ++ lR) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq,
      Multiset.sort_eq, hval, Multiset.map_add]
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hp

private lemma sort_insert_eq_append_cons {E : Type*} [DecidableEq E]
    (C R : Finset E) (hRC : R ⊆ C) (g : E → ℝ) (x : E) (hx : x ∉ C) (z : ℝ)
    (hgx : g x = z) (hS : ∀ j ∈ C \ R, g j ≤ z) (hR : ∀ j ∈ R, z ≤ g j) :
    ((insert x C).val.map g).sort (· ≤ ·) =
      (((C \ R).val.map g).sort (· ≤ ·)) ++ (z :: ((R.val.map g).sort (· ≤ ·))) := by
  let lS := ((C \ R).val.map g).sort (· ≤ ·)
  let lR := (R.val.map g).sort (· ≤ ·)
  have h1 : C = (C \ R).disjUnion R Finset.sdiff_disjoint := by
    rw [Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hRC]
  have hvalC : C.val = (C \ R).val + R.val := congrArg Finset.val h1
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
  have hperm : List.Perm (((insert x C).val.map g).sort (· ≤ ·)) (lS ++ (z :: lR)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← List.singleton_append (l := lR),
      ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_singleton, Multiset.sort_eq,
      Multiset.sort_eq, Finset.insert_val_of_notMem hx, hvalC, Multiset.map_cons,
      Multiset.map_add, hgx]
    simp only [← Multiset.singleton_add, add_assoc, add_left_comm, add_comm]
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hp

private lemma sum_fin_append (f : ℕ → ℝ → ℝ) (l₁ l₂ : List ℝ) :
    (∑ i : Fin (l₁ ++ l₂).length, f (i.1 + 1) (l₁ ++ l₂)[i]) =
      (∑ i : Fin l₁.length, f (i.1 + 1) l₁[i]) +
        ∑ j : Fin l₂.length, f (l₁.length + j.1 + 1) l₂[j] := by
  have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
  rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getElem_append_left i.2]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [List.getElem_append_right (Nat.le_add_right _ _), add_assoc]

private lemma sum_fin_list_congr (f : ℕ → ℝ → ℝ) {l₁ l₂ : List ℝ} (h : l₁ = l₂) :
    (∑ i : Fin l₁.length, f (i.1 + 1) l₁[i]) = ∑ i : Fin l₂.length, f (i.1 + 1) l₂[i] := by
  subst h; rfl

/-- `sortedSumDist d f` satisfies the adjacent-swap identity `(S1)` for *every* weight sequence
`f : ℕ → ℝ → ℝ` (without requiring monotonicity of `f n`). -/
theorem sortedSumDist_swap_eq {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    [IsUltraTriple E d] (f : ℕ → ℝ → ℝ) {C : Finset E} {x y : E}
    (hx : x ∉ C) (hy : y ∉ C) :
    sortedSumDist d f C x + sortedSumDist d f (insert x C) y =
      sortedSumDist d f C y + sortedSumDist d f (insert y C) x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  let z := d x y
  have hz_yx : d y x = z := IsUltraTriple.symm (d := d) (Ne.symm hxy)
  let R := C.filter fun j ↦ z < d j x ∧ z < d j y
  have hRC : R ⊆ C := Finset.filter_subset _ C
  have hR_eq : ∀ j ∈ R, d j x = d j y := by
    intro j hj
    obtain ⟨hjC, hjx, hjy⟩ := Finset.mem_filter.mp hj
    have hjx_ne : j ≠ x := fun h ↦ hx (h ▸ hjC)
    have hjy_ne : j ≠ y := fun h ↦ hy (h ▸ hjC)
    have h1 := IsUltraTriple.ultrametric (d := d) hjx_ne hxy hjy_ne
    have h2 := IsUltraTriple.ultrametric (d := d) hjy_ne (Ne.symm hxy) hjx_ne
    rw [hz_yx] at h2
    exact le_antisymm ((le_max_iff.mp h1).resolve_right (not_le_of_gt hjx))
      ((le_max_iff.mp h2).resolve_right (not_le_of_gt hjy))
  have hR_ge : ∀ j ∈ R, z ≤ d j x ∧ z ≤ d j y := fun j hj ↦
    let ⟨_, hjx, hjy⟩ := Finset.mem_filter.mp hj; ⟨hjx.le, hjy.le⟩
  have hS_le : ∀ j ∈ C \ R, d j x ≤ z ∧ d j y ≤ z := by
    intro j hj
    obtain ⟨hjC, hjR⟩ := Finset.mem_sdiff.mp hj
    have hnot : ¬ (z < d j x ∧ z < d j y) := fun h ↦ hjR (Finset.mem_filter.mpr ⟨hjC, h⟩)
    have hjx_ne : j ≠ x := fun h ↦ hx (h ▸ hjC)
    have hjy_ne : j ≠ y := fun h ↦ hy (h ▸ hjC)
    have h1 := IsUltraTriple.ultrametric (d := d) hjx_ne hxy hjy_ne
    have h2 := IsUltraTriple.ultrametric (d := d) hjy_ne (Ne.symm hxy) hjx_ne
    rw [hz_yx] at h2
    rcases not_and_or.mp hnot with hxle | hyle
    · exact ⟨not_lt.mp hxle, h2.trans (max_le (not_lt.mp hxle) le_rfl)⟩
    · exact ⟨h1.trans (max_le (not_lt.mp hyle) le_rfl), not_lt.mp hyle⟩
  let fx : E → ℝ := fun j ↦ d j x
  let fy : E → ℝ := fun j ↦ d j y
  let lSx := ((C \ R).val.map fx).sort (· ≤ ·)
  let lSy := ((C \ R).val.map fy).sort (· ≤ ·)
  let lRx := (R.val.map fx).sort (· ≤ ·)
  let lRy := (R.val.map fy).sort (· ≤ ·)
  have hlR : lRx = lRy := by
    have hm : R.val.map fx = R.val.map fy :=
      Multiset.map_congr rfl fun j hj ↦ hR_eq j (Finset.mem_def.mpr hj)
    simp [lRx, lRy, hm]
  dsimp only [lRx, lRy] at hlR
  have hs1 := sort_eq_append_of_filter C R hRC fx z
    (fun j hj ↦ (hS_le j hj).1) (fun j hj ↦ (hR_ge j hj).1)
  have hs2 := sort_eq_append_of_filter C R hRC fy z
    (fun j hj ↦ (hS_le j hj).2) (fun j hj ↦ (hR_ge j hj).2)
  have hs3 := sort_insert_eq_append_cons C R hRC fy x hx z rfl
    (fun j hj ↦ (hS_le j hj).2) (fun j hj ↦ (hR_ge j hj).2)
  have hs4 := sort_insert_eq_append_cons C R hRC fx y hy z hz_yx
    (fun j hj ↦ (hS_le j hj).1) (fun j hj ↦ (hR_ge j hj).1)
  have hlen : lSx.length = lSy.length := by simp [lSx, lSy]
  dsimp only [lSx, lSy] at hlen
  have hshift : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) {l₁ l₂ : List ℝ} (hl : l₁ = l₂),
      (∑ j : Fin l₁.length, f (k₁ + j.1 + 1) l₁[j]) =
        ∑ j : Fin l₂.length, f (k₂ + j.1 + 1) l₂[j] := by
    intro k₁ k₂ hk l₁ l₂ hl; subst hk; subst hl; rfl
  have htail1 := hshift hlen hlR
  have htail2 := hshift hlen (congrArg (z :: ·) hlR)
  simp only [sortedSumDist_def]
  rw [sum_fin_list_congr f hs1, sum_fin_list_congr f hs3, sum_fin_list_congr f hs2,
    sum_fin_list_congr f hs4, sum_fin_append, sum_fin_append, sum_fin_append, sum_fin_append,
    htail1, htail2]
  linarith

private lemma pairwise_le_getElem {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : a ≤ b) :
    l[a] ≤ l[b] := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact (List.pairwise_iff_getElem.mp hl) a b ha hb hlt
  · exact le_rfl

/-- Sorting finite tuples preserves pointwise inequalities: if `a i ≤ b i` for all `i : Fin n`,
then the sorted lists of `a` and `b` satisfy `sorted(a)[i] ≤ sorted(b)[i]` at every index `i`. -/
theorem sorted_pointwise_le_of_pointwise_le {n : ℕ} (a b : Fin n → ℝ)
    (hle : ∀ i : Fin n, a i ≤ b i) (i : Fin n) :
    ((Finset.univ.val.map a).sort (· ≤ ·))[i.1]'(by simp) ≤
      ((Finset.univ.val.map b).sort (· ≤ ·))[i.1]'(by simp) := by
  classical
  let la := (Finset.univ.val.map a).sort (· ≤ ·)
  let lb := (Finset.univ.val.map b).sort (· ≤ ·)
  change la[i.1]'(by simp [la]) ≤ lb[i.1]'(by simp [lb])
  by_contra! hlt
  let t := lb[i.1]'(by simp [lb])
  let p : ℝ → Bool := fun x ↦ decide (x ≤ t)
  have hpb : i.1 + 1 ≤ lb.countP p := by
    have htake : lb = lb.take (i.1 + 1) ++ lb.drop (i.1 + 1) := (List.take_append_drop _ _).symm
    have hlen_t : (lb.take (i.1 + 1)).length = i.1 + 1 := List.length_take_of_le (by simp [lb])
    have hall : ∀ x ∈ lb.take (i.1 + 1), p x = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hj_lt : j < i.1 + 1 := lt_of_lt_of_eq hj hlen_t
      have hj_lb : j < lb.length := by simp [lb]; omega
      rw [List.getElem_take]
      simp only [p, decide_eq_true_eq]
      exact pairwise_le_getElem (Multiset.pairwise_sort _ _) hj_lb (by simp)
        (Nat.le_of_lt_succ hj_lt)
    rw [htake, List.countP_append, List.countP_eq_length.mpr hall, hlen_t]
    exact Nat.le_add_right _ _
  have hpa : la.countP p ≤ i.1 := by
    have htake : la = la.take i.1 ++ la.drop i.1 := (List.take_append_drop _ _).symm
    have hlen_t : (la.take i.1).length = i.1 := List.length_take_of_le (by simp [la])
    have hnone : ∀ x ∈ la.drop i.1, ¬ p x = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_drop]
      have hij_lb : i.1 + j < la.length := by rw [List.length_drop] at hj; omega
      have hge := pairwise_le_getElem (Multiset.pairwise_sort _ _) (by simp) hij_lb
        (Nat.le_add_right _ _)
      simp only [p, decide_eq_true_eq, not_le]
      exact lt_of_lt_of_le hlt hge
    rw [htake, List.countP_append, List.countP_eq_zero.mpr hnone, add_zero]
    exact List.countP_le_length.trans_eq hlen_t
  have hcount_le : lb.countP p ≤ la.countP p := by
    have hc_b : lb.countP p = (Finset.univ.filter fun k : Fin n ↦ b k ≤ t).card := by
      rw [show lb.countP p = Multiset.countP (fun x ↦ x ≤ t) (lb : Multiset ℝ) from rfl,
        Multiset.sort_eq, Multiset.countP_map, Finset.card_def, Finset.filter_val]
    have hc_a : la.countP p = (Finset.univ.filter fun k : Fin n ↦ a k ≤ t).card := by
      rw [show la.countP p = Multiset.countP (fun x ↦ x ≤ t) (la : Multiset ℝ) from rfl,
        Multiset.sort_eq, Multiset.countP_map, Finset.card_def, Finset.filter_val]
    rw [hc_b, hc_a]
    exact Finset.card_le_card fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hle k).trans (Finset.mem_filter.mp hk).2⟩
  omega

private lemma sortedSumDist_congr_sort {E : Type*} {d : E → E → ℝ} {f : ℕ → ℝ → ℝ}
    {C : Finset E} {x : E} {n : ℕ} {l : List ℝ}
    (hl : (C.val.map fun c ↦ d c x).sort (· ≤ ·) = l) (hlen : l.length = n) :
    sortedSumDist d f C x = ∑ i : Fin n, f (i.1 + 1) (l[i.1]'(hlen ▸ i.2)) := by
  rw [sortedSumDist_def]
  dsimp only
  rw [sum_fin_list_congr f hl, ← Equiv.sum_comp (finCongr hlen.symm)]
  rfl

/-- For any ultra triple distance `d` and any sequence `(f n)_{n≥1}` of monotone functions,
`sortedSumDist d f` satisfies Strong Property `(S)`. -/
theorem IsStrongPropertyS.sortedSumDist {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {f : ℕ → ℝ → ℝ} [IsUltraTriple E d] (hf : ∀ n, 1 ≤ n → Monotone (f n)) :
    IsStrongPropertyS d (sortedSumDist d f) where
  swap_eq _ _ _ hx hy := sortedSumDist_swap_eq f hx hy
  mono_pair {n} c₁ c₂ {x y} _ _ hle := by
    let a : Fin n → ℝ := fun i ↦ d (c₁ i) x
    let b : Fin n → ℝ := fun i ↦ d (c₂ i) y
    let la := (Finset.univ.val.map a).sort (· ≤ ·)
    let lb := (Finset.univ.val.map b).sort (· ≤ ·)
    have hmap₁ : ((Finset.univ.map c₁).val.map fun c ↦ d c x).sort (· ≤ ·) = la := by
      simp [la, a, Finset.map_val, Function.comp_def]
    have hmap₂ : ((Finset.univ.map c₂).val.map fun c ↦ d c y).sort (· ≤ ·) = lb := by
      simp [lb, b, Finset.map_val, Function.comp_def]
    rw [sortedSumDist_congr_sort (n := n) hmap₁ (by simp [la]),
      sortedSumDist_congr_sort (n := n) hmap₂ (by simp [lb])]
    exact Finset.sum_le_sum fun i _ ↦
      hf (i.1 + 1) (Nat.le_add_left 1 i.1) (sorted_pointwise_le_of_pointwise_le a b hle i)

end SortedSumDist

/-! ### 5. Separation Counterexample on `Fin 5` -/

section PropertySCounterexample

/-- An ultra triple distance on `Fin 5` realizing the cluster hierarchy `{0, 1} @ -100`,
`{2} @ -10`, `{3} @ -5`, `{4} @ 0` (with `0` on the diagonal). -/
def d5 (a b : Fin 5) : ℝ :=
  let rank : Fin 5 → ℝ
    | 0 => -100
    | 1 => -100
    | 2 => -10
    | 3 => -5
    | 4 => 0
  if a = b then 0 else max (rank a) (rank b)

/-- `d5` is an ultra triple distance on `Fin 5`. -/
theorem isUltraTriple_d5 : IsUltraTriple (Fin 5) d5 where
  symm a b hab := by simp [d5, hab, hab.symm, max_comm]
  ultrametric a b c hab hbc hac := by
    simp only [d5, hab, hbc, hac, ↓reduceIte]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _))

/-- A point-to-set distance on `Fin 5` equal to the discrete gradient of the indicator of
`{C : Finset (Fin 5) | C.card = 3 ∧ 3 ∈ C ∧ 4 ∈ C}`, separating `(S2)` from `(S2')`. -/
def dist5 (C : Finset (Fin 5)) (x : Fin 5) : ℝ :=
  (if (insert x C).card = 3 ∧ 3 ∈ insert x C ∧ 4 ∈ insert x C then (1 : ℝ) else 0) -
    (if C.card = 3 ∧ 3 ∈ C ∧ 4 ∈ C then 1 else 0)

/-- `dist5` satisfies literal Property `(S)` (`IsPropertyS d5 dist5`). -/
theorem isPropertyS_dist5 : IsPropertyS d5 dist5 where
  swap_eq C x y _ _ := by
    simp only [dist5, Finset.insert_comm x y C]
    linarith
  mono_single C x y hx hy hle := by
    simp only [dist5, sub_le_sub_iff_right]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      obtain ⟨hcard, h3, h4⟩ := h1
      have hCcard : C.card = 2 := by rw [Finset.card_insert_of_notMem hx] at hcard; omega
      rcases Finset.mem_insert.mp h3 with rfl | h3C
      · rcases Finset.mem_insert.mp h4 with h34 | h4C
        · exact absurd h34 (by decide)
        · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h4C, hCcard]; omega)
          obtain ⟨hc4, hcC⟩ := Finset.mem_erase.mp hc
          have hc_le := hle c hcC
          have hc3 : c ≠ 3 := fun h ↦ h2 ⟨by rw [Finset.card_insert_of_notMem hy, hCcard],
            Finset.mem_insert_of_mem (h ▸ hcC), Finset.mem_insert_of_mem h4C⟩
          have hy4 : y ≠ 4 := fun h ↦ hy (h ▸ h4C)
          have hcy : c ≠ y := fun h ↦ hy (h ▸ hcC)
          fin_cases c <;> fin_cases y <;> simp_all [d5] <;> norm_num at hc_le
      · rcases Finset.mem_insert.mp h4 with rfl | h4C
        · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h3C, hCcard]; omega)
          obtain ⟨hc3, hcC⟩ := Finset.mem_erase.mp hc
          have hc_le := hle c hcC
          have hy3 : y ≠ 3 := fun h ↦ hy (h ▸ h3C)
          have hcy : c ≠ y := fun h ↦ hy (h ▸ hcC)
          fin_cases c <;> fin_cases y <;> simp_all [d5] <;> norm_num at hc_le
        · exact h2 ⟨by rw [Finset.card_insert_of_notMem hy, hCcard],
            Finset.mem_insert_of_mem h3C, Finset.mem_insert_of_mem h4C⟩
    · norm_num
    · exact le_rfl

private lemma ite_one_zero_eq_one {P : Prop} [Decidable P] (h : P) :
    (if P then (1 : ℝ) else 0) = 1 := by simp [h]

private lemma ite_one_zero_eq_zero {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then (1 : ℝ) else 0) = 0 := by simp [h]

/-- `dist5` fails Strong Property `(S)` (`¬ IsStrongPropertyS d5 dist5`), witnessing that
literal Property `(S)` does not imply Strong Property `(S)`. -/
theorem not_isStrongPropertyS_dist5 : ¬ IsStrongPropertyS d5 dist5 := by
  intro hS
  let c₁ : Fin 2 ↪ Fin 5 := ⟨![3, 4], by decide⟩
  let c₂ : Fin 2 ↪ Fin 5 := ⟨![0, 1], by decide⟩
  have hle : ∀ i : Fin 2, d5 (c₁ i) 2 ≤ d5 (c₂ i) 4 := by
    intro i; fin_cases i <;> norm_num [d5, c₁, c₂]
  have h := hS.mono_pair c₁ c₂ (by decide) (by decide) hle
  have h1 : dist5 (Finset.univ.map c₁) 2 = 1 := by
    rw [show Finset.univ.map c₁ = ({3, 4} : Finset (Fin 5)) by decide, dist5,
      ite_one_zero_eq_one (by decide), ite_one_zero_eq_zero (by decide)]
    norm_num
  have h2 : dist5 (Finset.univ.map c₂) 4 = 0 := by
    rw [show Finset.univ.map c₂ = ({0, 1} : Finset (Fin 5)) by decide, dist5,
      ite_one_zero_eq_zero (by decide), ite_one_zero_eq_zero (by decide)]
    norm_num
  linarith

private lemma setPerim_zero_dist5 (A : Finset (Fin 5)) :
    setPerim (fun _ ↦ 0) dist5 A = if A.card = 3 ∧ 3 ∈ A ∧ 4 ∈ A then 1 else 0 := by
  have hS1 := isPropertyS_dist5.swap_eq
  induction A using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [setPerim_insert _ hS1 hx, ih]
    simp [dist5]

/-- Greedy maximality fails for `(d5, dist5, w ≡ 0)`: `[0, 1, 2]` is a greedy permutation of
`Finset.univ : Finset (Fin 5)`, yet `{0, 1, 2}` fails `HasMaxSetPerim` because
`setPerim (fun _ ↦ 0) dist5 {0, 1, 2} = 0 < 1 = setPerim (fun _ ↦ 0) dist5 {2, 3, 4}`. -/
theorem greedy_fin5_not_hasMaxSetPerim :
    IsGreedyPerm (fun _ ↦ 0) dist5 Finset.univ [0, 1, 2] ∧
      ¬ HasMaxSetPerim (fun _ ↦ 0) dist5 Finset.univ ([0, 1, 2].take 3).toFinset := by
  have hS1 := isPropertyS_dist5.swap_eq
  have h012 : ([0, 1, 2] : List (Fin 5)).Nodup := by decide
  refine ⟨⟨h012, by simp, fun i hi x hx ↦ ?_⟩, fun hmax ↦ ?_⟩
  · have htake_nodup : (([0, 1, 2] : List (Fin 5)).take i ++ [x]).Nodup :=
      nodup_append_singleton h012.take fun h ↦ (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr h)
    rw [orderedPerim_eq_setPerim _ hS1 htake_nodup, orderedPerim_eq_setPerim _ hS1 h012.take,
      setPerim_zero_dist5, setPerim_zero_dist5]
    have hnot1 : ¬ ((([0, 1, 2] : List (Fin 5)).take i ++ [x]).toFinset.card = 3 ∧
        3 ∈ (([0, 1, 2] : List (Fin 5)).take i ++ [x]).toFinset ∧
        4 ∈ (([0, 1, 2] : List (Fin 5)).take i ++ [x]).toFinset) := by
      have hi3 : i < 3 := hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        fin_cases x <;> decide
    have hnot2 : ¬ ((([0, 1, 2] : List (Fin 5)).take (i + 1)).toFinset.card = 3 ∧
        3 ∈ (([0, 1, 2] : List (Fin 5)).take (i + 1)).toFinset ∧
        4 ∈ (([0, 1, 2] : List (Fin 5)).take (i + 1)).toFinset) := by
      have hi3 : i < 3 := hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
    rw [ite_one_zero_eq_zero hnot1, ite_one_zero_eq_zero hnot2]
  · have hle := hmax.2 {2, 3, 4} (Finset.subset_univ _) (by decide)
    rw [setPerim_zero_dist5, setPerim_zero_dist5, ite_one_zero_eq_one (by decide),
      ite_one_zero_eq_zero (by decide)] at hle
    norm_num at hle

/-- The perimeter swap inequality fails for `(d5, dist5, w ≡ 0)`: at `A = {2, 3, 4}` and
`B = {0, 1}`, every element `u ∈ A \ B` strictly decreases the perimeter sum. -/
theorem not_setPerim_swap_ineq_dist5 :
    ∃ A B : Finset (Fin 5), A.card = B.card + 1 ∧
      ∀ u ∈ A \ B,
        setPerim (fun _ ↦ 0) dist5 (A.erase u) + setPerim (fun _ ↦ 0) dist5 (insert u B) <
          setPerim (fun _ ↦ 0) dist5 A + setPerim (fun _ ↦ 0) dist5 B := by
  refine ⟨{2, 3, 4}, {0, 1}, by decide, fun u hu ↦ ?_⟩
  simp only [setPerim_zero_dist5]
  fin_cases u <;> first | exact absurd hu (by decide) | norm_num

/-- The strong greedoid conclusion fails for `(d5, dist5, w ≡ 0)`: the collection of
maximum-set-perimeter subsets of `Finset.univ : Finset (Fin 5)` is not a strong greedoid. -/
theorem not_isStrongGreedoid_maxSetPerim_dist5 :
    ¬ PaperLib.Greedoid.IsStrongGreedoid (Finset.univ : Finset (Fin 5))
      {A : Finset (Fin 5) | HasMaxSetPerim (fun _ ↦ 0) dist5 Finset.univ A} := by
  intro hSG
  have hA : HasMaxSetPerim (fun _ ↦ 0) dist5 Finset.univ ({2, 3, 4} : Finset (Fin 5)) := by
    refine ⟨Finset.subset_univ _, fun B _ _ ↦ ?_⟩
    have h234 : setPerim (fun _ ↦ 0) dist5 ({2, 3, 4} : Finset (Fin 5)) = 1 := by
      rw [setPerim_zero_dist5, ite_one_zero_eq_one (by decide)]
    rw [setPerim_zero_dist5, h234]
    split_ifs <;> norm_num
  have hB : HasMaxSetPerim (fun _ ↦ 0) dist5 Finset.univ ({0, 1} : Finset (Fin 5)) := by
    refine ⟨Finset.subset_univ _, fun B _ hBcard ↦ ?_⟩
    simp only [setPerim_zero_dist5]
    have hBne : B.card ≠ 3 := by rw [hBcard]; decide
    simp [hBne]
  obtain ⟨u, hu, hins, _⟩ := hSG.strong_augment hA hB (by decide)
  have hle := hins.2 {2, 3, 4} (Finset.subset_univ _) (by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2]; decide)
  simp only [setPerim_zero_dist5] at hle
  fin_cases u <;> first | exact absurd hu (by decide) | norm_num at hle

end PropertySCounterexample

end Papers.arxiv_2309_10104.UltraTriple
