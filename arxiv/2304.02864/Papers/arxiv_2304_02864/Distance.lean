module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John S. Caughman, Ari J. Herman, Taiyo S.
   Terada, "The girth, odd girth, distance function, and diameter of generalized Johnson
   graphs", arXiv:2304.02864, https://arxiv.org/abs/2304.02864, DOI:
   https://doi.org/10.1016/j.disc.2017.08.022. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Div
public import Papers.arxiv_2304_02864.CommonNeighbor

/-!
# Shortest-Path Distance in Generalized Johnson Graphs

This module establishes the shortest-path distance formula and connectedness of generalized Johnson
graphs `SimpleGraph.generalizedJohnsonGraph V k i` under the global parameter assumptions `i < k`,
`2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, letting
`Δ = Fintype.card V - 2 * k + 2 * i`.

1. **Small-overlap regime (`(A.1 ∩ B.1).card < i`)**: the extended distance and graph distance
   equal `3` when `((A.1 ∩ B.1).card : ℤ) < (k : ℤ) - ↑Δ`, and `(k - (A.1 ∩ B.1).card) ⌈/⌉ (k - i)`
   otherwise.
2. **Walk lower bounds**: parity-dependent lower bounds on the length of any walk between `A` and
   `B` in `generalizedJohnsonGraph V k i` in terms of `⌈/⌉` and `Δ`.
3. **Large-overlap regime (`i < (A.1 ∩ B.1).card`)**: the extended distance and graph distance equal
   `min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ Δ)) (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ Δ) + 1)`.
4. **General distance formula and connectedness**: the unified three-branch formula for `edist`
   and `dist`, together with `SimpleGraph.Connected` for `generalizedJohnsonGraph V k i`.

## Main declarations

- `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_inter_lt`
- `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph_of_inter_lt`
- `Papers.arxiv_2304_02864.ceilDiv_le_of_walk_length_eq_two_mul`
- `Papers.arxiv_2304_02864.ceilDiv_le_of_walk_length_eq_two_mul_add_one`
- `Papers.arxiv_2304_02864.card_inter_le_of_odd_walk`
- `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_lt_inter`
- `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph_of_lt_inter`
- `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.connected_generalizedJohnsonGraph`

## Source correspondence

Corresponds to `arXiv:2304.02864` (*The girth, odd girth, distance function, and diameter of
generalized Johnson graphs* by J. S. Caughman, A. J. Herman, and T. S. Terada),
`main.tex` (lines 265–385):
- Lemma `\label{dist3-lem}` (lines 265–297):
  `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_inter_lt`,
  `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph_of_inter_lt`.
- Lemma `\label{dist-x-big-lem}` (lines 309–326):
  `Papers.arxiv_2304_02864.ceilDiv_le_of_walk_length_eq_two_mul`,
  `Papers.arxiv_2304_02864.ceilDiv_le_of_walk_length_eq_two_mul_add_one`,
  `Papers.arxiv_2304_02864.card_inter_le_of_odd_walk`.
- Lemma `\label{dist-path}` (lines 332–363):
  `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_of_lt_inter`,
  `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph_of_lt_inter`.
- Theorem `\label{dist-thm}` (lines 369–384):
  `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.dist_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.connected_generalizedJohnsonGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02864

open SimpleGraph Finset

section Helpers

private lemma card_sdiff_eq_sub_inter {V : Type*} [DecidableEq V] (A B : Finset V) :
    (A \ B).card = A.card - (A ∩ B).card := by
  have h := Finset.card_sdiff_add_card_inter A B
  omega

private lemma card_sdiff_le_add_sdiff {V : Type*} [DecidableEq V] (A B C : Finset V) :
    (A \ B).card ≤ (A \ C).card + (C \ B).card := by
  have hsub : A \ B ⊆ (A \ C) ∪ (C \ B) := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_union] at hz ⊢
    by_cases hzC : z ∈ C
    · exact Or.inr ⟨hzC, hz.2⟩
    · exact Or.inl ⟨hz.1, hzC⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma eq_of_card_inter_eq {V : Type*} [DecidableEq V] {k : ℕ}
    {A B : {s : Finset V // s.card = k}} (h : (A.1 ∩ B.1).card = k) : A = B := by
  have hA : A.1 ∩ B.1 = A.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, A.2])
  have hB : A.1 ∩ B.1 = B.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, B.2])
  exact Subtype.ext (hA.symm.trans hB)

private lemma ceilDiv_sub_add_one {m d : ℕ} (hd : 0 < d) (hdm : d ≤ m) :
    (m - d) ⌈/⌉ d + 1 = m ⌈/⌉ d := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  have h1 : m - d + d - 1 + d = m + d - 1 := by omega
  rw [← h1, Nat.add_div_right _ hd]

private lemma one_le_ceilDiv {m d : ℕ} (hm : 0 < m) (hd : 0 < d) : 1 ≤ m ⌈/⌉ d := by
  by_contra h
  have h0 : m ⌈/⌉ d ≤ 0 := by omega
  rw [ceilDiv_le_iff_le_mul hd, mul_zero] at h0
  omega

private lemma two_le_ceilDiv {m d : ℕ} (hdm : d < m) (hd : 0 < d) : 2 ≤ m ⌈/⌉ d := by
  by_contra h
  have h1 : m ⌈/⌉ d ≤ 1 := by omega
  rw [ceilDiv_le_iff_le_mul hd, mul_one] at h1
  omega

end Helpers

/-! ### 1. Distance When `(A.1 ∩ B.1).card < i` -/

section InterLt

private lemma k_sub_card_inter_le_length_mul {V : Type*} [DecidableEq V] {k i : ℕ} (hik : i < k)
    {A B : {s : Finset V // s.card = k}} (w : (generalizedJohnsonGraph V k i).Walk A B) :
    k - (A.1 ∩ B.1).card ≤ w.length * (k - i) := by
  induction w with
  | @nil u =>
    rw [Finset.inter_self, u.2, Nat.sub_self]
    exact Nat.zero_le _
  | @cons A C B hAC w' ih =>
    have hki : k ≠ i := by omega
    rw [generalizedJohnsonGraph_adj_iff_of_ne hki] at hAC
    have hle := card_sdiff_le_add_sdiff A.1 B.1 C.1
    rw [card_sdiff_eq_sub_inter, card_sdiff_eq_sub_inter, card_sdiff_eq_sub_inter,
      A.2, C.2, hAC] at hle
    simp only [Walk.length_cons]
    have hadd : (w'.length + 1) * (k - i) = w'.length * (k - i) + (k - i) :=
      Nat.succ_mul w'.length (k - i)
    omega

private lemma ceilDiv_le_edist_of_lt {V : Type*} [DecidableEq V] {k i : ℕ} (hik : i < k)
    (A B : {s : Finset V // s.card = k}) :
    (((k - (A.1 ∩ B.1).card) ⌈/⌉ (k - i) : ℕ) : ℕ∞) ≤
      (generalizedJohnsonGraph V k i).edist A B := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  refine Nat.cast_le.mpr ?_
  rw [ceilDiv_le_iff_le_mul (by omega : 0 < k - i), Nat.mul_comm]
  exact k_sub_card_inter_le_length_mul hik w

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

private lemma edist_le_ceilDiv_of_inter_lt (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) {A B : {s : Finset V // s.card = k}}
    (hlt : (A.1 ∩ B.1).card < i)
    (hge : (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) ≤ ((A.1 ∩ B.1).card : ℤ)) :
    (generalizedJohnsonGraph V k i).edist A B ≤
      (((k - (A.1 ∩ B.1).card) ⌈/⌉ (k - i) : ℕ) : ℕ∞) := by
  suffices hmain : ∀ n : ℕ, ∀ U : {s : Finset V // s.card = k},
      k - (U.1 ∩ B.1).card = n → (U.1 ∩ B.1).card < i →
      (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) ≤ ((U.1 ∩ B.1).card : ℤ) →
      (generalizedJohnsonGraph V k i).edist U B ≤
        (((k - (U.1 ∩ B.1).card) ⌈/⌉ (k - i) : ℕ) : ℕ∞) from
    hmain (k - (A.1 ∩ B.1).card) A rfl hlt hge
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih U hn hUlt hUge
  by_cases h2i : 2 * (i : ℤ) - k ≤ ((U.1 ∩ B.1).card : ℤ)
  · have hle2 : (generalizedJohnsonGraph V k i).edist U B ≤ 2 :=
      edist_generalizedJohnsonGraph_le_two_of_le hik h2k hne (max_le hUge h2i)
    have h2_le : 2 ≤ (k - (U.1 ∩ B.1).card) ⌈/⌉ (k - i) :=
      two_le_ceilDiv (by omega) (by omega)
    exact hle2.trans (by exact_mod_cast h2_le)
  · have hU_lt_2i : ((U.1 ∩ B.1).card : ℤ) < 2 * (i : ℤ) - k := not_le.mp h2i
    set x := (U.1 ∩ B.1).card
    have hUge' : (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) ≤ (x : ℤ) := hUge
    have hp_le : i - x ≤ (U.1 \ B.1).card := by
      rw [card_sdiff_eq_sub_inter, U.2]
      omega
    have hq_le : k - i ≤ (B.1 \ U.1).card := by
      rw [card_sdiff_eq_sub_inter, B.2, Finset.inter_comm]
      omega
    obtain ⟨W, hWcard, hUW, hBW, _⟩ :=
      exists_finset_card_inter_triple U.1 B.1 hp_le hq_le (le_refl x) (Nat.zero_le _)
    have hWcard_k : W.card = k := by omega
    let W' : {s : Finset V // s.card = k} := ⟨W, hWcard_k⟩
    have hUW_adj : (generalizedJohnsonGraph V k i).Adj U W' :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i) U W').mpr
        (by change (U.1 ∩ W).card = i; omega)
    have hWB_card : (W'.1 ∩ B.1).card = x + (k - i) := by
      change (W ∩ B.1).card = x + (k - i)
      rw [Finset.inter_comm]
      omega
    have hWlt : (W'.1 ∩ B.1).card < i := by omega
    have hWge : (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) ≤ ((W'.1 ∩ B.1).card : ℤ) := by
      omega
    have hm_lt : k - (W'.1 ∩ B.1).card < n := by omega
    have hIH := ih (k - (W'.1 ∩ B.1).card) hm_lt W' rfl hWlt hWge
    have htri : (generalizedJohnsonGraph V k i).edist U B ≤
        (generalizedJohnsonGraph V k i).edist U W' + (generalizedJohnsonGraph V k i).edist W' B :=
      SimpleGraph.edist_triangle
    have he1 : (generalizedJohnsonGraph V k i).edist U W' = 1 :=
      edist_eq_one_iff_adj.mpr hUW_adj
    have hstep : (k - (W'.1 ∩ B.1).card) ⌈/⌉ (k - i) + 1 = (k - x) ⌈/⌉ (k - i) := by
      have heq : k - (W'.1 ∩ B.1).card = (k - x) - (k - i) := by omega
      rw [heq]
      exact ceilDiv_sub_add_one (by omega) (by omega)
    calc (generalizedJohnsonGraph V k i).edist U B
      _ ≤ 1 + (((k - (W'.1 ∩ B.1).card) ⌈/⌉ (k - i) : ℕ) : ℕ∞) := by
          rw [← he1]
          exact htri.trans (add_le_add le_rfl hIH)
      _ = (((k - (W'.1 ∩ B.1).card) ⌈/⌉ (k - i) + 1 : ℕ) : ℕ∞) := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm]
      _ = (((k - x) ⌈/⌉ (k - i) : ℕ) : ℕ∞) := by rw [hstep]

/-- Extended distance between two vertices `A` and `B` of `generalizedJohnsonGraph V k i` when
`(A.1 ∩ B.1).card < i`, under `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem edist_generalizedJohnsonGraph_of_inter_lt (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    {A B : {s : Finset V // s.card = k}} (h : (A.1 ∩ B.1).card < i) :
    (generalizedJohnsonGraph V k i).edist A B =
      if ((A.1 ∩ B.1).card : ℤ) < (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) then 3
      else (((k - (A.1 ∩ B.1).card) ⌈/⌉ (k - i) : ℕ) : ℕ∞) := by
  by_cases hltΔ : ((A.1 ∩ B.1).card : ℤ) < (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)
  · rw [ite_eq_left hltΔ]
    have hne_AB : A ≠ B := by
      intro heq
      subst heq
      rw [Finset.inter_self, A.2] at h
      omega
    have h2lt : 2 < (generalizedJohnsonGraph V k i).edist A B :=
      (two_lt_edist_generalizedJohnsonGraph_iff hik h2k hne A B).mpr
        ⟨hne_AB, by omega, lt_max_of_lt_left hltΔ⟩
    have h3_le : (3 : ℕ∞) ≤ (generalizedJohnsonGraph V k i).edist A B :=
      (by decide : (3 : ℕ∞) = 2 + 1) ▸ Order.add_one_le_of_lt h2lt
    set x := (A.1 ∩ B.1).card
    have hltΔ' : (x : ℤ) < (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) := hltΔ
    have hp_le : i - x ≤ (A.1 \ B.1).card := by
      rw [card_sdiff_eq_sub_inter, A.2]
      omega
    have hq_le : k - i ≤ (B.1 \ A.1).card := by
      rw [card_sdiff_eq_sub_inter, B.2, Finset.inter_comm]
      omega
    obtain ⟨C, hCcard, hAC, hBC, _⟩ :=
      exists_finset_card_inter_triple A.1 B.1 hp_le hq_le (le_refl x) (Nat.zero_le _)
    have hCcard_k : C.card = k := by omega
    let C' : {s : Finset V // s.card = k} := ⟨C, hCcard_k⟩
    have hAC_adj : (generalizedJohnsonGraph V k i).Adj A C' :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i) A C').mpr
        (by change (A.1 ∩ C).card = i; omega)
    have hCB_card : (C'.1 ∩ B.1).card = (k - i) + x := by
      change (C ∩ B.1).card = (k - i) + x
      rw [Finset.inter_comm]
      omega
    have h2i_lt_k : 2 * i < k := by omega
    have hCB_bound :
        max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤
          ((C'.1 ∩ B.1).card : ℤ) := by
      apply max_le <;> omega
    have hCB_le2 : (generalizedJohnsonGraph V k i).edist C' B ≤ 2 :=
      edist_generalizedJohnsonGraph_le_two_of_le hik h2k hne hCB_bound
    have he1 : (generalizedJohnsonGraph V k i).edist A C' = 1 :=
      edist_eq_one_iff_adj.mpr hAC_adj
    have hle3 : (generalizedJohnsonGraph V k i).edist A B ≤ 3 := by
      have htri : (generalizedJohnsonGraph V k i).edist A B ≤
          (generalizedJohnsonGraph V k i).edist A C' +
            (generalizedJohnsonGraph V k i).edist C' B :=
        SimpleGraph.edist_triangle
      calc (generalizedJohnsonGraph V k i).edist A B
        _ ≤ (1 : ℕ∞) + 2 := by rw [← he1]; exact htri.trans (add_le_add le_rfl hCB_le2)
        _ = 3 := by decide
    exact le_antisymm hle3 h3_le
  · rw [ite_eq_right hltΔ]
    exact le_antisymm (edist_le_ceilDiv_of_inter_lt hik h2k hne h (not_lt.mp hltΔ))
      (ceilDiv_le_edist_of_lt hik A B)

/-- Graph distance between two vertices `A` and `B` of `generalizedJohnsonGraph V k i` when
`(A.1 ∩ B.1).card < i`, under `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem dist_generalizedJohnsonGraph_of_inter_lt (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    {A B : {s : Finset V // s.card = k}} (h : (A.1 ∩ B.1).card < i) :
    (generalizedJohnsonGraph V k i).dist A B =
      if ((A.1 ∩ B.1).card : ℤ) < (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) then 3
      else (k - (A.1 ∩ B.1).card) ⌈/⌉ (k - i) := by
  rw [dist, edist_generalizedJohnsonGraph_of_inter_lt hik h2k hne h]
  split_ifs <;> simp

end InterLt

/-! ### 2. Walk Lower Bounds -/

section WalkBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

private lemma walk_bound_aux (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    ∀ n : ℕ, ∀ (A B : {s : Finset V // s.card = k}) (w : (generalizedJohnsonGraph V k i).Walk A B),
      w.length = n →
        (∀ p, n = 2 * p → k - (A.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k + 2 * i)) ∧
        (∀ p, n = 2 * p + 1 → (A.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k + 2 * i) + i) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih A B w hw
  set Δ := Fintype.card V - 2 * k + 2 * i
  constructor
  · intro p hp
    subst hp
    rcases p with _ | p
    · cases w with
      | nil =>
        rw [Finset.inter_self, A.2, Nat.sub_self, Nat.zero_mul]
      | cons _ _ =>
        simp at hw
    · rcases w with _ | ⟨h₁, _ | ⟨h₂, w'⟩⟩
      · simp at hw
      · simp only [Walk.length_cons, Walk.length_nil] at hw
        omega
      · rename_i C₁ C
        have hlen : w'.length = 2 * p := by
          simp only [Walk.length_cons] at hw
          omega
        have hIH := (ih (2 * p) (by omega) C B w' hlen).1 p rfl
        have hcn : (k : ℤ) - ↑Δ ≤ ((A.1 ∩ C.1).card : ℤ) := by
          have hbound := (exists_commonNeighbor_generalizedJohnsonGraph_iff hik h2k hne A C).mp
            ⟨C₁, h₁, h₂.symm⟩
          exact le_trans (le_max_left _ _) hbound
        have hle := card_sdiff_le_add_sdiff A.1 B.1 C.1
        rw [card_sdiff_eq_sub_inter, card_sdiff_eq_sub_inter, card_sdiff_eq_sub_inter,
          A.2, C.2] at hle
        have hmul : (p + 1) * Δ = Δ + p * Δ := by rw [Nat.succ_mul, Nat.add_comm]
        omega
  · intro p hp
    subst hp
    rcases w with _ | ⟨h₁, w'⟩
    · simp at hw
    · rename_i C
      have hlen : w'.length = 2 * p := by
        simp only [Walk.length_cons] at hw
        omega
      have hIH := (ih (2 * p) (by omega) C B w' hlen).1 p rfl
      have hAC : (A.1 ∩ C.1).card = i :=
        (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i) A C).mp h₁
      have hsub : A.1 ∩ B.1 ⊆ (A.1 ∩ C.1) ∪ (B.1 \ C.1) := by
        intro z hz
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hz ⊢
        by_cases hzC : z ∈ C.1
        · exact Or.inl ⟨hz.1, hzC⟩
        · exact Or.inr ⟨hz.2, hzC⟩
      have hle : (A.1 ∩ B.1).card ≤ (A.1 ∩ C.1).card + (B.1 \ C.1).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [card_sdiff_eq_sub_inter, B.2, Finset.inter_comm B.1 C.1, hAC] at hle
      omega

/-- Even-walk lower bound in `generalizedJohnsonGraph V k i`: any walk of length `2 * p` from `A`
to `B` satisfies `(k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) ≤ p`. -/
theorem ceilDiv_le_of_walk_length_eq_two_mul (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    {A B : {s : Finset V // s.card = k}} (w : (generalizedJohnsonGraph V k i).Walk A B)
    {p : ℕ} (hp : w.length = 2 * p) :
    (k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) ≤ p := by
  rw [ceilDiv_le_iff_le_mul (gjParamDelta_pos h2k hne), Nat.mul_comm]
  exact (walk_bound_aux hik h2k hne w.length A B w rfl).1 p hp

/-- Odd-walk intersection bound in `generalizedJohnsonGraph V k i`: any walk of length `2 * p + 1`
from `A` to `B` satisfies `(A.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k + 2 * i) + i`. -/
theorem card_inter_le_of_odd_walk (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    {A B : {s : Finset V // s.card = k}} (w : (generalizedJohnsonGraph V k i).Walk A B)
    {p : ℕ} (hp : w.length = 2 * p + 1) :
    (A.1 ∩ B.1).card ≤ p * (Fintype.card V - 2 * k + 2 * i) + i :=
  (walk_bound_aux hik h2k hne w.length A B w rfl).2 p hp

/-- Odd-walk lower bound in `generalizedJohnsonGraph V k i`: any walk of length `2 * p + 1` from `A`
to `B` satisfies `((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) ≤ p`. -/
theorem ceilDiv_le_of_walk_length_eq_two_mul_add_one (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    {A B : {s : Finset V // s.card = k}} (w : (generalizedJohnsonGraph V k i).Walk A B)
    {p : ℕ} (hp : w.length = 2 * p + 1) :
    ((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) ≤ p := by
  rw [ceilDiv_le_iff_le_mul (gjParamDelta_pos h2k hne), Nat.mul_comm]
  have h := card_inter_le_of_odd_walk hik h2k hne w hp
  omega

end WalkBounds

/-! ### 3. Distance When `i < (A.1 ∩ B.1).card` -/

section LtInter

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

private lemma min_ceilDiv_le_edist (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) (A B : {s : Finset V // s.card = k}) :
    ((min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
      (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1) : ℕ) : ℕ∞) ≤
      (generalizedJohnsonGraph V k i).edist A B := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  refine Nat.cast_le.mpr ?_
  have hpar : w.length = 2 * (w.length / 2) ∨ w.length = 2 * (w.length / 2) + 1 := by omega
  rcases hpar with hp | hp
  · have hle := ceilDiv_le_of_walk_length_eq_two_mul hik h2k hne w hp
    exact (min_le_left _ _).trans (by omega)
  · have hle := ceilDiv_le_of_walk_length_eq_two_mul_add_one hik h2k hne w hp
    exact (min_le_right _ _).trans (by omega)

private lemma exists_edist_le_two_inter_add_delta (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) {A B : {s : Finset V // s.card = k}}
    (hΔ : Fintype.card V - 2 * k + 2 * i ≤ k - (A.1 ∩ B.1).card) :
    ∃ X₂ : {s : Finset V // s.card = k},
      (generalizedJohnsonGraph V k i).edist A X₂ ≤ 2 ∧
      (X₂.1 ∩ B.1).card = (A.1 ∩ B.1).card + (Fintype.card V - 2 * k + 2 * i) := by
  set Δ := Fintype.card V - 2 * k + 2 * i
  set x := (A.1 ∩ B.1).card
  have hx_le_k : x ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  have hp_le : k - x - Δ ≤ (A.1 \ B.1).card := by
    rw [card_sdiff_eq_sub_inter, A.2]
    omega
  have hq_le : Δ ≤ (B.1 \ A.1).card := by
    rw [card_sdiff_eq_sub_inter, B.2, Finset.inter_comm]
    exact hΔ
  obtain ⟨X₂, hX₂card, hAX₂, hBX₂, _⟩ :=
    exists_finset_card_inter_triple A.1 B.1 hp_le hq_le (le_refl x) (Nat.zero_le _)
  have hX₂card_k : X₂.card = k := by omega
  let X₂' : {s : Finset V // s.card = k} := ⟨X₂, hX₂card_k⟩
  have hAX₂_bound :
      max ((k : ℤ) - ↑Δ) (2 * (i : ℤ) - k) ≤ ((A.1 ∩ X₂'.1).card : ℤ) := by
    apply max_le <;> change _ ≤ ((A.1 ∩ X₂).card : ℤ) <;> omega
  refine ⟨X₂', edist_generalizedJohnsonGraph_le_two_of_le hik h2k hne hAX₂_bound, ?_⟩
  change (X₂ ∩ B.1).card = x + Δ
  rw [Finset.inter_comm]
  omega

private lemma edist_le_two_mul_ceilDiv (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) {A B : {s : Finset V // s.card = k}}
    (hlt : i < (A.1 ∩ B.1).card) :
    (generalizedJohnsonGraph V k i).edist A B ≤
      ((2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) : ℕ) : ℕ∞) := by
  suffices hmain : ∀ n : ℕ, ∀ U : {s : Finset V // s.card = k},
      k - (U.1 ∩ B.1).card = n → i < (U.1 ∩ B.1).card →
      (generalizedJohnsonGraph V k i).edist U B ≤
        ((2 * ((k - (U.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) : ℕ) : ℕ∞) from
    hmain (k - (A.1 ∩ B.1).card) A rfl hlt
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih U hn hUlt
  set Δ := Fintype.card V - 2 * k + 2 * i
  have hΔ_pos : 0 < Δ := gjParamDelta_pos h2k hne
  have hUx_le : (U.1 ∩ B.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq U.2
  by_cases hn0 : n = 0
  · have heq : U = B := eq_of_card_inter_eq (by omega)
    subst heq
    simp
  · by_cases hleΔ : n ≤ Δ
    · have hUge : (k : ℤ) - ↑Δ ≤ ((U.1 ∩ B.1).card : ℤ) := by omega
      have h2i : 2 * (i : ℤ) - k ≤ ((U.1 ∩ B.1).card : ℤ) := by omega
      have hle2 : (generalizedJohnsonGraph V k i).edist U B ≤ 2 :=
        edist_generalizedJohnsonGraph_le_two_of_le hik h2k hne (max_le hUge h2i)
      have h1le : 1 ≤ (k - (U.1 ∩ B.1).card) ⌈/⌉ Δ := one_le_ceilDiv (by omega) hΔ_pos
      exact hle2.trans (by exact_mod_cast (show 2 ≤ 2 * ((k - (U.1 ∩ B.1).card) ⌈/⌉ Δ) by omega))
    · have hΔ_le : Δ ≤ k - (U.1 ∩ B.1).card := by omega
      obtain ⟨X₂, hUX₂, hX₂B⟩ := exists_edist_le_two_inter_add_delta hik h2k hne hΔ_le
      have hX₂lt : i < (X₂.1 ∩ B.1).card := by omega
      have hm_lt : k - (X₂.1 ∩ B.1).card < n := by omega
      have hIH := ih (k - (X₂.1 ∩ B.1).card) hm_lt X₂ rfl hX₂lt
      have hstep : (k - (X₂.1 ∩ B.1).card) ⌈/⌉ Δ + 1 = (k - (U.1 ∩ B.1).card) ⌈/⌉ Δ := by
        have heq : k - (X₂.1 ∩ B.1).card = (k - (U.1 ∩ B.1).card) - Δ := by omega
        rw [heq]
        exact ceilDiv_sub_add_one hΔ_pos hΔ_le
      have htri : (generalizedJohnsonGraph V k i).edist U B ≤
          (generalizedJohnsonGraph V k i).edist U X₂ + (generalizedJohnsonGraph V k i).edist X₂ B :=
        SimpleGraph.edist_triangle
      calc (generalizedJohnsonGraph V k i).edist U B
        _ ≤ ((2 : ℕ) : ℕ∞) + ((2 * ((k - (X₂.1 ∩ B.1).card) ⌈/⌉ Δ) : ℕ) : ℕ∞) :=
            htri.trans (add_le_add hUX₂ hIH)
        _ = ((2 * ((k - (X₂.1 ∩ B.1).card) ⌈/⌉ Δ + 1) : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]
            congr 1
            omega
        _ = ((2 * ((k - (U.1 ∩ B.1).card) ⌈/⌉ Δ) : ℕ) : ℕ∞) := by rw [hstep]

private lemma edist_le_two_mul_ceilDiv_add_one (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) {A B : {s : Finset V // s.card = k}}
    (hlt : i < (A.1 ∩ B.1).card) :
    (generalizedJohnsonGraph V k i).edist A B ≤
      ((2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1 : ℕ) : ℕ∞) := by
  set x := (A.1 ∩ B.1).card
  have hx_eq : x = (A.1 ∩ B.1).card := rfl
  have hx_le_k : x ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  by_cases hxk : x = k
  · have heq : A = B := eq_of_card_inter_eq hxk
    subst heq
    simp
  · have hvenn := card_union_add_card_compl A.1 B.1
    rw [A.2, B.2, ← hx_eq] at hvenn
    have hq_le : k - x ≤ (B.1 \ A.1).card := by
      rw [card_sdiff_eq_sub_inter, B.2, Finset.inter_comm]
    have ht_le : x - i ≤ (A.1 ∪ B.1)ᶜ.card := by omega
    obtain ⟨A', hA'card, hAA', hBA', _⟩ :=
      exists_finset_card_inter_triple A.1 B.1 (Nat.zero_le _) hq_le (le_of_lt hlt) ht_le
    have hA'card_k : A'.card = k := by omega
    let A'' : {s : Finset V // s.card = k} := ⟨A', hA'card_k⟩
    have hAA'' : (generalizedJohnsonGraph V k i).Adj A A'' :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i) A A'').mpr
        (by change (A.1 ∩ A').card = i; omega)
    have hA''B_card : (A''.1 ∩ B.1).card = k - (x - i) := by
      change (A' ∩ B.1).card = k - (x - i)
      rw [Finset.inter_comm]
      omega
    have hA''lt : i < (A''.1 ∩ B.1).card := by omega
    have hle_even := edist_le_two_mul_ceilDiv hik h2k hne hA''lt
    have hsub : k - (A''.1 ∩ B.1).card = x - i := by omega
    rw [hsub] at hle_even
    have he1 : (generalizedJohnsonGraph V k i).edist A A'' = 1 :=
      edist_eq_one_iff_adj.mpr hAA''
    have htri : (generalizedJohnsonGraph V k i).edist A B ≤
        (generalizedJohnsonGraph V k i).edist A A'' + (generalizedJohnsonGraph V k i).edist A'' B :=
      SimpleGraph.edist_triangle
    calc (generalizedJohnsonGraph V k i).edist A B
      _ ≤ 1 + ((2 * ((x - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) : ℕ) : ℕ∞) := by
          rw [← he1]
          exact htri.trans (add_le_add le_rfl hle_even)
      _ = ((2 * ((x - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1 : ℕ) : ℕ∞) := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm]

/-- Extended distance between two vertices `A` and `B` of `generalizedJohnsonGraph V k i` when
`i < (A.1 ∩ B.1).card`, under `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem edist_generalizedJohnsonGraph_of_lt_inter (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    {A B : {s : Finset V // s.card = k}} (h : i < (A.1 ∩ B.1).card) :
    (generalizedJohnsonGraph V k i).edist A B =
      ((min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
        (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1) : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (min_ceilDiv_le_edist hik h2k hne A B)
  rcases le_total (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
      (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1) with hle | hle
  · rw [min_eq_left hle]
    exact edist_le_two_mul_ceilDiv hik h2k hne h
  · rw [min_eq_right hle]
    exact edist_le_two_mul_ceilDiv_add_one hik h2k hne h

/-- Graph distance between two vertices `A` and `B` of `generalizedJohnsonGraph V k i` when
`i < (A.1 ∩ B.1).card`, under `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem dist_generalizedJohnsonGraph_of_lt_inter (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    {A B : {s : Finset V // s.card = k}} (h : i < (A.1 ∩ B.1).card) :
    (generalizedJohnsonGraph V k i).dist A B =
      min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
        (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1) := by
  rw [dist, edist_generalizedJohnsonGraph_of_lt_inter hik h2k hne h, ENat.toNat_natCast]

end LtInter

/-! ### 4. General Distance Formula and Connectedness -/

section DistanceTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

/-- General extended-distance formula for `generalizedJohnsonGraph V k i` under `i < k`,
`2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem edist_generalizedJohnsonGraph (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (A B : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraph V k i).edist A B =
      if ((A.1 ∩ B.1).card : ℤ) < min (i : ℤ) ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) then 3
      else if (A.1 ∩ B.1).card < i then (((k - (A.1 ∩ B.1).card) ⌈/⌉ (k - i) : ℕ) : ℕ∞)
      else ((min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
        (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1) : ℕ) : ℕ∞) := by
  by_cases h1 : ((A.1 ∩ B.1).card : ℤ) < min (i : ℤ) ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i))
  · rw [ite_eq_left h1]
    have hlt : (A.1 ∩ B.1).card < i := by
      have := (lt_min_iff.mp h1).1
      omega
    have hltΔ : ((A.1 ∩ B.1).card : ℤ) < (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) :=
      (lt_min_iff.mp h1).2
    rw [edist_generalizedJohnsonGraph_of_inter_lt hik h2k hne hlt, ite_eq_left hltΔ]
  · rw [ite_eq_right h1]
    by_cases h2 : (A.1 ∩ B.1).card < i
    · rw [ite_eq_left h2]
      have hnot : ¬ ((A.1 ∩ B.1).card : ℤ) < (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) := by
        omega
      rw [edist_generalizedJohnsonGraph_of_inter_lt hik h2k hne h2, ite_eq_right hnot]
    · rw [ite_eq_right h2]
      rcases eq_or_lt_of_le (not_lt.mp h2) with heq | hlt
      · have hadj : (generalizedJohnsonGraph V k i).Adj A B :=
          (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i) A B).mpr heq.symm
        have he1 : (generalizedJohnsonGraph V k i).edist A B = 1 :=
          edist_eq_one_iff_adj.mpr hadj
        have h1le : 1 ≤ (k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) :=
          one_le_ceilDiv (by omega) (gjParamDelta_pos h2k hne)
        have hzero : ((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) = 0 := by
          have : (A.1 ∩ B.1).card - i = 0 := by omega
          rw [this, zero_ceilDiv]
        have hmin : min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
            (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1) = 1 := by
          rw [hzero]
          omega
        rw [he1, hmin, Nat.cast_one]
      · exact edist_generalizedJohnsonGraph_of_lt_inter hik h2k hne hlt

/-- General graph distance formula for `generalizedJohnsonGraph V k i` under `i < k`,
`2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem dist_generalizedJohnsonGraph (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (A B : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraph V k i).dist A B =
      if ((A.1 ∩ B.1).card : ℤ) < min (i : ℤ) ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) then 3
      else if (A.1 ∩ B.1).card < i then (k - (A.1 ∩ B.1).card) ⌈/⌉ (k - i)
      else min (2 * ((k - (A.1 ∩ B.1).card) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
        (2 * (((A.1 ∩ B.1).card - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1) := by
  rw [dist, edist_generalizedJohnsonGraph hik h2k hne A B]
  split_ifs <;> simp

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
generalized Johnson graph `generalizedJohnsonGraph V k i` is connected. -/
theorem connected_generalizedJohnsonGraph (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).Connected :=
  { preconnected := fun A B ↦ edist_ne_top_iff_reachable.mp (by
      rw [edist_generalizedJohnsonGraph hik h2k hne A B]
      split_ifs <;> simp)
    nonempty := gjVertices_nonempty h2k }

end DistanceTheorem

end Papers.arxiv_2304_02864
