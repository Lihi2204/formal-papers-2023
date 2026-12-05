module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16665.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartiteness Card-Overlap Structure (`arXiv:2311.16665`, Section 6, Part 1)

This module formalizes the threshold equivalences, small-cycle visibility observations, degree-2
card lower bound, and equal edge-count lemma
from Section 6 of Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete Decks"*,
`arXiv:2311.16665` (*Journal of Graph Theory*, 2025), under standard Lean axioms.

## Source correspondence (`main.tex`)

* Lines 560–576 (`\label{small cycles}` & odd cycles):
  `five_mul_add_twelve_le_six_mul_iff`, `rat_five_div_six_add_two_le_iff`,
  `exists_isCycle_length_iff_of_lt_commonCards`, `exists_isCycle_length_iff_of_small`,
  `commonCards_le_odd_isCycle_length`, `even_of_isCycle_length_lt_commonCards`,
  `commonCards_le_oddGirth`, `mem_support_odd_isCycle_of_commonCard`.
* Lines 578–586: `two_mul_add_twelve_le_three_mul_deg_two_cards`.
* Lines 590–594: `card_edgeFinset_eq_of_bipartite_commonCards`.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Threshold Equivalences and Small-Cycle Observations (`main.tex:560-576`) -/

/-- Integer equivalence for the card-count bound `5n / 6 + 2 ≤ k`. -/
theorem five_mul_add_twelve_le_six_mul_iff (n k : ℕ) :
    5 * n + 12 ≤ 6 * k ↔ (5 * n + 5) / 6 + 2 ≤ k := by
  omega

/-- Exact rational equivalence for the card-count bound `(5 : ℚ) * n / 6 + 2 ≤ k`. -/
theorem rat_five_div_six_add_two_le_iff (n k : ℕ) :
    (5 : ℚ) * (n : ℚ) / 6 + 2 ≤ (k : ℚ) ↔ 5 * n + 12 ≤ 6 * k := by
  constructor <;> intro h
  · exact_mod_cast (by linarith : (5 : ℚ) * n + 12 ≤ 6 * k)
  · have h6 : (5 : ℚ) * n + 12 ≤ 6 * k := by exact_mod_cast h
    linarith

lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private lemma list_tail_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

lemma isCycle_map_iff_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u : V} {c : G.Walk u u} :
    (c.map f).IsCycle ↔ c.IsCycle := by
  rw [Walk.isCycle_def, Walk.isCycle_def, Walk.isTrail_def, Walk.isTrail_def, Walk.edges_map,
    List.nodup_map_iff (Sym2.map.injective hf), Walk.support_map, list_tail_map,
    List.nodup_map_iff hf]
  have hne : c.map f ≠ .nil ↔ c ≠ .nil := by cases c <;> simp
  rw [hne]

lemma liftWalkDeleteVertex_isCycle {V : Type*} {G : SimpleGraph V} {w u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hu : u ≠ w) (hp : w ∉ c.support) :
    (liftWalkDeleteVertex c hu hu hp).IsCycle := by
  let valHom : G.deleteVertex w →g G := ⟨Subtype.val, id⟩
  rw [← isCycle_map_iff_of_injective valHom Subtype.val_injective]
  have heq : (liftWalkDeleteVertex c hu hu hp).map valHom = c := by
    apply Walk.ext_support
    rw [Walk.support_map]
    exact liftWalkDeleteVertex_support_map c hu hu hp
  rwa [heq]

private lemma exists_isCycle_of_not_mem_support {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {v : V} {w : W} (e : G.deleteVertex v ≃g H.deleteVertex w)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hv : v ∉ c.support) :
    ∃ (w' : W) (c' : H.Walk w' w'), c'.IsCycle ∧ c'.length = c.length := by
  have hu : u ≠ v := fun h ↦ hv (h ▸ c.start_mem_support)
  let emb : G.deleteVertex v ↪g H := e.toEmbedding.trans (deleteVertexEmbedding H w)
  refine ⟨emb ⟨u, hu⟩, (liftWalkDeleteVertex c hu hu hv).map emb.toHom,
    (isCycle_map_iff_of_injective emb.toHom emb.injective).mpr
      (liftWalkDeleteVertex_isCycle hc hu hv), ?_⟩
  rw [Walk.length_map, liftWalkDeleteVertex_length]

private lemma exists_isCycle_length_of_lt_commonCards {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (hGH : G.HasCommonCards H k) (hm : m < k) :
    (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m) →
      (∃ (w : W) (c : H.Walk w w), c.IsCycle ∧ c.length = m) := by
  classical
  rintro ⟨u, c, hc, rfl⟩
  rw [hasCommonCards_iff] at hGH
  obtain ⟨S, T, φ, hScard, hiso⟩ := hGH
  have hcard_lt : c.support.toFinset.card < S.card := by
    rw [support_toFinset_card_of_isCycle hc, hScard]; exact hm
  have hne : (S \ c.support.toFinset).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter S c.support.toFinset
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := c.support.toFinset))
    omega
  obtain ⟨v, hv⟩ := hne
  rw [Finset.mem_sdiff, List.mem_toFinset] at hv
  obtain ⟨e⟩ := hiso ⟨v, hv.1⟩
  exact exists_isCycle_of_not_mem_support e hc hv.2

/-- If `G` and `H` share at least `k` common cards, then for every `m < k`, `G` contains a cycle of
length `m` if and only if `H` contains a cycle of length `m`. -/
theorem exists_isCycle_length_iff_of_lt_commonCards {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (hGH : G.HasCommonCards H k) (hm : m < k) :
    (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m) ↔
      (∃ (w : W) (c : H.Walk w w), c.IsCycle ∧ c.length = m) :=
  ⟨exists_isCycle_length_of_lt_commonCards hGH hm,
    exists_isCycle_length_of_lt_commonCards hGH.symm hm⟩

/-- Under `5 * n + 12 ≤ 6 * k`, every cycle length `m` with `6 * m ≤ 5 * n + 6` occurs in `G` if
and only if it occurs in `H`. -/
theorem exists_isCycle_length_iff_of_small {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {n k m : ℕ}
    (hk : 5 * n + 12 ≤ 6 * k) (hm : 6 * m ≤ 5 * n + 6) (hGH : G.HasCommonCards H k) :
    (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m) ↔
      (∃ (w : W) (c : H.Walk w w), c.IsCycle ∧ c.length = m) :=
  exists_isCycle_length_iff_of_lt_commonCards hGH (by omega)

/-- If `G` is bipartite and shares `k` common cards with `H`, then every odd cycle of `H` has
length at least `k`. -/
theorem commonCards_le_odd_isCycle_length {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.IsBipartite) (hGH : G.HasCommonCards H k)
    {w : W} {c : H.Walk w w} (hc : c.IsCycle) (hodd : Odd c.length) :
    k ≤ c.length := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, cG, hcG, hlen⟩ :=
    (exists_isCycle_length_iff_of_lt_commonCards hGH hlt).mpr ⟨w, c, hc, rfl⟩
  exact isBipartite_iff_not_exists_odd_isCycle.mp hG ⟨u, cG, hcG, hlen.symm ▸ hodd⟩

/-- If `G` is bipartite and shares `k` common cards with `H`, then every cycle in `H` of length
strictly less than `k` has even length. -/
theorem even_of_isCycle_length_lt_commonCards {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.IsBipartite) (hGH : G.HasCommonCards H k)
    {w : W} {c : H.Walk w w} (hc : c.IsCycle) (hlt : c.length < k) :
    Even c.length := by
  rw [← Nat.not_odd_iff_even]
  exact fun hodd ↦ Nat.not_le_of_lt hlt (commonCards_le_odd_isCycle_length hG hGH hc hodd)

/-- If `G` is bipartite, `H` is not bipartite, and `G` and `H` share `k` common cards, then
`k ≤ H.oddGirth`. -/
theorem commonCards_le_oddGirth {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hGH : G.HasCommonCards H k) :
    k ≤ H.oddGirth := by
  obtain ⟨w, c, hc, hodd, hlen⟩ := H.exists_oddGirth_eq_length hH
  exact hlen ▸ commonCards_le_odd_isCycle_length hG hGH hc hodd

/-- If `G` is bipartite and `G.deleteVertex v ≃g H.deleteVertex w`, then `w` lies on every odd
cycle of `H`. -/
theorem mem_support_odd_isCycle_of_commonCard {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsBipartite)
    {v : V} {w : W} (hiso : Nonempty (G.deleteVertex v ≃g H.deleteVertex w))
    {u : W} {c : H.Walk u u} (hc : c.IsCycle) (hodd : Odd c.length) :
    w ∈ c.support := by
  by_contra hw
  obtain ⟨e⟩ := hiso
  obtain ⟨v', cG, hcG, hlen⟩ := exists_isCycle_of_not_mem_support e.symm hc hw
  exact isBipartite_iff_not_exists_odd_isCycle.mp hG ⟨v', cG, hcG, hlen.symm ▸ hodd⟩

/-! ### 2. Cycle Indexing and Many Degree-2 Cards in `H` (`\label{lotsdeg2}`, `main.tex:578-586`) -/

/-- Cyclic distance along a cycle of length `M` indexed by `Fin M`. -/
def finCycDist {M : ℕ} (i j : Fin M) : ℕ :=
  if i.1 ≤ j.1 then min (j.1 - i.1) (i.1 + M - j.1)
  else min (i.1 - j.1) (j.1 + M - i.1)

theorem finCycDist_def {M : ℕ} (i j : Fin M) :
    finCycDist i j =
      if i.1 ≤ j.1 then min (j.1 - i.1) (i.1 + M - j.1)
      else min (i.1 - j.1) (j.1 + M - i.1) := by
  rfl

@[simp]
theorem finCycDist_self {M : ℕ} (i : Fin M) : finCycDist i i = 0 := by
  simp [finCycDist_def]

theorem finCycDist_comm {M : ℕ} (i j : Fin M) : finCycDist i j = finCycDist j i := by
  rw [finCycDist_def, finCycDist_def]; split_ifs <;> omega

theorem two_mul_finCycDist_le {M : ℕ} (i j : Fin M) : 2 * finCycDist i j ≤ M := by
  rw [finCycDist_def]; have := i.2; have := j.2; split_ifs <;> omega

theorem finCycDist_eq_zero_iff {M : ℕ} {i j : Fin M} : finCycDist i j = 0 ↔ i = j := by
  rw [finCycDist_def]; have := i.2; have := j.2
  exact ⟨fun h ↦ Fin.ext (by split_ifs at h <;> omega), fun h ↦ by subst h; simp⟩

theorem finCycDist_triangle {M : ℕ} (i j k : Fin M) :
    finCycDist i k ≤ finCycDist i j + finCycDist j k := by
  rw [finCycDist_def, finCycDist_def, finCycDist_def]
  have := i.2; have := j.2; have := k.2; split_ifs <;> omega

private def finShift {M : ℕ} (i₀ t : Fin M) : Fin M :=
  ⟨(t.1 + M - i₀.1) % M, Nat.mod_lt _ (by have := i₀.2; omega)⟩

private lemma finShift_val {M : ℕ} (i₀ x : Fin M) :
    (finShift i₀ x).1 = if i₀.1 ≤ x.1 then x.1 - i₀.1 else x.1 + M - i₀.1 := by
  have := i₀.2; have := x.2; dsimp [finShift]; split_ifs with h
  · rw [show x.1 + M - i₀.1 = (x.1 - i₀.1) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma finShift_bijective {M : ℕ} (i₀ : Fin M) : Function.Bijective (finShift i₀) := by
  refine Finite.injective_iff_bijective.mp fun a b hab ↦ Fin.ext ?_
  have h := congrArg Fin.val hab; rw [finShift_val, finShift_val] at h
  have := a.2; have := b.2; have := i₀.2; split_ifs at h <;> omega

private lemma finCycDist_finShift {M : ℕ} (i₀ a b : Fin M) :
    finCycDist (finShift i₀ a) (finShift i₀ b) = finCycDist a b := by
  have := a.2; have := b.2; have := i₀.2
  rw [finCycDist_def, finCycDist_def, finShift_val, finShift_val]; split_ifs <;> omega

/-- The `i`-th vertex along a cycle walk `c`. -/
abbrev cycVert {V : Type*} {G : SimpleGraph V} {u₀ : V}
    (c : G.Walk u₀ u₀) (i : Fin c.length) : V := c.getVert i.1

lemma cycVert_injective {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) : Function.Injective (cycVert c) := by
  intro i j hij; have hi := i.2; have hj := j.2
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · exact Fin.ext (by omega)
  · exfalso
    have := hc.getVert_injOn (show c.length ∈ {x | 1 ≤ x ∧ x ≤ c.length} by simp; omega)
      (show j.1 ∈ {x | 1 ≤ x ∧ x ≤ c.length} by simp; omega)
      ((Walk.getVert_length c).trans ((Walk.getVert_zero c).symm.trans (hi0 ▸ hij)))
    omega
  · exfalso
    have := hc.getVert_injOn (show i.1 ∈ {x | 1 ≤ x ∧ x ≤ c.length} by simp; omega)
      (show c.length ∈ {x | 1 ≤ x ∧ x ≤ c.length} by simp; omega)
      (hij.trans ((hj0 ▸ Walk.getVert_zero c).trans (Walk.getVert_length c).symm))
    omega
  · exact Fin.ext (hc.getVert_injOn (show i.1 ∈ {x | 1 ≤ x ∧ x ≤ c.length} by simp; omega)
      (show j.1 ∈ {x | 1 ≤ x ∧ x ≤ c.length} by simp; omega) hij)

lemma cycVert_mem_support {V : Type*} {G : SimpleGraph V} {u₀ : V}
    (c : G.Walk u₀ u₀) (i : Fin c.length) : cycVert c i ∈ c.support := c.getVert_mem_support i.1

lemma exists_cycVert_of_mem_support {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    ∃ i : Fin c.length, cycVert c i = x := by
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  by_cases hkl : k < c.length
  · exact ⟨⟨k, hkl⟩, rfl⟩
  · have hkeq : k = c.length := by omega
    have := hc.three_le_length
    exact ⟨⟨0, by omega⟩, (Walk.getVert_zero c).trans (hkeq ▸ (Walk.getVert_length c).symm)⟩

/-- Forward subwalk along a cycle `c` from index `i` to index `j` (`i.1 ≤ j.1`). -/
def cycArcFwd {V : Type*} {G : SimpleGraph V} {u₀ : V}
    (c : G.Walk u₀ u₀) {i j : Fin c.length} (hij : i.1 ≤ j.1) :
    G.Walk (cycVert c i) (cycVert c j) :=
  ((c.take j.1).drop i.1).copy (by rw [Walk.take_getVert, Nat.min_eq_right hij]) rfl

lemma cycArcFwd_length {V : Type*} {G : SimpleGraph V} {u₀ : V}
    (c : G.Walk u₀ u₀) {i j : Fin c.length} (hij : i.1 ≤ j.1) :
    (cycArcFwd c hij).length = j.1 - i.1 := by
  simp only [cycArcFwd, Walk.length_copy, Walk.drop_length, Walk.take_length]; have := j.2; omega

lemma cycArcFwd_isPath {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) {i j : Fin c.length} (hij : i.1 ≤ j.1) :
    (cycArcFwd c hij).IsPath := by
  rw [cycArcFwd, Walk.isPath_copy]; exact (hc.isPath_take j.2).drop i.1

lemma mem_cycArcFwd_support_iff {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) {i j : Fin c.length} (hij : i.1 ≤ j.1) (t : Fin c.length) :
    cycVert c t ∈ (cycArcFwd c hij).support ↔ i.1 ≤ t.1 ∧ t.1 ≤ j.1 := by
  have hj := j.2; have ht := t.2
  have hget : ∀ (m : ℕ) (_hm : m ≤ j.1 - i.1),
      (cycArcFwd c hij).getVert m = cycVert c ⟨i.1 + m, by omega⟩ := fun m _hm ↦ by
    rw [cycArcFwd, Walk.getVert_copy, Walk.drop_getVert, Walk.take_getVert,
      Nat.min_eq_right (by omega)]
  refine ⟨fun hmem ↦ ?_, fun ⟨hit, htj⟩ ↦ ?_⟩
  · obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    rw [cycArcFwd_length] at hm_le; rw [hget m hm_le] at hm_eq
    have : i.1 + m = t.1 := congrArg Fin.val (cycVert_injective hc hm_eq); omega
  · have h := (cycArcFwd c hij).getVert_mem_support (t.1 - i.1)
    rw [hget (t.1 - i.1) (by omega)] at h
    rwa [show (⟨i.1 + (t.1 - i.1), by omega⟩ : Fin c.length) = t from
      Fin.ext (by change i.1 + (t.1 - i.1) = t.1; omega)] at h

/-- Wrap-around subwalk along a cycle `c` from index `j` to index `i` (`i.1 < j.1`). -/
def cycArcWrap {V : Type*} {G : SimpleGraph V} {u₀ : V}
    (c : G.Walk u₀ u₀) {i j : Fin c.length} (_hij : i.1 < j.1) :
    G.Walk (cycVert c j) (cycVert c i) := (c.drop j.1).append (c.take i.1)

lemma cycArcWrap_length {V : Type*} {G : SimpleGraph V} {u₀ : V}
    (c : G.Walk u₀ u₀) {i j : Fin c.length} (hij : i.1 < j.1) :
    (cycArcWrap c hij).length = i.1 + c.length - j.1 := by
  simp only [cycArcWrap, Walk.length_append, Walk.drop_length, Walk.take_length]
  have := i.2; have := j.2; omega

lemma cycArcWrap_isPath {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) {i j : Fin c.length} (hij : i.1 < j.1) :
    (cycArcWrap c hij).IsPath := by
  rw [cycArcWrap, Walk.isPath_append]; have hi := i.2; have hj := j.2
  have hp_take : (c.take i.1).IsPath := hc.isPath_take hi
  refine ⟨hc.isPath_drop (by omega), hp_take.tail, fun x hx₁ hx₂ ↦ ?_⟩
  obtain ⟨m₁, rfl, hm₁⟩ := Walk.mem_support_iff_exists_getVert.mp hx₁
  rw [Walk.drop_length] at hm₁
  obtain ⟨m₂, heq, hm₂⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_of_mem_tail hx₂)
  rw [Walk.take_length, Nat.min_eq_left (Nat.le_of_lt hi)] at hm₂
  rw [Walk.drop_getVert, Walk.take_getVert, Nat.min_eq_right hm₂] at heq
  by_cases hm₂0 : m₂ = 0
  · subst hm₂0; rw [Walk.drop_getVert, ← heq, Walk.getVert_zero] at hx₂
    have hnd := hp_take.support_nodup; rw [walk_support_eq_cons, List.nodup_cons] at hnd
    exact hnd.1 hx₂
  · by_cases hjm : j.1 + m₁ = c.length
    · have hc0 : cycVert c ⟨m₂, by omega⟩ = cycVert c ⟨0, by omega⟩ :=
        heq.trans ((hjm ▸ Walk.getVert_length c).trans (Walk.getVert_zero c).symm)
      have : m₂ = 0 := congrArg Fin.val (cycVert_injective hc hc0); omega
    · have hc_eq : cycVert c ⟨m₂, by omega⟩ = cycVert c ⟨j.1 + m₁, by omega⟩ := heq
      have : m₂ = j.1 + m₁ := congrArg Fin.val (cycVert_injective hc hc_eq); omega

lemma mem_cycArcWrap_support_iff {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) {i j : Fin c.length} (hij : i.1 < j.1) (t : Fin c.length) :
    cycVert c t ∈ (cycArcWrap c hij).support ↔ j.1 ≤ t.1 ∨ t.1 ≤ i.1 := by
  have hi := i.2; have hj := j.2; have ht := t.2
  rw [cycArcWrap, Walk.mem_support_append_iff]
  refine ⟨?_, ?_⟩
  · rintro (h₁ | h₂)
    · obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp h₁
      rw [Walk.drop_length] at hm_le; rw [Walk.drop_getVert] at hm_eq
      by_cases hjm : j.1 + m = c.length
      · have h0 : cycVert c ⟨0, by omega⟩ = cycVert c t :=
          (Walk.getVert_zero c).trans ((hjm ▸ Walk.getVert_length c).symm.trans hm_eq)
        have : 0 = t.1 := congrArg Fin.val (cycVert_injective hc h0); omega
      · have h0 : cycVert c ⟨j.1 + m, by omega⟩ = cycVert c t := hm_eq
        have : j.1 + m = t.1 := congrArg Fin.val (cycVert_injective hc h0); omega
    · obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp h₂
      rw [Walk.take_length, Nat.min_eq_left (Nat.le_of_lt hi)] at hm_le
      rw [Walk.take_getVert, Nat.min_eq_right hm_le] at hm_eq
      have h0 : cycVert c ⟨m, by omega⟩ = cycVert c t := hm_eq
      have : m = t.1 := congrArg Fin.val (cycVert_injective hc h0); omega
  · rintro (hjt | hti)
    · left; have hmem := (c.drop j.1).getVert_mem_support (t.1 - j.1)
      rwa [Walk.drop_getVert, show j.1 + (t.1 - j.1) = t.1 by omega] at hmem
    · right; have hmem := (c.take i.1).getVert_mem_support t.1
      rwa [Walk.take_getVert, Nat.min_eq_right hti] at hmem

private lemma isCycle_cons_of_isPath_ge_two {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hlen : 2 ≤ p.length) (hadj : G.Adj b a) :
    (Walk.cons hadj p).IsCycle := by
  rw [Walk.cons_isCycle_iff]; refine ⟨hp, ?_⟩
  rw [Sym2.eq_swap, hp.mk_start_mem_edges_iff]; rintro ⟨heq, -⟩
  have := hp.getVert_injOn (show (1 : ℕ) ∈ {x | x ≤ p.length} by simp; omega)
    (show p.length ∈ {x | x ≤ p.length} by simp) (heq.symm.trans (Walk.getVert_length p).symm)
  omega

lemma isCycle_cons_concat {U : Type*} {X : SimpleGraph U} {x a b : U}
    {p : X.Walk a b} (hp : p.IsPath) (hab : a ≠ b) (hxp : x ∉ p.support)
    (hxa : X.Adj x a) (hxb : X.Adj x b) :
    (Walk.cons hxa (p.concat hxb.symm)).IsCycle := by
  refine (Walk.cons_isCycle_iff _ hxa).mpr ⟨hp.concat hxp hxb.symm, ?_⟩
  simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
  rintro (he | he)
  · exact hxp (Walk.fst_mem_support_of_mem_edges p he)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · exact X.loopless.irrefl _ hxa
    · exact hab h2

lemma adj_cycVert_oddGirth_iff {W : Type*} {H : SimpleGraph W}
    {w₀ : W} {L_cyc : H.Walk w₀ w₀}
    (hL_cyc : L_cyc.IsCycle) (hL_odd : Odd L_cyc.length) (hL_min : H.oddGirth = L_cyc.length)
    (i j : Fin L_cyc.length) :
    H.Adj (cycVert L_cyc i) (cycVert L_cyc j) ↔ finCycDist i j = 1 := by
  have h3 := hL_cyc.three_le_length; refine ⟨fun hadj ↦ ?_, fun hdist ↦ ?_⟩
  · have hij_ne : i ≠ j := fun h ↦ H.loopless.irrefl _ (h ▸ hadj)
    wlog hij_lt : i.1 < j.1 generalizing i j
    · rw [finCycDist_comm]
      exact this j i hadj.symm hij_ne.symm (by have := Fin.val_injective.ne hij_ne; omega)
    have hi := i.2; have hj := j.2
    set p₁ := cycArcFwd L_cyc (Nat.le_of_lt hij_lt); set p₂ := cycArcWrap L_cyc hij_lt
    have hsum : p₁.length + p₂.length = L_cyc.length := by
      rw [cycArcFwd_length, cycArcWrap_length]; omega
    by_contra hne1
    have hp₁_ge2 : 2 ≤ p₁.length := by
      rw [cycArcFwd_length]; rw [finCycDist_def] at hne1; split_ifs at hne1 <;> omega
    have hp₂_ge2 : 2 ≤ p₂.length := by
      rw [cycArcWrap_length]; rw [finCycDist_def] at hne1; split_ifs at hne1 <;> omega
    rcases Nat.even_or_odd p₁.length with heven₁ | hodd₁
    · have hc_new := isCycle_cons_of_isPath_ge_two (p := p₁)
        (cycArcFwd_isPath hL_cyc (Nat.le_of_lt hij_lt)) hp₁_ge2 hadj.symm
      have hmin := hc_new.oddGirth_le_length (by rw [Walk.length_cons]; exact heven₁.add_one)
      rw [hL_min, Walk.length_cons] at hmin; omega
    · have heven₂ : Even p₂.length := by
        obtain ⟨a, ha⟩ := hL_odd; obtain ⟨b, hb⟩ := hodd₁; exact ⟨a - b, by omega⟩
      have hc_new := isCycle_cons_of_isPath_ge_two (p := p₂)
        (cycArcWrap_isPath hL_cyc hij_lt) hp₂_ge2 hadj
      have hmin := hc_new.oddGirth_le_length (by rw [Walk.length_cons]; exact heven₂.add_one)
      rw [hL_min, Walk.length_cons] at hmin; omega
  · wlog hij_le : i.1 ≤ j.1 generalizing i j
    · rw [finCycDist_comm] at hdist; exact (this j i hdist (by omega)).symm
    have hi := i.2; have hj := j.2; rw [finCycDist_def] at hdist
    rcases (by split_ifs at hdist; omega : j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = L_cyc.length - 1)) with
      hj_eq | ⟨hi0, hj_last⟩
    · change H.Adj (L_cyc.getVert i.1) (L_cyc.getVert j.1)
      rw [hj_eq]; exact L_cyc.adj_getVert_succ hi
    · change H.Adj (L_cyc.getVert i.1) (L_cyc.getVert j.1); rw [hi0, Walk.getVert_zero]
      have hadj_last := L_cyc.adj_getVert_succ (i := L_cyc.length - 1) (by omega)
      rw [show L_cyc.length - 1 + 1 = L_cyc.length by omega, Walk.getVert_length, ← hj_last]
        at hadj_last
      exact hadj_last.symm

lemma card_neighborFinset_inter_cycle_eq_two {U : Type*} [Fintype U] [DecidableEq U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {u₀ : U} {c : X.Walk u₀ u₀} (hc : c.IsCycle)
    (hchord : ∀ i j : Fin c.length, X.Adj (cycVert c i) (cycVert c j) ↔ finCycDist i j = 1)
    (i : Fin c.length) :
    (X.neighborFinset (cycVert c i) ∩
      Finset.univ.map ⟨cycVert c, cycVert_injective hc⟩).card = 2 := by
  have h3 := hc.three_le_length; have hi := i.2
  let g : Fin c.length ↪ U := ⟨cycVert c, cycVert_injective hc⟩
  let i_prev : Fin c.length := ⟨(i.1 + c.length - 1) % c.length, Nat.mod_lt _ (by omega)⟩
  let i_next : Fin c.length := ⟨(i.1 + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hip_val : i_prev.1 = if i.1 = 0 then c.length - 1 else i.1 - 1 := by
    dsimp [i_prev]; split_ifs with h
    · rw [h, show 0 + c.length - 1 = c.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show i.1 + c.length - 1 = (i.1 - 1) + c.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hin_val : i_next.1 = if i.1 + 1 = c.length then 0 else i.1 + 1 := by
    dsimp [i_next]; split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hsub_eq : X.neighborFinset (g i) ∩ Finset.univ.map g =
      ({i_prev, i_next} : Finset (Fin c.length)).map g := by
    ext w; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_map, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, j, rfl⟩; have hj := j.2; have hd1 := (hchord i j).mp hadj
      rw [finCycDist_def] at hd1
      have hcases : j.1 = i_prev.1 ∨ j.1 = i_next.1 := by
        rw [hip_val, hin_val]; split_ifs at hd1 ⊢ <;> omega
      exact ⟨j, hcases.imp Fin.ext Fin.ext, rfl⟩
    · rintro ⟨j, rfl | rfl, rfl⟩
      · exact ⟨(hchord i i_prev).mpr (by rw [finCycDist_def, hip_val]; split_ifs <;> omega),
          ⟨i_prev, rfl⟩⟩
      · exact ⟨(hchord i i_next).mpr (by rw [finCycDist_def, hin_val]; split_ifs <;> omega),
          ⟨i_next, rfl⟩⟩
  change (X.neighborFinset (g i) ∩ Finset.univ.map g).card = 2
  rw [hsub_eq, Finset.card_map, Finset.card_pair]; intro heq
  have hval := congrArg Fin.val heq; rw [hip_val, hin_val] at hval; split_ifs at hval <;> omega

private lemma outside_two_neighbors_oddGirth {W : Type*} {H : SimpleGraph W}
    {w₀ : W} {L_cyc : H.Walk w₀ w₀}
    (hL_cyc : L_cyc.IsCycle) (hL_odd : Odd L_cyc.length) (hL_min : H.oddGirth = L_cyc.length)
    {x : W} (hx : x ∉ L_cyc.support) {i j : Fin L_cyc.length} (hij_ne : i ≠ j)
    (hxi : H.Adj x (cycVert L_cyc i)) (hxj : H.Adj x (cycVert L_cyc j)) :
    ∃ m : Fin L_cyc.length, finCycDist i m = 1 ∧ finCycDist m j = 1 ∧
      ∃ (u : W) (c' : H.Walk u u), c'.IsCycle ∧ Odd c'.length ∧ cycVert L_cyc m ∉ c'.support := by
  have h3 := hL_cyc.three_le_length
  wlog hij_lt : i.1 < j.1 generalizing i j
  · obtain ⟨m, hm1, hm2, u, c', hc', hodd', hnm⟩ :=
      this hij_ne.symm hxj hxi (by have := Fin.val_injective.ne hij_ne; omega)
    exact ⟨m, by rw [finCycDist_comm]; exact hm2, by rw [finCycDist_comm]; exact hm1,
      u, c', hc', hodd', hnm⟩
  have hi := i.2; have hj := j.2
  set p₁ := cycArcFwd L_cyc (Nat.le_of_lt hij_lt); set p₂ := cycArcWrap L_cyc hij_lt
  have hp₁ := cycArcFwd_isPath hL_cyc (Nat.le_of_lt hij_lt)
  have hp₂ := cycArcWrap_isPath hL_cyc hij_lt
  have hsum : p₁.length + p₂.length = L_cyc.length := by
    rw [cycArcFwd_length, cycArcWrap_length]; omega
  have hx_not_p₁ : x ∉ p₁.support := fun hmem ↦ by
    obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    rw [cycArcFwd_length] at hr
    have hget : p₁.getVert r = L_cyc.getVert (i.1 + r) := by
      simp only [p₁, cycArcFwd, Walk.getVert_copy, Walk.drop_getVert, Walk.take_getVert]
      exact congrArg _ (Nat.min_eq_right (by omega))
    exact hx (hget ▸ L_cyc.getVert_mem_support _)
  have hx_not_p₂ : x ∉ p₂.support := fun hmem ↦ by
    change x ∈ ((L_cyc.drop j.1).append (L_cyc.take i.1)).support at hmem
    rw [Walk.mem_support_append_iff] at hmem
    exact hmem.elim (fun hz ↦ hx ((Walk.isSubwalk_drop L_cyc j.1).support_subset hz))
      (fun hz ↦ hx ((Walk.isSubwalk_take L_cyc i.1).support_subset hz))
  have hij_val_ne : cycVert L_cyc i ≠ cycVert L_cyc j := (cycVert_injective hL_cyc).ne hij_ne
  rcases Nat.even_or_odd p₁.length with heven₁ | hodd₁
  · have hodd₂ : Odd p₂.length := by
      obtain ⟨a, ha⟩ := hL_odd; obtain ⟨b, hb⟩ := heven₁; exact ⟨a - b, by omega⟩
    let c' := Walk.cons hxj (p₂.concat hxi.symm)
    have hc' := isCycle_cons_concat hp₂ hij_val_ne.symm hx_not_p₂ hxj hxi
    have hlen' : c'.length = p₂.length + 2 := by simp [c']
    have hodd_c' : Odd c'.length := hlen' ▸ hodd₂.add_even even_two
    have hmin := hc'.oddGirth_le_length hodd_c'; rw [hL_min, hlen'] at hmin
    have hp₁_pos : 1 ≤ p₁.length := by rw [cycArcFwd_length]; omega
    have hp₁_eq2 : p₁.length = 2 := by obtain ⟨b, hb⟩ := heven₁; omega
    rw [cycArcFwd_length] at hp₁_eq2
    let m : Fin L_cyc.length := ⟨i.1 + 1, by omega⟩
    refine ⟨m, by rw [finCycDist_def]; dsimp [m]; split_ifs <;> omega,
      by rw [finCycDist_def]; dsimp [m]; split_ifs <;> omega, x, c', hc', hodd_c', fun hmem ↦ ?_⟩
    simp only [c', Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.mem_nil_iff, or_false] at hmem
    rcases hmem with hmx | (hmp₂ | hmx)
    · exact hx (hmx ▸ cycVert_mem_support L_cyc m)
    · rw [mem_cycArcWrap_support_iff hL_cyc hij_lt m] at hmp₂; dsimp [m] at hmp₂; omega
    · exact hx (hmx ▸ cycVert_mem_support L_cyc m)
  · have heven₂ : Even p₂.length := by
      obtain ⟨a, ha⟩ := hL_odd; obtain ⟨b, hb⟩ := hodd₁; exact ⟨a - b, by omega⟩
    let c' := Walk.cons hxi (p₁.concat hxj.symm)
    have hc' := isCycle_cons_concat hp₁ hij_val_ne hx_not_p₁ hxi hxj
    have hlen' : c'.length = p₁.length + 2 := by simp [c']
    have hodd_c' : Odd c'.length := hlen' ▸ hodd₁.add_even even_two
    have hmin := hc'.oddGirth_le_length hodd_c'; rw [hL_min, hlen'] at hmin
    have hp₂_pos : 1 ≤ p₂.length := by rw [cycArcWrap_length]; omega
    have hp₂_eq2 : p₂.length = 2 := by obtain ⟨b, hb⟩ := heven₂; omega
    rw [cycArcWrap_length] at hp₂_eq2
    let m : Fin L_cyc.length := ⟨(j.1 + 1) % L_cyc.length, Nat.mod_lt _ (by omega)⟩
    have hm_val : m.1 = if j.1 + 1 = L_cyc.length then 0 else j.1 + 1 := by
      dsimp [m]; split_ifs with h; · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    refine ⟨m, by rw [finCycDist_def, hm_val]; split_ifs <;> omega,
      by rw [finCycDist_def, hm_val]; split_ifs <;> omega, x, c', hc', hodd_c', fun hmem ↦ ?_⟩
    simp only [c', Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.mem_nil_iff, or_false] at hmem
    rcases hmem with hmx | (hmp₁ | hmx)
    · exact hx (hmx ▸ cycVert_mem_support L_cyc m)
    · rw [mem_cycArcFwd_support_iff hL_cyc (Nat.le_of_lt hij_lt) m, hm_val] at hmp₁
      split_ifs at hmp₁ <;> omega
    · exact hx (hmx ▸ cycVert_mem_support L_cyc m)

private def deleteVertexCongr {U : Type*} (X : SimpleGraph U) {u v : U} (h : u = v) :
    X.deleteVertex u ≃g X.deleteVertex v := h ▸ Iso.refl

lemma commonCard_iso_symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset V} {T : Finset W} (φ : S ≃ T)
    (hiso : ∀ v : S, Nonempty (G.deleteVertex v.1 ≃g H.deleteVertex (φ v).1))
    (w : W) (hw : w ∈ T) :
    Nonempty (G.deleteVertex (φ.symm ⟨w, hw⟩).1 ≃g H.deleteVertex w) := by
  obtain ⟨e⟩ := hiso (φ.symm ⟨w, hw⟩)
  exact ⟨e.trans (deleteVertexCongr H (congrArg Subtype.val (φ.apply_symm_apply ⟨w, hw⟩)))⟩

/-- If `G` (`n` vertices, bipartite) and `H` (`n` vertices, non-bipartite) share a `k`-card common
subdeck `(S, T, φ)` with `5 * n + 12 ≤ 6 * k`, then at least `(2n + 12) / 3` cards in `T`
correspond to vertices of degree `2` in `H` (`2 * n + 12 ≤ 3 * count`). -/
theorem two_mul_add_twelve_le_three_mul_deg_two_cards {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] {n k : ℕ}
    (_hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    {S : Finset V} {T : Finset W} (φ : S ≃ T) (hScard : S.card = k)
    (hiso : ∀ v : S, Nonempty (G.deleteVertex v.1 ≃g H.deleteVertex (φ v).1)) :
    2 * n + 12 ≤ 3 * (T.filter fun w ↦ H.degree w = 2).card := by
  classical
  have hTcard : T.card = k := by
    rw [← hScard]
    exact (Finset.card_bij (fun x hx ↦ (φ ⟨x, hx⟩).1) (fun x hx ↦ (φ ⟨x, hx⟩).2)
      (fun x₁ hx₁ x₂ hx₂ h ↦ congrArg Subtype.val (φ.injective (Subtype.ext h)))
      (fun y hy ↦ ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2,
        congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)⟩)).symm
  have hk_le_n : k ≤ n := hW ▸ hTcard ▸ Finset.card_le_univ T
  obtain ⟨w₀, L_cyc, hL_cyc, hL_odd, hL_min⟩ := H.exists_oddGirth_eq_length hH
  set L := L_cyc.length
  have hGH : G.HasCommonCards H k := (G.hasCommonCards_iff H k).mpr ⟨S, T, φ, hScard, hiso⟩
  have hk_le_L : k ≤ L := hL_min ▸ commonCards_le_oddGirth hG hH hGH
  have hL12 : 12 ≤ L := by omega
  let g : Fin L ↪ W := ⟨cycVert L_cyc, cycVert_injective hL_cyc⟩
  let V_L : Finset W := Finset.univ.map g
  have hVL_card : V_L.card = L := by simp [V_L]
  have hmem_VL : ∀ w : W, w ∈ V_L ↔ w ∈ L_cyc.support := fun w ↦ by
    simp only [V_L, Finset.mem_map, Finset.mem_univ, true_and, g, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨i, rfl⟩; exact cycVert_mem_support L_cyc i,
      exists_cycVert_of_mem_support hL_cyc⟩
  have hiso_symm : ∀ (w : W) (hw : w ∈ T),
      Nonempty (G.deleteVertex (φ.symm ⟨w, hw⟩).1 ≃g H.deleteVertex w) := fun w hw ↦ by
    obtain ⟨e⟩ := hiso (φ.symm ⟨w, hw⟩)
    exact ⟨e.trans (deleteVertexCongr H (congrArg Subtype.val (φ.apply_symm_apply ⟨w, hw⟩)))⟩
  have hT_sub : T ⊆ V_L := fun w hw ↦
    (hmem_VL w).mpr (mem_support_odd_isCycle_of_commonCard hG (hiso_symm w hw) hL_cyc hL_odd)
  have hL_le_n : L ≤ n := hW ▸ hVL_card ▸ Finset.card_le_univ V_L
  have hdeg_in_VL : ∀ i : Fin L, (H.neighborFinset (g i) ∩ V_L).card = 2 :=
    card_neighborFinset_inter_cycle_eq_two hL_cyc
      (adj_cycVert_oddGirth_iff hL_cyc hL_odd hL_min)
  let Out : Finset W := Finset.univ \ V_L
  have hOut_card : Out.card = n - L := by
    rw [Finset.card_sdiff, Finset.inter_univ, hVL_card, Finset.card_univ, hW]
  have hout_le_two : ∀ x ∈ Out, (H.neighborFinset x ∩ V_L).card ≤ 2 := by
    intro x hx
    rw [Finset.mem_sdiff, hmem_VL] at hx
    by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (show 2 < (H.neighborFinset x ∩ V_L).card by omega)
    simp only [Finset.mem_inter, mem_neighborFinset, V_L, Finset.mem_map, Finset.mem_univ,
      true_and] at ha hb hc
    obtain ⟨ia, rfl⟩ := ha.2; obtain ⟨ib, rfl⟩ := hb.2; obtain ⟨ic, rfl⟩ := hc.2
    have hia_ib : ia ≠ ib := fun h ↦ hab (congrArg g h)
    have hia_ic : ia ≠ ic := fun h ↦ hac (congrArg g h)
    have hib_ic : ib ≠ ic := fun h ↦ hbc (congrArg g h)
    obtain ⟨m1, hm1a, hm1b, -⟩ :=
      outside_two_neighbors_oddGirth hL_cyc hL_odd hL_min hx.2 hia_ib ha.1 hb.1
    obtain ⟨m2, hm2a, hm2c, -⟩ :=
      outside_two_neighbors_oddGirth hL_cyc hL_odd hL_min hx.2 hia_ic ha.1 hc.1
    obtain ⟨m3, hm3b, hm3c, -⟩ :=
      outside_two_neighbors_oddGirth hL_cyc hL_odd hL_min hx.2 hib_ic hb.1 hc.1
    have eq2_of_mid : ∀ {u v m : Fin L}, u ≠ v → finCycDist u m = 1 → finCycDist m v = 1 →
        finCycDist u v = 2 := by
      intro u v m huv hum hmv
      have hle : finCycDist u v ≤ 2 := (finCycDist_triangle u m v).trans (by omega)
      have hne0 : finCycDist u v ≠ 0 := mt finCycDist_eq_zero_iff.mp huv
      have hne1 : finCycDist u v ≠ 1 := fun h1 ↦ by
        rw [finCycDist_def] at hum hmv h1
        have := u.2; have := v.2; have := m.2; split_ifs at hum hmv h1 <;> omega
      omega
    have eq_ab := eq2_of_mid hia_ib hm1a hm1b
    have eq_ac := eq2_of_mid hia_ic hm2a hm2c
    have eq_bc := eq2_of_mid hib_ic hm3b hm3c
    rw [← finCycDist_finShift ia ia ib] at eq_ab
    rw [← finCycDist_finShift ia ia ic] at eq_ac
    rw [← finCycDist_finShift ia ib ic] at eq_bc
    have h0 : (finShift ia ia).1 = 0 := by simp [finShift]
    have := (finShift ia ib).2; have := (finShift ia ic).2
    have hval_ne : (finShift ia ib).1 ≠ (finShift ia ic).1 :=
      Fin.val_injective.ne ((finShift_bijective ia).injective.ne hib_ic)
    rw [finCycDist_def] at eq_ab eq_ac eq_bc; rw [h0] at eq_ab eq_ac
    split_ifs at eq_ab eq_ac eq_bc <;> omega
  let X₁ := Out.filter fun x ↦ (H.neighborFinset x ∩ V_L).card ≤ 1
  let X₂ := Out.filter fun x ↦ (H.neighborFinset x ∩ V_L).card = 2
  have hX_part : X₁.card + X₂.card = n - L := by
    rw [← hOut_card, ← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [X₁, X₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      have := hout_le_two x hx
      by_cases h1 : (H.neighborFinset x ∩ V_L).card ≤ 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rw [Finset.disjoint_filter]; omega
  let M_set : Finset (Fin L) := Finset.univ.filter fun m ↦
    ∃ x ∈ X₂, ∃ i j : Fin L, i ≠ j ∧ finCycDist i m = 1 ∧ finCycDist m j = 1 ∧
      H.Adj x (g i) ∧ H.Adj x (g j)
  have mid_unique : ∀ {i j m₁ m₂ : Fin L}, i ≠ j →
      finCycDist i m₁ = 1 → finCycDist m₁ j = 1 →
      finCycDist i m₂ = 1 → finCycDist m₂ j = 1 → m₁ = m₂ := by
    intro i j m₁ m₂ hij hd1₁ hd2₁ hd1₂ hd2₂
    rw [← finCycDist_finShift i] at hd1₁ hd2₁ hd1₂ hd2₂
    apply (finShift_bijective i).injective; ext
    have h0 : (finShift i i).1 = 0 := by simp [finShift]
    have := (finShift i m₁).2; have := (finShift i m₂).2; have := (finShift i j).2
    have hnej : (finShift i j).1 ≠ 0 := fun h ↦
      (finShift_bijective i).injective.ne hij (Fin.ext (by omega))
    rw [finCycDist_def] at hd1₁ hd2₁ hd1₂ hd2₂; rw [h0] at hd1₁ hd1₂
    split_ifs at hd1₁ hd2₁ hd1₂ hd2₂ <;> omega
  have hM_not_T : ∀ m ∈ M_set, g m ∉ T := by
    intro m hm hgmT
    simp only [M_set, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨x, hxX₂, i, j, hij, hmi1, hmj1, hxi, hxj⟩ := hm
    have hxOut : x ∈ Out := (Finset.mem_filter.mp hxX₂).1
    rw [Finset.mem_sdiff, hmem_VL] at hxOut
    obtain ⟨m', hm'i, hm'j, u, c', hc', hodd', hnotmem⟩ :=
      outside_two_neighbors_oddGirth hL_cyc hL_odd hL_min hxOut.2 hij hxi hxj
    cases mid_unique hij hmi1 hmj1 hm'i hm'j
    exact hnotmem (mem_support_odd_isCycle_of_commonCard hG (hiso_symm (g m) hgmT) hc' hodd')
  have hM_le_diff : M_set.card ≤ L - k := by
    have hmap_sub : M_set.map g ⊆ V_L \ T := fun w hw ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_map_of_mem g (Finset.mem_univ m), hM_not_T m hm⟩
    have hcard := Finset.card_le_card hmap_sub
    rwa [Finset.card_map, Finset.card_sdiff_of_subset hT_sub, hVL_card, hTcard] at hcard
  have hM_le_X₂ : M_set.card ≤ X₂.card := by
    choose f hf_mem hf_ij using fun m : M_set ↦ (Finset.mem_filter.mp m.2).2
    have hfinj : Function.Injective f := by
      intro m₁ m₂ hfeq
      obtain ⟨i₁, j₁, hij₁, hd1₁, hd2₁, hxi₁, hxj₁⟩ := hf_ij m₁
      obtain ⟨i₂, j₂, hij₂, hd1₂, hd2₂, hxi₂, hxj₂⟩ := hf_ij m₂
      rw [hfeq] at hxi₁ hxj₁
      have hx_card : (H.neighborFinset (f m₂) ∩ V_L).card = 2 :=
        (Finset.mem_filter.mp (hf_mem m₂)).2
      have pair_eq : ∀ {a b : Fin L}, a ≠ b → H.Adj (f m₂) (g a) → H.Adj (f m₂) (g b) →
          ({g a, g b} : Finset W) = H.neighborFinset (f m₂) ∩ V_L := fun hab ha hb ↦
        Finset.eq_of_subset_of_card_le
          (fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr ha,
                Finset.mem_map_of_mem g (Finset.mem_univ _)⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hb,
                Finset.mem_map_of_mem g (Finset.mem_univ _)⟩)
          (by rw [hx_card, Finset.card_pair (g.injective.ne hab)])
      have heq_pairs := (pair_eq hij₁ hxi₁ hxj₁).trans (pair_eq hij₂ hxi₂ hxj₂).symm
      have hi₂_mem : g i₂ ∈ ({g i₁, g j₁} : Finset W) := by rw [heq_pairs]; simp
      have hj₂_mem : g j₂ ∈ ({g i₁, g j₁} : Finset W) := by rw [heq_pairs]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, g.injective.eq_iff] at hi₂_mem hj₂_mem
      refine Subtype.ext ?_
      rcases hi₂_mem with hi₂_eq | hi₂_eq <;> rcases hj₂_mem with hj₂_eq | hj₂_eq
      · exact absurd (hi₂_eq.trans hj₂_eq.symm) hij₂
      · exact mid_unique hij₁ hd1₁ hd2₁ (hi₂_eq ▸ hd1₂) (hj₂_eq ▸ hd2₂)
      · exact mid_unique hij₁ hd1₁ hd2₁
          (by rw [← hj₂_eq, finCycDist_comm]; exact hd2₂)
          (by rw [← hi₂_eq, finCycDist_comm]; exact hd1₂)
      · exact absurd (hi₂_eq.trans hj₂_eq.symm) hij₂
    have hcard_att : M_set.attach.card ≤ X₂.card :=
      Finset.card_le_card_of_injOn (fun m ↦ f m) (fun m _ ↦ hf_mem m)
        (fun _ _ _ _ h ↦ hfinj h)
    simpa using hcard_att
  let T_bad := T.filter fun w ↦ H.degree w ≠ 2
  let nbrsM : Fin L → Finset W := fun m ↦
    (Finset.univ.filter fun i : Fin L ↦ finCycDist m i = 1).map g
  have hnbrsM_card : ∀ m : Fin L, (nbrsM m).card ≤ 2 := fun m ↦
    (Finset.card_le_card fun w hw ↦ by
      simp only [nbrsM, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      exact Finset.mem_inter.mpr
        ⟨(H.mem_neighborFinset _ _).mpr
          ((adj_cycVert_oddGirth_iff hL_cyc hL_odd hL_min m i).mpr hi),
          Finset.mem_map_of_mem g (Finset.mem_univ i)⟩).trans (le_of_eq (hdeg_in_VL m))
  have hT_bad_sub : T_bad ⊆ (X₁.biUnion fun x ↦ H.neighborFinset x ∩ V_L) ∪
      (M_set.biUnion nbrsM) := by
    intro w hw
    obtain ⟨hwT, hdeg_ne⟩ := Finset.mem_filter.mp hw
    obtain ⟨iw, -, rfl⟩ := Finset.mem_map.mp (hT_sub hwT)
    have hdeg_split : H.degree (g iw) =
        (H.neighborFinset (g iw) ∩ V_L).card + (H.neighborFinset (g iw) \ V_L).card := by
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_sdiff_add_card_inter (H.neighborFinset (g iw)) V_L]; omega
    rw [hdeg_in_VL iw] at hdeg_split
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset (g iw) \ V_L).card)
    rw [Finset.mem_sdiff, mem_neighborFinset] at hx
    have hxOut : x ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx.2⟩
    have hx_le2 := hout_le_two x hxOut
    by_cases hx1 : (H.neighborFinset x ∩ V_L).card ≤ 1
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxOut, hx1⟩,
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hx.1.symm,
          Finset.mem_map_of_mem g (Finset.mem_univ iw)⟩⟩)
    · apply Finset.mem_union_right
      have hx2 : (H.neighborFinset x ∩ V_L).card = 2 := by omega
      have hgiw_in : g iw ∈ H.neighborFinset x ∩ V_L :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hx.1.symm,
          Finset.mem_map_of_mem g (Finset.mem_univ iw)⟩
      obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hgiw_in, hx2]; omega :
        0 < ((H.neighborFinset x ∩ V_L).erase (g iw)).card)
      rw [Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at hw₂
      obtain ⟨jw, -, rfl⟩ := Finset.mem_map.mp hw₂.2.2
      have hij_ne : iw ≠ jw := fun h ↦ hw₂.1 (congrArg g h).symm
      obtain ⟨m, hmi, hmj, -⟩ := outside_two_neighbors_oddGirth hL_cyc hL_odd hL_min
        (fun h ↦ hx.2 ((hmem_VL x).mpr h)) hij_ne hx.1.symm hw₂.2.1
      exact Finset.mem_biUnion.mpr ⟨m,
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, x, Finset.mem_filter.mpr ⟨hxOut, hx2⟩,
          iw, jw, hij_ne, hmi, hmj, hx.1.symm, hw₂.2.1⟩,
        Finset.mem_map.mpr ⟨iw, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [finCycDist_comm]; exact hmi⟩, rfl⟩⟩
  have hT_bad_card : T_bad.card ≤ n - k := by
    have h1 : (X₁.biUnion fun x ↦ H.neighborFinset x ∩ V_L).card ≤ X₁.card := by
      calc (X₁.biUnion fun x ↦ H.neighborFinset x ∩ V_L).card
          ≤ ∑ x ∈ X₁, (H.neighborFinset x ∩ V_L).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ X₁, 1 := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = X₁.card := by simp
    have h2 : (M_set.biUnion nbrsM).card ≤ 2 * M_set.card := by
      calc (M_set.biUnion nbrsM).card
          ≤ ∑ m ∈ M_set, (nbrsM m).card := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ M_set, 2 := Finset.sum_le_sum fun m _ ↦ hnbrsM_card m
        _ = 2 * M_set.card := by simp [Nat.mul_comm]
    have h3 : T_bad.card ≤ X₁.card + 2 * M_set.card :=
      (Finset.card_le_card hT_bad_sub).trans ((Finset.card_union_le _ _).trans (by omega))
    omega
  have hT_split : (T.filter fun w ↦ H.degree w = 2).card + T_bad.card = k := by
    rw [← hTcard]; exact Finset.card_filter_add_card_filter_not (fun w ↦ H.degree w = 2)
  omega

/-! ### 3. Equal Edge Counts (`\label{same number of edges}`, `main.tex:590-594`) -/

lemma degree_deleteVertex_eq {U : Type*} [Fintype U] [DecidableEq U]
    (X : SimpleGraph U) [DecidableRel X.Adj] (v₀ : U) (u : {x : U // x ≠ v₀}) :
    (X.deleteVertex v₀).degree u =
      if X.Adj v₀ u.1 then X.degree u.1 - 1 else X.degree u.1 := by
  let f : {x : U // x ≠ v₀} ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((X.deleteVertex v₀).neighborFinset u).map f = (X.neighborFinset u.1).erase v₀ := by
    ext z
    simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_erase, f,
      Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨⟨y, hy⟩, hadj, rfl⟩; exact ⟨hy, hadj⟩,
      fun ⟨hz, hadj⟩ ↦ ⟨⟨z, hz⟩, hadj, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map f, hmap, Finset.card_erase_eq_ite]
  simp only [mem_neighborFinset, adj_comm, card_neighborFinset_eq_degree]

/-- If `n`-vertex graphs `G` (bipartite) and `H` (non-bipartite) share `k` common cards with
`5 * n + 12 ≤ 6 * k`, then `G` and `H` have the same number of edges. -/
theorem card_edgeFinset_eq_of_bipartite_commonCards {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have := Classical.typeDecidableEq V; have := Classical.typeDecidableEq W
  obtain ⟨S, T, φ, hScard, hiso⟩ := (G.hasCommonCards_iff H k).mp hGH
  have hk_le_n : k ≤ n := hV ▸ hScard ▸ Finset.card_le_univ S
  let T₂ := T.filter fun w ↦ H.degree w = 2
  have hT₂ : 2 * n + 12 ≤ 3 * T₂.card :=
    two_mul_add_twelve_le_three_mul_deg_two_cards hV hW hG hH hk φ hScard hiso
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < T₂.card)
  obtain ⟨hw₀T, hdeg_w₀⟩ := Finset.mem_filter.mp hw₀
  set v₀ := (φ.symm ⟨w₀, hw₀T⟩).1; set d := G.degree v₀
  have hv₀_eq : d + H.edgeFinset.card = 2 + G.edgeFinset.card := by
    have h := degree_add_card_edgeFinset_eq_of_deleteVertex (commonCard_iso_symm φ hiso w₀ hw₀T)
    rwa [hdeg_w₀] at h
  suffices hd2 : d = 2 by omega
  let embS : {w // w ∈ T₂} ↪ V :=
    ⟨fun w ↦ (φ.symm ⟨w.1, (Finset.mem_filter.mp w.2).1⟩).1,
      fun a b h ↦ Subtype.ext (by simpa using φ.symm.injective (Subtype.ext h))⟩
  let S₂ : Finset V := T₂.attach.map embS
  have hS₂_card : S₂.card = T₂.card := by simp [S₂]
  have hS₂_deg : ∀ v ∈ S₂, G.degree v = d := fun v hv ↦ by
    obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hwT, hdeg_w⟩ := Finset.mem_filter.mp hw
    have h := degree_add_card_edgeFinset_eq_of_deleteVertex (commonCard_iso_symm φ hiso w hwT)
    rw [hdeg_w] at h; change G.degree (φ.symm ⟨w, hwT⟩).1 = d; omega
  obtain ⟨e₀⟩ := commonCard_iso_symm φ hiso w₀ hw₀T
  have h1_T₂' := Finset.card_sdiff_add_card_inter (T₂.erase w₀) (H.neighborFinset w₀)
  set T₂' := (T₂.erase w₀) \ H.neighborFinset w₀
  have hT₂'_card : T₂.card ≤ T₂'.card + 3 := by
    have h2 : ((T₂.erase w₀) ∩ H.neighborFinset w₀).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans
        (by rw [card_neighborFinset_eq_degree, hdeg_w₀])
    have h3 := Finset.card_erase_add_one hw₀; omega
  let embA : {w // w ∈ T₂'} ↪ V :=
    ⟨fun w ↦ (e₀.symm ⟨w.1, (Finset.mem_erase.mp (Finset.mem_sdiff.mp w.2).1).1⟩).1,
      fun a b h ↦ Subtype.ext (by simpa using e₀.symm.injective (Subtype.ext h))⟩
  let A : Finset V := T₂'.attach.map embA
  have hA_card : A.card = T₂'.card := by simp [A]
  have hA_deg : ∀ u ∈ A, (if G.Adj v₀ u then G.degree u - 1 else G.degree u) = 2 := fun u hu ↦ by
    obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨hw_er, hw_nn⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hw_ne, hw_T₂⟩ := Finset.mem_erase.mp hw_er
    have hdeg_card : (G.deleteVertex v₀).degree (e₀.symm ⟨w, hw_ne⟩) = 2 := by
      rw [e₀.symm.degree_eq, degree_deleteVertex_eq,
        ite_eq_right_iff.mpr fun hadj ↦ (hw_nn ((H.mem_neighborFinset _ _).mpr hadj)).elim,
        (Finset.mem_filter.mp hw_T₂).2]
    rwa [degree_deleteVertex_eq] at hdeg_card
  by_cases hd3 : d = 3
  · have h1_A' := Finset.card_sdiff_add_card_inter A (G.neighborFinset v₀)
    set A' := A \ G.neighborFinset v₀
    have hA'_card : A.card ≤ A'.card + 3 := by
      have h2 : (A ∩ G.neighborFinset v₀).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          (by rw [card_neighborFinset_eq_degree]; omega)
      omega
    have hdisj : Disjoint S₂ A' := Finset.disjoint_left.mpr fun u huS huA' ↦ by
      obtain ⟨huA, hunn⟩ := Finset.mem_sdiff.mp huA'
      have h := hA_deg u huA
      rw [ite_eq_right_iff.mpr fun hadj ↦ (hunn ((G.mem_neighborFinset _ _).mpr hadj)).elim,
        hS₂_deg u huS] at h; omega
    have hle : (S₂ ∪ A').card ≤ n := hV ▸ Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  · by_contra hd2
    have hdisj : Disjoint S₂ A := Finset.disjoint_left.mpr fun u huS huA ↦ by
      have h1 := hS₂_deg u huS; have h := hA_deg u huA
      split_ifs at h with hadj
      · have : 1 ≤ G.degree u := Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset u v₀).mpr hadj.symm⟩
        omega
      · omega
    have hle : (S₂ ∪ A).card ≤ n := hV ▸ Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega


end Papers.arxiv_2311_16665
