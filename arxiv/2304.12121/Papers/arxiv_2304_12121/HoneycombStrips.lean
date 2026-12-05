module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Došlić, Luka Podrug, "Sweet
   division problems: from chocolate bars to honeycomb strips and back", arXiv:2304.12121,
   https://arxiv.org/abs/2304.12121. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2304_12121.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Divisions of Honeycomb Strips: Recurrences, Closed Forms, and Fibonacci Identities

This module formalizes the enumerative results on divisions of staggered hexagonal strips
("honeycomb strips") of length $n$ into $k$ connected pieces, represented as graph compositions
of `honeycombGraph n = (SimpleGraph.pathGraph n).square` under standard Lean axioms.

## Main declarations

- **Rightmost-hexagon contraction**: `tHex_eq_dHex_pred`, `tHexTotal_eq_dHexTotal_pred`.
- **Recurrences and Fibonacci formula for separated-end divisions**: `sHex_aux_recurrence`,
  `sHex_recurrence`, `sHexTotal_one`, `sHexTotal_two`, `sHexTotal_recurrence`,
  `sHexTotal_eq_fib`.
- **Recurrences and odd-Fibonacci theorem for total divisions**: `dHex_recurrence`,
  `dHexTotal_recurrence`, `dHexTotal_eq_fib`.
- **Closed binomial formulas**: `dHex_closed_form`, `sHex_closed_form`.
- **Column alternating binomial recurrence**: `dHex_binom_recurrence`.
- **Combinatorial consequences and `P_n^2` graph compositions**: `sum_choose_eq_fib_odd`,
  `dHexTotal_gluing`, `fib_two_mul_add_sub_one`, `card_compositionsExact_pathGraph_square`,
  `card_compositions_pathGraph_square`.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2304.12121v1`,
lines 775–1383, including `\label{tm:recursive s(n+1,k)}`, `\label{eq:s(n,k) aux}`,
`\label{tm:recursive d(n+1,k)}`, `\label{odd_fibo}`, `\label{tm:closed form d(n,k)}`,
`\label{tm:binom recursion d_k(n)}`, and `\label{fig:glued strips}`).

## Formalization notes

See `README.md#formalization-notes` for the boundary-index condition `2 ≤ n` in
`sHex_recurrence`, the symmetric cross-term
`2 * sHexTotal n * tHexTotal m + 2 * tHexTotal n * sHexTotal m` in `dHexTotal_gluing`, and the
bottom index `n - k` in `card_compositionsExact_pathGraph_square`.
-/

public section

namespace Papers.arxiv_2304_12121

open Finset SimpleGraph

/-! ### 1. Simplicial Last-Vertex Restriction and Extension on `honeycombGraph` -/

private def honeycombCastSuccEmb (n : ℕ) : honeycombGraph n ↪g honeycombGraph (n + 1) where
  toFun := Fin.castSucc
  inj' := Fin.castSucc_injective n
  map_rel_iff' := by intro i j; simp [honeycombGraph_adj, Fin.ext_iff]

private lemma eq_last_or_eq_castSucc {n : ℕ} (x : Fin (n + 1)) :
    x = Fin.last n ∨ ∃ i : Fin n, i.castSucc = x := by
  by_cases hx : x = Fin.last n
  · exact Or.inl hx
  · exact Or.inr ⟨⟨x.1, by have := x.2; have : x.1 ≠ n := fun h ↦ hx (Fin.ext h); omega⟩,
      Fin.ext rfl⟩

private lemma honeycombGraph_adj_last_iff {n : ℕ} (x : Fin (n + 1)) :
    (honeycombGraph (n + 1)).Adj x (Fin.last n) ↔ x.1 + 1 = n ∨ x.1 + 2 = n := by
  rw [honeycombGraph_adj]; have hx := x.2; have hlast : (Fin.last n).1 = n := rfl
  have hne : x ≠ Fin.last n ↔ x.1 ≠ n := by simp [Fin.ext_iff]
  rw [hne, hlast]; omega

private lemma isClique_neighborSet_last (n : ℕ) :
    (honeycombGraph (n + 1)).IsClique ((honeycombGraph (n + 1)).neighborSet (Fin.last n)) := by
  intro x hx y hy hxy; rw [mem_neighborSet, adj_comm, honeycombGraph_adj_last_iff] at hx hy
  exact (honeycombGraph_adj x y).mpr ⟨hxy, by omega⟩

private lemma erase_last_eq_image_castSucc (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n) =
      (Finset.univ : Finset (Fin n)).image (honeycombCastSuccEmb n) := by
  ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
  change x ≠ Fin.last n ↔ ∃ i : Fin n, i.castSucc = x
  exact ⟨fun hx ↦ (eq_last_or_eq_castSucc x).resolve_left hx,
    fun ⟨i, hi⟩ hlast ↦ Fin.castSucc_ne_last i (hi.trans hlast)⟩

private noncomputable def restrictLast {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  ((P.restrict (Finset.erase_subset (Fin.last n) Finset.univ)).copy
    (erase_last_eq_image_castSucc n)).comap (honeycombCastSuccEmb n)

private lemma mem_part_restrictLast {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) (i j : Fin n) :
    j ∈ (restrictLast P).part i ↔ j.castSucc ∈ P.part i.castSucc := by
  let P₁ := (P.restrict (Finset.erase_subset (Fin.last n) Finset.univ)).copy
    (erase_last_eq_image_castSucc n)
  change j ∈ (P₁.comap (honeycombCastSuccEmb n)).part i ↔ j.castSucc ∈ P.part i.castSucc
  rw [Finpartition.mem_part_comap (Finset.mem_univ i)]
  have her : i.castSucc ∈ (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n) :=
    Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩
  have him : honeycombCastSuccEmb n i ∈
      (Finset.univ : Finset (Fin n)).image (honeycombCastSuccEmb n) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hpart : P₁.part (honeycombCastSuccEmb n i) =
      (P.restrict (Finset.erase_subset (Fin.last n) Finset.univ)).part i.castSucc :=
    P₁.eq_of_mem_parts (P₁.part_mem.mpr him)
      (by rw [Finpartition.copy_parts]; exact (P.restrict _).part_mem.mpr her)
      (P₁.mem_part_self.mpr him) ((P.restrict _).mem_part_self.mpr her)
  rw [hpart, Finpartition.part_restrict _ _ her]
  simp only [Finset.mem_univ, Finset.mem_inter, Finset.mem_erase, and_true, true_and]
  change j.castSucc ∈ P.part i.castSucc ∧ j.castSucc ≠ Fin.last n ↔ _
  exact and_iff_left (Fin.castSucc_ne_last j)

private lemma isComposition_restrictLast {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    (hP : (honeycombGraph (n + 1)).IsComposition P) :
    (honeycombGraph n).IsComposition (restrictLast P) := by
  rw [restrictLast, SimpleGraph.Embedding.isComposition_comap_iff,
    SimpleGraph.isComposition_iff, Finpartition.copy_parts, ← SimpleGraph.isComposition_iff]
  exact hP.restrict_erase_of_isClique (isClique_neighborSet_last n)

private lemma connected_induce_insert_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {w v : V} (hconn : (G.induce (S : Set V)).Connected)
    (hw : w ∈ S) (hadj : G.Adj w v) :
    (G.induce ((insert v S : Finset V) : Set V)).Connected := by
  let T : Finset V := insert v S; have hwT : w ∈ T := Finset.mem_insert_of_mem hw
  let incl : G.induce (S : Set V) →g G.induce (T : Set V) :=
    { toFun := fun z ↦ ⟨z.1, Finset.mem_insert_of_mem z.2⟩, map_rel' := fun h ↦ h }
  have hreach (a : ↑(T : Set V)) : (G.induce (T : Set V)).Reachable ⟨w, hwT⟩ a := by
    rcases Finset.mem_insert.mp a.2 with ha | ha
    · exact (show (G.induce (T : Set V)).Adj ⟨w, hwT⟩ a from by
        change G.Adj w a.1; rw [ha]; exact hadj).reachable
    · exact (hconn ⟨w, hw⟩ ⟨a.1, ha⟩).map incl
  exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨⟨w, hwT⟩⟩⟩

private lemma exists_adj_of_connected_ne_singleton {V : Type*} {G : SimpleGraph V}
    {B : Finset V} {v : V} (hconn : (G.induce (B : Set V)).Connected)
    (hv : v ∈ B) (hne : B ≠ {v}) : ∃ w ∈ B, G.Adj w v := by
  classical
  have hex : ∃ x ∈ B, x ≠ v := by
    by_contra! hall; exact hne (Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_singleton.mpr (hall x hx),
      fun hx ↦ Finset.mem_singleton.mp hx ▸ hv⟩)
  rcases hex with ⟨x, hx, hxv⟩; obtain ⟨p⟩ := hconn ⟨v, hv⟩ ⟨x, hx⟩
  cases p with
  | nil => exact (hxv rfl).elim
  | @cons _ y _ hadj _ => exact ⟨y.1, y.2, hadj.symm⟩

private def extendSingletonLast {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) where
  parts := insert {Fin.last n}
    (Q.parts.map (Finset.mapEmbedding (Fin.castSuccEmb (n := n))).toEmbedding)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hA hB
    change Disjoint A B
    rcases hA with rfl | ⟨A₀, hA₀, rfl⟩ <;> rcases hB with rfl | ⟨B₀, hB₀, rfl⟩
    · exact (hAB rfl).elim
    · rw [Finset.disjoint_singleton_left]; simp [Fin.castSucc_ne_last]
    · rw [Finset.disjoint_singleton_right]; simp [Fin.castSucc_ne_last]
    · exact (Finset.disjoint_map _).mpr (Q.disjoint hA₀ hB₀ fun h ↦ hAB (congrArg _ h))
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, id_eq, Finset.mem_univ, iff_true]
    rcases eq_last_or_eq_castSucc x with rfl | ⟨i, rfl⟩
    · exact ⟨{Fin.last n}, Or.inl rfl, Finset.mem_singleton_self _⟩
    · exact ⟨(Q.part i).map Fin.castSuccEmb,
        Or.inr ⟨Q.part i, Q.part_mem.mpr (Finset.mem_univ i), rfl⟩,
        Finset.mem_map_of_mem _ (Q.mem_part_self.mpr (Finset.mem_univ i))⟩
  bot_notMem hbot := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hbot
    rcases hbot with h | ⟨B, hB, hBeq⟩
    exacts [Finset.singleton_ne_empty _ h.symm, Q.ne_empty hB (Finset.map_eq_empty.mp hBeq)]

private lemma card_parts_extendSingletonLast {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    #(extendSingletonLast Q).parts = #Q.parts + 1 := by
  have hnotmem : ({Fin.last n} : Finset (Fin (n + 1))) ∉
      Q.parts.map (Finset.mapEmbedding (Fin.castSuccEmb (n := n))).toEmbedding := by
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
      not_exists, not_and]; intro B _ hB
    rcases Finset.mem_map.mp (hB ▸ Finset.mem_singleton_self _) with ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i hi
  change #(insert {Fin.last n} _) = #Q.parts + 1
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]

private lemma part_extendSingletonLast_last {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (extendSingletonLast Q).part (Fin.last n) = {Fin.last n} :=
  (extendSingletonLast Q).eq_of_mem_parts ((extendSingletonLast Q).part_mem.mpr (mem_univ _))
    (Finset.mem_insert_self _ _) ((extendSingletonLast Q).mem_part_self.mpr (mem_univ _))
    (Finset.mem_singleton_self _)

private lemma part_extendSingletonLast_castSucc {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    (extendSingletonLast Q).part i.castSucc = (Q.part i).map Fin.castSuccEmb :=
  (extendSingletonLast Q).eq_of_mem_parts ((extendSingletonLast Q).part_mem.mpr (mem_univ _))
    (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨Q.part i, Q.part_mem.mpr (mem_univ i), rfl⟩))
    ((extendSingletonLast Q).mem_part_self.mpr (mem_univ _))
    (Finset.mem_map_of_mem _ (Q.mem_part_self.mpr (mem_univ i)))

private lemma restrictLast_extendSingletonLast {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    restrictLast (extendSingletonLast Q) = Q :=
  Finpartition.ext_of_part fun i _ ↦ Finset.ext fun j ↦ by
    rw [mem_part_restrictLast, part_extendSingletonLast_castSucc]; simp

private lemma extendSingletonLast_restrictLast {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    (hsingle : P.part (Fin.last n) = {Fin.last n}) :
    extendSingletonLast (restrictLast P) = P := by
  refine Finpartition.ext_of_part fun x _ ↦ ?_
  rcases eq_last_or_eq_castSucc x with rfl | ⟨i, rfl⟩
  · rw [part_extendSingletonLast_last, hsingle]
  · rw [part_extendSingletonLast_castSucc]; ext y
    rcases eq_last_or_eq_castSucc y with rfl | ⟨j, rfl⟩
    · simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false,
        exists_false, false_iff]; intro hmem
      have hi : i.castSucc ∈ P.part (Fin.last n) := Finpartition.mem_part_comm.mp hmem
      rw [hsingle, Finset.mem_singleton] at hi; exact Fin.castSucc_ne_last i hi
    · simp [mem_part_restrictLast]

private lemma isComposition_extendSingletonLast {n : ℕ}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (hQ : (honeycombGraph n).IsComposition Q) :
    (honeycombGraph (n + 1)).IsComposition (extendSingletonLast Q) := by
  rw [SimpleGraph.isComposition_iff]; intro B hB; change B ∈ insert {Fin.last n} _ at hB
  rcases Finset.mem_insert.mp hB with rfl | hB
  · refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨Fin.last n, Finset.mem_singleton_self _⟩⟩⟩
    obtain rfl : a = b :=
      Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm); rfl
  · exact (honeycombCastSuccEmb n).isComposition_map hQ B hB

private def liftBlockLast {n : ℕ} (u : Fin n) (B : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  if u ∈ B then insert (Fin.last n) (B.map Fin.castSuccEmb) else B.map Fin.castSuccEmb

private lemma erase_last_liftBlockLast {n : ℕ} (u : Fin n) (B : Finset (Fin n)) :
    (liftBlockLast u B).erase (Fin.last n) = B.map Fin.castSuccEmb := by
  have hnotmem : Fin.last n ∉ B.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  dsimp [liftBlockLast]; split_ifs
  exacts [Finset.erase_insert hnotmem, Finset.erase_eq_of_notMem hnotmem]

private lemma liftBlockLast_injective {n : ℕ} (u : Fin n) :
    Function.Injective (liftBlockLast u) := fun A B hAB ↦ by
  have herase := congrArg (fun C ↦ C.erase (Fin.last n)) hAB
  rw [erase_last_liftBlockLast, erase_last_liftBlockLast] at herase
  exact Finset.map_injective Fin.castSuccEmb herase

private def extendAttachLast {n : ℕ} (u : Fin n)
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) where
  parts := Q.parts.image (liftBlockLast u)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    simp only [Finset.mem_coe, Finset.mem_image] at hA hB
    rcases hA with ⟨A₀, hA₀, rfl⟩; rcases hB with ⟨B₀, hB₀, rfl⟩
    have hdisj : Disjoint A₀ B₀ := Q.disjoint hA₀ hB₀ fun h ↦ hAB (congrArg _ h)
    change Disjoint (liftBlockLast u A₀) (liftBlockLast u B₀)
    rw [Finset.disjoint_left]; intro x hxA hxB
    rcases eq_last_or_eq_castSucc x with rfl | ⟨i, rfl⟩
    · dsimp [liftBlockLast] at hxA hxB; split_ifs at hxA with huA
      · split_ifs at hxB with huB
        · exact Finset.disjoint_left.mp hdisj huA huB
        · simp [Fin.castSucc_ne_last] at hxB
      · simp [Fin.castSucc_ne_last] at hxA
    · have hiA := erase_last_liftBlockLast u A₀ ▸
        Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, hxA⟩
      have hiB := erase_last_liftBlockLast u B₀ ▸
        Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, hxB⟩
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
        at hiA hiB
      exact Finset.disjoint_left.mp hdisj hiA hiB
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image, id_eq, mem_univ,
      iff_true]
    rcases eq_last_or_eq_castSucc x with rfl | ⟨i, rfl⟩
    · exact ⟨liftBlockLast u (Q.part u), ⟨Q.part u, Q.part_mem.mpr (mem_univ u), rfl⟩,
        by simp [liftBlockLast, Q.mem_part_self.mpr (mem_univ u)]⟩
    · refine ⟨liftBlockLast u (Q.part i), ⟨Q.part i, Q.part_mem.mpr (mem_univ i), rfl⟩, ?_⟩
      have hi := Finset.mem_map_of_mem Fin.castSuccEmb (Q.mem_part_self.mpr (mem_univ i))
      dsimp [liftBlockLast]; split_ifs; exacts [Finset.mem_insert_of_mem hi, hi]
  bot_notMem hbot := by
    simp only [Finset.bot_eq_empty, Finset.mem_image] at hbot
    rcases hbot with ⟨B, hB, hBeq⟩; rcases Q.nonempty_of_mem_parts hB with ⟨i, hi⟩
    have hm := Finset.mem_map_of_mem Fin.castSuccEmb hi
    have himem : i.castSucc ∈ liftBlockLast u B := by
      dsimp [liftBlockLast]; split_ifs; exacts [Finset.mem_insert_of_mem hm, hm]
    exact Finset.notMem_empty _ (hBeq ▸ himem)

private lemma card_parts_extendAttachLast {n : ℕ} (u : Fin n)
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    #(extendAttachLast u Q).parts = #Q.parts :=
  Finset.card_image_of_injective _ (liftBlockLast_injective u)

private lemma part_extendAttachLast_last {n : ℕ} (u : Fin n)
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (extendAttachLast u Q).part (Fin.last n) =
      insert (Fin.last n) ((Q.part u).map Fin.castSuccEmb) := by
  have hl : liftBlockLast u (Q.part u) = insert (Fin.last n) ((Q.part u).map Fin.castSuccEmb) :=
    ite_eq_left_iff.mpr fun h ↦ (h (Q.mem_part_self.mpr (mem_univ u))).elim
  exact hl ▸ (extendAttachLast u Q).eq_of_mem_parts
    ((extendAttachLast u Q).part_mem.mpr (mem_univ _))
    (Finset.mem_image_of_mem _ (Q.part_mem.mpr (mem_univ u)))
    ((extendAttachLast u Q).mem_part_self.mpr (mem_univ _)) (hl ▸ Finset.mem_insert_self _ _)

private lemma part_extendAttachLast_castSucc {n : ℕ} (u : Fin n)
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    (extendAttachLast u Q).part i.castSucc = liftBlockLast u (Q.part i) := by
  refine (extendAttachLast u Q).eq_of_mem_parts ((extendAttachLast u Q).part_mem.mpr (mem_univ _))
    (Finset.mem_image_of_mem _ (Q.part_mem.mpr (mem_univ i)))
    ((extendAttachLast u Q).mem_part_self.mpr (mem_univ _)) ?_
  have hm := Finset.mem_map_of_mem Fin.castSuccEmb (Q.mem_part_self.mpr (mem_univ i))
  dsimp [liftBlockLast]; split_ifs; exacts [Finset.mem_insert_of_mem hm, hm]

private lemma restrictLast_extendAttachLast {n : ℕ} (u : Fin n)
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    restrictLast (extendAttachLast u Q) = Q :=
  Finpartition.ext_of_part fun i _ ↦ Finset.ext fun j ↦ by
    rw [mem_part_restrictLast, part_extendAttachLast_castSucc]
    have hiff : j.castSucc ∈ liftBlockLast u (Q.part i) ↔
        j.castSucc ∈ (liftBlockLast u (Q.part i)).erase (Fin.last n) := by
      simp [Fin.castSucc_ne_last j]
    rw [hiff, erase_last_liftBlockLast]; simp

private lemma extendAttachLast_restrictLast {n : ℕ} {u : Fin n}
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
    (hu : u.castSucc ∈ P.part (Fin.last n)) :
    extendAttachLast u (restrictLast P) = P := by
  have hpart_eq : P.part u.castSucc = P.part (Fin.last n) :=
    P.eq_of_mem_parts (P.part_mem.mpr (mem_univ _)) (P.part_mem.mpr (mem_univ _))
      (P.mem_part_self.mpr (mem_univ _)) hu
  have hlast_eq : insert (Fin.last n) (((restrictLast P).part u).map Fin.castSuccEmb) =
      P.part (Fin.last n) := Finset.ext fun y ↦ by
    rcases eq_last_or_eq_castSucc y with rfl | ⟨j, rfl⟩
    · simp [P.mem_part_self.mpr (mem_univ _)]
    · simp [Fin.castSucc_ne_last j, mem_part_restrictLast, hpart_eq]
  refine Finpartition.ext_of_part fun x _ ↦ ?_
  rcases eq_last_or_eq_castSucc x with rfl | ⟨i, rfl⟩
  · rw [part_extendAttachLast_last, hlast_eq]
  · rw [part_extendAttachLast_castSucc]; dsimp [liftBlockLast]; split_ifs with hui
    · have hu_eq : (restrictLast P).part i = (restrictLast P).part u :=
        (restrictLast P).eq_of_mem_parts ((restrictLast P).part_mem.mpr (mem_univ _))
          ((restrictLast P).part_mem.mpr (mem_univ _)) hui
          ((restrictLast P).mem_part_self.mpr (mem_univ _))
      rw [mem_part_restrictLast] at hui
      have hip : P.part i.castSucc = P.part (Fin.last n) := hpart_eq ▸
        P.eq_of_mem_parts (P.part_mem.mpr (mem_univ _)) (P.part_mem.mpr (mem_univ _))
          hui (P.mem_part_self.mpr (mem_univ _))
      rw [hu_eq, hlast_eq, hip]
    · rw [mem_part_restrictLast] at hui; ext y
      rcases eq_last_or_eq_castSucc y with rfl | ⟨j, rfl⟩
      · simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false,
          exists_false, false_iff]
        exact fun hlast ↦ hui (Finpartition.mem_part_comm.mp
          (hpart_eq ▸ Finpartition.mem_part_comm.mp hlast))
      · simp [mem_part_restrictLast]

private lemma isComposition_extendAttachLast {n : ℕ} {u : Fin n}
    {Q : Finpartition (Finset.univ : Finset (Fin n))} (hQ : (honeycombGraph n).IsComposition Q)
    (hadj : (honeycombGraph (n + 1)).Adj u.castSucc (Fin.last n)) :
    (honeycombGraph (n + 1)).IsComposition (extendAttachLast u Q) := by
  rw [SimpleGraph.isComposition_iff]; intro C hC
  rcases Finset.mem_image.mp (show C ∈ Q.parts.image (liftBlockLast u) from hC) with ⟨B, hB, rfl⟩
  have hBmap : ((honeycombGraph (n + 1)).induce
      ((B.map Fin.castSuccEmb : Finset (Fin (n + 1))) : Set (Fin (n + 1)))).Connected :=
    (honeycombCastSuccEmb n).isComposition_map hQ
      (B.map (honeycombCastSuccEmb n).toEmbedding) (Finset.mem_map_of_mem _ hB)
  by_cases huB : u ∈ B
  · rw [show liftBlockLast u B = insert (Fin.last n) (B.map Fin.castSuccEmb) from
      ite_eq_left_iff.mpr fun h ↦ (h huB).elim]
    exact connected_induce_insert_of_adj hBmap (Finset.mem_map_of_mem _ huB) hadj
  · rw [show liftBlockLast u B = B.map Fin.castSuccEmb from
      ite_eq_right_iff.mpr fun h ↦ (huB h).elim]; exact hBmap

private lemma lastTwoHexSeparated_succ_iff {m : ℕ} (hm : 1 ≤ m)
    (P : Finpartition (Finset.univ : Finset (Fin (m + 1)))) :
    LastTwoHexSeparated (m + 1) P ↔
      (⟨m - 1, by omega⟩ : Fin m).castSucc ∉ P.part (Fin.last m) := by
  rw [lastTwoHexSeparated_def]; simp only [show 2 ≤ m + 1 by omega, exists_true_left]
  have hu_eq : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).castSucc :=
    Fin.ext (by dsimp; omega)
  have hv_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  rw [hu_eq, hv_eq]
  refine ⟨fun hne hm ↦ hne ?_, fun hnot heq ↦ hnot (heq ▸ P.mem_part_self.mpr (mem_univ _))⟩
  exact P.eq_of_mem_parts (P.part_mem.mpr (mem_univ _))
    (P.part_mem.mpr (mem_univ _)) (P.mem_part_self.mpr (mem_univ _)) hm

/-! ### 2. Rightmost-Hexagon Contraction -/

private lemma tHexTotal_eq_sum_range (n : ℕ) :
    tHexTotal n = ∑ k ∈ Finset.range (n + 1), tHex n k := rfl

private lemma sHexTotal_eq_sum_range (n : ℕ) :
    sHexTotal n = ∑ k ∈ Finset.range (n + 1), sHex n k := rfl

/-- Removing the rightmost hexagon gives a bijection between $k$-part divisions of a honeycomb
strip of length $n \ge 2$ whose last two hexagons lie in the same piece and all $k$-part divisions
of a honeycomb strip of length $n - 1$. -/
theorem tHex_eq_dHex_pred {n : ℕ} (hn : 2 ≤ n) (k : ℤ) : tHex n k = dHex (n - 1) k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [tHex_of_neg hk, dHex_of_neg hk]
  · obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, (k₀ : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    simp only [Nat.add_sub_cancel, tHex_ofNat, dHex_ofNat hm]
    let u : Fin m := ⟨m - 1, by omega⟩
    have hadj : (honeycombGraph (m + 1)).Adj u.castSucc (Fin.last m) := by
      rw [honeycombGraph_adj_last_iff]; left; change (m - 1) + 1 = m; omega
    have hnotSep (P : Finpartition (Finset.univ : Finset (Fin (m + 1)))) :
        ¬LastTwoHexSeparated (m + 1) P ↔ u.castSucc ∈ P.part (Fin.last m) := by
      rw [lastTwoHexSeparated_succ_iff hm, not_not]
    refine Finset.card_bij (fun P _ ↦ restrictLast P) (fun P hP ↦ ?_)
      (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun Q hQ ↦ ?_)
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hP
      have hcard' := card_parts_extendAttachLast u (restrictLast P)
      rw [extendAttachLast_restrictLast ((hnotSep P).mp hP.2)] at hcard'
      exact mem_compositionsExact.mpr
        ⟨isComposition_restrictLast hP.1.1, hcard'.symm.trans hP.1.2⟩
    · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hP₁ hP₂
      exact (extendAttachLast_restrictLast ((hnotSep P₁).mp hP₁.2)).symm.trans
        ((congrArg (extendAttachLast u) heq).trans
          (extendAttachLast_restrictLast ((hnotSep P₂).mp hP₂.2)))
    · rcases mem_compositionsExact.mp hQ with ⟨hcomp, hcard⟩
      refine ⟨extendAttachLast u Q, ?_, restrictLast_extendAttachLast u Q⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact]
      refine ⟨⟨isComposition_extendAttachLast hcomp hadj,
        (card_parts_extendAttachLast u Q).trans hcard⟩, ?_⟩
      rw [hnotSep, part_extendAttachLast_last]
      exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Q.mem_part_self.mpr (mem_univ u)))

/-- Total number of divisions of a honeycomb strip of length $n \ge 2$ with the last two hexagons
belonging to the same piece equals the total number of divisions of a strip of length $n - 1$. -/
theorem tHexTotal_eq_dHexTotal_pred {n : ℕ} (hn : 2 ≤ n) : tHexTotal n = dHexTotal (n - 1) := by
  rw [tHexTotal_eq_sum_range, dHexTotal_eq_sum (show 1 ≤ n - 1 by omega)]
  have hsum : ∑ k ∈ Finset.range (n + 1), tHex n k = ∑ k ∈ Finset.range (n + 1), dHex (n - 1) k :=
    Finset.sum_congr rfl fun k _ ↦ tHex_eq_dHex_pred hn k
  have hd0 : dHex (n - 1) (n : ℕ) = 0 := dHex_eq_zero_of_lt_of_pos (by omega) (by omega)
  rw [hsum, show n + 1 = (n - 1 + 1) + 1 by omega, Finset.sum_range_succ,
    show n - 1 + 1 = n by omega, hd0, add_zero]

/-! ### 3. Recurrences and Fibonacci Formula for Separated-End Divisions -/

private lemma sHex_of_pos_zero {n : ℕ} (hn : 1 ≤ n) : sHex n 0 = 0 := by
  have h := dHex_eq_tHex_add_sHex hn 0; rw [dHex_of_pos_zero hn] at h; omega

private lemma card_eq_card_filter_add_not {α : Type*} (S : Finset α) (p : α → Prop) :
    #S = @Finset.card _ (@Finset.filter _ p (Classical.decPred p) S) +
      @Finset.card _ (@Finset.filter _ (fun x ↦ ¬p x) (Classical.decPred _) S) := by
  convert (@Finset.card_filter_add_card_filter_not _ S p (Classical.decPred p)).symm

/-- Auxiliary recurrence decomposing $s_k(n + 1)$ for $n \ge 1$ into singleton-end extensions of
$(k - 1)$-part divisions and separated-end mergers of $k$-part divisions. -/
theorem sHex_aux_recurrence {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    sHex (n + 1) k = dHex n (k - 1) + sHex n k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [sHex_of_neg hk, dHex_of_neg (by omega), sHex_of_neg hk]
  · rw [sHex_of_pos_zero (by omega), dHex_of_neg (by omega), sHex_of_pos_zero hn]
  · obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, (k₀ + 1 : ℤ) = k := ⟨(k - 1).toNat, by omega⟩
    rw [show (k₀ + 1 : ℤ) - 1 = (k₀ : ℤ) by ring,
      show (k₀ + 1 : ℤ) = ((k₀ + 1 : ℕ) : ℤ) by push_cast; rfl]
    simp only [sHex_ofNat, dHex_ofNat hn]
    let pSingle : Finpartition (Finset.univ : Finset (Fin (n + 1))) → Prop :=
      fun P ↦ P.part (Fin.last n) = {Fin.last n}
    rw [card_eq_card_filter_add_not _ pSingle]; let u : Fin n := ⟨n - 1, by omega⟩; congr 1
    · refine Finset.card_bij (fun P _ ↦ restrictLast P) (fun P hP ↦ ?_)
        (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun Q hQ ↦ ?_)
      · rw [@Finset.mem_filter _ _ (Classical.decPred _),
          @Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hP
        have hc := card_parts_extendSingletonLast (restrictLast P)
        rw [extendSingletonLast_restrictLast hP.2] at hc
        exact mem_compositionsExact.mpr ⟨isComposition_restrictLast hP.1.1.1, by omega⟩
      · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hP₁ hP₂
        exact (extendSingletonLast_restrictLast hP₁.2).symm.trans
          ((congrArg extendSingletonLast heq).trans (extendSingletonLast_restrictLast hP₂.2))
      · rcases mem_compositionsExact.mp hQ with ⟨hcomp, hcard⟩
        refine ⟨extendSingletonLast Q, ?_, restrictLast_extendSingletonLast Q⟩
        rw [@Finset.mem_filter _ _ (Classical.decPred _),
          @Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact]
        refine ⟨⟨⟨isComposition_extendSingletonLast hcomp,
          by rw [card_parts_extendSingletonLast, hcard]⟩, ?_⟩, part_extendSingletonLast_last Q⟩
        rw [lastTwoHexSeparated_succ_iff hn, part_extendSingletonLast_last, Finset.mem_singleton]
        exact Fin.castSucc_ne_last u
    · rcases eq_or_lt_of_le hn with rfl | hn2
      · rw [Finset.card_eq_zero.mpr]
        · have hs1 := sHex_one (k₀ + 1 : ℕ); rw [sHex_ofNat] at hs1; exact hs1.symm
        · ext P; simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.notMem_empty,
            iff_false, not_and]; intro hPS hns
          rcases (mem_compositionsExact.mp hPS.1) with ⟨hcomp, _⟩
          rcases exists_adj_of_connected_ne_singleton (hcomp.connected_part (mem_univ _))
            (P.mem_part_self.mpr (mem_univ (Fin.last 1))) hns with ⟨x, hxB, hadj⟩
          rw [honeycombGraph_adj_last_iff] at hadj
          have hxu : x = u.castSucc := Fin.ext (by dsimp [u]; omega)
          exact (lastTwoHexSeparated_succ_iff le_rfl P).mp hPS.2 (hxu ▸ hxB)
      · let w : Fin n := ⟨n - 2, by omega⟩
        have hadj_w : (honeycombGraph (n + 1)).Adj w.castSucc (Fin.last n) := by
          rw [honeycombGraph_adj_last_iff]; right; change (n - 2) + 2 = n; omega
        have hSep_n (Q : Finpartition (Finset.univ : Finset (Fin n))) :
            LastTwoHexSeparated n Q ↔ u ∉ Q.part w := by
          rw [lastTwoHexSeparated_def]; simp only [show 2 ≤ n by omega, exists_true_left]
          change Q.part w ≠ Q.part u ↔ u ∉ Q.part w
          refine ⟨fun hne hm ↦ hne ?_, fun hn' hq ↦ hn' (hq ▸ Q.mem_part_self.mpr (mem_univ _))⟩
          exact Q.eq_of_mem_parts (Q.part_mem.mpr (mem_univ _))
            (Q.part_mem.mpr (mem_univ _)) hm (Q.mem_part_self.mpr (mem_univ _))
        have hw_mem {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))}
            (hP : P ∈ @Finset.filter _ (fun P ↦ ¬pSingle P) (Classical.decPred _)
              (@Finset.filter _ (LastTwoHexSeparated (n + 1)) (Classical.decPred _)
                ((honeycombGraph (n + 1)).compositionsExact Finset.univ (k₀ + 1)))) :
            w.castSucc ∈ P.part (Fin.last n) := by
          rw [@Finset.mem_filter _ _ (Classical.decPred _),
            @Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hP
          rcases exists_adj_of_connected_ne_singleton
            (hP.1.1.1.connected_part (mem_univ (Fin.last n)))
            (P.mem_part_self.mpr (mem_univ _)) hP.2 with ⟨x, hxB, hadj⟩
          rw [honeycombGraph_adj_last_iff] at hadj; rcases hadj with h1 | h2
          · have hxu : x = u.castSucc := Fin.ext (by dsimp [u]; omega)
            exact False.elim (((lastTwoHexSeparated_succ_iff hn P).mp hP.1.2) (hxu ▸ hxB))
          · have hxw : x = w.castSucc := Fin.ext (by dsimp [w]; omega); exact hxw ▸ hxB
        refine Finset.card_bij (fun P _ ↦ restrictLast P) (fun P hP ↦ ?_)
          (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun Q hQ ↦ ?_)
        · have hwP := hw_mem hP
          rw [@Finset.mem_filter _ _ (Classical.decPred _),
            @Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hP
          have hc := card_parts_extendAttachLast w (restrictLast P)
          rw [extendAttachLast_restrictLast hwP] at hc
          rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact]
          refine ⟨⟨isComposition_restrictLast hP.1.1.1, hc.symm.trans hP.1.1.2⟩, ?_⟩
          rw [hSep_n, mem_part_restrictLast]; intro huw
          have hpart_w : P.part w.castSucc = P.part (Fin.last n) :=
            P.eq_of_mem_parts (P.part_mem.mpr (mem_univ _)) (P.part_mem.mpr (mem_univ _))
              (P.mem_part_self.mpr (mem_univ _)) hwP
          exact (lastTwoHexSeparated_succ_iff hn P).mp hP.1.2 (hpart_w ▸ huw)
        · exact (extendAttachLast_restrictLast (hw_mem hP₁)).symm.trans <|
            (congrArg (extendAttachLast w) heq).trans (extendAttachLast_restrictLast (hw_mem hP₂))
        · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hQ
          refine ⟨extendAttachLast w Q, ?_, restrictLast_extendAttachLast w Q⟩
          rw [@Finset.mem_filter _ _ (Classical.decPred _),
            @Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact]
          refine ⟨⟨⟨isComposition_extendAttachLast hQ.1.1 hadj_w,
            (card_parts_extendAttachLast w Q).trans hQ.1.2⟩, ?_⟩, ?_⟩
          · rw [lastTwoHexSeparated_succ_iff hn, part_extendAttachLast_last, Finset.mem_insert,
              Finset.mem_map]
            rintro (heq | ⟨a, ha, hau⟩)
            · exact Fin.castSucc_ne_last u heq
            · obtain rfl : a = u := Fin.castSucc_injective n hau; exact (hSep_n Q).mp hQ.2 ha
          · intro hsingle; change (extendAttachLast w Q).part (Fin.last n) = _ at hsingle
            rw [part_extendAttachLast_last] at hsingle
            have hw' : w.castSucc ∈ ({Fin.last n} : Finset (Fin (n + 1))) := hsingle ▸
              mem_insert_of_mem (mem_map_of_mem _ (Q.mem_part_self.mpr (mem_univ w)))
            exact Fin.castSucc_ne_last w (Finset.mem_singleton.mp hw')

/-- Two-variable linear recurrence $s_k(n + 1) = s_{k - 1}(n) + 2 s_k(n) - s_k(n - 1)$
for $n \ge 2$. -/
theorem sHex_recurrence {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    (sHex (n + 1) k : ℤ) = sHex n (k - 1) + 2 * sHex n k - sHex (n - 1) k := by
  have h1 := sHex_aux_recurrence (show 1 ≤ n by omega) k
  have h2 := dHex_eq_tHex_add_sHex (show 1 ≤ n by omega) (k - 1)
  have h3 := tHex_eq_dHex_pred hn (k - 1)
  have h4 := sHex_aux_recurrence (n := n - 1) (by omega) k
  rw [show n - 1 + 1 = n by omega] at h4; omega

/-- A honeycomb strip of length $1$ has zero divisions with separated last two hexagons. -/
theorem sHexTotal_one : sHexTotal 1 = 0 := by
  rw [sHexTotal_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one, sHex_one, sHex_one]

/-- A honeycomb strip of length $2$ has exactly one division with separated last two hexagons. -/
theorem sHexTotal_two : sHexTotal 2 = 1 := by
  have hd := dHexTotal_two; have hsum := dHexTotal_eq_tHexTotal_add_sHexTotal (n := 2) (by omega)
  have ht : tHexTotal 2 = 1 := (tHexTotal_eq_dHexTotal_pred le_rfl).trans dHexTotal_one; omega

private lemma sHexTotal_eq_sum_of_le {n M : ℕ} (h : n ≤ M) :
    sHexTotal n = ∑ k ∈ Finset.range (M + 1), sHex n k := by
  rw [sHexTotal_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot; exact sHex_eq_zero_of_lt (by omega)

private lemma sHexTotal_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    sHexTotal (n + 1) = dHexTotal n + sHexTotal n := by
  rw [sHexTotal_eq_sum_range]
  have hsum : ∑ k ∈ Finset.range (n + 2), sHex (n + 1) k =
      ∑ k ∈ Finset.range (n + 2), (dHex n ((k : ℤ) - 1) + sHex n k) :=
    Finset.sum_congr rfl fun k _ ↦ sHex_aux_recurrence hn k
  rw [hsum, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (n + 2), dHex n ((k : ℤ) - 1) = dHexTotal n := by
    rw [Finset.sum_range_succ', dHex_of_neg (by omega), add_zero, dHexTotal_eq_sum hn]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [h1, ← sHexTotal_eq_sum_of_le (M := n + 1) (by omega)]

/-- Total separated-end division count satisfies $s(n + 1) = 3 s(n) - s(n - 1)$ for $n \ge 2$. -/
theorem sHexTotal_recurrence {n : ℕ} (hn : 2 ≤ n) :
    sHexTotal (n + 1) = 3 * sHexTotal n - sHexTotal (n - 1) := by
  have h1 := sHexTotal_succ_eq (show 1 ≤ n by omega)
  have h2 := dHexTotal_eq_tHexTotal_add_sHexTotal (show 1 ≤ n by omega)
  have h3 := tHexTotal_eq_dHexTotal_pred hn
  have h4 := sHexTotal_succ_eq (n := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at h4; omega

private lemma fib_add_four_eq_three_mul_sub (m : ℕ) :
    Nat.fib (m + 4) = 3 * Nat.fib (m + 2) - Nat.fib m := by
  have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h2 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h3 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two; omega

/-- For $n \ge 1$, the number of divisions of a honeycomb strip of length $n$ with separated last
two hexagons equals the even-indexed Fibonacci number $F_{2n - 2}$. -/
theorem sHexTotal_eq_fib {n : ℕ} (hn : 1 ≤ n) : sHexTotal n = Nat.fib (2 * n - 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact sHexTotal_one
    · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
      · exact sHexTotal_two
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
        rw [sHexTotal_recurrence (by omega), ih m (by omega) (by omega),
          ih (m - 1) (by omega) (by omega), show 2 * (m + 1) - 2 = 2 * m - 4 + 4 by omega,
          show 2 * m - 2 = 2 * m - 4 + 2 by omega, show 2 * (m - 1) - 2 = 2 * m - 4 by omega,
          fib_add_four_eq_three_mul_sub (2 * m - 4)]

/-! ### 4. Recurrences and Odd-Fibonacci Theorem for Total Divisions -/

/-- Two-variable linear recurrence $d_k(n + 1) = d_{k - 1}(n) + 2 d_k(n) - d_k(n - 1)$
for $n \ge 1$ (under the paper's boundary convention $d_1(0) = 1$, `main.tex:350`). -/
theorem dHex_recurrence {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    (dHex (n + 1) k : ℤ) = dHex n (k - 1) + 2 * dHex n k - dHex (n - 1) k := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [show (1 + 1 : ℕ) = 2 by rfl, show (1 - 1 : ℕ) = 0 by rfl]
    have ht : tHex 2 k = dHex 1 k := tHex_eq_dHex_pred le_rfl k
    have hs : sHex 2 k = dHex 1 (k - 1) + sHex 1 k := sHex_aux_recurrence le_rfl k
    have hs1 : sHex 1 k = 0 := sHex_one k
    have hd2 : dHex 2 k = tHex 2 k + sHex 2 k := dHex_eq_tHex_add_sHex (n := 2) (by omega) k
    have hd2_check : dHex 2 k = dHex 1 (k - 1) + dHex 1 k := by omega
    rcases eq_or_ne k 1 with rfl | hk1
    · have h10 : dHex 1 0 = 0 := dHex_zero 1
      have h11 : dHex 1 1 = 1 := dHex_one 1
      have h01 : dHex 0 1 = 1 := dHex_zero_one
      omega
    · have h0k : dHex 0 k = 0 := dHex_zero_of_ne_one hk1
      rcases lt_trichotomy k 1 with hlt | h_eq | hgt
      · have h1km1 : dHex 1 (k - 1) = 0 := dHex_of_neg (by omega)
        have h1k : dHex 1 k = 0 := by
          rcases lt_or_eq_of_le (show k ≤ 0 by omega) with hk0 | rfl
          · exact dHex_of_neg hk0
          · exact dHex_zero 1
        omega
      · exact (hk1 h_eq).elim
      · have h1k : dHex 1 k = 0 := dHex_eq_zero_of_lt_of_pos le_rfl hgt
        omega
  · have h1 := dHex_eq_tHex_add_sHex (show 1 ≤ n + 1 by omega) k
    have h2 := tHex_eq_dHex_pred (n := n + 1) (by omega) k; rw [Nat.add_sub_cancel] at h2
    have h3 := sHex_aux_recurrence (show 1 ≤ n by omega) k
    have h4 := dHex_eq_tHex_add_sHex (show 1 ≤ n by omega) k
    have h5 := tHex_eq_dHex_pred hn2 k; omega

/-- Total honeycomb division count satisfies $d(n + 1) = 3 d(n) - d(n - 1)$ for $n \ge 2$. -/
theorem dHexTotal_recurrence {n : ℕ} (hn : 2 ≤ n) :
    dHexTotal (n + 1) = 3 * dHexTotal n - dHexTotal (n - 1) := by
  have h1 := dHexTotal_eq_tHexTotal_add_sHexTotal (show 1 ≤ n + 1 by omega)
  have h2 := tHexTotal_eq_dHexTotal_pred (n := n + 1) (by omega); rw [Nat.add_sub_cancel] at h2
  have h3 := sHexTotal_succ_eq (show 1 ≤ n by omega)
  have h4 := dHexTotal_eq_tHexTotal_add_sHexTotal (show 1 ≤ n by omega)
  have h5 := tHexTotal_eq_dHexTotal_pred hn
  omega

/-- For $n \ge 1$, the total number of divisions of a honeycomb strip of length $n$ equals the
odd-indexed Fibonacci number $F_{2n - 1}$. -/
theorem dHexTotal_eq_fib {n : ℕ} (hn : 1 ≤ n) : dHexTotal n = Nat.fib (2 * n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact dHexTotal_one
    · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
      · exact dHexTotal_two
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
        rw [dHexTotal_recurrence (by omega), ih m (by omega) (by omega),
          ih (m - 1) (by omega) (by omega), show 2 * (m + 1) - 1 = 2 * m - 3 + 4 by omega,
          show 2 * m - 1 = 2 * m - 3 + 2 by omega, show 2 * (m - 1) - 1 = 2 * m - 3 by omega,
          fib_add_four_eq_three_mul_sub (2 * m - 3)]

/-! ### 5. Closed Binomial Formulas -/

/-- For $1 \le k \le n$, the number of divisions of a honeycomb strip of length $n$ into exactly
$k$ connected pieces is $\binom{n + k - 2}{n - k}$. -/
theorem dHex_closed_form {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    dHex n k = (n + k - 2).choose (n - k) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    have hn : 1 ≤ n := hk.trans hkn
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [show n + 1 - 2 = n - 1 by omega, Nat.choose_self]; exact dHex_of_pos_one hn
    · rcases eq_or_lt_of_le hkn with rfl | hkn_lt
      · rw [Nat.sub_self, Nat.choose_zero_right]; exact dHex_self (by omega)
      · rcases eq_or_lt_of_le (show k ≤ n - 1 by omega) with hk_pred | hk_lt2
        · subst hk_pred
          have hrec := dHex_recurrence (n := n - 1) (by omega) ((n - 1 : ℕ) : ℤ)
          rw [show n - 1 + 1 = n by omega,
            show ((n - 1 : ℕ) : ℤ) - 1 = ((n - 2 : ℕ) : ℤ) by omega] at hrec
          have hd1 : dHex (n - 1) (n - 2 : ℕ) = 2 * n - 5 := by
            rw [ih (n - 1) (by omega) (by omega) (by omega),
              show n - 1 + (n - 2) - 2 = 2 * n - 5 by omega,
              show n - 1 - (n - 2) = 1 by omega, Nat.choose_one_right]
          have hd2 : dHex (n - 1) (n - 1 : ℕ) = 1 := dHex_self (by omega)
          have hd3 : dHex (n - 1 - 1) (n - 1 : ℕ) = 0 := dHex_eq_zero_of_lt (by omega) (by omega)
          rw [show n + (n - 1) - 2 = 2 * n - 3 by omega,
            show n - (n - 1) = 1 by omega, Nat.choose_one_right]; omega
        · have hrec := dHex_recurrence (n := n - 1) (by omega) (k : ℤ)
          rw [show n - 1 + 1 = n by omega, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
            show n - 1 - 1 = n - 2 by omega] at hrec
          have ih1 := ih (n - 1) (by omega) (k := k - 1) (by omega) (by omega)
          have ih2 := ih (n - 1) (by omega) (k := k) hk (by omega)
          have ih3 := ih (n - 2) (by omega) (k := k) hk (by omega)
          set a := n + k - 4; set b := n - k - 2
          rw [show n - 1 + (k - 1) - 2 = a by omega,
            show n - 1 - (k - 1) = b + 1 + 1 by omega] at ih1
          rw [show n - 1 + k - 2 = a + 1 by omega, show n - 1 - k = b + 1 by omega] at ih2
          rw [show n - 2 + k - 2 = a by omega, show n - 2 - k = b by omega] at ih3
          rw [show n + k - 2 = a + 1 + 1 by omega, show n - k = b + 1 + 1 by omega]
          have hp1 := Nat.choose_succ_succ' a b; have hp2 := Nat.choose_succ_succ' a (b + 1)
          have hp3 := Nat.choose_succ_succ' (a + 1) (b + 1); omega

/-- For $n \ge 2$ and $1 \le k \le n$, the number of divisions of a honeycomb strip of length $n$
into $k$ pieces with separated last two hexagons is $\binom{n + k - 3}{n - k}$. -/
theorem sHex_closed_form {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    sHex n k = (n + k - 3).choose (n - k) := by
  have hdecomp := dHex_eq_tHex_add_sHex (show 1 ≤ n by omega) k
  rw [tHex_eq_dHex_pred hn k, dHex_closed_form hk hkn] at hdecomp
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have hd0 : dHex (k - 1) (k : ℕ) = 0 := dHex_eq_zero_of_lt_of_pos (by omega) (by omega)
    rw [hd0, Nat.sub_self, Nat.choose_zero_right] at hdecomp
    rw [Nat.sub_self, Nat.choose_zero_right]; omega
  · rw [dHex_closed_form hk (by omega)] at hdecomp
    have hp := Nat.choose_succ_succ' (n + k - 3) (n - 1 - k)
    rw [show n + k - 2 = n + k - 3 + 1 by omega, show n - k = n - 1 - k + 1 by omega,
      show n - 1 + k - 2 = n + k - 3 by omega, hp] at hdecomp
    rw [show n - k = n - 1 - k + 1 by omega]; omega

/-! ### 6. Column Alternating Binomial Recurrence -/

private lemma second_diff_alternating_choose_sum (M : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ i * (M.choose i : ℤ) * (f i - 2 * f (i + 1) + f (i + 2)) =
      ∑ j ∈ Finset.range (M + 3), (-1 : ℤ) ^ j * ((M + 2).choose j : ℤ) * f j := by
  have hsplit : ∑ i ∈ Finset.range (M + 1),
      (-1 : ℤ) ^ i * (M.choose i : ℤ) * (f i - 2 * f (i + 1) + f (i + 2)) =
      (∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * (M.choose i : ℤ) * f i) +
      (∑ i ∈ Finset.range (M + 1), 2 * ((-1 : ℤ) ^ (i + 1) * (M.choose i : ℤ) * f (i + 1))) +
      (∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ (i + 2) * (M.choose i : ℤ) * f (i + 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ, pow_succ]; ring
  have hc1 : M.choose (M + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hc2 : M.choose (M + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hS1_ext : ∑ i ∈ Finset.range (M + 1), (-1 : ℤ) ^ i * (M.choose i : ℤ) * f i =
      ∑ j ∈ Finset.range (M + 1 + 1 + 1), (-1 : ℤ) ^ j * (M.choose j : ℤ) * f j := by
    symm; rw [Finset.sum_range_succ, Finset.sum_range_succ, hc1, hc2]; simp
  have hS2_ext : ∑ i ∈ Finset.range (M + 1),
        2 * ((-1 : ℤ) ^ (i + 1) * (M.choose i : ℤ) * f (i + 1)) =
      ∑ i ∈ Finset.range (M + 1 + 1),
        2 * ((-1 : ℤ) ^ (i + 1) * (M.choose i : ℤ) * f (i + 1)) := by
    symm; rw [Finset.sum_range_succ, hc1]; simp
  rw [hsplit, hS1_ext, hS2_ext, show M + 3 = M + 1 + 1 + 1 from rfl,
    show M + 2 = M + 1 + 1 from rfl, Finset.sum_range_succ' _ (M + 1 + 1),
    Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' _ (M + 1),
    Finset.sum_range_succ' _ (M + 1 + 1), Finset.sum_range_succ' _ (M + 1)]
  simp only [zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, Nat.cast_add]
  have hcomb : ∀ r ∈ Finset.range (M + 1),
      (-1 : ℤ) ^ (r + 1 + 1) * (M.choose (r + 1 + 1) : ℤ) * f (r + 1 + 1) +
        2 * ((-1 : ℤ) ^ (r + 1 + 1) * (M.choose (r + 1) : ℤ) * f (r + 1 + 1)) +
        (-1 : ℤ) ^ (r + 2) * (M.choose r : ℤ) * f (r + 2) =
      (-1 : ℤ) ^ (r + 1 + 1) * (((M + 1 + 1).choose (r + 1 + 1) : ℕ) : ℤ) * f (r + 1 + 1) := by
    intro r _; have hp1 := Nat.choose_succ_succ' M r; have hp2 := Nat.choose_succ_succ' M (r + 1)
    have hp3 := Nat.choose_succ_succ' (M + 1) (r + 1)
    have hchoose_z : (((M + 1 + 1).choose (r + 1 + 1) : ℕ) : ℤ) =
        (M.choose (r + 1 + 1) : ℤ) + 2 * (M.choose (r + 1) : ℤ) + (M.choose r : ℤ) := by omega
    rw [hchoose_z, show r + 1 + 1 = r + 2 from rfl]; ring
  have hsum_eq :
      (∑ r ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ (r + 1 + 1) * (M.choose (r + 1 + 1) : ℤ) * f (r + 1 + 1)) +
      (∑ r ∈ Finset.range (M + 1),
        2 * ((-1 : ℤ) ^ (r + 1 + 1) * (M.choose (r + 1) : ℤ) * f (r + 1 + 1))) +
      (∑ r ∈ Finset.range (M + 1), (-1 : ℤ) ^ (r + 2) * (M.choose r : ℤ) * f (r + 2)) =
      ∑ r ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ (r + 1 + 1) * (((M + 1 + 1).choose (r + 1 + 1) : ℕ) : ℤ) * f (r + 1 + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hcomb
  linear_combination hsum_eq

/-- Column alternating binomial recurrence
$\sum_{j=0}^{2k - 1} (-1)^j \binom{2k - 1}{j} d_k(n - j) = 0$ for all $k \ge 1$ and $2k - 1 \le n$
(the full non-negative index range under the paper's boundary convention $d_1(0) = 1$,
`main.tex:350`). -/
theorem dHex_binom_recurrence {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k - 1 ≤ n) :
    ∑ j ∈ Finset.range (2 * k),
      (-1 : ℤ) ^ j * ((2 * k - 1).choose j : ℤ) * (dHex (n - j) k : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  induction m generalizing n with
  | zero =>
    rw [show 2 * (0 + 1) = 2 from rfl, show 2 * (0 + 1) - 1 = 1 from rfl,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : dHex n (1 : ℕ) = 1 := dHex_one n
    have h1 : dHex (n - 1) (1 : ℕ) = 1 := dHex_one (n - 1)
    change (-1 : ℤ) ^ 0 * (Nat.choose 1 0 : ℤ) * (dHex n (1 : ℕ) : ℤ) +
      (-1 : ℤ) ^ 1 * (Nat.choose 1 1 : ℤ) * (dHex (n - 1) (1 : ℕ) : ℤ) = 0
    rw [h0, h1]; norm_num
  | succ m ih =>
    let M := 2 * m + 1; let f : ℕ → ℤ := fun j ↦ (dHex (n - j) ((m : ℤ) + 2) : ℤ)
    have hM2 : 2 * (m + 1 + 1) - 1 = M + 2 := by dsimp [M]; omega
    have hM3 : 2 * (m + 1 + 1) = M + 3 := by dsimp [M]; omega
    have hm2 : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    simp only [hm2]
    change ∑ j ∈ Finset.range (2 * (m + 1 + 1)),
      (-1 : ℤ) ^ j * (((2 * (m + 1 + 1) - 1).choose j : ℕ) : ℤ) * f j = 0
    rw [hM2, hM3, ← second_diff_alternating_choose_sum M f]
    have hstep : ∑ i ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ i * (M.choose i : ℤ) * (f i - 2 * f (i + 1) + f (i + 2)) =
        ∑ i ∈ Finset.range (2 * (m + 1)),
          (-1 : ℤ) ^ i * (((2 * (m + 1) - 1).choose i : ℕ) : ℤ) *
            (dHex (n - 1 - i) ((m + 1 : ℕ) : ℤ) : ℤ) := by
      rw [show M + 1 = 2 * (m + 1) by dsimp [M]; omega]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      have hrec := dHex_recurrence (n := n - 1 - i) (by omega) ((m : ℤ) + 2)
      rw [show n - 1 - i + 1 = n - i by omega,
        show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring, ← hm1] at hrec
      have hdiff : f i - 2 * f (i + 1) + f (i + 2) =
          (dHex (n - 1 - i) ((m + 1 : ℕ) : ℤ) : ℤ) := by
        change (dHex (n - i) ((m : ℤ) + 2) : ℤ) - 2 * dHex (n - (i + 1)) ((m : ℤ) + 2) +
          dHex (n - (i + 2)) ((m : ℤ) + 2) = _
        rw [show n - (i + 1) = n - 1 - i by omega, show n - (i + 2) = n - 1 - i - 1 by omega]
        omega
      rw [hdiff, show 2 * (m + 1) - 1 = M by dsimp [M]; omega]
    rw [hstep]; exact ih (n := n - 1) (by omega)

/-! ### 7. Combinatorial Consequences and `P_n^2` Graph Compositions -/

/-- Double-counting the divisions of a honeycomb strip of length $n \ge 1$ by number of pieces
yields the diagonal binomial identity $\sum_{k=1}^n \binom{n + k - 2}{n - k} = F_{2n - 1}$. -/
theorem sum_choose_eq_fib_odd {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (n + k - 2).choose (n - k) = Nat.fib (2 * n - 1) := by
  rw [← dHexTotal_eq_fib hn, dHexTotal_eq_sum hn]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hd0 : dHex n (0 : ℕ) = 0 := dHex_of_pos_zero hn
  rw [hrange, Finset.sum_insert (by simp), hd0, zero_add]
  exact Finset.sum_congr rfl fun k hk ↦
    (dHex_closed_form (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).symm

private lemma hexTotal_step {k : ℕ} (hk : 1 ≤ k) :
    tHexTotal (k + 1) = tHexTotal k + sHexTotal k ∧
      sHexTotal (k + 1) = tHexTotal k + 2 * sHexTotal k ∧
      dHexTotal (k + 1) = 2 * tHexTotal k + 3 * sHexTotal k := by
  have hd := dHexTotal_eq_tHexTotal_add_sHexTotal hk
  have ht1 : tHexTotal (k + 1) = dHexTotal k :=
    tHexTotal_eq_dHexTotal_pred (n := k + 1) (by omega)
  have hs := sHexTotal_succ_eq hk
  have hd1 := dHexTotal_eq_tHexTotal_add_sHexTotal (show 1 ≤ k + 1 by omega)
  omega

/-- Gluing decomposition for total division counts of two honeycomb strips of lengths
$n, m \ge 2$. -/
theorem dHexTotal_gluing {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    dHexTotal (n + m) =
      dHexTotal n * dHexTotal m + 4 * sHexTotal n * sHexTotal m + tHexTotal n * tHexTotal m +
        2 * sHexTotal n * tHexTotal m + 2 * tHexTotal n * sHexTotal m := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩; clear hm
  induction r generalizing n with
  | zero =>
    rw [Nat.zero_add, show n + 2 = n + 1 + 1 from rfl, dHexTotal_two, sHexTotal_two,
      (tHexTotal_eq_dHexTotal_pred le_rfl).trans dHexTotal_one]
    have hdn := dHexTotal_eq_tHexTotal_add_sHexTotal (show 1 ≤ n by omega)
    have ⟨htn1, hsn1, _⟩ := hexTotal_step (k := n) (by omega)
    have ⟨_, _, hdn2⟩ := hexTotal_step (k := n + 1) (by omega); omega
  | succ r ih =>
    rw [show n + (r + 1 + 2) = (n + 1) + (r + 2) by omega, ih (n := n + 1) (by omega)]
    have hdn := dHexTotal_eq_tHexTotal_add_sHexTotal (show 1 ≤ n by omega)
    have hdm := dHexTotal_eq_tHexTotal_add_sHexTotal (show 1 ≤ r + 2 by omega)
    have ⟨htn1, hsn1, hdn1⟩ := hexTotal_step (k := n) (by omega)
    have ⟨htm1, hsm1, hdm1⟩ := hexTotal_step (k := r + 2) (by omega)
    rw [show r + 1 + 2 = (r + 2) + 1 by omega, hdn1, htn1, hsn1, hdm1, htm1, hsm1, hdn, hdm]; ring

private lemma fib_two_mul_eq_two_mul_add {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib (2 * k) = 2 * Nat.fib (2 * k - 2) + Nat.fib (2 * k - 3) := by
  have h1 := Nat.fib_add_two (n := 2 * k - 3); have h2 := Nat.fib_add_two (n := 2 * k - 2)
  rw [show 2 * k - 3 + 1 = 2 * k - 2 by omega, show 2 * k - 3 + 2 = 2 * k - 1 by omega] at h1
  rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, show 2 * k - 2 + 2 = 2 * k by omega] at h2; omega

/-- Fibonacci addition identity $F_{2n + 2m - 1} = F_{2n - 1} F_{2m - 1} + F_{2n} F_{2m}$
for $n, m \ge 1$, deduced for $n, m \ge 2$ from honeycomb strip gluing. -/
theorem fib_two_mul_add_sub_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nat.fib (2 * n + 2 * m - 1) =
      Nat.fib (2 * n - 1) * Nat.fib (2 * m - 1) + Nat.fib (2 * n) * Nat.fib (2 * m) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h := Nat.fib_add_two (n := 2 * m - 1)
    rw [show 2 * 1 + 2 * m - 1 = 2 * m - 1 + 2 by omega, h,
      show 2 * m - 1 + 1 = 2 * m by omega, show 2 * 1 - 1 = 1 from rfl,
      show 2 * 1 = 2 from rfl, Nat.fib_one, Nat.fib_two]; ring
  · rcases eq_or_lt_of_le hm with rfl | hm2
    · have h := Nat.fib_add_two (n := 2 * n - 1)
      rw [show 2 * n + 2 * 1 - 1 = 2 * n - 1 + 2 by omega, h,
        show 2 * n - 1 + 1 = 2 * n by omega, show 2 * 1 - 1 = 1 from rfl,
        show 2 * 1 = 2 from rfl, Nat.fib_one, Nat.fib_two]; ring
    · have hglue := dHexTotal_gluing (show 2 ≤ n by omega) (show 2 ≤ m by omega)
      rw [dHexTotal_eq_fib (by omega), show 2 * (n + m) - 1 = 2 * n + 2 * m - 1 by omega,
        dHexTotal_eq_fib hn, dHexTotal_eq_fib hm, sHexTotal_eq_fib hn, sHexTotal_eq_fib hm,
        tHexTotal_eq_dHexTotal_pred (by omega), tHexTotal_eq_dHexTotal_pred (by omega),
        dHexTotal_eq_fib (by omega), dHexTotal_eq_fib (by omega),
        show 2 * (n - 1) - 1 = 2 * n - 3 by omega,
        show 2 * (m - 1) - 1 = 2 * m - 3 by omega] at hglue
      rw [hglue, fib_two_mul_eq_two_mul_add hn2, fib_two_mul_eq_two_mul_add hm2]; ring

/-- For $1 \le k \le n$, the square of the $n$-vertex path graph `(pathGraph n).square` has
$\binom{n + k - 2}{n - k}$ compositions into $k$ connected components. -/
theorem card_compositionsExact_pathGraph_square {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    #(((SimpleGraph.pathGraph n).square).compositionsExact Finset.univ k) =
      (n + k - 2).choose (n - k) := by
  rw [← honeycombGraph_def n, ← dHex_ofNat (hk.trans hkn) k]; exact dHex_closed_form hk hkn

/-- For $n \ge 1$, the total number of compositions of `(pathGraph n).square` is $F_{2n - 1}$. -/
theorem card_compositions_pathGraph_square {n : ℕ} (hn : 1 ≤ n) :
    #(((SimpleGraph.pathGraph n).square).compositions Finset.univ) = Nat.fib (2 * n - 1) := by
  rw [← honeycombGraph_def n, ← dHexTotal_def n]; exact dHexTotal_eq_fib hn

end Papers.arxiv_2304_12121
