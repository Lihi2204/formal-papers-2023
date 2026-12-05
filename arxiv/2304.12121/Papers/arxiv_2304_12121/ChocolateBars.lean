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
import Mathlib.Tactic.Tauto

/-!
# Recurrences and Column Identities for Chocolate Bar Divisions

This module formalizes Brown's coupled recurrence system and the column recurrences and
closed-form identities on the division numbers $r_k(n)$, $q_k(n)$, $t_k(n)$, and $r(n)$ of
$2 \times n$ rectangular strips ("chocolate bars") under standard Lean axioms.

## Main declarations

- **Brown's recurrence system**: `tRect_recurrence_eq_rRect`, `tRect_recurrence`,
  `qRect_recurrence`, `rRect_step_recurrence`, `brown_recurrence`.
- **Eliminated recurrences and total counts**: `rRect_recurrence`, `rRect_two_values`,
  `rRectTotal_zero`, `rRectTotal_one`, `rRectTotal_two`, `rRectTotal_recurrence`,
  `rRectTotal_three`.
- **Small-$k$ recurrences and hexagonal closed form**: `rRect_k_one_recurrence`,
  `rRect_two_inhomogeneous_recurrence`, `rRect_k_two_recurrence`, `rRect_two_closed_form`.
- **Column alternating binomial recurrence**: `rRect_binom_recurrence`.

## Source correspondence

Corresponds to Section 2 (`main.tex` lines 131–133 and 283–301, `\label{tm:Brown}`,
`\label{eq:r_k(n)}`, `\label{eq:r(n)}`) and Section 3 (`main.tex` lines 566–682 and 763–773,
`\label{eq:r_1(n)}`, `\label{eq:r_2(n)}`, `\label{tm:binom recursion r_k(n)}`) of
`main.tex` (`arXiv:2304.12121v1`).

## Formalization notes

See `README.md#formalization-notes` for boundary index thresholds (`2 * k ≤ n` in
`rRect_binom_recurrence`, `2 ≤ n` in `rRect_recurrence` and `rRectTotal_recurrence`, and
`3 ≤ n` in `rRect_k_two_recurrence`).
-/

public section

namespace Papers.arxiv_2304_12121

open Finset SimpleGraph

/-! ### 1. Partition Extension Helpers and Connectedness Lemmas -/

private theorem card_eq_of_inv {α β : Type*} {s : Finset α} {t : Finset β}
    (f : α → β) (g : β → α)
    (hf : ∀ a ∈ s, f a ∈ t) (hgf : ∀ a ∈ s, g (f a) = a)
    (hg : ∀ b ∈ t, g b ∈ s) (hfg : ∀ b ∈ t, f (g b) = b) : #s = #t :=
  Finset.card_bij (fun a _ ↦ f a) hf
    (fun a₁ ha₁ a₂ ha₂ h ↦ by rw [← hgf a₁ ha₁, ← hgf a₂ ha₂, h])
    (fun b hb ↦ ⟨g b, hg b hb, hfg b hb⟩)

private theorem card_split_pred {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #s = #(s.filter p) + #(s.filter fun x ↦ ¬p x) :=
  (Finset.card_filter_add_card_filter_not p).symm

private theorem card_filter_filter_comm {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    #((s.filter p).filter q) =
      #(@Finset.filter _ (fun x ↦ q x ∧ p x) (Classical.decPred _) s) := by
  congr 1; ext x
  rw [Finset.mem_filter, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _)]
  tauto

private theorem card_filter_and_true {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    #(s.filter p) = #(@Finset.filter _ (fun x ↦ p x ∧ True) (Classical.decPred _) s) := by
  congr 1; ext x; rw [Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _), and_true]

private theorem filter_true_classical {α : Type*} (s : Finset α) :
    @Finset.filter _ (fun _ ↦ True) (Classical.decPred _) s = s := by
  ext x; simp

private def adjoinToPart {α : Type*} [DecidableEq α] {s t c : Finset α}
    (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts)
    (hst : Disjoint s t) (hc : s ∪ t = c) : Finpartition c where
  parts := insert (B ∪ t) (P.parts.erase B)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
    rcases hX with rfl | ⟨hXB, hXp⟩ <;> rcases hY with rfl | ⟨hYB, hYp⟩
    · exact (hXY rfl).elim
    · exact Finset.disjoint_union_left.mpr ⟨P.disjoint hB hYp (Ne.symm hYB),
        Finset.disjoint_left.mpr fun x hx hxy ↦ Finset.disjoint_left.mp hst (P.le hYp hxy) hx⟩
    · exact Finset.disjoint_union_right.mpr ⟨P.disjoint hXp hB hXB,
        Finset.disjoint_left.mpr fun x hx hxy ↦ Finset.disjoint_left.mp hst (P.le hXp hx) hxy⟩
    · exact P.disjoint hXp hYp hXY
  sup_parts := by
    rw [Finset.sup_insert, id_eq]
    calc
      (B ∪ t) ∪ (P.parts.erase B).sup id = (B ∪ (P.parts.erase B).sup id) ∪ t := by ac_rfl
      _ = (insert B (P.parts.erase B)).sup id ∪ t := by rw [Finset.sup_insert, id_eq]
      _ = P.parts.sup id ∪ t := by rw [Finset.insert_erase hB]
      _ = c := by rw [P.sup_parts]; exact hc
  bot_notMem h := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase] at h
    rcases h with hBe | ⟨_, hp⟩
    · exact (P.nonempty_of_mem_parts hB).ne_empty (Finset.union_eq_empty.mp hBe.symm).1
    · exact P.empty_notMem_parts hp

private theorem parts_adjoinToPart {α : Type*} [DecidableEq α] {s t c : Finset α}
    (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) (hst : Disjoint s t) (hc : s ∪ t = c) :
    (adjoinToPart P hB hst hc).parts = insert (B ∪ t) (P.parts.erase B) := rfl

private theorem card_adjoinToPart {α : Type*} [DecidableEq α] {s t c : Finset α}
    (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) (hst : Disjoint s t) (hc : s ∪ t = c) :
    #(adjoinToPart P hB hst hc).parts = #P.parts := by
  rw [parts_adjoinToPart]
  have hnotMem : B ∪ t ∉ P.parts.erase B := fun hmem ↦ by
    rcases P.nonempty_of_mem_parts hB with ⟨x, hx⟩
    exact Finset.ne_of_mem_erase hmem
      (P.eq_of_mem_parts (Finset.mem_of_mem_erase hmem) hB (Finset.mem_union_left _ hx) hx)
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_erase_of_mem hB]
  exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨B, hB⟩)

private theorem restrict_extend_eq {α : Type*} [DecidableEq α] {s t c : Finset α}
    (P : Finpartition s) (ht : t ≠ ⊥) (hst : Disjoint s t) (hc : s ∪ t = c) (hs : s ≤ c) :
    (P.extend ht hst hc).restrict hs = P := by
  ext D
  simp only [Finpartition.parts_restrict, Finpartition.extend_parts, Finset.bot_eq_empty,
    Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
  refine ⟨?_, fun hDp ↦ ⟨P.ne_empty hDp, D, Or.inr hDp, Finset.inter_eq_left.mpr (P.le hDp)⟩⟩
  rintro ⟨hne, X, rfl | hXp, rfl⟩
  · exact (hne (Finset.disjoint_iff_inter_eq_empty.mp hst.symm)).elim
  · rwa [Finset.inter_eq_left.mpr (P.le hXp)]

private theorem restrict_adjoinToPart_eq {α : Type*} [DecidableEq α] {s t c : Finset α}
    (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts)
    (hst : Disjoint s t) (hc : s ∪ t = c) (hs : s ≤ c) :
    (adjoinToPart P hB hst hc).restrict hs = P := by
  ext D
  simp only [Finpartition.parts_restrict, parts_adjoinToPart, Finset.bot_eq_empty,
    Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
  have hBs : (B ∪ t) ∩ s = B := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (P.le hB),
      Finset.disjoint_iff_inter_eq_empty.mp hst.symm, Finset.union_empty]
  constructor
  · rintro ⟨_, X, rfl | ⟨_, hXp⟩, rfl⟩
    · rwa [hBs]
    · rwa [Finset.inter_eq_left.mpr (P.le hXp)]
  · intro hDp
    refine ⟨P.ne_empty hDp, ?_⟩
    by_cases hDB : D = B
    · exact ⟨B ∪ t, Or.inl rfl, hDB ▸ hBs⟩
    · exact ⟨D, Or.inr ⟨hDB, hDp⟩, Finset.inter_eq_left.mpr (P.le hDp)⟩

private theorem part_extend_of_mem_right {α : Type*} [DecidableEq α] {s t c : Finset α}
    (P : Finpartition s) (ht : t ≠ ⊥) (hst : Disjoint s t) (hc : s ∪ t = c)
    {u : α} (hu : u ∈ t) : (P.extend ht hst hc).part u = t :=
  (P.extend ht hst hc).part_eq_of_mem (Finset.mem_insert_self _ _) hu

private theorem part_adjoinToPart_of_mem_right {α : Type*} [DecidableEq α] {s t c : Finset α}
    (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts)
    (hst : Disjoint s t) (hc : s ∪ t = c) {u : α} (hu : u ∈ t) :
    (adjoinToPart P hB hst hc).part u = B ∪ t :=
  (adjoinToPart P hB hst hc).part_eq_of_mem (Finset.mem_insert_self _ _)
    (Finset.mem_union_right _ hu)

private theorem part_copy {α : Type*} [DecidableEq α] {a b : Finset α}
    (P : Finpartition a) (h : a = b) {x : α} (hx : x ∈ a) : (P.copy h).part x = P.part x :=
  (P.copy h).part_eq_of_mem (P.part_mem.mpr hx) (P.mem_part_self.mpr hx)

private theorem eq_extend_of_inter_eq_empty {α : Type*} [DecidableEq α] {s t c : Finset α}
    {P : Finpartition c} {C : Finset α} (hC : C ∈ P.parts) (htC : t ⊆ C)
    (ht : t ≠ ⊥) (hst : Disjoint s t) (hc : s ∪ t = c) (hs : s ≤ c) (hempty : C ∩ s = ∅) :
    P = (P.restrict hs).extend ht hst hc := by
  have hCt : C = t := Finset.Subset.antisymm (fun x hx ↦
    (Finset.mem_union.mp (hc ▸ P.le hC hx)).resolve_left fun hxs ↦
      absurd (Finset.mem_inter.mpr ⟨hx, hxs⟩) (by simp [hempty])) htC
  subst hCt; ext D
  simp only [Finpartition.extend_parts, Finpartition.parts_restrict, Finset.bot_eq_empty,
    Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
  constructor
  · intro hDp
    by_cases hDt : D = C
    · exact Or.inl hDt
    · refine Or.inr ⟨P.ne_empty hDp, D, hDp, Finset.inter_eq_left.mpr fun x hx ↦ ?_⟩
      exact (Finset.mem_union.mp (hc ▸ P.le hDp hx)).resolve_right fun hxt ↦
        absurd (P.eq_of_mem_parts hDp hC hx hxt) hDt
  · rintro (rfl | ⟨hne, X, hXp, rfl⟩)
    · exact hC
    · have hXt : X ≠ C := fun h ↦ by subst h; exact hne hempty
      have hXs : X ⊆ s := fun x hx ↦
        (Finset.mem_union.mp (hc ▸ P.le hXp hx)).resolve_right fun hxt ↦
          absurd (P.eq_of_mem_parts hXp hC hx hxt) hXt
      rwa [Finset.inter_eq_left.mpr hXs]

private theorem inter_mem_restrict_parts {α : Type*} [DecidableEq α] {s c : Finset α}
    {P : Finpartition c} {C : Finset α} (hC : C ∈ P.parts) (hs : s ≤ c)
    (hne : C ∩ s ≠ ∅) : C ∩ s ∈ (P.restrict hs).parts := by
  rw [Finpartition.parts_restrict]
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨C, hC, rfl⟩⟩

private theorem eq_adjoinToPart_of_inter_ne_empty {α : Type*} [DecidableEq α] {s t c : Finset α}
    {P : Finpartition c} {C : Finset α} (hC : C ∈ P.parts) (htC : t ⊆ C)
    (hst : Disjoint s t) (hc : s ∪ t = c) (hs : s ≤ c) (hne : C ∩ s ≠ ∅) :
    P = adjoinToPart (P.restrict hs) (inter_mem_restrict_parts hC hs hne) hst hc := by
  have hCeq : (C ∩ s) ∪ t = C := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hx ↦ hx.elim And.left (fun hxt ↦ htC hxt), fun hx ↦ ?_⟩
    rcases Finset.mem_union.mp (hc ▸ P.le hC hx) with hxs | hxt
    · exact Or.inl ⟨hx, hxs⟩
    · exact Or.inr hxt
  ext D
  simp only [parts_adjoinToPart, Finpartition.parts_restrict, Finset.bot_eq_empty,
    Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
  constructor
  · intro hDp
    by_cases hDC : D = C
    · exact Or.inl (hDC.trans hCeq.symm)
    · have hDs : D ⊆ s := fun x hx ↦
        (Finset.mem_union.mp (hc ▸ P.le hDp hx)).resolve_right fun hxt ↦
          absurd (P.eq_of_mem_parts hDp hC hx (htC hxt)) hDC
      have hneBC : D ≠ C ∩ s := fun h ↦ by
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨z, hz⟩
        exact hDC (P.eq_of_mem_parts hDp hC (h ▸ hz) (Finset.mem_of_mem_inter_left hz))
      exact Or.inr ⟨hneBC, P.ne_empty hDp, D, hDp, Finset.inter_eq_left.mpr hDs⟩
  · rintro (rfl | ⟨hneBC, _, X, hXp, rfl⟩)
    · rwa [hCeq]
    · have hXC : X ≠ C := fun h ↦ hneBC (congrArg (· ∩ s) h)
      have hXs : X ⊆ s := fun x hx ↦
        (Finset.mem_union.mp (hc ▸ P.le hXp hx)).resolve_right fun hxt ↦
          absurd (P.eq_of_mem_parts hXp hC hx (htC hxt)) hXC
      rwa [Finset.inter_eq_left.mpr hXs]

private theorem connected_induce_insert_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {v u : V} (hA : (G.induce (A : Set V)).Connected)
    (hv : v ∈ A) (hadj : G.Adj v u) :
    (G.induce ((insert u A : Finset V) : Set V)).Connected := by
  have hv' : v ∈ ((insert u A : Finset V) : Set V) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv)
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨v, hv'⟩⟩⟩
  let embSub : G.induce (A : Set V) →g G.induce ((insert u A : Finset V) : Set V) :=
    { toFun := fun z ↦ ⟨z.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem z.2)⟩
      map_rel' := fun h ↦ h }
  have hreach (z : ((insert u A : Finset V) : Set V)) :
      (G.induce ((insert u A : Finset V) : Set V)).Reachable ⟨v, hv'⟩ z := by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp z.2) with hzu | hzA
    · have hu_adj : (G.induce ((insert u A : Finset V) : Set V)).Adj ⟨v, hv'⟩ z := by
        change G.Adj v z.1; rwa [hzu]
      exact hu_adj.reachable
    · exact Reachable.map embSub (hA ⟨v, hv⟩ ⟨z.1, hzA⟩)
  exact (hreach x).symm.trans (hreach y)

private theorem connected_induce_singleton {V : Type*} {G : SimpleGraph V} (u : V) :
    (G.induce (({u} : Finset V) : Set V)).Connected := by
  refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u, by simp⟩⟩⟩
  obtain rfl : a = b := Subtype.ext (by
    have ha := Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)
    have hb := Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)
    exact ha.trans hb.symm)
  rfl

private theorem exists_adj_of_connected_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A T : Finset V} (hconn : (G.induce ((A ∪ T : Finset V) : Set V)).Connected)
    (hA : A.Nonempty) (hT : T.Nonempty) (hdisj : Disjoint A T) :
    ∃ x ∈ A, ∃ y ∈ T, G.Adj x y := by
  rcases hA with ⟨a, ha⟩; rcases hT with ⟨t, ht⟩
  have ha' : a ∈ ((A ∪ T : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left _ ha)
  have ht' : t ∈ ((A ∪ T : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_right _ ht)
  rcases hconn ⟨a, ha'⟩ ⟨t, ht'⟩ with ⟨w⟩
  have hwalk : ∀ {p q : ((A ∪ T : Finset V) : Set V)}
      (_ : (G.induce ((A ∪ T : Finset V) : Set V)).Walk p q),
      p.1 ∈ A → q.1 ∉ A → ∃ x ∈ A, ∃ y ∈ T, G.Adj x y := by
    intro p q wk; induction wk with
    | nil => intro hp hq; exact (hq hp).elim
    | @cons p r q hadj wk' ih =>
      intro hp hq
      by_cases hr : r.1 ∈ A
      · exact ih hr hq
      · exact ⟨p.1, hp, r.1, (Finset.mem_union.mp (Finset.mem_coe.mp r.2)).resolve_left hr, hadj⟩
  exact hwalk w ha (Finset.disjoint_right.mp hdisj ht)

private theorem isComposition_extend_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s t c : Finset V} (Q : Finpartition s) (ht : t ≠ ⊥) (hst : Disjoint s t) (hc : s ∪ t = c) :
    G.IsComposition (Q.extend ht hst hc) ↔
      G.IsComposition Q ∧ (G.induce (t : Set V)).Connected := by
  simp only [isComposition_iff, Finpartition.extend_parts, Finset.forall_mem_insert, and_comm]

private theorem isComposition_adjoinToPart {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s t c : Finset V} {Q : Finpartition s} {B : Finset V} (hB : B ∈ Q.parts)
    (hst : Disjoint s t) (hc : s ∪ t = c) (hQ : G.IsComposition Q)
    (hBt : (G.induce ((B ∪ t : Finset V) : Set V)).Connected) :
    G.IsComposition (adjoinToPart Q hB hst hc) := by
  rw [isComposition_iff, parts_adjoinToPart, Finset.forall_mem_insert]
  exact ⟨hBt, fun D hD ↦ hQ D (Finset.mem_of_mem_erase hD)⟩

private theorem isComposition_copy_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : Finset V} (P : Finpartition a) (h : a = b) :
    G.IsComposition (P.copy h) ↔ G.IsComposition P := by
  simp only [isComposition_iff, Finpartition.copy_parts]

private theorem part_u_inter_eq_empty_of_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s c : Finset V} {u v : V} (hu : u ∉ s) (hc : s ∪ {u} = c)
    {P : Finpartition c} (hcomp : G.IsComposition P) (hvP : v ∉ P.part u)
    (hadj_part : ∀ x ∈ P.part u ∩ s, G.Adj x u → x = v) :
    P.part u ∩ s = ∅ := by
  have hsu : Disjoint s ({u} : Finset V) := Finset.disjoint_singleton_right.mpr hu
  have hu_c : u ∈ c := hc ▸ Finset.mem_union_right _ (Finset.mem_singleton_self u)
  by_contra hne
  have hunion : (P.part u ∩ s) ∪ {u} = P.part u := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun hz ↦ hz.elim And.left (fun hzu ↦ hzu.symm ▸ P.mem_part_self.mpr hu_c), fun hz ↦ ?_⟩
    by_cases hzs : z ∈ s
    · exact Or.inl ⟨hz, hzs⟩
    · exact Or.inr (Finset.mem_singleton.mp ((Finset.mem_union.mp
        (hc ▸ P.le (P.part_mem.mpr hu_c) hz)).resolve_left hzs))
  have hconn : (G.induce (((P.part u ∩ s) ∪ {u} : Finset V) : Set V)).Connected := by
    rw [hunion]; exact hcomp.connected_part hu_c
  rcases exists_adj_of_connected_union hconn (Finset.nonempty_iff_ne_empty.mpr hne)
    ⟨u, Finset.mem_singleton_self u⟩ (Disjoint.mono_left Finset.inter_subset_right hsu)
    with ⟨x, hxA, y, hyu, hadj_xy⟩
  rw [Finset.mem_singleton.mp hyu] at hadj_xy
  exact hvP (hadj_part x hxA hadj_xy ▸ (Finset.mem_inter.mp hxA).1)

private theorem isComposition_restrict_single_boundary {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s c : Finset V} {u v : V} (hu : u ∉ s) (hc : s ∪ {u} = c) (hs : s ≤ c)
    (hadj : ∀ x ∈ s, G.Adj x u ↔ x = v)
    {P : Finpartition c} (hcomp : G.IsComposition P) : G.IsComposition (P.restrict hs) := by
  have herase : c.erase u = s := by
    ext x; simp only [Finset.mem_erase, ← hc, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun ⟨hne, hx⟩ ↦ hx.resolve_right hne,
      fun hxs ↦ ⟨fun hxu ↦ hu (hxu ▸ hxs), Or.inl hxs⟩⟩
  have h' : G.IsComposition (P.restrict (Finset.erase_subset u c)) := by
    refine hcomp.restrict_erase_of_isClique_inter fun B hB a ha b hb hab ↦ ?_
    have has : a ∈ s := (Finset.mem_union.mp (hc ▸ P.le hB ha.1)).resolve_right
      fun hau ↦ G.ne_of_adj ha.2 (Finset.mem_singleton.mp hau).symm
    have hbs : b ∈ s := (Finset.mem_union.mp (hc ▸ P.le hB hb.1)).resolve_right
      fun hbu ↦ G.ne_of_adj hb.2 (Finset.mem_singleton.mp hbu).symm
    exact absurd (((hadj a has).mp ha.2.symm).trans ((hadj b hbs).mp hb.2.symm).symm) hab
  exact fun C hC ↦ h' C (by simpa only [Finpartition.parts_restrict, herase] using hC)

private theorem card_filter_compositions_adjoin_vertex {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s c : Finset V} {u v : V} (hu : u ∉ s) (hv : v ∈ s)
    (hc : s ∪ {u} = c) (hs : s ≤ c) (hadj_vu : G.Adj v u)
    (Φ : Finpartition c → Prop) (Φ₀ : Finpartition s → Prop)
    (hres_comp : ∀ P : Finpartition c, G.IsComposition P → Φ P → G.IsComposition (P.restrict hs))
    (hΦ : ∀ P : Finpartition c, G.IsComposition P → v ∈ P.part u → (Φ P ↔ Φ₀ (P.restrict hs)))
    (m : ℕ) :
    #(@Finset.filter _ (fun P ↦ v ∈ P.part u ∧ Φ P) (Classical.decPred _)
        (G.compositionsExact c m)) =
      #(@Finset.filter _ Φ₀ (Classical.decPred _) (G.compositionsExact s m)) := by
  have hsu : Disjoint s ({u} : Finset V) := Finset.disjoint_singleton_right.mpr hu
  have hu_c : u ∈ c := hc ▸ Finset.mem_union_right _ (Finset.mem_singleton_self u)
  have hrec_parts {P : Finpartition c} (hvP : v ∈ P.part u) :
      P.parts = (adjoinToPart (P.restrict hs) ((P.restrict hs).part_mem.mpr hv) hsu hc).parts := by
    have hne : P.part u ∩ s ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨v, Finset.mem_inter.mpr ⟨hvP, hv⟩⟩
    have hpart : P.part u ∩ s = (P.restrict hs).part v :=
      ((P.restrict hs).part_eq_of_mem
        (inter_mem_restrict_parts (P.part_mem.mpr hu_c) hs hne)
        (Finset.mem_inter.mpr ⟨hvP, hv⟩)).symm
    have heq := eq_adjoinToPart_of_inter_ne_empty (P.part_mem.mpr hu_c)
      (Finset.singleton_subset_iff.mpr (P.mem_part_self.mpr hu_c)) hsu hc hs hne
    calc P.parts = _ := congrArg Finpartition.parts heq
      _ = _ := by rw [parts_adjoinToPart, parts_adjoinToPart, hpart]
  refine card_eq_of_inv (fun P ↦ P.restrict hs)
    (fun Q ↦ adjoinToPart Q (Q.part_mem.mpr hv) hsu hc)
    (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun Q hQ ↦ ?_)
    (fun Q _ ↦ restrict_adjoinToPart_eq Q (Q.part_mem.mpr hv) hsu hc hs)
  · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hP ⊢
    rcases hP with ⟨⟨hcomp, hcard⟩, hvP, hΦP⟩
    have hcQ := congrArg Finset.card (hrec_parts hvP)
    rw [hcard, card_adjoinToPart] at hcQ
    exact ⟨⟨hres_comp P hcomp hΦP, hcQ.symm⟩, (hΦ P hcomp hvP).mp hΦP⟩
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hP
    exact Finpartition.ext (hrec_parts hP.2.1).symm
  · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hQ ⊢
    have hconn : (G.induce ((Q.part v ∪ {u} : Finset V) : Set V)).Connected := by
      have h := connected_induce_insert_of_adj (hQ.1.1.connected_part hv)
        (Q.mem_part_self.mpr hv) hadj_vu
      have hins : insert u (Q.part v) = Q.part v ∪ {u} := by ext x; simp
      rwa [hins] at h
    have hp_u := part_adjoinToPart_of_mem_right Q (Q.part_mem.mpr hv) hsu hc
      (Finset.mem_singleton_self u)
    have hcompP := isComposition_adjoinToPart (Q.part_mem.mpr hv) hsu hc hQ.1.1 hconn
    have hvP : v ∈ (adjoinToPart Q (Q.part_mem.mpr hv) hsu hc).part u := by
      rw [hp_u]; exact Finset.mem_union_left _ (Q.mem_part_self.mpr hv)
    refine ⟨⟨hcompP, by rw [card_adjoinToPart, hQ.1.2]⟩, hvP, (hΦ _ hcompP hvP).mpr ?_⟩
    rw [restrict_adjoinToPart_eq]; exact hQ.2

private theorem card_filter_compositions_singleton_vertex {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s c : Finset V} {u v : V} (hu : u ∉ s) (hv : v ∈ s)
    (hc : s ∪ {u} = c) (hs : s ≤ c)
    (Φ : Finpartition c → Prop) (Φ₀ : Finpartition s → Prop)
    (hadj_part : ∀ P : Finpartition c, G.IsComposition P → v ∉ P.part u → Φ P →
      ∀ x ∈ P.part u ∩ s, G.Adj x u → x = v)
    (hres_comp : ∀ P : Finpartition c, G.IsComposition P → Φ P → G.IsComposition (P.restrict hs))
    (hΦ_mp : ∀ P : Finpartition c, G.IsComposition P → v ∉ P.part u → Φ P → Φ₀ (P.restrict hs))
    (hΦ_mpr : ∀ P : Finpartition c, G.IsComposition P → P.part u = {u} → Φ₀ (P.restrict hs) → Φ P)
    (m : ℕ) :
    #(@Finset.filter _ (fun P ↦ v ∉ P.part u ∧ Φ P) (Classical.decPred _)
        (G.compositionsExact c m)) =
      if m = 0 then 0 else
        #(@Finset.filter _ Φ₀ (Classical.decPred _) (G.compositionsExact s (m - 1))) := by
  have hsu : Disjoint s ({u} : Finset V) := Finset.disjoint_singleton_right.mpr hu
  have hu_ne : ({u} : Finset V) ≠ ⊥ := Finset.singleton_ne_empty u
  have hu_c : u ∈ c := hc ▸ Finset.mem_union_right _ (Finset.mem_singleton_self u)
  have hrec {P : Finpartition c} (hcomp : G.IsComposition P) (hvP : v ∉ P.part u) (hΦP : Φ P) :
      P = (P.restrict hs).extend hu_ne hsu hc :=
    eq_extend_of_inter_eq_empty (P.part_mem.mpr hu_c)
      (Finset.singleton_subset_iff.mpr (P.mem_part_self.mpr hu_c))
      hu_ne hsu hc hs
      (part_u_inter_eq_empty_of_not_adj hu hc hcomp hvP (hadj_part P hcomp hvP hΦP))
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [ite_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP _; rw [mem_compositionsExact] at hP
    have hpos : 0 < #P.parts := Finset.card_pos.mpr ⟨P.part u, P.part_mem.mpr hu_c⟩
    omega
  · simp only [hm0, ite_false]
    refine card_eq_of_inv (fun P ↦ P.restrict hs) (fun Q ↦ Q.extend hu_ne hsu hc)
      (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun Q hQ ↦ ?_)
      (fun Q _ ↦ restrict_extend_eq Q hu_ne hsu hc hs)
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hP ⊢
      rcases hP with ⟨⟨hcomp, hcard⟩, hvP, hΦP⟩
      have hcQ := congrArg (fun R ↦ #R.parts) (hrec hcomp hvP hΦP)
      rw [hcard, Finpartition.card_extend] at hcQ
      exact ⟨⟨hres_comp P hcomp hΦP, by omega⟩, hΦ_mp P hcomp hvP hΦP⟩
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hP
      exact (hrec hP.1.1 hP.2.1 hP.2.2).symm
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hQ ⊢
      have hp_u := part_extend_of_mem_right Q hu_ne hsu hc (Finset.mem_singleton_self u)
      have hcompP := (isComposition_extend_iff Q hu_ne hsu hc).mpr
        ⟨hQ.1.1, connected_induce_singleton u⟩
      have hvP : v ∉ (Q.extend hu_ne hsu hc).part u := by
        rw [hp_u]; exact Finset.disjoint_left.mp hsu hv
      refine ⟨⟨hcompP, by rw [Finpartition.card_extend, hQ.1.2]; omega⟩,
        hvP, hΦ_mpr _ hcompP hp_u ?_⟩
      rw [restrict_extend_eq]; exact hQ.2

/-! ### 2. Brown's Recurrence System (`\label{tm:Brown}`) -/

private def chocolateColEmbedding (n : ℕ) : chocolateGraph n ↪g chocolateGraph (n + 1) where
  toFun p := (p.1.castSucc, p.2)
  inj' p q h := by
    rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Fin.castSucc_inj.mp h1) h2
  map_rel_iff' := by
    intro u v
    change (chocolateGraph (n + 1)).Adj (u.1.castSucc, u.2) (v.1.castSucc, v.2) ↔
      (chocolateGraph n).Adj u v
    simp [chocolateGraph_adj]

private def lastCol0 (n : ℕ) : Fin (n + 1) × Fin 2 := (Fin.last n, 0)
private def lastCol1 (n : ℕ) : Fin (n + 1) × Fin 2 := (Fin.last n, 1)
private def prevCol0 (n : ℕ) (hn : 1 ≤ n) : Fin (n + 1) × Fin 2 := (⟨n - 1, by omega⟩, 0)
private def prevCol1 (n : ℕ) (hn : 1 ≤ n) : Fin (n + 1) × Fin 2 := (⟨n - 1, by omega⟩, 1)
private def firstCols (n : ℕ) : Finset (Fin (n + 1) × Fin 2) :=
  Finset.univ \ {lastCol0 n, lastCol1 n}

private theorem lastCol0_ne_lastCol1 (n : ℕ) : lastCol0 n ≠ lastCol1 n := by
  intro h; have hv := congrArg (fun p : Fin (n + 1) × Fin 2 ↦ p.2.1) h
  dsimp [lastCol0, lastCol1] at hv; omega

private theorem mem_firstCols_iff {n : ℕ} (p : Fin (n + 1) × Fin 2) :
    p ∈ firstCols n ↔ p.1 ≠ Fin.last n := by
  simp only [firstCols, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or, lastCol0, lastCol1, Prod.ext_iff]
  refine ⟨fun ⟨h0, h1⟩ hlast ↦ ?_, fun hne ↦ ⟨fun h ↦ hne h.1, fun h ↦ hne h.1⟩⟩
  have hp2 := p.2.2
  by_cases hr : p.2.1 = 0
  · exact h0 ⟨hlast, Fin.ext hr⟩
  · exact h1 ⟨hlast, Fin.ext (by omega)⟩

private theorem map_univ_chocolateColEmbedding (n : ℕ) :
    (Finset.univ : Finset (Fin n × Fin 2)).map (chocolateColEmbedding n).toEmbedding =
      firstCols n := by
  ext p; rw [mem_firstCols_iff, Finset.mem_map]
  refine ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ Fin.castSucc_ne_last q.1, fun hne ↦ ?_⟩
  have hlt : p.1.1 < n := by
    have hp1 := p.1.2; have hne' : p.1.1 ≠ n := fun h ↦ hne (Fin.ext h); omega
  exact ⟨(⟨p.1.1, hlt⟩, p.2), Finset.mem_univ _, Prod.ext (Fin.ext rfl) rfl⟩

private theorem adj_lastCol0_lastCol1 (n : ℕ) :
    (chocolateGraph (n + 1)).Adj (lastCol0 n) (lastCol1 n) := by
  rw [chocolateGraph_adj]; refine Or.inr ⟨rfl, fun h ↦ ?_⟩
  have hv := congrArg Fin.val h; dsimp [lastCol0, lastCol1] at hv; omega

private theorem adj_prevCol0_prevCol1 {n : ℕ} (hn : 1 ≤ n) :
    (chocolateGraph (n + 1)).Adj (prevCol0 n hn) (prevCol1 n hn) := by
  rw [chocolateGraph_adj]; refine Or.inr ⟨rfl, fun h ↦ ?_⟩
  have hv := congrArg Fin.val h; dsimp [prevCol0, prevCol1] at hv; omega

private theorem adj_firstCols_lastCol0_iff {n : ℕ} (hn : 1 ≤ n) {x : Fin (n + 1) × Fin 2}
    (hx : x ∈ firstCols n) : (chocolateGraph (n + 1)).Adj x (lastCol0 n) ↔ x = prevCol0 n hn := by
  have hxlt : x.1.1 < n := by
    have hne := (mem_firstCols_iff x).mp hx; have hx1 := x.1.2
    have hne' : x.1.1 ≠ n := fun h ↦ hne (Fin.ext h); omega
  rw [chocolateGraph_adj]
  simp only [lastCol0, prevCol0, Fin.val_last, Prod.ext_iff, Fin.ext_iff, Fin.val_zero]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨Or.inl (by omega), h2⟩⟩
  rintro (⟨hcol, hrow⟩ | ⟨hcol, _⟩)
  · exact ⟨by omega, hrow⟩
  · omega

private theorem adj_firstCols_lastCol1_iff {n : ℕ} (hn : 1 ≤ n) {x : Fin (n + 1) × Fin 2}
    (hx : x ∈ firstCols n) : (chocolateGraph (n + 1)).Adj x (lastCol1 n) ↔ x = prevCol1 n hn := by
  have hxlt : x.1.1 < n := by
    have hne := (mem_firstCols_iff x).mp hx; have hx1 := x.1.2
    have hne' : x.1.1 ≠ n := fun h ↦ hne (Fin.ext h); omega
  rw [chocolateGraph_adj]
  simp only [lastCol1, prevCol1, Fin.val_last, Prod.ext_iff, Fin.ext_iff, Fin.val_one]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨Or.inl (by omega), h2⟩⟩
  rintro (⟨hcol, hrow⟩ | ⟨hcol, _⟩)
  · exact ⟨by omega, hrow⟩
  · omega

private theorem prevCol0_mem_firstCols {n : ℕ} (hn : 1 ≤ n) : prevCol0 n hn ∈ firstCols n := by
  rw [mem_firstCols_iff]; intro h; have := congrArg Fin.val h; dsimp [prevCol0] at this; omega

private theorem prevCol1_mem_firstCols {n : ℕ} (hn : 1 ≤ n) : prevCol1 n hn ∈ firstCols n := by
  rw [mem_firstCols_iff]; intro h; have := congrArg Fin.val h; dsimp [prevCol1] at this; omega

private theorem isComposition_restrict_firstCols {n : ℕ} (hn : 1 ≤ n)
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1) × Fin 2))}
    (hP : (chocolateGraph (n + 1)).IsComposition P) :
    (chocolateGraph (n + 1)).IsComposition
      (P.restrict (Finset.sdiff_subset : firstCols n ≤ Finset.univ)) := by
  refine hP.restrict_sdiff_of_isClique_boundary
    (N := ({prevCol0 n hn, prevCol1 n hn} : Set (Fin (n + 1) × Fin 2))) ?_ ?_
  · intro x y hx hy hadj
    have hxf : x ∈ firstCols n :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.mem_coe.not.mp hx⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢
    rcases hy with rfl | rfl
    · exact Or.inl ((adj_firstCols_lastCol0_iff hn hxf).mp hadj)
    · exact Or.inr ((adj_firstCols_lastCol1_iff hn hxf).mp hadj)
  · intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact adj_prevCol0_prevCol1 hn
    · exact (adj_prevCol0_prevCol1 hn).symm
    · exact (hab rfl).elim

private theorem part_mapFinpartition_eq_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {s : Finset V} (P : Finpartition s)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    (f.mapFinpartition P).part (f x) = (f.mapFinpartition P).part (f y) ↔
      P.part x = P.part y := by
  have hpart (z : V) (hz : z ∈ s) :
      (f.mapFinpartition P).part (f z) = (P.part z).map f.toEmbedding :=
    (f.mapFinpartition P).part_eq_of_mem
      (by rw [Embedding.parts_mapFinpartition]; exact Finset.mem_map_of_mem _ (P.part_mem.mpr hz))
      (Finset.mem_map_of_mem f.toEmbedding (P.mem_part_self.mpr hz))
  rw [hpart x hx, hpart y hy]
  exact ⟨fun h ↦ Finset.map_inj.mp h, fun h ↦ congrArg _ h⟩

private noncomputable def chocolateColFinpartitionEquiv (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n × Fin 2)) ≃ Finpartition (firstCols n) where
  toFun P :=
    ((chocolateColEmbedding n).mapFinpartition P).copy (map_univ_chocolateColEmbedding n)
  invFun Q :=
    let himg : (Finset.univ : Finset (Fin n × Fin 2)).image (chocolateColEmbedding n) =
        firstCols n :=
      (Finset.map_eq_image (chocolateColEmbedding n).toEmbedding Finset.univ).symm.trans
        (map_univ_chocolateColEmbedding n)
    (Q.copy himg.symm).comap (chocolateColEmbedding n)
  left_inv P := by
    apply Finpartition.ext
    rw [Finpartition.parts_comap, Finpartition.copy_parts, Finpartition.copy_parts,
      Embedding.parts_mapFinpartition]
    ext B
    simp only [Finset.mem_image, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    refine ⟨?_, fun hB ↦ ⟨B.map (chocolateColEmbedding n).toEmbedding, ⟨B, hB, rfl⟩,
      by ext x; simp⟩⟩
    rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    have heq : (Finset.univ.filter fun x ↦ chocolateColEmbedding n x ∈
        C.map (chocolateColEmbedding n).toEmbedding) = C := by ext x; simp
    rwa [heq]
  right_inv Q := by
    let himg : (Finset.univ : Finset (Fin n × Fin 2)).image (chocolateColEmbedding n) =
        firstCols n :=
      (Finset.map_eq_image (chocolateColEmbedding n).toEmbedding Finset.univ).symm.trans
        (map_univ_chocolateColEmbedding n)
    apply Finpartition.ext
    rw [Finpartition.copy_parts, Embedding.parts_mapFinpartition, Finpartition.parts_comap,
      Finpartition.copy_parts]
    ext B
    simp only [Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      rw [Finset.map_eq_image, RelEmbedding.coe_toEmbedding]
      have hC' : C ∈ (Q.copy himg.symm).parts := by simpa [Finpartition.copy_parts] using hC
      rw [Finpartition.image_filter_mem_of_mem_parts hC']
      exact hC
    · intro hB
      have hB' : B ∈ (Q.copy himg.symm).parts := by simpa [Finpartition.copy_parts] using hB
      refine ⟨Finset.univ.filter fun x ↦ chocolateColEmbedding n x ∈ B, ⟨B, hB, rfl⟩, ?_⟩
      rw [Finset.map_eq_image, RelEmbedding.coe_toEmbedding,
        Finpartition.image_filter_mem_of_mem_parts hB']

private theorem chocolateColFinpartitionEquiv_mem_iff (n m : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n × Fin 2))) :
    chocolateColFinpartitionEquiv n P ∈ (chocolateGraph (n + 1)).compositionsExact (firstCols n) m ↔
      P ∈ (chocolateGraph n).compositionsExact Finset.univ m := by
  simp only [chocolateColFinpartitionEquiv, Equiv.coe_fn_mk, mem_compositionsExact,
    Finpartition.copy_parts, Embedding.card_parts_mapFinpartition, isComposition_copy_iff]
  refine ⟨fun ⟨hcomp, hcard⟩ ↦ ⟨?_, hcard⟩, fun ⟨hcomp, hcard⟩ ↦
    ⟨fun B hB ↦ ((chocolateColEmbedding n).isComposition_map hcomp) B hB, hcard⟩⟩
  rw [isComposition_iff, Embedding.parts_mapFinpartition] at hcomp
  intro B hB
  have hBconn := hcomp (B.map (chocolateColEmbedding n).toEmbedding) (Finset.mem_map_of_mem _ hB)
  have hlt (z : Fin (n + 1) × Fin 2)
      (hz : z ∈ ((B.map (chocolateColEmbedding n).toEmbedding : Finset _) : Set _)) :
      z.1.1 < n := by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hz) with ⟨q, _, hq⟩; rw [← hq]; exact q.1.2
  let back : (chocolateGraph (n + 1)).induce
      ((B.map (chocolateColEmbedding n).toEmbedding : Finset _) : Set _) →g
      (chocolateGraph n).induce (B : Set _) :=
    { toFun := fun z ↦
        ⟨(⟨z.1.1, hlt z.1 z.2⟩, z.1.2), by
          rcases Finset.mem_map.mp (Finset.mem_coe.mp z.2) with ⟨q, hqB, hq⟩
          have hqeq : (⟨z.1.1, hlt z.1 z.2⟩, z.1.2) = q :=
            (chocolateColEmbedding n).injective (by
              change (chocolateColEmbedding n).toEmbedding (⟨z.1.1, hlt z.1 z.2⟩, z.1.2) =
                (chocolateColEmbedding n).toEmbedding q
              rw [hq]; exact Prod.ext (Fin.ext rfl) rfl)
          rwa [hqeq]⟩
      map_rel' := by
        intro a b hab
        change (chocolateGraph n).Adj _ _; rw [← (chocolateColEmbedding n).map_rel_iff]
        exact hab }
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨_, (P.nonempty_of_mem_parts hB).choose_spec⟩⟩⟩
  have hx' : chocolateColEmbedding n x.1 ∈
      ((B.map (chocolateColEmbedding n).toEmbedding : Finset _) : Set _) :=
    Finset.mem_coe.mpr (Finset.mem_map_of_mem _ x.2)
  have hy' : chocolateColEmbedding n y.1 ∈
      ((B.map (chocolateColEmbedding n).toEmbedding : Finset _) : Set _) :=
    Finset.mem_coe.mpr (Finset.mem_map_of_mem _ y.2)
  have hwalk := Reachable.map back (hBconn ⟨_, hx'⟩ ⟨_, hy'⟩)
  have hbx : back ⟨_, hx'⟩ = x := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
  have hby : back ⟨_, hy'⟩ = y := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
  rwa [hbx, hby] at hwalk

private theorem card_compositionsExact_firstCols {n : ℕ} (m : ℕ) :
    #((chocolateGraph (n + 1)).compositionsExact (firstCols n) m) = rRect n m := by
  rw [rRect_ofNat]; symm
  let e := chocolateColFinpartitionEquiv n
  exact card_eq_of_inv e e.symm
    (fun P hP ↦ (chocolateColFinpartitionEquiv_mem_iff n m P).mpr hP)
    (fun P _ ↦ e.symm_apply_apply P)
    (fun Q hQ ↦ by
      have h := (chocolateColFinpartitionEquiv_mem_iff n m (e.symm Q)).mp
      rw [e.apply_symm_apply] at h; exact h hQ)
    (fun Q _ ↦ e.apply_symm_apply Q)

private theorem card_compositionsExact_firstCols_sep {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    #(@Finset.filter _ (fun Q ↦ Q.part (prevCol0 n hn) ≠ Q.part (prevCol1 n hn))
        (Classical.decPred _)
        ((chocolateGraph (n + 1)).compositionsExact (firstCols n) m)) = qRect n m := by
  rw [qRect_ofNat]; symm
  let e := chocolateColFinpartitionEquiv n
  let w₀ : Fin n × Fin 2 := (⟨n - 1, by omega⟩, 0)
  let w₁ : Fin n × Fin 2 := (⟨n - 1, by omega⟩, 1)
  have hpart_eq (P : Finpartition (Finset.univ : Finset (Fin n × Fin 2))) :
      (e P).part (prevCol0 n hn) = (e P).part (prevCol1 n hn) ↔ P.part w₀ = P.part w₁ := by
    have hm₀ : chocolateColEmbedding n w₀ ∈
        (Finset.univ : Finset (Fin n × Fin 2)).map (chocolateColEmbedding n).toEmbedding :=
      Finset.mem_map_of_mem _ (Finset.mem_univ w₀)
    have hm₁ : chocolateColEmbedding n w₁ ∈
        (Finset.univ : Finset (Fin n × Fin 2)).map (chocolateColEmbedding n).toEmbedding :=
      Finset.mem_map_of_mem _ (Finset.mem_univ w₁)
    change (((chocolateColEmbedding n).mapFinpartition P).copy
      (map_univ_chocolateColEmbedding n)).part (chocolateColEmbedding n w₀) =
      (((chocolateColEmbedding n).mapFinpartition P).copy
      (map_univ_chocolateColEmbedding n)).part (chocolateColEmbedding n w₁) ↔ _
    rw [part_copy _ _ hm₀, part_copy _ _ hm₁,
      part_mapFinpartition_eq_iff (chocolateColEmbedding n) P
        (Finset.mem_univ w₀) (Finset.mem_univ w₁)]
  refine card_eq_of_inv e e.symm (fun P hP ↦ ?_) (fun P _ ↦ e.symm_apply_apply P)
    (fun Q hQ ↦ ?_) (fun Q _ ↦ e.apply_symm_apply Q)
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hP ⊢
    exact ⟨(chocolateColFinpartitionEquiv_mem_iff n m P).mpr hP.1,
      fun heq ↦ hP.2.2 ((hpart_eq P).mp heq)⟩
  · rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hQ ⊢
    have hmem : e.symm Q ∈ (chocolateGraph n).compositionsExact Finset.univ m := by
      have h := (chocolateColFinpartitionEquiv_mem_iff n m (e.symm Q)).mp
      rw [e.apply_symm_apply] at h; exact h hQ.1
    refine ⟨hmem, ⟨hn, fun heq ↦ hQ.2 ?_⟩⟩
    have h := (hpart_eq (e.symm Q)).mpr heq; rw [e.apply_symm_apply] at h; exact h

private theorem lastColSeparated_succ_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1) × Fin 2))) :
    LastColSeparated (n + 1) P ↔ P.part (lastCol0 n) ≠ P.part (lastCol1 n) := by
  rw [lastColSeparated_def]; simp only [Nat.le_add_left, exists_true_left, Nat.add_sub_cancel]; rfl

/-- Recurrence for `tRect (n + 1) k` in terms of `rRect n` and `qRect n`. -/
theorem tRect_recurrence_eq_rRect {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    tRect (n + 1) k = rRect n k + rRect n (k - 1) + qRect n k := by
  classical
  rcases le_or_gt k 0 with hk0 | hkpos
  · rcases lt_or_eq_of_le hk0 with hkneg | rfl
    · rw [tRect_of_neg hkneg, rRect_of_neg hkneg, rRect_of_neg (by omega), qRect_of_neg hkneg]
    · have ht0 : tRect (n + 1) 0 = 0 := by
        have := rRect_eq_tRect_add_qRect (n + 1) 0
        have := rRect_of_pos_zero (n := n + 1) (by omega); omega
      have hq0 : qRect n 0 = 0 := by
        have := rRect_eq_tRect_add_qRect n 0; have := rRect_of_pos_zero hn; omega
      rw [ht0, rRect_of_pos_zero hn, rRect_of_neg (by omega), hq0]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
    rw [tRect_ofNat]
    let u₀ := lastCol0 n; let u₁ := lastCol1 n
    let v₀ := prevCol0 n hn; let v₁ := prevCol1 n hn
    let s₀ := firstCols n
    let t := ({u₀, u₁} : Finset (Fin (n + 1) × Fin 2))
    have hv₀ : v₀ ∈ s₀ := prevCol0_mem_firstCols hn
    have hv₁ : v₁ ∈ s₀ := prevCol1_mem_firstCols hn
    have hst : Disjoint s₀ t := Finset.sdiff_disjoint
    have hc : s₀ ∪ t = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ t)
    have hs : s₀ ≤ Finset.univ := Finset.sdiff_subset
    have ht_ne : t ≠ ⊥ := Finset.insert_ne_empty u₀ {u₁}
    have ht_conn : ((chocolateGraph (n + 1)).induce (t : Set _)).Connected := by
      have h := connected_induce_insert_of_adj
        (connected_induce_singleton (G := chocolateGraph (n + 1)) u₀)
        (Finset.mem_singleton_self u₀) (adj_lastCol0_lastCol1 n)
      have heq : insert u₁ ({u₀} : Finset _) = t := by ext x; simp [t, or_comm]
      rwa [heq] at h
    let Tset := @Finset.filter _ (fun P ↦ ¬LastColSeparated (n + 1) P) (Classical.decPred _)
      ((chocolateGraph (n + 1)).compositionsExact Finset.univ m)
    have hsplit1 := card_split_pred Tset (fun P ↦ v₀ ∈ P.part u₀)
    let Trest := Tset.filter (fun P ↦ v₀ ∉ P.part u₀)
    have hsplit2 := card_split_pred Trest (fun P ↦ v₁ ∈ P.part u₀)
    have ht_sub {P : Finpartition Finset.univ} (hsame : P.part u₀ = P.part u₁) :
        t ⊆ P.part u₀ := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact P.mem_part_self.mpr (Finset.mem_univ _)
      · rw [Finset.mem_singleton.mp hz1, hsame]; exact P.mem_part_self.mpr (Finset.mem_univ _)
    have hrec_adjoin {P : Finpartition Finset.univ} (hsame : P.part u₀ = P.part u₁)
        {v : Fin (n + 1) × Fin 2} (hvs : v ∈ s₀) (hvP : v ∈ P.part u₀) :
        P = adjoinToPart (P.restrict hs) ((P.restrict hs).part_mem.mpr hvs) hst hc := by
      have hne : P.part u₀ ∩ s₀ ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨v, Finset.mem_inter.mpr ⟨hvP, hvs⟩⟩
      have hpart : P.part u₀ ∩ s₀ = (P.restrict hs).part v :=
        ((P.restrict hs).part_eq_of_mem
          (inter_mem_restrict_parts (P.part_mem.mpr (Finset.mem_univ u₀)) hs hne)
          (Finset.mem_inter.mpr ⟨hvP, hvs⟩)).symm
      have heq := eq_adjoinToPart_of_inter_ne_empty (P.part_mem.mpr (Finset.mem_univ u₀))
        (ht_sub hsame) hst hc hs hne
      apply Finpartition.ext
      calc P.parts = _ := congrArg Finpartition.parts heq
        _ = _ := by rw [parts_adjoinToPart, parts_adjoinToPart, hpart]
    have hcard1 : #(Tset.filter (fun P ↦ v₀ ∈ P.part u₀)) = rRect n m := by
      rw [← card_compositionsExact_firstCols m]
      refine card_eq_of_inv (fun P ↦ P.restrict hs)
        (fun Q ↦ adjoinToPart Q (Q.part_mem.mpr hv₀) hst hc)
        (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun Q hQ ↦ ?_)
        (fun Q _ ↦ restrict_adjoinToPart_eq Q (Q.part_mem.mpr hv₀) hst hc hs)
      · rw [Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact,
          lastColSeparated_succ_iff, not_not] at hP
        rw [mem_compositionsExact]
        have hcQ := congrArg (fun R ↦ #R.parts) (hrec_adjoin hP.1.2 hv₀ hP.2)
        rw [hP.1.1.2, card_adjoinToPart] at hcQ
        exact ⟨isComposition_restrict_firstCols hn hP.1.1.1, hcQ.symm⟩
      · rw [Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          lastColSeparated_succ_iff, not_not] at hP
        exact (hrec_adjoin hP.1.2 hv₀ hP.2).symm
      · rw [mem_compositionsExact] at hQ
        have hconnB : ((chocolateGraph (n + 1)).induce
            ((Q.part v₀ ∪ t : Finset _) : Set _)).Connected := by
          have h1 := connected_induce_insert_of_adj (hQ.1.connected_part hv₀)
            (Q.mem_part_self.mpr hv₀) ((adj_firstCols_lastCol0_iff hn hv₀).mpr rfl)
          have h2 := connected_induce_insert_of_adj h1 (Finset.mem_insert_self u₀ _)
            (adj_lastCol0_lastCol1 n)
          have heqset : insert u₁ (insert u₀ (Q.part v₀)) = Q.part v₀ ∪ t := by
            ext x; simp [t, or_left_comm]
          rwa [heqset] at h2
        have hp0 := part_adjoinToPart_of_mem_right Q (Q.part_mem.mpr hv₀) hst hc
          (Finset.mem_insert_self u₀ _)
        have hp1 := part_adjoinToPart_of_mem_right Q (Q.part_mem.mpr hv₀) hst hc
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
        rw [Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact,
          lastColSeparated_succ_iff, not_not]
        refine ⟨⟨⟨isComposition_adjoinToPart (Q.part_mem.mpr hv₀) hst hc hQ.1 hconnB,
          by rw [card_adjoinToPart, hQ.2]⟩, hp0.trans hp1.symm⟩, ?_⟩
        rw [hp0]; exact Finset.mem_union_left _ (Q.mem_part_self.mpr hv₀)
    have hcard2 : #(Trest.filter (fun P ↦ v₁ ∉ P.part u₀)) = rRect n ((m : ℤ) - 1) := by
      rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, ← card_compositionsExact_firstCols]
      have hinter_empty {P : Finpartition Finset.univ}
          (hcomp : (chocolateGraph (n + 1)).IsComposition P) (hsame : P.part u₀ = P.part u₁)
          (hv₀P : v₀ ∉ P.part u₀) (hv₁P : v₁ ∉ P.part u₀) : P.part u₀ ∩ s₀ = ∅ := by
        by_contra hne
        have hunion : (P.part u₀ ∩ s₀) ∪ t = P.part u₀ := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, t, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun hz ↦ hz.elim And.left ?_, fun hz ↦ ?_⟩
          · rintro (rfl | rfl)
            · exact P.mem_part_self.mpr (Finset.mem_univ _)
            · rw [hsame]; exact P.mem_part_self.mpr (Finset.mem_univ _)
          · by_cases hzs : z ∈ s₀
            · exact Or.inl ⟨hz, hzs⟩
            · have hzt := (Finset.mem_union.mp
                (hc ▸ P.le (P.part_mem.mpr (Finset.mem_univ u₀)) hz)).resolve_left hzs
              exact Or.inr (Finset.mem_insert.mp hzt |>.imp id Finset.mem_singleton.mp)
        have hconn : ((chocolateGraph (n + 1)).induce
            (((P.part u₀ ∩ s₀) ∪ t : Finset _) : Set _)).Connected := by
          rw [hunion]; exact hcomp.connected_part (Finset.mem_univ u₀)
        rcases exists_adj_of_connected_union hconn (Finset.nonempty_iff_ne_empty.mpr hne)
          ⟨u₀, Finset.mem_insert_self u₀ _⟩ (Disjoint.mono_left Finset.inter_subset_right hst)
          with ⟨x, hxA, y, hyt, hadj⟩
        rcases Finset.mem_inter.mp hxA with ⟨hxP, hxs⟩
        rcases Finset.mem_insert.mp hyt with rfl | hy1
        · have hxv := (adj_firstCols_lastCol0_iff hn hxs).mp hadj
          rw [hxv] at hxP; exact hv₀P hxP
        · rw [Finset.mem_singleton.mp hy1] at hadj
          have hxv := (adj_firstCols_lastCol1_iff hn hxs).mp hadj
          rw [hxv] at hxP; exact hv₁P hxP
      refine card_eq_of_inv (fun P ↦ P.restrict hs) (fun Q ↦ Q.extend ht_ne hst hc)
        (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun Q hQ ↦ ?_)
        (fun Q _ ↦ restrict_extend_eq Q ht_ne hst hc hs)
      · rw [Finset.mem_filter, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          mem_compositionsExact, lastColSeparated_succ_iff, not_not] at hP
        rw [mem_compositionsExact]
        rcases hP with ⟨⟨⟨⟨hcomp, hcard⟩, hsame⟩, hv₀P⟩, hv₁P⟩
        have hPeq := eq_extend_of_inter_eq_empty (P.part_mem.mpr (Finset.mem_univ u₀))
          (ht_sub hsame) ht_ne hst hc hs (hinter_empty hcomp hsame hv₀P hv₁P)
        have hcQ := congrArg (fun R ↦ #R.parts) hPeq
        rw [hcard, Finpartition.card_extend] at hcQ
        exact ⟨isComposition_restrict_firstCols hn hcomp, by omega⟩
      · rw [Finset.mem_filter, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          mem_compositionsExact, lastColSeparated_succ_iff, not_not] at hP
        exact (eq_extend_of_inter_eq_empty (P.part_mem.mpr (Finset.mem_univ u₀))
          (ht_sub hP.1.1.2) ht_ne hst hc hs
          (hinter_empty hP.1.1.1.1 hP.1.1.2 hP.1.2 hP.2)).symm
      · rw [mem_compositionsExact] at hQ
        have hp0 := part_extend_of_mem_right Q ht_ne hst hc (Finset.mem_insert_self u₀ _)
        have hp1 := part_extend_of_mem_right Q ht_ne hst hc
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
        rw [Finset.mem_filter, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          mem_compositionsExact, lastColSeparated_succ_iff, not_not]
        refine ⟨⟨⟨⟨(isComposition_extend_iff Q ht_ne hst hc).mpr ⟨hQ.1, ht_conn⟩,
          by rw [Finpartition.card_extend, hQ.2]; omega⟩, hp0.trans hp1.symm⟩, ?_⟩, ?_⟩
        · rw [hp0]; exact Finset.disjoint_left.mp hst hv₀
        · rw [hp0]; exact Finset.disjoint_left.mp hst hv₁
    have hcard3 : #(Trest.filter (fun P ↦ v₁ ∈ P.part u₀)) = qRect n m := by
      rw [← card_compositionsExact_firstCols_sep hn m]
      refine card_eq_of_inv (fun P ↦ P.restrict hs)
        (fun Q ↦ adjoinToPart Q (Q.part_mem.mpr hv₁) hst hc)
        (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun Q hQ ↦ ?_)
        (fun Q _ ↦ restrict_adjoinToPart_eq Q (Q.part_mem.mpr hv₁) hst hc hs)
      · rw [Finset.mem_filter, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          mem_compositionsExact, lastColSeparated_succ_iff, not_not] at hP
        rcases hP with ⟨⟨⟨⟨hcomp, hcard⟩, hsame⟩, hv₀P⟩, hv₁P⟩
        have hcQ := congrArg (fun R ↦ #R.parts) (hrec_adjoin hsame hv₁ hv₁P)
        rw [hcard, card_adjoinToPart] at hcQ
        rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact]
        refine ⟨⟨isComposition_restrict_firstCols hn hcomp, hcQ.symm⟩, fun hsameQ ↦ ?_⟩
        have hv₀mem : v₀ ∈ (P.restrict hs).part v₁ := by
          rw [← hsameQ]; exact (P.restrict hs).mem_part_self.mpr hv₀
        rw [Finpartition.part_restrict P hs hv₁, Finset.mem_inter,
          P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ u₀)) hv₁P] at hv₀mem
        exact hv₀P hv₀mem.1
      · rw [Finset.mem_filter, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          lastColSeparated_succ_iff, not_not] at hP
        exact (hrec_adjoin hP.1.1.2 hv₁ hP.2).symm
      · rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_compositionsExact] at hQ
        have hconnB : ((chocolateGraph (n + 1)).induce
            ((Q.part v₁ ∪ t : Finset _) : Set _)).Connected := by
          have h1 := connected_induce_insert_of_adj (hQ.1.1.connected_part hv₁)
            (Q.mem_part_self.mpr hv₁) ((adj_firstCols_lastCol1_iff hn hv₁).mpr rfl)
          have h2 := connected_induce_insert_of_adj h1 (Finset.mem_insert_self u₁ _)
            (adj_lastCol0_lastCol1 n).symm
          have heqset : insert u₀ (insert u₁ (Q.part v₁)) = Q.part v₁ ∪ t := by
            ext x; simp [t]
          rwa [heqset] at h2
        have hp0 := part_adjoinToPart_of_mem_right Q (Q.part_mem.mpr hv₁) hst hc
          (Finset.mem_insert_self u₀ _)
        have hp1 := part_adjoinToPart_of_mem_right Q (Q.part_mem.mpr hv₁) hst hc
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
        rw [Finset.mem_filter, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          mem_compositionsExact, lastColSeparated_succ_iff, not_not]
        refine ⟨⟨⟨⟨isComposition_adjoinToPart (Q.part_mem.mpr hv₁) hst hc hQ.1.1 hconnB,
          by rw [card_adjoinToPart, hQ.1.2]⟩, hp0.trans hp1.symm⟩, ?_⟩, ?_⟩
        · rw [hp0, Finset.mem_union]
          rintro (hv₀Q | hv₀t)
          · exact hQ.2 (Q.part_eq_of_mem (Q.part_mem.mpr hv₁) hv₀Q)
          · exact Finset.disjoint_left.mp hst hv₀ hv₀t
        · rw [hp0]; exact Finset.mem_union_left _ (Q.mem_part_self.mpr hv₁)
    rw [hsplit1, hsplit2, hcard1, hcard3, hcard2]
    omega

/-- Recurrence for `tRect (n + 1) k` in terms of `tRect n`, `rRect n`, and `qRect n`. -/
theorem tRect_recurrence {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    tRect (n + 1) k = tRect n k + rRect n (k - 1) + 2 * qRect n k := by
  rw [tRect_recurrence_eq_rRect hn k, rRect_eq_tRect_add_qRect n k]; omega

/-- Recurrence for `qRect (n + 1) k` in Brown's coupled system. -/
theorem qRect_recurrence {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    qRect (n + 1) k = 2 * rRect n (k - 1) + rRect n (k - 2) + qRect n k := by
  classical
  rcases le_or_gt k 0 with hk0 | hkpos
  · rcases lt_or_eq_of_le hk0 with hkneg | rfl
    · rw [qRect_of_neg hkneg, rRect_of_neg (by omega), rRect_of_neg (by omega), qRect_of_neg hkneg]
    · have hq0' : qRect (n + 1) 0 = 0 := by
        have := rRect_eq_tRect_add_qRect (n + 1) 0
        have := rRect_of_pos_zero (n := n + 1) (by omega); omega
      have hq0 : qRect n 0 = 0 := by
        have := rRect_eq_tRect_add_qRect n 0; have := rRect_of_pos_zero hn; omega
      rw [hq0', rRect_of_neg (by omega), rRect_of_neg (by omega), hq0]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
    have hm1 : 1 ≤ m := by omega
    rw [qRect_ofNat]
    let u₀ := lastCol0 n; let u₁ := lastCol1 n
    let v₀ := prevCol0 n hn; let v₁ := prevCol1 n hn
    let s₀ := firstCols n
    let s₁ : Finset (Fin (n + 1) × Fin 2) := Finset.univ.erase u₁
    have hu_ne : u₀ ≠ u₁ := lastCol0_ne_lastCol1 n
    have hv₀ : v₀ ∈ s₀ := prevCol0_mem_firstCols hn
    have hv₁ : v₁ ∈ s₀ := prevCol1_mem_firstCols hn
    have hu₀_not_s₀ : u₀ ∉ s₀ := by rw [mem_firstCols_iff]; simp [u₀, lastCol0]
    have hs₀₁ : s₀ ≤ s₁ := fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxu₁ ↦ ((mem_firstCols_iff x).mp hx) (hxu₁ ▸ rfl), Finset.mem_univ x⟩
    have hv₁_s₁ : v₁ ∈ s₁ := hs₀₁ hv₁
    have hu₀_s₁ : u₀ ∈ s₁ := Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u₀⟩
    have hc₀ : s₀ ∪ ({u₀} : Finset _) = s₁ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, s₁, Finset.mem_erase,
        Finset.mem_univ, and_true, s₀, mem_firstCols_iff]
      refine ⟨fun hx ↦ hx.elim (fun hne h ↦ hne (congrArg Prod.fst h)) (fun hxu ↦ hxu ▸ hu_ne),
        fun hne ↦ ?_⟩
      by_cases hlast : x.1 = Fin.last n
      · right; apply Prod.ext hlast; apply Fin.ext
        have hx2 : x.2.1 < 2 := x.2.2
        by_cases hr : x.2.1 = 0
        · exact hr
        · have hr1 : x.2.1 = 1 := by omega
          exact absurd (Prod.ext hlast (Fin.ext hr1)) hne
      · exact Or.inl hlast
    have hc₁ : s₁ ∪ ({u₁} : Finset _) = Finset.univ := by
      rw [Finset.union_comm, ← Finset.insert_eq]; exact Finset.insert_erase (Finset.mem_univ u₁)
    have hs₁ : s₁ ≤ Finset.univ := Finset.erase_subset u₁ Finset.univ
    have hadj_v₁u₁ : (chocolateGraph (n + 1)).Adj v₁ u₁ :=
      (adj_firstCols_lastCol1_iff hn hv₁).mpr rfl
    have hadj_v₀u₀ : (chocolateGraph (n + 1)).Adj v₀ u₀ :=
      (adj_firstCols_lastCol0_iff hn hv₀).mpr rfl
    have hadj_u₀_all : ∀ x ∈ s₀, (chocolateGraph (n + 1)).Adj x u₀ ↔ x = v₀ :=
      fun _ hxs₀ ↦ adj_firstCols_lastCol0_iff hn hxs₀
    have hadj_u₁_part : ∀ P : Finpartition Finset.univ,
        (chocolateGraph (n + 1)).IsComposition P → v₁ ∉ P.part u₁ → LastColSeparated (n + 1) P →
        ∀ x ∈ P.part u₁ ∩ s₁, (chocolateGraph (n + 1)).Adj x u₁ → x = v₁ := by
      intro P _ _ hsep x hx hadj_xu
      rw [lastColSeparated_succ_iff] at hsep
      rcases Finset.mem_inter.mp hx with ⟨hxP, hxs₁⟩
      rcases Finset.mem_union.mp (hc₀ ▸ hxs₁) with hxs₀ | hxu₀
      · exact (adj_firstCols_lastCol1_iff hn hxs₀).mp hadj_xu
      · rw [Finset.mem_singleton.mp hxu₀] at hxP
        exact absurd (P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ u₀))
          (P.part_mem.mpr (Finset.mem_univ u₁))
          (P.mem_part_self.mpr (Finset.mem_univ u₀)) hxP) hsep
    have hpart_s₁_u₀ {P : Finpartition Finset.univ} (hsep : P.part u₀ ≠ P.part u₁) :
        (P.restrict hs₁).part u₀ = P.part u₀ := by
      rw [Finpartition.part_restrict P hs₁ hu₀_s₁]
      exact Finset.inter_eq_left.mpr fun z hz ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hsep (P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ u₀))
          (P.part_mem.mpr (Finset.mem_univ u₁)) hz
          (h.symm ▸ P.mem_part_self.mpr (Finset.mem_univ u₁))), Finset.mem_univ z⟩
    have hres_s₁ : ∀ P : Finpartition Finset.univ,
        (chocolateGraph (n + 1)).IsComposition P → LastColSeparated (n + 1) P →
        (chocolateGraph (n + 1)).IsComposition (P.restrict hs₁) := by
      intro P hcomp hsep
      rw [lastColSeparated_succ_iff] at hsep
      intro D hD
      by_cases hu₀D : u₀ ∈ D
      · have hDu₀ : D = P.part u₀ := by
          rw [← hpart_s₁_u₀ hsep]; exact ((P.restrict hs₁).part_eq_of_mem hD hu₀D).symm
        rw [hDu₀]; exact hcomp.connected_part (Finset.mem_univ u₀)
      · have hDs₀ : D ⊆ s₀ := fun z hz ↦
          (Finset.mem_union.mp (hc₀ ▸ (P.restrict hs₁).le hD hz)).resolve_right fun hzu₀ ↦
            hu₀D (by rw [← Finset.mem_singleton.mp hzu₀]; exact hz)
        have hD' : D ∈ (P.parts.image (· ∩ s₁)).erase ∅ := by
          simpa [Finpartition.parts_restrict] using hD
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hD') with ⟨C, hCp, hCD⟩
        have hD_s₀ : D ∈ (P.restrict (hs₀₁.trans hs₁)).parts := by
          rw [Finpartition.parts_restrict]
          refine Finset.mem_erase.mpr ⟨(P.restrict hs₁).ne_empty hD,
            Finset.mem_image.mpr ⟨C, hCp, ?_⟩⟩
          ext z; simp only [Finset.mem_inter]
          refine ⟨fun ⟨hzC, hzs₀⟩ ↦ ?_, fun hzD ↦ ⟨?_, hDs₀ hzD⟩⟩
          · rw [← hCD]; exact Finset.mem_inter.mpr ⟨hzC, hs₀₁ hzs₀⟩
          · rw [← hCD] at hzD; exact (Finset.mem_inter.mp hzD).1
        exact isComposition_restrict_firstCols hn hcomp D hD_s₀
    have hres_s₀ : ∀ P₁ : Finpartition s₁,
        (chocolateGraph (n + 1)).IsComposition P₁ → True →
        (chocolateGraph (n + 1)).IsComposition (P₁.restrict hs₀₁) :=
      fun _ hcomp₁ _ ↦ isComposition_restrict_single_boundary hu₀_not_s₀ hc₀ hs₀₁ hadj_u₀_all hcomp₁
    have hres_s₀' : ∀ P₁ : Finpartition s₁,
        (chocolateGraph (n + 1)).IsComposition P₁ → (v₁ ∉ P₁.part u₀) →
        (chocolateGraph (n + 1)).IsComposition (P₁.restrict hs₀₁) :=
      fun _ hcomp₁ _ ↦ isComposition_restrict_single_boundary hu₀_not_s₀ hc₀ hs₀₁ hadj_u₀_all hcomp₁
    have hu₁_not_s₁ : u₁ ∉ s₁ := Finset.notMem_erase u₁ Finset.univ
    let Qset := @Finset.filter _ (LastColSeparated (n + 1)) (Classical.decPred _)
      ((chocolateGraph (n + 1)).compositionsExact Finset.univ m)
    have hsplit_a := card_split_pred Qset (fun P ↦ v₁ ∈ P.part u₁)
    have hΦ_sep1 (P : Finpartition Finset.univ) (_ : (chocolateGraph (n + 1)).IsComposition P)
        (hv₁P : v₁ ∈ P.part u₁) :
        LastColSeparated (n + 1) P ↔ v₁ ∉ (P.restrict hs₁).part u₀ := by
      rw [lastColSeparated_succ_iff]
      refine ⟨fun hsep hv₁_0 ↦ ?_, fun hv₁_0 heq ↦ hv₁_0 ?_⟩
      · rw [hpart_s₁_u₀ hsep] at hv₁_0
        exact hsep (P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ u₀))
          (P.part_mem.mpr (Finset.mem_univ u₁)) hv₁_0 hv₁P)
      · rw [Finpartition.part_restrict P hs₁ hu₀_s₁, Finset.mem_inter]
        exact ⟨heq ▸ hv₁P, hv₁_s₁⟩
    have hΦ_sep0_mpr (P : Finpartition Finset.univ) (_ : (chocolateGraph (n + 1)).IsComposition P)
        (hpu₁ : P.part u₁ = {u₁}) (_ : True) : LastColSeparated (n + 1) P := by
      rw [lastColSeparated_succ_iff, hpu₁]
      intro heq
      have hmem := P.mem_part_self.mpr (Finset.mem_univ u₀)
      rw [heq, Finset.mem_singleton] at hmem
      exact hu_ne hmem
    have hΦ_s₀_sep (P₁ : Finpartition s₁) (_ : (chocolateGraph (n + 1)).IsComposition P₁)
        (hv₀P₁ : v₀ ∈ P₁.part u₀) :
        v₁ ∉ P₁.part u₀ ↔ (P₁.restrict hs₀₁).part v₀ ≠ (P₁.restrict hs₀₁).part v₁ := by
      have hpu₀ : P₁.part v₀ = P₁.part u₀ :=
        P₁.eq_of_mem_parts (P₁.part_mem.mpr (hs₀₁ hv₀)) (P₁.part_mem.mpr hu₀_s₁)
          (P₁.mem_part_self.mpr (hs₀₁ hv₀)) hv₀P₁
      have hres_v₀ : (P₁.restrict hs₀₁).part v₀ = P₁.part u₀ ∩ s₀ := by
        rw [Finpartition.part_restrict P₁ hs₀₁ hv₀, hpu₀]
      refine ⟨fun hnot heq ↦ hnot ?_, fun hne hv₁_mem ↦ hne ?_⟩
      · have hv₁_mem : v₁ ∈ (P₁.restrict hs₀₁).part v₀ := by
          rw [heq]; exact (P₁.restrict hs₀₁).mem_part_self.mpr hv₁
        rw [hres_v₀, Finset.mem_inter] at hv₁_mem; exact hv₁_mem.1
      · exact (P₁.restrict hs₀₁).eq_of_mem_parts ((P₁.restrict hs₀₁).part_mem.mpr hv₀)
          ((P₁.restrict hs₀₁).part_mem.mpr hv₁)
          (by rw [hres_v₀]; exact Finset.mem_inter.mpr ⟨hv₁_mem, hv₁⟩)
          ((P₁.restrict hs₀₁).mem_part_self.mpr hv₁)
    let S₁_notv₁ := @Finset.filter _ (fun P₁ ↦ v₁ ∉ P₁.part u₀) (Classical.decPred _)
      ((chocolateGraph (n + 1)).compositionsExact s₁ m)
    have hcase1 : #(Qset.filter (fun P ↦ v₁ ∈ P.part u₁)) = #S₁_notv₁ := by
      rw [card_filter_filter_comm]
      exact card_filter_compositions_adjoin_vertex hu₁_not_s₁ hv₁_s₁ hc₁ hs₁ hadj_v₁u₁
        (LastColSeparated (n + 1)) (fun P₁ ↦ v₁ ∉ P₁.part u₀) hres_s₁ hΦ_sep1 m
    have hsplit_1 := card_split_pred S₁_notv₁ (fun P₁ ↦ v₀ ∈ P₁.part u₀)
    have hcase1a : #(S₁_notv₁.filter (fun P₁ ↦ v₀ ∈ P₁.part u₀)) = qRect n m := by
      rw [card_filter_filter_comm,
        card_filter_compositions_adjoin_vertex hu₀_not_s₀ hv₀ hc₀ hs₀₁ hadj_v₀u₀
          (fun P₁ ↦ v₁ ∉ P₁.part u₀) (fun Q ↦ Q.part v₀ ≠ Q.part v₁) hres_s₀' hΦ_s₀_sep m]
      exact card_compositionsExact_firstCols_sep hn m
    have hcase1b : #(S₁_notv₁.filter (fun P₁ ↦ v₀ ∉ P₁.part u₀)) = rRect n ((m : ℤ) - 1) := by
      rw [card_filter_filter_comm,
        card_filter_compositions_singleton_vertex hu₀_not_s₀ hv₀ hc₀ hs₀₁
          (fun P₁ ↦ v₁ ∉ P₁.part u₀) (fun _ ↦ True)
          (fun _ _ _ _ x hx hadj ↦ (hadj_u₀_all x (Finset.mem_inter.mp hx).2).mp hadj)
          hres_s₀' (fun _ _ _ _ ↦ trivial)
          (fun _ _ hpu₀ _ ↦ by
            rw [hpu₀, Finset.mem_singleton]; exact fun h ↦ hu₀_not_s₀ (h ▸ hv₁)) m]
      rw [ite_eq_right_iff.mpr (fun hm0 ↦ absurd hm0 (by omega)), filter_true_classical,
        card_compositionsExact_firstCols]
      congr 1; omega
    let S₁_prev := (chocolateGraph (n + 1)).compositionsExact s₁ (m - 1)
    have hcase2 : #(Qset.filter (fun P ↦ v₁ ∉ P.part u₁)) = #S₁_prev := by
      rw [card_filter_filter_comm,
        card_filter_compositions_singleton_vertex hu₁_not_s₁ hv₁_s₁ hc₁ hs₁
          (LastColSeparated (n + 1)) (fun _ ↦ True) hadj_u₁_part hres_s₁
          (fun _ _ _ _ ↦ trivial) hΦ_sep0_mpr m]
      rw [ite_eq_right_iff.mpr (fun hm0 ↦ absurd hm0 (by omega)), filter_true_classical]
    have hsplit_2 := card_split_pred S₁_prev (fun P₁ ↦ v₀ ∈ P₁.part u₀)
    have hcase2a : #(S₁_prev.filter (fun P₁ ↦ v₀ ∈ P₁.part u₀)) = rRect n ((m : ℤ) - 1) := by
      rw [card_filter_and_true,
        card_filter_compositions_adjoin_vertex hu₀_not_s₀ hv₀ hc₀ hs₀₁ hadj_v₀u₀
          (fun _ ↦ True) (fun _ ↦ True) hres_s₀ (fun _ _ _ ↦ Iff.rfl) (m - 1),
        filter_true_classical, card_compositionsExact_firstCols]
      congr 1; omega
    have hcase2b : #(S₁_prev.filter (fun P₁ ↦ v₀ ∉ P₁.part u₀)) = rRect n ((m : ℤ) - 2) := by
      rw [card_filter_and_true,
        card_filter_compositions_singleton_vertex hu₀_not_s₀ hv₀ hc₀ hs₀₁
          (fun _ ↦ True) (fun _ ↦ True)
          (fun _ _ _ _ x hx hadj ↦ (hadj_u₀_all x (Finset.mem_inter.mp hx).2).mp hadj)
          hres_s₀ (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (m - 1)]
      by_cases hm2 : m = 1
      · subst hm2
        rw [show 1 - 1 = 0 from rfl, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact (rRect_of_neg (by omega)).symm
      · rw [ite_eq_right_iff.mpr (fun hm0 ↦ absurd hm0 (by omega)), filter_true_classical,
          card_compositionsExact_firstCols]
        congr 1; omega
    rw [hsplit_a, hcase1, hsplit_1, hcase1a, hcase1b, hcase2, hsplit_2, hcase2a, hcase2b]
    omega

/-- First equation of Brown's coupled recurrence system:
$r_k(n + 1) = r_k(n) + 3 r_{k - 1}(n) + r_{k - 2}(n) + 2 q_k(n)$ for $n \ge 1$. -/
theorem rRect_step_recurrence {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    rRect (n + 1) k = rRect n k + 3 * rRect n (k - 1) + rRect n (k - 2) + 2 * qRect n k := by
  rw [rRect_eq_tRect_add_qRect (n + 1) k, tRect_recurrence_eq_rRect hn k, qRect_recurrence hn k]
  omega

/-- Brown's coupled recurrence system for $r_k(n + 1)$ and $q_k(n + 1)$ ($n \ge 1$). -/
theorem brown_recurrence {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    rRect (n + 1) k = rRect n k + 3 * rRect n (k - 1) + rRect n (k - 2) + 2 * qRect n k ∧
      qRect (n + 1) k = 2 * rRect n (k - 1) + rRect n (k - 2) + qRect n k :=
  ⟨rRect_step_recurrence hn k, qRect_recurrence hn k⟩

/-! ### 3. Eliminated Recurrences and Total Division Counts -/

private theorem qRect_le_rRect (n : ℕ) (k : ℤ) : qRect n k ≤ rRect n k := by
  have h := rRect_eq_tRect_add_qRect n k
  omega

private theorem qRect_eq_zero_of_two_mul_lt {n : ℕ} {k : ℤ} (hk : 2 * (n : ℤ) < k) :
    qRect n k = 0 := by
  have hle := qRect_le_rRect n k
  rw [rRect_eq_zero_of_two_mul_lt hk] at hle; omega

/-- Eliminated two-step recurrence for $r_k(n + 1)$ ($n \ge 2$):
$r_k(n + 1) = r_{k - 2}(n) + 3 r_{k - 1}(n) + 2 r_k(n) + r_{k - 2}(n - 1)
+ r_{k - 1}(n - 1) - r_k(n - 1)$. -/
theorem rRect_recurrence {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    (rRect (n + 1) k : ℤ) = rRect n (k - 2) + 3 * rRect n (k - 1) + 2 * rRect n k +
      rRect (n - 1) (k - 2) + rRect (n - 1) (k - 1) - rRect (n - 1) k := by
  have h1 := rRect_step_recurrence (show 1 ≤ n by omega) k
  have h2 := rRect_step_recurrence (n := n - 1) (by omega) k
  have h3 := qRect_recurrence (n := n - 1) (by omega) k
  rw [show n - 1 + 1 = n by omega] at h2 h3
  omega

/-- Exact division counts of a $2 \times 2$ chocolate bar into $1, 2, 3, 4$ parts:
$r_1(2) = 1$, $r_2(2) = 6$, $r_3(2) = 4$, and $r_4(2) = 1$. -/
theorem rRect_two_values :
    rRect 2 1 = 1 ∧ rRect 2 2 = 6 ∧ rRect 2 3 = 4 ∧ rRect 2 4 = 1 := by
  have h2 := rRect_step_recurrence (n := 1) le_rfl 2
  have h3 := rRect_step_recurrence (n := 1) le_rfl 3
  have hr10 : rRect 1 0 = 0 := rRect_of_pos_zero le_rfl
  have hr11 : rRect 1 1 = 1 := rRect_of_pos_one le_rfl
  have hr12 : rRect 1 2 = 1 := rRect_one_two
  have hr13 : rRect 1 3 = 0 := rRect_eq_zero_of_two_mul_lt (by omega)
  have hq12 : qRect 1 2 = 1 := qRect_one_two
  have hq13 : qRect 1 3 = 0 := qRect_eq_zero_of_two_mul_lt (by omega)
  norm_num at h2 h3
  rw [hr12, hr11, hr10, hq12] at h2
  rw [hr13, hr12, hr11, hq13] at h3
  exact ⟨rRect_of_pos_one (by omega), h2, h3, by simpa using rRect_two_mul_self 2⟩

/-- An empty $2 \times 0$ chocolate bar has exactly $1$ (empty) division. -/
theorem rRectTotal_zero : rRectTotal 0 = 1 := by
  rw [rRectTotal_eq_sum, Finset.sum_range_one]
  exact rRect_zero_zero

/-- A $2 \times 1$ chocolate bar has $2$ total divisions. -/
theorem rRectTotal_one : rRectTotal 1 = 2 := by
  rw [rRectTotal_eq_sum, show 2 * 1 + 1 = 2 + 1 from rfl, Finset.sum_range_succ,
    show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
    show ((0 : ℕ) : ℤ) = 0 by norm_num, show ((1 : ℕ) : ℤ) = 1 by norm_num,
    show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num,
    rRect_of_pos_zero le_rfl, rRect_of_pos_one le_rfl, rRect_one_two]

private noncomputable def qRectTotal (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 * n + 1), qRect n k

private theorem rRectTotal_step {m : ℕ} (hm : 1 ≤ m) :
    rRectTotal (m + 1) = 5 * rRectTotal m + 2 * qRectTotal m ∧
      qRectTotal (m + 1) = 3 * rRectTotal m + qRectTotal m := by
  have hs0 : ∑ k ∈ Finset.range (2 * (m + 1) + 1), rRect m k = rRectTotal m := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, rRect_eq_zero_of_two_mul_lt (by omega),
      rRect_eq_zero_of_two_mul_lt (by omega), ← rRectTotal_eq_sum]
    omega
  have hs1 : ∑ k ∈ Finset.range (2 * (m + 1) + 1), rRect m ((k : ℤ) - 1) = rRectTotal m := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Finset.sum_range_succ',
      rRect_of_neg (by omega), add_zero]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      rRect_eq_zero_of_two_mul_lt (by omega), ← rRectTotal_eq_sum]
    omega
  have hs2 : ∑ k ∈ Finset.range (2 * (m + 1) + 1), rRect m ((k : ℤ) - 2) = rRectTotal m := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Finset.sum_range_succ',
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, Finset.sum_range_succ',
      rRect_of_neg (by omega), rRect_of_neg (by omega), add_zero, add_zero, rRectTotal_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (rRect m) (by push_cast; ring)
  have hq0 : ∑ k ∈ Finset.range (2 * (m + 1) + 1), qRect m k = qRectTotal m := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, qRect_eq_zero_of_two_mul_lt (by omega),
      qRect_eq_zero_of_two_mul_lt (by omega), qRectTotal]
    omega
  have hr : rRectTotal (m + 1) = 5 * rRectTotal m + 2 * qRectTotal m := by
    rw [rRectTotal_eq_sum]
    have hcongr : ∑ k ∈ Finset.range (2 * (m + 1) + 1), rRect (m + 1) k =
        ∑ k ∈ Finset.range (2 * (m + 1) + 1),
          (rRect m k + 3 * rRect m ((k : ℤ) - 1) + rRect m ((k : ℤ) - 2) + 2 * qRect m k) :=
      Finset.sum_congr rfl fun k _ ↦ rRect_step_recurrence hm k
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hs0, hs1, hs2, hq0]
    omega
  have hq : qRectTotal (m + 1) = 3 * rRectTotal m + qRectTotal m := by
    rw [qRectTotal]
    have hcongr : ∑ k ∈ Finset.range (2 * (m + 1) + 1), qRect (m + 1) k =
        ∑ k ∈ Finset.range (2 * (m + 1) + 1),
          (2 * rRect m ((k : ℤ) - 1) + rRect m ((k : ℤ) - 2) + qRect m k) :=
      Finset.sum_congr rfl fun k _ ↦ qRect_recurrence hm k
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2, hq0]
    omega
  exact ⟨hr, hq⟩

/-- A $2 \times 2$ chocolate bar has $12$ total divisions. -/
theorem rRectTotal_two : rRectTotal 2 = 12 := by
  have hq10 : qRect 1 0 = 0 := by
    have := qRect_le_rRect 1 0; have := rRect_of_pos_zero le_rfl; omega
  have hqtot : qRectTotal 1 = 1 := by
    rw [qRectTotal, show 2 * 1 + 1 = 2 + 1 from rfl, Finset.sum_range_succ,
      show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      show ((0 : ℕ) : ℤ) = 0 by norm_num, show ((1 : ℕ) : ℤ) = 1 by norm_num,
      show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num, hq10, qRect_one_one, qRect_one_two]
  rw [(rRectTotal_step (m := 1) le_rfl).1, rRectTotal_one, hqtot]

/-- Total division count $r(n)$ of a $2 \times n$ chocolate bar satisfies
$r(n + 1) = 6 r(n) + r(n - 1)$ for $n \ge 2$ (OEIS A078469). -/
theorem rRectTotal_recurrence {n : ℕ} (hn : 2 ≤ n) :
    rRectTotal (n + 1) = 6 * rRectTotal n + rRectTotal (n - 1) := by
  rcases rRectTotal_step (show 1 ≤ n by omega) with ⟨hr1, _⟩
  rcases rRectTotal_step (show 1 ≤ n - 1 by omega) with ⟨hr0, hq0⟩
  rw [show n - 1 + 1 = n by omega] at hr0 hq0
  omega

/-- A $2 \times 3$ chocolate bar has $74$ total divisions. -/
theorem rRectTotal_three : rRectTotal 3 = 74 := by
  have h := rRectTotal_recurrence (n := 2) le_rfl
  rw [rRectTotal_two, rRectTotal_one] at h
  exact h

/-! ### 4. Small-$k$ Recurrences, Hexagonal Closed Form, and Column Binomial Recurrence -/

/-- Constant recurrence $r_1(n) = r_1(n - 1)$ for $n \ge 2$. -/
theorem rRect_k_one_recurrence {n : ℕ} (hn : 2 ≤ n) : rRect n 1 = rRect (n - 1) 1 := by
  rw [rRect_of_pos_one (by omega), rRect_of_pos_one (by omega)]

/-- Inhomogeneous second-order recurrence $r_2(n) = 2 r_2(n - 1) - r_2(n - 2) + 4$ for $n \ge 2$. -/
theorem rRect_two_inhomogeneous_recurrence {n : ℕ} (hn : 2 ≤ n) :
    (rRect n 2 : ℤ) = 2 * rRect (n - 1) 2 - rRect (n - 2) 2 + 4 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [rRect_two_values.2.1, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
      rRect_one_two, rRect_zero_of_ne (by omega)]
    norm_num
  · have h := rRect_recurrence (n := n - 1) (by omega) 2
    rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at h
    norm_num at h
    rw [rRect_of_pos_zero (by omega), rRect_of_pos_zero (by omega),
      rRect_of_pos_one (by omega), rRect_of_pos_one (by omega)] at h
    omega

/-- Homogeneous third-order recurrence
$r_2(n) = 3 r_2(n - 1) - 3 r_2(n - 2) + r_2(n - 3)$ for $n \ge 3$. -/
theorem rRect_k_two_recurrence {n : ℕ} (hn : 3 ≤ n) :
    (rRect n 2 : ℤ) = 3 * rRect (n - 1) 2 - 3 * rRect (n - 2) 2 + rRect (n - 3) 2 := by
  have h1 := rRect_two_inhomogeneous_recurrence (show 2 ≤ n by omega)
  have h2 := rRect_two_inhomogeneous_recurrence (n := n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at h2
  omega

private theorem rRect_two_closed_form_int (n : ℕ) :
    (rRect n 2 : ℤ) = (n : ℤ) * (2 * (n : ℤ) - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [rRect_zero_of_ne (by norm_num)]; norm_num
    · simp [rRect_one_two]
    · rw [rRect_two_inhomogeneous_recurrence (by omega),
        show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl,
        ih (m + 1) (by omega), ih m (by omega)]
      push_cast; ring

/-- Closed-form hexagonal number formula $r_2(n) = n (2n - 1)$ for all $n \ge 0$ (OEIS A000384). -/
theorem rRect_two_closed_form (n : ℕ) : rRect n 2 = n * (2 * n - 1) := by
  rcases n with _ | m
  · exact rRect_zero_of_ne (by norm_num)
  · apply Int.ofNat.inj
    change (rRect (m + 1) 2 : ℤ) = (((m + 1) * (2 * (m + 1) - 1) : ℕ) : ℤ)
    rw [rRect_two_closed_form_int (m + 1)]
    have hsub : ((2 * (m + 1) - 1 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) - 1 := by omega
    push_cast [hsub]; ring

private theorem second_diff_alternating_choose_sum (M : ℕ) (f : ℕ → ℤ) :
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
    intro r _
    have hp1 := Nat.choose_succ_succ' M r
    have hp2 := Nat.choose_succ_succ' M (r + 1)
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
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hcomb
  linear_combination hsum_eq

/-- Column alternating binomial recurrence
$\sum_{j=0}^{2k - 1} (-1)^j \binom{2k - 1}{j} r_k(n - j) = 0$ for $k \ge 1$ and $2k \le n$. -/
theorem rRect_binom_recurrence {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ∑ j ∈ Finset.range (2 * k),
      (-1 : ℤ) ^ j * ((2 * k - 1).choose j : ℤ) * (rRect (n - j) k : ℤ) = 0 := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [show 2 * 1 = 2 from rfl, show 2 * 1 - 1 = 1 from rfl,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : rRect n 1 = 1 := rRect_of_pos_one (by omega)
      have h1 : rRect (n - 1) 1 = 1 := rRect_of_pos_one (by omega)
      simp only [Nat.sub_zero, Nat.cast_one, h0, h1]
      norm_num
    · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
      · rw [show 2 * 2 = 4 from rfl, show 2 * 2 - 1 = 3 from rfl,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hrec := rRect_k_two_recurrence (n := n) (by omega)
        simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
        have hc1 : (Nat.choose 3 1 : ℤ) = 3 := by decide
        have hc2 : (Nat.choose 3 2 : ℤ) = 3 := by decide
        have hc3 : (Nat.choose 3 3 : ℤ) = 1 := by decide
        rw [hc1, hc2, hc3]; norm_num
        change (rRect n 2 : ℤ) + -(3 * (rRect (n - 1) 2 : ℤ)) + 3 * (rRect (n - 2) 2 : ℤ) +
          -(rRect (n - 3) 2 : ℤ) = 0
        omega
      · let M := 2 * k - 3
        let L := 2 * k - 5
        let f : ℕ → ℤ := fun j ↦ (rRect (n - j) k : ℤ)
        let g : ℕ → ℤ := fun i ↦ (rRect (n - 1 - i) (k - 2 : ℕ) : ℤ) +
          (rRect (n - 2 - i) (k - 2 : ℕ) : ℤ)
        change ∑ j ∈ Finset.range (2 * k), (-1 : ℤ) ^ j * ((2 * k - 1).choose j : ℤ) * f j = 0
        rw [show 2 * k - 1 = M + 2 by dsimp [M]; omega,
          show 2 * k = M + 3 by dsimp [M]; omega, ← second_diff_alternating_choose_sum M f]
        have hstep : ∑ i ∈ Finset.range (M + 1),
            (-1 : ℤ) ^ i * (M.choose i : ℤ) * (f i - 2 * f (i + 1) + f (i + 2)) =
            3 * (∑ i ∈ Finset.range (2 * (k - 1)),
              (-1 : ℤ) ^ i * ((2 * (k - 1) - 1).choose i : ℤ) *
                (rRect (n - 1 - i) (k - 1 : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range (2 * (k - 1)),
              (-1 : ℤ) ^ i * ((2 * (k - 1) - 1).choose i : ℤ) *
                (rRect (n - 2 - i) (k - 1 : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range (L + 3), (-1 : ℤ) ^ i * ((L + 2).choose i : ℤ) * g i) := by
          have hML : L + 3 = M + 1 := by dsimp [L, M]; omega
          have hM1 : 2 * (k - 1) = M + 1 := by dsimp [M]; omega
          have hMch : 2 * (k - 1) - 1 = M := by dsimp [M]; omega
          have hLch : L + 2 = M := by dsimp [L, M]; omega
          rw [hML, hMch, hM1, hLch, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hrec := rRect_recurrence (n := n - 1 - i) (by dsimp [M] at hi; omega) k
          rw [show n - 1 - i + 1 = n - i by dsimp [M] at hi; omega,
            show n - 1 - i - 1 = n - 2 - i by omega,
            show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
            show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega] at hrec
          have hdiff : f i - 2 * f (i + 1) + f (i + 2) =
              3 * (rRect (n - 1 - i) (k - 1 : ℕ) : ℤ) +
                (rRect (n - 2 - i) (k - 1 : ℕ) : ℤ) + g i := by
            dsimp [f, g]
            rw [show n - (i + 1) = n - 1 - i by omega, show n - (i + 2) = n - 2 - i by omega]
            omega
          rw [hdiff]; ring
        have hg_zero : ∑ i ∈ Finset.range (L + 3),
            (-1 : ℤ) ^ i * ((L + 2).choose i : ℤ) * g i = 0 := by
          rw [← second_diff_alternating_choose_sum L g]
          have hg_exp : ∑ r ∈ Finset.range (L + 1),
              (-1 : ℤ) ^ r * (L.choose r : ℤ) * (g r - 2 * g (r + 1) + g (r + 2)) =
              (∑ r ∈ Finset.range (2 * (k - 2)),
                (-1 : ℤ) ^ r * ((2 * (k - 2) - 1).choose r : ℤ) *
                  (rRect (n - 1 - r) (k - 2 : ℕ) : ℤ)) -
              (∑ r ∈ Finset.range (2 * (k - 2)),
                (-1 : ℤ) ^ r * ((2 * (k - 2) - 1).choose r : ℤ) *
                  (rRect (n - 2 - r) (k - 2 : ℕ) : ℤ)) -
              (∑ r ∈ Finset.range (2 * (k - 2)),
                (-1 : ℤ) ^ r * ((2 * (k - 2) - 1).choose r : ℤ) *
                  (rRect (n - 3 - r) (k - 2 : ℕ) : ℤ)) +
              (∑ r ∈ Finset.range (2 * (k - 2)),
                (-1 : ℤ) ^ r * ((2 * (k - 2) - 1).choose r : ℤ) *
                  (rRect (n - 4 - r) (k - 2 : ℕ) : ℤ)) := by
            rw [show 2 * (k - 2) - 1 = L by dsimp [L]; omega,
              show 2 * (k - 2) = L + 1 by dsimp [L]; omega,
              ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp [g]
            rw [show n - 1 - (r + 1) = n - 2 - r by omega,
              show n - 2 - (r + 1) = n - 3 - r by omega,
              show n - 1 - (r + 2) = n - 3 - r by omega,
              show n - 2 - (r + 2) = n - 4 - r by omega]
            ring
          rw [hg_exp, ih (k - 2) (by omega) (by omega) (n := n - 1) (by omega),
            ih (k - 2) (by omega) (by omega) (n := n - 2) (by omega),
            ih (k - 2) (by omega) (by omega) (n := n - 3) (by omega),
            ih (k - 2) (by omega) (by omega) (n := n - 4) (by omega)]
          ring
        rw [hstep, ih (k - 1) (by omega) (by omega) (n := n - 1) (by omega),
          ih (k - 1) (by omega) (by omega) (n := n - 2) (by omega), hg_zero]
        ring

end Papers.arxiv_2304_12121
