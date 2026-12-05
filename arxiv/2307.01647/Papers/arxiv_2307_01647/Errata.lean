module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "The degree and
   codegree threshold for generalized triangle and some trees covering", arXiv:2307.01647,
   https://arxiv.org/abs/2307.01647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01647.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes and Refutations for Generalized Triangles, Stars, and Girth
(`arXiv:2307.01647`)

Concrete counterexamples and standard-Lean-axiom refutations for literal statement discrepancies in
Sections 1–3.1 of Ran Gu and Shuaichao Wang (2023), *The degree and codegree threshold for
generalized triangle and some trees covering* (`arXiv:2307.01647`, `CC BY 4.0`). Linear-path
errata, sharp repairs, and standing-hypothesis non-vacuity witnesses live in
`Papers.arxiv_2307_01647.ErrataPaths`.

## Main declarations

- Generalized triangle degree lower bound (`document.tex:237,504-506`):
  `constG3_seven_minDegree`, `obs_nnn_literal_false`,
  `coveringDegThreshold_seven_genTriangle_le_five`, `thm_ccc_i_lower_literal_false`.
- `3`-star covering at `n = 7` (`document.tex:304-310`): `fin7S3Counterexample_minCodegree`,
  `fin7S3Counterexample_not_embeds`, `fin7S3Counterexample_not_hasCovering`,
  `thm_s32_literal_false`, `cor_s32_literal_false`.
- Minimum-degree cycle claim (`document.tex:760-762`): `thm_girth_literal_false`.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2307_01647

/-! ### 1. Disproof of Literal Generalized-Triangle Degree Lower Bound -/

section GenTriangleSevenErratum

/-- The `7`-vertex construction `constG3 7` has minimum vertex degree `3`, below `49 / 9`. -/
theorem constG3_seven_minDegree : (constG3 7).minDegree = 3 := by
  have hed : (constG3 7).edges = {{1, 4, 0}, {1, 5, 0}, {1, 6, 0}, {2, 4, 0}, {2, 5, 0},
      {2, 6, 0}, {3, 4, 0}, {3, 5, 0}, {3, 6, 0}} := by
    ext e; rw [mem_constG3Part_edges_iff, show (7 + 2) / 3 = 3 by omega]; constructor
    · rintro (⟨hcard, hall⟩ | ⟨a₁, a₂, c, _, _, _, _, hc0 | _, rfl⟩)
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < #e); have := hall v hv; have := v.isLt; omega
      · have : c = 0 := Fin.ext hc0; subst this
        have h1 : a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by simp only [Fin.ext_iff]; dsimp; omega
        have h2 : a₂ = 4 ∨ a₂ = 5 ∨ a₂ = 6 := by simp only [Fin.ext_iff]; dsimp; omega
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp
      · have := c.isLt; omega
    · simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact Or.inr ⟨_, _, 0, by decide, by decide, by decide, by decide, Or.inl rfl, rfl⟩
  have hge : ∀ v : Fin 7, 3 ≤ (constG3 7).degree v := fun v ↦ by
    fin_cases v <;> rw [degree_def, incEdges_def, hed] <;> decide
  have hle : (constG3 7).degree 1 ≤ 3 := by rw [degree_def, incEdges_def, hed]; decide
  exact le_antisymm ((minDegree_le_degree _ 1).trans hle) (le_minDegree_of_forall_le_degree hge)

/-- Refutation of `n ^ 2 / 9 ≤ δ₁(constG3 n)` for all `n ≥ 5`, witnessed at `n = 7`. -/
theorem obs_nnn_literal_false :
    ¬ (∀ (n : ℕ) (hn : 5 ≤ n),
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
      (n : ℝ) ^ 2 / 9 ≤ ((constG3 n).minDegree : ℝ)) := by
  intro h; have h7 := h 7 (by omega)
  dsimp only at h7; rw [constG3_seven_minDegree] at h7; norm_num at h7

section AllowedTriples

private lemma eq_triple_of_mem {V' : Type*} [DecidableEq V'] {t : Finset V'} (ht : #t = 3)
    {a b c : V'} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ({a, b, c} : Finset V') = t :=
  eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, ht])
private lemma erase_one_eq_pair {V' : Type*} [DecidableEq V'] {t : Finset V'} (ht : #t = 3)
    {a : V'} (ha : a ∈ t) :
    ∃ b c : V', b ≠ c ∧ b ∈ t ∧ c ∈ t ∧ b ≠ a ∧ c ≠ a ∧ t.erase a = {b, c} := by
  rcases card_eq_two.mp (by rw [card_erase_of_mem ha, ht]) with ⟨b, c, hbc, her⟩
  have hb := mem_erase.mp (her ▸ mem_insert_self b {c})
  have hc := mem_erase.mp (her ▸ mem_insert_of_mem (mem_singleton_self c))
  exact ⟨b, c, hbc, hb.2, hc.2, hb.1, hc.1, her⟩
private lemma erase_two_eq_singleton {V' : Type*} [DecidableEq V'] {t : Finset V'}
    (ht : #t = 3) {a b : V'} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) :
    ∃ c : V', c ∈ t ∧ c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset V') = t := by
  rcases card_eq_one.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩),
    card_erase_of_mem ha, ht] : #((t.erase a).erase b) = 1) with ⟨c, hc⟩
  have h1 := mem_erase.mp (hc ▸ mem_singleton_self c); have h2 := mem_erase.mp h1.2
  exact ⟨c, h2.2, h2.1, h1.1, eq_triple_of_mem ht ha hb h2.2 hab h2.1.symm h1.1.symm⟩
private lemma card_union3_le {α : Type*} [DecidableEq α] (A B C : Finset α) :
    #(A ∪ B ∪ C) ≤ #A + #B + #C :=
  (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A B) _)

variable {V' : Type*} [Fintype V']

private def isAT (G : SimpleGraph V') (t : Finset V') : Prop := t.card = 3 ∧
  (∀ a ∈ t, ∀ b ∈ t, a ≠ b → ∀ x ∉ t, ¬ (G.Adj a x ∧ G.Adj b x)) ∧
  (∀ a ∈ t, ∀ b ∈ t, G.Adj a b → ∀ c ∈ t, c ≠ a → c ≠ b → ∀ y ∉ t, ¬ G.Adj c y)
private noncomputable def aT (G : SimpleGraph V') : Finset (Finset V') := by
  classical
  exact (univ.powersetCard 3).filter (isAT G)
private lemma mem_aT {G : SimpleGraph V'} {t : Finset V'} : t ∈ aT G ↔ isAT G t := by
  classical
  exact ⟨fun h ↦ (mem_filter.mp h).2,
    fun h ↦ mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h.1⟩, h⟩⟩
private lemma adjN {G : SimpleGraph V'} [DecidableRel G.Adj] {x w : V'}
    (h : w ∈ G.neighborFinset x) : G.Adj x w := (G.mem_neighborFinset x w).mp h
private lemma memN {G : SimpleGraph V'} [DecidableRel G.Adj] {x w : V'}
    (h : G.Adj x w) : w ∈ G.neighborFinset x := (G.mem_neighborFinset x w).mpr h
private lemma cardN {G : SimpleGraph V'} [DecidableRel G.Adj] {x : V'} :
    #(G.neighborFinset x) = G.degree x := G.card_neighborFinset_eq_degree x
private lemma ne_x_of_not_inc {G : SimpleGraph V'} [DecidableRel G.Adj] {x u v : V'}
    (hG : s(u, v) ∈ G.edgeFinset) (hnot : s(u, v) ∉ G.incidenceFinset x) : u ≠ x ∧ v ≠ x :=
  ⟨fun h ↦ hnot (G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp hG, h ▸ Sym2.mem_mk_left u v⟩),
   fun h ↦ hnot (G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp hG, h ▸ Sym2.mem_mk_right u v⟩)⟩
private lemma not_adj_of_deg0 {G : SimpleGraph V'} [DecidableRel G.Adj] {q : V'}
    (hq : G.degree q = 0) (w : V') (hw : G.Adj q w) : False :=
  absurd (card_eq_zero.mp (cardN.trans hq) ▸ memN hw) (notMem_empty w)

variable [DecidableEq V']

private lemma mem_erU {x w : V'} (h : w ≠ x) : w ∈ univ.erase x := mem_erase.mpr ⟨h, mem_univ _⟩
private lemma mem_sdiffU {S : Finset V'} {w : V'} (h : w ∉ S) : w ∈ univ \ S :=
  mem_sdiff.mpr ⟨mem_univ _, h⟩
private abbrev nonN (G : SimpleGraph V') [DecidableRel G.Adj] (x : V') : Finset V' :=
  (univ.erase x) \ G.neighborFinset x
private lemma mem_nonN {G : SimpleGraph V'} [DecidableRel G.Adj] {x w : V'} (h1 : w ≠ x)
    (h2 : w ∉ G.neighborFinset x) : w ∈ nonN G x := mem_sdiff.mpr ⟨mem_erU h1, h2⟩
private lemma eq_of_notN1 {G : SimpleGraph V'} [DecidableRel G.Adj] {x z w : V'}
    (hz : nonN G x = {z}) (hwx : w ≠ x) (hwN : w ∉ G.neighborFinset x) : w = z :=
  mem_singleton.mp (hz ▸ mem_nonN hwx hwN)
private lemma eq_of_notN2 {G : SimpleGraph V'} [DecidableRel G.Adj] {x y z w : V'}
    (hZ : nonN G x = {y, z}) (hwx : w ≠ x) (hwN : w ∉ G.neighborFinset x) : w = y ∨ w = z := by
  have hm : w ∈ nonN G x := mem_nonN hwx hwN
  rw [hZ] at hm; simpa [mem_insert, mem_singleton] using hm
private lemma nonN2_props {G : SimpleGraph V'} [DecidableRel G.Adj] {x y z : V'}
    (hZ : nonN G x = {y, z}) :
    y ≠ x ∧ z ≠ x ∧ y ∉ G.neighborFinset x ∧ z ∉ G.neighborFinset x :=
  have hy := mem_sdiff.mp (hZ ▸ mem_insert_self y {z})
  have hz := mem_sdiff.mp (hZ ▸ mem_insert_of_mem (mem_singleton_self z))
  ⟨(mem_erase.mp hy.1).1, (mem_erase.mp hz.1).1, hy.2, hz.2⟩
private lemma card_sdiff_incidence (G : SimpleGraph V') [DecidableRel G.Adj] (x : V') :
    #(G.edgeFinset \ G.incidenceFinset x) + G.degree x = #G.edgeFinset := by
  have h := card_sdiff_add_card_inter G.edgeFinset (G.incidenceFinset x)
  rwa [inter_eq_right.mpr (G.incidenceFinset_subset x), G.card_incidenceFinset_eq_degree] at h
omit [DecidableEq V'] in
private lemma exists_edge_not_inc {G : SimpleGraph V'} [DecidableRel G.Adj] {x : V'}
    (h : G.degree x < #G.edgeFinset) : ∃ u v : V', G.Adj u v ∧ u ≠ x ∧ v ≠ x := by
  classical
  have := card_sdiff_incidence G x
  rcases card_pos.mp (by omega : 0 < #(G.edgeFinset \ G.incidenceFinset x)) with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have ⟨heG, hn⟩ := mem_sdiff.mp he; exact ⟨u, v, G.mem_edgeFinset.mp heG, ne_x_of_not_inc heG hn⟩
omit [DecidableEq V'] in
private lemma deg_ge_of_sdiff_incidence {G : SimpleGraph V'} [DecidableRel G.Adj] {x z : V'}
    (h : ∀ u v : V', G.Adj u v → u ≠ x → v ≠ x → u = z ∨ v = z) :
    #G.edgeFinset - G.degree x ≤ G.degree z := by
  classical
  have hs := card_sdiff_incidence G x
  have hsub : G.edgeFinset \ G.incidenceFinset x ⊆ G.incidenceFinset z := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    rcases mem_sdiff.mp he with ⟨heG, hn⟩; have huv := G.mem_edgeFinset.mp heG
    have ⟨hux, hvx⟩ := ne_x_of_not_inc heG hn
    exact (h u v huv hux hvx).elim (· ▸ G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_left u v⟩)
      (· ▸ G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_right u v⟩)
  have := card_le_card hsub; rw [G.card_incidenceFinset_eq_degree] at this; omega
private lemma card_sdiff_neighbor (G : SimpleGraph V') [DecidableRel G.Adj] (x : V') :
    #(nonN G x) + G.degree x + 1 = Fintype.card V' := by
  have h := card_sdiff_add_card_inter (univ.erase x) (G.neighborFinset x)
  rw [inter_eq_right.mpr fun _ hw ↦ mem_erU (adjN hw).ne', cardN,
    card_erase_of_mem (mem_univ x), card_univ] at h
  have := Fintype.card_pos_iff.mpr ⟨x⟩
  change #(nonN G x) + G.degree x = Fintype.card V' - 1 at h; omega
private lemma toFinset_inj_on_edgeFinset {G : SimpleGraph V'} [DecidableRel G.Adj] :
    Set.InjOn Sym2.toFinset (G.edgeFinset : Set (Sym2 V')) := fun e₁ he₁ e₂ _ hEq ↦ by
  induction e₁ using Sym2.ind with | _ a₁ b₁ => induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have h12 := (G.mem_edgeFinset.mp he₁).ne
  have hm : ∀ z, z = a₁ ∨ z = b₁ → z = a₂ ∨ z = b₂ := fun z hz ↦
    Sym2.mem_iff.mp (Sym2.mem_toFinset.mp (hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr hz)))
  rcases hm a₁ (Or.inl rfl) with rfl|rfl <;> rcases hm b₁ (Or.inr rfl) with rfl|rfl <;>
    first | exact absurd rfl h12 | rfl | exact Sym2.eq_swap
private lemma card_edges_in_subset_le {G : SimpleGraph V'} [DecidableRel G.Adj]
    {S : Finset V'} (hS : #S = 3) : #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S) ≤ 3 :=
  (card_le_card_of_injOn Sym2.toFinset (t := S.powersetCard 2) (fun _ he ↦ by
    rcases mem_filter.mp (mem_coe.mp he) with ⟨heG, heS⟩
    exact mem_coe.mpr (mem_powersetCard.mpr ⟨heS, Sym2.card_toFinset_of_not_isDiag _
      (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp heG))⟩))
    (toFinset_inj_on_edgeFinset.mono fun _ he ↦ mem_coe.mpr (mem_filter.mp (mem_coe.mp he)).1)
    ).trans (by rw [card_powersetCard, hS]; decide)
private lemma all_adj_of_three_edges_in_triple {G : SimpleGraph V'} [DecidableRel G.Adj]
    {S : Finset V'} (hS : #S = 3) (h3 : 3 ≤ #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S)) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := fun a ha b hb hab ↦ by_contra fun hnadj ↦ by
  have hle : #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S) ≤
      #((S.powersetCard 2).erase {a, b}) := card_le_card_of_injOn Sym2.toFinset (fun e he ↦ by
    rcases mem_filter.mp (mem_coe.mp he) with ⟨heG, het⟩
    induction e using Sym2.ind with | _ u v =>
    have huv := G.mem_edgeFinset.mp heG
    have hto : (s(u, v) : Sym2 V').toFinset = {u, v} := by ext z; simp [Sym2.mem_toFinset]
    rw [hto]; refine mem_coe.mpr (mem_erase.mpr ⟨fun hEq ↦ ?_,
      mem_powersetCard.mpr ⟨hto ▸ het, card_pair huv.ne⟩⟩)
    have hu : u = a ∨ u = b := by
      simpa using (hEq ▸ mem_insert_self u {v} : u ∈ ({a, b} : Finset _))
    have hv : v = a ∨ v = b := by
      simpa using (hEq ▸ mem_insert_of_mem (mem_singleton_self v) : v ∈ ({a, b} : Finset _))
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      first | exact huv.ne rfl | exact hnadj huv | exact hnadj huv.symm)
    (toFinset_inj_on_edgeFinset.mono fun _ he ↦ mem_coe.mpr (mem_filter.mp (mem_coe.mp he)).1)
  have hc2 : #((S.powersetCard 2).erase {a, b}) = 2 := by
    rw [card_erase_of_mem (mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),
      card_pair hab⟩), card_powersetCard, hS]; decide
  omega

omit [DecidableEq V'] in
private lemma card_edgeFinset_le_eight_of_allowed (hcard : Fintype.card V' = 6)
    {G : SimpleGraph V'} [DecidableRel G.Adj] {t : Finset V'} (ht : isAT G t) :
    #G.edgeFinset ≤ 8 := by
  classical
  let R := univ \ t
  have hr_card : #R = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, ht.1]
  let E_in := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ t
  let E_out := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ R
  let E_cross := G.edgeFinset.filter fun e ↦ ∃ a ∈ t, ∃ x ∉ t, e = s(a, x)
  have hsub : G.edgeFinset ⊆ E_in ∪ E_out ∪ E_cross := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he, fun _ hw ↦ by
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl <;> assumption⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨he, a, ha, b, hb, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, b, hb, a, ha, Sym2.eq_swap⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he, fun _ hw ↦ by
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl <;> exact mem_sdiffU ‹_›⟩))
  have hE_cross_le : #E_cross ≤ 3 := by
    have hinj : ∀ x ∈ R, #(E_cross.filter fun e ↦ x ∈ e) ≤ 1 := fun x hx ↦
      card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
        obtain ⟨hf₁, hm₁⟩ := mem_filter.mp he₁; obtain ⟨hf₂, hm₂⟩ := mem_filter.mp he₂
        rcases mem_filter.mp hf₁ with ⟨hG₁, a₁, ha₁, x₁, _, rfl⟩
        rcases mem_filter.mp hf₂ with ⟨hG₂, a₂, ha₂, x₂, _, rfl⟩
        have hxnt := (mem_sdiff.mp hx).2
        have h1 : x₁ = x := ((Sym2.mem_iff.mp hm₁).resolve_left (hxnt <| · ▸ ha₁)).symm
        have h2 : x₂ = x := ((Sym2.mem_iff.mp hm₂).resolve_left (hxnt <| · ▸ ha₂)).symm
        have ha12 : a₁ = a₂ := by_contra fun hne ↦ ht.2.1 a₁ ha₁ a₂ ha₂ hne x hxnt
          ⟨G.mem_edgeFinset.mp (h1 ▸ hG₁), G.mem_edgeFinset.mp (h2 ▸ hG₂)⟩; rw [ha12, h1, h2]
    refine (card_le_card fun e he ↦ ?_).trans (card_biUnion_le.trans
      ((sum_le_sum hinj).trans (by simp [hr_card])))
    dsimp only [E_cross] at he; rcases mem_filter.mp he with ⟨_, _, _, x, hx, rfl⟩
    exact mem_biUnion.mpr ⟨x, mem_sdiffU hx, mem_filter.mpr ⟨he, Sym2.mem_mk_right _ _⟩⟩
  have hE_in_le : #E_in ≤ 3 := card_edges_in_subset_le ht.1
  have hE_out_le : #E_out ≤ 3 := card_edges_in_subset_le hr_card
  have hU := (card_le_card hsub).trans (card_union3_le E_in E_out E_cross)
  by_cases hfull : #E_in = 3
  · have hall := all_adj_of_three_edges_in_triple ht.1 hfull.ge
    have hcross_empty : E_cross = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases mem_filter.mp he with ⟨heG, a, ha, y, hy, rfl⟩
      rcases erase_one_eq_pair ht.1 ha with ⟨b, c, hbc, hb, hc, hba, hca, _⟩
      exact ht.2.2 b hb c hc (hall b hb c hc hbc) a ha hba.symm hca.symm y hy
        (G.mem_edgeFinset.mp heG)
    rw [hfull, hcross_empty, card_empty] at hU; omega
  · omega

omit [DecidableEq V'] in
private lemma card_aT_le_six_of_four_le_degree (hcard : Fintype.card V' = 6)
    {G : SimpleGraph V'} [DecidableRel G.Adj] (hs : 6 ≤ #G.edgeFinset) {x : V'}
    (hx : 4 ≤ G.degree x) : #(aT G) ≤ 6 := by
  classical
  let N := G.neighborFinset x
  have hx_mem : ∀ t ∈ aT G, x ∈ t := fun t ht ↦ by_contra fun hxt ↦ by
    have ht' := mem_aT.mp ht
    have := (card_le_card (union_subset (fun _ hw ↦ mem_erase.mpr ⟨(hxt <| · ▸ hw), mem_univ _⟩)
      (fun _ hw ↦ mem_erase.mpr ⟨(adjN hw).ne', mem_univ _⟩) : t ∪ N ⊆ univ.erase x)).trans_eq
      (by rw [card_erase_of_mem (mem_univ x), card_univ, hcard])
    have := card_union_add_card_inter t N; rw [ht'.1, cardN] at this
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < #(t ∩ N)); rw [mem_inter] at ha hb
    exact ht'.2.1 a ha.1 b hb.1 hab x hxt ⟨(adjN ha.2).symm, (adjN hb.2).symm⟩
  have hinj : Set.InjOn (fun t : Finset V' ↦ t.erase x) ↑(aT G) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    dsimp only at h; rw [← insert_erase (hx_mem t₁ (mem_coe.mp ht₁)),
      ← insert_erase (hx_mem t₂ (mem_coe.mp ht₂)), h]
  by_cases hadjN : ∃ u ∈ N, ∃ v ∈ N, G.Adj u v
  · rcases hadjN with ⟨u, hu, v, hv, huv⟩
    have hux := (adjN hu).ne'; have hvx := (adjN hv).ne'; let S_rest := (univ.erase x) \ {u, v}
    have hS_rest : #S_rest = 3 := by rw [card_sdiff_of_subset (by simp [insert_subset_iff,
      hux, hvx]), card_erase_of_mem (mem_univ x), card_univ, hcard, card_pair huv.ne]
    refine (card_le_card_of_injOn (fun t ↦ t.erase x) (t := insert {u, v} (S_rest.powersetCard 2))
      (fun t ht ↦ ?_) hinj).trans
        ((card_insert_le _ _).trans (by rw [card_powersetCard, hS_rest]; decide))
    have hxt := hx_mem t (mem_coe.mp ht); have ht' := mem_aT.mp (mem_coe.mp ht)
    have hu_iff_v : u ∈ t ↔ v ∈ t := ⟨fun hut ↦ by_contra fun hvt ↦ ht'.2.1 x hxt u hut hux.symm
      v hvt ⟨adjN hv, huv⟩, fun hvt ↦ by_contra fun hut ↦ ht'.2.1 x hxt v hvt hvx.symm u hut
      ⟨adjN hu, huv.symm⟩⟩
    by_cases hut : u ∈ t
    · have hceq : t.erase x = {u, v} := (eq_of_subset_of_card_le (insert_subset (mem_erase.mpr
        ⟨hux, hut⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hvx, hu_iff_v.mp hut⟩)))
        (by rw [card_erase_of_mem hxt, ht'.1, card_pair huv.ne])).symm
      exact mem_coe.mpr (hceq ▸ mem_insert_self _ _)
    · have hvt : v ∉ t := fun h ↦ hut (hu_iff_v.mpr h)
      refine mem_coe.mpr (mem_insert_of_mem (mem_powersetCard.mpr ⟨fun w hw ↦ ?_,
        by rw [card_erase_of_mem hxt, ht'.1]⟩))
      rcases mem_erase.mp hw with ⟨hwx, hwt⟩; exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwx, mem_univ _⟩,
        by simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> contradiction⟩
  · push Not at hadjN
    have hdeg4 : G.degree x = 4 := by_contra fun hne4 ↦ by
      have hdeg5 : G.degree x = 5 := by have := G.degree_lt_card_verts x; omega
      have hN_eq : N = univ.erase x := eq_of_subset_of_card_le (fun _ hw ↦ mem_erase.mpr
        ⟨(adjN hw).ne', mem_univ _⟩) (by rw [cardN, hdeg5, card_erase_of_mem (mem_univ x),
        card_univ, hcard])
      obtain ⟨u, v, huv, hux, hvx⟩ := exists_edge_not_inc (G := G) (x := x) (by omega)
      exact hadjN u (hN_eq ▸ mem_erase.mpr ⟨hux, mem_univ _⟩)
        v (hN_eq ▸ mem_erase.mpr ⟨hvx, mem_univ _⟩) huv
    rcases card_eq_one.mp (by have := card_sdiff_neighbor G x; omega : #(nonN G x) = 1) with
      ⟨z, hz⟩
    obtain ⟨hz1, hzN⟩ := mem_sdiff.mp (hz ▸ mem_singleton_self z)
    have hzx : z ≠ x := (mem_erase.mp hz1).1
    have hdeg_z : 2 ≤ G.degree z := by
      have := deg_ge_of_sdiff_incidence (G := G) (x := x) (z := z) fun u v huv hux hvx ↦
        if huN : u ∈ N then if hvN : v ∈ N then absurd huv (hadjN u huN v hvN)
          else Or.inr (eq_of_notN1 hz hvx hvN) else Or.inl (eq_of_notN1 hz hux huN)
      omega
    have hz_not_in_t : ∀ t ∈ aT G, z ∉ t := fun t ht hzt ↦ by
      have hxt := hx_mem t ht; have ht' := mem_aT.mp ht
      rcases erase_two_eq_singleton ht'.1 hxt hzt hzx.symm with ⟨w, hwt, hwx, hwz, heq⟩
      have hwN : w ∈ N := by_contra fun hnw ↦ hwz (eq_of_notN1 hz hwx hnw)
      have hlt_er : 0 < #((G.neighborFinset z).erase w) := by
        have : 2 ≤ #(G.neighborFinset z) := cardN.trans_ge hdeg_z
        by_cases h : w ∈ G.neighborFinset z <;> [rw [card_erase_of_mem h];
          rw [erase_eq_of_notMem h]] <;> omega
      rcases card_pos.mp hlt_er with ⟨u, hu⟩; rcases mem_erase.mp hu with ⟨huw, huz⟩
      have huz_a := adjN huz; have hux : u ≠ x := fun h ↦ hzN (memN (h ▸ huz_a.symm))
      have hut : u ∉ t := fun h ↦ by rw [← heq] at h; rcases (by simpa using h :
        u = x ∨ u = z ∨ u = w) with rfl|rfl|rfl; exacts [hux rfl, huz_a.ne rfl, huw rfl]
      exact ht'.2.2 x hxt w hwt (adjN hwN) z hzt hzx hwz.symm u hut huz_a
    refine (card_le_card_of_injOn (fun t ↦ t.erase x) (t := N.powersetCard 2)
      (fun t ht ↦ mem_coe.mpr (mem_powersetCard.mpr ⟨fun w hw ↦ by_contra fun hnw ↦
        hz_not_in_t t (mem_coe.mp ht) ((eq_of_notN1 hz (mem_erase.mp hw).1 hnw) ▸
          (mem_erase.mp hw).2), by rw [card_erase_of_mem (hx_mem t (mem_coe.mp ht)),
            (mem_aT.mp (mem_coe.mp ht)).1]⟩)) hinj).trans
      (by rw [card_powersetCard, cardN, hdeg4]; decide)

omit [DecidableEq V'] in
private lemma card_aT_le_six_of_maxDegree_le_two (hcard : Fintype.card V' = 6)
    {G : SimpleGraph V'} [DecidableRel G.Adj] (hs : 6 ≤ #G.edgeFinset)
    (hmax : ∀ v : V', G.degree v ≤ 2) : #(aT G) ≤ 6 := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg_all : ∀ v : V', G.degree v = 2 := fun v ↦ by_contra fun hne ↦ by
    have hle : ∑ w : V', G.degree w < ∑ _w : V', 2 :=
      sum_lt_sum (fun w _ ↦ hmax w) ⟨v, mem_univ v, lt_of_le_of_ne (hmax v) hne⟩
    rw [sum_const, card_univ, hcard, smul_eq_mul, hsum] at hle; omega
  have htri : ∀ t ∈ aT G, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b := fun t ht ↦ by
    have ht' := mem_aT.mp ht
    have hex_edge : ∃ a ∈ t, ∃ b ∈ t, G.Adj a b := by_contra fun hno ↦ by
      push Not at hno
      have hdisj : (t : Set V').PairwiseDisjoint fun a ↦ G.neighborFinset a := fun a ha b hb hab ↦
        disjoint_left.mpr fun x hxa hxb ↦ by
          rw [mem_coe] at ha hb; by_cases hxt : x ∈ t
          exacts [hno a ha x hxt (adjN hxa), ht'.2.1 a ha b hb hab x hxt ⟨adjN hxa, adjN hxb⟩]
      have h6 : 6 = #(t.biUnion fun a ↦ G.neighborFinset a) := by
        rw [card_biUnion hdisj]; simp_rw [cardN, hdeg_all]; rw [sum_const, ht'.1, smul_eq_mul]
      have h3 : #(univ \ t) = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, ht'.1]
      have := card_le_card (biUnion_subset.mpr fun a ha w hw ↦ mem_sdiff.mpr ⟨mem_univ _,
        fun hwt ↦ hno a ha w hwt (adjN hw)⟩ : t.biUnion (fun a ↦ G.neighborFinset a) ⊆ univ \ t)
      omega
    rcases hex_edge with ⟨p, hp, q, hq, hpq⟩
    rcases erase_two_eq_singleton ht'.1 hp hq hpq.ne with ⟨c, hc, hcp, hcq, ht_eq⟩
    have hceq : G.neighborFinset c = {p, q} := eq_of_subset_of_card_le (fun y hy ↦ by
      have hy_adj := adjN hy; by_contra hny; have hyt : y ∉ t := fun h ↦ by
        rw [← ht_eq] at h; rcases (by simpa using h : y = p ∨ y = q ∨ y = c) with rfl|rfl|rfl
        exacts [hny (mem_insert_self _ _), hny (mem_insert_of_mem (mem_singleton_self _)),
          hy_adj.ne rfl]
      exact ht'.2.2 p hp q hq hpq c hc hcp hcq y hyt hy_adj)
      (by rw [cardN, hdeg_all c, card_pair hpq.ne])
    have hcp_a : G.Adj c p := adjN (hceq ▸ mem_insert_self p {q})
    have hcq_a : G.Adj c q := adjN (hceq ▸ mem_insert_of_mem (mem_singleton_self q))
    intro a ha b hb hab; rw [← ht_eq] at ha hb
    rcases (by simpa using ha : a = p ∨ a = q ∨ a = c) with ha'|ha'|ha' <;>
      rcases (by simpa using hb : b = p ∨ b = q ∨ b = c) with hb'|hb'|hb' <;>
      rw [ha', hb'] at hab ⊢ <;>
      first | exact absurd rfl hab | exact hpq | exact hpq.symm | exact hcp_a |
        exact hcp_a.symm | exact hcq_a | exact hcq_a.symm
  by_cases hem : (aT G).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hem; have ht₀' := mem_aT.mp ht₀
    have hno_cross : ∀ a ∈ t₀, ∀ y ∉ t₀, ¬ G.Adj a y := fun a ha y hy hadj ↦ by
      rcases erase_one_eq_pair ht₀'.1 ha with ⟨b, c, hbc, hb, hc, hba, hca, _⟩
      exact ht₀'.2.2 b hb c hc (htri t₀ ht₀ b hb c hc hbc) a ha hba.symm hca.symm y hy hadj
    exact (card_le_card (fun t ht ↦ by
      have ht' := mem_aT.mp ht; by_cases hmeet : (t ∩ t₀).Nonempty
      · obtain ⟨a, ha⟩ := hmeet; rw [mem_inter] at ha
        exact (eq_of_subset_of_card_le (fun b hb ↦ if hab : a = b then hab ▸ ha.2 else
          by_contra fun hbn ↦ hno_cross a ha.2 b hbn (htri t ht a ha.1 b hb hab))
          (by rw [ht'.1, ht₀'.1])) ▸ mem_insert_self _ _
      · have hdisj := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hmeet)
        have hrc : #(univ \ t₀) = 3 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, ht₀'.1]
        exact (eq_of_subset_of_card_le (fun _ hb ↦ mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp
          hdisj hb⟩) (by rw [ht'.1, hrc])) ▸ mem_insert_of_mem (mem_singleton_self _) :
          aT G ⊆ {t₀, univ \ t₀})).trans ((card_insert_le _ _).trans (by simp))
  · rw [not_nonempty_iff_eq_empty.mp hem, card_empty]; omega

private lemma deg_three_G1_le {G : SimpleGraph V'} [DecidableRel G.Adj] {x y z : V'}
    (hyz : y ≠ z) (hx : G.degree x = 3) (hZ : nonN G x = {y, z}) :
    #((aT G).filter fun t ↦ x ∉ t) ≤ 3 := by
  classical
  let N := G.neighborFinset x; obtain ⟨_, _, hyN, hzN⟩ := nonN2_props hZ
  have hN3 : #N = 3 := cardN.trans hx; have hZ2 : #(nonN G x) = 2 := by rw [hZ, card_pair hyz]
  refine (card_le_card (t := N.image fun u ↦ {u, y, z}) fun t ht ↦ ?_).trans
    (card_image_le.trans hN3.le)
  rcases mem_filter.mp ht with ⟨ht_all, hxt⟩; have ht' := mem_aT.mp ht_all
  have hc1 : #(t ∩ N) ≤ 1 := card_le_one.mpr fun a ha b hb ↦ by_contra fun hab ↦ ht'.2.1 a
    (mem_inter.mp ha).1 b (mem_inter.mp hb).1 hab x hxt
    ⟨(adjN (mem_inter.mp ha).2).symm, (adjN (mem_inter.mp hb).2).symm⟩
  have := (card_le_card (fun w hw ↦ if hwN : w ∈ N then mem_union_left _ (mem_inter.mpr ⟨hw, hwN⟩)
    else mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h ↦ hxt (h ▸ hw), mem_univ _⟩,
      hwN⟩) : t ⊆ (t ∩ N) ∪ nonN G x)).trans (card_union_le _ _)
  rw [ht'.1, hZ2] at this; rcases card_eq_one.mp (by omega : #(t ∩ N) = 1) with ⟨u, hu⟩
  have huN : u ∈ N := (mem_inter.mp (hu ▸ mem_singleton_self u)).2
  have hsub3 : t ⊆ {u, y, z} := fun w hw ↦ if hwN : w ∈ N then
    (mem_singleton.mp (hu ▸ mem_inter.mpr ⟨hw, hwN⟩)) ▸ mem_insert_self u {y, z}
    else by rcases eq_of_notN2 hZ (fun h ↦ hxt (h ▸ hw)) hwN with rfl | rfl <;> simp
  exact mem_image.mpr ⟨u, huN, (eq_of_subset_of_card_le (s := t) hsub3 (by
    have hun : u ∉ ({y, z} : Finset V') := by
      simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> contradiction
    rw [card_insert_of_notMem hun, card_pair hyz, ht'.1])).symm⟩
private lemma deg_three_G2_le {G : SimpleGraph V'} {x y z : V'} (hyx : y ≠ x) (hzx : z ≠ x)
    (hyz : y ≠ z) : #((aT G).filter fun t ↦ x ∈ t ∧ y ∈ t ∧ z ∈ t) ≤ 1 :=
  card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ by
    rcases mem_filter.mp ht₁ with ⟨ht₁', hx₁, hy₁, hz₁⟩
    rcases mem_filter.mp ht₂ with ⟨ht₂', hx₂, hy₂, hz₂⟩
    exact (eq_triple_of_mem (mem_aT.mp ht₁').1 hx₁ hy₁ hz₁ hyx.symm hzx.symm hyz).symm.trans
      (eq_triple_of_mem (mem_aT.mp ht₂').1 hx₂ hy₂ hz₂ hyx.symm hzx.symm hyz)
private lemma deg_three_G3_le {G : SimpleGraph V'} [DecidableRel G.Adj] (hs : 6 ≤ #G.edgeFinset)
    {x y z : V'} (hx : G.degree x = 3) (hZ : nonN G x = {y, z}) :
    #((aT G).filter fun t ↦ x ∈ t ∧ y ∉ t ∧ z ∉ t) ≤ 1 := by
  classical
  let N := G.neighborFinset x; have hN3 : #N = 3 := cardN.trans hx
  have hsubN : ∀ {t : Finset V'}, y ∉ t → z ∉ t → t.erase x ⊆ N := fun hyt hzt w hw ↦
    by_contra fun hwN ↦ (eq_of_notN2 hZ (mem_erase.mp hw).1 hwN).elim
      (fun h ↦ hyt (h ▸ (mem_erase.mp hw).2)) (fun h ↦ hzt (h ▸ (mem_erase.mp hw).2))
  have hnb : ∀ {t : Finset V'}, t ∈ aT G → x ∈ t → y ∉ t → z ∉ t →
      ∀ u ∈ t.erase x, ∀ w, G.Adj u w → w ∈ t := fun {t} ht hxt hyt hzt u hu w hw ↦ by
    have ht' := mem_aT.mp ht; rcases mem_erase.mp hu with ⟨hux, hut⟩
    rcases erase_one_eq_pair ht'.1 hxt with ⟨p, q, hpq, hp, hq, _, _, her⟩
    by_contra hwt; rcases (by rw [her] at hu; simpa using hu : u = p ∨ u = q) with rfl | rfl
    · exact ht'.2.2 x hxt q hq (adjN (hsubN hyt hzt (her ▸ by simp))) u hut hux hpq w hwt hw
    · exact ht'.2.2 x hxt p hp (adjN (hsubN hyt hzt (her ▸ by simp))) u hut hux hpq.symm w hwt hw
  rw [card_le_one]; intro t₁ ht₁ t₂ ht₂; by_contra hne
  rcases mem_filter.mp ht₁ with ⟨ht₁', hx₁, hy₁, hz₁⟩
  rcases mem_filter.mp ht₂ with ⟨ht₂', hx₂, hy₂, hz₂⟩
  have hsub₁ := hsubN hy₁ hz₁; have hsub₂ := hsubN hy₂ hz₂
  have hc1 : #(t₁.erase x) = 2 := by rw [card_erase_of_mem hx₁, (mem_aT.mp ht₁').1]
  have hc2 : #(t₂.erase x) = 2 := by rw [card_erase_of_mem hx₂, (mem_aT.mp ht₂').1]
  have hinter_lt : #(t₁.erase x ∩ t₂.erase x) < 2 := by_contra fun hge ↦ hne <| by
    have he : t₁.erase x = t₂.erase x := (eq_of_subset_of_card_le inter_subset_left
      (by omega)).symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega))
    rw [← insert_erase hx₁, ← insert_erase hx₂, he]
  have hinter_pos : 0 < #(t₁.erase x ∩ t₂.erase x) := by
    have := card_union_add_card_inter (t₁.erase x) (t₂.erase x)
    have := (card_le_card (union_subset hsub₁ hsub₂)).trans_eq hN3; omega
  rcases card_eq_one.mp (by omega : #(t₁.erase x ∩ t₂.erase x) = 1) with ⟨a, ha⟩
  have ha1 := (mem_inter.mp (ha ▸ mem_singleton_self a)).1
  have ha2 := (mem_inter.mp (ha ▸ mem_singleton_self a)).2
  have ha_x : ∀ w, G.Adj a w → w = x := fun w hw ↦ by_contra fun hwx ↦ hw.ne (mem_singleton.mp
    (ha ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hwx, hnb ht₁' hx₁ hy₁ hz₁ a ha1 w hw⟩,
      mem_erase.mpr ⟨hwx, hnb ht₂' hx₂ hy₂ hz₂ a ha2 w hw⟩⟩)).symm
  have hN_eq : N = t₁.erase x ∪ t₂.erase x := (eq_of_subset_of_card_le (union_subset hsub₁ hsub₂)
    (by have := card_union_add_card_inter (t₁.erase x) (t₂.erase x); rw [hN3]; omega)).symm
  have hnotN : ∀ q ∈ N, ∀ w, G.Adj q w → w = x := fun q hqN w hw ↦ by
    by_cases hqa : q = a
    · exact ha_x w (hqa ▸ hw)
    have hq_pair : ∀ {t : Finset V'}, t ∈ aT G → x ∈ t → y ∉ t → z ∉ t → a ∈ t.erase x →
        #(t.erase x) = 2 → q ∈ t.erase x → w = x := fun {t} ht hxt hyt hzt hat hct hqt ↦
      by_contra fun hwx ↦ by
        have her : t.erase x = {a, q} := (eq_of_subset_of_card_le (insert_subset hat
          (singleton_subset_iff.mpr hqt)) (by rw [card_pair (Ne.symm hqa), hct])).symm
        have hm := mem_erase.mpr ⟨hwx, hnb ht hxt hyt hzt q hqt w hw⟩; rw [her] at hm
        rcases (by simpa using hm : w = a ∨ w = q) with rfl | rfl
        exacts [(mem_erase.mp hqt).1 (ha_x q hw.symm), hw.ne rfl]
    rcases mem_union.mp (hN_eq ▸ hqN) with hq1 | hq2
    exacts [hq_pair ht₁' hx₁ hy₁ hz₁ ha1 hc1 hq1, hq_pair ht₂' hx₂ hy₂ hz₂ ha2 hc2 hq2]
  have hE_no_sub : G.edgeFinset \ G.incidenceFinset x ⊆ {s(y, z)} := fun e he ↦ by
    rcases mem_sdiff.mp he with ⟨heG, he_not⟩
    induction e using Sym2.ind with | _ u v =>
    have huv := G.mem_edgeFinset.mp heG; have ⟨hux, hvx⟩ := ne_x_of_not_inc heG he_not
    by_cases huN : u ∈ N
    · exact absurd (hnotN u huN v huv) hvx
    by_cases hvN : v ∈ N
    · exact absurd (hnotN v hvN u huv.symm) hux
    rcases eq_of_notN2 hZ hux huN with rfl|rfl <;> rcases eq_of_notN2 hZ hvx hvN with rfl|rfl <;>
      first | exact absurd rfl huv.ne | exact mem_singleton_self _ |
        (rw [Sym2.eq_swap]; exact mem_singleton_self _)
  have := card_sdiff_incidence G x
  have := (card_le_card hE_no_sub).trans (by simp : ({s(y, z)} : Finset _).card ≤ 1); omega
private lemma deg_three_G4_empty {G : SimpleGraph V'} [DecidableRel G.Adj] {x q q' : V'}
    (hx : G.degree x = 3) (hZ : nonN G x = {q, q'}) (hq_deg : 1 ≤ G.degree q) :
    (aT G).filter (fun t ↦ x ∈ t ∧ q ∈ t ∧ q' ∉ t) = ∅ := by
  classical
  let N := G.neighborFinset x; have hN3 : #N = 3 := cardN.trans hx
  obtain ⟨hqx, _, hqN, _⟩ := nonN2_props hZ; rw [eq_empty_iff_forall_notMem]; intro t ht
  rcases mem_filter.mp ht with ⟨ht_all, hxt, hqt, hq't⟩; have ht' := mem_aT.mp ht_all
  rcases erase_two_eq_singleton ht'.1 hxt hqt hqx.symm with ⟨u, hut, hux, huq, heq⟩
  have huN : u ∈ N := by_contra fun h ↦
    (eq_of_notN2 hZ hux h).elim (fun h ↦ huq h) (fun h ↦ hq't (h ▸ hut))
  have hnb_q : G.neighborFinset q ⊆ {u} := fun w hw ↦ by
    have hwa := adjN hw; by_contra hwu
    refine ht'.2.2 x hxt u hut (adjN huN) q hqt hqx huq.symm w ?_ hwa
    rw [← heq]; simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hqN (memN (h ▸ hwa.symm)), hwa.ne', fun h ↦ hwu (h ▸ mem_singleton_self _)⟩
  rcases card_pos.mp (cardN.trans_ge hq_deg) with ⟨w, hw⟩
  have hqu : G.Adj q u := (mem_singleton.mp (hnb_q hw)) ▸ adjN hw
  rcases card_pos.mp (by rw [card_erase_of_mem huN, hN3]; omega) with ⟨v, hv⟩
  rcases mem_erase.mp hv with ⟨hvu, hvN⟩
  refine ht'.2.2 q hqt u hut hqu x hxt hqx.symm hux.symm v ?_ (adjN hvN)
  rw [← heq]; simp only [mem_insert, mem_singleton, not_or]
  exact ⟨(adjN hvN).ne', fun h ↦ hqN (h ▸ hvN), hvu⟩
private lemma deg_three_x_one_zero {G : SimpleGraph V'} [DecidableRel G.Adj]
    (hs : 6 ≤ #G.edgeFinset) {x y z : V'} (hx : G.degree x = 3) (hyz : y ≠ z)
    (hZ : nonN G x = {y, z}) (hy0 : G.degree y = 0) (hzpos : 1 ≤ G.degree z) :
    #((aT G).filter fun t ↦ x ∈ t) ≤ 3 := by
  classical
  let N := G.neighborFinset x; have hN3 : #N = 3 := cardN.trans hx
  obtain ⟨hyx, hzx, hyN, hzN⟩ := nonN2_props hZ
  let G2 := (aT G).filter fun t ↦ x ∈ t ∧ y ∈ t ∧ z ∈ t
  let G3 := (aT G).filter fun t ↦ x ∈ t ∧ y ∉ t ∧ z ∉ t
  let G4y := (aT G).filter fun t ↦ x ∈ t ∧ y ∈ t ∧ z ∉ t
  have hG4z := deg_three_G4_empty hx (by rw [hZ, pair_comm] : nonN G x = {z, y}) hzpos
  have hpart : (aT G).filter (fun t ↦ x ∈ t) ⊆ G2 ∪ G3 ∪ G4y := fun t ht ↦ by
    rcases mem_filter.mp ht with ⟨ht_all, hxt⟩; by_cases hyt : y ∈ t <;> by_cases hzt : z ∈ t
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht_all, hxt, hyt, hzt⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨ht_all, hxt, hyt, hzt⟩)
    · exact (notMem_empty t <| by rw [← hG4z]; exact mem_filter.mpr ⟨ht_all, hxt, hzt, hyt⟩).elim
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht_all, hxt, hyt, hzt⟩))
  have hG2 : #G2 ≤ 1 := deg_three_G2_le (G := G) hyx hzx hyz
  have hG3 : #G3 ≤ 1 := deg_three_G3_le hs hx hZ
  have hG4y_sub : G4y ⊆ N.image fun u ↦ {x, y, u} := fun t ht ↦ by
    rcases mem_filter.mp ht with ⟨ht_all, hxt, hyt, hzt⟩
    rcases erase_two_eq_singleton (mem_aT.mp ht_all).1 hxt hyt hyx.symm with
      ⟨u, hut, hux, huy, heq⟩; exact mem_image.mpr ⟨u, by_contra fun h ↦
      (eq_of_notN2 hZ hux h).elim (fun h ↦ huy h) (fun h ↦ hzt (h ▸ hut)), heq⟩
  by_cases hadjN : ∃ u ∈ N, ∃ v ∈ N, u ≠ v ∧ G.Adj u v
  · rcases hadjN with ⟨u, huN, v, hvN, huv, hadj_uv⟩
    have hux := (adjN huN).ne'; have hvx := (adjN hvN).ne'
    have huy : u ≠ y := fun h ↦ hyN (h ▸ huN); have hvy : v ≠ y := fun h ↦ hyN (h ▸ hvN)
    have hsub1 : G4y ⊆ ((N.erase u).erase v).image fun w ↦ {x, y, w} := fun t ht ↦ by
      rcases mem_image.mp (hG4y_sub ht) with ⟨w, hwN, rfl⟩
      have ht' := mem_aT.mp (mem_filter.mp ht).1
      have hwu : w ≠ u := fun h ↦ ht'.2.1 x (mem_insert_self _ _) u (by simp [h]) hux.symm
        v (by simp [hvx, hvy, huv.symm, h]) ⟨adjN hvN, hadj_uv⟩
      have hwv : w ≠ v := fun h ↦ ht'.2.1 x (mem_insert_self _ _) v (by simp [h]) hvx.symm
        u (by simp [hux, huy, huv, h]) ⟨adjN huN, hadj_uv.symm⟩
      exact mem_image.mpr ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, hwN⟩⟩, rfl⟩
    have hc1 : #((N.erase u).erase v) = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvN⟩), card_erase_of_mem huN, hN3]
    have := (card_le_card hsub1).trans (card_image_le.trans hc1.le)
    exact (card_le_card hpart).trans ((card_union3_le G2 G3 G4y).trans (by omega))
  · push Not at hadjN
    have h_notN_z : ∀ {r s : V'}, r ≠ x → r ∉ N → G.Adj r s → r = z := fun {r s} hrx hrN hrs ↦
      (eq_of_notN2 hZ hrx hrN).resolve_left fun h ↦ not_adj_of_deg0 hy0 s (h ▸ hrs)
    have hdeg_z3 : 3 ≤ G.degree z := by
      have := deg_ge_of_sdiff_incidence (G := G) (x := x) (z := z) fun u v huv hux hvx ↦
        if huN : u ∈ N then Or.inr (h_notN_z hvx (fun h ↦ hadjN u huN v h huv.ne huv) huv.symm)
        else Or.inl (h_notN_z hux huN huv); omega
    have hN_sub_z : N ⊆ G.neighborFinset z := (eq_of_subset_of_card_le (fun w hw ↦ by
      have hwa := adjN hw; by_contra hwN
      by_cases hwx : w = x
      · exact hzN (memN (hwx ▸ hwa.symm))
      exact hwa.ne' (h_notN_z hwx hwN hwa.symm))
      (by rw [cardN, cardN, hx]; exact hdeg_z3)).symm.subset
    have hG2_empty : G2 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      rcases mem_filter.mp ht with ⟨ht_all, hxt, hyt, hzt⟩; have ht' := mem_aT.mp ht_all
      rcases card_pos.mp (by rw [hN3]; omega) with ⟨a, haN⟩
      have heq := eq_triple_of_mem ht'.1 hxt hyt hzt hyx.symm hzx.symm hyz
      refine ht'.2.1 x hxt z hzt hzx.symm a (fun ha_mem ↦ ?_) ⟨adjN haN, adjN (hN_sub_z haN)⟩
      rw [← heq] at ha_mem; rcases (by simpa using ha_mem : a = x ∨ a = y ∨ a = z) with
        hax|rfl|rfl; exacts [(adjN haN).ne hax.symm, hyN haN, hzN haN]
    have hG3_empty : G3 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      rcases mem_filter.mp ht with ⟨ht_all, hxt, hyt, hzt⟩; have ht' := mem_aT.mp ht_all
      rcases erase_one_eq_pair ht'.1 hxt with ⟨u, v, huv, hu, hv, hux, hvx, _⟩
      have hmemN : ∀ {w : V'}, w ≠ x → w ∈ t → w ∈ N := fun hwx hwt ↦ by
        by_contra hwN; rcases eq_of_notN2 hZ hwx hwN with rfl | rfl; exacts [hyt hwt, hzt hwt]
      exact ht'.2.1 u hu v hv huv z hzt
        ⟨(adjN (hN_sub_z (hmemN hux hu))).symm, (adjN (hN_sub_z (hmemN hvx hv))).symm⟩
    have hG4y3 : #G4y ≤ 3 := (card_le_card hG4y_sub).trans (card_image_le.trans hN3.le)
    have hle := (card_le_card hpart).trans (card_union3_le G2 G3 G4y)
    rw [hG2_empty, hG3_empty, card_empty] at hle; omega
omit [DecidableEq V'] in
private lemma card_aT_le_six_of_deg_three (hcard : Fintype.card V' = 6)
    {G : SimpleGraph V'} [DecidableRel G.Adj] (hs : 6 ≤ #G.edgeFinset) {x : V'}
    (hx : G.degree x = 3) : #(aT G) ≤ 6 := by
  classical
  let N := G.neighborFinset x
  have hZ_card : #(nonN G x) = 2 := by have := (card_sdiff_neighbor G x).trans hcard; omega
  rcases card_eq_two.mp hZ_card with ⟨y, z, hyz, hZ⟩
  obtain ⟨hyx, hzx, _, _⟩ := nonN2_props hZ; have hZ' : nonN G x = {z, y} := by rw [hZ, pair_comm]
  let G1 := (aT G).filter fun t ↦ x ∉ t; let Gx := (aT G).filter fun t ↦ x ∈ t
  have hG1 : #G1 ≤ 3 := deg_three_G1_le hyz hx hZ
  have hsplit : aT G ⊆ G1 ∪ Gx := fun t ht ↦ if hxt : x ∈ t then
    mem_union_right _ (mem_filter.mpr ⟨ht, hxt⟩) else mem_union_left _ (mem_filter.mpr ⟨ht, hxt⟩)
  have hGx : #Gx ≤ 3 := by
    by_cases hy0 : G.degree y = 0 <;> by_cases hz0 : G.degree z = 0
    · have hN3 : #N = 3 := cardN.trans hx
      have hE_no_sub : G.edgeFinset \ G.incidenceFinset x ⊆
          G.edgeFinset.filter fun e ↦ e.toFinset ⊆ N := fun e he ↦ by
        rcases mem_sdiff.mp he with ⟨heG, he_not⟩; refine mem_filter.mpr ⟨heG, fun w hw ↦ ?_⟩
        induction e using Sym2.ind with | _ u v =>
        have huv := G.mem_edgeFinset.mp heG; have ⟨hux, hvx⟩ := ne_x_of_not_inc heG he_not
        have mem_N : ∀ {r s : V'}, r ≠ x → G.Adj r s → r ∈ N := fun {r s} hrx hrs ↦
          by_contra fun hrN ↦ (eq_of_notN2 hZ hrx hrN).elim
            (fun h ↦ not_adj_of_deg0 hy0 s (h ▸ hrs)) (fun h ↦ not_adj_of_deg0 hz0 s (h ▸ hrs))
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl
        exacts [mem_N hux huv, mem_N hvx huv.symm]
      have := card_sdiff_incidence G x; have hall := all_adj_of_three_edges_in_triple hN3
        ((by omega : 3 ≤ _).trans (card_le_card hE_no_sub))
      let G2 := (aT G).filter fun t ↦ x ∈ t ∧ y ∈ t ∧ z ∈ t
      have hsub : Gx ⊆ G2 := fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht_all, hxt⟩; have ht' := mem_aT.mp ht_all
        have hdisjN : ∀ u ∈ N, u ∉ t := fun u huN hut ↦ by
          obtain ⟨v, hvN, hvt⟩ : ∃ v ∈ N, v ∉ t := by_contra fun h ↦ by
            push Not at h
            exact (adjN ((eq_of_subset_of_card_le h (by rw [ht'.1, hN3])) ▸ hxt)).ne rfl
          exact ht'.2.1 x hxt u hut (adjN huN).ne'.symm v hvt
            ⟨adjN hvN, hall u huN v hvN (fun h ↦ hvt (h ▸ hut))⟩
        have hsub3 : t ⊆ {x, y, z} := fun w hw ↦ if hwx : w = x then hwx ▸ mem_insert_self _ _
          else if hwN : w ∈ N then absurd hw (hdisjN w hwN)
          else by rcases eq_of_notN2 hZ hwx hwN with rfl | rfl <;> simp
        have heq := eq_of_subset_of_card_le hsub3
          (by rw [card_insert_of_notMem (by simp [hyx.symm, hzx.symm]), card_pair hyz, ht'.1])
        exact mem_filter.mpr ⟨ht_all, hxt, by rw [heq]; simp, by rw [heq]; simp⟩
      have hG2 : #G2 ≤ 1 := deg_three_G2_le (G := G) hyx hzx hyz
      exact (card_le_card hsub).trans (by omega)
    · exact deg_three_x_one_zero hs hx hyz hZ hy0 (Nat.pos_of_ne_zero hz0)
    · exact deg_three_x_one_zero hs hx hyz.symm hZ' hz0 (Nat.pos_of_ne_zero hy0)
    · let G2 := (aT G).filter fun t ↦ x ∈ t ∧ y ∈ t ∧ z ∈ t
      let G3 := (aT G).filter fun t ↦ x ∈ t ∧ y ∉ t ∧ z ∉ t
      have hG4y := deg_three_G4_empty hx hZ (Nat.pos_of_ne_zero hy0)
      have hG4z := deg_three_G4_empty hx hZ' (Nat.pos_of_ne_zero hz0)
      have hpart : Gx ⊆ G2 ∪ G3 := fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht_all, hxt⟩; by_cases hyt : y ∈ t <;> by_cases hzt : z ∈ t
        · exact mem_union_left _ (mem_filter.mpr ⟨ht_all, hxt, hyt, hzt⟩)
        · exact (notMem_empty t <| by
            rw [← hG4y]; exact mem_filter.mpr ⟨ht_all, hxt, hyt, hzt⟩).elim
        · exact (notMem_empty t <| by
            rw [← hG4z]; exact mem_filter.mpr ⟨ht_all, hxt, hzt, hyt⟩).elim
        · exact mem_union_right _ (mem_filter.mpr ⟨ht_all, hxt, hyt, hzt⟩)
      have hG2 : #G2 ≤ 1 := deg_three_G2_le (G := G) hyx hzx hyz
      have hG3 : #G3 ≤ 1 := deg_three_G3_le hs hx hZ
      exact (card_le_card hpart).trans ((card_union_le _ _).trans (by omega))
  exact (card_le_card hsplit).trans ((card_union_le _ _).trans (by omega))
omit [DecidableEq V'] in
private lemma card_aT_le_six (hcard : Fintype.card V' = 6) {G : SimpleGraph V'}
    [DecidableRel G.Adj] (hs : 6 ≤ #G.edgeFinset) : #(aT G) ≤ 6 := by
  by_cases h4 : ∃ x : V', 4 ≤ G.degree x
  · rcases h4 with ⟨x, hx⟩; exact card_aT_le_six_of_four_le_degree hcard hs hx
  · push Not at h4; by_cases h3 : ∃ x : V', G.degree x = 3
    · rcases h3 with ⟨x, hx⟩; exact card_aT_le_six_of_deg_three hcard hs hx
    · push Not at h3; exact card_aT_le_six_of_maxDegree_le_two hcard hs
        (fun v ↦ by have := h4 v; have := h3 v; omega)

end AllowedTriples

private lemma nodup_five_sub {u : Fin 7} {a b c d : {x : Fin 7 // x ≠ u}}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([u, a.1, b.1, c.1, d.1] : List (Fin 7)).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]; exact ⟨⟨a.2.symm, b.2.symm, c.2.symm, d.2.symm⟩,
    ⟨mt Subtype.ext hab, mt Subtype.ext hac, mt Subtype.ext had⟩,
    ⟨mt Subtype.ext hbc, mt Subtype.ext hbd⟩, mt Subtype.ext hcd⟩

/-- Any `3`-uniform hypergraph on `Fin 7` with minimum vertex degree at least `6` has a
generalized-triangle covering, hence `c₁(7, T) ≤ 5 < 49 / 9`. -/
theorem coveringDegThreshold_seven_genTriangle_le_five :
    coveringDegThreshold 7 genTriangle ≤ 5 := by
  refine coveringDegThreshold_le_of_forall (by omega) fun H hmin ↦ hasCovering_iff.mpr fun u ↦ ?_
  classical
  have hmin6 : 6 ≤ H.minDegree := hmin; by_contra hno; rw [hasCoveringAt_genTriangle_iff] at hno
  rcases not_or.mp hno with ⟨_, hno23⟩; rcases not_or.mp hno23 with ⟨hno2, hno3⟩
  let G := linkGraph H u; let s := #G.edgeFinset
  let H_out := H.edges.filter (u ∉ ·); let m := #H_out
  have hs_eq : s = H.degree u := card_edgeFinset_linkGraph_eq_degree H u
  have hs_ge6 : 6 ≤ s := hs_eq ▸ hmin6.trans (H.minDegree_le_degree u)
  have hcard_V' : Fintype.card {x : Fin 7 // x ≠ u} = 6 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hedge_sum : #H.edges = s + m := by
    have hdisj : Disjoint (H.incEdges u) H_out :=
      disjoint_left.mpr fun e he1 he2 ↦ (mem_filter.mp he2).2 (mem_incEdges_iff.mp he1).2
    have hunion : H.incEdges u ∪ H_out = H.edges := by
      ext e; simp only [mem_union, mem_incEdges_iff, H_out, mem_filter]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [h, h],
        fun h ↦ by by_cases hu : u ∈ e; exacts [Or.inl ⟨h, hu⟩, Or.inr ⟨h, hu⟩]⟩
    rw [← hunion, card_union_of_disjoint hdisj, hs_eq, degree_def]
  have hsum_deg := H.sum_degree_eq_mul_card_edges
  have hsum_erase := sum_erase_add univ H.degree (mem_univ u)
  have hge36 : 36 ≤ 2 * s + 3 * m := by
    have h1 : 36 ≤ ∑ v ∈ univ.erase u, H.degree v := (by
      rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; decide :
      36 = ∑ _v ∈ univ.erase u, 6) ▸ sum_le_sum fun v _ ↦ hmin6.trans (H.minDegree_le_degree v)
    omega
  have hm_pos : 1 ≤ m := by_contra fun hm0 ↦ by
    have hs15 : s ≤ 15 := G.card_edgeFinset_le_card_choose_two.trans (by rw [hcard_V']; decide)
    omega
  have hsub_allowed : ∀ e ∈ H_out, e.subtype (· ≠ u) ∈ aT G := fun e he ↦ by
    rcases mem_filter.mp he with ⟨heH, hue⟩; have hsub_card : #(e.subtype (· ≠ u)) = 3 := by
      rw [card_subtype, filter_eq_self.mpr fun v hv ↦ by simpa using fun h : v = u ↦ hue (h ▸ hv),
        H.edge_card e heH]
    rw [mem_aT]; refine ⟨hsub_card, ?_, ?_⟩
    · intro a ha b hb hab x hx ⟨hax, hbx⟩
      have hxa := linkGraph_adj_iff.mp hax.symm; have hxb := linkGraph_adj_iff.mp hbx.symm
      rcases erase_two_eq_singleton hsub_card ha hb hab with ⟨c, hce, hca, hcb, _⟩
      have he_eq := eq_triple_of_mem (H.edge_card e heH) (mem_subtype.mp ha) (mem_subtype.mp hb)
        (mem_subtype.mp hce) (mt Subtype.ext hab) (mt Subtype.ext hca.symm)
        (mt Subtype.ext hcb.symm)
      exact hno3 ((hasGenTrianglePos3_def H u).mpr ⟨x.1, a.1, b.1, c.1, nodup_five_sub hxa.1 hxb.1
        (fun h ↦ hx (h ▸ hce)) hab hca.symm hcb.symm, hxa.2, hxb.2, he_eq ▸ heH⟩)
    · intro a ha b hb hab_adj c hc hca hcb y hy hcy_adj
      rw [linkGraph_adj_iff] at hab_adj hcy_adj
      have he_eq := eq_triple_of_mem (H.edge_card e heH) (mem_subtype.mp ha) (mem_subtype.mp hb)
        (mem_subtype.mp hc) (mt Subtype.ext hab_adj.1) (mt Subtype.ext hca.symm)
        (mt Subtype.ext hcb.symm)
      have hnd := nodup_five_sub hab_adj.1 hca.symm (by rintro rfl; exact hy ha) hcb.symm
        (by rintro rfl; exact hy hb) hcy_adj.1
      have h2 : ({a.1, b.1, u} : Finset (Fin 7)) ∈ H.edges := by
        rw [pair_comm b.1 u, insert_comm a.1 u]; exact hab_adj.2
      exact hno2 ((hasGenTrianglePos2_def H u).mpr
        ⟨a.1, b.1, c.1, y.1, hnd, he_eq ▸ heH, h2, hcy_adj.2⟩)
  have hm_le_allowed : m ≤ #(aT G) := by
    refine card_le_card_of_injOn (fun e ↦ e.subtype (· ≠ u))
      (fun e he ↦ mem_coe.mpr (hsub_allowed e (mem_coe.mp he))) fun e₁ he₁ e₂ he₂ hEq ↦ ?_
    have h1 := (mem_filter.mp (mem_coe.mp he₁)).2; have h2 := (mem_filter.mp (mem_coe.mp he₂)).2
    ext w
    by_cases hwu : w = u
    · subst hwu; exact iff_of_false h1 h2
    have := congrArg (⟨w, hwu⟩ ∈ ·) hEq; simpa using this
  obtain ⟨e₀, he₀⟩ := card_pos.mp hm_pos
  have hs_le8 := card_edgeFinset_le_eight_of_allowed hcard_V' (mem_aT.mp (hsub_allowed e₀ he₀))
  have hm_le6 := hm_le_allowed.trans (card_aT_le_six hcard_V' hs_ge6); omega

/-- Refutation of the literal lower bound `n ^ 2 / 9 ≤ c₁(n, T)` for all `n ≥ 5`, witnessed at
`n = 7` where `coveringDegThreshold 7 genTriangle ≤ 5 < 49 / 9`. -/
theorem thm_ccc_i_lower_literal_false :
    ¬ (∀ n : ℕ, 5 ≤ n → (n : ℝ) ^ 2 / 9 ≤ (coveringDegThreshold n genTriangle : ℝ)) := by
  intro h; have h7 : (7 : ℝ) ^ 2 / 9 ≤ (coveringDegThreshold 7 genTriangle : ℝ) := h 7 (by omega)
  have hle : (coveringDegThreshold 7 genTriangle : ℝ) ≤ 5 := by
    exact_mod_cast coveringDegThreshold_seven_genTriangle_le_five
  linarith

end GenTriangleSevenErratum

/-! ### 2. Disproof of Literal `S_3`-Covering Theorem and Corollary at `n = 7` -/

section StarThreeSevenErratum

private abbrev H7 := fin7S3Counterexample
private abbrev B7 : Finset (Fin 7) := {4, 5, 6}
private lemma mem_B7 {x : Fin 7} : x ∈ B7 ↔ 4 ≤ x.1 := by fin_cases x <;> decide
private def ok7 (a b c : Fin 7) : Bool :=
  (a.1 ≤ 3 && b.1 ≤ 3 && c.1 ≤ 3) || ((a.1 == 0 || 4 ≤ a.1) && (b.1 == 0 || 4 ≤ b.1) &&
    (c.1 == 0 || 4 ≤ c.1)) || (((if 1 ≤ a.1 && a.1 ≤ 3 then 1 else 0) + (if 1 ≤ b.1 &&
    b.1 ≤ 3 then 1 else 0) + (if 1 ≤ c.1 && c.1 ≤ 3 then 1 else 0) == 1) && ((if 4 ≤ a.1 then 1
    else 0) + (if 4 ≤ b.1 then 1 else 0) + (if 4 ≤ c.1 then 1 else 0) == 2))
private lemma fin7_nh_of_ok7 {a b c : Fin 7} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hok : ok7 a b c = true) : c ∈ H7.neighborhood {a, b} := by
  rw [mem_neighborhood_iff_insert (by omega) (card_pair hab)]
  refine ⟨by simp [hca, hcb], mem_fin7S3Counterexample_edges.mpr
    ⟨by rw [card_insert_of_notMem (by simp [hca, hcb]), card_pair hab], ?_⟩⟩
  simp only [ok7, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with (⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩) | ⟨h1, h2⟩
  · exact Or.inl fun v hv ↦ by
      rcases (by simpa using hv : v = c ∨ v = a ∨ v = b) with rfl|rfl|rfl <;> simp <;> omega
  · exact Or.inr <| Or.inl fun v hv ↦ by
      have := v.isLt; rcases (by simpa using hv : v = c ∨ v = a ∨ v = b) with rfl|rfl|rfl <;>
        simp <;> omega
  · have e1 : ∀ v : Fin 7, (if v.1 ∈ ({1, 2, 3} : Finset ℕ) then 1 else 0) =
        if 1 ≤ v.1 ∧ v.1 ≤ 3 then 1 else 0 := fun v ↦ by simp; split_ifs <;> omega
    have e2 : ∀ v : Fin 7, (if v.1 ∈ ({4, 5, 6} : Finset ℕ) then 1 else 0) =
        if 4 ≤ v.1 then 1 else 0 := fun v ↦ by have := v.isLt; simp; split_ifs <;> omega
    right; right; constructor <;>
      rw [card_filter, sum_insert (by simp [hca, hcb]), sum_insert (by simp [hab]), sum_singleton]
    · rw [e1 c, e1 a, e1 b]; omega
    · rw [e2 c, e2 a, e2 b]; omega

/-- The `7`-vertex counterexample `fin7S3Counterexample` has minimum codegree `2`. -/
theorem fin7S3Counterexample_minCodegree : fin7S3Counterexample.minCodegree = 2 := by
  have hdec : ∀ a b : Fin 7, a ≠ b → ∃ c₁ c₂ : Fin 7,
      c₁ ≠ c₂ ∧ c₁ ≠ a ∧ c₁ ≠ b ∧ c₂ ≠ a ∧ c₂ ≠ b ∧ ok7 a b c₁ ∧ ok7 a b c₂ := by decide
  have hge2 : 2 ≤ H7.minCodegree := by
    rw [le_minCodegree_iff (by simp)]; intro S hS; rcases card_eq_two.mp hS with ⟨a, b, hab, rfl⟩
    rw [← H7.card_neighborhood_eq_codegree (by omega) (card_pair hab)]
    rcases hdec a b hab with ⟨c₁, c₂, h12, h1a, h1b, h2a, h2b, ok1, ok2⟩
    refine (by rw [card_pair h12] : 2 ≤ #({c₁, c₂} : Finset (Fin 7))).trans
      (card_le_card fun c hc ↦ ?_)
    rcases (by simpa using hc : c = c₁ ∨ c = c₂) with rfl | rfl
    exacts [fin7_nh_of_ok7 hab h1a h1b ok1, fin7_nh_of_ok7 hab h2a h2b ok2]
  have hle2 : H7.codegree {0, 1} ≤ 2 := by
    rw [← H7.card_neighborhood_eq_codegree (by omega) (card_pair (by decide))]
    refine (card_le_card (t := {2, 3}) fun c hc ↦ ?_).trans (by decide)
    rw [mem_neighborhood_iff_insert (by omega) (card_pair (by decide))] at hc
    rcases mem_fin7S3Counterexample_edges.mp hc.2 with ⟨_, hA | hB | ⟨_, h2⟩⟩
    · have hcA := hA c (mem_insert_self c _)
      have hne01 : c ≠ 0 ∧ c ≠ 1 := by simpa [not_or] using hc.1
      simp only [mem_insert, mem_singleton] at hcA
      rcases hcA with h|h|h|h; exacts [absurd (Fin.ext h) hne01.1, absurd (Fin.ext h) hne01.2,
        mem_insert.mpr (Or.inl (Fin.ext h)), mem_insert_of_mem (mem_singleton.mpr (Fin.ext h))]
    · have := hB 1 (by simp); simp at this
    · have hcf : ({c, 0, 1} : Finset (Fin 7)).filter (·.1 ∈ ({4, 5, 6} : Finset ℕ)) ⊆ {c} :=
        fun w hw ↦ by
          rcases (by simpa using (mem_filter.mp hw).1 : w = c ∨ w = 0 ∨ w = 1) with rfl|rfl|rfl
          exacts [mem_singleton_self _, absurd (mem_filter.mp hw).2 (by simp),
            absurd (mem_filter.mp hw).2 (by simp)]
      have := (card_le_card hcf).trans (by simp : ({c} : Finset (Fin 7)).card ≤ 1); omega
  exact le_antisymm ((H7.minCodegree_le_codegree (card_pair (by decide))).trans hle2) hge2

/-- `fin7S3Counterexample` contains no copy of the `3`-star `starHypergraph 3` at all. -/
theorem fin7S3Counterexample_not_embeds :
    ¬ (starHypergraph 3).Embeds fin7S3Counterexample := by
  intro hemb; rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let c := f 0; let p : Fin 3 → Fin 7 := fun i ↦ f ⟨2 * i.1 + 1, by omega⟩
  let q : Fin 3 → Fin 7 := fun i ↦ f ⟨2 * i.1 + 2, by omega⟩
  let E (i : Fin 3) : Finset (Fin 7) := {p i, q i}
  have he_mem : ∀ i : Fin 3, insert c (E i) ∈ H7.edges := fun i ↦ by
    have hi := (isHom_iff.mp hfhom) (starHypergraphEdge 3 i)
      (mem_starHypergraph_edges.mpr ⟨i, (starHypergraphEdge_def 3 i).symm⟩)
    rwa [starHypergraphEdge_def, image_insert, image_insert, image_singleton] at hi
  have hpq_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (E i) (E j) := fun i j _ ↦
    disjoint_left.mpr fun w hwi hwj ↦ by
      simp only [E, mem_insert, mem_singleton] at hwi hwj
      rcases hwi with rfl|rfl <;> rcases hwj with h|h <;>
        have := congrArg Fin.val (hfinj h) <;> dsimp at this <;> omega
  have hp_ne_q : ∀ i : Fin 3, p i ≠ q i := fun i h ↦ by
    have := congrArg Fin.val (hfinj h); dsimp at this; omega
  have hw_nec : ∀ i : Fin 3, ∀ w ∈ E i, w ≠ c := fun i w hw h ↦ by
    simp only [E, mem_insert, mem_singleton] at hw
    rcases hw with rfl|rfl <;> have := congrArg Fin.val (hfinj h) <;> dsimp at this <;> omega
  have hno_three : ∀ (S₁ S₂ : Finset (Fin 7)), #S₁ ≤ 3 → #S₂ ≤ 3 →
      (∀ i : Fin 3, E i ⊆ S₁ ∨ E i ⊆ S₂) → False := fun S₁ S₂ hS₁ hS₂ hcov ↦ by
    have kill : ∀ {i j : Fin 3} {S : Finset (Fin 7)}, i ≠ j → E i ⊆ S → E j ⊆ S → #S ≤ 3 →
        False := fun {i j S} hij hi hj hS ↦ by
      have := (card_le_card (union_subset hi hj)).trans hS
      rw [card_union_of_disjoint (hpq_disj i j hij), card_pair (hp_ne_q i),
        card_pair (hp_ne_q j)] at this; omega
    rcases hcov 0 with h0|h0 <;> rcases hcov 1 with h1|h1 <;> rcases hcov 2 with h2|h2 <;>
      first | exact kill (by decide) h0 h1 hS₁ | exact kill (by decide) h0 h2 hS₁ |
        exact kill (by decide) h1 h2 hS₁ | exact kill (by decide) h0 h1 hS₂ |
        exact kill (by decide) h0 h2 hS₂ | exact kill (by decide) h1 h2 hS₂
  rcases (by decide : ∀ x : Fin 7,
      (x ∈ ({0, 1, 2, 3} : Finset (Fin 7)) ∧ x.1 ≤ 3) ∨ x ∈ B7) c with ⟨hc03, _⟩ | hcB
  · apply hno_three (({0, 1, 2, 3} : Finset (Fin 7)).erase c) B7
      (by rw [card_erase_of_mem hc03]; decide) (by decide); intro i
    rcases mem_fin7S3Counterexample_edges.mp (he_mem i) with ⟨_, hA | hB | ⟨_, h2⟩⟩
    · refine Or.inl fun w hw ↦ mem_erase.mpr ⟨hw_nec i w hw, ?_⟩
      have := hA w (mem_insert_of_mem hw); simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
    · have hc0 : c = 0 := Fin.ext (by have h1 := hB c (mem_insert_self _ _); simp at h1; omega)
      refine Or.inr fun w hw ↦ mem_B7.mpr ?_; have h1 := hB w (mem_insert_of_mem hw)
      have hwn0 : w.1 ≠ 0 := fun h ↦ hw_nec i w hw (hc0 ▸ Fin.ext h); simp at h1; omega
    · right; let sB := (insert c (E i)).filter (·.1 ∈ ({4, 5, 6} : Finset ℕ))
      have hc_notB : c ∉ sB := fun h ↦ by have h1 := (mem_filter.mp h).2; simp at h1; omega
      have heq : sB = E i := eq_of_subset_of_card_le (fun w hw ↦
        (mem_insert.mp (mem_filter.mp hw).1).resolve_left fun h ↦ hc_notB (h ▸ hw))
        (by rw [h2]; exact (card_pair (hp_ne_q i)).le)
      intro w hw; rw [← heq] at hw; have := (mem_filter.mp hw).2; simp at this
      exact mem_B7.mpr (by omega)
  · have hB_er : #(B7.erase c) = 2 := by rw [card_erase_of_mem hcB]; decide
    have hex_Ber : ∀ i : Fin 3, (E i ∩ B7.erase c).Nonempty := fun i ↦ by
      rcases mem_fin7S3Counterexample_edges.mp (he_mem i) with ⟨_, hA | hB | ⟨_, h2⟩⟩
      · exfalso; have h1 := hA c (mem_insert_self _ _); have := mem_B7.mp hcB; simp at h1; omega
      · by_contra hem; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hem
        have hsub0 : E i ⊆ {0} := fun w hw ↦ by_contra fun hw0 ↦ by
          have hmem := hB w (mem_insert_of_mem hw)
          have hwn0 : w.1 ≠ 0 := fun h ↦ hw0 (mem_singleton.mpr (Fin.ext h)); simp at hmem
          exact disjoint_left.mp hem hw (mem_erase.mpr ⟨hw_nec i w hw, mem_B7.mpr (by omega)⟩)
        have := (card_le_card hsub0).trans (card_singleton (0 : Fin 7)).le
        dsimp only [E] at this; rw [card_pair (hp_ne_q i)] at this; omega
      · let sB := (insert c (E i)).filter (·.1 ∈ ({4, 5, 6} : Finset ℕ))
        have hcB' : c ∈ sB := mem_filter.mpr ⟨mem_insert_self _ _, by
          have := mem_B7.mp hcB; have := c.isLt; simp; omega⟩
        obtain ⟨r, hr⟩ := card_pos.mp
          (by rw [card_erase_of_mem hcB', h2]; decide : 0 < #(sB.erase c))
        rcases mem_erase.mp hr with ⟨hrc, hrf⟩; rcases mem_filter.mp hrf with ⟨hrm, hr456⟩
        exact ⟨r, mem_inter.mpr ⟨(mem_insert.mp hrm).resolve_left hrc,
          mem_erase.mpr ⟨hrc, mem_B7.mpr (by simp at hr456; omega)⟩⟩⟩
    let r : Fin 3 → Fin 7 := fun i ↦ (hex_Ber i).choose
    have hr_inj : Function.Injective r := fun i j hij ↦ by_contra fun hne ↦ by
      have hm : r j ∈ E j := (mem_inter.mp (hex_Ber j).choose_spec).1; rw [← hij] at hm
      exact disjoint_left.mp (hpq_disj i j hne) (mem_inter.mp (hex_Ber i).choose_spec).1 hm
    have hsub : univ.image r ⊆ B7.erase c := fun _ hw ↦ by
      rcases mem_image.mp hw with ⟨i, _, rfl⟩; exact (mem_inter.mp (hex_Ber i).choose_spec).2
    have := (card_le_card hsub).trans hB_er.le
    rw [card_image_of_injective _ hr_inj] at this; simp at this

/-- `fin7S3Counterexample` does not have an `S_3`-covering (in fact, vertex `0` is not covered). -/
theorem fin7S3Counterexample_not_hasCovering :
    ¬ HasCoveringAt (starHypergraph 3) fin7S3Counterexample 0 ∧
      ¬ HasCovering (starHypergraph 3) fin7S3Counterexample := by
  have h0 : ¬ HasCoveringAt (starHypergraph 3) H7 0 := fun h ↦ by
    rcases hasCoveringAt_iff.mp h with ⟨f, hfinj, hfhom, _⟩
    exact fin7S3Counterexample_not_embeds
      (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr hfhom⟩⟩)
  exact ⟨h0, fun hc ↦ h0 (hasCovering_iff.mp hc 0)⟩

/-- Refutation of the literal `n ≥ 7`, `δ₂ ≥ 2` `S_3`-covering theorem, witnessed by
`fin7S3Counterexample` on `7` vertices. -/
theorem thm_s32_literal_false :
    ¬ (∀ (n : ℕ) (H : UniformHypergraph 3 (Fin n)),
      7 ≤ n → 2 ≤ H.minCodegree → HasCovering (starHypergraph 3) H) := fun h ↦
  fin7S3Counterexample_not_hasCovering.2
    (h 7 H7 (by omega) (by rw [fin7S3Counterexample_minCodegree]))

/-- Refutation of the literal corollary `c₂(n, S_3) ≤ 1` for all `n ≥ 7`, since
`2 ≤ c₂(7, S_3)`. -/
theorem cor_s32_literal_false :
    ¬ (∀ n ≥ 7, coveringCodegThreshold n (starHypergraph 3) ≤ 1) := by
  intro h
  have hle : H7.minCodegree ≤ coveringCodegThreshold 7 (starHypergraph 3) :=
    minCodegree_le_coveringCodegThreshold (by simp) fin7S3Counterexample_not_hasCovering.2
  rw [fin7S3Counterexample_minCodegree] at hle; have h1 := h 7 (by omega); omega

end StarThreeSevenErratum

/-! ### 3. Disproof of Literal Minimum-Degree Cycle Claim -/

section GirthErratum

/-- Refutation of the literal minimum-degree cycle claim without `2 ≤ δ(G)`, witnessed by the
complete graph on `2` vertices, which has `minDegree = 1` and is acyclic. -/
theorem thm_girth_literal_false :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ m : ℕ, G.minDegree + 1 ≤ m ∧ G.HasCycleOfLength m) := by
  intro h; rcases h (Fin 2) (⊤ : SimpleGraph (Fin 2)) with ⟨m, _, hm⟩
  exact hm.not_isAcyclic (SimpleGraph.IsAcyclic.of_card_le_two (by simp))

end GirthErratum

end Papers.arxiv_2307_01647
