module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Simón Piga, Bjarne Schülke,
   "Simplicial Tur\'an problems", arXiv:2310.01822, https://arxiv.org/abs/2310.01822. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01822.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Link Analysis, Parameter `ρ`, and `V₁`-Symmetrization for `bowtieComplex`

Preliminary structure of links and the parameter `ρ` for `bowtieComplex`-free simplicial
complexes under the inductive minimum degree hypothesis of Conlon, Piga, and Schülke's
*Simplicial Turán problems* (`arXiv:2310.01822`), formalized under standard Lean axioms.

## Main declarations

- `MinDegCond`, `IsP4Free`, `IsK3Free`, `linkGraph_isP4Free`,
  `card_le_four_of_not_embeds_bowtie`, `card_le_three_of_not_embeds_bowtie`.
- `isoEdgeFinset`, `phi`, `rho`, `IsStarTip`, `IsV1Vert`, `claim_rhoup`, `claim_rhodown`,
  `cor_min_rho`, `cor_max_rho`, `linkGraph_isK3Free`.
- `V1Set`, `no_three_edge_two_in_V1`, `extCount`, `symmetrizeV1`, `symmetrizeV1_not_embeds_bowtie`.

## Source correspondence

`main.tex`: Section 2, `\eqref{eq:mindeg}` to `\eqref{eq:minrho}`
(Claims 2.1–2.4, Corollary 2.5, and `V₁`-symmetrization setup).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2310_01822

section LinkPrelim

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Inductive minimum degree condition `d(v) > (9/8)(n - 1) + 5/16` for every vertex `v`. -/
def MinDegCond (H : SimplicialComplex V) : Prop :=
  ∀ v : V, (H.vertDegree v : ℝ) > (9 / 8 : ℝ) * ((Fintype.card V : ℝ) - 1) + (5 / 16 : ℝ)

lemma minDegCond_def (H : SimplicialComplex V) :
    MinDegCond H ↔
      ∀ v : V, (H.vertDegree v : ℝ) > (9 / 8 : ℝ) * ((Fintype.card V : ℝ) - 1) + (5 / 16 : ℝ) :=
  Iff.rfl

/-- A simple graph is `P₄`-free if it has no injective `3`-edge path `a - b - c - d`. -/
def IsP4Free {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ a b c d : α, [a, b, c, d].Nodup → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d)

/-- A simple graph is `K₃`-free (triangle-free). -/
def IsK3Free {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ a b c : α, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)

omit [Fintype V] in
/-- No vertex link in a `bowtieComplex`-free simplicial complex contains a `2`-uniform `P₄`. -/
theorem linkGraph_isP4Free {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H) (v : V) :
    IsP4Free (H.linkGraph v) := by
  rintro a b c d hnodup ⟨hab, hbc, hcd⟩
  rw [SimplicialComplex.linkGraph_adj] at hab hbc hcd
  have hnodupV : [v, a.1, b.1, c.1, d.1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true] at hnodup ⊢
    exact ⟨⟨a.2.symm, b.2.symm, c.2.symm, d.2.symm⟩,
      ⟨fun h ↦ hnodup.1.1 (Subtype.ext h), fun h ↦ hnodup.1.2.1 (Subtype.ext h),
        fun h ↦ hnodup.1.2.2 (Subtype.ext h)⟩,
      ⟨fun h ↦ hnodup.2.1.1 (Subtype.ext h), fun h ↦ hnodup.2.1.2 (Subtype.ext h)⟩,
      fun h ↦ hnodup.2.2 (Subtype.ext h)⟩
  exact hfree (embeds_bowtieComplex_of_mem hnodupV
    (H.subset_mem (by simp [Finset.subset_iff]) hbc.2) hab.2 hcd.2)

omit [Fintype V] in
/-- A `bowtieComplex`-free simplicial complex has no face of size at least `5`. -/
theorem card_le_four_of_not_embeds_bowtie {H : SimplicialComplex V}
    (hfree : ¬ bowtieComplex.Embeds H) : ∀ e ∈ H.faces, #e ≤ 4 := fun e he ↦ by
  by_contra h5
  obtain ⟨s, hse, hscard⟩ := Finset.exists_subset_card_eq (show 5 ≤ #e by omega)
  let eqv : Fin 5 ≃ s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
  exact hfree (embeds_bowtieComplex_iff H |>.mpr ⟨fun i ↦ (eqv i).1,
    Subtype.val_injective.comp eqv.injective,
    H.subset_mem (by simp [Finset.insert_subset_iff, hse (eqv 2).2, hse (eqv 3).2]) he,
    H.subset_mem (by simp [Finset.insert_subset_iff, hse (eqv 0).2, hse (eqv 1).2,
      hse (eqv 2).2]) he,
    H.subset_mem (by simp [Finset.insert_subset_iff, hse (eqv 0).2, hse (eqv 3).2,
      hse (eqv 4).2]) he⟩)

end LinkPrelim

/-! ### Structure and Counting Lemmas for `P₄`-Free Graphs -/

section P4FreeGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Active vertices of a simple graph (those of positive degree). -/
def activeVerts (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun x ↦ 0 < G.degree x)

/-- Edges of `G` whose endpoints both have degree `1` (isolated `2`-edges). -/
def isoEdgeFinset (G : SimpleGraph α) [DecidableRel G.Adj] : Finset (Sym2 α) :=
  G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, G.degree x = 1)

omit [DecidableEq α] in
@[simp, grind =] lemma mem_activeVerts_iff {G : SimpleGraph α} [DecidableRel G.Adj] {x : α} :
    x ∈ activeVerts G ↔ 0 < G.degree x := by simp [activeVerts]

@[simp, grind =] lemma mem_isoEdgeFinset_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {x y : α} : s(x, y) ∈ isoEdgeFinset G ↔ G.Adj x y ∧ G.degree x = 1 ∧ G.degree y = 1 := by
  simp only [isoEdgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff]
  exact ⟨fun ⟨hadj, h⟩ ↦ ⟨hadj, h x (Or.inl rfl), h y (Or.inr rfl)⟩,
    fun ⟨hadj, hx, hy⟩ ↦ ⟨hadj, fun z hz ↦ hz.elim (· ▸ hx) (· ▸ hy)⟩⟩

/-- Triangles (`3`-cliques) of a simple graph as `3`-element finsets. -/
def triangleFinset (G : SimpleGraph α) [DecidableRel G.Adj] : Finset (Finset α) :=
  (Finset.univ.powersetCard 3).filter (fun t ↦ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y)

@[simp, grind =] lemma mem_triangleFinset_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {t : Finset α} :
    t ∈ triangleFinset G ↔ #t = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y := by
  simp [triangleFinset, Finset.mem_powersetCard]

private lemma adj_closed_subset_of_p4Free {G : SimpleGraph α} [DecidableRel G.Adj]
    (hp4 : IsP4Free G) {S : Finset α} (hSclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S)
    {u : α} (huS : u ∈ S) :
    ∃ C ⊆ S, u ∈ C ∧ (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) ∧
      ((#C = 1 ∧ G.degree u = 0) ∨
       (#C = 2 ∧ ∃ a b, a ≠ b ∧ C = {a, b} ∧ G.Adj a b ∧ G.degree a = 1 ∧ G.degree b = 1) ∨
       (∃ a b c, [a, b, c].Nodup ∧ C = {a, b, c} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∨
       (∃ c, 2 ≤ G.degree c ∧ C = insert c (G.neighborFinset c) ∧
         (∀ w ∈ G.neighborFinset c, G.degree w = 1))) := by
  have hstar : ∀ c ∈ S, 2 ≤ G.degree c →
      (∀ v w, G.Adj c v → G.Adj c w → v ≠ w → ¬ G.Adj v w) →
      ∃ C ⊆ S, c ∈ C ∧ (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) ∧
        (∀ w ∈ G.neighborFinset c, G.degree w = 1) ∧ C = insert c (G.neighborFinset c) := by
    intro c hcS _hdeg hnotri
    let C := insert c (G.neighborFinset c)
    have hCS : C ⊆ S := Finset.insert_subset_iff.mpr
      ⟨hcS, fun y hy ↦ hSclosed c hcS y ((G.mem_neighborFinset c y).mp hy)⟩
    have hwdeg : ∀ w ∈ G.neighborFinset c, G.degree w = 1 := fun w hw ↦ by
      have hcw := (G.mem_neighborFinset c w).mp hw
      have hsub : G.neighborFinset w ⊆ {c} := fun z hz ↦ Finset.mem_singleton.mpr (by
        have hwz := (G.mem_neighborFinset w z).mp hz
        by_contra hzc
        have hnb : 2 ≤ #(G.neighborFinset c) := by rwa [G.card_neighborFinset_eq_degree]
        obtain ⟨v, hv, hvw⟩ := Finset.exists_mem_ne hnb w
        have hcv := (G.mem_neighborFinset c v).mp hv
        have hzv : z ≠ v := fun h ↦ hnotri v w hcv hcw hvw (h ▸ hwz.symm)
        exact hp4 z w c v (by simp [hwz.ne.symm, hzc, hzv, hcw.ne.symm, hvw.symm, hcv.ne])
          ⟨hwz.symm, hcw.symm, hcv⟩)
      rw [← G.card_neighborFinset_eq_degree]
      exact le_antisymm ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton c))
        (Finset.card_pos.mpr ⟨c, (G.mem_neighborFinset w c).mpr hcw.symm⟩)
    have hCclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := fun x hx y hxy ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hxy)
      · have hdeg1 := hwdeg x hxN
        have hcard1 : #(G.neighborFinset x) = 1 := by rwa [G.card_neighborFinset_eq_degree]
        rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
        have hac := Finset.mem_singleton.mp (ha ▸
          (G.mem_neighborFinset x c).mpr ((G.mem_neighborFinset c x).mp hxN).symm)
        have hay := Finset.mem_singleton.mp (ha ▸ (G.mem_neighborFinset x y).mpr hxy)
        exact (hay.trans hac.symm) ▸ Finset.mem_insert_self _ _
    exact ⟨C, hCS, Finset.mem_insert_self _ _, hCclosed, hwdeg, rfl⟩
  have htri : ∀ a b c : α, [a, b, c].Nodup → G.Adj a b → G.Adj b c → G.Adj c a →
      ∀ x ∈ ({a, b, c} : Finset α), ∀ y, G.Adj x y → y ∈ ({a, b, c} : Finset α) := by
    intro a b c hnodup hab hbc hca x hx y hxy
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true] at hnodup
    by_contra hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hx
    rcases hx with rfl | rfl | rfl
    · exact hp4 y x b c (by simp [hy.1, hy.2.1, hy.2.2, hnodup.1.1, hnodup.1.2, hnodup.2])
        ⟨hxy.symm, hab, hbc⟩
    · exact hp4 y x c a
        (by simp [hy.1, hy.2.1, hy.2.2, Ne.symm hnodup.1.1, Ne.symm hnodup.1.2, hnodup.2])
        ⟨hxy.symm, hbc, hca⟩
    · exact hp4 y x a b
        (by simp [hy.1, hy.2.1, hy.2.2, hnodup.1.1, Ne.symm hnodup.1.2, Ne.symm hnodup.2])
        ⟨hxy.symm, hca, hab⟩
  by_cases h0 : G.degree u = 0
  · refine ⟨{u}, Finset.singleton_subset_iff.mpr huS, Finset.mem_singleton_self u, ?_,
      Or.inl ⟨Finset.card_singleton u, h0⟩⟩
    intro x hx y hxy; obtain rfl : x = u := Finset.mem_singleton.mp hx
    have : 0 < #(G.neighborFinset x) := Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
    rw [G.card_neighborFinset_eq_degree] at this; omega
  · by_cases h2 : 2 ≤ G.degree u
    · by_cases htr : ∃ v w, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ G.Adj v w
      · rcases htr with ⟨v, w, huv, huw, hvw, hvwadj⟩
        have hnodup : [u, v, w].Nodup := by simp [huv.ne, huw.ne, hvw]
        refine ⟨{u, v, w}, fun z hz ↦ ?_, by simp, htri u v w hnodup huv hvwadj huw.symm,
          Or.inr (Or.inr (Or.inl ⟨u, v, w, hnodup, rfl, huv, hvwadj, huw.symm⟩))⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact huS
        rcases Finset.mem_insert.mp hz' with rfl | hz''
        · exact hSclosed u huS z huv
        · exact (Finset.mem_singleton.mp hz'') ▸ hSclosed u huS w huw
      · push Not at htr
        rcases hstar u huS h2 htr with ⟨C, hCS, huC, hCc, hwdeg, rfl⟩
        exact ⟨_, hCS, huC, hCc, Or.inr (Or.inr (Or.inr ⟨u, h2, rfl, hwdeg⟩))⟩
    · have h1 : G.degree u = 1 := by omega
      have hcard1 : #(G.neighborFinset u) = 1 := by rwa [G.card_neighborFinset_eq_degree]
      rcases Finset.card_eq_one.mp hcard1 with ⟨v, hv⟩
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (hv ▸ Finset.mem_singleton_self v)
      have hvS : v ∈ S := hSclosed u huS v huv
      by_cases hv1 : G.degree v = 1
      · refine ⟨{u, v}, Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hvS⟩,
          by simp, ?_, Or.inr (Or.inl ⟨Finset.card_pair huv.ne, u, v, huv.ne, rfl, huv, h1, hv1⟩)⟩
        intro x hx y hxy
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · have hyN := (G.mem_neighborFinset x y).mpr hxy
          rw [hv, Finset.mem_singleton] at hyN; simp [hyN]
        · obtain rfl : x = v := Finset.mem_singleton.mp hx'
          have hcardv : #(G.neighborFinset x) = 1 := by rwa [G.card_neighborFinset_eq_degree]
          rcases Finset.card_eq_one.mp hcardv with ⟨w, hw⟩
          have hux := (G.mem_neighborFinset x u).mpr huv.symm
          have hyx := (G.mem_neighborFinset x y).mpr hxy
          rw [hw, Finset.mem_singleton] at hux hyx; simp [hyx.trans hux.symm]
      · have hvpos : 0 < G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
        have hv2 : 2 ≤ G.degree v := by omega
        have hvnotri : ∀ a b, G.Adj v a → G.Adj v b → a ≠ b → ¬ G.Adj a b :=
            fun a b hva hvb hab hba ↦ by
          by_cases hau : a = u
          · subst hau; have hbN := (G.mem_neighborFinset a b).mpr hba
            rw [hv, Finset.mem_singleton] at hbN; exact hvb.ne.symm hbN
          by_cases hbu : b = u
          · subst hbu; have haN := (G.mem_neighborFinset b a).mpr hba.symm
            rw [hv, Finset.mem_singleton] at haN; exact hva.ne.symm haN
          exact hp4 u v a b (by simp [huv.ne, Ne.symm hau, Ne.symm hbu, hva.ne, hvb.ne, hab])
            ⟨huv, hva, hba⟩
        rcases hstar v hvS hv2 hvnotri with ⟨C, hCS, _, hCc, hwdeg, rfl⟩
        exact ⟨_, hCS, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv.symm), hCc,
          Or.inr (Or.inr (Or.inr ⟨v, hv2, rfl, hwdeg⟩))⟩

private def edgesIn (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Finset (Sym2 α) :=
  G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)

private def isoIn (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Finset (Sym2 α) :=
  (isoEdgeFinset G).filter (fun e ↦ ∀ x ∈ e, x ∈ S)

private def activeIn (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Finset α :=
  (activeVerts G).filter (· ∈ S)

private def trianglesIn (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Finset α) :=
  (triangleFinset G).filter (· ⊆ S)

private lemma sym2_partition_of_closed {E : Finset (Sym2 α)} {G : SimpleGraph α}
    (hE : ∀ e ∈ E, ∀ x y, e = s(x, y) → G.Adj x y)
    {S C : Finset α} (hCS : C ⊆ S) (hC : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) :
    #(E.filter (fun e ↦ ∀ x ∈ e, x ∈ S)) =
      #(E.filter (fun e ↦ ∀ x ∈ e, x ∈ C)) + #(E.filter (fun e ↦ ∀ x ∈ e, x ∈ S \ C)) := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e; induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_union, Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      Finset.mem_sdiff]
    refine ⟨fun ⟨he, hxS, hyS⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨he, h1, h2⟩ ↦ ⟨he, hCS h1, hCS h2⟩)
      (fun ⟨he, h1, h2⟩ ↦ ⟨he, h1.1, h2.1⟩)⟩
    have hadj := hE s(x, y) he x y rfl
    by_cases hxC : x ∈ C
    · exact Or.inl ⟨he, hxC, hC x hxC y hadj⟩
    · exact Or.inr ⟨he, ⟨hxS, hxC⟩, hyS, fun hyC ↦ hxC (hC y hyC x hadj.symm)⟩
  · refine Finset.disjoint_filter.mpr fun e _ h1 h2 ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    exact (Finset.mem_sdiff.mp (h2 x (by simp))).2 (h1 x (by simp))

private lemma edgesIn_partition_of_closed (G : SimpleGraph α) [DecidableRel G.Adj]
    {S C : Finset α} (hCS : C ⊆ S) (hC : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) :
    #(edgesIn G S) = #(edgesIn G C) + #(edgesIn G (S \ C)) :=
  sym2_partition_of_closed (fun _ he _ _ hxy ↦ by
    rw [hxy, SimpleGraph.mem_edgeFinset] at he; exact he) hCS hC

private lemma isoIn_partition_of_closed (G : SimpleGraph α) [DecidableRel G.Adj]
    {S C : Finset α} (hCS : C ⊆ S) (hC : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) :
    #(isoIn G S) = #(isoIn G C) + #(isoIn G (S \ C)) :=
  sym2_partition_of_closed (fun _ he _ _ hxy ↦ by
    rw [hxy, mem_isoEdgeFinset_iff] at he; exact he.1) hCS hC

private lemma activeIn_partition (G : SimpleGraph α) [DecidableRel G.Adj]
    {S C : Finset α} (hCS : C ⊆ S) :
    #(activeIn G S) = #(activeIn G C) + #(activeIn G (S \ C)) := by
  dsimp only [activeIn]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun ⟨hact, hxS⟩ ↦ if hxC : x ∈ C then Or.inl ⟨hact, hxC⟩ else Or.inr ⟨hact, hxS, hxC⟩,
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, hCS h2⟩) (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)⟩

private lemma trianglesIn_partition_of_closed (G : SimpleGraph α) [DecidableRel G.Adj]
    {S C : Finset α} (hCS : C ⊆ S) (hC : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) :
    #(trianglesIn G S) = #(trianglesIn G C) + #(trianglesIn G (S \ C)) := by
  dsimp only [trianglesIn]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun t ht hC hSC ↦ by
    obtain ⟨x, hxt⟩ := Finset.card_pos.mp (by rw [(mem_triangleFinset_iff.mp ht).1]; omega : 0 < #t)
    exact (Finset.mem_sdiff.mp (hSC hxt)).2 (hC hxt))]
  congr 1; ext t
  simp only [Finset.mem_union, Finset.mem_filter, mem_triangleFinset_iff]
  refine ⟨fun ⟨⟨htcard, htadj⟩, htS⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨ht, htC⟩ ↦ ⟨ht, htC.trans hCS⟩)
    (fun ⟨ht, htSC⟩ ↦ ⟨ht, fun y hy ↦ (Finset.mem_sdiff.mp (htSC hy)).1⟩)⟩
  by_cases hmeet : ∃ x ∈ t, x ∈ C
  · rcases hmeet with ⟨x, hxt, hxC⟩
    exact Or.inl ⟨⟨htcard, htadj⟩, fun y hyt ↦ by
      by_cases hyx : y = x
      · exact hyx ▸ hxC
      · exact hC x hxC y (htadj x hxt y hyt (Ne.symm hyx))⟩
  · push Not at hmeet
    exact Or.inr ⟨⟨htcard, htadj⟩, fun y hyt ↦ Finset.mem_sdiff.mpr ⟨htS hyt, hmeet y hyt⟩⟩

private lemma counts_on_component {G : SimpleGraph α} [DecidableRel G.Adj]
    (hp4 : IsP4Free G) {S : Finset α} (hSclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S)
    {u : α} (huS : u ∈ S) :
    ∃ C ⊆ S, C.Nonempty ∧ (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) ∧
      #(edgesIn G C) + #(isoIn G C) ≤ #(activeIn G C) ∧
      3 * (#(edgesIn G C) + #(trianglesIn G C)) ≤ 4 * #C ∧
      (IsK3Free G → #(edgesIn G C) = 0 ∨ #(edgesIn G C) + 1 ≤ #(activeIn G C)) := by
  have htri_le2 : ∀ T : Finset α, #T ≤ 2 → trianglesIn G T = ∅ := fun T hT ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      rw [trianglesIn, Finset.mem_filter] at ht
      have hcard := (mem_triangleFinset_iff.mp ht.1).1
      have := (Finset.card_le_card ht.2).trans hT
      omega
  have hact_of : ∀ T : Finset α, (∀ x ∈ T, 0 < G.degree x) → #(activeIn G T) = #T :=
    fun T hT ↦ by
      have h_eq : activeIn G T = T := by
        ext x; simp only [activeIn, Finset.mem_filter, mem_activeVerts_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT x h, h⟩⟩
      rw [h_eq]
  rcases adj_closed_subset_of_p4Free hp4 hSclosed huS with
    ⟨C, hCS, huC, hCc, hcase0 | hcase2 | hcase3 | hcaseStar⟩
  · rcases hcase0 with ⟨hC1, hdeg0⟩
    rcases Finset.card_eq_one.mp hC1 with ⟨z, rfl⟩
    obtain rfl : u = z := Finset.mem_singleton.mp huC
    have he0 : edgesIn G {u} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
      rcases Finset.mem_filter.mp he with ⟨hadj, hx⟩
      rw [SimpleGraph.mem_edgeFinset] at hadj
      exact hadj.ne ((Finset.mem_singleton.mp (hx x (by simp))).trans
        (Finset.mem_singleton.mp (hx y (by simp))).symm)
    have hi0 : isoIn G {u} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨hiso, hsub⟩
      have hmem : e ∈ edgesIn G {u} := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiso).1, hsub⟩
      rw [he0] at hmem; exact Finset.notMem_empty _ hmem
    have ha0 : activeIn G {u} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hact, hxu⟩
      obtain rfl : x = u := Finset.mem_singleton.mp hxu
      rw [mem_activeVerts_iff] at hact; omega
    have ht0 : trianglesIn G {u} = ∅ := htri_le2 {u} (by simp)
    refine ⟨{u}, hCS, ⟨u, huC⟩, hCc, by simp [he0, hi0, ha0], by simp [he0, ht0],
      fun _ ↦ Or.inl (by simp [he0])⟩
  · rcases hcase2 with ⟨hC2, a, b, habne, rfl, hadj, ha1, hb1⟩
    have he1 : #(edgesIn G {a, b}) = 1 := by
      rw [Finset.card_eq_one]; refine ⟨s(a, b), ?_⟩
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, Finset.mem_singleton, Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, rfl | rfl, rfl | rfl⟩ <;> [exact absurd rfl hxy.ne;
          exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact absurd rfl hxy.ne]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          [exact ⟨hadj, Or.inl rfl, Or.inr rfl⟩; exact ⟨hadj.symm, Or.inr rfl, Or.inl rfl⟩]
    have hi1 : #(isoIn G {a, b}) ≤ 1 := (Finset.card_le_card fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩).trans_eq he1
    have ha2 : #(activeIn G {a, b}) = 2 := by
      rw [hact_of {a, b} (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · omega
        · obtain rfl : x = b := Finset.mem_singleton.mp hx'; omega), hC2]
    have ht0 : trianglesIn G {a, b} = ∅ := htri_le2 {a, b} hC2.le
    refine ⟨{a, b}, hCS, ⟨a, by simp⟩, hCc, by omega, by simp [he1, ht0, hC2],
      fun _ ↦ Or.inr (by omega)⟩
  · rcases hcase3 with ⟨a, b, c, hnodup, rfl, hab, hbc, hca⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true] at hnodup
    have hC3 : #({a, b, c} : Finset α) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnodup.1.1, hnodup.1.2]),
        Finset.card_pair hnodup.2]
    have he3 : #(edgesIn G {a, b, c}) ≤ 3 := by
      have hsub : edgesIn G {a, b, c} ⊆ {s(a, b), s(b, c), s(c, a)} := fun e he ↦ by
        induction e using Sym2.ind with | _ x y =>
        rcases Finset.mem_filter.mp he with ⟨hxy, hmem⟩
        rw [SimpleGraph.mem_edgeFinset] at hxy
        have hx := hmem x (by simp); have hy := hmem y (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy.ne | simp
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    have hdeg2 : ∀ x ∈ ({a, b, c} : Finset α), 2 ≤ G.degree x := fun x hx ↦ by
      rw [← G.card_neighborFinset_eq_degree]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (Finset.card_pair hnodup.2).symm.le.trans (Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset x b).mpr hab,
            Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset x c).mpr hca.symm)⟩))
      rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact (Finset.card_pair hnodup.1.2).symm.le.trans (Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset x a).mpr hab.symm,
            Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset x c).mpr hbc)⟩))
      · obtain rfl : x = c := Finset.mem_singleton.mp hx''
        exact (Finset.card_pair hnodup.1.1).symm.le.trans (Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset x a).mpr hca,
            Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset x b).mpr hbc.symm)⟩))
    have hi0 : isoIn G {a, b, c} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with | _ x y =>
      rcases Finset.mem_filter.mp he with ⟨hiso, hsub⟩
      have hx := hdeg2 x (hsub x (by simp)); have := (mem_isoEdgeFinset_iff.mp hiso).2.1; omega
    have ha3 : #(activeIn G {a, b, c}) = 3 := by
      rw [hact_of {a, b, c} (fun x hx ↦ by have := hdeg2 x hx; omega), hC3]
    have ht1 : #(trianglesIn G {a, b, c}) ≤ 1 :=
      (Finset.card_le_card (show trianglesIn G {a, b, c} ⊆ {{a, b, c}} from fun t ht ↦ by
        rw [trianglesIn, Finset.mem_filter] at ht
        have htc := (mem_triangleFinset_iff.mp ht.1).1
        exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le ht.2 (by omega)))).trans_eq
        (Finset.card_singleton _)
    refine ⟨{a, b, c}, hCS, ⟨a, by simp⟩, hCc, by simp [hi0]; omega, by omega,
      fun hk3 ↦ absurd ⟨hab, hbc, hca⟩ (hk3 a b c)⟩
  · rcases hcaseStar with ⟨c, hdegc, rfl, hwdeg⟩
    have hcnot : c ∉ G.neighborFinset c := G.notMem_neighborFinset_self c
    have hCcard : #(insert c (G.neighborFinset c)) = G.degree c + 1 := by
      rw [Finset.card_insert_of_notMem hcnot, G.card_neighborFinset_eq_degree]
    have hdeg1_uniq : ∀ x ∈ G.neighborFinset c, ∀ y, G.Adj x y → y = c := fun x hxN y hxy ↦ by
      have hdeg1 := hwdeg x hxN
      have hcard1 : #(G.neighborFinset x) = 1 := by rwa [G.card_neighborFinset_eq_degree]
      rcases Finset.card_eq_one.mp hcard1 with ⟨z, hz⟩
      have hcx' : c ∈ G.neighborFinset x :=
        (G.mem_neighborFinset x c).mpr ((G.mem_neighborFinset c x).mp hxN).symm
      have hyx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      rw [hz, Finset.mem_singleton] at hcx' hyx
      exact hyx.trans hcx'.symm
    have himg : edgesIn G (insert c (G.neighborFinset c)) =
        (G.neighborFinset c).image (fun w ↦ s(c, w)) := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, Finset.mem_image, G.mem_neighborFinset, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, hx, hy⟩
        rcases Finset.mem_insert.mp hx with rfl | hxN
        · exact ⟨y, hxy, Or.inl ⟨rfl, rfl⟩⟩
        · rcases Finset.mem_insert.mp hy with rfl | hyN
          · exact ⟨x, hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd ((hdeg1_uniq x hxN y hxy) ▸ hyN) hcnot
      · rintro ⟨w, hcw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨hcw, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hcw)⟩
        · exact ⟨hcw.symm, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hcw),
            Finset.mem_insert_self _ _⟩
    have heCard : #(edgesIn G (insert c (G.neighborFinset c))) = G.degree c := by
      rw [himg, Finset.card_image_of_injOn, G.card_neighborFinset_eq_degree]
      intro w₁ _ w₂ hw₂ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · subst h1; exact absurd (Finset.mem_coe.mp hw₂) hcnot
    have hi0 : isoIn G (insert c (G.neighborFinset c)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rw [isoIn, Finset.mem_filter] at he
        have he_mem : e ∈ edgesIn G (insert c (G.neighborFinset c)) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he.1).1, he.2⟩
        rw [himg, Finset.mem_image] at he_mem
        rcases he_mem with ⟨w, _, rfl⟩
        have := (Finset.mem_filter.mp he.1).2 c (by simp); omega
    have haCard : #(activeIn G (insert c (G.neighborFinset c))) = G.degree c + 1 := by
      rw [hact_of _ (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxN
        · omega
        · rw [hwdeg x hxN]; omega), hCcard]
    have ht0 : trianglesIn G (insert c (G.neighborFinset c)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
        have htc := (mem_triangleFinset_iff.mp (Finset.mem_filter.mp ht).1).1
        have htadj := (mem_triangleFinset_iff.mp (Finset.mem_filter.mp ht).1).2
        have htsub := (Finset.mem_filter.mp ht).2
        have h2w : 2 ≤ #(t \ {c}) := by
          have := Finset.card_sdiff_add_card_inter t {c}
          have : #(t ∩ {c}) ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans_eq
            (Finset.card_singleton c)
          omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp h2w
        have hw₁N : w₁ ∈ G.neighborFinset c := (Finset.mem_insert.mp
          (htsub (Finset.sdiff_subset hw₁))).resolve_left (by
            intro h; rw [h] at hw₁; exact (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_singleton_self c))
        have hw₂N : w₂ ∈ G.neighborFinset c := (Finset.mem_insert.mp
          (htsub (Finset.sdiff_subset hw₂))).resolve_left (by
            intro h; rw [h] at hw₂; exact (Finset.mem_sdiff.mp hw₂).2 (Finset.mem_singleton_self c))
        exact hcnot ((hdeg1_uniq w₁ hw₁N w₂
          (htadj w₁ (Finset.sdiff_subset hw₁) w₂ (Finset.sdiff_subset hw₂) hwne)) ▸ hw₂N)
    refine ⟨insert c (G.neighborFinset c), hCS, ⟨c, Finset.mem_insert_self _ _⟩, hCc,
      by simp [heCard, hi0, haCard], by simp [heCard, ht0, hCcard]; omega,
      fun _ ↦ Or.inr (by omega)⟩

private lemma p4Free_closed_bounds {G : SimpleGraph α} [DecidableRel G.Adj] (hp4 : IsP4Free G) :
    ∀ n : ℕ, ∀ S : Finset α, #S ≤ n → (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) →
      #(edgesIn G S) + #(isoIn G S) ≤ #(activeIn G S) ∧
      3 * (#(edgesIn G S) + #(trianglesIn G S)) ≤ 4 * #S ∧
      (IsK3Free G → #(edgesIn G S) = 0 ∨ #(edgesIn G S) + 1 ≤ #(activeIn G S)) := by
  have hempty : #(edgesIn G ∅) = 0 ∧ #(isoIn G ∅) = 0 ∧ #(activeIn G ∅) = 0 ∧
      #(trianglesIn G ∅) = 0 := by
    have he : edgesIn G ∅ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with | _ x _ =>
      exact Finset.notMem_empty x ((Finset.mem_filter.mp he).2 x (by simp))
    have hi : isoIn G ∅ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with | _ x _ =>
      exact Finset.notMem_empty x ((Finset.mem_filter.mp he).2 x (by simp))
    have ha : activeIn G ∅ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Finset.notMem_empty x (Finset.mem_filter.mp hx).2
    have ht : trianglesIn G ∅ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      rw [trianglesIn, Finset.mem_filter] at ht
      have hcard := (mem_triangleFinset_iff.mp ht.1).1
      rw [Finset.subset_empty.mp ht.2] at hcard; simp at hcard
    simp [he, hi, ha, ht]
  intro n
  induction n with
  | zero =>
    intro S hSn _
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSn)
    refine ⟨by omega, by omega, fun _ ↦ Or.inl hempty.1⟩
  | succ n ih =>
    intro S hSn hSclosed
    by_cases hSne : S.Nonempty
    · obtain ⟨u, huS⟩ := hSne
      obtain ⟨C, hCS, hCne, hCc, h1C, h2C, h3C⟩ := counts_on_component hp4 hSclosed huS
      have hSCclosed : ∀ x ∈ S \ C, ∀ y, G.Adj x y → y ∈ S \ C := fun x hx y hxy ↦
        Finset.mem_sdiff.mpr ⟨hSclosed x (Finset.mem_sdiff.mp hx).1 y hxy,
          fun hyC ↦ (Finset.mem_sdiff.mp hx).2 (hCc y hyC x hxy.symm)⟩
      have hSCcard : #(S \ C) ≤ n := by
        have := Finset.card_sdiff_add_card_eq_card hCS; have := Finset.card_pos.mpr hCne; omega
      obtain ⟨h1SC, h2SC, h3SC⟩ := ih (S \ C) hSCcard hSCclosed
      have hpe := edgesIn_partition_of_closed G hCS hCc
      have hpi := isoIn_partition_of_closed G hCS hCc
      have hpa := activeIn_partition G hCS
      have hpt := trianglesIn_partition_of_closed G hCS hCc
      have hScard : #S = #C + #(S \ C) := by have := Finset.card_sdiff_add_card_eq_card hCS; omega
      refine ⟨by omega, by omega, fun hk3 ↦ ?_⟩
      rcases h3C hk3 with h | h <;> [rcases h3SC hk3 with h' | h' <;> [exact Or.inl (by omega);
        exact Or.inr (by omega)]; exact Or.inr (by omega)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
      refine ⟨by omega, by omega, fun _ ↦ Or.inl hempty.1⟩

theorem card_edgeFinset_add_card_isoEdgeFinset_le {G : SimpleGraph α} [DecidableRel G.Adj]
    (hp4 : IsP4Free G) : #G.edgeFinset + #(isoEdgeFinset G) ≤ #(activeVerts G) := by
  have ⟨h, _, _⟩ := p4Free_closed_bounds hp4 (Fintype.card α) Finset.univ
    (by simp) (fun _ _ _ _ ↦ Finset.mem_univ _)
  simpa [edgesIn, isoIn, activeIn] using h

theorem three_mul_edge_add_triangle_le_four_mul_card {G : SimpleGraph α} [DecidableRel G.Adj]
    (hp4 : IsP4Free G) : 3 * (#G.edgeFinset + #(triangleFinset G)) ≤ 4 * Fintype.card α := by
  have ⟨_, h, _⟩ := p4Free_closed_bounds hp4 (Fintype.card α) Finset.univ
    (by simp) (fun _ _ _ _ ↦ Finset.mem_univ _)
  simpa [edgesIn, trianglesIn] using h

omit [DecidableEq α] in
theorem card_edgeFinset_add_one_le_card_activeVerts_of_isK3Free {G : SimpleGraph α}
    [DecidableRel G.Adj] (hp4 : IsP4Free G) (hk3 : IsK3Free G) (hne : G.edgeFinset.Nonempty) :
    #G.edgeFinset + 1 ≤ #(activeVerts G) := by
  classical
  have ⟨_, _, h⟩ := p4Free_closed_bounds hp4 (Fintype.card α) Finset.univ
    (by simp) (fun _ _ _ _ ↦ Finset.mem_univ _)
  rcases h hk3 with h0 | h1
  · have : #G.edgeFinset = 0 := by simpa [edgesIn] using h0
    have := Finset.card_pos.mpr hne; omega
  · simpa [edgesIn, activeIn] using h1

end P4FreeGraph

/-! ### Claim 2.2: Absence of `4`-Edges -/

section Claim22

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- For `n ≥ 31`, a `bowtieComplex`-free complex satisfying `MinDegCond` has no `4`-edges
(nor larger edges). -/
theorem card_le_three_of_not_embeds_bowtie {H : SimplicialComplex V}
    (hfree : ¬ bowtieComplex.Embeds H) (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V) :
    ∀ e ∈ H.faces, #e ≤ 3 := by
  intro e he
  by_contra hlt3
  have hle4 := card_le_four_of_not_embeds_bowtie hfree e he
  have hcard4 : #e = 4 := by omega
  have hno_inter2 : ∀ f ∈ H.faces, #f = 3 → #(f ∩ e) ≠ 2 := by
    intro f hf hf3 hinter2
    have hfsdiff : #(f \ e) = 1 := by have := Finset.card_sdiff_add_card_inter f e; omega
    rcases Finset.card_eq_one.mp hfsdiff with ⟨z, hz⟩
    have hzf := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).1
    have hze := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).2
    rcases Finset.card_eq_two.mp hinter2 with ⟨x, y, hxy, hfe⟩
    have hx := Finset.mem_inter.mp (hfe ▸ by simp : x ∈ f ∩ e)
    have hy := Finset.mem_inter.mp (hfe ▸ by simp : y ∈ f ∩ e)
    have hesdiff : #(e \ {x, y}) = 2 := by
      have := Finset.card_sdiff_add_card_eq_card
        (Finset.insert_subset_iff.mpr ⟨hx.2, Finset.singleton_subset_iff.mpr hy.2⟩)
      rw [Finset.card_pair hxy] at this; omega
    rcases Finset.card_eq_two.mp hesdiff with ⟨u, w, huw, heuw⟩
    have hus := Finset.mem_sdiff.mp (heuw ▸ by simp : u ∈ e \ {x, y})
    have hws := Finset.mem_sdiff.mp (heuw ▸ by simp : w ∈ e \ {x, y})
    have huxy : u ≠ x ∧ u ≠ y := by simpa [not_or] using hus.2
    have hwxy : w ≠ x ∧ w ≠ y := by simpa [not_or] using hws.2
    have hnodup : [x, z, y, u, w].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ hze (h ▸ hx.2), hxy, huxy.1.symm, hwxy.1.symm⟩,
        ⟨fun h ↦ hze (h ▸ hy.2), fun h ↦ hze (h ▸ hus.1), fun h ↦ hze (h ▸ hws.1)⟩,
        ⟨huxy.2.symm, hwxy.2.symm⟩, huw⟩
    exact hfree (embeds_bowtieComplex_of_mem hnodup
      (H.subset_mem (Finset.insert_subset_iff.mpr ⟨hy.2, Finset.singleton_subset_iff.mpr hus.1⟩) he)
      (H.subset_mem (Finset.insert_subset_iff.mpr ⟨hx.1, Finset.insert_subset_iff.mpr
        ⟨hzf, Finset.singleton_subset_iff.mpr hy.1⟩⟩) hf)
      (H.subset_mem (Finset.insert_subset_iff.mpr ⟨hx.2, Finset.insert_subset_iff.mpr
        ⟨hus.1, Finset.singleton_subset_iff.mpr hws.1⟩⟩) he))
  let N : V → Finset V := fun v ↦
    Finset.univ.filter (fun x ↦ x ∉ e ∧ ∃ f ∈ H.faces, #f = 3 ∧ v ∈ f ∧ x ∈ f)
  have hno_pair : ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ∀ x ∈ N v, ({u, x} : Finset V) ∉ H.faces := by
    intro u hue v hve huv x hxN hux
    rcases Finset.mem_filter.mp hxN with ⟨_, hxe, f, hfH, hf3, hvf, hxf⟩
    have hvfe : v ∈ f ∩ e := Finset.mem_inter.mpr ⟨hvf, hve⟩
    have hcard_inter_pos : 1 ≤ #(f ∩ e) := Finset.card_pos.mpr ⟨v, hvfe⟩
    have hcard_inter_lt : #(f ∩ e) < 3 := (Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun h ↦ hxe (Finset.mem_inter.mp (h ▸ hxf)).2⟩)).trans_eq hf3
    have hne2 := hno_inter2 f hfH hf3
    have hinter1 : #(f ∩ e) = 1 := by omega
    have hfe_eq : f ∩ e = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hvfe, fun y hy ↦ (Finset.card_le_one.mp hinter1.le) y hy v hvfe⟩
    have hvx : v ≠ x := fun h ↦ hxe (h ▸ hve)
    have hfsdiff : #(f \ {v, x}) = 1 := by
      have := Finset.card_sdiff_add_card_eq_card
        (Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr hxf⟩)
      rw [Finset.card_pair hvx] at this; omega
    rcases Finset.card_eq_one.mp hfsdiff with ⟨y, hy⟩
    have hys := Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)
    have hyvx : y ≠ v ∧ y ≠ x := by simpa [not_or] using hys.2
    have hye : y ∉ e := fun h ↦
      hyvx.1 (Finset.mem_singleton.mp (hfe_eq ▸ Finset.mem_inter.mpr ⟨hys.1, h⟩))
    have hesdiff : #(e \ {u, v}) = 2 := by
      have := Finset.card_sdiff_add_card_eq_card
        (Finset.insert_subset_iff.mpr ⟨hue, Finset.singleton_subset_iff.mpr hve⟩)
      rw [Finset.card_pair huv] at this; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #(e \ {u, v}))
    have hwe := (Finset.mem_sdiff.mp hw).1
    have hwuv : w ≠ u ∧ w ≠ v := by simpa [not_or] using (Finset.mem_sdiff.mp hw).2
    have hnodup : [v, y, x, u, w].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨hyvx.1.symm, hvx, huv.symm, hwuv.2.symm⟩,
        ⟨hyvx.2, fun h ↦ hye (h ▸ hue), fun h ↦ hye (h ▸ hwe)⟩,
        ⟨fun h ↦ hxe (h ▸ hue), fun h ↦ hxe (h ▸ hwe)⟩, hwuv.1.symm⟩
    exact hfree (embeds_bowtieComplex_of_mem hnodup (Finset.pair_comm u x ▸ hux)
      (H.subset_mem (Finset.insert_subset_iff.mpr ⟨hvf, Finset.insert_subset_iff.mpr
        ⟨hys.1, Finset.singleton_subset_iff.mpr hxf⟩⟩) hfH)
      (H.subset_mem (Finset.insert_subset_iff.mpr ⟨hve, Finset.insert_subset_iff.mpr
        ⟨hue, Finset.singleton_subset_iff.mpr hwe⟩⟩) he))
  have hdisjN : ∀ u ∈ e, ∀ v ∈ e, u ≠ v → Disjoint (N u) (N v) := fun u hue v hve huv ↦
    Finset.disjoint_left.mpr fun x hxu hxv ↦ by
      rcases Finset.mem_filter.mp hxu with ⟨_, _, f, hfH, _, huf, hxf⟩
      exact hno_pair u hue v hve huv x hxv
        (H.subset_mem (Finset.insert_subset_iff.mpr ⟨huf, Finset.singleton_subset_iff.mpr hxf⟩) hfH)
  obtain ⟨v₁, hv₁e, hv₁min⟩ := Finset.exists_min_image e (fun v ↦ #(N v))
    (Finset.card_pos.mp (by omega))
  have hsum_le : 3 * #(N v₁) ≤ ∑ v ∈ e.erase v₁, #(N v) := by
    have hle : ∑ _v ∈ e.erase v₁, #(N v₁) ≤ ∑ v ∈ e.erase v₁, #(N v) :=
      Finset.sum_le_sum fun v hv ↦ hv₁min v (Finset.mem_of_mem_erase hv)
    simpa [Finset.card_erase_of_mem hv₁e, hcard4] using hle
  have hcard_union : #((e.erase v₁).biUnion N) = ∑ v ∈ e.erase v₁, #(N v) :=
    Finset.card_biUnion fun u hu v hv huv ↦
      hdisjN u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv
  have hsub_miss : H.vertNeighbors v₁ ⊆ Finset.univ.erase v₁ \ (e.erase v₁).biUnion N := by
    intro x hx; rw [SimplicialComplex.mem_vertNeighbors_iff] at hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ _⟩, fun hxU ↦ ?_⟩
    rcases Finset.mem_biUnion.mp hxU with ⟨v, hv, hxv⟩
    exact hno_pair v₁ hv₁e v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm x hxv hx.2
  have hsubU : (e.erase v₁).biUnion N ⊆ Finset.univ.erase v₁ := fun x hxU ↦ by
    rcases Finset.mem_biUnion.mp hxU with ⟨v, _, hxv⟩
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_filter.mp hxv).2.1 (h ▸ hv₁e), Finset.mem_univ _⟩
  have hd2_le : H.vertUniformDegree 2 v₁ + ∑ v ∈ e.erase v₁, #(N v) ≤ Fintype.card V - 1 := by
    rw [← H.card_vertNeighbors_eq_vertUniformDegree v₁, ← hcard_union]
    have h1 := Finset.card_sdiff_add_card_eq_card hsubU
    have h2 : #(Finset.univ.erase v₁) = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Finset.card_le_card hsub_miss; omega
  have hd_eq : H.vertDegree v₁ =
      H.vertUniformDegree 2 v₁ + H.vertUniformDegree 3 v₁ + H.vertUniformDegree 4 v₁ := by
    rw [H.vertDegree_def, H.vertUniformDegree_def, H.vertUniformDegree_def, H.vertUniformDegree_def,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases Finset.mem_union.mp h1 with h | h <;> have := (Finset.mem_filter.mp h).2.2 <;>
          have := (Finset.mem_filter.mp h2).2.2 <;> omega)]
    congr 1; ext f; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hfH, hv₁f, h2⟩ ↦ by
      have h4 := card_le_four_of_not_embeds_bowtie hfree f hfH
      rcases (by omega : #f = 2 ∨ #f = 3 ∨ #f = 4) with h | h | h
      · exact Or.inl (Or.inl ⟨hfH, hv₁f, h⟩)
      · exact Or.inl (Or.inr ⟨hfH, hv₁f, h⟩)
      · exact Or.inr ⟨hfH, hv₁f, h⟩,
      by rintro ((⟨hfH, hv₁f, h⟩ | ⟨hfH, hv₁f, h⟩) | ⟨hfH, hv₁f, h⟩) <;>
        exact ⟨hfH, hv₁f, by omega⟩⟩
  let F34 := H.faces.filter (fun f ↦ v₁ ∈ f ∧ (#f = 3 ∨ #f = 4))
  have hF34_card : #F34 = H.vertUniformDegree 3 v₁ + H.vertUniformDegree 4 v₁ := by
    rw [H.vertUniformDegree_def, H.vertUniformDegree_def,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext f; simp only [F34, Finset.mem_filter, Finset.mem_union]; tauto
  let F34_in := F34.filter (· ⊆ e)
  let F34_out := F34.filter (fun f ↦ ¬ f ⊆ e)
  have hF34_split : #F34 = #F34_in + #F34_out := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hF34_in_le : #F34_in ≤ 4 := by
    have hinj : #F34_in ≤ #((e.erase v₁).powersetCard 2 ∪ (e.erase v₁).powersetCard 3) := by
      refine Finset.card_le_card_of_injOn (fun f ↦ f.erase v₁) (fun f hf ↦ by
        dsimp only
        rcases Finset.mem_filter.mp hf with ⟨hf34, hfsub⟩
        rcases Finset.mem_filter.mp hf34 with ⟨_, hv₁f, hc⟩
        have hsub := Finset.erase_subset_erase v₁ hfsub
        have hc_er := Finset.card_erase_of_mem hv₁f
        rcases hc with h3 | h4
        · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hsub, by omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hsub, by omega⟩))
        (fun f₁ hf₁ f₂ hf₂ hEq ↦ by
          dsimp only at hEq
          rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.1,
            ← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.1, hEq])
    have hle_sum := Finset.card_union_le ((e.erase v₁).powersetCard 2) ((e.erase v₁).powersetCard 3)
    have hc2 : #((e.erase v₁).powersetCard 2) = 3 := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hv₁e, hcard4]; decide
    have hc3 : #((e.erase v₁).powersetCard 3) = 1 := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hv₁e, hcard4]; decide
    omega
  have hF34_out_sub : ∀ f ∈ F34_out, f.erase v₁ ⊆ N v₁ := by
    intro f hf y hy
    rcases Finset.mem_filter.mp hf with ⟨hf34, hnsub⟩
    rcases Finset.mem_filter.mp hf34 with ⟨hfH, hv₁f, hfc⟩
    have hyne := (Finset.mem_erase.mp hy).1
    have hyf := (Finset.mem_erase.mp hy).2
    obtain ⟨x, hxf, hxe⟩ := Finset.not_subset.mp hnsub
    have hye : y ∉ e := fun hye_in ↦ by
      have hf3H : ({v₁, y, x} : Finset V) ∈ H.faces := H.subset_mem
        (Finset.insert_subset_iff.mpr ⟨hv₁f, Finset.insert_subset_iff.mpr
          ⟨hyf, Finset.singleton_subset_iff.mpr hxf⟩⟩) hfH
      have hv₁x : v₁ ≠ x := fun h ↦ hxe (h ▸ hv₁e)
      have hyx : y ≠ x := fun h ↦ hxe (h ▸ hye_in)
      have hcard3 : #({v₁, y, x} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hyne.symm, hv₁x]), Finset.card_pair hyx]
      have hinter : ({v₁, y, x} : Finset V) ∩ e = {v₁, y} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hze⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hze hxe
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hv₁e⟩
          · exact ⟨Or.inr (Or.inl rfl), hye_in⟩
      exact hno_inter2 {v₁, y, x} hf3H hcard3 (by rw [hinter, Finset.card_pair hyne.symm])
    obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne
      (by rw [Finset.card_erase_of_mem hv₁f]; omega : 2 ≤ #(f.erase v₁)) y
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hye, {v₁, y, z},
      H.subset_mem (Finset.insert_subset_iff.mpr ⟨hv₁f, Finset.insert_subset_iff.mpr
        ⟨hyf, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hz).2⟩⟩) hfH,
      ?_, by simp, by simp⟩
    rw [Finset.card_insert_of_notMem (by simp [hyne.symm, (Finset.mem_erase.mp hz).1.symm]),
      Finset.card_pair (Ne.symm hzy)]
  let G : SimpleGraph {x : V // x ∈ N v₁} :=
    { Adj := fun a b ↦ a ≠ b ∧ ({v₁, a.1, b.1} : Finset V) ∈ H.faces
      symm := ⟨fun a b ⟨hab, h⟩ ↦ ⟨hab.symm, by rwa [Finset.pair_comm a.1 b.1] at h⟩⟩
      loopless := ⟨fun a h ↦ h.1 rfl⟩ }
  have hp4G : IsP4Free G := by
    rintro a b c d hnodup ⟨hab, hbc, hcd⟩
    have hnot : ∀ x : {u : V // u ∈ N v₁}, x.1 ≠ v₁ := fun x h ↦ by
      have hxe : x.1 ∉ e := (Finset.mem_filter.mp x.2).2.1
      rw [h] at hxe; exact hxe hv₁e
    have hval : ∀ {x y : {u : V // u ∈ N v₁}}, x ≠ y → x.1 ≠ y.1 := fun h1 h2 ↦ h1 (Subtype.ext h2)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true] at hnodup
    refine linkGraph_isP4Free hfree v₁ ⟨a.1, hnot a⟩ ⟨b.1, hnot b⟩ ⟨c.1, hnot c⟩ ⟨d.1, hnot d⟩ ?_
      ⟨SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hval hab.1 (Subtype.mk.inj h), hab.2⟩,
       SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hval hbc.1 (Subtype.mk.inj h), hbc.2⟩,
       SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hval hcd.1 (Subtype.mk.inj h), hcd.2⟩⟩
    simp [hval hnodup.1.1, hval hnodup.1.2.1, hval hnodup.1.2.2,
      hval hnodup.2.1.1, hval hnodup.2.1.2, hval hnodup.2.2]
  let _instG : DecidableRel G.Adj := fun _ _ ↦ instDecidableAnd
  have hGbound := three_mul_edge_add_triangle_le_four_mul_card hp4G
  have hcard_sub : Fintype.card {x : V // x ∈ N v₁} = #(N v₁) := Fintype.card_coe (N v₁)
  have hF34_out_le : #F34_out ≤ #G.edgeFinset + #(triangleFinset G) := by
    let F3_out := F34_out.filter (fun f ↦ #f = 3)
    let F4_out := F34_out.filter (fun f ↦ #f = 4)
    have hsplit : #F34_out = #F3_out + #F4_out := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
      congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hf ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.elim
        (fun h ↦ Or.inl ⟨hf, h⟩) (fun h ↦ Or.inr ⟨hf, h⟩), fun h ↦ h.elim (·.1) (·.1)⟩
    have hmap : ∀ (t : Finset V), t ⊆ N v₁ →
        ((t.subtype (· ∈ N v₁)).map (Function.Embedding.subtype _)) = t := fun t ht ↦ by
      ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Subtype.exists]
      exact ⟨fun ⟨y, _, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, ht hx, hx, rfl⟩⟩
    have hinjOn : ∀ {S : Finset (Finset V)}, S ⊆ F34_out →
        Set.InjOn (fun f : Finset V ↦ (f.erase v₁).subtype (· ∈ N v₁)) (S : Set (Finset V)) := by
      intro S hS f₁ hf₁ f₂ hf₂ hEq
      have hv₁1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS hf₁)).1).2.1
      have hv₁2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS hf₂)).1).2.1
      have herEq := congrArg (Finset.map (Function.Embedding.subtype _)) hEq
      rw [hmap _ (hF34_out_sub f₁ (hS hf₁)), hmap _ (hF34_out_sub f₂ (hS hf₂))] at herEq
      rw [← Finset.insert_erase hv₁1, ← Finset.insert_erase hv₁2, herEq]
    have hF3_le : #F3_out ≤ #G.edgeFinset := by
      have himg_le : #(G.edgeFinset.image Sym2.toFinset) ≤ #G.edgeFinset := Finset.card_image_le
      refine le_trans (Finset.card_le_card_of_injOn
        (fun f : Finset V ↦ (f.erase v₁).subtype (· ∈ N v₁)) (fun f hf ↦ by
          have hfout := (Finset.mem_filter.mp hf).1
          have hv₁f := (Finset.mem_filter.mp (Finset.mem_filter.mp hfout).1).2.1
          have hfH := (Finset.mem_filter.mp (Finset.mem_filter.mp hfout).1).1
          have hcardT : #((f.erase v₁).subtype (· ∈ N v₁)) = 2 := by
            rw [← Finset.card_map (Function.Embedding.subtype _), hmap _ (hF34_out_sub f hfout),
              Finset.card_erase_of_mem hv₁f, (Finset.mem_filter.mp hf).2]
          rcases Finset.card_eq_two.mp hcardT with ⟨a, b, hab, hTab⟩
          have haer := (Finset.mem_subtype.mp (hTab ▸ Finset.mem_insert_self a {b}))
          have hber := (Finset.mem_subtype.mp
            (hTab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
          refine Finset.mem_image.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr ⟨hab,
            H.subset_mem (Finset.insert_subset_iff.mpr ⟨hv₁f, Finset.insert_subset_iff.mpr
              ⟨(Finset.mem_erase.mp haer).2,
                Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hber).2⟩⟩) hfH⟩, ?_⟩
          dsimp only; rw [hTab]; ext x; simp [Sym2.toFinset])
        (hinjOn (Finset.filter_subset _ _))) himg_le
    have hF4_le : #F4_out ≤ #(triangleFinset G) := Finset.card_le_card_of_injOn
      (fun f : Finset V ↦ (f.erase v₁).subtype (· ∈ N v₁)) (fun f hf ↦ by
        have hfout := (Finset.mem_filter.mp hf).1
        have hv₁f := (Finset.mem_filter.mp (Finset.mem_filter.mp hfout).1).2.1
        have hfH := (Finset.mem_filter.mp (Finset.mem_filter.mp hfout).1).1
        rw [Finset.mem_coe, mem_triangleFinset_iff]
        exact ⟨by rw [← Finset.card_map (Function.Embedding.subtype _),
            hmap _ (hF34_out_sub f hfout), Finset.card_erase_of_mem hv₁f,
            (Finset.mem_filter.mp hf).2],
          fun x hx y hy hxy ↦ ⟨hxy, H.subset_mem (Finset.insert_subset_iff.mpr ⟨hv₁f,
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_subtype.mp hx)).2,
              Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp (Finset.mem_subtype.mp hy)).2⟩⟩)
            hfH⟩⟩)
      (hinjOn (Finset.filter_subset _ _))
    omega
  have hup_nat : 3 * (H.vertUniformDegree 3 v₁ + H.vertUniformDegree 4 v₁) ≤ 12 + 4 * #(N v₁) := by
    omega
  have hdeg_v1 := hdeg v₁
  have hd_eqR : (H.vertDegree v₁ : ℝ) =
      (H.vertUniformDegree 2 v₁ : ℝ) +
      ((H.vertUniformDegree 3 v₁ + H.vertUniformDegree 4 v₁ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : H.vertDegree v₁ =
      H.vertUniformDegree 2 v₁ + (H.vertUniformDegree 3 v₁ + H.vertUniformDegree 4 v₁))
  have hd2_leR : (H.vertUniformDegree 2 v₁ : ℝ) + 3 * (#(N v₁) : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hR : (H.vertUniformDegree 2 v₁ : ℝ) + 3 * (#(N v₁) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : H.vertUniformDegree 2 v₁ + 3 * #(N v₁) + 1 ≤ Fintype.card V)
    linarith
  have hupR : 3 * ((H.vertUniformDegree 3 v₁ + H.vertUniformDegree 4 v₁ : ℕ) : ℝ) ≤
      12 + 4 * (#(N v₁) : ℝ) := by exact_mod_cast hup_nat
  have hnR : (31 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

end Claim22

/-! ### Parameter `ρ` and Link Inequalities -/

section RhoAnalysis

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Number of isolated `2`-edges in the link `L_v`. -/
def phi (H : SimplicialComplex V) (v : V) : ℕ :=
  #(isoEdgeFinset (H.linkGraph v))

/-- Link parameter `ρ(v) = d^{(3)}(v) + φ(v) - 2`. -/
def rho (H : SimplicialComplex V) (v : V) : ℤ :=
  ((H.link v).layerCount 2 : ℤ) + (phi H v : ℤ) - 2

lemma rho_def (H : SimplicialComplex V) (v : V) :
    rho H v = ((H.link v).layerCount 2 : ℤ) + (phi H v : ℤ) - 2 := rfl

/-- `w` is a tip of a star in `L_v`: there exist distinct `w, x, y` in `V \ {v}` with `wx, xy`
in `E(L_v)`. -/
def IsStarTip (H : SimplicialComplex V) (w v : V) : Prop :=
  ∃ (hw : w ≠ v) (x y : {u : V // u ≠ v}),
    ⟨w, hw⟩ ≠ y ∧ (H.linkGraph v).Adj ⟨w, hw⟩ x ∧ (H.linkGraph v).Adj x y

/-- `v` belongs to `V₁`: the `2`-edges of `L_v` form a matching (maximum degree `≤ 1`). -/
def IsV1Vert (H : SimplicialComplex V) (v : V) : Prop :=
  ∀ a b c : {w : V // w ≠ v}, (H.linkGraph v).Adj a b → (H.linkGraph v).Adj b c → a = c

omit [Fintype V] in
lemma isV1Vert_def (H : SimplicialComplex V) (v : V) :
    IsV1Vert H v ↔
      ∀ a b c : {w : V // w ≠ v}, (H.linkGraph v).Adj a b → (H.linkGraph v).Adj b c → a = c :=
  Iff.rfl

omit [Fintype V] in
lemma isV1Vert_iff_not_isStarTip (H : SimplicialComplex V) (v : V) :
    IsV1Vert H v ↔ ∀ w : V, ¬ IsStarTip H w v := by
  constructor
  · intro hv w ⟨hw, x, y, hne, h1, h2⟩; exact hne (hv ⟨w, hw⟩ x y h1 h2)
  · intro h a b c h1 h2; by_contra hne; exact h a.1 ⟨a.2, b, c, hne, h1, h2⟩

lemma mem_isoEdgeFinset_linkGraph_iff (H : SimplicialComplex V) (v : V)
    (w x : {u : V // u ≠ v}) :
    s(w, x) ∈ isoEdgeFinset (H.linkGraph v) ↔ H.IsIsolatedTwoEdge v w x := by
  rw [mem_isoEdgeFinset_iff, H.isIsolatedTwoEdge_iff_linkGraph]
  have hdeg1 : ∀ a b : {u : V // u ≠ v}, (H.linkGraph v).Adj a b →
      ((H.linkGraph v).degree a = 1 ↔ ∀ z, (H.linkGraph v).Adj a z → z = b) := fun a b hab ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hb := ((H.linkGraph v).mem_neighborFinset a b).mpr hab
    constructor
    · intro hcard z haz
      rcases Finset.card_eq_one.mp hcard with ⟨c, hc⟩
      exact (Finset.mem_singleton.mp (hc ▸ ((H.linkGraph v).mem_neighborFinset a z).mpr haz)).trans
        (Finset.mem_singleton.mp (hc ▸ hb)).symm
    · intro hall
      rw [Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hb, fun z hz ↦ hall z (((H.linkGraph v).mem_neighborFinset a z).mp hz)⟩,
        Finset.card_singleton]
  exact ⟨fun ⟨hadj, hdw, hdx⟩ ↦ ⟨hadj, (hdeg1 w x hadj).mp hdw, (hdeg1 x w hadj.symm).mp hdx⟩,
    fun ⟨hadj, hdw, hdx⟩ ↦ ⟨hadj, (hdeg1 w x hadj).mpr hdw, (hdeg1 x w hadj.symm).mpr hdx⟩⟩

lemma phi_eq_zero_iff (H : SimplicialComplex V) (v : V) :
    phi H v = 0 ↔ ∀ w x : {u : V // u ≠ v}, ¬ H.IsIsolatedTwoEdge v w x := by
  rw [phi, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h w x hiso ↦ h s(w, x) ((mem_isoEdgeFinset_linkGraph_iff H v w x).mpr hiso),
    fun h e he ↦ by induction e using Sym2.ind with | _ w x =>
      exact h w x ((mem_isoEdgeFinset_linkGraph_iff H v w x).mp he)⟩

lemma rho_eq_linkGraph (H : SimplicialComplex V) (v : V) :
    rho H v = (#(H.linkGraph v).edgeFinset : ℤ) + (#(isoEdgeFinset (H.linkGraph v)) : ℤ) - 2 := by
  rw [rho, phi, H.layerCount_link_two_eq, H.card_linkGraph_edgeFinset]

lemma vertUniformDegree_three_sub_two_le_rho (H : SimplicialComplex V) (v : V) :
    (H.vertUniformDegree 3 v : ℤ) - 2 ≤ rho H v := by
  rw [rho, H.layerCount_link_two_eq]; omega

lemma phi_eq_vertUniformDegree_of_isV1Vert {H : SimplicialComplex V} {v : V} (hv : IsV1Vert H v) :
    phi H v = H.vertUniformDegree 3 v := by
  rw [phi, ← H.card_linkGraph_edgeFinset]; congr 1
  refine Finset.filter_eq_self.mpr fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeFinset] at he
  intro z hz
  have h1 : ∀ x y : {w : V // w ≠ v}, (H.linkGraph v).Adj x y → (H.linkGraph v).degree x = 1 := by
    intro x y hxy
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨((H.linkGraph v).mem_neighborFinset x y).mpr hxy, fun c hc ↦
        hv c x y (((H.linkGraph v).mem_neighborFinset x c).mp hc).symm hxy⟩,
      Finset.card_singleton]
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact h1 z b he
  · exact h1 z a he.symm

lemma rho_of_isV1Vert {H : SimplicialComplex V} {v : V} (hv : IsV1Vert H v) :
    rho H v = 2 * (H.vertUniformDegree 3 v : ℤ) - 2 := by
  rw [rho, H.layerCount_link_two_eq, phi_eq_vertUniformDegree_of_isV1Vert hv]; omega

private lemma vertUniformDegree_two_le_card_sub_one (H : SimplicialComplex V) (v : V) :
    H.vertUniformDegree 2 v ≤ Fintype.card V - 1 := by
  have := Finset.card_le_card (show H.vertNeighbors v ⊆ Finset.univ.erase v from fun z hz ↦
    Finset.mem_erase.mpr ⟨(SimplicialComplex.mem_vertNeighbors_iff.mp hz).1, Finset.mem_univ _⟩)
  rwa [H.card_vertNeighbors_eq_vertUniformDegree, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at this

lemma degree_real_of_le_three {H : SimplicialComplex V}
    (hfree : ¬ bowtieComplex.Embeds H) (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V) (v : V) :
    (H.vertUniformDegree 2 v : ℝ) + (H.vertUniformDegree 3 v : ℝ) >
      (9 / 8 : ℝ) * ((Fintype.card V : ℝ) - 1) + (5 / 16 : ℝ) := by
  have heq := H.vertDegree_eq_add_of_forall_card_le_three v
    (card_le_three_of_not_embeds_bowtie hfree hdeg hn)
  have hd := hdeg v
  have : (H.vertDegree v : ℝ) = (H.vertUniformDegree 2 v : ℝ) + (H.vertUniformDegree 3 v : ℝ) := by
    exact_mod_cast heq
  linarith

/-- If `wx` is an isolated `2`-edge in `L_v`, then `d^{(2)}(w) ≤ n - 1 - ρ(v)`
and `ρ(w) > (n - 1)/8 - 27/16 + ρ(v)`. -/
theorem claim_rhoup {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V)
    {v : V} {w x : {u : V // u ≠ v}} (hiso : H.IsIsolatedTwoEdge v w x) :
    (H.vertUniformDegree 2 w.1 : ℤ) ≤ (Fintype.card V : ℤ) - 1 - rho H v ∧
    (rho H w.1 : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 - 27 / 16 + (rho H v : ℝ) := by
  let G := H.linkGraph v
  have hisoG := H.isIsolatedTwoEdge_iff_linkGraph.mp hiso
  have hwx_ne : w ≠ x := G.ne_of_adj hisoG.1
  have hsub_miss : (activeVerts G \ {w, x}).image Subtype.val ⊆
      Finset.univ.erase w.1 \ H.vertNeighbors w.1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rcases Finset.mem_sdiff.mp hu with ⟨huact, hunot⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
    rw [mem_activeVerts_iff, ← G.card_neighborFinset_eq_degree] at huact
    obtain ⟨b, hb⟩ := Finset.card_pos.mp huact
    have hub : G.Adj u b := (G.mem_neighborFinset u b).mp hb
    have hbw : b ≠ w := fun h ↦ hunot.2 (hisoG.2.1 u (h ▸ hub.symm))
    have hbx : b ≠ x := fun h ↦ hunot.1 (hisoG.2.2 u (h ▸ hub.symm))
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hunot.1 (Subtype.ext h),
      Finset.mem_univ _⟩, fun hnw ↦ ?_⟩
    rw [SimplicialComplex.mem_vertNeighbors_iff] at hnw
    have hne : ∀ {p q : {u : V // u ≠ v}}, p ≠ q → p.1 ≠ q.1 := fun h1 h2 ↦ h1 (Subtype.ext h2)
    have hnodup : [v, x.1, w.1, u.1, b.1].Nodup := by
      simp [x.2.symm, w.2.symm, u.2.symm, b.2.symm, hne hwx_ne.symm, hne (Ne.symm hunot.2),
        hne hbx.symm, hne (Ne.symm hunot.1), hne hbw.symm, hne hub.ne]
    exact hfree (embeds_bowtieComplex_of_mem hnodup hnw.2
      (H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hisoG.1).2)
      (H.linkGraph_adj.mp hub).2)
  have hact_mem : ∀ z, G.Adj w z → w ∈ activeVerts G := fun z hz ↦ by
    rw [mem_activeVerts_iff, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset w z).mpr hz⟩
  have hcard_sdiff_act : #(activeVerts G \ {w, x}) + 2 = #(activeVerts G) := by
    have hx_act : x ∈ activeVerts G := by
      rw [mem_activeVerts_iff, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset x w).mpr hisoG.1.symm⟩
    have := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset_iff.mpr
      ⟨hact_mem x hisoG.1, Finset.singleton_subset_iff.mpr hx_act⟩)
    rwa [Finset.card_pair hwx_ne] at this
  have hcard_miss : #(activeVerts G \ {w, x}) ≤
      Fintype.card V - 1 - H.vertUniformDegree 2 w.1 := by
    have hinj := Finset.card_image_of_injective (activeVerts G \ {w, x}) Subtype.val_injective
    have hle := Finset.card_le_card hsub_miss
    have hcard_sdiffN := Finset.card_sdiff_add_card_eq_card (show H.vertNeighbors w.1 ⊆
      Finset.univ.erase w.1 from fun y hy ↦
        Finset.mem_erase.mpr ⟨(SimplicialComplex.mem_vertNeighbors_iff.mp hy).1, Finset.mem_univ _⟩)
    rw [H.card_vertNeighbors_eq_vertUniformDegree w.1,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_sdiffN
    omega
  have hp4_bound := card_edgeFinset_add_card_isoEdgeFinset_le (linkGraph_isP4Free hfree v)
  have hrho_eq := rho_eq_linkGraph H v
  dsimp only [G] at hcard_sdiff_act hcard_miss
  have hd2_int : (H.vertUniformDegree 2 w.1 : ℤ) ≤ (Fintype.card V : ℤ) - 1 - rho H v := by
    have := vertUniformDegree_two_le_card_sub_one H w.1; omega
  have hdegR := degree_real_of_le_three hfree hdeg hn w.1
  have hd2R : (H.vertUniformDegree 2 w.1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 - (rho H v : ℝ) := by
    exact_mod_cast hd2_int
  have hrho_w : (H.vertUniformDegree 3 w.1 : ℝ) - 2 ≤ (rho H w.1 : ℝ) := by
    exact_mod_cast vertUniformDegree_three_sub_two_le_rho H w.1
  exact ⟨hd2_int, by linarith⟩

/-- If `w ← v` (`w` is a tip of a star in `L_v`), then `d^{(2)}(v) ≤ n - ρ(w)`
and `ρ(v) > (n - 1)/8 - 43/16 + ρ(w)`. -/
theorem claim_rhodown {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V)
    {w v : V} (htip : IsStarTip H w v) :
    (H.vertUniformDegree 2 v : ℤ) ≤ (Fintype.card V : ℤ) - rho H w ∧
    (rho H v : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 - 43 / 16 + (rho H w : ℝ) := by
  rcases htip with ⟨hw, x, y, hwy, hwx, hxy⟩
  have hw_x : ⟨w, hw⟩ ≠ x := (H.linkGraph v).ne_of_adj hwx
  have hx_y : x ≠ y := (H.linkGraph v).ne_of_adj hxy
  have hvwx : ({v, w, x.1} : Finset V) ∈ H.faces := (H.linkGraph_adj.mp hwx).2
  have hvxy : ({v, x.1, y.1} : Finset V) ∈ H.faces := (H.linkGraph_adj.mp hxy).2
  let v' : {u : V // u ≠ w} := ⟨v, hw.symm⟩
  let x' : {u : V // u ≠ w} := ⟨x.1, fun h ↦ hw_x (Subtype.ext h.symm)⟩
  let y' : {u : V // u ≠ w} := ⟨y.1, fun h ↦ hwy (Subtype.ext h.symm)⟩
  have hvx' : v' ≠ x' := fun h ↦ x.2 (Subtype.mk.inj h).symm
  have hvy' : v' ≠ y' := fun h ↦ y.2 (Subtype.mk.inj h).symm
  have hxy' : x' ≠ y' := fun h ↦ hx_y (Subtype.ext (Subtype.mk.inj h))
  let Gw := H.linkGraph w
  have hadj_vx : Gw.Adj v' x' := by
    rw [SimplicialComplex.linkGraph_adj]
    exact ⟨hvx', H.subset_mem (by dsimp only [v', x']; simp [Finset.insert_subset_iff]) hvwx⟩
  have hfinish : (H.vertUniformDegree 2 v : ℤ) ≤ (Fintype.card V : ℤ) - rho H w →
      (H.vertUniformDegree 2 v : ℤ) ≤ (Fintype.card V : ℤ) - rho H w ∧
      (rho H v : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 - 43 / 16 + (rho H w : ℝ) := fun hd2 ↦ by
    have hd2R : (H.vertUniformDegree 2 v : ℝ) ≤ (Fintype.card V : ℝ) - (rho H w : ℝ) := by
      exact_mod_cast hd2
    have hdegR := degree_real_of_le_three hfree hdeg hn v
    have hrho_v : (H.vertUniformDegree 3 v : ℝ) - 2 ≤ (rho H v : ℝ) := by
      exact_mod_cast vertUniformDegree_three_sub_two_le_rho H v
    exact ⟨hd2, by linarith⟩
  by_cases hiso : H.IsIsolatedTwoEdge w v' x'
  · have hup := (claim_rhoup hfree hdeg hn hiso).1
    dsimp only [v'] at hup
    exact hfinish (by omega)
  · have hno_ext : ∀ a : {u : V // u ≠ w}, a ∉ ({v', x', y'} : Finset _) →
        ¬ Gw.Adj v' a ∧ ¬ Gw.Adj x' a := fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      have ha_v : a.1 ≠ v := fun h ↦ ha.1 (Subtype.ext h)
      have ha_x : a.1 ≠ x.1 := fun h ↦ ha.2.1 (Subtype.ext h)
      have ha_y : a.1 ≠ y.1 := fun h ↦ ha.2.2 (Subtype.ext h)
      have hne : ∀ {p q : {u : V // u ≠ v}}, p ≠ q → p.1 ≠ q.1 := fun h1 h2 ↦ h1 (Subtype.ext h2)
      refine ⟨fun hva ↦ hfree (embeds_bowtieComplex_of_mem (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨y.2.symm, x.2.symm, hw.symm, ha_v.symm⟩,
          ⟨hne hx_y.symm, hne hwy.symm, ha_y.symm⟩, ⟨hne hw_x.symm, ha_x.symm⟩, a.2.symm⟩)
        (H.subset_mem (by simp [Finset.insert_subset_iff]) hvwx)
        (H.subset_mem (by simp [Finset.insert_subset_iff]) hvxy)
        (H.subset_mem (by dsimp only [v']; simp [Finset.insert_subset_iff])
          (H.linkGraph_adj.mp hva).2)), fun hxa ↦ hfree (embeds_bowtieComplex_of_mem (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ha_x.symm, hne hw_x.symm, x.2, hne hx_y⟩, ⟨a.2, ha_v, ha_y⟩,
          ⟨hw, hne hwy⟩, y.2.symm⟩)
        (H.subset_mem (by simp [Finset.insert_subset_iff]) hvwx)
        (H.subset_mem (by dsimp only [x']; simp [Finset.insert_subset_iff])
          (H.linkGraph_adj.mp hxa).2)
        (H.subset_mem (by simp [Finset.insert_subset_iff]) hvxy))⟩
    have hy_conn : Gw.Adj v' y' ∨ Gw.Adj x' y' := by
      rw [H.isIsolatedTwoEdge_iff_linkGraph] at hiso
      by_contra hnone; push Not at hnone; apply hiso
      refine ⟨hadj_vx, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · by_contra hzx
        have hzy : z ≠ y' := fun h ↦ hnone.1 (h ▸ hz)
        exact (hno_ext z (by simp [(Gw.ne_of_adj hz).symm, hzx, hzy])).1 hz
      · by_contra hzv
        have hzy : z ≠ y' := fun h ↦ hnone.2 (h ▸ hz)
        exact (hno_ext z (by simp [hzv, (Gw.ne_of_adj hz).symm, hzy])).2 hz
    have hsub_miss : (activeVerts Gw \ {v', x', y'}).image Subtype.val ⊆
        Finset.univ.erase v \ H.vertNeighbors v := by
      intro a ha_img
      rcases Finset.mem_image.mp ha_img with ⟨a, ha_diff, rfl⟩
      rcases Finset.mem_sdiff.mp ha_diff with ⟨ha_act, ha_not⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
      rw [mem_activeVerts_iff, ← Gw.card_neighborFinset_eq_degree] at ha_act
      obtain ⟨b, hb⟩ := Finset.card_pos.mp ha_act
      have hab : Gw.Adj a b := (Gw.mem_neighborFinset a b).mp hb
      have hb_not : b ∉ ({v', x', y'} : Finset _) := by
        intro hb_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
        rcases hb_in with rfl | rfl | rfl
        · exact (hno_ext a (by simp [ha_not])).1 hab.symm
        · exact (hno_ext a (by simp [ha_not])).2 hab.symm
        · rcases hy_conn with hvy_adj | hxy_adj
          · exact linkGraph_isP4Free hfree w a y' v' x'
              (by simp [ha_not.1, ha_not.2.1, ha_not.2.2, hvy'.symm, hvx', hxy'.symm])
              ⟨hab, hvy_adj.symm, hadj_vx⟩
          · exact linkGraph_isP4Free hfree w a y' x' v'
              (by simp [ha_not.1, ha_not.2.1, ha_not.2.2, hxy'.symm, hvx'.symm, hvy'.symm])
              ⟨hab, hxy_adj.symm, hadj_vx.symm⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ ha_not.1 (Subtype.ext h),
        Finset.mem_univ _⟩, fun hnv ↦ ?_⟩
      rw [SimplicialComplex.mem_vertNeighbors_iff] at hnv
      have hnodup : [w, b.1, a.1, v, x.1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨b.2.symm, a.2.symm, hw, fun h ↦ hw_x (Subtype.ext h)⟩,
          ⟨fun h ↦ hab.ne (Subtype.ext h.symm), fun h ↦ hb_not.1 (Subtype.ext h),
            fun h ↦ hb_not.2.1 (Subtype.ext h)⟩,
          ⟨fun h ↦ ha_not.1 (Subtype.ext h), fun h ↦ ha_not.2.1 (Subtype.ext h)⟩, x.2.symm⟩
      exact hfree (embeds_bowtieComplex_of_mem hnodup (Finset.pair_comm v a.1 ▸ hnv.2)
        (H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hab).2)
        (H.subset_mem (by simp [Finset.insert_subset_iff]) hvwx))
    have hcard_miss : #(activeVerts (H.linkGraph w)) ≤
        3 + (Fintype.card V - 1 - H.vertUniformDegree 2 v) := by
      have hinj := Finset.card_image_of_injective
        (activeVerts Gw \ {v', x', y'}) Subtype.val_injective
      have hle := Finset.card_le_card hsub_miss
      have hcard_sdiffN := Finset.card_sdiff_add_card_eq_card (show H.vertNeighbors v ⊆
        Finset.univ.erase v from fun z hz ↦ Finset.mem_erase.mpr
          ⟨(SimplicialComplex.mem_vertNeighbors_iff.mp hz).1, Finset.mem_univ _⟩)
      rw [H.card_vertNeighbors_eq_vertUniformDegree v,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_sdiffN
      have hle_u := (Finset.card_le_card (show activeVerts Gw ⊆
        (activeVerts Gw \ {v', x', y'}) ∪ {v', x', y'} from fun z hz ↦ by
          by_cases hm : z ∈ ({v', x', y'} : Finset _) <;> simp [hz])).trans
        (Finset.card_union_le _ _)
      have hle3 : #({v', x', y'} : Finset {u : V // u ≠ w}) ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      dsimp only [Gw] at hle_u hinj hle
      omega
    have hp4_bound := card_edgeFinset_add_card_isoEdgeFinset_le (linkGraph_isP4Free hfree w)
    have hrho_eq := rho_eq_linkGraph H w
    have hd2_le := vertUniformDegree_two_le_card_sub_one H v
    exact hfinish (by omega)

/-- A vertex minimizing `ρ(v)` lies in `V₁` and satisfies
`d^{(3)}(v) > (n - 1)/8 + 5/16` (and `ρ(v) > (n - 1)/4 - 11/8`). -/
theorem cor_min_rho {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V)
    {v : V} (hmin : ∀ w : V, rho H v ≤ rho H w) :
    IsV1Vert H v ∧
    (H.vertUniformDegree 3 v : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 + 5 / 16 ∧
    (rho H v : ℝ) > ((Fintype.card V : ℝ) - 1) / 4 - 11 / 8 := by
  have hv1 : IsV1Vert H v := (isV1Vert_iff_not_isStarTip H v).mpr fun w htip ↦ by
    have hdown := (claim_rhodown hfree hdeg hn htip).2
    have hwle : (rho H v : ℝ) ≤ (rho H w : ℝ) := by exact_mod_cast hmin w
    have hnR : (31 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hd3 : (H.vertUniformDegree 3 v : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 + 5 / 16 := by
    have hdegR := degree_real_of_le_three hfree hdeg hn v
    have hd2R : (H.vertUniformDegree 2 v : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have h1 : (H.vertUniformDegree 2 v : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
        exact_mod_cast vertUniformDegree_two_le_card_sub_one H v
      have hne : 1 ≤ Fintype.card V := by omega
      rwa [Nat.cast_sub hne, Nat.cast_one] at h1
    linarith
  have hrhoR : (rho H v : ℝ) = 2 * (H.vertUniformDegree 3 v : ℝ) - 2 := by
    exact_mod_cast rho_of_isV1Vert hv1
  exact ⟨hv1, hd3, by linarith⟩

/-- A vertex maximizing `ρ(v)` has `φ(v) = 0` (no isolated `2`-edges in `L_v`). -/
theorem cor_max_rho {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V)
    {v : V} (hmax : ∀ w : V, rho H w ≤ rho H v) : phi H v = 0 := by
  rw [phi_eq_zero_iff]
  intro w x hiso
  have hup := (claim_rhoup hfree hdeg hn hiso).2
  have hwle : (rho H w.1 : ℝ) ≤ (rho H v : ℝ) := by exact_mod_cast hmax w.1
  have hnR : (31 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

/-- For every vertex `v`, the `2`-uniform link graph `L_v` is `K₃`-free. -/
theorem linkGraph_isK3Free {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V) (v : V) :
    IsK3Free (H.linkGraph v) := by
  rintro w x y ⟨hwx, hxy, hyw⟩
  have hwx_ne := (H.linkGraph v).ne_of_adj hwx
  have hxy_ne := (H.linkGraph v).ne_of_adj hxy
  have hyw_ne := (H.linkGraph v).ne_of_adj hyw
  have hvwx : ({v, w.1, x.1} : Finset V) ∈ H.faces := (H.linkGraph_adj.mp hwx).2
  have hvxy : ({v, x.1, y.1} : Finset V) ∈ H.faces := (H.linkGraph_adj.mp hxy).2
  have hvyw : ({v, y.1, w.1} : Finset V) ∈ H.faces := (H.linkGraph_adj.mp hyw).2
  have htip : ∀ {a b c : {u : V // u ≠ v}}, a ≠ b → b ≠ c → c ≠ a →
      ({v, a.1, b.1} : Finset V) ∈ H.faces → ({v, c.1, a.1} : Finset V) ∈ H.faces →
      IsStarTip H b.1 a.1 := by
    intro a b c hab hbc hca hvab hvca
    refine ⟨fun h ↦ hab (Subtype.ext h.symm), ⟨v, a.2.symm⟩, ⟨c.1, fun h ↦ hca (Subtype.ext h)⟩,
      fun h ↦ hbc (Subtype.ext (Subtype.mk.inj h)), ?_, ?_⟩
    · rw [SimplicialComplex.linkGraph_adj]
      exact ⟨fun h ↦ b.2 (Subtype.mk.inj h), H.subset_mem (by simp [Finset.insert_subset_iff]) hvab⟩
    · rw [SimplicialComplex.linkGraph_adj]
      exact ⟨fun h ↦ c.2 (Subtype.mk.inj h).symm,
        H.subset_mem (by simp [Finset.insert_subset_iff]) hvca⟩
  have hvwx' : ({v, x.1, w.1} : Finset V) ∈ H.faces := by
    simpa [Finset.pair_comm] using H.subset_mem (by simp [Finset.insert_subset_iff]) hvwx
  have hvxy' : ({v, y.1, x.1} : Finset V) ∈ H.faces := by
    simpa [Finset.pair_comm] using H.subset_mem (by simp [Finset.insert_subset_iff]) hvxy
  have h1 := (claim_rhodown hfree hdeg hn (htip hwx_ne hxy_ne hyw_ne hvwx hvyw)).2
  have h2 := (claim_rhodown hfree hdeg hn (htip hwx_ne.symm hyw_ne.symm hxy_ne.symm hvwx' hvxy')).2
  have hnR : (31 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

lemma vertUniformDegree_three_gt_of_isStarTip {H : SimplicialComplex V}
    (hfree : ¬ bowtieComplex.Embeds H) (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V)
    {w v : V} (htip : IsStarTip H w v) :
    (H.vertUniformDegree 3 v : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 - 11 / 16 + (rho H w : ℝ) := by
  have : (H.vertUniformDegree 2 v : ℝ) ≤ (Fintype.card V : ℝ) - (rho H w : ℝ) := by
    exact_mod_cast (claim_rhodown hfree hdeg hn htip).1
  linarith [degree_real_of_le_three hfree hdeg hn v]

lemma vertUniformDegree_three_gt_of_isIsolatedTwoEdge {H : SimplicialComplex V}
    (hfree : ¬ bowtieComplex.Embeds H) (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V)
    {v : V} {w x : {u : V // u ≠ v}} (hiso : H.IsIsolatedTwoEdge v w x) :
    (H.vertUniformDegree 3 w.1 : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 + 5 / 16 + (rho H v : ℝ) := by
  have : (H.vertUniformDegree 2 w.1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 - (rho H v : ℝ) := by
    exact_mod_cast (claim_rhoup hfree hdeg hn hiso).1
  linarith [degree_real_of_le_three hfree hdeg hn w.1]

end RhoAnalysis

/-! ### `V₁`-Symmetrization Setup -/

section V1SymmSetup

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The set `V₁` of vertices whose `2`-uniform link edges form a matching. -/
noncomputable def V1Set (H : SimplicialComplex V) : Finset V := by
  classical exact Finset.univ.filter (fun v ↦ IsV1Vert H v)

lemma mem_V1Set_iff {H : SimplicialComplex V} {v : V} : v ∈ V1Set H ↔ IsV1Vert H v := by
  unfold V1Set; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- No `3`-edge contains two distinct vertices of `V₁`. -/
theorem no_three_edge_two_in_V1 {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V) {e : Finset V} (he : e ∈ H.faces)
    (hcard : #e = 3) : #(e ∩ V1Set H) ≤ 1 := by
  by_contra hlt
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp (by omega : 2 ≤ #(e ∩ V1Set H))
  rcases Finset.mem_inter.mp hv with ⟨hve, hv1⟩
  rcases Finset.mem_inter.mp hw with ⟨hwe, hw1⟩
  simp only [mem_V1Set_iff] at hv1 hw1
  have hes : #(e \ {v, w}) = 1 := by
    have := Finset.card_sdiff_add_card_eq_card
      (Finset.insert_subset_iff.mpr ⟨hve, Finset.singleton_subset_iff.mpr hwe⟩)
    rw [Finset.card_pair hvw, hcard] at this; omega
  rcases Finset.card_eq_one.mp hes with ⟨x, hx⟩
  have hxs := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
  have hxvw : x ≠ v ∧ x ≠ w := by simpa [not_or] using hxs.2
  have hiso : ∀ {a b : V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b),
      IsV1Vert H a → H.IsIsolatedTwoEdge a ⟨b, hab.symm⟩ ⟨x, hxa⟩ := by
    intro a b ha hb hab hxa hxb ha1
    rw [H.isIsolatedTwoEdge_iff_linkGraph]
    have hadj : (H.linkGraph a).Adj ⟨b, hab.symm⟩ ⟨x, hxa⟩ :=
      SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hxb.symm (Subtype.mk.inj h),
        H.subset_mem (by simp [Finset.insert_subset_iff, ha, hb, hxs.1]) he⟩
    exact ⟨hadj, fun z hz ↦ Subtype.ext (congrArg Subtype.val (ha1 z _ _ hz.symm hadj)),
      fun z hz ↦ Subtype.ext (congrArg Subtype.val (ha1 z _ _ hz.symm hadj.symm))⟩
  have h1 := (claim_rhoup hfree hdeg hn (hiso hve hwe hvw hxvw.1 hxvw.2 hv1)).2
  have h2 := (claim_rhoup hfree hdeg hn (hiso hwe hve hvw.symm hxvw.2 hxvw.1 hw1)).2
  have hnR : (31 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

/-- Number of faces of `H` whose intersection with `S` is `{v}`. -/
def extCount (H : SimplicialComplex V) (S : Finset V) (v : V) : ℕ :=
  #(H.faces.filter (fun e ↦ v ∈ e ∧ ∀ y ∈ e, y ∈ S → y = v))

lemma extCount_def (H : SimplicialComplex V) (S : Finset V) (v : V) :
    extCount H S v = #(H.faces.filter (fun e ↦ v ∈ e ∧ ∀ y ∈ e, y ∈ S → y = v)) := rfl

/-- Symmetrize `S` by replacing each vertex of `S` with a copy of `v₀` on `V \ S` and adding
all `2`-edges inside `S`. -/
noncomputable def symmetrizeV1 (H : SimplicialComplex V) (S : Finset V) (v₀ : V) :
    SimplicialComplex V where
  faces := by
    classical exact Finset.univ.filter (fun e : Finset V ↦
      (Disjoint e S ∧ e ∈ H.faces) ∨ (e ⊆ S ∧ #e ≤ 2) ∨
      (∃ x ∈ S, ∃ f ⊆ Finset.univ \ S, e = insert x f ∧ insert v₀ f ∈ H.faces))
  isLowerSet a b hba ha := by
    classical
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨hdisj, heH⟩ | ⟨hsub, hcard⟩ | ⟨x, hxS, f, hfS, rfl, hvf⟩
    · exact Or.inl ⟨Finset.disjoint_of_subset_left hba hdisj, H.subset_mem hba heH⟩
    · exact Or.inr (Or.inl ⟨hba.trans hsub, (Finset.card_le_card hba).trans hcard⟩)
    · by_cases hxb : x ∈ b
      · refine Or.inr (Or.inr ⟨x, hxS, b.erase x, fun y hy ↦ hfS
          ((Finset.mem_insert.mp (hba (Finset.mem_of_mem_erase hy))).resolve_left
            (Finset.ne_of_mem_erase hy)), (Finset.insert_erase hxb).symm,
          H.subset_mem (Finset.insert_subset_insert v₀ fun y hy ↦
            (Finset.mem_insert.mp (hba (Finset.mem_of_mem_erase hy))).resolve_left
              (Finset.ne_of_mem_erase hy)) hvf⟩)
      · exact Or.inl ⟨Finset.disjoint_left.mpr fun y hyb hyS ↦ (Finset.mem_sdiff.mp
          (hfS ((Finset.mem_insert.mp (hba hyb)).resolve_left fun h ↦ hxb (h ▸ hyb)))).2 hyS,
          H.subset_mem (fun y hyb ↦ Finset.mem_insert_of_mem
            ((Finset.mem_insert.mp (hba hyb)).resolve_left fun h ↦ hxb (h ▸ hyb))) hvf⟩

lemma mem_symmetrizeV1_faces_iff {H : SimplicialComplex V} {S : Finset V} {v₀ : V}
    {e : Finset V} :
    e ∈ (symmetrizeV1 H S v₀).faces ↔
      (Disjoint e S ∧ e ∈ H.faces) ∨ (e ⊆ S ∧ #e ≤ 2) ∨
      (∃ x ∈ S, ∃ f ⊆ Finset.univ \ S, e = insert x f ∧ insert v₀ f ∈ H.faces) := by
  unfold symmetrizeV1; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_symmetrizeV1_three {H : SimplicialComplex V} {S : Finset V} {v₀ : V}
    {e : Finset V} (he : e ∈ (symmetrizeV1 H S v₀).faces) (hcard : #e = 3) :
    (Disjoint e S ∧ e ∈ H.faces) ∨
    (∃ x ∈ S, x ∈ e ∧ (∀ y ∈ e, y ≠ x → y ∉ S) ∧ insert v₀ (e.erase x) ∈ H.faces) := by
  rcases mem_symmetrizeV1_faces_iff.mp he with h1 | ⟨_, h2⟩ | ⟨x, hxS, f, hfS, rfl, hvf⟩
  · exact Or.inl h1
  · omega
  · refine Or.inr ⟨x, hxS, Finset.mem_insert_self _ _, fun y hy hyx ↦
      (Finset.mem_sdiff.mp (hfS ((Finset.mem_insert.mp hy).resolve_left hyx))).2, ?_⟩
    rwa [Finset.erase_insert (fun h ↦ (Finset.mem_sdiff.mp (hfS h)).2 hxS)]

lemma mem_symmetrizeV1_two_of_notMem {H : SimplicialComplex V} {S : Finset V} {v₀ : V}
    {a b : V} (hab : a ≠ b) (ha : a ∉ S)
    (he : ({a, b} : Finset V) ∈ (symmetrizeV1 H S v₀).faces) :
    (b ∉ S ∧ ({a, b} : Finset V) ∈ H.faces) ∨ (b ∈ S ∧ ({v₀, a} : Finset V) ∈ H.faces) := by
  rcases mem_symmetrizeV1_faces_iff.mp he with
    ⟨hdisj, hH⟩ | ⟨hsub, _⟩ | ⟨x, hxS, f, hfS, hEq, hvf⟩
  · exact Or.inl ⟨fun hb ↦ Finset.disjoint_left.mp hdisj (by simp) hb, hH⟩
  · exact absurd (hsub (by simp)) ha
  · rcases Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_self _ _ : x ∈ ({a, b} : Finset V))
      with rfl | hxb
    · exact absurd hxS ha
    · obtain rfl : x = b := Finset.mem_singleton.mp hxb
      refine Or.inr ⟨hxS, ?_⟩
      have hfeq : f = {a} := by
        have := congrArg (Finset.erase · x) hEq
        rw [Finset.erase_insert (fun h ↦ (Finset.mem_sdiff.mp (hfS h)).2 hxS), Finset.pair_comm,
          Finset.erase_insert (by simp [hab.symm])] at this
        exact this.symm
      rwa [hfeq] at hvf

/-- Replacing `S` with copies of `v₀ ∈ S` (when `IsV1Vert H v₀`) does not create a copy of
`bowtieComplex`. -/
theorem symmetrizeV1_not_embeds_bowtie {H : SimplicialComplex V}
    (hfree : ¬ bowtieComplex.Embeds H) {S : Finset V} {v₀ : V} (hv₀S : v₀ ∈ S)
    (hv₁ : IsV1Vert H v₀) : ¬ bowtieComplex.Embeds (symmetrizeV1 H S v₀) := by
  rw [embeds_bowtieComplex_iff]
  rintro ⟨f, hinj, h23, h012, h034⟩
  have hcard3 : ∀ {a b c : Fin 5}, a ≠ b → a ≠ c → b ≠ c →
      #({f a, f b, f c} : Finset V) = 3 := fun hab hac hbc ↦ by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (hinj.ne hbc)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact absurd (hinj h) (by assumption)
  by_cases hf0 : f 0 ∈ S
  · have hpair : ∀ {a b : Fin 5} (ha : 0 ≠ a) (hb : 0 ≠ b) (hab : a ≠ b),
        ({f 0, f a, f b} : Finset V) ∈ (symmetrizeV1 H S v₀).faces →
        f a ∉ S ∧ f b ∉ S ∧ ({v₀, f a, f b} : Finset V) ∈ H.faces := by
      intro a b ha hb hab hmem
      rcases mem_symmetrizeV1_three hmem (hcard3 ha hb hab) with ⟨hdisj, _⟩ | ⟨x, _, _, hr, hvf⟩
      · exact absurd hf0 (Finset.disjoint_left.mp hdisj (by simp))
      · have hfx : x = f 0 := by by_contra hne; exact hr (f 0) (by simp) (Ne.symm hne) hf0
        subst hfx; rw [Finset.erase_insert (by simp [hinj.ne ha, hinj.ne hb])] at hvf
        exact ⟨hr (f a) (by simp) (hinj.ne ha.symm), hr (f b) (by simp) (hinj.ne hb.symm), hvf⟩
    have h12 := hpair (by omega) (by omega) (by omega) h012
    have h34 := hpair (by omega) (by omega) (by omega) h034
    have h23H := (mem_symmetrizeV1_two_of_notMem (hinj.ne (by omega)) h12.2.1 h23).elim
      (·.2) (fun h ↦ absurd h.1 h34.1)
    have hvne : ∀ {u : V}, u ∉ S → v₀ ≠ u := fun hu h ↦ hu (h ▸ hv₀S)
    have hnd : [v₀, f 1, f 2, f 3, f 4].Nodup := by
      simp [hvne h12.1, hvne h12.2.1, hvne h34.1, hvne h34.2.1,
        hinj.ne (by omega : (1 : Fin 5) ≠ 2), hinj.ne (by omega : (1 : Fin 5) ≠ 3),
        hinj.ne (by omega : (1 : Fin 5) ≠ 4), hinj.ne (by omega : (2 : Fin 5) ≠ 3),
        hinj.ne (by omega : (2 : Fin 5) ≠ 4), hinj.ne (by omega : (3 : Fin 5) ≠ 4)]
    exact hfree (embeds_bowtieComplex_of_mem hnd h23H h12.2.2 h34.2.2)
  · have htri : ∀ {a b : Fin 5} (ha : 0 ≠ a) (hb : 0 ≠ b) (hab : a ≠ b),
        ({f 0, f a, f b} : Finset V) ∈ (symmetrizeV1 H S v₀).faces →
        (f a ∉ S ∧ f b ∉ S ∧ ({f 0, f a, f b} : Finset V) ∈ H.faces) ∨
        (f a ∈ S ∧ f b ∉ S ∧ ({v₀, f 0, f b} : Finset V) ∈ H.faces) ∨
        (f b ∈ S ∧ f a ∉ S ∧ ({v₀, f 0, f a} : Finset V) ∈ H.faces) := by
      intro a b ha hb hab hmem
      rcases mem_symmetrizeV1_three hmem (hcard3 ha hb hab) with ⟨hdisj, hH⟩ | ⟨x, hxS, hxm, hr, hv⟩
      · exact Or.inl ⟨fun h ↦ Finset.disjoint_left.mp hdisj (by simp) h,
          fun h ↦ Finset.disjoint_left.mp hdisj (by simp) h, hH⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
        rcases hxm with rfl | rfl | rfl
        · exact absurd hxS hf0
        · rw [Finset.insert_comm, Finset.erase_insert (by simp [hinj.ne ha.symm, hinj.ne hab])]
            at hv
          exact Or.inr (Or.inl ⟨hxS, hr (f b) (by simp) (hinj.ne hab.symm), hv⟩)
        · rw [Finset.pair_comm (f a) (f b), Finset.insert_comm,
            Finset.erase_insert (by simp [hinj.ne hb.symm, hinj.ne hab.symm])] at hv
          exact Or.inr (Or.inr ⟨hxS, hr (f a) (by simp) (hinj.ne hab), hv⟩)
    have hA := htri (by omega : (0 : Fin 5) ≠ 1) (by omega) (by omega) h012
    have hB := htri (by omega : (0 : Fin 5) ≠ 3) (by omega) (by omega) h034
    have hv_not : ∀ {u : V}, u ∉ S → u ≠ v₀ := fun hu h ↦ hu (h ▸ hv₀S)
    have hv1_contra : ∀ {p q r : V}, p ∉ S → q ∉ S → r ∉ S → q ≠ p → p ≠ r → q ≠ r →
        ({v₀, p, q} : Finset V) ∈ H.faces → ({v₀, p, r} : Finset V) ∈ H.faces → False :=
      fun hp hq hr hqp hpr hqr hvpq hvpr ↦
        hqr (Subtype.mk.inj (hv₁ ⟨_, hv_not hq⟩ ⟨_, hv_not hp⟩ ⟨_, hv_not hr⟩
          (SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hqp (Subtype.mk.inj h),
            H.subset_mem (by simp [Finset.insert_subset_iff]) hvpq⟩)
          (SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hpr (Subtype.mk.inj h), hvpr⟩)))
    have hnd5 : ∀ {a b c d e : V}, a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
        c ≠ d → c ≠ e → d ≠ e → [a, b, c, d, e].Nodup :=
      fun hab hac had hae hbc hbd hbe hcd hce hde ↦
        by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
    rcases hA with ⟨h1n, h2n, h012H⟩ | ⟨h1S, h2n, hv02H⟩ | ⟨h2S, h1n, hv01H⟩
    · rcases hB with ⟨h3n, h4n, h034H⟩ | ⟨h3S, h4n, hv04H⟩ | ⟨h4S, h3n, hv03H⟩
      · have h23H := (mem_symmetrizeV1_two_of_notMem (hinj.ne (by omega)) h2n h23).elim
          (·.2) (fun h ↦ absurd h.1 h3n)
        exact hfree (embeds_bowtieComplex_of_mem (hnd5 (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega)))
          h23H h012H h034H)
      · have hv02H := (mem_symmetrizeV1_two_of_notMem (hinj.ne (by omega)) h2n h23).elim
          (fun h ↦ absurd h3S h.1) (·.2)
        exact hfree (embeds_bowtieComplex_of_mem (hnd5 (hinj.ne (by omega)) (hinj.ne (by omega))
          (hv_not hf0) (hinj.ne (by omega)) (hinj.ne (by omega)) (hv_not h1n)
          (hinj.ne (by omega)) (hv_not h2n) (hinj.ne (by omega)) (hv_not h4n).symm)
          (Finset.pair_comm v₀ (f 2) ▸ hv02H) h012H
          (H.subset_mem (by simp [Finset.insert_subset_iff]) hv04H))
      · have h23H := (mem_symmetrizeV1_two_of_notMem (hinj.ne (by omega)) h2n h23).elim
          (·.2) (fun h ↦ absurd h.1 h3n)
        exact hfree (embeds_bowtieComplex_of_mem (hnd5 (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega)) (hv_not hf0) (hinj.ne (by omega)) (hinj.ne (by omega))
          (hv_not h1n) (hinj.ne (by omega)) (hv_not h2n) (hv_not h3n)) h23H h012H
          (H.subset_mem (by simp [Finset.insert_subset_iff]) hv03H))
    · rcases hB with ⟨h3n, h4n, h034H⟩ | ⟨_, h4n, hv04H⟩ | ⟨_, h3n, hv03H⟩
      · have h23H := (mem_symmetrizeV1_two_of_notMem (hinj.ne (by omega)) h2n h23).elim
          (·.2) (fun h ↦ absurd h.1 h3n)
        exact hfree (embeds_bowtieComplex_of_mem (hnd5 (hv_not hf0) (hinj.ne (by omega))
          (hinj.ne (by omega)) (hinj.ne (by omega)) (hv_not h2n).symm (hv_not h3n).symm
          (hv_not h4n).symm (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega)))
          h23H (H.subset_mem (by simp [Finset.insert_subset_iff]) hv02H) h034H)
      · exact hv1_contra hf0 h2n h4n (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega : (2 : Fin 5) ≠ 4)) hv02H hv04H
      · exact hv1_contra hf0 h2n h3n (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega : (2 : Fin 5) ≠ 3)) hv02H hv03H
    · rcases hB with ⟨h3n, h4n, h034H⟩ | ⟨_, h4n, hv04H⟩ | ⟨_, h3n, hv03H⟩
      · have hv03H := (mem_symmetrizeV1_two_of_notMem (hinj.ne (by omega)) h3n
          (Finset.pair_comm (f 2) (f 3) ▸ h23)).elim (fun h ↦ absurd h2S h.1) (·.2)
        exact hfree (embeds_bowtieComplex_of_mem (hnd5 (hinj.ne (by omega)) (hv_not hf0)
          (hinj.ne (by omega)) (hinj.ne (by omega)) (hv_not h1n) (hinj.ne (by omega))
          (hinj.ne (by omega)) (hv_not h3n).symm (hv_not h4n).symm (hinj.ne (by omega)))
          hv03H (H.subset_mem (by simp [Finset.insert_subset_iff]) hv01H) h034H)
      · exact hv1_contra hf0 h1n h4n (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega : (1 : Fin 5) ≠ 4)) hv01H hv04H
      · exact hv1_contra hf0 h1n h3n (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega : (1 : Fin 5) ≠ 3)) hv01H hv03H

end V1SymmSetup

end Papers.arxiv_2310_01822
