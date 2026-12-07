module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.Defs

import Mathlib.Tactic.Linarith

/-!
# Reduction Rules 1–3 and Graph Edit Helpers

This module formalizes Section 3.1 of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`):

* Helper operations `diffEdges`, `liftEdit`, and `exists_maximal_isClique_superset`.
* **Rules 1–2 & Lemma 2 (`lem:simple`)**: Safeness of removing trivially perfect connected
  components and shrinking critical cliques of size `> k + 1` (for editing, deletion, and
  completion).
* **Rule 3 (`rule:dam`) & Lemma 3 (`lem:moduleTP`)**: Safeness of shrinking trivially perfect
  modules containing a `(k + 1)`-sized anti-matching (for editing, deletion, and completion).
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u

/-! ### Symmetric-difference edit set helper -/

/-- The finite set of unordered pairs where two simple graphs `G` and `H` on a finite vertex set
differ (`E(G) △ E(H)`). -/
@[expose] noncomputable def diffEdges {V : Type u} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ (e ∈ G.edgeSet ↔ e ∉ H.edgeSet)

theorem mem_diffEdges {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {u v : V} :
    s(u, v) ∈ diffEdges G H ↔ u ≠ v ∧ (G.Adj u v ↔ ¬ H.Adj u v) := by
  classical
  simp [diffEdges, Sym2.mk_isDiag_iff]

theorem editGraph_diffEdges {V : Type u} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) :
    editGraph G (diffEdges G H) = H := by
  ext u v
  rw [editGraph_adj, mem_diffEdges]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    by_cases hG : G.Adj u v <;> by_cases hH : H.Adj u v <;> simp [hG, hH]

theorem diffEdges_nonDiag {V : Type u} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ diffEdges G H) : ¬ e.IsDiag := by
  classical
  exact (Finset.mem_filter.mp he).2.1

/-- Lifting an edit set `F'` on an induced subgraph `G.induce S` to `G` (unchanged outside `S`). -/
@[expose] def liftEdit {V : Type u} {S : Set V} (F' : Finset (Sym2 S)) : Finset (Sym2 V) :=
  F'.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

theorem mem_liftEdit_pair {V : Type u} {S : Set V} {F' : Finset (Sym2 S)} {u v : V} :
    s(u, v) ∈ liftEdit F' ↔ ∃ (hu : u ∈ S) (hv : v ∈ S), s(⟨u, hu⟩, ⟨v, hv⟩) ∈ F' := by
  simp only [liftEdit, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e, he, hmap⟩
    rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    change s(a, b) = s(u, v) at hmap
    rw [Sym2.eq_iff] at hmap
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, he⟩
    · exact ⟨hb, ha, by simpa [Sym2.eq_swap] using he⟩
  · rintro ⟨hu, hv, hmem⟩
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hmem, rfl⟩

/-- Any clique in a finite graph can be extended to a maximal clique. -/
theorem exists_maximal_isClique_superset {V : Type u} [Finite V] (G : SimpleGraph V)
    {K : Set V} (hK : G.IsClique K) :
    ∃ S : Set V, K ⊆ S ∧ Maximal G.IsClique S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let cands : Finset (Finset V) :=
    Finset.univ.filter fun s : Finset V ↦ K ⊆ (s : Set V) ∧ G.IsClique (s : Set V)
  have hne : cands.Nonempty := by
    refine ⟨Finset.univ.filter (· ∈ K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro x hx; simp [hx]
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hK ha hb hab
  obtain ⟨S, hScand, hSmax⟩ := Finset.exists_max_image cands Finset.card hne
  have hSspec := (Finset.mem_filter.mp hScand).2
  refine ⟨(S : Set V), hSspec.1, hSspec.2, fun T hTcl hST ↦ ?_⟩
  let Tfin : Finset V := Finset.univ.filter (· ∈ T)
  have hTcoe : (Tfin : Set V) = T := by ext x; simp [Tfin]
  have hTcand : Tfin ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hSspec.1.trans (hTcoe.symm ▸ hST), hTcoe.symm ▸ hTcl⟩
  have hsub : S ⊆ Tfin := fun x hx ↦ by simp [Tfin, hST hx]
  have hcard : Tfin.card ≤ S.card := hSmax Tfin hTcand
  have heq : S = Tfin := Finset.eq_of_subset_of_card_le hsub hcard
  rw [heq, hTcoe]

/-! ### Rules 1 and 2 and Lemma 2 (`lem:simple`) -/

/-- An instance is *reduced under Rule 1* if no connected component induces a trivially perfect
graph. -/
@[expose] def ReducedRule1 {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, ¬ IsTriviallyPerfect (G.induce C.supp)

/-- An instance is *reduced under Rule 2* if every critical clique has size at most `k + 1`. -/
@[expose] def ReducedRule2 {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ K : Set V, IsCriticalClique G K → K.ncard ≤ k + 1

/-- Core lift for **Rule 1** (`rule:compTP`): removing a trivially perfect connected component `C`
preserves any `k`-editing (as well as deletion-only and completion-only). -/
theorem rule1_lift {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (C : G.ConnectedComponent) (hC : IsTriviallyPerfect (G.induce C.supp))
    {F' : Finset (Sym2 (C.suppᶜ : Set V))} (hF' : IsKEditing (G.induce C.suppᶜ) k F') :
    IsKEditing G k (liftEdit F') ∧
      ((∀ e ∈ F', e ∈ (G.induce C.suppᶜ).edgeSet) → ∀ e ∈ liftEdit F', e ∈ G.edgeSet) ∧
      ((∀ e ∈ F', e ∉ (G.induce C.suppᶜ).edgeSet) → ∀ e ∈ liftEdit F', e ∉ G.edgeSet) := by
  have hno_cross : ∀ x ∈ C.supp, ∀ y ∉ C.supp, ¬ G.Adj x y := fun _ hx _ hy hxy ↦
    hy (C.mem_supp_of_adj_mem_supp hx hxy)
  have hH_no_cross : ∀ x ∈ C.supp, ∀ y ∉ C.supp, ¬ (editGraph G (liftEdit F')).Adj x y := by
    intro x hx y hy ⟨_, h⟩
    have hnot : s(x, y) ∉ liftEdit F' := by
      rw [mem_liftEdit_pair]
      rintro ⟨hx', _, _⟩; exact hx' hx
    exact hno_cross x hx y hy (h.mpr hnot)
  have hnd : ∀ e ∈ liftEdit F', ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    intro hd
    exact hF'.1 s(a, b) he' (by
      rw [Sym2.mk_isDiag_iff]
      exact Subtype.ext (Sym2.mk_isDiag_iff.mp hd))
  have hcard : (liftEdit F').card ≤ k := by
    simpa [liftEdit] using hF'.2.1
  have htp : IsTriviallyPerfect (editGraph G (liftEdit F')) := by
    rw [isTriviallyPerfect_iff_isP4C4Free]
    have hfreeC := isTriviallyPerfect_iff_isP4C4Free.mp hC
    have hfreeR := isTriviallyPerfect_iff_isP4C4Free.mp hF'.2.2
    have hH_inC : ∀ {x y : V}, x ∈ C.supp → y ∈ C.supp →
        ((editGraph G (liftEdit F')).Adj x y ↔ G.Adj x y) := by
      intro x y hx hy
      have hnot : s(x, y) ∉ liftEdit F' := by
        rw [mem_liftEdit_pair]; rintro ⟨hx', _, _⟩; exact hx' hx
      simp only [editGraph_adj, hnot, not_false_eq_true, iff_true]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
    have hH_outC : ∀ {x y : V} (hx : x ∉ C.supp) (hy : y ∉ C.supp),
        ((editGraph G (liftEdit F')).Adj x y ↔
          (editGraph (G.induce C.suppᶜ) F').Adj ⟨x, hx⟩ ⟨y, hy⟩) := by
      intro x y hx hy
      simp only [editGraph_adj, induce_adj, mem_liftEdit_pair, ne_eq, Subtype.mk.injEq]
      constructor
      · rintro ⟨hne, h⟩
        refine ⟨hne, ?_⟩
        rw [h]
        exact ⟨fun hn hm ↦ hn ⟨hx, hy, hm⟩, fun hn ⟨_, _, hm⟩ ↦ hn hm⟩
      · rintro ⟨hne, h⟩
        refine ⟨hne, ?_⟩
        rw [h]
        exact ⟨fun hn ⟨_, _, hm⟩ ↦ hn hm, fun hn hm ↦ hn ⟨hx, hy, hm⟩⟩
    constructor
    · intro a b c d ⟨hab, hbc, hcd, hac, had, hbd⟩
      by_cases ha : a ∈ C.supp
      · have hb : b ∈ C.supp := by by_contra h; exact hH_no_cross a ha b h hab
        have hc : c ∈ C.supp := by by_contra h; exact hH_no_cross b hb c h hbc
        have hd : d ∈ C.supp := by by_contra h; exact hH_no_cross c hc d h hcd
        exact hfreeC.1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
          ⟨(hH_inC ha hb).mp hab, (hH_inC hb hc).mp hbc, (hH_inC hc hd).mp hcd,
           fun h ↦ hac ((hH_inC ha hc).mpr h), fun h ↦ had ((hH_inC ha hd).mpr h),
           fun h ↦ hbd ((hH_inC hb hd).mpr h)⟩
      · have hb : b ∉ C.supp := fun h ↦ hH_no_cross b h a ha hab.symm
        have hc : c ∉ C.supp := fun h ↦ hH_no_cross c h b hb hbc.symm
        have hd : d ∉ C.supp := fun h ↦ hH_no_cross d h c hc hcd.symm
        exact hfreeR.1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
          ⟨(hH_outC ha hb).mp hab, (hH_outC hb hc).mp hbc, (hH_outC hc hd).mp hcd,
           fun h ↦ hac ((hH_outC ha hc).mpr h), fun h ↦ had ((hH_outC ha hd).mpr h),
           fun h ↦ hbd ((hH_outC hb hd).mpr h)⟩
    · intro a b c d ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      by_cases ha : a ∈ C.supp
      · have hb : b ∈ C.supp := by by_contra h; exact hH_no_cross a ha b h hab
        have hc : c ∈ C.supp := by by_contra h; exact hH_no_cross b hb c h hbc
        have hd : d ∈ C.supp := by by_contra h; exact hH_no_cross c hc d h hcd
        exact hfreeC.2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
          ⟨(hH_inC ha hb).mp hab, (hH_inC hb hc).mp hbc, (hH_inC hc hd).mp hcd,
           (hH_inC hd ha).mp hda, fun h ↦ hac ((hH_inC ha hc).mpr h),
           fun h ↦ hbd ((hH_inC hb hd).mpr h), Subtype.coe_ne_coe.mp hne_ac,
           Subtype.coe_ne_coe.mp hne_bd⟩
      · have hb : b ∉ C.supp := fun h ↦ hH_no_cross b h a ha hab.symm
        have hc : c ∉ C.supp := fun h ↦ hH_no_cross c h b hb hbc.symm
        have hd : d ∉ C.supp := fun h ↦ hH_no_cross d h c hc hcd.symm
        exact hfreeR.2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
          ⟨(hH_outC ha hb).mp hab, (hH_outC hb hc).mp hbc, (hH_outC hc hd).mp hcd,
           (hH_outC hd ha).mp hda, fun h ↦ hac ((hH_outC ha hc).mpr h),
           fun h ↦ hbd ((hH_outC hb hd).mpr h), Subtype.coe_ne_coe.mp hne_ac,
           Subtype.coe_ne_coe.mp hne_bd⟩
  refine ⟨⟨hnd, hcard, htp⟩, ?_, ?_⟩
  · intro hdel e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    exact hdel s(a, b) he'
  · intro hcomp e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    exact hcomp s(a, b) he'

/-- **Lemma 2 (Rule 1)** (`lem:simple`, `rule:compTP`): Removing a trivially perfect connected
component is safe for editing, deletion, and completion. -/
theorem rule1_safe {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (C : G.ConnectedComponent) (hC : IsTriviallyPerfect (G.induce C.supp)) :
    (HasKEditing G k ↔ HasKEditing (G.induce C.suppᶜ) k) ∧
    (HasKDeletion G k ↔ HasKDeletion (G.induce C.suppᶜ) k) ∧
    (HasKCompletion G k ↔ HasKCompletion (G.induce C.suppᶜ) k) := by
  refine ⟨⟨fun h ↦ h.induce _, fun ⟨F', hF'⟩ ↦ ⟨_, (rule1_lift C hC hF').1⟩⟩,
    ⟨fun h ↦ h.induce _, fun ⟨F', hF', hd⟩ ↦
      ⟨_, (rule1_lift C hC hF').1, (rule1_lift C hC hF').2.1 hd⟩⟩,
    ⟨fun h ↦ h.induce _, fun ⟨F', hF', hc⟩ ↦
      ⟨_, (rule1_lift C hC hF').1, (rule1_lift C hC hF').2.2 hc⟩⟩⟩

/-- Core lift for **Rule 2** (`rule:borneCC-TP`): removing vertices from a critical clique `K`
while keeping at least `k + 1` vertices in `K ∩ S` preserves any `k`-editing (as well as deletion
and completion). -/
theorem rule2_lift {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {K S : Set V} (hK : IsCriticalClique G K) (hS_out : Kᶜ ⊆ S)
    (hKS_card : k + 1 ≤ (K ∩ S).ncard)
    {F' : Finset (Sym2 S)} (hF' : IsKEditing (G.induce S) k F') :
    ∃ F : Finset (Sym2 V), IsKEditing G k F ∧
      ((∀ e ∈ F', e ∈ (G.induce S).edgeSet) → ∀ e ∈ F, e ∈ G.edgeSet) ∧
      ((∀ e ∈ F', e ∉ (G.induce S).edgeSet) → ∀ e ∈ F, e ∉ G.edgeSet) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let KS : Finset S := Finset.univ.filter fun x : S ↦ x.1 ∈ K
  have hKS_len : k + 1 ≤ KS.card := by
    have heq : KS.card = (K ∩ S).ncard := by
      have h1 : (K ∩ S).ncard = (Finset.univ.filter fun v : V ↦ v ∈ K ∧ v ∈ S).card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext v; simp
      rw [h1]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; simp only [KS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx, x.2]
      · intro x _ y _ h; exact Subtype.ext h
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hv.2⟩, by simp [KS, hv.1], rfl⟩
    omega
  let crossF (x : S) : Finset (Sym2 S) :=
    F'.filter fun e ↦ x ∈ e ∧ ∃ y : S, y ∈ e ∧ y.1 ∉ K
  have hdisj : (KS : Set S).PairwiseDisjoint crossF := by
    intro x hx y hy hxy
    change Disjoint (crossF x) (crossF y)
    rw [Finset.disjoint_left]
    intro e hex hey
    have hxK : x.1 ∈ K := (Finset.mem_filter.mp hx).2
    have hyK : y.1 ∈ K := (Finset.mem_filter.mp hy).2
    rcases (Finset.mem_filter.mp hex).2 with ⟨hxe, z, hze, hznotK⟩
    have hye : y ∈ e := (Finset.mem_filter.mp hey).2.1
    rcases e with ⟨a, b⟩
    simp only [Sym2.mem_iff] at hxe hye hze
    rcases hxe with rfl | rfl <;> rcases hye with hy1 | hy2 <;> rcases hze with hz1 | hz2
    all_goals first | exact hxy hy1.symm | exact hxy hy2.symm |
      exact hznotK (hz1 ▸ hxK) | exact hznotK (hz2 ▸ hxK) |
      exact hznotK (hz1 ▸ hy1 ▸ hyK) | exact hznotK (hz2 ▸ hy2 ▸ hyK)
  have hsum_le : ∑ x ∈ KS, (crossF x).card ≤ F'.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun x _ ↦ Finset.filter_subset _ _)
  have hex_zero : ∃ u ∈ KS, crossF u = ∅ := by
    by_contra hall
    push Not at hall
    have hge : KS.card ≤ ∑ x ∈ KS, (crossF x).card := by
      calc KS.card = ∑ _ ∈ KS, 1 := by simp
        _ ≤ ∑ x ∈ KS, (crossF x).card := Finset.sum_le_sum fun x hx ↦
            Finset.card_pos.mpr (hall x hx)
    have hFk : F'.card ≤ k := hF'.2.1
    omega
  obtain ⟨u, huKS, hucross⟩ := hex_zero
  have huK : u.1 ∈ K := (Finset.mem_filter.mp huKS).2
  let Fout : Finset (Sym2 S) := F'.filter fun e ↦ ∀ x : S, x ∈ e → x.1 ∉ K
  let F : Finset (Sym2 V) := liftEdit Fout
  have hFsub : Fout ⊆ F' := Finset.filter_subset _ _
  have hH_eq : IsTriviallyPerfect (editGraph G F) := by
    let H' : SimpleGraph S := editGraph (G.induce S) F'
    let H_ext : SimpleGraph V := {
      Adj x y :=
        if hx : x ∈ S then
          if hy : y ∈ S then H'.Adj ⟨x, hx⟩ ⟨y, hy⟩ else False
        else False
      symm.symm x y := by
        split_ifs with hx hy
        · exact H'.adj_symm
        · exact id
        · exact id
        · exact id
      loopless.irrefl x := by
        split_ifs with hx
        · exact H'.loopless.irrefl ⟨x, hx⟩
        · exact id }
    have hmemS : ∀ x : {v : V // v ∉ K ∨ v = u.1}, x.1 ∈ S := fun x ↦
      x.2.elim (fun h ↦ hS_out h) (fun h ↦ by rw [h]; exact u.2)
    have hHext_tp : IsTriviallyPerfect (H_ext.induce {v : V | v ∉ K ∨ v = u.1}) := by
      let f : H_ext.induce {v : V | v ∉ K ∨ v = u.1} ↪g H' :=
        { toFun := fun x ↦ ⟨x.1, hmemS x⟩
          inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := fun {a b} ↦ by
            have haS : a.1 ∈ S := hmemS a
            have hbS : b.1 ∈ S := hmemS b
            change H'.Adj ⟨a.1, haS⟩ ⟨b.1, hbS⟩ ↔ H_ext.Adj a.1 b.1
            simp [H_ext, haS, hbS] }
      exact hF'.2.2.of_embedding f
    let Hu := H_ext.induce {v : V | v ∉ K ∨ v = u.1}
    let u₀ : {v : V // v ∉ K ∨ v = u.1} := ⟨u.1, Or.inr rfl⟩
    have hbp := isTriviallyPerfect_blowup_top (W := K) hHext_tp u₀
    let toV : {x : {v : V // v ∉ K ∨ v = u.1} // x ≠ u₀} ⊕ K → V
      | .inl x => x.1.1
      | .inr m => m.1
    let ofV : V → {x : {v : V // v ∉ K ∨ v = u.1} // x ≠ u₀} ⊕ K := fun v ↦
      if hv : v ∈ K then .inr ⟨v, hv⟩
      else .inl ⟨⟨v, Or.inl hv⟩, fun h ↦ hv (by
        have : v = u.1 := congrArg Subtype.val h
        exact this ▸ huK)⟩
    have hleft : Function.LeftInverse ofV toV := by
      rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩)
      · have hxnot : x ∉ K := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
        simp [toV, ofV, hxnot]
      · simp [toV, ofV, hm]
    have hright : Function.RightInverse ofV toV := by
      intro v; by_cases hv : v ∈ K <;> simp [toV, ofV, hv]
    have hcross_notF : ∀ {x y : V}, x ∈ K → s(x, y) ∉ F := by
      intro x y hx hmem
      rw [mem_liftEdit_pair] at hmem
      rcases hmem with ⟨hxS, hyS, hFout⟩
      exact (Finset.mem_filter.mp hFout).2 ⟨x, hxS⟩ (Sym2.mem_mk_left _ _) hx
    have hu_adj_out : ∀ {y : V} (hy : y ∉ K), H'.Adj u ⟨y, hS_out hy⟩ ↔ G.Adj u.1 y := by
      intro y hy
      have hnotF' : s(u, ⟨y, hS_out hy⟩) ∉ F' := by
        intro hm
        have hmem : s(u, ⟨y, hS_out hy⟩) ∈ crossF u :=
          Finset.mem_filter.mpr
            ⟨hm, Sym2.mem_mk_left _ _, ⟨y, hS_out hy⟩, Sym2.mem_mk_right _ _, hy⟩
        rw [hucross] at hmem
        exact Finset.notMem_empty _ hmem
      simp only [H', editGraph_adj, induce_adj, hnotF', not_false_eq_true, iff_true]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨fun heq ↦ hy (by have : u.1 = y := congrArg Subtype.val heq; rw [← this]; exact huK), h⟩⟩
    let iso : blowup Hu (⊤ : SimpleGraph K) u₀ ≃g editGraph G F :=
      { toEquiv := ⟨toV, ofV, hleft, hright⟩
        map_rel_iff' := by
          rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩) (⟨⟨y, hy⟩, hne'⟩ | ⟨n, hn⟩)
          · have hxnot : x ∉ K := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
            have hynot : y ∉ K := hy.resolve_right (fun h ↦ hne' (Subtype.ext h))
            have hxS : x ∈ S := hS_out hxnot
            have hyS : y ∈ S := hS_out hynot
            change (editGraph G F).Adj x y ↔ H_ext.Adj x y
            have hHext : H_ext.Adj x y ↔ H'.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := by
              simp [H_ext, hxS, hyS]
            rw [hHext]
            simp only [H', editGraph_adj, induce_adj, ne_eq, Subtype.mk.injEq, F, mem_liftEdit_pair]
            have hiff : (∃ hx' hy', s(⟨x, hx'⟩, ⟨y, hy'⟩) ∈ Fout) ↔
                s(⟨x, hxS⟩, ⟨y, hyS⟩) ∈ F' := by
              constructor
              · rintro ⟨_, _, hm⟩; exact (Finset.mem_filter.mp hm).1
              · intro hm
                refine ⟨hxS, hyS, Finset.mem_filter.mpr ⟨hm, fun z hz ↦ ?_⟩⟩
                rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
            rw [hiff]
          · have hxnot : x ∉ K := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
            have hxS : x ∈ S := hS_out hxnot
            change (editGraph G F).Adj x n ↔ H_ext.Adj x u.1
            have hHext : H_ext.Adj x u.1 ↔ H'.Adj ⟨x, hxS⟩ u := by
              simp [H_ext, hxS, u.2]
            rw [hHext, H'.adj_comm, hu_adj_out hxnot]
            have hnotF : s(x, n) ∉ F := by
              rw [Sym2.eq_swap]; exact hcross_notF hn
            simp only [editGraph_adj, hnotF, not_false_eq_true, iff_true]
            have hmod : G.Adj x n ↔ G.Adj x u.1 := hK.isModule.adj_iff hxnot hn huK
            rw [hmod, adj_comm]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hxnot (heq ▸ hn), h⟩⟩
          · have hynot : y ∉ K := hy.resolve_right (fun h ↦ hne' (Subtype.ext h))
            have hyS : y ∈ S := hS_out hynot
            change (editGraph G F).Adj m y ↔ H_ext.Adj u.1 y
            have hHext : H_ext.Adj u.1 y ↔ H'.Adj u ⟨y, hyS⟩ := by
              simp [H_ext, u.2, hyS]
            rw [hHext, hu_adj_out hynot]
            have hnotF : s(m, y) ∉ F := hcross_notF hm
            simp only [editGraph_adj, hnotF, not_false_eq_true, iff_true]
            have hmod : G.Adj m y ↔ G.Adj u.1 y := hK.isModule.adj_iff_left hynot hm huK
            rw [hmod]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hynot (heq ▸ hm), h⟩⟩
          · change (editGraph G F).Adj m n ↔ (⟨m, hm⟩ : K) ≠ ⟨n, hn⟩
            have hnotF : s(m, n) ∉ F := hcross_notF hm
            simp only [editGraph_adj, hnotF, not_false_eq_true, iff_true, ne_eq, Subtype.mk.injEq]
            exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, hK.isClique hm hn hne⟩⟩ }
    exact (Iso.isTriviallyPerfect_iff iso).mp hbp
  refine ⟨F, ⟨?_, ?_, hH_eq⟩, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    intro hd
    exact hF'.1 s(a, b) (hFsub he') (by
      rw [Sym2.mk_isDiag_iff]
      exact Subtype.ext (Sym2.mk_isDiag_iff.mp hd))
  · calc F.card = Fout.card := Finset.card_map _
      _ ≤ F'.card := Finset.card_le_card hFsub
      _ ≤ k := hF'.2.1
  · intro hdel e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    exact hdel s(a, b) (hFsub he')
  · intro hcomp e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    exact hcomp s(a, b) (hFsub he')

/-- **Lemma 2 (Rule 2)** (`lem:simple`, `rule:borneCC-TP`): Shrinking a critical clique `K` to
size at least `k + 1` is safe for editing, deletion, and completion. -/
theorem rule2_safe {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {K S : Set V} (hK : IsCriticalClique G K) (hS_out : Kᶜ ⊆ S)
    (hKS_card : k + 1 ≤ (K ∩ S).ncard) :
    (HasKEditing G k ↔ HasKEditing (G.induce S) k) ∧
    (HasKDeletion G k ↔ HasKDeletion (G.induce S) k) ∧
    (HasKCompletion G k ↔ HasKCompletion (G.induce S) k) := by
  refine ⟨⟨fun h ↦ h.induce S, fun ⟨F', hF'⟩ ↦
      let ⟨F, hF, _, _⟩ := rule2_lift hK hS_out hKS_card hF'
      ⟨F, hF⟩⟩,
    ⟨fun h ↦ h.induce S, fun ⟨F', hF', hd⟩ ↦
      let ⟨F, hF, hfd, _⟩ := rule2_lift hK hS_out hKS_card hF'
      ⟨F, hF, hfd hd⟩⟩,
    ⟨fun h ↦ h.induce S, fun ⟨F', hF', hc⟩ ↦
      let ⟨F, hF, _, hfc⟩ := rule2_lift hK hS_out hKS_card hF'
      ⟨F, hF, hfc hc⟩⟩⟩

/-! ### Rule 3 (`rule:dam`) and Lemma 3 (`lem:moduleTP`) -/

/-- An instance is *reduced under Rule 3* if no trivially perfect module `M` containing a
`(k + 1)`-sized anti-matching `D` has any vertices outside `V(D)`. -/
@[expose] def ReducedRule3 {V : Type u} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (M : Set V), G.IsModule M → IsTriviallyPerfect (G.induce M) →
    ∀ (D : Finset (Sym2 V)), IsAntiMatching G D →
      (∀ e ∈ D, ∀ v ∈ e, v ∈ M) → k + 1 ≤ D.card →
      M ⊆ (antiMatchingVerts D : Set V)

/-- Core lift for **Rule 3** (`rule:dam`): removing `M \ V(D)` from a trivially perfect module `M`
containing a `(k + 1)`-sized anti-matching `D` preserves any `k`-editing, deletion, or
completion. -/
theorem rule3_lift {V : Type u} [Finite V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {M : Set V} (hM_mod : G.IsModule M) (hM_tp : IsTriviallyPerfect (G.induce M))
    {D : Finset (Sym2 V)} (hD : IsAntiMatching G D)
    (hDM : ∀ e ∈ D, ∀ v ∈ e, v ∈ M) (hDcard : k + 1 ≤ D.card)
    {F' : Finset (Sym2 ((M \ (antiMatchingVerts D : Set V))ᶜ : Set V))}
    (hF' : IsKEditing (G.induce (M \ (antiMatchingVerts D : Set V))ᶜ) k F') :
    ∃ F : Finset (Sym2 V), IsKEditing G k F ∧
      ((∀ e ∈ F', e ∈ (G.induce (M \ (antiMatchingVerts D : Set V))ᶜ).edgeSet) →
        ∀ e ∈ F, e ∈ G.edgeSet) ∧
      ((∀ e ∈ F', e ∉ (G.induce (M \ (antiMatchingVerts D : Set V))ᶜ).edgeSet) →
        ∀ e ∈ F, e ∉ G.edgeSet) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set V := (M \ (antiMatchingVerts D : Set V))ᶜ
  have hVD_sub_S : ∀ v ∈ antiMatchingVerts D, v ∈ S := by
    intro v hv ⟨_, hnot⟩; exact hnot hv
  have hM_out_S : ∀ v, v ∉ M → v ∈ S := fun v hv ⟨hM, _⟩ ↦ hv hM
  let M' : Set S := {x : S | x.1 ∈ antiMatchingVerts D}
  have hM'_eq : M' = {x : S | x.1 ∈ M} := by
    ext ⟨x, hx⟩
    simp only [M', Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨e, heD, hxe⟩ := mem_antiMatchingVerts.mp h
      exact hDM e heD x hxe
    · intro hM
      by_contra hnot
      exact hx ⟨hM, hnot⟩
  have hM'_mod : (G.induce S).IsModule M' := by
    rw [hM'_eq]
    exact (Embedding.induce S).isModule_preimage hM_mod
  let M'fin : Finset S := Finset.univ.filter fun x : S ↦ x.1 ∈ antiMatchingVerts D
  have hM'card : M'fin.card = 2 * D.card := by
    rw [← card_antiMatchingVerts hD]
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ h; exact Subtype.ext h
    · intro v hv; exact ⟨⟨v, hVD_sub_S v hv⟩, by simp [M'fin, hv], rfl⟩
  have haff_card := card_affected_le F'
  have hex_unaff : ∃ u ∈ M'fin, ¬ IsAffected F' u := by
    by_contra hall
    push Not at hall
    have hsub : M'fin ⊆ Finset.univ.filter fun v : S ↦ ∃ e ∈ F', v ∈ e :=
      fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall x hx⟩
    have hle := (Finset.card_le_card hsub).trans haff_card
    have hFk : F'.card ≤ k := hF'.2.1
    omega
  obtain ⟨u, huM'fin, hu_unaff⟩ := hex_unaff
  have huVD : u.1 ∈ antiMatchingVerts D := (Finset.mem_filter.mp huM'fin).2
  have huM : u.1 ∈ M := by
    obtain ⟨e, heD, hue⟩ := mem_antiMatchingVerts.mp huVD
    exact hDM e heD u.1 hue
  let liftD : Sym2 V → Sym2 S := fun e ↦
    Sym2.map (fun v ↦ if hv : v ∈ S then ⟨v, hv⟩ else u) e
  have hliftD_pair : ∀ {a b : V} (haS : a ∈ S) (hbS : b ∈ S),
      liftD s(a, b) = s(⟨a, haS⟩, ⟨b, hbS⟩) := by
    intro a b haS hbS
    change s(if hv : a ∈ S then ⟨a, hv⟩ else u, if hv : b ∈ S then ⟨b, hv⟩ else u) = _
    simp [haS, hbS]
  let D' : Finset (Sym2 S) := D.image liftD
  have hD'_card : D'.card = D.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
    have hinv : ∀ e ∈ D, Sym2.map Subtype.val (liftD e) = e := by
      intro e he
      rcases e with ⟨a, b⟩
      have haS : a ∈ S :=
        hVD_sub_S a (mem_antiMatchingVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩)
      have hbS : b ∈ S :=
        hVD_sub_S b (mem_antiMatchingVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_right _ _⟩)
      rw [hliftD_pair haS hbS]; rfl
    rw [← hinv e₁ he₁, ← hinv e₂ he₂, heq]
  have hD'_am : IsAntiMatching (G.induce S) D' := by
    refine ⟨fun e' he' ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
    · rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      rcases e with ⟨a, b⟩
      have haS : a ∈ S :=
        hVD_sub_S a (mem_antiMatchingVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩)
      have hbS : b ∈ S :=
        hVD_sub_S b (mem_antiMatchingVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_right _ _⟩)
      rw [hliftD_pair haS hbS]
      simp only [Sym2.mk_isDiag_iff, Subtype.mk.injEq, mem_edgeSet, induce_adj]
      exact ⟨by simpa [Sym2.mk_isDiag_iff] using (hD.1 s(a, b) he).1, (hD.1 s(a, b) he).2⟩
    · rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
      have hne' : a₁ ≠ a₂ := fun h ↦ hne (congrArg liftD h)
      have hv_in : ∀ e ∈ D, ∀ x : S, x ∈ liftD e → x.1 ∈ e := by
        intro e he x hx
        rcases e with ⟨a, b⟩
        have haS : a ∈ S :=
          hVD_sub_S a (mem_antiMatchingVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩)
        have hbS : b ∈ S :=
          hVD_sub_S b (mem_antiMatchingVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_right _ _⟩)
        rw [hliftD_pair haS hbS, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      exact hD.2 ha₁ ha₂ hne' v.1 (hv_in a₁ ha₁ v hv₁) (hv_in a₂ ha₂ v hv₂)
  have hD'_sub : ∀ e' ∈ D', ∀ x ∈ e', x ∈ M' := by
    intro e' he' x hx
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rcases e with ⟨a, b⟩
    have haVD : a ∈ antiMatchingVerts D :=
      mem_antiMatchingVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩
    have hbVD : b ∈ antiMatchingVerts D :=
      mem_antiMatchingVerts.mpr ⟨s(a, b), he, Sym2.mem_mk_right _ _⟩
    have haS := hVD_sub_S a haVD
    have hbS := hVD_sub_S b hbVD
    rw [hliftD_pair haS hbS, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcl_nbr : (editGraph (G.induce S) F').IsClique (setNeighborSet (G.induce S) M') :=
    obs_c4dam hM'_mod hD'_am hD'_sub (hD'_card ▸ hDcard) hF'
  let Fout : Finset (Sym2 S) := F'.filter fun e ↦ ∀ x : S, x ∈ e → x.1 ∉ M
  let F : Finset (Sym2 V) := liftEdit Fout
  have hFsub : Fout ⊆ F' := Finset.filter_subset _ _
  have hH_tp : IsTriviallyPerfect (editGraph G F) := by
    let H' : SimpleGraph S := editGraph (G.induce S) F'
    have hmemS' : ∀ x : {v : V // v ∉ M ∨ v = u.1}, x.1 ∈ S := fun x ↦
      x.2.elim (hM_out_S x.1) (fun h ↦ by rw [h]; exact u.2)
    let Hu : SimpleGraph {v : V // v ∉ M ∨ v = u.1} :=
      { Adj x y := H'.Adj ⟨x.1, hmemS' x⟩ ⟨y.1, hmemS' y⟩
        symm.symm _ _ := H'.adj_symm
        loopless.irrefl _ := H'.loopless.irrefl _ }
    have hHu_tp : IsTriviallyPerfect Hu := by
      let emb : Hu ↪g H' :=
        { toFun := fun x ↦ ⟨x.1, hmemS' x⟩
          inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := Iff.rfl }
      exact hF'.2.2.of_embedding emb
    let u₀ : {v : V // v ∉ M ∨ v = u.1} := ⟨u.1, Or.inr rfl⟩
    have hcl_u₀ : Hu.IsClique (closedNeighborSet Hu u₀) := by
      rintro ⟨x, hx⟩ hxu ⟨y, hy⟩ hyu hne
      rcases hxu with hxeq | hxu <;> rcases hyu with hyeq | hyu
      · exact (hne (hxeq.trans hyeq.symm)).elim
      · rw [hxeq]; exact hyu
      · rw [hyeq]; exact hxu.symm
      · have hxnot : x ∉ M := hx.resolve_right fun h ↦ by
          have : (⟨x, hx⟩ : {v : V // v ∉ M ∨ v = u.1}) = u₀ := Subtype.ext h
          exact Hu.loopless.irrefl u₀ (this ▸ hxu)
        have hynot : y ∉ M := hy.resolve_right fun h ↦ by
          have : (⟨y, hy⟩ : {v : V // v ∉ M ∨ v = u.1}) = u₀ := Subtype.ext h
          exact Hu.loopless.irrefl u₀ (this ▸ hyu)
        have hxuG : (G.induce S).Adj u ⟨x, hM_out_S x hxnot⟩ :=
          (adj_editGraph_of_not_affected hu_unaff).mp hxu
        have hyuG : (G.induce S).Adj u ⟨y, hM_out_S y hynot⟩ :=
          (adj_editGraph_of_not_affected hu_unaff).mp hyu
        have hxN : (⟨x, hM_out_S x hxnot⟩ : S) ∈ setNeighborSet (G.induce S) M' :=
          ⟨by rw [hM'_eq]; exact hxnot, u, huVD, hxuG⟩
        have hyN : (⟨y, hM_out_S y hynot⟩ : S) ∈ setNeighborSet (G.induce S) M' :=
          ⟨by rw [hM'_eq]; exact hynot, u, huVD, hyuG⟩
        exact hcl_nbr hxN hyN (fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)))
    have hbp := prop_blowup hHu_tp hM_tp hcl_u₀
    let toV : {x : {v : V // v ∉ M ∨ v = u.1} // x ≠ u₀} ⊕ M → V
      | .inl x => x.1.1
      | .inr m => m.1
    let ofV : V → {x : {v : V // v ∉ M ∨ v = u.1} // x ≠ u₀} ⊕ M := fun v ↦
      if hv : v ∈ M then .inr ⟨v, hv⟩
      else .inl ⟨⟨v, Or.inl hv⟩, fun h ↦ hv (by
        have : v = u.1 := congrArg Subtype.val h
        exact this ▸ huM)⟩
    have hleft : Function.LeftInverse ofV toV := by
      rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩)
      · have hxnot : x ∉ M := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
        simp [toV, ofV, hxnot]
      · simp [toV, ofV, hm]
    have hright : Function.RightInverse ofV toV := by
      intro v; by_cases hv : v ∈ M <;> simp [toV, ofV, hv]
    have hnotF_M : ∀ {x y : V}, x ∈ M → s(x, y) ∉ F := by
      intro x y hx hm
      rw [mem_liftEdit_pair] at hm
      rcases hm with ⟨hxS, _, hmem⟩
      exact (Finset.mem_filter.mp hmem).2 ⟨x, hxS⟩ (Sym2.mem_mk_left _ _) hx
    let iso : blowup Hu (G.induce M) u₀ ≃g editGraph G F :=
      { toEquiv := ⟨toV, ofV, hleft, hright⟩
        map_rel_iff' := by
          rintro (⟨⟨x, hx⟩, hne⟩ | ⟨m, hm⟩) (⟨⟨y, hy⟩, hne'⟩ | ⟨n, hn⟩)
          · have hxnot : x ∉ M := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
            have hynot : y ∉ M := hy.resolve_right (fun h ↦ hne' (Subtype.ext h))
            have hxS : x ∈ S := hM_out_S x hxnot
            have hyS : y ∈ S := hM_out_S y hynot
            change (editGraph G F).Adj x y ↔ H'.Adj ⟨x, hxS⟩ ⟨y, hyS⟩
            simp only [H', editGraph_adj, induce_adj, ne_eq, Subtype.mk.injEq, F, mem_liftEdit_pair]
            have hiff : (∃ hx' hy', s(⟨x, hx'⟩, ⟨y, hy'⟩) ∈ Fout) ↔
                s(⟨x, hxS⟩, ⟨y, hyS⟩) ∈ F' := by
              constructor
              · rintro ⟨_, _, hm⟩; exact (Finset.mem_filter.mp hm).1
              · intro hm
                refine ⟨hxS, hyS, Finset.mem_filter.mpr ⟨hm, fun z hz ↦ ?_⟩⟩
                rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
            rw [hiff]
          · have hxnot : x ∉ M := hx.resolve_right (fun h ↦ hne (Subtype.ext h))
            have hxS : x ∈ S := hM_out_S x hxnot
            change (editGraph G F).Adj x n ↔ H'.Adj ⟨x, hxS⟩ u
            rw [H'.adj_comm, adj_editGraph_of_not_affected hu_unaff]
            change (editGraph G F).Adj x n ↔ G.Adj u.1 x
            have hnotF : s(x, n) ∉ F := by rw [Sym2.eq_swap]; exact hnotF_M hn
            simp only [editGraph_adj, hnotF, not_false_eq_true, iff_true]
            rw [hM_mod.adj_iff hxnot hn huM, adj_comm]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hxnot (heq ▸ hn), h⟩⟩
          · have hynot : y ∉ M := hy.resolve_right (fun h ↦ hne' (Subtype.ext h))
            have hyS : y ∈ S := hM_out_S y hynot
            change (editGraph G F).Adj m y ↔ H'.Adj u ⟨y, hyS⟩
            rw [adj_editGraph_of_not_affected hu_unaff]
            change (editGraph G F).Adj m y ↔ G.Adj u.1 y
            have hnotF : s(m, y) ∉ F := hnotF_M hm
            simp only [editGraph_adj, hnotF, not_false_eq_true, iff_true]
            rw [hM_mod.adj_iff_left hynot hm huM]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hynot (heq ▸ hm), h⟩⟩
          · change (editGraph G F).Adj m n ↔ G.Adj m n
            have hnotF : s(m, n) ∉ F := hnotF_M hm
            simp only [editGraph_adj, hnotF, not_false_eq_true, iff_true]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩ }
    exact (Iso.isTriviallyPerfect_iff iso).mp hbp
  refine ⟨F, ⟨?_, ?_, hH_tp⟩, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    intro hd
    exact hF'.1 s(a, b) (hFsub he') (by
      rw [Sym2.mk_isDiag_iff]
      exact Subtype.ext (Sym2.mk_isDiag_iff.mp hd))
  · calc F.card = Fout.card := Finset.card_map _
      _ ≤ F'.card := Finset.card_le_card hFsub
      _ ≤ k := hF'.2.1
  · intro hdel e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    exact hdel s(a, b) (hFsub he')
  · intro hcomp e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    exact hcomp s(a, b) (hFsub he')

/-- **Lemma 3** (`lem:moduleTP`, `rule:dam`): Rule 3 is safe for editing, deletion, and
completion. -/
theorem lem_moduleTP {V : Type u} [Finite V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {M : Set V} (hM_mod : G.IsModule M) (hM_tp : IsTriviallyPerfect (G.induce M))
    {D : Finset (Sym2 V)} (hD : IsAntiMatching G D)
    (hDM : ∀ e ∈ D, ∀ v ∈ e, v ∈ M) (hDcard : k + 1 ≤ D.card) :
    (HasKEditing G k ↔ HasKEditing (G.induce (M \ (antiMatchingVerts D : Set V))ᶜ) k) ∧
    (HasKDeletion G k ↔ HasKDeletion (G.induce (M \ (antiMatchingVerts D : Set V))ᶜ) k) ∧
    (HasKCompletion G k ↔ HasKCompletion (G.induce (M \ (antiMatchingVerts D : Set V))ᶜ) k) := by
  refine ⟨⟨fun h ↦ h.induce _, fun ⟨F', hF'⟩ ↦
      let ⟨F, hF, _, _⟩ := rule3_lift hM_mod hM_tp hD hDM hDcard hF'
      ⟨F, hF⟩⟩,
    ⟨fun h ↦ h.induce _, fun ⟨F', hF', hd⟩ ↦
      let ⟨F, hF, hfd, _⟩ := rule3_lift hM_mod hM_tp hD hDM hDcard hF'
      ⟨F, hF, hfd hd⟩⟩,
    ⟨fun h ↦ h.induce _, fun ⟨F', hF', hc⟩ ↦
      let ⟨F, hF, _, hfc⟩ := rule3_lift hM_mod hM_tp hD hDM hDcard hF'
      ⟨F, hF, hfc hc⟩⟩⟩

end Papers.arxiv_2306_16899

end
