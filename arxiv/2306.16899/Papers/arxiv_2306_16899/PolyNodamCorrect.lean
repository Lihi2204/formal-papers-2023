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

public import Papers.arxiv_2306_16899.PolyNodam
public import Papers.arxiv_2306_16899.PolyCombs

import Papers.arxiv_2306_16899.Nodam
import Mathlib.Data.List.GetD

/-!
# Soundness and Completeness of the Lemma 5 Comb-Decomposition Algorithm

This module proves correctness, completeness, and size bounds for `nodamCombAux` and
`nodamComb` from `PolyNodam.lean`, matching the sharp repaired Lemma 5 (`lem_nodam_repaired`)
from Section 3.2 of Dumas and Perez (2023), *"An improved kernelization algorithm for
Trivially Perfect Editing"* (`arXiv:2306.16899v2`):

* `lem_nodam_comb_correct`: parameterized correctness for any anti-matching bound `α`.
* `lem_nodam_poly`: unconditional soundness, completeness, and sharp size bounds with
  `α = |(compGraph G vs).maximumMatching|`.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity

attribute [local instance] fintypeMemList

/-! ### Correctness, soundness, and bounds for `nodamCombAux` and `nodamComb` -/

private theorem nodamStep_iterate_nil (G : Cslib.Complexity.Graph) (α : ℕ)
    (Cr Rr : List (List ℕ)) (Vf : List ℕ) (t : ℕ) :
    (nodamStep G α)^[t] (((Cr, Rr), Vf), []) = (((Cr, Rr), Vf), []) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, nodamStep_nil]

private theorem nodamStep_iterate_of_le (G : Cslib.Complexity.Graph) (α : ℕ)
    (st : NodamState) {t t' : ℕ} (hle : t ≤ t')
    (hnil : ((nodamStep G α)^[t] st).2 = []) :
    (nodamStep G α)^[t'] st = (nodamStep G α)^[t] st := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, Function.iterate_add_apply]
  rcases h : (nodamStep G α)^[t] st with ⟨⟨⟨Cr, Rr⟩, Vf⟩, cur⟩
  rw [h] at hnil
  dsimp only at hnil
  subst hnil
  exact nodamStep_iterate_nil G α Cr Rr Vf m

private theorem nodamStep_iterate_shift (G : Cslib.Complexity.Graph) (α : ℕ)
    (t : ℕ) (C0 R0 : List (List ℕ)) (cur : List ℕ) :
    let res := (nodamStep G α)^[t] ((([], []), []), cur)
    (nodamStep G α)^[t] (((C0, R0), []), cur) =
      (((res.1.1.1 ++ C0, res.1.1.2 ++ R0), res.1.2), res.2) := by
  induction t generalizing C0 R0 cur with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    by_cases hcur : cur.isEmpty
    · have hc : cur = [] := List.isEmpty_iff.mp hcur
      subst hc
      simp [nodamStep_nil, nodamStep_iterate_nil]
    · rw [nodamStep_eq, nodamStep_eq]; dsimp only
      have hcur_f : cur.isEmpty = false := Bool.eq_false_iff.mpr hcur
      simp only [hcur_f, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hrest
      · rw [nodamStep_iterate_nil, nodamStep_iterate_nil]; simp
      · set U1 := univCliqueList G cur
        set rest := cur.filter fun v => !U1.contains v
        cases hfind : rest.find? (fun u => decide (α < (compOf G rest u).length)) with
        | none =>
          simp only [Option.elim_none]
          rw [nodamStep_iterate_nil, nodamStep_iterate_nil]; simp
        | some u =>
          simp only [Option.elim_some]
          have h1 := ih (U1 :: C0) ((rest.filter fun v => !(compOf G rest u).contains v) :: R0)
            (compOf G rest u)
          have h2 := ih [U1] [rest.filter fun v => !(compOf G rest u).contains v] (compOf G rest u)
          rw [h1, h2]
          simp [List.append_assoc]

private def isoSublist (G : Cslib.Complexity.Graph) {cur sub : List ℕ}
    (hsub : sub.Sublist cur) :
    inducedVerts G sub ≃g
      (inducedVerts G cur).induce {x : {v : ℕ // v ∈ cur} | x.1 ∈ sub} where
  toFun x := ⟨⟨x.1, hsub.subset x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem isTriviallyPerfect_of_sublist (G : Cslib.Complexity.Graph) {cur sub : List ℕ}
    (hsub : sub.Sublist cur) (htp : IsTriviallyPerfect (inducedVerts G cur)) :
    IsTriviallyPerfect (inducedVerts G sub) :=
  (htp.induce_set _).of_embedding (isoSublist G hsub).toEmbedding

private theorem antiMatching_le_of_sublist (G : Cslib.Complexity.Graph) {cur sub : List ℕ}
    (hsub : sub.Sublist cur) {α : ℕ}
    (hno : ∀ D : Finset (Sym2 {v : ℕ // v ∈ cur}), IsAntiMatching (inducedVerts G cur) D →
      D.card ≤ α) :
    ∀ D : Finset (Sym2 {v : ℕ // v ∈ sub}), IsAntiMatching (inducedVerts G sub) D →
      D.card ≤ α := by
  intro D hD
  let f : {v : ℕ // v ∈ sub} → {v : ℕ // v ∈ cur} := fun x => ⟨x.1, hsub.subset x.2⟩
  have hf_inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  let D' : Finset (Sym2 {v : ℕ // v ∈ cur}) :=
    D.map ⟨Sym2.map f, Sym2.map.injective hf_inj⟩
  have hD'_am : IsAntiMatching (inducedVerts G cur) D' := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
    · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
      rcases e' with ⟨a, b⟩
      have h1 : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using (hD.1 s(a, b) he').1
      exact ⟨show ¬ (s(f a, f b) : Sym2 {v // v ∈ cur}).IsDiag by
        rw [Sym2.mk_isDiag_iff]; exact hf_inj.ne h1, (hD.1 s(a, b) he').2⟩
    · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
      have hne' : a₁ ≠ a₂ := fun h => hne (congrArg _ h)
      rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, hx₁v⟩
      rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx₂v⟩
      have hx_eq : x₁ = x₂ := hf_inj (hx₁v.trans hx₂v.symm)
      exact hD.2 ha₁ ha₂ hne' x₁ hx₁ (hx_eq ▸ hx₂)
  have := hno D' hD'_am
  simpa [D'] using this

private theorem univCliqueList_nonempty_of_conn_tp (G : Cslib.Complexity.Graph)
    {cur : List ℕ} (hconn : (inducedVerts G cur).Connected)
    (htp : IsTriviallyPerfect (inducedVerts G cur)) :
    (univCliqueList G cur) ≠ [] := by
  have := hconn.nonempty
  obtain ⟨u, hu⟩ := exists_universal_of_connected_isTriviallyPerfect hconn htp
  have hmem : u.1 ∈ univCliqueList G cur := by
    rw [mem_univCliqueList_iff]
    refine ⟨u.2, fun v hv => ?_⟩
    by_cases h : v = u.1
    · exact Or.inl h
    · exact Or.inr (hu ⟨v, hv⟩ (fun heq => h (congrArg Subtype.val heq)))
  exact List.ne_nil_of_mem hmem

private theorem univCliqueList_contains_eq_isTrueTwin (G : Cslib.Complexity.Graph)
    {cur : List ℕ} {u : ℕ} (hu : u ∈ univCliqueList G cur) {v : ℕ} (hv : v ∈ cur) :
    (univCliqueList G cur).contains v = isTrueTwin G cur u v := by
  rw [mem_univCliqueList_iff] at hu
  rcases hu with ⟨hu_cur, hu_univ⟩
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, mem_univCliqueList_iff, isTrueTwin_eq_true_iff G hu_cur hv]
  constructor
  · rintro ⟨_, hv_univ⟩
    ext ⟨w, hw⟩
    simp only [mem_closedNeighborSet, Subtype.ext_iff]
    constructor <;> intro _
    · rcases hv_univ w hw with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr hadj
    · rcases hu_univ w hw with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr hadj
  · intro htwin
    refine ⟨hv, fun w hw => ?_⟩
    have hmem : (⟨w, hw⟩ : {x // x ∈ cur}) ∈
        closedNeighborSet (inducedVerts G cur) ⟨u, hu_cur⟩ := by
      rw [mem_closedNeighborSet, Subtype.ext_iff]
      exact hu_univ w hw
    rw [htwin, mem_closedNeighborSet, Subtype.ext_iff] at hmem
    rcases hmem with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj

private theorem inducedVerts_top_of_univ_eq (G : Cslib.Complexity.Graph) {cur : List ℕ}
    (h : ∀ v ∈ cur, v ∈ univCliqueList G cur) :
    inducedVerts G cur = ⊤ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [top_adj, ne_eq, Subtype.mk.injEq, inducedVerts_adj]
  refine ⟨Adj.ne, fun hne => ?_⟩
  obtain ⟨_, ha_univ⟩ := (mem_univCliqueList_iff G).mp (h a ha)
  exact (ha_univ b hb).resolve_left (Ne.symm hne)

private theorem compOf_connected (G : Cslib.Complexity.Graph) {rest : List ℕ} {u : ℕ}
    (hu : u ∈ rest) :
    (inducedVerts G (compOf G rest u)).Connected := by
  have : Nonempty {v : ℕ // v ∈ compOf G rest u} :=
    ⟨⟨u, (mem_compOf_iff G hu).mpr ⟨hu, Reachable.refl _⟩⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨hx_rest, hrx⟩ := (mem_compOf_iff G hu).mp x.2
  obtain ⟨hy_rest, hry⟩ := (mem_compOf_iff G hu).mp y.2
  obtain ⟨w⟩ := hrx.symm.trans hry
  have hwalk : ∀ {a b : {v : ℕ // v ∈ rest}} (q : (inducedVerts G rest).Walk a b)
      (ha : a.1 ∈ compOf G rest u),
      (inducedVerts G (compOf G rest u)).Reachable ⟨a.1, ha⟩
        ⟨b.1, (mem_compOf_iff G hu).mpr
          ⟨b.2, (mem_compOf_iff G hu).mp ha |>.2.trans ⟨q⟩⟩⟩ := by
    intro a b q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons a c b hac q ih =>
      intro ha
      have hc : c.1 ∈ compOf G rest u :=
        (mem_compOf_iff G hu).mpr
          ⟨c.2, ((mem_compOf_iff G hu).mp ha).2.trans (Adj.reachable hac)⟩
      have hstep : (inducedVerts G (compOf G rest u)).Adj ⟨a.1, ha⟩ ⟨c.1, hc⟩ := hac
      exact (Adj.reachable hstep).trans (ih hc)
  exact hwalk w x.2

private theorem compOf_nonadj_filter (G : Cslib.Complexity.Graph) {rest : List ℕ} {u : ℕ}
    (hu : u ∈ rest) {a b : ℕ} (ha : a ∈ compOf G rest u)
    (hb : b ∈ rest.filter fun v => !(compOf G rest u).contains v) :
    ¬ G.toSimpleGraph.Adj a b := by
  intro hab
  rw [List.mem_filter] at hb
  have hb_not : b ∉ compOf G rest u := by simpa using hb.2
  obtain ⟨_, hru⟩ := (mem_compOf_iff G hu).mp ha
  exact hb_not ((mem_compOf_iff G hu).mpr ⟨hb.1, hru.trans (Adj.reachable hab)⟩)

private theorem rest_filter_nonempty (G : Cslib.Complexity.Graph) {cur : List ℕ}
    (htp : IsTriviallyPerfect (inducedVerts G cur))
    {u : ℕ} (hu : u ∈ (cur.filter fun v => !(univCliqueList G cur).contains v)) :
    (cur.filter fun v => !(univCliqueList G cur).contains v).filter
      (fun v => !(compOf G (cur.filter fun v => !(univCliqueList G cur).contains v) u).contains v)
      ≠ [] := by
  set U1 := univCliqueList G cur
  set rest := cur.filter fun v => !U1.contains v
  set K1 := compOf G rest u
  intro hemp
  have hrest_sub : rest.Sublist cur := List.filter_sublist
  have hrest_tp : IsTriviallyPerfect (inducedVerts G rest) :=
    isTriviallyPerfect_of_sublist G hrest_sub htp
  have hrest_all : ∀ v ∈ rest, v ∈ K1 := by
    intro v hv
    by_contra hvK
    have hvmem : v ∈ rest.filter fun w => !K1.contains w :=
      List.mem_filter.mpr ⟨hv, by simpa using hvK⟩
    rw [hemp] at hvmem
    simp at hvmem
  have : Nonempty {v : ℕ // v ∈ rest} := ⟨⟨u, hu⟩⟩
  have hrest_conn : (inducedVerts G rest).Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨_, hrx⟩ := (mem_compOf_iff G hu).mp (hrest_all x.1 x.2)
    obtain ⟨_, hry⟩ := (mem_compOf_iff G hu).mp (hrest_all y.1 y.2)
    exact hrx.symm.trans hry
  obtain ⟨w, hw⟩ := exists_universal_of_connected_isTriviallyPerfect hrest_conn hrest_tp
  have hw_notU1 : w.1 ∉ U1 := by
    have := (List.mem_filter.mp w.2).2
    simpa using this
  have hw_univ : w.1 ∈ U1 := by
    rw [mem_univCliqueList_iff]
    refine ⟨hrest_sub.subset w.2, fun v hv => ?_⟩
    by_cases hvU1 : v ∈ U1
    · have hv_univ := ((mem_univCliqueList_iff G).mp hvU1).2 w.1 (hrest_sub.subset w.2)
      rcases hv_univ with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr hadj.symm
    · have hv_rest : v ∈ rest := List.mem_filter.mpr ⟨hv, by simpa using hvU1⟩
      by_cases hvw : v = w.1
      · exact Or.inl hvw
      · exact Or.inr (hw ⟨v, hv_rest⟩ (fun h => hvw (congrArg Subtype.val h)))
  exact hw_notU1 hw_univ

private theorem isTrueTwin_cur_of_K1 (G : Cslib.Complexity.Graph) {cur : List ℕ}
    (htp : IsTriviallyPerfect (inducedVerts G cur))
    {u : ℕ} (hu : u ∈ (cur.filter fun v => !(univCliqueList G cur).contains v))
    {x : ℕ} (hx : x ∈ compOf G (cur.filter fun v => !(univCliqueList G cur).contains v) u)
    {v : ℕ} (hv : v ∈ cur) :
    isTrueTwin G cur x v =
      if v ∈ compOf G (cur.filter fun v => !(univCliqueList G cur).contains v) u then
        isTrueTwin G (compOf G (cur.filter fun v => !(univCliqueList G cur).contains v) u) x v
      else false := by
  set U1 := univCliqueList G cur
  set rest := cur.filter fun v => !U1.contains v
  set K1 := compOf G rest u
  set R0 := rest.filter fun v => !K1.contains v
  have hrest_sub : rest.Sublist cur := List.filter_sublist
  have hK1_sub : K1.Sublist rest := compOf_sublist G rest u
  have hx_rest : x ∈ rest := hK1_sub.subset hx
  have hx_cur : x ∈ cur := hrest_sub.subset hx_rest
  have hx_notU1 : x ∉ U1 := by
    have := (List.mem_filter.mp hx_rest).2; simpa using this
  have hR0_ne : R0 ≠ [] := rest_filter_nonempty G htp hu
  have hnonadj : ∀ a ∈ K1, ∀ b ∈ R0, ¬ G.toSimpleGraph.Adj a b :=
    fun a ha b hb => compOf_nonadj_filter G hu ha hb
  split_ifs with hvK1
  · apply Bool.eq_iff_iff.mpr
    rw [isTrueTwin_eq_true_iff G hx_cur hv, isTrueTwin_eq_true_iff G hx hvK1]
    constructor
    · intro htwin
      ext ⟨w, hw⟩
      have hmem : (⟨w, hrest_sub.subset (hK1_sub.subset hw)⟩ : {y // y ∈ cur}) ∈
          closedNeighborSet (inducedVerts G cur) ⟨x, hx_cur⟩ ↔
          (⟨w, hrest_sub.subset (hK1_sub.subset hw)⟩ : {y // y ∈ cur}) ∈
          closedNeighborSet (inducedVerts G cur) ⟨v, hv⟩ := by
        rw [htwin]
      simpa [mem_closedNeighborSet, Subtype.ext_iff, inducedVerts_adj] using hmem
    · intro htwin
      ext ⟨w, hw⟩
      simp only [mem_closedNeighborSet, Subtype.ext_iff]
      by_cases hwU1 : w ∈ U1
      · obtain ⟨_, hw_univ⟩ := (mem_univCliqueList_iff G).mp hwU1
        exact iff_of_true
          (by rcases hw_univ x hx_cur with rfl | hadj
              · exact Or.inl rfl
              · exact Or.inr hadj.symm)
          (by rcases hw_univ v hv with rfl | hadj
              · exact Or.inl rfl
              · exact Or.inr hadj.symm)
      · have hw_rest : w ∈ rest := List.mem_filter.mpr ⟨hw, by simpa using hwU1⟩
        by_cases hwK1 : w ∈ K1
        · have hmem : (⟨w, hwK1⟩ : {y // y ∈ K1}) ∈
              closedNeighborSet (inducedVerts G K1) ⟨x, hx⟩ ↔
              (⟨w, hwK1⟩ : {y // y ∈ K1}) ∈
              closedNeighborSet (inducedVerts G K1) ⟨v, hvK1⟩ := by
            rw [htwin]
          simpa [mem_closedNeighborSet, Subtype.ext_iff, inducedVerts_adj] using hmem
        · have hwR0 : w ∈ R0 := List.mem_filter.mpr ⟨hw_rest, by simpa using hwK1⟩
          have hwx : w ≠ x := fun h => hwK1 (h ▸ hx)
          have hwv : w ≠ v := fun h => hwK1 (h ▸ hvK1)
          exact iff_of_false
            (fun h => h.elim hwx (hnonadj x hx w hwR0))
            (fun h => h.elim hwv (hnonadj v hvK1 w hwR0))
  · apply Bool.eq_false_iff.mpr
    intro htwin
    rw [isTrueTwin_eq_true_iff G hx_cur hv] at htwin
    by_cases hvU1 : v ∈ U1
    · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R0 hR0_ne
      have hr_rest : r ∈ rest := (List.mem_filter.mp hr).1
      have hr_cur : r ∈ cur := hrest_sub.subset hr_rest
      have hr_notK1 : r ∉ K1 := by
        have := (List.mem_filter.mp hr).2; simpa using this
      obtain ⟨_, hv_univ⟩ := (mem_univCliqueList_iff G).mp hvU1
      have hmem : (⟨r, hr_cur⟩ : {y // y ∈ cur}) ∈
          closedNeighborSet (inducedVerts G cur) ⟨v, hv⟩ := by
        rw [mem_closedNeighborSet, Subtype.ext_iff]
        rcases hv_univ r hr_cur with heq | hadj
        · exact Or.inl heq
        · exact Or.inr hadj
      rw [← htwin, mem_closedNeighborSet, Subtype.ext_iff] at hmem
      rcases hmem with rfl | hadj
      · exact hr_notK1 hx
      · exact hnonadj x hx r hr hadj
    · have hv_rest : v ∈ rest := List.mem_filter.mpr ⟨hv, by simpa using hvU1⟩
      have hvR0 : v ∈ R0 := List.mem_filter.mpr ⟨hv_rest, by simpa using hvK1⟩
      have hmem : (⟨v, hv⟩ : {y // y ∈ cur}) ∈
          closedNeighborSet (inducedVerts G cur) ⟨v, hv⟩ := Or.inl rfl
      rw [← htwin, mem_closedNeighborSet, Subtype.ext_iff] at hmem
      rcases hmem with rfl | hadj
      · exact hvK1 hx
      · exact hnonadj x hx v hvR0 hadj

private theorem univClique_adj_iff_true (G : Cslib.Complexity.Graph) {cur M : List ℕ}
    {x a b : {v : ℕ // v ∈ cur}} (hxU1 : x.1 ∈ univCliqueList G cur)
    (hx : x ∉ {y : {v : ℕ // v ∈ cur} | y.1 ∈ M})
    (ha : a ∈ {y : {v : ℕ // v ∈ cur} | y.1 ∈ M})
    (hb : b ∈ {y : {v : ℕ // v ∈ cur} | y.1 ∈ M}) :
    (inducedVerts G cur).Adj x a ↔ (inducedVerts G cur).Adj x b := by
  obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hxU1
  have ha_ne : a.1 ≠ x.1 := fun h => hx (Subtype.ext h.symm ▸ ha)
  have hb_ne : b.1 ≠ x.1 := fun h => hx (Subtype.ext h.symm ▸ hb)
  exact iff_of_true
    ((hx_univ a.1 a.2).resolve_left ha_ne)
    ((hx_univ b.1 b.2).resolve_left hb_ne)

private theorem isModuleBool_cur_of_K1 (G : Cslib.Complexity.Graph) {cur : List ℕ}
    {u : ℕ} (hu : u ∈ (cur.filter fun v => !(univCliqueList G cur).contains v))
    {M : List ℕ} (hM_sub : M.Sublist (compOf G (cur.filter fun v =>
      !(univCliqueList G cur).contains v) u))
    (hmod : isModuleBool G (compOf G (cur.filter fun v =>
      !(univCliqueList G cur).contains v) u) M = true) :
    isModuleBool G cur M = true := by
  let rest := cur.filter fun v => !(univCliqueList G cur).contains v
  let K1 := compOf G rest u
  have hK1_sub : K1.Sublist rest := compOf_sublist G rest u
  rw [isModuleBool_eq_true_iff G (fun v hv =>
    List.filter_sublist.subset (hK1_sub.subset (hM_sub.subset hv)))]
  have hmodK1 := (isModuleBool_eq_true_iff G (fun v hv => hM_sub.subset hv)).mp hmod
  intro x hx a b ha hb
  by_cases hxU1 : x.1 ∈ univCliqueList G cur
  · exact univClique_adj_iff_true G hxU1 hx ha hb
  · have hx_rest : x.1 ∈ rest := List.mem_filter.mpr ⟨x.2, by simpa using hxU1⟩
    by_cases hxK1 : x.1 ∈ K1
    · have hxnot : (⟨x.1, hxK1⟩ : {v // v ∈ K1}) ∉ {y : {v // v ∈ K1} | y.1 ∈ M} :=
        fun h => hx h
      exact hmodK1.adj_iff hxnot (u := ⟨a.1, hM_sub.subset ha⟩)
        (v := ⟨b.1, hM_sub.subset hb⟩) ha hb
    · have hxR0 : x.1 ∈ rest.filter fun v => !K1.contains v :=
        List.mem_filter.mpr ⟨hx_rest, by simpa using hxK1⟩
      exact iff_of_false
        (fun h => compOf_nonadj_filter G hu (hM_sub.subset ha) hxR0 h.symm)
        (fun h => compOf_nonadj_filter G hu (hM_sub.subset hb) hxR0 h.symm)

private theorem isModuleBool_cur_of_R0 (G : Cslib.Complexity.Graph) {cur : List ℕ}
    {u : ℕ} (hu : u ∈ (cur.filter fun v => !(univCliqueList G cur).contains v)) :
    isModuleBool G cur ((cur.filter fun v => !(univCliqueList G cur).contains v).filter
      fun v => !(compOf G (cur.filter fun v => !(univCliqueList G cur).contains v) u).contains v)
      = true := by
  have hR0_sub : ((cur.filter fun v => !(univCliqueList G cur).contains v).filter
      fun v => !(compOf G (cur.filter fun v => !(univCliqueList G cur).contains v) u).contains v)
      |>.Sublist cur := List.filter_sublist.trans List.filter_sublist
  rw [isModuleBool_eq_true_iff G hR0_sub.subset]
  intro x hx a b ha hb
  by_cases hxU1 : x.1 ∈ univCliqueList G cur
  · exact univClique_adj_iff_true G hxU1 hx ha hb
  · have hx_rest : x.1 ∈ cur.filter fun v => !(univCliqueList G cur).contains v :=
      List.mem_filter.mpr ⟨x.2, by simpa using hxU1⟩
    have hxK1 : x.1 ∈ compOf G (cur.filter fun v => !(univCliqueList G cur).contains v) u := by
      by_contra hnot
      exact hx (List.mem_filter.mpr ⟨hx_rest, by simpa using hnot⟩)
    exact iff_of_false
      (compOf_nonadj_filter G hu hxK1 ha)
      (compOf_nonadj_filter G hu hxK1 hb)

private theorem isTrueTwin_K1_top (G : Cslib.Complexity.Graph) {K1 : List ℕ}
    (htop : inducedVerts G K1 = ⊤) {x v : ℕ} (hx : x ∈ K1) (hv : v ∈ K1) :
    isTrueTwin G K1 x v = true := by
  rw [isTrueTwin_eq_true_iff G hx hv]
  ext ⟨w, hw⟩
  simp only [mem_closedNeighborSet, Subtype.ext_iff]
  constructor <;> intro _
  · by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      have hadj : (inducedVerts G K1).Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
        rw [htop]; exact fun h => hwv (congrArg Subtype.val h).symm
      exact hadj
  · by_cases hwx : w = x
    · exact Or.inl hwx
    · right
      have hadj : (inducedVerts G K1).Adj ⟨x, hx⟩ ⟨w, hw⟩ := by
        rw [htop]; exact fun h => hwx (congrArg Subtype.val h).symm
      exact hadj

private theorem rest_length_le_three_mul (G : Cslib.Complexity.Graph) {rest : List ℕ}
    (hnd : rest.Nodup) {α : ℕ}
    (hno : ∀ D : Finset (Sym2 {v : ℕ // v ∈ rest}), IsAntiMatching (inducedVerts G rest) D →
      D.card ≤ α)
    (hsmall : ∀ u ∈ rest, (compOf G rest u).length ≤ α) :
    rest.length ≤ 3 * α := by
  have hcomp : ∀ C : (inducedVerts G rest).ConnectedComponent, C.supp.ncard ≤ α := by
    intro C
    obtain ⟨u, hu⟩ := C.nonempty_supp
    have hC_eq : C = (inducedVerts G rest).connectedComponentMk u := by
      rw [ConnectedComponent.mem_supp_iff] at hu
      exact hu.symm
    have hsupp : C.supp = {x : {v : ℕ // v ∈ rest} | x.1 ∈ compOf G rest u.1} := by
      rw [hC_eq]
      ext x
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq,
        mem_compOf_iff G u.2]
      exact ⟨fun hr => ⟨x.2, hr.symm⟩, fun ⟨_, hr⟩ => hr.symm⟩
    rw [hsupp, ncard_sublist_eq_length (compOf_sublist G rest u.1) hnd]
    exact hsmall u.1 u.2
  have hcard := card_le_three_mul_of_components_le hno hcomp
  rwa [card_subtype_mem_list hnd] at hcard

private structure NodamValidData (G : Cslib.Complexity.Graph) (cur : List ℕ) (α : ℕ)
    (Cparts Rparts : List (List ℕ)) (Vf : List ℕ) : Prop where
  hl1 : 1 ≤ Cparts.length
  hRlen : Rparts.length = Cparts.length
  hCsub : ∀ Ci ∈ Cparts, Ci.Sublist cur
  hCcrit : ∀ Ci ∈ Cparts, 1 ≤ Ci.length ∧ Ci.headD 0 ∈ cur ∧
    ∀ v ∈ cur, Ci.contains v = isTrueTwin G cur (Ci.headD 0) v
  hCdisj : ∀ i < Cparts.length, ∀ j < Cparts.length,
    i = j ∨ ∀ x ∈ Cparts.getD i [], x ∉ Cparts.getD j []
  hCclq : ∀ x ∈ Cparts.flatten, ∀ y ∈ Cparts.flatten, x = y ∨ G.toSimpleGraph.Adj x y
  hRsub : ∀ Ri ∈ Rparts, Ri.Sublist cur
  hRprop : ∀ Ri ∈ Rparts, (1 ≤ Ri.length ∧ isTPBool G Ri = true) ∧
    isModuleBool G cur Ri = true
  hRdisj : ∀ i < Cparts.length, ∀ j < Cparts.length, i = j ∨
    ∀ x ∈ Rparts.getD i [], ∀ y ∈ Rparts.getD j [], x ≠ y ∧ ¬ G.toSimpleGraph.Adj x y
  hCRdisj : ∀ x ∈ Cparts.flatten, x ∉ Rparts.flatten
  hadjCR : ∀ i < Cparts.length, ∀ j < Cparts.length,
    ∀ x ∈ Cparts.getD i [], ∀ y ∈ Rparts.getD j [], G.adjBool x y = decide (i ≤ j)
  hVfsub : Vf.Sublist cur
  hVfCR : ∀ x ∈ Vf, x ∉ Cparts.flatten ∧ x ∉ Rparts.flatten
  hcov : ∀ x ∈ cur, x ∈ Cparts.flatten ∨ x ∈ Rparts.flatten ∨ x ∈ Vf
  hadjCVf : ∀ x ∈ Cparts.flatten, ∀ w ∈ Vf, G.toSimpleGraph.Adj x w
  hnonadjRVf : ∀ y ∈ Rparts.flatten, ∀ w ∈ Vf, ¬ G.toSimpleGraph.Adj y w
  hVfEmpty : Vf = [] →
    (Rparts.getD (Rparts.length - 1) []).length ≤ 3 * α ∧
    (Cparts.length = 1 ∨
      α < (Cparts.getD (Cparts.length - 1) []).length +
        (Rparts.getD (Rparts.length - 1) []).length)
  hVfNonempty : Vf ≠ [] →
    α < Vf.length ∧ Vf.headD 0 ∈ cur ∧
    ∀ v ∈ cur, Vf.contains v = isTrueTwin G cur (Vf.headD 0) v

private theorem nodamCombAux_spec_aux (G : Cslib.Complexity.Graph) (n : ℕ) :
    ∀ (cur : List ℕ), cur.length ≤ n → cur.Nodup →
      (inducedVerts G cur).Connected → IsTriviallyPerfect (inducedVerts G cur) →
      ∀ (α : ℕ),
      (∀ D : Finset (Sym2 {v : ℕ // v ∈ cur}), IsAntiMatching (inducedVerts G cur) D →
        D.card ≤ α) →
      let res := (nodamStep G α)^[cur.length] ((([], []), []), cur)
      res.2 = [] ∧
      ((res.1.1.1 = [] ∧ res.1.1.2 = [] ∧ res.1.2 = cur ∧ inducedVerts G cur = ⊤) ∨
        NodamValidData G cur α res.1.1.1.reverse res.1.1.2.reverse res.1.2) := by
  induction n with
  | zero =>
    intro cur hlen _ hconn
    have hnil : cur = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    obtain ⟨⟨_, hmem⟩⟩ := hconn.nonempty
    simp at hmem
  | succ m ih =>
    intro cur hlen hnd hconn htp α hno
    have hcur_ne : cur ≠ [] := by
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      exact List.ne_nil_of_mem hv
    have hcur_pos : 1 ≤ cur.length := List.length_pos_of_ne_nil hcur_ne
    have hstep0 : (nodamStep G α)^[cur.length] ((([], []), []), cur) =
        (nodamStep G α)^[cur.length - 1] (nodamStep G α ((([], []), []), cur)) := by
      conv_lhs => rw [show cur.length = (cur.length - 1) + 1 by omega]
      rw [Function.iterate_succ_apply]
    set U1 := univCliqueList G cur
    set rest := cur.filter fun v => !U1.contains v
    have hU1_sub : U1.Sublist cur := univCliqueList_sublist G cur
    have hU1_ne : U1 ≠ [] := univCliqueList_nonempty_of_conn_tp G hconn htp
    have hU1_pos : 1 ≤ U1.length := List.length_pos_of_ne_nil hU1_ne
    have hU1_head : U1.headD 0 ∈ U1 := by
      cases h : U1 with
      | nil => exact (hU1_ne h).elim
      | cons _ _ => exact List.mem_cons_self
    have hU1_head_cur : U1.headD 0 ∈ cur := hU1_sub.subset hU1_head
    have hrest_sub : rest.Sublist cur := List.filter_sublist
    have hcur_isEmpty : cur.isEmpty = false := by
      cases h : cur with
      | nil => exact (hcur_ne h).elim
      | cons _ _ => rfl
    by_cases hrest_empty : rest.isEmpty
    · have hrest_nil : rest = [] := List.isEmpty_iff.mp hrest_empty
      have hU1_all : ∀ v ∈ cur, v ∈ U1 := by
        intro v hv
        by_contra hvnot
        have hvmem : v ∈ rest := List.mem_filter.mpr ⟨hv, by simpa using hvnot⟩
        rw [hrest_nil] at hvmem
        simp at hvmem
      have hstep1 : nodamStep G α ((([], []), []), cur) = ((([], []), cur), []) := by
        rw [nodamStep_eq]; dsimp only
        simp only [hcur_isEmpty, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h
        · rfl
        · exact (h hrest_empty).elim
      rw [hstep0, hstep1, nodamStep_iterate_nil]
      exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl, inducedVerts_top_of_univ_eq G hU1_all⟩⟩
    · have hrest_ne : rest ≠ [] := fun h => hrest_empty (List.isEmpty_iff.mpr h)
      have hU1_not_rest : ∀ x ∈ U1, x ∉ rest := by
        intro x hx hxr
        have := (List.mem_filter.mp hxr).2
        simp [hx] at this
      have hstep1_eq : nodamStep G α ((([], []), []), cur) =
          (rest.find? (fun u => decide (α < (compOf G rest u).length))).elim
            ((([U1], [rest]), []), [])
            (fun u =>
              let K1 := compOf G rest u
              let R0 := rest.filter fun v => !K1.contains v
              ((([U1], [R0]), []), K1)) := by
        rw [nodamStep_eq]; dsimp only
        simp only [hcur_isEmpty, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h
        · exact (hrest_empty h).elim
        · rfl
      cases hfind : rest.find? (fun u => decide (α < (compOf G rest u).length)) with
      | none =>
        have hsmall : ∀ u ∈ rest, (compOf G rest u).length ≤ α := fun u hu =>
          Nat.le_of_not_lt fun h => List.find?_eq_none.mp hfind u hu (decide_eq_true h)
        have hrest_le : rest.length ≤ 3 * α :=
          rest_length_le_three_mul G (hnd.sublist hrest_sub)
            (antiMatching_le_of_sublist G hrest_sub hno) hsmall
        have hres_eq : (nodamStep G α)^[cur.length] ((([], []), []), cur) =
            ((([U1], [rest]), []), []) := by
          rw [hstep0, hstep1_eq, hfind, Option.elim_none, nodamStep_iterate_nil]
        rw [hres_eq]
        refine ⟨rfl, Or.inr ?_⟩
        refine {
          hl1 := le_rfl
          hRlen := rfl
          hCsub := fun Ci hCi => by rcases List.mem_singleton.mp hCi with rfl; exact hU1_sub
          hCcrit := fun Ci hCi => by
            rcases List.mem_singleton.mp hCi with rfl
            exact ⟨hU1_pos, hU1_head_cur, fun v hv =>
              univCliqueList_contains_eq_isTrueTwin G hU1_head hv⟩
          hCdisj := fun i hi j hj => by
            simp only [List.length_reverse, List.length_singleton] at hi hj
            left; omega
          hCclq := fun x hx y hy => by
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_cons,
              List.flatten_nil, List.append_nil] at hx hy
            obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hx
            exact (hx_univ y (hU1_sub.subset hy)).imp Eq.symm id
          hRsub := fun Ri hRi => by rcases List.mem_singleton.mp hRi with rfl; exact hrest_sub
          hRprop := fun Ri hRi => by
            rcases List.mem_singleton.mp hRi with rfl
            refine ⟨⟨List.length_pos_of_ne_nil hrest_ne, ?_⟩, ?_⟩
            · rw [isTPBool_eq_true_iff]
              exact isTriviallyPerfect_of_sublist G hrest_sub htp
            · rw [isModuleBool_eq_true_iff G hrest_sub.subset]
              intro x hx a b ha hb
              have hxU1 : x.1 ∈ U1 := by
                by_contra hnot
                exact hx (List.mem_filter.mpr ⟨x.2, by simpa using hnot⟩)
              obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hxU1
              have ha_ne : a.1 ≠ x.1 := fun h => hx (Subtype.ext h.symm ▸ ha)
              have hb_ne : b.1 ≠ x.1 := fun h => hx (Subtype.ext h.symm ▸ hb)
              exact iff_of_true ((hx_univ a.1 a.2).resolve_left ha_ne)
                ((hx_univ b.1 b.2).resolve_left hb_ne)
          hRdisj := fun i hi j hj => by
            simp only [List.length_reverse, List.length_singleton] at hi hj
            left; omega
          hCRdisj := fun x hx hxr => by
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_cons,
              List.flatten_nil, List.append_nil] at hx hxr
            exact hU1_not_rest x hx hxr
          hadjCR := fun i hi j hj x hx y hy => by
            simp only [List.length_reverse, List.length_singleton] at hi hj
            have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            subst hi0 hj0
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
              List.getD_cons_zero] at hx hy
            obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hx
            have hne : y ≠ x := by intro h; subst h; exact hU1_not_rest _ hx hy
            simp [(Graph.adjBool_eq_true_iff G x y).mpr
              ((hx_univ y (hrest_sub.subset hy)).resolve_left hne)]
          hVfsub := List.nil_sublist cur
          hVfCR := fun _ h => by simp at h
          hcov := fun x hx => by
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_cons,
              List.flatten_nil, List.append_nil]
            by_cases hxU1 : x ∈ U1
            · exact Or.inl hxU1
            · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hx, by simpa using hxU1⟩))
          hadjCVf := fun _ _ _ h => by simp at h
          hnonadjRVf := fun _ _ _ h => by simp at h
          hVfEmpty := fun _ => ⟨by simpa using hrest_le, Or.inl rfl⟩
          hVfNonempty := fun h => (h rfl).elim }
      | some u =>
        have hu_mem : u ∈ rest := List.mem_of_find?_eq_some hfind
        have hu_big : α < (compOf G rest u).length := by
          have := List.find?_some hfind
          simpa using this
        set K1 := compOf G rest u
        set R0 := rest.filter fun v => !K1.contains v
        have hK1_sub_rest : K1.Sublist rest := compOf_sublist G rest u
        have hK1_sub_cur : K1.Sublist cur := hK1_sub_rest.trans hrest_sub
        have hR0_sub_rest : R0.Sublist rest := List.filter_sublist
        have hR0_sub_cur : R0.Sublist cur := hR0_sub_rest.trans hrest_sub
        have hR0_ne : R0 ≠ [] := rest_filter_nonempty G htp hu_mem
        have hK1_lt : K1.length < cur.length :=
          length_sublist_lt_of_not_mem hK1_sub_cur hU1_head_cur
            (fun h => hU1_not_rest _ hU1_head (hK1_sub_rest.subset h))
        have hK1_le_m : K1.length ≤ m := by omega
        have hK1_conn : (inducedVerts G K1).Connected := compOf_connected G hu_mem
        have hK1_tp : IsTriviallyPerfect (inducedVerts G K1) :=
          isTriviallyPerfect_of_sublist G hK1_sub_cur htp
        have hK1_no := antiMatching_le_of_sublist G hK1_sub_cur hno
        obtain ⟨hK1_nil, hK1_spec⟩ :=
          ih K1 hK1_le_m (hnd.sublist hK1_sub_cur) hK1_conn hK1_tp α hK1_no
        have hshift := nodamStep_iterate_shift G α (cur.length - 1) [U1] [R0] K1
        have h_le_step : K1.length ≤ cur.length - 1 := by omega
        have hstep_K1_eq : (nodamStep G α)^[cur.length - 1] ((([], []), []), K1) =
            (nodamStep G α)^[K1.length] ((([], []), []), K1) :=
          nodamStep_iterate_of_le G α ((([], []), []), K1) h_le_step hK1_nil
        have hres_eq : (nodamStep G α)^[cur.length] ((([], []), []), cur) =
            let res1 := (nodamStep G α)^[K1.length] ((([], []), []), K1)
            (((res1.1.1.1 ++ [U1], res1.1.1.2 ++ [R0]), res1.1.2), res1.2) := by
          rw [hstep0, hstep1_eq, hfind, Option.elim_some, hshift, hstep_K1_eq]
        rw [hres_eq]
        dsimp only
        refine ⟨hK1_nil, Or.inr ?_⟩
        have hnonadj_K1_R0 : ∀ a ∈ K1, ∀ b ∈ R0, ¬ G.toSimpleGraph.Adj a b :=
          fun a ha b hb => compOf_nonadj_filter G hu_mem ha hb
        have hU1_not_K1 : ∀ x ∈ U1, x ∉ K1 :=
          fun x hx hxk => hU1_not_rest x hx (hK1_sub_rest.subset hxk)
        have hK1_not_R0 : ∀ x ∈ K1, x ∉ R0 := by
          intro x hx hxr
          have := (List.mem_filter.mp hxr).2
          simp [hx] at this
        have hR0_tp : isTPBool G R0 = true := by
          rw [isTPBool_eq_true_iff]
          exact isTriviallyPerfect_of_sublist G hR0_sub_cur htp
        have hR0_mod : isModuleBool G cur R0 = true := isModuleBool_cur_of_R0 G hu_mem
        rcases hK1_spec with ⟨hC1_nil, hR1_nil, hVf1_eq, hK1_top⟩ | hD1
        · -- Subcase: G[K1] = ⊤, so Cparts = [U1], Rparts = [R0], Vf = K1!
          rw [hC1_nil, hR1_nil, hVf1_eq]
          simp only [List.nil_append, List.reverse_singleton]
          have hK1_ne : K1 ≠ [] := List.ne_nil_of_mem ((mem_compOf_iff G hu_mem).mpr
            ⟨hu_mem, Reachable.refl _⟩)
          have hK1_head : K1.headD 0 ∈ K1 := by
            cases h : K1 with
            | nil => exact (hK1_ne h).elim
            | cons _ _ => exact List.mem_cons_self
          refine {
            hl1 := le_rfl
            hRlen := rfl
            hCsub := fun Ci hCi => by rcases List.mem_singleton.mp hCi with rfl; exact hU1_sub
            hCcrit := fun Ci hCi => by
              rcases List.mem_singleton.mp hCi with rfl
              exact ⟨hU1_pos, hU1_head_cur, fun v hv =>
                univCliqueList_contains_eq_isTrueTwin G hU1_head hv⟩
            hCdisj := fun i hi j hj => by
              simp only [List.length_singleton] at hi hj; left; omega
            hCclq := fun x hx y hy => by
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hx hy
              obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hx
              exact (hx_univ y (hU1_sub.subset hy)).imp Eq.symm id
            hRsub := fun Ri hRi => by rcases List.mem_singleton.mp hRi with rfl; exact hR0_sub_cur
            hRprop := fun Ri hRi => by
              rcases List.mem_singleton.mp hRi with rfl
              exact ⟨⟨List.length_pos_of_ne_nil hR0_ne, hR0_tp⟩, hR0_mod⟩
            hRdisj := fun i hi j hj => by
              simp only [List.length_singleton] at hi hj; left; omega
            hCRdisj := fun x hx hxr => by
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hx hxr
              exact hU1_not_rest x hx (hR0_sub_rest.subset hxr)
            hadjCR := fun i hi j hj x hx y hy => by
              simp only [List.length_singleton] at hi hj
              have hi0 : i = 0 := by omega
              have hj0 : j = 0 := by omega
              subst hi0 hj0
              simp only [List.getD_cons_zero] at hx hy
              obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hx
              have hne : y ≠ x := by
                intro h; subst h; exact hU1_not_rest _ hx (hR0_sub_rest.subset hy)
              simp [(Graph.adjBool_eq_true_iff G x y).mpr
                ((hx_univ y (hR0_sub_cur.subset hy)).resolve_left hne)]
            hVfsub := hK1_sub_cur
            hVfCR := fun x hx => by
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
              exact ⟨fun h => hU1_not_K1 x h hx, hK1_not_R0 x hx⟩
            hcov := fun x hx => by
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
              by_cases hxU1 : x ∈ U1
              · exact Or.inl hxU1
              · have hx_rest : x ∈ rest := List.mem_filter.mpr ⟨hx, by simpa using hxU1⟩
                by_cases hxK1 : x ∈ K1
                · exact Or.inr (Or.inr hxK1)
                · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hx_rest, by simpa using hxK1⟩))
            hadjCVf := fun x hx w hw => by
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hx
              obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hx
              have hne : w ≠ x := by intro h; subst h; exact hU1_not_K1 _ hx hw
              exact (hx_univ w (hK1_sub_cur.subset hw)).resolve_left hne
            hnonadjRVf := fun y hy w hw => by
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hy
              exact fun hadj => hnonadj_K1_R0 w hw y hy hadj.symm
            hVfEmpty := fun h => (hK1_ne h).elim
            hVfNonempty := fun _ => by
              refine ⟨hu_big, hK1_sub_cur.subset hK1_head, fun v hv => ?_⟩
              rw [isTrueTwin_cur_of_K1 G htp hu_mem hK1_head hv]
              split_ifs with hvK1
              · rw [isTrueTwin_K1_top G hK1_top hK1_head hvK1]
                exact List.contains_iff_mem.mpr hvK1
              · exact Bool.eq_false_iff.mpr (fun h => hvK1 (List.contains_iff_mem.mp h)) }
        · -- Subcase: prepend U1 and R0 to hD1!
          set C1 := ((nodamStep G α)^[K1.length] ((([], []), []), K1)).1.1.1.reverse
          set R1 := ((nodamStep G α)^[K1.length] ((([], []), []), K1)).1.1.2.reverse
          set Vf1 := ((nodamStep G α)^[K1.length] ((([], []), []), K1)).1.2
          have hCrev :
              (((nodamStep G α)^[K1.length] ((([], []), []), K1)).1.1.1 ++ [U1]).reverse =
              U1 :: C1 := by
            simp [C1]
          have hRrev :
              (((nodamStep G α)^[K1.length] ((([], []), []), K1)).1.1.2 ++ [R0]).reverse =
              R0 :: R1 := by
            simp [R1]
          rw [hCrev, hRrev]
          have hC1_sub_cur : ∀ Ci ∈ C1, Ci.Sublist cur :=
            fun Ci hCi => (hD1.hCsub Ci hCi).trans hK1_sub_cur
          have hR1_sub_cur : ∀ Ri ∈ R1, Ri.Sublist cur :=
            fun Ri hRi => (hD1.hRsub Ri hRi).trans hK1_sub_cur
          have hVf1_sub_cur : Vf1.Sublist cur := hD1.hVfsub.trans hK1_sub_cur
          have hC1_flat_K1 : ∀ x ∈ C1.flatten, x ∈ K1 := by
            intro x hx
            rcases List.mem_flatten.mp hx with ⟨Ci, hCi, hxin⟩
            exact (hD1.hCsub Ci hCi).subset hxin
          have hR1_flat_K1 : ∀ x ∈ R1.flatten, x ∈ K1 := by
            intro x hx
            rcases List.mem_flatten.mp hx with ⟨Ri, hRi, hxin⟩
            exact (hD1.hRsub Ri hRi).subset hxin
          refine {
            hl1 := by simp
            hRlen := by simp [hD1.hRlen]
            hCsub := fun Ci hCi => by
              rcases List.mem_cons.mp hCi with rfl | hCi'
              · exact hU1_sub
              · exact hC1_sub_cur Ci hCi'
            hCcrit := fun Ci hCi => by
              rcases List.mem_cons.mp hCi with rfl | hCi'
              · exact ⟨hU1_pos, hU1_head_cur, fun v hv =>
                  univCliqueList_contains_eq_isTrueTwin G hU1_head hv⟩
              · obtain ⟨hpos, hhead, htwin⟩ := hD1.hCcrit Ci hCi'
                have hhead_K1 : Ci.headD 0 ∈ K1 := hhead
                refine ⟨hpos, hK1_sub_cur.subset hhead_K1, fun v hv => ?_⟩
                rw [isTrueTwin_cur_of_K1 G htp hu_mem hhead_K1 hv]
                split_ifs with hvK1
                · exact htwin v hvK1
                · exact Bool.eq_false_iff.mpr fun hc =>
                    hvK1 ((hD1.hCsub Ci hCi').subset (List.contains_iff_mem.mp hc))
            hCdisj := fun i hi j hj => by
              simp only [List.length_cons] at hi hj
              rcases i with _ | i <;> rcases j with _ | j
              · left; rfl
              · right
                intro x hx hxj
                simp only [List.getD_cons_zero] at hx
                have hj_lt : j < C1.length := by omega
                have hmem : C1.getD j [] ∈ C1 := by
                  rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
                exact hU1_not_K1 x hx ((hD1.hCsub _ hmem).subset hxj)
              · right
                intro x hx hxj
                simp only [List.getD_cons_zero] at hxj
                have hi_lt : i < C1.length := by omega
                have hmem : C1.getD i [] ∈ C1 := by
                  rw [List.getD_eq_getElem _ _ hi_lt]; exact List.getElem_mem hi_lt
                exact hU1_not_K1 x hxj ((hD1.hCsub _ hmem).subset hx)
              · simp only [List.getD_cons_succ]
                rcases hD1.hCdisj i (by omega) j (by omega) with heq | hdisj
                · left; omega
                · right; exact hdisj
            hCclq := fun x hx y hy => by
              simp only [List.flatten_cons, List.mem_append] at hx hy
              rcases hx with hxU | hx1 <;> rcases hy with hyU | hy1
              · obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hxU
                exact (hx_univ y (hU1_sub.subset hyU)).imp Eq.symm id
              · obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hxU
                exact (hx_univ y (hK1_sub_cur.subset (hC1_flat_K1 y hy1))).imp Eq.symm id
              · obtain ⟨_, hy_univ⟩ := (mem_univCliqueList_iff G).mp hyU
                exact (hy_univ x (hK1_sub_cur.subset (hC1_flat_K1 x hx1))).imp
                  id (fun h => h.symm)
              · exact hD1.hCclq x hx1 y hy1
            hRsub := fun Ri hRi => by
              rcases List.mem_cons.mp hRi with rfl | hRi'
              · exact hR0_sub_cur
              · exact hR1_sub_cur Ri hRi'
            hRprop := fun Ri hRi => by
              rcases List.mem_cons.mp hRi with rfl | hRi'
              · exact ⟨⟨List.length_pos_of_ne_nil hR0_ne, hR0_tp⟩, hR0_mod⟩
              · obtain ⟨⟨hpos, htpR⟩, hmodR⟩ := hD1.hRprop Ri hRi'
                exact ⟨⟨hpos, htpR⟩,
                  isModuleBool_cur_of_K1 G hu_mem (hD1.hRsub Ri hRi') hmodR⟩
            hRdisj := fun i hi j hj => by
              simp only [List.length_cons] at hi hj
              rcases i with _ | i <;> rcases j with _ | j
              · left; rfl
              · right
                intro x hx y hy
                simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy
                have := hD1.hRlen
                have hj_lt : j < R1.length := by omega
                have hmem : R1.getD j [] ∈ R1 := by
                  rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
                have hyK1 : y ∈ K1 := (hD1.hRsub _ hmem).subset hy
                exact ⟨fun heq => hK1_not_R0 y hyK1 (heq ▸ hx),
                  fun hadj => hnonadj_K1_R0 y hyK1 x hx hadj.symm⟩
              · right
                intro x hx y hy
                simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy
                have := hD1.hRlen
                have hi_lt : i < R1.length := by omega
                have hmem : R1.getD i [] ∈ R1 := by
                  rw [List.getD_eq_getElem _ _ hi_lt]; exact List.getElem_mem hi_lt
                have hxK1 : x ∈ K1 := (hD1.hRsub _ hmem).subset hx
                exact ⟨fun heq => hK1_not_R0 x hxK1 (heq ▸ hy), hnonadj_K1_R0 x hxK1 y hy⟩
              · simp only [List.getD_cons_succ]
                rcases hD1.hRdisj i (by omega) j (by omega) with heq | hdisj
                · left; omega
                · right; exact hdisj
            hCRdisj := fun x hx hxr => by
              simp only [List.flatten_cons, List.mem_append] at hx hxr
              rcases hx with hxU | hx1 <;> rcases hxr with hxR0 | hxR1
              · exact hU1_not_rest x hxU (hR0_sub_rest.subset hxR0)
              · exact hU1_not_K1 x hxU (hR1_flat_K1 x hxR1)
              · exact hK1_not_R0 x (hC1_flat_K1 x hx1) hxR0
              · exact hD1.hCRdisj x hx1 hxR1
            hadjCR := fun i hi j hj x hx y hy => by
              simp only [List.length_cons] at hi hj
              rcases i with _ | i <;> rcases j with _ | j
              · simp only [List.getD_cons_zero] at hx hy
                obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hx
                have hne : y ≠ x := by
                  intro h; subst h; exact hU1_not_rest _ hx (hR0_sub_rest.subset hy)
                simp [(Graph.adjBool_eq_true_iff G x y).mpr
                  ((hx_univ y (hR0_sub_cur.subset hy)).resolve_left hne)]
              · simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy
                have := hD1.hRlen
                have hj_lt : j < R1.length := by omega
                have hmem : R1.getD j [] ∈ R1 := by
                  rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
                have hyK1 : y ∈ K1 := (hD1.hRsub _ hmem).subset hy
                obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hx
                have hne : y ≠ x := by intro h; subst h; exact hU1_not_K1 _ hx hyK1
                simp [(Graph.adjBool_eq_true_iff G x y).mpr
                  ((hx_univ y (hK1_sub_cur.subset hyK1)).resolve_left hne)]
              · simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hy
                have hi_lt : i < C1.length := by omega
                have hmem : C1.getD i [] ∈ C1 := by
                  rw [List.getD_eq_getElem _ _ hi_lt]; exact List.getElem_mem hi_lt
                have hxK1 : x ∈ K1 := (hD1.hCsub _ hmem).subset hx
                have hna : ¬ G.toSimpleGraph.Adj x y := hnonadj_K1_R0 x hxK1 y hy
                have hb : G.adjBool x y = false := Bool.eq_false_iff.mpr fun h =>
                  hna ((Graph.adjBool_eq_true_iff G x y).mp h)
                simp [hb]
              · simp only [Nat.succ_le_succ_iff]
                exact hD1.hadjCR i (by omega) j (by omega) x hx y hy
            hVfsub := hVf1_sub_cur
            hVfCR := fun x hx => by
              simp only [List.flatten_cons, List.mem_append, not_or]
              have hxK1 : x ∈ K1 := hD1.hVfsub.subset hx
              obtain ⟨h1, h2⟩ := hD1.hVfCR x hx
              exact ⟨⟨fun h => hU1_not_K1 x h hxK1, h1⟩, ⟨hK1_not_R0 x hxK1, h2⟩⟩
            hcov := fun x hx => by
              simp only [List.flatten_cons, List.mem_append]
              by_cases hxU1 : x ∈ U1
              · exact Or.inl (Or.inl hxU1)
              · have hx_rest : x ∈ rest := List.mem_filter.mpr ⟨hx, by simpa using hxU1⟩
                by_cases hxK1 : x ∈ K1
                · rcases hD1.hcov x hxK1 with hC | hR | hV
                  · exact Or.inl (Or.inr hC)
                  · exact Or.inr (Or.inl (Or.inr hR))
                  · exact Or.inr (Or.inr hV)
                · exact Or.inr (Or.inl (Or.inl
                    (List.mem_filter.mpr ⟨hx_rest, by simpa using hxK1⟩)))
            hadjCVf := fun x hx w hw => by
              simp only [List.flatten_cons, List.mem_append] at hx
              have hwK1 : w ∈ K1 := hD1.hVfsub.subset hw
              rcases hx with hxU | hx1
              · obtain ⟨_, hx_univ⟩ := (mem_univCliqueList_iff G).mp hxU
                have hne : w ≠ x := by intro h; subst h; exact hU1_not_K1 _ hxU hwK1
                exact (hx_univ w (hK1_sub_cur.subset hwK1)).resolve_left hne
              · exact hD1.hadjCVf x hx1 w hw
            hnonadjRVf := fun y hy w hw => by
              simp only [List.flatten_cons, List.mem_append] at hy
              have hwK1 : w ∈ K1 := hD1.hVfsub.subset hw
              rcases hy with hy0 | hy1
              · exact fun hadj => hnonadj_K1_R0 w hwK1 y hy0 hadj.symm
              · exact hD1.hnonadjRVf y hy1 w hw
            hVfEmpty := fun hVf => by
              obtain ⟨hlast_le, hlast_big⟩ := hD1.hVfEmpty hVf
              have hlenR : (R0 :: R1).length - 1 = (R1.length - 1) + 1 := by
                have := hD1.hl1; have := hD1.hRlen; simp; omega
              have hlenC : (U1 :: C1).length - 1 = (C1.length - 1) + 1 := by
                have := hD1.hl1; simp; omega
              refine ⟨?_, Or.inr ?_⟩
              · rw [hlenR, List.getD_cons_succ]; exact hlast_le
              · rw [hlenC, hlenR, List.getD_cons_succ, List.getD_cons_succ]
                rcases hlast_big with hC1_one | hbig
                · have hC1_all : ∀ x ∈ C1.flatten, x ∈ C1.getD 0 [] := by
                    intro x hx
                    rcases List.mem_flatten.mp hx with ⟨Ci, hCi, hxin⟩
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hCi
                    have hj0 : j = 0 := by omega
                    subst hj0
                    rw [List.getD_eq_getElem _ _ hj]; exact hxin
                  have hR1_all : ∀ x ∈ R1.flatten, x ∈ R1.getD 0 [] := by
                    intro x hx
                    rcases List.mem_flatten.mp hx with ⟨Ri, hRi, hxin⟩
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hRi
                    have hj0 : j = 0 := by have := hD1.hRlen; omega
                    subst hj0
                    rw [List.getD_eq_getElem _ _ hj]; exact hxin
                  have hK1_sub_sum : K1.length ≤
                      (C1.getD 0 []).length + (R1.getD 0 []).length := by
                    have hndK : K1.Nodup := hnd.sublist hK1_sub_cur
                    have hsub_u : K1 ⊆ C1.getD 0 [] ++ R1.getD 0 [] := by
                      intro x hx
                      rw [List.mem_append]
                      rcases hD1.hcov x hx with hC | hR | hV
                      · exact Or.inl (hC1_all x hC)
                      · exact Or.inr (hR1_all x hR)
                      · rw [hVf] at hV; simp at hV
                    calc K1.length = K1.toFinset.card :=
                        (List.toFinset_card_of_nodup hndK).symm
                      _ ≤ (C1.getD 0 [] ++ R1.getD 0 []).toFinset.card :=
                        Finset.card_le_card fun x hx =>
                          List.mem_toFinset.mpr (hsub_u (List.mem_toFinset.mp hx))
                      _ ≤ (C1.getD 0 [] ++ R1.getD 0 []).length := List.toFinset_card_le _
                      _ = (C1.getD 0 []).length + (R1.getD 0 []).length := by
                        rw [List.length_append]
                  have h0eq : C1.length - 1 = 0 ∧ R1.length - 1 = 0 := by
                    have := hD1.hRlen; omega
                  rw [h0eq.1, h0eq.2]
                  omega
                · exact hbig
            hVfNonempty := fun hVf => by
              obtain ⟨hα_lt, hhead, htwin⟩ := hD1.hVfNonempty hVf
              have hhead_K1 : Vf1.headD 0 ∈ K1 := hhead
              refine ⟨hα_lt, hK1_sub_cur.subset hhead_K1, fun v hv => ?_⟩
              rw [isTrueTwin_cur_of_K1 G htp hu_mem hhead_K1 hv]
              split_ifs with hvK1
              · exact htwin v hvK1
              · exact Bool.eq_false_iff.mpr fun hc =>
                  hvK1 (hD1.hVfsub.subset (List.contains_iff_mem.mp hc)) }

private theorem le_maximumMatching_of_antiMatching_all (G : Cslib.Complexity.Graph)
    {vs : List ℕ} {r : ℕ} {D : Finset (Sym2 {v : ℕ // v ∈ vs})}
    (hD : IsAntiMatching (inducedVerts G vs) D) (hDcard : r ≤ D.card) :
    r ≤ (compGraph G vs).maximumMatching.length := by
  classical
  let CG := compGraph G vs
  let S : CG.induced.Subgraph := {
    verts :=
      {x : {v : ℕ // v ∈ CG.vertices} | ∃ e ∈ D, (⟨x.1, x.2⟩ : {v // v ∈ vs}) ∈ e}
    Adj := fun x y =>
      s((⟨x.1, x.2⟩ : {v // v ∈ vs}), (⟨y.1, y.2⟩ : {v // v ∈ vs})) ∈ D
    adj_sub := fun {x y} h => by
      have hne : x.1 ≠ y.1 := fun heq =>
        (hD.1 _ h).1 (Sym2.mk_isDiag_iff.mpr (Subtype.ext heq))
      exact (compGraph_adj_iff G x.2 y.2).mpr ⟨hne, (hD.1 _ h).2⟩
    edge_vert := fun {x y} h => ⟨_, h, Sym2.mem_mk_left _ _⟩
    symm := ⟨fun {x y} h => by rwa [Sym2.eq_swap]⟩ }
  have hS_match : S.IsMatching := by
    rintro x ⟨e, heD, hxe⟩
    rcases e with ⟨a, b⟩
    have huniq : ∀ y : {v // v ∈ CG.vertices}, S.Adj x y →
        ∀ z : {v // v ∈ CG.vertices}, S.Adj x z → y = z := by
      intro y hxy z hxz
      let xv : {v // v ∈ vs} := ⟨x.1, x.2⟩
      let yv : {v // v ∈ vs} := ⟨y.1, y.2⟩
      let zv : {v // v ∈ vs} := ⟨z.1, z.2⟩
      have heq_e : s(xv, yv) = s(xv, zv) := by
        by_contra hne
        exact hD.2 hxy hxz hne xv (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      rw [Sym2.eq_iff] at heq_e
      rcases heq_e with ⟨_, hyz⟩ | ⟨hxy', hxz'⟩
      · exact Subtype.ext (congrArg Subtype.val hyz)
      · exact Subtype.ext (congrArg Subtype.val (hxz'.trans hxy'))
    simp only [Sym2.mem_iff] at hxe
    rcases hxe with hx_eq | hx_eq
    · refine ⟨⟨b.1, b.2⟩, ?_, fun y hy => huniq y hy ⟨b.1, b.2⟩ ?_⟩
      · change s(⟨x.1, x.2⟩, b) ∈ D; rw [hx_eq]; exact heD
      · change s(⟨x.1, x.2⟩, b) ∈ D; rw [hx_eq]; exact heD
    · refine ⟨⟨a.1, a.2⟩, ?_, fun y hy => huniq y hy ⟨a.1, a.2⟩ ?_⟩
      · change s(⟨x.1, x.2⟩, a) ∈ D; rw [hx_eq, Sym2.eq_swap]; exact heD
      · change s(⟨x.1, x.2⟩, a) ∈ D; rw [hx_eq, Sym2.eq_swap]; exact heD
  have hcard_eq : D.card ≤ S.edgeSet.ncard := by
    let g : Sym2 {v // v ∈ CG.vertices} → Sym2 {v // v ∈ vs} :=
      Sym2.map fun x => ⟨x.1, x.2⟩
    have hg_inj : Function.Injective g := Sym2.map.injective fun _ _ h =>
      Subtype.ext (Subtype.mk.inj h)
    have hD_sub : (D : Set (Sym2 {v : ℕ // v ∈ vs})) ⊆ g '' S.edgeSet := by
      intro e he
      rcases e with ⟨a, b⟩
      refine ⟨s(⟨a.1, a.2⟩, ⟨b.1, b.2⟩), he, ?_⟩
      simp [g, Sym2.map_mk]
    calc D.card = (D : Set _).ncard := (Set.ncard_coe_finset D).symm
      _ ≤ (g '' S.edgeSet).ncard := Set.ncard_le_ncard hD_sub (Set.toFinite _)
      _ = S.edgeSet.ncard := Set.ncard_image_of_injective _ hg_inj
  exact (hDcard.trans hcard_eq).trans (Graph.maximumMatching_cardinality CG S hS_match)

private theorem exists_antiMatching_of_maximumMatching_all (G : Cslib.Complexity.Graph)
    (vs : List ℕ) :
    ∃ D : Finset (Sym2 {v : ℕ // v ∈ vs}),
      IsAntiMatching (inducedVerts G vs) D ∧
      D.card = (compGraph G vs).maximumMatching.length := by
  classical
  let CG := compGraph G vs
  have hmatch : CG.maximumMatchingSubgraph.IsMatching :=
    (Graph.maximumMatchingSubgraph_isMaximumMatching CG).1
  let pos := CG.maximumMatchingPositions
  have hpos_len : pos.length = CG.maximumMatching.length := by
    simp [pos, Graph.maximumMatching, Graph.edgesAtPositions]
  have hpos_nd : pos.Nodup := Graph.nodup_maximumMatchingPositions CG
  have hpos_in_sub :
      ∀ i ∈ pos, i ∈ Graph.positions CG.maximumMatchingSubgraph := fun i hi => by
    have hlt : ∀ j ∈ pos.toFinset, j < CG.edgeList.length := fun _ hj =>
      Graph.maximumMatchingPositions_lt (List.mem_toFinset.mp hj)
    rw [Graph.maximumMatchingSubgraph, Graph.positions_matchingOfPositions hlt]
    exact List.mem_toFinset.mpr hi
  have hedge_info : ∀ i ∈ pos,
      let e := CG.edgeList.getD i (0, 0)
      e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2 ∧ ¬ G.toSimpleGraph.Adj e.1 e.2 := by
    intro i hi
    have he_mem : CG.edgeList.getD i (0, 0) ∈ CG.maximumMatching :=
      List.mem_map.mpr ⟨i, hi, rfl⟩
    obtain ⟨he_edges, hne, h1M, h2M⟩ := Graph.of_mem_maximumMatching he_mem
    have hadj : CG.toSimpleGraph.Adj (CG.edgeList.getD i (0, 0)).1
        (CG.edgeList.getD i (0, 0)).2 :=
      Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl he_edges⟩
    exact ⟨h1M, h2M, hne, ((compGraph_adj_iff G h1M h2M).mp hadj).2⟩
  let f : {i // i ∈ pos.toFinset} → Sym2 {v : ℕ // v ∈ vs} := fun ⟨i, hi⟩ =>
    let hi' := List.mem_toFinset.mp hi
    let e := CG.edgeList.getD i (0, 0)
    s(⟨e.1, (hedge_info i hi').1⟩, ⟨e.2, (hedge_info i hi').2.1⟩)
  let D : Finset (Sym2 {v : ℕ // v ∈ vs}) := pos.toFinset.attach.image f
  have hdisj_pos : ∀ i ∈ pos, ∀ j ∈ pos, i ≠ j →
      let ei := CG.edgeList.getD i (0, 0)
      let ej := CG.edgeList.getD j (0, 0)
      ei.1 ≠ ej.1 ∧ ei.1 ≠ ej.2 ∧ ei.2 ≠ ej.1 ∧ ei.2 ≠ ej.2 := by
    intro i hi j hj hne
    have hpi := hpos_in_sub i hi
    have hpj := hpos_in_sub j hj
    have hinfo_i := hedge_info i hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at heq
    · exact hne (Graph.positions_unique hmatch _ hinfo_i.1 i hpi j hpj
        (by simp [Graph.incident]) (by simp [Graph.incident, ← heq]))
    · exact hne (Graph.positions_unique hmatch _ hinfo_i.1 i hpi j hpj
        (by simp [Graph.incident]) (by simp [Graph.incident, ← heq]))
    · exact hne (Graph.positions_unique hmatch _ hinfo_i.2.1 i hpi j hpj
        (by simp [Graph.incident]) (by simp [Graph.incident, ← heq]))
    · exact hne (Graph.positions_unique hmatch _ hinfo_i.2.1 i hpi j hpj
        (by simp [Graph.incident]) (by simp [Graph.incident, ← heq]))
  have hf_inj : Function.Injective f := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne
    have hne' : i ≠ j := fun h => hne (Subtype.ext h)
    have hdisj := hdisj_pos i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) hne'
    simp only [f, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hdisj.1 h1
    · exact hdisj.2.1 h1
  refine ⟨D, ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
    refine ⟨?_, (hedge_info i (List.mem_toFinset.mp hi)).2.2.2⟩
    simp only [f, Sym2.mk_isDiag_iff, Subtype.mk.injEq]
    exact (hedge_info i (List.mem_toFinset.mp hi)).2.2.1
  · rcases Finset.mem_image.mp he₁ with ⟨⟨i, hi⟩, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨j, hj⟩, _, rfl⟩
    have hij : i ≠ j := fun h =>
      hne (congrArg f
        (show (⟨i, hi⟩ : {x // x ∈ pos.toFinset}) = ⟨j, hj⟩ from Subtype.ext h))
    have hdisj := hdisj_pos i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) hij
    simp only [f, Sym2.mem_iff] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hdisj.1 (congrArg Subtype.val h)
    · exact hdisj.2.1 (congrArg Subtype.val h)
    · exact hdisj.2.2.1 (congrArg Subtype.val h)
    · exact hdisj.2.2.2 (congrArg Subtype.val h)
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach,
      List.toFinset_card_of_nodup hpos_nd, hpos_len]

/-- **Lemma 5 (correctness of the parameterized algorithm)** (`lem:nodam`):
For any connected trivially perfect graph `inducedVerts G vs` (`vs.Nodup`) with no `(α + 1)`-sized
anti-matching, `nodamCombAux G vs α` returns `none` iff `inducedVerts G vs = ⊤`, and otherwise
returns `some ((Cparts, Rparts), Vf)` satisfying `isValidComb` and yielding a genuine `CombDecomp`
with `D.Vp = ∅`, `D.Vf = U_last`, `C ∪ R ∪ U_last = Set.univ`, `|R| ≤ 4α`
when `U_last = ∅`, and `IsCriticalClique _ U_last ∧ |R| ≤ α` when `U_last ≠ ∅`. -/
theorem lem_nodam_comb_correct (G : Cslib.Complexity.Graph) {vs : List ℕ} (hnd : vs.Nodup)
    (hconn : (inducedVerts G vs).Connected) (htp : IsTriviallyPerfect (inducedVerts G vs))
    {α : ℕ}
    (hno : ∀ D : Finset (Sym2 {v : ℕ // v ∈ vs}), IsAntiMatching (inducedVerts G vs) D →
      D.card ≤ α) :
    (nodamCombAux G vs α = none ↔ inducedVerts G vs = ⊤) ∧
    (∀ Cparts Rparts Vf,
      nodamCombAux G vs α = some ((Cparts, Rparts), Vf) →
      (∀ Ci ∈ Cparts, Ci.Sublist vs) ∧
      (∀ Ri ∈ Rparts, Ri.Sublist vs) ∧
      Vf.Sublist vs ∧
      isValidComb G vs Cparts Rparts [] Vf = true ∧
      let C : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Cparts.flatten}
      let R : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Rparts.flatten}
      let U_last : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Vf}
      ∃ D : CombDecomp (inducedVerts G vs) C R,
        C ∪ R ∪ U_last = Set.univ ∧
        Disjoint (C ∪ R) U_last ∧
        D.Vp = ∅ ∧ D.Vf = U_last ∧
        (U_last = ∅ → R.ncard ≤ 4 * α) ∧
        (U_last.Nonempty → IsCriticalClique (inducedVerts G vs) U_last ∧ R.ncard ≤ α)) := by
  obtain ⟨_, hspec⟩ := nodamCombAux_spec_aux G vs.length vs le_rfl hnd hconn htp α hno
  set res := (nodamStep G α)^[vs.length] ((([], []), []), vs)
  constructor
  · rw [nodamCombAux_eq]
    change (if res.1.1.1.isEmpty then none
      else some ((res.1.1.1.reverse, res.1.1.2.reverse), res.1.2)) = none ↔
      inducedVerts G vs = ⊤
    rcases hspec with ⟨hCr, _, _, htop⟩ | hD
    · simp [hCr, htop]
    · have hne : res.1.1.1.isEmpty = false := by
        cases h : res.1.1.1 with
        | nil => have := hD.hl1; simp [h] at this
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro htop
      have hC_sub : ∀ Ci ∈ res.1.1.1.reverse, Ci.Sublist vs := hD.hCsub
      have hC_pos : 1 ≤ res.1.1.1.reverse.length := hD.hl1
      have hC0_mem : res.1.1.1.reverse.getD 0 [] ∈ res.1.1.1.reverse := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      obtain ⟨hpos0, hhead0, _⟩ := hD.hCcrit _ hC0_mem
      have hR0_mem : res.1.1.2.reverse.getD 0 [] ∈ res.1.1.2.reverse := by
        have := hD.hRlen
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      obtain ⟨⟨hposR0, _⟩, _⟩ := hD.hRprop _ hR0_mem
      have hC0_ne : res.1.1.1.reverse.getD 0 [] ≠ [] := List.ne_nil_of_length_pos hpos0
      have hR0_ne : res.1.1.2.reverse.getD 0 [] ≠ [] := List.ne_nil_of_length_pos hposR0
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hC0_ne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hR0_ne
      have hxC : x ∈ res.1.1.1.reverse.flatten := List.mem_flatten.mpr ⟨_, hC0_mem, hx⟩
      have hyR : y ∈ res.1.1.2.reverse.flatten := List.mem_flatten.mpr ⟨_, hR0_mem, hy⟩
      have hxvs : x ∈ vs := (hC_sub _ hC0_mem).subset hx
      have hyvs : y ∈ vs := (hD.hRsub _ hR0_mem).subset hy
      have hne_xy : x ≠ y := fun h => hD.hCRdisj x hxC (h ▸ hyR)
      have hadj : (inducedVerts G vs).Adj ⟨x, hxvs⟩ ⟨y, hyvs⟩ := by
        rw [htop]; exact fun h => hne_xy (congrArg Subtype.val h)
      have hRlen : res.1.1.2.reverse.length = res.1.1.1.reverse.length := hD.hRlen
      have htwin := (hD.hCcrit _ hC0_mem).2.2 y hyvs
      have hmem_twin :
          isTrueTwin G vs ((res.1.1.1.reverse.getD 0 []).headD 0) y = true := by
        rw [isTrueTwin_eq_true_iff G hhead0 hyvs]
        ext ⟨w, hw⟩
        simp only [mem_closedNeighborSet, Subtype.ext_iff]
        constructor <;> intro _
        · by_cases hwy : w = y
          · exact Or.inl hwy
          · right; rw [inducedVerts_adj]; change (inducedVerts G vs).Adj ⟨y, hyvs⟩ ⟨w, hw⟩
            rw [htop]; exact fun h => hwy (congrArg Subtype.val h).symm
        · by_cases hwh : w = (res.1.1.1.reverse.getD 0 []).headD 0
          · exact Or.inl hwh
          · right; rw [inducedVerts_adj]
            change (inducedVerts G vs).Adj
              ⟨(res.1.1.1.reverse.getD 0 []).headD 0, hhead0⟩ ⟨w, hw⟩
            rw [htop]; exact fun h => hwh (congrArg Subtype.val h).symm
      rw [hmem_twin] at htwin
      have hyC0 : y ∈ res.1.1.1.reverse.getD 0 [] := List.contains_iff_mem.mp htwin
      exact hD.hCRdisj y (List.mem_flatten.mpr ⟨_, hC0_mem, hyC0⟩) hyR
  · intro Cparts Rparts Vf hsome
    rw [nodamCombAux_eq] at hsome
    change (if res.1.1.1.isEmpty then none
      else some ((res.1.1.1.reverse, res.1.1.2.reverse), res.1.2)) =
      some ((Cparts, Rparts), Vf) at hsome
    rcases hspec with ⟨hCr, _, _, _⟩ | hD
    · simp [hCr] at hsome
    · have hne : res.1.1.1.isEmpty = false := by
        cases h : res.1.1.1 with
        | nil => have := hD.hl1; simp [h] at this
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hsome
      injection hsome with hsome'
      obtain ⟨hpair, rfl⟩ := Prod.mk.inj hsome'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hvalid : isValidComb G vs res.1.1.1.reverse res.1.1.2.reverse [] res.1.2 = true :=
        isValidComb_of G vs _ _ [] _ hD.hl1 hD.hRlen hD.hCcrit hD.hCdisj hD.hCclq
          hD.hRprop hD.hRdisj hD.hCRdisj hD.hadjCR
          (fun _ h => by simp at h)
          (fun _ h => by simp at h)
          hD.hVfCR
          (fun x hx w hw => by
            rcases hD.hcov w hw with hC | hR | hV
            · exact Or.inl (Or.inl hC)
            · exact Or.inl (Or.inr hR)
            · right; simp [hV,
                (Graph.adjBool_eq_true_iff G x w).mpr (hD.hadjCVf x hx w hV)])
          (fun y hy w hw => by
            rcases hD.hcov w hw with hC | hR | hV
            · exact Or.inl (Or.inl hC)
            · exact Or.inl (Or.inr hR)
            · right
              have hna := hD.hnonadjRVf y hy w hV
              have hb : G.adjBool y w = false :=
                Bool.eq_false_iff.mpr fun h => hna ((Graph.adjBool_eq_true_iff G y w).mp h)
              simp [hb])
      refine ⟨hD.hCsub, hD.hRsub, hD.hVfsub, hvalid, ?_⟩
      intro C R U_last
      obtain ⟨D, hDl, hDCpart, hDRpart, _, _⟩ :=
        combDecomp_of_isValidComb G hnd hD.hCsub hD.hRsub hvalid
      have huniv : C ∪ R ∪ U_last = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true, Set.mem_union, C, R, U_last, Set.mem_ofPred_eq]
        rcases hD.hcov x.1 x.2 with hC | hR | hV
        · exact Or.inl (Or.inl hC)
        · exact Or.inl (Or.inr hR)
        · exact Or.inr hV
      have hdisj : Disjoint (C ∪ R) U_last := by
        rw [Set.disjoint_left]
        rintro x (hxC | hxR) hxU
        · exact (hD.hVfCR x.1 hxU).1 hxC
        · exact (hD.hVfCR x.1 hxU).2 hxR
      have hVp : D.Vp = ∅ := by
        ext w
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hw
        obtain ⟨y₀, hy₀⟩ := D.Rpart_nonempty ⟨0, by have := D.hl; omega⟩
        have hy₀R : y₀ ∈ R := D.Rpart_subset _ hy₀
        have hmem : w ∈ {z | z ∉ C ∪ R ∧ (inducedVerts G vs).Adj y₀ z} := by
          rw [D.ext_R y₀ hy₀R]; exact hw
        have hwU : w ∈ U_last :=
          (huniv ▸ Set.mem_univ w : w ∈ C ∪ R ∪ U_last).resolve_left hmem.1
        exact hD.hnonadjRVf y₀.1 hy₀R w.1 hwU hmem.2
      have hVf : D.Vf = U_last := by
        ext w
        obtain ⟨u₀, hu₀⟩ :=
          isCriticalClique_iff_exists_eq.mp (D.Cpart_crit ⟨0, by have := D.hl; omega⟩)
        have hu₀C : u₀ ∈ C := D.Cpart_subset _ (by rw [hu₀]; rfl)
        constructor
        · intro hw
          have hmem : w ∈ {z | z ∉ C ∪ R ∧ (inducedVerts G vs).Adj u₀ z} := by
            rw [D.ext_C u₀ hu₀C]; exact Or.inr hw
          exact (huniv ▸ Set.mem_univ w : w ∈ C ∪ R ∪ U_last).resolve_left hmem.1
        · intro hw
          have hwCR : w ∉ C ∪ R := fun h => Set.disjoint_left.mp hdisj h hw
          have hmem : w ∈ {z | z ∉ C ∪ R ∧ (inducedVerts G vs).Adj u₀ z} :=
            ⟨hwCR, hD.hadjCVf u₀.1 hu₀C w.1 hw⟩
          rw [D.ext_C u₀ hu₀C, hVp, Set.empty_union] at hmem
          exact hmem
      refine ⟨D, huniv, hdisj, hVp, hVf, ?_, ?_⟩
      · intro hUl_emp
        have hVf_nil : res.1.2 = [] := by
          by_contra hne'
          obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne'
          have hwU : (⟨w, hD.hVfsub.subset hw⟩ : {v // v ∈ vs}) ∈ U_last := hw
          rw [hUl_emp] at hwU; exact hwU
        obtain ⟨hlast_le, hlast_big⟩ := hD.hVfEmpty hVf_nil
        let Cparts' := res.1.1.1.reverse
        let Rparts' := res.1.1.2.reverse
        let last : Fin D.l := ⟨D.l - 1, by have := D.hl; omega⟩
        have hRlast_ncard : (D.Rpart last).ncard ≤ 3 * α := by
          have hset : D.Rpart last =
              {x : {v // v ∈ vs} | x.1 ∈ Rparts'.getD (Rparts'.length - 1) []} := by
            ext x
            rw [hDRpart last x]
            simp [last, hDl, hD.hRlen, Rparts']
          have hsub_last : (Rparts'.getD (Rparts'.length - 1) []).Sublist vs := by
            have hlt : Rparts'.length - 1 < Rparts'.length := by
              have := hD.hl1; rw [hD.hRlen]; omega
            rw [List.getD_eq_getElem _ _ hlt]
            exact hD.hRsub _ (List.getElem_mem hlt)
          rw [hset, ncard_sublist_eq_length hsub_last hnd]
          exact hlast_le
        rcases hlast_big with hC1_one | hbig
        · have hR_eq : R = D.Rpart last := by
            ext v
            have hmem : v ∈ R ↔ ∃ i, v ∈ D.Rpart i :=
              (Set.ext_iff.mp D.R_eq v).trans Set.mem_iUnion
            rw [hmem]
            refine ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨last, h⟩⟩
            have heq : i = last := by
              ext; simp only [last]; have := i.isLt; omega
            exact heq ▸ hi
          rw [hR_eq]; omega
        · let Rprev : Set {v // v ∈ vs} := ⋃ (i : Fin D.l) (_ : i < last), D.Rpart i
          let Slast : Set {v // v ∈ vs} := D.Cpart last ∪ D.Rpart last
          have hClast_set : D.Cpart last =
              {x : {v // v ∈ vs} | x.1 ∈ Cparts'.getD (Cparts'.length - 1) []} := by
            ext x; rw [hDCpart last x]; simp [last, hDl, Cparts']
          have hRlast_set : D.Rpart last =
              {x : {v // v ∈ vs} | x.1 ∈ Rparts'.getD (Rparts'.length - 1) []} := by
            ext x; rw [hDRpart last x]; simp [last, hDl, hD.hRlen, Rparts']
          have hsub_Clast : (Cparts'.getD (Cparts'.length - 1) []).Sublist vs := by
            have hlt : Cparts'.length - 1 < Cparts'.length := by
              have := hD.hl1; dsimp only [Cparts']; omega
            rw [List.getD_eq_getElem _ _ hlt]; exact hD.hCsub _ (List.getElem_mem hlt)
          have hsub_Rlast : (Rparts'.getD (Rparts'.length - 1) []).Sublist vs := by
            have hlt : Rparts'.length - 1 < Rparts'.length := by
              have := hD.hl1; rw [hD.hRlen]; omega
            rw [List.getD_eq_getElem _ _ hlt]; exact hD.hRsub _ (List.getElem_mem hlt)
          have hdisj_CR_last : Disjoint (D.Cpart last) (D.Rpart last) :=
            Set.disjoint_left.mpr fun x hxC hxR =>
              Set.disjoint_left.mp D.disj_CR (D.Cpart_subset last hxC) (D.Rpart_subset last hxR)
          have hbig' : α < Slast.ncard := by
            rw [Set.ncard_union_eq hdisj_CR_last, hClast_set, hRlast_set,
              ncard_sublist_eq_length hsub_Clast hnd, ncard_sublist_eq_length hsub_Rlast hnd]
            exact hbig
          have hdisj_RS : Disjoint Rprev Slast := by
            rw [Set.disjoint_left]
            intro v hvR hvS
            simp only [Rprev, Set.mem_iUnion, exists_prop] at hvR
            rcases hvR with ⟨i, hi, hvi⟩
            rcases hvS with hvC | hvR'
            · exact Set.disjoint_left.mp D.disj_CR (D.Cpart_subset last hvC) (D.Rpart_subset i hvi)
            · exact Set.disjoint_left.mp (D.Rpart_disj (ne_of_lt hi)) hvi hvR'
          have hnonadj_RS : ∀ a ∈ Rprev, ∀ b ∈ Slast, ¬ (inducedVerts G vs).Adj a b := by
            intro a ha b hb hab
            simp only [Rprev, Set.mem_iUnion, exists_prop] at ha
            rcases ha with ⟨i, hi, hai⟩
            rcases hb with hbC | hbR
            · exact not_le_of_gt hi ((D.adj_C_R last b hbC i a hai).mp hab.symm)
            · exact D.Rpart_nonadj (ne_of_lt hi) a hai b hbR hab
          have hRprev_le : Rprev.ncard ≤ α := by
            by_contra hgt; push Not at hgt
            obtain ⟨M, hMam, _, hMcard⟩ :=
              exists_antiMatching_of_disjoint_nonadj hdisj_RS hnonadj_RS hgt hbig'
            have := hno M hMam; omega
          have hR_sub : R ⊆ Rprev ∪ D.Rpart last := by
            intro v hv
            have hv' := (Set.ext_iff.mp D.R_eq v).mp hv
            rcases Set.mem_iUnion.mp hv' with ⟨i, hi⟩
            by_cases hlt : i < last
            · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hi⟩⟩)
            · have heq : i = last := by
                ext; simp [last]; have := i.isLt; simp [Fin.lt_def, last] at hlt; omega
              exact Or.inr (heq ▸ hi)
          have h1 := (Set.ncard_le_ncard hR_sub).trans (Set.ncard_union_le Rprev (D.Rpart last))
          omega
      · intro hUl_ne
        have hVf_ne : res.1.2 ≠ [] := by
          intro hnil
          rcases hUl_ne with ⟨w, hw⟩
          have hw' : w.1 ∈ res.1.2 := hw
          rw [hnil] at hw'; simp at hw'
        obtain ⟨hα_lt, hhead, htwin⟩ := hD.hVfNonempty hVf_ne
        have hcrit : IsCriticalClique (inducedVerts G vs) U_last := by
          rw [isCriticalClique_iff_exists_eq]
          refine ⟨⟨res.1.2.headD 0, hhead⟩, ?_⟩
          ext ⟨v, hv⟩
          simp only [U_last, Set.mem_ofPred_eq, mem_criticalCliqueOf]
          have := htwin v hv
          rw [← List.contains_iff_mem, this, isTrueTwin_eq_true_iff G hhead hv]
        have hU_big : α < U_last.ncard := by
          have : U_last.ncard = res.1.2.length := ncard_sublist_eq_length hD.hVfsub hnd
          omega
        refine ⟨hcrit, ?_⟩
        by_contra hgt; push Not at hgt
        have hdisj_RU : Disjoint R U_last :=
          Set.disjoint_left.mpr fun _ hr hu => Set.disjoint_left.mp hdisj (Or.inr hr) hu
        have hnonadj_RU : ∀ a ∈ R, ∀ b ∈ U_last, ¬ (inducedVerts G vs).Adj a b :=
          fun a ha b hb => hD.hnonadjRVf a.1 ha b.1 hb
        obtain ⟨M, hMam, _, hMcard⟩ :=
          exists_antiMatching_of_disjoint_nonadj hdisj_RU hnonadj_RU hgt hU_big
        have := hno M hMam; omega

/-- **Lemma 5 (complete constructive polynomial-time version)** (`lem:nodam`):
Given a connected trivially perfect graph `inducedVerts G vs` (`vs.Nodup`), let
`α = (compGraph G vs).maximumMatching.length`. Then:
1. `α` is the exact size of a maximum anti-matching of `inducedVerts G vs`.
2. `nodamComb G vs` runs in polynomial time (`lem_nodam_polyTime`) and computes either `none`
   (iff `inducedVerts G vs = ⊤`) or `some ((Cparts, Rparts), Vf)` representing a valid comb
   `(C, R)` and terminal critical clique `U_last = V_f` satisfying `lem_nodam_repaired`. -/
theorem lem_nodam_poly (G : Cslib.Complexity.Graph) {vs : List ℕ} (hnd : vs.Nodup)
    (hconn : (inducedVerts G vs).Connected) (htp : IsTriviallyPerfect (inducedVerts G vs)) :
    let α := (compGraph G vs).maximumMatching.length
    (∀ D : Finset (Sym2 {v : ℕ // v ∈ vs}),
      IsAntiMatching (inducedVerts G vs) D → D.card ≤ α) ∧
    (∃ D : Finset (Sym2 {v : ℕ // v ∈ vs}),
      IsAntiMatching (inducedVerts G vs) D ∧ D.card = α) ∧
    (nodamComb G vs = none ↔ inducedVerts G vs = ⊤) ∧
    (∀ Cparts Rparts Vf,
      nodamComb G vs = some ((Cparts, Rparts), Vf) →
      (∀ Ci ∈ Cparts, Ci.Sublist vs) ∧
      (∀ Ri ∈ Rparts, Ri.Sublist vs) ∧
      Vf.Sublist vs ∧
      isValidComb G vs Cparts Rparts [] Vf = true ∧
      let C : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Cparts.flatten}
      let R : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Rparts.flatten}
      let U_last : Set {v : ℕ // v ∈ vs} := {x | x.1 ∈ Vf}
      ∃ D : CombDecomp (inducedVerts G vs) C R,
        C ∪ R ∪ U_last = Set.univ ∧
        Disjoint (C ∪ R) U_last ∧
        D.Vp = ∅ ∧ D.Vf = U_last ∧
        (U_last = ∅ → R.ncard ≤ 4 * α) ∧
        (U_last.Nonempty → IsCriticalClique (inducedVerts G vs) U_last ∧ R.ncard ≤ α)) := by
  intro α
  have hno : ∀ D : Finset (Sym2 {v : ℕ // v ∈ vs}),
      IsAntiMatching (inducedVerts G vs) D → D.card ≤ α :=
    fun D hD => le_maximumMatching_of_antiMatching_all G hD le_rfl
  have hex : ∃ D : Finset (Sym2 {v : ℕ // v ∈ vs}),
      IsAntiMatching (inducedVerts G vs) D ∧ D.card = α :=
    exists_antiMatching_of_maximumMatching_all G vs
  obtain ⟨hnone, hsome⟩ := lem_nodam_comb_correct G hnd hconn htp hno
  exact ⟨hno, hex, hnone, hsome⟩

end Papers.arxiv_2306_16899

end
