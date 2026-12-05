module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseHPhase1

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Phase 2: Even Subtree `S_even` and Off-Spine Depth Bound `≤ d`

Given a rainbow `T`-copy `S` in `quotientHost ((T, caseHCoreMap k d path juncs rays), x)`, this
module proves:
1. The induced subgraph `S_even` on the even vertices `{u : S.verts | u.1.1 % 2 = 0}` is a tree.
2. Letting `a0` and `aL` be the unique cross-edge targets of `{path[i0 - 1], path[i0]}` and
   `{path[i0 + L + 1], path[i0 + L]}`, and `P_even := hS_even_tree.uniquePath a0 aL`, every
   off-spine branch `hS_even_tree.sector u w` (`u ∈ P_even.support`, `w ∉ P_even.support`) has
   depth `≤ d` from `u`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section CaseHPhase2

private theorem iso_isRayNbrLen_card {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (a : ℕ)
    [DecidablePred fun p : V × V => IsRayNbrLen G p.1 p.2 a]
    [DecidablePred fun p : W × W => IsRayNbrLen H p.1 p.2 a] :
    (Finset.univ.filter fun p : V × V => IsRayNbrLen G p.1 p.2 a).card =
    (Finset.univ.filter fun p : W × W => IsRayNbrLen H p.1 p.2 a).card :=
  Finset.card_bij (fun p _ => (e p.1, e p.2))
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (iso_isRayNbrLen e p.1 p.2 a).mpr (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h => Prod.ext (e.injective (congrArg Prod.fst h))
      (e.injective (congrArg Prod.snd h)))
    (fun q hq => ⟨(e.symm q.1, e.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (iso_isRayNbrLen e.symm q.1 q.2 a).mpr (Finset.mem_filter.mp hq).2⟩,
      Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩)

private theorem no_pair_outside_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (a : ℕ)
    {Out : W → Prop} {f : (w : W) → Out w → V}
    (hf_inj : ∀ w₁ h₁ w₂ h₂, f w₁ h₁ = f w₂ h₂ → w₁ = w₂)
    (hray_out : ∀ u w, IsRayNbrLen H u w a → Out u ∧ Out w)
    (hpres : ∀ u w (hu : Out u) (hw : Out w),
      IsRayNbrLen H u w a → IsRayNbrLen G (f u hu) (f w hw) a)
    {u w : V} (hu_out : ∀ t (ht : Out t), u ≠ f t ht) :
    ¬IsRayNbrLen G u w a := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  intro hrayG
  let RG : Finset (V × V) := Finset.univ.filter fun p => IsRayNbrLen G p.1 p.2 a
  let RH : Finset (W × W) := Finset.univ.filter fun p => IsRayNbrLen H p.1 p.2 a
  have hcard : RG.card = RH.card := iso_isRayNbrLen_card e a
  let imgR : Finset (V × V) := RH.attach.image fun ⟨q, hq⟩ =>
    let ho := hray_out q.1 q.2 (Finset.mem_filter.mp hq).2
    (f q.1 ho.1, f q.2 ho.2)
  have himg_sub : imgR ⊆ RG := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, _, rfl⟩
    have hrq := (Finset.mem_filter.mp hq).2
    have ho := hray_out q.1 q.2 hrq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpres q.1 q.2 ho.1 ho.2 hrq⟩
  have himg_card : imgR.card = RH.card := by
    rw [Finset.card_image_of_injective _ (fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h => by
      have ho1 := hray_out q₁.1 q₁.2 (Finset.mem_filter.mp hq₁).2
      have ho2 := hray_out q₂.1 q₂.2 (Finset.mem_filter.mp hq₂).2
      exact Subtype.ext (Prod.ext (hf_inj _ ho1.1 _ ho2.1 (congrArg Prod.fst h))
        (hf_inj _ ho1.2 _ ho2.2 (congrArg Prod.snd h)))), Finset.card_attach]
  have himg_eq : imgR = RG := Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have huw_in : (u, w) ∈ imgR := by
    rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrayG⟩
  rcases Finset.mem_image.mp huw_in with ⟨⟨q, hq⟩, _, heq⟩
  have ho := hray_out q.1 q.2 (Finset.mem_filter.mp hq).2
  exact hu_out q.1 ho.1 (congrArg Prod.fst heq).symm

private theorem caseH_even_tree_aux {T Q : Graph} {coreMap : List (ℕ × ℕ)}
    (hspec : QuotientCoreSpec T Q coreMap) {x : CpHomInstance}
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    (hS_tree : S.coe.IsTree)
    (hC_tree :
      (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ coreVerts coreMap}).IsTree)
    (hC_nonempty : ∃ v : {u // u ∈ T.vertices}, v.1 ∈ coreVerts coreMap)
    (embOdd : {t : {v // v ∈ T.vertices} // t.1 ∉ coreVerts coreMap} → S.verts)
    (hembOdd_val : ∀ t, (embOdd t).1.1 = 2 * t.1.1 + 1)
    (hembOdd_inj : Function.Injective embOdd)
    (hodd_eq_emb : ∀ u : S.verts, u.1.1 % 2 = 1 →
      ∃ t : {t : {v // v ∈ T.vertices} // t.1 ∉ coreVerts coreMap}, u = embOdd t) :
    (S.coe.induce {u : S.verts | u.1.1 % 2 = 0}).IsTree := by
  classical
  let C := coreVerts coreMap
  let NonCore := {t : {v // v ∈ T.vertices} // t.1 ∉ C}
  let EvenV := {u : S.verts // u.1.1 % 2 = 0}
  let S_even : SimpleGraph EvenV := S.coe.induce {u : S.verts | u.1.1 % 2 = 0}
  let embEven : S_even ↪g S.coe := SimpleGraph.Embedding.induce (G := S.coe) _
  have hIsoE : S.coe ≃g T.induced := Classical.choice hIso
  have hSev_acyc : S_even.IsAcyclic := by
    intro u p hp
    exact hS_tree.2 (p.map embEven.toHom) (by
      rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
      refine ⟨?_, fun hnil => hp.2.1 (by cases p <;> simp at hnil ⊢), ?_⟩
      · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
        exact hp.1.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
      · rw [SimpleGraph.Walk.support_map]
        cases hsp : p.support with
        | nil => exact absurd hsp (SimpleGraph.Walk.support_ne_nil p)
        | cons a l =>
          rw [hsp] at hp
          exact hp.2.2.map embEven.injective)
  have hEvenV_card : Fintype.card EvenV =
      Fintype.card {v : {u // u ∈ T.vertices} // v.1 ∈ C} := by
    have hS_tot : Fintype.card S.verts = Fintype.card {v // v ∈ T.vertices} :=
      Fintype.card_congr hIsoE.toEquiv
    have hS_sp := (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S.verts))
      (p := fun u : S.verts => u.1.1 % 2 = 0)).symm
    have hT_sp := (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {v // v ∈ T.vertices}))
      (p := fun t : {v // v ∈ T.vertices} => t.1 ∈ C)).symm
    have hOdd_eq : (Finset.univ.filter fun u : S.verts => ¬u.1.1 % 2 = 0).card =
        (Finset.univ.filter fun t : {v // v ∈ T.vertices} => t.1 ∉ C).card := by
      refine Finset.card_bij
        (fun u hu =>
          (hodd_eq_emb u (by have := (Finset.mem_filter.mp hu).2; omega)).choose.1)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hodd_eq_emb u (by have := (Finset.mem_filter.mp hu).2; omega)).choose.2⟩)
        (fun u₁ hu₁ u₂ hu₂ heq => by
          have h1 := (hodd_eq_emb u₁ (by have := (Finset.mem_filter.mp hu₁).2; omega)).choose_spec
          have h2 := (hodd_eq_emb u₂ (by have := (Finset.mem_filter.mp hu₂).2; omega)).choose_spec
          rw [h1, h2]; congr 1; exact Subtype.ext heq)
        (fun t ht => by
          have htn := (Finset.mem_filter.mp ht).2
          refine ⟨embOdd ⟨t, htn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [hembOdd_val]⟩, ?_⟩
          exact congrArg Subtype.val
            (hembOdd_inj (hodd_eq_emb (embOdd ⟨t, htn⟩) (by simp [hembOdd_val])).choose_spec).symm)
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card_univ] at hS_sp hT_sp
    omega
  have hidxOf_eq : ∀ {e₁ e₂ : ℕ × ℕ}, e₁ ∈ canonicalEdges T → e₂ ∈ canonicalEdges T →
      (canonicalEdges T).idxOf e₁ = (canonicalEdges T).idxOf e₂ → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 hidx
    have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h1)
    have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h2)
    have g1' : (canonicalEdges T)[(canonicalEdges T).idxOf e₂]'(List.idxOf_lt_length_of_mem h2) =
        e₁ := by simpa [hidx] using g1
    exact g1'.symm.trans g2
  have hSev_edges : S_even.edgeFinset.card =
      (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).edgeFinset.card := by
    simp only [SimpleGraph.edgeFinset_card]
    have heven_edge_of_core : ∀ {a b : {v : {u // u ∈ T.vertices} // v.1 ∈ C}},
        T.toSimpleGraph.Adj a.1.1 b.1.1 →
        ∃! s : S_even.edgeSet, ∃ u v : EvenV, s.1 = s(u, v) ∧
          (quotientHost ((T, coreMap), x)).2.HasEdgeColor u.1.1.1 v.1.1.1
            ((canonicalEdges T).idxOf (ordPair a.1.1 b.1.1)) := by
      intro a b hab
      have hne_ab : a.1.1 ≠ b.1.1 := T.toSimpleGraph.ne_of_adj hab
      have hmem : ordPair a.1.1 b.1.1 ∈ canonicalEdges T :=
        (mem_canonicalEdges_iff T _).mpr
          ⟨by simp only [ordPair_def]; split_ifs <;> omega,
           by simp only [ordPair_def]; split_ifs <;> [exact a.1.2; exact b.1.2],
           by simp only [ordPair_def]; split_ifs <;> [exact b.1.2; exact a.1.2],
           by simp only [ordPair_def]; split_ifs <;> [exact hab; exact hab.symm]⟩
      have hidx_lt : (canonicalEdges T).idxOf (ordPair a.1.1 b.1.1) < (canonicalEdges T).length :=
        List.idxOf_lt_length_of_mem hmem
      obtain ⟨s, ⟨u, v, hse, hcol⟩, huniq⟩ :=
        quotientRainbow_unique_edge_of_color hspec hIso hRain hidx_lt
      have huv_even : u.1.1 % 2 = 0 ∧ v.1.1 % 2 = 0 := by
        rw [quotientHost_hasEdgeColor_iff] at hcol
        rcases hcol with ⟨e', he', hidx', hcase⟩
        have heq : e' = ordPair a.1.1 b.1.1 := hidxOf_eq he' hmem hidx'.symm
        subst heq
        have h1c : (ordPair a.1.1 b.1.1).1 ∈ C := by
          simp only [ordPair_def]; split_ifs <;> [exact a.2; exact b.2]
        have h2c : (ordPair a.1.1 b.1.1).2 ∈ C := by
          simp only [ordPair_def]; split_ifs <;> [exact b.2; exact a.2]
        rcases hcase with ⟨_, _, g₁, g₂, _, _, _, _, h1, h2⟩ |
            ⟨_, hn, _, _, _, _⟩ | ⟨hn, _, _, _, _, _⟩ | ⟨hn, _, _⟩
        · omega
        · exact absurd h2c hn
        · exact absurd h1c hn
        · exact absurd h1c hn
      let u' : EvenV := ⟨u, huv_even.1⟩
      let v' : EvenV := ⟨v, huv_even.2⟩
      have hadj : S_even.Adj u' v' := by
        have hs' : S.coe.Adj u v := by have := s.2; rwa [hse] at this
        exact hs'
      refine ⟨⟨s(u', v'), hadj⟩, ⟨u', v', rfl, hcol⟩, ?_⟩
      rintro ⟨s₂, hs₂⟩ ⟨u₂, v₂, hs₂e, hcol₂⟩
      have hadj₂ : S.coe.Adj u₂.1 v₂.1 := by
        have : s(u₂, v₂) ∈ S_even.edgeSet := hs₂e ▸ hs₂
        exact this
      have hs₂_S : (⟨s(u₂.1, v₂.1), hadj₂⟩ : S.coe.edgeSet) = s :=
        huniq ⟨s(u₂.1, v₂.1), hadj₂⟩ ⟨u₂.1, v₂.1, rfl, hcol₂⟩
      have hsym : s(u₂.1, v₂.1) = s(u, v) := (congrArg Subtype.val hs₂_S).trans hse
      apply Subtype.ext; rw [hs₂e]
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : u₂ = u' := Subtype.ext h1
        have h2' : v₂ = v' := Subtype.ext h2
        rw [h1', h2']
      · have h1' : u₂ = v' := Subtype.ext h1
        have h2' : v₂ = u' := Subtype.ext h2
        rw [h1', h2', Sym2.eq_swap]
    have hcore_of_even_edge : ∀ s : S_even.edgeSet,
        ∃ e ∈ canonicalEdges T, e.1 ∈ C ∧ e.2 ∈ C ∧
          ∃ u v : EvenV, s.1 = s(u, v) ∧
            (quotientHost ((T, coreMap), x)).2.HasEdgeColor u.1.1.1 v.1.1.1
              ((canonicalEdges T).idxOf e) := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        obtain ⟨e, he, hcol⟩ := quotientRainbow_edge_has_color (S := S) hs
        have hcol' := hcol
        rw [quotientHost_hasEdgeColor_iff] at hcol'
        rcases hcol' with ⟨e', he', hidx', hcase⟩
        have heq : e' = e := hidxOf_eq he' he hidx'.symm
        rw [heq] at hcase
        rcases hcase with ⟨h1c, h2c, _, _, _, _, _, _, _, _⟩ |
            ⟨_, _, _, _, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ |
            ⟨_, _, _, _, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ |
            ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact ⟨e, he, h1c, h2c, u, v, rfl, hcol⟩
        · simp only [Function.Embedding.coe_subtype] at h2; have := v.2; omega
        · simp only [Function.Embedding.coe_subtype] at h1; have := u.2; omega
        · simp only [Function.Embedding.coe_subtype] at h2; have := v.2; omega
        · simp only [Function.Embedding.coe_subtype] at h1; have := u.2; omega
        · simp only [Function.Embedding.coe_subtype] at h1; have := u.2; omega
        · simp only [Function.Embedding.coe_subtype] at h1; have := u.2; omega
    have hdisj := quotientHost_isColorDisjoint (x := x) hspec
    refine Fintype.card_congr (Equiv.ofBijective
      (fun s : S_even.edgeSet =>
        let e := (hcore_of_even_edge s).choose
        let hsp := (hcore_of_even_edge s).choose_spec
        let heT := (mem_canonicalEdges_iff T e).mp hsp.1
        (⟨s(⟨⟨e.1, heT.2.1⟩, hsp.2.1⟩, ⟨⟨e.2, heT.2.2.1⟩, hsp.2.2.1⟩), heT.2.2.2⟩ :
          (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).edgeSet))
      ⟨?_, ?_⟩)
    · intro s₁ s₂ heq
      set e₁ := (hcore_of_even_edge s₁).choose
      have hsp₁ := (hcore_of_even_edge s₁).choose_spec
      set e₂ := (hcore_of_even_edge s₂).choose
      have hsp₂ := (hcore_of_even_edge s₂).choose_spec
      have he1T := (mem_canonicalEdges_iff T e₁).mp hsp₁.1
      have he2T := (mem_canonicalEdges_iff T e₂).mp hsp₂.1
      have hsym : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) := by
        have h := congrArg Subtype.val heq
        dsimp only at h
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : e₁.1 = e₂.1 := congrArg (fun z => z.1.1) h1
          have h2' : e₁.2 = e₂.2 := congrArg (fun z => z.1.1) h2
          rw [h1', h2']
        · have h1' : e₁.1 = e₂.2 := congrArg (fun z => z.1.1) h1
          have h2' : e₁.2 = e₂.1 := congrArg (fun z => z.1.1) h2
          rw [h1', h2', Sym2.eq_swap]
      have he12 : e₁ = e₂ := by
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · omega
      have ha : ordPair e₁.1 e₁.2 = e₁ := by
        simp only [ordPair_def]; split_ifs
        · rfl
        · omega
      have huniq := heven_edge_of_core (a := ⟨⟨e₁.1, he1T.2.1⟩, hsp₁.2.1⟩)
        (b := ⟨⟨e₁.2, he1T.2.2.1⟩, hsp₁.2.2.1⟩) he1T.2.2.2
      rw [ha] at huniq
      have h1 := huniq.choose_spec.2 s₁ hsp₁.2.2.2
      have h2 := huniq.choose_spec.2 s₂ (by rw [he12]; exact hsp₂.2.2.2)
      exact h1.trans h2.symm
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hex := heven_edge_of_core (a := a) (b := b) he
        refine ⟨hex.choose, ?_⟩
        obtain ⟨u, v, huv_eq, hcol_ab⟩ := hex.choose_spec.1
        set e' := (hcore_of_even_edge hex.choose).choose
        have hsp' := (hcore_of_even_edge hex.choose).choose_spec
        obtain ⟨u', v', huv_eq', hcol_e'⟩ := hsp'.2.2.2
        have hidx_eq : (canonicalEdges T).idxOf e' =
            (canonicalEdges T).idxOf (ordPair a.1.1 b.1.1) := by
          have hsym : s(u', v') = s(u, v) := huv_eq'.symm.trans huv_eq
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdisj.2.2 _ _ _ _ hcol_e' hcol_ab
          · exact hdisj.2.2 _ _ _ _ (Or.symm hcol_e') hcol_ab
        have hne_ab : a.1.1 ≠ b.1.1 := T.toSimpleGraph.ne_of_adj he
        have hmem_ab : ordPair a.1.1 b.1.1 ∈ canonicalEdges T :=
          (mem_canonicalEdges_iff T _).mpr
            ⟨by simp only [ordPair_def]; split_ifs <;> omega,
             by simp only [ordPair_def]; split_ifs <;> [exact a.1.2; exact b.1.2],
             by simp only [ordPair_def]; split_ifs <;> [exact b.1.2; exact a.1.2],
             by simp only [ordPair_def]; split_ifs <;> [exact he; exact he.symm]⟩
        have he'_eq : e' = ordPair a.1.1 b.1.1 := hidxOf_eq hsp'.1 hmem_ab hidx_eq
        apply Subtype.ext; dsimp only
        simp only [ordPair_def] at he'_eq
        split_ifs at he'_eq with hlt
        · have h1 : e'.1 = a.1.1 := congrArg Prod.fst he'_eq
          have h2 : e'.2 = b.1.1 := congrArg Prod.snd he'_eq
          congr 1 <;> exact Subtype.ext (Subtype.ext (by assumption))
        · have h1 : e'.1 = b.1.1 := congrArg Prod.fst he'_eq
          have h2 : e'.2 = a.1.1 := congrArg Prod.snd he'_eq
          rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (Subtype.ext (by assumption))
  have hC_card := hC_tree.card_edgeFinset
  have hEvenV_card' : Fintype.card EvenV =
      Fintype.card ↑{v : {u // u ∈ T.vertices} | v.1 ∈ C} :=
    hEvenV_card.trans (Fintype.card_congr (Equiv.refl _))
  have hC_pos : 1 ≤ Fintype.card ↑{v : {u // u ∈ T.vertices} | v.1 ∈ C} := by
    rcases hC_nonempty with ⟨v, hv⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  exact isTree_of_isAcyclic_and_card_edges hSev_acyc
    (by change 1 ≤ Fintype.card EvenV; rw [hEvenV_card']; exact hC_pos)
    (by rw [hSev_edges, hC_card]; exact hEvenV_card'.symm)

private theorem caseH_deg_odd_aux {T Q : Graph} (hT : T.induced.IsTree)
    {coreMap : List (ℕ × ℕ)} (hspec : QuotientCoreSpec T Q coreMap) {x : CpHomInstance}
    {S : (quotientHost ((T, coreMap), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, coreMap), x)).2.IsRainbow S)
    (hC_tree :
      (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ coreVerts coreMap}).IsTree)
    (embOdd : {t : {v // v ∈ T.vertices} // t.1 ∉ coreVerts coreMap} → S.verts)
    (hembOdd_val : ∀ t, (embOdd t).1.1 = 2 * t.1.1 + 1)
    (hembOdd_inj : Function.Injective embOdd)
    (hodd_eq_emb : ∀ u : S.verts, u.1.1 % 2 = 1 →
      ∃ t : {t : {v // v ∈ T.vertices} // t.1 ∉ coreVerts coreMap}, u = embOdd t)
    (hodd_adj_iff : ∀ t₁ t₂,
      S.coe.Adj (embOdd t₁) (embOdd t₂) ↔ T.toSimpleGraph.Adj t₁.1.1 t₂.1.1) :
    ∀ (t : {t : {v // v ∈ T.vertices} // t.1 ∉ coreVerts coreMap})
      [Fintype (S.coe.neighborSet (embOdd t))] [Fintype (T.induced.neighborSet t.1)],
      S.coe.degree (embOdd t) = T.induced.degree t.1 := by
  classical
  let C := coreVerts coreMap
  let NonCore := {t : {v // v ∈ T.vertices} // t.1 ∉ C}
  let embC : T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C} ↪g T.induced :=
    SimpleGraph.Embedding.induce (G := T.induced) _
  have hcross_at_most_one : ∀ (t : NonCore) (y₁ y₂ : {u // u ∈ T.vertices}),
      y₁.1 ∈ C → y₂.1 ∈ C → T.induced.Adj t.1 y₁ → T.induced.Adj t.1 y₂ → y₁ = y₂ := by
    intro t y₁ y₂ hy₁ hy₂ h1 h2
    by_contra hne
    obtain ⟨q⟩ := hC_tree.1.preconnected ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    let q' := q.toPath
    have hq_path : (q'.1.map embC.toHom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact q'.2.support_nodup.map Subtype.val_injective
    have ht_not_mem : t.1 ∉ (q'.1.map embC.toHom).support := by
      rw [SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨z, _, hz⟩; exact t.2 (hz ▸ z.2)
    let p2 : T.induced.Walk y₁ y₂ :=
      SimpleGraph.Walk.cons h1.symm (SimpleGraph.Walk.cons h2 .nil)
    have hp2_path : p2.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp only [p2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      refine ⟨?_, T.induced.ne_of_adj h2, id⟩
      rintro (h | h)
      · exact T.induced.ne_of_adj h1 h.symm
      · exact hne h
    have heq : q'.1.map embC.toHom = p2 :=
      (hT.uniquePath_eq_of_isPath hq_path).trans (hT.uniquePath_eq_of_isPath hp2_path).symm
    have ht_in : t.1 ∈ p2.support := by simp [p2]
    exact ht_not_mem (heq ▸ ht_in)
  have hcross_S_char : ∀ (t : NonCore) (u : S.verts),
      u.1.1 % 2 = 0 → S.coe.Adj (embOdd t) u →
      ∃ (y : {v // v ∈ T.vertices}) (hyC : y.1 ∈ C) (hadj : T.toSimpleGraph.Adj t.1.1 y.1),
        u.1.1 = 2 * (rainbow_crossTarget hspec hIso hRain t.1.2 t.2 hyC hadj).1 := by
    intro t u hu_even hadj
    obtain ⟨e, _, hcol⟩ := quotientRainbow_edge_has_color hadj
    rw [quotientHost_hasEdgeColor_iff] at hcol
    rcases hcol with ⟨e', he', _, hcase⟩
    have he'_T := (mem_canonicalEdges_iff T e').mp he'
    have hpair : ∃ y ∈ T.vertices, y ∈ C ∧ T.toSimpleGraph.Adj t.1.1 y ∧
        ∃ g ∈ x.host.vertices,
          lookupCol x.host x.colList g = coreVal coreMap y ∧ u.1.1 = 2 * g := by
      rcases hcase with ⟨_, _, _, _, _, _, _, _, h1, _⟩ |
          ⟨h1c, _, g, hgV, hgcol, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
          ⟨_, h2c, g, hgV, hgcol, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
          ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h1
        have hte : t.1.1 = e'.2 := by omega
        exact ⟨e'.1, he'_T.2.1, h1c, hte ▸ he'_T.2.2.2.symm, g, hgV, hgcol, h2⟩
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h1
        have hte : t.1.1 = e'.1 := by omega
        exact ⟨e'.2, he'_T.2.2.1, h2c, hte ▸ he'_T.2.2.2, g, hgV, hgcol, h2⟩
      · omega
      · omega
    rcases hpair with ⟨y, hyV, hyC, hty, g, hgV, hgcol, hu_eq⟩
    refine ⟨⟨y, hyV⟩, hyC, hty, ?_⟩
    have huniq1 :=
      (quotientRainbow_unique_crossEdge hspec hIso hRain t.1.2 t.2 hyC hty).choose_spec.2
        ⟨g, hgV⟩ ⟨hgcol, ⟨by rw [← hembOdd_val t]; exact (embOdd t).1.2,
          by rw [← hu_eq]; exact u.1.2, by
            have ht_pt : (⟨2 * t.1.1 + 1, by rw [← hembOdd_val t]; exact (embOdd t).1.2⟩ :
                {w // w ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) = (embOdd t).1 :=
              Subtype.ext (hembOdd_val t).symm
            have hu_pt : (⟨2 * g, by rw [← hu_eq]; exact u.1.2⟩ :
                {w // w ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) = u.1 :=
              Subtype.ext hu_eq.symm
            simpa [ht_pt, hu_pt] using hadj⟩⟩
    have huniq2 :=
      (quotientRainbow_unique_crossEdge hspec hIso hRain t.1.2 t.2 hyC hty).choose_spec.2
        (rainbow_crossTarget hspec hIso hRain t.1.2 t.2 hyC hty)
        (rainbow_crossTarget_spec hspec hIso hRain t.1.2 t.2 hyC hty)
    rw [hu_eq]; congr 1
    exact congrArg Subtype.val (huniq1.trans huniq2.symm)
  have hdeg_irrel : ∀ {V : Type} (G : SimpleGraph V) (v : V)
      (i₁ i₂ : Fintype (G.neighborSet v)),
      @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := fun G v i₁ i₂ => by
    congr 1; exact Subsingleton.elim i₁ i₂
  have hdeg_odd_base : ∀ t : NonCore, S.coe.degree (embOdd t) = T.induced.degree t.1 := by
    intro t
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hS_sp := (Finset.card_filter_add_card_filter_not (s := S.coe.neighborFinset (embOdd t))
      (p := fun u : S.verts => u.1.1 % 2 = 1)).symm
    have hT_sp := (Finset.card_filter_add_card_filter_not (s := T.induced.neighborFinset t.1)
      (p := fun w : {v // v ∈ T.vertices} => w.1 ∉ C)).symm
    rw [hS_sp, hT_sp]; congr 1
    · let f : {w // w ∈ (T.induced.neighborFinset t.1).filter (fun w => w.1 ∉ C)} → S.verts :=
        fun x => embOdd ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      have hf_inj : Function.Injective f := fun a b hab =>
        Subtype.ext (congrArg (fun z : NonCore => z.1) (hembOdd_inj hab))
      have himg : (S.coe.neighborFinset (embOdd t)).filter (fun u : S.verts => u.1.1 % 2 = 1) =
          ((T.induced.neighborFinset t.1).filter (fun w => w.1 ∉ C)).attach.image f := by
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
          Finset.mem_attach, true_and]
        constructor
        · rintro ⟨hadj, hodd⟩
          obtain ⟨w, rfl⟩ := hodd_eq_emb u hodd
          exact ⟨⟨w.1, Finset.mem_filter.mpr
            ⟨(T.induced.mem_neighborFinset _ _).mpr ((hodd_adj_iff t w).mp hadj), w.2⟩⟩, rfl⟩
        · rintro ⟨⟨w, hw⟩, rfl⟩
          have hwf := Finset.mem_filter.mp hw
          exact ⟨(hodd_adj_iff t ⟨w, hwf.2⟩).mpr ((T.induced.mem_neighborFinset _ _).mp hwf.1),
            by dsimp only [f]; rw [hembOdd_val]; omega⟩
      rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
    · by_cases hex : ∃ y : {v // v ∈ T.vertices}, y.1 ∈ C ∧ T.induced.Adj t.1 y
      · rcases hex with ⟨y, hyC, hadj⟩
        have hT1 : ((T.induced.neighborFinset t.1).filter fun w => ¬w.1 ∉ C) = {y} := by
          ext w; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_not,
            Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => hcross_at_most_one t w y h2 hyC h1 hadj,
            fun h => h ▸ ⟨hadj, hyC⟩⟩
        have hsp_ct := (rainbow_crossTarget_spec hspec hIso hRain t.1.2 t.2 hyC hadj).2
        let u₀ : S.verts := ⟨⟨2 * (rainbow_crossTarget hspec hIso hRain t.1.2 t.2 hyC hadj).1,
          hsp_ct.choose_spec.choose⟩, S.edge_vert hsp_ct.choose_spec.choose_spec.symm⟩
        have hS1 : ((S.coe.neighborFinset (embOdd t)).filter fun u : S.verts =>
            ¬u.1.1 % 2 = 1) = {u₀} := by
          ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hu_adj, hu_ev⟩
            obtain ⟨y', hy'C, hadj', hu_eq⟩ := hcross_S_char t u (by omega) hu_adj
            have hy_eq : y' = y := hcross_at_most_one t y' y hy'C hyC hadj' hadj
            subst hy_eq
            exact Subtype.ext (Subtype.ext hu_eq)
          · rintro rfl
            have hemb_pt : (⟨2 * t.1.1 + 1, hsp_ct.choose⟩ :
                {w // w ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) = (embOdd t).1 :=
              Subtype.ext (hembOdd_val t).symm
            exact ⟨by simpa [hemb_pt] using hsp_ct.choose_spec.choose_spec,
              by change ¬(2 * _) % 2 = 1; omega⟩
        rw [hS1, hT1, Finset.card_singleton, Finset.card_singleton]
      · push Not at hex
        have hT0 : ((T.induced.neighborFinset t.1).filter fun w => ¬w.1 ∉ C) = ∅ := by
          ext w; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_not,
            Finset.notMem_empty, iff_false]
          exact fun h => hex w h.2 h.1
        have hS0 : ((S.coe.neighborFinset (embOdd t)).filter fun u : S.verts =>
            ¬u.1.1 % 2 = 1) = ∅ := by
          ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset,
            Finset.notMem_empty, iff_false]
          rintro ⟨hadj, hev⟩
          obtain ⟨y, hyC, hty, _⟩ := hcross_S_char t u (by omega) hadj
          exact hex y hyC hty
        rw [hS0, hT0]; simp
  intro t i₁ i₂
  exact (hdeg_irrel S.coe (embOdd t) i₁ _).trans
    ((hdeg_odd_base t).trans (hdeg_irrel T.induced t.1 _ i₂))

private theorem caseH_out_ray_pres_aux {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    {x : CpHomInstance}
    {S : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.toGraph.induced.Subgraph}
    [T.induced.LocallyFinite] [S.coe.LocallyFinite]
    (hi0_lt : juncs.getD 0 0 < path.length)
    (hiN_lt : juncs.getD (2 * k * (2 * k) - 1) 0 < path.length)
    (hdeg_i0 : 3 ≤ T.induced.degree
      ⟨path[juncs.getD 0 0]'hi0_lt, hw.hpath_mem _ (List.getElem_mem _)⟩)
    (hdeg_iN : 3 ≤ T.induced.degree
      ⟨path[juncs.getD (2 * k * (2 * k) - 1) 0]'hiN_lt, hw.hpath_mem _ (List.getElem_mem _)⟩)
    (hout_nc : ∀ v, caseHOut hT hw v → v.1 ∉ coreVerts (caseHCoreMap k d path juncs rays))
    (embOdd : {t : {v // v ∈ T.vertices} //
      t.1 ∉ coreVerts (caseHCoreMap k d path juncs rays)} → S.verts)
    (hembOdd_inj : Function.Injective embOdd)
    (hodd_adj_iff : ∀ t₁ t₂,
      S.coe.Adj (embOdd t₁) (embOdd t₂) ↔ T.toSimpleGraph.Adj t₁.1.1 t₂.1.1)
    (hdeg_odd : ∀ t [Fintype (S.coe.neighborSet (embOdd t))] [Fintype (T.induced.neighborSet t.1)],
      S.coe.degree (embOdd t) = T.induced.degree t.1)
    (u w : {t : {v // v ∈ T.vertices} //
      t.1 ∉ coreVerts (caseHCoreMap k d path juncs rays)}) (a : ℕ)
    (huOut : caseHOut hT hw u.1) (hray : IsRayNbrLen T.induced u.1 w.1 a) :
    IsRayNbrLen S.coe (embOdd u) (embOdd w) a := by
  let C := coreVerts (caseHCoreMap k d path juncs rays)
  let NonCore := {t : {v // v ∈ T.vertices} // t.1 ∉ C}
  let pV : ∀ i (hi : i < path.length), {u // u ∈ T.vertices} := fun i hi =>
    ⟨path[i]'hi, hw.hpath_mem _ (List.getElem_mem _)⟩
  have hdeg_irrel : ∀ {V : Type} (G : SimpleGraph V) (v : V)
      (i₁ i₂ : Fintype (G.neighborSet v)),
      @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := fun G v i₁ i₂ => by
    congr 1; exact Subsingleton.elim i₁ i₂
  have hdeg_i0 : 3 ≤ T.induced.degree (pV (juncs.getD 0 0) hi0_lt) :=
    Nat.le_trans hdeg_i0 (le_of_eq (hdeg_irrel T.induced _ _ _))
  have hdeg_iN : 3 ≤ T.induced.degree (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt) :=
    Nat.le_trans hdeg_iN (le_of_eq (hdeg_irrel T.induced _ _ _))
  rcases hray with ⟨hadj, ℓ, p, ⟨hp, hsrc, hdegℓ⟩, hgv1⟩
  have hray' : IsRayNbrLen T.induced u.1 w.1 a := ⟨hadj, ℓ, p, ⟨hp, hsrc, hdegℓ⟩, hgv1⟩
  have hdeg_le2 : ∀ z ∈ hT.sector u.1 w.1, T.induced.degree z ≤ 2 :=
    ((isRayNbrLen_iff_sector hT hsrc hadj a).mp hray').1
  have hsec_out : ∀ z ∈ hT.sector u.1 w.1, caseHOut hT hw z := by
    intro z hz
    rcases huOut with huL | huR
    · left
      have hi0_not : pV (juncs.getD 0 0) hi0_lt ∉ hT.sector u.1 w.1 := fun hm => by
        have := hdeg_le2 _ hm; omega
      have huw_child : hT.IsChild (pV (juncs.getD 0 0) hi0_lt) u.1 w.1 := by
        rcases (hT.adj_iff_isChild_or_isChild (o := pV (juncs.getD 0 0) hi0_lt)).mp hadj with
            hc | hpar
        · exact hc
        · exfalso; apply hi0_not
          have hrev := hT.uniquePath_reverse (pV (juncs.getD 0 0) hi0_lt) u.1
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
            ← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact hpar.isAncestor
      have hz' : z ∈ hT.sector (pV (juncs.getD 0 0) hi0_lt) w.1 := by
        rwa [← sector_eq_sector_of_isChild hT huw_child]
      exact hT.isAncestor_trans huL (hT.isAncestor_trans huw_child.isAncestor hz')
    · right
      have hiN_not : pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt ∉ hT.sector u.1 w.1 :=
        fun hm => by have := hdeg_le2 _ hm; omega
      have huw_child : hT.IsChild (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt) u.1 w.1 := by
        rcases (hT.adj_iff_isChild_or_isChild
            (o := pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt)).mp hadj with hc | hpar
        · exact hc
        · exfalso; apply hiN_not
          have hrev :=
            hT.uniquePath_reverse (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt) u.1
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
            ← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact hpar.isAncestor
      have hz' : z ∈ hT.sector (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt) w.1 := by
        rwa [← sector_eq_sector_of_isChild hT huw_child]
      exact hT.isAncestor_trans huR (hT.isAncestor_trans huw_child.isAncestor hz')
  have hlen_p : p.length = a := hp.2.1
  have ha1 : 1 ≤ a := hp.2.2.1
  have hall_nc : ∀ j ≤ p.length, (p.getVert j).1 ∉ C := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [p.getVert_zero]; exact u.2
    · refine hout_nc _ (hsec_out _ ?_)
      let subV : Fin (j + 1) → {v // v ∈ T.vertices} := fun r => p.getVert r.1
      have hsub_inj : Function.Injective subV := fun r₁ r₂ h => by
        dsimp only [subV] at h
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at h
        exact Fin.ext (hp.1.support_nodup.getElem_inj_iff.mp h)
      have hsub_adj : ∀ r : Fin j, T.induced.Adj (subV r.castSucc) (subV r.succ) := fun r =>
        p.adj_getVert_succ (by have := r.2; dsimp only [Fin.val_castSucc]; omega)
      have hcp : ∀ {u₁ u₂ v₁ v₂ : {v // v ∈ T.vertices}} (h1 : u₁ = u₂) (h2 : v₁ = v₂)
          (q : T.induced.Walk u₁ v₁), q.IsPath → (q.copy h1 h2).IsPath := by
        rintro _ _ _ _ rfl rfl q hq; exact hq
      have hsub0 : subV 0 = u.1 := p.getVert_zero
      let wkSub : T.induced.Walk u.1 (p.getVert j) :=
        (walkOfPath subV hsub_adj).copy hsub0 rfl
      have hwkSub_path : wkSub.IsPath :=
        hcp hsub0 rfl _ (walkOfPath_isPath subV hsub_inj hsub_adj)
      rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
        ← hT.uniquePath_eq_of_isPath hwkSub_path]
      dsimp only [wkSub]
      rw [SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map]
      exact ⟨⟨1, by omega⟩, List.mem_finRange _, hgv1⟩
  let xS : Fin (a + 1) → S.verts := fun j => embOdd ⟨p.getVert j.1, hall_nc j.1 (by omega)⟩
  have hxS_inj : Function.Injective xS := fun j₁ j₂ h => by
    have hgv := congrArg (fun z : NonCore => z.1) (hembOdd_inj h)
    dsimp only at hgv
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
      SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hgv
    exact Fin.ext (hp.1.support_nodup.getElem_inj_iff.mp hgv)
  have hxS_adj : ∀ j : Fin a, S.coe.Adj (xS j.castSucc) (xS j.succ) := fun j =>
    (hodd_adj_iff _ _).mpr
      (p.adj_getVert_succ (by have := j.2; dsimp only [Fin.val_castSucc]; omega))
  have hxS0 : xS 0 = embOdd u := by
    dsimp only [xS]; congr 1; exact Subtype.ext p.getVert_zero
  have hxS1 : xS ⟨1, by omega⟩ = embOdd w := by
    dsimp only [xS]; congr 1; exact Subtype.ext hgv1
  let wkS := (walkOfPath xS hxS_adj).copy hxS0 rfl
  have hwkS_path : wkS.IsPath := by
    have hcp : ∀ {u u' v v'} (h1 : u = u') (h2 : v = v') (q : S.coe.Walk u v),
        q.IsPath → (q.copy h1 h2).IsPath := by rintro _ _ _ _ rfl rfl q hq; exact hq
    exact hcp hxS0 rfl _ (walkOfPath_isPath xS hxS_inj hxS_adj)
  have hld : p.getVert a = ℓ := (congrArg p.getVert hlen_p.symm).trans p.getVert_length
  have hdeg_ld : T.induced.degree (p.getVert a) = 1 := by
    rw [hld]; exact hdegℓ
  refine ⟨(hodd_adj_iff u w).mpr hadj, xS ⟨a, by omega⟩, wkS, ⟨⟨hwkS_path,
    by rw [SimpleGraph.Walk.length_copy, walkOfPath_length], hp.2.2.1, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro h2; rw [hdeg_odd] at h2
    have : 3 ≤ 2 := Nat.le_trans hsrc (le_of_eq ((hdeg_irrel T.induced u.1 _ _).trans h2))
    omega
  · intro h2; dsimp only [xS] at h2; rw [hdeg_odd] at h2; dsimp only at h2
    have : 1 = 2 := hdeg_ld.symm.trans ((hdeg_irrel T.induced _ _ _).trans h2)
    omega
  · intro i hi1 hi2
    rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert xS hxS_adj i (by omega)]
    dsimp only [xS]; rw [hdeg_odd]; dsimp only
    exact (hdeg_irrel T.induced _ _ _).trans (hp.2.2.2.2.2 i hi1 (by omega))
  · simp only [IsSource_def]; rw [hdeg_odd]
    exact Nat.le_trans hsrc (le_of_eq (hdeg_irrel T.induced u.1 _ _))
  · dsimp only [xS]; rw [hdeg_odd]; dsimp only
    exact (hdeg_irrel T.induced (p.getVert a) _ _).trans hdeg_ld
  · rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert xS hxS_adj 1 (by omega), hxS1]

private theorem caseH_no_fork_outside_aux {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    {x : CpHomInstance}
    {S : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.toGraph.induced.Subgraph}
    [T.induced.LocallyFinite] [S.coe.LocallyFinite]
    (hIsoE : S.coe ≃g T.induced) (hS_tree : S.coe.IsTree)
    (hi0_lt : juncs.getD 0 0 < path.length)
    (hiN_lt : juncs.getD (2 * k * (2 * k) - 1) 0 < path.length)
    (hi0_ne_iN : juncs.getD 0 0 ≠ juncs.getD (2 * k * (2 * k) - 1) 0)
    (hdeg_i0 : 3 ≤ T.induced.degree
      ⟨path[juncs.getD 0 0]'hi0_lt, hw.hpath_mem _ (List.getElem_mem _)⟩)
    (hdeg_iN : 3 ≤ T.induced.degree
      ⟨path[juncs.getD (2 * k * (2 * k) - 1) 0]'hiN_lt, hw.hpath_mem _ (List.getElem_mem _)⟩)
    (hout_nc : ∀ v, caseHOut hT hw v → v.1 ∉ coreVerts (caseHCoreMap k d path juncs rays))
    (hfork_out : ∀ v, IsFork T.induced v → caseHOut hT hw v)
    (embOdd : {t : {v // v ∈ T.vertices} //
      t.1 ∉ coreVerts (caseHCoreMap k d path juncs rays)} → S.verts)
    (hembOdd_inj : Function.Injective embOdd)
    (hodd_adj_iff : ∀ t₁ t₂,
      S.coe.Adj (embOdd t₁) (embOdd t₂) ↔ T.toSimpleGraph.Adj t₁.1.1 t₂.1.1)
    (hdeg_odd : ∀ t [Fintype (S.coe.neighborSet (embOdd t))] [Fintype (T.induced.neighborSet t.1)],
      S.coe.degree (embOdd t) = T.induced.degree t.1)
    (hout_ray_pres : ∀ (u w : {t : {v // v ∈ T.vertices} //
      t.1 ∉ coreVerts (caseHCoreMap k d path juncs rays)}) (a : ℕ),
      caseHOut hT hw u.1 → IsRayNbrLen T.induced u.1 w.1 a →
      IsRayNbrLen S.coe (embOdd u) (embOdd w) a) :
    ∀ v : S.verts, (∀ t : {t : {v // v ∈ T.vertices} //
      t.1 ∉ coreVerts (caseHCoreMap k d path juncs rays)}, caseHOut hT hw t.1 → v ≠ embOdd t) →
      ¬IsFork S.coe v := by
  classical
  let C := coreVerts (caseHCoreMap k d path juncs rays)
  let NonCore := {t : {v // v ∈ T.vertices} // t.1 ∉ C}
  let pV : ∀ i (hi : i < path.length), {u // u ∈ T.vertices} := fun i hi =>
    ⟨path[i]'hi, hw.hpath_mem _ (List.getElem_mem _)⟩
  have hdeg_irrel : ∀ {V : Type} (G : SimpleGraph V) (v : V)
      (i₁ i₂ : Fintype (G.neighborSet v)),
      @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := fun G v i₁ i₂ => by
    congr 1; exact Subsingleton.elim i₁ i₂
  have hdeg_i0 : 3 ≤ T.induced.degree (pV (juncs.getD 0 0) hi0_lt) :=
    Nat.le_trans hdeg_i0 (le_of_eq (hdeg_irrel T.induced _ _ _))
  have hdeg_iN : 3 ≤ T.induced.degree (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt) :=
    Nat.le_trans hdeg_iN (le_of_eq (hdeg_irrel T.induced _ _ _))
  have hfork_rayNbr_nc : ∀ (t w : {u // u ∈ T.vertices}),
      caseHOut hT hw t → IsFork T.induced t → T.induced.Adj t w →
      IsRayNbr T.induced t w → w.1 ∉ C := by
    intro t w htout hft hadj ⟨a, ha⟩
    have hdeg_le2 := ((isRayNbrLen_iff_sector hT hft.1 hadj a).mp ha).1
    apply hout_nc
    rcases htout with htL | htR
    · left
      have hi0_not : pV (juncs.getD 0 0) hi0_lt ∉ hT.sector t w := fun hm => by
        have := hdeg_le2 _ hm; omega
      have htw : hT.IsChild (pV (juncs.getD 0 0) hi0_lt) t w := by
        rcases (hT.adj_iff_isChild_or_isChild (o := pV (juncs.getD 0 0) hi0_lt)).mp hadj with
            hc | hpar
        · exact hc
        · exfalso; apply hi0_not
          have hrev := hT.uniquePath_reverse (pV (juncs.getD 0 0) hi0_lt) t
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
            ← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact hpar.isAncestor
      exact hT.isAncestor_trans htL htw.isAncestor
    · right
      have hiN_not : pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt ∉ hT.sector t w :=
        fun hm => by have := hdeg_le2 _ hm; omega
      have htw : hT.IsChild (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt) t w := by
        rcases (hT.adj_iff_isChild_or_isChild
            (o := pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt)).mp hadj with hc | hpar
        · exact hc
        · exfalso; apply hiN_not
          have hrev :=
            hT.uniquePath_reverse (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt) t
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
            ← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact hpar.isAncestor
      exact hT.isAncestor_trans htR htw.isAncestor
  let FS : Finset S.verts := Finset.univ.filter (IsFork S.coe)
  let FT : Finset {u // u ∈ T.vertices} := Finset.univ.filter (IsFork T.induced)
  have hcard_F : FS.card = FT.card := by
    refine Finset.card_bij (fun u _ => hIsoE u)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (iso_isFork hIsoE u).mpr (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => hIsoE.injective h)
      (fun t ht => ⟨hIsoE.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (iso_isFork hIsoE _).mp (by simpa using (Finset.mem_filter.mp ht).2)⟩,
        hIsoE.apply_symm_apply t⟩)
  have hT_to_S : ∀ t ∈ FT, ∃ htNC : t.1 ∉ C, embOdd ⟨t, htNC⟩ ∈ FS := by
    intro t ht
    have hft : IsFork T.induced t := (Finset.mem_filter.mp ht).2
    have htout : caseHOut hT hw t := hfork_out t hft
    have htNC : t.1 ∉ C := hout_nc t htout
    refine ⟨htNC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simp only [IsSource_def]; rw [hdeg_odd]
      exact Nat.le_trans hft.1 (le_of_eq (hdeg_irrel T.induced t _ _))
    · have hray_ge : ((T.induced.neighborFinset t).filter (IsRayNbr T.induced t)).card ≤
          ((S.coe.neighborFinset (embOdd ⟨t, htNC⟩)).filter
            (IsRayNbr S.coe (embOdd ⟨t, htNC⟩))).card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if hwNC : w.1 ∉ C then embOdd ⟨w, hwNC⟩ else embOdd ⟨t, htNC⟩)
          (fun w hw => by
            have hwf := Finset.mem_filter.mp hw
            have hadj := (T.induced.mem_neighborFinset _ _).mp hwf.1
            have hwNC := hfork_rayNbr_nc t w htout hft hadj hwf.2
            obtain ⟨a, ha⟩ := hwf.2
            rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            simp only [hwNC]
            exact ⟨(hodd_adj_iff ⟨t, htNC⟩ ⟨w, hwNC⟩).mpr hadj,
              a, hout_ray_pres ⟨t, htNC⟩ ⟨w, hwNC⟩ a htout ha⟩)
          (fun w₁ hw₁ w₂ hw₂ heq => by
            have h1f := Finset.mem_filter.mp hw₁
            have h2f := Finset.mem_filter.mp hw₂
            have h1nc :=
              hfork_rayNbr_nc t w₁ htout hft ((T.induced.mem_neighborFinset _ _).mp h1f.1) h1f.2
            have h2nc :=
              hfork_rayNbr_nc t w₂ htout hft ((T.induced.mem_neighborFinset _ _).mp h2f.1) h2f.2
            simp only [h1nc, h2nc] at heq
            exact congrArg (fun z : NonCore => z.1) (hembOdd_inj heq))
      have hS_sp := Finset.card_filter_add_card_filter_not
        (s := S.coe.neighborFinset (embOdd ⟨t, htNC⟩))
        (p := IsRayNbr S.coe (embOdd ⟨t, htNC⟩))
      have hT_sp := Finset.card_filter_add_card_filter_not
        (s := T.induced.neighborFinset t) (p := IsRayNbr T.induced t)
      have hdeg_eq : (S.coe.neighborFinset (embOdd ⟨t, htNC⟩)).card =
          (T.induced.neighborFinset t).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
        exact hdeg_odd ⟨t, htNC⟩
      have hT_degnl : ((T.induced.neighborFinset t).filter
          (fun w => ¬IsRayNbr T.induced t w)).card = 1 := by
        have h1 := hft.2
        rw [degnl_eq_card_filter] at h1
        have hfeq : (T.induced.neighborFinset t).filter (fun w => ¬IsRayNbr T.induced t w) =
            @Finset.filter _ (fun w => ¬IsRayNbr T.induced t w) _
              (@SimpleGraph.neighborFinset _ T.induced t _) := by
          ext w; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact (congrArg Finset.card hfeq).trans h1
      have hS_degnl : degnl S.coe (embOdd ⟨t, htNC⟩) =
          ((S.coe.neighborFinset (embOdd ⟨t, htNC⟩)).filter
            (fun w => ¬IsRayNbr S.coe (embOdd ⟨t, htNC⟩) w)).card := by
        rw [degnl_eq_card_filter]
      have hS_pos : 1 ≤ degnl S.coe (embOdd ⟨t, htNC⟩) := by
        by_contra h0
        have h0' : ((S.coe.neighborFinset (embOdd ⟨t, htNC⟩)).filter
            (fun w => ¬IsRayNbr S.coe (embOdd ⟨t, htNC⟩) w)).card = 0 := by omega
        have hall_ray : ∀ y : S.verts, S.coe.Adj (embOdd ⟨t, htNC⟩) y →
            IsRayNbr S.coe (embOdd ⟨t, htNC⟩) y := by
          intro y hy
          by_contra hnr
          have hmem : y ∈ (S.coe.neighborFinset (embOdd ⟨t, htNC⟩)).filter
              (fun w => ¬IsRayNbr S.coe (embOdd ⟨t, htNC⟩) w) :=
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy, hnr⟩
          have hpos := Finset.card_pos.mpr ⟨y, hmem⟩
          omega
        have hsrc0 : 3 ≤ S.coe.degree (hIsoE.symm (pV (juncs.getD 0 0) hi0_lt)) := by
          have := hIsoE.degree_eq (hIsoE.symm (pV (juncs.getD 0 0) hi0_lt))
          rw [hIsoE.apply_symm_apply] at this; omega
        have hsrcN : 3 ≤ S.coe.degree
            (hIsoE.symm (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt)) := by
          have := hIsoE.degree_eq (hIsoE.symm (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt))
          rw [hIsoE.apply_symm_apply] at this; omega
        have hne0N : hIsoE.symm (pV (juncs.getD 0 0) hi0_lt) ≠
            hIsoE.symm (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt) := fun h => by
          have := congrArg Subtype.val (hIsoE.symm.injective h)
          have := hw.hpath_nd.getElem_inj_iff.mp this; omega
        obtain ⟨q, hq_ne, hq_deg⟩ : ∃ q : S.verts, q ≠ embOdd ⟨t, htNC⟩ ∧ 3 ≤ S.coe.degree q := by
          by_cases h1 : hIsoE.symm (pV (juncs.getD 0 0) hi0_lt) = embOdd ⟨t, htNC⟩
          · exact ⟨hIsoE.symm (pV (juncs.getD (2 * k * (2 * k) - 1) 0) hiN_lt),
              fun h => hne0N (h1.trans h.symm), hsrcN⟩
          · exact ⟨hIsoE.symm (pV (juncs.getD 0 0) hi0_lt), h1, hsrc0⟩
        let hpq := hS_tree.uniquePath (embOdd ⟨t, htNC⟩) q
        have hpq_pos : 0 < hpq.length := by
          rw [hS_tree.uniquePath_length_eq_dist]
          exact hS_tree.1.pos_dist_of_ne (Ne.symm hq_ne)
        have hstep : S.coe.Adj (embOdd ⟨t, htNC⟩) (hpq.getVert 1) := by
          simpa [hpq.getVert_zero] using hpq.adj_getVert_succ hpq_pos
        obtain ⟨a, ha⟩ := hall_ray (hpq.getVert 1) hstep
        have hsrc_t : IsSource S.coe (embOdd ⟨t, htNC⟩) := by
          simp only [IsSource_def]; rw [hdeg_odd]
          exact Nat.le_trans hft.1 (le_of_eq (hdeg_irrel T.induced t _ _))
        have hq_in_sec : q ∈ hS_tree.sector (embOdd ⟨t, htNC⟩) (hpq.getVert 1) := by
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def]
          exact hpq.getVert_mem_support 1
        have hq_le2 := ((isRayNbrLen_iff_sector hS_tree hsrc_t hstep a).mp ha).1 q hq_in_sec
        omega
      omega
  let imgF : Finset S.verts := FT.attach.image fun ⟨t, ht⟩ => embOdd ⟨t, (hT_to_S t ht).choose⟩
  have himg_sub : imgF ⊆ FS := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨⟨t, ht⟩, _, rfl⟩
    exact (hT_to_S t ht).choose_spec
  have himg_card : imgF.card = FT.card := by
    rw [Finset.card_image_of_injective _ (fun ⟨t₁, _⟩ ⟨t₂, _⟩ h =>
      Subtype.ext (congrArg (fun z : NonCore => z.1) (hembOdd_inj h))), Finset.card_attach]
  have himg_eq : imgF = FS := Finset.eq_of_subset_of_card_le himg_sub (by omega)
  intro v hv_out hfv
  have hv_in : v ∈ imgF := by rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
  rw [Finset.mem_image] at hv_in
  rcases hv_in with ⟨⟨t, ht⟩, _, rfl⟩
  exact hv_out ⟨t, (hT_to_S t ht).choose⟩ (hfork_out t (Finset.mem_filter.mp ht).2) rfl

private theorem caseH_mem_sector_of_mem_uniquePath {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o r t y : V)
    (hrt : hG.IsAncestor o r t) (hy : y ∈ (hG.uniquePath r t).support) :
    hG.IsAncestor o r y := by
  classical
  have hp_ot := hG.uniquePath_isPath o t
  have hdrop := hG.uniquePath_eq_of_isPath (hp_ot.dropUntil hrt)
  have hy_ot : y ∈ (hG.uniquePath o t).support :=
    SimpleGraph.Walk.support_dropUntil_subset_support _ hrt (hdrop ▸ hy)
  have htake := hG.uniquePath_eq_of_isPath (hp_ot.takeUntil hy_ot)
  by_cases hry : r ∈ ((hG.uniquePath o t).takeUntil y hy_ot).support
  · rw [SimpleGraph.IsTree.isAncestor_def, ← htake]; exact hry
  · have hspec_y := SimpleGraph.Walk.take_spec (hG.uniquePath o t) hy_ot
    have hr_in_drop : r ∈ ((hG.uniquePath o t).dropUntil y hy_ot).support := by
      have h1 : r ∈ (hG.uniquePath o t).support := hrt
      rw [← hspec_y, SimpleGraph.Walk.mem_support_append_iff] at h1
      exact h1.resolve_left hry
    have hy_eq_r : y = r := by
      have hdrop_y := hG.uniquePath_eq_of_isPath (hp_ot.dropUntil hy_ot)
      have hrt_sub : r ∈ (hG.uniquePath y t).support := hdrop_y ▸ hr_in_drop
      have h1 : G.dist r t = G.dist r y + G.dist y t := by
        have := (hG.uniquePath_isPath r t).takeUntil hy
        have := (hG.uniquePath_isPath r t).dropUntil hy
        have hsp := SimpleGraph.Walk.take_spec (hG.uniquePath r t) hy
        have hlen := congrArg SimpleGraph.Walk.length hsp
        rw [SimpleGraph.Walk.length_append,
          hG.uniquePath_eq_of_isPath ‹((hG.uniquePath r t).takeUntil y hy).IsPath›,
          hG.uniquePath_eq_of_isPath ‹((hG.uniquePath r t).dropUntil y hy).IsPath›,
          hG.uniquePath_length_eq_dist, hG.uniquePath_length_eq_dist,
          hG.uniquePath_length_eq_dist] at hlen
        exact hlen.symm
      have h2 : G.dist y t = G.dist y r + G.dist r t := by
        have hsp := SimpleGraph.Walk.take_spec (hG.uniquePath y t) hrt_sub
        have hlen := congrArg SimpleGraph.Walk.length hsp
        rw [SimpleGraph.Walk.length_append,
          hG.uniquePath_eq_of_isPath ((hG.uniquePath_isPath y t).takeUntil hrt_sub),
          hG.uniquePath_eq_of_isPath ((hG.uniquePath_isPath y t).dropUntil hrt_sub),
          hG.uniquePath_length_eq_dist, hG.uniquePath_length_eq_dist,
          hG.uniquePath_length_eq_dist] at hlen
        exact hlen.symm
      have h0 : G.dist r y = 0 := by
        rw [SimpleGraph.dist_comm (u := y) (v := r)] at h2; omega
      exact (hG.1.dist_eq_zero_iff.mp h0).symm
    subst hy_eq_r; exact hG.isAncestor_refl o y

/-- Phase-2 structural theorem for Section 4.1 (`lem:unique_fracture_caseH`): in any rainbow
`T`-copy `S` inside `quotientHost ((T, caseHCoreMap ...), x)`, the induced subgraph `S_even` on
even vertices is a tree, and every branch of `S_even` off the unique path between `a0` (colour `0`)
and `aL` (colour `L`) has depth `≤ d`. -/
theorem caseH_rainbow_even_tree_and_depth {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    (hspec : QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays))
    {x : CpHomInstance} (_hx : x.IsValidSurjective) (_hpat : x.pattern = caseHQ k d juncs)
    {S : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.IsRainbow S) :
    let EvenV := {u : S.verts // u.1.1 % 2 = 0}
    let S_even : SimpleGraph EvenV := S.coe.induce {u : S.verts | u.1.1 % 2 = 0}
    ∃ (hSev : S_even.IsTree) (a0 aL : EvenV),
      lookupCol x.host x.colList (a0.1.1.1 / 2) = 0 ∧
      lookupCol x.host x.colList (aL.1.1.1 / 2) = caseHCoreLen k juncs ∧
      ∀ (u w : EvenV), u ∈ (hSev.uniquePath a0 aL).support →
        S_even.Adj u w → w ∉ (hSev.uniquePath a0 aL).support →
        ∀ z ∈ hSev.sector u w, S_even.dist u z ≤ d := by
  classical
  set N := 2 * k * (2 * k) with hN
  set L := caseHCoreLen k juncs with hL
  set i0 := juncs.getD 0 0 with hi0
  set iN := juncs.getD (N - 1) 0 with hiN
  let coreMap := caseHCoreMap k d path juncs rays
  let C := coreVerts coreMap
  have hk := hw.hk
  have hd := hw.hd
  have hN4 : 4 ≤ N := by rw [hN]; nlinarith
  have hi_le : ∀ r, r < N → i0 ≤ juncs.getD r 0 := fun r hr => by
    by_cases hr0 : r = 0
    · subst hr0; exact le_rfl
    · have := caseHJPos_strictMono hw.hjunc (by omega : 0 < r) hr
      simp only [caseHJPos_def] at this; omega
  have h0_lt_N : i0 + 2 * d < iN := by
    have := caseHJPos_strictMono hw.hjunc (by omega : 0 < N - 1) (by omega)
    simp only [caseHJPos_def] at this; omega
  have hi0_pos : 0 < i0 := by have := hw.hbounds.1; omega
  have hiN_lt : iN + 1 < path.length := by have := hw.hbounds.2; rw [← hN] at this; omega
  have hi0_lt : i0 < path.length := by omega
  have hL_eq : L = iN - i0 := by rw [hL, hi0, hiN]; simp only [caseHCoreLen_def]; rw [← hN]
  have hL_pos : 0 < L := by omega
  have hL_lt : i0 + L < path.length := by omega
  obtain ⟨hout_nc, hfork_out, hray_out, hC_tree, _⟩ := caseHWitness_out_props hT hw
  have hIsoE : S.coe ≃g T.induced := Classical.choice hIso
  have hS_tree : S.coe.IsTree := by
    have : Nonempty S.verts := ⟨hIsoE.symm ⟨path[i0]'hi0_lt, hw.hpath_mem _ (List.getElem_mem _)⟩⟩
    refine ⟨⟨fun u v => ?_⟩, fun u p hp => ?_⟩
    · obtain ⟨w⟩ := hT.1.preconnected (hIsoE u) (hIsoE v)
      exact ⟨(w.map hIsoE.symm.toHom).copy (hIsoE.symm_apply_apply u) (hIsoE.symm_apply_apply v)⟩
    · exact hT.2 (p.map hIsoE.toHom) (by
        rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
        refine ⟨?_, fun hnil => hp.2.1 (by cases p <;> simp at hnil ⊢), ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
          exact hp.1.edges_nodup.map (Sym2.map.injective hIsoE.injective)
        · rw [SimpleGraph.Walk.support_map]
          cases hsp : p.support with
          | nil => exact absurd hsp (SimpleGraph.Walk.support_ne_nil p)
          | cons a l =>
            rw [hsp] at hp
            simpa using hp.2.2.map hIsoE.injective)
  -- Basic odd/even vertex structure of `S`.
  have hS_vert_cases : ∀ u : S.verts,
      (∃ g ∈ x.host.vertices, u.1.1 = 2 * g) ∨
      (∃ t ∈ T.vertices, t ∉ C ∧ u.1.1 = 2 * t + 1) := fun u =>
    (quotientHost_mem_vertices_iff u.1.1).mp u.1.2
  let NonCore := {t : {v // v ∈ T.vertices} // t.1 ∉ C}
  let embOdd : NonCore → S.verts := fun t =>
    let hm := quotientRainbow_nonCore_mem hspec hIso hRain t.1.2 t.2
    ⟨⟨2 * t.1.1 + 1, hm.choose⟩, hm.choose_spec⟩
  have hembOdd_val : ∀ t : NonCore, (embOdd t).1.1 = 2 * t.1.1 + 1 := fun _ => rfl
  have hembOdd_inj : Function.Injective embOdd := fun t₁ t₂ h => by
    have hv := congrArg (fun w : S.verts => w.1.1) h
    simp only [hembOdd_val] at hv
    exact Subtype.ext (Subtype.ext (by omega))
  have hodd_eq_emb : ∀ u : S.verts, u.1.1 % 2 = 1 → ∃ t : NonCore, u = embOdd t := by
    intro u hmod
    rcases hS_vert_cases u with ⟨g, _, hge⟩ | ⟨t, htV, htNC, hte⟩
    · omega
    · refine ⟨⟨⟨t, htV⟩, htNC⟩, Subtype.ext (Subtype.ext ?_)⟩
      rw [hte, hembOdd_val]
  have hodd_adj_iff : ∀ t₁ t₂ : NonCore,
      S.coe.Adj (embOdd t₁) (embOdd t₂) ↔ T.toSimpleGraph.Adj t₁.1.1 t₂.1.1 := by
    intro t₁ t₂
    constructor
    · intro hadj
      obtain ⟨e, _, hcol⟩ := quotientRainbow_edge_has_color hadj
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', _, hcase⟩
      have he'_T := (mem_canonicalEdges_iff T e').mp he'
      rcases hcase with ⟨_, _, _, _, _, _, _, _, h1, _⟩ |
          ⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
          ⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
          ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h2; omega
      · simp only [hembOdd_val] at h1; omega
      · simp only [hembOdd_val] at h2; omega
      · simp only [hembOdd_val] at h1 h2
        have ha : t₁.1.1 = e'.1 := by omega
        have hb : t₂.1.1 = e'.2 := by omega
        rw [ha, hb]; exact he'_T.2.2.2
      · simp only [hembOdd_val] at h1 h2
        have ha : t₁.1.1 = e'.2 := by omega
        have hb : t₂.1.1 = e'.1 := by omega
        rw [ha, hb]; exact he'_T.2.2.2.symm
    · intro hadj
      obtain ⟨_, _, hSadj⟩ := quotientRainbow_nonCore_adj hRain t₁.1.2 t₂.1.2 t₁.2 t₂.2 hadj
      exact hSadj
  -- Step 1: `S_even` is a tree (`isTree_of_isAcyclic_and_card_edges`)!
  let EvenV := {u : S.verts // u.1.1 % 2 = 0}
  let S_even : SimpleGraph EvenV := S.coe.induce {u : S.verts | u.1.1 % 2 = 0}
  let embEven : S_even ↪g S.coe := SimpleGraph.Embedding.induce (G := S.coe) _
  have hSev_tree : S_even.IsTree := by
    have hi0C : (⟨path[i0]'hi0_lt, hw.hpath_mem _ (List.getElem_mem _)⟩ :
        {u // u ∈ T.vertices}).1 ∈ C := by
      simp only [C, coreMap, coreVerts_def, caseHCoreMap_def, List.mem_map, List.mem_append,
        List.mem_range]
      refine ⟨(path[i0]'hi0_lt, 0), Or.inl ⟨0, by omega, Prod.ext ?_ rfl⟩, rfl⟩
      simp only [Nat.add_zero, ← hi0]
      exact List.getD_eq_getElem path 0 hi0_lt
    exact caseH_even_tree_aux hspec hIso hRain hS_tree hC_tree ⟨_, hi0C⟩
      embOdd hembOdd_val hembOdd_inj hodd_eq_emb
  -- Step 2: Every `t : NonCore` has `S.coe.degree (embOdd t) = T.induced.degree t.1`!
  have hdeg_odd : ∀ (t : NonCore) [Fintype (S.coe.neighborSet (embOdd t))]
      [Fintype (T.induced.neighborSet t.1)], S.coe.degree (embOdd t) = T.induced.degree t.1 :=
    caseH_deg_odd_aux hT hspec hIso hRain hC_tree
      embOdd hembOdd_val hembOdd_inj hodd_eq_emb hodd_adj_iff
  -- Helper: `pV` shorthand for spine vertices.
  let pV : ∀ i (hi : i < path.length), {u // u ∈ T.vertices} := fun i hi =>
    ⟨path[i]'hi, hw.hpath_mem _ (List.getElem_mem _)⟩
  have hdeg_i0 : 3 ≤ T.induced.degree (pV i0 hi0_lt) := by
    obtain ⟨_, w, hwn, hwp, hwn', _⟩ := hw.hray_at 0 (by omega)
    rw [← hi0] at hwn hwp hwn'
    rw [List.getD_eq_getElem path 0 hi0_lt] at hwn
    rw [List.getD_eq_getElem path 0 (by omega)] at hwp
    rw [List.getD_eq_getElem path 0 (by omega)] at hwn'
    rw [← treeNbrs_length_eq_degree T (pV i0 hi0_lt)]
    have hm1 : path[i0 - 1]'(by omega) ∈ treeNbrs T (path[i0]'hi0_lt) :=
      (mem_treeNbrs_iff T _ _).mpr ⟨hw.hpath_mem _ (List.getElem_mem _), by
        have h1 := (hw.hpath_adj (i0 - 1) (by omega)).symm
        have hel : path[i0 - 1 + 1]'(by omega) = path[i0]'hi0_lt := by congr 1; omega
        rwa [hel] at h1⟩
    have hm2 : path[i0 + 1]'(by omega) ∈ treeNbrs T (path[i0]'hi0_lt) :=
      (mem_treeNbrs_iff T _ _).mpr ⟨hw.hpath_mem _ (List.getElem_mem _),
        hw.hpath_adj i0 (by omega)⟩
    have hne12 : path[i0 - 1]'(by omega) ≠ path[i0 + 1]'(by omega) := fun h => by
      have := hw.hpath_nd.getElem_inj_iff.mp h; omega
    have hsub : ({path[i0 - 1]'(by omega), path[i0 + 1]'(by omega), w} : Finset ℕ) ⊆
        (treeNbrs T (path[i0]'hi0_lt)).toFinset := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [List.mem_toFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne12, hwp.symm]),
      Finset.card_insert_of_notMem (by simp [hwn'.symm]), Finset.card_singleton,
      List.toFinset_card_of_nodup (treeNbrs_nodup T _)] at hcard3
    exact hcard3
  have hdeg_iN : 3 ≤ T.induced.degree (pV iN (by omega)) := by
    obtain ⟨_, w, hwn, hwp, hwn', _⟩ := hw.hray_at (N - 1) (by omega)
    rw [← hiN] at hwn hwp hwn'
    rw [List.getD_eq_getElem path 0 (by omega)] at hwn
    rw [List.getD_eq_getElem path 0 (by omega)] at hwp
    rw [List.getD_eq_getElem path 0 (by omega)] at hwn'
    rw [← treeNbrs_length_eq_degree T (pV iN (by omega))]
    have hm1 : path[iN - 1]'(by omega) ∈ treeNbrs T (path[iN]'(by omega)) :=
      (mem_treeNbrs_iff T _ _).mpr ⟨hw.hpath_mem _ (List.getElem_mem _), by
        have h1 := (hw.hpath_adj (iN - 1) (by omega)).symm
        have hel : path[iN - 1 + 1]'(by omega) = path[iN]'(by omega) := by congr 1; omega
        rwa [hel] at h1⟩
    have hm2 : path[iN + 1]'hiN_lt ∈ treeNbrs T (path[iN]'(by omega)) :=
      (mem_treeNbrs_iff T _ _).mpr ⟨hw.hpath_mem _ (List.getElem_mem _),
        hw.hpath_adj iN hiN_lt⟩
    have hne12 : path[iN - 1]'(by omega) ≠ path[iN + 1]'hiN_lt := fun h => by
      have := hw.hpath_nd.getElem_inj_iff.mp h; omega
    have hsub : ({path[iN - 1]'(by omega), path[iN + 1]'hiN_lt, w} : Finset ℕ) ⊆
        (treeNbrs T (path[iN]'(by omega))).toFinset := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [List.mem_toFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne12, hwp.symm]),
      Finset.card_insert_of_notMem (by simp [hwn'.symm]), Finset.card_singleton,
      List.toFinset_card_of_nodup (treeNbrs_nodup T _)] at hcard3
    exact hcard3
  -- Helper: any ray starting from `u ∈ caseHOut` stays completely inside `caseHOut`, hence maps
  -- under `embOdd` to a ray of the same length in `S`!
  have hi0_lt' : juncs.getD 0 0 < path.length := by omega
  have hiN_eq : juncs.getD (2 * k * (2 * k) - 1) 0 = iN := by rw [← hN, ← hiN]
  have hiN_lt' : juncs.getD (2 * k * (2 * k) - 1) 0 < path.length := by omega
  have hdeg_i0' : 3 ≤ T.induced.degree
      ⟨path[juncs.getD 0 0]'hi0_lt', hw.hpath_mem _ (List.getElem_mem _)⟩ := by
    convert hdeg_i0 using 2
  have hdeg_iN' : 3 ≤ T.induced.degree
      ⟨path[juncs.getD (2 * k * (2 * k) - 1) 0]'hiN_lt', hw.hpath_mem _ (List.getElem_mem _)⟩ := by
    convert hdeg_iN using 2
  have hout_ray_pres : ∀ (u w : NonCore) (a : ℕ), caseHOut hT hw u.1 →
      IsRayNbrLen T.induced u.1 w.1 a →
      IsRayNbrLen S.coe (embOdd u) (embOdd w) a :=
    caseH_out_ray_pres_aux hT hw hi0_lt' hiN_lt' hdeg_i0' hdeg_iN' hout_nc
      embOdd hembOdd_inj hodd_adj_iff hdeg_odd
  -- Step 3: No forks and no rays of length `> d` in `S` outside `embOdd '' caseHOut`!
  have hno_fork_outside : ∀ v : S.verts, (∀ t : NonCore, caseHOut hT hw t.1 → v ≠ embOdd t) →
      ¬IsFork S.coe v :=
    caseH_no_fork_outside_aux hT hw hIsoE hS_tree hi0_lt' hiN_lt' (by omega)
      hdeg_i0' hdeg_iN' hout_nc hfork_out embOdd hembOdd_inj hodd_adj_iff hdeg_odd hout_ray_pres
  have hno_longRay_outside : ∀ (u w : S.verts) (a : ℕ), d < a →
      (∀ t : NonCore, caseHOut hT hw t.1 → u ≠ embOdd t) →
      ¬IsRayNbrLen S.coe u w a := fun u w a hda hu_out =>
    no_pair_outside_of_iso hIsoE a
      (f := fun t ht => embOdd ⟨t, hout_nc t ht⟩)
      (fun _ _ _ _ h => congrArg (fun z : NonCore => z.1) (hembOdd_inj h))
      (fun u' w' h => let ho := hray_out u' w' a hda h; ⟨ho.1, ho.2.1⟩)
      (fun u' w' hu' hw' h => hout_ray_pres ⟨u', hout_nc u' hu'⟩ ⟨w', hout_nc w' hw'⟩ a hu' h)
      (fun t ht => hu_out ⟨t, hout_nc t ht⟩ ht)
  -- Step 4: Construct `a0` (colour `0`) and `aL` (colour `L`) and prove off-spine depth `≤ d`!
  have hi0m_out : caseHOut hT hw (pV (i0 - 1) (by omega)) :=
    Or.inl (hT.isAncestor_refl _ _)
  have hiNp_out : caseHOut hT hw (pV (iN + 1) hiN_lt) :=
    Or.inr (hT.isAncestor_refl _ _)
  have hi0m_nc : (pV (i0 - 1) (by omega)).1 ∉ C := hout_nc _ hi0m_out
  have hiNp_nc : (pV (iN + 1) hiN_lt).1 ∉ C := hout_nc _ hiNp_out
  have hi0_C : (pV i0 hi0_lt).1 ∈ C := by
    simp only [C, coreMap, coreVerts_def, caseHCoreMap_def, List.mem_map, List.mem_append,
      List.mem_range]
    refine ⟨(path[i0]'hi0_lt, 0), Or.inl ⟨0, by omega, Prod.ext ?_ rfl⟩, rfl⟩
    simp only [Nat.add_zero, ← hi0]
    exact List.getD_eq_getElem path 0 hi0_lt
  have hiN_C : (pV iN (by omega)).1 ∈ C := by
    simp only [C, coreMap, coreVerts_def, caseHCoreMap_def, List.mem_map, List.mem_append,
      List.mem_range]
    refine ⟨(path[iN]'(by omega), L), Or.inl ⟨L, by omega, Prod.ext ?_ rfl⟩, rfl⟩
    rw [show juncs.getD 0 0 + L = iN by omega]
    exact List.getD_eq_getElem path 0 (by omega)
  have hadj_0 : T.toSimpleGraph.Adj (pV (i0 - 1) (by omega)).1 (pV i0 hi0_lt).1 := by
    simpa [pV, show i0 - 1 + 1 = i0 by omega] using hw.hpath_adj (i0 - 1) (by omega)
  have hadj_N : T.toSimpleGraph.Adj (pV (iN + 1) hiN_lt).1 (pV iN (by omega)).1 :=
    (hw.hpath_adj iN hiN_lt).symm
  let g0 := rainbow_crossTarget hspec hIso hRain (pV (i0 - 1) (by omega)).2 hi0m_nc hi0_C hadj_0
  let gL := rainbow_crossTarget hspec hIso hRain (pV (iN + 1) hiN_lt).2 hiNp_nc hiN_C hadj_N
  have hg0_sp :=
    rainbow_crossTarget_spec hspec hIso hRain (pV (i0 - 1) (by omega)).2 hi0m_nc hi0_C hadj_0
  have hgL_sp :=
    rainbow_crossTarget_spec hspec hIso hRain (pV (iN + 1) hiN_lt).2 hiNp_nc hiN_C hadj_N
  let a0 : EvenV := ⟨⟨⟨2 * g0.1, hg0_sp.2.choose_spec.choose⟩,
    S.edge_vert hg0_sp.2.choose_spec.choose_spec.symm⟩, Nat.mul_mod_right 2 _⟩
  let aL : EvenV := ⟨⟨⟨2 * gL.1, hgL_sp.2.choose_spec.choose⟩,
    S.edge_vert hgL_sp.2.choose_spec.choose_spec.symm⟩, Nat.mul_mod_right 2 _⟩
  have ha0_col : lookupCol x.host x.colList (a0.1.1.1 / 2) = 0 := by
    change lookupCol x.host x.colList ((2 * g0.1) / 2) = 0
    rw [Nat.mul_div_right _ (by omega), hg0_sp.1]
    have hval0 : (path[i0]'hi0_lt, 0) ∈ coreMap := by
      simp only [coreMap, caseHCoreMap_def, List.mem_append, List.mem_map, List.mem_range]
      refine Or.inl ⟨0, by omega, Prod.ext ?_ rfl⟩
      simp only [Nat.add_zero, ← hi0]
      exact List.getD_eq_getElem path 0 hi0_lt
    exact coreVal_eq_of_mem hspec.nodup_fst hval0
  have haL_col : lookupCol x.host x.colList (aL.1.1.1 / 2) = L := by
    change lookupCol x.host x.colList ((2 * gL.1) / 2) = L
    rw [Nat.mul_div_right _ (by omega), hgL_sp.1]
    have hvalL : (path[iN]'(by omega), L) ∈ coreMap := by
      simp only [coreMap, caseHCoreMap_def, List.mem_append, List.mem_map, List.mem_range]
      refine Or.inl ⟨L, by omega, Prod.ext ?_ rfl⟩
      rw [show juncs.getD 0 0 + L = iN by omega]
      exact List.getD_eq_getElem path 0 (by omega)
    exact coreVal_eq_of_mem hspec.nodup_fst hvalL
  have ha0_adj : S.coe.Adj (embOdd ⟨pV (i0 - 1) (by omega), hi0m_nc⟩) a0.1 :=
    hg0_sp.2.choose_spec.choose_spec
  have haL_adj : S.coe.Adj aL.1 (embOdd ⟨pV (iN + 1) hiN_lt, hiNp_nc⟩) :=
    hgL_sp.2.choose_spec.choose_spec.symm
  refine ⟨hSev_tree, a0, aL, ha0_col, haL_col, ?_⟩
  -- For any `u ∈ (hSev_tree.uniquePath a0 aL).support` and off-path neighbour `w`:
  intro u w hu_mem huw hw_not z hz_sec
  -- Step 4a: Build the path `P_full` in `S.coe` from `embOdd (pV (i0 - 1))` through `P_even` to
  -- `embOdd (pV (iN + 1))`.
  let P_ev := hSev_tree.uniquePath a0 aL
  have hPev_map_path : (P_ev.map embEven.toHom).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact (hSev_tree.uniquePath_isPath a0 aL).support_nodup.map Subtype.val_injective
  let vL : S.verts := embOdd ⟨pV (i0 - 1) (by omega), hi0m_nc⟩
  let vR : S.verts := embOdd ⟨pV (iN + 1) hiN_lt, hiNp_nc⟩
  have hvL_not_ev : ∀ y : EvenV, vL ≠ y.1 := fun y h => by
    have h1 := congrArg (fun q : S.verts => q.1.1) h; simp only [vL, hembOdd_val] at h1
    have := y.2; omega
  have hvR_not_ev : ∀ y : EvenV, vR ≠ y.1 := fun y h => by
    have h1 := congrArg (fun q : S.verts => q.1.1) h; simp only [vR, hembOdd_val] at h1
    have := y.2; omega
  have hvL_ne_vR : vL ≠ vR := fun h => by
    have := congrArg (fun z : NonCore => z.1) (hembOdd_inj h)
    have := hw.hpath_nd.getElem_inj_iff.mp (congrArg Subtype.val this); omega
  have ha0_adj' : S.coe.Adj vL (embEven.toHom a0) := ha0_adj
  have haL_adj' : S.coe.Adj (embEven.toHom aL) vR := haL_adj
  let P_full : S.coe.Walk vL vR :=
    SimpleGraph.Walk.cons ha0_adj'
      ((P_ev.map embEven.toHom).append
        (SimpleGraph.Walk.cons haL_adj' .nil))
  have hPfull_supp : P_full.support = vL :: ((P_ev.map embEven.toHom).support ++ [vR]) := by
    dsimp only [P_full]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
  have hPfull_path : P_full.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hPfull_supp]
    refine List.nodup_cons.mpr ⟨?_, List.Nodup.append hPev_map_path.support_nodup
      (List.nodup_singleton _) ?_⟩
    · simp only [List.mem_append, SimpleGraph.Walk.support_map, List.mem_map, List.mem_singleton]
      rintro (⟨y, _, hy⟩ | hlr)
      · exact hvL_not_ev y hy.symm
      · exact hvL_ne_vR hlr
    · intro y hy1 hy2
      rw [List.mem_singleton] at hy2; subst hy2
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hy1
      rcases hy1 with ⟨y', _, hy'⟩
      exact hvR_not_ev y' hy'.symm
  -- Step 4b: `u.1` is an internal vertex of `P_full`, hence has `2` neighbours on `P_full` plus
  -- `w.1 ∉ P_full.support`, so `3 ≤ S.coe.degree u.1`!
  have hw_not_Pfull : w.1 ∉ P_full.support := by
    rw [hPfull_supp]
    simp only [List.mem_cons, List.mem_append, SimpleGraph.Walk.support_map, List.mem_map,
      List.not_mem_nil, or_false]
    rintro (h1 | ⟨y, hy, hyw⟩ | h2)
    · exact hvL_not_ev w h1.symm
    · exact hw_not (Subtype.ext hyw ▸ hy)
    · exact hvR_not_ev w h2.symm
  have hu_in_Pfull : u.1 ∈ P_full.support := by
    rw [hPfull_supp]
    simp only [List.mem_cons, List.mem_append, SimpleGraph.Walk.support_map, List.mem_map]
    exact Or.inr (Or.inl ⟨u, hu_mem, rfl⟩)
  have hdeg_u_ge3 : 3 ≤ S.coe.degree u.1 := by
    obtain ⟨j, hj_eq, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu_in_Pfull
    have hj_pos : 0 < j := by
      by_contra h0; have : j = 0 := by omega
      subst this; rw [P_full.getVert_zero] at hj_eq; exact hvL_not_ev u hj_eq
    have hj_lt : j < P_full.length := by
      by_contra hge; have : j = P_full.length := by omega
      subst this; rw [P_full.getVert_length] at hj_eq; exact hvR_not_ev u hj_eq
    let n1 := P_full.getVert (j - 1)
    let n2 := P_full.getVert (j + 1)
    have hadj1 : S.coe.Adj u.1 n1 := by
      have h := P_full.adj_getVert_succ (i := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega, hj_eq] at h
      exact h.symm
    have hadj2 : S.coe.Adj u.1 n2 := by rw [← hj_eq]; exact P_full.adj_getVert_succ hj_lt
    have hne12 : n1 ≠ n2 := fun h => by
      dsimp only [n1, n2] at h
      rw [SimpleGraph.Walk.getVert_eq_support_getElem P_full (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem P_full (by omega)] at h
      have := hPfull_path.support_nodup.getElem_inj_iff.mp h; omega
    have hne1w : n1 ≠ w.1 := fun h => hw_not_Pfull (h ▸ P_full.getVert_mem_support (j - 1))
    have hne2w : n2 ≠ w.1 := fun h => hw_not_Pfull (h ▸ P_full.getVert_mem_support (j + 1))
    have hsub : ({n1, n2, w.1} : Finset S.verts) ⊆ S.coe.neighborFinset u.1 := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [SimpleGraph.mem_neighborFinset]
      rcases hy with rfl | rfl | rfl
      · exact hadj1
      · exact hadj2
      · exact huw
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne1w]),
      Finset.card_insert_of_notMem (by simp [hne2w]), Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard
  -- Helper: any vertex on `uniquePath r t` stays in `sector o r` whenever `t ∈ sector o r`.
  have hmem_sector_of_mem_uniquePath : ∀ (o r t y : {v // v ∈ T.vertices}),
      hT.IsAncestor o r t → y ∈ (hT.uniquePath r t).support → hT.IsAncestor o r y :=
    caseH_mem_sector_of_mem_uniquePath hT
  -- Step 4c: `hS_tree.sector u.1 w.1` is disjoint from `embOdd '' caseHOut`!
  have hsec_disj_out : ∀ v ∈ hS_tree.sector u.1 w.1,
      ∀ t : NonCore, caseHOut hT hw t.1 → v ≠ embOdd t := by
    intro v hv_sec t htOut hveq
    subst hveq
    have hvL_not_sec : vL ∉ hS_tree.sector u.1 w.1 := by
      intro hmem
      have hsub := hS_tree.uniquePath_eq_of_isPath (hPfull_path.takeUntil hu_in_Pfull)
      have hrev := hS_tree.uniquePath_reverse vL u.1
      rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
        ← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse, ← hsub] at hmem
      exact hw_not_Pfull (SimpleGraph.Walk.support_takeUntil_subset_support P_full hu_in_Pfull hmem)
    have hvR_not_sec : vR ∉ hS_tree.sector u.1 w.1 := by
      intro hmem
      have hsub := hS_tree.uniquePath_eq_of_isPath (hPfull_path.dropUntil hu_in_Pfull)
      rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def, ← hsub] at hmem
      exact hw_not_Pfull (SimpleGraph.Walk.support_dropUntil_subset_support P_full hu_in_Pfull hmem)
    -- Helper: if `vEnd ∉ sector u.1 w.1` and `wkQ : Walk vEnd (embOdd t)` avoids `u.1`,
    -- contradiction!
    have hcontra_of_avoid : ∀ (vEnd : S.verts) (hvEnd_not : vEnd ∉ hS_tree.sector u.1 w.1)
        (wkQ : S.coe.Walk vEnd (embOdd t)), u.1 ∉ wkQ.support → False := by
      intro vEnd hvEnd_not wkQ hu_not_Q
      have hpath_to_t : ((hS_tree.uniquePath u.1 vEnd).reverse.append
          (hS_tree.uniquePath u.1 (embOdd t))).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        refine List.Nodup.append ((hS_tree.uniquePath_isPath u.1 vEnd).reverse.support_nodup)
          ((hS_tree.uniquePath_isPath u.1 (embOdd t)).support_nodup.tail) ?_
        intro q hq1 hq2
        have hq2' : q ∈ (hS_tree.uniquePath u.1 (embOdd t)).support := List.mem_of_mem_tail hq2
        have hqu : q ≠ u.1 := by
          intro hqu
          have hnd := (hS_tree.uniquePath_isPath u.1 (embOdd t)).support_nodup
          have hcons : u.1 :: (hS_tree.uniquePath u.1 (embOdd t)).support.tail =
              (hS_tree.uniquePath u.1 (embOdd t)).support := by
            have hht := List.cons_head_tail
              (SimpleGraph.Walk.support_ne_nil (hS_tree.uniquePath u.1 (embOdd t)))
            rwa [SimpleGraph.Walk.head_support] at hht
          rw [← hcons] at hnd
          rw [hqu] at hq2
          exact (List.nodup_cons.mp hnd).1 hq2
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq1
        have hq_sec : q ∈ hS_tree.sector u.1 w.1 := by
          have hp_ut := hS_tree.uniquePath_isPath u.1 (embOdd t)
          have hdz_pos : 1 ≤ S.coe.dist u.1 q := hS_tree.1.pos_dist_of_ne (Ne.symm hqu)
          have htake := hS_tree.uniquePath_eq_of_isPath (hp_ut.takeUntil hq2')
          have huwS : S.coe.Adj u.1 w.1 := huw
          have hw_gv1 : (hS_tree.uniquePath u.1 (embOdd t)).getVert 1 = w.1 := by
            have h1 : ((hS_tree.uniquePath u.1 (embOdd t)).takeUntil w.1 hv_sec) =
                SimpleGraph.Walk.cons huwS .nil := by
              rw [hS_tree.uniquePath_eq_of_isPath (hp_ut.takeUntil hv_sec)]
              exact (hS_tree.uniquePath_eq_of_isPath
                (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
                  (by simp [S.coe.ne_of_adj huwS]))).symm
            have hsp := SimpleGraph.Walk.take_spec (hS_tree.uniquePath u.1 (embOdd t)) hv_sec
            have hg := congrArg (fun r => r.getVert 1) hsp
            rw [SimpleGraph.Walk.getVert_append, h1] at hg
            simpa using hg.symm
          have hspec_t := SimpleGraph.Walk.take_spec (hS_tree.uniquePath u.1 (embOdd t)) hq2'
          have ht_pos : 1 ≤ ((hS_tree.uniquePath u.1 (embOdd t)).takeUntil q hq2').length := by
            rw [htake, hS_tree.uniquePath_length_eq_dist]; exact hdz_pos
          have hgv1 := congrArg (fun r => r.getVert 1) hspec_t
          rw [SimpleGraph.Walk.getVert_append] at hgv1
          split_ifs at hgv1 with hlt1
          · rw [hw_gv1] at hgv1
            rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def, ← htake,
              ← hgv1]
            exact SimpleGraph.Walk.getVert_mem_support _ 1
          · have heq1 : ((hS_tree.uniquePath u.1 (embOdd t)).takeUntil q hq2').length = 1 :=
              Nat.le_antisymm (Nat.not_lt.mp hlt1) ht_pos
            rw [heq1, Nat.sub_self, SimpleGraph.Walk.getVert_zero, hw_gv1] at hgv1
            rw [← hgv1]
            exact hS_tree.isAncestor_refl u.1 q
        exact hvEnd_not (hS_tree.isAncestor_trans hq_sec hq1)
      have hu_on_path : u.1 ∈ (hS_tree.uniquePath vEnd (embOdd t)).support := by
        rw [← hS_tree.uniquePath_eq_of_isPath hpath_to_t, SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inr (SimpleGraph.Walk.start_mem_support _)
      have hq_toPath := hS_tree.uniquePath_eq_of_isPath wkQ.toPath.2
      rw [← hq_toPath] at hu_on_path
      exact hu_not_Q (SimpleGraph.Walk.support_toPath_subset_support wkQ hu_on_path)
    rcases htOut with htL | htR
    · set q := hT.uniquePath (pV (i0 - 1) (by omega)) t.1
      have hq_all_out : ∀ y ∈ q.support, (y : {u // u ∈ T.vertices}).1 ∉ C := fun y hy =>
        hout_nc y (Or.inl (hmem_sector_of_mem_uniquePath _ _ _ y htL hy))
      let xQ : Fin (q.length + 1) → S.verts := fun j =>
        embOdd ⟨q.getVert j.1, hq_all_out _ (q.getVert_mem_support j.1)⟩
      have hxQ_adj : ∀ j : Fin q.length, S.coe.Adj (xQ j.castSucc) (xQ j.succ) := fun j =>
        (hodd_adj_iff _ _).mpr (q.adj_getVert_succ j.2)
      let wkQ : S.coe.Walk vL (embOdd t) :=
        (walkOfPath xQ hxQ_adj).copy
          (by dsimp only [xQ, vL]; congr 1; exact Subtype.ext q.getVert_zero)
          (by dsimp only [xQ]; congr 1; exact Subtype.ext q.getVert_length)
      exact hcontra_of_avoid vL hvL_not_sec wkQ (by
        rw [SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map]
        rintro ⟨j, _, hj⟩
        have hval := congrArg (fun z : S.verts => z.1.1) hj
        simp only [xQ, hembOdd_val] at hval; have := u.2; omega)
    · set q := hT.uniquePath (pV (iN + 1) hiN_lt) t.1
      have hq_all_out : ∀ y ∈ q.support, (y : {u // u ∈ T.vertices}).1 ∉ C := fun y hy =>
        hout_nc y (Or.inr (hmem_sector_of_mem_uniquePath _ _ _ y htR hy))
      let xQ : Fin (q.length + 1) → S.verts := fun j =>
        embOdd ⟨q.getVert j.1, hq_all_out _ (q.getVert_mem_support j.1)⟩
      have hxQ_adj : ∀ j : Fin q.length, S.coe.Adj (xQ j.castSucc) (xQ j.succ) := fun j =>
        (hodd_adj_iff _ _).mpr (q.adj_getVert_succ j.2)
      let wkQ : S.coe.Walk vR (embOdd t) :=
        (walkOfPath xQ hxQ_adj).copy
          (by dsimp only [xQ, vR]; congr 1; exact Subtype.ext q.getVert_zero)
          (by dsimp only [xQ]; congr 1; exact Subtype.ext q.getVert_length)
      exact hcontra_of_avoid vR hvR_not_sec wkQ (by
        rw [SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map]
        rintro ⟨j, _, hj⟩
        have hval := congrArg (fun z : S.verts => z.1.1) hj
        simp only [xQ, hembOdd_val] at hval; have := u.2; omega)
  -- Step 4d: Apply `sector_depth_le_of_no_fork_no_longRay` on `S.coe` and transfer `dist` back to
  -- `S_even`!
  have hdist_eq : S_even.dist u z = S.coe.dist u.1 z.1 := by
    have hp_map : ((hSev_tree.uniquePath u z).map embEven.toHom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact (hSev_tree.uniquePath_isPath u z).support_nodup.map Subtype.val_injective
    have heq := hS_tree.uniquePath_eq_of_isPath hp_map
    rw [← hSev_tree.uniquePath_length_eq_dist, ← hS_tree.uniquePath_length_eq_dist]
    change (hSev_tree.uniquePath u z).length =
      (hS_tree.uniquePath (embEven.toHom u) (embEven.toHom z)).length
    rw [← heq, SimpleGraph.Walk.length_map]
  have hz_sec_S : z.1 ∈ hS_tree.sector u.1 w.1 := by
    have hp_map : ((hSev_tree.uniquePath u z).map embEven.toHom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact (hSev_tree.uniquePath_isPath u z).support_nodup.map Subtype.val_injective
    rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def]
    change embEven.toHom w ∈ (hS_tree.uniquePath (embEven.toHom u) (embEven.toHom z)).support
    rw [← hS_tree.uniquePath_eq_of_isPath hp_map, SimpleGraph.Walk.support_map, List.mem_map]
    exact ⟨w, hz_sec, rfl⟩
  rw [hdist_eq]
  exact sector_depth_le_of_no_fork_no_longRay hS_tree huw hdeg_u_ge3
    (fun v hv => hno_fork_outside v (hsec_disj_out v hv))
    (fun a ha => hno_longRay_outside u.1 w.1 a ha (fun t _ h => by
      have h1 := congrArg (fun q : S.verts => q.1.1) h
      simp only [hembOdd_val] at h1; have := u.2; omega))
    z.1 hz_sec_S

end CaseHPhase2

end Papers.arxiv_2301_01696
