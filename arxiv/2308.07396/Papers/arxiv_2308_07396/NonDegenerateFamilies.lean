module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.NonDegenerate
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Basic Non-Degenerate Graph Families (`K_2`, Trees, Degree ≤ 2, Cycles)

Formalization of the basic non-degenerate graph families (`lem:K2-nondeg-rep`,
`cor:tree-nondeg-rep`, and `lem:cycle-nondeg-rep`) from Section 3 (`sec:classes_of_nondeg_graphs`)
of Brandenberg and Stursberg, *Extremal solutions for Network Flow with Differential Constraints --
A Generalization of Spanning Trees* (`arXiv:2308.07396v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_07396.isTopologyNonDegenerate_of_card_le_two`,
  `Papers.arxiv_2308_07396.isTopologyNonDegenerate_of_card_eq_two`,
  `Papers.arxiv_2308_07396.isAlphaTreeNonDegenerate_of_card_eq_two`,
  `Papers.arxiv_2308_07396.k2Network_isAlphaTreeNonDegenerate`: `K_2` and `≤ 2`-vertex families.
- `Papers.arxiv_2308_07396.isTopologyNonDegenerate_of_isTree`,
  `Papers.arxiv_2308_07396.isAlphaTreeNonDegenerate_of_isTree`,
  `Papers.arxiv_2308_07396.star3_isTree_and_nonDegenerate`: tree non-degenerateness and 3-star.
- `Papers.arxiv_2308_07396.isTopologyNonDegenerate_of_degree_le_two`,
  `Papers.arxiv_2308_07396.isAlphaTreeNonDegenerate_of_degree_le_two`,
  `Papers.arxiv_2308_07396.isTopologyNonDegenerate_of_isCycle`,
  `Papers.arxiv_2308_07396.isAlphaTreeNonDegenerate_of_isCycle`,
  `Papers.arxiv_2308_07396.c3Network_isAlphaTreeNonDegenerate`: maximum degree `≤ 2` and cycle
  families.

## Source correspondence & formalization notes

Covers `lem:K2-nondeg-rep`, `cor:tree-nondeg-rep`, and `lem:cycle-nondeg-rep` from
`Paper-Flows.tex`. None.
-/

public section

namespace Papers.arxiv_2308_07396

/-! ### 5. Basic Non-Degenerate Graph Families (`lem:K2-nondeg-rep`, `cor:tree-nondeg-rep`,
`lem:cycle-nondeg-rep`) -/

section BasicFamilies

/-- Every directed graph on at most `2` vertices is topology non-degenerate. -/
theorem isTopologyNonDegenerate_of_card_le_two {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (hcard : Fintype.card V ≤ 2) (src dst : E → V) :
    IsTopologyNonDegenerate src dst :=
  fun G _ _ ↦ card_le_two_imp_isFixedBoundsNonDegenerate hcard G

/-- Any single-edge two-vertex graph (`K_2`) is topology non-degenerate (`lem:K2-nondeg-rep`). -/
theorem isTopologyNonDegenerate_of_card_eq_two {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (hcard : Fintype.card V = 2) (src dst : E → V) :
    IsTopologyNonDegenerate src dst :=
  isTopologyNonDegenerate_of_card_le_two hcard.le src dst

/-- Every `2`-vertex network is alpha-tree non-degenerate (`lem:K2-nondeg-rep`). -/
theorem isAlphaTreeNonDegenerate_of_card_eq_two {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (hcard : Fintype.card V = 2) (G : Network V E) :
    G.IsAlphaTreeNonDegenerate :=
  (isTopologyNonDegenerate_iff_forall_isAlphaTreeNonDegenerate G.src G.dst).mp
    (isTopologyNonDegenerate_of_card_eq_two hcard G.src G.dst) G rfl rfl

/-- `k2Network` is alpha-tree non-degenerate. -/
theorem k2Network_isAlphaTreeNonDegenerate : k2Network.IsAlphaTreeNonDegenerate :=
  isAlphaTreeNonDegenerate_of_card_eq_two (by decide) k2Network

/-- Every tree graph is topology non-degenerate (`cor:tree-nondeg-rep`), proved by strong
induction on `|V|` peeling a leaf across its neighbor cut-vertex via `thm:1-con-nondeg`. -/
theorem isTopologyNonDegenerate_of_isTree.{u, v} {V : Type u} {E : Type v} [Fintype V]
    [Fintype E] [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hT : (underlyingSimpleGraph src dst).IsTree) : IsTopologyNonDegenerate src dst := by
  classical
  suffices h : ∀ (n : ℕ) {V' : Type u} {E' : Type v} [Fintype V'] [Fintype E']
      [DecidableEq V'] [DecidableEq E'] (src' dst' : E' → V'), Fintype.card V' = n →
      (underlyingSimpleGraph src' dst').IsTree → IsTopologyNonDegenerate src' dst' from
    h (Fintype.card V) src dst rfl hT
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V' E' _ _ _ _ src' dst' hcard hT' G hsrc hdst
    by_cases hn : n ≤ 2
    · exact card_le_two_imp_isFixedBoundsNonDegenerate (hcard ▸ hn) G
    · push Not at hn
      have : Nontrivial V' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, hdeg⟩ := SimpleGraph.IsTree.exists_vert_degree_one_of_nontrivial hT'
      obtain ⟨vStar, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      obtain ⟨hne, e₀, he₀⟩ := (underlyingSimpleGraph_adj src' dst' u vStar).mp hadj
      have hnoLoop' : ∀ e : E', src' e ≠ dst' e := fun e ↦ by
        rw [← hsrc, ← hdst]; exact G.noLoop e
      have hanti' : ∀ e₁ e₂ : E', (src' e₁ = src' e₂ ∧ dst' e₁ = dst' e₂) ∨
          (src' e₁ = dst' e₂ ∧ dst' e₁ = src' e₂) → e₁ = e₂ := fun e₁ e₂ h ↦ by
        rw [← hsrc, ← hdst] at h; exact G.antiSymm e₁ e₂ h
      have he_uniq : ∀ e : E', src' e = u ∨ dst' e = u → e = e₀ := fun e hinc ↦ by
        rcases hinc with hs | hd
        · have hd_eq := huniq (dst' e) ⟨by rw [← hs]; exact hnoLoop' e, e, Or.inl ⟨hs, rfl⟩⟩
          rcases he₀ with ⟨hs₀, hd₀⟩ | ⟨hs₀, hd₀⟩
          · exact hanti' e e₀ (Or.inl ⟨hs.trans hs₀.symm, hd_eq.trans hd₀.symm⟩)
          · exact hanti' e e₀ (Or.inr ⟨hs.trans hd₀.symm, hd_eq.trans hs₀.symm⟩)
        · have hs_eq := huniq (src' e) ⟨by rw [← hd]; exact (hnoLoop' e).symm, e, Or.inr ⟨rfl, hd⟩⟩
          rcases he₀ with ⟨hs₀, hd₀⟩ | ⟨hs₀, hd₀⟩
          · exact hanti' e e₀ (Or.inr ⟨hs_eq.trans hd₀.symm, hd.trans hs₀.symm⟩)
          · exact hanti' e e₀ (Or.inl ⟨hs_eq.trans hs₀.symm, hd.trans hd₀.symm⟩)
      let V₁ : Finset V' := (Finset.univ.erase u).erase vStar
      let V₂ : Finset V' := {u}
      let E₁ : Finset E' := Finset.univ.erase e₀
      let E₂ : Finset E' := {e₀}
      have hv₁ : vStar ∉ V₁ := Finset.notMem_erase vStar _
      have hv₂ : vStar ∉ V₂ := fun hm ↦ hne (Finset.mem_singleton.mp hm).symm
      have hV_disj : Disjoint V₁ V₂ := Finset.disjoint_singleton_right.mpr
        (fun hm ↦ Finset.notMem_erase u _ (Finset.mem_of_mem_erase hm))
      have hV₁_eq : insert vStar V₁ = Finset.univ.erase u :=
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ vStar⟩)
      have hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ := by
        rw [← Finset.insert_union, hV₁_eq]; ext x; by_cases hx : x = u <;> simp [V₂, hx]
      have hE_disj : Disjoint E₁ E₂ :=
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase e₀ _)
      have hE_univ : E₁ ∪ E₂ = Finset.univ := by ext x; simp [E₁, E₂]
      have hE₁ : ∀ e ∈ E₁, src' e ∈ insert vStar V₁ ∧ dst' e ∈ insert vStar V₁ := fun e he ↦ by
        rw [hV₁_eq]; have hne₀ := (Finset.mem_erase.mp he).1
        exact ⟨Finset.mem_erase.mpr ⟨fun hs ↦ hne₀ (he_uniq e (Or.inl hs)), Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨fun hd ↦ hne₀ (he_uniq e (Or.inr hd)), Finset.mem_univ _⟩⟩
      have hE₂ : ∀ e ∈ E₂, src' e ∈ insert vStar V₂ ∧ dst' e ∈ insert vStar V₂ := fun e he ↦ by
        rw [Finset.mem_singleton.mp he]; simp only [V₂, Finset.mem_insert, Finset.mem_singleton]
        rcases he₀ with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd]
      let src₁ : ↥E₁ → ↥(insert vStar V₁) := fun e ↦ ⟨src' e.1, (hE₁ e.1 e.2).1⟩
      let dst₁ : ↥E₁ → ↥(insert vStar V₁) := fun e ↦ ⟨dst' e.1, (hE₁ e.1 e.2).2⟩
      let src₂ : ↥E₂ → ↥(insert vStar V₂) := fun e ↦ ⟨src' e.1, (hE₂ e.1 e.2).1⟩
      let dst₂ : ↥E₂ → ↥(insert vStar V₂) := fun e ↦ ⟨dst' e.1, (hE₂ e.1 e.2).2⟩
      have hconn₁ : (underlyingSimpleGraph src₁ dst₁).Connected := by
        have hcomp := hT'.connected.induce_compl_singleton_of_degree_eq_one hdeg
        have : Nonempty ↥(insert vStar V₁) := ⟨⟨vStar, Finset.mem_insert_self vStar V₁⟩⟩
        refine SimpleGraph.Connected.mk fun x y ↦ ?_
        have hmem_c : ∀ z : ↥(insert vStar V₁), z.1 ∈ ({u}ᶜ : Set V') := fun z ↦
          (Finset.mem_erase.mp (by rw [← hV₁_eq]; exact z.2)).1
        obtain ⟨p⟩ := hcomp ⟨x.1, hmem_c x⟩ ⟨y.1, hmem_c y⟩
        have hlift : ∀ {a b : ({u}ᶜ : Set V')}
            (q : ((underlyingSimpleGraph src' dst').induce ({u}ᶜ : Set V')).Walk a b),
            ∀ (ha : a.1 ∈ insert vStar V₁) (hb : b.1 ∈ insert vStar V₁),
            (underlyingSimpleGraph src₁ dst₁).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q; induction q with
          | nil => intro ha hb; exact SimpleGraph.Reachable.rfl
          | @cons a m b hadj q ih =>
            intro ha hb
            have hm : m.1 ∈ insert vStar V₁ := by
              rw [hV₁_eq]; exact Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩
            obtain ⟨hneq, e, he⟩ := (underlyingSimpleGraph_adj src' dst' a.1 m.1).mp hadj
            have hne₀ : e ≠ e₀ := fun heq ↦ by
              subst heq
              rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases he₀ with ⟨hs₀, hd₀⟩ | ⟨hs₀, hd₀⟩ <;>
                [exact a.2 (hs.symm.trans hs₀); exact m.2 (hd.symm.trans hd₀);
                 exact m.2 (hs.symm.trans hs₀); exact a.2 (hd.symm.trans hd₀)]
            have he₁ : e ∈ E₁ := Finset.mem_erase.mpr ⟨hne₀, Finset.mem_univ e⟩
            have hstep : (underlyingSimpleGraph src₁ dst₁).Adj ⟨a.1, ha⟩ ⟨m.1, hm⟩ := by
              refine ⟨fun h ↦ hneq (congrArg (Subtype.val : ↥(insert vStar V₁) → V') h),
                ⟨e, he₁⟩, ?_⟩
              rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> [left; right] <;>
                exact ⟨Subtype.ext hs, Subtype.ext hd⟩
            exact hstep.reachable.trans (ih hm hb)
        exact hlift p x.2 y.2
      have hacyc₁ : (underlyingSimpleGraph src₁ dst₁).IsAcyclic := by
        let hom : underlyingSimpleGraph src₁ dst₁ →g underlyingSimpleGraph src' dst' :=
          { toFun := Subtype.val
            map_rel' := fun {x y} hxy ↦ by
              rcases (underlyingSimpleGraph_adj src₁ dst₁ x y).mp hxy with ⟨hne, e, he⟩
              refine ⟨fun h ↦ hne (Subtype.ext h), e.1, ?_⟩
              rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> [left; right] <;>
                exact ⟨congrArg Subtype.val hs, congrArg Subtype.val hd⟩ }
        exact hT'.isAcyclic.comap hom Subtype.coe_injective
      have hcard₁ : Fintype.card ↥(insert vStar V₁) = n - 1 := by
        rw [Fintype.card_coe, hV₁_eq, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, hcard]
      have hnd₁ := ih (n - 1) (by omega) src₁ dst₁ hcard₁ ⟨hconn₁, hacyc₁⟩
      have hconn₂ : (underlyingSimpleGraph src₂ dst₂).Connected := by
        have : Nonempty ↥(insert vStar V₂) := ⟨⟨vStar, Finset.mem_insert_self vStar V₂⟩⟩
        refine SimpleGraph.Connected.mk fun x y ↦ ?_
        have hu_mem : u ∈ insert vStar V₂ := Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
        have hv_mem : vStar ∈ insert vStar V₂ := Finset.mem_insert_self vStar V₂
        have hadj_uv : (underlyingSimpleGraph src₂ dst₂).Adj ⟨u, hu_mem⟩ ⟨vStar, hv_mem⟩ := by
          refine ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨e₀, Finset.mem_singleton_self e₀⟩, ?_⟩
          rcases he₀ with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> [left; right] <;>
            exact ⟨Subtype.ext hs, Subtype.ext hd⟩
        have hx_cases : x = ⟨u, hu_mem⟩ ∨ x = ⟨vStar, hv_mem⟩ :=
          (Finset.mem_insert.mp x.2).elim (fun h ↦ Or.inr (Subtype.ext h))
            (fun h ↦ Or.inl (Subtype.ext (Finset.mem_singleton.mp h)))
        have hy_cases : y = ⟨u, hu_mem⟩ ∨ y = ⟨vStar, hv_mem⟩ :=
          (Finset.mem_insert.mp y.2).elim (fun h ↦ Or.inr (Subtype.ext h))
            (fun h ↦ Or.inl (Subtype.ext (Finset.mem_singleton.mp h)))
        rcases hx_cases with rfl | rfl <;> rcases hy_cases with rfl | rfl <;>
          [exact SimpleGraph.Reachable.rfl; exact hadj_uv.reachable;
           exact hadj_uv.symm.reachable; exact SimpleGraph.Reachable.rfl]
      have hcard₂ : Fintype.card ↥(insert vStar V₂) = 2 := by
        rw [Fintype.card_coe, Finset.card_insert_of_notMem hv₂, Finset.card_singleton]
      exact isTopologyNonDegenerate_cutVertex src' dst' vStar V₁ V₂ E₁ E₂
        hV_disj hv₁ hv₂ hV_univ hE_disj hE_univ hE₁ hE₂ hconn₁ hconn₂ hnd₁
        (isTopologyNonDegenerate_of_card_eq_two hcard₂ src₂ dst₂) G hsrc hdst

/-- Every network whose underlying simple graph is a tree is alpha-tree non-degenerate
(`cor:tree-nondeg-rep`). -/
theorem isAlphaTreeNonDegenerate_of_isTree {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E)
    (hT : (underlyingSimpleGraph G.src G.dst).IsTree) : G.IsAlphaTreeNonDegenerate :=
  (isTopologyNonDegenerate_iff_forall_isAlphaTreeNonDegenerate G.src G.dst).mp
    (isTopologyNonDegenerate_of_isTree hT) G rfl rfl

/-- Directed 3-star `K_{1,3}` on `Fin 4` (`0 → 1`, `0 → 2`, `0 → 3`). -/
@[expose] def star3Src : Fin 3 → Fin 4 := ![0, 0, 0]

/-- Destination vertices of the directed 3-star `K_{1,3}`. -/
@[expose] def star3Dst : Fin 3 → Fin 4 := ![1, 2, 3]

theorem star3Src_def : star3Src = ![0, 0, 0] := rfl
theorem star3Dst_def : star3Dst = ![1, 2, 3] := rfl
@[simp] theorem star3Src_apply (e : Fin 3) : star3Src e = (![0, 0, 0] : Fin 3 → Fin 4) e := rfl
@[simp] theorem star3Dst_apply (e : Fin 3) : star3Dst e = (![1, 2, 3] : Fin 3 → Fin 4) e := rfl

/-- The 3-star `K_{1,3}` is a tree with center degree `3` and is topology non-degenerate. -/
theorem star3_isTree_and_nonDegenerate :
    (underlyingSimpleGraph star3Src star3Dst).IsTree ∧
      (underlyingSimpleGraph star3Src star3Dst).degree 0 = 3 ∧
      IsTopologyNonDegenerate star3Src star3Dst := by
  have hconn : (underlyingSimpleGraph star3Src star3Dst).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    have h01 : (underlyingSimpleGraph star3Src star3Dst).Adj 0 1 :=
      underlyingSimpleGraph_adj_of_edge (e := (0 : Fin 3)) (by decide)
    have h02 : (underlyingSimpleGraph star3Src star3Dst).Adj 0 2 :=
      underlyingSimpleGraph_adj_of_edge (e := (1 : Fin 3)) (by decide)
    have h03 : (underlyingSimpleGraph star3Src star3Dst).Adj 0 3 :=
      underlyingSimpleGraph_adj_of_edge (e := (2 : Fin 3)) (by decide)
    fin_cases v <;> [exact SimpleGraph.Reachable.rfl; exact h01.reachable;
      exact h02.reachable; exact h03.reachable]
  have hcard : Nat.card (underlyingSimpleGraph star3Src star3Dst).edgeSet + 1 =
      Nat.card (Fin 4) := by
    have hset : (underlyingSimpleGraph star3Src star3Dst).edgeSet =
        {s(0, 1), s(0, 2), s(0, 3)} := by
      ext x; induction x using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, underlyingSimpleGraph_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        fin_cases u <;> fin_cases v <;> decide
    change (underlyingSimpleGraph star3Src star3Dst).edgeSet.ncard + 1 = Nat.card (Fin 4)
    rw [hset, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h12 : s((0 : Fin 4), 1) ∉ ({s(0, 2), s(0, 3)} : Set (Sym2 (Fin 4))) := by decide
    have h23 : s((0 : Fin 4), 2) ∉ ({s(0, 3)} : Set (Sym2 (Fin 4))) := by decide
    rw [Set.ncard_insert_of_notMem h12, Set.ncard_insert_of_notMem h23, Set.ncard_singleton]
  have hT : (underlyingSimpleGraph star3Src star3Dst).IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  have hdeg0 : (underlyingSimpleGraph star3Src star3Dst).degree 0 = 3 := by
    have hn : (underlyingSimpleGraph star3Src star3Dst).neighborFinset 0 = {1, 2, 3} := by
      ext w; rw [SimpleGraph.mem_neighborFinset, underlyingSimpleGraph_adj]
      fin_cases w <;> decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]; decide
  exact ⟨hT, hdeg0, isTopologyNonDegenerate_of_isTree hT⟩

/-- Every directed graph whose underlying simple graph has maximum degree at most `2` is topology
non-degenerate. -/
theorem isTopologyNonDegenerate_of_degree_le_two {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hdeg : ∀ v : V, (underlyingSimpleGraph src dst).degree v ≤ 2) :
    IsTopologyNonDegenerate src dst := by
  intro G hsrc hdst; rw [isFixedBoundsNonDegenerate_iff]; intro f hf
  have hdegG : ∀ v : V, (underlyingSimpleGraph G.src G.dst).degree v ≤ 2 := by
    rw [hsrc, hdst]; exact hdeg
  exact mem_extremePoints_iff_exists_isAlphaTree_conformsWith_of_degree_le_two G hdegG hf

/-- Every network of maximum degree at most `2` is alpha-tree non-degenerate. -/
theorem isAlphaTreeNonDegenerate_of_degree_le_two {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E)
    (hdeg : ∀ v : V, (underlyingSimpleGraph G.src G.dst).degree v ≤ 2) :
    G.IsAlphaTreeNonDegenerate :=
  (isTopologyNonDegenerate_iff_forall_isAlphaTreeNonDegenerate G.src G.dst).mp
    (isTopologyNonDegenerate_of_degree_le_two hdeg) G rfl rfl

/-- Every cycle graph (`≃g SimpleGraph.cycleGraph n` for `n ≥ 3`) is topology non-degenerate
(`lem:cycle-nondeg-rep`). -/
theorem isTopologyNonDegenerate_of_isCycle {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hcyc : ∃ n : ℕ, 3 ≤ n ∧
      Nonempty (underlyingSimpleGraph src dst ≃g SimpleGraph.cycleGraph n)) :
    IsTopologyNonDegenerate src dst := by
  obtain ⟨n, hn, ⟨iso⟩⟩ := hcyc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine isTopologyNonDegenerate_of_degree_le_two fun v ↦ ?_
  rw [(iso.degree_eq v).symm, SimpleGraph.cycleGraph_degree_three_le]

/-- Every network whose underlying simple graph is an undirected cycle is alpha-tree
non-degenerate (`lem:cycle-nondeg-rep`). -/
theorem isAlphaTreeNonDegenerate_of_isCycle {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (hcyc : ∃ n : ℕ, 3 ≤ n ∧
      Nonempty (underlyingSimpleGraph G.src G.dst ≃g SimpleGraph.cycleGraph n)) :
    G.IsAlphaTreeNonDegenerate :=
  (isTopologyNonDegenerate_iff_forall_isAlphaTreeNonDegenerate G.src G.dst).mp
    (isTopologyNonDegenerate_of_isCycle hcyc) G rfl rfl

/-- `c3Network` is alpha-tree non-degenerate. -/
theorem c3Network_isAlphaTreeNonDegenerate : c3Network.IsAlphaTreeNonDegenerate :=
  isAlphaTreeNonDegenerate_of_degree_le_two c3Network fun v ↦ (c3Network_degree_eq_two v).le

end BasicFamilies

end Papers.arxiv_2308_07396
