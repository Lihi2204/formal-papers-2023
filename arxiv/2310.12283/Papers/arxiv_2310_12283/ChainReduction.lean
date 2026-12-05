module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.FourConnectedChain
public import Papers.arxiv_2310_12283.CycleSquareMinor
public import Papers.arxiv_2310_12283.CubicLineGraphMinor

/-!
# Contraction-Chain Reductions and Repeated $4$-Splits from $C_5^2$

This module formalizes the contraction-chain structural reductions for $4$-connected
$(K_{3,3}+v)$-minor-free simple graphs under standard Lean axioms and the contraction-chain /
cubic line-graph pillars in `PaperLib.Combinatorics.GraphMinor.FourConnectedChain`:

1. **`thm_chain1`, `thm_chain2_planar`, `thm_chain2_nonplanar`, `thm_chain2`**: Martinov's and
   Qin–Ding's $4$-connected contraction chain reductions formulated in terms of
   `InCycleSquareClass` and `InCubicCycFourLineGraphClass`.
2. **`thm_jia_forward`, `thm_jia_converse_three`, `thm_jia_repaired_iff`**: forward reduction
   and repaired characterization of finite $4$-connected $(K_{3,3}+v)$-minor-free graphs.
3. **`isVertexConnected_four_and_isRepeatedFourSplit_and_isMinor_k33PlusV_completeGraph_fin7`**:
   genuine-carrier counterexample showing `completeGraph (Fin 7)` is a $4$-connected repeated
   $4$-split of $C_5^2$ that contains a $K_{3,3}+v$ minor.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

/-- Martinov's $4$-connected contraction chain theorem: every finite $4$-vertex-connected simple
graph admits a $4$-connected contraction chain to a finite graph `H` in `InCycleSquareClass` or
`InCubicCycFourLineGraphClass`. -/
theorem thm_chain1 {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), G.IsFourConnectedChain H ∧
      (InCycleSquareClass H ∨ InCubicCycFourLineGraphClass H) := by
  obtain ⟨m, H, hchain, (⟨n, hn, hC⟩ | ⟨k, R, h3, hcyc, hL⟩)⟩ :=
    martinov_exists_fourConnectedChain h4
  · exact ⟨m, H, hchain, Or.inl (inCycleSquareClass_iff_exists_five_le.mpr ⟨n, hn, hC⟩)⟩
  · exact ⟨m, H, hchain, Or.inr (inCubicCycFourLineGraphClass_iff.mpr ⟨k, R, h3, hcyc, hL⟩)⟩

/-- Planar branch of Qin–Ding's contraction chain theorem: a finite planar $4$-vertex-connected
graph outside `InCycleSquareClass` and `InCubicCycFourLineGraphClass` has a $4$-connected
contraction chain to `cyclePowerGraph 6 2`. -/
theorem thm_chain2_planar {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hnotCL : ¬ InCycleSquareClass G ∧ ¬ InCubicCycFourLineGraphClass G)
    (hplan : G.IsTopologicallyPlanar) :
    G.IsFourConnectedChain (cyclePowerGraph 6 2) :=
  qin_ding_planar_fourConnectedChain h4 hplan
    (fun n hn ↦ not_nonempty_iff.mp fun hne ↦
      hnotCL.1 (inCycleSquareClass_iff_exists_five_le.mpr ⟨n, hn, hne⟩))
    (fun m R h3 hcyc ↦ not_nonempty_iff.mp fun hne ↦
      hnotCL.2 (inCubicCycFourLineGraphClass_iff.mpr ⟨m, R, h3, hcyc, hne⟩))

/-- Non-planar branch of Qin–Ding's contraction chain theorem: a finite non-planar
$4$-vertex-connected graph outside `InCycleSquareClass` and `InCubicCycFourLineGraphClass` has a
$4$-connected contraction chain to `completeGraph (Fin 5)`. -/
theorem thm_chain2_nonplanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hnotCL : ¬ InCycleSquareClass G ∧ ¬ InCubicCycFourLineGraphClass G)
    (hnonplan : ¬ G.IsTopologicallyPlanar) :
    G.IsFourConnectedChain (completeGraph (Fin 5)) :=
  qin_ding_nonplanar_fourConnectedChain h4 hnonplan
    (fun n hn ↦ not_nonempty_iff.mp fun hne ↦
      hnotCL.1 (inCycleSquareClass_iff_exists_five_le.mpr ⟨n, hn, hne⟩))
    (fun m R h3 hcyc ↦ not_nonempty_iff.mp fun hne ↦
      hnotCL.2 (inCubicCycFourLineGraphClass_iff.mpr ⟨m, R, h3, hcyc, hne⟩))

/-- Combined Qin–Ding $4$-connected contraction chain theorem. -/
theorem thm_chain2 {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hnotCL : ¬ InCycleSquareClass G ∧ ¬ InCubicCycFourLineGraphClass G) :
    (G.IsTopologicallyPlanar ∧ G.IsFourConnectedChain (cyclePowerGraph 6 2)) ∨
      (¬ G.IsTopologicallyPlanar ∧ G.IsFourConnectedChain (completeGraph (Fin 5))) := by
  by_cases hplan : G.IsTopologicallyPlanar
  · exact Or.inl ⟨hplan, thm_chain2_planar h4 hnotCL hplan⟩
  · exact Or.inr ⟨hplan, thm_chain2_nonplanar h4 hnotCL hplan⟩

/-- Forward structural characterization of Jia–Kou–Qin–Yang: every finite $4$-vertex-connected
$(K_{3,3}+v)$-minor-free graph is topologically planar, in `InOddCycleSquareClass`, isomorphic to
`L(K_{3,3})`, or obtained from `cyclePowerGraph 5 2` by repeated $4$-splits. -/
theorem thm_jia_forward {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) (hfree : ¬ IsMinor k33PlusV G) :
    G.IsTopologicallyPlanar ∨ InOddCycleSquareClass G ∨
      Nonempty (G ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) ∨
        (cyclePowerGraph 5 2).IsRepeatedFourSplit G := by
  by_cases hplan : G.IsTopologicallyPlanar
  · exact Or.inl hplan
  · by_cases hC : InCycleSquareClass G
    · rcases inCycleSquareClass_iff.mp hC with hEven | hOdd
      · exact (hplan (isTopologicallyPlanar_of_inEvenCycleSquareClass hEven)).elim
      · exact Or.inr (Or.inl hOdd)
    · by_cases hL : InCubicCycFourLineGraphClass G
      · obtain ⟨m, R, h3, hcyc, ⟨e⟩⟩ := inCubicCycFourLineGraphClass_iff.mp hL
        have hnonplan_R : ¬ R.lineGraph.IsTopologicallyPlanar :=
          fun hp ↦ hplan (e.isTopologicallyPlanar_iff.mpr hp)
        have hfree_R : ¬ IsMinor k33PlusV R.lineGraph :=
          fun hm ↦ hfree ((Iso.isMinor_congr_right e).mpr hm)
        obtain ⟨f⟩ := jia_kou_qin_yang_cubic_lineGraph_not_isMinor_k33PlusV
          h3 hcyc hnonplan_R hfree_R
        exact Or.inr (Or.inr (Or.inl ⟨e.trans f.lineGraph⟩))
      · have hchain := thm_chain2_nonplanar h4 ⟨hC, hL⟩ hplan
        exact Or.inr (Or.inr (Or.inr
          ((Iso.isRepeatedFourSplit_congr cyclePowerFiveIso (Iso.refl : G ≃g G)).mpr
            hchain.isRepeatedFourSplit)))

/-- Every graph that is topologically planar, in `InOddCycleSquareClass`, or isomorphic to
`L(K_{3,3})` excludes $K_{3,3}+v$ as a minor. -/
theorem thm_jia_converse_three {V : Type*} {G : SimpleGraph V}
    (h : G.IsTopologicallyPlanar ∨ InOddCycleSquareClass G ∨
      Nonempty (G ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)) :
    ¬ IsMinor k33PlusV G := by
  rcases h with hplan | hOdd | hL
  · exact not_isMinor_k33PlusV_of_isTopologicallyPlanar hplan
  · obtain ⟨k, hk, ⟨e⟩⟩ := inOddCycleSquareClass_iff.mp hOdd
    exact fun hmin ↦ not_isMinor_k33PlusV_cyclePowerGraph (by omega)
      ((Iso.isMinor_congr_right e).mp hmin)
  · obtain ⟨e⟩ := hL
    exact fun hmin ↦ not_isMinor_k33PlusV_lineGraph_completeBipartiteGraph_fin3
      ((Iso.isMinor_congr_right e).mp hmin)

/-- Repaired biconditional version of Jia–Kou–Qin–Yang: a finite $4$-vertex-connected graph is
$(K_{3,3}+v)$-minor-free if and only if it is planar, in `InOddCycleSquareClass`, isomorphic to
`L(K_{3,3})`, or a $(K_{3,3}+v)$-minor-free repeated $4$-split of `cyclePowerGraph 5 2`. -/
theorem thm_jia_repaired_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) :
    ¬ IsMinor k33PlusV G ↔
      G.IsTopologicallyPlanar ∨ InOddCycleSquareClass G ∨
        Nonempty (G ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) ∨
          ((cyclePowerGraph 5 2).IsRepeatedFourSplit G ∧ ¬ IsMinor k33PlusV G) := by
  refine ⟨fun hfree ↦ ?_, fun h ↦ ?_⟩
  · rcases thm_jia_forward h4 hfree with h1 | h2 | h3 | h4s
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨h4s, hfree⟩))
  · rcases h with h1 | h2 | h3 | h4s
    · exact thm_jia_converse_three (Or.inl h1)
    · exact thm_jia_converse_three (Or.inr (Or.inl h2))
    · exact thm_jia_converse_three (Or.inr (Or.inr h3))
    · exact h4s.2

/-- Genuine-carrier counterexample to the literal converse of Jia–Kou–Qin–Yang: `completeGraph
(Fin 7)` is $4$-vertex-connected and obtained from `cyclePowerGraph 5 2` by two $4$-splits, yet
contains $K_{3,3}+v$ as a minor. -/
theorem isVertexConnected_four_and_isRepeatedFourSplit_and_isMinor_k33PlusV_completeGraph_fin7 :
    (completeGraph (Fin 7)).IsVertexConnected 4 ∧
      (cyclePowerGraph 5 2).IsRepeatedFourSplit (completeGraph (Fin 7)) ∧
        IsMinor k33PlusV (completeGraph (Fin 7)) := by
  have hk_conn : ∀ m : ℕ, 5 ≤ m → (completeGraph (Fin m)).IsVertexConnected 4 := fun m hm ↦ by
    rw [isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_cast,
      fun _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    by_cases huv : u = v
    · exact huv ▸ Reachable.refl _
    · exact Adj.reachable huv
  have hk_split : ∀ m : ℕ, 5 ≤ m →
      (completeGraph (Fin m)).IsFourSplit (completeGraph (Fin (m + 1))) := fun m hm ↦ by
    have : NeZero m := ⟨by omega⟩
    rw [isFourSplit_iff]
    simp only [isFourSplitAt_iff]
    refine ⟨0, (completeGraph (Fin m)).neighborSet 0, (completeGraph (Fin m)).neighborSet 0,
      Set.Subset.rfl, Set.Subset.rfl, Set.union_self _, ?_, ?_, ⟨?_⟩⟩
    · have hc : ((completeGraph (Fin m)).neighborSet 0).ncard = m - 1 := by
        rw [← (completeGraph (Fin m)).coe_neighborFinset 0, Set.ncard_coe_finset]
        have heq : (completeGraph (Fin m)).neighborFinset 0 = Finset.univ.erase 0 := by ext x; simp
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      omega
    · have hc : ((completeGraph (Fin m)).neighborSet 0).ncard = m - 1 := by
        rw [← (completeGraph (Fin m)).coe_neighborFinset 0, Set.ncard_coe_finset]
        have heq : (completeGraph (Fin m)).neighborFinset 0 = Finset.univ.erase 0 := by ext x; simp
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      omega
    · have h1m : (1 : Fin (m + 1)).val = 1 :=
        (Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (by omega))
      let e₀ : Fin (m + 1) ≃ ({x : Fin m // x ≠ 0} ⊕ Bool) :=
        { toFun := fun i ↦ if hi0 : i = 0 then .inr false
            else if hi1 : i = 1 then .inr true
            else .inl ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
              fun h ↦ hi1 (Fin.ext (by
                have h0v : i.val ≠ 0 := fun h0 ↦ hi0 (Fin.ext (by rw [Fin.val_zero]; exact h0))
                have hv := congrArg Fin.val h
                dsimp only at hv
                rw [Fin.val_zero] at hv
                rw [h1m]
                omega))⟩
          invFun := fun u ↦ match u with
            | .inr false => 0
            | .inr true => 1
            | .inl x => ⟨x.1.val + 1, by have := x.1.isLt; omega⟩
          left_inv := fun i ↦ by
            dsimp only; split_ifs with h0 h1
            · exact h0.symm
            · exact h1.symm
            · ext; dsimp only
              have h0v : i.val ≠ 0 := fun h ↦ h0 (Fin.ext (by rw [Fin.val_zero]; exact h))
              omega
          right_inv := fun u ↦ by
            rcases u with ⟨x, hx⟩ | (_ | _)
            · have hx0 : x.val ≠ 0 := fun h ↦ hx (Fin.ext (by rw [Fin.val_zero]; exact h))
              have hxne1 : (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin (m + 1)) ≠ 1 :=
                fun h ↦ hx0 (by
                  have hv := congrArg Fin.val h; dsimp only at hv; rw [h1m] at hv; omega)
              have hxne0 : (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin (m + 1)) ≠ 0 :=
                fun h ↦ by
                  have hv := congrArg Fin.val h; dsimp only at hv; rw [Fin.val_zero] at hv; omega
              simp only [hxne0, ↓reduceDIte, hxne1]
              exact congrArg Sum.inl (Subtype.ext (Fin.ext (by simp)))
            · simp
            · simp [show (1 : Fin (m + 1)) ≠ 0 from Fin.ne_of_val_ne (by
                rw [h1m, Fin.val_zero]; omega)] }
      refine { toEquiv := e₀, map_rel_iff' := fun {u v} ↦ ?_ }
      change ((completeGraph (Fin m)).fourSplit 0 _ _).Adj (e₀ u) (e₀ v) ↔ u ≠ v
      refine ⟨fun hadj huv ↦ hadj.ne (congrArg e₀ huv), fun huv ↦ ?_⟩
      rcases hu : e₀ u with x | b₁ <;> rcases hv : e₀ v with y | b₂
      · exact fourSplit_adj_inl_inl.mpr (fun hxy ↦
          huv (e₀.injective (hu.trans ((congrArg Sum.inl (Subtype.ext hxy)).trans hv.symm))))
      · cases b₂
        · exact fourSplit_adj_inl_inr_false.mpr
            (by rw [mem_neighborSet, completeGraph_eq_top, top_adj]; exact x.2.symm)
        · exact fourSplit_adj_inl_inr_true.mpr
            (by rw [mem_neighborSet, completeGraph_eq_top, top_adj]; exact x.2.symm)
      · cases b₁
        · exact fourSplit_adj_inr_false_inl.mpr
            (by rw [mem_neighborSet, completeGraph_eq_top, top_adj]; exact y.2.symm)
        · exact fourSplit_adj_inr_true_inl.mpr
            (by rw [mem_neighborSet, completeGraph_eq_top, top_adj]; exact y.2.symm)
      · exact fourSplit_adj_inr_inr.mpr (fun hb ↦
          huv (e₀.injective (hu.trans ((congrArg Sum.inr hb).trans hv.symm))))
  refine ⟨hk_conn 7 (by omega), ?_, ?_⟩
  · have h56 := IsRepeatedFourSplit.of_isFourSplit (hk_split 5 (le_rfl))
    have h67 := IsRepeatedFourSplit.of_isFourSplit (hk_split 6 (by omega))
    exact (Iso.isRepeatedFourSplit_congr cyclePowerFiveIso
      (Iso.refl : completeGraph (Fin 7) ≃g _)).mpr (h56.trans h67)
  · refine isMinor_k33PlusV_of_branchMap (fun w ↦ {Fintype.equivFin (Option (Fin 3 ⊕ Fin 3)) w})
      (fun _ ↦ Finset.singleton_nonempty _) (fun _ _ hx _ hy ↦
        Or.inl ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
      (fun u v huv ↦ Finset.disjoint_singleton.mpr ((Fintype.equivFin _).injective.ne huv))
      fun u v huv ↦ ⟨_, Finset.mem_singleton_self _, _, Finset.mem_singleton_self _,
        (Fintype.equivFin _).injective.ne huv.ne⟩

end Papers.arxiv_2310_12283
