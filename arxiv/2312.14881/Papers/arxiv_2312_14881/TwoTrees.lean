module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MacKenzie Carr, Eun-Kyung Cho, Nicholas
   Crawford, Vesna Iršič, Leilani Pai, Rebecca Robinson, "On the interval coloring impropriety
   of graphs", arXiv:2312.14881, https://arxiv.org/abs/2312.14881. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.ImproprietyBounds
public import PaperLib.Combinatorics.IntervalEdgeColoring.ImproprietyPillar
public import PaperLib.Combinatorics.SimpleGraph.KTree
public import PaperLib.Combinatorics.SimpleGraph.TwoPath

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Papers.arxiv_2312_14881.Defs

/-!
# Interval Coloring Impropriety of `2`-Trees and `2`-Paths (`arXiv:2312.14881`, Section 4.1)

Formalizes Section 4.1 (`May_30_Interval_Coloring.tex:434-705`) of `arXiv:2312.14881v2`:
- Explicit proper interval `3`-coloring of `SimpleGraph.diamondGraph`,
- Upper bound `μ_int(G) ≤ ⌈Δ(G) / 3⌉` for every `2`-tree with `Δ(G) ≥ 3`,
- Sharpness at `Δ(G) = 2` (`K_3` has `μ_int = 2 > ⌈2 / 3⌉`) and the `2`-tree conjecture,
- Interval colorability (`μ_int = 1`) of squares of paths `(pathGraph n).graphPower 2` for `n ≥ 4`
  (`\label{prop:2-paths}` and `\label{fig:2-paths}`),
- Upper bound `μ_int(G) ≤ 2` for every `2`-path.

## Source correspondence

Corresponds to Section 4.1 (`May_30_Interval_Coloring.tex:434-705`) of `arXiv:2312.14881v2`:
- `\label{fig:diamond}` (`May_30_Interval_Coloring.tex:456-475`):
  `isIntervalColorable_diamondGraph`, `intervalColoringImpropriety_diamondGraph`.
- `\label{thm:2-tree}` (`May_30_Interval_Coloring.tex:448-499`):
  `intervalColoringImpropriety_le_ceil_third_of_isTwoTree`.
- Sharpness at `Δ = 2` and `\label{conj:2-trees}` (`May_30_Interval_Coloring.tex:501-506`):
  `sharpness_twoTree_maxDegree_two`, `intervalColoringImpropriety_le_two_of_twoTreeConjecture`.
- `\label{prop:2-paths}` (`May_30_Interval_Coloring.tex:512-626`):
  `intervalColoringImpropriety_pathGraph_graphPower_two`,
  `isIntervalColorable_pathGraph_graphPower_two`.
- `\label{prop:2-paths-real}` (`May_30_Interval_Coloring.tex:694-704`):
  `intervalColoringImpropriety_twoPathGraph_le_two`,
  `intervalColoringImpropriety_le_two_of_isTwoPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

/-! ### Diamond graph interval coloring and `2`-tree upper bound -/

section TwoTreeBound

private def diamondColorFun : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 2
  | 1, 2 | 2, 1 => 3
  | _, _ => 0

private lemma diamondColorFun_symm (u v : Fin 4) (_ : diamondGraph.Adj u v) :
    diamondColorFun v u = diamondColorFun u v := by
  fin_cases u <;> fin_cases v <;> rfl

/-- The four-vertex diamond graph `SimpleGraph.diamondGraph` admits a proper interval
`3`-coloring. -/
theorem isIntervalColorable_diamondGraph : diamondGraph.IsIntervalColorable := by
  let C : diamondGraph.EdgeLabeling ℕ := EdgeLabeling.mk (fun u v h ↦ diamondColorFun u v)
    diamondColorFun_symm
  refine ⟨3, by decide, C, ?_, ⟨1, ?_⟩, fun v ↦ ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro w u₁ u₂ h₁ h₂ heq
    rw [← EdgeLabeling.get_eq C w u₁ h₁, ← EdgeLabeling.get_eq C w u₂ h₂] at heq
    change diamondColorFun w u₁ = diamondColorFun w u₂ at heq
    fin_cases w <;> fin_cases u₁ <;> fin_cases u₂ <;>
      simp_all [diamondGraph_adj, diamondColorFun]
  · ext c
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨⟨ed, hed⟩, rfl⟩
      induction ed using Sym2.ind with | _ u v =>
      have hadj : diamondGraph.Adj u v := hed
      change 1 ≤ diamondColorFun u v ∧ diamondColorFun u v < 4
      fin_cases u <;> fin_cases v <;> simp_all [diamondGraph_adj, diamondColorFun]
    · rintro ⟨hc1, hc4⟩
      rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
      · exact ⟨⟨s(0, 1), by decide⟩, rfl⟩
      · exact ⟨⟨s(0, 2), by decide⟩, rfl⟩
      · exact ⟨⟨s(1, 2), by decide⟩, rfl⟩
  · fin_cases v
    · have hset : C.incidentColorSet 0 = Set.Icc 1 2 := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨u, hu, rfl⟩
          change 1 ≤ diamondColorFun 0 u ∧ diamondColorFun 0 u ≤ 2
          fin_cases u <;> simp_all [diamondGraph_adj, diamondColorFun]
        · intro hc
          rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
      change (C.incidentColorSet 0).OrdConnected; rw [hset]; exact Set.ordConnected_Icc
    · have hset : C.incidentColorSet 1 = Set.Icc 1 3 := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨u, hu, rfl⟩
          change 1 ≤ diamondColorFun 1 u ∧ diamondColorFun 1 u ≤ 3
          fin_cases u <;> simp_all [diamondGraph_adj, diamondColorFun]
        · intro hc
          rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨3, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
      change (C.incidentColorSet 1).OrdConnected; rw [hset]; exact Set.ordConnected_Icc
    · have hset : C.incidentColorSet 2 = Set.Icc 1 3 := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨u, hu, rfl⟩
          change 1 ≤ diamondColorFun 2 u ∧ diamondColorFun 2 u ≤ 3
          fin_cases u <;> simp_all [diamondGraph_adj, diamondColorFun]
        · intro hc
          rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
          · exact ⟨3, by decide, rfl⟩
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨1, by decide, rfl⟩
      change (C.incidentColorSet 2).OrdConnected; rw [hset]; exact Set.ordConnected_Icc
    · have hset : C.incidentColorSet 3 = Set.Icc 1 2 := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨u, hu, rfl⟩
          change 1 ≤ diamondColorFun 3 u ∧ diamondColorFun 3 u ≤ 2
          fin_cases u <;> simp_all [diamondGraph_adj, diamondColorFun]
        · intro hc
          rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
          · exact ⟨2, by decide, rfl⟩
          · exact ⟨1, by decide, rfl⟩
      change (C.incidentColorSet 3).OrdConnected; rw [hset]; exact Set.ordConnected_Icc

/-- The diamond graph has interval coloring impropriety `1`. -/
theorem intervalColoringImpropriety_diamondGraph :
    diamondGraph.intervalColoringImpropriety = 1 :=
  isIntervalColorable_diamondGraph.intervalColoringImpropriety_eq_one

private lemma degree_induce_ne_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) (u : {x : V | x ≠ v}) :
    (G.induce {x : V | x ≠ v}).degree u ≤ G.degree u.1 := by
  have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := {x : V | x ≠ v}) u)
  rw [Finset.card_map] at hmap
  rw [← card_neighborFinset_eq_degree, hmap, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

private lemma degree_induce_ne_add_one_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {u : {x : V | x ≠ v}}
    (hadj : G.Adj v u.1) :
    (G.induce {x : V | x ≠ v}).degree u + 1 = G.degree u.1 := by
  have heq :
      Finset.map (Function.Embedding.subtype _) ((G.induce {x : V | x ≠ v}).neighborFinset u) =
        (G.neighborFinset u.1).erase v := by
    rw [G.map_neighborFinset_induce]
    ext y
    simp [Finset.mem_erase, and_comm]
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _), heq,
    Finset.card_erase_add_one ((G.mem_neighborFinset u.1 v).mpr hadj.symm),
    card_neighborFinset_eq_degree]

private lemma exists_triple_lt_of_deg_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.EdgeLabeling ℕ) (u : V) {k : ℕ} (a : ℤ)
    (hdeg : G.degree u < 3 * k) :
    intColorMult C u (a - 1) < k ∨ intColorMult C u a < k ∨ intColorMult C u (a + 1) < k := by
  by_contra hall
  push Not at hall
  have hsum := sum_intColorMult_le_degree C u {a - 1, a, a + 1}
  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at hsum
  omega

private lemma twoTree_bound_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTwoTree → 3 ≤ G.maxDegree →
        G.intervalColoringImpropriety ≤ (G.maxDegree + 2) / 3
  | 0, V, _, G, _, hn, hG, _ => by
      have hge := (isTwoTree_iff G |>.mp hG).card_ge
      rw [Nat.card_eq_fintype_card, hn] at hge
      omega
  | m + 1, V, _, G, _, hn, hG, hmax3 => by
      classical
      by_cases hmax_eq3 : G.maxDegree = 3
      · obtain ⟨e⟩ := hG.iso_diamondGraph_of_maxDegree_eq_three hmax_eq3
        rw [e.intervalColoringImpropriety_eq, intervalColoringImpropriety_diamondGraph, hmax_eq3]
      · by_cases hmax_le5 : G.maxDegree ≤ 5
        · have hle2 := intervalColoringImpropriety_le_two_of_maxDegree_le_five hmax_le5
          omega
        · have hmax6 : 6 ≤ G.maxDegree := by omega
          have hV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          have hcard6 : 7 ≤ Fintype.card V := by
            have hlt := G.maxDegree_lt_card_verts
            omega
          obtain ⟨v, hsimp, hdegv, hIndK⟩ :=
            (isTwoTree_iff G |>.mp hG).exists_simplicial_degree_eq (by omega)
          have hNcard : (G.neighborFinset v).card = 2 := by
            rw [card_neighborFinset_eq_degree, hdegv]
          obtain ⟨u, w, hne, hN⟩ := Finset.card_eq_two.mp hNcard
          have hu : G.Adj v u :=
            (G.mem_neighborFinset v u).mp (hN ▸ Finset.mem_insert_self u {w})
          have hw : G.Adj v w :=
            (G.mem_neighborFinset v w).mp
              (hN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
          have honly : ∀ y : V, G.Adj v y → y = u ∨ y = w := fun y hy ↦ by
            have hmem : y ∈ ({u, w} : Finset V) := hN ▸ (G.mem_neighborFinset v y).mpr hy
            simpa using hmem
          have huw : G.Adj u w :=
            (isSimplicial_iff.mp hsimp) ((G.mem_neighborSet v u).mpr hu)
              ((G.mem_neighborSet v w).mpr hw) hne
          let H := G.induce {x : V | x ≠ v}
          have hH_card : Fintype.card {x : V | x ≠ v} = m := by
            have h1 := Fintype.card_subtype_compl (fun x : V ↦ x = v)
            simp only [Fintype.card_unique, hn] at h1
            exact h1
          have hex6 : ∃ z : V, 6 ≤ G.degree z := by
            by_contra hall5
            push Not at hall5
            have := G.maxDegree_le_of_forall_degree_le 5 fun z ↦ by have := hall5 z; omega
            omega
          obtain ⟨z, hz6⟩ := hex6
          have hzv : z ≠ v := fun heq ↦ by subst heq; omega
          have hH_max3 : 3 ≤ H.maxDegree := by
            have hle_z : H.degree ⟨z, hzv⟩ ≤ H.maxDegree := H.degree_le_maxDegree ⟨z, hzv⟩
            by_cases hvz : G.Adj v z
            · have hdeg_z : H.degree ⟨z, hzv⟩ + 1 = G.degree z :=
                degree_induce_ne_add_one_of_adj (u := ⟨z, hzv⟩) hvz
              omega
            · have hsub : G.neighborFinset z ⊆
                  (H.neighborFinset ⟨z, hzv⟩).map (Function.Embedding.subtype _) := by
                intro y hy
                have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp hy
                have hyv : y ≠ v := fun heq ↦ hvz (heq ▸ hzy.symm)
                rw [Finset.mem_map]
                exact ⟨⟨y, hyv⟩, (H.mem_neighborFinset ⟨z, hzv⟩ ⟨y, hyv⟩).mpr hzy, rfl⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_map, card_neighborFinset_eq_degree,
                card_neighborFinset_eq_degree] at hc
              omega
          have hH_max_le : H.maxDegree ≤ G.maxDegree :=
            H.maxDegree_le_of_forall_degree_le G.maxDegree fun y ↦
              (degree_induce_ne_le v y).trans (G.degree_le_maxDegree y.1)
          let k : ℕ := (G.maxDegree + 2) / 3
          have hk2 : 2 ≤ k := by dsimp [k]; omega
          have h3k : G.maxDegree ≤ 3 * k := by dsimp [k]; omega
          have ih : H.intervalColoringImpropriety ≤ (H.maxDegree + 2) / 3 :=
            twoTree_bound_aux m hH_card hIndK.isTwoTree hH_max3
          have hH_le_k : H.intervalColoringImpropriety ≤ k :=
            ih.trans (Nat.div_le_div_right (by omega))
          obtain ⟨C₀, hC₀⟩ := (H.intervalColoringImpropriety_le_iff k).mp hH_le_k
          let u' : {x : V | x ≠ v} := ⟨u, hu.symm.ne⟩
          let w' : {x : V | x ≠ v} := ⟨w, hw.symm.ne⟩
          have hu'_deg : H.degree u' < 3 * k := by
            have hdeg_u : H.degree u' + 1 = G.degree u :=
              degree_induce_ne_add_one_of_adj (u := u') hu
            have := G.degree_le_maxDegree u
            omega
          have hw'_deg : H.degree w' < 3 * k := by
            have hdeg_w : H.degree w' + 1 = G.degree w :=
              degree_induce_ne_add_one_of_adj (u := w') hw
            have := G.degree_le_maxDegree w
            omega
          have huw' : H.Adj u' w' := huw
          let x : ℤ := (C₀.get u' w' huw' : ℤ)
          have hx_u : x ∈ Nat.cast '' C₀.incidentColorSet u' :=
            ⟨C₀.get u' w' huw', C₀.mem_incidentColorSet_of_adj huw', rfl⟩
          have hx_w : x ∈ Nat.cast '' C₀.incidentColorSet w' := by
            refine ⟨C₀.get w' u' huw'.symm, C₀.mem_incidentColorSet_of_adj huw'.symm, ?_⟩
            dsimp only [x]
            rw [C₀.get_comm]
          have hord_cast : ∀ y : {x : V | x ≠ v},
              Set.OrdConnected ((Nat.cast : ℕ → ℤ) '' C₀.incidentColorSet y) := fun y ↦ by
            rw [Set.ordConnected_def]
            rintro _ ⟨a : ℕ, ha, rfl⟩ _ ⟨b : ℕ, hb, rfl⟩ z ⟨hza, hzb⟩
            lift z to ℕ using by omega
            exact ⟨z, (hC₀.ordConnected_incidentColorSet y).out ha hb
              ⟨by exact_mod_cast hza, by exact_mod_cast hzb⟩, rfl⟩
          rcases exists_triple_lt_of_deg_lt C₀ u' x hu'_deg with hux_m1 | hux_0 | hux_p1
          · by_cases hwx_m1 : intColorMult C₀ w' (x - 1) < k
            · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                (x - 1) (x - 1) ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inl rfl))
                (ordConnected_insert_of_mem_step (hord_cast w') hx_w (Or.inl rfl))
                (ncard_lt_of_intColorMult_lt hux_m1)
                (ncard_lt_of_intColorMult_lt hwx_m1)
            · have hxm1_w : x - 1 ∈ Nat.cast '' C₀.incidentColorSet w' :=
                mem_image_incidentColorSet_of_pos_intColorMult (by omega)
              rcases exists_triple_lt_of_deg_lt C₀ w' (x - 1) hw'_deg with hw'1 | hw'2 | hw'3
              · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                  (x - 1) (x - 1 - 1) ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                  (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inl rfl))
                  (ordConnected_insert_of_mem_step (hord_cast w') hxm1_w (Or.inl rfl))
                  (ncard_lt_of_intColorMult_lt hux_m1)
                  (ncard_lt_of_intColorMult_lt hw'1)
              · exact False.elim (hwx_m1 hw'2)
              · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                  (x - 1) (x - 1 + 1) ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                  (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inl rfl))
                  (ordConnected_insert_of_mem_step (hord_cast w') hxm1_w
                    (Or.inr (Or.inr rfl)))
                  (ncard_lt_of_intColorMult_lt hux_m1)
                  (ncard_lt_of_intColorMult_lt hw'3)
          · rcases exists_triple_lt_of_deg_lt C₀ w' x hw'_deg with hwx_m1 | hwx_0 | hwx_p1
            · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                x (x - 1) ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inr (Or.inl rfl)))
                (ordConnected_insert_of_mem_step (hord_cast w') hx_w (Or.inl rfl))
                (ncard_lt_of_intColorMult_lt hux_0)
                (ncard_lt_of_intColorMult_lt hwx_m1)
            · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                x x ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inr (Or.inl rfl)))
                (ordConnected_insert_of_mem_step (hord_cast w') hx_w (Or.inr (Or.inl rfl)))
                (ncard_lt_of_intColorMult_lt hux_0)
                (ncard_lt_of_intColorMult_lt hwx_0)
            · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                x (x + 1) ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inr (Or.inl rfl)))
                (ordConnected_insert_of_mem_step (hord_cast w') hx_w (Or.inr (Or.inr rfl)))
                (ncard_lt_of_intColorMult_lt hux_0)
                (ncard_lt_of_intColorMult_lt hwx_p1)
          · by_cases hwx_p1 : intColorMult C₀ w' (x + 1) < k
            · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                (x + 1) (x + 1) ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inr (Or.inr rfl)))
                (ordConnected_insert_of_mem_step (hord_cast w') hx_w (Or.inr (Or.inr rfl)))
                (ncard_lt_of_intColorMult_lt hux_p1)
                (ncard_lt_of_intColorMult_lt hwx_p1)
            · have hxp1_w : x + 1 ∈ Nat.cast '' C₀.incidentColorSet w' :=
                mem_image_incidentColorSet_of_pos_intColorMult (by omega)
              rcases exists_triple_lt_of_deg_lt C₀ w' (x + 1) hw'_deg with hw'1 | hw'2 | hw'3
              · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                  (x + 1) (x + 1 - 1) ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                  (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inr (Or.inr rfl)))
                  (ordConnected_insert_of_mem_step (hord_cast w') hxp1_w (Or.inl rfl))
                  (ncard_lt_of_intColorMult_lt hux_p1)
                  (ncard_lt_of_intColorMult_lt hw'1)
              · exact False.elim (hwx_p1 hw'2)
              · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne honly hC₀
                  (x + 1) (x + 1 + 1) ⟨by omega, by omega⟩ (fun _ ↦ hk2) (by omega)
                  (ordConnected_insert_of_mem_step (hord_cast u') hx_u (Or.inr (Or.inr rfl)))
                  (ordConnected_insert_of_mem_step (hord_cast w') hxp1_w
                    (Or.inr (Or.inr rfl)))
                  (ncard_lt_of_intColorMult_lt hux_p1)
                  (ncard_lt_of_intColorMult_lt hw'3)

/-- **`2`-Tree Impropriety Upper Bound**: for every finite `2`-tree `G` with `3 ≤ G.maxDegree`,
`G.intervalColoringImpropriety ≤ (G.maxDegree + 2) / 3`. -/
theorem intervalColoringImpropriety_le_ceil_third_of_isTwoTree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTwoTree) (hΔ : 3 ≤ G.maxDegree) :
    G.intervalColoringImpropriety ≤ (G.maxDegree + 2) / 3 :=
  twoTree_bound_aux (Fintype.card V) rfl hG hΔ

/-- Sharpness of `3 ≤ G.maxDegree`: `K_3` is a `2`-tree with `maxDegree = 2` and
`((⊤ : SimpleGraph (Fin 3)).maxDegree + 2) / 3 <`
`(⊤ : SimpleGraph (Fin 3)).intervalColoringImpropriety`. -/
theorem sharpness_twoTree_maxDegree_two :
    (⊤ : SimpleGraph (Fin 3)).IsTwoTree ∧
      (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 ∧
      ((⊤ : SimpleGraph (Fin 3)).maxDegree + 2) / 3 <
        (⊤ : SimpleGraph (Fin 3)).intervalColoringImpropriety := by
  refine ⟨isTwoTree_top_fin_three, ?_, ?_⟩
  · rw [maxDegree_top]; decide
  · rw [maxDegree_top, intervalColoringImpropriety_top_fin_three]; decide

/-- Conditional consequence of `SimpleGraph.TwoTreeImproperIntervalConjecture`. -/
theorem intervalColoringImpropriety_le_two_of_twoTreeConjecture.{u}
    {V : Type u} [Finite V] {G : SimpleGraph V} (hconj : TwoTreeImproperIntervalConjecture.{u})
    (hG : G.IsTwoTree) :
    G.intervalColoringImpropriety ≤ 2 :=
  hconj G hG

end TwoTreeBound

/-! ### Squares of paths (`n ≥ 4`) and general `2`-paths -/

section PathSquaresAndTwoPaths

private lemma pathGraph_graphPower_two_adj_iff {n : ℕ} {u v : Fin n} :
    ((pathGraph n).graphPower 2).Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 2 := by
  rw [graphPower_adj, edist_pathGraph]
  exact and_congr Iff.rfl (by exact_mod_cast Iff.rfl)

private def pathSquareFourIsoDiamond :
    (pathGraph 4).graphPower 2 ≃g diamondGraph where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' {u v} := by
    rw [Equiv.refl_apply, Equiv.refl_apply, pathGraph_graphPower_two_adj_iff, diamondGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

private def pathSquareInduceLastIso (n : ℕ) :
    (pathGraph n).graphPower 2 ≃g
      ((pathGraph (n + 1)).graphPower 2).induce
        {z : Fin (n + 1) | z ≠ ⟨n, Nat.lt_succ_self n⟩} where
  toEquiv :=
    { toFun := fun u ↦ ⟨⟨u.val, by omega⟩, by simp [Fin.ext_iff]; omega⟩
      invFun := fun z ↦ ⟨z.1.val, by
        have hz := z.2
        simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff] at hz
        omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  map_rel_iff' {u v} := by
    rw [induce_adj, pathGraph_graphPower_two_adj_iff, pathGraph_graphPower_two_adj_iff]
    simp [Fin.ext_iff]

private lemma ordConnected_Icc_int (a b : ℤ) : Set.OrdConnected (Set.Icc a b) :=
  Set.ordConnected_Icc

/-- **Interval Colorability of Path Squares**: for every `n ≥ 4`, the square of the `n`-vertex
path `(pathGraph n).graphPower 2` has interval coloring impropriety `1`. -/
theorem intervalColoringImpropriety_pathGraph_graphPower_two {n : ℕ} (hn : 4 ≤ n) :
    ((pathGraph n).graphPower 2).intervalColoringImpropriety = 1 := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    exact pathSquareFourIsoDiamond.intervalColoringImpropriety_eq.trans
      intervalColoringImpropriety_diamondGraph
  | succ n hn ih =>
    let G := (pathGraph (n + 1)).graphPower 2
    let v : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let x : Fin (n + 1) := ⟨n - 1, by omega⟩
    let y : Fin (n + 1) := ⟨n - 2, by omega⟩
    have hvx : G.Adj v x := by
      rw [pathGraph_graphPower_two_adj_iff]
      exact ⟨Fin.ne_of_val_ne (by dsimp [v, x]; omega), by dsimp [v, x]; omega⟩
    have hvy : G.Adj v y := by
      rw [pathGraph_graphPower_two_adj_iff]
      exact ⟨Fin.ne_of_val_ne (by dsimp [v, y]; omega), by dsimp [v, y]; omega⟩
    have hxy : G.Adj x y := by
      rw [pathGraph_graphPower_two_adj_iff]
      exact ⟨Fin.ne_of_val_ne (by dsimp [x, y]; omega), by dsimp [x, y]; omega⟩
    have hne : x ≠ y := Fin.ne_of_val_ne (by dsimp [x, y]; omega)
    have honly : ∀ z : Fin (n + 1), G.Adj v z → z = x ∨ z = y := by
      intro z hz
      rw [pathGraph_graphPower_two_adj_iff] at hz
      have hzv : z.val ≠ n := fun h ↦ hz.1 (Fin.ext h.symm)
      have hzl := z.isLt
      have hdist := hz.2
      dsimp [v] at hdist
      rcases (by omega : z.val = n - 1 ∨ z.val = n - 2) with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
    let H := G.induce {z : Fin (n + 1) | z ≠ v}
    have hH_imp : H.intervalColoringImpropriety = 1 :=
      (pathSquareInduceLastIso n).symm.intervalColoringImpropriety_eq.trans ih
    obtain ⟨C₀, hC₀⟩ := (H.intervalColoringImpropriety_le_iff 1).mp hH_imp.le
    have hprop₀ : H.IsProperEdgeColoring C₀ := hC₀.isProperEdgeColoring_of_le_one le_rfl
    let x' : {z : Fin (n + 1) | z ≠ v} := ⟨x, hvx.symm.ne⟩
    let y' : {z : Fin (n + 1) | z ≠ v} := ⟨y, hvy.symm.ne⟩
    have hx'_deg : H.degree x' = 2 := by
      let z₃ : {z : Fin (n + 1) | z ≠ v} :=
        ⟨⟨n - 3, by omega⟩, by simp [v, Fin.ext_iff]; omega⟩
      have hnb : H.neighborFinset x' = {y', z₃} := by
        ext w
        rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        change G.Adj x w.1 ↔ w = y' ∨ w = z₃
        rw [pathGraph_graphPower_two_adj_iff]
        have hwv : w.1.val ≠ n := fun h ↦ w.2 (Fin.ext h)
        have hwl := w.1.isLt
        simp only [ne_eq, Subtype.ext_iff, Fin.ext_iff, x, y', y, z₃]
        omega
      rw [← H.card_neighborFinset_eq_degree, hnb, Finset.card_pair]
      simp [Subtype.ext_iff, Fin.ext_iff, y', y, z₃]
      omega
    have hy'_deg : H.degree y' = 3 := by
      let z₃ : {z : Fin (n + 1) | z ≠ v} :=
        ⟨⟨n - 3, by omega⟩, by simp [v, Fin.ext_iff]; omega⟩
      let z₄ : {z : Fin (n + 1) | z ≠ v} :=
        ⟨⟨n - 4, by omega⟩, by simp [v, Fin.ext_iff]; omega⟩
      have hnb : H.neighborFinset y' = {x', z₃, z₄} := by
        ext w
        rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        change G.Adj y w.1 ↔ w = x' ∨ w = z₃ ∨ w = z₄
        rw [pathGraph_graphPower_two_adj_iff]
        have hwv : w.1.val ≠ n := fun h ↦ w.2 (Fin.ext h)
        have hwl := w.1.isLt
        simp only [ne_eq, Subtype.ext_iff, Fin.ext_iff, x', x, y, z₃, z₄]
        omega
      rw [← H.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
        Finset.card_pair]
      · simp [Subtype.ext_iff, Fin.ext_iff, z₃, z₄]; omega
      · simp [Subtype.ext_iff, Fin.ext_iff, x', x, z₃, z₄]; omega
    have hx'_iso : ¬ H.IsIsolated x' := fun h ↦ h y' hxy
    have hy'_iso : ¬ H.IsIsolated y' := fun h ↦ h x' hxy.symm
    have hx'_icc := incidentColorSet_eq_Icc_of_finite hC₀ hx'_iso
    have hy'_icc := incidentColorSet_eq_Icc_of_finite hC₀ hy'_iso
    have hx'_nc : (C₀.incidentColorSet x').ncard = 2 := by
      rw [hprop₀.ncard_incidentColorSet_eq_degree, hx'_deg]
    have hy'_nc : (C₀.incidentColorSet y').ncard = 3 := by
      rw [hprop₀.ncard_incidentColorSet_eq_degree, hy'_deg]
    let mx := C₀.minIncidentColor x'
    let Mx := C₀.maxIncidentColor x'
    let my := C₀.minIncidentColor y'
    let My := C₀.maxIncidentColor y'
    have hx_len : Mx = mx + 1 := by
      have h1 : (Set.Icc mx Mx).ncard = 2 := hx'_icc ▸ hx'_nc
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at h1
      have h2 := C₀.minIncidentColor_le_maxIncidentColor (C₀.finite_incidentColorSet x')
      omega
    have hy_len : My = my + 2 := by
      have h1 : (Set.Icc my My).ncard = 3 := hy'_icc ▸ hy'_nc
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at h1
      have h2 := C₀.minIncidentColor_le_maxIncidentColor (C₀.finite_incidentColorSet y')
      omega
    have hxy' : H.Adj x' y' := hxy
    let a₀ : ℕ := C₀.get x' y' hxy'
    let a : ℤ := (a₀ : ℤ)
    have ha_x : mx ≤ a₀ ∧ a₀ ≤ Mx := by
      rw [← Set.mem_Icc, ← hx'_icc]
      exact C₀.mem_incidentColorSet_of_adj hxy'
    have ha_y_eq : a₀ = C₀.get y' x' hxy'.symm := by
      dsimp only [a₀]
      rw [C₀.get_comm]
    have ha_y : my ≤ a₀ ∧ a₀ ≤ My := by
      rw [← Set.mem_Icc, ← hy'_icc, ha_y_eq]
      exact C₀.mem_incidentColorSet_of_adj hxy'.symm
    have hcast_x : Nat.cast '' C₀.incidentColorSet x' = Set.Icc (mx : ℤ) (Mx : ℤ) := by
      rw [hx'_icc]
      ext z
      simp only [Set.mem_image, Set.mem_Icc]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · rintro ⟨c, ⟨h1, h2⟩, rfl⟩; omega
      · lift z to ℕ using by omega
        exact ⟨z, ⟨by omega, by omega⟩, rfl⟩
    have hcast_y : Nat.cast '' C₀.incidentColorSet y' = Set.Icc (my : ℤ) (My : ℤ) := by
      rw [hy'_icc]
      ext z
      simp only [Set.mem_image, Set.mem_Icc]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · rintro ⟨c, ⟨h1, h2⟩, rfl⟩; omega
      · lift z to ℕ using by omega
        exact ⟨z, ⟨by omega, by omega⟩, rfl⟩
    have hmult_zero : ∀ (w : {z : Fin (n + 1) | z ≠ v}) (c : ℤ),
        c ∉ Nat.cast '' C₀.incidentColorSet w →
        ∀ m : ℕ, c = (m : ℤ) → (C₀.incidentColorNeighbors w m).ncard < 1 := by
      intro w c hnot m hm
      subst hm
      have hnot' : m ∉ C₀.incidentColorSet w := fun hmem ↦ hnot ⟨m, hmem, rfl⟩
      rw [C₀.incidentColorNeighbors_eq_empty_of_notMem hnot', Set.ncard_empty]
      exact Nat.zero_lt_one
    have hinsert_Icc_left {p q : ℤ} (hpq : p ≤ q) :
        insert (p - 1) (Set.Icc p q) = Set.Icc (p - 1) q := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_Icc]; omega
    have hinsert_Icc_right {p q : ℤ} (hpq : p ≤ q) :
        insert (q + 1) (Set.Icc p q) = Set.Icc p (q + 1) := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_Icc]; omega
    have hle1 : G.intervalColoringImpropriety ≤ 1 := by
      have hx_cases : (mx : ℤ) = a - 1 ∨ (mx : ℤ) = a := by dsimp [a]; omega
      have hy_cases : (my : ℤ) = a ∨ (my : ℤ) = a - 1 ∨ (my : ℤ) = a - 2 := by dsimp [a]; omega
      have hMx : (Mx : ℤ) = (mx : ℤ) + 1 := by omega
      have hMy : (My : ℤ) = (my : ℤ) + 2 := by omega
      rcases hy_cases with hy0 | hy1 | hy2 <;> rcases hx_cases with hx1 | hx0
      · -- S(y) = [a, a+2], S(x) = [a-1, a] => cx = a-2, cy = a-1
        refine intervalColoringImpropriety_le_of_extend_deg_two v x y hvx hvy hne honly hC₀
          (a - 2) (a - 1) ⟨by omega, by omega⟩ (fun h ↦ by omega) le_rfl ?_ ?_
          (hmult_zero x' (a - 2) (by rw [hcast_x, Set.mem_Icc]; omega))
          (hmult_zero y' (a - 1) (by rw [hcast_y, Set.mem_Icc]; omega))
        · rw [hcast_x, hx1, hMx, hx1, show a - 1 + 1 = a by ring,
            show a - 2 = (a - 1) - 1 by ring, hinsert_Icc_left (by omega)]
          exact ordConnected_Icc_int _ _
        · rw [hcast_y, hy0, hMy, hy0, hinsert_Icc_left (by omega)]
          exact ordConnected_Icc_int _ _
      · -- S(y) = [a, a+2], S(x) = [a, a+1] => cx = a+2, cy = a+3
        refine intervalColoringImpropriety_le_of_extend_deg_two v x y hvx hvy hne honly hC₀
          (a + 2) (a + 3) ⟨by omega, by omega⟩ (fun h ↦ by omega) le_rfl ?_ ?_
          (hmult_zero x' (a + 2) (by rw [hcast_x, Set.mem_Icc]; omega))
          (hmult_zero y' (a + 3) (by rw [hcast_y, Set.mem_Icc]; omega))
        · rw [hcast_x, hx0, hMx, hx0, show a + 2 = (a + 1) + 1 by ring,
            hinsert_Icc_right (by omega)]
          exact ordConnected_Icc_int _ _
        · rw [hcast_y, hy0, hMy, hy0, show a + 3 = (a + 2) + 1 by ring,
            hinsert_Icc_right (by omega)]
          exact ordConnected_Icc_int _ _
      · -- S(y) = [a-1, a+1], S(x) = [a-1, a] => cx = a+1, cy = a+2
        refine intervalColoringImpropriety_le_of_extend_deg_two v x y hvx hvy hne honly hC₀
          (a + 1) (a + 2) ⟨by omega, by omega⟩ (fun h ↦ by omega) le_rfl ?_ ?_
          (hmult_zero x' (a + 1) (by rw [hcast_x, Set.mem_Icc]; omega))
          (hmult_zero y' (a + 2) (by rw [hcast_y, Set.mem_Icc]; omega))
        · rw [hcast_x, hx1, hMx, hx1, show a - 1 + 1 = a by ring,
            hinsert_Icc_right (by omega)]
          exact ordConnected_Icc_int _ _
        · rw [hcast_y, hy1, hMy, hy1, show a - 1 + 2 = a + 1 by ring,
            show a + 2 = (a + 1) + 1 by ring, hinsert_Icc_right (by omega)]
          exact ordConnected_Icc_int _ _
      · -- S(y) = [a-1, a+1], S(x) = [a, a+1] => cx = a-1, cy = a-2
        refine intervalColoringImpropriety_le_of_extend_deg_two v x y hvx hvy hne honly hC₀
          (a - 1) (a - 2) ⟨by omega, by omega⟩ (fun h ↦ by omega) le_rfl ?_ ?_
          (hmult_zero x' (a - 1) (by rw [hcast_x, Set.mem_Icc]; omega))
          (hmult_zero y' (a - 2) (by rw [hcast_y, Set.mem_Icc]; omega))
        · rw [hcast_x, hx0, hMx, hx0, hinsert_Icc_left (by omega)]
          exact ordConnected_Icc_int _ _
        · rw [hcast_y, hy1, hMy, hy1, show a - 2 = (a - 1) - 1 by ring,
            hinsert_Icc_left (by omega)]
          exact ordConnected_Icc_int _ _
      · -- S(y) = [a-2, a], S(x) = [a-1, a] => cx = a-2, cy = a-3
        refine intervalColoringImpropriety_le_of_extend_deg_two v x y hvx hvy hne honly hC₀
          (a - 2) (a - 3) ⟨by omega, by omega⟩ (fun h ↦ by omega) le_rfl ?_ ?_
          (hmult_zero x' (a - 2) (by rw [hcast_x, Set.mem_Icc]; omega))
          (hmult_zero y' (a - 3) (by rw [hcast_y, Set.mem_Icc]; omega))
        · rw [hcast_x, hx1, hMx, hx1, show a - 1 + 1 = a by ring,
            show a - 2 = (a - 1) - 1 by ring, hinsert_Icc_left (by omega)]
          exact ordConnected_Icc_int _ _
        · rw [hcast_y, hy2, hMy, hy2, show a - 3 = (a - 2) - 1 by ring,
            hinsert_Icc_left (by omega)]
          exact ordConnected_Icc_int _ _
      · -- S(y) = [a-2, a], S(x) = [a, a+1] => cx = a+2, cy = a+1
        refine intervalColoringImpropriety_le_of_extend_deg_two v x y hvx hvy hne honly hC₀
          (a + 2) (a + 1) ⟨by omega, by omega⟩ (fun h ↦ by omega) le_rfl ?_ ?_
          (hmult_zero x' (a + 2) (by rw [hcast_x, Set.mem_Icc]; omega))
          (hmult_zero y' (a + 1) (by rw [hcast_y, Set.mem_Icc]; omega))
        · rw [hcast_x, hx0, hMx, hx0, show a + 2 = (a + 1) + 1 by ring,
            hinsert_Icc_right (by omega)]
          exact ordConnected_Icc_int _ _
        · rw [hcast_y, hy2, hMy, hy2, show a - 2 + 2 = a by ring,
            hinsert_Icc_right (by omega)]
          exact ordConnected_Icc_int _ _
    have hne_bot : G ≠ ⊥ := fun hbot ↦ by rw [hbot] at hvx; exact hvx
    have hge1 := one_le_intervalColoringImpropriety_iff.mpr hne_bot
    exact le_antisymm hle1 hge1

/-- For every `n ≥ 4`, the square of the path `(pathGraph n).graphPower 2` is interval colorable.
-/
theorem isIntervalColorable_pathGraph_graphPower_two {n : ℕ} (hn : 4 ≤ n) :
    ((pathGraph n).graphPower 2).IsIntervalColorable :=
  intervalColoringImpropriety_eq_one_iff.mp
    (intervalColoringImpropriety_pathGraph_graphPower_two hn)

/-- Every `2`-path graph `twoPathGraph d` (`d : Fin n → Bool`) has interval coloring impropriety
at most `2`. -/
theorem intervalColoringImpropriety_twoPathGraph_le_two {n : ℕ} (d : Fin n → Bool) :
    (twoPathGraph d).intervalColoringImpropriety ≤ 2 := by
  let C : (twoPathGraph d).EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v _ ↦ twoPathEdgeColor s(u, v))
    (fun u v _ ↦ by rw [Sym2.eq_swap])
  refine intervalColoringImpropriety_le (C := C) ⟨fun v ↦ ?_, fun v c ↦ ?_⟩
  · obtain ⟨a, b, hab, hbn, hact⟩ := exists_activeEdge_interval_of_twoPathGraph d v
    have ha_eq : a = v.val - 1 := by
      have ha_act := (hact a (by omega)).mpr ⟨le_rfl, hab⟩
      have h1 := (twoPathActiveEdge_fst_lt_snd d (by omega : a ≤ n)).le
      have h2 := twoPathActiveEdge_snd_val d (by omega : a ≤ n)
      have hv_act : v = (twoPathActiveEdge d (v.val - 1)).1 ∨
          v = (twoPathActiveEdge d (v.val - 1)).2 := by
        rcases Nat.lt_trichotomy v.val 1 with hv0 | hv1 | hv2
        · have hvz : v = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          rw [hvz, Fin.val_zero, Nat.zero_sub, twoPathActiveEdge_zero]
          exact Or.inl rfl
        · have hvo : v = 1 := Fin.ext (by rw [Fin.val_one]; exact hv1)
          rw [hvo, Fin.val_one, Nat.sub_self, twoPathActiveEdge_zero]
          exact Or.inr rfl
        · refine Or.inr (Fin.ext ?_)
          rw [twoPathActiveEdge_snd_val d (by omega : v.val - 1 ≤ n)]
          omega
      have hav_le := ((hact (v.val - 1) (by omega)).mp hv_act).1
      rcases ha_act with rfl | rfl
      · have hle : (twoPathActiveEdge d a).1.val ≤ (twoPathActiveEdge d a).2.val := h1
        omega
      · omega
    have hset : C.incidentColorSet v = Set.Icc a (min (b + 1) n) := by
      ext c
      simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
      constructor
      · rintro ⟨u, hadj, rfl⟩
        change a ≤ twoPathEdgeColor s(v, u) ∧ twoPathEdgeColor s(v, u) ≤ min (b + 1) n
        obtain ⟨k, hk⟩ := (twoPathEdgeEquiv d).surjective ⟨s(v, u), hadj⟩
        have hs : s(v, u) = (twoPathEdgeEquiv d k).1 := congrArg Subtype.val hk.symm
        rcases k with i | j
        · rw [twoPathEdgeEquiv_apply_inl] at hs
          have hcol : twoPathEdgeColor s(v, u) = i.val := by
            rw [hs, twoPathEdgeColor_activePairSym2 d (by omega)]
          have hv_mem : v = (twoPathActiveEdge d i.val).1 ∨
              v = (twoPathActiveEdge d i.val).2 := by
            have hm : v ∈ twoPathActivePairSym2 d i.val := hs ▸ Sym2.mem_mk_left v u
            rw [twoPathActivePairSym2_def, Sym2.mem_iff] at hm
            exact hm
          have hab_i := (hact i.val (by omega)).mp hv_mem
          omega
        · rw [twoPathEdgeEquiv_apply_inr] at hs
          have hcol : twoPathEdgeColor s(v, u) = j.val + 1 := by
            rw [hs, twoPathEdgeColor_thirdEdge]
          have hm : v ∈ twoPathThirdEdge d j := hs ▸ Sym2.mem_mk_left v u
          rw [twoPathThirdEdge_def] at hm
          by_cases hdj : d j
          · rw [ite_eq_left hdj, Sym2.mem_iff] at hm
            rcases hm with rfl | hv_top
            · have hab_j := (hact j.val j.isLt.le).mp (Or.inl rfl)
              omega
            · have hv_val : v.val = j.val + 2 := congrArg Fin.val hv_top
              have hv_act : v = (twoPathActiveEdge d (j.val + 1)).2 := by
                apply Fin.ext
                rw [hv_val, twoPathActiveEdge_snd_val d (by omega)]
              have hab_j1 := (hact (j.val + 1) (by omega)).mp (Or.inr hv_act)
              omega
          · rw [ite_eq_right hdj, Sym2.mem_iff] at hm
            rcases hm with rfl | hv_top
            · have hab_j := (hact j.val j.isLt.le).mp (Or.inr rfl)
              omega
            · have hv_val : v.val = j.val + 2 := congrArg Fin.val hv_top
              have hv_act : v = (twoPathActiveEdge d (j.val + 1)).2 := by
                apply Fin.ext
                rw [hv_val, twoPathActiveEdge_snd_val d (by omega)]
              have hab_j1 := (hact (j.val + 1) (by omega)).mp (Or.inr hv_act)
              omega
      · rintro ⟨hca, hcb⟩
        by_cases hle_b : c ≤ b
        · have hv_act := (hact c (by omega)).mpr ⟨hca, hle_b⟩
          have hadj_pair := twoPathGraph_adj_activeEdge d (by omega : c ≤ n)
          rcases hv_act with hv1 | hv2
          · refine ⟨(twoPathActiveEdge d c).2, hv1 ▸ hadj_pair, ?_⟩
            change twoPathEdgeColor s(v, (twoPathActiveEdge d c).2) = c
            rw [hv1, ← twoPathActivePairSym2_def, twoPathEdgeColor_activePairSym2 d (by omega)]
          · refine ⟨(twoPathActiveEdge d c).1, hv2 ▸ hadj_pair.symm, ?_⟩
            change twoPathEdgeColor s(v, (twoPathActiveEdge d c).1) = c
            rw [hv2, Sym2.eq_swap, ← twoPathActivePairSym2_def,
              twoPathEdgeColor_activePairSym2 d (by omega)]
        · have hc_eq : c = b + 1 := by omega
          have hbn_lt : b < n := by omega
          subst hc_eq
          let bFin : Fin n := ⟨b, hbn_lt⟩
          let w : Fin (n + 2) := ⟨b + 2, by omega⟩
          have hv_b := (hact b hbn).mpr ⟨hab, le_rfl⟩
          have hnot_b1 : ¬ (v = (twoPathActiveEdge d (b + 1)).1 ∨
              v = (twoPathActiveEdge d (b + 1)).2) := fun h ↦ by
            have := ((hact (b + 1) (by omega)).mp h).2
            omega
          have hthird_eq : twoPathThirdEdge d bFin = s(v, w) := by
            rw [twoPathThirdEdge_def]
            rw [twoPathActiveEdge_succ_of_lt d hbn_lt] at hnot_b1
            by_cases hdb : d bFin
            · simp only [bFin] at hdb
              rw [ite_eq_left hdb] at hnot_b1 ⊢
              rcases hv_b with rfl | hv2
              · rfl
              · exact False.elim (hnot_b1 (Or.inl hv2))
            · simp only [bFin] at hdb
              rw [ite_eq_right hdb] at hnot_b1 ⊢
              rcases hv_b with hv1 | rfl
              · exact False.elim (hnot_b1 (Or.inl hv1))
              · rfl
          have hadj_vw : (twoPathGraph d).Adj v w := by
            rw [← mem_edgeSet, ← hthird_eq]
            exact twoPathThirdEdge_mem_edgeSet d bFin
          refine ⟨w, hadj_vw, ?_⟩
          change twoPathEdgeColor s(v, w) = b + 1
          rw [← hthird_eq, twoPathEdgeColor_thirdEdge]
    rw [hset]
    exact Set.ordConnected_Icc
  · refine ⟨C.finite_incidentColorNeighbors_of_finite v c, ?_⟩
    by_cases hc0 : c = 0
    · subst hc0
      have hsub : C.incidentColorNeighbors v 0 ⊆ ({0, 1} : Set (Fin (n + 2))) := by
        intro u hu
        obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu
        have hs0 : s(v, u) = s(0, 1) := (twoPathEdgeColor_eq_zero_iff d hadj).mp heq
        rcases Sym2.eq_iff.mp hs0 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    · by_cases hcn : c ≤ n
      · let j : Fin n := ⟨c - 1, by omega⟩
        have hcj : c = j.val + 1 := by dsimp [j]; omega
        rw [hcj]
        let e₁ := twoPathActivePairSym2 d (j.val + 1)
        let e₂ := twoPathThirdEdge d j
        have hinj : Set.InjOn (fun u : Fin (n + 2) ↦ s(v, u))
            (C.incidentColorNeighbors v (j.val + 1)) := by
          intro u₁ _ u₂ _ heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
          · exact h
          · exact h₂.trans h₁
        have himg_sub : (fun u ↦ s(v, u)) '' C.incidentColorNeighbors v (j.val + 1) ⊆
            ({e₁, e₂} : Set (Sym2 (Fin (n + 2)))) := by
          rintro _ ⟨u, hu, rfl⟩
          obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu
          exact (twoPathEdgeColor_eq_succ_iff d hadj j).mp heq
        calc
          (C.incidentColorNeighbors v (j.val + 1)).ncard
              = ((fun u ↦ s(v, u)) '' C.incidentColorNeighbors v (j.val + 1)).ncard :=
                (Set.InjOn.ncard_image hinj).symm
          _ ≤ ({e₁, e₂} : Set (Sym2 (Fin (n + 2)))).ncard :=
                Set.ncard_le_ncard himg_sub (Set.toFinite _)
          _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      · have hemp : C.incidentColorNeighbors v c = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro u hu
          obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu
          change twoPathEdgeColor s(v, u) = c at heq
          rw [twoPathEdgeColor_mk] at heq
          have hv := v.isLt
          have hu' := u.isLt
          omega
        rw [hemp, Set.ncard_empty]
        exact Nat.zero_le 2

/-- **`2`-Path Impropriety Bound**: every `2`-path `G` (`G.IsTwoPath`) has interval coloring
impropriety at most `2`. -/
theorem intervalColoringImpropriety_le_two_of_isTwoPath {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTwoPath) :
    G.intervalColoringImpropriety ≤ 2 := by
  obtain ⟨n, d, ⟨e⟩⟩ := (isTwoPath_iff G).mp hG
  rw [e.intervalColoringImpropriety_eq]
  exact intervalColoringImpropriety_twoPathGraph_le_two d

end PathSquaresAndTwoPaths

end Papers.arxiv_2312_14881
