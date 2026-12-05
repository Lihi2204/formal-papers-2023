module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prativa Biswas, Mousumi Mandal, "A study of
   $v$-number for some monomial ideals", arXiv:2308.08604 (v1),
   https://arxiv.org/abs/2308.08604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08604.CliqueSum

/-!
# $v$-Number of Cycle-Path Sums, Cycle-Cycle Sums, and Complete Joins

Combinatorial and algebraic $v$-number formulas for $1$-clique sums of cycles and paths,
$1$-clique sums of two cycles, and complete joins of simple graphs from Section 3 of Biswas and
Mandal (`arXiv:2308.08604v1`):

- bounds $v(C_n) + v(P_{m-2}) - 1 \le v(H) \le v(C_n) + v(P_{m-2})$ for the $1$-clique sum $H$ of a
  cycle $C_n$ and a path $P_m$ joined at an endpoint of $P_m$, along with the interior-vertex
  example $C_3 \cup_{\{x_1\}} P_7$ where $v(H) = 3 > v(C_3) + v(P_5) = 2$;
- exact equality $v(H) = v(C_n) + v(P_{m-2}) - 1$ when $n \equiv 1, 2 \pmod 4$ and
  $m \equiv 0 \pmod 4$;
- exact formula $v(H) = v(C_n) + v(C_m) - 1$ for the $1$-clique sum of two cycles $C_m$ and $C_n$;
- exact formula $v(D_1 * D_2) = \min\{v(D_1), v(D_2)\}$ for the complete join of non-edgeless
  graphs $D_1, D_2$, along with the edgeless counterexample $K_1 * K_2 = K_3$.

## Main declarations

- `vNumber_oneCliqueSum_cycle_path`, `vNumber_oneCliqueSum_cycle_path_edgeIdeal`,
  `vNumber_oneCliqueSum_cycleThree_pathSeven_interior`: bounds for the $1$-clique sum of a cycle
  and a path joined at a path endpoint, and failure when joined at an interior path vertex.
- `vNumber_oneCliqueSum_cycle_path_eq`, `vNumber_oneCliqueSum_cycle_path_eq_edgeIdeal`: exact
  formula when $n \equiv 1, 2 \pmod 4$ and $m \equiv 0 \pmod 4$.
- `vNumber_oneCliqueSum_cycle_cycle`, `vNumber_oneCliqueSum_cycle_cycle_edgeIdeal`: exact formula
  for the $1$-clique sum of two cycles.
- `vNumber_join`, `vNumber_join_edgeIdeal`, `vNumber_join_edgeless_counterexample`: exact formula
  for the complete join of two non-edgeless graphs and the edgeless boundary example.

## Source correspondence

- `main.tex` Proposition 3.7:
  `vNumber_oneCliqueSum_cycle_path`, `vNumber_oneCliqueSum_cycle_path_edgeIdeal`,
  `vNumber_oneCliqueSum_cycleThree_pathSeven_interior`.
- `main.tex` Corollary 3.8:
  `vNumber_oneCliqueSum_cycle_path_eq`, `vNumber_oneCliqueSum_cycle_path_eq_edgeIdeal`.
- `main.tex` Proposition 3.9:
  `vNumber_oneCliqueSum_cycle_cycle`, `vNumber_oneCliqueSum_cycle_cycle_edgeIdeal`.
- `main.tex` Theorem 3.10:
  `vNumber_join`, `vNumber_join_edgeIdeal`, `vNumber_join_edgeless_counterexample`.

## Formalization Notes

- In `main.tex` Proposition 3.7 (`\label{prativa}`,
  `arXiv:2308.08604v1`), the statement omits the hypothesis that the $1$-clique sum of $C_n$ and
  $P_m$ is taken at an endpoint of $P_m$ (used in the proof by labeling $V(P_m) = \{x_1, t_2, \dots,
  t_m\}$); joining $C_3$ and $P_7$ at the middle vertex of $P_7$ gives $v(H) = 3 > v(C_3) + v(P_5)
  = 2$ (`vNumber_oneCliqueSum_cycleThree_pathSeven_interior`).
- In `main.tex` Theorem 3.10 (`\label{jOIN}`, `arXiv:2308.08604v1`),
  the statement omits the non-edgeless assumptions $D_1 \neq \perp$ and $D_2 \neq \perp$; for
  $D_1 = \perp$ on one vertex and $D_2 = K_2$, $v(D_1 * D_2) = v(K_3) = 1$ whereas
  $\min\{v(D_1), v(D_2)\} = \min\{0, 1\} = 0$ (`vNumber_join_edgeless_counterexample`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2308_08604

/-! ### 1. One-clique sum of a cycle and a path (Proposition 3.7 & Corollary 3.8) -/

section CycleAndPath

/-- For `3 ≤ n` and `2 ≤ m`, if `H` is the $1$-clique sum of `SimpleGraph.cycleGraph n` and
`SimpleGraph.pathGraph m` joined at `⟨0, _⟩` and the endpoint `⟨0, _⟩` of `SimpleGraph.pathGraph m`,
then $v(C_n) + v(P_{m-2}) - 1 \le v(H) \le v(C_n) + v(P_{m-2})$. -/
theorem vNumber_oneCliqueSum_cycle_path {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.pathGraph (m - 2)) - 1 ≤
      graphVNumber (oneCliqueSum (SimpleGraph.cycleGraph n) (SimpleGraph.pathGraph m)
        ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
    graphVNumber (oneCliqueSum (SimpleGraph.cycleGraph n) (SimpleGraph.pathGraph m)
        ⟨0, by omega⟩ ⟨0, by omega⟩) ≤
      graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.pathGraph (m - 2)) := by
  let vC : Fin n := ⟨0, by omega⟩
  let vP : Fin m := ⟨0, by omega⟩
  let H := oneCliqueSum (SimpleGraph.cycleGraph n) (SimpleGraph.pathGraph m) vC vP
  change graphVNumber (SimpleGraph.cycleGraph n) +
      graphVNumber (SimpleGraph.pathGraph (m - 2)) - 1 ≤ graphVNumber H ∧
    graphVNumber H ≤
      graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.pathGraph (m - 2))
  constructor
  · obtain ⟨D, hD, hD_opt⟩ := exists_optimal_indepSet_of_graphVNumber H
    let D₁ := sumLeftPart D
    let D₂ := sumRightPart D
    have hD_card := ncard_eq_sumLeftPart_add_sumRightPart D
    have hD₁_indep := isIndepSet_sumLeftPart hD.1
    have hD₂_indep := isIndepSet_sumRightPart hD.1
    let w₁ : {w : Fin m // w ≠ vP} := ⟨⟨1, by omega⟩, fun h ↦ by
      have := congrArg Fin.val h; dsimp [vP] at this; omega⟩
    by_cases h1D : Sum.inr w₁ ∈ D
    · have h0_not_D : Sum.inl vC ∉ D := fun h0 ↦
        hD.1 h0 h1D (by simp)
          ((oneCliqueSum_adj_inl_inr _ _ vC vP vC w₁).mpr
            ⟨rfl, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩)
      have hD₁_cov_ins : (SimpleGraph.cycleGraph n).IsVertexCover
          (insert vC (openNeighborSet (SimpleGraph.cycleGraph n) D₁)) := by
        intro i i' hadj
        by_cases hi0 : i = vC
        · rw [hi0]; exact Or.inl (Set.mem_insert vC _)
        by_cases hi'0 : i' = vC
        · rw [hi'0]; exact Or.inr (Set.mem_insert vC _)
        rcases hD.2.isVertexCover ((oneCliqueSum_adj_inl_inl _ _ vC vP i i').mpr hadj) with
          ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
        · cases d with
          | inl a => exact Or.inl (Set.mem_insert_of_mem _ ⟨a, hdD, hd⟩)
          | inr w =>
            obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inl_inr _ _ vC vP i w).mp hd
            exact absurd rfl hi0
        · cases d with
          | inl a => exact Or.inr (Set.mem_insert_of_mem _ ⟨a, hdD, hd⟩)
          | inr w =>
            obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inl_inr _ _ vC vP i' w).mp hd
            exact absurd rfl hi'0
      have hD₂_cov : (SimpleGraph.pathGraph m).IsVertexCover
          (openNeighborSet (SimpleGraph.pathGraph m) D₂) := by
        intro j j' hadj
        by_cases hj0 : j = vP
        · rw [hj0]; exact Or.inl ⟨w₁.1, ⟨w₁, h1D, rfl⟩, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
        by_cases hj'0 : j' = vP
        · rw [hj'0]
          exact Or.inr ⟨w₁.1, ⟨w₁, h1D, rfl⟩, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
        rcases hD.2.isVertexCover
            ((oneCliqueSum_adj_inr_inr _ _ vC vP ⟨j, hj0⟩ ⟨j', hj'0⟩).mpr hadj) with
          ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
        · cases d with
          | inl u =>
            obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inr_inl _ _ vC vP ⟨j, hj0⟩ u).mp hd
            exact absurd hdD h0_not_D
          | inr w => exact Or.inl ⟨w.1, ⟨w, hdD, rfl⟩, hd⟩
        · cases d with
          | inl u =>
            obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inr_inl _ _ vC vP ⟨j', hj'0⟩ u).mp hd
            exact absurd hdD h0_not_D
          | inr w => exact Or.inr ⟨w.1, ⟨w, hdD, rfl⟩, hd⟩
      have hle₁ := graphVNumber_le_ncard_add_one_of_insert_cover hD₁_indep hD₁_cov_ins
      have hle₂ := graphVNumber_le_ncard_of_mem
        (mem_graphVSet_of_isIndepSet_of_isVertexCover hD₂_indep hD₂_cov)
      have hleP := vNumber_pathGraph_sub_two_le hm
      omega
    · have hD₁_cov : (SimpleGraph.cycleGraph n).IsVertexCover
          (openNeighborSet (SimpleGraph.cycleGraph n) D₁) := by
        intro i i' hadj
        rcases hD.2.isVertexCover ((oneCliqueSum_adj_inl_inl _ _ vC vP i i').mpr hadj) with
          ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
        · cases d with
          | inl a => exact Or.inl ⟨a, hdD, hd⟩
          | inr w =>
            obtain ⟨_, hadjP⟩ := (oneCliqueSum_adj_inl_inr _ _ vC vP i w).mp hd
            rw [SimpleGraph.pathGraph_adj] at hadjP
            have hw1 : w = w₁ := by ext; dsimp [w₁, vP] at hadjP ⊢; omega
            exact absurd (hw1 ▸ hdD) h1D
        · cases d with
          | inl a => exact Or.inr ⟨a, hdD, hd⟩
          | inr w =>
            obtain ⟨_, hadjP⟩ := (oneCliqueSum_adj_inl_inr _ _ vC vP i' w).mp hd
            rw [SimpleGraph.pathGraph_adj] at hadjP
            have hw1 : w = w₁ := by ext; dsimp [w₁, vP] at hadjP ⊢; omega
            exact absurd (hw1 ▸ hdD) h1D
      have hD₂_ge_two : ∀ x ∈ D₂, 2 ≤ x.val := by
        rintro _ ⟨w, hwD, rfl⟩
        have hw0 : w.1.val ≠ 0 := fun h ↦ w.2 (Fin.ext h)
        have hw1 : w.1.val ≠ 1 := fun h ↦ h1D ((Subtype.ext (Fin.ext h) : w = w₁) ▸ hwD)
        omega
      let emb : Fin (m - 2) → Fin m := fun k ↦ ⟨k.val + 2, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b hab ↦ by
        ext; have := congrArg Fin.val hab; dsimp [emb] at this; omega
      let D₂' : Set (Fin (m - 2)) := {k : Fin (m - 2) | emb k ∈ D₂}
      have hD₂'_img : emb '' D₂' = D₂ := by
        ext x
        simp only [D₂', Set.mem_image, Set.mem_ofPred_eq]
        refine ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ hk, fun hxD ↦ ?_⟩
        have hx2 := hD₂_ge_two x hxD
        refine ⟨⟨x.val - 2, by omega⟩, ?_, Fin.ext (by dsimp [emb]; omega)⟩
        convert hxD using 2
        ext; dsimp [emb]; omega
      have hD₂'_indep : (SimpleGraph.pathGraph (m - 2)).IsIndepSet D₂' := by
        intro k hk k' hk' hne hadj
        rw [SimpleGraph.pathGraph_adj] at hadj
        have hadjP : (SimpleGraph.pathGraph m).Adj (emb k) (emb k') :=
          SimpleGraph.pathGraph_adj.mpr (by dsimp [emb]; omega)
        exact hD₂_indep hk hk' (fun h ↦ hne (hemb_inj h)) hadjP
      have hD₂'_cov : (SimpleGraph.pathGraph (m - 2)).IsVertexCover
          (openNeighborSet (SimpleGraph.pathGraph (m - 2)) D₂') := by
        intro k k' hadj
        rw [SimpleGraph.pathGraph_adj] at hadj
        have hj0 : emb k ≠ vP := fun h ↦ by
          have := congrArg Fin.val h; dsimp [emb, vP] at this; omega
        have hj'0 : emb k' ≠ vP := fun h ↦ by
          have := congrArg Fin.val h; dsimp [emb, vP] at this; omega
        have hadjP : (SimpleGraph.pathGraph m).Adj (emb k) (emb k') :=
          SimpleGraph.pathGraph_adj.mpr (by dsimp [emb]; omega)
        rcases hD.2.isVertexCover
            ((oneCliqueSum_adj_inr_inr _ _ vC vP ⟨emb k, hj0⟩ ⟨emb k', hj'0⟩).mpr hadjP) with
          ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
        · cases d with
          | inl u =>
            obtain ⟨_, hadj0⟩ := (oneCliqueSum_adj_inr_inl _ _ vC vP ⟨emb k, hj0⟩ u).mp hd
            rw [SimpleGraph.pathGraph_adj] at hadj0
            dsimp [emb, vP] at hadj0; omega
          | inr w =>
            have hw2 : 2 ≤ w.1.val := hD₂_ge_two w.1 ⟨w, hdD, rfl⟩
            rw [oneCliqueSum_adj_inr_inr, SimpleGraph.pathGraph_adj] at hd
            let b : Fin (m - 2) := ⟨w.1.val - 2, by omega⟩
            have hbD : b ∈ D₂' := by
              change emb b ∈ D₂
              have heq : emb b = w.1 := Fin.ext (by dsimp [emb, b]; omega)
              rw [heq]; exact ⟨w, hdD, rfl⟩
            refine Or.inl ⟨b, hbD, SimpleGraph.pathGraph_adj.mpr ?_⟩
            dsimp [emb, b] at hd ⊢; omega
        · cases d with
          | inl u =>
            obtain ⟨_, hadj0⟩ := (oneCliqueSum_adj_inr_inl _ _ vC vP ⟨emb k', hj'0⟩ u).mp hd
            rw [SimpleGraph.pathGraph_adj] at hadj0
            dsimp [emb, vP] at hadj0; omega
          | inr w =>
            have hw2 : 2 ≤ w.1.val := hD₂_ge_two w.1 ⟨w, hdD, rfl⟩
            rw [oneCliqueSum_adj_inr_inr, SimpleGraph.pathGraph_adj] at hd
            let b : Fin (m - 2) := ⟨w.1.val - 2, by omega⟩
            have hbD : b ∈ D₂' := by
              change emb b ∈ D₂
              have heq : emb b = w.1 := Fin.ext (by dsimp [emb, b]; omega)
              rw [heq]; exact ⟨w, hdD, rfl⟩
            refine Or.inr ⟨b, hbD, SimpleGraph.pathGraph_adj.mpr ?_⟩
            dsimp [emb, b] at hd ⊢; omega
      have hle₁ := graphVNumber_le_ncard_of_mem
        (mem_graphVSet_of_isIndepSet_of_isVertexCover hD₁_indep hD₁_cov)
      have hle₂ : graphVNumber (SimpleGraph.pathGraph (m - 2)) ≤ (sumRightPart D).ncard := by
        change graphVNumber (SimpleGraph.pathGraph (m - 2)) ≤ D₂.ncard
        rw [← hD₂'_img, Set.ncard_image_of_injective _ hemb_inj]
        exact graphVNumber_le_ncard_of_mem
          (mem_graphVSet_of_isIndepSet_of_isVertexCover hD₂'_indep hD₂'_cov)
      omega
  · obtain ⟨A, hA, hA_opt, h0A⟩ := exists_optimal_cycleGraph_zero_mem hn
    obtain ⟨B, hB, hB_opt⟩ :=
      exists_optimal_indepSet_of_graphVNumber (SimpleGraph.pathGraph (m - 2))
    let emb : Fin (m - 2) → {w : Fin m // w ≠ vP} := fun k ↦
      ⟨⟨k.val + 2, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp [vP] at this; omega⟩
    have hemb_inj : Function.Injective emb := fun a b hab ↦ by
      ext; have := congrArg (fun w : {w : Fin m // w ≠ vP} ↦ w.1.val) hab
      dsimp [emb] at this; omega
    let S : Set (Fin n ⊕ {w : Fin m // w ≠ vP}) :=
      (Sum.inl '' A) ∪ (Sum.inr '' (emb '' B))
    have hS_indep : H.IsIndepSet S := by
      intro x hx y hy hne hadj
      simp only [S, Set.mem_union, Set.mem_image] at hx hy
      rcases hx with ⟨i, hiA, rfl⟩ | ⟨_, ⟨k, hkB, rfl⟩, rfl⟩ <;>
        rcases hy with ⟨i', hi'A, rfl⟩ | ⟨_, ⟨k', hk'B, rfl⟩, rfl⟩
      · exact hA.1 hiA hi'A (fun h ↦ hne (congrArg Sum.inl h))
          ((oneCliqueSum_adj_inl_inl _ _ vC vP i i').mp hadj)
      · obtain ⟨_, hadjP⟩ := (oneCliqueSum_adj_inl_inr _ _ vC vP i (emb k')).mp hadj
        rw [SimpleGraph.pathGraph_adj] at hadjP; dsimp [vP, emb] at hadjP; omega
      · obtain ⟨_, hadjP⟩ := (oneCliqueSum_adj_inr_inl _ _ vC vP (emb k) i').mp hadj
        rw [SimpleGraph.pathGraph_adj] at hadjP; dsimp [vP, emb] at hadjP; omega
      · have hadjP : (SimpleGraph.pathGraph (m - 2)).Adj k k' := by
          have h := (oneCliqueSum_adj_inr_inr _ _ vC vP (emb k) (emb k')).mp hadj
          rw [SimpleGraph.pathGraph_adj] at h ⊢; dsimp [emb] at h; omega
        exact hB.1 hkB hk'B (fun h ↦ hne (congrArg (fun z ↦ Sum.inr (emb z)) h)) hadjP
    have hS_cov : H.IsVertexCover (openNeighborSet H S) := by
      intro x y hadj
      cases x with
      | inl i =>
        cases y with
        | inl i' =>
          rcases hA.2.isVertexCover ((oneCliqueSum_adj_inl_inl _ _ vC vP i i').mp hadj) with
            ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩
          · exact Or.inl ⟨Sum.inl a, Set.mem_union_left _ ⟨a, haA, rfl⟩, ha⟩
          · exact Or.inr ⟨Sum.inl a, Set.mem_union_left _ ⟨a, haA, rfl⟩, ha⟩
        | inr w' =>
          obtain ⟨rfl, hadjP⟩ := (oneCliqueSum_adj_inl_inr _ _ vC vP i w').mp hadj
          exact Or.inr ⟨Sum.inl vC, Set.mem_union_left _ ⟨vC, h0A, rfl⟩,
            (oneCliqueSum_adj_inr_inl _ _ vC vP w' vC).mpr ⟨rfl, hadjP.symm⟩⟩
      | inr w =>
        cases y with
        | inl i' =>
          obtain ⟨rfl, hadjP⟩ := (oneCliqueSum_adj_inr_inl _ _ vC vP w i').mp hadj
          exact Or.inl ⟨Sum.inl vC, Set.mem_union_left _ ⟨vC, h0A, rfl⟩,
            (oneCliqueSum_adj_inr_inl _ _ vC vP w vC).mpr ⟨rfl, hadjP⟩⟩
        | inr w' =>
          have hadjP := (oneCliqueSum_adj_inr_inr _ _ vC vP w w').mp hadj
          rw [SimpleGraph.pathGraph_adj] at hadjP
          have hw0 : w.1.val ≠ 0 := fun h ↦ w.2 (Fin.ext h)
          have hw'0 : w'.1.val ≠ 0 := fun h ↦ w'.2 (Fin.ext h)
          by_cases hw1 : w.1.val = 1
          · exact Or.inl ⟨Sum.inl vC, Set.mem_union_left _ ⟨vC, h0A, rfl⟩,
              (oneCliqueSum_adj_inr_inl _ _ vC vP w vC).mpr
                ⟨rfl, SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [vP]; omega))⟩⟩
          by_cases hw'1 : w'.1.val = 1
          · exact Or.inr ⟨Sum.inl vC, Set.mem_union_left _ ⟨vC, h0A, rfl⟩,
              (oneCliqueSum_adj_inr_inl _ _ vC vP w' vC).mpr
                ⟨rfl, SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [vP]; omega))⟩⟩
          have hadj_sub : (SimpleGraph.pathGraph (m - 2)).Adj
              ⟨w.1.val - 2, by omega⟩ ⟨w'.1.val - 2, by omega⟩ :=
            SimpleGraph.pathGraph_adj.mpr (by dsimp; omega)
          rcases hB.2.isVertexCover hadj_sub with ⟨b, hbB, hb⟩ | ⟨b, hbB, hb⟩
          · rw [SimpleGraph.pathGraph_adj] at hb
            refine Or.inl ⟨Sum.inr (emb b), Set.mem_union_right _ ⟨emb b, ⟨b, hbB, rfl⟩, rfl⟩, ?_⟩
            rw [oneCliqueSum_adj_inr_inr, SimpleGraph.pathGraph_adj]; dsimp [emb] at hb ⊢; omega
          · rw [SimpleGraph.pathGraph_adj] at hb
            refine Or.inr ⟨Sum.inr (emb b), Set.mem_union_right _ ⟨emb b, ⟨b, hbB, rfl⟩, rfl⟩, ?_⟩
            rw [oneCliqueSum_adj_inr_inr, SimpleGraph.pathGraph_adj]; dsimp [emb] at hb ⊢; omega
    have hdisj : Disjoint (Sum.inl '' A) (Sum.inr '' (emb '' B)) := by
      rw [Set.disjoint_left]; rintro _ ⟨i, _, rfl⟩ ⟨w, _, h⟩; cases h
    have hS_card : S.ncard =
        graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.pathGraph (m - 2)) := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_image_of_injective _ hemb_inj, hA_opt, hB_opt]
    rw [← hS_card]
    exact graphVNumber_le_ncard_of_mem
      (mem_graphVSet_of_isIndepSet_of_isVertexCover hS_indep hS_cov)

/-- Over any field `K`, the edge ideal of the $1$-clique sum of `SimpleGraph.cycleGraph n` and
`SimpleGraph.pathGraph m` joined at `⟨0, _⟩` and `⟨0, _⟩` satisfies
$v(C_n) + v(P_{m-2}) - 1 \le v(I(H)) \le v(C_n) + v(P_{m-2})$. -/
theorem vNumber_oneCliqueSum_cycle_path_edgeIdeal (K : Type*) [Field K] {n m : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) :
    graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.pathGraph (m - 2)) - 1 ≤
      vNumber ((oneCliqueSum (SimpleGraph.cycleGraph n) (SimpleGraph.pathGraph m)
        ⟨0, by omega⟩ ⟨0, by omega⟩).edgeIdeal K) ∧
    vNumber ((oneCliqueSum (SimpleGraph.cycleGraph n) (SimpleGraph.pathGraph m)
        ⟨0, by omega⟩ ⟨0, by omega⟩).edgeIdeal K) ≤
      graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.pathGraph (m - 2)) := by
  rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber]
  exact vNumber_oneCliqueSum_cycle_path hn hm

private abbrev V37 := Fin 3 ⊕ {w : Fin 7 // w ≠ 3}

/-- Boundary example showing that the upper bound in `vNumber_oneCliqueSum_cycle_path` requires
joining at an endpoint of $P_m$: joining `SimpleGraph.cycleGraph 3` at `0` with
`SimpleGraph.pathGraph 7` at its middle vertex `3` yields combinatorial $v$-number equal to `3`,
whereas $v(C_3) + v(P_5) = 1 + 1 = 2$. -/
theorem vNumber_oneCliqueSum_cycleThree_pathSeven_interior :
    graphVNumber (oneCliqueSum (SimpleGraph.cycleGraph 3) (SimpleGraph.pathGraph 7)
      ⟨0, by omega⟩ ⟨3, by omega⟩) = 3 := by
  let H : SimpleGraph V37 := oneCliqueSum (SimpleGraph.cycleGraph 3) (SimpleGraph.pathGraph 7) 0 3
  change graphVNumber H = 3
  let v₁ : V37 := Sum.inl 1
  let v₂ : V37 := Sum.inr ⟨1, by decide⟩
  let v₃ : V37 := Sum.inr ⟨5, by decide⟩
  apply le_antisymm
  · let A : Set V37 := {v₁, v₂, v₃}
    have hA_indep : H.IsIndepSet A := by
      intro x hx y hy _ hadj
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp_all [H, v₁, v₂, v₃, SimpleGraph.pathGraph_adj]
    have hA_cov : H.IsVertexCover (openNeighborSet H A) := by
      intro x y hadj
      rcases x with u | ⟨w, hw⟩ <;> rcases y with u' | ⟨w', hw'⟩
      · fin_cases u <;> fin_cases u' <;>
          simp [H, A, v₁, v₂, v₃, SimpleGraph.cycleGraph_adj, openNeighborSet_def] at hadj ⊢
      · fin_cases u <;> fin_cases w' <;>
          simp [H, A, v₁, v₂, v₃, SimpleGraph.pathGraph_adj, openNeighborSet_def] at hadj ⊢
      · fin_cases w <;> fin_cases u' <;>
          simp [H, A, v₁, v₂, v₃, SimpleGraph.pathGraph_adj, openNeighborSet_def] at hadj ⊢
      · fin_cases w <;> fin_cases w' <;>
          simp [H, A, v₁, v₂, v₃, SimpleGraph.pathGraph_adj, openNeighborSet_def] at hadj ⊢
    have hcard : A.ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans
        ((Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans (by simp))
    exact (graphVNumber_le_ncard_of_mem
      (mem_graphVSet_of_isIndepSet_of_isVertexCover hA_indep hA_cov)).trans hcard
  · refine le_graphVNumber_of_forall fun A hA ↦ ?_
    have hS₁ : ∃ x ∈ ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Set V37), x ∈ A := by
      rcases hA.2.isVertexCover (by decide : H.Adj (Sum.inl 1) (Sum.inl 2)) with
        ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩ <;>
        · rcases a with u | ⟨w, hw⟩
          · fin_cases u
            · exact ⟨Sum.inl 0, by simp, haA⟩
            · exact ⟨Sum.inl 1, by simp, haA⟩
            · exact ⟨Sum.inl 2, by simp, haA⟩
          · fin_cases w <;> simp [H] at ha
    have hS₂ : ∃ x ∈ ({Sum.inr ⟨0, by decide⟩, Sum.inr ⟨1, by decide⟩,
        Sum.inr ⟨2, by decide⟩} : Set V37), x ∈ A := by
      rcases hA.2.isVertexCover
          (by decide : H.Adj (Sum.inr ⟨0, by decide⟩) (Sum.inr ⟨1, by decide⟩)) with
        ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩
      · rcases a with u | ⟨w, hw⟩
        · fin_cases u <;> simp [H, SimpleGraph.pathGraph_adj] at ha
        · fin_cases w
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
          · exact absurd rfl hw
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · simp [H, SimpleGraph.pathGraph_adj] at ha
      · rcases a with u | ⟨w, hw⟩
        · fin_cases u <;> simp [H, SimpleGraph.pathGraph_adj] at ha
        · fin_cases w
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
          · exact absurd rfl hw
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · simp [H, SimpleGraph.pathGraph_adj] at ha
    have hS₃ : ∃ x ∈ ({Sum.inr ⟨4, by decide⟩, Sum.inr ⟨5, by decide⟩,
        Sum.inr ⟨6, by decide⟩} : Set V37), x ∈ A := by
      rcases hA.2.isVertexCover
          (by decide : H.Adj (Sum.inr ⟨5, by decide⟩) (Sum.inr ⟨6, by decide⟩)) with
        ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩
      · rcases a with u | ⟨w, hw⟩
        · fin_cases u <;> simp [H, SimpleGraph.pathGraph_adj] at ha
        · fin_cases w
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · exact absurd rfl hw
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
      · rcases a with u | ⟨w, hw⟩
        · fin_cases u <;> simp [H, SimpleGraph.pathGraph_adj] at ha
        · fin_cases w
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · simp [H, SimpleGraph.pathGraph_adj] at ha
          · exact absurd rfl hw
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
          · exact ⟨_, by simp, haA⟩
    obtain ⟨x₁, hx₁S, hx₁A⟩ := hS₁
    obtain ⟨x₂, hx₂S, hx₂A⟩ := hS₂
    obtain ⟨x₃, hx₃S, hx₃A⟩ := hS₃
    have hne12 : x₁ ≠ x₂ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁S hx₂S
      rcases hx₁S with rfl | rfl | rfl <;> rcases hx₂S with rfl | rfl | rfl <;> simp
    have hne13 : x₁ ≠ x₃ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁S hx₃S
      rcases hx₁S with rfl | rfl | rfl <;> rcases hx₃S with rfl | rfl | rfl <;> simp
    have hne23 : x₂ ≠ x₃ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₂S hx₃S
      rcases hx₂S with rfl | rfl | rfl <;> rcases hx₃S with rfl | rfl | rfl <;> simp
    have hsub : ({x₁, x₂, x₃} : Set V37) ⊆ A := by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h3 : ({x₁, x₂, x₃} : Set V37).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne12, hne13]) (Set.toFinite _),
        Set.ncard_pair hne23]
    exact h3.symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite A))

private lemma ncard_cycle_mod_three_witness {n : ℕ} (hn4 : n % 4 = 1 ∨ n % 4 = 2) :
    ({i : Fin n | i.val % 4 = 3 ∧ i.val + 1 < n} : Set (Fin n)).ncard = n / 4 := by
  let f : Fin (n / 4) → Fin n := fun k ↦ ⟨4 * k.val + 3, by rcases hn4 with h1 | h2 <;> omega⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    ext; have := congrArg Fin.val hab; dsimp [f] at this; omega
  have himg : f '' Set.univ = {i : Fin n | i.val % 4 = 3 ∧ i.val + 1 < n} := by
    ext i
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hi3, hlt⟩ ↦ ?_⟩
    · rintro ⟨k, rfl⟩; have hk := k.isLt; dsimp [f]; rcases hn4 with h1 | h2 <;> omega
    · refine ⟨⟨i.val / 4, by rcases hn4 with h1 | h2 <;> omega⟩, Fin.ext ?_⟩
      dsimp [f]; omega
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- When `3 ≤ n`, `4 ≤ m`, `n ≡ 1, 2 (mod 4)`, and `m ≡ 0 (mod 4)`, the $1$-clique sum `H` of
`SimpleGraph.cycleGraph n` and `SimpleGraph.pathGraph m` joined at `⟨0, _⟩` and `⟨0, _⟩` achieves
the lower bound $v(H) = v(C_n) + v(P_{m-2}) - 1$. -/
theorem vNumber_oneCliqueSum_cycle_path_eq {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (hn4 : n % 4 = 1 ∨ n % 4 = 2) (hm4 : m % 4 = 0) :
    graphVNumber (oneCliqueSum (SimpleGraph.cycleGraph n) (SimpleGraph.pathGraph m)
      ⟨0, by omega⟩ ⟨0, by omega⟩) =
      graphVNumber (SimpleGraph.cycleGraph n) +
        graphVNumber (SimpleGraph.pathGraph (m - 2)) - 1 := by
  have hn5 : 5 ≤ n := by omega
  have hm_pos : 0 < m := by omega
  let vC : Fin n := ⟨0, by omega⟩
  let vP : Fin m := ⟨0, by omega⟩
  let H := oneCliqueSum (SimpleGraph.cycleGraph n) (SimpleGraph.pathGraph m) vC vP
  have hlow := (vNumber_oneCliqueSum_cycle_path hn (by omega : 2 ≤ m)).1
  change graphVNumber H =
    graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.pathGraph (m - 2)) - 1
  change graphVNumber (SimpleGraph.cycleGraph n) +
      graphVNumber (SimpleGraph.pathGraph (m - 2)) - 1 ≤ graphVNumber H at hlow
  apply le_antisymm _ hlow
  let B' : Set (Fin n) := {i : Fin n | i.val % 4 = 3 ∧ i.val + 1 < n}
  let A : Set (Fin m) := pathGraphAltWitness m
  let Ar : Set {w : Fin m // w ≠ vP} := {w : {w : Fin m // w ≠ vP} | w.1 ∈ A}
  let S : Set (Fin n ⊕ {w : Fin m // w ≠ vP}) := (Sum.inl '' B') ∪ (Sum.inr '' Ar)
  have h0_not_A : vP ∉ A := by
    intro h0A
    have hcond : m % 4 = 0 ∨ m % 4 = 1 := Or.inl hm4
    have h0eq : (vP ∈ A) = (vP.val % 4 = 1 ∧ vP.val + 2 < m) := by
      change (vP ∈ if m % 4 = 0 ∨ m % 4 = 1
        then {i : Fin m | i.val % 4 = 1 ∧ i.val + 2 < m}
        else {i : Fin m | i.val % 4 = 0}) = _
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      rfl
    rw [h0eq] at h0A
    dsimp [vP] at h0A
    omega
  have h1_mem_A : (⟨1, by omega⟩ : Fin m) ∈ A := by
    have hcond : m % 4 = 0 ∨ m % 4 = 1 := Or.inl hm4
    have h1eq : ((⟨1, by omega⟩ : Fin m) ∈ A) =
        ((⟨1, by omega⟩ : Fin m).val % 4 = 1 ∧ (⟨1, by omega⟩ : Fin m).val + 2 < m) := by
      change ((⟨1, by omega⟩ : Fin m) ∈ if m % 4 = 0 ∨ m % 4 = 1
        then {i : Fin m | i.val % 4 = 1 ∧ i.val + 2 < m}
        else {i : Fin m | i.val % 4 = 0}) = _
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      rfl
    rw [h1eq]
    dsimp
    exact ⟨by omega, by omega⟩
  have hB'_indep : (SimpleGraph.cycleGraph n).IsIndepSet B' := by
    intro i hi j hj _ hadj
    simp only [B', Set.mem_ofPred_eq] at hi hj
    rw [cycleGraph_adj_iff_nat hn] at hadj; omega
  have hA_mem := pathGraphAltWitness_mem_graphVSet (by omega : m % 4 ≠ 1)
  have hS_indep : H.IsIndepSet S := by
    intro x hx y hy hne hadj
    simp only [S, Set.mem_union, Set.mem_image] at hx hy
    rcases hx with ⟨i, hiB, rfl⟩ | ⟨w, hwA, rfl⟩ <;>
      rcases hy with ⟨i', hi'B, rfl⟩ | ⟨w', hw'A, rfl⟩
    · exact hB'_indep hiB hi'B (fun h ↦ hne (congrArg Sum.inl h))
        ((oneCliqueSum_adj_inl_inl _ _ vC vP i i').mp hadj)
    · obtain ⟨hi0, _⟩ := (oneCliqueSum_adj_inl_inr _ _ vC vP i w').mp hadj
      simp only [B', Set.mem_ofPred_eq] at hiB
      have : i.val = 0 := congrArg Fin.val hi0; omega
    · obtain ⟨hi'0, _⟩ := (oneCliqueSum_adj_inr_inl _ _ vC vP w i').mp hadj
      simp only [B', Set.mem_ofPred_eq] at hi'B
      have : i'.val = 0 := congrArg Fin.val hi'0; omega
    · exact hA_mem.1 hwA hw'A (fun h ↦ hne (congrArg Sum.inr (Subtype.ext h)))
        ((oneCliqueSum_adj_inr_inr _ _ vC vP w w').mp hadj)
  have hvC_cov : Sum.inl vC ∈ openNeighborSet H S := by
    refine ⟨Sum.inr ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp [vP] at this; omega⟩,
      Set.mem_union_right _ ⟨_, h1_mem_A, rfl⟩, ?_⟩
    rw [oneCliqueSum_adj_inl_inr, SimpleGraph.pathGraph_adj]
    exact ⟨rfl, Or.inl rfl⟩
  have hS_cov : H.IsVertexCover (openNeighborSet H S) := by
    intro x y hadj
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        have hadjC := (oneCliqueSum_adj_inl_inl _ _ vC vP i i').mp hadj
        by_cases hi0 : i = vC
        · exact Or.inl (hi0 ▸ hvC_cov)
        by_cases hi'0 : i' = vC
        · exact Or.inr (hi'0 ▸ hvC_cov)
        rw [cycleGraph_adj_iff_nat hn] at hadjC
        have hi_lt := i.isLt; have hi'_lt := i'.isLt
        have hi_ne : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hi'_ne : i'.val ≠ 0 := fun h ↦ hi'0 (Fin.ext h)
        have hstep : i.val + 1 = i'.val ∨ i'.val + 1 = i.val := by
          rcases hadjC with h1 | h2 | ⟨h0, _⟩ | ⟨_, h0⟩ <;> omega
        suffices hpair : ∀ (k : ℕ) (hk1 : k + 1 < n) (hkpos : 1 ≤ k),
            ∃ b ∈ B', (SimpleGraph.cycleGraph n).Adj ⟨k, by omega⟩ b ∨
              (SimpleGraph.cycleGraph n).Adj ⟨k + 1, hk1⟩ b by
          rcases hstep with h1 | h2
          · obtain ⟨b, hbB, hb⟩ := hpair i.val (by omega) (by omega)
            rcases hb with hbi | hbi'
            · exact Or.inl ⟨Sum.inl b, Set.mem_union_left _ ⟨b, hbB, rfl⟩,
                (Fin.ext rfl : (⟨i.val, by omega⟩ : Fin n) = i) ▸ hbi⟩
            · exact Or.inr ⟨Sum.inl b, Set.mem_union_left _ ⟨b, hbB, rfl⟩,
                (Fin.ext h1 : (⟨i.val + 1, by omega⟩ : Fin n) = i') ▸ hbi'⟩
          · obtain ⟨b, hbB, hb⟩ := hpair i'.val (by omega) (by omega)
            rcases hb with hbi' | hbi
            · exact Or.inr ⟨Sum.inl b, Set.mem_union_left _ ⟨b, hbB, rfl⟩,
                (Fin.ext rfl : (⟨i'.val, by omega⟩ : Fin n) = i') ▸ hbi'⟩
            · exact Or.inl ⟨Sum.inl b, Set.mem_union_left _ ⟨b, hbB, rfl⟩,
                (Fin.ext h2 : (⟨i'.val + 1, by omega⟩ : Fin n) = i) ▸ hbi⟩
        intro k hk1 hkpos
        dsimp only [B', Set.mem_ofPred_eq]
        have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hmod with h0 | h1 | h2 | h3
        · refine ⟨⟨k - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl ?_⟩
          rw [cycleGraph_adj_iff_nat hn]; dsimp; omega
        · refine ⟨⟨k + 2, by rcases hn4 with ha | hb <;> omega⟩,
            ⟨by dsimp; omega, by dsimp; rcases hn4 with ha | hb <;> omega⟩, Or.inr ?_⟩
          rw [cycleGraph_adj_iff_nat hn]; dsimp; omega
        · refine ⟨⟨k + 1, hk1⟩,
            ⟨by dsimp; omega, by dsimp; rcases hn4 with ha | hb <;> omega⟩, Or.inl ?_⟩
          rw [cycleGraph_adj_iff_nat hn]; dsimp; omega
        · refine ⟨⟨k, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, Or.inr ?_⟩
          rw [cycleGraph_adj_iff_nat hn]; dsimp; omega
      | inr w' =>
        obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inl_inr _ _ vC vP i w').mp hadj
        exact Or.inl hvC_cov
    | inr w =>
      cases y with
      | inl i' =>
        obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inr_inl _ _ vC vP w i').mp hadj
        exact Or.inr hvC_cov
      | inr w' =>
        rcases hA_mem.2.isVertexCover ((oneCliqueSum_adj_inr_inr _ _ vC vP w w').mp hadj) with
          ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩
        · have ha0 : a ≠ vP := fun h ↦ h0_not_A (h ▸ haA)
          exact Or.inl ⟨Sum.inr ⟨a, ha0⟩, Set.mem_union_right _ ⟨⟨a, ha0⟩, haA, rfl⟩, ha⟩
        · have ha0 : a ≠ vP := fun h ↦ h0_not_A (h ▸ haA)
          exact Or.inr ⟨Sum.inr ⟨a, ha0⟩, Set.mem_union_right _ ⟨⟨a, ha0⟩, haA, rfl⟩, ha⟩
  have hAr_card : Ar.ncard = A.ncard := by
    have himg : Subtype.val '' Ar = A := by
      ext j; simp only [Ar, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hjA ↦ ⟨fun h ↦ h0_not_A (h ▸ hjA), hjA⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hdisj : Disjoint (Sum.inl '' B') (Sum.inr '' Ar) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, _, rfl⟩ ⟨w, _, h⟩; cases h
  have hS_card : S.ncard = B'.ncard + A.ncard := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, hAr_card]
  have hB'_card : B'.ncard = n / 4 := ncard_cycle_mod_three_witness hn4
  have hA_card : A.ncard = m / 4 := by
    have h := ncard_pathGraphAltWitness m
    have hcond : m % 4 = 0 ∨ m % 4 = 1 := Or.inl hm4
    simpa [A, hcond] using h
  have hvC : graphVNumber (SimpleGraph.cycleGraph n) = n / 4 + 1 := by
    rw [vNumber_cycleGraph hn5, vNumber_pathGraph (n - 3)]
    split_ifs <;> rcases hn4 with h1 | h2 <;> omega
  have hvP2 : graphVNumber (SimpleGraph.pathGraph (m - 2)) = m / 4 := by
    rw [vNumber_pathGraph (m - 2)]
    split_ifs <;> omega
  have hle := graphVNumber_le_ncard_of_mem
    (mem_graphVSet_of_isIndepSet_of_isVertexCover hS_indep hS_cov)
  rw [hS_card, hB'_card, hA_card] at hle
  rw [hvC, hvP2]
  omega

/-- Over any field `K`, when `3 ≤ n`, `4 ≤ m`, `n ≡ 1, 2 (mod 4)`, and `m ≡ 0 (mod 4)`, the edge
ideal of the $1$-clique sum of `SimpleGraph.cycleGraph n` and `SimpleGraph.pathGraph m` joined at
`⟨0, _⟩` and `⟨0, _⟩` has $v$-number equal to $v(C_n) + v(P_{m-2}) - 1$. -/
theorem vNumber_oneCliqueSum_cycle_path_eq_edgeIdeal (K : Type*) [Field K] {n m : ℕ}
    (hn : 3 ≤ n) (hm : 4 ≤ m) (hn4 : n % 4 = 1 ∨ n % 4 = 2) (hm4 : m % 4 = 0) :
    vNumber ((oneCliqueSum (SimpleGraph.cycleGraph n) (SimpleGraph.pathGraph m)
      ⟨0, by omega⟩ ⟨0, by omega⟩).edgeIdeal K) =
      graphVNumber (SimpleGraph.cycleGraph n) +
        graphVNumber (SimpleGraph.pathGraph (m - 2)) - 1 := by
  rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber]
  exact vNumber_oneCliqueSum_cycle_path_eq hn hm hn4 hm4

end CycleAndPath

/-! ### 2. One-clique sum of two cycles (Proposition 3.9) -/

section TwoCycles

/-- For `3 ≤ m` and `3 ≤ n`, the $1$-clique sum `H` of `SimpleGraph.cycleGraph m` and
`SimpleGraph.cycleGraph n` joined at `⟨0, _⟩` and `⟨0, _⟩` satisfies
$v(H) = v(C_n) + v(C_m) - 1$. -/
theorem vNumber_oneCliqueSum_cycle_cycle {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    graphVNumber (oneCliqueSum (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n)
      ⟨0, by omega⟩ ⟨0, by omega⟩) =
      graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.cycleGraph m) - 1 := by
  let v₁ : Fin m := ⟨0, by omega⟩
  let v₂ : Fin n := ⟨0, by omega⟩
  let H := oneCliqueSum (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) v₁ v₂
  change graphVNumber H =
    graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.cycleGraph m) - 1
  apply le_antisymm
  · obtain ⟨A, hA, hA_opt, h0A⟩ := exists_optimal_cycleGraph_zero_mem hm
    obtain ⟨B, hB, hB_opt, h0B⟩ := exists_optimal_cycleGraph_zero_mem hn
    let Br : Set {w : Fin n // w ≠ v₂} := {w : {w : Fin n // w ≠ v₂} | w.1 ∈ B}
    let S : Set (Fin m ⊕ {w : Fin n // w ≠ v₂}) := (Sum.inl '' A) ∪ (Sum.inr '' Br)
    have hS_indep : H.IsIndepSet S := by
      intro x hx y hy hne hadj
      simp only [S, Set.mem_union, Set.mem_image] at hx hy
      rcases hx with ⟨i, hiA, rfl⟩ | ⟨w, hwB, rfl⟩ <;>
        rcases hy with ⟨i', hi'A, rfl⟩ | ⟨w', hw'B, rfl⟩
      · exact hA.1 hiA hi'A (fun h ↦ hne (congrArg Sum.inl h))
          ((oneCliqueSum_adj_inl_inl _ _ v₁ v₂ i i').mp hadj)
      · obtain ⟨rfl, hadjC⟩ := (oneCliqueSum_adj_inl_inr _ _ v₁ v₂ i w').mp hadj
        exact hB.1 h0B hw'B (fun h ↦ w'.2 h.symm) hadjC
      · obtain ⟨rfl, hadjC⟩ := (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ w i').mp hadj
        exact hB.1 hwB h0B w.2 hadjC
      · exact hB.1 hwB hw'B (fun h ↦ hne (congrArg Sum.inr (Subtype.ext h)))
          ((oneCliqueSum_adj_inr_inr _ _ v₁ v₂ w w').mp hadj)
    have hS_cov : H.IsVertexCover (openNeighborSet H S) := by
      intro x y hadj
      cases x with
      | inl i =>
        cases y with
        | inl i' =>
          rcases hA.2.isVertexCover ((oneCliqueSum_adj_inl_inl _ _ v₁ v₂ i i').mp hadj) with
            ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩
          · exact Or.inl ⟨Sum.inl a, Set.mem_union_left _ ⟨a, haA, rfl⟩, ha⟩
          · exact Or.inr ⟨Sum.inl a, Set.mem_union_left _ ⟨a, haA, rfl⟩, ha⟩
        | inr w' =>
          obtain ⟨rfl, hadjC⟩ := (oneCliqueSum_adj_inl_inr _ _ v₁ v₂ i w').mp hadj
          exact Or.inr ⟨Sum.inl v₁, Set.mem_union_left _ ⟨v₁, h0A, rfl⟩,
            (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ w' v₁).mpr ⟨rfl, hadjC.symm⟩⟩
      | inr w =>
        cases y with
        | inl i' =>
          obtain ⟨rfl, hadjC⟩ := (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ w i').mp hadj
          exact Or.inl ⟨Sum.inl v₁, Set.mem_union_left _ ⟨v₁, h0A, rfl⟩,
            (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ w v₁).mpr ⟨rfl, hadjC⟩⟩
        | inr w' =>
          rcases hB.2.isVertexCover ((oneCliqueSum_adj_inr_inr _ _ v₁ v₂ w w').mp hadj) with
            ⟨b, hbB, hb⟩ | ⟨b, hbB, hb⟩
          · by_cases hb0 : b = v₂
            · subst hb0
              exact Or.inl ⟨Sum.inl v₁, Set.mem_union_left _ ⟨v₁, h0A, rfl⟩,
                (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ w v₁).mpr ⟨rfl, hb⟩⟩
            · exact Or.inl ⟨Sum.inr ⟨b, hb0⟩, Set.mem_union_right _ ⟨⟨b, hb0⟩, hbB, rfl⟩, hb⟩
          · by_cases hb0 : b = v₂
            · subst hb0
              exact Or.inr ⟨Sum.inl v₁, Set.mem_union_left _ ⟨v₁, h0A, rfl⟩,
                (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ w' v₁).mpr ⟨rfl, hb⟩⟩
            · exact Or.inr ⟨Sum.inr ⟨b, hb0⟩, Set.mem_union_right _ ⟨⟨b, hb0⟩, hbB, rfl⟩, hb⟩
    have himg_Br : insert v₂ (Subtype.val '' Br) = B := by
      ext j
      simp only [Br, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
        exists_and_right, exists_eq_right]
      refine ⟨?_, fun hjB ↦ ?_⟩
      · rintro (rfl | ⟨_, hjB⟩)
        · exact h0B
        · exact hjB
      · by_cases hj0 : j = v₂
        · exact Or.inl hj0
        · exact Or.inr ⟨hj0, hjB⟩
    have hv₂_not : v₂ ∉ Subtype.val '' Br := by rintro ⟨w, _, hw⟩; exact w.2 hw
    have hBr_card : Br.ncard + 1 = B.ncard := by
      rw [← himg_Br, Set.ncard_insert_of_notMem hv₂_not (Set.toFinite _),
        Set.ncard_image_of_injective _ Subtype.val_injective]
    have hdisj : Disjoint (Sum.inl '' A) (Sum.inr '' Br) := by
      rw [Set.disjoint_left]; rintro _ ⟨i, _, rfl⟩ ⟨w, _, h⟩; cases h
    have hS_card : S.ncard = A.ncard + Br.ncard := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
    have h1B : 1 ≤ B.ncard := hB_opt ▸ one_le_vNumber_cycleGraph hn
    have hle := graphVNumber_le_ncard_of_mem
      (mem_graphVSet_of_isIndepSet_of_isVertexCover hS_indep hS_cov)
    omega
  · obtain ⟨D, hD, hD_opt⟩ := exists_optimal_indepSet_of_graphVNumber H
    let D₁ := sumLeftPart D
    let D₂ := sumRightPart D
    have hD_card := ncard_eq_sumLeftPart_add_sumRightPart D
    have hD₁_indep := isIndepSet_sumLeftPart hD.1
    have hD₂_indep := isIndepSet_sumRightPart hD.1
    by_cases hex : ∃ w : {w : Fin n // w ≠ v₂},
        Sum.inr w ∈ D ∧ (SimpleGraph.cycleGraph n).Adj v₂ w.1
    · obtain ⟨w, hwD, hadjC⟩ := hex
      have h0_not_D : Sum.inl v₁ ∉ D := fun h0 ↦
        hD.1 h0 hwD (by simp) ((oneCliqueSum_adj_inl_inr _ _ v₁ v₂ v₁ w).mpr ⟨rfl, hadjC⟩)
      have hD₁_cov_ins : (SimpleGraph.cycleGraph m).IsVertexCover
          (insert v₁ (openNeighborSet (SimpleGraph.cycleGraph m) D₁)) := by
        intro i i' hadj
        by_cases hi0 : i = v₁
        · rw [hi0]; exact Or.inl (Set.mem_insert v₁ _)
        by_cases hi'0 : i' = v₁
        · rw [hi'0]; exact Or.inr (Set.mem_insert v₁ _)
        rcases hD.2.isVertexCover ((oneCliqueSum_adj_inl_inl _ _ v₁ v₂ i i').mpr hadj) with
          ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
        · cases d with
          | inl a => exact Or.inl (Set.mem_insert_of_mem _ ⟨a, hdD, hd⟩)
          | inr w' =>
            obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inl_inr _ _ v₁ v₂ i w').mp hd
            exact absurd rfl hi0
        · cases d with
          | inl a => exact Or.inr (Set.mem_insert_of_mem _ ⟨a, hdD, hd⟩)
          | inr w' =>
            obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inl_inr _ _ v₁ v₂ i' w').mp hd
            exact absurd rfl hi'0
      have hD₂_cov : (SimpleGraph.cycleGraph n).IsVertexCover
          (openNeighborSet (SimpleGraph.cycleGraph n) D₂) := by
        intro j j' hadj
        by_cases hj0 : j = v₂
        · rw [hj0]; exact Or.inl ⟨w.1, ⟨w, hwD, rfl⟩, hadjC⟩
        by_cases hj'0 : j' = v₂
        · rw [hj'0]; exact Or.inr ⟨w.1, ⟨w, hwD, rfl⟩, hadjC⟩
        rcases hD.2.isVertexCover
            ((oneCliqueSum_adj_inr_inr _ _ v₁ v₂ ⟨j, hj0⟩ ⟨j', hj'0⟩).mpr hadj) with
          ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
        · cases d with
          | inl u =>
            obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ ⟨j, hj0⟩ u).mp hd
            exact absurd hdD h0_not_D
          | inr w' => exact Or.inl ⟨w'.1, ⟨w', hdD, rfl⟩, hd⟩
        · cases d with
          | inl u =>
            obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ ⟨j', hj'0⟩ u).mp hd
            exact absurd hdD h0_not_D
          | inr w' => exact Or.inr ⟨w'.1, ⟨w', hdD, rfl⟩, hd⟩
      have hle₁ := graphVNumber_le_ncard_add_one_of_insert_cover hD₁_indep hD₁_cov_ins
      have hle₂ := graphVNumber_le_ncard_of_mem
        (mem_graphVSet_of_isIndepSet_of_isVertexCover hD₂_indep hD₂_cov)
      omega
    · push Not at hex
      have hD₁_cov : (SimpleGraph.cycleGraph m).IsVertexCover
          (openNeighborSet (SimpleGraph.cycleGraph m) D₁) := by
        intro i i' hadj
        rcases hD.2.isVertexCover ((oneCliqueSum_adj_inl_inl _ _ v₁ v₂ i i').mpr hadj) with
          ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
        · cases d with
          | inl a => exact Or.inl ⟨a, hdD, hd⟩
          | inr w =>
            obtain ⟨_, hadjC⟩ := (oneCliqueSum_adj_inl_inr _ _ v₁ v₂ i w).mp hd
            exact absurd hadjC (hex w hdD)
        · cases d with
          | inl a => exact Or.inr ⟨a, hdD, hd⟩
          | inr w =>
            obtain ⟨_, hadjC⟩ := (oneCliqueSum_adj_inl_inr _ _ v₁ v₂ i' w).mp hd
            exact absurd hadjC (hex w hdD)
      by_cases h0D : Sum.inl v₁ ∈ D
      · have h2_indep : (SimpleGraph.cycleGraph n).IsIndepSet (insert v₂ D₂) := by
          intro x hx y hy hne hadj
          rcases Set.mem_insert_iff.mp hx with rfl | hx2 <;>
            rcases Set.mem_insert_iff.mp hy with rfl | hy2
          · exact hne rfl
          · obtain ⟨w, hwD, rfl⟩ := hy2
            exact hD.1 h0D hwD (by simp) ((oneCliqueSum_adj_inl_inr _ _ v₁ v₂ v₁ w).mpr ⟨rfl, hadj⟩)
          · obtain ⟨w, hwD, rfl⟩ := hx2
            exact hD.1 hwD h0D (by simp)
              ((oneCliqueSum_adj_inr_inl _ _ v₁ v₂ w v₁).mpr ⟨rfl, hadj⟩)
          · exact hD₂_indep hx2 hy2 hne hadj
        have h2_cov : (SimpleGraph.cycleGraph n).IsVertexCover
            (openNeighborSet (SimpleGraph.cycleGraph n) (insert v₂ D₂)) := by
          intro j j' hadj
          by_cases hj0 : j = v₂
          · rw [hj0]; exact Or.inr ⟨v₂, Set.mem_insert v₂ D₂, hj0 ▸ hadj.symm⟩
          by_cases hj'0 : j' = v₂
          · rw [hj'0]; exact Or.inl ⟨v₂, Set.mem_insert v₂ D₂, hj'0 ▸ hadj⟩
          rcases hD.2.isVertexCover
              ((oneCliqueSum_adj_inr_inr _ _ v₁ v₂ ⟨j, hj0⟩ ⟨j', hj'0⟩).mpr hadj) with
            ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
          · cases d with
            | inl u =>
              obtain ⟨rfl, hadjC⟩ := (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ ⟨j, hj0⟩ u).mp hd
              exact Or.inl ⟨v₂, Set.mem_insert v₂ D₂, hadjC⟩
            | inr w =>
              exact Or.inl ⟨w.1, Set.mem_insert_of_mem v₂ ⟨w, hdD, rfl⟩, hd⟩
          · cases d with
            | inl u =>
              obtain ⟨rfl, hadjC⟩ := (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ ⟨j', hj'0⟩ u).mp hd
              exact Or.inr ⟨v₂, Set.mem_insert v₂ D₂, hadjC⟩
            | inr w =>
              exact Or.inr ⟨w.1, Set.mem_insert_of_mem v₂ ⟨w, hdD, rfl⟩, hd⟩
        have hle₁ := graphVNumber_le_ncard_of_mem
          (mem_graphVSet_of_isIndepSet_of_isVertexCover hD₁_indep hD₁_cov)
        have hle₂ : graphVNumber (SimpleGraph.cycleGraph n) ≤ (sumRightPart D).ncard + 1 :=
          (graphVNumber_le_ncard_of_mem
            (mem_graphVSet_of_isIndepSet_of_isVertexCover h2_indep h2_cov)).trans
            (Set.ncard_insert_le v₂ (sumRightPart D))
        omega
      · have hD₂_cov_ins : (SimpleGraph.cycleGraph n).IsVertexCover
            (insert v₂ (openNeighborSet (SimpleGraph.cycleGraph n) D₂)) := by
          intro j j' hadj
          by_cases hj0 : j = v₂
          · rw [hj0]; exact Or.inl (Set.mem_insert v₂ _)
          by_cases hj'0 : j' = v₂
          · rw [hj'0]; exact Or.inr (Set.mem_insert v₂ _)
          rcases hD.2.isVertexCover
              ((oneCliqueSum_adj_inr_inr _ _ v₁ v₂ ⟨j, hj0⟩ ⟨j', hj'0⟩).mpr hadj) with
            ⟨d, hdD, hd⟩ | ⟨d, hdD, hd⟩
          · cases d with
            | inl u =>
              obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ ⟨j, hj0⟩ u).mp hd
              exact absurd hdD h0D
            | inr w => exact Or.inl (Set.mem_insert_of_mem _ ⟨w.1, ⟨w, hdD, rfl⟩, hd⟩)
          · cases d with
            | inl u =>
              obtain ⟨rfl, _⟩ := (oneCliqueSum_adj_inr_inl _ _ v₁ v₂ ⟨j', hj'0⟩ u).mp hd
              exact absurd hdD h0D
            | inr w => exact Or.inr (Set.mem_insert_of_mem _ ⟨w.1, ⟨w, hdD, rfl⟩, hd⟩)
        have hle₁ := graphVNumber_le_ncard_of_mem
          (mem_graphVSet_of_isIndepSet_of_isVertexCover hD₁_indep hD₁_cov)
        have hle₂ := graphVNumber_le_ncard_add_one_of_insert_cover hD₂_indep hD₂_cov_ins
        omega

/-- Over any field `K` and for `3 ≤ m`, `3 ≤ n`, the edge ideal of the $1$-clique sum of
`SimpleGraph.cycleGraph m` and `SimpleGraph.cycleGraph n` joined at `⟨0, _⟩` and `⟨0, _⟩` has
$v$-number equal to $v(C_n) + v(C_m) - 1$. -/
theorem vNumber_oneCliqueSum_cycle_cycle_edgeIdeal (K : Type*) [Field K] {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    vNumber ((oneCliqueSum (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n)
      ⟨0, by omega⟩ ⟨0, by omega⟩).edgeIdeal K) =
      graphVNumber (SimpleGraph.cycleGraph n) + graphVNumber (SimpleGraph.cycleGraph m) - 1 := by
  rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber]
  exact vNumber_oneCliqueSum_cycle_cycle hm hn

end TwoCycles

/-! ### 3. Complete join of two graphs (Theorem 3.10) -/

section JoinGraph

private lemma graphVNumber_join_le_left {U₁ U₂ : Type*} [Finite U₁]
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂} (hG₁ : G₁ ≠ ⊥) :
    graphVNumber (G₁.join G₂) ≤ graphVNumber G₁ := by
  obtain ⟨A, hA, hA_opt⟩ := exists_optimal_indepSet_of_graphVNumber G₁
  have hadj₁ : ∃ u v : U₁, G₁.Adj u v := by
    by_contra! hno; apply hG₁; ext u v; simpa using hno u v
  obtain ⟨u₀, v₀, huv₀⟩ := hadj₁
  have hA_ne : A.Nonempty := by
    rcases hA.2.isVertexCover huv₀ with ⟨a, haA, _⟩ | ⟨a, haA, _⟩ <;> exact ⟨a, haA⟩
  have hA'_indep : (G₁.join G₂).IsIndepSet (Sum.inl '' A) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact hA.1 hu hv (fun h ↦ hne (congrArg Sum.inl h)) hadj
  have hA'_cov : (G₁.join G₂).IsVertexCover (openNeighborSet (G₁.join G₂) (Sum.inl '' A)) := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have hinr_cov : ∀ w : U₂, Sum.inr w ∈ openNeighborSet (G₁.join G₂) (Sum.inl '' A) :=
      fun w ↦ ⟨Sum.inl a₀, ⟨a₀, ha₀, rfl⟩, SimpleGraph.join_adj_inr_inl w a₀⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rcases hA.2.isVertexCover hadj with ⟨a, haA, ha⟩ | ⟨a, haA, ha⟩
        · exact Or.inl ⟨Sum.inl a, ⟨a, haA, rfl⟩, ha⟩
        · exact Or.inr ⟨Sum.inl a, ⟨a, haA, rfl⟩, ha⟩
      | inr w => exact Or.inr (hinr_cov w)
    | inr w => exact Or.inl (hinr_cov w)
  rw [← hA_opt, ← Set.ncard_image_of_injective A Sum.inl_injective]
  exact graphVNumber_le_ncard_of_mem
    (mem_graphVSet_of_isIndepSet_of_isVertexCover hA'_indep hA'_cov)

/-- For any two finite non-edgeless simple graphs `D₁` and `D₂`, the combinatorial $v$-number of
their complete join `D₁.join D₂` equals `min (graphVNumber D₁) (graphVNumber D₂)`. -/
theorem vNumber_join {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {D₁ : SimpleGraph V₁} {D₂ : SimpleGraph V₂} (h₁ : D₁ ≠ ⊥) (h₂ : D₂ ≠ ⊥) :
    graphVNumber (D₁.join D₂) = min (graphVNumber D₁) (graphVNumber D₂) := by
  apply le_antisymm
  · refine le_min (graphVNumber_join_le_left h₁) ?_
    rw [graphVNumber_congr SimpleGraph.Iso.joinComm]
    exact graphVNumber_join_le_left h₂
  · refine le_graphVNumber_of_forall fun B hB ↦ ?_
    have hadj₁ : ∃ u v : V₁, D₁.Adj u v := by
      by_contra! hno; apply h₁; ext u v; simpa using hno u v
    obtain ⟨u₀, v₀, huv₀⟩ := hadj₁
    have hB_ne : B.Nonempty := by
      rcases hB.2.isVertexCover (SimpleGraph.join_adj_inl.mpr huv₀) with
        ⟨b, hbB, _⟩ | ⟨b, hbB, _⟩ <;> exact ⟨b, hbB⟩
    have hcases : (∃ u : V₁, Sum.inl u ∈ B) ∨ (∃ w : V₂, Sum.inr w ∈ B) := by
      obtain ⟨b, hbB⟩ := hB_ne
      cases b with
      | inl u => exact Or.inl ⟨u, hbB⟩
      | inr w => exact Or.inr ⟨w, hbB⟩
    rcases hcases with ⟨u₁, hu₁⟩ | ⟨w₁, hw₁⟩
    · have hB_left : ∀ x ∈ B, ∃ u : V₁, x = Sum.inl u := by
        intro x hxB
        cases x with
        | inl u => exact ⟨u, rfl⟩
        | inr w => exact absurd (SimpleGraph.join_adj_inl_inr u₁ w) (hB.1 hu₁ hxB (by simp))
      let A : Set V₁ := Sum.inl ⁻¹' B
      have hA_img : Sum.inl '' A = B := by
        ext x; simp only [Set.mem_image, Set.mem_preimage, A]
        refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hxB ↦ ?_⟩
        obtain ⟨u, rfl⟩ := hB_left x hxB; exact ⟨u, hxB, rfl⟩
      have hA_indep : D₁.IsIndepSet A := fun u hu v hv huv hadj ↦
        hB.1 hu hv (fun h ↦ huv (Sum.inl.inj h)) hadj
      have hA_cov : D₁.IsVertexCover (openNeighborSet D₁ A) := by
        intro u v hadj
        rcases hB.2.isVertexCover (SimpleGraph.join_adj_inl.mpr hadj) with
          ⟨b, hbB, hb⟩ | ⟨b, hbB, hb⟩
        · obtain ⟨a, rfl⟩ := hB_left b hbB; exact Or.inl ⟨a, hbB, hb⟩
        · obtain ⟨a, rfl⟩ := hB_left b hbB; exact Or.inr ⟨a, hbB, hb⟩
      have hle := graphVNumber_le_ncard_of_mem
        (mem_graphVSet_of_isIndepSet_of_isVertexCover hA_indep hA_cov)
      rw [← hA_img, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact (min_le_left _ _).trans hle
    · have hB_right : ∀ x ∈ B, ∃ w : V₂, x = Sum.inr w := by
        intro x hxB
        cases x with
        | inl u => exact absurd (SimpleGraph.join_adj_inr_inl w₁ u) (hB.1 hw₁ hxB (by simp))
        | inr w => exact ⟨w, rfl⟩
      let A' : Set V₂ := Sum.inr ⁻¹' B
      have hA'_img : Sum.inr '' A' = B := by
        ext x; simp only [Set.mem_image, Set.mem_preimage, A']
        refine ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ hw, fun hxB ↦ ?_⟩
        obtain ⟨w, rfl⟩ := hB_right x hxB; exact ⟨w, hxB, rfl⟩
      have hA'_indep : D₂.IsIndepSet A' := fun u hu v hv huv hadj ↦
        hB.1 hu hv (fun h ↦ huv (Sum.inr.inj h)) hadj
      have hA'_cov : D₂.IsVertexCover (openNeighborSet D₂ A') := by
        intro u v hadj
        rcases hB.2.isVertexCover (SimpleGraph.join_adj_inr.mpr hadj) with
          ⟨b, hbB, hb⟩ | ⟨b, hbB, hb⟩
        · obtain ⟨a, rfl⟩ := hB_right b hbB; exact Or.inl ⟨a, hbB, hb⟩
        · obtain ⟨a, rfl⟩ := hB_right b hbB; exact Or.inr ⟨a, hbB, hb⟩
      have hle := graphVNumber_le_ncard_of_mem
        (mem_graphVSet_of_isIndepSet_of_isVertexCover hA'_indep hA'_cov)
      rw [← hA'_img, Set.ncard_image_of_injective _ Sum.inr_injective]
      exact (min_le_right _ _).trans hle

/-- Over any field `K` and for any two finite non-edgeless simple graphs `D₁` and `D₂`, the
$v$-number of the edge ideal of `D₁.join D₂` equals
`min (vNumber (D₁.edgeIdeal K)) (vNumber (D₂.edgeIdeal K))`. -/
theorem vNumber_join_edgeIdeal (K : Type*) [Field K] {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {D₁ : SimpleGraph V₁} {D₂ : SimpleGraph V₂} (h₁ : D₁ ≠ ⊥) (h₂ : D₂ ≠ ⊥) :
    vNumber ((D₁.join D₂).edgeIdeal K) =
      min (vNumber (D₁.edgeIdeal K)) (vNumber (D₂.edgeIdeal K)) := by
  rw [vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, vNumber_simpleGraph_edgeIdeal_eq_graphVNumber,
    vNumber_simpleGraph_edgeIdeal_eq_graphVNumber, vNumber_join h₁ h₂]

/-- Boundary example showing that `vNumber_join` fails when one factor is edgeless: for the
single-vertex edgeless graph `D₁ = (⊥ : SimpleGraph (Fin 1))` and `D₂ = (⊤ : SimpleGraph (Fin 2))`,
`D₁.join D₂` is a triangle with $v(D_1 * D_2) = 1$, whereas
`min (graphVNumber D₁) (graphVNumber D₂) = 0`. -/
theorem vNumber_join_edgeless_counterexample :
    graphVNumber ((⊥ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 2))) = 1 ∧
      min (graphVNumber (⊥ : SimpleGraph (Fin 1)))
        (graphVNumber (⊤ : SimpleGraph (Fin 2))) = 0 := by
  let D₁ : SimpleGraph (Fin 1) := ⊥
  let D₂ : SimpleGraph (Fin 2) := ⊤
  have hv₁ : graphVNumber D₁ = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hemp : (∅ : Set (Fin 1)) ∈ graphVSet D₁ :=
      mem_graphVSet_of_isIndepSet_of_isVertexCover (by simp) (by simp [D₁])
    simpa using graphVNumber_le_ncard_of_mem hemp
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · have hmem : ({Sum.inl (0 : Fin 1)} : Set (Fin 1 ⊕ Fin 2)) ∈ graphVSet (D₁.join D₂) := by
        refine mem_graphVSet_of_isIndepSet_of_isVertexCover ?_ ?_
        · intro x hx y hy _ hadj
          simp only [Set.mem_singleton_iff] at hx hy
          subst hx hy; exact (D₁.join D₂).loopless.irrefl _ hadj
        · intro x y hadj
          rcases x with u | u <;> rcases y with v | v
          · simp [D₁] at hadj
          · fin_cases u; exact Or.inr ⟨Sum.inl 0, rfl, trivial⟩
          · fin_cases v; exact Or.inl ⟨Sum.inl 0, rfl, trivial⟩
          · fin_cases u <;> fin_cases v <;>
              simp_all [D₁, D₂, openNeighborSet_def]
      simpa using graphVNumber_le_ncard_of_mem hmem
    · exact one_le_graphVNumber_of_adj
        (SimpleGraph.join_adj_inl_inr (0 : Fin 1) (0 : Fin 2) :
          (D₁.join D₂).Adj (Sum.inl 0) (Sum.inr 0))
  · change min (graphVNumber D₁) (graphVNumber D₂) = 0
    simp only [min_eq_iff]
    exact Or.inl ⟨hv₁, hv₁ ▸ Nat.zero_le _⟩

end JoinGraph

end Papers.arxiv_2308_08604
