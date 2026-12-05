module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "Singleton Coalition Graph Chains", arXiv:2304.07606,
   https://arxiv.org/abs/2304.07606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07606.ChainsCaseOne

import Mathlib.Tactic.FinCases

/-!
# Minimum Degree Two Chains: The Family $\mathcal{H}_2^2$

Formalization of Lemma `\label{lemcase2}` (including Claims `\label{c:claimH22a}`, and
`\label{c:claimH22c}`) from Subsection 4.3 of "Singleton Coalition Graph Chains" by Davood
Bakhshesh, Michael A. Henning, and Dinabandhu Pradhan (`arXiv:2304.07606`), proved under
standard Lean axioms.

## Main declarations

- **Finite chain witnesses for `m1Graph` and `m2Graph`**: `m1Graph_chain_props`,
  `m2Graph_chain_props`.
- **Non-SP witnesses for `\label{lemcase2}` terminals**:
  `not_isSingletonPartitionGraph_k3_corona_k1`, `not_isSingletonPartitionGraph_m3Graph`,
  `not_isSingletonPartitionGraph_m4Graph`, `not_isSingletonPartitionGraph_join_top_two_bot`,
  `not_isSingletonPartitionGraph_joinBotPlusEdgeGraph`.
- **Case $\mathcal{H}_2^2$**: `scChain_of_isInH22`.

## Source correspondence

Corresponds to Subsection 4.3 (lines 777--937) of `arXiv:2304.07606`
(`Singleton_Coalition_15_April_2023.tex`):
- `\label{lemcase2}`:
  `scChain_of_isInH22`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Finite Chains for $M_1, M_2$ and Non-SP Witnesses for `\label{lemcase2}` Terminals -/

section CaseH22Helpers

variable {V : Type*}

/-- The 5-vertex graph `\overline{K}_2 + (K_1 ∪ K_2)` is an SP-graph whose SC-graph is
`\overline{K}_2 + K_3`. -/
lemma k2JoinK1SumK2_chain_props :
    IsSingletonPartitionGraph
      ((⊥ : SimpleGraph (Fin 2)).join ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))) ∧
    Nonempty (singletonCoalitionGraph
      ((⊥ : SimpleGraph (Fin 2)).join ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))) ≃g
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3)))) := by
  refine ⟨by decide, ⟨{
    toFun := fun
      | .inl i => .inr ⟨i.1, by omega⟩
      | .inr (.inl _) => .inr 2
      | .inr (.inr j) => .inl j
    invFun := fun
      | .inl j => .inr (.inr j)
      | .inr 0 => .inl 0
      | .inr 1 => .inl 1
      | .inr 2 => .inr (.inl 0)
    left_inv := by
      rintro (i | (a | j))
      · fin_cases i <;> rfl
      · simp [Subsingleton.elim a 0]
      · fin_cases j <;> rfl
    right_inv := by
      rintro (j | k)
      · fin_cases j <;> rfl
      · fin_cases k <;> rfl
    map_rel_iff' := fun {u v} ↦ by
      rcases u with i | (a | j) <;> rcases v with i' | (b | j')
      · fin_cases i <;> fin_cases i' <;> decide
      · obtain rfl := Subsingleton.elim b 0; fin_cases i <;> decide
      · fin_cases i <;> fin_cases j' <;> decide
      · obtain rfl := Subsingleton.elim a 0; fin_cases i' <;> decide
      · obtain rfl := Subsingleton.elim a 0; obtain rfl := Subsingleton.elim b 0; decide
      · obtain rfl := Subsingleton.elim a 0; fin_cases j' <;> decide
      · fin_cases j <;> fin_cases i' <;> decide
      · obtain rfl := Subsingleton.elim b 0; fin_cases j <;> decide
      · fin_cases j <;> fin_cases j' <;> decide }⟩⟩

/-- `M_1` is an SP-graph whose SC-graph is `\overline{K}_2 + (K_1 ∪ K_2)`. -/
lemma m1Graph_chain_props :
    IsSingletonPartitionGraph m1Graph ∧
    Nonempty (singletonCoalitionGraph m1Graph ≃g
      ((⊥ : SimpleGraph (Fin 2)).join
        ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))))) := by
  refine ⟨by decide, ⟨{
    toFun := fun
      | 2 => .inl 0 | 3 => .inl 1 | 4 => .inr (.inl 0)
      | 0 => .inr (.inr 0) | 1 => .inr (.inr 1)
    invFun := fun
      | .inl 0 => 2 | .inl 1 => 3 | .inr (.inl _) => 4
      | .inr (.inr 0) => 0 | .inr (.inr 1) => 1
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := by
      rintro (i | (a | j))
      · fin_cases i <;> rfl
      · simp [Subsingleton.elim a 0]
      · fin_cases j <;> rfl
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩⟩

/-- `M_2` is an SP-graph whose SC-graph is `\overline{K}_2 + K_3`. -/
lemma m2Graph_chain_props :
    IsSingletonPartitionGraph m2Graph ∧
    Nonempty (singletonCoalitionGraph m2Graph ≃g
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3)))) := by
  refine ⟨by decide, ⟨{
    toFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1 | 3 => .inr 2 | 4 => .inl 1
    invFun := fun | .inl 0 => 1 | .inl 1 => 4 | .inr 0 => 0 | .inr 1 => 2 | .inr 2 => 3
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := by rintro (i | j) <;> [fin_cases i; fin_cases j] <;> rfl
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩⟩

/-- The corona `K_3 ∘ K_1` is not an SP-graph. -/
lemma not_isSingletonPartitionGraph_k3_corona_k1 :
    ¬ IsSingletonPartitionGraph
      ((⊤ : SimpleGraph (Fin 3)).corona (⊤ : SimpleGraph (Fin 1))) := by
  decide

/-- `M_3(n)` is not an SP-graph for `n ≥ 6`. -/
lemma not_isSingletonPartitionGraph_m3Graph {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsSingletonPartitionGraph (m3Graph n) := by
  intro hsp
  let v₃ : Fin n := ⟨3, by omega⟩
  let v₄ : Fin n := ⟨4, by omega⟩
  let v₅ : Fin n := ⟨5, by omega⟩
  have hnu : ¬ (m3Graph n).IsUniversal v₄ := fun h ↦ by
    have hadj := h (show v₄ ≠ v₃ by simp [v₃, v₄, Fin.ext_iff])
    simp [m3Graph_adj_iff, v₃, v₄] at hadj
  rcases (isSingletonPartitionGraph_iff_forall (m3Graph n)).mp hsp v₄ with h | ⟨u, hc⟩
  · exact hnu h
  · by_cases hu0 : u.1 = 0
    · exact not_isCoalition_singleton_of_witness' (w := v₅)
        (by simp [v₄, v₅, Fin.ext_iff]) (by simp [v₅, Fin.ext_iff]; omega)
        (by simp [m3Graph_adj_iff, v₄, v₅]) (by simp [m3Graph_adj_iff, v₅]; omega) hc
    · by_cases hu3 : u.1 = 3
      · exact not_isCoalition_singleton_of_witness' (w := v₅)
          (by simp [v₄, v₅, Fin.ext_iff]) (by simp [v₅, Fin.ext_iff]; omega)
          (by simp [m3Graph_adj_iff, v₄, v₅]) (by simp [m3Graph_adj_iff, v₅]; omega) hc
      · exact not_isCoalition_singleton_of_witness' (w := v₃)
          (by simp [v₃, v₄, Fin.ext_iff]) (by simp [v₃, Fin.ext_iff]; omega)
          (by simp [m3Graph_adj_iff, v₃, v₄]) (by simp [m3Graph_adj_iff, v₃]; omega) hc

/-- `M_4(n)` is not an SP-graph for `n ≥ 6`. -/
lemma not_isSingletonPartitionGraph_m4Graph {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsSingletonPartitionGraph (m4Graph n) := by
  intro hsp
  let v₃ : Fin n := ⟨3, by omega⟩
  let v₄ : Fin n := ⟨4, by omega⟩
  let v₅ : Fin n := ⟨5, by omega⟩
  have hnu : ¬ (m4Graph n).IsUniversal v₅ := fun h ↦ by
    have hadj := h (show v₅ ≠ v₃ by simp [v₃, v₅, Fin.ext_iff])
    simp [m4Graph_adj_iff, m3Graph_adj_iff, v₃, v₅] at hadj
  rcases (isSingletonPartitionGraph_iff_forall (m4Graph n)).mp hsp v₅ with h | ⟨u, hc⟩
  · exact hnu h
  · by_cases hu0 : u.1 = 0
    · exact not_isCoalition_singleton_of_witness' (w := v₄)
        (by simp [v₄, v₅, Fin.ext_iff]) (by simp [v₄, Fin.ext_iff]; omega)
        (by simp [m4Graph_adj_iff, m3Graph_adj_iff, v₄, v₅])
        (by simp [m4Graph_adj_iff, m3Graph_adj_iff, v₄]; omega) hc
    · by_cases hu3 : u.1 = 3
      · exact not_isCoalition_singleton_of_witness' (w := v₄)
          (by simp [v₄, v₅, Fin.ext_iff]) (by simp [v₄, Fin.ext_iff]; omega)
          (by simp [m4Graph_adj_iff, m3Graph_adj_iff, v₄, v₅])
          (by simp [m4Graph_adj_iff, m3Graph_adj_iff, v₄]; omega) hc
      · exact not_isCoalition_singleton_of_witness' (w := v₃)
          (by simp [v₃, v₅, Fin.ext_iff]) (by simp [v₃, Fin.ext_iff]; omega)
          (by simp [m4Graph_adj_iff, m3Graph_adj_iff, v₃, v₅])
          (by simp [m4Graph_adj_iff, m3Graph_adj_iff, v₃]; omega) hc

/-- `K_2 + \overline{K}_{n-2}` is not an SP-graph for `n ≥ 6`. -/
lemma not_isSingletonPartitionGraph_join_top_two_bot {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsSingletonPartitionGraph
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (n - 2)))) := by
  intro hsp
  let G := (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (n - 2)))
  let v₀ : Fin 2 ⊕ Fin (n - 2) := .inr ⟨0, by omega⟩
  let v₁ : Fin 2 ⊕ Fin (n - 2) := .inr ⟨1, by omega⟩
  have hnu : ¬ G.IsUniversal v₀ := fun h ↦ by
    have hadj := h (show v₀ ≠ v₁ by simp [v₀, v₁, Fin.ext_iff])
    simp [G, v₀, v₁] at hadj
  rcases (isSingletonPartitionGraph_iff_forall G).mp hsp v₀ with h | ⟨u, hc⟩
  · exact hnu h
  · rcases u with a | k
    · exact hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal G _).mpr fun w hne ↦ by
        rcases w with b | m
        · exact join_adj_inl.mpr (fun heq ↦ hne (congrArg Sum.inl heq))
        · exact join_adj_inl_inr _ _)
    · let r : Fin (n - 2) :=
        if k.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hr0 : (.inr r : Fin 2 ⊕ Fin (n - 2)) ≠ v₀ := by
        dsimp [r, v₀]; split_ifs <;> simp [Fin.ext_iff]
      have hrk : (.inr r : Fin 2 ⊕ Fin (n - 2)) ≠ .inr k := by
        dsimp [r]; split_ifs <;> simp [Fin.ext_iff] <;> omega
      exact not_isCoalition_singleton_of_witness' hr0 hrk (by simp [G, v₀]) (by simp [G]) hc

/-- `(K_2 + \overline{K}_{n-2}) + e` is not an SP-graph for `n ≥ 6`. -/
lemma not_isSingletonPartitionGraph_joinBotPlusEdgeGraph {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsSingletonPartitionGraph (joinBotPlusEdgeGraph n) := by
  intro hsp
  let G := joinBotPlusEdgeGraph n
  let v₂ : Fin 2 ⊕ Fin (n - 2) := .inr ⟨2, by omega⟩
  let v₃ : Fin 2 ⊕ Fin (n - 2) := .inr ⟨3, by omega⟩
  have hnu : ¬ G.IsUniversal v₂ := fun h ↦ by
    have hadj := h (show v₂ ≠ v₃ by simp [v₂, v₃, Fin.ext_iff])
    simp [G, v₂, v₃, joinBotPlusEdgeGraph_adj_iff] at hadj
  rcases (isSingletonPartitionGraph_iff_forall G).mp hsp v₂ with h | ⟨u, hc⟩
  · exact hnu h
  · rcases u with a | k
    · exact hc.2.2.1 ((isDominatingSet_singleton_iff_isUniversal G _).mpr fun w hne ↦ by
        rcases w with b | m
        · exact Or.inl (join_adj_inl.mpr (fun heq ↦ hne (congrArg Sum.inl heq)))
        · exact Or.inl (join_adj_inl_inr _ _))
    · let r : Fin (n - 2) :=
        if k.1 = 3 then ⟨0, by omega⟩ else ⟨3, by omega⟩
      have hr2 : (.inr r : Fin 2 ⊕ Fin (n - 2)) ≠ v₂ := by
        dsimp [r, v₂]; split_ifs <;> simp [Fin.ext_iff]
      have hrk : (.inr r : Fin 2 ⊕ Fin (n - 2)) ≠ .inr k := by
        dsimp [r]; split_ifs <;> simp [Fin.ext_iff] <;> omega
      have hn1 : ¬ G.Adj v₂ (.inr r) := by
        dsimp [G, v₂, r]; split_ifs <;> simp [joinBotPlusEdgeGraph_adj_iff]
      have hn2 : ¬ G.Adj (.inr k) (.inr r) := by
        by_cases hk3 : k.1 = 3
        · dsimp [G, r]; simp [hk3, joinBotPlusEdgeGraph_adj_iff]
        · dsimp [G, r]; simp [hk3, joinBotPlusEdgeGraph_adj_iff]
      exact not_isCoalition_singleton_of_witness' hr2 hrk hn1 hn2 hc

end CaseH22Helpers

/-! ### 2. Structural Classification for $B \in \mathcal{H}_2^2$ -/

section CaseH22Main

variable {V : Type*}

private lemma isInH22_no_universal {B : SimpleGraph V} (hB : IsInH22 B) :
    ∀ u : V, ¬ B.IsUniversal u := by
  rw [isInH22_def] at hB
  rcases hB with ⟨x', y', z', L₁', R₁', hxy, hxz, hyz, hLR, hdL, hdR, huniv, ⟨r₀, hr₀⟩,
    ⟨l₀, hl₀⟩, _, _, hnxz, hind, _, hnyL, _⟩
  have hnl : l₀ ≠ x' ∧ l₀ ≠ y' ∧ l₀ ≠ z' := by
    have hm : l₀ ∉ ({x', y', z'} : Set V) := fun h ↦ Set.disjoint_left.mp hdL h hl₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
  intro u hu
  have hm : u ∈ ({x', y', z'} ∪ R₁' ∪ L₁' : Set V) := huniv ▸ Set.mem_univ u
  rcases hm with ((hxyz | hr) | hl)
  · rcases hxyz with rfl | rfl | rfl
    · exact hnxz (hu hxz)
    · exact hnyL l₀ hl₀ (hu hnl.2.1.symm)
    · exact hnxz (hu hxz.symm).symm
  · have hne : u ≠ l₀ := fun h ↦ Set.disjoint_left.mp hLR hl₀ (h ▸ hr)
    exact hind (Or.inr hr) (Or.inl hl₀) hne (hu hne)
  · have hne : u ≠ r₀ := fun h ↦ Set.disjoint_left.mp hLR hl (h ▸ hr₀)
    exact hind (Or.inl hl) (Or.inr hr₀) hne (hu hne)

private lemma isInH22_minDegree_one_or_two [Fintype V] {B : SimpleGraph V} (hB : IsInH22 B) :
    graphMinDegree B = 1 ∨ graphMinDegree B = 2 := by
  classical
  rw [isInH22_def] at hB
  rcases hB with ⟨x', y', z', L₁', R₁', hxy, hxz, hyz, hLR, hdL, hdR, huniv, ⟨r₀, hr₀⟩,
    ⟨l₀, hl₀⟩, hyx, hyz', _, hind, hyR, hnyL, hzL⟩
  have : Nonempty V := ⟨x'⟩
  have hge1 : 1 ≤ B.minDegree := by
    refine le_minDegree_of_forall_le_degree B 1 fun v ↦ ?_
    have hv : v ∈ ({x', y', z'} ∪ R₁' ∪ L₁' : Set V) := huniv ▸ Set.mem_univ v
    have hdeg1 : ∀ {a b : V}, B.Adj a b → 1 ≤ B.degree a := fun hab ↦ by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨_, (B.mem_neighborFinset _ _).mpr hab⟩
    rcases hv with ((hxyz | hr) | hl)
    · rcases hxyz with h1 | h2 | h3
      · rw [h1]; exact hdeg1 hyx.symm
      · rw [h2]; exact hdeg1 hyx
      · rw [h3]; exact hdeg1 hyz'.symm
    · exact hdeg1 (hyR v hr).symm
    · exact hdeg1 (hzL v hl).symm
  have hle2 : B.minDegree ≤ 2 := by
    have hsub : B.neighborFinset l₀ ⊆ {x', z'} := fun w hw ↦ by
      have hadj : B.Adj l₀ w := (B.mem_neighborFinset l₀ w).mp hw
      have hm : w ∈ ({x', y', z'} ∪ R₁' ∪ L₁' : Set V) := huniv ▸ Set.mem_univ w
      rcases hm with ((hxyz | hr) | hl)
      · rcases hxyz with h1 | h2 | h3
        · simp [h1]
        · exact absurd (h2 ▸ hadj.symm) (hnyL l₀ hl₀)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h3)
      · exact absurd hadj (hind (Or.inl hl₀) (Or.inr hr) (B.ne_of_adj hadj))
      · exact absurd hadj (hind (Or.inl hl₀) (Or.inl hl) (B.ne_of_adj hadj))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hxz, B.card_neighborFinset_eq_degree] at hc
    exact (B.minDegree_le_degree l₀).trans hc
  rw [graphMinDegree_eq]; omega

private lemma h22_deg_two_small_case {B : SimpleGraph V} {x' y' z' l₀ r₀ : V}
    (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z')
    (hlx : l₀ ≠ x') (hly : l₀ ≠ y') (hlz : l₀ ≠ z')
    (hrx : r₀ ≠ x') (hry : r₀ ≠ y') (hrz : r₀ ≠ z') (hlr : l₀ ≠ r₀)
    (hcov : ∀ v : V, v = x' ∨ v = y' ∨ v = z' ∨ v = l₀ ∨ v = r₀)
    (hyx : B.Adj y' x') (hyz' : B.Adj y' z') (hnxz : ¬ B.Adj x' z')
    (hyr : B.Adj y' r₀) (hnyl : ¬ B.Adj y' l₀) (hzl : B.Adj z' l₀) (hxl : B.Adj x' l₀)
    (hnlr : ¬ B.Adj l₀ r₀) (hr_xz : B.Adj x' r₀ ∨ B.Adj z' r₀) :
    Nonempty (B ≃g m1Graph) ∨ Nonempty (B ≃g m2Graph) := by
  classical
  by_cases hboth : B.Adj x' r₀ ∧ B.Adj z' r₀
  · right
    let fwd : Fin 5 → V
      | 0 => x' | 1 => y' | 2 => z' | 3 => l₀ | 4 => r₀
    let bwd : V → Fin 5 := fun v ↦
      if v = x' then 0 else if v = y' then 1 else if v = z' then 2
      else if v = l₀ then 3 else 4
    refine ⟨RelIso.symm {
      toFun := fwd, invFun := bwd
      left_inv := fun i ↦ by
        fin_cases i
        · simp [fwd, bwd]
        · simp [fwd, bwd, hxy.symm]
        · simp [fwd, bwd, hxz.symm, hyz.symm]
        · simp [fwd, bwd, hlx, hly, hlz]
        · simp [fwd, bwd, hrx, hry, hrz, hlr.symm]
      right_inv := fun v ↦ by
        rcases hcov v with rfl | rfl | rfl | rfl | rfl
        · simp [fwd, bwd]
        · simp [fwd, bwd, hxy.symm]
        · simp [fwd, bwd, hxz.symm, hyz.symm]
        · simp [fwd, bwd, hlx, hly, hlz]
        · simp [fwd, bwd, hrx, hry, hrz, hlr.symm]
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v
        · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hyx.symm⟩
        · exact ⟨fun h ↦ (hnxz h).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hxl⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hboth.1⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hyx⟩
        · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz'⟩
        · exact ⟨fun h ↦ (hnyl h).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hyr⟩
        · exact ⟨fun h ↦ (hnxz h.symm).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz'.symm⟩
        · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hzl⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hboth.2⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hxl.symm⟩
        · exact ⟨fun h ↦ (hnyl h.symm).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hzl.symm⟩
        · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun h ↦ (hnlr h).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hboth.1.symm⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hyr.symm⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hboth.2.symm⟩
        · exact ⟨fun h ↦ (hnlr h.symm).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩ }⟩
  · left
    have hM1 : ∀ (a' b' : V), ((a' = x' ∧ b' = z') ∨ (a' = z' ∧ b' = x')) →
        B.Adj a' r₀ → ¬ B.Adj b' r₀ → Nonempty (B ≃g m1Graph) := by
      intro a' b' hab har hnbr
      have hya : B.Adj y' a' := hab.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hyx) (fun ⟨h1, _⟩ ↦ h1 ▸ hyz')
      have hyb : B.Adj y' b' := hab.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hyz') (fun ⟨_, h2⟩ ↦ h2 ▸ hyx)
      have hnab : ¬ B.Adj a' b' :=
        hab.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hnxz) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ fun h ↦ hnxz h.symm)
      have hal : B.Adj a' l₀ := hab.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hxl) (fun ⟨h1, _⟩ ↦ h1 ▸ hzl)
      have hbl : B.Adj b' l₀ := hab.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hzl) (fun ⟨_, h2⟩ ↦ h2 ▸ hxl)
      have hay : a' ≠ y' := hab.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hxy) (fun ⟨h1, _⟩ ↦ h1 ▸ hyz.symm)
      have hby : b' ≠ y' := hab.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hyz.symm) (fun ⟨_, h2⟩ ↦ h2 ▸ hxy)
      have hab' : a' ≠ b' :=
        hab.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hxz) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hxz.symm)
      have hla : l₀ ≠ a' := hab.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hlx) (fun ⟨h1, _⟩ ↦ h1 ▸ hlz)
      have hlb : l₀ ≠ b' := hab.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hlz) (fun ⟨_, h2⟩ ↦ h2 ▸ hlx)
      have hra : r₀ ≠ a' := hab.elim (fun ⟨h1, _⟩ ↦ h1 ▸ hrx) (fun ⟨h1, _⟩ ↦ h1 ▸ hrz)
      have hrb : r₀ ≠ b' := hab.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hrz) (fun ⟨_, h2⟩ ↦ h2 ▸ hrx)
      have hcov' : ∀ v : V, v = a' ∨ v = y' ∨ v = b' ∨ v = l₀ ∨ v = r₀ := fun v ↦
        hab.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hcov v) (fun ⟨h1, h2⟩ ↦ by
          rcases hcov v with h | h | h | h | h
          · exact Or.inr (Or.inr (Or.inl (h2 ▸ h)))
          · exact Or.inr (Or.inl h)
          · exact Or.inl (h1 ▸ h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      let fwd : Fin 5 → V
        | 0 => y' | 1 => a' | 2 => l₀ | 3 => b' | 4 => r₀
      let bwd : V → Fin 5 := fun v ↦
        if v = y' then 0 else if v = a' then 1 else if v = l₀ then 2
        else if v = b' then 3 else 4
      refine ⟨RelIso.symm {
        toFun := fwd, invFun := bwd
        left_inv := fun i ↦ by
          fin_cases i
          · simp [fwd, bwd]
          · simp [fwd, bwd, hay]
          · simp [fwd, bwd, hla, hly]
          · simp [fwd, bwd, hab'.symm, hby, hlb.symm]
          · simp [fwd, bwd, hra, hry, hrb, hlr.symm]
        right_inv := fun v ↦ by
          rcases hcov' v with rfl | rfl | rfl | rfl | rfl
          · simp [fwd, bwd, hay]
          · simp [fwd, bwd]
          · simp [fwd, bwd, hab'.symm, hby, hlb.symm]
          · simp [fwd, bwd, hla, hly]
          · simp [fwd, bwd, hra, hry, hrb, hlr.symm]
        map_rel_iff' := fun {u v} ↦ by
          fin_cases u <;> fin_cases v
          · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hya⟩
          · exact ⟨fun h ↦ (hnyl h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyb⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyr⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hya.symm⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hal⟩
          · exact ⟨fun h ↦ (hnab h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ har⟩
          · exact ⟨fun h ↦ (hnyl h.symm).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hal.symm⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hbl.symm⟩
          · exact ⟨fun h ↦ (hnlr h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyb.symm⟩
          · exact ⟨fun h ↦ (hnab h.symm).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hbl⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (hnbr h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyr.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ har.symm⟩
          · exact ⟨fun h ↦ (hnlr h.symm).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (hnbr h.symm).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩ }⟩
    have hcase : (B.Adj x' r₀ ∧ ¬ B.Adj z' r₀) ∨ (B.Adj z' r₀ ∧ ¬ B.Adj x' r₀) := by tauto
    rcases hcase with ⟨hxr, hnzr⟩ | ⟨hzr, hnxr⟩
    · exact hM1 x' z' (Or.inl ⟨rfl, rfl⟩) hxr hnzr
    · exact hM1 z' x' (Or.inr ⟨rfl, rfl⟩) hzr hnxr

/-- Helper for Claim `\label{c:claimH22c}`: when `B ∈ H_2^2` (`δ(B) = 2`, `|L₁' ∪ R₁'| ≥ 3`) has a
single missing edge between `{a', b'} = {x', z'}` and `R₁'` (namely `a' - r₀`), `CG(B, Γ₁)` is
isomorphic to `m3Graph n` (if `|L₁'| ≥ 2`) or `m4Graph n` (if `|L₁'| = 1`). -/
private lemma h22_deg_two_one_missing [Fintype V] {B : SimpleGraph V}
    {a' y' b' r₀ : V} {L₁' R₁' : Set V}
    (hcard6 : 6 ≤ Fintype.card V) (hLR : Disjoint L₁' R₁') (hLne : L₁'.Nonempty)
    (hnab : a' ≠ b') (hnay : a' ≠ y') (hnby : b' ≠ y') (hr₀ : r₀ ∈ R₁')
    (hnar₀ : ¬ B.Adj a' r₀) (hbr₀ : B.Adj b' r₀)
    (ha_oth : ∀ r ∈ R₁', r ≠ r₀ → B.Adj a' r) (hb_all : ∀ r ∈ R₁', B.Adj b' r)
    (hcov' : ∀ v : V, v = a' ∨ v = y' ∨ v = b' ∨ v ∈ L₁' ∨ v ∈ R₁')
    (hnotL' : ∀ {l : V}, l ∈ L₁' → l ≠ a' ∧ l ≠ y' ∧ l ≠ b')
    (hnotR' : ∀ {r : V}, r ∈ R₁' → r ≠ a' ∧ r ≠ y' ∧ r ≠ b')
    (hLR_indep_coal : ∀ u ∈ L₁' ∪ R₁', ∀ v ∈ L₁' ∪ R₁',
      ¬ B.IsCoalition ({u} : Set V) ({v} : Set V))
    (hcoal_ay : B.IsCoalition ({a'} : Set V) ({y'} : Set V))
    (hcoal_by : B.IsCoalition ({b'} : Set V) ({y'} : Set V))
    (hcoal_ab : B.IsCoalition ({a'} : Set V) ({b'} : Set V))
    (hR_not_y : ∀ r ∈ R₁', ¬ B.IsCoalition ({r} : Set V) ({y'} : Set V))
    (hR_coal_a : ∀ r ∈ R₁', B.IsCoalition ({r} : Set V) ({a'} : Set V) ↔
      B.Adj b' r ∧ ∀ r' ∈ R₁', r' ≠ r → B.Adj a' r')
    (hR_coal_b : ∀ r ∈ R₁', B.IsCoalition ({r} : Set V) ({b'} : Set V) ↔
      B.Adj a' r ∧ ∀ r' ∈ R₁', r' ≠ r → B.Adj b' r')
    (hL_coal_a : ∀ l ∈ L₁', B.IsCoalition ({l} : Set V) ({a'} : Set V) ↔
      ∀ r ∈ R₁', B.Adj a' r)
    (hL_coal_b : ∀ l ∈ L₁', B.IsCoalition ({l} : Set V) ({b'} : Set V) ↔
      ∀ r ∈ R₁', B.Adj b' r)
    (hL_coal_y_iff : ∀ l ∈ L₁', B.IsCoalition ({l} : Set V) ({y'} : Set V) ↔
      ∀ l' ∈ L₁', l' = l) :
    (6 ≤ Fintype.card V ∧ Nonempty (singletonCoalitionGraph B ≃g m3Graph (Fintype.card V))) ∨
    (6 ≤ Fintype.card V ∧ Nonempty (singletonCoalitionGraph B ≃g m4Graph (Fintype.card V))) := by
  classical
  have hRest_ne : ∀ v : V, v ≠ a' → v ≠ y' → v ≠ b' → v ≠ r₀ →
      (v ∈ L₁' ∨ (v ∈ R₁' ∧ v ≠ r₀)) := fun v h1 h2 h3 h4 ↦ by
    rcases hcov' v with rfl | rfl | rfl | hl | hr
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · exact (h3 rfl).elim
    · exact Or.inl hl
    · exact Or.inr ⟨hr, h4⟩
  have hCoal_r0 : ∀ u : V, (singletonCoalitionGraph B).Adj r₀ u ↔ u = a' := fun u ↦ by
    rw [singletonCoalitionGraph_adj_iff]
    rcases hcov' u with rfl | rfl | rfl | hl | hr
    · exact ⟨fun _ ↦ rfl, fun _ ↦ (hR_coal_a r₀ hr₀).mpr ⟨hbr₀, ha_oth⟩⟩
    · exact ⟨fun h ↦ (hR_not_y r₀ hr₀ h).elim, fun h ↦ absurd h hnay.symm⟩
    · exact ⟨fun h ↦ absurd ((hR_coal_b r₀ hr₀).mp h).1 hnar₀, fun h ↦ absurd h hnab.symm⟩
    · exact ⟨fun h ↦ (hLR_indep_coal r₀ (Or.inr hr₀) u (Or.inl hl) h).elim,
        fun h ↦ absurd h (hnotL' hl).1⟩
    · exact ⟨fun h ↦ (hLR_indep_coal r₀ (Or.inr hr₀) u (Or.inr hr) h).elim,
        fun h ↦ absurd h (hnotR' hr).1⟩
  have hCoal_rest_R : ∀ r ∈ R₁', r ≠ r₀ → ∀ u : V,
      (singletonCoalitionGraph B).Adj r u ↔ u = b' := fun r hr hrr₀ u ↦ by
    rw [singletonCoalitionGraph_adj_iff]
    rcases hcov' u with rfl | rfl | rfl | hl | hr'
    · exact ⟨fun h ↦ absurd (((hR_coal_a r hr).mp h).2 r₀ hr₀ hrr₀.symm) hnar₀,
        fun h ↦ absurd h hnab⟩
    · exact ⟨fun h ↦ (hR_not_y r hr h).elim, fun h ↦ absurd h hnby.symm⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ (hR_coal_b r hr).mpr ⟨ha_oth r hr hrr₀, fun r' hr' _ ↦
        hb_all r' hr'⟩⟩
    · exact ⟨fun h ↦ (hLR_indep_coal r (Or.inr hr) u (Or.inl hl) h).elim,
        fun h ↦ absurd h (hnotL' hl).2.2⟩
    · exact ⟨fun h ↦ (hLR_indep_coal r (Or.inr hr) u (Or.inr hr') h).elim,
        fun h ↦ absurd h (hnotR' hr').2.2⟩
  by_cases hL2 : 2 ≤ L₁'.ncard
  · left; refine ⟨hcard6, ?_⟩
    let S : Finset V := Finset.univ \ {a', y', b', r₀}
    have hScard : S.card = Fintype.card V - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem (by simp [hnay, hnab, (hnotR' hr₀).1.symm]),
        Finset.card_insert_of_notMem (by simp [hnby.symm, (hnotR' hr₀).2.1.symm]),
        Finset.card_pair (hnotR' hr₀).2.2.symm]
    let eS : S ≃ Fin (Fintype.card V - 4) := Fintype.equivFinOfCardEq (by simp [hScard])
    let fwd : Fin (Fintype.card V) → V := fun k ↦
      if k.1 = 0 then a' else if k.1 = 1 then y' else if k.1 = 2 then b'
      else if k.1 = 3 then r₀ else (eS.symm ⟨k.1 - 4, by omega⟩).1
    let bwd : V → Fin (Fintype.card V) := fun v ↦
      if h0 : v = a' then ⟨0, by omega⟩
      else if h1 : v = y' then ⟨1, by omega⟩
      else if h2 : v = b' then ⟨2, by omega⟩
      else if h3 : v = r₀ then ⟨3, by omega⟩
      else ⟨(eS ⟨v, by simp [S, h0, h1, h2, h3]⟩).1 + 4, by omega⟩
    have hCoal_rest_L : ∀ l ∈ L₁', ∀ u : V,
        (singletonCoalitionGraph B).Adj l u ↔ u = b' := fun l hl u ↦ by
      rw [singletonCoalitionGraph_adj_iff]
      rcases hcov' u with rfl | rfl | rfl | hl' | hr'
      · exact ⟨fun h ↦ absurd ((hL_coal_a l hl).mp h r₀ hr₀) hnar₀, fun h ↦ absurd h hnab⟩
      · refine ⟨fun h ↦ ?_, fun h ↦ absurd h hnby.symm⟩
        have hall := (hL_coal_y_iff l hl).mp h
        have hsub : L₁' ⊆ {l} := fun w hw ↦ Set.mem_singleton_iff.mpr (hall w hw)
        have hle : L₁'.ncard ≤ 1 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp [Set.ncard_singleton])
        omega
      · exact ⟨fun _ ↦ rfl, fun _ ↦ (hL_coal_b l hl).mpr hb_all⟩
      · exact ⟨fun h ↦ (hLR_indep_coal l (Or.inl hl) u (Or.inl hl') h).elim,
          fun h ↦ absurd h (hnotL' hl').2.2⟩
      · exact ⟨fun h ↦ (hLR_indep_coal l (Or.inl hl) u (Or.inr hr') h).elim,
          fun h ↦ absurd h (hnotR' hr').2.2⟩
    have hCoal_S : ∀ v ∈ S, ∀ u : V, (singletonCoalitionGraph B).Adj v u ↔ u = b' := by
      intro v hv u
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at hv
      rcases hRest_ne v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 with hl | ⟨hr, hne⟩
      · exact hCoal_rest_L v hl u
      · exact hCoal_rest_R v hr hne u
    let e : Fin (Fintype.card V) ≃ V :=
      { toFun := fwd, invFun := bwd
        left_inv := fun k ↦ by
          by_cases h0 : k.1 = 0
          · simp [fwd, bwd, h0, Fin.ext_iff]
          · by_cases h1 : k.1 = 1
            · simp [fwd, bwd, h1, hnay.symm, Fin.ext_iff]
            · by_cases h2 : k.1 = 2
              · simp [fwd, bwd, h2, hnab.symm, hnby, Fin.ext_iff]
              · by_cases h3 : k.1 = 3
                · simp [fwd, bwd, h3, (hnotR' hr₀).1, (hnotR' hr₀).2.1,
                    (hnotR' hr₀).2.2, Fin.ext_iff]
                · have hm := (eS.symm ⟨k.1 - 4, by omega⟩).2
                  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                    Finset.mem_singleton, not_or, true_and] at hm
                  simp [fwd, bwd, h0, h1, h2, h3, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2,
                    Fin.ext_iff]; omega
        right_inv := fun v ↦ by
          simp only [bwd]; split_ifs with h0 h1 h2 h3
          · simp [fwd, h0]
          · simp [fwd, h1]
          · simp [fwd, h2]
          · simp [fwd, h3]
          · simp [fwd, show (eS ⟨v, by simp [S, h0, h1, h2, h3]⟩).1 + 4 ≠ 1 by omega,
              show (eS ⟨v, by simp [S, h0, h1, h2, h3]⟩).1 + 4 ≠ 2 by omega,
              show (eS ⟨v, by simp [S, h0, h1, h2, h3]⟩).1 + 4 ≠ 3 by omega] }
    have hmap : ∀ a b : Fin (Fintype.card V),
        (singletonCoalitionGraph B).Adj (fwd a) (fwd b) ↔ (m3Graph (Fintype.card V)).Adj a b := by
      intro a b
      have hfwd_S : ∀ k : Fin (Fintype.card V), 4 ≤ k.1 → fwd k ∈ S := fun k hk ↦ by
        simp [fwd, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, show k.1 ≠ 2 by omega,
          show k.1 ≠ 3 by omega]
      by_cases ha4 : 4 ≤ a.1
      · have haS := hfwd_S a ha4
        rw [hCoal_S (fwd a) haS (fwd b)]
        simp only [m3Graph_adj_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hb2 : b.1 = 2 := by
            by_contra hne
            rcases (show b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 3 ∨ 4 ≤ b.1 by omega) with
              h0 | h1 | h3 | hb4
            · exact hnab (by simpa [fwd, h0] using h)
            · exact hnby.symm (by simpa [fwd, h1] using h)
            · exact (hnotR' hr₀).2.2 (by simpa [fwd, h3] using h)
            · have hbS := hfwd_S b hb4
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, not_or, true_and] at hbS
              exact hbS.2.2.1 h
          exact ⟨by intro he; rw [he] at ha4; omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨hb2, ha4⟩)))⟩
        · have hb2 : b.1 = 2 := by rcases h with ⟨_, h2⟩; omega
          simp [fwd, hb2]
      · by_cases hb4 : 4 ≤ b.1
        · have hbS := hfwd_S b hb4
          rw [adj_comm, hCoal_S (fwd b) hbS (fwd a)]
          simp only [m3Graph_adj_iff]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have ha2 : a.1 = 2 := by
              by_contra hne
              rcases (show a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 3 by omega) with h0 | h1 | h3
              · exact hnab (by simpa [fwd, h0] using h)
              · exact hnby.symm (by simpa [fwd, h1] using h)
              · exact (hnotR' hr₀).2.2 (by simpa [fwd, h3] using h)
            exact ⟨by intro he; rw [he] at ha2; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, hb4⟩)))⟩
          · have ha2 : a.1 = 2 := by rcases h with ⟨_, h2⟩; omega
            simp [fwd, ha2]
        · rcases (show a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 by omega) with ha | ha | ha | ha <;>
          rcases (show b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 by omega) with hb | hb | hb | hb <;>
          simp only [fwd, ha, hb, ↓reduceIte, Nat.reduceEqDiff, m3Graph_adj_iff, ne_eq,
            Fin.ext_iff]
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_ay⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_ab⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hCoal_r0 a').mpr rfl).symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_ay.symm⟩
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_by.symm⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 y').mp h.symm) hnay.symm, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_ab.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_by⟩
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 b').mp h.symm) hnab.symm, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hCoal_r0 a').mpr rfl⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 y').mp h) hnay.symm, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 b').mp h) hnab.symm, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
    exact ⟨RelIso.symm ⟨e, fun {a b} ↦ hmap a b⟩⟩
  · right; refine ⟨hcard6, ?_⟩
    obtain ⟨l₀, hl₀⟩ := hLne
    have hL_uniq : ∀ l ∈ L₁', l = l₀ := fun l hl ↦ by
      by_contra hne
      have hc : ({l₀, l} : Set V).ncard ≤ L₁'.ncard :=
        Set.ncard_le_ncard (fun w hw ↦ by rcases hw with rfl | rfl <;> assumption) (Set.toFinite _)
      rw [Set.ncard_pair (Ne.symm hne)] at hc; omega
    have hlr0 : l₀ ≠ r₀ := fun h ↦ Set.disjoint_left.mp hLR hl₀ (h ▸ hr₀)
    have hCoal_l0 : ∀ u : V, (singletonCoalitionGraph B).Adj l₀ u ↔ u = y' ∨ u = b' := fun u ↦ by
      rw [singletonCoalitionGraph_adj_iff]
      rcases hcov' u with rfl | rfl | rfl | hl | hr
      · exact ⟨fun h ↦ absurd ((hL_coal_a l₀ hl₀).mp h r₀ hr₀) hnar₀,
          fun h ↦ h.elim (fun h' ↦ absurd h' hnay) (fun h' ↦ absurd h' hnab)⟩
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (hL_coal_y_iff l₀ hl₀).mpr hL_uniq⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (hL_coal_b l₀ hl₀).mpr hb_all⟩
      · exact ⟨fun h ↦ (hLR_indep_coal l₀ (Or.inl hl₀) u (Or.inl hl) h).elim,
          fun h ↦ h.elim (fun h' ↦ absurd h' (hnotL' hl).2.1) (fun h' ↦ absurd h' (hnotL' hl).2.2)⟩
      · exact ⟨fun h ↦ (hLR_indep_coal l₀ (Or.inl hl₀) u (Or.inr hr) h).elim,
          fun h ↦ h.elim (fun h' ↦ absurd h' (hnotR' hr).2.1) (fun h' ↦ absurd h' (hnotR' hr).2.2)⟩
    let S : Finset V := Finset.univ \ {a', y', b', r₀, l₀}
    have hScard : S.card = Fintype.card V - 5 := by
      have hR' := hnotR' hr₀; have hL' := hnotL' hl₀
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem (by simp [hnay, hnab, hR'.1.symm, hL'.1.symm]),
        Finset.card_insert_of_notMem (by simp [hnby.symm, hR'.2.1.symm, hL'.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hR'.2.2.symm, hL'.2.2.symm]),
        Finset.card_pair hlr0.symm]
    let eS : S ≃ Fin (Fintype.card V - 5) := Fintype.equivFinOfCardEq (by simp [hScard])
    let fwd : Fin (Fintype.card V) → V := fun k ↦
      if k.1 = 0 then a' else if k.1 = 1 then y' else if k.1 = 2 then b'
      else if k.1 = 3 then r₀ else if k.1 = 4 then l₀ else (eS.symm ⟨k.1 - 5, by omega⟩).1
    let bwd : V → Fin (Fintype.card V) := fun v ↦
      if h0 : v = a' then ⟨0, by omega⟩
      else if h1 : v = y' then ⟨1, by omega⟩
      else if h2 : v = b' then ⟨2, by omega⟩
      else if h3 : v = r₀ then ⟨3, by omega⟩
      else if h4 : v = l₀ then ⟨4, by omega⟩
      else ⟨(eS ⟨v, by simp [S, h0, h1, h2, h3, h4]⟩).1 + 5, by omega⟩
    have hCoal_S : ∀ v ∈ S, ∀ u : V, (singletonCoalitionGraph B).Adj v u ↔ u = b' := by
      intro v hv u
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at hv
      rcases hRest_ne v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 with hl | ⟨hr, hne⟩
      · exact absurd (hL_uniq v hl) hv.2.2.2.2
      · exact hCoal_rest_R v hr hne u
    let e : Fin (Fintype.card V) ≃ V :=
      { toFun := fwd, invFun := bwd
        left_inv := fun k ↦ by
          by_cases h0 : k.1 = 0
          · simp [fwd, bwd, h0, Fin.ext_iff]
          · by_cases h1 : k.1 = 1
            · simp [fwd, bwd, h1, hnay.symm, Fin.ext_iff]
            · by_cases h2 : k.1 = 2
              · simp [fwd, bwd, h2, hnab.symm, hnby, Fin.ext_iff]
              · by_cases h3 : k.1 = 3
                · simp [fwd, bwd, h3, (hnotR' hr₀).1, (hnotR' hr₀).2.1,
                    (hnotR' hr₀).2.2, Fin.ext_iff]
                · by_cases h4 : k.1 = 4
                  · simp [fwd, bwd, h4, (hnotL' hl₀).1, (hnotL' hl₀).2.1,
                      (hnotL' hl₀).2.2, hlr0, Fin.ext_iff]
                  · have hm := (eS.symm ⟨k.1 - 5, by omega⟩).2
                    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                      Finset.mem_singleton, not_or, true_and] at hm
                    simp [fwd, bwd, h0, h1, h2, h3, h4, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
                      hm.2.2.2.2, Fin.ext_iff]; omega
        right_inv := fun v ↦ by
          simp only [bwd]; split_ifs with h0 h1 h2 h3 h4
          · simp [fwd, h0]
          · simp [fwd, h1]
          · simp [fwd, h2]
          · simp [fwd, h3]
          · simp [fwd, h4]
          · simp [fwd, show (eS ⟨v, by simp [S, h0, h1, h2, h3, h4]⟩).1 + 5 ≠ 1 by omega,
              show (eS ⟨v, by simp [S, h0, h1, h2, h3, h4]⟩).1 + 5 ≠ 2 by omega,
              show (eS ⟨v, by simp [S, h0, h1, h2, h3, h4]⟩).1 + 5 ≠ 3 by omega,
              show (eS ⟨v, by simp [S, h0, h1, h2, h3, h4]⟩).1 + 5 ≠ 4 by omega] }
    have hmap : ∀ a b : Fin (Fintype.card V),
        (singletonCoalitionGraph B).Adj (fwd a) (fwd b) ↔ (m4Graph (Fintype.card V)).Adj a b := by
      intro a b
      have hfwd_S : ∀ k : Fin (Fintype.card V), 5 ≤ k.1 → fwd k ∈ S := fun k hk ↦ by
        simp [fwd, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, show k.1 ≠ 2 by omega,
          show k.1 ≠ 3 by omega, show k.1 ≠ 4 by omega]
      by_cases ha5 : 5 ≤ a.1
      · have haS := hfwd_S a ha5
        rw [hCoal_S (fwd a) haS (fwd b)]
        simp only [m4Graph_adj_iff, m3Graph_adj_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hb2 : b.1 = 2 := by
            by_contra hne
            rcases (show b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 3 ∨ b.1 = 4 ∨ 5 ≤ b.1 by omega) with
              h0 | h1 | h3 | h4 | hb5
            · exact hnab (by simpa [fwd, h0] using h)
            · exact hnby.symm (by simpa [fwd, h1] using h)
            · exact (hnotR' hr₀).2.2 (by simpa [fwd, h3] using h)
            · exact (hnotL' hl₀).2.2 (by simpa [fwd, h4] using h)
            · have hbS := hfwd_S b hb5
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, not_or, true_and] at hbS
              exact hbS.2.2.1 h
          exact Or.inl ⟨by intro he; rw [he] at ha5; omega,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨hb2, by omega⟩)))⟩
        · have hb2 : b.1 = 2 := by rcases h with ⟨_, h2⟩ | h | h <;> omega
          simp [fwd, hb2]
      · by_cases hb5 : 5 ≤ b.1
        · have hbS := hfwd_S b hb5
          rw [adj_comm, hCoal_S (fwd b) hbS (fwd a)]
          simp only [m4Graph_adj_iff, m3Graph_adj_iff]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have ha2 : a.1 = 2 := by
              by_contra hne
              rcases (show a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 3 ∨ a.1 = 4 by omega) with h0 | h1 | h3 | h4
              · exact hnab (by simpa [fwd, h0] using h)
              · exact hnby.symm (by simpa [fwd, h1] using h)
              · exact (hnotR' hr₀).2.2 (by simpa [fwd, h3] using h)
              · exact (hnotL' hl₀).2.2 (by simpa [fwd, h4] using h)
            exact Or.inl ⟨by intro he; rw [he] at ha2; omega,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, by omega⟩)))⟩
          · have ha2 : a.1 = 2 := by rcases h with ⟨_, h2⟩ | h | h <;> omega
            simp [fwd, ha2]
        · rcases (show a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 by omega) with
            ha | ha | ha | ha | ha <;>
          rcases (show b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 ∨ b.1 = 4 by omega) with
            hb | hb | hb | hb | hb <;>
          simp only [fwd, ha, hb, ↓reduceIte, Nat.reduceEqDiff, m4Graph_adj_iff,
            m3Graph_adj_iff, ne_eq, Fin.ext_iff]
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_ay⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_ab⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hCoal_r0 a').mpr rfl).symm⟩
          · exact ⟨fun h ↦ ((hCoal_l0 a').mp h.symm).elim (fun h' ↦ absurd h' hnay)
              (fun h' ↦ absurd h' hnab), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_ay.symm⟩
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_by.symm⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 y').mp h.symm) hnay.symm, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hCoal_l0 y').mpr (Or.inl rfl)).symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_ab.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hcoal_by⟩
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 b').mp h.symm) hnab.symm, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hCoal_l0 b').mpr (Or.inr rfl)).symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hCoal_r0 a').mpr rfl⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 y').mp h) hnay.symm, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 b').mp h) hnab.symm, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 l₀).mp h) (hnotL' hl₀).1, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ ((hCoal_l0 a').mp h).elim (fun h' ↦ absurd h' hnay)
              (fun h' ↦ absurd h' hnab), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hCoal_l0 y').mpr (Or.inl rfl)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hCoal_l0 b').mpr (Or.inr rfl)⟩
          · exact ⟨fun h ↦ absurd ((hCoal_r0 l₀).mp h.symm) (hnotL' hl₀).1,
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
              fun h ↦ absurd h (by decide)⟩
    exact ⟨RelIso.symm ⟨e, fun {a b} ↦ hmap a b⟩⟩

/-- Helper characterizing the exact SC-graph of a `B ∈ H_2^2` with `δ(B) = 2` and
`|L₁'| + |R₁'| ≥ 3` (`n ≥ 6`). -/
private lemma h22_deg_two_large_cases [Fintype V] {B : SimpleGraph V}
    (hspB : IsSingletonPartitionGraph B) {x' y' z' : V} {L₁' R₁' : Set V}
    (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z') (hLR : Disjoint L₁' R₁')
    (hdL : Disjoint ({x', y', z'} : Set V) L₁') (hdR : Disjoint ({x', y', z'} : Set V) R₁')
    (huniv : {x', y', z'} ∪ R₁' ∪ L₁' = Set.univ) (hLne : L₁'.Nonempty)
    (hyx : B.Adj y' x') (hyz' : B.Adj y' z') (hnxz : ¬ B.Adj x' z')
    (hind : B.IsIndepSet (L₁' ∪ R₁')) (hyR : ∀ r ∈ R₁', B.Adj y' r)
    (hnyL : ∀ l ∈ L₁', ¬ B.Adj y' l) (hzL : ∀ l ∈ L₁', B.Adj z' l)
    (hxL : ∀ l ∈ L₁', B.Adj x' l) (hR_xz : ∀ r ∈ R₁', B.Adj x' r ∨ B.Adj z' r)
    (hnuB : ∀ u : V, ¬ B.IsUniversal u) (hge3 : 3 ≤ (L₁' ∪ R₁').ncard) :
    Nonempty (singletonCoalitionGraph B ≃g
      ((⊤ : SimpleGraph (Fin 3)).corona (⊤ : SimpleGraph (Fin 1)))) ∨
    (6 ≤ Fintype.card V ∧ Nonempty (singletonCoalitionGraph B ≃g m3Graph (Fintype.card V))) ∨
    (6 ≤ Fintype.card V ∧ Nonempty (singletonCoalitionGraph B ≃g m4Graph (Fintype.card V))) ∨
    (6 ≤ Fintype.card V ∧ Nonempty (singletonCoalitionGraph B ≃g
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))))) ∨
    (6 ≤ Fintype.card V ∧
      Nonempty (singletonCoalitionGraph B ≃g joinBotPlusEdgeGraph (Fintype.card V))) := by
  classical
  have hcov : ∀ v : V, v = x' ∨ v = y' ∨ v = z' ∨ v ∈ L₁' ∨ v ∈ R₁' := fun v ↦ by
    have hm : v ∈ ({x', y', z'} ∪ R₁' ∪ L₁' : Set V) := huniv ▸ Set.mem_univ v
    rcases hm with ((hxyz | hr) | hl)
    · rcases hxyz with h1 | h2 | h3 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2);
        exact Or.inr (Or.inr (Or.inl h3))]
    · exact Or.inr (Or.inr (Or.inr (Or.inr hr)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hl)))
  have hnotL : ∀ {l : V}, l ∈ L₁' → l ≠ x' ∧ l ≠ y' ∧ l ≠ z' := fun hl ↦ by
    have hm : _ ∉ ({x', y', z'} : Set V) := fun h ↦ Set.disjoint_left.mp hdL h hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
  have hnotR : ∀ {r : V}, r ∈ R₁' → r ≠ x' ∧ r ≠ y' ∧ r ≠ z' := fun hr ↦ by
    have hm : _ ∉ ({x', y', z'} : Set V) := fun h ↦ Set.disjoint_left.mp hdR h hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
  have hcard6 : 6 ≤ Fintype.card V := by
    have hdisj : Disjoint ({x', y', z'} : Finset V) (L₁' ∪ R₁').toFinset := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rw [Set.mem_toFinset] at hv2
      rcases hv2 with hl | hr
      · exact Set.disjoint_left.mp hdL (by simpa using hv1) hl
      · exact Set.disjoint_left.mp hdR (by simpa using hv1) hr
    have hc : ({x', y', z'} : Finset V).card + (L₁' ∪ R₁').toFinset.card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz,
      ← Set.ncard_eq_toFinset_card' (L₁' ∪ R₁')] at hc
    omega
  -- No two vertices in L₁' ∪ R₁' form a coalition since |L₁' ∪ R₁'| ≥ 3 and independent
  have hLR_indep_coal : ∀ u ∈ L₁' ∪ R₁', ∀ v ∈ L₁' ∪ R₁',
      ¬ B.IsCoalition ({u} : Set V) ({v} : Set V) := fun u hu v hv hc ↦ by
    have hpos : 0 < ((L₁' ∪ R₁') \ {u, v}).ncard := by
      have hs : ({u, v} : Set V).ncard ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
      have hu2 := Set.ncard_union_le ((L₁' ∪ R₁') \ {u, v}) {u, v}
      have hcov' : L₁' ∪ R₁' ⊆ ((L₁' ∪ R₁') \ {u, v}) ∪ {u, v} := fun w hw ↦
        if h : w ∈ ({u, v} : Set V) then Or.inr h else Or.inl ⟨hw, h⟩
      have hle := (Set.ncard_le_ncard hcov' (Set.toFinite _)).trans hu2
      omega
    obtain ⟨w, hwLR, hwn⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwn
    exact not_isCoalition_singleton_of_witness' hwn.1 hwn.2
      (hind hu hwLR (Ne.symm hwn.1)) (hind hv hwLR (Ne.symm hwn.2)) hc
  -- Basic coalitions among {x', y', z'}
  have hcoal_xy : B.IsCoalition ({x'} : Set V) ({y'} : Set V) :=
    isCoalition_singleton_of_forall' hxy (hnuB x') (hnuB y') fun v ↦ by
      rcases hcov v with rfl | rfl | rfl | hl | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hyz'))
      · exact Or.inr (Or.inl (hxL v hl))
      · exact Or.inr (Or.inr (Or.inr (hyR v hr)))
  have hcoal_yz : B.IsCoalition ({y'} : Set V) ({z'} : Set V) :=
    isCoalition_singleton_of_forall' hyz (hnuB y') (hnuB z') fun v ↦ by
      rcases hcov v with rfl | rfl | rfl | hl | hr
      · exact Or.inr (Or.inl hyx)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (hzL v hl)))
      · exact Or.inr (Or.inl (hyR v hr))
  have hcoal_xz : B.IsCoalition ({x'} : Set V) ({z'} : Set V) :=
    isCoalition_singleton_of_forall' hxz (hnuB x') (hnuB z') fun v ↦ by
      rcases hcov v with rfl | rfl | rfl | hl | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hyx.symm)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (hxL v hl))
      · rcases hR_xz v hr with hxr | hzr
        · exact Or.inr (Or.inl hxr)
        · exact Or.inr (Or.inr (Or.inr hzr))
  -- Exact coalition criteria for r ∈ R₁' and l ∈ L₁'
  have hR_not_y : ∀ r ∈ R₁', ¬ B.IsCoalition ({r} : Set V) ({y'} : Set V) := fun r hr ↦ by
    obtain ⟨l₀, hl₀⟩ := hLne
    have hne : l₀ ≠ r := fun h ↦ Set.disjoint_left.mp hLR hl₀ (h ▸ hr)
    exact not_isCoalition_singleton_of_witness' (w := l₀) hne (hnotL hl₀).2.1
      (hind (Or.inr hr) (Or.inl hl₀) (Ne.symm hne)) (hnyL l₀ hl₀)
  have hR_coal_x_iff : ∀ r ∈ R₁', B.IsCoalition ({r} : Set V) ({x'} : Set V) ↔
      B.Adj z' r ∧ ∀ r' ∈ R₁', r' ≠ r → B.Adj x' r' := fun r hr ↦ by
    refine ⟨fun hc ↦ ⟨?_, fun r' hr' hne ↦ ?_⟩, fun ⟨hzr, hall⟩ ↦ ?_⟩
    · by_contra hnzr
      exact not_isCoalition_singleton_of_witness' (w := z')
        (hnotR hr).2.2.symm hxz.symm (fun h ↦ hnzr h.symm) hnxz hc
    · by_contra hnxr'
      exact not_isCoalition_singleton_of_witness' (w := r') hne (hnotR hr').1
        (hind (Or.inr hr) (Or.inr hr') (Ne.symm hne)) hnxr' hc
    · refine isCoalition_singleton_of_forall' (hnotR hr).1 (hnuB r) (hnuB x') fun v ↦ ?_
      rcases hcov v with rfl | rfl | rfl | hl | hr'
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (hyR r hr).symm)
      · exact Or.inr (Or.inl hzr.symm)
      · exact Or.inr (Or.inr (Or.inr (hxL v hl)))
      · by_cases hvr : v = r
        · exact Or.inl hvr
        · exact Or.inr (Or.inr (Or.inr (hall v hr' hvr)))
  have hR_coal_z_iff : ∀ r ∈ R₁', B.IsCoalition ({r} : Set V) ({z'} : Set V) ↔
      B.Adj x' r ∧ ∀ r' ∈ R₁', r' ≠ r → B.Adj z' r' := fun r hr ↦ by
    refine ⟨fun hc ↦ ⟨?_, fun r' hr' hne ↦ ?_⟩, fun ⟨hxr, hall⟩ ↦ ?_⟩
    · by_contra hnxr
      exact not_isCoalition_singleton_of_witness' (w := x')
        (hnotR hr).1.symm hxz (fun h ↦ hnxr h.symm) (fun h ↦ hnxz h.symm) hc
    · by_contra hnzr'
      exact not_isCoalition_singleton_of_witness' (w := r') hne (hnotR hr').2.2
        (hind (Or.inr hr) (Or.inr hr') (Ne.symm hne)) hnzr' hc
    · refine isCoalition_singleton_of_forall' (hnotR hr).2.2 (hnuB r) (hnuB z') fun v ↦ ?_
      rcases hcov v with rfl | rfl | rfl | hl | hr'
      · exact Or.inr (Or.inl hxr.symm)
      · exact Or.inr (Or.inl (hyR r hr).symm)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (hzL v hl)))
      · by_cases hvr : v = r
        · exact Or.inl hvr
        · exact Or.inr (Or.inr (Or.inr (hall v hr' hvr)))
  have hL_coal_x_iff : ∀ l ∈ L₁', B.IsCoalition ({l} : Set V) ({x'} : Set V) ↔
      ∀ r ∈ R₁', B.Adj x' r := fun l hl ↦ by
    refine ⟨fun hc r hr ↦ ?_, fun hall ↦ ?_⟩
    · by_contra hnxr
      have hne : r ≠ l := fun h ↦ Set.disjoint_left.mp hLR hl (h ▸ hr)
      exact not_isCoalition_singleton_of_witness' (w := r) hne (hnotR hr).1
        (hind (Or.inl hl) (Or.inr hr) (Ne.symm hne)) hnxr hc
    · refine isCoalition_singleton_of_forall' (hnotL hl).1 (hnuB l) (hnuB x') fun v ↦ ?_
      rcases hcov v with rfl | rfl | rfl | hl' | hr
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hyx.symm))
      · exact Or.inr (Or.inl (hzL l hl).symm)
      · exact Or.inr (Or.inr (Or.inr (hxL v hl')))
      · exact Or.inr (Or.inr (Or.inr (hall v hr)))
  have hL_coal_z_iff : ∀ l ∈ L₁', B.IsCoalition ({l} : Set V) ({z'} : Set V) ↔
      ∀ r ∈ R₁', B.Adj z' r := fun l hl ↦ by
    refine ⟨fun hc r hr ↦ ?_, fun hall ↦ ?_⟩
    · by_contra hnzr
      have hne : r ≠ l := fun h ↦ Set.disjoint_left.mp hLR hl (h ▸ hr)
      exact not_isCoalition_singleton_of_witness' (w := r) hne (hnotR hr).2.2
        (hind (Or.inl hl) (Or.inr hr) (Ne.symm hne)) hnzr hc
    · refine isCoalition_singleton_of_forall' (hnotL hl).2.2 (hnuB l) (hnuB z') fun v ↦ ?_
      rcases hcov v with rfl | rfl | rfl | hl' | hr
      · exact Or.inr (Or.inl (hxL l hl).symm)
      · exact Or.inr (Or.inr (Or.inr hyz'.symm))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (hzL v hl')))
      · exact Or.inr (Or.inr (Or.inr (hall v hr)))
  have hL_coal_y_iff : ∀ l ∈ L₁', B.IsCoalition ({l} : Set V) ({y'} : Set V) ↔
      ∀ l' ∈ L₁', l' = l := fun l hl ↦ by
    refine ⟨fun hc l' hl' ↦ ?_, fun hall ↦ ?_⟩
    · by_contra hne
      exact not_isCoalition_singleton_of_witness' (w := l') hne (hnotL hl').2.1
        (hind (Or.inl hl) (Or.inl hl') (Ne.symm hne)) (hnyL l' hl') hc
    · refine isCoalition_singleton_of_forall' (hnotL hl).2.1 (hnuB l) (hnuB y') fun v ↦ ?_
      rcases hcov v with rfl | rfl | rfl | hl' | hr
      · exact Or.inr (Or.inr (Or.inr hyx))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hyz'))
      · exact Or.inl (hall v hl')
      · exact Or.inr (Or.inr (Or.inr (hyR v hr)))
  -- Every r ∈ R₁' must have coalition partner x' or z'
  have hR_partner : ∀ r ∈ R₁',
      (B.Adj z' r ∧ ∀ r' ∈ R₁', r' ≠ r → B.Adj x' r') ∨
      (B.Adj x' r ∧ ∀ r' ∈ R₁', r' ≠ r → B.Adj z' r') := fun r hr ↦ by
    rcases (isSingletonPartitionGraph_iff_forall B).mp hspB r with hu | ⟨u, hc⟩
    · exact (hnuB r hu).elim
    · rcases hcov u with rfl | rfl | rfl | hl | hr'
      · exact Or.inl ((hR_coal_x_iff r hr).mp hc)
      · exact (hR_not_y r hr hc).elim
      · exact Or.inr ((hR_coal_z_iff r hr).mp hc)
      · exact (hLR_indep_coal r (Or.inr hr) u (Or.inl hl) hc).elim
      · exact (hLR_indep_coal r (Or.inr hr) u (Or.inr hr') hc).elim
  -- Analyze non-adjacencies from x' and z' into R₁'
  have hmiss_x_sub : ∀ r₁ ∈ R₁', ¬ B.Adj x' r₁ → ∀ r₂ ∈ R₁', ¬ B.Adj x' r₂ → r₁ = r₂ := by
    intro r₁ hr₁ h1 r₂ hr₂ h2
    by_contra hne
    rcases hR_partner r₁ hr₁ with ⟨_, hallx⟩ | ⟨hxr₁, _⟩
    · exact h2 (hallx r₂ hr₂ (Ne.symm hne))
    · exact h1 hxr₁
  have hmiss_z_sub : ∀ r₁ ∈ R₁', ¬ B.Adj z' r₁ → ∀ r₂ ∈ R₁', ¬ B.Adj z' r₂ → r₁ = r₂ := by
    intro r₁ hr₁ h1 r₂ hr₂ h2
    by_contra hne
    rcases hR_partner r₁ hr₁ with ⟨hzr₁, _⟩ | ⟨_, hallz⟩
    · exact h1 hzr₁
    · exact h2 (hallz r₂ hr₂ (Ne.symm hne))
  -- Dispatch wrapper for Claim H22c (one missing edge between {a', b'} and r₀ ∈ R₁')
  have hOneMissing : ∀ (a' b' r₀ : V),
      ((a' = x' ∧ b' = z') ∨ (a' = z' ∧ b' = x')) →
      r₀ ∈ R₁' → ¬ B.Adj a' r₀ → B.Adj b' r₀ →
      (∀ r ∈ R₁', r ≠ r₀ → B.Adj a' r) →
      (∀ r ∈ R₁', B.Adj b' r) →
      (6 ≤ Fintype.card V ∧ Nonempty (singletonCoalitionGraph B ≃g m3Graph (Fintype.card V))) ∨
      (6 ≤ Fintype.card V ∧ Nonempty (singletonCoalitionGraph B ≃g m4Graph (Fintype.card V))) := by
    intro a' b' r₀ hab hr₀ hnar₀ hbr₀ ha_oth hb_all
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h22_deg_two_one_missing hcard6 hLR hLne hxz hxy hyz.symm hr₀ hnar₀ hbr₀ ha_oth hb_all
        hcov hnotL hnotR hLR_indep_coal hcoal_xy hcoal_yz.symm hcoal_xz hR_not_y hR_coal_x_iff
        hR_coal_z_iff hL_coal_x_iff hL_coal_z_iff hL_coal_y_iff
    · exact h22_deg_two_one_missing hcard6 hLR hLne hxz.symm hyz.symm hxy hr₀ hnar₀ hbr₀ ha_oth
        hb_all
        (fun v ↦ by
          rcases hcov v with h | h | h | hl | hr
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inl hl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hr))))
        (fun hl ↦ ⟨(hnotL hl).2.2, (hnotL hl).2.1, (hnotL hl).1⟩)
        (fun hr ↦ ⟨(hnotR hr).2.2, (hnotR hr).2.1, (hnotR hr).1⟩)
        hLR_indep_coal hcoal_yz.symm hcoal_xy hcoal_xz.symm hR_not_y hR_coal_z_iff
        hR_coal_x_iff hL_coal_z_iff hL_coal_x_iff hL_coal_y_iff
  by_cases hmx : ∃ r₁ ∈ R₁', ¬ B.Adj x' r₁
  · obtain ⟨r₁, hr₁, hnxr₁⟩ := hmx
    have hzr₁ : B.Adj z' r₁ := (hR_xz r₁ hr₁).resolve_left hnxr₁
    have hx_others : ∀ r ∈ R₁', r ≠ r₁ → B.Adj x' r := fun r hr hne ↦ by
      by_contra hnxr; exact hne (hmiss_x_sub r hr hnxr r₁ hr₁ hnxr₁)
    by_cases hmz : ∃ r₂ ∈ R₁', ¬ B.Adj z' r₂
    · -- Claim H22b: exactly 2 missing edges => K_3 ∘ K_1
      obtain ⟨r₂, hr₂, hnzr₂⟩ := hmz
      have hxr₂ : B.Adj x' r₂ := (hR_xz r₂ hr₂).resolve_right hnzr₂
      have hr12 : r₁ ≠ r₂ := fun h ↦ hnzr₂ (h ▸ hzr₁)
      have hz_others : ∀ r ∈ R₁', r ≠ r₂ → B.Adj z' r := fun r hr hne ↦ by
        by_contra hnzr; exact hne (hmiss_z_sub r hr hnzr r₂ hr₂ hnzr₂)
      have hR_pair : ∀ r ∈ R₁', r = r₁ ∨ r = r₂ := fun r hr ↦ by
        by_contra hnot; push Not at hnot
        rcases hR_partner r hr with ⟨_, hallx⟩ | ⟨_, hallz⟩
        · exact hnxr₁ (hallx r₁ hr₁ hnot.1.symm)
        · exact hnzr₂ (hallz r₂ hr₂ hnot.2.symm)
      obtain ⟨l₀, hl₀⟩ := hLne
      have hL_uniq : ∀ l ∈ L₁', l = l₀ := fun l hl ↦ by
        rcases (isSingletonPartitionGraph_iff_forall B).mp hspB l₀ with hu | ⟨u, hc⟩
        · exact (hnuB l₀ hu).elim
        · rcases hcov u with rfl | rfl | rfl | hl' | hr'
          · exact absurd ((hL_coal_x_iff l₀ hl₀).mp hc r₁ hr₁) hnxr₁
          · exact (hL_coal_y_iff l₀ hl₀).mp hc l hl
          · exact absurd ((hL_coal_z_iff l₀ hl₀).mp hc r₂ hr₂) hnzr₂
          · exact (hLR_indep_coal l₀ (Or.inl hl₀) u (Or.inl hl') hc).elim
          · exact (hLR_indep_coal l₀ (Or.inl hl₀) u (Or.inr hr') hc).elim
      left
      let fwd : Fin 3 ⊕ Fin 3 × Fin 1 → V
        | .inl 0 => x' | .inl 1 => y' | .inl 2 => z'
        | .inr (0, _) => r₁ | .inr (1, _) => l₀ | .inr (2, _) => r₂
      let bwd : V → Fin 3 ⊕ Fin 3 × Fin 1 := fun v ↦
        if v = x' then .inl 0 else if v = y' then .inl 1 else if v = z' then .inl 2
        else if v = r₁ then .inr (0, 0) else if v = l₀ then .inr (1, 0) else .inr (2, 0)
      have hlr1 : l₀ ≠ r₁ := fun h ↦ Set.disjoint_left.mp hLR hl₀ (h ▸ hr₁)
      have hlr2 : l₀ ≠ r₂ := fun h ↦ Set.disjoint_left.mp hLR hl₀ (h ▸ hr₂)
      refine ⟨RelIso.symm {
        toFun := fwd, invFun := bwd
        left_inv := fun w ↦ by
          rcases w with i | ⟨i, j⟩
          · fin_cases i <;> simp [fwd, bwd, hxy.symm, hxz.symm, hyz.symm]
          · obtain rfl := Subsingleton.elim j 0
            fin_cases i
            · simp [fwd, bwd, (hnotR hr₁).1, (hnotR hr₁).2.1, (hnotR hr₁).2.2]
            · simp [fwd, bwd, (hnotL hl₀).1, (hnotL hl₀).2.1, (hnotL hl₀).2.2, hlr1]
            · simp [fwd, bwd, (hnotR hr₂).1, (hnotR hr₂).2.1, (hnotR hr₂).2.2, hr12.symm, hlr2.symm]
        right_inv := fun v ↦ by
          rcases hcov v with rfl | rfl | rfl | hl | hr
          · simp [fwd, bwd]
          · simp [fwd, bwd, hxy.symm]
          · simp [fwd, bwd, hxz.symm, hyz.symm]
          · obtain rfl := hL_uniq v hl
            simp [fwd, bwd, (hnotL hl₀).1, (hnotL hl₀).2.1, (hnotL hl₀).2.2, hlr1]
          · rcases hR_pair v hr with rfl | rfl
            · simp [fwd, bwd, (hnotR hr₁).1, (hnotR hr₁).2.1, (hnotR hr₁).2.2]
            · simp [fwd, bwd, (hnotR hr₂).1, (hnotR hr₂).2.1, (hnotR hr₂).2.2, hr12.symm, hlr2.symm]
        map_rel_iff' := fun {u v} ↦ by
          have hr1_x : B.IsCoalition ({r₁} : Set V) ({x'} : Set V) :=
            (hR_coal_x_iff r₁ hr₁).mpr ⟨hzr₁, hx_others⟩
          have hr2_z : B.IsCoalition ({r₂} : Set V) ({z'} : Set V) :=
            (hR_coal_z_iff r₂ hr₂).mpr ⟨hxr₂, hz_others⟩
          have hl0_y : B.IsCoalition ({l₀} : Set V) ({y'} : Set V) :=
            (hL_coal_y_iff l₀ hl₀).mpr hL_uniq
          have hnr1_z : ¬ B.IsCoalition ({r₁} : Set V) ({z'} : Set V) :=
            fun h ↦ hnxr₁ ((hR_coal_z_iff r₁ hr₁).mp h).1
          have hnr2_x : ¬ B.IsCoalition ({r₂} : Set V) ({x'} : Set V) :=
            fun h ↦ hnzr₂ ((hR_coal_x_iff r₂ hr₂).mp h).1
          have hnl0_x : ¬ B.IsCoalition ({l₀} : Set V) ({x'} : Set V) :=
            fun h ↦ hnxr₁ ((hL_coal_x_iff l₀ hl₀).mp h r₁ hr₁)
          have hnl0_z : ¬ B.IsCoalition ({l₀} : Set V) ({z'} : Set V) :=
            fun h ↦ hnzr₂ ((hL_coal_z_iff l₀ hl₀).mp h r₂ hr₂)
          rcases u with i | ⟨i, a⟩ <;> rcases v with i' | ⟨i', b⟩
          · fin_cases i <;> fin_cases i'
            · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
                fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hcoal_xy⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hcoal_xz⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hcoal_xy.symm⟩
            · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
                fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hcoal_yz⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hcoal_xz.symm⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hcoal_yz.symm⟩
            · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
                fun h ↦ by simp at h⟩
          · obtain rfl := Subsingleton.elim b 0
            fin_cases i <;> fin_cases i'
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hr1_x.symm⟩
            · exact ⟨fun h ↦ (hnl0_x h.symm).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ (hnr2_x h.symm).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ (hR_not_y r₁ hr₁ h.symm).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hl0_y.symm⟩
            · exact ⟨fun h ↦ (hR_not_y r₂ hr₂ h.symm).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ (hnr1_z h.symm).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ (hnl0_z h.symm).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hr2_z.symm⟩
          · obtain rfl := Subsingleton.elim a 0
            fin_cases i <;> fin_cases i'
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hr1_x⟩
            · exact ⟨fun h ↦ (hR_not_y r₁ hr₁ h).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ (hnr1_z h).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ (hnl0_x h).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hl0_y⟩
            · exact ⟨fun h ↦ (hnl0_z h).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ (hnr2_x h).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun h ↦ (hR_not_y r₂ hr₂ h).elim, fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp, fun _ ↦ hr2_z⟩
          · obtain rfl := Subsingleton.elim a 0; obtain rfl := Subsingleton.elim b 0
            fin_cases i <;> fin_cases i' <;>
              refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
            · exact (hLR_indep_coal r₁ (Or.inr hr₁) r₁ (Or.inr hr₁) h).elim
            · exact (hLR_indep_coal r₁ (Or.inr hr₁) l₀ (Or.inl hl₀) h).elim
            · exact (hLR_indep_coal r₁ (Or.inr hr₁) r₂ (Or.inr hr₂) h).elim
            · exact (hLR_indep_coal l₀ (Or.inl hl₀) r₁ (Or.inr hr₁) h).elim
            · exact (hLR_indep_coal l₀ (Or.inl hl₀) l₀ (Or.inl hl₀) h).elim
            · exact (hLR_indep_coal l₀ (Or.inl hl₀) r₂ (Or.inr hr₂) h).elim
            · exact (hLR_indep_coal r₂ (Or.inr hr₂) r₁ (Or.inr hr₁) h).elim
            · exact (hLR_indep_coal r₂ (Or.inr hr₂) l₀ (Or.inl hl₀) h).elim
            · exact (hLR_indep_coal r₂ (Or.inr hr₂) r₂ (Or.inr hr₂) h).elim }⟩
    · -- Claim H22c: exactly 1 missing edge (x'-r₁) => M_3 or M_4
      push Not at hmz
      rcases hOneMissing x' z' r₁ (Or.inl ⟨rfl, rfl⟩) hr₁ hnxr₁ hzr₁ hx_others hmz with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · push Not at hmx
    by_cases hmz : ∃ r₂ ∈ R₁', ¬ B.Adj z' r₂
    · -- Symmetric Claim H22c: exactly 1 missing edge (z'-r₂) => M_3 or M_4
      obtain ⟨r₂, hr₂, hnzr₂⟩ := hmz
      have hz_others : ∀ r ∈ R₁', r ≠ r₂ → B.Adj z' r := fun r hr hne ↦ by
        by_contra hnzr; exact hne (hmiss_z_sub r hr hnzr r₂ hr₂ hnzr₂)
      rcases hOneMissing z' x' r₂ (Or.inr ⟨rfl, rfl⟩) hr₂ hnzr₂ (hmx r₂ hr₂) hz_others hmx with
        h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · -- All edges between R₁' and {x', z'} present => (i) K_2 + \overline{K}_{n-2} or (j) + e
      push Not at hmz
      have hxz_univ_CG : ∀ u : V, u ≠ x' → (singletonCoalitionGraph B).Adj x' u := fun u hu ↦ by
        rcases hcov u with rfl | rfl | rfl | hl | hr
        · exact (hu rfl).elim
        · exact hcoal_xy
        · exact hcoal_xz
        · exact ((hL_coal_x_iff u hl).mpr hmx).symm
        · exact ((hR_coal_x_iff u hr).mpr ⟨hmz u hr, fun r' hr' _ ↦ hmx r' hr'⟩).symm
      have hzx_univ_CG : ∀ u : V, u ≠ z' → (singletonCoalitionGraph B).Adj z' u := fun u hu ↦ by
        rcases hcov u with rfl | rfl | rfl | hl | hr
        · exact hcoal_xz.symm
        · exact hcoal_yz.symm
        · exact (hu rfl).elim
        · exact ((hL_coal_z_iff u hl).mpr hmz).symm
        · exact ((hR_coal_z_iff u hr).mpr ⟨hmx u hr, fun r' hr' _ ↦ hmz r' hr'⟩).symm
      by_cases hL2 : 2 ≤ L₁'.ncard
      · right; right; right; left; refine ⟨hcard6, ?_⟩
        let S : Finset V := Finset.univ \ {x', z'}
        have hScard : S.card = Fintype.card V - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_pair hxz]
        let eS : S ≃ Fin (Fintype.card V - 2) := Fintype.equivFinOfCardEq (by simp [hScard])
        let fwd : Fin 2 ⊕ Fin (Fintype.card V - 2) → V
          | .inl 0 => x' | .inl 1 => z' | .inr j => (eS.symm j).1
        let bwd : V → Fin 2 ⊕ Fin (Fintype.card V - 2) := fun v ↦
          if h0 : v = x' then .inl 0 else if h1 : v = z' then .inl 1
          else .inr (eS ⟨v, by simp [S, h0, h1]⟩)
        refine ⟨RelIso.symm {
          toFun := fwd, invFun := bwd
          left_inv := fun w ↦ by
            rcases w with i | j
            · fin_cases i <;> simp [fwd, bwd, hxz.symm]
            · have hm := (eS.symm j).2
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, not_or, true_and] at hm
              simp [fwd, bwd, hm.1, hm.2]
          right_inv := fun v ↦ by
            simp only [bwd]; split_ifs with h0 h1 <;> [simp [fwd, h0]; simp [fwd, h1]; simp [fwd]]
          map_rel_iff' := fun {a b} ↦ by
            rcases a with i | j <;> rcases b with i' | j'
            · fin_cases i <;> fin_cases i'
              · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
                  fun h ↦ by simp at h⟩
              · exact ⟨fun _ ↦ by simp, fun _ ↦ hcoal_xz⟩
              · exact ⟨fun _ ↦ by simp, fun _ ↦ hcoal_xz.symm⟩
              · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
                  fun h ↦ by simp at h⟩
            · have hm := (eS.symm j').2
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, not_or, true_and] at hm
              fin_cases i
              · exact ⟨fun _ ↦ by simp, fun _ ↦ hxz_univ_CG _ hm.1⟩
              · exact ⟨fun _ ↦ by simp, fun _ ↦ hzx_univ_CG _ hm.2⟩
            · have hm := (eS.symm j).2
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, not_or, true_and] at hm
              fin_cases i'
              · exact ⟨fun _ ↦ by simp, fun _ ↦ (hxz_univ_CG _ hm.1).symm⟩
              · exact ⟨fun _ ↦ by simp, fun _ ↦ (hzx_univ_CG _ hm.2).symm⟩
            · have hm := (eS.symm j).2; have hm' := (eS.symm j').2
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, not_or, true_and] at hm hm'
              refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
              have hnot_yL : ∀ l ∈ L₁', ¬ B.IsCoalition ({l} : Set V) ({y'} : Set V) := by
                intro l hl hc
                have hall := (hL_coal_y_iff l hl).mp hc
                have hsub : L₁' ⊆ {l} := fun w hw ↦ Set.mem_singleton_iff.mpr (hall w hw)
                have hle : L₁'.ncard ≤ 1 :=
                  (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp [Set.ncard_singleton])
                omega
              rcases hcov (eS.symm j).1 with h1 | h1 | h1 | hl | hr
              · exact (hm.1 h1).elim
              · rcases hcov (eS.symm j').1 with h2 | h2 | h2 | hl' | hr'
                · exact (hm'.1 h2).elim
                · change (singletonCoalitionGraph B).Adj (eS.symm j).1 (eS.symm j').1 at h
                  rw [h1, h2] at h; exact ((singletonCoalitionGraph B).loopless.irrefl y' h).elim
                · exact (hm'.2 h2).elim
                · exact (hnot_yL _ hl' (h1 ▸ h.symm)).elim
                · exact (hR_not_y _ hr' (h1 ▸ h.symm)).elim
              · exact (hm.2 h1).elim
              · rcases hcov (eS.symm j').1 with h2 | h2 | h2 | hl' | hr'
                · exact (hm'.1 h2).elim
                · exact (hnot_yL _ hl (h2 ▸ h)).elim
                · exact (hm'.2 h2).elim
                · exact (hLR_indep_coal _ (Or.inl hl) _ (Or.inl hl') h).elim
                · exact (hLR_indep_coal _ (Or.inl hl) _ (Or.inr hr') h).elim
              · rcases hcov (eS.symm j').1 with h2 | h2 | h2 | hl' | hr'
                · exact (hm'.1 h2).elim
                · exact (hR_not_y _ hr (h2 ▸ h)).elim
                · exact (hm'.2 h2).elim
                · exact (hLR_indep_coal _ (Or.inr hr) _ (Or.inl hl') h).elim
                · exact (hLR_indep_coal _ (Or.inr hr) _ (Or.inr hr') h).elim }⟩
      · right; right; right; right; refine ⟨hcard6, ?_⟩
        obtain ⟨l₀, hl₀⟩ := hLne
        have hL_uniq : ∀ l ∈ L₁', l = l₀ := fun l hl ↦ by
          by_contra hne
          have hc : ({l₀, l} : Set V).ncard ≤ L₁'.ncard :=
            Set.ncard_le_ncard (fun w hw ↦ by rcases hw with rfl | rfl <;> assumption)
              (Set.toFinite _)
          rw [Set.ncard_pair (Ne.symm hne)] at hc; omega
        let S : Finset V := Finset.univ \ {x', z', y', l₀}
        have hScard : S.card = Fintype.card V - 4 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_insert_of_notMem (by simp [hxz, hxy, (hnotL hl₀).1.symm]),
            Finset.card_insert_of_notMem (by simp [hyz.symm, (hnotL hl₀).2.2.symm]),
            Finset.card_pair (hnotL hl₀).2.1.symm]
        let eS : S ≃ Fin (Fintype.card V - 4) := Fintype.equivFinOfCardEq (by simp [hScard])
        let fwd : Fin 2 ⊕ Fin (Fintype.card V - 2) → V
          | .inl 0 => x' | .inl 1 => z'
          | .inr k => if k.1 = 0 then y' else if k.1 = 1 then l₀
              else (eS.symm ⟨k.1 - 2, by omega⟩).1
        let bwd : V → Fin 2 ⊕ Fin (Fintype.card V - 2) := fun v ↦
          if h0 : v = x' then .inl 0 else if h1 : v = z' then .inl 1
          else if h2 : v = y' then .inr ⟨0, by omega⟩
          else if h3 : v = l₀ then .inr ⟨1, by omega⟩
          else .inr ⟨(eS ⟨v, by simp [S, h0, h1, h2, h3]⟩).1 + 2, by omega⟩
        let e : Fin 2 ⊕ Fin (Fintype.card V - 2) ≃ V :=
          { toFun := fwd, invFun := bwd
            left_inv := fun w ↦ by
              rcases w with i | k
              · fin_cases i <;> simp [fwd, bwd, hxz.symm]
              · by_cases h0 : k.1 = 0
                · simp [fwd, bwd, h0, hxy.symm, hyz, Fin.ext_iff]
                · by_cases h1 : k.1 = 1
                  · simp [fwd, bwd, h1, (hnotL hl₀).1, (hnotL hl₀).2.1, (hnotL hl₀).2.2,
                      Fin.ext_iff]
                  · have hm := (eS.symm ⟨k.1 - 2, by omega⟩).2
                    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                      Finset.mem_singleton, not_or, true_and] at hm
                    simp [fwd, bwd, h0, h1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, Fin.ext_iff]; omega
            right_inv := fun v ↦ by
              simp only [bwd]; split_ifs with h0 h1 h2 h3
              · simp [fwd, h0]
              · simp [fwd, h1]
              · simp [fwd, h2]
              · simp [fwd, h3]
              · simp [fwd, show (eS ⟨v, by simp [S, h0, h1, h2, h3]⟩).1 + 2 ≠ 1 by omega] }
        have hmap : ∀ a b : Fin 2 ⊕ Fin (Fintype.card V - 2),
            (singletonCoalitionGraph B).Adj (fwd a) (fwd b) ↔
              (joinBotPlusEdgeGraph (Fintype.card V)).Adj a b := by
          intro a b
          have hfwd_R : ∀ k : Fin (Fintype.card V - 2), 2 ≤ k.1 → fwd (.inr k) ∈ R₁' :=
            fun k hk ↦ by
              have hm := (eS.symm ⟨k.1 - 2, by omega⟩).2
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, not_or, true_and] at hm
              simp only [fwd, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, ↓reduceIte]
              rcases hcov (eS.symm ⟨k.1 - 2, by omega⟩).1 with h | h | h | hl | hr
              · exact (hm.1 h).elim
              · exact (hm.2.2.1 h).elim
              · exact (hm.2.1 h).elim
              · exact (hm.2.2.2 (hL_uniq _ hl)).elim
              · exact hr
          rcases a with i | j <;> rcases b with i' | j'
          · fin_cases i <;> fin_cases i'
            · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
                fun h ↦ by simp at h⟩
            · exact ⟨fun _ ↦ by simp [joinBotPlusEdgeGraph_adj_iff], fun _ ↦ hcoal_xz⟩
            · exact ⟨fun _ ↦ by simp [joinBotPlusEdgeGraph_adj_iff], fun _ ↦ hcoal_xz.symm⟩
            · exact ⟨fun h ↦ ((singletonCoalitionGraph B).loopless.irrefl _ h).elim,
                fun h ↦ by simp at h⟩
          · have hne : fwd (.inr j') ≠ x' ∧ fwd (.inr j') ≠ z' := by
              by_cases h0 : j'.1 = 0
              · simp [fwd, h0, hxy.symm, hyz]
              · by_cases h1 : j'.1 = 1
                · simp [fwd, h1, (hnotL hl₀).1, (hnotL hl₀).2.2]
                · have hr := hfwd_R j' (by omega); exact ⟨(hnotR hr).1, (hnotR hr).2.2⟩
            fin_cases i
            · exact ⟨fun _ ↦ by simp [joinBotPlusEdgeGraph_adj_iff], fun _ ↦ hxz_univ_CG _ hne.1⟩
            · exact ⟨fun _ ↦ by simp [joinBotPlusEdgeGraph_adj_iff], fun _ ↦ hzx_univ_CG _ hne.2⟩
          · have hne : fwd (.inr j) ≠ x' ∧ fwd (.inr j) ≠ z' := by
              by_cases h0 : j.1 = 0
              · simp [fwd, h0, hxy.symm, hyz]
              · by_cases h1 : j.1 = 1
                · simp [fwd, h1, (hnotL hl₀).1, (hnotL hl₀).2.2]
                · have hr := hfwd_R j (by omega); exact ⟨(hnotR hr).1, (hnotR hr).2.2⟩
            fin_cases i'
            · exact ⟨fun _ ↦ by simp [joinBotPlusEdgeGraph_adj_iff],
                fun _ ↦ (hxz_univ_CG _ hne.1).symm⟩
            · exact ⟨fun _ ↦ by simp [joinBotPlusEdgeGraph_adj_iff],
                fun _ ↦ (hzx_univ_CG _ hne.2).symm⟩
          · simp only [joinBotPlusEdgeGraph_adj_iff, join_adj_inr, bot_adj, false_or,
              botEdgeAdj_inr_inr]
            by_cases hj0 : j.1 = 0 <;> by_cases hj'0 : j'.1 = 0
            · simp [fwd, hj0, hj'0]
            · by_cases hj'1 : j'.1 = 1
              · simp only [fwd, hj0, hj'1, ↓reduceIte]
                exact ⟨fun _ ↦ Or.inl ⟨trivial, trivial⟩,
                  fun _ ↦ ((hL_coal_y_iff l₀ hl₀).mpr hL_uniq).symm⟩
              · have hr' := hfwd_R j' (by omega)
                refine ⟨fun h ↦ (hR_not_y _ hr' (by simpa [fwd, hj0] using h.symm)).elim,
                  by omega⟩
            · by_cases hj1 : j.1 = 1
              · simp only [fwd, hj1, hj'0, ↓reduceIte]
                exact ⟨fun _ ↦ Or.inr ⟨trivial, trivial⟩,
                  fun _ ↦ (hL_coal_y_iff l₀ hl₀).mpr hL_uniq⟩
              · have hr := hfwd_R j (by omega)
                refine ⟨fun h ↦ (hR_not_y _ hr (by simpa [fwd, hj'0] using h)).elim, by omega⟩
            · by_cases hj1 : j.1 = 1 <;> by_cases hj'1 : j'.1 = 1
              · simp [fwd, hj1, hj'1]
              · have hr' := hfwd_R j' (by omega)
                refine ⟨fun h ↦ (hLR_indep_coal l₀ (Or.inl hl₀) _ (Or.inr hr')
                  (by simpa [fwd, hj0, hj1] using h)).elim, by omega⟩
              · have hr := hfwd_R j (by omega)
                refine ⟨fun h ↦ (hLR_indep_coal _ (Or.inr hr) l₀ (Or.inl hl₀)
                  (by simpa [fwd, hj'0, hj'1] using h)).elim, by omega⟩
              · have hr := hfwd_R j (by omega); have hr' := hfwd_R j' (by omega)
                refine ⟨fun h ↦ (hLR_indep_coal _ (Or.inr hr) _ (Or.inr hr') h).elim, by omega⟩
        exact ⟨RelIso.symm ⟨e, fun {a b} ↦ hmap a b⟩⟩

/-- **Lemma**: Characterization of the $G$-SC chain when
$B = \mathrm{CG}(G, \Gamma_1) \in \mathcal{H}_2^2$ is an SP-graph. -/
theorem scChain_of_isInH22 [Fintype V] {G : SimpleGraph V}
    (hspG : IsSingletonPartitionGraph G)
    (hspB : IsSingletonPartitionGraph (singletonCoalitionGraph G))
    (hB : IsInH22 (singletonCoalitionGraph G)) :
    (∃ H₁ : SimpleGraph V, IsInH1 H₁ ∧ HasMaxSCChain2 G (singletonCoalitionGraph G) H₁) ∨
    HasMaxSCChain4 G (singletonCoalitionGraph G) (cycleGraph 4)
      (⊤ : SimpleGraph (Fin 4)) (⊥ : SimpleGraph (Fin 4)) ∨
    (∃ h5 : 5 ≤ Fintype.card V,
      HasMaxSCChain3 G (singletonCoalitionGraph G)
        (completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2)))
        ((⊥ : SimpleGraph (Fin 1)).join
          (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V - 1))))) ∨
    HasMaxSCChain4 G m1Graph
      ((⊥ : SimpleGraph (Fin 2)).join ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))))
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3)))
      ((⊥ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∨
    HasMaxSCChain3 G m2Graph
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3)))
      ((⊥ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G)
      ((⊤ : SimpleGraph (Fin 3)).corona (⊤ : SimpleGraph (Fin 1))) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G) (m3Graph (Fintype.card V)) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G) (m4Graph (Fintype.card V)) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G)
      ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G) (joinBotPlusEdgeGraph (Fintype.card V)) := by
  let B := singletonCoalitionGraph G
  have hnuB : ∀ u : V, ¬ B.IsUniversal u := isInH22_no_universal hB
  rcases isInH22_minDegree_one_or_two hB with hmd1 | hmd2
  · rcases scChain_minDegree_one_no_universal hspB hmd1 hnuB with ⟨H₁, hH₁, hch⟩ | hch | ⟨h5, hch⟩
    · exact Or.inl ⟨H₁, hH₁, hasMaxSCChain2_of_step hspG ⟨Iso.refl⟩ hch⟩
    · exact Or.inr (Or.inl (hasMaxSCChain4_of_step hspG ⟨Iso.refl⟩ hch))
    · exact Or.inr (Or.inr (Or.inl ⟨h5, hasMaxSCChain3_of_step hspG ⟨Iso.refl⟩ hch⟩))
  · classical
    rw [isInH22_def] at hB
    rcases hB with ⟨x', y', z', L₁', R₁', hxy, hxz, hyz, hLR, hdL, hdR, huniv, hRne, hLne,
      hyx, hyz', hnxz, hind, hyR, hnyL, hzL⟩
    have hmin : B.minDegree = 2 := by rw [graphMinDegree_eq] at hmd2; exact hmd2
    have hxL : ∀ l ∈ L₁', B.Adj x' l := fun l hl ↦ by
      by_contra hnxl
      have hsub : B.neighborFinset l ⊆ {z'} := fun w hw ↦ by
        have hadj : B.Adj l w := (B.mem_neighborFinset l w).mp hw
        have hm : w ∈ ({x', y', z'} ∪ R₁' ∪ L₁' : Set V) := huniv ▸ Set.mem_univ w
        rcases hm with ((hxyz | hr) | hl')
        · rcases hxyz with h1 | h2 | h3
          · exact absurd (h1 ▸ hadj.symm) hnxl
          · exact absurd (h2 ▸ hadj.symm) (hnyL l hl)
          · exact Finset.mem_singleton.mpr h3
        · exact absurd hadj (hind (Or.inl hl) (Or.inr hr) (B.ne_of_adj hadj))
        · exact absurd hadj (hind (Or.inl hl) (Or.inl hl') (B.ne_of_adj hadj))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_singleton, B.card_neighborFinset_eq_degree] at hc
      have := hmin ▸ B.minDegree_le_degree l; omega
    have hR_xz : ∀ r ∈ R₁', B.Adj x' r ∨ B.Adj z' r := fun r hr ↦ by
      by_contra hnot; push Not at hnot
      have hsub : B.neighborFinset r ⊆ {y'} := fun w hw ↦ by
        have hadj : B.Adj r w := (B.mem_neighborFinset r w).mp hw
        have hm : w ∈ ({x', y', z'} ∪ R₁' ∪ L₁' : Set V) := huniv ▸ Set.mem_univ w
        rcases hm with ((hxyz | hr') | hl)
        · rcases hxyz with h1 | h2 | h3
          · exact absurd (h1 ▸ hadj.symm) hnot.1
          · exact Finset.mem_singleton.mpr h2
          · exact absurd (h3 ▸ hadj.symm) hnot.2
        · exact absurd hadj (hind (Or.inr hr) (Or.inr hr') (B.ne_of_adj hadj))
        · exact absurd hadj (hind (Or.inr hr) (Or.inl hl) (B.ne_of_adj hadj))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_singleton, B.card_neighborFinset_eq_degree] at hc
      have := hmin ▸ B.minDegree_le_degree r; omega
    by_cases hle2 : (L₁' ∪ R₁').ncard ≤ 2
    · obtain ⟨l₀, hl₀⟩ := hLne; obtain ⟨r₀, hr₀⟩ := hRne
      have hlr : l₀ ≠ r₀ := fun h ↦ Set.disjoint_left.mp hLR hl₀ (h ▸ hr₀)
      have hcov5 : ∀ v : V, v = x' ∨ v = y' ∨ v = z' ∨ v = l₀ ∨ v = r₀ := fun v ↦ by
        have hm : v ∈ ({x', y', z'} ∪ R₁' ∪ L₁' : Set V) := huniv ▸ Set.mem_univ v
        rcases hm with ((hxyz | hr) | hl)
        · rcases hxyz with h1 | h2 | h3 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2);
            exact Or.inr (Or.inr (Or.inl h3))]
        · by_contra hnot; push Not at hnot
          have hc : ({l₀, r₀, v} : Set V).ncard ≤ (L₁' ∪ R₁').ncard :=
            Set.ncard_le_ncard (fun w hw ↦ by
              rcases hw with rfl | rfl | rfl <;>
                [exact Or.inl hl₀; exact Or.inr hr₀; exact Or.inr hr]) (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem (by simp [hlr, Ne.symm hnot.2.2.2.1]),
            Set.ncard_pair (Ne.symm hnot.2.2.2.2)] at hc; omega
        · by_contra hnot; push Not at hnot
          have hc : ({l₀, r₀, v} : Set V).ncard ≤ (L₁' ∪ R₁').ncard :=
            Set.ncard_le_ncard (fun w hw ↦ by
              rcases hw with rfl | rfl | rfl <;>
                [exact Or.inl hl₀; exact Or.inr hr₀; exact Or.inl hl]) (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem (by simp [hlr, Ne.symm hnot.2.2.2.1]),
            Set.ncard_pair (Ne.symm hnot.2.2.2.2)] at hc; omega
      have hnl : l₀ ≠ x' ∧ l₀ ≠ y' ∧ l₀ ≠ z' := by
        have hm : l₀ ∉ ({x', y', z'} : Set V) := fun h ↦ Set.disjoint_left.mp hdL h hl₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
      have hnr : r₀ ≠ x' ∧ r₀ ≠ y' ∧ r₀ ≠ z' := by
        have hm : r₀ ∉ ({x', y', z'} : Set V) := fun h ↦ Set.disjoint_left.mp hdR h hr₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
      rcases h22_deg_two_small_case hxy hxz hyz hnl.1 hnl.2.1 hnl.2.2 hnr.1 hnr.2.1 hnr.2.2 hlr
        hcov5 hyx hyz' hnxz (hyR r₀ hr₀) (hnyL l₀ hl₀) (hzL l₀ hl₀) (hxL l₀ hl₀)
        (hind (Or.inl hl₀) (Or.inr hr₀) hlr) (hR_xz r₀ hr₀) with he1 | he1
      · obtain ⟨e1⟩ := he1
        obtain ⟨hsp1, ⟨e2⟩⟩ := m1Graph_chain_props
        obtain ⟨hsp2, ⟨e3⟩⟩ := k2JoinK1SumK2_chain_props
        obtain ⟨hsp3, ⟨e4⟩, hnsp4⟩ := k2PlusK3_chain_props
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (hasMaxSCChain4_of_iso hspG hsp1 hsp2 hsp3 e1 e2 e3 e4 hnsp4))))
      · obtain ⟨e1⟩ := he1
        obtain ⟨hsp1, ⟨e2⟩⟩ := m2Graph_chain_props
        obtain ⟨hsp2, ⟨e3⟩, hnsp3⟩ := k2PlusK3_chain_props
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (hasMaxSCChain3_of_iso hspG hsp1 hsp2 e1 e2 e3 hnsp3)))))
    · rcases h22_deg_two_large_cases hspB hxy hxz hyz hLR hdL hdR huniv hLne hyx hyz' hnxz
        hind hyR hnyL hzL hxL hR_xz hnuB (by omega) with
        he2 | ⟨h6, he2⟩ | ⟨h6, he2⟩ | ⟨h6, he2⟩ | ⟨h6, he2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hasMaxSCChain2_of_iso hspG hspB
          Iso.refl he2.some not_isSingletonPartitionGraph_k3_corona_k1))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hasMaxSCChain2_of_iso hspG
          hspB Iso.refl he2.some (not_isSingletonPartitionGraph_m3Graph h6))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hasMaxSCChain2_of_iso
          hspG hspB Iso.refl he2.some (not_isSingletonPartitionGraph_m4Graph h6)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (hasMaxSCChain2_of_iso hspG hspB Iso.refl he2.some
            (not_isSingletonPartitionGraph_join_top_two_bot h6))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hasMaxSCChain2_of_iso hspG hspB Iso.refl he2.some
            (not_isSingletonPartitionGraph_joinBotPlusEdgeGraph h6))))))))))
end CaseH22Main
end Papers.arxiv_2304_07606
