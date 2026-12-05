module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, "Maker-Breaker
   domination game on Cartesian products of graphs", arXiv:2310.04103 (v1),
   https://arxiv.org/abs/2310.04103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.MakerBreaker
public import PaperLib.Combinatorics.SimpleGraph.MakerBreakerDomination
public import PaperLib.Combinatorics.SimpleGraph.PathCover

import Mathlib.Data.Fin.VecNotation

/-!
# Star-Product Strategies and Complete Bipartite Outcomes

This module formalizes the complete bipartite outcome classification, star-product coordinate and
closed-neighborhood infrastructure, reusable Maker–Breaker domination strategy engines, and the
exact S-game Staller domination number on $P_3 \mathbin{\square} K_{1,n}$ from Section 4
("Products of complete bipartite graphs") of Pakanun Dokyeesun, *Maker-Breaker domination game on
Cartesian products of graphs* (`arXiv:2310.04103v1`), proved under standard Lean axioms.

## Main declarations

- **Complete bipartite outcomes and products**:
  - `Papers.«arxiv-2310.04103».mbdOutcome_completeBipartiteGraph_one_one`,
    `Papers.«arxiv-2310.04103».mbdOutcome_completeBipartiteGraph_one_right`,
    `Papers.«arxiv-2310.04103».mbdOutcome_completeBipartiteGraph_of_two_le`,
    `Papers.«arxiv-2310.04103».mbdOutcome_completeBipartiteGraph`
  - `Papers.«arxiv-2310.04103».mbdOutcome_completeBipartiteGraph_boxProd_of_two_le`,
    `Papers.«arxiv-2310.04103».mbdOutcome_completeBipartiteGraph_boxProd`
  - `Papers.«arxiv-2310.04103».not_hasNontrivialPathCover_star`
- **Star-product coordinates, isomorphisms, and strategy engines**:
  - `Papers.«arxiv-2310.04103».starTwoIsoPathThree`
  - `Papers.«arxiv-2310.04103».stallerWinsIn_two_of_double_threat`,
    `Papers.«arxiv-2310.04103».stallerWinsIn_of_forcing_chain`,
    `Papers.«arxiv-2310.04103».not_stallerWinsIn_of_pairGuard`,
    `Papers.«arxiv-2310.04103».exists_isDominatingSet_disjoint_of_dominatorWinsIn`
- **Exact S-game Staller number on $K_{1,2} \mathbin{\square} K_{1,n}$ and
  $P_3 \mathbin{\square} K_{1,n}$**:
  - `Papers.«arxiv-2310.04103».smbdSecondNumber_star_two_boxProd`,
    `Papers.«arxiv-2310.04103».smbdSecondNumber_pathGraph_three_boxProd_star`

## Source correspondence

- `main.tex`, Section 4 (`\label{sec: product-bipart}`):
  - Proposition 4.1 (`\label{prop:o_Kmn}`, line 1641): `mbdOutcome_completeBipartiteGraph_one_one`,
    `mbdOutcome_completeBipartiteGraph_one_right`, `mbdOutcome_completeBipartiteGraph_of_two_le`,
    `mbdOutcome_completeBipartiteGraph`.
  - Corollary 4.2 (line 1661) and star path-cover remark (line 1665):
    `mbdOutcome_completeBipartiteGraph_boxProd_of_two_le`,
    `mbdOutcome_completeBipartiteGraph_boxProd`, `not_hasNontrivialPathCover_star`.
  - Theorem 4.3, Case 2 S-game strategy (lines 1773–1779) and Theorem 4.4 S-game equality
    (lines 2088–2127): `smbdSecondNumber_star_two_boxProd`,
    `smbdSecondNumber_pathGraph_three_boxProd_star`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04103

open SimpleGraph

/-! ### 1. Complete Bipartite Graphs: Outcome Classification and Products -/

lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases hi : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩

lemma exists_notMem_finset {n : ℕ} (S : Finset (Fin n)) (h : S.card < n) :
    ∃ i : Fin n, i ∉ S := by
  by_contra hall; push Not at hall
  have hle := Finset.card_le_card (fun i _ ↦ hall i : (Finset.univ : Finset (Fin n)) ⊆ S)
  rw [Finset.card_fin] at hle; omega

lemma exists_ne_ne_fin {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hcard : ({i, j} : Finset (Fin n)).card < n := by
    have h1 := Finset.card_insert_le i ({j} : Finset (Fin n))
    simp only [Finset.card_singleton] at h1; omega
  obtain ⟨k, hk⟩ := exists_notMem_finset {i, j} hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

lemma exists_ne_three_fin {n : ℕ} (hn : 4 ≤ n) (i j k : Fin n) :
    ∃ l : Fin n, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  have hcard : ({i, j, k} : Finset (Fin n)).card < n := by
    have h1 := Finset.card_insert_le i ({j, k} : Finset (Fin n))
    have h2 := Finset.card_insert_le j ({k} : Finset (Fin n))
    simp only [Finset.card_singleton] at h2; omega
  obtain ⟨l, hl⟩ := exists_notMem_finset {i, j, k} hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl.1, hl.2.1, hl.2.2⟩

/-- On $K_{1,1}$, Dominator wins both MBD games, so $o(K_{1,1}) = \mathcal{D}$. -/
theorem mbdOutcome_completeBipartiteGraph_one_one :
    (completeBipartiteGraph (Fin 1) (Fin 1)).mbdOutcome = .D := by
  let e : pathGraph 2 ≃g completeBipartiteGraph (Fin 1) (Fin 1) :=
    { toFun := fun x ↦ if x = 0 then .inl 0 else .inr 0
      invFun := fun y ↦ match y with | .inl _ => 0 | .inr _ => 1
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := by rintro (a | b) <;> [fin_cases a; fin_cases b] <;> rfl
      map_rel_iff' := fun {x y} ↦ by fin_cases x <;> fin_cases y <;> simp [pathGraph_adj] }
  rw [← Iso.mbdOutcome_eq e, mbdOutcome_pathGraph_two]

/-- On a star $K_{1,n}$ with $n \ge 2$, the first player wins both games, so
$o(K_{1,n}) = \mathcal{N}$. -/
theorem mbdOutcome_completeBipartiteGraph_one_right {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin n)).mbdOutcome = .N := by
  let G := completeBipartiteGraph (Fin 1) (Fin n)
  rw [G.mbdOutcome_eq_N_iff]
  refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩⟩
  · rw [dominatorWinsIn_succ]
    refine Or.inr ⟨G.not_isStallerWinningSet_empty, .inl 0, by simp, Or.inl fun v hv ↦ ?_⟩
    rcases v with i | _
    · fin_cases i; exact absurd (Set.mem_insert (Sum.inl 0) ∅) hv
    · exact ⟨.inl 0, by simp, by simp [G]⟩
  · rw [stallerWinsIn_succ]
    have hndom : ¬ G.IsDominatingSet ∅ := by
      rw [G.isDominatingSet_empty_iff]; exact not_isEmpty_of_nonempty _
    refine Or.inr ⟨hndom, .inl 0, by simp, ?_⟩
    rw [dominatorTurnStallerWinsIn_iff]
    refine Or.inr ⟨hndom, ⟨.inr ⟨0, by omega⟩, by simp⟩, fun d hd ↦ ?_⟩
    have hd_ne : d ≠ .inl 0 := fun h ↦ hd (Or.inr (by simp [h]))
    rcases d with i | j₁
    · fin_cases i; exact absurd rfl hd_ne
    · obtain ⟨j₂, hj₂⟩ := exists_ne_fin hn j₁
      rw [stallerWinsIn_succ]
      have hndom₁ : ¬ G.IsDominatingSet (insert (.inr j₁) ∅) := fun hdom ↦ by
        obtain ⟨w, hw, hadj⟩ := hdom (.inr j₂) (by simp [hj₂])
        simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hw
        subst hw; simp [G] at hadj
      refine Or.inr ⟨hndom₁, .inr j₂, by simp [hj₂], Or.inl ⟨.inr j₂, fun u hu ↦ ?_⟩⟩
      rcases hu with rfl | hadj
      · exact Set.mem_insert _ _
      · rcases u with i | _
        · fin_cases i; exact Set.mem_insert_of_mem _ (by simp)
        · simp [G] at hadj

/-- On $K_{m,n}$ with $m \ge 2$ and $n \ge 2$, Dominator wins the S-game in two moves, so
$o(K_{m,n}) = \mathcal{D}$. -/
theorem mbdOutcome_completeBipartiteGraph_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).mbdOutcome = .D := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  rw [G.mbdOutcome_eq_D_iff_sGame]
  have hdom_pair : ∀ (i : Fin m) (j : Fin n) (X : Set (Fin m ⊕ Fin n)),
      .inl i ∈ X → .inr j ∈ X → G.IsDominatingSet X := fun i j X hi hj v _ ↦ by
    rcases v with _ | _
    · exact ⟨.inr j, hj, by simp [G]⟩
    · exact ⟨.inl i, hi, by simp [G]⟩
  have hnwin_two : ∀ (u w : Fin m ⊕ Fin n), ¬ G.IsStallerWinningSet {u, w} := by
    rintro u w ⟨v, hv⟩
    have hle : ({u, w} : Set (Fin m ⊕ Fin n)).ncard ≤ 2 :=
      (Set.ncard_insert_le u {w}).trans (by rw [Set.ncard_singleton])
    rcases v with i | j
    · have hsub : ({.inl i, .inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩} : Set (Fin m ⊕ Fin n)) ⊆
          {u, w} := by
        rintro _ (rfl | rfl | rfl)
        · exact hv (Or.inl rfl)
        · exact hv (Or.inr (by simp [G]))
        · exact hv (Or.inr (by simp [G]))
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_singleton] at hge
      omega
    · have hsub : ({.inr j, .inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩} : Set (Fin m ⊕ Fin n)) ⊆
          {u, w} := by
        rintro _ (rfl | rfl | rfl)
        · exact hv (Or.inl rfl)
        · exact hv (Or.inr (by simp [G]))
        · exact hv (Or.inr (by simp [G]))
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_singleton] at hge
      omega
  refine ⟨2, Or.inr ⟨G.not_isStallerWinningSet_empty, ⟨.inl ⟨0, by omega⟩, by simp⟩, fun s₁ _ ↦ ?_⟩⟩
  have hsing : insert s₁ (∅ : Set (Fin m ⊕ Fin n)) = {s₁} := by ext; simp
  rw [hsing]
  have hnwin₁ : ¬ G.IsStallerWinningSet {s₁} := fun h ↦ hnwin_two s₁ s₁ (by simpa using h)
  rcases s₁ with i₁ | j₁
  · obtain ⟨i₂, hi₂⟩ := exists_ne_fin hm i₁
    rw [dominatorWinsIn_succ]
    refine Or.inr ⟨hnwin₁, .inl i₂, by simp [hi₂], Or.inr ⟨hnwin₁,
      ⟨.inr ⟨0, by omega⟩, by simp⟩, fun s₂ _ ↦ ?_⟩⟩
    rw [dominatorWinsIn_succ]
    have hex_r : ∃ j₂ : Fin n, (Sum.inr j₂ : Fin m ⊕ Fin n) ≠ s₂ := by
      rcases s₂ with _ | j'
      · exact ⟨⟨0, by omega⟩, by simp⟩
      · obtain ⟨j₂, hj₂⟩ := exists_ne_fin hn j'; exact ⟨j₂, by simp [hj₂]⟩
    obtain ⟨j₂, hj₂⟩ := hex_r
    exact Or.inr ⟨hnwin_two s₂ (.inl i₁), .inr j₂, by simp [hj₂],
      Or.inl (hdom_pair i₂ j₂ _ (by simp) (by simp))⟩
  · obtain ⟨j₂, hj₂⟩ := exists_ne_fin hn j₁
    rw [dominatorWinsIn_succ]
    refine Or.inr ⟨hnwin₁, .inr j₂, by simp [hj₂], Or.inr ⟨hnwin₁,
      ⟨.inl ⟨0, by omega⟩, by simp⟩, fun s₂ _ ↦ ?_⟩⟩
    rw [dominatorWinsIn_succ]
    have hex_l : ∃ i₂ : Fin m, (Sum.inl i₂ : Fin m ⊕ Fin n) ≠ s₂ := by
      rcases s₂ with i' | _
      · obtain ⟨i₂, hi₂⟩ := exists_ne_fin hm i'; exact ⟨i₂, by simp [hi₂]⟩
      · exact ⟨⟨0, by omega⟩, by simp⟩
    obtain ⟨i₂, hi₂⟩ := hex_l
    exact Or.inr ⟨hnwin_two s₂ (.inr j₁), .inl i₂, by simp [hi₂],
      Or.inl (hdom_pair i₂ j₂ _ (by simp) (by simp))⟩

/-- Outcome classification of the Maker–Breaker domination game on complete bipartite graphs
$K_{m,n}$ for $1 \le m \le n$: the outcome is $\mathcal{D}$ when $m = n = 1$ or $m, n \ge 2$,
and $\mathcal{N}$ when $1 = m < n$. -/
theorem mbdOutcome_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).mbdOutcome =
      if (m = 1 ∧ n = 1) ∨ (2 ≤ m ∧ 2 ≤ n) then .D else .N := by
  by_cases hm2 : 2 ≤ m
  · have hn2 : 2 ≤ n := le_trans hm2 hmn
    split_ifs with hcond
    · exact mbdOutcome_completeBipartiteGraph_of_two_le hm2 hn2
    · exact absurd (Or.inr ⟨hm2, hn2⟩) hcond
  · obtain rfl : m = 1 := by omega
    by_cases hn1 : n = 1
    · subst hn1; simp [mbdOutcome_completeBipartiteGraph_one_one]
    · have hn2 : 2 ≤ n := by omega
      split_ifs with hcond
      · exact absurd hcond (by omega)
      · exact mbdOutcome_completeBipartiteGraph_one_right hn2

/-- Symmetric Cartesian product outcome theorem for complete bipartite graphs with parts of size
at least `2`: $o(K_{m,n} \mathbin{\square} K_{m',n'}) = \mathcal{D}$. -/
theorem mbdOutcome_completeBipartiteGraph_boxProd_of_two_le {m m' n n' : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hm' : 2 ≤ m') (hn' : 2 ≤ n') :
    (completeBipartiteGraph (Fin m) (Fin n) □
      completeBipartiteGraph (Fin m') (Fin n')).mbdOutcome = .D := by
  let Z := completeBipartiteGraph (Fin m) (Fin n) □ completeBipartiteGraph (Fin m') (Fin n')
  have hD : Z.DominatorWinsDGame :=
    (Z.mbdOutcome_eq_D_iff.mp
      (mbdOutcome_boxProd_eq_D (Or.inr (mbdOutcome_completeBipartiteGraph_of_two_le hm' hn')))).1
  have hS : Z.DominatorWinsSGame :=
    (Z.mbdOutcome_eq_D_iff.mp
      (mbdOutcome_boxProd_eq_D (Or.inl (mbdOutcome_completeBipartiteGraph_of_two_le hm hn)))).2
  exact Z.mbdOutcome_eq_D_iff.mpr ⟨hD, hS⟩

/-- Cartesian product outcome corollary for complete bipartite graphs with $2 \le m \le n$ and
$2 \le m' \le n'$: $o(K_{m,n} \mathbin{\square} K_{m',n'}) = \mathcal{D}$. -/
theorem mbdOutcome_completeBipartiteGraph_boxProd {m m' n n' : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hm' : 2 ≤ m') (hm'n' : m' ≤ n') :
    (completeBipartiteGraph (Fin m) (Fin n) □
      completeBipartiteGraph (Fin m') (Fin n')).mbdOutcome = .D :=
  mbdOutcome_completeBipartiteGraph_boxProd_of_two_le hm (le_trans hm hmn) hm' (le_trans hm' hm'n')

/-- A star graph $K_{1,n}$ with $n \ge 3$ does not admit a nontrivial path cover. -/
theorem not_hasNontrivialPathCover_star {n : ℕ} (hn : 3 ≤ n) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin n)).HasNontrivialPathCover :=
  not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt (by omega)

/-! ### 2. Star Products, Closed Neighborhoods, and Reusable Strategy Lemmas -/

/-- Vertex type `Fin 1 ⊕ Fin m` of the star graph $K_{1,m}$. -/
abbrev StarVert (m : ℕ) := Fin 1 ⊕ Fin m

/-- Vertex type of the Cartesian product $K_{1,m} \mathbin{\square} K_{1,n}$ of two stars. -/
abbrev StarProdVert (m n : ℕ) := StarVert m × StarVert n

/-- The star graph $K_{1,m}$ as `completeBipartiteGraph (Fin 1) (Fin m)`. -/
abbrev starGraph (m : ℕ) : SimpleGraph (StarVert m) :=
  completeBipartiteGraph (Fin 1) (Fin m)

/-- The Cartesian product $K_{1,m} \mathbin{\square} K_{1,n}$ of two stars. -/
abbrev starProdGraph (m n : ℕ) : SimpleGraph (StarProdVert m n) :=
  starGraph m □ starGraph n

/-- Central-central vertex $(a, b)$ of $K_{1,m} \mathbin{\square} K_{1,n}$. -/
abbrev pCC {m n : ℕ} : StarProdVert m n := (.inl 0, .inl 0)

/-- Leaf-central vertex $(i, b)$ of $K_{1,m} \mathbin{\square} K_{1,n}$. -/
abbrev pLC {m n : ℕ} (i : Fin m) : StarProdVert m n := (.inr i, .inl 0)

/-- Central-leaf vertex $(a, j)$ of $K_{1,m} \mathbin{\square} K_{1,n}$. -/
abbrev pCL {m n : ℕ} (j : Fin n) : StarProdVert m n := (.inl 0, .inr j)

/-- Leaf-leaf vertex $(i, j)$ of $K_{1,m} \mathbin{\square} K_{1,n}$. -/
abbrev pLL {m n : ℕ} (i : Fin m) (j : Fin n) : StarProdVert m n := (.inr i, .inr j)

lemma StarVert_def (m : ℕ) : StarVert m = (Fin 1 ⊕ Fin m) := rfl

lemma starGraph_def (m : ℕ) : starGraph m = completeBipartiteGraph (Fin 1) (Fin m) := rfl

lemma starProdGraph_def (m n : ℕ) : starProdGraph m n = (starGraph m □ starGraph n) := rfl

lemma starVert_card (m : ℕ) : Fintype.card (StarVert m) = m + 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

lemma pCC_def {m n : ℕ} : (pCC : StarProdVert m n) = (.inl 0, .inl 0) := rfl

lemma pLC_def {m n : ℕ} (i : Fin m) : (pLC i : StarProdVert m n) = (.inr i, .inl 0) := rfl

lemma pCL_def {m n : ℕ} (j : Fin n) : (pCL j : StarProdVert m n) = (.inl 0, .inr j) := rfl

lemma pLL_def {m n : ℕ} (i : Fin m) (j : Fin n) :
    (pLL i j : StarProdVert m n) = (.inr i, .inr j) := rfl

lemma pLC_inj_iff {m n : ℕ} {i₁ i₂ : Fin m} :
    (pLC i₁ : StarProdVert m n) = pLC i₂ ↔ i₁ = i₂ := by simp

lemma pCL_inj_iff {m n : ℕ} {j₁ j₂ : Fin n} :
    (pCL j₁ : StarProdVert m n) = pCL j₂ ↔ j₁ = j₂ := by simp

lemma pLL_inj_iff {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} :
    (pLL i₁ j₁ : StarProdVert m n) = pLL i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by simp

lemma pCC_ne_pLC {m n : ℕ} (i : Fin m) : (pCC : StarProdVert m n) ≠ pLC i := by simp

lemma pCC_ne_pCL {m n : ℕ} (j : Fin n) : (pCC : StarProdVert m n) ≠ pCL j := by simp

lemma pCC_ne_pLL {m n : ℕ} (i : Fin m) (j : Fin n) :
    (pCC : StarProdVert m n) ≠ pLL i j := by simp

lemma pLC_ne_pCL {m n : ℕ} (i : Fin m) (j : Fin n) :
    (pLC i : StarProdVert m n) ≠ pCL j := by simp

lemma pLC_ne_pLL {m n : ℕ} (i₁ i₂ : Fin m) (j : Fin n) :
    (pLC i₁ : StarProdVert m n) ≠ pLL i₂ j := by simp

lemma pCL_ne_pLL {m n : ℕ} (j₁ j₂ : Fin n) (i : Fin m) :
    (pCL j₁ : StarProdVert m n) ≠ pLL i j₂ := by simp

lemma starProdGraph_adj_pCC_pLC {m n : ℕ} (i : Fin m) :
    (starProdGraph m n).Adj pCC (pLC i) := Or.inl ⟨by simp, rfl⟩

lemma starProdGraph_adj_pCC_pCL {m n : ℕ} (j : Fin n) :
    (starProdGraph m n).Adj pCC (pCL j) := Or.inr ⟨by simp, rfl⟩

lemma starProdGraph_adj_pLC_pLL {m n : ℕ} (i : Fin m) (j : Fin n) :
    (starProdGraph m n).Adj (pLC i) (pLL i j) := Or.inr ⟨by simp, rfl⟩

lemma starProdGraph_adj_pCL_pLL {m n : ℕ} (i : Fin m) (j : Fin n) :
    (starProdGraph m n).Adj (pCL j) (pLL i j) := Or.inl ⟨by simp, rfl⟩

lemma starVert_cases {m : ℕ} (x : StarVert m) :
    x = .inl 0 ∨ ∃ i : Fin m, x = .inr i := by
  rcases x with a | i
  · fin_cases a; exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩

lemma starProdVert_cases {m n : ℕ} (v : StarProdVert m n) :
    v = pCC ∨ (∃ i, v = pLC i) ∨ (∃ j, v = pCL j) ∨ (∃ i j, v = pLL i j) := by
  rcases v with ⟨x, y⟩
  rcases starVert_cases x with rfl | ⟨i, rfl⟩ <;> rcases starVert_cases y with rfl | ⟨j, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))

lemma closedNeighborSet_pLL {m n : ℕ} (i : Fin m) (j : Fin n) :
    (starProdGraph m n).closedNeighborSet (pLL i j) = {pLL i j, pCL j, pLC i} := by
  ext ⟨x, y⟩
  rcases starVert_cases x with rfl | ⟨i', rfl⟩ <;> rcases starVert_cases y with rfl | ⟨j', rfl⟩ <;>
    simp [starProdGraph, starGraph, boxProd_adj, eq_comm]

lemma closedNeighborSet_pLC {m n : ℕ} (i : Fin m) :
    (starProdGraph m n).closedNeighborSet (pLC i) =
      insert (pLC i) (insert pCC (Set.range (pLL i))) := by
  ext ⟨x, y⟩
  rcases starVert_cases x with rfl | ⟨i', rfl⟩ <;> rcases starVert_cases y with rfl | ⟨j', rfl⟩ <;>
    simp [starProdGraph, starGraph, boxProd_adj, eq_comm]

lemma closedNeighborSet_pCL {m n : ℕ} (j : Fin n) :
    (starProdGraph m n).closedNeighborSet (pCL j) =
      insert (pCL j) (insert pCC (Set.range (fun i : Fin m ↦ pLL i j))) := by
  ext ⟨x, y⟩
  rcases starVert_cases x with rfl | ⟨i', rfl⟩ <;> rcases starVert_cases y with rfl | ⟨j', rfl⟩ <;>
    simp [starProdGraph, starGraph, boxProd_adj, eq_comm]

lemma closedNeighborSet_pCC {m n : ℕ} :
    (starProdGraph m n).closedNeighborSet pCC =
      insert pCC (Set.range pLC ∪ Set.range pCL) := by
  ext ⟨x, y⟩
  rcases starVert_cases x with rfl | ⟨i', rfl⟩ <;> rcases starVert_cases y with rfl | ⟨j', rfl⟩ <;>
    simp [starProdGraph, starGraph]

lemma ncard_closedNeighborSet_pLL {m n : ℕ} (i : Fin m) (j : Fin n) :
    ((starProdGraph m n).closedNeighborSet (pLL i j)).ncard = 3 := by
  rw [closedNeighborSet_pLL, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

lemma ncard_closedNeighborSet_pLC {m n : ℕ} (i : Fin m) :
    ((starProdGraph m n).closedNeighborSet (pLC i)).ncard = n + 2 := by
  rw [closedNeighborSet_pLC, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp),
    Set.ncard_range_of_injective (fun a b h ↦ by simpa [pLL] using h), Nat.card_fin]

lemma ncard_closedNeighborSet_pCL {m n : ℕ} (j : Fin n) :
    ((starProdGraph m n).closedNeighborSet (pCL j)).ncard = m + 2 := by
  rw [closedNeighborSet_pCL, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp),
    Set.ncard_range_of_injective (fun a b h ↦ by simpa [pLL] using h), Nat.card_fin]

lemma ncard_closedNeighborSet_pCC {m n : ℕ} :
    ((starProdGraph m n).closedNeighborSet (pCC (m := m) (n := n))).ncard = m + n + 1 := by
  have hdisj : Disjoint (Set.range (pLC (m := m) (n := n))) (Set.range pCL) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; simp [pLC, pCL] at h
  rw [closedNeighborSet_pCC, Set.ncard_insert_of_notMem (by simp), Set.ncard_union_eq hdisj,
    Set.ncard_range_of_injective (fun a b h ↦ by simpa [pLC] using h),
    Set.ncard_range_of_injective (fun a b h ↦ by simpa [pCL] using h), Nat.card_fin, Nat.card_fin]

/-- Row-index projection on $K_{1,m} \mathbin{\square} K_{1,n}$ defaulting the center to `0`. -/
def starRowOf {m n : ℕ} (hm : 1 ≤ m) : StarProdVert m n → Fin m
  | (.inr i, _) => i
  | (.inl _, _) => ⟨0, hm⟩

/-- Column-index projection on $K_{1,m} \mathbin{\square} K_{1,n}$ defaulting the center to `0`. -/
def starColOf {m n : ℕ} (hn : 1 ≤ n) : StarProdVert m n → Fin n
  | (_, .inr j) => j
  | (_, .inl _) => ⟨0, hn⟩

lemma starProd_ne_row {m n : ℕ} (hm : 1 ≤ m) {v : StarProdVert m n} {i : Fin m}
    (h : i ≠ starRowOf hm v) (y : StarVert n) : v ≠ (.inr i, y) := by
  intro hv; apply h; subst hv; rfl

lemma starProd_ne_col {m n : ℕ} (hn : 1 ≤ n) {v : StarProdVert m n} {j : Fin n}
    (h : j ≠ starColOf hn v) (x : StarVert m) : v ≠ (x, .inr j) := by
  intro hv; apply h; subst hv; rfl

lemma not_mem_closedNeighborSet_pLL_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v : StarProdVert m n} {i : Fin m} {j : Fin n}
    (hi : i ≠ starRowOf hm v) (hj : j ≠ starColOf hn v) :
    v ∉ (starProdGraph m n).closedNeighborSet (pLL i j) := by
  rw [closedNeighborSet_pLL]
  rintro (rfl | rfl | rfl) <;> [exact hi rfl; exact hj rfl; exact hi rfl]

/-- Graph isomorphism of Cartesian products induced by factor isomorphisms. -/
def starBoxProdCongrIso {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    (G₁ □ G₂) ≃g (H₁ □ H₂) where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp [boxProd_adj, e₁.map_adj_iff, e₂.map_adj_iff]

/-- Graph isomorphism $K_{1,2} \simeq_g P_3$ sending `.inl 0 ↦ 1`, `.inr 0 ↦ 0`, and
`.inr 1 ↦ 2`. -/
def starTwoIsoPathThree : completeBipartiteGraph (Fin 1) (Fin 2) ≃g pathGraph 3 where
  toFun y := match y with
    | .inl _ => 1
    | .inr j => if j = 0 then 0 else 2
  invFun x := if x = 0 then .inr 0 else if x = 1 then .inl 0 else .inr 1
  left_inv := by
    rintro (a | b)
    · fin_cases a; rfl
    · fin_cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := fun {x y} ↦ by
    rcases x with a | b <;> rcases y with c | d
    · fin_cases a; fin_cases c; simp
    · fin_cases a; fin_cases d <;> simp [pathGraph_adj]
    · fin_cases b <;> fin_cases c <;> simp [pathGraph_adj]
    · fin_cases b <;> fin_cases d <;> simp [pathGraph_adj]

/-- Leaf-swapping automorphism on $K_{1,2} \mathbin{\square} K_{1,n}$. -/
def starTwoSwapRowIso (n : ℕ) : starProdGraph 2 n ≃g starProdGraph 2 n :=
  starBoxProdCongrIso
    { toFun := fun x ↦ match x with | .inl a => .inl a | .inr j => .inr (1 - j)
      invFun := fun x ↦ match x with | .inl a => .inl a | .inr j => .inr (1 - j)
      left_inv := by
        rintro (a | b)
        · rfl
        · fin_cases b <;> rfl
      right_inv := by
        rintro (a | b)
        · rfl
        · fin_cases b <;> rfl
      map_rel_iff' := by rintro (a | b) (c | d) <;> simp [starGraph] }
    Iso.refl

lemma starBoxProdCongrIso_apply {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (x : V₁ × V₂) :
    starBoxProdCongrIso e₁ e₂ x = (e₁ x.1, e₂ x.2) := rfl

lemma starTwoSwapRowIso_pCC (n : ℕ) : starTwoSwapRowIso n pCC = pCC := rfl

lemma starTwoSwapRowIso_pLC (n : ℕ) (i : Fin 2) :
    starTwoSwapRowIso n (pLC i) = pLC (1 - i) := rfl

lemma starTwoSwapRowIso_pCL (n : ℕ) (j : Fin n) :
    starTwoSwapRowIso n (pCL j) = pCL j := rfl

lemma starTwoSwapRowIso_pLL (n : ℕ) (i : Fin 2) (j : Fin n) :
    starTwoSwapRowIso n (pLL i j) = pLL (1 - i) j := rfl

/-- Double-threat lemma: if claiming `s` creates two distinct unplayed single-vertex threats `d₁`
and `d₂` for Staller, then Staller wins within `2` moves. -/
lemma stallerWinsIn_two_of_double_threat {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} (hXY : Disjoint X Y) (hndom : ¬ G.IsDominatingSet X)
    {s u₁ u₂ d₁ d₂ : V} (hs : s ∉ X ∪ Y) (hne : d₁ ≠ d₂)
    (hd₁ : d₁ ∉ X ∪ insert s Y) (hd₂ : d₂ ∉ X ∪ insert s Y)
    (hu₁ : G.closedNeighborSet u₁ ⊆ insert d₁ (insert s Y))
    (hu₂ : G.closedNeighborSet u₂ ⊆ insert d₂ (insert s Y)) :
    G.StallerWinsIn 2 X Y := by
  rw [stallerWinsIn_succ]
  refine Or.inr ⟨hndom, s, hs, Or.inr ⟨hndom, ⟨d₁, hd₁⟩, fun d hd ↦ ?_⟩⟩
  rw [stallerWinsIn_succ]
  by_cases hdf : d = d₁
  · subst hdf
    have hndom' : ¬ G.IsDominatingSet (insert d X) := fun hdom ↦ by
      have hdisj' : Disjoint (insert d X) (insert d₂ (insert s Y)) := by
        rw [Set.disjoint_insert_left]
        refine ⟨fun hm ↦ ?_, Set.disjoint_insert_right.mpr ⟨fun hx ↦ hd₂ (Or.inl hx),
          Set.disjoint_insert_right.mpr ⟨fun hsX ↦ hs (Or.inl hsX), hXY⟩⟩⟩
        rcases hm with rfl | hm' <;> [exact hne rfl; exact hd (Or.inr hm')]
      exact (hdom.not_isStallerWinningSet_of_disjoint hdisj') ⟨u₂, hu₂⟩
    have hd₂' : d₂ ∉ insert d X ∪ insert s Y := by
      rintro ((rfl | hx) | hy); exacts [hne.symm rfl, hd₂ (Or.inl hx), hd₂ (Or.inr hy)]
    exact Or.inr ⟨hndom', d₂, hd₂', Or.inl ⟨u₂, hu₂⟩⟩
  · have hndom' : ¬ G.IsDominatingSet (insert d X) := fun hdom ↦ by
      have hdisj' : Disjoint (insert d X) (insert d₁ (insert s Y)) := by
        rw [Set.disjoint_insert_left]
        refine ⟨fun hm ↦ ?_, Set.disjoint_insert_right.mpr ⟨fun hx ↦ hd₁ (Or.inl hx),
          Set.disjoint_insert_right.mpr ⟨fun hsX ↦ hs (Or.inl hsX), hXY⟩⟩⟩
        rcases hm with rfl | hm' <;> [exact hdf rfl; exact hd (Or.inr hm')]
      exact (hdom.not_isStallerWinningSet_of_disjoint hdisj') ⟨u₁, hu₁⟩
    have hd₁' : d₁ ∉ insert d X ∪ insert s Y := by
      rintro ((rfl | hx) | hy); exacts [hdf rfl, hd₁ (Or.inl hx), hd₁ (Or.inr hy)]
    exact Or.inr ⟨hndom', d₁, hd₁', Or.inl ⟨u₁, hu₁⟩⟩

/-- Single-threat forcing step: if claiming `s` leaves only `f` unplayed in $N_G[u]$, then
Dominator is forced to reply `f` (or lose on the very next turn). -/
lemma stallerWinsIn_succ_of_threat {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) {X Y : Set V} (hXY : Disjoint X Y) (hndom : ¬ G.IsDominatingSet X)
    {s u f : V} (hs : s ∉ X ∪ Y) (hf : f ∉ X ∪ insert s Y)
    (hu : G.closedNeighborSet u ⊆ insert f (insert s Y))
    (hcont : G.StallerWinsIn k (insert f X) (insert s Y)) :
    G.StallerWinsIn (k + 1) X Y := by
  rw [stallerWinsIn_succ]
  refine Or.inr ⟨hndom, s, hs, Or.inr ⟨hndom, ⟨f, hf⟩, fun d hd ↦ ?_⟩⟩
  by_cases hdf : d = f
  · exact hdf ▸ hcont
  · refine StallerWinsIn.mono_steps hk ?_
    rw [stallerWinsIn_succ]
    have hndom' : ¬ G.IsDominatingSet (insert d X) := fun hdom ↦ by
      have hdisj' : Disjoint (insert d X) (insert f (insert s Y)) := by
        rw [Set.disjoint_insert_left]
        refine ⟨fun hm ↦ ?_, Set.disjoint_insert_right.mpr ⟨fun hx ↦ hf (Or.inl hx),
          Set.disjoint_insert_right.mpr ⟨fun hsX ↦ hs (Or.inl hsX), hXY⟩⟩⟩
        rcases hm with rfl | hm' <;> [exact hdf rfl; exact hd (Or.inr hm')]
      exact (hdom.not_isStallerWinningSet_of_disjoint hdisj') ⟨u, hu⟩
    have hf' : f ∉ insert d X ∪ insert s Y := by
      rintro ((rfl | hx) | hy); exacts [hdf rfl, hf (Or.inl hx), hf (Or.inr hy)]
    exact Or.inr ⟨hndom', f, hf', Or.inl ⟨u, hu⟩⟩

/-- Iterated forcing chain indexed by a `Finset`: Staller claims `sF i` for each `i ∈ J` (forcing
Dominator to claim `fF i`) and finishes in `1` move by claiming `finS` to complete $N_G[center]$. -/
lemma stallerWinsIn_of_forcing_chain {V ι : Type*} {G : SimpleGraph V}
    (sF fF uF : ι → V) (finS center : V)
    (hf_inj : Function.Injective fF) (hsf_ne : ∀ i j, sF i ≠ fF j) (hfin_f : ∀ i, finS ≠ fF i)
    (hu_sub : ∀ i, G.closedNeighborSet (uF i) ⊆ {sF i, fF i} ∪ (G.closedNeighborSet center \
      (Set.range sF ∪ {finS})))
    (hcenter_sub : G.closedNeighborSet center ⊆ insert finS (Set.range sF) ∪
      (G.closedNeighborSet center \ (Set.range sF ∪ {finS}))) :
    ∀ (J : Finset ι) {X Y : Set V}, Disjoint X Y → finS ∉ X →
      (G.closedNeighborSet center \ (Set.range sF ∪ {finS})) ⊆ Y →
      (∀ i, i ∉ J → sF i ∈ Y) →
      (∀ i ∈ J, sF i ∉ X ∧ fF i ∉ X ∪ Y) →
      G.StallerWinsIn (J.card + 1) X Y := by
  classical
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro X Y hXY hfinX hbaseY hallY _
    have hwin_fin : G.IsStallerWinningSet (insert finS Y) := by
      refine ⟨center, fun v hv ↦ ?_⟩
      rcases hcenter_sub hv with (rfl | ⟨i, rfl⟩) | hrem
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hallY i (Finset.notMem_empty i))
      · exact Set.mem_insert_of_mem _ (hbaseY hrem)
    by_cases hfinY : finS ∈ Y
    · rw [Set.insert_eq_of_mem hfinY] at hwin_fin
      exact StallerWinsIn.of_isStallerWinningSet hwin_fin _
    · rw [stallerWinsIn_succ]
      have hndom : ¬ G.IsDominatingSet X := fun hdom ↦
        (hdom.not_isStallerWinningSet_of_disjoint (Set.disjoint_insert_right.mpr ⟨hfinX, hXY⟩))
          hwin_fin
      exact Or.inr ⟨hndom, finS, fun hm ↦ hm.elim hfinX hfinY, Or.inl hwin_fin⟩
  | insert i₀ J hi₀ ih =>
    intro X Y hXY hfinX hbaseY hallY hJ
    rw [Finset.card_insert_of_notMem hi₀]
    obtain ⟨hsX₀, hfXY₀⟩ := hJ i₀ (Finset.mem_insert_self i₀ J)
    by_cases hsY₀ : sF i₀ ∈ Y
    · refine StallerWinsIn.mono_steps (Nat.le_succ _) (ih hXY hfinX hbaseY ?_ ?_)
      · intro i hi
        by_cases hii₀ : i = i₀
        · exact hii₀ ▸ hsY₀
        · exact hallY i fun hm ↦ hi ((Finset.mem_insert.mp hm).resolve_left hii₀)
      · exact fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi)
    · have hs_un : sF i₀ ∉ X ∪ Y := fun hm ↦ hm.elim hsX₀ hsY₀
      have hf_un : fF i₀ ∉ X ∪ insert (sF i₀) Y := by
        rintro (hx | h | hy); exacts [hfXY₀ (Or.inl hx), (hsf_ne i₀ i₀).symm h, hfXY₀ (Or.inr hy)]
      have hu₀ : G.closedNeighborSet (uF i₀) ⊆ insert (fF i₀) (insert (sF i₀) Y) := by
        intro v hv
        rcases hu_sub i₀ hv with (rfl | rfl) | hrem
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hbaseY hrem))
      have hndom : ¬ G.IsDominatingSet X := fun hdom ↦
        (hdom.not_isStallerWinningSet_of_disjoint
          (Set.disjoint_insert_right.mpr ⟨fun hx ↦ hfXY₀ (Or.inl hx),
            Set.disjoint_insert_right.mpr ⟨hsX₀, hXY⟩⟩)) ⟨uF i₀, hu₀⟩
      refine stallerWinsIn_succ_of_threat (by omega) hXY hndom hs_un hf_un hu₀ ?_
      have hXY' : Disjoint (insert (fF i₀) X) (insert (sF i₀) Y) :=
        Set.disjoint_insert_left.mpr ⟨fun hm ↦ hf_un (Or.inr hm),
          Set.disjoint_insert_right.mpr ⟨hsX₀, hXY⟩⟩
      refine ih hXY' (fun hm ↦ hm.elim (hfin_f i₀) hfinX)
        (hbaseY.trans (Set.subset_insert _ _)) ?_ ?_
      · intro i hi
        by_cases hii₀ : i = i₀
        · exact hii₀ ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _
            (hallY i fun hm ↦ hi ((Finset.mem_insert.mp hm).resolve_left hii₀))
      · intro i hi
        obtain ⟨hsXi, hfXYi⟩ := hJ i (Finset.mem_insert_of_mem hi)
        have hne_i : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
        refine ⟨fun hm ↦ hm.elim (hsf_ne i i₀) hsXi, ?_⟩
        rintro ((h | hx) | h | hy)
        exacts [hne_i (hf_inj h), hfXYi (Or.inl hx), hsf_ne i₀ i h.symm, hfXYi (Or.inr hy)]

/-- Pair-guard lower-bound lemma: if every closed neighborhood in `G` is either already hit by `X`,
strictly larger than `Y.ncard + k`, or contains a disjoint pair `{a i, b i}` guarded by Dominator,
then Staller cannot win within `k` moves from `(X, Y)`. -/
lemma not_stallerWinsIn_of_pairGuard {V ι : Type*} [Finite V] {G : SimpleGraph V}
    (a b : ι → V) (hab : ∀ i, a i ≠ b i)
    (hdisj_pairs : ∀ ⦃i j⦄, i ≠ j → Disjoint ({a i, b i} : Set V) {a j, b j}) :
    ∀ (k : ℕ) {X Y : Set V},
      Disjoint X Y →
      (∀ i : ι, (a i ∈ X ∨ b i ∈ X) ∨ (a i ∉ Y ∧ b i ∉ Y)) →
      (∀ z : V, (∃ x ∈ X, x ∈ G.closedNeighborSet z) ∨
        Y.ncard + k < (G.closedNeighborSet z).ncard ∨
        (∃ i : ι, ({a i, b i} : Set V) ⊆ G.closedNeighborSet z)) →
      ¬ G.StallerWinsIn k X Y := by
  have hnwin_aux : ∀ {X Y' : Set V}, Disjoint X Y' →
      (∀ i : ι, (a i ∈ X ∨ b i ∈ X) ∨ ¬ (({a i, b i} : Set V) ⊆ Y')) →
      (∀ z : V, (∃ x ∈ X, x ∈ G.closedNeighborSet z) ∨
        Y'.ncard < (G.closedNeighborSet z).ncard ∨
        (∃ i : ι, ({a i, b i} : Set V) ⊆ G.closedNeighborSet z)) →
      ¬ G.IsStallerWinningSet Y' := by
    rintro X Y' hXY' hpair hnb ⟨z, hz⟩
    rcases hnb z with ⟨x, hxX, hxz⟩ | hlt | ⟨i, hsub⟩
    · exact hXY'.le_bot ⟨hxX, hz hxz⟩
    · have := Set.ncard_le_ncard hz (Set.toFinite Y'); omega
    · rcases hpair i with (haX | hbX) | hnot
      · exact hXY'.le_bot ⟨haX, hz (hsub (by simp))⟩
      · exact hXY'.le_bot ⟨hbX, hz (hsub (by simp))⟩
      · exact hnot (hsub.trans hz)
  intro k
  induction k with
  | zero =>
    intro X Y hXY hguard hnb; rw [stallerWinsIn_zero]
    exact hnwin_aux hXY (fun i ↦ (hguard i).imp_right fun ⟨ha, _⟩ hsub ↦ ha (hsub (by simp)))
      fun z ↦ by simpa using hnb z
  | succ k' ih =>
    intro X Y hXY hguard hnb hwin; classical
    have hnY : ¬ G.IsStallerWinningSet Y :=
      hnwin_aux hXY (fun i ↦ (hguard i).imp_right fun ⟨ha, _⟩ hsub ↦ ha (hsub (by simp)))
        fun z ↦ (hnb z).imp_right fun h ↦ h.imp_left fun hlt ↦ by omega
    rw [stallerWinsIn_succ] at hwin
    rcases hwin with hY | ⟨_, s, hs, hturn⟩
    · exact hnY hY
    · have hXY_s : Disjoint X (insert s Y) :=
        Set.disjoint_insert_right.mpr ⟨fun hsX ↦ hs (Or.inl hsX), hXY⟩
      have hcard_s : (insert s Y).ncard = Y.ncard + 1 :=
        Set.ncard_insert_of_notMem fun hsY ↦ hs (Or.inr hsY)
      have hnYs : ¬ G.IsStallerWinningSet (insert s Y) := by
        refine hnwin_aux hXY_s (fun i ↦ (hguard i).imp_right fun ⟨ha, hb⟩ hsub ↦ ?_)
          fun z ↦ (hnb z).imp_right fun h ↦ h.imp_left fun hlt ↦ by omega
        exact hab i (((hsub (by simp)).resolve_right ha).trans
          ((hsub (by simp)).resolve_right hb).symm)
      rcases hturn with hYs | ⟨_, ⟨d₀, hd₀⟩, hall⟩
      · exact hnYs hYs
      · by_cases hex : ∃ i₀ : ι, ¬ (a i₀ ∈ X ∨ b i₀ ∈ X) ∧ (s = a i₀ ∨ s = b i₀)
        · obtain ⟨i₀, hnotX, hs_ab⟩ := hex
          obtain ⟨haY₀, hbY₀⟩ := (hguard i₀).resolve_left hnotX
          let d : V := if s = a i₀ then b i₀ else a i₀
          have hd_un : d ∉ X ∪ insert s Y := by
            by_cases hsa : s = a i₀
            · simp only [d, hsa, ↓reduceIte]; rintro (hx | hba | hy)
              exacts [hnotX (Or.inr hx), hab i₀ hba.symm, hbY₀ hy]
            · simp only [d, hsa, ↓reduceIte]; rintro (hx | hab' | hy)
              exacts [hnotX (Or.inl hx), hab i₀ (hab'.trans (hs_ab.resolve_left hsa)), haY₀ hy]
          have hXY' : Disjoint (insert d X) (insert s Y) :=
            Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd_un (Or.inr hm), hXY_s⟩
          refine ih hXY' (fun i ↦ ?_) (fun z ↦ ?_) (hall d hd_un)
          · by_cases hi : i = i₀
            · subst hi; left; by_cases hsa : s = a i <;> simp [d, hsa]
            · rcases hguard i with hX | ⟨haY, hbY⟩
              · exact Or.inl (hX.imp (Set.mem_insert_of_mem d) (Set.mem_insert_of_mem d))
              · right
                have hdisj := hdisj_pairs hi
                have hsa : a i ≠ s := fun h ↦ Set.disjoint_left.mp hdisj
                  (by simp : a i ∈ ({a i, b i} : Set V))
                  (by rw [h]; rcases hs_ab with rfl | rfl <;> simp)
                have hsb : b i ≠ s := fun h ↦ Set.disjoint_left.mp hdisj
                  (by simp : b i ∈ ({a i, b i} : Set V))
                  (by rw [h]; rcases hs_ab with rfl | rfl <;> simp)
                exact ⟨fun hm ↦ hm.elim hsa haY, fun hm ↦ hm.elim hsb hbY⟩
          · rcases hnb z with ⟨x, hxX, hxz⟩ | hlt | hpair
            · exact Or.inl ⟨x, Set.mem_insert_of_mem d hxX, hxz⟩
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr hpair)
        · push Not at hex
          have hXY' : Disjoint (insert d₀ X) (insert s Y) :=
            Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd₀ (Or.inr hm), hXY_s⟩
          refine ih hXY' (fun i ↦ ?_) (fun z ↦ ?_) (hall d₀ hd₀)
          · by_cases hX : a i ∈ X ∨ b i ∈ X
            · exact Or.inl (hX.imp (Set.mem_insert_of_mem d₀) (Set.mem_insert_of_mem d₀))
            · obtain ⟨haY, hbY⟩ := (hguard i).resolve_left hX
              obtain ⟨hsa, hsb⟩ := hex i (not_or.mp hX)
              exact Or.inr ⟨fun hm ↦ hm.elim hsa.symm haY, fun hm ↦ hm.elim hsb.symm hbY⟩
          · rcases hnb z with ⟨x, hxX, hxz⟩ | hlt | hpair
            · exact Or.inl ⟨x, Set.mem_insert_of_mem d₀ hxX, hxz⟩
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr hpair)

/-- Static extraction: if Dominator wins in `k` moves from disjoint `(X, Y)`, some dominating set
`D ⊇ X` disjoint from `Y` has cardinality at most `X.ncard + k`. -/
lemma exists_isDominatingSet_disjoint_of_dominatorWinsIn {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    ∀ {k : ℕ} {X Y : Set V}, Disjoint X Y → G.DominatorWinsIn k X Y →
      ∃ D : Set V, X ⊆ D ∧ Disjoint D Y ∧ G.IsDominatingSet D ∧ D.ncard ≤ X.ncard + k
  | 0, X, Y, hXY, h => ⟨X, Set.Subset.rfl, hXY, h, by omega⟩
  | k + 1, X, Y, hXY, Or.inl h => ⟨X, Set.Subset.rfl, hXY, h, by omega⟩
  | k + 1, X, Y, hXY, Or.inr ⟨_, d, hd, hnext⟩ => by
    have hcard_d : (insert d X).ncard = X.ncard + 1 :=
      Set.ncard_insert_of_notMem fun hdX ↦ hd (Or.inl hdX)
    have hXY_d : Disjoint (insert d X) Y :=
      Set.disjoint_insert_left.mpr ⟨fun hdY ↦ hd (Or.inr hdY), hXY⟩
    rcases hnext with hdom | ⟨_, ⟨s₀, hs₀⟩, hall⟩
    · exact ⟨insert d X, Set.subset_insert d X, hXY_d, hdom, by omega⟩
    · have hXY_ds : Disjoint (insert d X) (insert s₀ Y) :=
        Set.disjoint_insert_right.mpr ⟨fun hsX ↦ hs₀ (Or.inl hsX), hXY_d⟩
      obtain ⟨D, hsub, hDY, hdom, hle⟩ :=
        exists_isDominatingSet_disjoint_of_dominatorWinsIn hXY_ds (hall s₀ hs₀)
      exact ⟨D, (Set.subset_insert d X).trans hsub,
        hDY.mono_right (Set.subset_insert s₀ Y), hdom, by omega⟩

/-! ### 3. S-Game Staller Domination Number on $K_{1,2} \mathbin{\square} K_{1,n}$ and
$P_3 \mathbin{\square} K_{1,n}$ ($n \ge 3$) -/

private lemma not_isDominatingSet_two_of_ne_pLC0 {n : ℕ} (hn : 3 ≤ n)
    {a b : StarProdVert 2 n} (ha0 : a ≠ pLC 0) (hb0 : b ≠ pLC 0) :
    ¬ (starProdGraph 2 n).IsDominatingSet (insert a {b}) := by
  let G := starProdGraph 2 n
  obtain ⟨j, hja, hjb⟩ := exists_ne_ne_fin hn (starColOf (by omega) a) (starColOf (by omega) b)
  have ha_nmem : a ∉ G.closedNeighborSet (pLL 0 j) := by
    rw [closedNeighborSet_pLL]; rintro (rfl | rfl | rfl)
    exacts [hja rfl, hja rfl, ha0 rfl]
  have hb_nmem : b ∉ G.closedNeighborSet (pLL 0 j) := by
    rw [closedNeighborSet_pLL]; rintro (rfl | rfl | rfl)
    exacts [hjb rfl, hjb rfl, hb0 rfl]
  intro hdom
  obtain ⟨w, hw, hadj⟩ := hdom (pLL 0 j) (by
    rintro (rfl | h)
    · exact ha_nmem (G.self_mem_closedNeighborSet _)
    · exact hb_nmem ((Set.mem_singleton_iff.mp h) ▸ G.self_mem_closedNeighborSet _))
  have hmem : w ∈ G.closedNeighborSet (pLL 0 j) := (G.mem_closedNeighborSet _ _).mpr (Or.inr hadj)
  rcases hw with rfl | h
  · exact ha_nmem hmem
  · exact hb_nmem ((Set.mem_singleton_iff.mp h) ▸ hmem)

/-- On $K_{1,2} \mathbin{\square} K_{1,n}$ ($n \ge 3$), Staller wins the S-game in `n + 2` moves. -/
lemma stallerWinsIn_starProd_two {n : ℕ} (hn : 3 ≤ n) :
    (starProdGraph 2 n).StallerWinsIn (n + 2) ∅ ∅ := by
  let G := starProdGraph 2 n
  have hndom0 : ¬ G.IsDominatingSet ∅ := by
    rw [G.isDominatingSet_empty_iff]; exact not_isEmpty_of_nonempty _
  rw [stallerWinsIn_succ]
  refine Or.inr ⟨hndom0, pLC 0, by simp, Or.inr ⟨hndom0, ⟨pCC, by simp⟩, fun d₁ hd₁ ↦ ?_⟩⟩
  have hd₁_ne0 : d₁ ≠ pLC 0 := fun h ↦ hd₁ (Or.inr (by simp [h]))
  by_cases hd₁_1 : d₁ = pLC 1
  · subst hd₁_1
    have hfc := stallerWinsIn_of_forcing_chain (G := G)
      (sF := fun j : Fin n ↦ pLL 0 j) (fF := fun j : Fin n ↦ pCL j)
      (uF := fun j : Fin n ↦ pLL 0 j) (finS := pCC) (center := pLC 0)
      (fun a b h ↦ by simpa [pCL] using h) (fun _ _ h ↦ by simp [pLL, pCL] at h)
      (fun _ h ↦ by simp [pCC, pCL] at h)
      (fun j v hv ↦ by
        rw [closedNeighborSet_pLL] at hv
        rcases hv with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨by rw [closedNeighborSet_pLC]; simp,
            by rintro (⟨k, h⟩ | h) <;> simp [pLL, pLC, pCC] at h⟩)
      (fun v hv ↦ by
        rw [closedNeighborSet_pLC] at hv
        rcases hv with rfl | rfl | ⟨j, rfl⟩
        · exact Or.inr ⟨by rw [closedNeighborSet_pLC]; simp,
            by rintro (⟨k, h⟩ | h) <;> simp [pLL, pLC, pCC] at h⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨j, rfl⟩))
      (Finset.univ : Finset (Fin n))
      (X := insert (pLC 1) ∅) (Y := insert (pLC 0) ∅)
      (by simp) (by simp)
      (fun v hv ↦ by
        rw [closedNeighborSet_pLC] at hv
        rcases hv.1 with rfl | rfl | ⟨j, rfl⟩
        · simp
        · exact absurd (Or.inr rfl) hv.2
        · exact absurd (Or.inl ⟨j, rfl⟩) hv.2)
      (fun j hj ↦ absurd (Finset.mem_univ j) hj)
      (fun j _ ↦ ⟨by simp, by simp [pCL]⟩)
    simpa using hfc
  · have hsingX : (insert d₁ ∅ : Set (StarProdVert 2 n)) = {d₁} := by ext; simp
    have hsingY : (insert (pLC 0) ∅ : Set (StarProdVert 2 n)) = {pLC 0} := by ext; simp
    rw [hsingX, hsingY]
    have hndom1 : ¬ G.IsDominatingSet {d₁} := fun hdom ↦
      not_isDominatingSet_two_of_ne_pLC0 hn hd₁_ne0 hd₁_ne0
        (by simpa [Set.insert_eq_of_mem (Set.mem_singleton d₁)] using hdom)
    refine StallerWinsIn.mono_steps (by omega : 3 ≤ n + 1) ?_
    rw [stallerWinsIn_succ]
    refine Or.inr ⟨hndom1, pLC 1, by simp [Ne.symm hd₁_1],
      Or.inr ⟨hndom1, ⟨pCL (exists_ne_fin (by omega) (starColOf (by omega) d₁)).choose, by
        have hj := (exists_ne_fin (by omega) (starColOf (by omega) d₁)).choose_spec
        rintro (h | h | h)
        · exact starProd_ne_col (by omega) hj (.inl 0) (Set.mem_singleton_iff.mp h).symm
        · simp at h
        · simp at h⟩, fun d₂ hd₂ ↦ ?_⟩⟩
    have hd₂_ne0 : d₂ ≠ pLC 0 := fun h ↦ hd₂ (Or.inr (Set.mem_insert_of_mem _ (by simp [h])))
    have hndom2 : ¬ G.IsDominatingSet (insert d₂ {d₁}) :=
      not_isDominatingSet_two_of_ne_pLC0 hn hd₂_ne0 hd₁_ne0
    have hXY2 : Disjoint (insert d₂ {d₁}) (insert (pLC 1) {pLC 0}) :=
      Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd₂ (Or.inr hm),
        Set.disjoint_singleton_left.mpr fun hm ↦ hm.elim hd₁_1 hd₁_ne0⟩
    obtain ⟨jStar, hjS1, hjS2⟩ :=
      exists_ne_ne_fin hn (starColOf (by omega) d₁) (starColOf (by omega) d₂)
    have hd1_no := starProd_ne_col (by omega) (m := 2) hjS1
    have hd2_no := starProd_ne_col (by omega) (m := 2) hjS2
    refine stallerWinsIn_two_of_double_threat hXY2 hndom2 (s := pCL jStar)
      (u₁ := pLL 0 jStar) (u₂ := pLL 1 jStar) (d₁ := pLL 0 jStar) (d₂ := pLL 1 jStar)
      ?_ (by simp) ?_ ?_ ?_ ?_
    · rintro ((rfl | h) | h | h)
      exacts [hd2_no _ rfl, hd1_no _ (Set.mem_singleton_iff.mp h).symm,
        by simp at h, by simp at h]
    · rintro ((rfl | h) | h | h | h)
      exacts [hd2_no _ rfl, hd1_no _ (Set.mem_singleton_iff.mp h).symm,
        by simp at h, by simp at h, by simp at h]
    · rintro ((rfl | h) | h | h | h)
      exacts [hd2_no _ rfl, hd1_no _ (Set.mem_singleton_iff.mp h).symm,
        by simp at h, by simp at h, by simp at h]
    · intro v hv; rw [closedNeighborSet_pLL] at hv
      rcases hv with rfl | rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    · intro v hv; rw [closedNeighborSet_pLL] at hv
      rcases hv with rfl | rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

private lemma not_isStallerWinningSet_starProd_two_of_le {n : ℕ} (hn : 1 ≤ n)
    {Y : Set (StarProdVert 2 n)} (hcard : Y.ncard ≤ 2) :
    ¬ (starProdGraph 2 n).IsStallerWinningSet Y := by
  rintro ⟨z, hz⟩
  have hle := Set.ncard_le_ncard hz (Set.toFinite Y)
  rcases starProdVert_cases z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
  · rw [ncard_closedNeighborSet_pCC] at hle; omega
  · rw [ncard_closedNeighborSet_pLC] at hle; omega
  · rw [ncard_closedNeighborSet_pCL] at hle; omega
  · rw [ncard_closedNeighborSet_pLL] at hle; omega

private lemma not_stallerWinsIn_starProd_two_row0_guard {n : ℕ}
    {s₁ : StarProdVert 2 n} (hs₁_ne : s₁ ≠ pLC 0) (hs₁ : ∀ j : Fin n, s₁ ≠ pCL j ∧ s₁ ≠ pLL 1 j) :
    ¬ (starProdGraph 2 n).StallerWinsIn n {pLC 0} {s₁} := by
  let G := starProdGraph 2 n
  have hdisj_pairs : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≠ j₂ →
      Disjoint ({pCL j₁, pLL 1 j₁} : Set (StarProdVert 2 n)) {pCL j₂, pLL 1 j₂} := by
    intro j₁ j₂ hjj; rw [Set.disjoint_left]
    rintro _ (rfl | rfl) (h | h) <;> simp [hjj] at h
  refine not_stallerWinsIn_of_pairGuard (G := G)
    (fun j : Fin n ↦ pCL j) (fun j : Fin n ↦ pLL 1 j) (fun _ ↦ by simp) hdisj_pairs n
    (Set.disjoint_singleton_left.mpr fun h ↦ hs₁_ne (Set.mem_singleton_iff.mp h).symm)
    (fun j ↦ Or.inr ⟨fun h ↦ (hs₁ j).1 (Set.mem_singleton_iff.mp h).symm,
      fun h ↦ (hs₁ j).2 (Set.mem_singleton_iff.mp h).symm⟩)
    (fun z ↦ ?_)
  rcases starProdVert_cases z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
  · exact Or.inl ⟨pLC 0, rfl, by rw [closedNeighborSet_pCC]; simp⟩
  · fin_cases i
    · exact Or.inl ⟨pLC 0, rfl, G.self_mem_closedNeighborSet _⟩
    · right; left; rw [Set.ncard_singleton, ncard_closedNeighborSet_pLC]; omega
  · exact Or.inr (Or.inr ⟨j, by rintro _ (rfl | rfl) <;> simp [G, closedNeighborSet_pCL]⟩)
  · fin_cases i
    · exact Or.inl ⟨pLC 0, rfl, by rw [closedNeighborSet_pLL]; simp⟩
    · exact Or.inr (Or.inr ⟨j, by rintro _ (rfl | rfl) <;> simp [G, closedNeighborSet_pLL]⟩)

/-- On $K_{1,2} \mathbin{\square} K_{1,n}$ ($n \ge 3$), Staller cannot win the S-game in `n + 1`
moves. -/
lemma not_stallerWinsIn_starProd_two {n : ℕ} (hn : 3 ≤ n) :
    ¬ (starProdGraph 2 n).StallerWinsIn (n + 1) ∅ ∅ := by
  let G := starProdGraph 2 n
  have hn1 : 1 ≤ n := by omega
  have hrow0_open : ∀ s₁ : StarProdVert 2 n, s₁ ≠ pLC 0 →
      (∀ j : Fin n, s₁ ≠ pCL j ∧ s₁ ≠ pLL 1 j) →
      ¬ G.DominatorTurnStallerWinsIn n ∅ (insert s₁ ∅) := by
    intro s₁ hs₁_ne hs₁ hturn
    rw [dominatorTurnStallerWinsIn_iff] at hturn
    rcases hturn with hY | ⟨_, _, hall⟩
    · exact not_isStallerWinningSet_starProd_two_of_le hn1 (by simp) hY
    · have hw := hall (pLC 0) (by simp [hs₁_ne.symm])
      have hsingX : (insert (pLC 0) ∅ : Set (StarProdVert 2 n)) = {pLC 0} := by ext; simp
      have hsingY : (insert s₁ ∅ : Set (StarProdVert 2 n)) = {s₁} := by ext; simp
      rw [hsingX, hsingY] at hw
      exact not_stallerWinsIn_starProd_two_row0_guard hs₁_ne hs₁ hw
  intro hwin
  rw [stallerWinsIn_succ] at hwin
  rcases hwin with h0 | ⟨_, s₁, _, hturn₁⟩
  · exact G.not_isStallerWinningSet_empty h0
  · rcases starProdVert_cases s₁ with rfl | ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩ | ⟨i₀, j₀, rfl⟩
    · exact hrow0_open pCC (by simp) (fun _ ↦ ⟨by simp, by simp⟩) hturn₁
    · fin_cases i₀
      · have hiso := ((starTwoSwapRowIso n).dominatorTurnStallerWinsIn_image_iff n ∅
          (insert (pLC 0) ∅)).mpr hturn₁
        have himg : (starTwoSwapRowIso n '' (insert (pLC 0) ∅ : Set (StarProdVert 2 n))) =
            insert (pLC 1) ∅ := by ext; simp [starTwoSwapRowIso, starBoxProdCongrIso]
        rw [Set.image_empty, himg] at hiso
        exact hrow0_open (pLC 1) (by simp) (fun _ ↦ ⟨by simp, by simp⟩) hiso
      · exact hrow0_open (pLC 1) (by simp) (fun _ ↦ ⟨by simp, by simp⟩) hturn₁
    · rw [dominatorTurnStallerWinsIn_iff] at hturn₁
      rcases hturn₁ with h1 | ⟨_, _, hall₁⟩
      · exact not_isStallerWinningSet_starProd_two_of_le hn1 (by simp) h1
      · have hw1 := hall₁ (pLC 0) (by simp)
        have hsingX : (insert (pLC 0) ∅ : Set (StarProdVert 2 n)) = {pLC 0} := by ext; simp
        have hsingY : (insert (pCL j₀) ∅ : Set (StarProdVert 2 n)) = {pCL j₀} := by ext; simp
        rw [hsingX, hsingY] at hw1
        obtain ⟨k', hk'⟩ : ∃ k', n = k' + 1 := ⟨n - 1, by omega⟩
        have hw1' : G.StallerWinsIn (k' + 1) {pLC 0} {pCL j₀} := hk' ▸ hw1
        rw [stallerWinsIn_succ] at hw1'
        rcases hw1' with h1 | ⟨_, s₂, hs₂, hturn₂⟩
        · exact not_isStallerWinningSet_starProd_two_of_le hn1 (by simp) h1
        · have hs₂_ne0 : s₂ ≠ pLC 0 := fun h ↦ hs₂ (Or.inl (by simp [h]))
          have hs₂_ne_cl0 : s₂ ≠ pCL j₀ := fun h ↦ hs₂ (Or.inr (by simp [h]))
          have hcardY2 : (insert s₂ ({pCL j₀} : Set (StarProdVert 2 n))).ncard = 2 := by
            rw [Set.ncard_insert_of_notMem (by simp [hs₂_ne_cl0]), Set.ncard_singleton]
          rw [dominatorTurnStallerWinsIn_iff] at hturn₂
          rcases hturn₂ with h2 | ⟨_, _, hall₂⟩
          · exact not_isStallerWinningSet_starProd_two_of_le hn1 (by omega) h2
          · by_cases hs₂_1 : s₂ = pLC 1
            · subst hs₂_1
              have hw2 := hall₂ (pLL 1 j₀) (by simp)
              have hdisj_pairs : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≠ j₂ →
                  Disjoint ({pCL j₁, pLL 1 j₁} : Set (StarProdVert 2 n)) {pCL j₂, pLL 1 j₂} := by
                intro j₁ j₂ hjj; rw [Set.disjoint_left]
                rintro _ (rfl | rfl) (h | h) <;> simp [hjj] at h
              refine not_stallerWinsIn_of_pairGuard (G := G)
                (fun j ↦ pCL j) (fun j ↦ pLL 1 j) (fun _ ↦ by simp) hdisj_pairs k'
                (by
                  rw [Set.disjoint_insert_left]
                  exact ⟨by simp, by rw [Set.disjoint_singleton_left]; simp⟩)
                (fun j ↦ by
                  by_cases hjj : j = j₀
                  · subst hjj; exact Or.inl (Or.inr (Set.mem_insert _ _))
                  · exact Or.inr ⟨by simp [hjj], by simp⟩)
                (fun z ↦ ?_) hw2
              rcases starProdVert_cases z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
              · exact Or.inl ⟨pLC 0, by simp, by rw [closedNeighborSet_pCC]; simp⟩
              · fin_cases i
                · exact Or.inl ⟨pLC 0, by simp, G.self_mem_closedNeighborSet _⟩
                · right; left; rw [hcardY2, ncard_closedNeighborSet_pLC]; omega
              · exact Or.inr (Or.inr ⟨j, by
                  rintro _ (rfl | rfl) <;> simp [G, closedNeighborSet_pCL]⟩)
              · fin_cases i
                · exact Or.inl ⟨pLC 0, by simp, by rw [closedNeighborSet_pLL]; simp⟩
                · exact Or.inr (Or.inr ⟨j, by
                    rintro _ (rfl | rfl) <;> simp [G, closedNeighborSet_pLL]⟩)
            · have hw2 := hall₂ (pLC 1) (by simp [Ne.symm hs₂_1])
              have hXY2 : Disjoint (insert (pLC 1) ({pLC 0} : Set (StarProdVert 2 n)))
                  (insert s₂ {pCL j₀}) := by
                rw [Set.disjoint_insert_left]
                exact ⟨by simp [Ne.symm hs₂_1],
                  Set.disjoint_singleton_left.mpr
                    (fun hm ↦ hm.elim hs₂_ne0.symm (by simp))⟩
              by_cases hex_ll : ∃ i₁ j₁, s₂ = pLL i₁ j₁
              · obtain ⟨i₁, j₁, rfl⟩ := hex_ll
                let aF : Fin n → StarProdVert 2 n := fun j ↦ if j = j₁ then pCC else pLL 0 j
                let bF : Fin n → StarProdVert 2 n := fun j ↦
                  if j = j₁ then pLL (1 - i₁) j₁ else pLL 1 j
                have habF : ∀ j, aF j ≠ bF j := fun j ↦ by
                  dsimp only [aF, bF]; split_ifs <;> simp
                have hdisjF : ∀ ⦃jₐ j_b : Fin n⦄, jₐ ≠ j_b →
                    Disjoint ({aF jₐ, bF jₐ} : Set (StarProdVert 2 n)) {aF j_b, bF j_b} := by
                  intro jₐ j_b hne; rw [Set.disjoint_left]
                  dsimp only [aF, bF]
                  split_ifs with h1 h2 h2
                  · exact absurd (h1.trans h2.symm) hne
                  · rintro _ (rfl | rfl) (h | h) <;> simp [h1.symm ▸ hne] at h
                  · rintro _ (rfl | rfl) (h | h) <;> simp [h2 ▸ hne] at h
                  · rintro _ (rfl | rfl) (h | h) <;> simp [hne] at h
                refine not_stallerWinsIn_of_pairGuard (G := G) aF bF habF hdisjF k' hXY2
                  (fun j ↦ Or.inr ?_) (fun z ↦ ?_) hw2
                · dsimp only [aF, bF]; split_ifs with hj
                  · subst hj
                    refine ⟨by simp, ?_⟩
                    rintro (h | h)
                    · have hi := congrArg Prod.fst h; fin_cases i₁ <;> simp at hi
                    · simp at h
                  · exact ⟨by simp [hj], by simp [hj]⟩
                · rcases starProdVert_cases z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
                  · exact Or.inl ⟨pLC 0, by simp, by rw [closedNeighborSet_pCC]; simp⟩
                  · fin_cases i
                    · exact Or.inl ⟨pLC 0, by simp, G.self_mem_closedNeighborSet _⟩
                    · exact Or.inl ⟨pLC 1, by simp, G.self_mem_closedNeighborSet _⟩
                  · refine Or.inr (Or.inr ⟨j, ?_⟩)
                    dsimp only [aF, bF]; split_ifs with hj
                    · subst hj
                      rintro _ (rfl | rfl) <;> simp [G, closedNeighborSet_pCL]
                    · rintro _ (rfl | rfl) <;> simp [G, closedNeighborSet_pCL]
                  · fin_cases i
                    · exact Or.inl ⟨pLC 0, by simp, by rw [closedNeighborSet_pLL]; simp⟩
                    · exact Or.inl ⟨pLC 1, by simp, by rw [closedNeighborSet_pLL]; simp⟩
              · push Not at hex_ll
                have hdisj_ll : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≠ j₂ →
                    Disjoint ({pLL 0 j₁, pLL 1 j₁} : Set (StarProdVert 2 n))
                      {pLL 0 j₂, pLL 1 j₂} := by
                  intro j₁ j₂ hne; rw [Set.disjoint_left]
                  rintro _ (rfl | rfl) (h | h) <;> simp [hne] at h
                refine not_stallerWinsIn_of_pairGuard (G := G)
                  (fun j ↦ pLL 0 j) (fun j ↦ pLL 1 j) (fun _ ↦ by simp) hdisj_ll k' hXY2
                  (fun j ↦ Or.inr ⟨fun hm ↦ hm.elim (hex_ll 0 j).symm (by simp),
                    fun hm ↦ hm.elim (hex_ll 1 j).symm (by simp)⟩)
                  (fun z ↦ ?_) hw2
                rcases starProdVert_cases z with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
                · exact Or.inl ⟨pLC 0, by simp, by rw [closedNeighborSet_pCC]; simp⟩
                · fin_cases i
                  · exact Or.inl ⟨pLC 0, by simp, G.self_mem_closedNeighborSet _⟩
                  · exact Or.inl ⟨pLC 1, by simp, G.self_mem_closedNeighborSet _⟩
                · exact Or.inr (Or.inr ⟨j, by
                    rintro _ (rfl | rfl) <;> simp [G, closedNeighborSet_pCL]⟩)
                · fin_cases i
                  · exact Or.inl ⟨pLC 0, by simp, by rw [closedNeighborSet_pLL]; simp⟩
                  · exact Or.inl ⟨pLC 1, by simp, by rw [closedNeighborSet_pLL]; simp⟩
    · fin_cases i₀
      · exact hrow0_open (pLL 0 j₀) (by simp) (fun _ ↦ ⟨by simp, by simp⟩) hturn₁
      · have hiso := ((starTwoSwapRowIso n).dominatorTurnStallerWinsIn_image_iff n ∅
          (insert (pLL 1 j₀) ∅)).mpr hturn₁
        have himg : (starTwoSwapRowIso n '' (insert (pLL 1 j₀) ∅ : Set (StarProdVert 2 n))) =
            insert (pLL 0 j₀) ∅ := by ext; simp [starTwoSwapRowIso, starBoxProdCongrIso]
        rw [Set.image_empty, himg] at hiso
        exact hrow0_open (pLL 0 j₀) (by simp) (fun _ ↦ ⟨by simp, by simp⟩) hiso

/-- Exact S-game Staller Maker–Breaker domination number on $K_{1,2} \mathbin{\square} K_{1,n}$
for $n \ge 3$: $\gamma_{\mathrm{SMB}}'(K_{1,2} \mathbin{\square} K_{1,n}) = n + 2$. -/
theorem smbdSecondNumber_star_two_boxProd {n : ℕ} (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin 2) □
      completeBipartiteGraph (Fin 1) (Fin n)).smbdSecondNumber = n + 2 := by
  have hcast : ((n : ℕ∞) + 2) = ((n + 2 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast, SimpleGraph.smbdSecondNumber_eq_natCast_iff]
  refine ⟨stallerWinsIn_starProd_two hn, fun k hlt hwin ↦ ?_⟩
  exact not_stallerWinsIn_starProd_two hn (hwin.mono_steps (by omega))

/-- Exact S-game Staller Maker–Breaker domination number on $P_3 \mathbin{\square} K_{1,n}$
for $n \ge 3$: $\gamma_{\mathrm{SMB}}'(P_3 \mathbin{\square} K_{1,n}) = n + 2$. -/
theorem smbdSecondNumber_pathGraph_three_boxProd_star {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph 3 □ completeBipartiteGraph (Fin 1) (Fin n)).smbdSecondNumber = n + 2 := by
  rw [← (starBoxProdCongrIso starTwoIsoPathThree Iso.refl).smbdSecondNumber_eq]
  exact smbdSecondNumber_star_two_boxProd hn

end Papers.arxiv_2310_04103
