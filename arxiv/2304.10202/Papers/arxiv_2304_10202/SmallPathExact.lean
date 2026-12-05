module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Bounds on Maximum Weight Directed Cut", arXiv:2304.10202,
   https://arxiv.org/abs/2304.10202, DOI: https://doi.org/10.1137/23m1567394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10202.Defs

/-!
# Source-Peeling Contraction and Exact Values of $c_\nu$ for Small $\nu$ (`arXiv:2304.10202`)

This module formalizes the level-contraction (source-peeling) reduction on finite weighted acyclic
digraphs of bounded maximum directed path order $\nu$ together with the exact values of $c_\nu$ for
$2 \le \nu \le 8$ from Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, and Yacong Zhou,
*Bounds on Maximum Weight Directed Cut* (`arXiv:2304.10202`), under standard Lean axioms:

1. **Source-peeling contraction**: `isAcyclic_of_adj_lt`,
   `exists_strictOrder_contraction_of_isAcyclic`.
2. **Dicut-table lower bounds**: `mac_ge_of_cut_table`, `mac_ge_strictOrder_two`..`eight`.
3. **Extremal upper-bound digraphs**: `maxPathOrder_eq_of_strictOrder_and_hamiltonChain` and
   `(tightDigraphTwo, tightWeightTwo)` through `(tightDigraphEight, tightWeightEight)`.
4. **Exact values of $c_\nu$ ($2 \le \nu \le 8$)**: `cNu_two`..`cNu_eight`, `theorem_A_exact_cNu`.

## Main declarations

- `Papers.arxiv_2304_10202.exists_strictOrder_contraction_of_isAcyclic`
- `Papers.arxiv_2304_10202.mac_ge_of_cut_table`,
  `Papers.arxiv_2304_10202.maxPathOrder_eq_of_strictOrder_and_hamiltonChain`
- `Papers.arxiv_2304_10202.cNu_two`, `Papers.arxiv_2304_10202.cNu_three`,
  `Papers.arxiv_2304_10202.cNu_four`, `Papers.arxiv_2304_10202.cNu_five`,
  `Papers.arxiv_2304_10202.cNu_six`, `Papers.arxiv_2304_10202.cNu_seven`,
  `Papers.arxiv_2304_10202.cNu_eight`, `Papers.arxiv_2304_10202.theorem_A_exact_cNu`

## Source correspondence

- `main.tex` (`arXiv:2304.10202`):
  - Contraction reduction (lines 853–860, 1171–1180): `exists_strictOrder_contraction_of_isAcyclic`.
  - Appendix dicut tables (lines 1181–1280): `mac_ge_of_cut_table`, `mac_ge_strictOrder_*`.
  - Appendix Figure 2 (, lines 1303–1421): `tightDigraph*`, `*_spec`.
  - Appendix Theorem A (line 1167): `cNu_two`..`cNu_eight`, `theorem_A_exact_cNu`.

## Formalization Notes

None.
-/

public section

open Finset Relation

namespace Papers.arxiv_2304_10202

/-! ### Section 1: Source-Peeling / Level-Contraction Reduction -/

private lemma lt_of_transGen_adj_lt {ν : ℕ} {D : Digraph (Fin ν)}
    (hlt : ∀ i j : Fin ν, D.Adj i j → i < j) {i j : Fin ν} (ht : TransGen D.Adj i j) : i < j := by
  induction ht with
  | single hadj => exact hlt _ _ hadj
  | tail _ hadj ih => exact ih.trans (hlt _ _ hadj)

/-- Any digraph on `Fin ν` whose arcs strictly increase vertex indices is acyclic. -/
theorem isAcyclic_of_adj_lt {ν : ℕ} {D : Digraph (Fin ν)}
    (hlt : ∀ i j : Fin ν, D.Adj i j → i < j) : D.IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun i hi ↦ lt_irrefl i (lt_of_transGen_adj_lt hlt hi)

private def inPathSet {V : Type*} (D : Digraph V) (v : V) : Set ℕ :=
  {k : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.getLast? = some v ∧ P.length = k}

private noncomputable def inPathOrder {V : Type*} (D : Digraph V) (v : V) : ℕ :=
  sSup (inPathSet D v)

private lemma bddAbove_inPathOrder_set {V : Type*} [Finite V] (D : Digraph V) (v : V) :
    BddAbove (inPathSet D v) :=
  ⟨maxPathOrder D, fun _ ⟨_, hP, _, h⟩ ↦ h ▸ length_le_maxPathOrder hP⟩

private lemma one_le_inPathOrder {V : Type*} [Finite V] (D : Digraph V) (v : V) :
    1 ≤ inPathOrder D v :=
  le_csSup (bddAbove_inPathOrder_set D v) ⟨[v], Digraph.isDirectedPath_singleton D v, rfl, rfl⟩

private lemma inPathOrder_le_maxPathOrder {V : Type*} [Finite V] (D : Digraph V) (v : V) :
    inPathOrder D v ≤ maxPathOrder D :=
  csSup_le ⟨1, [v], Digraph.isDirectedPath_singleton D v, rfl, rfl⟩
    fun _ ⟨_, hP, _, h⟩ ↦ h ▸ length_le_maxPathOrder hP

private lemma exists_path_ending_at_length_inPathOrder {V : Type*} [Finite V] (D : Digraph V)
    (v : V) : ∃ P : List V, D.IsDirectedPath P ∧ P.getLast? = some v ∧ P.length = inPathOrder D v :=
  Nat.sSup_mem (s := inPathSet D v) ⟨1, [v], Digraph.isDirectedPath_singleton D v, rfl, rfl⟩
    (bddAbove_inPathOrder_set D v)

private lemma reflTransGen_of_mem_isChain_getLast {V : Type*} {D : Digraph V} {P : List V}
    (hchain : P.IsChain D.Adj) {u x : V} (hlast : P.getLast? = some u) (hx : x ∈ P) :
    ReflTransGen D.Adj x u := by
  induction P generalizing x with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hx
      exact hlast ▸ hx ▸ ReflTransGen.refl
    | cons b rest =>
      rw [List.isChain_cons_cons] at hchain
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx_tail
      · exact ReflTransGen.head hchain.1 (ih hchain.2 hlast List.mem_cons_self)
      · exact ih hchain.2 hlast hx_tail

private lemma inPathOrder_lt_of_adj {V : Type*} [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {u v : V} (hadj : D.Adj u v) :
    inPathOrder D u < inPathOrder D v := by
  obtain ⟨P, hP, hlast, hlen⟩ := exists_path_ending_at_length_inPathOrder D u
  have hv_not_mem : v ∉ P := fun hv ↦
    hacyc.not_transGen_self v
      (TransGen.tail' (reflTransGen_of_mem_isChain_getLast hP.isChain hlast hv) hadj)
  have hP' : D.IsDirectedPath (P ++ [v]) := by
    rw [Digraph.isDirectedPath_iff, List.nodup_append, List.isChain_append]
    refine ⟨by simp, ⟨hP.nodup, List.nodup_singleton v, fun a ha b hb hab ↦ ?_⟩,
      ⟨hP.isChain, List.isChain_singleton v, fun x hx y hy ↦ ?_⟩⟩
    · rw [List.mem_singleton] at hb; subst hb hab; exact hv_not_mem ha
    · rw [hlast, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hx ▸ hy ▸ hadj
  have hle : (P ++ [v]).length ≤ inPathOrder D v :=
    le_csSup (bddAbove_inPathOrder_set D v) ⟨P ++ [v], hP', by simp, rfl⟩
  simp only [List.length_append, List.length_singleton, hlen] at hle
  omega

private lemma sum_fiberwise_filter {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (S : Finset β) (f : α → ℝ) :
    ∑ b ∈ S, ∑ a ∈ univ.filter (fun a ↦ g a = b), f a =
      ∑ a ∈ univ.filter (fun a ↦ g a ∈ S), f a := by
  classical
  rw [← sum_biUnion]
  · exact sum_congr (by ext a; simp) fun _ _ ↦ rfl
  · intro b₁ _ b₂ _ hne
    exact disjoint_left.mpr fun a ha₁ ha₂ ↦
      hne ((mem_filter.mp ha₁).2.symm.trans (mem_filter.mp ha₂).2)

/-- Contracting vertices of a finite weighted acyclic digraph `(D, w)` of maximum directed path
order at most `ν` by their longest-incoming-path level yields a weighted digraph `(D', w')` on
`Fin ν` whose arcs strictly satisfy `i < j`, with nonnegative arc weights, equal total weight, and
`mac D' w' ≤ mac D w`. -/
theorem exists_strictOrder_contraction_of_isAcyclic {V : Type*} [Fintype V]
    {D : Digraph V} {w : V → V → ℝ} (hacyc : D.IsAcyclic) (hw : IsNonnegArcWeight D w)
    {ν : ℕ} (hpath : maxPathOrder D ≤ ν) :
    ∃ (D' : Digraph (Fin ν)) (w' : Fin ν → Fin ν → ℝ),
      (∀ i j : Fin ν, D'.Adj i j → i < j) ∧
      IsNonnegArcWeight D' w' ∧
      totalWeight D' w' = totalWeight D w ∧
      mac D' w' ≤ mac D w := by
  classical
  let lvl : V → Fin ν := fun v ↦
    ⟨inPathOrder D v - 1, by
      have := one_le_inPathOrder D v
      have := (inPathOrder_le_maxPathOrder D v).trans hpath
      omega⟩
  have hlvl_lt : ∀ ⦃u v : V⦄, D.Adj u v → lvl u < lvl v := fun u v hadj ↦ by
    change inPathOrder D u - 1 < inPathOrder D v - 1
    have := one_le_inPathOrder D u
    have := inPathOrder_lt_of_adj hacyc hadj
    omega
  let D' : Digraph (Fin ν) := ⟨fun i j ↦ i < j⟩
  let w' : Fin ν → Fin ν → ℝ := fun i j ↦
    ∑ u ∈ univ.filter (fun u : V ↦ lvl u = i),
      ∑ v ∈ univ.filter (fun v : V ↦ lvl v = j), if D.Adj u v then w u v else 0
  have hw'_zero : ∀ i j : Fin ν, ¬ i < j → w' i j = 0 := fun i j hij ↦
    sum_eq_zero fun u hu ↦ sum_eq_zero fun v hv ↦ by
      split_ifs with hadj
      · exact (hij ((mem_filter.mp hu).2 ▸ (mem_filter.mp hv).2 ▸ hlvl_lt hadj)).elim
      · rfl
  have hdicut : ∀ X' Y' : Finset (Fin ν), dicutWeight D' w' X' Y' =
      dicutWeight D w (univ.filter fun u ↦ lvl u ∈ X') (univ.filter fun v ↦ lvl v ∈ Y') := by
    intro X' Y'
    rw [dicutWeight_eq_sum, dicutWeight_eq_sum]
    have hdrop : ∑ i ∈ X', ∑ j ∈ Y', (if D'.Adj i j then w' i j else 0) =
        ∑ i ∈ X', ∑ j ∈ Y', w' i j :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
        change (if i < j then w' i j else 0) = w' i j
        split_ifs with hij <;> [rfl; exact (hw'_zero i j hij).symm]
    rw [hdrop]
    calc
      ∑ i ∈ X', ∑ j ∈ Y', w' i j
          = ∑ i ∈ X', ∑ u ∈ univ.filter (fun u : V ↦ lvl u = i),
              ∑ j ∈ Y', ∑ v ∈ univ.filter (fun v : V ↦ lvl v = j),
                (if D.Adj u v then w u v else 0) := sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ u ∈ univ.filter (fun u : V ↦ lvl u ∈ X'),
            ∑ j ∈ Y', ∑ v ∈ univ.filter (fun v : V ↦ lvl v = j),
              (if D.Adj u v then w u v else 0) := sum_fiberwise_filter lvl X' _
      _ = ∑ u ∈ univ.filter (fun u : V ↦ lvl u ∈ X'),
            ∑ v ∈ univ.filter (fun v : V ↦ lvl v ∈ Y'),
              (if D.Adj u v then w u v else 0) :=
            sum_congr rfl fun _ _ ↦ sum_fiberwise_filter lvl Y' _
  refine ⟨D', w', fun _ _ h ↦ h, isNonnegArcWeight_iff.mpr fun _ _ _ ↦
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_, ?_, mac_le_iff.mpr fun X' ↦ ?_⟩
  · split_ifs with hadj <;> [exact isNonnegArcWeight_iff.mp hw hadj; exact le_rfl]
  · rw [← dicutWeight_univ_univ D' w', ← dicutWeight_univ_univ D w, hdicut]; simp
  · have hcompl : (univ.filter fun v : V ↦ lvl v ∈ X'ᶜ) =
        (univ.filter fun u : V ↦ lvl u ∈ X')ᶜ := by ext v; simp
    rw [hdicut, hcompl]
    exact dicutWeight_compl_le_mac D w _

/-! ### Section 2: Dicut-Table Averaging and Strict-Order Lower Bounds -/

private lemma sum_compl_pair_eq_sum_univ {α : Type*} [Fintype α] [DecidableEq α]
    (X : Finset α) (f : α → α → ℝ) :
    ∑ i ∈ X, ∑ j ∈ Xᶜ, f i j = ∑ i : α, ∑ j : α, if i ∈ X ∧ j ∉ X then f i j else 0 := by
  have hinner : ∀ i : α, ∑ j ∈ Xᶜ, f i j = ∑ j : α, if j ∉ X then f i j else 0 := fun i ↦ by
    rw [← sum_filter]; exact sum_congr (by ext j; simp) fun _ _ ↦ rfl
  simp_rw [hinner]
  rw [show (∑ i ∈ X, ∑ j : α, if j ∉ X then f i j else 0) =
      ∑ i : α, if i ∈ X then (∑ j : α, if j ∉ X then f i j else 0) else 0 by
    rw [← sum_filter]; exact sum_congr (by ext i; simp) fun _ _ ↦ rfl]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ X <;> simp [hi]

/-- Fractional covering bound on `Fin ν`: if `M ≥ 1` directed cuts `Cs : Fin M → Finset (Fin ν)`
cover every strictly forward pair `i < j` at least `K` times, then every strict-order nonnegatively
weighted digraph `(D, w)` on `Fin ν` satisfies `(K / M) * totalWeight D w ≤ mac D w`. -/
theorem mac_ge_of_cut_table {ν M K : ℕ} (hM : 1 ≤ M) (Cs : Fin M → Finset (Fin ν))
    (hcov : ∀ i j : Fin ν, i < j →
      K ≤ (univ.filter fun m : Fin M ↦ i ∈ Cs m ∧ j ∉ Cs m).card)
    {D : Digraph (Fin ν)} {w : Fin ν → Fin ν → ℝ}
    (hlt : ∀ i j : Fin ν, D.Adj i j → i < j) (hw : IsNonnegArcWeight D w) :
    (K : ℝ) / (M : ℝ) * totalWeight D w ≤ mac D w := by
  classical
  have hdicut_rewrite : ∀ X : Finset (Fin ν), dicutWeight D w X Xᶜ =
      ∑ i : Fin ν, ∑ j : Fin ν,
        if i ∈ X ∧ j ∉ X then (if D.Adj i j then w i j else 0) else 0 := fun X ↦ by
    rw [dicutWeight_eq_sum]; exact sum_compl_pair_eq_sum_univ X _
  have hsum_le : ∑ m : Fin M, dicutWeight D w (Cs m) (Cs m)ᶜ ≤ (M : ℝ) * mac D w :=
    (sum_le_sum fun m _ ↦ dicutWeight_compl_le_mac D w (Cs m)).trans_eq (by simp)
  have hswap : ∑ m : Fin M, dicutWeight D w (Cs m) (Cs m)ᶜ =
      ∑ i : Fin ν, ∑ j : Fin ν,
        ((univ.filter fun m : Fin M ↦ i ∈ Cs m ∧ j ∉ Cs m).card : ℝ) *
          (if D.Adj i j then w i j else 0) := by
    simp_rw [hdicut_rewrite]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_comm.trans (sum_congr rfl fun j _ ↦ ?_)
    rw [← sum_filter]; simp
  have hsum_ge : (K : ℝ) * totalWeight D w ≤ ∑ m : Fin M, dicutWeight D w (Cs m) (Cs m)ᶜ := by
    rw [hswap, totalWeight_eq_sum, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs with hadj
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcov i j (hlt i j hadj)))
        (isNonnegArcWeight_iff.mp hw hadj)
    · simp
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
  linarith [hsum_ge.trans hsum_le, mul_comm (M : ℝ) (mac D w)]

private def dicutTableTwo : Fin 1 → Finset (Fin 2) := ![{0}]
private def dicutTableThree : Fin 2 → Finset (Fin 3) := ![{0, 1}, {0}]
private def dicutTableFour : Fin 2 → Finset (Fin 4) := ![{0, 1}, {0, 2}]
private def dicutTableFive : Fin 5 → Finset (Fin 5) :=
  ![{0, 1, 2}, {0, 1}, {0, 2, 3}, {0, 2}, {0, 1, 3}]
private def dicutTableSix : Fin 5 → Finset (Fin 6) :=
  ![{0, 1, 4}, {0, 2, 3}, {0, 1, 2}, {0, 2, 4}, {0, 1, 3}]
private def dicutTableSeven : Fin 8 → Finset (Fin 7) :=
  ![{0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3},
    {0, 1, 5}, {0, 2, 3, 5}, {0, 2, 3}, {0, 2, 4}]
private def dicutTableEight : Fin 11 → Finset (Fin 8) :=
  ![{0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 3, 6},
    {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 6}, {0, 2, 4, 6}]

/-- Strict-order lower bound on `Fin 2`: `1 * totalWeight D w ≤ mac D w`. -/
theorem mac_ge_strictOrder_two {D : Digraph (Fin 2)} {w : Fin 2 → Fin 2 → ℝ}
    (hlt : ∀ i j : Fin 2, D.Adj i j → i < j) (hw : IsNonnegArcWeight D w) :
    1 * totalWeight D w ≤ mac D w := by
  simpa using mac_ge_of_cut_table (M := 1) (K := 1) (by omega) dicutTableTwo (by decide) hlt hw

/-- Strict-order lower bound on `Fin 3`: `(1 / 2) * totalWeight D w ≤ mac D w`. -/
theorem mac_ge_strictOrder_three {D : Digraph (Fin 3)} {w : Fin 3 → Fin 3 → ℝ}
    (hlt : ∀ i j : Fin 3, D.Adj i j → i < j) (hw : IsNonnegArcWeight D w) :
    (1 / 2 : ℝ) * totalWeight D w ≤ mac D w := by
  simpa using mac_ge_of_cut_table (M := 2) (K := 1) (by omega) dicutTableThree (by decide) hlt hw

/-- Strict-order lower bound on `Fin 4`: `(1 / 2) * totalWeight D w ≤ mac D w`. -/
theorem mac_ge_strictOrder_four {D : Digraph (Fin 4)} {w : Fin 4 → Fin 4 → ℝ}
    (hlt : ∀ i j : Fin 4, D.Adj i j → i < j) (hw : IsNonnegArcWeight D w) :
    (1 / 2 : ℝ) * totalWeight D w ≤ mac D w := by
  simpa using mac_ge_of_cut_table (M := 2) (K := 1) (by omega) dicutTableFour (by decide) hlt hw

/-- Strict-order lower bound on `Fin 5`: `(2 / 5) * totalWeight D w ≤ mac D w`. -/
theorem mac_ge_strictOrder_five {D : Digraph (Fin 5)} {w : Fin 5 → Fin 5 → ℝ}
    (hlt : ∀ i j : Fin 5, D.Adj i j → i < j) (hw : IsNonnegArcWeight D w) :
    (2 / 5 : ℝ) * totalWeight D w ≤ mac D w := by
  simpa using mac_ge_of_cut_table (M := 5) (K := 2) (by omega) dicutTableFive (by decide) hlt hw

/-- Strict-order lower bound on `Fin 6`: `(2 / 5) * totalWeight D w ≤ mac D w`. -/
theorem mac_ge_strictOrder_six {D : Digraph (Fin 6)} {w : Fin 6 → Fin 6 → ℝ}
    (hlt : ∀ i j : Fin 6, D.Adj i j → i < j) (hw : IsNonnegArcWeight D w) :
    (2 / 5 : ℝ) * totalWeight D w ≤ mac D w := by
  simpa using mac_ge_of_cut_table (M := 5) (K := 2) (by omega) dicutTableSix (by decide) hlt hw

/-- Strict-order lower bound on `Fin 7`: `(3 / 8) * totalWeight D w ≤ mac D w`. -/
theorem mac_ge_strictOrder_seven {D : Digraph (Fin 7)} {w : Fin 7 → Fin 7 → ℝ}
    (hlt : ∀ i j : Fin 7, D.Adj i j → i < j) (hw : IsNonnegArcWeight D w) :
    (3 / 8 : ℝ) * totalWeight D w ≤ mac D w := by
  simpa using mac_ge_of_cut_table (M := 8) (K := 3) (by omega) dicutTableSeven (by decide) hlt hw

/-- Strict-order lower bound on `Fin 8`: `(4 / 11) * totalWeight D w ≤ mac D w`. -/
theorem mac_ge_strictOrder_eight {D : Digraph (Fin 8)} {w : Fin 8 → Fin 8 → ℝ}
    (hlt : ∀ i j : Fin 8, D.Adj i j → i < j) (hw : IsNonnegArcWeight D w) :
    (4 / 11 : ℝ) * totalWeight D w ≤ mac D w := by
  simpa using mac_ge_of_cut_table (M := 11) (K := 4) (by omega) dicutTableEight (by decide) hlt hw

/-! ### Section 3: Hamilton-Chain Criterion and Extremal Upper-Bound Digraphs -/

/-- If every arc of `D : Digraph (Fin ν)` (`1 ≤ ν`) satisfies `i < j` and `D` contains every
consecutive arc `i → i + 1` along `0, 1, ..., ν - 1`, then `D` is acyclic and has maximum directed
path order `maxPathOrder D = ν`. -/
theorem maxPathOrder_eq_of_strictOrder_and_hamiltonChain {ν : ℕ} (hν_pos : 1 ≤ ν)
    {D : Digraph (Fin ν)} (hlt : ∀ i j : Fin ν, D.Adj i j → i < j)
    (hchain : ∀ (i : Fin ν) (h : i.1 + 1 < ν), D.Adj i ⟨i.1 + 1, h⟩) :
    D.IsAcyclic ∧ maxPathOrder D = ν := by
  refine ⟨isAcyclic_of_adj_lt hlt, le_antisymm (by simpa using maxPathOrder_le_card D) ?_⟩
  have hpath : D.IsDirectedPath (List.finRange ν) := by
    rw [Digraph.isDirectedPath_iff, List.isChain_iff_getElem]
    refine ⟨fun hnil ↦ ?_, List.nodup_finRange ν, fun i hi ↦ ?_⟩
    · have hlen := congrArg List.length hnil; simp at hlen; omega
    · simp only [List.length_finRange] at hi
      simp only [List.getElem_finRange]; exact hchain ⟨i, by omega⟩ hi
  simpa using length_le_maxPathOrder hpath

/-- Support digraph on `Fin ν` of an integer arc-weight table `wNat : Fin ν → Fin ν → ℕ`. -/
def digraphOfNatWeight {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) : Digraph (Fin ν) :=
  ⟨fun i j ↦ 0 < wNat i j⟩

lemma digraphOfNatWeight_def {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) :
    digraphOfNatWeight wNat = ⟨fun i j ↦ 0 < wNat i j⟩ := by rfl

@[simp, grind =] theorem digraphOfNatWeight_adj {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) (i j : Fin ν) :
    (digraphOfNatWeight wNat).Adj i j ↔ 0 < wNat i j := by rfl

/-- Decidable adjacency on `digraphOfNatWeight wNat`. -/
instance instDecidableRelDigraphOfNatWeight {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) :
    DecidableRel (digraphOfNatWeight wNat).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (0 < wNat i j))

/-- Real-valued arc weights on `Fin ν` coerced from an integer arc-weight table `wNat`. -/
def realWeightOfNat {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) : Fin ν → Fin ν → ℝ :=
  fun i j ↦ (wNat i j : ℝ)

lemma realWeightOfNat_def {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) :
    realWeightOfNat wNat = fun i j ↦ (wNat i j : ℝ) := by rfl

@[simp, grind =] theorem realWeightOfNat_apply {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) (i j : Fin ν) :
    realWeightOfNat wNat i j = (wNat i j : ℝ) := by rfl

private lemma isNonnegArcWeight_digraphOfNatWeight {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) :
    IsNonnegArcWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) :=
  isNonnegArcWeight_iff.mpr fun _ _ _ ↦ Nat.cast_nonneg _

private lemma ite_adj_realWeightOfNat {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) (i j : Fin ν) :
    (if (digraphOfNatWeight wNat).Adj i j then realWeightOfNat wNat i j else 0) =
      (wNat i j : ℝ) := by
  by_cases h : 0 < wNat i j <;> [simp [h]; simp [show wNat i j = 0 by omega]]

private def natTotalWeight {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) : ℕ :=
  ((List.finRange ν).map fun i ↦ ((List.finRange ν).map fun j ↦ wNat i j).sum).sum

private lemma totalWeight_digraphOfNatWeight {ν : ℕ} (wNat : Fin ν → Fin ν → ℕ) :
    totalWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) = (natTotalWeight wNat : ℝ) := by
  rw [totalWeight_eq_sum]; simp_rw [ite_adj_realWeightOfNat, ← Nat.cast_sum]
  exact congrArg Nat.cast (by simp [natTotalWeight, Fin.sum_univ_def])

private def inInteriorMask {m : ℕ} (mask : Fin (2 ^ m)) (i : Fin (m + 2)) : Bool :=
  if i.1 == 0 then true else if i.1 == m + 1 then false else mask.1.testBit (i.1 - 1)

private def natMaskCutWeight {m : ℕ} (wNat : Fin (m + 2) → Fin (m + 2) → ℕ)
    (mask : Fin (2 ^ m)) : ℕ :=
  ((List.finRange (m + 2)).map fun i ↦
    ((List.finRange (m + 2)).map fun j ↦
      if inInteriorMask mask i && !inInteriorMask mask j then wNat i j else 0).sum).sum

private def encodeBoolPred : {m : ℕ} → (Fin m → Bool) → Fin (2 ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, p =>
    let tail := encodeBoolPred (m := m) (fun k ↦ p k.succ)
    ⟨(if p 0 then 1 else 0) + 2 * tail.1, by
      have := tail.2; have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      cases p 0 <;> simp <;> omega⟩

private lemma testBit_encodeBoolPred {m : ℕ} (p : Fin m → Bool) (k : Fin m) :
    (encodeBoolPred p).1.testBit k.1 = p k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    refine Fin.cases (by simp only [encodeBoolPred, Fin.val_zero, Nat.testBit_zero]; cases p 0 <;>
      simp) (fun k' ↦ ?_) k
    simp only [encodeBoolPred, Fin.val_succ, Nat.testBit_succ]
    have hdiv : ((if p 0 = true then 1 else 0) + 2 * (encodeBoolPred fun k ↦ p k.succ).1) / 2 =
        (encodeBoolPred fun k ↦ p k.succ).1 := by cases p 0 <;> dsimp <;> omega
    rw [hdiv]; exact ih (fun j ↦ p j.succ) k'

private lemma mac_digraphOfNatWeight_le {m : ℕ} (wNat : Fin (m + 2) → Fin (m + 2) → ℕ)
    (hlt : ∀ i j : Fin (m + 2), 0 < wNat i j → i < j) {B : ℕ}
    (hcuts : ∀ mask : Fin (2 ^ m), natMaskCutWeight wNat mask ≤ B) :
    mac (digraphOfNatWeight wNat) (realWeightOfNat wNat) ≤ (B : ℝ) := by
  have hdicut_form : ∀ S : Finset (Fin (m + 2)),
      dicutWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) S Sᶜ =
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if i ∈ S ∧ j ∉ S then (wNat i j : ℝ) else 0 :=
    fun S ↦ by
      rw [dicutWeight_eq_sum]; simp_rw [ite_adj_realWeightOfNat]
      exact sum_compl_pair_eq_sum_univ S _
  rw [mac_le_iff]; intro X
  let X' : Finset (Fin (m + 2)) := insert 0 (X.erase (Fin.last (m + 1)))
  have hX_le_X' : dicutWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) X Xᶜ ≤
      dicutWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) X' X'ᶜ := by
    rw [hdicut_form X, hdicut_form X']
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    by_cases hw_pos : 0 < wNat i j
    · have hij := hlt i j hw_pos
      by_cases hmem : i ∈ X ∧ j ∉ X
      · have hi_ne : i ≠ Fin.last (m + 1) := fun heq ↦
          lt_irrefl _ (heq ▸ hij.trans_le (Fin.le_last j))
        have hj_ne : j ≠ 0 := by intro heq; rw [heq] at hij; exact Nat.not_lt_zero i.1 hij
        have hi' : i ∈ X' := mem_insert_of_mem (mem_erase.mpr ⟨hi_ne, hmem.1⟩)
        have hj' : j ∉ X' := fun hj_in ↦
          (mem_insert.mp hj_in).elim hj_ne (hmem.2 ∘ mem_of_mem_erase)
        simp [hmem, hi', hj']
      · split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    · simp [show wNat i j = 0 by omega]
  let mask : Fin (2 ^ m) := encodeBoolPred fun k : Fin m ↦ decide (k.succ.castSucc ∈ X')
  have hmask_iff : ∀ i : Fin (m + 2), inInteriorMask mask i = true ↔ i ∈ X' := fun i ↦ by
    unfold inInteriorMask
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq; simp [X']
    · by_cases hil : i.1 = m + 1
      · have hi_eq : i = Fin.last (m + 1) := Fin.ext hil; subst hi_eq
        have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [X', hne]
      · let k : Fin m := ⟨i.1 - 1, by omega⟩
        have hk_eq : k.succ.castSucc = i := by ext; simp [k]; omega
        simp only [beq_iff_eq, hi0, ↓reduceIte, hil]
        change (encodeBoolPred fun k : Fin m ↦ decide (k.succ.castSucc ∈ X')).1.testBit k.1 =
          true ↔ i ∈ X'
        rw [testBit_encodeBoolPred, decide_eq_true_iff, hk_eq]
  have hX'_eq_mask : dicutWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) X' X'ᶜ =
      (natMaskCutWeight wNat mask : ℝ) := by
    rw [hdicut_form X']
    have hpt : ∀ i j : Fin (m + 2), (if i ∈ X' ∧ j ∉ X' then (wNat i j : ℝ) else 0) =
        ((if inInteriorMask mask i && !inInteriorMask mask j then wNat i j else 0 : ℕ) : ℝ) := by
      intro i j
      have hcond : (inInteriorMask mask i && !inInteriorMask mask j) = true ↔ i ∈ X' ∧ j ∉ X' := by
        simp [Bool.and_eq_true, ← Bool.not_eq_true, hmask_iff]
      by_cases hc : i ∈ X' ∧ j ∉ X' <;>
        [simp [hc, hcond.mpr hc]; simp [hc, Bool.eq_false_iff.mpr (hc ∘ hcond.mp)]]
    simp_rw [hpt, ← Nat.cast_sum]
    exact congrArg Nat.cast (by simp [natMaskCutWeight, Fin.sum_univ_def])
  exact hX_le_X'.trans (hX'_eq_mask.trans_le (Nat.cast_le.mpr (hcuts mask)))

private lemma natWeightDigraph_spec {m T B : ℕ} (wNat : Fin (m + 2) → Fin (m + 2) → ℕ)
    (hlt : ∀ i j : Fin (m + 2), 0 < wNat i j → i < j)
    (hch : ∀ (i : Fin (m + 2)) (h : i.1 + 1 < m + 2), 0 < wNat i ⟨i.1 + 1, h⟩)
    (htot : natTotalWeight wNat = T)
    (hcuts : ∀ mask : Fin (2 ^ m), natMaskCutWeight wNat mask ≤ B)
    {c : ℝ} (hlow : ∀ (D : Digraph (Fin (m + 2))) (w : Fin (m + 2) → Fin (m + 2) → ℝ),
      (∀ i j : Fin (m + 2), D.Adj i j → i < j) → IsNonnegArcWeight D w →
        c * totalWeight D w ≤ mac D w)
    (hcT : c * (T : ℝ) = (B : ℝ)) :
    (digraphOfNatWeight wNat).IsAcyclic ∧
      IsNonnegArcWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) ∧
      maxPathOrder (digraphOfNatWeight wNat) = m + 2 ∧
      totalWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) = T ∧
      mac (digraphOfNatWeight wNat) (realWeightOfNat wNat) = B := by
  obtain ⟨hacyc, hpath⟩ := maxPathOrder_eq_of_strictOrder_and_hamiltonChain
    (D := digraphOfNatWeight wNat) (by omega) hlt hch
  have hw := isNonnegArcWeight_digraphOfNatWeight wNat
  have htw : totalWeight (digraphOfNatWeight wNat) (realWeightOfNat wNat) = T := by
    rw [totalWeight_digraphOfNatWeight, htot]
  have hmac_ge : (B : ℝ) ≤ mac (digraphOfNatWeight wNat) (realWeightOfNat wNat) := by
    have h := hlow (digraphOfNatWeight wNat) (realWeightOfNat wNat) hlt hw
    rwa [htw, hcT] at h
  exact ⟨hacyc, hw, hpath, htw, le_antisymm (mac_digraphOfNatWeight_le wNat hlt hcuts) hmac_ge⟩

private def natWeightTwo (i j : Fin 2) : ℕ := match i.1, j.1 with | 0, 1 => 1 | _, _ => 0
private def natWeightThree (i j : Fin 3) : ℕ :=
  match i.1, j.1 with | 0, 1 | 1, 2 => 1 | _, _ => 0
private def natWeightFour (i j : Fin 4) : ℕ :=
  match i.1, j.1 with | 0, 1 | 1, 2 | 2, 3 | 0, 2 => 1 | _, _ => 0
private def natWeightFive (i j : Fin 5) : ℕ :=
  match i.1, j.1 with | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 1, 3 => 1 | _, _ => 0
private def natWeightSix (i j : Fin 6) : ℕ :=
  match i.1, j.1 with
  | 0, 1 => 2
  | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 0, 2 | 1, 3 | 1, 4 | 2, 4 => 1
  | _, _ => 0
private def natWeightSeven (i j : Fin 7) : ℕ :=
  match i.1, j.1 with
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 5, 6 | 1, 3 | 3, 5 => 1
  | _, _ => 0
private def natWeightEight (i j : Fin 8) : ℕ :=
  match i.1, j.1 with
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 7 | 1, 3 | 4, 6 => 2
  | 1, 4 | 2, 4 | 3, 5 | 3, 6 => 1
  | _, _ => 0

/-- Extremal `2`-vertex acyclic digraph with single unit-weight arc `(0, 1)`. -/
def tightDigraphTwo : Digraph (Fin 2) := digraphOfNatWeight natWeightTwo
/-- Arc weights on `tightDigraphTwo`. -/
def tightWeightTwo : Fin 2 → Fin 2 → ℝ := realWeightOfNat natWeightTwo

/-- Extremal `3`-vertex acyclic digraph with unit-weight arcs `(0, 1)` and `(1, 2)`. -/
def tightDigraphThree : Digraph (Fin 3) := digraphOfNatWeight natWeightThree
/-- Arc weights on `tightDigraphThree`. -/
def tightWeightThree : Fin 3 → Fin 3 → ℝ := realWeightOfNat natWeightThree

/-- Extremal `4`-vertex acyclic digraph with unit-weight arcs `(0, 1)`, `(1, 2)`, `(2, 3)`, and
`(0, 2)`. -/
def tightDigraphFour : Digraph (Fin 4) := digraphOfNatWeight natWeightFour
/-- Arc weights on `tightDigraphFour`. -/
def tightWeightFour : Fin 4 → Fin 4 → ℝ := realWeightOfNat natWeightFour

/-- Extremal `5`-vertex acyclic digraph with unit-weight arcs `(0, 1)`, `(1, 2)`, `(2, 3)`,
`(3, 4)`, and `(1, 3)`. -/
def tightDigraphFive : Digraph (Fin 5) := digraphOfNatWeight natWeightFive
/-- Arc weights on `tightDigraphFive`. -/
def tightWeightFive : Fin 5 → Fin 5 → ℝ := realWeightOfNat natWeightFive

/-- Extremal `6`-vertex acyclic digraph with weight `2` on `(0, 1)` and weight `1` on `(1, 2)`,
`(2, 3)`, `(3, 4)`, `(4, 5)`, `(0, 2)`, `(1, 3)`, `(1, 4)`, and `(2, 4)`. -/
def tightDigraphSix : Digraph (Fin 6) := digraphOfNatWeight natWeightSix
/-- Arc weights on `tightDigraphSix`. -/
def tightWeightSix : Fin 6 → Fin 6 → ℝ := realWeightOfNat natWeightSix

/-- Extremal `7`-vertex acyclic digraph with unit-weight arcs `(0, 1)`, `(1, 2)`, `(2, 3)`,
`(3, 4)`, `(4, 5)`, `(5, 6)`, `(1, 3)`, and `(3, 5)`. -/
def tightDigraphSeven : Digraph (Fin 7) := digraphOfNatWeight natWeightSeven
/-- Arc weights on `tightDigraphSeven`. -/
def tightWeightSeven : Fin 7 → Fin 7 → ℝ := realWeightOfNat natWeightSeven

/-- Extremal `8`-vertex acyclic digraph with weight `2` on `(0, 1)`, `(1, 2)`, `(2, 3)`, `(3, 4)`,
`(4, 5)`, `(5, 6)`, `(6, 7)`, `(1, 3)`, and `(4, 6)` and weight `1` on `(1, 4)`, `(2, 4)`,
`(3, 5)`, and `(3, 6)`. -/
def tightDigraphEight : Digraph (Fin 8) := digraphOfNatWeight natWeightEight
/-- Arc weights on `tightDigraphEight`. -/
def tightWeightEight : Fin 8 → Fin 8 → ℝ := realWeightOfNat natWeightEight

/-- Exact parameters of `(tightDigraphTwo, tightWeightTwo)`: order `2`, weight `1`, `mac = 1`. -/
theorem tightDigraphTwo_spec :
    tightDigraphTwo.IsAcyclic ∧ IsNonnegArcWeight tightDigraphTwo tightWeightTwo ∧
      maxPathOrder tightDigraphTwo = 2 ∧ totalWeight tightDigraphTwo tightWeightTwo = 1 ∧
      mac tightDigraphTwo tightWeightTwo = 1 := by
  simpa [tightDigraphTwo, tightWeightTwo] using natWeightDigraph_spec (m := 0) (T := 1) (B := 1)
    natWeightTwo (by decide) (by decide) (by decide) (by decide) (fun _ _ ↦ mac_ge_strictOrder_two)
    (by norm_num)

/-- Exact parameters of `(tightDigraphThree, tightWeightThree)`: order `3`, weight `2`, `mac = 1`.
-/
theorem tightDigraphThree_spec :
    tightDigraphThree.IsAcyclic ∧ IsNonnegArcWeight tightDigraphThree tightWeightThree ∧
      maxPathOrder tightDigraphThree = 3 ∧ totalWeight tightDigraphThree tightWeightThree = 2 ∧
      mac tightDigraphThree tightWeightThree = 1 := by
  simpa [tightDigraphThree, tightWeightThree] using natWeightDigraph_spec (m := 1) (T := 2)
    (B := 1) natWeightThree (by decide) (by decide) (by decide) (by decide)
    (fun _ _ ↦ mac_ge_strictOrder_three) (by norm_num)

/-- Exact parameters of `(tightDigraphFour, tightWeightFour)`: order `4`, weight `4`, `mac = 2`. -/
theorem tightDigraphFour_spec :
    tightDigraphFour.IsAcyclic ∧ IsNonnegArcWeight tightDigraphFour tightWeightFour ∧
      maxPathOrder tightDigraphFour = 4 ∧ totalWeight tightDigraphFour tightWeightFour = 4 ∧
      mac tightDigraphFour tightWeightFour = 2 := by
  simpa [tightDigraphFour, tightWeightFour] using natWeightDigraph_spec (m := 2) (T := 4) (B := 2)
    natWeightFour (by decide) (by decide) (by decide) (by decide)
    (fun _ _ ↦ mac_ge_strictOrder_four) (by norm_num)

/-- Exact parameters of `(tightDigraphFive, tightWeightFive)`: order `5`, weight `5`, `mac = 2`. -/
theorem tightDigraphFive_spec :
    tightDigraphFive.IsAcyclic ∧ IsNonnegArcWeight tightDigraphFive tightWeightFive ∧
      maxPathOrder tightDigraphFive = 5 ∧ totalWeight tightDigraphFive tightWeightFive = 5 ∧
      mac tightDigraphFive tightWeightFive = 2 := by
  simpa [tightDigraphFive, tightWeightFive] using natWeightDigraph_spec (m := 3) (T := 5) (B := 2)
    natWeightFive (by decide) (by decide) (by decide) (by decide)
    (fun _ _ ↦ mac_ge_strictOrder_five) (by norm_num)

/-- Exact parameters of `(tightDigraphSix, tightWeightSix)`: order `6`, weight `10`, `mac = 4`. -/
theorem tightDigraphSix_spec :
    tightDigraphSix.IsAcyclic ∧ IsNonnegArcWeight tightDigraphSix tightWeightSix ∧
      maxPathOrder tightDigraphSix = 6 ∧ totalWeight tightDigraphSix tightWeightSix = 10 ∧
      mac tightDigraphSix tightWeightSix = 4 := by
  simpa [tightDigraphSix, tightWeightSix] using natWeightDigraph_spec (m := 4) (T := 10) (B := 4)
    natWeightSix (by decide) (by decide) (by decide) (by decide)
    (fun _ _ ↦ mac_ge_strictOrder_six) (by norm_num)

/-- Exact parameters of `(tightDigraphSeven, tightWeightSeven)`: order `7`, weight `8`, `mac = 3`.
-/
theorem tightDigraphSeven_spec :
    tightDigraphSeven.IsAcyclic ∧ IsNonnegArcWeight tightDigraphSeven tightWeightSeven ∧
      maxPathOrder tightDigraphSeven = 7 ∧ totalWeight tightDigraphSeven tightWeightSeven = 8 ∧
      mac tightDigraphSeven tightWeightSeven = 3 := by
  simpa [tightDigraphSeven, tightWeightSeven] using natWeightDigraph_spec (m := 5) (T := 8)
    (B := 3) natWeightSeven (by decide) (by decide) (by decide) (by decide)
    (fun _ _ ↦ mac_ge_strictOrder_seven) (by norm_num)

/-- Exact parameters of `(tightDigraphEight, tightWeightEight)`: order `8`, weight `22`, `mac = 8`.
-/
theorem tightDigraphEight_spec :
    tightDigraphEight.IsAcyclic ∧ IsNonnegArcWeight tightDigraphEight tightWeightEight ∧
      maxPathOrder tightDigraphEight = 8 ∧ totalWeight tightDigraphEight tightWeightEight = 22 ∧
      mac tightDigraphEight tightWeightEight = 8 := by
  simpa [tightDigraphEight, tightWeightEight] using natWeightDigraph_spec (m := 6) (T := 22)
    (B := 8) natWeightEight (by decide) (by decide) (by decide) (by decide)
    (fun _ _ ↦ mac_ge_strictOrder_eight) (by norm_num)

/-! ### Section 4: Exact Values of $c_\nu$ for $2 \le \nu \le 8$ -/

private lemma cNu_eq_of_strictOrder_and_witness {ν : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hlower : ∀ (D' : Digraph (Fin ν)) (w' : Fin ν → Fin ν → ℝ),
      (∀ i j : Fin ν, D'.Adj i j → i < j) → IsNonnegArcWeight D' w' →
        c * totalWeight D' w' ≤ mac D' w')
    {D₀ : Digraph (Fin ν)} {w₀ : Fin ν → Fin ν → ℝ}
    (hacyc₀ : D₀.IsAcyclic) (hw₀ : IsNonnegArcWeight D₀ w₀) (hpath₀ : maxPathOrder D₀ = ν)
    (htot₀ : 0 < totalWeight D₀ w₀) (hmac₀ : mac D₀ w₀ ≤ c * totalWeight D₀ w₀) : cNu ν = c := by
  rw [cNu_def]
  let S := {g : ℝ | 0 ≤ g ∧ ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
    D.IsAcyclic → IsNonnegArcWeight D w → maxPathOrder D = ν → g * totalWeight D w ≤ mac D w}
  have hc_mem : c ∈ S := ⟨hc, fun _ D w hacyc hw hpath ↦ by
    obtain ⟨D', w', hlt', hw', htot', hmac'⟩ :=
      exists_strictOrder_contraction_of_isAcyclic hacyc hw hpath.le
    exact (htot' ▸ hlower D' w' hlt' hw').trans hmac'⟩
  have hupper : ∀ g ∈ S, g ≤ c := fun g hg ↦
    le_of_mul_le_mul_right ((hg.2 ν D₀ w₀ hacyc₀ hw₀ hpath₀).trans hmac₀) htot₀
  exact le_antisymm (csSup_le ⟨c, hc_mem⟩ hupper) (le_csSup ⟨c, hupper⟩ hc_mem)

private lemma cNu_eq_of_spec {ν : ℕ} {c T B : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (hcT : B ≤ c * T)
    (hlow : ∀ (D' : Digraph (Fin ν)) (w' : Fin ν → Fin ν → ℝ),
      (∀ i j : Fin ν, D'.Adj i j → i < j) → IsNonnegArcWeight D' w' →
        c * totalWeight D' w' ≤ mac D' w')
    {D₀ : Digraph (Fin ν)} {w₀ : Fin ν → Fin ν → ℝ}
    (hsp : D₀.IsAcyclic ∧ IsNonnegArcWeight D₀ w₀ ∧ maxPathOrder D₀ = ν ∧
      totalWeight D₀ w₀ = T ∧ mac D₀ w₀ = B) : cNu ν = c :=
  cNu_eq_of_strictOrder_and_witness hc hlow hsp.1 hsp.2.1 hsp.2.2.1 (hsp.2.2.2.1 ▸ hT)
    (by rwa [hsp.2.2.2.1, hsp.2.2.2.2])

/-- Exact extremal directed-cut constant $c_2 = 1$ for path order `2`. -/
theorem cNu_two : cNu 2 = 1 := cNu_eq_of_spec (by norm_num) (by norm_num) (by norm_num)
  (fun _ _ ↦ mac_ge_strictOrder_two) tightDigraphTwo_spec

/-- Exact extremal directed-cut constant $c_3 = 1/2$ for path order `3`. -/
theorem cNu_three : cNu 3 = 1 / 2 := cNu_eq_of_spec (by norm_num) (by norm_num) (by norm_num)
  (fun _ _ ↦ mac_ge_strictOrder_three) tightDigraphThree_spec

/-- Exact extremal directed-cut constant $c_4 = 1/2$ for path order `4`. -/
theorem cNu_four : cNu 4 = 1 / 2 := cNu_eq_of_spec (by norm_num) (by norm_num) (by norm_num)
  (fun _ _ ↦ mac_ge_strictOrder_four) tightDigraphFour_spec

/-- Exact extremal directed-cut constant $c_5 = 2/5$ for path order `5`. -/
theorem cNu_five : cNu 5 = 2 / 5 := cNu_eq_of_spec (by norm_num) (by norm_num) (by norm_num)
  (fun _ _ ↦ mac_ge_strictOrder_five) tightDigraphFive_spec

/-- Exact extremal directed-cut constant $c_6 = 2/5$ for path order `6`. -/
theorem cNu_six : cNu 6 = 2 / 5 := cNu_eq_of_spec (by norm_num) (by norm_num) (by norm_num)
  (fun _ _ ↦ mac_ge_strictOrder_six) tightDigraphSix_spec

/-- Exact extremal directed-cut constant $c_7 = 3/8$ for path order `7`. -/
theorem cNu_seven : cNu 7 = 3 / 8 := cNu_eq_of_spec (by norm_num) (by norm_num) (by norm_num)
  (fun _ _ ↦ mac_ge_strictOrder_seven) tightDigraphSeven_spec

/-- Exact extremal directed-cut constant $c_8 = 4/11$ for path order `8`. -/
theorem cNu_eight : cNu 8 = 4 / 11 := cNu_eq_of_spec (by norm_num) (by norm_num) (by norm_num)
  (fun _ _ ↦ mac_ge_strictOrder_eight) tightDigraphEight_spec

/-- Exact values of the extremal directed-cut constant $c_\nu$ for all small path orders
$2 \le \nu \le 8$: $c_2 = 1$, $c_3 = c_4 = 1/2$, $c_5 = c_6 = 2/5$, $c_7 = 3/8$, and
$c_8 = 4/11$. -/
theorem theorem_A_exact_cNu :
    cNu 2 = 1 ∧ cNu 3 = 1 / 2 ∧ cNu 4 = 1 / 2 ∧ cNu 5 = 2 / 5 ∧
      cNu 6 = 2 / 5 ∧ cNu 7 = 3 / 8 ∧ cNu 8 = 4 / 11 :=
  ⟨cNu_two, cNu_three, cNu_four, cNu_five, cNu_six, cNu_seven, cNu_eight⟩

end Papers.arxiv_2304_10202
