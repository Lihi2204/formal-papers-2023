module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krit Kanopthamakun, Panupong
   Vichitkunakorn, "Ramsey numbers of connected 4-clique matchings", arXiv:2306.08412,
   https://arxiv.org/abs/2306.08412. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.CliqueMatching
public import PaperLib.Combinatorics.Ramsey.ConnectedExtremal
public import Papers.arxiv_2306_08412.PartitionLemma

import PaperLib.Combinatorics.Ramsey.ConnectedCliqueMatching
import PaperLib.Combinatorics.Ramsey.ExactValues
import PaperLib.Combinatorics.Ramsey.TriangleQuadruple
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Ramsey Numbers of Connected 4-Clique Matchings

This module completes the formalization of Krit Kanopthamakun and Panupong Vichitkunakorn,
*Ramsey numbers of connected 4-clique matchings* (`arXiv:2306.08412`, `2025-03-12`), proving the
exact connected Ramsey number of disjoint $4$-cliques $n K_4$:
$$R_2\bigl(c(n K_4)\bigr) = 13n - 3 \quad \text{for all } n \ge 3,$$
together with the conditional evaluation $R_2(c(2 K_4)) = 23$ under the assumption
$R_2(2 K_4) \le 23$.

1. **Matching-extraction bridge**: identifies
   `SimpleGraph.matchingCliqueBound 4 k (4 * k + u)` with `fuBound k u` and derives both
   graph-complement and `Fin 2`-edge-coloring forms of the red-matching extraction bound for
   graphs avoiding `(k + 1) K_4` in blue/complement.
2. **Main connected $4$-clique matching theorem**:
   establishes `connectedEdgeRamseyNumber₂_cliqueUnion_four` and
   `connectedMulticolorRamsey_two_cliqueUnion_four` for `3 ≤ n`, the conditional `n = 2` results
   `connectedEdgeRamseyNumber₂_cliqueUnion_four_two_of_le` and
   `connectedMulticolorRamsey_two_cliqueUnion_four_two_of_le`, and the combined main statements
   `connectedEdgeRamseyNumber₂_cliqueUnion_four_main` and
   `connectedMulticolorRamsey_two_cliqueUnion_four_main`.
3. **Concrete `[Nontrivial]` threshold witness**:
   `exists_nontrivial_connectedFourClique_witness` evaluates
   `connectedMulticolorRamsey 2 (3 K_4) = 36` and separates `K_36` from `K_35` under
   `SimpleGraph.IsConnectedEdgeRamsey`.

## Main declarations

* `Papers.arxiv_2306_08412.matchingCliqueBound_four_eq_fuBound`
* `Papers.arxiv_2306_08412.cliqueUnion_two_isContained_of_not_four_compl`
* `Papers.arxiv_2306_08412.cliqueUnion_two_isContained_induce_of_not_four_compl`
* `Papers.arxiv_2306_08412.cliqueUnion_two_isContained_of_edgeLabeling_not_four`
* `Papers.arxiv_2306_08412.edgeRamseyNumber_fin_two_const`
* `Papers.arxiv_2306_08412.connectedEdgeRamseyNumber₂_cliqueUnion_four`
* `Papers.arxiv_2306_08412.connectedMulticolorRamsey_two_cliqueUnion_four`
* `Papers.arxiv_2306_08412.connectedEdgeRamseyNumber₂_cliqueUnion_four_two_of_le`
* `Papers.arxiv_2306_08412.connectedMulticolorRamsey_two_cliqueUnion_four_two_of_le`
* `Papers.arxiv_2306_08412.connectedEdgeRamseyNumber₂_cliqueUnion_four_main`
* `Papers.arxiv_2306_08412.connectedMulticolorRamsey_two_cliqueUnion_four_main`
* `Papers.arxiv_2306_08412.exists_nontrivial_connectedFourClique_witness`

## Source correspondence

* `main.tex` (`arXiv:2306.08412`, 2025-03-12):
  * Lemma `\label{lem:fu}` (lines 157--166):
    `Papers.arxiv_2306_08412.matchingCliqueBound_four_eq_fuBound`,
    `Papers.arxiv_2306_08412.cliqueUnion_two_isContained_of_not_four_compl`,
    `Papers.arxiv_2306_08412.cliqueUnion_two_isContained_induce_of_not_four_compl`,
    `Papers.arxiv_2306_08412.cliqueUnion_two_isContained_of_edgeLabeling_not_four`.
  * Theorem `\label{main}` (lines 193--359):
    `Papers.arxiv_2306_08412.connectedEdgeRamseyNumber₂_cliqueUnion_four`,
    `Papers.arxiv_2306_08412.connectedMulticolorRamsey_two_cliqueUnion_four`,
    `Papers.arxiv_2306_08412.connectedEdgeRamseyNumber₂_cliqueUnion_four_two_of_le`,
    `Papers.arxiv_2306_08412.connectedMulticolorRamsey_two_cliqueUnion_four_two_of_le`,
    `Papers.arxiv_2306_08412.connectedEdgeRamseyNumber₂_cliqueUnion_four_main`,
    `Papers.arxiv_2306_08412.connectedMulticolorRamsey_two_cliqueUnion_four_main`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_08412

open SimpleGraph

/-! ### 1. Matching-Extraction Bridge -/

section FuBridge

/-- Exact equality between `SimpleGraph.matchingCliqueBound 4 k (4 * k + u)` and
`Papers.arxiv_2306_08412.fuBound k u` for all `k, u : ℕ`. -/
theorem matchingCliqueBound_four_eq_fuBound (k u : ℕ) :
    matchingCliqueBound 4 k (4 * k + u) = fuBound k u := by
  rw [matchingCliqueBound_mul_add (by decide), fuBound_def]
  simp only [Nat.reduceSub]
  split_ifs <;> omega

/-- Graph-complement form of the red-matching extraction bound: if `G` is a simple graph on
`4 * k + u` vertices whose complement `Gᶜ` avoids `(k + 1) K_4`, then `G` contains
`fuBound k u` disjoint edges. -/
theorem cliqueUnion_two_isContained_of_not_four_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k u : ℕ} (hcard : Fintype.card V = 4 * k + u)
    (hno : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 4) ⊑ Gᶜ) :
    cliqueUnion (fun _ : Fin (fuBound k u) ↦ 2) ⊑ G := by
  have h := cliqueUnion_two_isContained_of_not_cliqueUnion_compl (G := G) (k := k) (r := 4)
    (by decide) hno
  rwa [hcard, matchingCliqueBound_four_eq_fuBound] at h

/-- Induced-subgraph form of the red-matching extraction bound: if `S` has cardinality `4 * k + u`
and `Gᶜ` avoids `(k + 1) K_4`, then `G.induce (S : Set V)` contains `fuBound k u` disjoint
edges. -/
theorem cliqueUnion_two_isContained_induce_of_not_four_compl {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {k u : ℕ} (hcard : S.card = 4 * k + u)
    (hno : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 4) ⊑ Gᶜ) :
    cliqueUnion (fun _ : Fin (fuBound k u) ↦ 2) ⊑ G.induce (S : Set V) := by
  have h := cliqueUnion_two_isContained_induce_of_not_cliqueUnion_compl (G := G) (k := k) (r := 4)
    (S := S) (by decide) hno
  rwa [hcard, matchingCliqueBound_four_eq_fuBound] at h

/-- Two-edge-coloring form of the red-matching extraction bound: for any `Fin 2`-edge-coloring `C`
of `⊤ : SimpleGraph V` on `4 * k + u` vertices, if color `1` avoids `(k + 1) K_4`, then color `0`
contains `fuBound k u` disjoint edges. -/
theorem cliqueUnion_two_isContained_of_edgeLabeling_not_four {V : Type*} [Fintype V]
    (C : (⊤ : SimpleGraph V).EdgeLabeling (Fin 2)) {k u : ℕ}
    (hcard : Fintype.card V = 4 * k + u)
    (hno : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 4) ⊑ C.labelGraph 1) :
    cliqueUnion (fun _ : Fin (fuBound k u) ↦ 2) ⊑ C.labelGraph 0 := by
  rw [TopEdgeLabeling.labelGraph_one_eq_compl] at hno
  exact cliqueUnion_two_isContained_of_not_four_compl hcard hno

end FuBridge

/-! ### 2. Structural Helpers and Connected-Component Case Analysis -/

section MainHelpers

private lemma compl_induce_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [compl_adj]

private lemma exists_subset_sum_between_of_forall_lt {α : Type*}
    {B : ℕ} (hB : 1 ≤ B) {w : α → ℕ} :
    ∀ P : Finset α, (∀ c ∈ P, w c ≤ B - 1) → B ≤ ∑ c ∈ P, w c →
      ∃ P' ⊆ P, B ≤ ∑ c ∈ P', w c ∧ ∑ c ∈ P', w c ≤ 2 * B - 2 := by
  classical
  intro P
  induction P using Finset.induction with
  | empty =>
    intro _ hsum
    simp only [Finset.sum_empty] at hsum
    omega
  | @insert a s has ih =>
    intro hle hsum
    rw [Finset.sum_insert has] at hsum
    by_cases hs : B ≤ ∑ c ∈ s, w c
    · obtain ⟨P', hP's, h1, h2⟩ := ih (fun c hc ↦ hle c (Finset.mem_insert_of_mem hc)) hs
      exact ⟨P', hP's.trans (Finset.subset_insert a s), h1, h2⟩
    · refine ⟨insert a s, Finset.Subset.rfl, ?_, ?_⟩
      · rw [Finset.sum_insert has]
        exact hsum
      · rw [Finset.sum_insert has]
        have ha := hle a (Finset.mem_insert_self a s)
        omega

private lemma exists_subset_sum_between {α : Type*}
    {P : Finset α} {w : α → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hw : ∀ c ∈ P, w c ≤ n - 1) (hsum : (n + 3) / 4 ≤ ∑ c ∈ P, w c) :
    ∃ P' ⊆ P, (n + 3) / 4 ≤ ∑ c ∈ P', w c ∧ ∑ c ∈ P', w c ≤ n - 1 := by
  set B := (n + 3) / 4
  have hB : 1 ≤ B := by omega
  have h2B : 2 * B - 2 ≤ n - 1 := by omega
  by_cases hbig : ∃ c ∈ P, B ≤ w c
  · obtain ⟨c, hcP, hcB⟩ := hbig
    refine ⟨{c}, Finset.singleton_subset_iff.mpr hcP, ?_, ?_⟩
    · simpa using hcB
    · simpa using hw c hcP
  · push Not at hbig
    have hlt : ∀ c ∈ P, w c ≤ B - 1 := fun c hc ↦ by
      have := hbig c hc
      omega
    obtain ⟨P', hP'P, h1, h2⟩ := exists_subset_sum_between_of_forall_lt hB P hlt hsum
    exact ⟨P', hP'P, h1, h2.trans h2B⟩

private lemma cliqueUnion_four_of_cliqueUnion_three_join {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {A B : Finset V} (hdisj : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (h3 : cliqueUnion (fun _ : Fin n ↦ 3) ⊑ G.induce (A : Set V))
    (hB : n ≤ B.card) :
    cliqueUnion (fun _ : Fin n ↦ 4) ⊑ G := by
  classical
  obtain ⟨c⟩ := h3
  let eB : Fin n ↪ B := (Function.Embedding.nonempty_of_card_le (by simpa using hB)).some
  let φ : (Σ _ : Fin n, Fin 4) → V := fun ⟨i, x⟩ ↦
    if hx : x.val < 3 then (c ⟨i, ⟨x.val, hx⟩⟩).1 else (eB i).1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hEq
    dsimp only [φ] at hEq
    by_cases h1 : x₁.val < 3 <;> by_cases h2 : x₂.val < 3
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hc := c.injective (Subtype.ext hEq)
      have hi : i₁ = i₂ := (Sigma.mk.inj_iff.mp hc).1
      subst hi
      have hx_eq := eq_of_heq (Sigma.mk.inj_iff.mp hc).2
      have hx_val : x₁ = x₂ := Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hx_eq)
      rw [hx_val]
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact absurd (hEq ▸ (eB i₂).2) (Finset.disjoint_left.mp hdisj (c ⟨i₁, ⟨x₁.val, h1⟩⟩).2)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact absurd (hEq.symm ▸ (eB i₁).2)
        (Finset.disjoint_left.mp hdisj (c ⟨i₂, ⟨x₂.val, h2⟩⟩).2)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hi : i₁ = i₂ := eB.injective (Subtype.ext hEq)
      subst hi
      have hx1 : x₁.val < 4 := x₁.isLt
      have hx2 : x₂.val < 4 := x₂.isLt
      have hx_eq : x₁ = x₂ := Fin.ext (by omega)
      rw [hx_eq]
  refine ⟨⟨⟨φ, fun {u v} huv ↦ ?_⟩, hφ_inj⟩⟩
  rcases u with ⟨i₁, x₁⟩
  rcases v with ⟨i₂, x₂⟩
  rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
  dsimp only [φ]
  by_cases h1 : x₁.val < 3 <;> by_cases h2 : x₂.val < 3
  · simp only [h1, h2, ↓reduceDIte]
    have hx_ne : (⟨x₁.val, h1⟩ : Fin 3) ≠ ⟨x₂.val, h2⟩ := fun h ↦
      hne (congrArg (Sigma.mk i₁) (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h)))
    exact c.toHom.map_adj (cliqueUnion_adj_mk_self.mpr hx_ne)
  · simp only [h1, h2, ↓reduceDIte]
    exact hadj _ (c ⟨i₁, ⟨x₁.val, h1⟩⟩).2 _ (eB i₁).2
  · simp only [h1, h2, ↓reduceDIte]
    exact (hadj _ (c ⟨i₁, ⟨x₂.val, h2⟩⟩).2 _ (eB i₁).2).symm
  · have hx1 : x₁.val < 4 := x₁.isLt
    have hx2 : x₂.val < 4 := x₂.isLt
    exact absurd (congrArg (Sigma.mk i₁) (Fin.ext (by omega))) hne

private lemma cliqueUnion_four_of_two_cliqueUnion_two {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {A B : Finset V} (hdisj : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hA : cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G.induce (A : Set V))
    (hB : cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G.induce (B : Set V)) :
    cliqueUnion (fun _ : Fin n ↦ 4) ⊑ G := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  let φ : (Σ _ : Fin n, Fin 4) → V := fun ⟨i, x⟩ ↦
    if hx : x.val < 2 then (cA ⟨i, ⟨x.val, hx⟩⟩).1
    else (cB ⟨i, ⟨x.val - 2, by have := x.isLt; omega⟩⟩).1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hEq
    dsimp only [φ] at hEq
    by_cases h1 : x₁.val < 2 <;> by_cases h2 : x₂.val < 2
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hc := cA.injective (Subtype.ext hEq)
      have hi : i₁ = i₂ := (Sigma.mk.inj_iff.mp hc).1
      subst hi
      have hx_eq := eq_of_heq (Sigma.mk.inj_iff.mp hc).2
      have hx_val : x₁ = x₂ := Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) hx_eq)
      rw [hx_val]
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact absurd (hEq ▸ (cB ⟨i₂, ⟨x₂.val - 2, by have := x₂.isLt; omega⟩⟩).2)
        (Finset.disjoint_left.mp hdisj (cA ⟨i₁, ⟨x₁.val, h1⟩⟩).2)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact absurd (hEq.symm ▸ (cB ⟨i₁, ⟨x₁.val - 2, by have := x₁.isLt; omega⟩⟩).2)
        (Finset.disjoint_left.mp hdisj (cA ⟨i₂, ⟨x₂.val, h2⟩⟩).2)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hc := cB.injective (Subtype.ext hEq)
      have hi : i₁ = i₂ := (Sigma.mk.inj_iff.mp hc).1
      subst hi
      have hx_eq := eq_of_heq (Sigma.mk.inj_iff.mp hc).2
      have hsub := congrArg (Fin.val : Fin 2 → ℕ) hx_eq
      dsimp only at hsub
      have hx_val : x₁ = x₂ := Fin.ext (by omega)
      rw [hx_val]
  refine ⟨⟨⟨φ, fun {u v} huv ↦ ?_⟩, hφ_inj⟩⟩
  rcases u with ⟨i₁, x₁⟩
  rcases v with ⟨i₂, x₂⟩
  rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
  dsimp only [φ]
  by_cases h1 : x₁.val < 2 <;> by_cases h2 : x₂.val < 2
  · simp only [h1, h2, ↓reduceDIte]
    have hx_ne : (⟨x₁.val, h1⟩ : Fin 2) ≠ ⟨x₂.val, h2⟩ := fun h ↦
      hne (congrArg (Sigma.mk i₁) (Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) h)))
    exact cA.toHom.map_adj (cliqueUnion_adj_mk_self.mpr hx_ne)
  · simp only [h1, h2, ↓reduceDIte]
    exact hadj _ (cA ⟨i₁, ⟨x₁.val, h1⟩⟩).2 _
      (cB ⟨i₁, ⟨x₂.val - 2, by have := x₂.isLt; omega⟩⟩).2
  · simp only [h1, h2, ↓reduceDIte]
    exact (hadj _ (cA ⟨i₁, ⟨x₂.val, h2⟩⟩).2 _
      (cB ⟨i₁, ⟨x₁.val - 2, by have := x₁.isLt; omega⟩⟩).2).symm
  · simp only [h1, h2, ↓reduceDIte]
    have hx_ne : (⟨x₁.val - 2, by have := x₁.isLt; omega⟩ : Fin 2) ≠
        ⟨x₂.val - 2, by have := x₂.isLt; omega⟩ := fun h ↦ by
      have hv := congrArg (Fin.val : Fin 2 → ℕ) h
      dsimp only at hv
      exact hne (congrArg (Sigma.mk i₁) (Fin.ext (by omega)))
    exact cB.toHom.map_adj (cliqueUnion_adj_mk_self.mpr hx_ne)

private lemma main_case_one_sub {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 2 ≤ n) (hcardV : Fintype.card V = 13 * n - 3)
    (hnoG : ¬ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ G)
    {P' : Fin 4 → Finset Gᶜ.ConnectedComponent}
    (hdisjP' : Pairwise (fun i j ↦ Disjoint (P' i) (P' j)))
    (hcoverP' : ∀ C : Gᶜ.ConnectedComponent, ∃ i : Fin 4, C ∈ P' i)
    {k_fn : Fin 3 → ℕ}
    (hk_ge : ∀ j : Fin 3, (n + 3) / 4 ≤ k_fn j)
    (hk_le : ∀ j : Fin 3, k_fn j ≤ n - 1)
    (hpack : ∀ j : Fin 3,
      ∑ C ∈ P' (Fin.castLE (by decide) j), maxCliquePacking (Gᶜ.induce C.supp) 4 = k_fn j) :
    False := by
  classical
  let U : Fin 4 → Finset V := fun i ↦ componentUnionFinset Gᶜ (P' i)
  have hdisjU : Pairwise (fun i j ↦ Disjoint (U i) (U j)) :=
    fun i j hij ↦ componentUnionFinset_disjoint (hdisjP' hij)
  have hadjU : ∀ i j : Fin 4, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v :=
    fun i j hij u hu v hv ↦ by
      have hGc := adj_compl_of_mem_componentUnionFinset (hdisjP' hij) hu hv
      rwa [compl_compl] at hGc
  have h4k_le : ∀ j : Fin 3, 4 * k_fn j ≤ (U (Fin.castLE (by decide) j)).card := fun j ↦ by
    have h4 := card_componentUnionFinset_ge Gᶜ (P' (Fin.castLE (by decide) j)) 4
    rwa [hpack j] at h4
  have hn_le_U : ∀ j : Fin 3, n ≤ (U (Fin.castLE (by decide) j)).card := fun j ↦ by
    have hk := hk_ge j
    have h4 := h4k_le j
    omega
  by_cases hlast_ge : n ≤ (U ⟨3, by decide⟩).card
  · have hcardU : ∀ i : Fin 4, n ≤ (U i).card := fun i ↦ by
      fin_cases i
      · exact hn_le_U 0
      · exact hn_le_U 1
      · exact hn_le_U 2
      · exact hlast_ge
    exact hnoG (cliqueUnion_const_isContained_of_all_card_ge hdisjU hadjU hcardU)
  · push Not at hlast_ge
    let m₄ : ℕ := (U ⟨3, by decide⟩).card
    let u_fn : Fin 3 → ℕ := fun j ↦ (U (Fin.castLE (by decide) j)).card - 4 * k_fn j
    have hU_eq : ∀ j : Fin 3, (U (Fin.castLE (by decide) j)).card = 4 * k_fn j + u_fn j :=
      fun j ↦ by
        dsimp only [u_fn]
        have := h4k_le j
        omega
    have hsum_card : ∑ i : Fin 4, (U i).card = 13 * n - 3 := by
      rw [← hcardV]
      exact sum_card_componentUnionFinset_eq Gᶜ hdisjP' hcoverP'
    have hsum_eq : 4 * (k_fn 0 + k_fn 1 + k_fn 2) + u_fn 0 + u_fn 1 + u_fn 2 + m₄ = 13 * n - 3 := by
      rw [Fin.sum_univ_four] at hsum_card
      change (U (Fin.castLE (by decide) (0 : Fin 3))).card +
        (U (Fin.castLE (by decide) (1 : Fin 3))).card +
        (U (Fin.castLE (by decide) (2 : Fin 3))).card + m₄ = 13 * n - 3 at hsum_card
      rw [hU_eq 0, hU_eq 1, hU_eq 2] at hsum_card
      omega
    have hbound : n - m₄ ≤
        fuBound (k_fn 0) (u_fn 0) + fuBound (k_fn 1) (u_fn 1) + fuBound (k_fn 2) (u_fn 2) :=
      fuBound_ge_sub_case12 hn (by have := hk_ge 0; omega) (by have := hk_ge 1; omega)
        (by have := hk_ge 2; omega) (hk_le 0) (hk_le 1) (hk_le 2) hsum_eq
    have hbound' : n - m₄ ≤ ∑ j : Fin 3, fuBound (k_fn j) (u_fn j) := by
      rw [Fin.sum_univ_three]
      exact hbound
    obtain ⟨m, hm_le, hm_sum⟩ := exists_le_sum_eq_fin hbound'
    have hsum_m : ∑ j : Fin 3, m j + (U ⟨3, by decide⟩).card = n := by
      change ∑ j : Fin 3, m j + m₄ = n
      omega
    have hmatch_m : ∀ j : Fin 3, cliqueUnion (fun _ : Fin (m j) ↦ 2) ⊑
        G.induce (U (Fin.castLE (by decide) j) : Set V) := fun j ↦ by
      have hnoC : ¬ cliqueUnion (fun _ : Fin (k_fn j + 1) ↦ 4) ⊑ Gᶜ.induce
          (U (Fin.castLE (by decide) j) : Set V) := by
        dsimp only [U]
        rw [← hpack j]
        exact not_cliqueUnion_succ_sum_maxCliquePacking Gᶜ _ (by decide)
      have hnoC' : ¬ cliqueUnion (fun _ : Fin (k_fn j + 1) ↦ 4) ⊑
          (G.induce (U (Fin.castLE (by decide) j) : Set V))ᶜ := by
        rw [compl_induce_eq]
        exact hnoC
      exact cliqueUnion_const_isContained_of_le (hm_le j) (by
        have hcard_coe : Fintype.card (U (Fin.castLE (by decide) j) : Set V) =
            4 * k_fn j + u_fn j := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hU_eq j]
        exact cliqueUnion_two_isContained_of_not_four_compl hcard_coe hnoC')
    have hcard_m : ∀ j : Fin 3, n + m j ≤ (U (Fin.castLE (by decide) j)).card := fun j ↦ by
      have hfle : m j ≤ u_fn j := (hm_le j).trans (fuBound_le_self (k_fn j) (u_fn j))
      have hk := hk_ge j
      rw [hU_eq j]
      omega
    exact hnoG (cliqueUnion_const_isContained_of_matching_parts (r := 4) (by decide)
      hdisjU hadjU m hsum_m hmatch_m hcard_m)

private lemma main_case_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 2 ≤ n) (hcardV : Fintype.card V = 13 * n - 3)
    (hnoG : ¬ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ G)
    (S₀ V' : Finset Gᶜ.ConnectedComponent)
    (hS₀_V' : Disjoint S₀ V')
    (hcover_S₀V' : ∀ C : Gᶜ.ConnectedComponent, C ∈ S₀ ∨ C ∈ V')
    (hV'_zero : ∀ C ∈ V', maxCliquePacking (Gᶜ.induce C.supp) 4 = 0)
    (hw_le : ∀ C ∈ S₀, maxCliquePacking (Gᶜ.induce C.supp) 4 ≤ n - 1)
    {P : Fin 3 → Finset Gᶜ.ConnectedComponent}
    (hdisjP : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hunionP : ∀ C, C ∈ S₀ ↔ ∃ j : Fin 3, C ∈ P j)
    (hk_ge : ∀ j : Fin 3, (n + 3) / 4 ≤ ∑ C ∈ P j, maxCliquePacking (Gᶜ.induce C.supp) 4) :
    False := by
  classical
  let w : Gᶜ.ConnectedComponent → ℕ := fun C ↦ maxCliquePacking (Gᶜ.induce C.supp) 4
  have hsub_S₀ : ∀ j : Fin 3, P j ⊆ S₀ := fun j C hC ↦ (hunionP C).mpr ⟨j, hC⟩
  by_cases hle : ∀ j : Fin 3, ∑ C ∈ P j, w C ≤ n - 1
  · let P' : Fin 4 → Finset Gᶜ.ConnectedComponent
      | 0 => P 0 ∪ V'
      | 1 => P 1
      | 2 => P 2
      | _ => ∅
    have hdisjP' : Pairwise (fun i j ↦ Disjoint (P' i) (P' j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [P']
      all_goals try exact absurd rfl hij
      · exact Finset.disjoint_union_left.mpr
          ⟨hdisjP (by decide), (Finset.disjoint_of_subset_left (hsub_S₀ 1) hS₀_V').symm⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨hdisjP (by decide), (Finset.disjoint_of_subset_left (hsub_S₀ 2) hS₀_V').symm⟩
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_union_right.mpr
          ⟨hdisjP (by decide), Finset.disjoint_of_subset_left (hsub_S₀ 1) hS₀_V'⟩
      · exact hdisjP (by decide)
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_union_right.mpr
          ⟨hdisjP (by decide), Finset.disjoint_of_subset_left (hsub_S₀ 2) hS₀_V'⟩
      · exact hdisjP (by decide)
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    have hcoverP' : ∀ C : Gᶜ.ConnectedComponent, ∃ i : Fin 4, C ∈ P' i := fun C ↦ by
      rcases hcover_S₀V' C with hS | hV
      · obtain ⟨j, hj⟩ := (hunionP C).mp hS
        refine ⟨Fin.castLE (by decide) j, ?_⟩
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;>
          simp [P', hj]
      · exact ⟨0, by simp [P', hV]⟩
    have hpack : ∀ j : Fin 3, ∑ C ∈ P' (Fin.castLE (by decide) j), w C = ∑ C ∈ P j, w C := by
      intro j
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
      · have hP0V' : Disjoint (P 0) V' := Finset.disjoint_of_subset_left (hsub_S₀ 0) hS₀_V'
        simp [P', w, Finset.sum_union hP0V', Finset.sum_eq_zero hV'_zero]
      · simp [P']
      · simp [P']
    exact main_case_one_sub hn hcardV hnoG hdisjP' hcoverP' hk_ge hle hpack
  · have hsub : ∀ j : Fin 3, ∃ P_sub ⊆ P j,
        (n + 3) / 4 ≤ ∑ C ∈ P_sub, w C ∧ ∑ C ∈ P_sub, w C ≤ n - 1 := fun j ↦ by
      have hw_P : ∀ C ∈ P j, w C ≤ n - 1 := fun C hC ↦ hw_le C (hsub_S₀ j hC)
      exact exists_subset_sum_between hn hw_P (hk_ge j)
    choose P_sub hP_sub_le hk'_ge hk'_le using hsub
    let P_rem : Finset Gᶜ.ConnectedComponent :=
      (Finset.univ.biUnion fun j : Fin 3 ↦ P j \ P_sub j) ∪ V'
    let P' : Fin 4 → Finset Gᶜ.ConnectedComponent
      | 0 => P_sub 0
      | 1 => P_sub 1
      | 2 => P_sub 2
      | _ => P_rem
    have hP_sub_S₀ : ∀ j : Fin 3, P_sub j ⊆ S₀ := fun j ↦ (hP_sub_le j).trans (hsub_S₀ j)
    have hdisjP' : Pairwise (fun i j ↦ Disjoint (P' i) (P' j)) := by
      have hdisj_sub_rem : ∀ j : Fin 3, Disjoint (P_sub j) P_rem := fun j ↦ by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · refine Finset.disjoint_left.mpr fun C hC hP ↦ ?_
          rcases Finset.mem_biUnion.mp hP with ⟨j', -, hj'⟩
          by_cases hjj' : j = j'
          · subst hjj'; exact (Finset.mem_sdiff.mp hj').2 hC
          · exact Finset.disjoint_left.mp (hdisjP hjj') (hP_sub_le j hC) (Finset.mem_sdiff.mp hj').1
        · exact Finset.disjoint_of_subset_left (hP_sub_S₀ j) hS₀_V'
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [P']
      all_goals try exact absurd rfl hij
      · exact (hdisjP (by decide)).mono (hP_sub_le 0) (hP_sub_le 1)
      · exact (hdisjP (by decide)).mono (hP_sub_le 0) (hP_sub_le 2)
      · exact hdisj_sub_rem 0
      · exact (hdisjP (by decide)).mono (hP_sub_le 1) (hP_sub_le 0)
      · exact (hdisjP (by decide)).mono (hP_sub_le 1) (hP_sub_le 2)
      · exact hdisj_sub_rem 1
      · exact (hdisjP (by decide)).mono (hP_sub_le 2) (hP_sub_le 0)
      · exact (hdisjP (by decide)).mono (hP_sub_le 2) (hP_sub_le 1)
      · exact hdisj_sub_rem 2
      · exact (hdisj_sub_rem 0).symm
      · exact (hdisj_sub_rem 1).symm
      · exact (hdisj_sub_rem 2).symm
    have hcoverP' : ∀ C : Gᶜ.ConnectedComponent, ∃ i : Fin 4, C ∈ P' i := fun C ↦ by
      rcases hcover_S₀V' C with hS | hV
      · obtain ⟨j, hj⟩ := (hunionP C).mp hS
        by_cases hsub_mem : C ∈ P_sub j
        · refine ⟨Fin.castLE (by decide) j, ?_⟩
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;>
            simp [P', hsub_mem]
        · refine ⟨(3 : Fin 4), ?_⟩
          change C ∈ P_rem
          simp only [P_rem, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            Finset.mem_sdiff, true_and]
          exact Or.inl ⟨j, hj, hsub_mem⟩
      · refine ⟨(3 : Fin 4), ?_⟩
        change C ∈ P_rem
        simp [P_rem, hV]
    have hpack : ∀ j : Fin 3,
        ∑ C ∈ P' (Fin.castLE (by decide) j), w C = ∑ C ∈ P_sub j, w C := fun j ↦ by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;>
        simp [P']
    exact main_case_one_sub hn hcardV hnoG hdisjP' hcoverP' hk'_ge hk'_le hpack

private lemma main_case_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k : ℕ} (hn : 2 ≤ n) (hcardV : Fintype.card V = 13 * n - 3)
    (hnoG : ¬ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ G)
    (S₀ V' : Finset Gᶜ.ConnectedComponent)
    (hS₀_V' : Disjoint S₀ V')
    (hcover_S₀V' : ∀ C : Gᶜ.ConnectedComponent, C ∈ S₀ ∨ C ∈ V')
    (hV'_zero : ∀ C ∈ V', maxCliquePacking (Gᶜ.induce C.supp) 4 = 0)
    {P : Fin 2 → Finset Gᶜ.ConnectedComponent}
    (hdisjP : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hunionP : ∀ C, C ∈ S₀ ↔ ∃ j : Fin 2, C ∈ P j)
    {k_fn : Fin 2 → ℕ}
    (hk_eq : ∀ j : Fin 2, k_fn j = ∑ C ∈ P j, maxCliquePacking (Gᶜ.induce C.supp) 4)
    (hk_pos : ∀ j : Fin 2, 1 ≤ k_fn j)
    (hk_ge : ∀ j : Fin 2, n - 2 ≤ k_fn j)
    (hk_sum : k_fn 0 + k_fn 1 = k)
    (hk_le : k ≤ 2 * n - 3 + (n + 3) / 4) :
    False := by
  classical
  let w : Gᶜ.ConnectedComponent → ℕ := fun C ↦ maxCliquePacking (Gᶜ.induce C.supp) 4
  have hsub_S₀ : ∀ j : Fin 2, P j ⊆ S₀ := fun j C hC ↦ (hunionP C).mpr ⟨j, hC⟩
  let P' : Fin 2 → Finset Gᶜ.ConnectedComponent := fun j ↦ if j = 0 then P 0 ∪ V' else P 1
  have hdisjP' : Pairwise (fun i j ↦ Disjoint (P' i) (P' j)) := fun i j hij ↦ by
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · exact absurd rfl hij
    · simp only [P', ↓reduceIte]
      split_ifs with h10
      · exact absurd (congrArg Fin.val h10) (by decide)
      · exact Finset.disjoint_union_left.mpr
          ⟨hdisjP (by decide), (Finset.disjoint_of_subset_left (hsub_S₀ 1) hS₀_V').symm⟩
    · simp only [P', ↓reduceIte]
      split_ifs with h10
      · exact absurd (congrArg Fin.val h10) (by decide)
      · exact Finset.disjoint_union_right.mpr
          ⟨hdisjP (by decide), Finset.disjoint_of_subset_left (hsub_S₀ 1) hS₀_V'⟩
    · exact absurd rfl hij
  have hcoverP' : ∀ C : Gᶜ.ConnectedComponent, ∃ j : Fin 2, C ∈ P' j := fun C ↦ by
    rcases hcover_S₀V' C with hS | hV
    · obtain ⟨j, hj⟩ := (hunionP C).mp hS
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · exact ⟨0, by simp [P', hj]⟩
      · exact ⟨1, by simp [P', hj]⟩
    · exact ⟨0, by simp [P', hV]⟩
  let U : Fin 2 → Finset V := fun j ↦ componentUnionFinset Gᶜ (P' j)
  have hdisjU : Disjoint (U 0) (U 1) := componentUnionFinset_disjoint (hdisjP' (by decide))
  have hadjU : ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → ∀ u ∈ U j₁, ∀ v ∈ U j₂, G.Adj u v :=
    fun j₁ j₂ hj u hu v hv ↦ by
      have hGc := adj_compl_of_mem_componentUnionFinset (hdisjP' hj) hu hv
      rwa [compl_compl] at hGc
  have hpack : ∀ j : Fin 2, ∑ C ∈ P' j, w C = k_fn j := fun j ↦ by
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · have hP0V' : Disjoint (P 0) V' := Finset.disjoint_of_subset_left (hsub_S₀ 0) hS₀_V'
      simp [P', w, Finset.sum_union hP0V', Finset.sum_eq_zero hV'_zero, hk_eq 0]
    · simp [P', w, hk_eq 1]
  have h4k_le : ∀ j : Fin 2, 4 * k_fn j ≤ (U j).card := fun j ↦ by
    have h4 := card_componentUnionFinset_ge Gᶜ (P' j) 4
    rwa [hpack j] at h4
  let u_fn : Fin 2 → ℕ := fun j ↦ (U j).card - 4 * k_fn j
  have hU_eq : ∀ j : Fin 2, (U j).card = 4 * k_fn j + u_fn j := fun j ↦ by
    dsimp only [u_fn]
    have := h4k_le j
    omega
  have hsum_card : (U 0).card + (U 1).card = 13 * n - 3 := by
    have hs := sum_card_componentUnionFinset_eq Gᶜ hdisjP' hcoverP'
    rw [Fin.sum_univ_two, hcardV] at hs
    exact hs
  have hu_sum : 4 * n + 6 ≤ u_fn 0 + u_fn 1 := by
    rw [hU_eq 0, hU_eq 1] at hsum_card
    omega
  let i₀ : Fin 2 := if u_fn 1 ≤ u_fn 0 then 0 else 1
  let i₁ : Fin 2 := if u_fn 1 ≤ u_fn 0 then 1 else 0
  have hi₀₁ : i₀ ≠ i₁ := by
    dsimp only [i₀, i₁]
    split_ifs <;> decide
  have hU_disj : Disjoint (U i₀) (U i₁) := componentUnionFinset_disjoint (hdisjP' hi₀₁)
  have hu_max : u_fn i₁ ≤ u_fn i₀ := by
    dsimp only [i₀, i₁]
    split_ifs <;> omega
  have hu_add : 4 * n + 6 ≤ u_fn i₀ + u_fn i₁ := by
    dsimp only [i₀, i₁]
    split_ifs <;> omega
  have hnoC : ∀ j : Fin 2,
      ¬ cliqueUnion (fun _ : Fin (k_fn j + 1) ↦ 4) ⊑ (G.induce (U j : Set V))ᶜ :=
    fun j ↦ by
      rw [compl_induce_eq]
      dsimp only [U]
      rw [← hpack j]
      exact not_cliqueUnion_succ_sum_maxCliquePacking Gᶜ _ (by decide)
  by_cases hbig : 2 * n + 6 ≤ u_fn i₀
  · have hR_le : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin n ↦ 3))
        (cliqueUnion (fun _ : Fin (k_fn i₀ + 1) ↦ 4)) ≤ Nat.card (U i₀ : Set V) := by
      rw [edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four_succ (by omega) (hk_pos i₀),
        Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        Set.ncard_coe_finset, hU_eq i₀]
      have hge := hk_ge i₀
      split_ifs <;> omega
    have h3 : cliqueUnion (fun _ : Fin n ↦ 3) ⊑ G.induce (U i₀ : Set V) :=
      (isContained_or_compl_of_edgeRamseyNumber₂_le hR_le).resolve_right (hnoC i₀)
    have hUi₁ : n ≤ (U i₁).card := by
      have h1 := hk_pos i₁
      have h2 := hk_ge i₁
      have h4 := h4k_le i₁
      omega
    exact hnoG (cliqueUnion_four_of_cliqueUnion_three_join hU_disj (hadjU i₀ i₁ hi₀₁) h3 hUi₁)
  · have hu_both : ∀ j : Fin 2, 2 * n + 1 ≤ u_fn j := fun j ↦ by
      have h_i1 : 2 * n + 1 ≤ u_fn i₁ := by omega
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        dsimp only [i₀, i₁] at * <;> split_ifs at * <;> omega
    have hmatch : ∀ j : Fin 2, cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G.induce (U j : Set V) :=
      fun j ↦ by
        have hle := fuBound_ge_n_case22 hn (hk_pos j) (hu_both j)
        have hcard_coe : Fintype.card (U j : Set V) = 4 * k_fn j + u_fn j := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hU_eq j]
        exact cliqueUnion_const_isContained_of_le hle
          (cliqueUnion_two_isContained_of_not_four_compl hcard_coe (hnoC j))
    exact hnoG (cliqueUnion_four_of_two_cliqueUnion_two hdisjU (hadjU 0 1 (by decide))
      (hmatch 0) (hmatch 1))

private lemma connectedEdgeRamseyNumber₂_cliqueUnion_four_le {n : ℕ} (hn : 2 ≤ n)
    (h23 : n = 2 → edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 4))
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ 23) :
    connectedEdgeRamseyNumber₂
        (cliqueUnion (fun _ : Fin n ↦ 4)) (cliqueUnion (fun _ : Fin n ↦ 4)) ≤
      13 * n - 3 := by
  rw [connectedEdgeRamseyNumber₂_le_iff_forall_or_compl]
  set N := 13 * n - 3
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  intro G
  by_contra! hno
  rcases hno with ⟨hnoG_ext, hnoGc_ext⟩
  wlog hGconn : G.Connected generalizing G
  · rcases connected_or_compl_connected G with hG | hGc
    · exact this G hnoG_ext hnoGc_ext hG
    · exact this Gᶜ hnoGc_ext (by rwa [compl_compl]) hGc
  have hnoG : ¬ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ G :=
    fun h ↦ hnoG_ext ((hasConnectedExtension_iff_isContained_of_connected hGconn _).mpr h)
  let M : ℕ := 3 * n - 4 + (n - 1) / 4
  have hM_pos : 1 ≤ M := by omega
  have hM_card : (M - 1) * 4 + cliqueRamsey 4 4 ≤ Nat.card (Fin N) := by
    rw [cliqueRamsey_four_four, Nat.card_eq_fintype_card, Fintype.card_fin]
    dsimp only [M, N]
    omega
  obtain ⟨a, b_init, hab, ha_cont, hb_cont⟩ :=
    exists_monochromatic_cliqueUnion_of_card_ge G hM_pos hM_card
  have ha_lt : a < n := by
    by_contra! hle
    exact hnoG (cliqueUnion_const_isContained_of_le hle ha_cont)
  have hb_ge : 2 * n - 3 + (n - 1) / 4 ≤ b_init := by
    dsimp only [M] at hab
    omega
  let k : ℕ := maxCliquePacking Gᶜ 4
  have hk_ge : 2 * n - 3 + (n - 1) / 4 ≤ k :=
    hb_ge.trans (le_maxCliquePacking (by decide) hb_cont)
  have hk2 : 2 ≤ k := by
    by_cases hn2 : n = 2
    · subst hn2
      by_contra! hk_lt
      have hk1 : k ≤ 1 := by omega
      have hno2 : ¬ cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := fun h ↦ by
        have := (le_maxCliquePacking (by decide) h : 2 ≤ k)
        omega
      have hR23 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 4))
          (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ Nat.card (Fin N) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        exact (h23 rfl).trans (by dsimp only [N]; omega)
      exact (isContained_or_compl_of_edgeRamseyNumber₂_le (G := G) hR23).elim hnoG hno2
    · have : 3 ≤ n := by omega
      omega
  classical
  let w : Gᶜ.ConnectedComponent → ℕ := fun C ↦ maxCliquePacking (Gᶜ.induce C.supp) 4
  let S₀ : Finset Gᶜ.ConnectedComponent := Finset.univ.filter fun C ↦ 1 ≤ w C
  let V' : Finset Gᶜ.ConnectedComponent := Finset.univ \ S₀
  have hS₀_V' : Disjoint S₀ V' :=
    Finset.disjoint_left.mpr fun C hC hV ↦ (Finset.mem_sdiff.mp hV).2 hC
  have hcover_S₀V' : ∀ C : Gᶜ.ConnectedComponent, C ∈ S₀ ∨ C ∈ V' := fun C ↦ by
    by_cases hC : C ∈ S₀
    · exact Or.inl hC
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ C, hC⟩)
  have hV'_zero : ∀ C ∈ V', w C = 0 := fun C hC ↦ by
    have hnot := Finset.mem_filter.not.mp (Finset.mem_sdiff.mp hC).2
    have hnot1 : ¬ 1 ≤ w C := fun h1 ↦ hnot ⟨Finset.mem_univ C, h1⟩
    omega
  have hw_pos : ∀ C ∈ S₀, 1 ≤ w C := fun C hC ↦ (Finset.mem_filter.mp hC).2
  have hw_le : ∀ C ∈ S₀, w C ≤ n - 1 := fun C _ ↦ by
    by_contra! hlt
    have hC : cliqueUnion (fun _ : Fin n ↦ 4) ⊑ Gᶜ.induce C.supp :=
      cliqueUnion_const_isContained_of_le (by omega : n ≤ w C)
        (cliqueUnion_maxCliquePacking_isContained _ 4)
    exact hnoGc_ext ((hasConnectedExtension_iff_exists_connectedComponent Gᶜ _).mpr ⟨C, hC⟩)
  have hk_sum_S₀ : ∑ C ∈ S₀, w C = k := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun C : Gᶜ.ConnectedComponent ↦ 1 ≤ w C) (f := w)
    have hzero : ∑ C ∈ Finset.univ.filter (fun C : Gᶜ.ConnectedComponent ↦ ¬ 1 ≤ w C), w C = 0 :=
      Finset.sum_eq_zero fun C hC ↦ by
        have := (Finset.mem_filter.mp hC).2
        omega
    change ∑ C ∈ S₀, w C = maxCliquePacking Gᶜ 4
    rw [maxCliquePacking_eq_sum_connectedComponent Gᶜ (by decide)]
    have hsum_eq : (∑ C ∈ S₀, w C) = ∑ C : Gᶜ.ConnectedComponent, w C := by
      rw [← hsplit, hzero, add_zero]
    exact hsum_eq.trans (by congr!)
  let t : ℕ := S₀.card
  let eS : Fin t ≃ S₀ := (Finset.equivFin S₀).symm
  let w₀ : Fin t → ℕ := fun i ↦ w (eS i).1
  let σ : Fin t ≃ Fin t := Tuple.sortDesc w₀
  let c : Fin t → Gᶜ.ConnectedComponent := fun i ↦ (eS (σ i)).1
  have hc_inj : Function.Injective c := fun i j h ↦ σ.injective (eS.injective (Subtype.ext h))
  have hc_mem : ∀ i : Fin t, c i ∈ S₀ := fun i ↦ (eS (σ i)).2
  have hc_surj : ∀ C ∈ S₀, ∃ i : Fin t, c i = C := fun C hC ↦
    ⟨σ.symm (eS.symm ⟨C, hC⟩), by simp [c]⟩
  let a_seq : Fin t → ℕ := fun i ↦ w (c i)
  have ha_sum : ∑ i : Fin t, a_seq i = k := by
    have h1 : ∑ i : Fin t, a_seq i = ∑ i : Fin t, w₀ i := Equiv.sum_comp σ w₀
    have h2 : ∑ i : Fin t, w₀ i = ∑ x : S₀, w x.1 := Equiv.sum_comp eS (fun x : S₀ ↦ w x.1)
    rw [h1, h2, Finset.sum_coe_sort S₀ w, hk_sum_S₀]
  rcases exists_partition_three_or_two_sharp hn hk2 hk_ge ha_sum
      (fun i ↦ hw_le _ (hc_mem i)) (fun i ↦ hw_pos _ (hc_mem i))
      (Tuple.antitone_sortDesc w₀) with
    ⟨f, _, hf_ge⟩ | ⟨_, f, hf_surj, hf_ge, _, _, _, hk_le⟩
  · let P : Fin 3 → Finset Gᶜ.ConnectedComponent := fun j ↦
      (Finset.univ.filter fun i : Fin t ↦ f i = j).image c
    have hdisjP : Pairwise (fun j₁ j₂ ↦ Disjoint (P j₁) (P j₂)) := fun j₁ j₂ hj ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro C hC₁ hC₂
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨i₂, hi₂, hEq⟩ := Finset.mem_image.mp hC₂
      obtain rfl := hc_inj hEq
      exact hj ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hunionP : ∀ C, C ∈ S₀ ↔ ∃ j : Fin 3, C ∈ P j := fun C ↦ by
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hC
        obtain ⟨i, rfl⟩ := hc_surj C hC
        exact ⟨f i, i, rfl, rfl⟩
      · rintro ⟨_, i, _, rfl⟩
        exact hc_mem i
    have hk_part : ∀ j : Fin 3, (n + 3) / 4 ≤ ∑ C ∈ P j, w C := fun j ↦ by
      have himg : ∑ C ∈ P j, w C =
          ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ f i = j), a_seq i :=
        Finset.sum_image (fun i₁ _ i₂ _ hEq ↦ hc_inj hEq)
      rw [himg]
      exact hf_ge j
    exact main_case_one hn (Fintype.card_fin N) hnoG S₀ V' hS₀_V' hcover_S₀V' hV'_zero
      hw_le hdisjP hunionP hk_part
  · let P : Fin 2 → Finset Gᶜ.ConnectedComponent := fun j ↦
      (Finset.univ.filter fun i : Fin t ↦ f i = j).image c
    have hdisjP : Pairwise (fun j₁ j₂ ↦ Disjoint (P j₁) (P j₂)) := fun j₁ j₂ hj ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro C hC₁ hC₂
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨i₂, hi₂, hEq⟩ := Finset.mem_image.mp hC₂
      obtain rfl := hc_inj hEq
      exact hj ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hunionP : ∀ C, C ∈ S₀ ↔ ∃ j : Fin 2, C ∈ P j := fun C ↦ by
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hC
        obtain ⟨i, rfl⟩ := hc_surj C hC
        exact ⟨f i, i, rfl, rfl⟩
      · rintro ⟨_, i, _, rfl⟩
        exact hc_mem i
    let k_fn : Fin 2 → ℕ := fun j ↦ ∑ C ∈ P j, w C
    have hk_pos_fn : ∀ j : Fin 2, 1 ≤ k_fn j := fun j ↦ by
      obtain ⟨i, hi⟩ := hf_surj j
      have hCi : c i ∈ P j := Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      exact (hw_pos _ (hc_mem i)).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hCi)
    have hk_ge_fn : ∀ j : Fin 2, n - 2 ≤ k_fn j := fun j ↦ by
      have himg : k_fn j =
          ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ f i = j), a_seq i :=
        Finset.sum_image (fun i₁ _ i₂ _ hEq ↦ hc_inj hEq)
      rw [himg]
      exact hf_ge j
    have hk_sum_fn : k_fn 0 + k_fn 1 = k := by
      have hbi : Finset.univ.biUnion P = S₀ := by
        ext C
        simpa [Finset.mem_biUnion] using (hunionP C).symm
      have hsumP :=
        Finset.sum_biUnion (s := Finset.univ) (t := P) (f := w) (fun j₁ _ j₂ _ hj ↦ hdisjP hj)
      rw [hbi, hk_sum_S₀, Fin.sum_univ_two] at hsumP
      exact hsumP.symm
    exact main_case_two hn (Fintype.card_fin N) hnoG S₀ V' hS₀_V' hcover_S₀V' hV'_zero
      hdisjP hunionP (fun _ ↦ rfl) hk_pos_fn hk_ge_fn hk_sum_fn hk_le

end MainHelpers

/-! ### 3. Main Theorems and `[Nontrivial]` Witness -/

section MainTheorems

/-- Consistency between `SimpleGraph.edgeRamseyNumber (fun _ : Fin 2 ↦ H)` and
`SimpleGraph.edgeRamseyNumber₂ H H` for finite simple graphs `H`. -/
theorem edgeRamseyNumber_fin_two_const {W : Type*} [Finite W] (H : SimpleGraph W) :
    edgeRamseyNumber (fun _ : Fin 2 ↦ H) = edgeRamseyNumber₂ H H := by
  apply le_antisymm
  · rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
    intro C
    rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_edgeRamseyNumber₂ H H) C with h0 | h1
    exacts [⟨0, h0⟩, ⟨1, h1⟩]
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]
    intro C
    obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp
      (isEdgeRamsey_top_edgeRamseyNumber (fun _ : Fin 2 ↦ H)) C
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]

/-- Exact two-color connected Ramsey number of `n` disjoint `4`-cliques for `3 ≤ n`
(`connectedEdgeRamseyNumber₂` form):
$$R(c(n K_4), c(n K_4)) = 13n - 3.$$ -/
theorem connectedEdgeRamseyNumber₂_cliqueUnion_four {n : ℕ} (hn : 3 ≤ n) :
    connectedEdgeRamseyNumber₂
        (cliqueUnion (fun _ : Fin n ↦ 4)) (cliqueUnion (fun _ : Fin n ↦ 4)) =
      13 * n - 3 := by
  have hlb : 13 * n - 3 ≤ connectedEdgeRamseyNumber₂
      (cliqueUnion (fun _ : Fin n ↦ 4)) (cliqueUnion (fun _ : Fin n ↦ 4)) := by
    have h := le_connectedEdgeRamseyNumber₂_cliqueUnion (r := 4) (n := n) (by decide) (by omega)
    simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] using
      (show 13 * n - 3 = (4 ^ 2 - 4 + 1) * n - 4 + 1 by omega) ▸ h
  exact le_antisymm
    (connectedEdgeRamseyNumber₂_cliqueUnion_four_le (by omega) (fun h2 ↦ by omega)) hlb

/-- Exact two-color diagonal connected Ramsey number of `n` disjoint `4`-cliques for `3 ≤ n`
(`connectedMulticolorRamsey 2` form):
$$R_2\bigl(c(n K_4)\bigr) = 13n - 3.$$ -/
theorem connectedMulticolorRamsey_two_cliqueUnion_four {n : ℕ} (hn : 3 ≤ n) :
    connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin n ↦ 4)) = 13 * n - 3 := by
  rw [connectedMulticolorRamsey_two]
  exact connectedEdgeRamseyNumber₂_cliqueUnion_four hn

/-- Conditional `n = 2` evaluation (`connectedEdgeRamseyNumber₂` form): if `R_2(2 K_4) ≤ 23`, then
`R(c(2 K_4), c(2 K_4)) = 23`. -/
theorem connectedEdgeRamseyNumber₂_cliqueUnion_four_two_of_le
    (h23 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 4))
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ 23) :
    connectedEdgeRamseyNumber₂
        (cliqueUnion (fun _ : Fin 2 ↦ 4)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) =
      23 := by
  have hlb : 23 ≤ connectedEdgeRamseyNumber₂
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) := by
    simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using
      le_connectedEdgeRamseyNumber₂_cliqueUnion (r := 4) (n := 2) (by decide) (by decide)
  exact le_antisymm (connectedEdgeRamseyNumber₂_cliqueUnion_four_le le_rfl (fun _ ↦ h23)) hlb

/-- Conditional `n = 2` evaluation (`connectedMulticolorRamsey 2` form): if `R_2(2 K_4) ≤ 23`,
then `R_2(c(2 K_4)) = 23`. -/
theorem connectedMulticolorRamsey_two_cliqueUnion_four_two_of_le
    (h23 : edgeRamseyNumber (fun _ : Fin 2 ↦ cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ 23) :
    connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 23 := by
  rw [edgeRamseyNumber_fin_two_const] at h23
  rw [connectedMulticolorRamsey_two]
  exact connectedEdgeRamseyNumber₂_cliqueUnion_four_two_of_le h23

/-- Combined main evaluation (`connectedEdgeRamseyNumber₂` form): `R_2(c(n K_4)) = 13n - 3`
for all `n ≥ 3`, and if `R_2(2 K_4) ≤ 23` then `R_2(c(2 K_4)) = 23`. -/
theorem connectedEdgeRamseyNumber₂_cliqueUnion_four_main :
    (∀ n : ℕ, 3 ≤ n →
      connectedEdgeRamseyNumber₂
          (cliqueUnion (fun _ : Fin n ↦ 4)) (cliqueUnion (fun _ : Fin n ↦ 4)) =
        13 * n - 3) ∧
    (edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 4))
        (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ 23 →
      connectedEdgeRamseyNumber₂
          (cliqueUnion (fun _ : Fin 2 ↦ 4)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 23) :=
  ⟨fun _ hn ↦ connectedEdgeRamseyNumber₂_cliqueUnion_four hn,
    connectedEdgeRamseyNumber₂_cliqueUnion_four_two_of_le⟩

/-- Combined main evaluation (`connectedMulticolorRamsey 2` form): `R_2(c(n K_4)) = 13n - 3`
for all `n ≥ 3`, and if `R_2(2 K_4) ≤ 23` then `R_2(c(2 K_4)) = 23`. -/
theorem connectedMulticolorRamsey_two_cliqueUnion_four_main :
    (∀ n : ℕ, 3 ≤ n →
      connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin n ↦ 4)) = 13 * n - 3) ∧
    (edgeRamseyNumber (fun _ : Fin 2 ↦ cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ 23 →
      connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 23) :=
  ⟨fun _ hn ↦ connectedMulticolorRamsey_two_cliqueUnion_four hn,
    connectedMulticolorRamsey_two_cliqueUnion_four_two_of_le⟩

/-- Concrete `[Nontrivial]` threshold separation witness at the boundary `n = 3` (`N = 36`):
evaluates `connectedMulticolorRamsey 2 (3 K_4) = 36` and separates `(⊤ : SimpleGraph (Fin 36))`
from `(⊤ : SimpleGraph (Fin 35))` under `SimpleGraph.IsConnectedEdgeRamsey`. -/
theorem exists_nontrivial_connectedFourClique_witness :
    Nontrivial (Fin 36) ∧
      connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin 3 ↦ 4)) = 36 ∧
      (⊤ : SimpleGraph (Fin 36)).IsConnectedEdgeRamsey
        (fun _ : Fin 2 ↦ cliqueUnion (fun _ : Fin 3 ↦ 4)) ∧
      ¬ (⊤ : SimpleGraph (Fin 35)).IsConnectedEdgeRamsey
        (fun _ : Fin 2 ↦ cliqueUnion (fun _ : Fin 3 ↦ 4)) := by
  have h36 : connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin 3 ↦ 4)) = 36 := by
    simpa only [Nat.reduceMul, Nat.reduceSub] using
      connectedMulticolorRamsey_two_cliqueUnion_four (n := 3) (by decide)
  refine ⟨inferInstance, h36, ?_, ?_⟩
  · exact connectedEdgeRamseyNumber_le_iff.mp
      (le_of_eq (by simpa [connectedMulticolorRamsey_def] using h36))
  · intro h35
    rw [← connectedEdgeRamseyNumber_le_iff, ← connectedMulticolorRamsey_def, h36] at h35
    omega

end MainTheorems

end Papers.arxiv_2306_08412
