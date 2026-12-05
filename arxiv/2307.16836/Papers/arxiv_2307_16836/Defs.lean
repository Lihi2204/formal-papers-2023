module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Sierra, Daphne Der-Fen Liu, Jessica
   Toy, "Antimagic Labelings of Forests", arXiv:2307.16836, https://arxiv.org/abs/2307.16836.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.OneSubdivision
public import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.Partition
public import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.RootedLabeling
public import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.Trees
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions, Zero-Sum Partition Method, and Background Theorems (`arXiv:2307.16836`)

This module formalizes Sections 1, 2, and 4 of Johnny Sierra, Daphne Der-Fen Liu, and Jessica Toy,
*Antimagic Labelings of Forests* (`arXiv:2307.16836`), on canonical `SimpleGraph` carriers:

- **Section 1 (Introduction)**: vertex-sums `\phi_f(u)` (`vertexSum`), magic labelings
  (`IsMagicLabeling`, `IsMagic`) together with the `3 × 3` magic square and magic labeling of
  `K_{3,3}` (Figure 1, `\label{fig:magic}`), antimagic labelings (`IsAntimagicLabeling`,
  `IsAntimagic`, `\label{def:antimagic}`), non-antimagicness of `K_2` (`not_isAntimagic_k2`),
  the Hartsfield–Ringel conjecture (`hartsfieldRingelConjecture`), and the Kaplan–Lev–Roditty and
  Liang–Wong–Zhu antimagic tree theorem (`tree_isAntimagic_of_ncard_degree_two_le_one`,
  `\label{thm}`).
- **Section 2 (The Zero-Sum Partition Method)**: the two-row matrix and elementary `A`-, `B`-,
  and `C`-sets (`lemma_zerosum`, `\label{lem:zerosum}`), the concrete `s = 5, l = 2, k = 22`
  example (`example_2_2_sets`, `\label{example}`), the general zero-sum interval partition
  (`corollary_part`, `\label{cor:part}`), oriented rooted tree definitions (`incomingEdge`,
  `outgoingEdges`, `outDegree`, `equation_1_sum_outDegree`, `IsZeroSumLabeling`), even-edge
  zero-sum antimagic trees (`proposition_even_tree_zeroSum_antimagic`, `\label{prop}`), and the
  concrete `22`-edge zero-sum antimagic tree of Figure 7
  (`fig7_isZeroSumLabeling_and_isAntimagicLabeling`, `\label{fig:compatLabel}`).
- **Section 4 (Future Study)**: the Liang–Wong–Zhu `1`-subdivision theorem for degree-`2`-free
  trees (`theorem_oneSubdivision_tree_antimagic`) and the open question on `1`-subdivisions of
  forests without degree-`2` vertices or `K_2` components (`SubdivisionForestQuestion`).

## Main declarations

- `Papers.arxiv_2307_16836.vertexSum`, `Papers.arxiv_2307_16836.IsMagicLabeling`,
  `Papers.arxiv_2307_16836.IsMagic`, `Papers.arxiv_2307_16836.loShuMagicSquare`,
  `Papers.arxiv_2307_16836.k33MagicLabeling`, `Papers.arxiv_2307_16836.isMagic_k33`
- `Papers.arxiv_2307_16836.IsAntimagicLabeling`, `Papers.arxiv_2307_16836.IsAntimagic`,
  `Papers.arxiv_2307_16836.not_isAntimagic_k2`,
  `Papers.arxiv_2307_16836.hartsfieldRingelConjecture`,
  `Papers.arxiv_2307_16836.tree_isAntimagic_of_ncard_degree_two_le_one`
- `Papers.arxiv_2307_16836.lemma_zerosum`, `Papers.arxiv_2307_16836.example_2_2_sets`,
  `Papers.arxiv_2307_16836.corollary_part`,
  `Papers.arxiv_2307_16836.proposition_even_tree_zeroSum_antimagic`,
  `Papers.arxiv_2307_16836.fig7_isZeroSumLabeling_and_isAntimagicLabeling`
- `Papers.arxiv_2307_16836.theorem_oneSubdivision_tree_antimagic`,
  `Papers.arxiv_2307_16836.SubdivisionForestQuestion`

## Source correspondence

Corresponds to `main.tex` (Sections 1, 2, and 4) and included
figures `magic.tex` (`\label{fig:magic}`), `step2.tex` (`\label{fig:step1}`), `step3a.tex`
(`\label{fig:step2}`), `step4a.tex` (`\label{fig:step3}`), `cstep.tex` (`\label{fig:step4}`),
`covering.tex` (`\label{fig:covering}`), and `antimagic_tree_example.tex`
(`\label{fig:compatLabel}`).
-/

@[expose] public section

namespace Papers.arxiv_2307_16836

open SimpleGraph

/-! ### 1. Section 1: Vertex-Sums, Magic & Antimagic Labelings, and Trees -/

section Section1

variable {V : Type*}

/-- Vertex-sum `\phi_f(u) = \sum_{e \in E(u)} f(e)` of a vertex `u` under an edge labeling
`f : G.EdgeLabeling ℕ` (`\label{defn}`). -/
noncomputable def vertexSum (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) (u : V) : ℕ :=
  G.inducedWeight f u

lemma vertexSum_def (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) (u : V) :
    vertexSum G f u = G.inducedWeight f u := rfl

@[simp]
lemma vertexSum_eq_inducedWeight (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) (u : V) :
    vertexSum G f u = G.inducedWeight f u := rfl

/-- A magic labeling of a finite-edge simple graph `G`: every edge receives a positive integer
label `1 ≤ f e` and all vertices have identical vertex-sum (`\label{fig:magic}`). -/
def IsMagicLabeling (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) : Prop :=
  (∀ e : G.edgeSet, 1 ≤ f e) ∧ ∀ u v : V, vertexSum G f u = vertexSum G f v

lemma isMagicLabeling_def (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) :
    IsMagicLabeling G f =
      ((∀ e : G.edgeSet, 1 ≤ f e) ∧ ∀ u v : V, vertexSum G f u = vertexSum G f v) := rfl

@[simp]
lemma isMagicLabeling_iff (G : SimpleGraph V) [Finite G.edgeSet] {f : G.EdgeLabeling ℕ} :
    IsMagicLabeling G f ↔
      (∀ e : G.edgeSet, 1 ≤ f e) ∧ ∀ u v : V, vertexSum G f u = vertexSum G f v := Iff.rfl

/-- A graph `G` is magic if it admits a magic labeling (`\label{fig:magic}`). -/
def IsMagic (G : SimpleGraph V) [Finite G.edgeSet] : Prop :=
  ∃ f : G.EdgeLabeling ℕ, IsMagicLabeling G f

lemma isMagic_def (G : SimpleGraph V) [Finite G.edgeSet] :
    IsMagic G = ∃ f : G.EdgeLabeling ℕ, IsMagicLabeling G f := rfl

@[simp]
lemma isMagic_iff (G : SimpleGraph V) [Finite G.edgeSet] :
    IsMagic G ↔ ∃ f : G.EdgeLabeling ℕ, IsMagicLabeling G f := Iff.rfl

/-- The `3 × 3` Lo Shu magic square from Figure 1 (`magic.tex`, `\label{fig:magic}`). -/
def loShuMagicSquare : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 | 0, 1 => 7 | 0, 2 => 6
    | 1, 0 => 9 | 1, 1 => 5 | 1, 2 => 1
    | 2, 0 => 4 | 2, 1 => 3 | 2, 2 => 8

/-- Every row of `loShuMagicSquare` sums to `15`. -/
theorem loShuMagicSquare_row_sum (i : Fin 3) :
    ∑ j : Fin 3, loShuMagicSquare i j = 15 := by
  fin_cases i <;> decide

/-- Every column of `loShuMagicSquare` sums to `15`. -/
theorem loShuMagicSquare_col_sum (j : Fin 3) :
    ∑ i : Fin 3, loShuMagicSquare i j = 15 := by
  fin_cases j <;> decide

/-- The main diagonal of `loShuMagicSquare` sums to `15`. -/
theorem loShuMagicSquare_diag_sum :
    ∑ i : Fin 3, loShuMagicSquare i i = 15 := by
  decide

/-- The back-main diagonal of `loShuMagicSquare` sums to `15`. -/
theorem loShuMagicSquare_antiDiag_sum :
    ∑ i : Fin 3, loShuMagicSquare i (Fin.rev i) = 15 := by
  decide

/-- Auxiliary symmetric function on `Sym2 (Fin 3 ⊕ Fin 3)` assigning `loShuMagicSquare i j`
to `{.inl i, .inr j}`. -/
def k33LabelFn : Sym2 (Fin 3 ⊕ Fin 3) → ℕ :=
  Sym2.lift ⟨fun x y ↦
    match x, y with
    | .inl i, .inr j => loShuMagicSquare i j
    | .inr j, .inl i => loShuMagicSquare i j
    | _, _ => 0,
    fun x y ↦ by cases x <;> cases y <;> rfl⟩

/-- Magic edge labeling of `K_{3,3}` (`completeBipartiteGraph (Fin 3) (Fin 3)`) induced by
`loShuMagicSquare` (`magic.tex`, `\label{fig:magic}`). -/
def k33MagicLabeling : (completeBipartiteGraph (Fin 3) (Fin 3)).EdgeLabeling ℕ :=
  fun e ↦ k33LabelFn e.1

/-- `k33MagicLabeling` is a magic labeling of `K_{3,3}` with uniform vertex-sum `15`
(`magic.tex`, `\label{fig:magic}`). -/
theorem isMagicLabeling_k33MagicLabeling :
    IsMagicLabeling (completeBipartiteGraph (Fin 3) (Fin 3)) k33MagicLabeling := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun u v ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ x y =>
      have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y :=
        (completeBipartiteGraph (Fin 3) (Fin 3)).mem_edgeSet.mp he
      cases x with
      | inl i =>
        cases y with
        | inl i' => simp at hadj
        | inr j =>
          change 1 ≤ loShuMagicSquare i j
          fin_cases i <;> fin_cases j <;> decide
      | inr j =>
        cases y with
        | inl i =>
          change 1 ≤ loShuMagicSquare i j
          fin_cases i <;> fin_cases j <;> decide
        | inr j' => simp at hadj
  · have hsum : ∀ x : Fin 3 ⊕ Fin 3,
        vertexSum (completeBipartiteGraph (Fin 3) (Fin 3)) k33MagicLabeling x = 15 := by
      intro x
      rw [vertexSum_eq_inducedWeight, inducedWeight_def]
      cases x with
      | inl i =>
        let edgeOf : Fin 3 → (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet :=
          fun j ↦ ⟨s(.inl i, .inr j), by simp⟩
        have hsub :
            (Set.toFinite {e : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet |
              e.1 ∈ (completeBipartiteGraph (Fin 3) (Fin 3)).incidenceSet (.inl i)}).toFinset =
            (Finset.univ : Finset (Fin 3)).image edgeOf := by
          ext ⟨q, hq⟩
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
            true_and]
          induction q using Sym2.ind with
          | _ a b =>
            refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
            · have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b :=
                (completeBipartiteGraph (Fin 3) (Fin 3)).mem_edgeSet.mp hq
              cases a with
              | inl i₁ =>
                cases b with
                | inl i₂ => simp at hadj
                | inr j =>
                  rcases Sym2.mem_iff.mp h.2 with h1 | h2
                  · cases h1
                    exact ⟨j, rfl⟩
                  · cases h2
              | inr j =>
                cases b with
                | inl i₂ =>
                  rcases Sym2.mem_iff.mp h.2 with h1 | h2
                  · cases h1
                  · cases h2
                    exact ⟨j, Subtype.ext Sym2.eq_swap⟩
                | inr j₂ => simp at hadj
            · have hq' : s(.inl i, .inr j) = s(a, b) := congrArg Subtype.val hj
              refine ⟨hq, ?_⟩
              rw [← hq']
              exact Sym2.mem_mk_left (Sum.inl i) (Sum.inr j)
        have hinj : ∀ j₁ ∈ (Finset.univ : Finset (Fin 3)),
            ∀ j₂ ∈ (Finset.univ : Finset (Fin 3)), edgeOf j₁ = edgeOf j₂ → j₁ = j₂ := by
          intro j₁ _ j₂ _ h
          have hs : s((Sum.inl i : Fin 3 ⊕ Fin 3), Sum.inr j₁) = s(Sum.inl i, Sum.inr j₂) :=
            congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hs with ⟨_, h12⟩ | ⟨h1, _⟩
          · exact Sum.inr.inj h12
          · cases h1
        rw [hsub, Finset.sum_image (f := (k33MagicLabeling : _ → ℕ)) hinj]
        fin_cases i <;> decide
      | inr j =>
        let edgeOf : Fin 3 → (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet :=
          fun i ↦ ⟨s(.inr j, .inl i), by simp⟩
        have hsub :
            (Set.toFinite {e : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet |
              e.1 ∈ (completeBipartiteGraph (Fin 3) (Fin 3)).incidenceSet (.inr j)}).toFinset =
            (Finset.univ : Finset (Fin 3)).image edgeOf := by
          ext ⟨q, hq⟩
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ,
            true_and]
          induction q using Sym2.ind with
          | _ a b =>
            refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
            · have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b :=
                (completeBipartiteGraph (Fin 3) (Fin 3)).mem_edgeSet.mp hq
              cases a with
              | inl i =>
                cases b with
                | inl i₂ => simp at hadj
                | inr j₂ =>
                  rcases Sym2.mem_iff.mp h.2 with h1 | h2
                  · cases h1
                  · cases h2
                    exact ⟨i, Subtype.ext Sym2.eq_swap⟩
              | inr j₁ =>
                cases b with
                | inl i =>
                  rcases Sym2.mem_iff.mp h.2 with h1 | h2
                  · cases h1
                    exact ⟨i, rfl⟩
                  · cases h2
                | inr j₂ => simp at hadj
            · have hq' : s(.inr j, .inl i) = s(a, b) := congrArg Subtype.val hi
              refine ⟨hq, ?_⟩
              rw [← hq']
              exact Sym2.mem_mk_left (Sum.inr j) (Sum.inl i)
        have hinj : ∀ i₁ ∈ (Finset.univ : Finset (Fin 3)),
            ∀ i₂ ∈ (Finset.univ : Finset (Fin 3)), edgeOf i₁ = edgeOf i₂ → i₁ = i₂ := by
          intro i₁ _ i₂ _ h
          have hs : s((Sum.inr j : Fin 3 ⊕ Fin 3), Sum.inl i₁) = s(Sum.inr j, Sum.inl i₂) :=
            congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hs with ⟨_, h12⟩ | ⟨h1, _⟩
          · exact Sum.inl.inj h12
          · cases h1
        rw [hsub, Finset.sum_image (f := (k33MagicLabeling : _ → ℕ)) hinj]
        fin_cases j <;> decide
    rw [hsum u, hsum v]

/-- The complete bipartite graph `K_{3,3}` is magic (`\label{fig:magic}`). -/
theorem isMagic_k33 : IsMagic (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  ⟨k33MagicLabeling, isMagicLabeling_k33MagicLabeling⟩

/-- An antimagic labeling of a finite-edge graph `G` (`\label{def:antimagic}`): a bijection
`f : E(G) → [1, m]` with pairwise distinct vertex-sums `\phi_f(u) ≠ \phi_f(v)` for `u ≠ v`. -/
def IsAntimagicLabeling (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) : Prop :=
  G.IsAntimagicLabeling f

lemma isAntimagicLabeling_def (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) :
    IsAntimagicLabeling G f = G.IsAntimagicLabeling f := rfl

@[simp]
lemma isAntimagicLabeling_iff (G : SimpleGraph V) [Finite G.edgeSet] {f : G.EdgeLabeling ℕ} :
    IsAntimagicLabeling G f ↔
      Set.BijOn f Set.univ (Set.Icc 1 G.edgeSet.ncard) ∧
        ∀ u v : V, vertexSum G f u = vertexSum G f v → u = v := by
  rw [isAntimagicLabeling_def, SimpleGraph.isAntimagicLabeling_iff,
    SimpleGraph.isBijectiveEdgeLabeling_iff]
  rfl

/-- A simple graph `G` is antimagic if it admits an antimagic labeling (`\label{def:antimagic}`). -/
def IsAntimagic (G : SimpleGraph V) [Finite G.edgeSet] : Prop :=
  G.IsAntimagic

lemma isAntimagic_def (G : SimpleGraph V) [Finite G.edgeSet] :
    IsAntimagic G = G.IsAntimagic := rfl

@[simp]
lemma isAntimagic_iff (G : SimpleGraph V) [Finite G.edgeSet] :
    IsAntimagic G ↔ ∃ f : G.EdgeLabeling ℕ, IsAntimagicLabeling G f :=
  SimpleGraph.isAntimagic_iff

/-- `K_2` (`completeGraph (Fin 2)`) is not antimagic (Section 1). -/
theorem not_isAntimagic_k2 : ¬ IsAntimagic (completeGraph (Fin 2)) :=
  ZeroSumAntimagic.not_isAntimagic_completeGraph_fin_two

/-- The Hartsfield–Ringel conjecture (1990): every finite connected graph not isomorphic to `K_2`
is antimagic (Section 1). -/
def hartsfieldRingelConjecture : Prop :=
  SimpleGraph.HartsfieldRingelConjecture

/-- **Kaplan–Lev–Roditty (2009) & Liang–Wong–Zhu (2014) Antimagic Tree Theorem** (`\label{thm}`):
every finite tree `T ≠ K_2` with at most one vertex of degree `2` is antimagic. -/
theorem tree_isAntimagic_of_ncard_degree_two_le_one [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hK2 : ¬ Nonempty (T ≃g completeGraph (Fin 2)))
    (hdeg2 : {v : V | (T.neighborSet v).ncard = 2}.ncard ≤ 1) :
    IsAntimagic T :=
  hT.isAntimagic_of_ncard_degree_two_le_one hK2 hdeg2

end Section1

/-! ### 2. Section 2: The Zero-Sum Partition Method and Tree Example -/

section Section2

/-- Entry `a_{row, i}` of the `2 × (k / 2)` matrix `M` in Step 1 (`\label{lem:zerosum}`):
row `0` lists `1, ..., k / 2` and row `1` lists `k, ..., k / 2 + 1`. -/
def twoRowMatrixEntry (k : ℕ) (row : Fin 2) (i : ℕ) : ℕ :=
  Nat.zerosumMatrixEntry k row i

/-- Elementary `A`-sets `A_i = {i, l + s + i, k - (l + s + 2i) + 1}` in Step 3
(`\label{lem:zerosum}`). -/
def setA (s l i : ℕ) : Finset ℕ :=
  Nat.zerosumSetA s l i

/-- Elementary `B`-sets `B_i = {l + i, k - l - i + 1}` in Step 2 (`\label{lem:zerosum}`). -/
def setB (s l i : ℕ) : Finset ℕ :=
  Nat.zerosumSetB s l i

/-- Elementary `C`-sets `C_i = {k - i + 1, s + 3l + 1 - i, k - (s + 3l + 1 - 2i) + 1}` in Step 4
(`\label{lem:zerosum}`). -/
def setC (s l i : ℕ) : Finset ℕ :=
  Nat.zerosumSetC s l i

/-- Indexed family `Q_1, ..., Q_{s + 2l}` combining `A_1..A_l`, `B_1..B_s`, and `C_1..C_l`
(`\label{lem:zerosum}`). -/
def partitionBlock (s l i : ℕ) : Finset ℕ :=
  Nat.zerosumBlock s l i

/-- **Kaplan–Lev–Roditty Zero-Sum Block Partition** (`\label{lem:zerosum}`): for nonnegative
integers `s, l` and `k = 2s + 6l`, `[1, k]` partitions into pairwise disjoint subsets
`Q_1, ..., Q_{s + 2l}` where `Q_i` (`1 ≤ i ≤ l`) has size `3` and sum `k + 1`,
`Q_i` (`l + 1 ≤ i ≤ s + l`) has size `2` and sum `k + 1`, and
`Q_i` (`s + l + 1 ≤ i ≤ s + 2l`) has size `3` and sum `2(k + 1)`. -/
theorem lemma_zerosum (s l : ℕ) :
    let k := 2 * s + 6 * l
    (Set.Icc 1 (s + 2 * l)).PairwiseDisjoint (partitionBlock s l) ∧
    (Finset.Icc 1 (s + 2 * l)).biUnion (partitionBlock s l) = Finset.Icc 1 k ∧
    (∀ i ∈ Set.Icc 1 l,
      (partitionBlock s l i).card = 3 ∧ ∑ a ∈ partitionBlock s l i, a = k + 1) ∧
    (∀ i ∈ Set.Icc (1 + l) (s + l),
      (partitionBlock s l i).card = 2 ∧ ∑ a ∈ partitionBlock s l i, a = k + 1) ∧
    (∀ i ∈ Set.Icc (s + l + 1) (s + 2 * l),
      (partitionBlock s l i).card = 3 ∧ ∑ a ∈ partitionBlock s l i, a = 2 * (k + 1)) := by
  refine ⟨Nat.pairwiseDisjoint_zerosumBlock s l, Nat.biUnion_zerosumBlock s l, ?_, ?_, ?_⟩
  · rintro i ⟨hi₁, hi₂⟩
    rw [partitionBlock, Nat.zerosumBlock_of_le_left hi₁ hi₂]
    exact ⟨Nat.card_zerosumSetA (s := s) hi₁ hi₂, Nat.sum_zerosumSetA (s := s) hi₁ hi₂⟩
  · rintro i ⟨hi₁, hi₂⟩
    have hlt : l < i := by omega
    rw [partitionBlock, Nat.zerosumBlock_of_mem_B hlt hi₂]
    exact ⟨Nat.card_zerosumSetB (s := s) (l := l) (by omega),
      Nat.sum_zerosumSetB (s := s) (l := l) (by omega)⟩
  · rintro i ⟨hi₁, hi₂⟩
    have hlt : s + l < i := by omega
    rw [partitionBlock, Nat.zerosumBlock_of_mem_C hlt hi₂]
    exact ⟨Nat.card_zerosumSetC (s := s) (l := l) (by omega) (by omega),
      Nat.sum_zerosumSetC (s := s) (l := l) (by omega) (by omega)⟩

/-- Concrete verification of Example 2.2 (`\label{example}`, Figures 2–6): for `s = 5, l = 2`,
`k = 22`, the `A`-, `B`-, and `C`-sets match the explicit sets in the paper and partition
`[1, 22]`. -/
theorem example_2_2_sets :
    setA 5 2 1 = {1, 8, 14} ∧
    setA 5 2 2 = {2, 9, 12} ∧
    setB 5 2 1 = {3, 20} ∧
    setB 5 2 2 = {4, 19} ∧
    setB 5 2 3 = {5, 18} ∧
    setB 5 2 4 = {6, 17} ∧
    setB 5 2 5 = {7, 16} ∧
    setC 5 2 1 = {22, 11, 13} ∧
    setC 5 2 2 = {21, 10, 15} ∧
    (Finset.Icc 1 9).biUnion (partitionBlock 5 2) = Finset.Icc 1 22 :=
  ⟨Nat.zerosumSetA_five_two.1, Nat.zerosumSetA_five_two.2,
   Nat.zerosumSetB_five_two.1, Nat.zerosumSetB_five_two.2.1,
   Nat.zerosumSetB_five_two.2.2.1, Nat.zerosumSetB_five_two.2.2.2.1,
   Nat.zerosumSetB_five_two.2.2.2.2,
   Nat.zerosumSetC_five_two.1, Nat.zerosumSetC_five_two.2,
   Nat.biUnion_zerosumBlock_five_two⟩

/-- **Zero-Sum Interval Partition Corollary** (`\label{cor:part}`): for any partition
`k = r_1 + ... + r_t` of a positive integer `k` with `r_i ≥ 2` for `i ∈ [1, t]`, `[1, k]`
partitions into pairwise disjoint subsets `D_1, ..., D_t` with `|D_i| = r_i` and
`∑_{a ∈ D_i} a ≡ 0 (mod k')`, where `k' = k + 1` if `k` is even and `k' = k` if `k` is odd. -/
theorem corollary_part {t k : ℕ} {r : ℕ → ℕ} (hk_pos : 0 < k)
    (hk : ∑ i ∈ Finset.Icc 1 t, r i = k) (hr : ∀ i ∈ Set.Icc 1 t, 2 ≤ r i) :
    ∃ D : ℕ → Finset ℕ,
      (Set.Icc 1 t).PairwiseDisjoint D ∧
      (Finset.Icc 1 t).biUnion D = Finset.Icc 1 k ∧
      ∀ i ∈ Set.Icc 1 t,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % (if Even k then k + 1 else k) = 0 := by
  obtain ⟨D, hpd, hbi, hD⟩ := Nat.exists_zerosum_partition hk_pos hk hr
  refine ⟨D, hpd, hbi, fun i hi ↦ ⟨(hD i hi).1, ?_⟩⟩
  simpa only [Nat.zerosumModulus_def] using (hD i hi).2

/-- Incoming edge `e^v` from the parent of a non-root vertex `v ≠ o` in a rooted tree `(T, o)`
(`\label{def:edges}`). -/
noncomputable def incomingEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    {v : V} (hv : v ≠ o) : T.edgeSet :=
  hT.parentEdge o hv

/-- Set `E^+(v)` of outgoing edges from `v` to its children in a rooted tree `(T, o)`
(Definition 2.6). -/
def outgoingEdges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o v : V) : Set T.edgeSet :=
  hT.outEdgeSet o v

/-- Number `n_v = |E^+(v)|` of outgoing edges from `v` in `(T, o)` (Definition 2.6). -/
noncomputable def outDegree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o v : V) : ℕ :=
  hT.outDegree o v

/-- Equation (`\label{equ1}`): the total number of edges `m = |E(T)|` equals the sum of
`n_v` over all vertices `v` with `n_v ≥ 1`. -/
theorem equation_1_sum_outDegree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    ∑ v ∈ (Set.toFinite {v : V | 1 ≤ outDegree hT o v}).toFinset, outDegree hT o v =
      T.edgeSet.ncard :=
  hT.sum_outDegree_eq_ncard_edgeSet o

/-- Zero-sum labeling of a finite rooted tree `(T, o)` (Definition 2.7). -/
def IsZeroSumLabeling {V : Type*} {T : SimpleGraph V} [Finite T.edgeSet]
    (hT : T.IsTree) (o : V) (f : T.EdgeLabeling ℕ) : Prop :=
  hT.IsZeroSumLabeling o f

/-- **Even-Edge Zero-Sum Antimagic Tree Proposition** (`\label{prop}`): every finite tree `T`
with an even number of edges and at most one vertex of degree `2` admits a root `o` and a
zero-sum labeling `f` that is antimagic. -/
theorem proposition_even_tree_zeroSum_antimagic {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even T.edgeSet.ncard)
    (hdeg2 : {v : V | (T.neighborSet v).ncard = 2}.ncard ≤ 1) :
    ∃ (o : V) (f : T.EdgeLabeling ℕ), IsZeroSumLabeling hT o f ∧ IsAntimagicLabeling T f := by
  obtain ⟨o, f, hzs, ham⟩ := hT.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even heven hdeg2
  exact ⟨o, f, hzs, ham⟩

/-! #### Figure 7 (`antimagic_tree_example.tex`, `\label{fig:compatLabel}`): 23-Vertex Tree -/

/-- Parent map for the `23`-vertex, `22`-edge rooted tree of Figure 7 (`antimagic_tree_example.tex`,
`\label{fig:compatLabel}`), rooted at `0`. -/
def fig7Parent : Fin 23 → Fin 23
  | 0 => 0
  | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0
  | 6 => 1 | 7 => 1 | 8 => 1
  | 9 => 7 | 10 => 7 | 11 => 7 | 12 => 7 | 13 => 7 | 14 => 7 | 15 => 7
  | 16 => 5 | 17 => 5 | 18 => 5
  | 19 => 18 | 20 => 18 | 21 => 18 | 22 => 18
  | _ => 0

private lemma fig7Parent_iter (x : Fin 23) :
    ∃ k : ℕ, fig7Parent^[k] x = 0 := by
  refine ⟨3, ?_⟩
  fin_cases x <;> rfl

/-- The `23`-vertex, `22`-edge tree of Figure 7 (`antimagic_tree_example.tex`,
`\label{fig:compatLabel}`). -/
def fig7Tree : SimpleGraph (Fin 23) :=
  graphOfParentMap fig7Parent

/-- `fig7Tree` is a tree. -/
theorem isTree_fig7Tree : fig7Tree.IsTree :=
  isTree_graphOfParentMap rfl fig7Parent_iter

/-- Incoming parent-edge label of each non-root vertex in Figure 7
(`antimagic_tree_example.tex`, `\label{fig:compatLabel}`). -/
def fig7EdgeWeight : Fin 23 → ℕ
  | 0 => 0
  | 1 => 1 | 2 => 8 | 3 => 14 | 4 => 7 | 5 => 16
  | 6 => 2 | 7 => 9 | 8 => 12
  | 9 => 19 | 10 => 4 | 11 => 5 | 12 => 18 | 13 => 11 | 14 => 13 | 15 => 22
  | 16 => 10 | 17 => 15 | 18 => 21
  | 19 => 3 | 20 => 20 | 21 => 6 | 22 => 17
  | _ => 0

/-- Symmetric edge-label function on `Sym2 (Fin 23)` realizing Figure 7
(`antimagic_tree_example.tex`, `\label{fig:compatLabel}`). -/
def fig7LabelFn : Sym2 (Fin 23) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if fig7Parent u = v then fig7EdgeWeight u
    else if fig7Parent v = u then fig7EdgeWeight v
    else 0,
    fun u v ↦ by
      dsimp only
      split_ifs with h1 h2 h3
      · subst h1
        have h0 : u = 0 := by
          fin_cases u <;> first | rfl | (exfalso; revert h2; decide)
        subst h0
        rfl
      · rfl
      · rfl
      · rfl⟩

/-- The zero-sum antimagic edge labeling of `fig7Tree` from Figure 7
(`antimagic_tree_example.tex`, `\label{fig:compatLabel}`), built from Example 2.2 (`k = 22`). -/
def fig7Labeling : fig7Tree.EdgeLabeling ℕ :=
  fun e ↦ fig7LabelFn e.1

private def fig7Depth : Fin 23 → ℕ
  | 0 => 0
  | 1 | 2 | 3 | 4 | 5 => 1
  | 6 | 7 | 8 | 16 | 17 | 18 => 2
  | _ => 3

/-- `fig7Labeling` is a zero-sum labeling of `(fig7Tree, 0)` and an antimagic labeling of
`fig7Tree` (`\label{fig:compatLabel}`). -/
theorem fig7_isZeroSumLabeling_and_isAntimagicLabeling :
    IsZeroSumLabeling isTree_fig7Tree 0 fig7Labeling ∧
      IsAntimagicLabeling fig7Tree fig7Labeling := by
  classical
  have hcard : fig7Tree.edgeSet.ncard = 22 := by
    have h := isTree_fig7Tree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  have hedge_child : ∀ e : fig7Tree.edgeSet, ∃ x : Fin 23, x ≠ 0 ∧ e.1 = s(x, fig7Parent x) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : fig7Tree.Adj u v := fig7Tree.mem_edgeSet.mp he
      have hor : u ≠ v ∧ (fig7Parent u = v ∨ fig7Parent v = u) := hadj
      rcases hor with ⟨hne, h1 | h2⟩
      · have hu0 : u ≠ 0 := fun h0 ↦ hne (by subst h0; exact h1)
        exact ⟨u, hu0, by dsimp only; rw [h1]⟩
      · have hv0 : v ≠ 0 := fun h0 ↦ hne (by subst h0; exact h2.symm)
        refine ⟨v, hv0, ?_⟩
        change s(u, v) = s(v, fig7Parent v)
        rw [← h2]
        exact Sym2.eq_swap
  have hval_child : ∀ x : Fin 23, x ≠ 0 → fig7LabelFn s(x, fig7Parent x) = fig7EdgeWeight x := by
    intro x _
    dsimp only [fig7LabelFn, Sym2.lift_mk]
    rw [ite_eq_left]
    rfl
  have hwt_inj : ∀ x y : Fin 23, x ≠ 0 → y ≠ 0 → fig7EdgeWeight x = fig7EdgeWeight y → x = y := by
    intro x y hx hy heq
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact absurd rfl hx | exact absurd rfl hy | (exfalso; revert heq; decide)
  have hbij : fig7Tree.IsBijectiveEdgeLabeling fig7Labeling := by
    rw [SimpleGraph.isBijectiveEdgeLabeling_iff, hcard]
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨x, hx0, hxe⟩ := hedge_child e
      change fig7LabelFn e.1 ∈ Set.Icc 1 22
      rw [hxe, hval_child x hx0, Set.mem_Icc]
      fin_cases x <;> first | exact absurd rfl hx0 | decide
    · obtain ⟨x₁, hx₁, hxe₁⟩ := hedge_child e₁
      obtain ⟨x₂, hx₂, hxe₂⟩ := hedge_child e₂
      have heq' : fig7EdgeWeight x₁ = fig7EdgeWeight x₂ := by
        have h0 : fig7LabelFn e₁.1 = fig7LabelFn e₂.1 := heq
        rwa [hxe₁, hxe₂, hval_child x₁ hx₁, hval_child x₂ hx₂] at h0
      have hx12 : x₁ = x₂ := hwt_inj x₁ x₂ hx₁ hx₂ heq'
      apply Subtype.ext
      rw [hxe₁, hxe₂, hx12]
    · obtain ⟨hk1, hk22⟩ := hk
      have hvals : ∀ j : Fin 22, ∃ u : Fin 23, u ≠ 0 ∧ fig7EdgeWeight u = j.val + 1 := by
        intro j; fin_cases j <;> decide
      obtain ⟨u, hu0, hwu⟩ := hvals ⟨k - 1, by omega⟩
      have hadj : fig7Tree.Adj u (fig7Parent u) := by
        rw [fig7Tree, graphOfParentMap_adj]
        fin_cases u <;> first | exact absurd rfl hu0 | decide
      refine ⟨⟨s(u, fig7Parent u), fig7Tree.mem_edgeSet.mpr hadj⟩, Set.mem_univ _, ?_⟩
      change fig7LabelFn s(u, fig7Parent u) = k
      dsimp only at hwu
      rw [hval_child u hu0, hwu]
      omega
  have hwt_eq : ∀ u : Fin 23,
      fig7Tree.inducedWeight fig7Labeling u =
        ∑ v : Fin 23,
          if u ≠ v ∧ (fig7Parent u = v ∨ fig7Parent v = u) then fig7LabelFn s(u, v) else 0 := by
    intro u
    rw [inducedWeight_def]
    let adjB : Fin 23 → Bool := fun v ↦
      decide (u ≠ v) && (decide (fig7Parent u = v) || decide (fig7Parent v = u))
    let nbrs : Finset (Fin 23) := Finset.univ.filter (fun v : Fin 23 ↦ adjB v = true)
    let edgeOf : {v : Fin 23 // v ∈ nbrs} → fig7Tree.edgeSet :=
      fun v ↦ ⟨s(u, v.1), by
        have hv := (Finset.mem_filter.mp v.2).2
        simp only [adjB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
        rw [fig7Tree, mem_edgeSet, graphOfParentMap_adj]
        exact hv⟩
    have hsub :
        (Set.toFinite {e : fig7Tree.edgeSet | e.1 ∈ fig7Tree.incidenceSet u}).toFinset =
        nbrs.attach.image edgeOf := by
      ext e
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      rcases e with ⟨q, hq⟩
      induction q using Sym2.ind with
      | _ a b =>
        refine ⟨fun h ↦ ?_, fun ⟨v, hv, hve⟩ ↦ ?_⟩
        · have hadj : fig7Tree.Adj a b := fig7Tree.mem_edgeSet.mp hq
          dsimp only [fig7Tree] at hadj
          rw [graphOfParentMap_adj] at hadj
          rcases Sym2.mem_iff.mp h.2 with rfl | rfl
          · refine ⟨b, ?_, Subtype.ext rfl⟩
            simp [nbrs, adjB, hadj.1, hadj.2]
          · refine ⟨a, ?_, Subtype.ext Sym2.eq_swap⟩
            simp [nbrs, adjB, hadj.1.symm, hadj.2.symm]
        · have hq' : s(u, v) = s(a, b) := congrArg Subtype.val hve
          refine ⟨hq, ?_⟩
          change u ∈ s(a, b)
          rw [← hq']
          exact Sym2.mem_mk_left u v
    have hinj : ∀ v₁ ∈ nbrs.attach, ∀ v₂ ∈ nbrs.attach, edgeOf v₁ = edgeOf v₂ → v₁ = v₂ := by
      intro v₁ _ v₂ _ h
      have hs : s(u, v₁.1) = s(u, v₂.1) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨_, h12⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h12
      · exact Subtype.ext (h2.trans h1)
    rw [hsub, Finset.sum_image (f := (fig7Labeling : _ → ℕ)) hinj]
    dsimp only [fig7Labeling, edgeOf]
    rw [Finset.sum_attach nbrs (fun v ↦ fig7LabelFn s(u, v)), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp [nbrs, adjB]
  have hdepth_edge : ∀ a b : Fin 23, fig7Tree.Adj a b → fig7Depth b ≤ fig7Depth a + 1 := by
    intro a b hadj
    dsimp only [fig7Tree] at hadj
    rw [graphOfParentMap_adj] at hadj
    fin_cases a <;> fin_cases b <;> first | decide | (exfalso; revert hadj; decide)
  have hwalk_le : ∀ {a b : Fin 23} (w : fig7Tree.Walk a b),
      fig7Depth b ≤ fig7Depth a + w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have h1 := hdepth_edge x y hxy
      rw [Walk.length_cons]
      omega
  have hwalk_of_iter : ∀ (k : ℕ) (x : Fin 23), fig7Parent^[k] x = 0 →
      ∃ w : fig7Tree.Walk 0 x, w.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro x hx
      change x = 0 at hx
      subst hx
      exact ⟨Walk.nil, Nat.le_refl 0⟩
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply] at hx
      obtain ⟨w, hw⟩ := ih (fig7Parent x) hx
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨Walk.nil, Nat.zero_le _⟩
      · have hadj : fig7Tree.Adj (fig7Parent x) x := by
          rw [fig7Tree, graphOfParentMap_adj]
          fin_cases x <;> first | exact absurd rfl hx0 | decide
        exact ⟨w.concat hadj, by rw [Walk.length_concat]; omega⟩
  have hiter_depth : ∀ x : Fin 23, fig7Parent^[fig7Depth x] x = 0 := fun x ↦ by
    fin_cases x <;> rfl
  have hdist : ∀ x : Fin 23, fig7Tree.dist 0 x = fig7Depth x := by
    intro x
    obtain ⟨w₀, _, hw₀⟩ := (isTree_fig7Tree.connected 0 x).exists_path_of_dist
    have hle1 : fig7Depth x ≤ fig7Tree.dist 0 x := by
      have := hwalk_le w₀
      have hd0 : fig7Depth 0 = 0 := rfl
      omega
    obtain ⟨w₁, hw₁⟩ := hwalk_of_iter (fig7Depth x) x (hiter_depth x)
    have hle2 : fig7Tree.dist 0 x ≤ fig7Depth x := (dist_le w₁).trans hw₁
    omega
  have hzs : IsZeroSumLabeling isTree_fig7Tree 0 fig7Labeling := by
    rw [IsZeroSumLabeling, isTree_fig7Tree.isZeroSumLabeling_iff, hcard, ite_eq_left (by decide)]
    refine ⟨hbij, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · subst hv0
      have hroot := isTree_fig7Tree.inducedWeight_root_eq_sum_outEdgeFinset 0 fig7Labeling
      rw [← hroot, hwt_eq 0]
      decide
    · have hnon := isTree_fig7Tree.inducedWeight_ne_root_eq_parentEdge_add_sum_outEdgeFinset
        hv0 fig7Labeling
      have hp_val : fig7Labeling (isTree_fig7Tree.parentEdge 0 hv0) = fig7EdgeWeight v := by
        change fig7LabelFn s(isTree_fig7Tree.treeParent 0 v, v) = fig7EdgeWeight v
        have htp : isTree_fig7Tree.treeParent 0 v = fig7Parent v := by
          rw [isTree_fig7Tree.treeParent_eq_iff hv0, isTree_fig7Tree.isChild_iff_adj_and_dist_eq]
          refine ⟨?_, ?_⟩
          · rw [fig7Tree, graphOfParentMap_adj]
            fin_cases v <;> first | exact absurd rfl hv0 | decide
          · rw [hdist v, hdist (fig7Parent v)]
            fin_cases v <;> first | exact absurd rfl hv0 | decide
        rw [htp, Sym2.eq_swap, hval_child v hv0]
      have hsum_out :
          ∑ e ∈ isTree_fig7Tree.outEdgeFinset 0 v, fig7Labeling e =
            fig7Tree.inducedWeight fig7Labeling v - fig7EdgeWeight v := by
        omega
      rw [hsum_out, hwt_eq v]
      fin_cases v <;> first | exact absurd rfl hv0 | decide
  refine ⟨hzs, SimpleGraph.isAntimagicLabeling_iff.mpr ⟨hbij, fun u v huv ↦ ?_⟩⟩
  rw [hwt_eq u, hwt_eq v] at huv
  fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; revert huv; decide)

end Section2

/-! ### 3. Section 4: One-Subdivisions of Trees and Forest Question -/

section Section4

/-- **Liang–Wong–Zhu `1`-Subdivision Theorem** (Section 4): if `T` is a finite tree without
vertices of degree `2`, then its `1`-subdivision `T^*` (`T.oneSubdivision`) is antimagic. -/
theorem theorem_oneSubdivision_tree_antimagic {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) :
    IsAntimagic T.oneSubdivision :=
  hT.isAntimagic_oneSubdivision_of_forall_degree_ne_two hdeg2

/-- **Open Question** (Section 4, Question): for every finite forest `F` without a vertex of
degree `2` and without `K_2` as a connected component, is its `1`-subdivision `F^*`
(`F.oneSubdivision`) antimagic? -/
def SubdivisionForestQuestion : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
    F.IsAcyclic →
    (∀ v : Fin n, (F.neighborSet v).ncard ≠ 2) →
    (∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2))) →
    IsAntimagic F.oneSubdivision

end Section4

end Papers.arxiv_2307_16836
