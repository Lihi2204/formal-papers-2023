module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozsef Solymosi, "Wickets in 3-uniform
   hypergraphs", arXiv:2305.01193, https://arxiv.org/abs/2305.01193, DOI:
   https://doi.org/10.1016/j.disc.2024.114029. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.InducedMatching
public import PaperLib.Combinatorics.ExtremalGraphTheory.SixThreeDensity
public import Papers.arxiv_2305_01193.FirstProof
public import Papers.arxiv_2305_01193.SecondProof

/-!
# Paper-Namespace Recalls of Compiled Definitions, Conjectures, and Auxiliary Theorems

This module recalls, strictly inside `namespace Papers.arxiv_2305_01193`, every compiled
definition, conjecture, and auxiliary theorem stated in
`main.tex` (`arXiv:2305.01193v1`) that was upstreamed to
`PaperLib`, together with the `=o(n^2)` asymptotic formulations of the two unavoidable
hypergraph pairs from the Abstract and Section 3:

- Section 1 (`main.tex:63–65`): linear hypergraph (`IsLinearHypergraph`).
- Section 1 (`main.tex:74–81`): Brown–Erdős–Sós conjecture
  (`BrownErdosSosConjecture`, `BrownErdosSosConjectureAt`, `LinearBrownErdosSosConjectureAt`),
  its Ruzsa–Szemerédi `ℓ = 3` base case (`brownErdosSosConjectureAt_three`), and its reduction to
  linear hypergraphs (`brownErdosSosConjectureAt_iff_linear`,
  `brownErdosSosConjecture_iff_forall_linear`).
- Section 1 (`main.tex:85–87`): linear Turán numbers `linearExtremalNumber` (`ex_L(n, F)`) and
  `linearTuranNumber`.
- Section 2 (`main.tex:121–124`): counterexample to the unguarded printed
  statement (`not_six_three_supersaturation_all_n`) and sharp repaired quantitative `(6, 3)`
  supersaturation (`exists_six_three_supersaturation`,
  `exists_six_three_supersaturation_of_isLinear`).
- Section 2 (`main.tex:130–132`): `2n`-vertex bipartite induced-matching bound
  (`bipartite_double_union_isInducedMatching_bound`).
- Section 2.2 (`main.tex:215–217`): edge-disjoint `K_4^{(3)}`
  supersaturation (`exists_tetrahedron3_supersaturation_of_edgeDisjoint`).
- Abstract (`main.tex:45`) & Section 3 (`main.tex:235–250`, Figs. `\label{First}`):
  `isLittleO_linearTuranNumber_firstUnavoidable_sq` and
  `isLittleO_linearTuranNumber_secondUnavoidable_sq`.

## Main declarations

- `Papers.arxiv_2305_01193.IsLinearHypergraph`
- `Papers.arxiv_2305_01193.BrownErdosSosConjectureAt`,
  `Papers.arxiv_2305_01193.LinearBrownErdosSosConjectureAt`,
  `Papers.arxiv_2305_01193.BrownErdosSosConjecture`,
  `Papers.arxiv_2305_01193.brownErdosSosConjectureAt_three`,
  `Papers.arxiv_2305_01193.brownErdosSosConjectureAt_iff_linear`,
  `Papers.arxiv_2305_01193.brownErdosSosConjecture_iff_forall_linear`
- `Papers.arxiv_2305_01193.linearTuranNumber`,
  `Papers.arxiv_2305_01193.linearExtremalNumber`
- `Papers.arxiv_2305_01193.not_six_three_supersaturation_all_n`,
  `Papers.arxiv_2305_01193.exists_six_three_supersaturation`,
  `Papers.arxiv_2305_01193.exists_six_three_supersaturation_of_isLinear`
- `Papers.arxiv_2305_01193.bipartite_double_union_isInducedMatching_bound`
- `Papers.arxiv_2305_01193.exists_tetrahedron3_supersaturation_of_edgeDisjoint`
- `Papers.arxiv_2305_01193.isLittleO_linearTuranNumber_firstUnavoidable_sq`,
  `Papers.arxiv_2305_01193.isLittleO_linearTuranNumber_secondUnavoidable_sq`

## Source correspondence

Corresponds 1-to-1 to compiled Section 1, Section 2, Abstract, and Section 3 of `main.tex`
(`arXiv:2305.01193v1`).

## Formalization Notes

See `README.md#formalization-notes` for Theorem `\label{63density}` (`main.tex:121–124`,
`not_six_three_supersaturation_all_n` and `exists_six_three_supersaturation`).
-/

public section

namespace Papers.arxiv_2305_01193

open Finset

/-! ### 1. Section 1 Definitions and Conjecture `\label{BES}` -/

/-- Section 1 Definition (`main.tex:63–65`): a `r`-uniform hypergraph is linear if any two distinct
edges intersect in at most one vertex. -/
public abbrev IsLinearHypergraph {r : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph r V) : Prop :=
  TauCeti.UniformHypergraph.IsLinear H

/-- Section 1 Conjecture `\label{BES}` (`main.tex:74–77`) at a fixed edge count `ℓ`: for every
`c > 0`, every sufficiently large `3`-uniform hypergraph with at least `c n ^ 2` edges contains a
`(ℓ + 3)`-vertex subset spanning at least `ℓ` edges. -/
public abbrev BrownErdosSosConjectureAt : ℕ → Prop :=
  TauCeti.UniformHypergraph.BrownErdosSosConjectureAt

/-- Linear-hypergraph form of Conjecture `\label{BES}` at edge count `ℓ` (`main.tex:79`). -/
public abbrev LinearBrownErdosSosConjectureAt : ℕ → Prop :=
  TauCeti.UniformHypergraph.LinearBrownErdosSosConjectureAt

/-- Section 1 Conjecture `\label{BES}` (`main.tex:74–77`): the full Brown–Erdős–Sós conjecture
for all `ℓ ≥ 3`. -/
public abbrev BrownErdosSosConjecture : Prop :=
  TauCeti.UniformHypergraph.BrownErdosSosConjecture

/-- Section 1 remark (`main.tex:81`): the `ℓ = 3` case of Conjecture `\label{BES}` (Ruzsa–Szemerédi
theorem). -/
public theorem brownErdosSosConjectureAt_three : BrownErdosSosConjectureAt 3 :=
  TauCeti.UniformHypergraph.brownErdosSosConjectureAt_three

/-- Section 1 remark (`main.tex:79`): at each `ℓ`, Conjecture `\label{BES}` is equivalent to its
restriction to linear `3`-uniform hypergraphs. -/
public theorem brownErdosSosConjectureAt_iff_linear {ℓ : ℕ} :
    BrownErdosSosConjectureAt ℓ ↔ LinearBrownErdosSosConjectureAt ℓ :=
  TauCeti.UniformHypergraph.brownErdosSosConjectureAt_iff_linear

/-- Section 1 remark (`main.tex:79`): full equivalence of Conjecture `\label{BES}` with its
linear-hypergraph formulation. -/
public theorem brownErdosSosConjecture_iff_forall_linear :
    BrownErdosSosConjecture ↔ ∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ → LinearBrownErdosSosConjectureAt ℓ :=
  TauCeti.UniformHypergraph.brownErdosSosConjecture_iff_forall_linear

/-- Section 1 Definition (`main.tex:85–87`): linear Turán number `ex_L(n, ℱ)` for a family `ℱ` of
forbidden `r`-uniform hypergraphs. -/
noncomputable abbrev linearTuranNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m))) (n : ℕ) : ℕ :=
  TauCeti.UniformHypergraph.linearTuranNumber r ℱ n

/-- Section 1 Definition (`main.tex:85–87`): linear Turán number `ex_L(n, F)` for a single
forbidden `r`-uniform hypergraph `F`. -/
noncomputable abbrev linearExtremalNumber {r : ℕ} {V : Type*} [Fintype V]
    (F : TauCeti.UniformHypergraph r V) (n : ℕ) : ℕ :=
  TauCeti.UniformHypergraph.linearExtremalNumber F n

/-! ### 2. Section 2 Auxiliary Theorems -/

/-- Erratum disproof for Theorem `\label{63density}` (`main.tex:121–124`, `arXiv:2305.01193v1`):
without a large-`n` threshold `N₀ ≤ n`, `K_3^{(3)}` violates the printed statement at `c = 1 / 9`.
-/
public theorem not_six_three_supersaturation_all_n :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (H : TauCeti.UniformHypergraph 3 (Fin n)),
      (1 / 9 : ℝ) * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      δ * (n : ℝ) ^ 3 ≤
        (#((univ : Finset (Fin n)).powersetCard 6 |>.filter
          fun S ↦ 3 ≤ #(H.induce S).edges) : ℝ) :=
  TauCeti.UniformHypergraph.not_six_three_supersaturation_all_n

/-- Sharp repaired Theorem `\label{63density}` (`main.tex:121–124`): quantitative Ruzsa–Szemerédi
`(6, 3)`-supersaturation with vertex-count threshold `N₀ ≤ |V|`. -/
public theorem exists_six_three_supersaturation.{u} {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : TauCeti.UniformHypergraph 3 V,
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      δ * (Fintype.card V : ℝ) ^ 3 ≤
        (#((univ : Finset V).powersetCard 6 |>.filter
          fun S ↦ 3 ≤ #(H.induce S).edges) : ℝ) :=
  TauCeti.UniformHypergraph.exists_six_three_supersaturation hc

/-- Linear-hypergraph specialization of Theorem `\label{63density}` (`main.tex:126`): every dense
linear `3`-uniform hypergraph contains at least `δ |V| ^ 3` canonical `(6, 3)`-configurations. -/
public theorem exists_six_three_supersaturation_of_isLinear.{u} {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : TauCeti.UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      δ * (Fintype.card V : ℝ) ^ 3 ≤ (#H.sixThreeSubsets : ℝ) :=
  TauCeti.UniformHypergraph.exists_six_three_supersaturation_of_isLinear hc

/-- Theorem `\label{matching}` (`main.tex:130–132`): a bipartite graph on `2n` vertices covered by
`n` induced matchings with at least `c n ^ 2` edges satisfies `n ≤ N₀(c)`. -/
public theorem bipartite_double_union_isInducedMatching_bound.{u, v} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] {ι : Type v} [Fintype ι]
      {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * n → Fintype.card ι = n → G.IsBipartite →
      ∀ (M : ι → Set (Sym2 V)), G.edgeSet ⊆ ⋃ i, M i →
      (∀ i, G.IsInducedMatching (M i)) →
      c * (n : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) → n ≤ N₀ :=
  SimpleGraph.bipartite_double_union_isInducedMatching_bound hc

/-- Theorem `\label{FranklRodl}` (`main.tex:215–217`): if a `3`-uniform hypergraph contains at
least `c |V| ^ 3` pairwise edge-disjoint `K_4^{(3)}` cliques, then it contains at least
`δ |V| ^ 4` cliques `K_4^{(3)}`. -/
public theorem exists_tetrahedron3_supersaturation_of_edgeDisjoint.{u} {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph 3 V)
        (𝒯 : Finset (Finset V)), 𝒯 ⊆ H.tetrahedraFinset →
        (𝒯 : Set (Finset V)).PairwiseDisjoint (fun T ↦ T.powersetCard 3) →
        c * (Fintype.card V : ℝ) ^ 3 ≤ (#𝒯 : ℝ) →
        δ * (Fintype.card V : ℝ) ^ 4 ≤ (#H.tetrahedraFinset : ℝ) :=
  TauCeti.UniformHypergraph.exists_tetrahedron3_supersaturation_of_edgeDisjoint hc

/-! ### 3. Little-`o` Sparsity for Both Unavoidable Pairs (Abstract & Section 3) -/

private lemma isLittleO_linearTuranNumber_sq_of_tendsto
    {ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph 3 (Fin m))}
    (htend : Filter.Tendsto (fun n : ℕ ↦ (linearTuranNumber 3 ℱ n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0)) :
    (fun n : ℕ ↦ (linearTuranNumber 3 ℱ n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.isLittleO_of_tendsto (fun n hn ↦ ?_) htend
  have hn0 : (n : ℝ) = 0 := sq_eq_zero_iff.mp hn
  have hn_nat : n = 0 := by exact_mod_cast hn0
  subst hn_nat
  have hz : linearTuranNumber 3 ℱ 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [linearTuranNumber, TauCeti.UniformHypergraph.linearTuranNumber_def]
    refine Finset.sup_le fun H _ ↦ ?_
    have hsub : H.edges ⊆ (univ : Finset (Fin 0)).powersetCard 3 := fun e he ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, H.edge_card e he⟩
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  simp [hz]

/-- Abstract (`main.tex:45`) & Section 3: forbidding both `firstUnavoidable`
(`14` vertices, `9` edges) and `firstUnavoidableMerged` (`13` vertices, `9` edges) forces
`ex_L(n, {firstUnavoidable, firstUnavoidableMerged}) = o(n ^ 2)`. -/
public theorem isLittleO_linearTuranNumber_firstUnavoidable_sq :
    (fun n : ℕ ↦
      (linearTuranNumber 3 ({⟨14, firstUnavoidable⟩, ⟨13, firstUnavoidableMerged⟩} :
        Set (Σ m : ℕ, TauCeti.UniformHypergraph 3 (Fin m))) n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isLittleO_linearTuranNumber_sq_of_tendsto tendsto_linearTuranNumber_firstUnavoidable_div_sq

/-- Abstract (`main.tex:45`) & Section 3: forbidding both `secondUnavoidable`
(`13` vertices, `9` edges) and `secondUnavoidableMerged` (`12` vertices, `9` edges) forces
`ex_L(n, {secondUnavoidable, secondUnavoidableMerged}) = o(n ^ 2)`. -/
public theorem isLittleO_linearTuranNumber_secondUnavoidable_sq :
    (fun n : ℕ ↦
      (linearTuranNumber 3 ({⟨13, secondUnavoidable⟩, ⟨12, secondUnavoidableMerged⟩} :
        Set (Σ m : ℕ, TauCeti.UniformHypergraph 3 (Fin m))) n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isLittleO_linearTuranNumber_sq_of_tendsto tendsto_linearTuranNumber_secondUnavoidable_div_sq

end Papers.arxiv_2305_01193
