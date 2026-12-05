module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, "Some new results concerning the valences
of (super) edge-magic graphs", arXiv:2306.15986 (v1), https://arxiv.org/abs/2306.15986v1. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_15986/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Extremal
public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Intervals

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Extremal Valences and Girth Obstructions for Super Edge-Magic Graphs

Formalization under standard Lean axioms of the preliminary characterizations and extremal bounds
together with the general valence-cardinality and girth theorems for super edge-magic simple graphs
in Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, *Some new results concerning the valences
of (super) edge-magic graphs* (`arXiv:2306.15986v1`).

All definitions and theorems are formulated universe-polymorphically on canonical Mathlib
`SimpleGraph V` carriers with `[Fintype V]` and no extra decidability typeclasses on public
signatures.

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_15986`:

- **Preliminary characterizations and extremal size bounds**:
  `isSuperEdgeMagic_iff_exists_consecutive_sums`,
  `exists_superEdgeMagicLabeling_of_consecutive_sums`,
  `ncard_edgeSet_le_two_mul_card_sub_three`,
  `ncard_edgeSet_le_two_mul_card_sub_three_of_nonempty`,
  `counterexample_extremal_size_small_card`, and `not_cliqueFree_three_of_extremal_size`.
- **Extremal valence counts for $|E(G)| = 2|V(G)| - 3$ and $|E(G)| = 2|V(G)| - 4$**:
  `superEdgeMagicValences_eq_singleton_of_size_two_mul_sub_three`,
  `superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_three`,
  `superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_three_egirth`, `pawGraph`,
  `pawGraph_two_valences_example`, `superEdgeMagicValences_eq_pair_of_size_two_mul_sub_four`,
  `superEdgeMagicValences_ncard_eq_two_of_size_two_mul_sub_four`, and
  `superEdgeMagicValences_ncard_eq_two_of_size_two_mul_sub_four_nonempty`.
- **Girth obstructions and valence uniqueness for $|E(G)| = 2|V(G)| - 5$**:
  `not_mem_superEdgeMagicValences_three_add_edge_add_vertex`,
  `not_isSuperEdgeMagicLabeling_three_add_edge_add_vertex`,
  `counterexample_size_two_mul_sub_five_egirth_ge_five`,
  `superEdgeMagicValences_eq_singleton_of_size_two_mul_sub_five_card_ge_five`,
  `superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_card_ge_five`, and
  `superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_girth_ge_five`.

## Source correspondence

Corresponds to Section 1 (lines 118–131, 211–226) and Section 2 (lines 228–338, 348–420) of
`valence_6_28_2023-arxiv.tex` (`arXiv:2306.15986v1`; the infinite
girth-$5$ family on lines 342–344 is formalized in `Papers/arxiv_2306_15986/GirthFiveFamily.lean`):
- `\label{trivial}` (lines 118–131): consecutive induced edge-sum characterization and unique
  extension to a super edge-magic labeling with valence $|V(G)| + |E(G)| + s$ and minimum sum
  $s = \gamma(G)$.
- Enomoto--Lladó--Nakamigawa--Ringel edge bound (lines 211–217) and Ichishima--Muntaner-Batle--
  Rius-Font extremal triangle theorem (lines 221–226).
- `\label{q=2p-3}` (lines 232–252): $|\sigma_G| = 1$ when $|E(G)| = 2|V(G)| - 3$ and $g(G) = 3$.
- Concrete $4$-vertex paw graph with $|E(G)| = 2|V(G)| - 4$ and complementary super edge-magic
  labelings $f, \overline{f}$ of valences $11$ and $12$ (lines 267–296, Figures 1–2).
- `\label{q=2p-4}` (lines 300–338): $|\sigma_G| = 2$ when $|E(G)| = 2|V(G)| - 4$.
- Uniqueness of super edge-magic valence ($|\sigma_G| = 1$) when $|E(G)| = 2|V(G)| - 5$ and
  $g(G) \ge 5$ (lines 348–379, Figure 3).
- Non-realizability of valence $3 + |E(G)| + |V(G)|$ when $|E(G)| \ge |V(G)|$ and $g(G) \ge 4$
  (lines 393–419).

## Formalization Notes

1. **Small-order boundary in the Section 1 triangle theorem (lines 221–226)**: On $|V(G)| = 2$,
   $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is super edge-magic with $|E(K_2)| = 1 = 2|V(K_2)| - 3$, and
   on $|V(G)| = 3$, $K_{1, 2} \cong P_3$ (`completeBipartiteGraph Unit (Fin 2)`) is super
   edge-magic with $|E(P_3)| = 2 = 2|V(P_3)| - 4$, yet both are triangle-free (`CliqueFree 3`;
   formalized in `counterexample_extremal_size_small_card`). Requiring $|V(G)| \ge 3$ when
   $|E(G)| = 2|V(G)| - 3$ and $|V(G)| \ge 4$ when $|E(G)| = 2|V(G)| - 4$ yields the sharp
   triangle-existence theorem (`not_cliqueFree_three_of_extremal_size`).
2. **Small acyclic boundary under extended girth in Section 2 (lines 348–351)**: Under the
   extended-girth convention $g(G) = +\infty$ for acyclic graphs (`5 ≤ G.egirth`), the claw
   $K_{1, 3}$ (`completeBipartiteGraph Unit (Fin 3)`) on $|V| = 4$ vertices has
   $|E| = 3 = 2|V| - 5$ and extended girth $\infty \ge 5$, yet $\sigma_{K_{1, 3}} = \{10, 12\}$ has
   cardinality $2$ (`counterexample_size_two_mul_sub_five_egirth_ge_five`). Requiring either
   $|V(G)| \ge 5$ with `5 ≤ G.egirth` or finite cycle girth `5 ≤ G.girth` yields $|\sigma_G| = 1$.
   See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_15986

open SimpleGraph

/-! ### 1. Preliminary Characterizations and Extremal Bounds -/

section Preliminaries

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Consecutive induced edge-sum characterization of super edge-magic graphs with nonempty edge
set: `G` is super edge-magic if and only if there exists a bijection `v : V → [1, |V|]` whose
induced edge sums form `|E(G)|` consecutive integers `[s, s + |E(G)| - 1]`. -/
theorem isSuperEdgeMagic_iff_exists_consecutive_sums (hne : G.edgeSet.Nonempty) :
    G.IsSuperEdgeMagic ↔
      ∃ (v : V → ℕ) (s : ℕ),
        Set.BijOn v Set.univ (Set.Icc 1 (Fintype.card V)) ∧
          G.inducedEdgeSums v = Set.Icc s (s + G.edgeSet.ncard - 1) :=
  G.isSuperEdgeMagic_iff_exists_consecutive hne

/-- When `G` has at least one edge and `v : V → ℕ` bijects `V` onto `[1, |V|]` with consecutive
induced edge sums `[s, s + |E(G)| - 1]`, the minimum sum `s` equals `G.lowCharacteristic v` and
`v` extends uniquely to a super edge-magic labeling `F` of valence `k = |V| + |E| + s` whose
induced edge sums form `[k - (|V| + |E|), k - (|V| + 1)]`. -/
theorem exists_superEdgeMagicLabeling_of_consecutive_sums {v : V → ℕ} {s : ℕ}
    (hne : G.edgeSet.Nonempty) (hf : Set.BijOn v Set.univ (Set.Icc 1 (Fintype.card V)))
    (hsums : G.inducedEdgeSums v = Set.Icc s (s + G.edgeSet.ncard - 1)) :
    s = G.lowCharacteristic v ∧
      ∃! F : V ⊕ G.edgeSet → ℕ,
        F ∘ .inl = v ∧
          G.IsSuperEdgeMagicLabeling F (Fintype.card V + G.edgeSet.ncard + s) ∧
          G.inducedEdgeSums (F ∘ .inl) =
            Set.Icc ((Fintype.card V + G.edgeSet.ncard + s) - (Fintype.card V + G.edgeSet.ncard))
              ((Fintype.card V + G.edgeSet.ncard + s) - (Fintype.card V + 1)) := by
  obtain ⟨F, ⟨hFv, hFm⟩, hFuniq⟩ :=
    G.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hf hsums
  have hs : s = G.lowCharacteristic v := by
    have hlow := hFm.lowCharacteristic_eq hne
    rw [hFv] at hlow
    omega
  exact ⟨hs, F, ⟨hFv, hFm, hFm.inducedEdgeSums_eq_Icc hne⟩,
    fun F' ⟨hF'v, hF'm, _⟩ ↦ hFuniq F' ⟨hF'v, hF'm⟩⟩

/-- Every super edge-magic graph on `|V(G)| ≥ 2` vertices satisfies `|E(G)| ≤ 2 |V(G)| - 3`. -/
theorem ncard_edgeSet_le_two_mul_card_sub_three (hG : G.IsSuperEdgeMagic)
    (hp : 2 ≤ Fintype.card V) :
    G.edgeSet.ncard ≤ 2 * Fintype.card V - 3 :=
  hG.ncard_edgeSet_le hp

/-- Every super edge-magic graph with at least one edge satisfies `|E(G)| ≤ 2 |V(G)| - 3`. -/
theorem ncard_edgeSet_le_two_mul_card_sub_three_of_nonempty (hG : G.IsSuperEdgeMagic)
    (hne : G.edgeSet.Nonempty) :
    G.edgeSet.ncard ≤ 2 * Fintype.card V - 3 :=
  hG.ncard_edgeSet_le_of_nonempty hne

/-- Small-order boundary witnesses for extremal super edge-magic edge counts: the complete graph
$K_2$ on `Fin 2` is super edge-magic of size `1 = 2 |V| - 3` and the path $P_3 \cong K_{1, 2}$ on
`Unit ⊕ Fin 2` is super edge-magic of size `2 = 2 |V| - 4`, while both graphs are triangle-free
(`CliqueFree 3`). -/
theorem counterexample_extremal_size_small_card :
    let K2 : SimpleGraph (Fin 2) := ⊤
    let P3 : SimpleGraph (Unit ⊕ Fin 2) := completeBipartiteGraph Unit (Fin 2)
    (K2.IsSuperEdgeMagic ∧ K2.edgeSet.ncard = 2 * Fintype.card (Fin 2) - 3 ∧ K2.CliqueFree 3) ∧
    (P3.IsSuperEdgeMagic ∧ P3.edgeSet.ncard = 2 * Fintype.card (Unit ⊕ Fin 2) - 4 ∧
      P3.CliqueFree 3) := by
  intro K2 P3
  have hne_K2 : K2.edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hq_K2 : K2.edgeSet.ncard = 1 := by
    have heq : K2.edgeSet = {s(0, 1)} := by
      ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide
    rw [heq, Set.ncard_singleton]
  have hsem_K2 : K2.IsSuperEdgeMagic := by
    refine (K2.isSuperEdgeMagic_iff_exists_consecutive hne_K2).mpr
      ⟨fun i ↦ i.val + 1, 3, ⟨fun i _ ↦ by fin_cases i <;> decide,
        fun i _ j _ h ↦ Fin.ext (by dsimp at h; omega), fun m ⟨hm1, hm2⟩ ↦ ?_⟩, ?_⟩
    · rw [Fintype.card_fin] at hm2; interval_cases m
      exacts [⟨0, trivial, rfl⟩, ⟨1, trivial, rfl⟩]
    · rw [hq_K2]; ext k; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
      refine ⟨fun ⟨a, b, hab, hk⟩ ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ⟨0, 1, by decide, by omega⟩⟩
      subst hk; revert hab; fin_cases a <;> fin_cases b <;> decide
  have hcf_K2 : K2.CliqueFree 3 := by
    classical
    intro s ⟨_, hs_card⟩
    have hle : s.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ s
    rw [hs_card, Fintype.card_fin] at hle; omega
  refine ⟨⟨hsem_K2, by rw [hq_K2]; decide, hcf_K2⟩, ?_⟩
  have hne : P3.edgeSet.Nonempty := ⟨s(.inl (), .inr 0), by simp [P3]⟩
  have hq : P3.edgeSet.ncard = 2 := by
    have heq : P3.edgeSet = (fun i : Fin 2 ↦ s(Sum.inl (), Sum.inr i)) '' Set.univ := by
      ext e; induction e using Sym2.ind with | _ a b =>
        simp only [mem_edgeSet, Set.mem_image, Set.mem_univ, true_and, Sym2.eq_iff]
        rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> simp [P3]
    rw [heq, Set.ncard_image_of_injective]
    · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · intro i j h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr_injective h2
      · nomatch h1
  have hsem : P3.IsSuperEdgeMagic := by
    let v : Unit ⊕ Fin 2 → ℕ := Sum.elim (fun _ ↦ 1) (fun i ↦ i.val + 2)
    refine (P3.isSuperEdgeMagic_iff_exists_consecutive hne).mpr ⟨v, 3, ?_, ?_⟩
    · refine ⟨fun x _ ↦ ?_, fun x _ y _ h ↦ ?_, fun m ⟨hm1, hm2⟩ ↦ ?_⟩
      · rcases x with ⟨⟩ | i
        · change 1 ∈ Set.Icc 1 3; decide
        · fin_cases i <;> decide
      · rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> dsimp [v] at h
        exacts [rfl, by omega, by omega, congrArg Sum.inr (Fin.ext (by omega))]
      · change m ≤ 3 at hm2; interval_cases m
        exacts [⟨.inl (), trivial, rfl⟩, ⟨.inr 0, trivial, rfl⟩, ⟨.inr 1, trivial, rfl⟩]
    · rw [hq]; ext k; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
      refine ⟨fun ⟨x, y, hxy, hk⟩ ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
      · subst hk; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [P3] at hxy
        exacts [by fin_cases j <;> dsimp [v] <;> omega, by fin_cases i <;> dsimp [v] <;> omega]
      · interval_cases k
        exacts [⟨.inl (), .inr 0, by simp [P3], rfl⟩, ⟨.inl (), .inr 1, by simp [P3], rfl⟩]
  have hcf : P3.CliqueFree 3 := by
    classical
    intro s ⟨hcl, hs_card⟩
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < s.card)
    have e1 := hcl hx hy hxy
    have e2 := hcl hx hz hxz
    have e3 := hcl hy hz hyz
    rcases x with ⟨⟩ | _ <;> rcases y with ⟨⟩ | _ <;> rcases z with ⟨⟩ | _ <;>
      simp [P3] at e1 e2 e3
  exact ⟨hsem, by rw [hq]; decide, hcf⟩

/-- If `G` is a super edge-magic graph and either `|V(G)| ≥ 3` with `|E(G)| = 2 |V(G)| - 3` or
`|V(G)| ≥ 4` with `|E(G)| = 2 |V(G)| - 4`, then `G` contains a triangle (`¬ G.CliqueFree 3`). -/
theorem not_cliqueFree_three_of_extremal_size (hG : G.IsSuperEdgeMagic)
    (hsize : (3 ≤ Fintype.card V ∧ G.edgeSet.ncard = 2 * Fintype.card V - 3) ∨
      (4 ≤ Fintype.card V ∧ G.edgeSet.ncard = 2 * Fintype.card V - 4)) :
    ¬ G.CliqueFree 3 := by
  rcases hsize with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact hG.not_cliqueFree_three_of_ncard_edgeSet_eq_two_mul_sub_three hp hq
  · exact hG.not_cliqueFree_three_of_ncard_edgeSet_eq_two_mul_sub_four hp hq

end Preliminaries

/-! ### 2. Extremal Valences for $|E(G)| = 2|V(G)| - 3$ and $|E(G)| = 2|V(G)| - 4$ -/

private lemma valence_bounds_of_isSuperEdgeMagicLabeling {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hne : G.edgeSet.Nonempty) {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    Fintype.card V + G.edgeSet.ncard + 3 ≤ k ∧ k ≤ 3 * Fintype.card V := by
  have hlo := hf.valence_ge_card_add_ncard_add_three hne
  have hhi := G.highCharacteristic_le_two_mul_sub_one hne hf.bijOn_vertex
  rw [hf.highCharacteristic_eq hne] at hhi
  exact ⟨hlo, by omega⟩

section ExtremalValences

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every super edge-magic graph `G` of size `|E(G)| = 2 |V(G)| - 3` and girth `g(G) = 3` admits
a unique super edge-magic valence: `σ_G = {3 |V(G)|}`. -/
theorem superEdgeMagicValences_eq_singleton_of_size_two_mul_sub_three
    (hG : G.IsSuperEdgeMagic) (hq : G.edgeSet.ncard = 2 * Fintype.card V - 3)
    (hg : G.girth = 3) :
    G.superEdgeMagicValences = {3 * Fintype.card V} := by
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    rw [hacyc.girth_eq_zero] at hg; omega
  obtain ⟨_, w₀, hw₀, -⟩ := G.exists_girth_eq_length.mpr hnot_acyc
  have hp : 3 ≤ Fintype.card V := by
    classical
    have hnd := hw₀.support_nodup
    have hlen : w₀.support.tail.length = w₀.length := by simp
    have h3 : 3 ≤ w₀.length := hw₀.three_le_length
    have hle : w₀.support.tail.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hnd, hlen] at hle
    omega
  have hne : G.edgeSet.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  obtain ⟨f₀, k₀, hf₀⟩ := isSuperEdgeMagic_iff.mp hG
  have val_eq : ∀ {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}, G.IsSuperEdgeMagicLabeling f k →
      k = 3 * Fintype.card V := fun hf ↦ by
    have hb := valence_bounds_of_isSuperEdgeMagicLabeling hne hf
    omega
  have hmem₀ : 3 * Fintype.card V ∈ G.superEdgeMagicValences :=
    val_eq hf₀ ▸ hf₀.valence_mem_valences hne
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hmem₀)
  intro k hk
  obtain ⟨-, f, hf⟩ := (G.mem_superEdgeMagicValences_iff k).mp hk
  exact Set.mem_singleton_iff.mpr (val_eq hf)

/-- Every super edge-magic graph `G` of size `|E(G)| = 2 |V(G)| - 3` and girth `g(G) = 3`
satisfies `|σ_G| = 1`. -/
theorem superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_three
    (hG : G.IsSuperEdgeMagic) (hq : G.edgeSet.ncard = 2 * Fintype.card V - 3)
    (hg : G.girth = 3) :
    G.superEdgeMagicValences.ncard = 1 := by
  rw [superEdgeMagicValences_eq_singleton_of_size_two_mul_sub_three hG hq hg,
    Set.ncard_singleton]

/-- Every super edge-magic graph `G` of size `|E(G)| = 2 |V(G)| - 3` and extended girth
`G.egirth = 3` satisfies `|σ_G| = 1`. -/
theorem superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_three_egirth
    (hG : G.IsSuperEdgeMagic) (hq : G.edgeSet.ncard = 2 * Fintype.card V - 3)
    (hg : G.egirth = 3) :
    G.superEdgeMagicValences.ncard = 1 := by
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by simp [hacyc.egirth_eq_top] at hg
  obtain ⟨_, w₀, hw₀, hgw⟩ := G.exists_girth_eq_length.mpr hnot_acyc
  have hle : G.girth ≤ 3 := by exact_mod_cast G.natCast_girth_le_egirth.trans_eq hg
  have hge : 3 ≤ G.girth := hgw ▸ hw₀.three_le_length
  exact superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_three hG hq (le_antisymm hle hge)

/-- The four-vertex paw graph on `Fin 4` obtained by adjoining the pendant edge `{1, 3}` to the
triangle on `{0, 1, 2}`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨
    (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
    (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

lemma pawGraph_def :
    pawGraph =
      { Adj := fun u v ↦
          (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
          (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨
          (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
          (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1)
        symm := ⟨fun _ _ h ↦ by omega⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := by
  rfl

@[simp, grind =]
lemma pawGraph_adj_iff (u v : Fin 4) :
    pawGraph.Adj u v ↔
      (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
      (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨
      (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
      (u.val = 1 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 1) := by
  rfl

private local instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj := fun u v ↦
  decidable_of_iff' _ (pawGraph_adj_iff u v)

/-- The four-vertex paw graph has size `|E| = 4 = 2 |V| - 4` and admits a super edge-magic
labeling `f` of valence `11` whose complementary super edge-magic labeling has valence `12`. -/
theorem pawGraph_two_valences_example :
    pawGraph.edgeSet.ncard = 2 * Fintype.card (Fin 4) - 4 ∧
    ∃ f : Fin 4 ⊕ pawGraph.edgeSet → ℕ,
      pawGraph.IsSuperEdgeMagicLabeling f 11 ∧
      pawGraph.IsSuperEdgeMagicLabeling (pawGraph.complSuperEdgeMagicLabeling f) 12 := by
  have hne : pawGraph.edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hq : pawGraph.edgeSet.ncard = 4 := by
    have hc : (pawGraph.edgeFinset : Set (Sym2 (Fin 4))).ncard = pawGraph.edgeFinset.card :=
      Set.ncard_coe_finset _
    rw [coe_edgeFinset] at hc
    rw [hc]; decide
  refine ⟨by rw [hq, Fintype.card_fin], ?_⟩
  let v : Fin 4 → ℕ := ![3, 2, 1, 4]
  have hv : Set.BijOn v Set.univ (Set.Icc 1 (Fintype.card (Fin 4))) := by
    refine ⟨fun i _ ↦ by rw [Fintype.card_fin]; fin_cases i <;> decide,
      fun i _ j _ hij ↦ by revert hij; fin_cases i <;> fin_cases j <;> decide,
      fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    rw [Fintype.card_fin] at hy2
    interval_cases y
    exacts [⟨2, trivial, rfl⟩, ⟨1, trivial, rfl⟩, ⟨0, trivial, rfl⟩, ⟨3, trivial, rfl⟩]
  have hsums : pawGraph.inducedEdgeSums v = Set.Icc 3 (3 + pawGraph.edgeSet.ncard - 1) := by
    rw [hq]; ext s; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      revert hab; fin_cases a <;> fin_cases b <;> decide
    · rintro ⟨hs1, hs2⟩
      interval_cases s
      exacts [⟨1, 2, by decide, rfl⟩, ⟨0, 2, by decide, rfl⟩,
        ⟨0, 1, by decide, rfl⟩, ⟨1, 3, by decide, rfl⟩]
  obtain ⟨f, ⟨-, hf⟩, -⟩ :=
    pawGraph.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hv hsums
  rw [Fintype.card_fin, hq] at hf
  have hfc := hf.compl hne
  rw [Fintype.card_fin, hq] at hfc
  exact ⟨f, hf, hfc⟩

/-- Every super edge-magic graph `G` on `|V(G)| ≥ 3` vertices of size `|E(G)| = 2 |V(G)| - 4`
realizes exactly the two super edge-magic valences `3 |V(G)| - 1` and `3 |V(G)|`:
`σ_G = {3 |V(G)| - 1, 3 |V(G)|}`. -/
theorem superEdgeMagicValences_eq_pair_of_size_two_mul_sub_four
    (hG : G.IsSuperEdgeMagic) (hp : 3 ≤ Fintype.card V)
    (hq : G.edgeSet.ncard = 2 * Fintype.card V - 4) :
    G.superEdgeMagicValences = {3 * Fintype.card V - 1, 3 * Fintype.card V} := by
  have hne : G.edgeSet.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have val_mem : ∀ {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}, G.IsSuperEdgeMagicLabeling f k →
      k = 3 * Fintype.card V - 1 ∨ k = 3 * Fintype.card V := fun hf ↦ by
    have hb := valence_bounds_of_isSuperEdgeMagicLabeling hne hf
    omega
  obtain ⟨f₀, k₀, hf₀⟩ := isSuperEdgeMagic_iff.mp hG
  have hfc₀ := hf₀.compl hne
  have hk₀ := val_mem hf₀
  ext k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hk
    obtain ⟨-, f, hf⟩ := (G.mem_superEdgeMagicValences_iff k).mp hk
    exact val_mem hf
  · intro hk
    rcases hk₀ with rfl | rfl
    · rcases hk with rfl | rfl
      · exact hf₀.valence_mem_valences hne
      · have hmem := hfc₀.valence_mem_valences hne
        convert hmem using 1; omega
    · rcases hk with rfl | rfl
      · have hmem := hfc₀.valence_mem_valences hne
        convert hmem using 1; omega
      · exact hf₀.valence_mem_valences hne

/-- Every super edge-magic graph `G` on `|V(G)| ≥ 3` vertices of size `|E(G)| = 2 |V(G)| - 4`
satisfies `|σ_G| = 2`. -/
theorem superEdgeMagicValences_ncard_eq_two_of_size_two_mul_sub_four
    (hG : G.IsSuperEdgeMagic) (hp : 3 ≤ Fintype.card V)
    (hq : G.edgeSet.ncard = 2 * Fintype.card V - 4) :
    G.superEdgeMagicValences.ncard = 2 := by
  rw [superEdgeMagicValences_eq_pair_of_size_two_mul_sub_four hG hp hq,
    Set.ncard_pair (by omega)]

/-- Every super edge-magic graph `G` with nonempty edge set and size `|E(G)| = 2 |V(G)| - 4`
satisfies `|σ_G| = 2`. -/
theorem superEdgeMagicValences_ncard_eq_two_of_size_two_mul_sub_four_nonempty
    (hG : G.IsSuperEdgeMagic) (hne : G.edgeSet.Nonempty)
    (hq : G.edgeSet.ncard = 2 * Fintype.card V - 4) :
    G.superEdgeMagicValences.ncard = 2 := by
  have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
  exact superEdgeMagicValences_ncard_eq_two_of_size_two_mul_sub_four hG (by omega) hq

end ExtremalValences

/-! ### 3. Girth Obstructions and Uniqueness for $|E(G)| = 2|V(G)| - 5$ -/

section GirthObstructions

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- If `G` is a finite simple graph with `|V(G)| ≤ |E(G)|` and extended girth `4 ≤ G.egirth`,
then `3 + |E(G)| + |V(G)|` does not belong to `G.superEdgeMagicValences`. -/
theorem not_mem_superEdgeMagicValences_three_add_edge_add_vertex
    (hpq : Fintype.card V ≤ G.edgeSet.ncard) (hg : 4 ≤ G.egirth) :
    3 + G.edgeSet.ncard + Fintype.card V ∉ G.superEdgeMagicValences := by
  intro hmem
  have hne : G.edgeSet.Nonempty := by
    by_contra hemp
    rw [G.superEdgeMagicValences_eq_empty (Set.not_nonempty_iff_eq_empty.mp hemp)] at hmem
    exact hmem
  obtain ⟨-, f, hf⟩ := (G.mem_superEdgeMagicValences_iff _).mp hmem
  have : Nonempty V := by
    obtain ⟨e₀, _⟩ := hne
    induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
  have hcf : G.CliqueFree 3 := cliqueFree_three_of_four_le_egirth hg
  have hsums := hf.inducedEdgeSums_eq_Icc hne
  have hsub : Set.Icc 3 (Fintype.card V + 2) ⊆ G.inducedEdgeSums (f ∘ .inl) := by
    rw [hsums]
    intro s ⟨hs1, hs2⟩
    exact ⟨by omega, by omega⟩
  exact G.not_cliqueFree_three_of_Icc_subset_inducedEdgeSums hf.bijOn_vertex hsub hcf

/-- On any nonempty finite vertex type `V`, if `|V(G)| ≤ |E(G)|` and `4 ≤ G.egirth`, then no
labeling `f : V ⊕ G.edgeSet → ℕ` is a super edge-magic labeling of `G` with valence
`3 + |E(G)| + |V(G)|`. -/
theorem not_isSuperEdgeMagicLabeling_three_add_edge_add_vertex [Nonempty V]
    (hpq : Fintype.card V ≤ G.edgeSet.ncard) (hg : 4 ≤ G.egirth) (f : V ⊕ G.edgeSet → ℕ) :
    ¬ G.IsSuperEdgeMagicLabeling f (3 + G.edgeSet.ncard + Fintype.card V) := by
  intro hf
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hne : G.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  exact not_mem_superEdgeMagicValences_three_add_edge_add_vertex hpq hg
    (hf.valence_mem_valences hne)

/-- Small acyclic boundary witness for extended girth at size `2 |V| - 5`: the claw graph
$K_{1, 3}$ on `Unit ⊕ Fin 3` (`|V| = 4`) is super edge-magic with `|E| = 3 = 2 |V| - 5` and
extended girth `⊤ ≥ 5`, while its super edge-magic valence set is `{10, 12}` of cardinality `2`. -/
theorem counterexample_size_two_mul_sub_five_egirth_ge_five :
    let G : SimpleGraph (Unit ⊕ Fin 3) := completeBipartiteGraph Unit (Fin 3)
    G.IsSuperEdgeMagic ∧
    G.edgeSet.ncard = 2 * Fintype.card (Unit ⊕ Fin 3) - 5 ∧
    5 ≤ G.egirth ∧
    G.superEdgeMagicValences = {10, 12} ∧
    G.superEdgeMagicValences.ncard = 2 := by
  intro G
  have hne : G.edgeSet.Nonempty := ⟨s(.inl (), .inr 0), by simp [G]⟩
  have hq : G.edgeSet.ncard = 3 := by
    have heq : G.edgeSet = (fun i : Fin 3 ↦ s(Sum.inl (), Sum.inr i)) '' Set.univ := by
      ext e
      induction e using Sym2.ind with | _ x y =>
        simp only [mem_edgeSet, Set.mem_image, Set.mem_univ, true_and, Sym2.eq_iff]
        rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [G]
    rw [heq, Set.ncard_image_of_injective]
    · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · intro i j h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr_injective h2
      · nomatch h1
  have hcard : Fintype.card (Unit ⊕ Fin 3) = 4 := by decide
  have hacyc : G.IsAcyclic := by
    intro a w hw
    have hlen : 3 ≤ w.length := hw.three_le_length
    have hnd : w.support.tail.Nodup := hw.support_nodup
    rcases w with _ | @⟨_, b, _, e1, _ | @⟨_, c, _, e2, _ | @⟨_, d, _, e3, w3⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
    rcases a with ⟨⟩ | a' <;> rcases b with ⟨⟩ | b' <;> rcases c with ⟨⟩ | c' <;>
      rcases d with ⟨⟩ | d'
    exacts [(G.ne_of_adj e1 rfl).elim, (G.ne_of_adj e1 rfl).elim,
            (G.ne_of_adj e1 rfl).elim, (G.ne_of_adj e1 rfl).elim,
            (G.ne_of_adj e3 rfl).elim, hnd.2.1 w3.end_mem_support,
            absurd e2 (by simp [G]), absurd e2 (by simp [G]),
            (G.ne_of_adj e2 rfl).elim, (G.ne_of_adj e2 rfl).elim,
            hnd.1 (Or.inr w3.start_mem_support), absurd e3 (by simp [G]),
            absurd e1 (by simp [G]), absurd e1 (by simp [G]),
            absurd e1 (by simp [G]), absurd e1 (by simp [G])]
  have heg : 5 ≤ G.egirth := by rw [hacyc.egirth_eq_top]; exact le_top
  let v10 : Unit ⊕ Fin 3 → ℕ := Sum.elim (fun _ ↦ 1) (fun i ↦ i.val + 2)
  have hv10 : Set.BijOn v10 Set.univ (Set.Icc 1 (Fintype.card (Unit ⊕ Fin 3))) := by
    refine ⟨fun x _ ↦ ?_, fun x _ y _ h ↦ ?_, fun m ⟨hm1, hm2⟩ ↦ ?_⟩
    · rw [hcard]; rcases x with ⟨⟩ | i
      · change 1 ∈ Set.Icc 1 4; decide
      · fin_cases i <;> decide
    · rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> dsimp [v10] at h
      exacts [rfl, by omega, by omega, congrArg Sum.inr (Fin.ext (by omega))]
    · rw [hcard] at hm2; interval_cases m
      exacts [⟨.inl (), trivial, rfl⟩, ⟨.inr 0, trivial, rfl⟩,
              ⟨.inr 1, trivial, rfl⟩, ⟨.inr 2, trivial, rfl⟩]
  have hsums10 : G.inducedEdgeSums v10 = Set.Icc 3 (3 + G.edgeSet.ncard - 1) := by
    rw [hq]; ext s; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
    refine ⟨fun ⟨x, y, hxy, hs⟩ ↦ ?_, fun ⟨hs1, hs2⟩ ↦ ?_⟩
    · subst hs; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [G] at hxy
      exacts [by fin_cases j <;> dsimp [v10] <;> omega, by fin_cases i <;> dsimp [v10] <;> omega]
    · interval_cases s
      exacts [⟨.inl (), .inr 0, by simp [G], rfl⟩, ⟨.inl (), .inr 1, by simp [G], rfl⟩,
              ⟨.inl (), .inr 2, by simp [G], rfl⟩]
  obtain ⟨f10, ⟨-, hf10⟩, -⟩ :=
    G.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hv10 hsums10
  rw [hcard, hq] at hf10
  have hf12 := hf10.compl hne
  rw [hcard, hq] at hf12
  have hsig : G.superEdgeMagicValences = {10, 12} := by
    ext k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hk
      obtain ⟨-, f, hf⟩ := (G.mem_superEdgeMagicValences_iff k).mp hk
      have hc1 := hf.one_le_vertex (.inl ())
      have hc4 := hf.vertex_le_card (.inl ()); rw [hcard] at hc4
      have hid := hf.ncard_edgeSet_mul_valence_eq
      have hdeg_c : (G.neighborSet (.inl ())).ncard = 3 := by
        have heq : G.neighborSet (.inl ()) = Sum.inr '' Set.univ := by
          ext x; cases x <;> simp [G]
        rw [heq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      have hdeg_l : ∀ i : Fin 3, (G.neighborSet (.inr i)).ncard = 1 := fun i ↦ by
        have heq : G.neighborSet (.inr i) = {.inl ()} := by
          ext x; cases x <;> simp [G]
        rw [heq, Set.ncard_singleton]
      have htot_v : ∑ u : Unit ⊕ Fin 3, f (.inl u) = 10 := by
        have hbij : ∑ u : Unit ⊕ Fin 3, f (.inl u) = ∑ m ∈ Finset.Icc 1 4, m := by
          refine Finset.sum_bij (fun u _ ↦ f (.inl u)) (fun u _ ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
            (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
          · have hm := hf.bijOn_vertex.mapsTo (x := u) trivial
            rw [hcard] at hm; exact Finset.mem_Icc.mpr hm
          · exact hf.bijOn_vertex.injOn trivial trivial h
          · obtain ⟨u, _, hu⟩ := hf.bijOn_vertex.2.2 (by rw [hcard]; exact Finset.mem_Icc.mp hy)
            exact ⟨u, Finset.mem_univ u, hu⟩
        rw [hbij]; decide
      have hsum_l : ∑ i : Fin 3, (G.neighborSet (.inr i)).ncard * f (.inl (.inr i)) =
          ∑ i : Fin 3, f (.inl (.inr i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hdeg_l i, one_mul]
      have hunit_def : (default : Unit) = () := rfl
      rw [Fintype.sum_sum_type, Fintype.sum_unique, hunit_def] at htot_v
      rw [hq, hcard, Fintype.sum_sum_type, Fintype.sum_unique, hunit_def, hdeg_c, hsum_l] at hid
      have hesum : ∑ i ∈ Finset.Icc (4 + 1) (4 + 3), i = 18 := by decide
      rw [hesum] at hid
      omega
    · rintro (rfl | rfl)
      · exact hf10.valence_mem_valences hne
      · exact hf12.valence_mem_valences hne
  exact ⟨isSuperEdgeMagic_iff.mpr ⟨f10, 10, hf10⟩, by rw [hq, hcard], heg, hsig,
    by rw [hsig, Set.ncard_pair (by decide)]⟩

/-- Every super edge-magic graph `G` on `|V(G)| ≥ 5` vertices of size `|E(G)| = 2 |V(G)| - 5` and
extended girth `5 ≤ G.egirth` realizes the unique super edge-magic valence `3 |V(G)| - 1`:
`σ_G = {3 |V(G)| - 1}`. -/
theorem superEdgeMagicValences_eq_singleton_of_size_two_mul_sub_five_card_ge_five
    (hG : G.IsSuperEdgeMagic) (hp : 5 ≤ Fintype.card V)
    (hq : G.edgeSet.ncard = 2 * Fintype.card V - 5) (hg : 5 ≤ G.egirth) :
    G.superEdgeMagicValences = {3 * Fintype.card V - 1} := by
  have hne : G.edgeSet.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hg4 : 4 ≤ G.egirth := le_trans (by decide) hg
  have hpq : Fintype.card V ≤ G.edgeSet.ncard := by omega
  have hnot_low := not_mem_superEdgeMagicValences_three_add_edge_add_vertex hpq hg4
  have val_eq : ∀ {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}, G.IsSuperEdgeMagicLabeling f k →
      k = 3 * Fintype.card V - 1 := by
    intro f k hf
    have hb := valence_bounds_of_isSuperEdgeMagicLabeling hne hf
    have h3cases : k = 3 * Fintype.card V - 2 ∨ k = 3 * Fintype.card V - 1 ∨
        k = 3 * Fintype.card V := by omega
    rcases h3cases with rfl | hk | rfl
    · exfalso
      apply hnot_low
      have hmem := hf.valence_mem_valences hne
      convert hmem using 1; omega
    · exact hk
    · exfalso
      apply hnot_low
      have hfc := hf.compl hne
      have hmem := hfc.valence_mem_valences hne
      convert hmem using 1; omega
  obtain ⟨f₀, k₀, hf₀⟩ := isSuperEdgeMagic_iff.mp hG
  have hmem₀ : 3 * Fintype.card V - 1 ∈ G.superEdgeMagicValences :=
    val_eq hf₀ ▸ hf₀.valence_mem_valences hne
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hmem₀)
  intro k hk
  obtain ⟨-, f, hf⟩ := (G.mem_superEdgeMagicValences_iff k).mp hk
  exact Set.mem_singleton_iff.mpr (val_eq hf)

/-- Every super edge-magic graph `G` on `|V(G)| ≥ 5` vertices of size `|E(G)| = 2 |V(G)| - 5` and
extended girth `5 ≤ G.egirth` satisfies `|σ_G| = 1`. -/
theorem superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_card_ge_five
    (hG : G.IsSuperEdgeMagic) (hp : 5 ≤ Fintype.card V)
    (hq : G.edgeSet.ncard = 2 * Fintype.card V - 5) (hg : 5 ≤ G.egirth) :
    G.superEdgeMagicValences.ncard = 1 := by
  rw [superEdgeMagicValences_eq_singleton_of_size_two_mul_sub_five_card_ge_five hG hp hq hg,
    Set.ncard_singleton]

/-- Every super edge-magic graph `G` of size `|E(G)| = 2 |V(G)| - 5` and finite cycle girth
`5 ≤ G.girth` satisfies `|σ_G| = 1`. -/
theorem superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_girth_ge_five
    (hG : G.IsSuperEdgeMagic) (hq : G.edgeSet.ncard = 2 * Fintype.card V - 5)
    (hg : 5 ≤ G.girth) :
    G.superEdgeMagicValences.ncard = 1 := by
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    rw [hacyc.girth_eq_zero] at hg; omega
  obtain ⟨_, w₀, hw₀, hgw⟩ := G.exists_girth_eq_length.mpr hnot_acyc
  have hp : 5 ≤ Fintype.card V := by
    classical
    have hnd := hw₀.support_nodup
    have hlen : w₀.support.tail.length = w₀.length := by simp
    have hle : w₀.support.tail.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hnd, hlen] at hle
    omega
  have heg : 5 ≤ G.egirth := le_trans (by exact_mod_cast hg) G.natCast_girth_le_egirth
  exact superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_card_ge_five hG hp hq heg

end GirthObstructions

end Papers.arxiv_2306_15986
