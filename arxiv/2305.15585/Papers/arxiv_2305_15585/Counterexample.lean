module

/- Source paper attribution (adapted work):
Authors: António Girão, Kevin Hendrey, Freddie Illingworth, Florian Lehner, Lukas Michel,
Michael Savery, Raphael Steiner.
Title: Chromatic number is not tournament-local.
Source: arXiv:2305.15585v2 (arXiv20231204.tex), https://arxiv.org/abs/2305.15585v2,
DOI https://doi.org/10.1016/j.jctb.2024.04.005.
Copyright © 2023–2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode;
see Section 5 for disclaimer of warranties).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the authors or licensor is implied. -/

public import PaperLib.Combinatorics.Digraph.TournamentDomination
public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Counting

/-!
# Counterexamples to Tournament-Locality of Chromatic Number

This module formalizes Sections 1 and 2 of Girão, Hendrey, Illingworth, Lehner, Michel, Savery,
and Steiner's *Chromatic number is not tournament-local* (`arXiv:2305.15585v2`,
`arXiv20231204.tex`) under standard Lean axioms, covering: (1) the Scott–Seymour conjecture,
its finite-type equivalences, the `k = 1, 2` positive thresholds (`χ = 2, 4`), and the greedy
dominating-set logarithmic optimality bound; (2) the paradoxical set-system lemma from Erdős
paradoxical tournaments; (3) cyclic gap sets on `Fin n`, injectivity and the `\binom{n}{n - 2k}`
bound on Schrijver vertices for `2 * k < n`, and boundary witnesses on `Fin 7` and `Fin 4`;
(4) the triangle-free Schrijver counterexample and disproof of the Scott–Seymour conjecture for
every `k ≥ 3`; and (5) the two-tournament and disjoint-parts tournament corollaries.

## Main declarations

- `Papers.arxiv_2305_15585.ScottSeymourConjectureAt`,
  `Papers.arxiv_2305_15585.ScottSeymourConjecture`,
  `Papers.arxiv_2305_15585.scottSeymourConjectureAt_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.scottSeymourConjecture_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.ScottSeymourConjectureAt.anti`,
  `Papers.arxiv_2305_15585.colorable_three_of_forall_induce_outNeighborSet_eq_bot`,
  `Papers.arxiv_2305_15585.exists_two_le_chromaticNumber_induce_outNeighborSet`,
  `Papers.arxiv_2305_15585.scottSeymourConjectureAt_one`,
  `Papers.arxiv_2305_15585.scottSeymourConjectureAt_two`,
  `Papers.arxiv_2305_15585.exists_dominating_and_subset_lt_chromaticNumber_induce_outImage`
- `Papers.arxiv_2305_15585.exists_powersetCard_disjoint_cross_and_nonempty_inter`,
  `Papers.arxiv_2305_15585.chromaticNumber_schrijverGraph_eq_kneserGraph`
- `Papers.arxiv_2305_15585.cyclicSucc`, `Papers.arxiv_2305_15585.val_cyclicSucc`,
  `Papers.arxiv_2305_15585.cyclicSucc_eq_add_one`,
  `Papers.arxiv_2305_15585.cyclicGap`, `Papers.arxiv_2305_15585.mem_cyclicGap`,
  `Papers.arxiv_2305_15585.card_cyclicGap_of_mem_cyclicallyStableFinsets`,
  `Papers.arxiv_2305_15585.injOn_cyclicGap_cyclicallyStableFinsets`,
  `Papers.arxiv_2305_15585.card_cyclicallyStableFinsets_le_choose_sub_two_mul`,
  `Papers.arxiv_2305_15585.exists_powersetCard_ne_and_cyclicGap_eq`,
  `Papers.arxiv_2305_15585.exists_cyclicallyStable_two_mul_cyclicGap_eq_and_card_gt_choose`
- `Papers.arxiv_2305_15585.exists_triangleFree_chromaticNumber_eq_and_outImage_le_two`,
  `Papers.arxiv_2305_15585.exists_chromaticNumber_eq_and_outImage_le_two`,
  `Papers.arxiv_2305_15585.not_scottSeymourConjectureAt`,
  `Papers.arxiv_2305_15585.not_scottSeymourConjecture`
- `Papers.arxiv_2305_15585.exists_tournaments_chromaticNumber_eq_and_outImage_le_two`,
  `Papers.arxiv_2305_15585.exists_triangleFree_chromaticNumber_two_mul_backedgeTournament_gt`,
  `exists_tournament_disjoint_parts_chromaticNumber_ge_and_outImage_le_two`

## Source correspondence

Corresponds to `arXiv20231204.tex`, Sections 1 and 2 (lines 101–215):

- Conjecture `\label{conj:SS}` (lines 109–111):
  `Papers.arxiv_2305_15585.ScottSeymourConjectureAt`,
  `Papers.arxiv_2305_15585.ScottSeymourConjecture`,
  `Papers.arxiv_2305_15585.scottSeymourConjectureAt_iff_forall_fintype`,
  `Papers.arxiv_2305_15585.scottSeymourConjecture_iff_forall_fintype`.
- Optimality remarks after `\label{thm:countex}` (lines 122–125):
  `Papers.arxiv_2305_15585.colorable_three_of_forall_induce_outNeighborSet_eq_bot`,
  `Papers.arxiv_2305_15585.exists_two_le_chromaticNumber_induce_outNeighborSet`,
  `Papers.arxiv_2305_15585.scottSeymourConjectureAt_one`,
  `Papers.arxiv_2305_15585.scottSeymourConjectureAt_two`,
  `Papers.arxiv_2305_15585.exists_dominating_and_subset_lt_chromaticNumber_induce_outImage` (with
  explicit `1 ≤ ℓ` guard for the ratio `(χ - 2) / ℓ`, while `ℓ = 0` is covered by
  `Papers.arxiv_2305_15585.scottSeymourConjectureAt_one`).
- Definition 7 and Lovász–Schrijver chromatic number recall (lines 155–159):
  `SimpleGraph.kneserGraph`, `SimpleGraph.schrijverGraph`,
  `Papers.arxiv_2305_15585.chromaticNumber_schrijverGraph_eq_kneserGraph`.
- Lemma `\label{lemma:function}` (lines 165–182):
  `Papers.arxiv_2305_15585.exists_powersetCard_disjoint_cross_and_nonempty_inter`.
- Cyclic gap set and Schrijver vertex bound (line 184):
  `Papers.arxiv_2305_15585.cyclicSucc`, `Papers.arxiv_2305_15585.cyclicGap`,
  `Papers.arxiv_2305_15585.card_cyclicGap_of_mem_cyclicallyStableFinsets`,
  `Papers.arxiv_2305_15585.injOn_cyclicGap_cyclicallyStableFinsets`,
  `Papers.arxiv_2305_15585.card_cyclicallyStableFinsets_le_choose_sub_two_mul`,
  `Papers.arxiv_2305_15585.exists_powersetCard_ne_and_cyclicGap_eq`,
  `Papers.arxiv_2305_15585.exists_cyclicallyStable_two_mul_cyclicGap_eq_and_card_gt_choose`.
- Theorem `\label{thm:countex}` and disproof of `\label{conj:SS}` (lines 114–120 & 186–193):
  `Papers.arxiv_2305_15585.exists_triangleFree_chromaticNumber_eq_and_outImage_le_two`,
  `Papers.arxiv_2305_15585.exists_chromaticNumber_eq_and_outImage_le_two`,
  `Papers.arxiv_2305_15585.not_scottSeymourConjectureAt`,
  `Papers.arxiv_2305_15585.not_scottSeymourConjecture`.
- Corollary `\label{cor:T1_T2}` (lines 129–131 & 197–208):
  `Papers.arxiv_2305_15585.exists_tournaments_chromaticNumber_eq_and_outImage_le_two`,
  `Papers.arxiv_2305_15585.exists_triangleFree_chromaticNumber_two_mul_backedgeTournament_gt`.
- Corollary `\label{cor:bipartite}` (lines 135–137 & 212–214):
  `exists_tournament_disjoint_parts_chromaticNumber_ge_and_outImage_le_two`.

## Formalization Notes

Two minor statement-scope and proof-step discrepancies in Section 2 of `arXiv:2305.15585v2`
(`arXiv20231204.tex`) are documented with compiling counterexamples and sharp repairs:

1. **Scope of `\mathrm{gap}(S)` recovery and strict inequality `2k < n` (line 184)**:
   Line 184 writes that every `S \in \binom{[n]}{k}` can be recovered from `\mathrm{gap}(S)` and
   concludes `|V(\mathsf{SG}(n, k))| \le \binom{n}{n - 2k}`. On unrestricted `k`-subsets,
   `cyclicGap` is not injective
   (`Papers.arxiv_2305_15585.exists_powersetCard_ne_and_cyclicGap_eq`); on
   `Finset.cyclicallyStableFinsets n k`, injectivity and the `\binom{n}{n - 2k}` bound fail at
   `n = 2k`
   (`Papers.arxiv_2305_15585.exists_cyclicallyStable_two_mul_cyclicGap_eq_and_card_gt_choose`)
   and hold for `1 ≤ k` and `2k < n`
   (`Papers.arxiv_2305_15585.injOn_cyclicGap_cyclicallyStableFinsets`,
   `Papers.arxiv_2305_15585.card_cyclicallyStableFinsets_le_choose_sub_two_mul`), which suffices
   for `\label{thm:countex}` since `n = 2k + t` with `t = \chi - 2 \ge 1`.
2. **Spanning-subgraph step for exact tournament chromatic number in `\label{cor:T1_T2}`
   (lines 198–208)**:
   Taking `T₁` directly as the backedge tournament of a triangle-free `G` with `\chi(G) = 2\chi`
   gives `\chi(T_1) \ge \chi(G)/2 = \chi` (line 205), which can be strict
   (`Papers.arxiv_2305_15585.exists_triangleFree_chromaticNumber_two_mul_backedgeTournament_gt`:
   at `\chi = 1` and `N \ge 3`, a single backward edge `{0, 2}` has `\chi(G) = 2` and
   `\chi(T_1) = 2 > 1`). Passing to a spanning subgraph `H \le G` via single-edge deletion
   (`SimpleGraph.exists_le_chromaticNumber_backedgeTournament_eq`) achieves `\chi(T_1) = \chi`
   while preserving `\chi(T_1[N_{T_2}^+(U)]) \le 2`.
-/

public section

namespace Papers.arxiv_2305_15585

open SimpleGraph Digraph Finset

/-! ### 1. Scott–Seymour Conjecture and Optimality Bounds -/

section PrivateEquivHelpers
private def comapDigraph {V W : Type*} (e : W ≃ V) (T : Digraph V) : Digraph W where
  Adj u v := T.Adj (e u) (e v)
private def comapDigraphIso {V W : Type*} (e : W ≃ V) (T : Digraph V) :
    (comapDigraph e T).Iso T := { toEquiv := e, map_rel_iff' := Iff.rfl }
private def comapGraphIso {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) : G.comap e ≃g G :=
  { toEquiv := e, map_rel_iff' := Iff.rfl }
private def induceOutNeighborSetIso {V W : Type*} (e : W ≃ V) (G : SimpleGraph V)
    (T : Digraph V) (v : W) :
    (G.comap e).induce ((comapDigraph e T).outNeighborSet v) ≃g
      G.induce (T.outNeighborSet (e v)) where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by
    change T.Adj (e v) (e (e.symm y.1)); rw [e.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := Iff.rfl
end PrivateEquivHelpers

section ScottSeymourConjecture

/-- The `k`-level instance of the Scott–Seymour conjecture: there exists a chromatic threshold `χ`
such that for every finite graph `G` on `Fin N` with `χ ≤ G.chromaticNumber` and every tournament
`T` on `Fin N`, some vertex `v` has out-neighborhood subgraph of chromatic number at least `k`. -/
@[expose] def ScottSeymourConjectureAt (k : ℕ) : Prop :=
  ∃ χ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
    (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
      ∃ v : Fin N, (k : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber
/-- Definitional expansion of `Papers.arxiv_2305_15585.ScottSeymourConjectureAt`. -/
theorem scottSeymourConjectureAt_def (k : ℕ) :
    ScottSeymourConjectureAt k =
      ∃ χ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
        (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
          ∃ v : Fin N, (k : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber := rfl

/-- The Scott–Seymour conjecture asserting `Papers.arxiv_2305_15585.ScottSeymourConjectureAt k`
for every positive integer `k`. -/
@[expose] def ScottSeymourConjecture : Prop := ∀ k : ℕ, 1 ≤ k → ScottSeymourConjectureAt k
/-- Definitional expansion of `Papers.arxiv_2305_15585.ScottSeymourConjecture`. -/
theorem scottSeymourConjecture_def :
    ScottSeymourConjecture = ∀ k : ℕ, 1 ≤ k → ScottSeymourConjectureAt k := rfl

/-- Universe-polymorphic equivalence between `Papers.arxiv_2305_15585.ScottSeymourConjectureAt`
formulated on `Fin N` and formulated over arbitrary finite vertex types `V : Type u`. -/
theorem scottSeymourConjectureAt_iff_forall_fintype.{u} {k : ℕ} :
    ScottSeymourConjectureAt k ↔
      ∃ χ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (T : Digraph V),
        (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
          ∃ v : V, (k : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber := by
  constructor
  · rintro ⟨χ, hχ⟩; refine ⟨χ, fun V _ G T hG hT ↦ ?_⟩
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    have hG' : (χ : ℕ∞) ≤ (G.comap e).chromaticNumber := by
      rwa [chromaticNumber_congr (comapGraphIso e G)]
    have hT' : (comapDigraph e T).IsTournament := (comapDigraphIso e T).isTournament_iff.mpr hT
    obtain ⟨v, hv⟩ := hχ (Fintype.card V) (G.comap e) (comapDigraph e T) hG' hT'
    exact ⟨e v, by rwa [← chromaticNumber_congr (induceOutNeighborSetIso e G T v)]⟩
  · rintro ⟨χ, hχ⟩; refine ⟨χ, fun N G T hG hT ↦ ?_⟩
    let e : ULift.{u} (Fin N) ≃ Fin N := Equiv.ulift
    have hG' : (χ : ℕ∞) ≤ (G.comap e).chromaticNumber := by
      rwa [chromaticNumber_congr (comapGraphIso e G)]
    have hT' : (comapDigraph e T).IsTournament := (comapDigraphIso e T).isTournament_iff.mpr hT
    obtain ⟨v, hv⟩ := hχ (ULift.{u} (Fin N)) (G.comap e) (comapDigraph e T) hG' hT'
    exact ⟨e v, by rwa [← chromaticNumber_congr (induceOutNeighborSetIso e G T v)]⟩

/-- Universe-polymorphic equivalence between `Papers.arxiv_2305_15585.ScottSeymourConjecture`
formulated on `Fin N` and formulated over arbitrary finite vertex types `V : Type u`. -/
theorem scottSeymourConjecture_iff_forall_fintype.{u} :
    ScottSeymourConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∃ χ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (T : Digraph V),
          (χ : ℕ∞) ≤ G.chromaticNumber → T.IsTournament →
            ∃ v : V, (k : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦ scottSeymourConjectureAt_iff_forall_fintype.{u}

/-- `Papers.arxiv_2305_15585.ScottSeymourConjectureAt` is antitone in the target chromatic number
`k`. -/
theorem ScottSeymourConjectureAt.anti {k₁ k₂ : ℕ} (h : ScottSeymourConjectureAt k₂)
    (hle : k₁ ≤ k₂) : ScottSeymourConjectureAt k₁ :=
  let ⟨χ, hχ⟩ := h
  ⟨χ, fun N G T hG hT ↦ let ⟨v, hv⟩ := hχ N G T hG hT; ⟨v, (Nat.cast_le.mpr hle).trans hv⟩⟩

private lemma colorable_three_of_adj_of_forall_induce_outNeighborSet_eq_bot {V : Type*}
    {G : SimpleGraph V} {T : Digraph V} (hT : T.IsTournament)
    (hbot : ∀ v : V, G.induce (T.outNeighborSet v) = ⊥) {x y : V}
    (hxy : G.Adj x y) (hTxy : T.Adj x y) : G.Colorable 3 := by
  classical
  have hno_edge : ∀ (v : V) {a b : V}, T.Adj v a → T.Adj v b → ¬ G.Adj a b := fun v a b hva hvb h ↦
    by have hind : (G.induce (T.outNeighborSet v)).Adj ⟨a, hva⟩ ⟨b, hvb⟩ := h; rwa [hbot v] at hind
  have hrem : ∀ z : V, ¬ T.Adj x z → ¬ T.Adj y z → z = x := fun z hxz hyz ↦ by
    by_contra hzx
    have hzy : z ≠ y := fun heq ↦ hxz (heq ▸ hTxy)
    exact hno_edge z ((hT.adj_iff_not_adj hzx).mpr hxz) ((hT.adj_iff_not_adj hzy).mpr hyz) hxy
  refine ⟨Coloring.mk
    (fun z : V ↦ if T.Adj x z then (0 : Fin 3) else if T.Adj y z then 1 else 2) ?_⟩
  intro u v huv hcol
  by_cases hxu : T.Adj x u <;> by_cases hxv : T.Adj x v
  · exact hno_edge x hxu hxv huv
  · by_cases hyv : T.Adj y v <;> simp [hxu, hxv, hyv] at hcol
  · by_cases hyu : T.Adj y u <;> simp [hxu, hxv, hyu] at hcol
  · by_cases hyu : T.Adj y u <;> by_cases hyv : T.Adj y v
    · exact hno_edge y hyu hyv huv
    · simp [hxu, hxv, hyu, hyv] at hcol
    · simp [hxu, hxv, hyu, hyv] at hcol
    · exact huv.ne ((hrem u hxu hyu).trans (hrem v hxv hyv).symm)

/-- For any simple graph `G` and tournament `T` on an arbitrary vertex type `V`, if every
out-neighborhood of `T` induces an edgeless subgraph of `G`, then `G` is `3`-colorable. -/
theorem colorable_three_of_forall_induce_outNeighborSet_eq_bot {V : Type*} {G : SimpleGraph V}
    {T : Digraph V} (hT : T.IsTournament) (hbot : ∀ v : V, G.induce (T.outNeighborSet v) = ⊥) :
    G.Colorable 3 := by
  by_cases hG : G = ⊥
  · exact hG ▸ ⟨Coloring.mk (fun _ ↦ (0 : Fin 3)) fun h ↦ h.elim⟩
  · obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.mp hG
    exact (hT.adj_or_adj hxy.ne).elim
      (colorable_three_of_adj_of_forall_induce_outNeighborSet_eq_bot hT hbot hxy)
      (colorable_three_of_adj_of_forall_induce_outNeighborSet_eq_bot hT hbot hxy.symm)

/-- Every simple graph `G` with `4 ≤ G.chromaticNumber` and every tournament `T` on the same
arbitrary vertex type `V` admit a vertex whose out-neighborhood induces a subgraph of chromatic
number at least `2`. -/
theorem exists_two_le_chromaticNumber_induce_outNeighborSet {V : Type*} {G : SimpleGraph V}
    {T : Digraph V} (hχ : (4 : ℕ∞) ≤ G.chromaticNumber) (hT : T.IsTournament) :
    ∃ v : V, (2 : ℕ∞) ≤ (G.induce (T.outNeighborSet v)).chromaticNumber := by
  by_contra h; push Not at h
  have hbot : ∀ v : V, G.induce (T.outNeighborSet v) = ⊥ := fun v ↦ by
    by_contra hne; exact not_le_of_gt (h v) (two_le_chromaticNumber_iff_ne_bot.mpr hne)
  have hle : G.chromaticNumber ≤ (3 : ℕ∞) :=
    (colorable_three_of_forall_induce_outNeighborSet_eq_bot hT hbot).chromaticNumber_le
  exact absurd (hχ.trans hle) (by decide)

/-- Unconditional `k = 1` case of the Scott–Seymour conjecture (with sharp threshold `χ = 2`). -/
theorem scottSeymourConjectureAt_one : ScottSeymourConjectureAt 1 := by
  refine ⟨2, fun N G T hG hT ↦ ?_⟩
  obtain ⟨u, w, huw⟩ := ne_bot_iff_exists_adj.mp (two_le_chromaticNumber_iff_ne_bot.mp hG)
  obtain ⟨v, hv⟩ : ∃ v : Fin N, Nonempty (T.outNeighborSet v) :=
    (hT.adj_or_adj huw.ne).elim (fun h ↦ ⟨u, ⟨⟨w, h⟩⟩⟩) fun h ↦ ⟨w, ⟨⟨u, h⟩⟩⟩
  exact ⟨v, Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr
    (mt chromaticNumber_eq_zero_iff.mp (not_isEmpty_iff.mpr hv)))⟩

/-- Unconditional `k = 2` case of the Scott–Seymour conjecture (with sharp threshold `χ = 4`). -/
theorem scottSeymourConjectureAt_two : ScottSeymourConjectureAt 2 :=
  ⟨4, fun _ _ _ hG hT ↦ exists_two_le_chromaticNumber_induce_outNeighborSet hG hT⟩

private lemma colorable_succ_of_colorable_induce_of_compl_subsingleton {V : Type*}
    {G : SimpleGraph V} {W : Set V} {m : ℕ} (hcol : (G.induce W).Colorable m)
    (hsub : (Set.univ \ W).Subsingleton) : G.Colorable (m + 1) := by
  classical
  obtain ⟨cW⟩ := hcol
  refine ⟨Coloring.mk (fun v : V ↦ if hv : v ∈ W then (cW ⟨v, hv⟩).castSucc else Fin.last m) ?_⟩
  intro u v huv hcol_eq
  by_cases hu : u ∈ W <;> by_cases hv : v ∈ W
  · simp only [hu, hv, ↓reduceDIte] at hcol_eq
    exact cW.valid (induce_adj.mpr huv) (Fin.castSucc_injective m hcol_eq)
  · simp only [hu, hv, ↓reduceDIte] at hcol_eq; exact Fin.castSucc_ne_last _ hcol_eq
  · simp only [hu, hv, ↓reduceDIte] at hcol_eq; exact Fin.castSucc_ne_last _ hcol_eq.symm
  · exact huv.ne (hsub ⟨Set.mem_univ u, hu⟩ ⟨Set.mem_univ v, hv⟩)

/-- Logarithmic optimality bound for out-image chromatic numbers: for any graph `G` and tournament
`T` on `Fin N` with `1 ≤ ℓ`, `ℓ + 2 ≤ χ`, and `χ ≤ G.chromaticNumber`, there exists a vertex set
`S` of size at most `⌈log₂ N⌉₊` whose out-image omits at most one vertex, together with a subset
`U ⊆ S` of size at most `⌈log₂ N / ((χ - 2) / ℓ)⌉₊` satisfying
`ℓ < (G.induce (T.outImage U)).chromaticNumber`. -/
theorem exists_dominating_and_subset_lt_chromaticNumber_induce_outImage {N χ ℓ : ℕ}
    {G : SimpleGraph (Fin N)} {T : Digraph (Fin N)} (hℓ : 1 ≤ ℓ) (hχℓ : ℓ + 2 ≤ χ)
    (hχ : (χ : ℕ∞) ≤ G.chromaticNumber) (hT : T.IsTournament) :
    ∃ S : Finset (Fin N),
      S.card ≤ ⌈Real.logb 2 (N : ℝ)⌉₊ ∧
      (Set.univ \ T.outImage (S : Set (Fin N))).ncard ≤ 1 ∧
      ∃ U ⊆ S,
        U.card ≤ ⌈Real.logb 2 (N : ℝ) / ((χ - 2) / ℓ : ℕ)⌉₊ ∧
        (ℓ : ℕ∞) < (G.induce (T.outImage (U : Set (Fin N)))).chromaticNumber := by
  have hneG : G.chromaticNumber ≠ 0 := fun h0 ↦
    absurd ((Nat.cast_le.mpr (by omega : 3 ≤ χ)).trans (h0 ▸ hχ)) (by decide)
  have : Nonempty (Fin N) := not_isEmpty_iff.mp (mt chromaticNumber_eq_zero_iff.mpr hneG)
  obtain ⟨S, hScard, hSdom⟩ := hT.exists_dominating_finset_card_le_ceil_logb_two
  rw [Fintype.card_fin] at hScard; refine ⟨S, hScard, hSdom, ?_⟩
  let W : Set (Fin N) := T.outImage (S : Set (Fin N))
  have hnot_colW : ¬ (G.induce W).Colorable (χ - 2) := fun hcolW ↦ by
    have hsub : (Set.univ \ W).Subsingleton :=
      (Set.ncard_le_one_iff_eq (Set.toFinite _)).mp hSdom
        |>.elim (fun hemp x hx _ _ ↦ (hemp ▸ hx).elim)
          fun ⟨a, ha⟩ x hx y hy ↦ by rw [ha] at hx hy; exact hx.trans hy.symm
    have hcolG := colorable_succ_of_colorable_induce_of_compl_subsingleton hcolW hsub
    have heq : χ - 2 + 1 = χ - 1 := by omega
    have hcontra : χ ≤ χ - 1 := Nat.cast_le.mp (hχ.trans (heq ▸ hcolG).chromaticNumber_le)
    omega
  set q : ℕ := (χ - 2) / ℓ
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hℓ
  have hq_mul : q * ℓ ≤ χ - 2 := Nat.div_mul_le_self (χ - 2) ℓ
  let m : ℕ := S.card; let e : Fin m ≃ S := S.equivFin.symm
  let U : Fin q → Finset (Fin N) := fun j ↦
    (Finset.univ.filter fun i : Fin m ↦ i.1 % q = j.1).map
      (e.toEmbedding.trans (Function.Embedding.subtype _))
  have hU_sub : ∀ j : Fin q, U j ⊆ S := fun j x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact (e i).2
  have hU_card : ∀ j : Fin q, (U j).card ≤ ⌈Real.logb 2 (N : ℝ) / (q : ℝ)⌉₊ := fun j ↦ by
    set c : ℕ := ⌈Real.logb 2 (N : ℝ) / (q : ℝ)⌉₊
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hlog_le : Real.logb 2 (N : ℝ) ≤ ((q * c : ℕ) : ℝ) := by
      rw [Nat.cast_mul, mul_comm]; exact (div_le_iff₀ hq_rpos).mp (Nat.le_ceil _)
    have hm_le : m ≤ q * c := hScard.trans (Nat.ceil_le.mpr hlog_le)
    rw [Finset.card_map]
    have hf_inj : Set.InjOn (fun i : Fin m ↦ i.1 / q)
        ((Finset.univ.filter fun i : Fin m ↦ i.1 % q = j.1) : Set (Fin m)) := by
      intro a ha b hb hab; dsimp only at hab
      have ha_mod : a.1 % q = j.1 := (Finset.mem_filter.mp ha).2
      have hb_mod : b.1 % q = j.1 := (Finset.mem_filter.mp hb).2
      have h1 := (Nat.div_add_mod a.1 q).symm; have h2 := (Nat.div_add_mod b.1 q).symm
      rw [hab, ha_mod, ← hb_mod] at h1; exact Fin.ext (h1.trans h2.symm)
    have hf_range : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 % q = j.1),
        i.1 / q ∈ Finset.range c := fun i _ ↦
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 hm_le))
    simpa using Finset.card_le_card_of_injOn (fun i : Fin m ↦ i.1 / q) hf_range hf_inj
  by_contra hno; push Not at hno
  have hcol_part : ∀ j : Fin q, (G.induce (T.outImage (U j : Set (Fin N)))).Colorable ℓ :=
    fun j ↦ (chromaticNumber_le_iff_colorable (n := ℓ)).mp (hno (U j) (hU_sub j) (hU_card j))
  have hcover : ∀ w : W, ∃ j : Fin q, w.1 ∈ T.outImage (U j : Set (Fin N)) := by
    rintro ⟨w, x, hxS, hxw⟩; let i : Fin m := e.symm ⟨x, hxS⟩
    refine ⟨⟨i.1 % q, Nat.mod_lt _ (by omega)⟩, x, ?_, hxw⟩
    rw [Finset.mem_coe, Finset.mem_map]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, ?_⟩
    change ((e (e.symm ⟨x, hxS⟩)).1 : Fin N) = x; rw [e.apply_symm_apply]
  classical
  let col : ∀ j : Fin q, (G.induce (T.outImage (U j : Set (Fin N)))).Coloring (Fin ℓ) :=
    fun j ↦ (hcol_part j).some
  let jOf : W → Fin q := fun w ↦ (hcover w).choose
  let memOf : ∀ w : W, w.1 ∈ T.outImage (U (jOf w) : Set (Fin N)) := fun w ↦ (hcover w).choose_spec
  have haux : ∀ (w₁ w₂ : W) (j₁ j₂ : Fin q)
      (hw₁ : w₁.1 ∈ T.outImage (U j₁ : Set (Fin N)))
      (hw₂ : w₂.1 ∈ T.outImage (U j₂ : Set (Fin N))),
      finProdFinEquiv (j₁, col j₁ ⟨w₁.1, hw₁⟩) = finProdFinEquiv (j₂, col j₂ ⟨w₂.1, hw₂⟩) →
      (G.induce W).Adj w₁ w₂ → False := by
    intro w₁ w₂ j₁ j₂ hw₁ hw₂ heq hadj
    have hp := finProdFinEquiv.injective heq
    have hj : j₁ = j₂ := congrArg Prod.fst hp; subst hj
    have hadjG : G.Adj w₁.1 w₂.1 := induce_adj.mp hadj
    exact (col j₁).valid (induce_adj.mpr hadjG) (congrArg Prod.snd hp)
  have hcol_qℓ : (G.induce W).Colorable (q * ℓ) :=
    ⟨Coloring.mk (fun w : W ↦ finProdFinEquiv (jOf w, col (jOf w) ⟨w.1, memOf w⟩))
      fun {w₁ w₂} hadj heq ↦ haux w₁ w₂ (jOf w₁) (jOf w₂) (memOf w₁) (memOf w₂) heq hadj⟩
  exact hnot_colW (hcol_qℓ.mono hq_mul)

end ScottSeymourConjecture

/-! ### 2. Combinatorial Set-System Lemma from Paradoxical Tournaments -/

/-- For every positive integer `t`, every sufficiently large `n` admits a function
`f : {A : Finset (Fin n) // A.card = t} → Set (Fin n)` such that for any two `t`-subsets `A, B`,
at least one of `A ∩ f B` and `B ∩ f A` is empty, while every finite family `(A i)_{i ∈ I}` of at
most `log n / (2 t)` `t`-subsets has nonempty common intersection `⋂ i ∈ I, f (A i)`. -/
theorem exists_powersetCard_disjoint_cross_and_nonempty_inter {t : ℕ} (ht : 1 ≤ t) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ f : {A : Finset (Fin n) // A.card = t} → Set (Fin n),
        (∀ A B : {S : Finset (Fin n) // S.card = t},
          (A.1 : Set (Fin n)) ∩ f B = ∅ ∨ (B.1 : Set (Fin n)) ∩ f A = ∅) ∧
        ∀ {ι : Type*} (I : Finset ι) (A : ι → {S : Finset (Fin n) // S.card = t}),
          (I.card : ℝ) ≤ Real.log (n : ℝ) / (2 * (t : ℝ)) →
            (⋂ i ∈ I, f (A i)).Nonempty := by
  obtain ⟨n₁, hn₁⟩ := Digraph.exists_paradoxical_floor_half_log
  refine ⟨max n₁ 1, fun n hn ↦ ?_⟩
  have hn_pos_nat : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨T, hT, hpar⟩ := hn₁ n ((le_max_left _ _).trans hn)
  let f : {A : Finset (Fin n) // A.card = t} → Set (Fin n) :=
    fun A ↦ {v : Fin n | v ∉ A.1 ∧ ∀ u ∈ A.1, T.Adj v u}
  refine ⟨f, fun A B ↦ ?_, fun {ι} I A hI ↦ ?_⟩
  · by_contra hboth; push Not at hboth
    obtain ⟨⟨a, haA, _, haB⟩, ⟨b, hbB, _, hbA⟩⟩ := hboth
    exact hT.isOriented.not_adj_symm (haB b hbB) (hbA a haA)
  · classical
    let U : Finset (Fin n) := I.biUnion fun i ↦ (A i).1
    have hU_card_nat : U.card ≤ I.card * t := (Finset.card_biUnion_le).trans_eq <| by
      rw [Finset.sum_congr rfl fun i _ ↦ (A i).2, Finset.sum_const, smul_eq_mul]
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hU_real : (U.card : ℝ) ≤ Real.log (n : ℝ) / 2 := by
      calc
        (U.card : ℝ) ≤ ((I.card * t : ℕ) : ℝ) := Nat.cast_le.mpr hU_card_nat
        _ = (I.card : ℝ) * (t : ℝ) := Nat.cast_mul _ _
        _ ≤ (Real.log (n : ℝ) / (2 * (t : ℝ))) * (t : ℝ) :=
          mul_le_mul_of_nonneg_right hI ht_pos.le
        _ = Real.log (n : ℝ) / 2 := by field_simp [ht_pos.ne']
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) / 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hn_pos_nat)) (by norm_num)
    have hU_le_floor : U.card ≤ ⌊Real.log (n : ℝ) / 2⌋₊ :=
      (Nat.le_floor_iff hlog_nonneg).mpr hU_real
    have hfloor_le_n : ⌊Real.log (n : ℝ) / 2⌋₊ ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      have hlog_lt : Real.log (n : ℝ) / 2 ≤ (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hn_rpos]
      exact_mod_cast (Nat.floor_le hlog_nonneg).trans hlog_lt
    obtain ⟨x, hxU, hdom⟩ := (hpar.mono_le hU_le_floor hfloor_le_n) U rfl
    exact ⟨x, Set.mem_iInter₂.mpr fun i hi ↦
      ⟨fun hxA ↦ hxU (Finset.mem_biUnion.mpr ⟨i, hi, hxA⟩),
       fun u hu ↦ hdom u (Finset.mem_biUnion.mpr ⟨i, hi, hu⟩)⟩⟩

/-- Recall of Definition 7 and the Lovász–Schrijver chromatic number identity: for `1 ≤ k` and
`2 * k ≤ n`, the Schrijver graph `SimpleGraph.schrijverGraph n k` (the induced subgraph of the
Kneser graph `SimpleGraph.kneserGraph (Fin n) k` on cyclically stable `k`-subsets) satisfies
`χ(SG(n, k)) = χ(KG(n, k)) = n - 2 * k + 2`. -/
theorem chromaticNumber_schrijverGraph_eq_kneserGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (schrijverGraph n k).chromaticNumber = (kneserGraph (Fin n) k).chromaticNumber ∧
      (kneserGraph (Fin n) k).chromaticNumber = (n - 2 * k + 2 : ℕ) :=
  ⟨(chromaticNumber_schrijverGraph hk hn).trans (chromaticNumber_kneserGraph_fin hk hn).symm,
    chromaticNumber_kneserGraph_fin hk hn⟩

/-! ### 3. Cyclic Gap Sets and Schrijver Graph Vertex-Count Bounds -/

/-- Cyclic successor `(r + 1) mod n` on `Fin n`. -/
@[expose] def cyclicSucc {n : ℕ} (r : Fin n) : Fin n := ⟨(r.1 + 1) % n, Nat.mod_lt _ r.pos⟩
/-- Definitional expansion of `cyclicSucc`. -/
theorem cyclicSucc_def {n : ℕ} (r : Fin n) :
    cyclicSucc r = ⟨(r.1 + 1) % n, Nat.mod_lt _ r.pos⟩ := rfl
/-- Underlying natural-number value of `cyclicSucc`. -/
@[simp, grind =]
theorem val_cyclicSucc {n : ℕ} (r : Fin n) : (cyclicSucc r).1 = (r.1 + 1) % n := rfl
/-- When `NeZero n`, `cyclicSucc r` coincides with `r + 1` in `Fin n`. -/
@[simp, grind =]
theorem cyclicSucc_eq_add_one {n : ℕ} [NeZero n] (r : Fin n) : cyclicSucc r = r + 1 := by
  ext; simp [Fin.val_add]

/-- The cyclic gap set of `S : Finset (Fin n)`, consisting of all `r : Fin n` such that neither `r`
nor its cyclic successor `cyclicSucc r` belongs to `S`. -/
@[expose] def cyclicGap {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun r ↦ r ∉ S ∧ cyclicSucc r ∉ S
/-- Definitional expansion of `cyclicGap`. -/
theorem cyclicGap_def {n : ℕ} (S : Finset (Fin n)) :
    cyclicGap S = Finset.univ.filter fun r ↦ r ∉ S ∧ cyclicSucc r ∉ S := rfl
/-- Membership characterization for `cyclicGap`. -/
@[simp, grind =]
theorem mem_cyclicGap {n : ℕ} {S : Finset (Fin n)} {r : Fin n} :
    r ∈ cyclicGap S ↔ r ∉ S ∧ cyclicSucc r ∉ S := by simp [cyclicGap]

private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] (x : Fin n) :
    (SimpleGraph.cycleGraph n).Adj x (x + 1) := by
  rw [SimpleGraph.cycleGraph_adj']; right; rw [add_sub_cancel_left]
  simp only [Fin.coe_ofNat_eq_mod]; exact Nat.mod_eq_of_lt (by omega)

/-- Every cyclically stable `k`-subset `S` of `Fin n` (`1 ≤ k`, `2 * k ≤ n`) has cyclic gap set of
cardinality `n - 2 * k`. -/
theorem card_cyclicGap_of_mem_cyclicallyStableFinsets {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {S : Finset (Fin n)} (hS : S ∈ Finset.cyclicallyStableFinsets n k) :
    (cyclicGap S).card = n - 2 * k := by
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hcard, hcyc⟩ := Finset.mem_cyclicallyStableFinsets.mp hS
  let pred : Fin n ↪ Fin n := ⟨fun x ↦ x - 1, fun _ _ h ↦ sub_left_inj.mp h⟩
  have hdisj : Disjoint S (S.map pred) := by
    rw [Finset.disjoint_left]; intro r hrS hrmap
    obtain ⟨x, hxS, hrx⟩ := Finset.mem_map.mp hrmap
    have hx_eq : x = r + 1 := eq_add_of_sub_eq hrx
    have hadj := cycleGraph_adj_add_one hn2 r
    exact hcyc hrS (hx_eq ▸ hxS) ((SimpleGraph.cycleGraph n).ne_of_adj hadj) hadj
  have heq : cyclicGap S = (S ∪ S.map pred)ᶜ := by
    ext r
    simp only [mem_cyclicGap, cyclicSucc_eq_add_one, mem_compl, mem_union, mem_map, pred,
      not_or, not_exists, not_and]
    exact ⟨fun ⟨hr, hr1⟩ ↦ ⟨hr, fun x hxS hxr ↦ hr1 (eq_add_of_sub_eq hxr ▸ hxS)⟩,
      fun ⟨hr, hmap⟩ ↦ ⟨hr, fun hr1 ↦ hmap (r + 1) hr1 (add_sub_cancel_right r 1)⟩⟩
  rw [heq, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, hcard, two_mul]

/-- For `1 ≤ k` and `2 * k < n`, `cyclicGap` is injective on
`Finset.cyclicallyStableFinsets n k`. -/
theorem injOn_cyclicGap_cyclicallyStableFinsets {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) :
    Set.InjOn cyclicGap (Finset.cyclicallyStableFinsets n k : Set (Finset (Fin n))) := by
  intro A hA B hB hgap
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hstep : ∀ {S : Finset (Fin n)}, S ∈ Finset.cyclicallyStableFinsets n k →
      ∀ x : Fin n, x + 1 ∈ S ↔ x ∉ cyclicGap S ∧ x ∉ S := fun {S} hS x ↦ by
    obtain ⟨_, hcyc⟩ := Finset.mem_cyclicallyStableFinsets.mp hS
    have hadj := cycleGraph_adj_add_one hn2 x
    have hnot : ¬ (x ∈ S ∧ x + 1 ∈ S) := fun ⟨hx, hx1⟩ ↦
      hcyc hx hx1 ((SimpleGraph.cycleGraph n).ne_of_adj hadj) hadj
    simp only [mem_cyclicGap, cyclicSucc_eq_add_one]; tauto
  have hcardA := card_cyclicGap_of_mem_cyclicallyStableFinsets hk hn.le hA
  obtain ⟨r₀, hr₀A⟩ : (cyclicGap A).Nonempty := Finset.card_pos.mp (by omega)
  have hr₀B : r₀ ∈ cyclicGap B := hgap ▸ hr₀A
  let shift : ℕ → Fin n := fun m ↦ ⟨(r₀.1 + m) % n, Nat.mod_lt _ (by omega)⟩
  have hind : ∀ m : ℕ, shift m ∈ A ↔ shift m ∈ B := by
    intro m; induction m with
    | zero =>
      have h0 : shift 0 = r₀ := Fin.ext (by simp [shift, Nat.mod_eq_of_lt r₀.isLt])
      rw [h0]; exact iff_of_false (mem_cyclicGap.mp hr₀A).1 (mem_cyclicGap.mp hr₀B).1
    | succ m ih =>
      have hsucc : shift (m + 1) = shift m + 1 := Fin.ext (by
        simp [shift, Fin.val_add, Nat.add_assoc])
      rw [hsucc, hstep hA, hstep hB, hgap, ih]
  ext y
  have hy : shift (n + y.1 - r₀.1) = y := Fin.ext (by
    have hadd : r₀.1 + (n + y.1 - r₀.1) = n + y.1 := by have := r₀.isLt; omega
    simp [shift, hadd, Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt])
  simpa only [hy] using hind (n + y.1 - r₀.1)

/-- For `1 ≤ k` and `2 * k < n`, the number of cyclically stable `k`-subsets of `Fin n` is at most
`n.choose (n - 2 * k)`. -/
theorem card_cyclicallyStableFinsets_le_choose_sub_two_mul {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k < n) :
    (Finset.cyclicallyStableFinsets n k).card ≤ n.choose (n - 2 * k) := by
  have hmaps : ∀ S ∈ Finset.cyclicallyStableFinsets n k,
      cyclicGap S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2 * k) := fun S hS ↦
    Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, card_cyclicGap_of_mem_cyclicallyStableFinsets hk hn.le hS⟩
  exact (Finset.card_le_card_of_injOn cyclicGap hmaps
    (injOn_cyclicGap_cyclicallyStableFinsets hk hn)).trans_eq
      (by rw [Finset.card_powersetCard, Finset.card_fin])

/-- Boundary witness on `Fin 7` (`k = 3`, `2 * k < 7`): the unrestricted `3`-subsets `{0, 1, 3}`
and `{0, 2, 3}` are distinct yet have identical cyclic gap set `{4, 5}`, showing that recovery from
`cyclicGap` requires cyclic stability. -/
theorem exists_powersetCard_ne_and_cyclicGap_eq :
    ∃ A B : Finset (Fin 7),
      A ∈ (Finset.univ : Finset (Fin 7)).powersetCard 3 ∧
      B ∈ (Finset.univ : Finset (Fin 7)).powersetCard 3 ∧
      A ≠ B ∧ cyclicGap A = cyclicGap B ∧ cyclicGap A = {4, 5} :=
  ⟨{0, 1, 3}, {0, 2, 3}, by decide, by decide, by decide, by decide, by decide⟩

/-- Boundary witness on `Fin 4` at `n = 2 * k` (`k = 2`): the two alternating cyclically stable
`2`-subsets `{0, 2}` and `{1, 3}` are distinct yet both have `cyclicGap = ∅`, and
`(Finset.cyclicallyStableFinsets 4 2).card = 2 > 1 = Nat.choose 4 (4 - 2 * 2)`, showing that strict
inequality `2 * k < n` is necessary for `injOn_cyclicGap_cyclicallyStableFinsets` and
`card_cyclicallyStableFinsets_le_choose_sub_two_mul`. -/
theorem exists_cyclicallyStable_two_mul_cyclicGap_eq_and_card_gt_choose :
    ({0, 2} : Finset (Fin 4)) ∈ Finset.cyclicallyStableFinsets 4 2 ∧
    ({1, 3} : Finset (Fin 4)) ∈ Finset.cyclicallyStableFinsets 4 2 ∧
    ({0, 2} : Finset (Fin 4)) ≠ {1, 3} ∧
    cyclicGap ({0, 2} : Finset (Fin 4)) = ∅ ∧
    cyclicGap ({1, 3} : Finset (Fin 4)) = ∅ ∧
    (Finset.cyclicallyStableFinsets 4 2).card = 2 ∧
    Nat.choose 4 (4 - 2 * 2) = 1 ∧
    Nat.choose 4 (4 - 2 * 2) < (Finset.cyclicallyStableFinsets 4 2).card :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### 4. Main Counterexample Theorem and Disproof of the Scott–Seymour Conjecture -/

section MainCounterexample
private lemma cliqueFree_three_of_colorable_two {V : Type*} {G : SimpleGraph V}
    (hcol : G.Colorable 2) : G.CliqueFree 3 := by
  obtain ⟨c⟩ := hcol; intro s hs
  have hinj : Set.InjOn c (s : Set V) := fun u hu v hv hcuv ↦ by
    by_contra hne; exact c.valid (hs.isClique hu hv hne) hcuv
  have hle := Finset.card_le_card_of_injOn c (fun _ _ ↦ Finset.mem_univ (α := Fin 2) _) hinj
  have hcard := hs.card_eq; rw [Finset.card_fin] at hle; omega

private lemma colorable_two_and_chromaticNumber_fromEdgeSet_singleton {V : Type*}
    {u v : V} (hne : u ≠ v) :
    (fromEdgeSet {s(u, v)}).Colorable 2 ∧ (fromEdgeSet {s(u, v)}).chromaticNumber = 2 := by
  classical
  have hcol2 : (fromEdgeSet {s(u, v)}).Colorable 2 := by
    refine ⟨Coloring.mk (fun x : V ↦ if x = u then 0 else 1) fun {x y} hadj hcol ↦ ?_⟩
    rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne.symm] at hcol
  have hadj : (fromEdgeSet {s(u, v)}).Adj u v := by
    rw [fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, hne⟩
  exact ⟨hcol2, le_antisymm hcol2.chromaticNumber_le
    (two_le_chromaticNumber_iff_ne_bot.mpr (ne_bot_iff_exists_adj.mpr ⟨u, v, hadj⟩))⟩

private lemma cliqueFree_three_schrijverGraph_of_lt_three_mul {n k : ℕ} (hn : n < 3 * k) :
    (schrijverGraph n k).CliqueFree 3 := by
  intro s hs; obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hadjAB : Disjoint A.1 B.1 := (hs.isClique (by simp) (by simp) hAB).2
  have hadjAC : Disjoint A.1 C.1 := (hs.isClique (by simp) (by simp) hAC).2
  have hadjBC : Disjoint B.1 C.1 := (hs.isClique (by simp) (by simp) hBC).2
  have hunion : (A.1 ∪ B.1 ∪ C.1).card = 3 * k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hadjAC, hadjBC⟩),
      Finset.card_union_of_disjoint hadjAB, (Finset.mem_cyclicallyStableFinsets.mp A.2).1,
      (Finset.mem_cyclicallyStableFinsets.mp B.2).1,
      (Finset.mem_cyclicallyStableFinsets.mp C.2).1]; ring
  have hle : (A.1 ∪ B.1 ∪ C.1).card ≤ n := by
    simpa [Finset.card_fin] using (A.1 ∪ B.1 ∪ C.1).card_le_univ
  omega

private lemma card_cyclicallyStableFinsets_gt_of_pos {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    k + 1 ≤ (Finset.cyclicallyStableFinsets (2 * k + t) k).card := by
  have hid := Finset.mul_card_cyclicallyStableFinsets (n := 2 * k + t) (k := k) (by omega)
  rw [show 2 * k + t - k = k + t by omega] at hid
  have hchoose : k + 1 ≤ (k + t).choose k := by
    simpa [Nat.choose_succ_self_right] using Nat.choose_le_choose k (by omega : k + 1 ≤ k + t)
  exact Nat.le_of_mul_le_mul_left (c := k + t)
    (hid ▸ Nat.mul_le_mul (by omega) hchoose) (by omega)

/-- **Triangle-free counterexample to tournament-locality of chromatic number**: for every positive
integer `χ` and every threshold `N₀`, there exist `N ≥ N₀`, a triangle-free graph `G` on `Fin N`
with `G.chromaticNumber = χ`, and a tournament `T` on `Fin N` such that for every set `U` of at
most `log N / (2 * χ ^ 2)` vertices, `(G.induce (T.outImage U)).chromaticNumber ≤ 2`. -/
theorem exists_triangleFree_chromaticNumber_eq_and_outImage_le_two {χ : ℕ} (hχ : 1 ≤ χ)
    (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
      G.CliqueFree 3 ∧ G.chromaticNumber = (χ : ℕ∞) ∧ T.IsTournament ∧
      ∀ U : Finset (Fin N), (U.card : ℝ) ≤ Real.log (N : ℝ) / (2 * (χ : ℝ) ^ 2) →
        (G.induce (T.outImage (U : Set (Fin N)))).chromaticNumber ≤ 2 := by
  rcases eq_or_lt_of_le hχ with rfl | hχ2
  · let N : ℕ := max N₀ 1
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (le_max_right N₀ 1)
    have hcol_bot : (⊥ : SimpleGraph (Fin N)).Colorable 2 :=
      ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun h ↦ False.elim h⟩
    exact ⟨N, le_max_left _ _, ⊥, Digraph.ofLinearOrder inferInstance,
      cliqueFree_bot (by norm_num), chromaticNumber_bot, Digraph.isTournament_ofLinearOrder _,
      fun U _ ↦ (hcol_bot.of_hom (Embedding.induce _).toHom).chromaticNumber_le⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hχ2) with rfl | hχ3
  · let N : ℕ := max N₀ 2
    have hN2 : 2 ≤ N := le_max_right _ _
    have h01_ne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    obtain ⟨hcol2, hGχ⟩ := colorable_two_and_chromaticNumber_fromEdgeSet_singleton h01_ne
    exact ⟨N, le_max_left _ _, _, Digraph.ofLinearOrder inferInstance,
      cliqueFree_three_of_colorable_two hcol2, hGχ, Digraph.isTournament_ofLinearOrder _,
      fun U _ ↦ (hcol2.of_hom (Embedding.induce _).toHom).chromaticNumber_le⟩
  · set t : ℕ := χ - 2
    have ht : 1 ≤ t := by omega
    obtain ⟨n₀, hn₀⟩ := exists_powersetCard_disjoint_cross_and_nonempty_inter ht
    let k : ℕ := max (max (t + 1) N₀) n₀
    have hk_gt_t : t < k := Nat.lt_of_succ_le ((le_max_left _ _).trans (le_max_left _ _))
    have hk_pos : 1 ≤ k := by omega
    let n : ℕ := 2 * k + t
    obtain ⟨f, hf_disj, hf_inter⟩ := hn₀ n ((le_max_right _ _).trans (by omega : k ≤ n))
    let N : ℕ := (Finset.cyclicallyStableFinsets n k).card
    have hN_gt_k : k + 1 ≤ N := card_cyclicallyStableFinsets_gt_of_pos hk_pos ht
    have hN_ge_N0 : N₀ ≤ N :=
      (((le_max_right (t + 1) N₀).trans (le_max_left _ n₀)).trans (Nat.le_succ k)).trans hN_gt_k
    have hN_le_pow : N ≤ n ^ t := by
      have h1 := card_cyclicallyStableFinsets_le_choose_sub_two_mul hk_pos
        (by omega : 2 * k < n)
      rw [show n - 2 * k = t by omega] at h1
      have h2 : n.choose t ≤ n.choose t * t.factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos t)
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose] at h2
      exact h1.trans (h2.trans (Nat.descFactorial_le_pow n t))
    let e : Fin N ≃ Finset.cyclicallyStableFinsets n k :=
      (Finset.cyclicallyStableFinsets n k).equivFin.symm
    let G : SimpleGraph (Fin N) := (schrijverGraph n k).comap e
    have hG_cf : G.CliqueFree 3 := fun s hs ↦ by
      refine cliqueFree_three_schrijverGraph_of_lt_three_mul (n := n) (k := k) (by omega)
        (s.map e.toEmbedding) ⟨fun x hx y hy hxy ↦ ?_, by simp [hs.card_eq]⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact hs.isClique hu hv fun huv ↦ hxy (congrArg e huv)
    have hG_χ : G.chromaticNumber = (χ : ℕ∞) := by
      rw [chromaticNumber_congr (comapGraphIso e (schrijverGraph n k)),
        chromaticNumber_schrijverGraph hk_pos (by omega)]
      congr 1; omega
    let gapOf : Fin N → {A : Finset (Fin n) // A.card = t} := fun u ↦
      ⟨cyclicGap (e u).1, by
        have hc := card_cyclicGap_of_mem_cyclicallyStableFinsets hk_pos (by omega) (e u).2
        omega⟩
    let D : Digraph (Fin N) := ⟨fun u v ↦ ((gapOf v).1 : Set (Fin n)) ∩ f (gapOf u) = ∅⟩
    have hD_tot : ∀ u v : Fin N, D.Adj u v ∨ D.Adj v u := fun u v ↦
      (hf_disj (gapOf v) (gapOf u)).imp id id
    let T : Digraph (Fin N) := ⟨fun u v ↦ (u < v ∧ D.Adj u v) ∨ (v < u ∧ ¬ D.Adj v u)⟩
    have hT_le_D : T ≤ D := fun u v huv ↦
      huv.elim And.right fun ⟨_, hnvu⟩ ↦ (hD_tot u v).resolve_right hnvu
    have hT_tourn : T.IsTournament := by
      rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
      refine ⟨fun u h ↦ h.elim (fun h1 ↦ lt_irrefl u h1.1) (fun h2 ↦ lt_irrefl u h2.1),
        fun u v hne ↦ ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [T, hlt, lt_asymm hlt]
      · simp [T, hgt, lt_asymm hgt]
    refine ⟨N, hN_ge_N0, G, T, hG_cf, hG_χ, hT_tourn, fun U hU ↦ ?_⟩
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hlogN_le : Real.log (N : ℝ) ≤ (t : ℝ) * Real.log (n : ℝ) :=
      (Real.log_le_log hN_rpos (by exact_mod_cast hN_le_pow)).trans_eq (Real.log_pow (n : ℝ) t)
    have ht_lt_χ : (t : ℝ) ≤ (χ : ℝ) := by exact_mod_cast (by omega : t ≤ χ)
    have hU_bound : (U.card : ℝ) ≤ Real.log (n : ℝ) / (2 * (t : ℝ)) := by
      calc
        (U.card : ℝ) ≤ Real.log (N : ℝ) / (2 * (χ : ℝ) ^ 2) := hU
        _ ≤ Real.log (N : ℝ) / (2 * (t : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left hlogN_nonneg (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_rpos.le ht_lt_χ 2) (by norm_num))
        _ ≤ ((t : ℝ) * Real.log (n : ℝ)) / (2 * (t : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hlogN_le (by positivity)
        _ = Real.log (n : ℝ) / (2 * (t : ℝ)) := by field_simp [ht_rpos.ne']
    obtain ⟨r, hr⟩ := hf_inter U gapOf hU_bound
    have hout_not_gap : ∀ v ∈ T.outImage (U : Set (Fin N)),
        r ∈ (e v).1 ∨ cyclicSucc r ∈ (e v).1 := by
      rintro v ⟨u, huU, huv⟩
      have hr_not_gap : r ∉ cyclicGap (e v).1 := fun hrgap ↦ by
        have hmem : r ∈ ((gapOf v).1 : Set (Fin n)) ∩ f (gapOf u) :=
          ⟨hrgap, Set.mem_iInter₂.mp hr u (Finset.mem_coe.mp huU)⟩
        rw [hT_le_D huv] at hmem; exact hmem
      rw [mem_cyclicGap] at hr_not_gap; tauto
    refine (Coloring.mk (fun x ↦ if r ∈ (e x.1).1 then (0 : Fin 2) else 1) ?_
      |>.colorable.chromaticNumber_le)
    intro x y hadj hcol_eq
    have hdisj : Disjoint (e x.1).1 (e y.1).1 := hadj.2
    by_cases hrx : r ∈ (e x.1).1 <;> by_cases hry : r ∈ (e y.1).1
    · exact Finset.disjoint_left.mp hdisj hrx hry
    · simp [hrx, hry] at hcol_eq
    · simp [hrx, hry] at hcol_eq
    · exact Finset.disjoint_left.mp hdisj
        ((hout_not_gap x.1 x.2).resolve_left hrx) ((hout_not_gap y.1 y.2).resolve_left hry)

/-- **Counterexample to tournament-locality of chromatic number**: for every positive integer `χ`
and every threshold `N₀`, there exist `N ≥ N₀`, a graph `G` on `Fin N` with `G.chromaticNumber = χ`,
and a tournament `T` on `Fin N` such that for every set `U` of at most `log N / (2 * χ ^ 2)`
vertices, `(G.induce (T.outImage U)).chromaticNumber ≤ 2`. -/
theorem exists_chromaticNumber_eq_and_outImage_le_two {χ : ℕ} (hχ : 1 ≤ χ) (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
      G.chromaticNumber = (χ : ℕ∞) ∧ T.IsTournament ∧
      ∀ U : Finset (Fin N), (U.card : ℝ) ≤ Real.log (N : ℝ) / (2 * (χ : ℝ) ^ 2) →
        (G.induce (T.outImage (U : Set (Fin N)))).chromaticNumber ≤ 2 := by
  obtain ⟨N, hN, G, T, -, hGχ, hT, hU⟩ :=
    exists_triangleFree_chromaticNumber_eq_and_outImage_le_two hχ N₀
  exact ⟨N, hN, G, T, hGχ, hT, hU⟩

/-- Disproof of the `k`-level Scott–Seymour conjecture for every `k ≥ 3`. -/
theorem not_scottSeymourConjectureAt {k : ℕ} (hk : 3 ≤ k) : ¬ ScottSeymourConjectureAt k := by
  rintro ⟨χ, hχ⟩; let χ' : ℕ := max χ 1
  have hχ'_pos : 1 ≤ χ' := le_max_right _ _
  let N₀ : ℕ := ⌈Real.exp (2 * (χ' : ℝ) ^ 2)⌉₊
  obtain ⟨N, hN, G, T, hGχ, hT, hU⟩ := exists_chromaticNumber_eq_and_outImage_le_two hχ'_pos N₀
  obtain ⟨v, hv⟩ := hχ N G T (hGχ ▸ Nat.cast_le.mpr (le_max_left _ _)) hT
  have hN_exp : Real.exp (2 * (χ' : ℝ) ^ 2) ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hlog : 2 * (χ' : ℝ) ^ 2 ≤ Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN_exp
  have hdenom_pos : (0 : ℝ) < 2 * (χ' : ℝ) ^ 2 := by
    have : (0 : ℝ) < (χ' : ℝ) := Nat.cast_pos.mpr hχ'_pos; positivity
  have hcard1 : (({v} : Finset (Fin N)).card : ℝ) ≤ Real.log (N : ℝ) / (2 * (χ' : ℝ) ^ 2) := by
    rwa [Finset.card_singleton, Nat.cast_one, le_div_iff₀ hdenom_pos, one_mul]
  have hout : T.outImage (({v} : Finset (Fin N)) : Set (Fin N)) = T.outNeighborSet v := by
    rw [Finset.coe_singleton, Digraph.outImage_singleton]
  exact absurd (((Nat.cast_le.mpr hk).trans hv).trans (hout ▸ hU {v} hcard1)) (by decide)

/-- Disproof of the Scott–Seymour conjecture (`ScottSeymourConjecture`). -/
theorem not_scottSeymourConjecture : ¬ ScottSeymourConjecture :=
  fun h ↦ not_scottSeymourConjectureAt le_rfl (h 3 (by omega))
end MainCounterexample

/-! ### 5. Two-Tournament Counterexample Corollary and Raw Backedge Witness -/

section TwoTournaments

private lemma acyclicColorable_induce_backedgeTournament_of_colorable {V : Type*}
    {H : SimpleGraph V} (l : LinearOrder V) {S : Set V} {m : ℕ}
    (hcol : (H.induce S).Colorable m) :
    ((H.backedgeTournament l).induce S).AcyclicColorable m := by
  obtain ⟨c⟩ := hcol
  have hT_ind := (H.isTournament_backedgeTournament l).induce S
  refine ⟨c, hT_ind.isAcyclicColoring_iff_forall_isTrans.mpr fun a ↦ ?_⟩
  let I : Set V := Subtype.val '' (c ⁻¹' {a})
  have hI_indep : H.IsIndepSet I := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ hadj
    exact c.valid (SimpleGraph.induce_adj.mpr hadj) (hx.trans hy.symm)
  have htrans := hI_indep.isTrans_induce_backedgeTournament l
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  rw [Digraph.induce_adj, Digraph.induce_adj] at hxy hyz ⊢
  have hxz := htrans.trans ⟨x.1.1, x.1, x.2, rfl⟩ ⟨y.1.1, y.1, y.2, rfl⟩
    ⟨z.1.1, z.1, z.2, rfl⟩ (Digraph.induce_adj.mpr hxy) (Digraph.induce_adj.mpr hyz)
  rwa [Digraph.induce_adj] at hxz

/-- **Two-tournament counterexample to tournament-locality of chromatic number**: for every positive
integer `χ` and every threshold `N₀`, there exist `N ≥ N₀` and two tournaments `T₁, T₂` on `Fin N`
such that `T₁.chromaticNumber = χ` and for every set `U` of at most `log N / (8 * χ ^ 2)` vertices,
`(T₁.induce (T₂.outImage U)).chromaticNumber ≤ 2`. -/
theorem exists_tournaments_chromaticNumber_eq_and_outImage_le_two {χ : ℕ} (hχ : 1 ≤ χ)
    (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ T₁ T₂ : Digraph (Fin N),
      T₁.IsTournament ∧ T₂.IsTournament ∧ T₁.chromaticNumber = χ ∧
      ∀ U : Finset (Fin N), (U.card : ℝ) ≤ Real.log (N : ℝ) / (8 * (χ : ℝ) ^ 2) →
        (T₁.induce (T₂.outImage (U : Set (Fin N)))).chromaticNumber ≤ 2 := by
  obtain ⟨N, hN_max, G, T₂, hcf, hGχ, hT₂, hU⟩ :=
    exists_triangleFree_chromaticNumber_eq_and_outImage_le_two
      (by omega : 1 ≤ 2 * χ) (max N₀ 1)
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp ((le_max_right _ _).trans hN_max)
  let l : LinearOrder (Fin N) := inferInstance
  have hbt_ge : χ ≤ (G.backedgeTournament l).chromaticNumber := by
    have hle :=
      SimpleGraph.chromaticNumber_toNat_le_two_mul_backedgeTournament_of_cliqueFree_three l hcf
    have htoNat : G.chromaticNumber.toNat = 2 * χ := by
      rw [hGχ]; exact ENat.toNat_natCast (2 * χ)
    omega
  obtain ⟨H, hHG, hHχ⟩ := SimpleGraph.exists_le_chromaticNumber_backedgeTournament_eq l hχ hbt_ge
  let T₁ : Digraph (Fin N) := H.backedgeTournament l
  have hT₁ : T₁.IsTournament := H.isTournament_backedgeTournament l
  refine ⟨N, (le_max_left _ _).trans hN_max, T₁, T₂, hT₁, hT₂, hHχ, fun U hU_card ↦ ?_⟩
  have hdenom : (2 : ℝ) * ((2 * χ : ℕ) : ℝ) ^ 2 = 8 * (χ : ℝ) ^ 2 := by push_cast; ring
  have hG_col2 : (G.induce (T₂.outImage (U : Set (Fin N)))).Colorable 2 :=
    (SimpleGraph.chromaticNumber_le_iff_colorable (n := 2)).mp (hU U (by rwa [hdenom]))
  have hH_col2 : (H.induce (T₂.outImage (U : Set (Fin N)))).Colorable 2 := by
    obtain ⟨c⟩ := hG_col2
    exact ⟨SimpleGraph.Coloring.mk c fun hadj ↦ c.valid (SimpleGraph.induce_adj.mpr
      (hHG (SimpleGraph.induce_adj.mp hadj)))⟩
  exact (hT₁.induce _).chromaticNumber_le_iff_acyclicColorable.mpr
    (acyclicColorable_induce_backedgeTournament_of_colorable l hH_col2)

end TwoTournaments

/-- Witness at `χ = 1` (`K = 2 * χ = 2`) for any `N ≥ 3`: the single-edge graph `{0, 2}` on `Fin N`
is triangle-free with chromatic number `2` and every out-image in the transitive tournament
`Digraph.ofLinearOrder` induces a `2`-colorable subgraph, yet its raw backedge tournament contains
the cyclic triangle `{0, 1, 2}` and hence has chromatic number `2 > 1`, illustrating the necessity
of passing to a spanning subgraph `H ≤ G` to achieve exact equality `T₁.chromaticNumber = χ`. -/
theorem exists_triangleFree_chromaticNumber_two_mul_backedgeTournament_gt {N : ℕ} (hN : 3 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (T : Digraph (Fin N)),
      G.CliqueFree 3 ∧ G.chromaticNumber = 2 ∧ T.IsTournament ∧
      (∀ U : Finset (Fin N), (G.induce (T.outImage (U : Set (Fin N)))).chromaticNumber ≤ 2) ∧
      (G.backedgeTournament (inferInstance : LinearOrder (Fin N))).chromaticNumber = 2 := by
  let v₀ : Fin N := ⟨0, by omega⟩; let v₁ : Fin N := ⟨1, by omega⟩; let v₂ : Fin N := ⟨2, by omega⟩
  let G : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet {s(v₀, v₂)}
  let l : LinearOrder (Fin N) := inferInstance
  have h02_ne : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
  obtain ⟨hcol2, hGχ⟩ := colorable_two_and_chromaticNumber_fromEdgeSet_singleton h02_ne
  have hadj02 : G.Adj v₀ v₂ := by rw [fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, h02_ne⟩
  have hbt_le : (G.backedgeTournament l).chromaticNumber ≤ 2 := by
    have hle := G.chromaticNumber_backedgeTournament_le_toNat l; rwa [hGχ] at hle
  have hbt_tri : (G.backedgeTournament l).IsCyclicTriangle {v₀, v₁, v₂} := by
    refine ⟨v₀, v₁, v₂, by simp [v₀, v₁, Fin.ext_iff], by simp [v₁, v₂, Fin.ext_iff],
      h02_ne, rfl, ?_, ?_, ?_⟩
    · rw [backedgeTournament_adj]
      exact .inl ⟨by simp [v₀, v₁, Fin.lt_def],
        by simp [G, fromEdgeSet_adj, v₀, v₁, v₂, Fin.ext_iff]⟩
    · rw [backedgeTournament_adj]
      exact .inl ⟨by simp [v₁, v₂, Fin.lt_def],
        by simp [G, fromEdgeSet_adj, v₀, v₁, v₂, Fin.ext_iff]⟩
    · rw [backedgeTournament_adj]; exact .inr ⟨by simp [v₀, v₂, Fin.lt_def], hadj02.symm⟩
  have hnot_col1 : ¬ (G.backedgeTournament l).AcyclicColorable 1 := by
    rw [Digraph.acyclicColorable_one_iff,
      (G.isTournament_backedgeTournament l).isAcyclic_iff_not_exists_isCyclicTriangle]
    exact fun hno ↦ hno ⟨{v₀, v₁, v₂}, hbt_tri⟩
  have hbt_ge : 2 ≤ (G.backedgeTournament l).chromaticNumber := by
    by_contra hlt
    exact hnot_col1 (((G.isTournament_backedgeTournament l).chromaticNumber_le_iff_acyclicColorable
      (n := 1)).mp (by omega))
  exact ⟨G, Digraph.ofLinearOrder l, cliqueFree_three_of_colorable_two hcol2, hGχ,
    Digraph.isTournament_ofLinearOrder l,
    fun U ↦ (hcol2.of_hom (Embedding.induce _).toHom).chromaticNumber_le,
    le_antisymm hbt_le hbt_ge⟩

/-! ### 6. Bipartite Disjoint-Parts Tournament Corollary -/

section BipartiteCorollary
private lemma chromaticNumber_induce_mono {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {X Y : Set V} (hXY : X ⊆ Y) :
    (D.induce X).chromaticNumber ≤ (D.induce Y).chromaticNumber := by
  let φ : (D.induce X).Iso ((D.induce Y).induce {y : Y | y.1 ∈ X}) :=
    { toFun := fun x ↦ ⟨⟨x.1, hXY x.2⟩, x.2⟩, invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; simp [Digraph.induce_adj] }
  rw [φ.chromaticNumber_eq]; exact Digraph.chromaticNumber_induce_le (hD.induce Y) _

private lemma induce_eq_of_forall_adj {V : Type*} {D₁ D₂ : Digraph V} {S : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ S, (D₁.Adj x y ↔ D₂.Adj x y)) :
    D₁.induce S = D₂.induce S := by
  ext x y; rw [Digraph.induce_adj, Digraph.induce_adj]; exact h x.1 x.2 y.1 y.2

private lemma cross_outImage_chromaticNumber_le_two {N : ℕ} {T T₁ T₂ : Digraph (Fin N)}
    {P Q : Set (Fin N)} (hT₁ : T₁.IsLoopless)
    (hQ : ∀ x ∈ Q, ∀ y ∈ Q, (T.Adj x y ↔ T₁.Adj x y))
    (hPQ : ∀ x ∈ P, ∀ y ∈ Q, (T.Adj x y ↔ T₂.Adj x y))
    {S : Finset (Fin N)} (hSP : (S : Set (Fin N)) ⊆ P)
    (hU : (T₁.induce (T₂.outImage (S : Set (Fin N)))).chromaticNumber ≤ 2) :
    (T.induce (Q ∩ T.outImage (S : Set (Fin N)))).chromaticNumber ≤ 2 := by
  have hout : Q ∩ T.outImage (S : Set (Fin N)) = Q ∩ T₂.outImage (S : Set (Fin N)) := by
    ext y; simp only [Set.mem_inter_iff, mem_outImage_iff]
    exact and_congr_right fun hyQ ↦ exists_congr fun x ↦
      and_congr_right fun hxS ↦ hPQ x (hSP hxS) y hyQ
  rw [hout, induce_eq_of_forall_adj (S := Q ∩ T₂.outImage (S : Set (Fin N)))
    fun x hx y hy ↦ hQ x hx.1 y hy.1]
  exact (chromaticNumber_induce_mono hT₁ Set.inter_subset_right).trans hU

/-- **Disjoint-parts tournament counterexample (disproof of the Nguyen–Scott–Seymour conjecture)**:
for every positive integer `χ` and every threshold `N₀`, there exist `N ≥ N₀`, a tournament `T` on
`Fin N`, and disjoint vertex subsets `A, B ⊆ Set.univ` with `χ ≤ (T.induce A).chromaticNumber` and
`χ ≤ (T.induce B).chromaticNumber` such that for all `A' ⊆ A` and `B' ⊆ B` of size at most
`log N / (32 * χ ^ 2)`, both `(T.induce (B ∩ T.outImage A')).chromaticNumber ≤ 2` and
`(T.induce (A ∩ T.outImage B')).chromaticNumber ≤ 2`. -/
theorem exists_tournament_disjoint_parts_chromaticNumber_ge_and_outImage_le_two {χ : ℕ}
    (hχ : 1 ≤ χ) (N₀ : ℕ) :
    ∃ N ≥ N₀, ∃ (T : Digraph (Fin N)) (A B : Set (Fin N)),
      T.IsTournament ∧ Disjoint A B ∧
      χ ≤ (T.induce A).chromaticNumber ∧ χ ≤ (T.induce B).chromaticNumber ∧
      (∀ A' : Finset (Fin N), (A' : Set (Fin N)) ⊆ A →
        (A'.card : ℝ) ≤ Real.log (N : ℝ) / (32 * (χ : ℝ) ^ 2) →
          (T.induce (B ∩ T.outImage (A' : Set (Fin N)))).chromaticNumber ≤ 2) ∧
      (∀ B' : Finset (Fin N), (B' : Set (Fin N)) ⊆ B →
        (B'.card : ℝ) ≤ Real.log (N : ℝ) / (32 * (χ : ℝ) ^ 2) →
          (T.induce (A ∩ T.outImage (B' : Set (Fin N)))).chromaticNumber ≤ 2) := by
  obtain ⟨N, hN, T₁, T₂, hT₁, hT₂, hχ₁, hU⟩ :=
    exists_tournaments_chromaticNumber_eq_and_outImage_le_two (by omega : 1 ≤ 2 * χ) N₀
  obtain ⟨A, B, hdisj, hunion, hAχ, hBχ⟩ :=
    hT₁.exists_partition_chromaticNumber_ge (a := χ) (b := χ) (by omega)
  let samePart : Fin N → Fin N → Prop := fun u v ↦ (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)
  have hsame_symm : ∀ u v : Fin N, samePart u v ↔ samePart v u := fun u v ↦ by
    dsimp [samePart]; tauto
  let T : Digraph (Fin N) :=
    ⟨fun u v ↦ (samePart u v ∧ T₁.Adj u v) ∨ (¬ samePart u v ∧ T₂.Adj u v)⟩
  have hT : T.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    refine ⟨fun u hu ↦ hu.elim (fun h1 ↦ hT₁.isLoopless.not_adj_self u h1.2)
      (fun h2 ↦ h2.1 <| ((Set.mem_union u A B).mp (hunion ▸ Set.mem_univ u)).imp
        (fun ha ↦ ⟨ha, ha⟩) fun hb ↦ ⟨hb, hb⟩), fun u v hne ↦ ?_⟩
    by_cases hs : samePart u v
    · simpa [T, hs, (hsame_symm u v).mp hs] using hT₁.adj_iff_not_adj hne
    · simpa [T, hs, show ¬ samePart v u from fun h ↦ hs ((hsame_symm v u).mp h)] using
        hT₂.adj_iff_not_adj hne
  have hTA : ∀ x ∈ A, ∀ y ∈ A, (T.Adj x y ↔ T₁.Adj x y) := fun x hx y hy ↦ by
    simp [T, show samePart x y from .inl ⟨hx, hy⟩]
  have hTB : ∀ x ∈ B, ∀ y ∈ B, (T.Adj x y ↔ T₁.Adj x y) := fun x hx y hy ↦ by
    simp [T, show samePart x y from .inr ⟨hx, hy⟩]
  have hTAB : ∀ x ∈ A, ∀ y ∈ B, (T.Adj x y ↔ T₂.Adj x y) := fun x hx y hy ↦ by
    have hs : ¬ samePart x y := fun h ↦ h.elim (fun h1 ↦ Set.disjoint_left.mp hdisj h1.2 hy)
      fun h2 ↦ Set.disjoint_left.mp hdisj hx h2.1
    simp [T, hs]
  have hTBA : ∀ x ∈ B, ∀ y ∈ A, (T.Adj x y ↔ T₂.Adj x y) := fun x hx y hy ↦ by
    have hs : ¬ samePart x y := fun h ↦ h.elim (fun h1 ↦ Set.disjoint_left.mp hdisj h1.1 hx)
      fun h2 ↦ Set.disjoint_left.mp hdisj hy h2.2
    simp [T, hs]
  have hdenom : (8 : ℝ) * ((2 * χ : ℕ) : ℝ) ^ 2 = 32 * (χ : ℝ) ^ 2 := by push_cast; ring
  refine ⟨N, hN, T, A, B, hT, hdisj, by rwa [induce_eq_of_forall_adj hTA],
    by rwa [induce_eq_of_forall_adj hTB], fun A' hA' hA'c ↦ ?_, fun B' hB' hB'c ↦ ?_⟩
  · exact cross_outImage_chromaticNumber_le_two hT₁.isLoopless hTB hTAB hA'
      (hU A' (by rwa [hdenom]))
  · exact cross_outImage_chromaticNumber_le_two hT₁.isLoopless hTA hTBA hB'
      (hU B' (by rwa [hdenom]))
end BipartiteCorollary
end Papers.arxiv_2305_15585
