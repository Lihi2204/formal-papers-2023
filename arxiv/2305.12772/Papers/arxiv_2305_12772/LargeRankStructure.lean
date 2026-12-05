module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12772.Basic

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Rank Counterexample Bi-Chromatic Structure (`r ≥ 3`)

Initial structural reductions for a minimal counterexample `G : ColouringTemplate V 3` to
`ForcingMinDegreeBound r` when `3 ≤ r`, following Section 2.2 of `arXiv:2305.12772`
(`arXiv:2305.12772v1`) under standard Lean axioms:

1. **Absence of bi-chromatic edges in colours `23` and rainbow edges**:
   `inf_one_two_eq_bot_of_counterexample` (`G 1 ⊓ G 2 = ⊥`), exposing its three internal claims
   `zero_region_empty_of_inf_one_two_ne_bot`, `r_le_card_bichrom_two_three_of_ne_bot`, and
   `cliqueFree_induce_bichrom_two_three`, together with `not_isRainbowEdge_of_counterexample`.
2. **All-or-nothing bi-chromatic degree spread in colours `1j`**:
   `inf_zero_eq_bot_or_forall_degree_pos_of_counterexample` (with its two crossing-edge elimination
   claims `no_comp_edges_between_bichrom_and_compl` and `no_color_edges_between_bichrom_and_compl`),
   `inf_zero_eq_bot_or_minDegree_gt_of_counterexample`, and
   `exists_inf_zero_ne_bot_of_counterexample`.

## Main declarations

* `Papers.arxiv_2305_12772.zero_region_empty_of_inf_one_two_ne_bot`
* `Papers.arxiv_2305_12772.r_le_card_bichrom_two_three_of_ne_bot`
* `Papers.arxiv_2305_12772.cliqueFree_induce_bichrom_two_three`
* `Papers.arxiv_2305_12772.inf_one_two_eq_bot_of_counterexample`
* `Papers.arxiv_2305_12772.not_isRainbowEdge_of_counterexample`
* `Papers.arxiv_2305_12772.no_comp_edges_between_bichrom_and_compl`
* `Papers.arxiv_2305_12772.no_color_edges_between_bichrom_and_compl`
* `Papers.arxiv_2305_12772.inf_zero_eq_bot_or_forall_degree_pos_of_counterexample`
* `Papers.arxiv_2305_12772.inf_zero_eq_bot_or_minDegree_gt_of_counterexample`
* `Papers.arxiv_2305_12772.exists_inf_zero_ne_bot_of_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.2, lines 409–524):
  - Lemma : `inf_one_two_eq_bot_of_counterexample`
    - Claim : `zero_region_empty_of_inf_one_two_ne_bot`
    - Claim : `r_le_card_bichrom_two_three_of_ne_bot`
    - Claim : `cliqueFree_induce_bichrom_two_three`
  - Corollary : `not_isRainbowEdge_of_counterexample`
  - Lemma :
    `inf_zero_eq_bot_or_forall_degree_pos_of_counterexample`,
    `inf_zero_eq_bot_or_minDegree_gt_of_counterexample`
    - First claim (`G_3[X, Y] = ∅`): `no_comp_edges_between_bichrom_and_compl`
    - Second claim (`G_2[X, Y] = ∅`): `no_color_edges_between_bichrom_and_compl`
  - Paragraph following :
    `exists_inf_zero_ne_bot_of_counterexample`

## Formalization Notes

In Claim  (`main.tex`, lines 437–440), the proof uses
$\lceil (1 - 1/r) N \rceil + \lceil N / (r + 1) \rceil \ge N$ for $N < r(r + 1)$ to deduce
$\delta(G_1) + \delta(G_2) \ge N$, which implicitly requires $\delta(G_2) > N / (r + 1)$.
Since the standing hypothesis only provides $\delta(G_2) + \delta(G_3) > 2N / (r + 1)$, this step
requires first swapping colours `2` and `3` without loss of generality so that
$\delta(G_2) \ge \delta(G_3)$, ensuring $\delta(G_2) > N / (r + 1)$ while leaving all hypotheses on
$X$ unchanged. In addition, the pigeonhole step `x x' \in G_1 \cap G_2 \cap G_3` uses that
$N_{G_1}(x)$ and $N_{G_2}(x')$ are disjoint subsets of $V \setminus \{x'\}$ (if
$x x' \notin G_1$) or $V \setminus \{x\}$ (if $x x' \notin G_2$), giving
$|N_{G_1}(x)| + |N_{G_2}(x')| \le N - 1 < N$. In the Lean formalization, this WLOG colour symmetry
and vertex-exclusion pigeonhole step are handled explicitly in
`r_le_card_bichrom_two_three_of_ne_bot`.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Absence of `23`-Bi-Chromatic and Rainbow Edges -/

section NoTwoThreeEdges

private lemma minDegree_le_card_sub_one {V : Type u} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    H.minDegree ≤ Fintype.card V - 1 := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
    have hlt : H.degree v < Fintype.card V := H.degree_lt_card_verts v
    omega
  · rw [not_nonempty_iff] at hne
    rw [minDegree_of_subsingleton]
    omega

private lemma card_three_disjoint_le {V : Type u} [Fintype V]
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    #A + #B + #C ≤ Fintype.card V := by
  classical
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hle : #(A ∪ B ∪ C) ≤ Fintype.card V := Finset.card_le_univ _
  rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB] at hle

private lemma minDegree_zero_add_two_mul_frac_gt {r N : ℕ} (hr : 3 ≤ r) (hN : 0 < N)
    {d0 : ℕ} (h1 : (1 - (1 : ℝ) / r) * N < d0) :
    (N : ℝ) < (d0 : ℝ) + 2 * (((r : ℝ) - 1) / (r * (r + 1)) * N) := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hident :
      (1 - (1 : ℝ) / r) * N + 2 * (((r : ℝ) - 1) / (r * (r + 1)) * N) - N =
        ((r : ℝ) - 3) / (r * (r + 1)) * N := by
    field_simp
    ring
  have hnonneg : (0 : ℝ) ≤ ((r : ℝ) - 3) / (r * (r + 1)) * N :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (le_of_lt hN0)
  linarith

/-- If `G 1 ⊓ G 2 ≠ ⊥` in a Gallai counterexample with `3 ≤ r`, then the set `Z` of vertices at
distance at least `2` from the support `X = (G 1 ⊓ G 2).support` in `G 1 ⊔ G 2` is empty. -/
theorem zero_region_empty_of_inf_one_two_ne_bot {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hne : G 1 ⊓ G 2 ≠ ⊥) :
    {z : V | z ∉ (G 1 ⊓ G 2).support ∧
        ∀ x ∈ (G 1 ⊓ G 2).support, ¬ (G 1).Adj z x ∧ ¬ (G 2).Adj z x} = ∅ := by
  classical
  let X : Set V := (G 1 ⊓ G 2).support
  let Y : Set V := {y : V | y ∉ X ∧ ∃ x ∈ X, (G 1).Adj y x ∨ (G 2).Adj y x}
  let Z : Set V := {z : V | z ∉ X ∧ ∀ x ∈ X, ¬ (G 1).Adj z x ∧ ¬ (G 2).Adj z x}
  change Z = ∅
  by_contra hZ_ne_empty
  have hZ_ne : Z.Nonempty := Set.nonempty_iff_ne_empty.mpr hZ_ne_empty
  have hX_ne : X.Nonempty := by
    obtain ⟨u, hu_pos, _⟩ := exists_minPosDegree_eq (G 1 ⊓ G 2) hne
    obtain ⟨v, huv⟩ := ((G 1 ⊓ G 2).degree_pos_iff_exists_adj u).mp hu_pos
    exact ⟨u, (SimpleGraph.mem_support (G := G 1 ⊓ G 2)).mpr ⟨v, huv⟩⟩
  have hXY_ne : (X ∪ Y).Nonempty := hX_ne.mono Set.subset_union_left
  have hcompl : IsCompl (X ∪ Y) Z := by
    constructor
    · rw [Set.disjoint_left]
      intro w hwXY hwZ
      rcases hwXY with hwX | hwY
      · exact hwZ.1 hwX
      · obtain ⟨_, x, hx, hwx⟩ := hwY
        rcases hwx with h1wx | h2wx
        · exact (hwZ.2 x hx).1 h1wx
        · exact (hwZ.2 x hx).2 h2wx
    · rw [codisjoint_iff]
      ext w
      simp only [Set.top_eq_univ, Set.mem_union, Set.mem_univ, iff_true]
      by_cases hwX : w ∈ X
      · exact Or.inl (Or.inl hwX)
      · by_cases hwY : ∃ x ∈ X, (G 1).Adj w x ∨ (G 2).Adj w x
        · exact Or.inl (Or.inr ⟨hwX, hwY⟩)
        · push Not at hwY
          exact Or.inr ⟨hwX, hwY⟩
  have hcross : ∃ y ∈ X ∪ Y, ∃ z ∈ Z, (G 1).Adj y z ∨ (G 2).Adj y z := by
    by_contra hno
    push Not at hno
    have hone : G.IsOneCut (X ∪ Y) Z :=
      (ColouringTemplate.isOneCut_iff G (X ∪ Y) Z).mpr
        ⟨hcompl, fun a ha b hb h ↦ (hno a ha b hb).1 h,
          fun a ha b hb h ↦ (hno a ha b hb).2 h⟩
    exact not_isNontrivialOneCut_of_counterexample G hG (by omega) hIH h1 h2_pos h3_pos h23
      ((ColouringTemplate.isNontrivialOneCut_iff G (X ∪ Y) Z).mpr ⟨hone, hXY_ne, hZ_ne⟩)
  obtain ⟨y, hyXY, z, hzZ, hyz⟩ := hcross
  have hyY : y ∈ Y := by
    rcases hyXY with hyX | hyY
    · rcases hyz with h1yz | h2yz
      · exact False.elim ((hzZ.2 y hyX).1 h1yz.symm)
      · exact False.elim ((hzZ.2 y hyX).2 h2yz.symm)
    · exact hyY
  obtain ⟨_, x, hxX, hyx⟩ := hyY
  have hx_pos : 0 < (G 1 ⊓ G 2).degree x := by
    obtain ⟨w, hxw⟩ := (SimpleGraph.mem_support (G := G 1 ⊓ G 2)).mp hxX
    exact ((G 1 ⊓ G 2).degree_pos_iff_exists_adj x).mpr ⟨w, hxw⟩
  have hpos_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < minPosDegree (G 1 ⊓ G 2) := by
    rcases minPosDegree_inf_gt_or_eq_bot G hG (by omega) h1 h23 (i := 1) (j := 2) (by decide)
      with hbot | hgt
    · exact False.elim (hne hbot)
    · exact hgt
  have hx_deg_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 1 ⊓ G 2).degree x :=
    lt_of_lt_of_le hpos_gt (Nat.cast_le.mpr (minPosDegree_le_degree_of_pos (G 1 ⊓ G 2) hx_pos))
  obtain ⟨hd1_gt, hd2_gt⟩ :=
    minDegree_gt_of_counterexample G hG (by omega) h1 h2_pos h3_pos h23
  have hy0_disj_X : Disjoint ((G 0).neighborFinset y) ((G 1 ⊓ G 2).neighborFinset x) := by
    rw [Finset.disjoint_left]
    intro w hwy0 hwx
    rw [SimpleGraph.mem_neighborFinset] at hwy0 hwx
    rw [SimpleGraph.inf_adj] at hwx
    rcases hyx with h1yx | h2yx
    · exact hG.not_adj₂ hwy0.symm h1yx hwx.2.symm
    · exact hG.not_adj₁ hwy0 h2yx hwx.1.symm
  have hy0_ge : ((G 0).minDegree : ℝ) ≤ (G 0).degree y := by
    exact_mod_cast (G 0).minDegree_le_degree y
  have hN_pos : 0 < Fintype.card V :=
    lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_of_minDegree_pos (G 1) h2_pos)
  have hgt_N := minDegree_zero_add_two_mul_frac_gt hr hN_pos h1
  rcases hyz with h1yz | h2yz
  · have hdisj_y0_z : Disjoint ((G 0).neighborFinset y) ((G 2).neighborFinset z) :=
      hG.disjoint_neighborFinset₀₂ h1yz
    have hdisj_z_X : Disjoint ((G 2).neighborFinset z) ((G 1 ⊓ G 2).neighborFinset x) := by
      rw [Finset.disjoint_left]
      intro w hwz hwx
      rw [SimpleGraph.mem_neighborFinset] at hwz hwx
      rw [SimpleGraph.inf_adj] at hwx
      have hwX : w ∈ X :=
        (SimpleGraph.mem_support (G := G 1 ⊓ G 2)).mpr
          ⟨x, (SimpleGraph.inf_adj _ _ _ _).mpr ⟨hwx.1.symm, hwx.2.symm⟩⟩
      exact (hzZ.2 w hwX).2 hwz
    have hcard_le := card_three_disjoint_le hdisj_y0_z hy0_disj_X hdisj_z_X
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
    have hcard_real :
        ((G 0).degree y : ℝ) + (G 2).degree z + (G 1 ⊓ G 2).degree x ≤ Fintype.card V := by
      exact_mod_cast hcard_le
    have hdz_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 2).degree z :=
      lt_of_lt_of_le hd2_gt (Nat.cast_le.mpr ((G 2).minDegree_le_degree z))
    linarith
  · have hdisj_y0_z : Disjoint ((G 0).neighborFinset y) ((G 1).neighborFinset z) :=
      hG.disjoint_neighborFinset₀₁ h2yz
    have hdisj_z_X : Disjoint ((G 1).neighborFinset z) ((G 1 ⊓ G 2).neighborFinset x) := by
      rw [Finset.disjoint_left]
      intro w hwz hwx
      rw [SimpleGraph.mem_neighborFinset] at hwz hwx
      rw [SimpleGraph.inf_adj] at hwx
      have hwX : w ∈ X :=
        (SimpleGraph.mem_support (G := G 1 ⊓ G 2)).mpr
          ⟨x, (SimpleGraph.inf_adj _ _ _ _).mpr ⟨hwx.1.symm, hwx.2.symm⟩⟩
      exact (hzZ.2 w hwX).1 hwz
    have hcard_le := card_three_disjoint_le hdisj_y0_z hy0_disj_X hdisj_z_X
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
    have hcard_real :
        ((G 0).degree y : ℝ) + (G 1).degree z + (G 1 ⊓ G 2).degree x ≤ Fintype.card V := by
      exact_mod_cast hcard_le
    have hdz_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 1).degree z :=
      lt_of_lt_of_le hd1_gt (Nat.cast_le.mpr ((G 1).minDegree_le_degree z))
    linarith

private lemma r_le_card_bichrom_two_three_aux {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (h12_ge : (G 2).minDegree ≤ (G 1).minDegree)
    (hne : G 1 ⊓ G 2 ≠ ⊥) :
    r ≤ #(Finset.univ.filter fun v : V ↦ 0 < (G 1 ⊓ G 2).degree v) := by
  classical
  set X : Finset V := Finset.univ.filter fun v : V ↦ 0 < (G 1 ⊓ G 2).degree v
  by_contra hlt
  push Not at hlt
  have hX_le : #X ≤ r - 1 := by omega
  obtain ⟨u₀, hu₀_pos, _⟩ := exists_minPosDegree_eq (G 1 ⊓ G 2) hne
  have hsub_X : insert u₀ ((G 1 ⊓ G 2).neighborFinset u₀) ⊆ X := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw_nb
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_pos⟩
    · rw [SimpleGraph.mem_neighborFinset] at hw_nb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((G 1 ⊓ G 2).degree_pos_iff_exists_adj w).mpr ⟨u₀, hw_nb.symm⟩⟩
  have hu₀_not_nb : u₀ ∉ (G 1 ⊓ G 2).neighborFinset u₀ :=
    (G 1 ⊓ G 2).notMem_neighborFinset_self u₀
  have hcard_ins : 1 + minPosDegree (G 1 ⊓ G 2) ≤ #X := by
    have hcard_le := Finset.card_le_card hsub_X
    rw [Finset.card_insert_of_notMem hu₀_not_nb, SimpleGraph.card_neighborFinset_eq_degree]
      at hcard_le
    have hmp := minPosDegree_le_degree_of_pos (G 1 ⊓ G 2) hu₀_pos
    omega
  have hpos_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < minPosDegree (G 1 ⊓ G 2) := by
    rcases minPosDegree_inf_gt_or_eq_bot G hG (by omega) h1 h23 (i := 1) (j := 2) (by decide)
      with hbot | hgt
    · exact False.elim (hne hbot)
    · exact hgt
  have hN_lt_prod : (Fintype.card V : ℝ) < (r : ℝ) * (r + 1) := by
    have hr0 : (0 : ℝ) < r := by positivity
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hmp_le : (minPosDegree (G 1 ⊓ G 2) : ℝ) ≤ (r : ℝ) - 2 := by
      have hmp_nat : minPosDegree (G 1 ⊓ G 2) ≤ r - 2 := by omega
      have hr2 : 2 ≤ r := by omega
      have hcast : (minPosDegree (G 1 ⊓ G 2) : ℝ) ≤ ((r - 2 : ℕ) : ℝ) := by exact_mod_cast hmp_nat
      rwa [Nat.cast_sub hr2] at hcast
    have hmul : ((r : ℝ) - 1) * Fintype.card V < ((r : ℝ) - 2) * (r * (r + 1)) := by
      have hdiv := (div_lt_iff₀ (mul_pos hr0 hr1)).mp
        (by simpa [div_mul_eq_mul_div] using lt_of_lt_of_le hpos_gt hmp_le)
      linarith
    nlinarith
  have hd1_gt : (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree := by
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h12_real : ((G 2).minDegree : ℝ) ≤ (G 1).minDegree := by exact_mod_cast h12_ge
    have hmul := (div_lt_iff₀ hr1).mp h23
    exact (div_lt_iff₀ hr1).mpr (by nlinarith)
  have hsum_ge_N : Fintype.card V ≤ (G 0).minDegree + (G 1).minDegree := by
    have hr0 : (0 : ℝ) < r := by positivity
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hdiff :
        (1 - (1 : ℝ) / r) * Fintype.card V + (Fintype.card V : ℝ) / (r + 1) =
          (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (r * (r + 1)) := by
      field_simp
      ring
    have hdiv_lt_one : (Fintype.card V : ℝ) / ((r : ℝ) * (r + 1)) < 1 :=
      (div_lt_one (mul_pos hr0 hr1)).mpr hN_lt_prod
    have hgt_sub1 :
        (Fintype.card V : ℝ) - 1 < ((G 0).minDegree + (G 1).minDegree : ℕ) := by
      push_cast
      linarith
    have hlt_succ : Fintype.card V < (G 0).minDegree + (G 1).minDegree + 1 := by
      have hcast : (Fintype.card V : ℝ) < ((G 0).minDegree + (G 1).minDegree + 1 : ℕ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    omega
  have hG2_le_G1 : G 2 ≤ G 1 := by
    intro x x' hxx'
    have hdisj : Disjoint ((G 0).neighborFinset x) ((G 1).neighborFinset x') :=
      hG.disjoint_neighborFinset₀₁ hxx'
    by_contra hnot1
    have hsub_erase :
        (G 0).neighborFinset x ∪ (G 1).neighborFinset x' ⊆ Finset.univ.erase x := by
      intro w hw
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ w⟩
      rcases Finset.mem_union.mp hw with hw0 | hw1
      · intro hwx
        subst hwx
        exact (G 0).notMem_neighborFinset_self w hw0
      · intro hwx
        subst hwx
        rw [SimpleGraph.mem_neighborFinset] at hw1
        exact hnot1 hw1.symm
    have hcard_u := Finset.card_le_card hsub_erase
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard_u
    have hd0 := (G 0).minDegree_le_degree x
    have hd1 := (G 1).minDegree_le_degree x'
    have hN_ge2 : 2 ≤ Fintype.card V := two_le_card_of_minDegree_pos (G 1) h2_pos
    omega
  have hX_eq_univ : X = Finset.univ := by
    ext v
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hv3_pos : 0 < (G 2).degree v := lt_of_lt_of_le h3_pos ((G 2).minDegree_le_degree v)
    obtain ⟨w, hvw⟩ := ((G 2).degree_pos_iff_exists_adj v).mp hv3_pos
    exact ((G 1 ⊓ G 2).degree_pos_iff_exists_adj v).mpr
      ⟨w, (SimpleGraph.inf_adj _ _ _ _).mpr ⟨hG2_le_G1 hvw, hvw⟩⟩
  have hN_le : Fintype.card V ≤ r - 1 := by
    simpa [hX_eq_univ] using hX_le
  have hN_ge2 : 2 ≤ Fintype.card V := two_le_card_of_minDegree_pos (G 1) h2_pos
  have hd0_le : (G 0).minDegree ≤ Fintype.card V - 1 := minDegree_le_card_sub_one (G 0)
  have hN_div_lt : (Fintype.card V : ℝ) / r < 1 := by
    have hr0 : (0 : ℝ) < r := by positivity
    rw [div_lt_one hr0]
    have hN_lt_r : Fintype.card V < r := by omega
    exact_mod_cast hN_lt_r
  have hd0_real : ((G 0).minDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have h1N : 1 ≤ Fintype.card V := by omega
    have hcast : ((G 0).minDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast hd0_le
    rwa [Nat.cast_sub h1N, Nat.cast_one] at hcast
  have h1_expand :
      (1 - (1 : ℝ) / r) * Fintype.card V = (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / r := by
    ring
  linarith

/-- If `G 1 ⊓ G 2 ≠ ⊥` in a Gallai counterexample with `3 ≤ r`, then the support of `G 1 ⊓ G 2`
has at least `r` vertices. -/
theorem r_le_card_bichrom_two_three_of_ne_bot {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (hne : G 1 ⊓ G 2 ≠ ⊥) :
    r ≤ #(Finset.univ.filter fun v : V ↦ 0 < (G 1 ⊓ G 2).degree v) := by
  classical
  by_cases h12_ge : (G 2).minDegree ≤ (G 1).minDegree
  · exact r_le_card_bichrom_two_three_aux G hG hr h1 h2_pos h3_pos h23 h12_ge hne
  · push Not at h12_ge
    have hswap_inf : G.swap23 1 ⊓ G.swap23 2 = G 1 ⊓ G 2 := by
      simp [inf_comm]
    have hswap_ne : G.swap23 1 ⊓ G.swap23 2 ≠ ⊥ := hswap_inf ▸ hne
    have hswap_res := r_le_card_bichrom_two_three_aux G.swap23 hG.swap23 hr
      (by simpa using h1) (by simpa using h3_pos) (by simpa using h2_pos)
      (by
        simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]
        linarith)
      (by simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]; omega)
      hswap_ne
    have hfilt_eq :
        (Finset.univ.filter fun v : V ↦ 0 < (G.swap23 1 ⊓ G.swap23 2).degree v) =
          Finset.univ.filter fun v : V ↦ 0 < (G 1 ⊓ G 2).degree v := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : (G.swap23 1 ⊓ G.swap23 2).neighborFinset v = (G 1 ⊓ G 2).neighborFinset v := by
        ext w
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hnb]
    rwa [hfilt_eq] at hswap_res

/-- If `G 1 ⊓ G 2 ≠ ⊥` in a Gallai counterexample with `3 ≤ r`, then the induced subgraph of `G 0`
on the support `X = (G 1 ⊓ G 2).support` is `K_r`-free. -/
theorem cliqueFree_induce_bichrom_two_three {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    ((G 0).induce (G 1 ⊓ G 2).support).CliqueFree r := by
  classical
  intro s hs
  let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_clique : (G 0).IsNClique r S :=
    ((G 0).isNClique_induce_iff (G 1 ⊓ G 2).support s r).mp hs
  have hS_card : #S = r := hS_clique.card_eq
  have hS_sub : ∀ x ∈ S, x ∈ (G 1 ⊓ G 2).support := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.2
  have hN_ge2 : 2 ≤ Fintype.card V := two_le_card_of_minDegree_pos (G 1) h2_pos
  have hN_pos : 0 < Fintype.card V := by omega
  have hu_ex : ∃ u ∈ Sᶜ, ∀ x ∈ S, (G 0).Adj x u := by
    by_contra hno
    push Not at hno
    have hle_compl : ∀ y ∈ Sᶜ, #(S.filter fun x ↦ (G 0).Adj x y) ≤ r - 1 := by
      intro y hy
      obtain ⟨x₀, hx₀S, hnot_adj⟩ := hno y hy
      have hsub : S.filter (fun x ↦ (G 0).Adj x y) ⊆ S.erase x₀ := by
        intro x hx
        obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨fun hxx₀ ↦ hnot_adj (hxx₀ ▸ hxy), hxS⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx₀S, hS_card] at hcard
      exact hcard
    have hsum_out :
        ∑ x ∈ S, #((G 0).neighborFinset x ∩ Sᶜ) ≤ (r - 1) * (Fintype.card V - r) := by
      have hrew :
          ∑ x ∈ S, #((G 0).neighborFinset x ∩ Sᶜ) =
            ∑ y ∈ Sᶜ, #(S.filter fun x ↦ (G 0).Adj x y) := by
        calc ∑ x ∈ S, #((G 0).neighborFinset x ∩ Sᶜ)
            = ∑ x ∈ S, ∑ y ∈ Sᶜ, if (G 0).Adj x y then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.card_eq_sum_ones]
              have hf : (G 0).neighborFinset x ∩ Sᶜ = Sᶜ.filter (fun y ↦ (G 0).Adj x y) := by
                ext y
                simp [SimpleGraph.mem_neighborFinset, and_comm]
              rw [hf, Finset.sum_filter]
          _ = ∑ y ∈ Sᶜ, ∑ x ∈ S, if (G 0).Adj x y then 1 else 0 := Finset.sum_comm
          _ = ∑ y ∈ Sᶜ, #(S.filter fun x ↦ (G 0).Adj x y) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hrew]
      have hcard_compl : #Sᶜ = Fintype.card V - r := by
        rw [Finset.card_compl, hS_card]
      calc ∑ y ∈ Sᶜ, #(S.filter fun x ↦ (G 0).Adj x y)
          ≤ ∑ _y ∈ Sᶜ, (r - 1) := Finset.sum_le_sum hle_compl
        _ = #Sᶜ * (r - 1) := by simp
        _ = (r - 1) * (Fintype.card V - r) := by rw [hcard_compl, mul_comm]
    have hdeg_split : ∀ x ∈ S, (G 0).degree x ≤ (r - 1) + #((G 0).neighborFinset x ∩ Sᶜ) := by
      intro x hxS
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hunion :
          (G 0).neighborFinset x =
            ((G 0).neighborFinset x ∩ S) ∪ ((G 0).neighborFinset x ∩ Sᶜ) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      have hsub_S : (G 0).neighborFinset x ∩ S ⊆ S.erase x := by
        intro w hw
        obtain ⟨hw_nb, hwS⟩ := Finset.mem_inter.mp hw
        exact Finset.mem_erase.mpr
          ⟨fun hwx ↦ (G 0).notMem_neighborFinset_self x (hwx ▸ hw_nb), hwS⟩
      have hcard_S : #((G 0).neighborFinset x ∩ S) ≤ r - 1 := by
        have hc := Finset.card_le_card hsub_S
        rwa [Finset.card_erase_of_mem hxS, hS_card] at hc
      calc #((G 0).neighborFinset x)
          ≤ #((G 0).neighborFinset x ∩ S) + #((G 0).neighborFinset x ∩ Sᶜ) := by
            conv_lhs => rw [hunion]
            exact Finset.card_union_le _ _
        _ ≤ (r - 1) + #((G 0).neighborFinset x ∩ Sᶜ) := Nat.add_le_add_right hcard_S _
    have hsum_deg :
        r * (G 0).minDegree ≤ r * (r - 1) + (r - 1) * (Fintype.card V - r) := by
      calc r * (G 0).minDegree
          = ∑ _x ∈ S, (G 0).minDegree := by simp [hS_card]
        _ ≤ ∑ x ∈ S, (G 0).degree x := Finset.sum_le_sum fun x _ ↦ (G 0).minDegree_le_degree x
        _ ≤ ∑ x ∈ S, ((r - 1) + #((G 0).neighborFinset x ∩ Sᶜ)) := Finset.sum_le_sum hdeg_split
        _ = r * (r - 1) + ∑ x ∈ S, #((G 0).neighborFinset x ∩ Sᶜ) := by
              rw [Finset.sum_add_distrib]
              simp [hS_card]
        _ ≤ r * (r - 1) + (r - 1) * (Fintype.card V - r) := Nat.add_le_add_left hsum_out _
    have hr_le_N : r ≤ Fintype.card V := by
      have := Finset.card_le_univ S
      rwa [hS_card] at this
    have hrhs_eq : r * (r - 1) + (r - 1) * (Fintype.card V - r) = (r - 1) * Fintype.card V := by
      calc r * (r - 1) + (r - 1) * (Fintype.card V - r)
          = (r - 1) * r + (r - 1) * (Fintype.card V - r) := by rw [mul_comm r (r - 1)]
        _ = (r - 1) * (r + (Fintype.card V - r)) := (Nat.mul_add _ _ _).symm
        _ = (r - 1) * Fintype.card V := by rw [Nat.add_sub_of_le hr_le_N]
    rw [hrhs_eq] at hsum_deg
    have hr0 : (0 : ℝ) < r := by positivity
    have h1_mul : ((r : ℝ) - 1) * Fintype.card V < (r : ℝ) * (G 0).minDegree := by
      have hlt_div : (((r : ℝ) - 1) * Fintype.card V) / r < (G 0).minDegree := by
        have heq : (((r : ℝ) - 1) * Fintype.card V) / r =
            (1 - (1 : ℝ) / r) * Fintype.card V := by
          field_simp
        linarith
      have hmul := (div_lt_iff₀ hr0).mp hlt_div
      linarith
    have hle_real : (r : ℝ) * (G 0).minDegree ≤ ((r : ℝ) - 1) * Fintype.card V := by
      have hr1_le : 1 ≤ r := by omega
      have hcast : ((r * (G 0).minDegree : ℕ) : ℝ) ≤ (((r - 1) * Fintype.card V : ℕ) : ℝ) := by
        exact_mod_cast hsum_deg
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr1_le, Nat.cast_one] at hcast
      exact hcast
    linarith
  rcases hu_ex with ⟨u₀, huS_compl, hu_adj⟩
  have hu_notMem : u₀ ∉ S := Finset.mem_compl.mp huS_compl
  set K : Finset V := insert u₀ S
  have hK_card : #K = r + 1 := by
    rw [Finset.card_insert_of_notMem hu_notMem, hS_card]
  have hK_clique : (G 0).IsClique (K : Set V) := by
    rw [Finset.coe_insert]
    exact hS_clique.isClique.insert fun b hb _ ↦ (hu_adj b hb).symm
  have hv_ex : ∃ v : V,
      3 ≤ #(K.filter fun w ↦ (G 1).Adj v w) + #(K.filter fun w ↦ (G 2).Adj v w) := by
    by_contra hle2
    push Not at hle2
    have hsum_le :
        ∑ w ∈ K, ((G 1).degree w + (G 2).degree w) ≤ 2 * Fintype.card V := by
      have h1_sum : ∑ w ∈ K, (G 1).degree w = ∑ v : V, #(K.filter fun w ↦ (G 1).Adj v w) := by
        rw [← sum_card_inter_eq_sum_degree (G 1) K]
        refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
        ext w
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      have h2_sum : ∑ w ∈ K, (G 2).degree w = ∑ v : V, #(K.filter fun w ↦ (G 2).Adj v w) := by
        rw [← sum_card_inter_eq_sum_degree (G 2) K]
        refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
        ext w
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      calc ∑ w ∈ K, ((G 1).degree w + (G 2).degree w)
          = ∑ w ∈ K, (G 1).degree w + ∑ w ∈ K, (G 2).degree w := Finset.sum_add_distrib
        _ = ∑ v : V, (#(K.filter fun w ↦ (G 1).Adj v w) +
              #(K.filter fun w ↦ (G 2).Adj v w)) := by
              rw [h1_sum, h2_sum, ← Finset.sum_add_distrib]
        _ ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ by have := hle2 v; omega
        _ = 2 * Fintype.card V := by simp [mul_comm]
    have hsum_ge :
        (r + 1) * ((G 1).minDegree + (G 2).minDegree) ≤
          ∑ w ∈ K, ((G 1).degree w + (G 2).degree w) := by
      calc (r + 1) * ((G 1).minDegree + (G 2).minDegree)
          = ∑ _w ∈ K, ((G 1).minDegree + (G 2).minDegree) := by simp [hK_card]
        _ ≤ ∑ w ∈ K, ((G 1).degree w + (G 2).degree w) :=
            Finset.sum_le_sum fun w _ ↦
              Nat.add_le_add ((G 1).minDegree_le_degree w) ((G 2).minDegree_le_degree w)
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h23_mul :
        2 * (Fintype.card V : ℝ) < ((r : ℝ) + 1) * ((G 1).minDegree + (G 2).minDegree) := by
      have := (div_lt_iff₀ hr1).mp h23
      linarith
    have hle_real :
        ((r : ℝ) + 1) * ((G 1).minDegree + (G 2).minDegree) ≤ 2 * (Fintype.card V : ℝ) := by
      have hnat := le_trans hsum_ge hsum_le
      exact_mod_cast hnat
    linarith
  rcases hv_ex with ⟨v, hv3⟩
  set F₁ : Finset V := K.filter fun w ↦ (G 1).Adj v w
  set F₂ : Finset V := K.filter fun w ↦ (G 2).Adj v w
  have hv3' : 3 ≤ #F₁ + #F₂ := hv3
  have hmono_color : 3 ≤ #F₁ ∨ 3 ≤ #F₂ := by
    by_cases hF1_empty : F₁ = ∅
    · right
      have h0 : #F₁ = 0 := Finset.card_eq_zero.mpr hF1_empty
      omega
    · by_cases hF2_empty : F₂ = ∅
      · left
        have h0 : #F₂ = 0 := Finset.card_eq_zero.mpr hF2_empty
        omega
      · obtain ⟨w₁, hw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hF1_empty
        obtain ⟨w₂, hw₂⟩ := Finset.nonempty_iff_ne_empty.mpr hF2_empty
        have hall_eq : ∀ a ∈ F₁, ∀ b ∈ F₂, a = b := by
          intro a ha b hb
          by_contra hab
          obtain ⟨haK, ha1⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbK, hb2⟩ := Finset.mem_filter.mp hb
          have hab0 : (G 0).Adj a b := hK_clique haK hbK hab
          exact hG.not_adj₀ ha1.symm hb2.symm hab0.symm
        have hF1_sub : F₁ ⊆ {w₂} := fun a ha ↦ Finset.mem_singleton.mpr (hall_eq a ha w₂ hw₂)
        have hF2_sub : F₂ ⊆ {w₁} := fun b hb ↦ Finset.mem_singleton.mpr (hall_eq w₁ hw₁ b hb).symm
        have hc1 : #F₁ ≤ 1 := le_trans (Finset.card_le_card hF1_sub) (by simp)
        have hc2 : #F₂ ≤ 1 := le_trans (Finset.card_le_card hF2_sub) (by simp)
        omega
  obtain ⟨c, hc_mem, x₁, x₂, hx₁S, hx₂S, hx₁₂, hvx₁, hvx₂⟩ :
      ∃ c : Fin 3, (c = 1 ∨ c = 2) ∧ ∃ x₁ x₂ : V, x₁ ∈ S ∧ x₂ ∈ S ∧ x₁ ≠ x₂ ∧
        (G c).Adj v x₁ ∧ (G c).Adj v x₂ := by
    rcases hmono_color with hF1 | hF2
    · have hS_card2 : 2 ≤ #(S.filter fun w ↦ (G 1).Adj v w) := by
        have hsub : F₁ ⊆ insert u₀ (S.filter fun w ↦ (G 1).Adj v w) := by
          intro w hw
          obtain ⟨hwK, hw1⟩ := Finset.mem_filter.mp hw
          rcases Finset.mem_insert.mp hwK with hwu | hwS
          · exact Finset.mem_insert.mpr (Or.inl hwu)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hwS, hw1⟩))
        have hc := le_trans hF1 (le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _))
        omega
      obtain ⟨t, ht_sub, ht_card⟩ :=
        Finset.exists_subset_card_eq (s := S.filter fun w ↦ (G 1).Adj v w) hS_card2
      obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := Finset.card_eq_two.mp ht_card
      obtain ⟨hx₁S, hvx₁⟩ := Finset.mem_filter.mp (ht_sub (Finset.mem_insert_self x₁ {x₂}))
      obtain ⟨hx₂S, hvx₂⟩ := Finset.mem_filter.mp
        (ht_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)))
      exact ⟨1, Or.inl rfl, x₁, x₂, hx₁S, hx₂S, hx₁₂, hvx₁, hvx₂⟩
    · have hS_card2 : 2 ≤ #(S.filter fun w ↦ (G 2).Adj v w) := by
        have hsub : F₂ ⊆ insert u₀ (S.filter fun w ↦ (G 2).Adj v w) := by
          intro w hw
          obtain ⟨hwK, hw2⟩ := Finset.mem_filter.mp hw
          rcases Finset.mem_insert.mp hwK with hwu | hwS
          · exact Finset.mem_insert.mpr (Or.inl hwu)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hwS, hw2⟩))
        have hc := le_trans hF2 (le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _))
        omega
      obtain ⟨t, ht_sub, ht_card⟩ :=
        Finset.exists_subset_card_eq (s := S.filter fun w ↦ (G 2).Adj v w) hS_card2
      obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := Finset.card_eq_two.mp ht_card
      obtain ⟨hx₁S, hvx₁⟩ := Finset.mem_filter.mp (ht_sub (Finset.mem_insert_self x₁ {x₂}))
      obtain ⟨hx₂S, hvx₂⟩ := Finset.mem_filter.mp
        (ht_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)))
      exact ⟨2, Or.inr rfl, x₁, x₂, hx₁S, hx₂S, hx₁₂, hvx₁, hvx₂⟩
  have hx₁₂_adj0 : (G 0).Adj x₁ x₂ := hS_clique.isClique hx₁S hx₂S hx₁₂
  have hdisj12 : Disjoint ((G 1 ⊓ G 2).neighborFinset x₁) ((G 1 ⊓ G 2).neighborFinset x₂) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.inf_adj] at hw1 hw2
    exact hG.not_adj₀ hw1.1 hw2.2 hx₁₂_adj0.symm
  have hdisj1v : Disjoint ((G 1 ⊓ G 2).neighborFinset x₁) ((G 0).neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hwv
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.inf_adj] at hw1
    rw [SimpleGraph.mem_neighborFinset] at hwv
    rcases hc_mem with rfl | rfl
    · exact hG.not_adj₂ hwv.symm hvx₁ hw1.2.symm
    · exact hG.not_adj₁ hwv hvx₁ hw1.1.symm
  have hdisj2v : Disjoint ((G 1 ⊓ G 2).neighborFinset x₂) ((G 0).neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw2 hwv
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.inf_adj] at hw2
    rw [SimpleGraph.mem_neighborFinset] at hwv
    rcases hc_mem with rfl | rfl
    · exact hG.not_adj₂ hwv.symm hvx₂ hw2.2.symm
    · exact hG.not_adj₁ hwv hvx₂ hw2.1.symm
  have hcard_three := card_three_disjoint_le hdisj12 hdisj1v hdisj2v
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcard_three
  obtain ⟨w₁, hx₁w₁⟩ := (SimpleGraph.mem_support (G := G 1 ⊓ G 2)).mp (hS_sub x₁ hx₁S)
  obtain ⟨w₂, hx₂w₂⟩ := (SimpleGraph.mem_support (G := G 1 ⊓ G 2)).mp (hS_sub x₂ hx₂S)
  have hx₁_pos : 0 < (G 1 ⊓ G 2).degree x₁ :=
    ((G 1 ⊓ G 2).degree_pos_iff_exists_adj x₁).mpr ⟨w₁, hx₁w₁⟩
  have hx₂_pos : 0 < (G 1 ⊓ G 2).degree x₂ :=
    ((G 1 ⊓ G 2).degree_pos_iff_exists_adj x₂).mpr ⟨w₂, hx₂w₂⟩
  have hne_bot : G 1 ⊓ G 2 ≠ ⊥ := by
    intro hbot
    rw [hbot] at hx₁w₁
    exact hx₁w₁
  have hpos_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < minPosDegree (G 1 ⊓ G 2) := by
    rcases minPosDegree_inf_gt_or_eq_bot G hG (by omega) h1 h23 (i := 1) (j := 2) (by decide)
      with hbot | hgt
    · exact False.elim (hne_bot hbot)
    · exact hgt
  have hd_x₁ : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 1 ⊓ G 2).degree x₁ :=
    lt_of_lt_of_le hpos_gt (Nat.cast_le.mpr (minPosDegree_le_degree_of_pos (G 1 ⊓ G 2) hx₁_pos))
  have hd_x₂ : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 1 ⊓ G 2).degree x₂ :=
    lt_of_lt_of_le hpos_gt (Nat.cast_le.mpr (minPosDegree_le_degree_of_pos (G 1 ⊓ G 2) hx₂_pos))
  have hd_v : ((G 0).minDegree : ℝ) ≤ (G 0).degree v := by
    exact_mod_cast (G 0).minDegree_le_degree v
  have hcard_real :
      ((G 1 ⊓ G 2).degree x₁ : ℝ) + (G 1 ⊓ G 2).degree x₂ + (G 0).degree v ≤ Fintype.card V := by
    exact_mod_cast hcard_three
  have hgt_N := minDegree_zero_add_two_mul_frac_gt hr hN_pos h1
  linarith

/-- In any minimal counterexample to `ForcingMinDegreeBound r` with `3 ≤ r`, there are no
bi-chromatic edges in colours `2` and `3`: `G 1 ⊓ G 2 = ⊥`. -/
theorem inf_one_two_eq_bot_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    G 1 ⊓ G 2 = ⊥ := by
  classical
  by_contra hne
  let X : Finset V := Finset.univ.filter fun v : V ↦ 0 < (G 1 ⊓ G 2).degree v
  have hX_coe : (X : Set V) = (G 1 ⊓ G 2).support := by
    ext v
    simp only [X, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_support, (G 1 ⊓ G 2).degree_pos_iff_exists_adj]
  have hr_le_X : r ≤ #X :=
    r_le_card_bichrom_two_three_of_ne_bot G hG hr h1 h2_pos h3_pos h23 hne
  have hZ_empty :=
    zero_region_empty_of_inf_one_two_ne_bot G hG hr hIH h1 h2_pos h3_pos h23 hne
  have hcf : ((G 0).induce (X : Set V)).CliqueFree r := by
    rw [hX_coe]
    exact cliqueFree_induce_bichrom_two_three G hG hr h1 h2_pos h23
  have hpos_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < minPosDegree (G 1 ⊓ G 2) := by
    rcases minPosDegree_inf_gt_or_eq_bot G hG (by omega) h1 h23 (i := 1) (j := 2) (by decide)
      with hbot | hgt
    · exact False.elim (hne hbot)
    · exact hgt
  have hy_bound :
      ∀ y ∈ Xᶜ,
        (#((G 0).neighborFinset y ∩ X) : ℝ) <
          (#X : ℝ) - ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V := by
    intro y hy_compl
    have hy_notX : y ∉ (G 1 ⊓ G 2).support := by
      rw [← hX_coe]
      exact Finset.mem_compl.mp hy_compl
    have hy_notZ :
        y ∉ {z : V | z ∉ (G 1 ⊓ G 2).support ∧
          ∀ x ∈ (G 1 ⊓ G 2).support, ¬ (G 1).Adj z x ∧ ¬ (G 2).Adj z x} := by
      rw [hZ_empty]
      exact Set.notMem_empty y
    have hy_ex : ∃ x ∈ (G 1 ⊓ G 2).support, (G 1).Adj y x ∨ (G 2).Adj y x := by
      by_contra hno
      push Not at hno
      exact hy_notZ ⟨hy_notX, hno⟩
    obtain ⟨x, hx_supp, hyx⟩ := hy_ex
    have hx_pos : 0 < (G 1 ⊓ G 2).degree x := by
      obtain ⟨w, hxw⟩ := (SimpleGraph.mem_support (G := G 1 ⊓ G 2)).mp hx_supp
      exact ((G 1 ⊓ G 2).degree_pos_iff_exists_adj x).mpr ⟨w, hxw⟩
    have hsub_X : (G 1 ⊓ G 2).neighborFinset x ⊆ X := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        ((G 1 ⊓ G 2).degree_pos_iff_exists_adj w).mpr ⟨x, hw.symm⟩⟩
    have hdisj : Disjoint ((G 0).neighborFinset y ∩ X) ((G 1 ⊓ G 2).neighborFinset x) := by
      rw [Finset.disjoint_left]
      intro w hwy hwx
      have hwy0 : (G 0).Adj y w :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hwy).1
      obtain ⟨hwx1, hwx2⟩ := (SimpleGraph.inf_adj _ _ _ _).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hwx)
      rcases hyx with h1yx | h2yx
      · exact hG.not_adj₂ hwy0.symm h1yx hwx2.symm
      · exact hG.not_adj₁ hwy0 h2yx hwx1.symm
    have hcard_le : #((G 0).neighborFinset y ∩ X) + (G 1 ⊓ G 2).degree x ≤ #X := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hsub_X)
    have hx_deg_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 1 ⊓ G 2).degree x :=
      lt_of_lt_of_le hpos_gt (Nat.cast_le.mpr (minPosDegree_le_degree_of_pos (G 1 ⊓ G 2) hx_pos))
    have hcast : (#((G 0).neighborFinset y ∩ X) : ℝ) + (G 1 ⊓ G 2).degree x ≤ #X := by
      exact_mod_cast hcard_le
    linarith
  have hbet_le :
      (#((G 0).between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset : ℝ) ≤
        ((Fintype.card V : ℝ) - #X) *
          ((#X : ℝ) - ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V) := by
    have hcard_bet :
        #((G 0).between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset =
          ∑ y ∈ Xᶜ, #((G 0).neighborFinset y ∩ X) := by
      have hdisj : Disjoint Xᶜ X := disjoint_compl_left
      rw [← card_between_eq_sum_card_inter (G 0) hdisj]
      refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
      · rw [SimpleGraph.mem_edgeFinset] at he ⊢
        rwa [SimpleGraph.between_comm] at he
      · refine ⟨e, ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        rwa [SimpleGraph.between_comm]
    rw [hcard_bet, Nat.cast_sum]
    have hcard_compl : (#(Xᶜ : Finset V) : ℝ) = (Fintype.card V : ℝ) - #X := by
      have hle : #X ≤ Fintype.card V := Finset.card_le_univ X
      rw [Finset.card_compl, Nat.cast_sub hle]
    calc (∑ y ∈ Xᶜ, (#((G 0).neighborFinset y ∩ X) : ℝ))
        ≤ ∑ _y ∈ Xᶜ, ((#X : ℝ) - ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V) :=
          Finset.sum_le_sum fun y hy ↦ le_of_lt (hy_bound y hy)
      _ = (#(Xᶜ : Finset V) : ℝ) *
            ((#X : ℝ) - ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card V : ℝ) - #X) *
            ((#X : ℝ) - ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V) := by rw [hcard_compl]
  have hturan :
      2 * (#((G 0).induce (X : Set V)).edgeFinset : ℝ) ≤
        ((r : ℝ) - 2) / ((r : ℝ) - 1) * (#X : ℝ) ^ 2 := by
    have hr_eq : (r - 1) + 1 = r := by omega
    have hcf' : ((G 0).induce (X : Set V)).CliqueFree ((r - 1) + 1) := hr_eq.symm ▸ hcf
    have hle_turan :
        #((G 0).induce (X : Set V)).edgeFinset ≤
          SimpleGraph.turanNumber (Fintype.card (X : Set V)) (r - 1) :=
      hcf'.card_edgeFinset_le
    have hcard_coe : Fintype.card (X : Set V) = #X := Fintype.card_coe X
    rw [hcard_coe] at hle_turan
    have hmul_turan := SimpleGraph.mul_turanNumber_le (n := #X) (r := r - 1)
    have hnat_ineq :
        2 * (r - 1) * #((G 0).induce (X : Set V)).edgeFinset ≤ (r - 2) * #X ^ 2 := by
      have h1_le := Nat.mul_le_mul_left (2 * (r - 1)) hle_turan
      have hsub2 : r - 1 - 1 = r - 2 := by omega
      rw [hsub2] at hmul_turan
      exact le_trans h1_le hmul_turan
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hcast :
        2 * ((r : ℝ) - 1) * (#((G 0).induce (X : Set V)).edgeFinset : ℝ) ≤
          ((r : ℝ) - 2) * (#X : ℝ) ^ 2 := by
      have hr1_ge : 1 ≤ r := by omega
      have hr2_ge : 2 ≤ r := by omega
      have hc : ((2 * (r - 1) * #((G 0).induce (X : Set V)).edgeFinset : ℕ) : ℝ) ≤
          (((r - 2) * #X ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
      push_cast [Nat.cast_sub hr1_ge, Nat.cast_sub hr2_ge] at hc
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hr1_pos]
    linarith
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr (by omega)
  have hsum_deg_gt :
      (1 - (1 : ℝ) / r) * Fintype.card V * #X <
        2 * (#((G 0).induce (X : Set V)).edgeFinset : ℝ) +
          (#((G 0).between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset : ℝ) := by
    have hident := sum_degree_eq_twice_induce_add_between (G 0) X
    have hsum_ge : #X * (G 0).minDegree ≤ ∑ x ∈ X, (G 0).degree x := by
      calc #X * (G 0).minDegree
          = ∑ _x ∈ X, (G 0).minDegree := by simp
        _ ≤ ∑ x ∈ X, (G 0).degree x := Finset.sum_le_sum fun x _ ↦ (G 0).minDegree_le_degree x
    have hnat_le := hident ▸ hsum_ge
    have hcast_le :
        (#X : ℝ) * (G 0).minDegree ≤
          2 * (#((G 0).induce (X : Set V)).edgeFinset : ℝ) +
            (#((G 0).between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset : ℝ) := by
      exact_mod_cast hnat_le
    have hmul_lt : (1 - (1 : ℝ) / r) * Fintype.card V * #X < (#X : ℝ) * (G 0).minDegree := by
      have := mul_lt_mul_of_pos_right h1 hX_pos
      linarith
    linarith
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hrp1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr
      (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_of_minDegree_pos (G 1) h2_pos))
  set N : ℝ := (Fintype.card V : ℝ)
  set x : ℝ := (#X : ℝ)
  have hge :
      0 < ((r : ℝ) - 2) / ((r : ℝ) - 1) * x ^ 2 +
          (N - x) * (x - ((r : ℝ) - 1) / (r * (r + 1)) * N) -
          (1 - (1 : ℝ) / r) * N * x := by
    linarith
  have hident :
      ((r : ℝ) - 2) / ((r : ℝ) - 1) * x ^ 2 +
        (N - x) * (x - ((r : ℝ) - 1) / (r * (r + 1)) * N) -
        (1 - (1 : ℝ) / r) * N * x =
      - ((x - ((r : ℝ) - 1) / ((r : ℝ) + 1) * N) ^ 2 +
          ((r : ℝ) - 1) ^ 2 / (r * ((r : ℝ) + 1) ^ 2) * N ^ 2) / ((r : ℝ) - 1) := by
    have hr1_ne : (r : ℝ) - 1 ≠ 0 := ne_of_gt hr1_pos
    field_simp
    ring
  rw [hident] at hge
  have hnum_pos :
      0 < (x - ((r : ℝ) - 1) / ((r : ℝ) + 1) * N) ^ 2 +
          ((r : ℝ) - 1) ^ 2 / (r * ((r : ℝ) + 1) ^ 2) * N ^ 2 := by
    have hterm2 : 0 < ((r : ℝ) - 1) ^ 2 / (r * ((r : ℝ) + 1) ^ 2) * N ^ 2 := by positivity
    have hterm1 : 0 ≤ (x - ((r : ℝ) - 1) / ((r : ℝ) + 1) * N) ^ 2 := sq_nonneg _
    linarith
  have hneg :
      - ((x - ((r : ℝ) - 1) / ((r : ℝ) + 1) * N) ^ 2 +
          ((r : ℝ) - 1) ^ 2 / (r * ((r : ℝ) + 1) ^ 2) * N ^ 2) / ((r : ℝ) - 1) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos hnum_pos hr1_pos)
  linarith

/-- In any minimal counterexample to `ForcingMinDegreeBound r` with `3 ≤ r`, there are no rainbow
edges in `G`. -/
theorem not_isRainbowEdge_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    (u v : V) :
    ¬ G.IsRainbowEdge u v := by
  rw [ColouringTemplate.isRainbowEdge_iff]
  rintro ⟨_, h1uv, h2uv⟩
  have hbot := inf_one_two_eq_bot_of_counterexample G hG hr hIH h1 h2_pos h3_pos h23
  have hadj : (G 1 ⊓ G 2).Adj u v := (SimpleGraph.inf_adj _ _ _ _).mpr ⟨h1uv, h2uv⟩
  rw [hbot] at hadj
  exact hadj

end NoTwoThreeEdges

/-! ### 2. All-or-Nothing Bi-Chromatic Degree Spread in Colours `12` and `13` -/

section BichromaticSpread

/-- In a Gallai counterexample with `3 ≤ r`, if `X = (G 0 ⊓ G 1).support` and `Y = Xᶜ`, there are
no edges of colour `3` (`G 2`) crossing between `X` and `Y`. -/
theorem no_comp_edges_between_bichrom_and_compl {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {x y : V} (hx : x ∈ (G 0 ⊓ G 1).support) (hy : y ∉ (G 0 ⊓ G 1).support) :
    ¬ (G 2).Adj x y := by
  classical
  intro hxy2
  obtain ⟨w, hxw⟩ := (SimpleGraph.mem_support (G := G 0 ⊓ G 1)).mp hx
  have hx_pos : 0 < (G 0 ⊓ G 1).degree x :=
    ((G 0 ⊓ G 1).degree_pos_iff_exists_adj x).mpr ⟨w, hxw⟩
  have hne_bot : G 0 ⊓ G 1 ≠ ⊥ := by
    intro hbot
    rw [hbot] at hxw
    exact hxw
  have hpos_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < minPosDegree (G 0 ⊓ G 1) := by
    rcases minPosDegree_inf_gt_or_eq_bot G hG (by omega) h1 h23 (i := 0) (j := 1) (by decide)
      with hbot | hgt
    · exact False.elim (hne_bot hbot)
    · exact hgt
  have hdisj_y01 : Disjoint ((G 0).neighborFinset y) ((G 1).neighborFinset y) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rw [SimpleGraph.mem_neighborFinset] at hz0 hz1
    exact hy ((SimpleGraph.mem_support (G := G 0 ⊓ G 1)).mpr
      ⟨z, (SimpleGraph.inf_adj _ _ _ _).mpr ⟨hz0, hz1⟩⟩)
  have hdisj_y0_x : Disjoint ((G 0).neighborFinset y) ((G 0 ⊓ G 1).neighborFinset x) := by
    rw [Finset.disjoint_left]
    intro z hz0 hzx
    rw [SimpleGraph.mem_neighborFinset] at hz0
    obtain ⟨_, hzx1⟩ := (SimpleGraph.inf_adj _ _ _ _).mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hzx)
    exact hG.not_adj₂ hz0 hzx1.symm hxy2.symm
  have hdisj_y1_x : Disjoint ((G 1).neighborFinset y) ((G 0 ⊓ G 1).neighborFinset x) := by
    rw [Finset.disjoint_left]
    intro z hz1 hzx
    rw [SimpleGraph.mem_neighborFinset] at hz1
    obtain ⟨hzx0, _⟩ := (SimpleGraph.inf_adj _ _ _ _).mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hzx)
    exact hG.not_adj₂ hzx0 hz1.symm hxy2
  have hABC : Disjoint ((G 0).neighborFinset y ∪ (G 1).neighborFinset y)
      ((G 0 ⊓ G 1).neighborFinset x) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_y0_x, hdisj_y1_x⟩
  have hcard_le :
      (G 0).degree y + (G 1).degree y + (G 0 ⊓ G 1).degree x ≤ Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 0).neighborFinset y ∪ (G 1).neighborFinset y) ∪ (G 0 ⊓ G 1).neighborFinset x)
    rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj_y01,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
  obtain ⟨hd1_gt, _⟩ :=
    minDegree_gt_of_counterexample G hG (by omega) h1 h2_pos h3_pos h23
  have hdx_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 0 ⊓ G 1).degree x :=
    lt_of_lt_of_le hpos_gt (Nat.cast_le.mpr (minPosDegree_le_degree_of_pos (G 0 ⊓ G 1) hx_pos))
  have hdy0 : ((G 0).minDegree : ℝ) ≤ (G 0).degree y := by
    exact_mod_cast (G 0).minDegree_le_degree y
  have hdy1 : ((G 1).minDegree : ℝ) ≤ (G 1).degree y := by
    exact_mod_cast (G 1).minDegree_le_degree y
  have hcard_real :
      ((G 0).degree y : ℝ) + (G 1).degree y + (G 0 ⊓ G 1).degree x ≤ Fintype.card V := by
    exact_mod_cast hcard_le
  have hgt_N := minDegree_zero_add_two_mul_frac_gt hr
    (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_of_minDegree_pos (G 1) h2_pos)) h1
  linarith

/-- In a Gallai counterexample with `3 ≤ r`, if `X = (G 0 ⊓ G 1).support` and `Y = Xᶜ`, there are
no edges of colour `2` (`G 1`) crossing between `X` and `Y`. -/
theorem no_color_edges_between_bichrom_and_compl {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {x y : V} (hx : x ∈ (G 0 ⊓ G 1).support) (hy : y ∉ (G 0 ⊓ G 1).support) :
    ¬ (G 1).Adj x y := by
  classical
  intro hxy1
  have hx3_pos : 0 < (G 2).degree x := lt_of_lt_of_le h3_pos ((G 2).minDegree_le_degree x)
  obtain ⟨x', hxx'2⟩ := ((G 2).degree_pos_iff_exists_adj x).mp hx3_pos
  have hx'_mem : x' ∈ (G 0 ⊓ G 1).support := by
    by_contra hx'_not
    exact no_comp_edges_between_bichrom_and_compl G hG hr h1 h2_pos h3_pos h23 hx hx'_not hxx'2
  obtain ⟨w, hx'w⟩ := (SimpleGraph.mem_support (G := G 0 ⊓ G 1)).mp hx'_mem
  have hx'_pos : 0 < (G 0 ⊓ G 1).degree x' :=
    ((G 0 ⊓ G 1).degree_pos_iff_exists_adj x').mpr ⟨w, hx'w⟩
  have hne_bot : G 0 ⊓ G 1 ≠ ⊥ := by
    intro hbot
    rw [hbot] at hx'w
    exact hx'w
  have hpos_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < minPosDegree (G 0 ⊓ G 1) := by
    rcases minPosDegree_inf_gt_or_eq_bot G hG (by omega) h1 h23 (i := 0) (j := 1) (by decide)
      with hbot | hgt
    · exact False.elim (hne_bot hbot)
    · exact hgt
  have hdisj_x0_y2 : Disjoint ((G 0).neighborFinset x) ((G 2).neighborFinset y) :=
    hG.disjoint_neighborFinset₀₂ hxy1
  have hdisj_x0_x' : Disjoint ((G 0).neighborFinset x) ((G 0 ⊓ G 1).neighborFinset x') := by
    rw [Finset.disjoint_left]
    intro z hzx0 hzx'
    rw [SimpleGraph.mem_neighborFinset] at hzx0
    obtain ⟨_, hzx'1⟩ := (SimpleGraph.inf_adj _ _ _ _).mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hzx')
    exact hG.not_adj₂ hzx0 hzx'1.symm hxx'2
  have hdisj_y2_x' : Disjoint ((G 2).neighborFinset y) ((G 0 ⊓ G 1).neighborFinset x') := by
    rw [Finset.disjoint_left]
    intro z hzy2 hzx'
    rw [SimpleGraph.mem_neighborFinset] at hzy2
    have hz_mem : z ∈ (G 0 ⊓ G 1).support :=
      (SimpleGraph.mem_support (G := G 0 ⊓ G 1)).mpr
        ⟨x', ((SimpleGraph.mem_neighborFinset _ _ _).mp hzx').symm⟩
    exact no_comp_edges_between_bichrom_and_compl G hG hr h1 h2_pos h3_pos h23 hz_mem hy hzy2.symm
  have hABC : Disjoint ((G 0).neighborFinset x ∪ (G 2).neighborFinset y)
      ((G 0 ⊓ G 1).neighborFinset x') :=
    Finset.disjoint_union_left.mpr ⟨hdisj_x0_x', hdisj_y2_x'⟩
  have hcard_le :
      (G 0).degree x + (G 2).degree y + (G 0 ⊓ G 1).degree x' ≤ Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 0).neighborFinset x ∪ (G 2).neighborFinset y) ∪ (G 0 ⊓ G 1).neighborFinset x')
    rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj_x0_y2,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
  obtain ⟨_, hd2_gt⟩ :=
    minDegree_gt_of_counterexample G hG (by omega) h1 h2_pos h3_pos h23
  have hdx'_gt : ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 0 ⊓ G 1).degree x' :=
    lt_of_lt_of_le hpos_gt (Nat.cast_le.mpr (minPosDegree_le_degree_of_pos (G 0 ⊓ G 1) hx'_pos))
  have hdx0 : ((G 0).minDegree : ℝ) ≤ (G 0).degree x := by
    exact_mod_cast (G 0).minDegree_le_degree x
  have hdy2 : ((G 2).minDegree : ℝ) ≤ (G 2).degree y := by
    exact_mod_cast (G 2).minDegree_le_degree y
  have hcard_real :
      ((G 0).degree x : ℝ) + (G 2).degree y + (G 0 ⊓ G 1).degree x' ≤ Fintype.card V := by
    exact_mod_cast hcard_le
  have hgt_N := minDegree_zero_add_two_mul_frac_gt hr
    (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_of_minDegree_pos (G 1) h2_pos)) h1
  linarith

/-- For each `j ∈ ({1, 2} : Set (Fin 3))` in a minimal counterexample with `3 ≤ r`, either
`G 0 ⊓ G j = ⊥` or every vertex has positive degree in `G 0 ⊓ G j`. -/
theorem inf_zero_eq_bot_or_forall_degree_pos_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {j : Fin 3} (hj : j = 1 ∨ j = 2) [DecidableRel (G 0 ⊓ G j).Adj] :
    G 0 ⊓ G j = ⊥ ∨ ∀ v : V, 0 < (G 0 ⊓ G j).degree v := by
  classical
  have hcase1 : ∀ (G' : ColouringTemplate V 3) [DecidableRel (G' 0).Adj]
      [DecidableRel (G' 1).Adj] [DecidableRel (G' 2).Adj],
      G'.IsGallai → (1 - (1 : ℝ) / r) * Fintype.card V < (G' 0).minDegree →
      0 < (G' 1).minDegree → 0 < (G' 2).minDegree →
      2 * (Fintype.card V : ℝ) / (r + 1) < (G' 1).minDegree + (G' 2).minDegree →
      G' 0 ⊓ G' 1 = ⊥ ∨ ∀ v : V, ∃ w : V, (G' 0 ⊓ G' 1).Adj v w := by
    intro G' _ _ _ hG' h1' h2' h3' h23'
    by_cases hbot : G' 0 ⊓ G' 1 = ⊥
    · exact Or.inl hbot
    · right
      let X : Set V := (G' 0 ⊓ G' 1).support
      let Y : Set V := Xᶜ
      have hX_ne : X.Nonempty := by
        obtain ⟨u, hu_pos, _⟩ := exists_minPosDegree_eq (G' 0 ⊓ G' 1) hbot
        obtain ⟨v, huv⟩ := ((G' 0 ⊓ G' 1).degree_pos_iff_exists_adj u).mp hu_pos
        exact ⟨u, (SimpleGraph.mem_support (G := G' 0 ⊓ G' 1)).mpr ⟨v, huv⟩⟩
      have hone : G'.IsOneCut X Y := by
        rw [ColouringTemplate.isOneCut_iff]
        exact ⟨isCompl_compl,
          fun a ha b hb ↦
            no_color_edges_between_bichrom_and_compl G' hG' hr h1' h2' h3' h23' ha hb,
          fun a ha b hb ↦
            no_comp_edges_between_bichrom_and_compl G' hG' hr h1' h2' h3' h23' ha hb⟩
      intro v
      by_contra hv0
      have hv_notX : v ∈ Y := fun hvX ↦ hv0 ((SimpleGraph.mem_support (G := G' 0 ⊓ G' 1)).mp hvX)
      exact not_isNontrivialOneCut_of_counterexample G' hG' (by omega) hIH h1' h2' h3' h23'
        ((ColouringTemplate.isNontrivialOneCut_iff G' X Y).mpr ⟨hone, hX_ne, ⟨v, hv_notX⟩⟩)
  rcases hj with rfl | rfl
  · rcases hcase1 G hG h1 h2_pos h3_pos h23 with hbot | hall
    · exact Or.inl hbot
    · exact Or.inr fun v ↦ ((G 0 ⊓ G 1).degree_pos_iff_exists_adj v).mpr (hall v)
  · have hswap := hcase1 G.swap23 hG.swap23 (by simpa using h1) (by simpa using h3_pos)
      (by simpa using h2_pos)
      (by
        simp only [ColouringTemplate.swap23_one, ColouringTemplate.swap23_two]
        linarith)
    simp only [ColouringTemplate.swap23_zero, ColouringTemplate.swap23_one] at hswap
    rcases hswap with hbot | hall
    · exact Or.inl hbot
    · exact Or.inr fun v ↦ ((G 0 ⊓ G 2).degree_pos_iff_exists_adj v).mpr (hall v)

/-- For each `j ∈ ({1, 2} : Set (Fin 3))` in a minimal counterexample with `3 ≤ r`, either
`G 0 ⊓ G j = ⊥` or `(G 0 ⊓ G j).minDegree > \frac{r - 1}{r(r + 1)} |V|`. -/
theorem inf_zero_eq_bot_or_minDegree_gt_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree)
    {j : Fin 3} (hj : j = 1 ∨ j = 2) [DecidableRel (G 0 ⊓ G j).Adj] :
    G 0 ⊓ G j = ⊥ ∨
      ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V < (G 0 ⊓ G j).minDegree := by
  have hne_v : Nonempty V := by
    have h2 := two_le_card_of_minDegree_pos (G 1) h2_pos
    exact Fintype.card_pos_iff.mp (by omega)
  rcases inf_zero_eq_bot_or_forall_degree_pos_of_counterexample G hG hr hIH h1 h2_pos h3_pos h23 hj
    with hbot | hall
  · exact Or.inl hbot
  · right
    have hmin_pos : 0 < (G 0 ⊓ G j).minDegree := by
      obtain ⟨v, hv⟩ := (G 0 ⊓ G j).exists_minimal_degree_vertex
      exact hv ▸ hall v
    have h0j_ne : (0 : Fin 3) ≠ j := by
      rcases hj with rfl | rfl <;> decide
    rcases minPosDegree_inf_gt_or_eq_bot G hG (by omega) h1 h23 h0j_ne with hbot | hgt
    · obtain ⟨w, hvw⟩ := ((G 0 ⊓ G j).degree_pos_iff_exists_adj (Classical.arbitrary V)).mp
        (hall (Classical.arbitrary V))
      rw [hbot] at hvw
      exact False.elim hvw
    · rwa [minPosDegree_eq_minDegree_of_pos (G 0 ⊓ G j) hmin_pos] at hgt

/-- In any minimal counterexample to `ForcingMinDegreeBound r` with `3 ≤ r`, at least one of
`G 0 ⊓ G 1` and `G 0 ⊓ G 2` is non-empty. -/
theorem exists_inf_zero_ne_bot_of_counterexample {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai) {r : ℕ} (hr : 3 ≤ r)
    (hIH : ∀ r', 1 ≤ r' → r' < r → ForcingMinDegreeBound.{u} r')
    (h1 : (1 - (1 : ℝ) / r) * Fintype.card V < (G 0).minDegree)
    (h2_pos : 0 < (G 1).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / (r + 1) < (G 1).minDegree + (G 2).minDegree) :
    G 0 ⊓ G 1 ≠ ⊥ ∨ G 0 ⊓ G 2 ≠ ⊥ := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨h01_bot, h02_bot⟩ := hboth
  have h12_bot := inf_one_two_eq_bot_of_counterexample G hG hr hIH h1 h2_pos h3_pos h23
  have h2_ge : 2 ≤ Fintype.card V := two_le_card_of_minDegree_pos (G 1) h2_pos
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  have hdisj01 : Disjoint ((G 0).neighborFinset v₀) ((G 1).neighborFinset v₀) := by
    rw [Finset.disjoint_left]
    intro w hw0 hw1
    rw [SimpleGraph.mem_neighborFinset] at hw0 hw1
    have hinf : (G 0 ⊓ G 1).Adj v₀ w := (SimpleGraph.inf_adj _ _ _ _).mpr ⟨hw0, hw1⟩
    rw [h01_bot] at hinf
    exact hinf
  have hdisj02 : Disjoint ((G 0).neighborFinset v₀) ((G 2).neighborFinset v₀) := by
    rw [Finset.disjoint_left]
    intro w hw0 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw0 hw2
    have hinf : (G 0 ⊓ G 2).Adj v₀ w := (SimpleGraph.inf_adj _ _ _ _).mpr ⟨hw0, hw2⟩
    rw [h02_bot] at hinf
    exact hinf
  have hdisj12 : Disjoint ((G 1).neighborFinset v₀) ((G 2).neighborFinset v₀) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
    have hinf : (G 1 ⊓ G 2).Adj v₀ w := (SimpleGraph.inf_adj _ _ _ _).mpr ⟨hw1, hw2⟩
    rw [h12_bot] at hinf
    exact hinf
  have hABC : Disjoint ((G 0).neighborFinset v₀ ∪ (G 1).neighborFinset v₀)
      ((G 2).neighborFinset v₀) :=
    Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
  have hcard_le :
      (G 0).degree v₀ + (G 1).degree v₀ + (G 2).degree v₀ ≤ Fintype.card V := by
    have hc := Finset.card_le_univ
      (((G 0).neighborFinset v₀ ∪ (G 1).neighborFinset v₀) ∪ (G 2).neighborFinset v₀)
    rwa [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisj01,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hd0 : ((G 0).minDegree : ℝ) ≤ (G 0).degree v₀ := by
    exact_mod_cast (G 0).minDegree_le_degree v₀
  have hd1 : ((G 1).minDegree : ℝ) ≤ (G 1).degree v₀ := by
    exact_mod_cast (G 1).minDegree_le_degree v₀
  have hd2 : ((G 2).minDegree : ℝ) ≤ (G 2).degree v₀ := by
    exact_mod_cast (G 2).minDegree_le_degree v₀
  have hcard_real :
      ((G 0).degree v₀ : ℝ) + (G 1).degree v₀ + (G 2).degree v₀ ≤ Fintype.card V := by
    exact_mod_cast hcard_le
  have hr0 : (0 : ℝ) < r := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hN0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hident :
      (1 - (1 : ℝ) / r) * Fintype.card V + 2 * (Fintype.card V : ℝ) / (r + 1) - Fintype.card V =
        ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V := by
    field_simp
    ring
  have hpos_rhs : (0 : ℝ) < ((r : ℝ) - 1) / (r * (r + 1)) * Fintype.card V := by
    exact mul_pos (div_pos (by linarith) (by positivity)) hN0
  linarith

end BichromaticSpread

end Papers.arxiv_2305_12772

