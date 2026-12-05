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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2305_12772.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Analysis for `r = 2`: Empty `G₂ ∩ G₃` and the `12`-Bichromatic Partition

First part of Section 2.3 (`r = 2`) of `arXiv:2305.12772`, proved under standard Lean axioms.
Under the counterexample hypotheses for a Gallai `3`-colouring template `G` on `V` with
$\delta(G_1) > |V|/2$, $\delta(G_2) \ge \delta(G_3) > 0$, and
$\delta(G_2) + \delta(G_3) > 2|V|/3$:

1. **Absence of $23$-bichromatic edges (`inf_one_two_eq_bot_two`)**: partitioning `V` into the
   $23$-bichromatic support `X = (G 1 ⊓ G 2).support`, its $(G_2 \cup G_3)$-external neighbourhood
   `Y = bichromNbr23 G`, and `Z = bichromRest23 G`, we establish empty $G_1[X]$, $|Z| > |V|/3$,
   isolation of $G_3$ within $X, Y, Z$, empty $G_2[Y]$ and $G_1[X, Y]$, and empty $G_1[Y, Z]$,
   forcing $G_2 \cap G_3 = \emptyset$.
2. **Partition by $12$-bichromatic support**: setting `X = (G 0 ⊓ G 1).support` and `Y = Xᶜ`, every
   $x \in X$ has $> |V|/6$ $12$-neighbours, every $y \in Y$ has $> |V|/6$ $13$-neighbours,
   $G_3[X, Y] = \emptyset$, and both $G_2[Y]$ and $G_3[X]$ are triangle-free (with stronger
   ambient triangle exclusions in $G_2$ and $G_3$).

## Main declarations

* `Papers.arxiv_2305_12772.degree_bounds_of_counterexample_two`,
  `Papers.arxiv_2305_12772.sum_minDegree_gt_card_two`
* `Papers.arxiv_2305_12772.bichromNbr23`, `Papers.arxiv_2305_12772.bichromRest23`
* `Papers.arxiv_2305_12772.induce_zero_support_inf_one_two_eq_bot_two`
* `Papers.arxiv_2305_12772.ncard_bichromRest23_gt_div_three_two`
* `Papers.arxiv_2305_12772.between_two_bichrom23_eq_bot_two`
* `Papers.arxiv_2305_12772.induce_one_bichromNbr23_and_between_zero_eq_bot_two`
* `Papers.arxiv_2305_12772.between_zero_bichromNbr23_bichromRest23_eq_bot_two`
* `Papers.arxiv_2305_12772.inf_one_two_eq_bot_two`
* `Papers.arxiv_2305_12772.degree_inf_zero_one_gt_div_six_two`,
  `Papers.arxiv_2305_12772.mem_support_inf_zero_two_of_notMem_two`,
  `Papers.arxiv_2305_12772.degree_inf_zero_two_gt_div_six_two`
* `Papers.arxiv_2305_12772.not_adj_two_of_mem_support_inf_zero_one_two`,
  `Papers.arxiv_2305_12772.between_two_support_inf_zero_one_compl_eq_bot_two`
* `Papers.arxiv_2305_12772.not_adj_one_triangle_two_compl_two`,
  `Papers.arxiv_2305_12772.cliqueFree_three_induce_one_compl_two`
* `Papers.arxiv_2305_12772.not_adj_two_triangle_mem_support_two`,
  `Papers.arxiv_2305_12772.cliqueFree_three_induce_two_support_two`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.3, lines 837–964):
  - Lemma : `inf_one_two_eq_bot_two`, with subclaims
     (`induce_zero_support_inf_one_two_eq_bot_two`),
     (`ncard_bichromRest23_gt_div_three_two`),
     (`between_two_bichrom23_eq_bot_two`),

    (`induce_one_bichromNbr23_and_between_zero_eq_bot_two`), and
     (`between_zero_bichromNbr23_bichromRest23_eq_bot_two`).
  - Lemma :
    `between_two_support_inf_zero_one_compl_eq_bot_two`,
    `not_adj_one_triangle_two_compl_two`, `cliqueFree_three_induce_one_compl_two`,
    `not_adj_two_triangle_mem_support_two`, `cliqueFree_three_induce_two_support_two`.

## Formalization Notes

* Minor typographical slips in `main.tex` (none affecting any theorem or claim statement):
  - Line 933:  labels the claim `$G_1[Y, Z]$ is empty`, and line 937
    writes $N_{G_2}(Z)$ (and line 939 $|N_{G_2}(Z)|$) where $N_{G_2}(z)$ for the chosen vertex
    $z \in Z$ is intended.
  - Line 958: writes `suppose that $y', y' \in Y$` for distinct $y, y' \in Y$.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Preliminary Degree Bounds for `r = 2` Counterexamples -/

/-- Under the $r = 2$ counterexample hypotheses, $\delta(G_2) > |V|/3$, $\Delta(G_2) < |V|/2$,
$\delta(G_3) > |V|/6$, and $\Delta(G_3) < |V|/2$. -/
theorem degree_bounds_of_counterexample_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    (Fintype.card V : ℝ) / 3 < (G 1).minDegree ∧
      ((G 1).maxDegree : ℝ) < (Fintype.card V : ℝ) / 2 ∧
      (Fintype.card V : ℝ) / 6 < (G 2).minDegree ∧
      ((G 2).maxDegree : ℝ) < (Fintype.card V : ℝ) / 2 := by
  have h2_pos : 0 < (G 1).minDegree := lt_of_lt_of_le h3_pos h32
  have h1' : (1 - (1 : ℝ) / (2 : ℕ)) * Fintype.card V < (G 0).minDegree := by
    norm_num
    linarith
  have h23' : 2 * (Fintype.card V : ℝ) / ((2 : ℕ) + 1) < (G 1).minDegree + (G 2).minDegree := by
    norm_num
    linarith
  obtain ⟨_, hd3⟩ := minDegree_gt_of_counterexample G hG (r := 2) (by decide) h1' h2_pos h3_pos h23'
  have hmax1 := ColouringTemplate.maxDegree_lt_div_of_isGallai G hG (r := 2) (by decide) h1' h3_pos
  have hmax2 := ColouringTemplate.maxDegree_lt_div_of_isGallai G.swap23 hG.swap23 (r := 2)
    (by decide) (by simpa using h1') (by simpa using h2_pos)
  have h32_real : ((G 2).minDegree : ℝ) ≤ (G 1).minDegree := by exact_mod_cast h32
  norm_num at hd3 hmax1 hmax2
  exact ⟨by linarith, hmax1, by linarith, by simpa using hmax2⟩

/-- Combined degree-sum inequalities for an $r = 2$ counterexample:
$|V| < \delta(G_1) + \delta(G_2) + \delta(G_3)$,
$|V| < \delta(G_2) + 3\delta(G_3)$, and
$|V| < \delta(G_1) + 3\delta(G_3)$. -/
theorem sum_minDegree_gt_card_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    Fintype.card V < (G 0).minDegree + (G 1).minDegree + (G 2).minDegree ∧
      Fintype.card V < (G 1).minDegree + 3 * (G 2).minDegree ∧
      Fintype.card V < (G 0).minDegree + 3 * (G 2).minDegree := by
  obtain ⟨_, _, hd3, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  have ha : (Fintype.card V : ℝ) <
      ((G 0).minDegree + (G 1).minDegree + (G 2).minDegree : ℕ) := by
    push_cast; linarith
  have hb : (Fintype.card V : ℝ) < ((G 1).minDegree + 3 * (G 2).minDegree : ℕ) := by
    push_cast; linarith
  have hc : (Fintype.card V : ℝ) < ((G 0).minDegree + 3 * (G 2).minDegree : ℕ) := by
    push_cast; linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hc⟩

/-! ### 2. Empty `G₂ ∩ G₃` -/

/-- Vertices outside `(G 1 ⊓ G 2).support` sending at least one edge of colour `2` or `3` into
`(G 1 ⊓ G 2).support`. -/
def bichromNbr23 {V : Type u} (G : ColouringTemplate V 3) : Set V :=
  {y : V | y ∉ (G 1 ⊓ G 2).support ∧
    ∃ x ∈ (G 1 ⊓ G 2).support, (G 1).Adj x y ∨ (G 2).Adj x y}

/-- Definitional equation for `bichromNbr23`. -/
lemma bichromNbr23_def {V : Type u} (G : ColouringTemplate V 3) :
    bichromNbr23 G = {y : V | y ∉ (G 1 ⊓ G 2).support ∧
      ∃ x ∈ (G 1 ⊓ G 2).support, (G 1).Adj x y ∨ (G 2).Adj x y} := by
  rfl

@[simp, grind =]
lemma mem_bichromNbr23_iff {V : Type u} (G : ColouringTemplate V 3) (y : V) :
    y ∈ bichromNbr23 G ↔
      y ∉ (G 1 ⊓ G 2).support ∧
        ∃ x ∈ (G 1 ⊓ G 2).support, (G 1).Adj x y ∨ (G 2).Adj x y := by
  rfl

/-- Remaining vertices `V \ ((G 1 ⊓ G 2).support ∪ bichromNbr23 G)`. -/
def bichromRest23 {V : Type u} (G : ColouringTemplate V 3) : Set V :=
  ((G 1 ⊓ G 2).support ∪ bichromNbr23 G)ᶜ

/-- Definitional equation for `bichromRest23`. -/
lemma bichromRest23_def {V : Type u} (G : ColouringTemplate V 3) :
    bichromRest23 G = ((G 1 ⊓ G 2).support ∪ bichromNbr23 G)ᶜ := by
  rfl

@[simp, grind =]
lemma mem_bichromRest23_iff {V : Type u} (G : ColouringTemplate V 3) (z : V) :
    z ∈ bichromRest23 G ↔ z ∉ (G 1 ⊓ G 2).support ∧ z ∉ bichromNbr23 G := by
  simp [bichromRest23_def]

private lemma not_adj_one_two_support_rest23 {V : Type u} (G : ColouringTemplate V 3)
    {x z : V} (hx : x ∈ (G 1 ⊓ G 2).support) (hz : z ∈ bichromRest23 G) :
    ¬ (G 1).Adj x z ∧ ¬ (G 2).Adj x z := by
  obtain ⟨hzX, hzY⟩ := (mem_bichromRest23_iff G z).mp hz
  refine ⟨fun h1 ↦ hzY ((mem_bichromNbr23_iff G z).mpr ⟨hzX, x, hx, Or.inl h1⟩),
    fun h2 ↦ hzY ((mem_bichromNbr23_iff G z).mpr ⟨hzX, x, hx, Or.inr h2⟩)⟩

private lemma sum_card_three_le_univ {V : Type u} [Fintype V]
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    #A + #B + #C ≤ Fintype.card V := by
  classical
  have hle := Finset.card_le_univ ((A ∪ B) ∪ C)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB] at hle
  exact hle

private lemma sum_card_four_le_univ {V : Type u} [Fintype V]
    {A B C D : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    #A + #B + #C + #D ≤ Fintype.card V := by
  classical
  have hle := Finset.card_le_univ ((A ∪ B) ∪ (C ∪ D))
  have hd : Disjoint (A ∪ B) (C ∪ D) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hAC, hAD⟩,
        Finset.disjoint_union_right.mpr ⟨hBC, hBD⟩⟩
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hAB,
    Finset.card_union_of_disjoint hCD] at hle
  omega

private lemma card_inf_gt_div_six {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] [DecidableEq V] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {i j : Fin 3} (hij : i ≠ j) [DecidableRel (G i).Adj] [DecidableRel (G j).Adj]
    {x : V} (hx : x ∈ (G i ⊓ G j).support) :
    (Fintype.card V : ℝ) / 6 < #((G i).neighborFinset x ∩ (G j).neighborFinset x) := by
  let _ : DecidableRel (G i ⊓ G j).Adj := Classical.decRel _
  obtain ⟨w, hxw⟩ := (G i ⊓ G j).mem_support.mp hx
  have hne : G i ⊓ G j ≠ ⊥ := fun hbot ↦ by rw [hbot] at hxw; exact hxw
  have hpos_deg : 0 < (G i ⊓ G j).degree x :=
    ((G i ⊓ G j).degree_pos_iff_exists_adj x).mpr ⟨w, hxw⟩
  have hmpd : (Fintype.card V : ℝ) / 6 < minPosDegree (G i ⊓ G j) :=
    (minPosDegree_inf_gt_or_eq_bot_two G hG h1 h23 hij).resolve_left hne
  have hle : (minPosDegree (G i ⊓ G j) : ℝ) ≤ (G i ⊓ G j).degree x := by
    exact_mod_cast minPosDegree_le_degree_of_pos (G i ⊓ G j) hpos_deg
  have heq : #((G i).neighborFinset x ∩ (G j).neighborFinset x) = (G i ⊓ G j).degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [heq]; linarith

private lemma bichrom23_partition_props {V : Type u} [Fintype V] [DecidableEq V]
    (G : ColouringTemplate V 3)
    [DecidablePred (· ∈ (G 1 ⊓ G 2).support)]
    [DecidablePred (· ∈ bichromNbr23 G)]
    [DecidablePred (· ∈ bichromRest23 G)] :
    Disjoint (G 1 ⊓ G 2).support.toFinset (bichromNbr23 G).toFinset ∧
      Disjoint (G 1 ⊓ G 2).support.toFinset (bichromRest23 G).toFinset ∧
      Disjoint (bichromNbr23 G).toFinset (bichromRest23 G).toFinset ∧
      ((G 1 ⊓ G 2).support.toFinset ∪ (bichromNbr23 G).toFinset) ∪
        (bichromRest23 G).toFinset = Finset.univ ∧
      #(G 1 ⊓ G 2).support.toFinset + #(bichromNbr23 G).toFinset +
        #(bichromRest23 G).toFinset = Fintype.card V := by
  have hdXY : Disjoint (G 1 ⊓ G 2).support.toFinset (bichromNbr23 G).toFinset :=
    Finset.disjoint_left.mpr fun v hvX hvY ↦
      ((mem_bichromNbr23_iff G v).mp (Set.mem_toFinset.mp hvY)).1 (Set.mem_toFinset.mp hvX)
  have hdXZ : Disjoint (G 1 ⊓ G 2).support.toFinset (bichromRest23 G).toFinset :=
    Finset.disjoint_left.mpr fun v hvX hvZ ↦
      ((mem_bichromRest23_iff G v).mp (Set.mem_toFinset.mp hvZ)).1 (Set.mem_toFinset.mp hvX)
  have hdYZ : Disjoint (bichromNbr23 G).toFinset (bichromRest23 G).toFinset :=
    Finset.disjoint_left.mpr fun v hvY hvZ ↦
      ((mem_bichromRest23_iff G v).mp (Set.mem_toFinset.mp hvZ)).2 (Set.mem_toFinset.mp hvY)
  have huniv : ((G 1 ⊓ G 2).support.toFinset ∪ (bichromNbr23 G).toFinset) ∪
      (bichromRest23 G).toFinset = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Set.mem_toFinset, mem_bichromRest23_iff, Finset.mem_univ, iff_true]
    tauto
  have hpart : #(G 1 ⊓ G 2).support.toFinset + #(bichromNbr23 G).toFinset +
      #(bichromRest23 G).toFinset = Fintype.card V := by
    have h12 := Finset.card_union_of_disjoint hdXY
    have h123 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩)
    rw [huniv, Finset.card_univ] at h123
    omega
  exact ⟨hdXY, hdXZ, hdYZ, huniv, hpart⟩

private lemma disjoint_one_two_of_notMem_support {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj]
    {v : V} (hv : v ∉ (G 1 ⊓ G 2).support) :
    Disjoint ((G 1).neighborFinset v) ((G 2).neighborFinset v) :=
  Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hv <|
    (G 1 ⊓ G 2).mem_support.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp hw1,
      (SimpleGraph.mem_neighborFinset _ _ _).mp hw2⟩

/-- In an $r = 2$ counterexample, the $23$-bichromatic vertex set `(G 1 ⊓ G 2).support` induces no
edges in colour `1`. -/
theorem induce_zero_support_inf_one_two_eq_bot_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    (G 0).induce (G 1 ⊓ G 2).support = ⊥ := by
  classical
  ext ⟨x, hx⟩ ⟨x', hx'⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  intro hxx'
  obtain ⟨_, _, hd3, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  have hnot_disj : ¬ Disjoint ((G 0).neighborFinset x) ((G 0).neighborFinset x') := by
    intro hdisj
    have hle := Finset.card_le_univ ((G 0).neighborFinset x ∪ (G 0).neighborFinset x')
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdx := (G 0).minDegree_le_degree x
    have hdx' := (G 0).minDegree_le_degree x'
    have hlt_r : (Fintype.card V : ℝ) < (2 * (G 0).minDegree : ℕ) := by push_cast; linarith
    have hlt_n : Fintype.card V < 2 * (G 0).minDegree := by exact_mod_cast hlt_r
    omega
  obtain ⟨v, hv⟩ := Finset.not_disjoint_iff.mp hnot_disj
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hv
  obtain ⟨hxv, hx'v⟩ := hv
  let T : Finset V := {x, x', v}
  have hT_card : #T = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hx'v.ne]
    · simp [hxx'.ne, hxv.ne]
  have hT_clique : ∀ u ∈ T, ∀ u' ∈ T, u ≠ u' → (G 0).Adj u u' := by
    intro u hu u' hu' hne
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hu'
    rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl
    all_goals first
      | exact (hne rfl).elim
      | exact hxx' | exact hxx'.symm | exact hxv | exact hxv.symm | exact hx'v | exact hx'v.symm
  have hsum_gt : 2 * Fintype.card V <
      ∑ w : V, (#((G 1).neighborFinset w ∩ T) + #((G 2).neighborFinset w ∩ T)) := by
    rw [Finset.sum_add_distrib, sum_card_inter_eq_sum_degree, sum_card_inter_eq_sum_degree]
    have h1_ge : 3 * (G 1).minDegree ≤ ∑ u ∈ T, (G 1).degree u := by
      calc 3 * (G 1).minDegree = ∑ _u ∈ T, (G 1).minDegree := by simp [hT_card]
        _ ≤ ∑ u ∈ T, (G 1).degree u := Finset.sum_le_sum fun u _ ↦ (G 1).minDegree_le_degree u
    have h2_ge : 3 * (G 2).minDegree ≤ ∑ u ∈ T, (G 2).degree u := by
      calc 3 * (G 2).minDegree = ∑ _u ∈ T, (G 2).minDegree := by simp [hT_card]
        _ ≤ ∑ u ∈ T, (G 2).degree u := Finset.sum_le_sum fun u _ ↦ (G 2).minDegree_le_degree u
    have hreal : (2 * Fintype.card V : ℝ) <
        (3 * (G 1).minDegree + 3 * (G 2).minDegree : ℕ) := by push_cast; linarith
    have hnat : 2 * Fintype.card V < 3 * (G 1).minDegree + 3 * (G 2).minDegree := by
      exact_mod_cast hreal
    omega
  have hex_w : ∃ w : V, 3 ≤ #((G 1).neighborFinset w ∩ T) + #((G 2).neighborFinset w ∩ T) := by
    by_contra hno
    push Not at hno
    have hle : ∑ w : V, (#((G 1).neighborFinset w ∩ T) + #((G 2).neighborFinset w ∩ T)) ≤
        2 * Fintype.card V := by
      calc ∑ w : V, (#((G 1).neighborFinset w ∩ T) + #((G 2).neighborFinset w ∩ T))
          ≤ ∑ _w : V, 2 := Finset.sum_le_sum fun w _ ↦ Nat.lt_succ_iff.mp (hno w)
        _ = 2 * Fintype.card V := by simp [mul_comm]
    omega
  obtain ⟨w, hw3⟩ := hex_w
  have hmono : (∀ u ∈ T, (G 1).Adj w u) ∨ (∀ u ∈ T, (G 2).Adj w u) := by
    by_cases hall1 : ∀ u ∈ T, (G 1).Adj w u
    · exact Or.inl hall1
    · right
      by_contra hall2
      push Not at hall1 hall2
      have hcross : ∀ a ∈ (G 1).neighborFinset w ∩ T, ∀ b ∈ (G 2).neighborFinset w ∩ T, a = b := by
        intro a ha b hb
        by_contra hne
        have ha1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha).1
        have hb2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hb).1
        have hab0 := hT_clique b (Finset.mem_inter.mp hb).2 a (Finset.mem_inter.mp ha).2
          (Ne.symm hne)
        exact hG.not_adj₀ ha1.symm hb2.symm hab0
      by_cases hemp1 : ((G 1).neighborFinset w ∩ T) = ∅
      · rw [hemp1, Finset.card_empty, zero_add] at hw3
        have heq : (G 2).neighborFinset w ∩ T = T :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        obtain ⟨u, huT, hnu⟩ := hall2
        have hu_mem : u ∈ (G 2).neighborFinset w ∩ T := heq.symm ▸ huT
        exact hnu ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu_mem).1)
      · by_cases hemp2 : ((G 2).neighborFinset w ∩ T) = ∅
        · rw [hemp2, Finset.card_empty, add_zero] at hw3
          have heq : (G 1).neighborFinset w ∩ T = T :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          obtain ⟨u, huT, hnu⟩ := hall1
          have hu_mem : u ∈ (G 1).neighborFinset w ∩ T := heq.symm ▸ huT
          exact hnu ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu_mem).1)
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp1
          obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hemp2
          have hc1 := Finset.card_le_card (s := (G 1).neighborFinset w ∩ T) (t := {b})
            (fun z hz ↦ Finset.mem_singleton.mpr (hcross z hz b hb))
          have hc2 := Finset.card_le_card (s := (G 2).neighborFinset w ∩ T) (t := {a})
            (fun z hz ↦ Finset.mem_singleton.mpr (hcross a ha z hz).symm)
          rw [Finset.card_singleton] at hc1 hc2
          omega
  let Sx := (G 1).neighborFinset x ∩ (G 2).neighborFinset x
  let Sx' := (G 1).neighborFinset x' ∩ (G 2).neighborFinset x'
  have hSx_gt := card_inf_gt_div_six G hG h1 h23 (i := 1) (j := 2) (by decide) hx
  have hSx'_gt := card_inf_gt_div_six G hG h1 h23 (i := 1) (j := 2) (by decide) hx'
  have hdisj_xx' : Disjoint Sx Sx' :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_right
      (hG.disjoint_neighborFinset₁₂ hxx')
  rcases hmono with hw1 | hw2
  · have hle := sum_card_four_le_univ
      (Disjoint.mono_right Finset.inter_subset_right
        (hG.disjoint_neighborFinset₀₂ (hw1 x (by simp [T]))))
      (Disjoint.mono_right Finset.inter_subset_right
        (hG.disjoint_neighborFinset₀₂ (hw1 x' (by simp [T]))))
      (hG.disjoint_neighborFinset₀₂ (hw1 v (by simp [T])))
      hdisj_xx'
      (Disjoint.mono_left Finset.inter_subset_left (hG.disjoint_neighborFinset₁₂ hxv))
      (Disjoint.mono_left Finset.inter_subset_left (hG.disjoint_neighborFinset₁₂ hx'v))
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdw : ((G 0).minDegree : ℝ) ≤ (G 0).degree w := by
      exact_mod_cast (G 0).minDegree_le_degree w
    have hdv : ((G 2).minDegree : ℝ) ≤ (G 2).degree v := by
      exact_mod_cast (G 2).minDegree_le_degree v
    have hle_r : (((G 0).degree w + #Sx + #Sx' + (G 2).degree v : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hle
    push_cast at hle_r; linarith
  · have hle := sum_card_four_le_univ
      (Disjoint.mono_right Finset.inter_subset_left
        (hG.disjoint_neighborFinset₀₁ (hw2 x (by simp [T]))))
      (Disjoint.mono_right Finset.inter_subset_left
        (hG.disjoint_neighborFinset₀₁ (hw2 x' (by simp [T]))))
      (hG.disjoint_neighborFinset₀₁ (hw2 v (by simp [T])))
      hdisj_xx'
      (Disjoint.mono_left Finset.inter_subset_right (hG.disjoint_neighborFinset₁₂ hxv.symm).symm)
      (Disjoint.mono_left Finset.inter_subset_right (hG.disjoint_neighborFinset₁₂ hx'v.symm).symm)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdw : ((G 0).minDegree : ℝ) ≤ (G 0).degree w := by
      exact_mod_cast (G 0).minDegree_le_degree w
    have hdv : ((G 2).minDegree : ℝ) ≤ (G 1).degree v := by
      exact_mod_cast le_trans h32 ((G 1).minDegree_le_degree v)
    have hle_r : (((G 0).degree w + #Sx + #Sx' + (G 1).degree v : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hle
    push_cast at hle_r; linarith

/-- If `(G 1 ⊓ G 2).support` is non-empty in an $r = 2$ counterexample, then
$|Z| = |(bichromRest23 G)| > |V| / 3$. -/
theorem ncard_bichromRest23_gt_div_three_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hX : (G 1 ⊓ G 2).support.Nonempty) :
    (Fintype.card V : ℝ) / 3 < (bichromRest23 G).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  obtain ⟨hdXY, hdXZ, hdYZ, huniv, hpart⟩ := bichrom23_partition_props G
  set fX : Finset V := (G 1 ⊓ G 2).support.toFinset
  set fY : Finset V := (bichromNbr23 G).toFinset
  set fZ : Finset V := (bichromRest23 G).toFinset
  have hfX_pos : 0 < #fX := by
    obtain ⟨x₀, hx₀⟩ := hX
    exact Finset.card_pos.mpr ⟨x₀, Set.mem_toFinset.mpr hx₀⟩
  have hN_pos : (0 : ℝ) < Fintype.card V := by
    have := two_le_card_of_minDegree_pos (G 2) h3_pos
    positivity
  have hX_empty0 := induce_zero_support_inf_one_two_eq_bot_two G hG h1 h3_pos h32 h23
  have hy_bound : ∀ y ∈ fY,
      (#((G 0).neighborFinset y ∩ fX) : ℝ) ≤ (#fX : ℝ) - (Fintype.card V : ℝ) / 6 := by
    intro y hy
    obtain ⟨_, x, hx, hxy⟩ := (mem_bichromNbr23_iff G y).mp (Set.mem_toFinset.mp hy)
    let Sx := (G 1).neighborFinset x ∩ (G 2).neighborFinset x
    have hSx_sub : Sx ⊆ fX := fun u hu ↦ by
      obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
      rw [SimpleGraph.mem_neighborFinset] at hu1 hu2
      exact Set.mem_toFinset.mpr ((G 1 ⊓ G 2).mem_support.mpr ⟨x, hu1.symm, hu2.symm⟩)
    have hdisj : Disjoint ((G 0).neighborFinset y ∩ fX) Sx := by
      rcases hxy with hxy1 | hxy2
      · exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_right
          (hG.disjoint_neighborFinset₀₂ hxy1.symm)
      · exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (hG.disjoint_neighborFinset₀₁ hxy2.symm)
    have hcard_le : #(((G 0).neighborFinset y ∩ fX) ∪ Sx) ≤ #fX :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hSx_sub)
    rw [Finset.card_union_of_disjoint hdisj] at hcard_le
    have hSx_gt := card_inf_gt_div_six G hG h1 h23 (i := 1) (j := 2) (by decide) hx
    have hcast : ((#((G 0).neighborFinset y ∩ fX) + #Sx : ℕ) : ℝ) ≤ #fX := by
      exact_mod_cast hcard_le
    push_cast at hcast; linarith
  have hbet_eq :
      ∑ x ∈ fX, #((G 0).neighborFinset x ∩ fY) = ∑ y ∈ fY, #((G 0).neighborFinset y ∩ fX) := by
    have hXY := card_between_eq_sum_card_inter (G 0) hdXY
    have hYX := card_between_eq_sum_card_inter (G 0) hdXY.symm
    have hcomm : (G 0).between (fX : Set V) (fY : Set V) =
        (G 0).between (fY : Set V) (fX : Set V) := SimpleGraph.between_comm
    have heq_card :
        #(((G 0).between (fX : Set V) (fY : Set V)).edgeFinset) =
          #(((G 0).between (fY : Set V) (fX : Set V)).edgeFinset) := by
      simp_rw [SimpleGraph.edgeFinset, hcomm]
    omega
  have hx_deg : ∀ x ∈ fX, (G 0).minDegree ≤ #((G 0).neighborFinset x ∩ fY) + #fZ := by
    intro x hx
    have hsub : (G 0).neighborFinset x ⊆ ((G 0).neighborFinset x ∩ fY) ∪ fZ := by
      intro w hw
      have hxw : (G 0).Adj x w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
      · rcases Finset.mem_union.mp hwXY with hwX | hwY
        · have hind : ((G 0).induce (G 1 ⊓ G 2).support).Adj
              ⟨x, Set.mem_toFinset.mp hx⟩ ⟨w, Set.mem_toFinset.mp hwX⟩ := hxw
          rw [hX_empty0] at hind; exact hind.elim
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hw, hwY⟩))
      · exact Finset.mem_union.mpr (Or.inr hwZ)
    calc (G 0).minDegree ≤ (G 0).degree x := (G 0).minDegree_le_degree x
      _ = #((G 0).neighborFinset x) := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ #(((G 0).neighborFinset x ∩ fY) ∪ fZ) := Finset.card_le_card hsub
      _ ≤ #((G 0).neighborFinset x ∩ fY) + #fZ := Finset.card_union_le _ _
  have hsum_x : (#fX * (G 0).minDegree : ℕ) ≤
      (∑ y ∈ fY, #((G 0).neighborFinset y ∩ fX)) + #fX * #fZ := by
    have h1_sum := Finset.sum_le_sum hx_deg
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      hbet_eq] at h1_sum
    exact h1_sum
  have hsum_y_real :
      (∑ y ∈ fY, (#((G 0).neighborFinset y ∩ fX) : ℝ)) ≤
        (#fY : ℝ) * ((#fX : ℝ) - (Fintype.card V : ℝ) / 6) := by
    calc (∑ y ∈ fY, (#((G 0).neighborFinset y ∩ fX) : ℝ))
        ≤ ∑ _y ∈ fY, ((#fX : ℝ) - (Fintype.card V : ℝ) / 6) := Finset.sum_le_sum hy_bound
      _ = (#fY : ℝ) * ((#fX : ℝ) - (Fintype.card V : ℝ) / 6) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_x_real :
      (#fX : ℝ) * (G 0).minDegree ≤
        (#fY : ℝ) * ((#fX : ℝ) - (Fintype.card V : ℝ) / 6) + (#fX : ℝ) * (#fZ : ℝ) := by
    have hcast : ((#fX * (G 0).minDegree : ℕ) : ℝ) ≤
        (((∑ y ∈ fY, #((G 0).neighborFinset y ∩ fX)) + #fX * #fZ : ℕ) : ℝ) := by
      exact_mod_cast hsum_x
    push_cast at hcast; linarith
  have hstrict_x : (#fX : ℝ) * ((Fintype.card V : ℝ) / 2) < (#fX : ℝ) * (G 0).minDegree :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  have hpart_real : (#fX : ℝ) + #fY + #fZ = Fintype.card V := by exact_mod_cast hpart
  have hsq : 0 ≤ ((#fX : ℝ) - (Fintype.card V : ℝ) / 3) ^ 2 := sq_nonneg _
  nlinarith

/-- If `(G 1 ⊓ G 2).support` is non-empty in an $r = 2$ counterexample, then colour `3` has no
edges crossing between `(G 1 ⊓ G 2).support`, `bichromNbr23 G`, and `bichromRest23 G`. -/
theorem between_two_bichrom23_eq_bot_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hX : (G 1 ⊓ G 2).support.Nonempty) :
    (G 2).between (G 1 ⊓ G 2).support (bichromNbr23 G) = ⊥ ∧
      (G 2).between (G 1 ⊓ G 2).support (bichromRest23 G) = ⊥ ∧
      (G 2).between (bichromNbr23 G) (bichromRest23 G) = ⊥ := by
  classical
  obtain ⟨hd2, _, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  obtain ⟨hsum123, _, _⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  have hZ_gt := ncard_bichromRest23_gt_div_three_two G hG h1 h3_pos h32 h23 hX
  let fZ : Finset V := (bichromRest23 G).toFinset
  rw [Set.ncard_eq_toFinset_card'] at hZ_gt
  have hXZ : (G 2).between (G 1 ⊓ G 2).support (bichromRest23 G) = ⊥ := by
    ext u v
    simp only [SimpleGraph.between_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro hadj (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact (not_adj_one_two_support_rest23 G hu hv).2 hadj
    · exact (not_adj_one_two_support_rest23 G hv hu).2 hadj.symm
  have hYZ : (G 2).between (bichromNbr23 G) (bichromRest23 G) = ⊥ := by
    ext u v
    simp only [SimpleGraph.between_adj, SimpleGraph.bot_adj, iff_false, not_and]
    suffices hno : ∀ y ∈ bichromNbr23 G, ∀ z ∈ bichromRest23 G, ¬ (G 2).Adj y z by
      rintro hadj (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact hno u hu v hv hadj
      · exact hno v hv u hu hadj.symm
    intro y hy z hz hyz
    obtain ⟨_, x, hx, hxy⟩ := (mem_bichromNbr23_iff G y).mp hy
    let Sx := (G 1).neighborFinset x ∩ (G 2).neighborFinset x
    have hd_xz : Disjoint Sx ((G 1).neighborFinset z) := by
      refine Finset.disjoint_left.mpr fun w hwX hwZ ↦ ?_
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hwX
      rw [SimpleGraph.mem_neighborFinset] at hw1 hw2 hwZ
      exact (not_adj_one_two_support_rest23 G
        ((G 1 ⊓ G 2).mem_support.mpr ⟨x, hw1.symm, hw2.symm⟩) hz).1 hwZ.symm
    have hd_xy : Disjoint Sx ((G 0).neighborFinset y) := by
      rcases hxy with hxy1 | hxy2
      · exact (Disjoint.mono_right Finset.inter_subset_right
          (hG.disjoint_neighborFinset₀₂ hxy1.symm)).symm
      · exact (Disjoint.mono_right Finset.inter_subset_left
          (hG.disjoint_neighborFinset₀₁ hxy2.symm)).symm
    have hle := sum_card_three_le_univ hd_xy hd_xz (hG.disjoint_neighborFinset₀₁ hyz)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hSx_gt := card_inf_gt_div_six G hG h1 h23 (i := 1) (j := 2) (by decide) hx
    have hdy : ((G 0).minDegree : ℝ) ≤ (G 0).degree y := by
      exact_mod_cast (G 0).minDegree_le_degree y
    have hdz : ((G 1).minDegree : ℝ) ≤ (G 1).degree z := by
      exact_mod_cast (G 1).minDegree_le_degree z
    have hle_r : ((#Sx + (G 0).degree y + (G 1).degree z : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hle
    push_cast at hle_r; linarith
  have hXY : (G 2).between (G 1 ⊓ G 2).support (bichromNbr23 G) = ⊥ := by
    ext u v
    simp only [SimpleGraph.between_adj, SimpleGraph.bot_adj, iff_false, not_and]
    suffices hno : ∀ x ∈ (G 1 ⊓ G 2).support, ∀ y ∈ bichromNbr23 G, ¬ (G 2).Adj x y by
      rintro hadj (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact hno u hu v hv hadj
      · exact hno v hv u hu hadj.symm
    intro x hx y hy hxy
    have hdisj_y12 := disjoint_one_two_of_notMem_support G (((mem_bichromNbr23_iff G y).mp hy).1)
    have hex_z : ∃ z ∈ bichromRest23 G, (G 1).Adj y z := by
      by_contra hno_z
      push Not at hno_z
      have hsub_compl : (G 1).neighborFinset y ∪ (G 2).neighborFinset y ⊆ fZᶜ := by
        intro w hw
        rw [Finset.mem_compl, Set.mem_toFinset]
        intro hwZ
        rcases Finset.mem_union.mp hw with hw1 | hw2
        · exact hno_z w hwZ ((SimpleGraph.mem_neighborFinset _ _ _).mp hw1)
        · have hbet : ((G 2).between (bichromNbr23 G) (bichromRest23 G)).Adj y w :=
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hw2, Or.inl ⟨hy, hwZ⟩⟩
          rw [hYZ] at hbet; exact hbet
      have hcard_le := Finset.card_le_card hsub_compl
      rw [Finset.card_union_of_disjoint hdisj_y12, Finset.card_compl,
        SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
      have hfZ_le : #fZ ≤ Fintype.card V := Finset.card_le_univ fZ
      have hd1y := (G 1).minDegree_le_degree y
      have hd2y := (G 2).minDegree_le_degree y
      have hsum_le : (G 1).minDegree + (G 2).minDegree + #fZ ≤ Fintype.card V := by omega
      have hsum_r : (((G 1).minDegree + (G 2).minDegree + #fZ : ℕ) : ℝ) ≤ Fintype.card V := by
        exact_mod_cast hsum_le
      push_cast at hsum_r; linarith
    obtain ⟨z, hz, hyz1⟩ := hex_z
    have hSx_sub : (G 1).neighborFinset x ⊆ fZᶜ := fun w hw ↦ by
      rw [Finset.mem_compl, Set.mem_toFinset]
      exact fun hwZ ↦ (not_adj_one_two_support_rest23 G hx hwZ).1
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    have hSz_sub : (G 2).neighborFinset z ⊆ fZ := fun w hw ↦ by
      have hzw : (G 2).Adj z w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rw [Set.mem_toFinset, mem_bichromRest23_iff]
      refine ⟨fun hwX ↦ (not_adj_one_two_support_rest23 G hwX hz).2 hzw.symm, fun hwY ↦ ?_⟩
      have hbet : ((G 2).between (bichromNbr23 G) (bichromRest23 G)).Adj w z :=
        ⟨hzw.symm, Or.inl ⟨hwY, hz⟩⟩
      rw [hYZ] at hbet; exact hbet
    have hle := sum_card_three_le_univ
      (Disjoint.mono hSx_sub hSz_sub disjoint_compl_left)
      (hG.disjoint_neighborFinset₀₁ hxy.symm).symm
      (hG.disjoint_neighborFinset₀₂ hyz1).symm
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdx := (G 1).minDegree_le_degree x
    have hdz := (G 2).minDegree_le_degree z
    have hdy := (G 0).minDegree_le_degree y
    omega
  exact ⟨hXY, hXZ, hYZ⟩

private lemma neighborFinset_two_subsets_bichrom23 {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj]
    [DecidablePred (· ∈ (G 1 ⊓ G 2).support)]
    [DecidablePred (· ∈ bichromNbr23 G)]
    [DecidablePred (· ∈ bichromRest23 G)]
    (hG : G.IsGallai) (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree) (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hX : (G 1 ⊓ G 2).support.Nonempty) :
    (∀ x ∈ (G 1 ⊓ G 2).support, (G 2).neighborFinset x ⊆ (G 1 ⊓ G 2).support.toFinset) ∧
      (∀ y ∈ bichromNbr23 G, (G 2).neighborFinset y ⊆ (bichromNbr23 G).toFinset) ∧
      (∀ z ∈ bichromRest23 G, (G 2).neighborFinset z ⊆ (bichromRest23 G).toFinset) := by
  classical
  obtain ⟨_, _, _, huniv, _⟩ := bichrom23_partition_props G
  obtain ⟨h3XY, h3XZ, h3YZ⟩ := between_two_bichrom23_eq_bot_two G hG h1 h3_pos h32 h23 hX
  refine ⟨fun x hx w hw ↦ ?_, fun y hy w hw ↦ ?_, fun z hz w hw ↦ ?_⟩
  · have hxw : (G 2).Adj x w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
    · rcases Finset.mem_union.mp hwXY with hwX | hwY
      · exact hwX
      · have hb : ((G 2).between (G 1 ⊓ G 2).support (bichromNbr23 G)).Adj x w :=
          ⟨hxw, Or.inl ⟨hx, Set.mem_toFinset.mp hwY⟩⟩
        rw [h3XY] at hb; exact hb.elim
    · have hb : ((G 2).between (G 1 ⊓ G 2).support (bichromRest23 G)).Adj x w :=
        ⟨hxw, Or.inl ⟨hx, Set.mem_toFinset.mp hwZ⟩⟩
      rw [h3XZ] at hb; exact hb.elim
  · have hyw : (G 2).Adj y w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
    · rcases Finset.mem_union.mp hwXY with hwX | hwY
      · have hb : ((G 2).between (G 1 ⊓ G 2).support (bichromNbr23 G)).Adj w y :=
          ⟨hyw.symm, Or.inl ⟨Set.mem_toFinset.mp hwX, hy⟩⟩
        rw [h3XY] at hb; exact hb.elim
      · exact hwY
    · have hb : ((G 2).between (bichromNbr23 G) (bichromRest23 G)).Adj y w :=
        ⟨hyw, Or.inl ⟨hy, Set.mem_toFinset.mp hwZ⟩⟩
      rw [h3YZ] at hb; exact hb.elim
  · have hzw : (G 2).Adj z w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
    · rcases Finset.mem_union.mp hwXY with hwX | hwY
      · have hb : ((G 2).between (G 1 ⊓ G 2).support (bichromRest23 G)).Adj w z :=
          ⟨hzw.symm, Or.inl ⟨Set.mem_toFinset.mp hwX, hz⟩⟩
        rw [h3XZ] at hb; exact hb.elim
      · have hb : ((G 2).between (bichromNbr23 G) (bichromRest23 G)).Adj w z :=
          ⟨hzw.symm, Or.inl ⟨Set.mem_toFinset.mp hwY, hz⟩⟩
        rw [h3YZ] at hb; exact hb.elim
    · exact hwZ

/-- If `(G 1 ⊓ G 2).support` is non-empty in an $r = 2$ counterexample, then $G_2[Y]$ and
$G_1[X, Y]$ are both empty (`Y = bichromNbr23 G`). -/
theorem induce_one_bichromNbr23_and_between_zero_eq_bot_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hX : (G 1 ⊓ G 2).support.Nonempty) :
    (G 1).induce (bichromNbr23 G) = ⊥ ∧
      (G 0).between (G 1 ⊓ G 2).support (bichromNbr23 G) = ⊥ := by
  classical
  obtain ⟨_, _, hd3, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  obtain ⟨_, hsum233, hsum133⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  obtain ⟨h3XY, _, _⟩ := between_two_bichrom23_eq_bot_two G hG h1 h3_pos h32 h23 hX
  obtain ⟨hdXY, hdXZ, hdYZ, huniv, hpart⟩ := bichrom23_partition_props G
  obtain ⟨h2_in_X, h2_in_Y, h2_in_Z⟩ :=
    neighborFinset_two_subsets_bichrom23 G hG h1 h3_pos h32 h23 hX
  have hZ_gt := ncard_bichromRest23_gt_div_three_two G hG h1 h3_pos h32 h23 hX
  rw [Set.ncard_eq_toFinset_card'] at hZ_gt
  set fX : Finset V := (G 1 ⊓ G 2).support.toFinset
  set fY : Finset V := (bichromNbr23 G).toFinset
  set fZ : Finset V := (bichromRest23 G).toFinset
  have hex_x1 : ∀ y ∈ bichromNbr23 G, ∃ x ∈ (G 1 ⊓ G 2).support, (G 1).Adj x y := by
    intro y hy
    obtain ⟨_, x, hx, hxy | hxy2⟩ := (mem_bichromNbr23_iff G y).mp hy
    · exact ⟨x, hx, hxy⟩
    · have hb : ((G 2).between (G 1 ⊓ G 2).support (bichromNbr23 G)).Adj x y :=
        ⟨hxy2, Or.inl ⟨hx, hy⟩⟩
      rw [h3XY] at hb; exact hb.elim
  have hex_z1 : ∀ y ∈ bichromNbr23 G, ∃ z ∈ bichromRest23 G, (G 1).Adj y z := by
    intro y hy
    by_contra hno_z
    push Not at hno_z
    have hdisj_y12 := disjoint_one_two_of_notMem_support G (((mem_bichromNbr23_iff G y).mp hy).1)
    have hsub : (G 1).neighborFinset y ∪ (G 2).neighborFinset y ⊆ fX ∪ fY := by
      intro w hw
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
      · exact hwXY
      · rcases Finset.mem_union.mp hw with hw1 | hw2
        · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hw1)
            (hno_z w (Set.mem_toFinset.mp hwZ))
        · exact absurd (h2_in_Y y hy hw2) (Finset.disjoint_right.mp hdYZ hwZ)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_y12, Finset.card_union_of_disjoint hdXY,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hd1y := (G 1).minDegree_le_degree y
    have hd2y := (G 2).minDegree_le_degree y
    have hsum_le : (G 1).minDegree + (G 2).minDegree + #fZ ≤ Fintype.card V := by omega
    have hsum_r : (((G 1).minDegree + (G 2).minDegree + #fZ : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hsum_le
    push_cast at hsum_r; linarith
  have hindY : (G 1).induce (bichromNbr23 G) = ⊥ := by
    ext ⟨y, hy⟩ ⟨y', hy'⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    intro hyy'
    obtain ⟨x, hx, hxy⟩ := hex_x1 y hy
    obtain ⟨z, hz, hyz⟩ := hex_z1 y hy
    have hle := sum_card_four_le_univ
      (hG.disjoint_neighborFinset₀₂ hxy.symm)
      (hG.disjoint_neighborFinset₀₂ hyz)
      (hG.disjoint_neighborFinset₀₂ hyy')
      (Disjoint.mono (h2_in_X x hx) (h2_in_Z z hz) hdXZ)
      (Disjoint.mono (h2_in_X x hx) (h2_in_Y y' hy') hdXY)
      (Disjoint.mono (h2_in_Z z hz) (h2_in_Y y' hy') hdYZ.symm)
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdy := (G 0).minDegree_le_degree y
    have hdx := (G 2).minDegree_le_degree x
    have hdz := (G 2).minDegree_le_degree z
    have hdy' := (G 2).minDegree_le_degree y'
    omega
  refine ⟨hindY, ?_⟩
  ext u v
  simp only [SimpleGraph.between_adj, SimpleGraph.bot_adj, iff_false, not_and]
  suffices hno : ∀ x ∈ (G 1 ⊓ G 2).support, ∀ y ∈ bichromNbr23 G, ¬ (G 0).Adj x y by
    rintro hadj (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact hno u hu v hv hadj
    · exact hno v hv u hu hadj.symm
  intro x₀ hx₀ y hy hx₀y
  have hno_z0 : ∀ z ∈ bichromRest23 G, ¬ (G 0).Adj y z := by
    intro z hz hyz0
    have hle := sum_card_four_le_univ
      (hG.disjoint_neighborFinset₁₂ hx₀y.symm)
      (hG.disjoint_neighborFinset₁₂ hyz0)
      (disjoint_one_two_of_notMem_support G (((mem_bichromNbr23_iff G y).mp hy).1))
      (Disjoint.mono (h2_in_X x₀ hx₀) (h2_in_Z z hz) hdXZ)
      (Disjoint.mono (h2_in_X x₀ hx₀) (h2_in_Y y hy) hdXY)
      (Disjoint.mono (h2_in_Z z hz) (h2_in_Y y hy) hdYZ.symm)
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hd1y := (G 1).minDegree_le_degree y
    have hdx₀ := (G 2).minDegree_le_degree x₀
    have hdz := (G 2).minDegree_le_degree z
    have hd2y := (G 2).minDegree_le_degree y
    omega
  obtain ⟨x, hx, hxy1⟩ := hex_x1 y hy
  have hsub : (G 0).neighborFinset y ∪ (G 2).neighborFinset x ⊆ fX ∪ fY := by
    intro w hw
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
    · exact hwXY
    · rcases Finset.mem_union.mp hw with hw0 | hw2
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hw0)
            (hno_z0 w (Set.mem_toFinset.mp hwZ))
      · exact absurd (h2_in_X x hx hw2) (Finset.disjoint_right.mp hdXZ hwZ)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (hG.disjoint_neighborFinset₀₂ hxy1.symm),
    Finset.card_union_of_disjoint hdXY, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at hle
  have hdy := (G 0).minDegree_le_degree y
  have hdx := (G 2).minDegree_le_degree x
  have hsum_le : (G 0).minDegree + (G 2).minDegree + #fZ ≤ Fintype.card V := by omega
  have hsum_r : (((G 0).minDegree + (G 2).minDegree + #fZ : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hsum_le
  push_cast at hsum_r; linarith

/-- If `(G 1 ⊓ G 2).support` is non-empty in an $r = 2$ counterexample, then colour `1` has no
edges between `bichromNbr23 G` and `bichromRest23 G`. -/
theorem between_zero_bichromNbr23_bichromRest23_eq_bot_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hX : (G 1 ⊓ G 2).support.Nonempty) :
    (G 0).between (bichromNbr23 G) (bichromRest23 G) = ⊥ := by
  classical
  obtain ⟨_, hsum233, _⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  have hX0 := induce_zero_support_inf_one_two_eq_bot_two G hG h1 h3_pos h32 h23
  obtain ⟨_, h0XY⟩ := induce_one_bichromNbr23_and_between_zero_eq_bot_two G hG h1 h3_pos h32 h23 hX
  obtain ⟨hdXY, hdXZ, hdYZ, huniv, hpart⟩ := bichrom23_partition_props G
  obtain ⟨h2_in_X, h2_in_Y, h2_in_Z⟩ :=
    neighborFinset_two_subsets_bichrom23 G hG h1 h3_pos h32 h23 hX
  set fX : Finset V := (G 1 ⊓ G 2).support.toFinset
  set fY : Finset V := (bichromNbr23 G).toFinset
  set fZ : Finset V := (bichromRest23 G).toFinset
  obtain ⟨x₀, hx₀⟩ := hX
  have hx₀_0_sub : (G 0).neighborFinset x₀ ⊆ fZ := by
    intro w hw
    have hxw : (G 0).Adj x₀ w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
    · rcases Finset.mem_union.mp hwXY with hwX | hwY
      · have hind : ((G 0).induce (G 1 ⊓ G 2).support).Adj ⟨x₀, hx₀⟩ ⟨w, Set.mem_toFinset.mp hwX⟩ :=
          hxw
        rw [hX0] at hind; exact hind.elim
      · have hb : ((G 0).between (G 1 ⊓ G 2).support (bichromNbr23 G)).Adj x₀ w :=
          ⟨hxw, Or.inl ⟨hx₀, Set.mem_toFinset.mp hwY⟩⟩
        rw [h0XY] at hb; exact hb.elim
    · exact hwZ
  have hfZ_ge : (G 0).minDegree ≤ #fZ := by
    calc (G 0).minDegree ≤ (G 0).degree x₀ := (G 0).minDegree_le_degree x₀
      _ = #((G 0).neighborFinset x₀) := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ #fZ := Finset.card_le_card hx₀_0_sub
  have hfX_ge : (G 2).minDegree ≤ #fX := by
    calc (G 2).minDegree ≤ (G 2).degree x₀ := (G 2).minDegree_le_degree x₀
      _ = #((G 2).neighborFinset x₀) := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ #fX := Finset.card_le_card (h2_in_X x₀ hx₀)
  ext u v
  simp only [SimpleGraph.between_adj, SimpleGraph.bot_adj, iff_false, not_and]
  suffices hno : ∀ y ∈ bichromNbr23 G, ∀ z ∈ bichromRest23 G, ¬ (G 0).Adj y z by
    rintro hadj (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact hno u hu v hv hadj
    · exact hno v hv u hu hadj.symm
  intro y hy z hz hyz
  have hnot_disj : ¬ Disjoint fZ ((G 0).neighborFinset z) := by
    intro hdisj
    have hle := Finset.card_le_univ (fZ ∪ (G 0).neighborFinset z)
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdz := (G 0).minDegree_le_degree z
    have hlt_r : (Fintype.card V : ℝ) < (2 * (G 0).minDegree : ℕ) := by push_cast; linarith
    have hlt_n : Fintype.card V < 2 * (G 0).minDegree := by exact_mod_cast hlt_r
    omega
  obtain ⟨z', hz'_mem⟩ := Finset.not_disjoint_iff.mp hnot_disj
  have hz' : z' ∈ bichromRest23 G := Set.mem_toFinset.mp hz'_mem.1
  have hzz' : (G 0).Adj z z' := (SimpleGraph.mem_neighborFinset _ _ _).mp hz'_mem.2
  have hd_X_Sz1 : Disjoint fX ((G 1).neighborFinset z) :=
    Finset.disjoint_left.mpr fun w hwX hwZ1 ↦
      (not_adj_one_two_support_rest23 G (Set.mem_toFinset.mp hwX) hz).1
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hwZ1).symm
  have hle := sum_card_four_le_univ
    (Disjoint.mono (h2_in_Y y hy) (h2_in_Z z' hz') hdYZ)
    (Disjoint.mono_left (h2_in_Y y hy) hdXY.symm)
    (hG.disjoint_neighborFinset₁₂ hyz.symm).symm
    (Disjoint.mono_left (h2_in_Z z' hz') hdXZ.symm)
    (hG.disjoint_neighborFinset₁₂ hzz').symm
    hd_X_Sz1
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
  have hdy := (G 2).minDegree_le_degree y
  have hdz' := (G 2).minDegree_le_degree z'
  have hdz1 := (G 1).minDegree_le_degree z
  omega

/-- Under the $r = 2$ counterexample hypotheses, $G_2 \cap G_3 = \emptyset$. -/
theorem inf_one_two_eq_bot_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    G 1 ⊓ G 2 = ⊥ := by
  classical
  by_contra hne
  obtain ⟨u₀, v₀, huv₀⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  have hX : (G 1 ⊓ G 2).support.Nonempty := ⟨u₀, (G 1 ⊓ G 2).mem_support.mpr ⟨v₀, huv₀⟩⟩
  obtain ⟨hd2, _, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  have hX0 := induce_zero_support_inf_one_two_eq_bot_two G hG h1 h3_pos h32 h23
  obtain ⟨_, h0XY⟩ := induce_one_bichromNbr23_and_between_zero_eq_bot_two G hG h1 h3_pos h32 h23 hX
  have h0YZ := between_zero_bichromNbr23_bichromRest23_eq_bot_two G hG h1 h3_pos h32 h23 hX
  obtain ⟨_, _, _, huniv, hpart⟩ := bichrom23_partition_props G
  set fX : Finset V := (G 1 ⊓ G 2).support.toFinset
  set fY : Finset V := (bichromNbr23 G).toFinset
  set fZ : Finset V := (bichromRest23 G).toFinset
  obtain ⟨x₀, hx₀⟩ := hX
  have hx₀_0_sub : (G 0).neighborFinset x₀ ⊆ fZ := by
    intro w hw
    have hxw : (G 0).Adj x₀ w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
    · rcases Finset.mem_union.mp hwXY with hwX | hwY
      · have hind : ((G 0).induce (G 1 ⊓ G 2).support).Adj ⟨x₀, hx₀⟩ ⟨w, Set.mem_toFinset.mp hwX⟩ :=
          hxw
        rw [hX0] at hind; exact hind.elim
      · have hb : ((G 0).between (G 1 ⊓ G 2).support (bichromNbr23 G)).Adj x₀ w :=
          ⟨hxw, Or.inl ⟨hx₀, Set.mem_toFinset.mp hwY⟩⟩
        rw [h0XY] at hb; exact hb.elim
    · exact hwZ
  have hfZ_ge : (G 0).minDegree ≤ #fZ := by
    calc (G 0).minDegree ≤ (G 0).degree x₀ := (G 0).minDegree_le_degree x₀
      _ = #((G 0).neighborFinset x₀) := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ #fZ := Finset.card_le_card hx₀_0_sub
  have hfY_empty : fY = ∅ := by
    by_contra hfY_ne
    obtain ⟨y, hy_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hfY_ne
    have hy : y ∈ bichromNbr23 G := Set.mem_toFinset.mp hy_mem
    have hy0_sub : (G 0).neighborFinset y ⊆ fY := by
      intro w hw
      have hyw : (G 0).Adj y w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwZ
      · rcases Finset.mem_union.mp hwXY with hwX | hwY
        · have hb : ((G 0).between (G 1 ⊓ G 2).support (bichromNbr23 G)).Adj w y :=
            ⟨hyw.symm, Or.inl ⟨Set.mem_toFinset.mp hwX, hy⟩⟩
          rw [h0XY] at hb; exact hb.elim
        · exact hwY
      · have hb : ((G 0).between (bichromNbr23 G) (bichromRest23 G)).Adj y w :=
          ⟨hyw, Or.inl ⟨hy, Set.mem_toFinset.mp hwZ⟩⟩
        rw [h0YZ] at hb; exact hb.elim
    have hfY_ge : (G 0).minDegree ≤ #fY := by
      calc (G 0).minDegree ≤ (G 0).degree y := (G 0).minDegree_le_degree y
        _ = #((G 0).neighborFinset y) := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
        _ ≤ #fY := Finset.card_le_card hy0_sub
    have hlt_r : (Fintype.card V : ℝ) < (2 * (G 0).minDegree : ℕ) := by push_cast; linarith
    have hlt_n : Fintype.card V < 2 * (G 0).minDegree := by exact_mod_cast hlt_r
    omega
  have hfZ_pos : 0 < #fZ := by
    have hN2 := two_le_card_of_minDegree_pos (G 2) h3_pos
    have hpos0 : (0 : ℝ) < (G 0).minDegree := by
      have : (0 : ℝ) < Fintype.card V := by positivity
      linarith
    have : 0 < (G 0).minDegree := by exact_mod_cast hpos0
    omega
  obtain ⟨z₀, hz₀_mem⟩ := Finset.card_pos.mp hfZ_pos
  have hz₀ : z₀ ∈ bichromRest23 G := Set.mem_toFinset.mp hz₀_mem
  have hdisj_z₀ := disjoint_one_two_of_notMem_support G (((mem_bichromRest23_iff G z₀).mp hz₀).1)
  have hz₀_sub : (G 1).neighborFinset z₀ ∪ (G 2).neighborFinset z₀ ⊆ fZ := by
    intro w hw
    have hw_univ : w ∈ (fX ∪ fY) ∪ fZ := huniv ▸ Finset.mem_univ w
    rw [hfY_empty, Finset.union_empty] at hw_univ
    rcases Finset.mem_union.mp hw_univ with hwX | hwZ
    · rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hw1).symm
          (not_adj_one_two_support_rest23 G (Set.mem_toFinset.mp hwX) hz₀).1
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hw2).symm
          (not_adj_one_two_support_rest23 G (Set.mem_toFinset.mp hwX) hz₀).2
    · exact hwZ
  have hfZ_ge23 : (G 1).minDegree + (G 2).minDegree ≤ #fZ := by
    have hle := Finset.card_le_card hz₀_sub
    rw [Finset.card_union_of_disjoint hdisj_z₀, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hd1z := (G 1).minDegree_le_degree z₀
    have hd2z := (G 2).minDegree_le_degree z₀
    omega
  have hx₀_1_sub : (G 1).neighborFinset x₀ ⊆ fX := by
    intro w hw
    have hw_univ : w ∈ (fX ∪ fY) ∪ fZ := huniv ▸ Finset.mem_univ w
    rw [hfY_empty, Finset.union_empty] at hw_univ
    rcases Finset.mem_union.mp hw_univ with hwX | hwZ
    · exact hwX
    · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
        (not_adj_one_two_support_rest23 G hx₀ (Set.mem_toFinset.mp hwZ)).1
  have hfX_ge2 : (G 1).minDegree ≤ #fX := by
    calc (G 1).minDegree ≤ (G 1).degree x₀ := (G 1).minDegree_le_degree x₀
      _ = #((G 1).neighborFinset x₀) := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ #fX := Finset.card_le_card hx₀_1_sub
  have hfY0 : #fY = 0 := by simp [hfY_empty]
  have hsum_le : (G 1).minDegree + ((G 1).minDegree + (G 2).minDegree) ≤ Fintype.card V := by
    omega
  have hsum_r : (((G 1).minDegree + ((G 1).minDegree + (G 2).minDegree) : ℕ) : ℝ) ≤
      Fintype.card V := by exact_mod_cast hsum_le
  push_cast at hsum_r; linarith

/-! ### 3. Partition by `12`-Bichromatic Support -/

/-- Every vertex `x ∈ (G 0 ⊓ G 1).support` in an $r = 2$ counterexample has strictly more than
`|V| / 6` $12$-bichromatic neighbours. -/
theorem degree_inf_zero_one_gt_div_six_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] [DecidableRel (G 0 ⊓ G 1).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {x : V} (hx : x ∈ (G 0 ⊓ G 1).support) :
    (Fintype.card V : ℝ) / 6 < (G 0 ⊓ G 1).degree x := by
  classical
  have hcard := card_inf_gt_div_six G hG h1 h23 (i := 0) (j := 1) (by decide) hx
  have heq : #((G 0).neighborFinset x ∩ (G 1).neighborFinset x) = (G 0 ⊓ G 1).degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rwa [heq] at hcard

/-- In an $r = 2$ counterexample, every vertex `y ∉ (G 0 ⊓ G 1).support` belongs to
`(G 0 ⊓ G 2).support`. -/
theorem mem_support_inf_zero_two_of_notMem_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {y : V} (hy : y ∉ (G 0 ⊓ G 1).support) :
    y ∈ (G 0 ⊓ G 2).support := by
  by_contra hy02
  obtain ⟨hsum123, _, _⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  have h12_bot := inf_one_two_eq_bot_two G hG h1 h3_pos h32 h23
  have hd01 : Disjoint ((G 0).neighborFinset y) ((G 1).neighborFinset y) :=
    Finset.disjoint_left.mpr fun w hw0 hw1 ↦ hy <|
      (G 0 ⊓ G 1).mem_support.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp hw0,
        (SimpleGraph.mem_neighborFinset _ _ _).mp hw1⟩
  have hd02 : Disjoint ((G 0).neighborFinset y) ((G 2).neighborFinset y) :=
    Finset.disjoint_left.mpr fun w hw0 hw2 ↦ hy02 <|
      (G 0 ⊓ G 2).mem_support.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp hw0,
        (SimpleGraph.mem_neighborFinset _ _ _).mp hw2⟩
  have hd12 : Disjoint ((G 1).neighborFinset y) ((G 2).neighborFinset y) := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    have hadj : (G 1 ⊓ G 2).Adj y w :=
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hw1,
        (SimpleGraph.mem_neighborFinset _ _ _).mp hw2⟩
    rw [h12_bot] at hadj; exact hadj
  have hle := sum_card_three_le_univ hd01 hd02 hd12
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
  have hdy0 := (G 0).minDegree_le_degree y
  have hdy1 := (G 1).minDegree_le_degree y
  have hdy2 := (G 2).minDegree_le_degree y
  omega

/-- In an $r = 2$ counterexample, every vertex `y ∉ (G 0 ⊓ G 1).support` has strictly more than
`|V| / 6` $13$-bichromatic neighbours. -/
theorem degree_inf_zero_two_gt_div_six_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] [DecidableRel (G 0 ⊓ G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {y : V} (hy : y ∉ (G 0 ⊓ G 1).support) :
    (Fintype.card V : ℝ) / 6 < (G 0 ⊓ G 2).degree y := by
  classical
  have hy02 := mem_support_inf_zero_two_of_notMem_two G hG h1 h3_pos h32 h23 hy
  have hcard := card_inf_gt_div_six G hG h1 h23 (i := 0) (j := 2) (by decide) hy02
  have heq : #((G 0).neighborFinset y ∩ (G 2).neighborFinset y) = (G 0 ⊓ G 2).degree y := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rwa [heq] at hcard

/-- In an $r = 2$ counterexample, no edge of colour `3` crosses between `(G 0 ⊓ G 1).support` and
its complement. -/
theorem not_adj_two_of_mem_support_inf_zero_one_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {x y : V} (hx : x ∈ (G 0 ⊓ G 1).support) (hy : y ∉ (G 0 ⊓ G 1).support) :
    ¬ (G 2).Adj x y := by
  classical
  intro hxy
  obtain ⟨hd2, _, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  let Sx := (G 0).neighborFinset x ∩ (G 1).neighborFinset x
  have hd01 : Disjoint ((G 0).neighborFinset y) ((G 1).neighborFinset y) :=
    Finset.disjoint_left.mpr fun w hw0 hw1 ↦ hy <|
      (G 0 ⊓ G 1).mem_support.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp hw0,
        (SimpleGraph.mem_neighborFinset _ _ _).mp hw1⟩
  have hd_x_y0 : Disjoint Sx ((G 0).neighborFinset y) :=
    (Disjoint.mono_right Finset.inter_subset_right
      (hG.disjoint_neighborFinset₀₁ hxy.symm)).symm
  have hd_x_y1 : Disjoint Sx ((G 1).neighborFinset y) :=
    Disjoint.mono_left Finset.inter_subset_left (hG.disjoint_neighborFinset₀₁ hxy)
  have hle := sum_card_three_le_univ hd_x_y0 hd_x_y1 hd01
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
  have hSx_gt := card_inf_gt_div_six G hG h1 h23 (i := 0) (j := 1) (by decide) hx
  have hdy0 : ((G 0).minDegree : ℝ) ≤ (G 0).degree y := by
    exact_mod_cast (G 0).minDegree_le_degree y
  have hdy1 : ((G 1).minDegree : ℝ) ≤ (G 1).degree y := by
    exact_mod_cast (G 1).minDegree_le_degree y
  have hle_r : ((#Sx + (G 0).degree y + (G 1).degree y : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hle
  push_cast at hle_r; linarith

/-- In an $r = 2$ counterexample, `(G 2).between X Xᶜ = ⊥` where `X = (G 0 ⊓ G 1).support`. -/
theorem between_two_support_inf_zero_one_compl_eq_bot_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    (G 2).between (G 0 ⊓ G 1).support (G 0 ⊓ G 1).supportᶜ = ⊥ := by
  ext u v
  simp only [SimpleGraph.between_adj, SimpleGraph.bot_adj, Set.mem_compl_iff, iff_false, not_and]
  rintro hadj (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · exact not_adj_two_of_mem_support_inf_zero_one_two G hG h1 h3_pos h32 h23 hu hv hadj
  · exact not_adj_two_of_mem_support_inf_zero_one_two G hG h1 h3_pos h32 h23 hv hu hadj.symm

/-- In an $r = 2$ counterexample, no triangle in colour `2` (`G 1`) has two vertices outside
`(G 0 ⊓ G 1).support`. -/
theorem not_adj_one_triangle_two_compl_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {y y' v : V} (hy : y ∉ (G 0 ⊓ G 1).support) (hy' : y' ∉ (G 0 ⊓ G 1).support)
    (hyy' : (G 1).Adj y y') (hyv : (G 1).Adj y v) (hy'v : (G 1).Adj y' v) : False := by
  classical
  obtain ⟨_, _, hd3, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  have hy02 := mem_support_inf_zero_two_of_notMem_two G hG h1 h3_pos h32 h23 hy
  have hy'02 := mem_support_inf_zero_two_of_notMem_two G hG h1 h3_pos h32 h23 hy'
  let T : Finset V := {y, y', v}
  have hT_card : #T = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hy'v.ne]
    · simp [hyy'.ne, hyv.ne]
  have hT_clique : ∀ u ∈ T, ∀ u' ∈ T, u ≠ u' → (G 1).Adj u u' := by
    intro u hu u' hu' hne
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hu'
    rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl
    all_goals first
      | exact (hne rfl).elim
      | exact hyy' | exact hyy'.symm | exact hyv | exact hyv.symm | exact hy'v | exact hy'v.symm
  have hsum_gt : 2 * Fintype.card V <
      ∑ w : V, (#((G 0).neighborFinset w ∩ T) + #((G 2).neighborFinset w ∩ T)) := by
    rw [Finset.sum_add_distrib, sum_card_inter_eq_sum_degree, sum_card_inter_eq_sum_degree]
    have h0_ge : 3 * (G 0).minDegree ≤ ∑ u ∈ T, (G 0).degree u := by
      calc 3 * (G 0).minDegree = ∑ _u ∈ T, (G 0).minDegree := by simp [hT_card]
        _ ≤ ∑ u ∈ T, (G 0).degree u := Finset.sum_le_sum fun u _ ↦ (G 0).minDegree_le_degree u
    have h2_ge : 3 * (G 2).minDegree ≤ ∑ u ∈ T, (G 2).degree u := by
      calc 3 * (G 2).minDegree = ∑ _u ∈ T, (G 2).minDegree := by simp [hT_card]
        _ ≤ ∑ u ∈ T, (G 2).degree u := Finset.sum_le_sum fun u _ ↦ (G 2).minDegree_le_degree u
    have hreal : (2 * Fintype.card V : ℝ) <
        (3 * (G 0).minDegree + 3 * (G 2).minDegree : ℕ) := by push_cast; linarith
    have hnat : 2 * Fintype.card V < 3 * (G 0).minDegree + 3 * (G 2).minDegree := by
      exact_mod_cast hreal
    omega
  have hex_w : ∃ w : V, 3 ≤ #((G 0).neighborFinset w ∩ T) + #((G 2).neighborFinset w ∩ T) := by
    by_contra hno
    push Not at hno
    have hle : ∑ w : V, (#((G 0).neighborFinset w ∩ T) + #((G 2).neighborFinset w ∩ T)) ≤
        2 * Fintype.card V := by
      calc ∑ w : V, (#((G 0).neighborFinset w ∩ T) + #((G 2).neighborFinset w ∩ T))
          ≤ ∑ _w : V, 2 := Finset.sum_le_sum fun w _ ↦ Nat.lt_succ_iff.mp (hno w)
        _ = 2 * Fintype.card V := by simp [mul_comm]
    omega
  obtain ⟨w, hw3⟩ := hex_w
  have hmono : (∀ u ∈ T, (G 0).Adj w u) ∨ (∀ u ∈ T, (G 2).Adj w u) := by
    by_cases hall0 : ∀ u ∈ T, (G 0).Adj w u
    · exact Or.inl hall0
    · right
      by_contra hall2
      push Not at hall0 hall2
      have hcross : ∀ a ∈ (G 0).neighborFinset w ∩ T, ∀ b ∈ (G 2).neighborFinset w ∩ T, a = b := by
        intro a ha b hb
        by_contra hne
        have ha0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha).1
        have hb2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hb).1
        have hab1 := hT_clique a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hne
        exact hG.not_adj₁ ha0 hb2 hab1
      by_cases hemp0 : ((G 0).neighborFinset w ∩ T) = ∅
      · rw [hemp0, Finset.card_empty, zero_add] at hw3
        have heq : (G 2).neighborFinset w ∩ T = T :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        obtain ⟨u, huT, hnu⟩ := hall2
        have hu_mem : u ∈ (G 2).neighborFinset w ∩ T := heq.symm ▸ huT
        exact hnu ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu_mem).1)
      · by_cases hemp2 : ((G 2).neighborFinset w ∩ T) = ∅
        · rw [hemp2, Finset.card_empty, add_zero] at hw3
          have heq : (G 0).neighborFinset w ∩ T = T :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          obtain ⟨u, huT, hnu⟩ := hall0
          have hu_mem : u ∈ (G 0).neighborFinset w ∩ T := heq.symm ▸ huT
          exact hnu ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu_mem).1)
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp0
          obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hemp2
          have hc0 := Finset.card_le_card (s := (G 0).neighborFinset w ∩ T) (t := {b})
            (fun z hz ↦ Finset.mem_singleton.mpr (hcross z hz b hb))
          have hc2 := Finset.card_le_card (s := (G 2).neighborFinset w ∩ T) (t := {a})
            (fun z hz ↦ Finset.mem_singleton.mpr (hcross a ha z hz).symm)
          rw [Finset.card_singleton] at hc0 hc2
          omega
  let Sy := (G 0).neighborFinset y ∩ (G 2).neighborFinset y
  let Sy' := (G 0).neighborFinset y' ∩ (G 2).neighborFinset y'
  have hSy_gt := card_inf_gt_div_six G hG h1 h23 (i := 0) (j := 2) (by decide) hy02
  have hSy'_gt := card_inf_gt_div_six G hG h1 h23 (i := 0) (j := 2) (by decide) hy'02
  have hdisj_yy' : Disjoint Sy Sy' :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_right
      (hG.disjoint_neighborFinset₀₂ hyy')
  rcases hmono with hw0 | hw2
  · have hle := sum_card_four_le_univ
      (Disjoint.mono_right Finset.inter_subset_right
        (hG.disjoint_neighborFinset₁₂ (hw0 y (by simp [T]))))
      (Disjoint.mono_right Finset.inter_subset_right
        (hG.disjoint_neighborFinset₁₂ (hw0 y' (by simp [T]))))
      (hG.disjoint_neighborFinset₁₂ (hw0 v (by simp [T])))
      hdisj_yy'
      (Disjoint.mono_left Finset.inter_subset_left (hG.disjoint_neighborFinset₀₂ hyv))
      (Disjoint.mono_left Finset.inter_subset_left (hG.disjoint_neighborFinset₀₂ hy'v))
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdw : ((G 1).minDegree : ℝ) ≤ (G 1).degree w := by
      exact_mod_cast (G 1).minDegree_le_degree w
    have hdv : ((G 2).minDegree : ℝ) ≤ (G 2).degree v := by
      exact_mod_cast (G 2).minDegree_le_degree v
    have hle_r : (((G 1).degree w + #Sy + #Sy' + (G 2).degree v : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hle
    push_cast at hle_r; linarith
  · have hle := sum_card_four_le_univ
      (Disjoint.mono_right Finset.inter_subset_left
        (hG.disjoint_neighborFinset₀₁ (hw2 y (by simp [T])).symm).symm)
      (Disjoint.mono_right Finset.inter_subset_left
        (hG.disjoint_neighborFinset₀₁ (hw2 y' (by simp [T])).symm).symm)
      (hG.disjoint_neighborFinset₀₁ (hw2 v (by simp [T])).symm).symm
      hdisj_yy'
      (Disjoint.mono_left Finset.inter_subset_right (hG.disjoint_neighborFinset₀₂ hyv.symm).symm)
      (Disjoint.mono_left Finset.inter_subset_right (hG.disjoint_neighborFinset₀₂ hy'v.symm).symm)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdw : ((G 1).minDegree : ℝ) ≤ (G 1).degree w := by
      exact_mod_cast (G 1).minDegree_le_degree w
    have hdv : ((G 0).minDegree : ℝ) ≤ (G 0).degree v := by
      exact_mod_cast (G 0).minDegree_le_degree v
    have hmax2 : ((G 2).minDegree : ℝ) ≤ (G 2).maxDegree := by
      exact_mod_cast (G 2).minDegree_le_maxDegree
    obtain ⟨_, _, _, hmax2_lt⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
    have hle_r : (((G 1).degree w + #Sy + #Sy' + (G 0).degree v : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hle
    push_cast at hle_r; linarith

/-- In an $r = 2$ counterexample, `(G 1).induce Xᶜ` (`G₂[Y]` with `X = (G 0 ⊓ G 1).support`) is
triangle-free. -/
theorem cliqueFree_three_induce_one_compl_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    ((G 1).induce (G 0 ⊓ G 1).supportᶜ).CliqueFree 3 := by
  classical
  rintro t ht
  rw [SimpleGraph.isNClique_iff, Finset.card_eq_three] at ht
  obtain ⟨hcl, a, b, c, hab, hac, hbc, ht_eq⟩ := ht
  rw [ht_eq] at hcl
  have hab1 : (G 1).Adj a.1 b.1 := hcl (by simp) (by simp) hab
  have hac1 : (G 1).Adj a.1 c.1 := hcl (by simp) (by simp) hac
  have hbc1 : (G 1).Adj b.1 c.1 := hcl (by simp) (by simp) hbc
  exact not_adj_one_triangle_two_compl_two G hG h1 h3_pos h32 h23 a.2 b.2 hab1 hac1 hbc1

/-- In an $r = 2$ counterexample, no triangle in colour `3` (`G 2`) meets `(G 0 ⊓ G 1).support`. -/
theorem not_adj_two_triangle_mem_support_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {x v v' : V} (hx : x ∈ (G 0 ⊓ G 1).support)
    (hxv : (G 2).Adj x v) (hxv' : (G 2).Adj x v') (hvv' : (G 2).Adj v v') : False := by
  classical
  obtain ⟨hd2, _, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  let Sx := (G 0).neighborFinset x ∩ (G 1).neighborFinset x
  have hd_x_v : Disjoint Sx ((G 1).neighborFinset v) :=
    Disjoint.mono_left Finset.inter_subset_left (hG.disjoint_neighborFinset₀₁ hxv)
  have hd_x_v' : Disjoint Sx ((G 0).neighborFinset v') :=
    (Disjoint.mono_right Finset.inter_subset_right
      (hG.disjoint_neighborFinset₀₁ hxv'.symm)).symm
  have hd_v_v' : Disjoint ((G 1).neighborFinset v) ((G 0).neighborFinset v') :=
    (hG.disjoint_neighborFinset₀₁ hvv'.symm).symm
  have hle := sum_card_three_le_univ hd_x_v hd_x_v' hd_v_v'
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
  have hSx_gt := card_inf_gt_div_six G hG h1 h23 (i := 0) (j := 1) (by decide) hx
  have hdv : ((G 1).minDegree : ℝ) ≤ (G 1).degree v := by
    exact_mod_cast (G 1).minDegree_le_degree v
  have hdv' : ((G 0).minDegree : ℝ) ≤ (G 0).degree v' := by
    exact_mod_cast (G 0).minDegree_le_degree v'
  have hle_r : ((#Sx + (G 1).degree v + (G 0).degree v' : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hle
  push_cast at hle_r; linarith

/-- In an $r = 2$ counterexample, `(G 2).induce X` (`G₃[X]` with `X = (G 0 ⊓ G 1).support`) is
triangle-free. -/
theorem cliqueFree_three_induce_two_support_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree)
    (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    ((G 2).induce (G 0 ⊓ G 1).support).CliqueFree 3 := by
  classical
  rintro t ht
  rw [SimpleGraph.isNClique_iff, Finset.card_eq_three] at ht
  obtain ⟨hcl, a, b, c, hab, hac, hbc, ht_eq⟩ := ht
  rw [ht_eq] at hcl
  have hab2 : (G 2).Adj a.1 b.1 := hcl (by simp) (by simp) hab
  have hac2 : (G 2).Adj a.1 c.1 := hcl (by simp) (by simp) hac
  have hbc2 : (G 2).Adj b.1 c.1 := hcl (by simp) (by simp) hbc
  exact not_adj_two_triangle_mem_support_two G hG h1 h3_pos h32 h23 a.2 hab2 hac2 hbc2

end Papers.arxiv_2305_12772
