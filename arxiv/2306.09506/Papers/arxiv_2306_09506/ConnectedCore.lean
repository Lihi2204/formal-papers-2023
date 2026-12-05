module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich,
   Maximilian Katzmann, Janosch Ruff, Ziena Zeif, "On the Giant Component of Geometric
   Inhomogeneous Random Graphs", arXiv:2306.09506, https://arxiv.org/abs/2306.09506. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09506.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2306_09506.PoissonThinning

/-!
# Connected High-Weight Core in a Cell (Lemma 2, `arXiv:2306.09506`)

This module formalizes **Lemma 2** (, `main.tex:550-649`) of Bläsius,
Friedrich, Katzmann, Ruff, and Zeif, *On the Giant Component of Geometric Inhomogeneous Random
Graphs* (`arXiv:2306.09506`).

## Main definitions

* `Papers.arxiv_2306_09506.cellHeavySubgraph`: the threshold GIRG induced by vertices inside a
  cell $C$ having weight at least $w$.
* `Papers.arxiv_2306_09506.subcellWidth`: the discretization width
  $\Delta_w = \frac{1}{2} (\lambda w^2 / n)^{1/d}$.

## Main results

* `Papers.arxiv_2306_09506.lemma_connected_core`: **Lemma 2** (`lem:connected-core`) — the graph
  induced by vertices in $C$ of weight at least $w \ge 1$ is preconnected (every pair of vertices
  in the subgraph is connected by a path) with probability at least
  $1 - \frac{(2 \Delta)^d}{\lambda w^2} \exp(-\frac{\lambda w^{3 - \tau}}{2^d}) n$.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_09506

/-- The threshold GIRG induced by vertices in cell `C` of weight at least `w`. -/
noncomputable def cellHeavySubgraph (n : ℝ) (d : ℕ) (lam : ℝ) (C : Cell d) (w : ℝ)
    (pts : PointList (VertexState d)) : FiniteGraph :=
  mkThresholdGraph n d lam (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet ∧ w ≤ v.2) pts)

/-- Explicit formula for `cellHeavySubgraph`. -/
theorem cellHeavySubgraph_eq (n : ℝ) (d : ℕ) (lam : ℝ) (C : Cell d) (w : ℝ)
    (pts : PointList (VertexState d)) :
    cellHeavySubgraph n d lam C w pts =
      mkThresholdGraph n d lam
        (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet ∧ w ≤ v.2) pts) := by
  rfl

/-- The sub-cell discretization width $\Delta_w = \frac{1}{2}(\lambda w^2 / n)^{1/d}$ used in the
proof of Lemma 2. -/
noncomputable def subcellWidth (n : ℝ) (d : ℕ) (lam w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (lam * w ^ 2 / n) ^ (1 / (d : ℝ))

/-- `subcellWidth` is strictly positive for `0 < n`, `0 < lam`, `0 < w`. -/
theorem subcellWidth_pos {n lam w : ℝ} (hn : 0 < n) (hlam : 0 < lam) (hw : 0 < w) (d : ℕ) :
    0 < subcellWidth n d lam w := by
  unfold subcellWidth
  have hbase : 0 < lam * w ^ 2 / n := by positivity
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hbase _)

/-- The $d$-th power of `subcellWidth n d lam w` equals $\lambda w^2 / (2^d n)$. -/
theorem subcellWidth_pow {n lam w : ℝ} {d : ℕ} (hd : 0 < d) (hn : 0 < n) (hlam : 0 < lam)
    (hw : 0 < w) :
    (subcellWidth n d lam w) ^ d = lam * w ^ 2 / ((2 : ℝ) ^ d * n) := by
  unfold subcellWidth
  rw [mul_pow, one_div_pow, ← Real.rpow_natCast ((lam * w ^ 2 / n) ^ (1 / (d : ℝ))) d,
    ← Real.rpow_mul (by positivity)]
  have hdne : (d : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hdne, Real.rpow_one]
  ring

/-- Two vertices of weights `≥ w > 0` at distance `≤ 2 * subcellWidth n d lam w` satisfy the
threshold GIRG distance condition. -/
private theorem two_mul_subcellWidth_le_thresholdRadius {n lam w w₁ w₂ : ℝ} {d : ℕ}
    (hn : 0 < n) (hlam : 0 < lam) (hw : 0 < w) (hw₁ : w ≤ w₁) (hw₂ : w ≤ w₂) :
    2 * subcellWidth n d lam w ≤ thresholdRadius n d lam w₁ w₂ := by
  rw [subcellWidth, thresholdRadius_eq]
  have h1 : 2 * ((1 / 2 : ℝ) * (lam * w ^ 2 / n) ^ (1 / (d : ℝ))) =
      (lam * w ^ 2 / n) ^ (1 / (d : ℝ)) := by ring
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  refine div_le_div_of_nonneg_right ?_ hn.le
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hw₁ hw₂ hw.le (hw.le.trans hw₁)) hlam.le

/-- Any point `pts.2 i` satisfying `P` appears in `filterPointList P pts`. -/
private theorem exists_filterPointList_eq' {X : Type*} (P : X → Prop) (pts : PointList X)
    {i : Fin pts.1} (hi : P (pts.2 i)) :
    ∃ j : Fin (filterPointList P pts).1, (filterPointList P pts).2 j = pts.2 i := by
  classical
  let s : Finset (Fin pts.1) := Finset.univ.filter fun k ↦ P (pts.2 k)
  let j : Fin (filterPointList P pts).1 :=
    (s.orderIsoOfFin rfl).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨j, ?_⟩
  change pts.2 ((s.orderIsoOfFin rfl) j).1 = pts.2 i
  simp [j]

/-- The `(j)`-th complete sub-cell of width `Δw` inside `C`, when `m * Δw ≤ C.width`. -/
private def gridSubCell {d m : ℕ} (C : Cell d) (Δw : ℝ) (hΔw : 0 < Δw)
    (hm : (m : ℝ) * Δw ≤ C.width) (j : Fin d → Fin m) : Cell d where
  corner i := C.corner i + ((j i).1 : ℝ) * Δw
  width := Δw
  width_pos := hΔw
  corner_nonneg i := add_nonneg (C.corner_nonneg i) (mul_nonneg (Nat.cast_nonneg _) hΔw.le)
  corner_add_le_one i := by
    have hj : ((j i).1 + 1 : ℕ) ≤ m := (j i).2
    have hjr : (((j i).1 : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hj
    have hstep : ((j i).1 : ℝ) * Δw + Δw ≤ C.width := by
      calc ((j i).1 : ℝ) * Δw + Δw
          = (((j i).1 : ℝ) + 1) * Δw := by ring
        _ ≤ (m : ℝ) * Δw := mul_le_mul_of_nonneg_right hjr hΔw.le
        _ ≤ C.width := hm
    linarith [C.corner_add_le_one i]

/-- Every complete sub-cell `gridSubCell` is contained in `C.toSet`. -/
private theorem gridSubCell_subset {d m : ℕ} (C : Cell d) (Δw : ℝ) (hΔw : 0 < Δw)
    (hm : (m : ℝ) * Δw ≤ C.width) (j : Fin d → Fin m) :
    (gridSubCell C Δw hΔw hm j).toHalfOpenSet ⊆ C.toSet := by
  intro x hx
  rw [C.mem_toSet_iff]
  intro i
  rw [Cell.toHalfOpenSet_eq_pi] at hx
  have hxi : x i ∈ Set.Ico ((gridSubCell C Δw hΔw hm j).corner i)
      ((gridSubCell C Δw hΔw hm j).corner i + (gridSubCell C Δw hΔw hm j).width) :=
    hx i (Set.mem_univ i)
  dsimp [gridSubCell] at hxi
  have hj : (((j i).1 : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast (j i).2
  constructor
  · have : 0 ≤ ((j i).1 : ℝ) * Δw := mul_nonneg (Nat.cast_nonneg _) hΔw.le
    linarith [hxi.1]
  · have hle : ((j i).1 : ℝ) * Δw + Δw ≤ C.width := by
      calc ((j i).1 : ℝ) * Δw + Δw
          = (((j i).1 : ℝ) + 1) * Δw := by ring
        _ ≤ (m : ℝ) * Δw := mul_le_mul_of_nonneg_right hj hΔw.le
        _ ≤ C.width := hm
    linarith [hxi.2]

/-- Two points in the threshold graph on `pts'` with weights `≥ w` and distance `≤ 2 * Δw`
are reachable in one step (or equal). -/
private theorem reachable_of_dist_le_two_subcell {n lam w : ℝ} {d : ℕ}
    (hn : 0 < n) (hlam : 0 < lam) (hw : 0 < w)
    (pts' : PointList (VertexState d)) {a b : Fin pts'.1}
    (ha : w ≤ (pts'.2 a).2) (hb : w ≤ (pts'.2 b).2)
    (hdist : dist (pts'.2 a).1 (pts'.2 b).1 ≤ 2 * subcellWidth n d lam w) :
    (mkThresholdGraph n d lam pts').graph.Reachable a b := by
  by_cases hab : a = b
  · subst hab
    exact SimpleGraph.Reachable.refl a
  · refine SimpleGraph.Adj.reachable ?_
    change a ≠ b ∧ dist (pts'.2 a).1 (pts'.2 b).1 ≤
      thresholdRadius n d lam (pts'.2 a).2 (pts'.2 b).2
    exact ⟨hab, hdist.trans (two_mul_subcellWidth_le_thresholdRadius hn hlam hw ha hb)⟩

/-- Deterministic grid-connectivity criterion for Lemma 2: if every complete sub-cell
`gridSubCell C Δw ... j` contains at least one vertex of weight `≥ w`, then
`cellHeavySubgraph n d lam C w pts` is preconnected. -/
private theorem cellHeavySubgraph_preconnected_of_all_nonempty {n lam w : ℝ} {d m : ℕ}
    (hn : 0 < n) (hlam : 0 < lam) (hw : 0 < w)
    (C : Cell d) (hm_pos : 0 < m)
    (hm_le : (m : ℝ) * subcellWidth n d lam w ≤ C.width)
    (hm_lt : C.width < ((m : ℝ) + 1) * subcellWidth n d lam w)
    (pts : PointList (VertexState d))
    (hnonempty : ∀ j : Fin d → Fin m,
      ∃ i : Fin pts.1,
        (pts.2 i).1 ∈ (gridSubCell C (subcellWidth n d lam w)
          (subcellWidth_pos hn hlam hw d) hm_le j).toHalfOpenSet ∧
        w ≤ (pts.2 i).2) :
    (cellHeavySubgraph n d lam C w pts).graph.Preconnected := by
  classical
  set Δw := subcellWidth n d lam w
  have hΔw : 0 < Δw := subcellWidth_pos hn hlam hw d
  let P : VertexState d → Prop := fun v ↦ v.1 ∈ C.toSet ∧ w ≤ v.2
  let pts' := filterPointList P pts
  change (mkThresholdGraph n d lam pts').graph.Preconnected
  have hweight (a : Fin pts'.1) : w ≤ (pts'.2 a).2 := (filterPointList_mem P pts a).2
  have hrep_ex (j : Fin d → Fin m) :
      ∃ a : Fin pts'.1, (pts'.2 a).1 ∈ (gridSubCell C Δw hΔw hm_le j).toHalfOpenSet := by
    obtain ⟨i, hmem, hw'⟩ := hnonempty j
    have hPi : P (pts.2 i) := ⟨gridSubCell_subset C Δw hΔw hm_le j hmem, hw'⟩
    obtain ⟨a, ha⟩ := exists_filterPointList_eq' P pts hPi
    exact ⟨a, ha.symm ▸ hmem⟩
  choose rep hrep using hrep_ex
  have hadj_grid : ∀ j₁ j₂ : Fin d → Fin m,
      (∀ coord : Fin d, |((j₁ coord).1 : ℝ) - ((j₂ coord).1 : ℝ)| ≤ 1) →
      (mkThresholdGraph n d lam pts').graph.Reachable (rep j₁) (rep j₂) := by
    intro j₁ j₂ hclose
    refine reachable_of_dist_le_two_subcell hn hlam hw pts' (hweight _) (hweight _) ?_
    rw [dist_pi_le_iff (by positivity)]
    intro coord
    have h1 : (pts'.2 (rep j₁)).1 coord ∈
        Set.Ico ((gridSubCell C Δw hΔw hm_le j₁).corner coord)
          ((gridSubCell C Δw hΔw hm_le j₁).corner coord +
            (gridSubCell C Δw hΔw hm_le j₁).width) := by
      have hr := hrep j₁
      rw [Cell.toHalfOpenSet_eq_pi] at hr
      exact hr coord (Set.mem_univ coord)
    have h2 : (pts'.2 (rep j₂)).1 coord ∈
        Set.Ico ((gridSubCell C Δw hΔw hm_le j₂).corner coord)
          ((gridSubCell C Δw hΔw hm_le j₂).corner coord +
            (gridSubCell C Δw hΔw hm_le j₂).width) := by
      have hr := hrep j₂
      rw [Cell.toHalfOpenSet_eq_pi] at hr
      exact hr coord (Set.mem_univ coord)
    dsimp [gridSubCell] at h1 h2
    have hc := abs_le.mp (hclose coord)
    rw [Real.dist_eq, abs_le]
    change -(2 * Δw) ≤ _ ∧ _ ≤ 2 * Δw
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hc.1, hc.2, hΔw]
  let zeroIdx : Fin d → Fin m := fun _ ↦ ⟨0, hm_pos⟩
  have hreach_zero : ∀ j : Fin d → Fin m,
      (mkThresholdGraph n d lam pts').graph.Reachable (rep zeroIdx) (rep j) := by
    have haux : ∀ s : ℕ, ∀ j : Fin d → Fin m, (∑ coord : Fin d, (j coord).1) = s →
        (mkThresholdGraph n d lam pts').graph.Reachable (rep zeroIdx) (rep j) := by
      intro s
      induction s with
      | zero =>
        intro j hsum
        have hjeq : j = zeroIdx := by
          funext coord
          apply Fin.ext
          have h0 := Finset.sum_eq_zero_iff.mp hsum coord (Finset.mem_univ coord)
          exact h0
        rw [hjeq]
        exact SimpleGraph.Reachable.refl _
      | succ s ih =>
        intro j hsum
        have hex : ∃ coord : Fin d, 0 < (j coord).1 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ coord : Fin d, (j coord).1 = 0 :=
            Finset.sum_eq_zero fun coord _ ↦ Nat.eq_zero_of_le_zero (hall coord)
          omega
        obtain ⟨c₀, hc₀⟩ := hex
        let j' : Fin d → Fin m := Function.update j c₀ ⟨(j c₀).1 - 1, by omega⟩
        have hsum' : (∑ coord : Fin d, (j' coord).1) = s := by
          have hsplit1 := Finset.add_sum_erase Finset.univ (fun coord : Fin d ↦ (j coord).1)
            (Finset.mem_univ c₀)
          have hsplit2 := Finset.add_sum_erase Finset.univ (fun coord : Fin d ↦ (j' coord).1)
            (Finset.mem_univ c₀)
          have herase : ∑ coord ∈ Finset.univ.erase c₀, (j' coord).1 =
              ∑ coord ∈ Finset.univ.erase c₀, (j coord).1 := by
            refine Finset.sum_congr rfl fun coord hcoord ↦ ?_
            have hne : coord ≠ c₀ := Finset.ne_of_mem_erase hcoord
            simp [j', hne]
          have hj'c0 : (j' c₀).1 = (j c₀).1 - 1 := by simp [j']
          omega
        have hclose : ∀ coord : Fin d, |((j' coord).1 : ℝ) - ((j coord).1 : ℝ)| ≤ 1 := by
          intro coord
          by_cases hcc : coord = c₀
          · subst hcc
            have hj'c0 : (j' coord).1 = (j coord).1 - 1 := by simp [j']
            rw [hj'c0, Nat.cast_sub (by omega : 1 ≤ (j coord).1), Nat.cast_one]
            rw [abs_le]
            constructor <;> linarith
          · have : j' coord = j coord := by simp [j', hcc]
            rw [this, sub_self, abs_zero]
            norm_num
        exact (ih j' hsum').trans (hadj_grid j' j hclose)
    intro j
    exact haux (∑ coord : Fin d, (j coord).1) j rfl
  have hreach_any : ∀ a : Fin pts'.1,
      ∃ j : Fin d → Fin m, (mkThresholdGraph n d lam pts').graph.Reachable a (rep j) := by
    intro a
    have haC : (pts'.2 a).1 ∈ C.toSet := (filterPointList_mem P pts a).1
    let j : Fin d → Fin m := fun coord ↦
      ⟨min (Nat.floor (((pts'.2 a).1 coord - C.corner coord) / Δw)) (m - 1), by omega⟩
    refine ⟨j, reachable_of_dist_le_two_subcell hn hlam hw pts' (hweight a) (hweight (rep j)) ?_⟩
    rw [dist_pi_le_iff (by positivity)]
    intro coord
    have hxa := C.mem_toSet_iff.mp haC coord
    have hy : (pts'.2 (rep j)).1 coord ∈
        Set.Ico ((gridSubCell C Δw hΔw hm_le j).corner coord)
          ((gridSubCell C Δw hΔw hm_le j).corner coord +
            (gridSubCell C Δw hΔw hm_le j).width) := by
      have hr := hrep j
      rw [Cell.toHalfOpenSet_eq_pi] at hr
      exact hr coord (Set.mem_univ coord)
    dsimp [gridSubCell] at hy
    set q : ℕ := Nat.floor (((pts'.2 a).1 coord - C.corner coord) / Δw)
    have hq_nonneg : 0 ≤ ((pts'.2 a).1 coord - C.corner coord) / Δw :=
      div_nonneg (sub_nonneg.mpr hxa.1) hΔw.le
    have hq_lo : (q : ℝ) * Δw ≤ (pts'.2 a).1 coord - C.corner coord := by
      have := Nat.floor_le hq_nonneg
      exact (le_div_iff₀ hΔw).mp this
    have hq_hi : (pts'.2 a).1 coord - C.corner coord < ((q : ℝ) + 1) * Δw := by
      have := Nat.lt_floor_add_one (((pts'.2 a).1 coord - C.corner coord) / Δw)
      exact (div_lt_iff₀ hΔw).mp this
    have hq_le_m : q ≤ m := by
      have hdiv_lt : ((pts'.2 a).1 coord - C.corner coord) / Δw < (m : ℝ) + 1 := by
        rw [div_lt_iff₀ hΔw]
        linarith [hxa.2, hm_lt]
      have hfloor_lt : (q : ℝ) < (m : ℝ) + 1 := (Nat.floor_le hq_nonneg).trans_lt hdiv_lt
      have hnat_lt : q < m + 1 := by exact_mod_cast hfloor_lt
      omega
    rw [Real.dist_eq, abs_le]
    by_cases hqm : q ≤ m - 1
    · have hjc : ((j coord).1 : ℝ) = (q : ℝ) := by
        dsimp [j, q]
        exact_mod_cast min_eq_left hqm
      rw [hjc] at hy
      constructor <;> linarith [hy.1, hy.2]
    · have hqeq : q = m := by omega
      have hjc : ((j coord).1 : ℝ) = ((m - 1 : ℕ) : ℝ) := by
        dsimp [j, q]
        exact_mod_cast min_eq_right (by omega : m - 1 ≤ q)
      have hm1 : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        ring
      rw [hjc] at hy
      rw [hqeq] at hq_lo hq_hi
      have hm1' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hm1'] at hy
      constructor <;> nlinarith [hy.1, hy.2]
  intro a b
  obtain ⟨ja, hja⟩ := hreach_any a
  obtain ⟨jb, hjb⟩ := hreach_any b
  exact (hja.trans (hreach_zero ja).symm).trans ((hreach_zero jb).trans hjb.symm)

/-- Measurability of the connectedness event for `cellHeavySubgraph`. -/
@[measurability]
theorem measurableSet_cellHeavySubgraph_preconnected (n : ℝ) (d : ℕ) (lam : ℝ)
    (C : Cell d) (w : ℝ) :
    MeasurableSet {pts : PointList (VertexState d) |
      (cellHeavySubgraph n d lam C w pts).graph.Preconnected} := by
  have hP : MeasurableSet {v : VertexState d | v.1 ∈ C.toSet ∧ w ≤ v.2} :=
    (measurable_fst C.measurableSet_toSet).inter (measurableSet_le measurable_const measurable_snd)
  have hm : Measurable (cellHeavySubgraph n d lam C w) :=
    (measurable_mkThresholdGraph n d lam).comp (measurable_filterPointList hP)
  exact hm (MeasurableSet.of_discrete (s := {G : FiniteGraph | G.graph.Preconnected}))

/-- **Lemma 2** (, `main.tex:550-649`):
Let $G \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda)$ be a threshold GIRG, let $C$ be a cell of
side length $\Delta$, and let $w \ge 1$. Then the subgraph induced by vertices in $C$ of weight at
least $w$ is connected (`Preconnected`) with probability at least
$1 - \frac{(2 \Delta)^d}{\lambda w^2} \exp(-\frac{\lambda w^{3 - \tau}}{2^d}) n$. -/
theorem lemma_connected_core {n τ lam w : ℝ} {d : ℕ}
    (hd : 0 < d) (hτ : 1 < τ) (hlam : 0 < lam) (hn : 0 < n) (C : Cell d) (hw : 1 ≤ w) :
    1 - ((2 * C.width) ^ d / (lam * w ^ 2)) *
        Real.exp (-(lam * w ^ (3 - τ) / (2 : ℝ) ^ d)) * n ≤
      (poissonListLaw n.toNNReal (vertexLaw d τ)).real
        {pts : PointList (VertexState d) |
          (cellHeavySubgraph n d lam C w pts).graph.Preconnected} := by
  classical
  let _ := isProbabilityMeasure_weightMeasure hτ
  let _ := isProbabilityMeasure_vertexLaw d hτ
  have hwpos : 0 < w := lt_of_lt_of_le zero_lt_one hw
  set Δw := subcellWidth n d lam w
  have hΔw : 0 < Δw := subcellWidth_pos hn hlam hwpos d
  set m : ℕ := Nat.floor (C.width / Δw)
  set μ := poissonListLaw n.toNNReal (vertexLaw d τ)
  set E : Set (PointList (VertexState d)) :=
    {pts | (cellHeavySubgraph n d lam C w pts).graph.Preconnected}
  have hE_meas : MeasurableSet E := measurableSet_cellHeavySubgraph_preconnected n d lam C w
  by_cases hm0 : m = 0
  · have hC_lt : C.width < Δw := by
      have hlt := Nat.lt_floor_add_one (C.width / Δw)
      have hm0' : (m : ℝ) = 0 := by exact_mod_cast hm0
      rw [hm0', zero_add] at hlt
      exact (div_lt_one hΔw).mp hlt
    have hE_univ : E = Set.univ := by
      ext pts
      simp only [E, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      let P : VertexState d → Prop := fun v ↦ v.1 ∈ C.toSet ∧ w ≤ v.2
      let pts' := filterPointList P pts
      change (mkThresholdGraph n d lam pts').graph.Preconnected
      intro a b
      have ha := filterPointList_mem P pts a
      have hb := filterPointList_mem P pts b
      refine reachable_of_dist_le_two_subcell hn hlam hwpos pts' ha.2 hb.2 ?_
      have hdist := C.dist_le_width ha.1 hb.1
      linarith
    rw [hE_univ, measureReal_def, measure_univ, ENNReal.toReal_one]
    have hsub_nonneg :
        0 ≤ ((2 * C.width) ^ d / (lam * w ^ 2)) *
          Real.exp (-(lam * w ^ (3 - τ) / (2 : ℝ) ^ d)) * n := by
      have := C.width_pos.le
      positivity
    linarith
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_le : (m : ℝ) * Δw ≤ C.width :=
      (le_div_iff₀ hΔw).mp (Nat.floor_le (div_nonneg C.width_pos.le hΔw.le))
    have hm_lt : C.width < ((m : ℝ) + 1) * Δw :=
      (div_lt_iff₀ hΔw).mp (Nat.lt_floor_add_one (C.width / Δw))
    let SubReg (j : Fin d → Fin m) : Set (VertexState d) :=
      (gridSubCell C Δw hΔw hm_le j).toHalfOpenSet ×ˢ Set.Ici w
    have hSubReg_meas (j : Fin d → Fin m) : MeasurableSet (SubReg j) :=
      (gridSubCell C Δw hΔw hm_le j).measurableSet_toHalfOpenSet.prod measurableSet_Ici
    let Bad (j : Fin d → Fin m) : Set (PointList (VertexState d)) :=
      {pts | (filterPointList (fun v ↦ v ∈ SubReg j) pts).1 = 0}
    have hBad_meas (j : Fin d → Fin m) : MeasurableSet (Bad j) := by
      have hm_len : Measurable (fun pts : PointList (VertexState d) ↦ pts.1) :=
        measurable_from_pointList fun _ ↦ measurable_const
      exact (hm_len.comp (measurable_filterPointList (hSubReg_meas j))) (measurableSet_singleton 0)
    have hcompl_sub : Eᶜ ⊆ ⋃ j : Fin d → Fin m, Bad j := by
      intro pts hpts
      by_contra hnot
      rw [Set.mem_iUnion] at hnot
      push Not at hnot
      apply hpts
      refine cellHeavySubgraph_preconnected_of_all_nonempty hn hlam hwpos C hm_pos hm_le hm_lt
        pts fun j ↦ ?_
      have hjpos : 0 < (filterPointList (fun v ↦ v ∈ SubReg j) pts).1 :=
        Nat.pos_of_ne_zero (hnot j)
      let k₀ : Fin (filterPointList (fun v ↦ v ∈ SubReg j) pts).1 := ⟨0, hjpos⟩
      have hmem : pts.2 (filterIndexEmb (fun v ↦ v ∈ SubReg j) pts k₀) ∈ SubReg j := by
        rw [← filterPointList_apply (fun v ↦ v ∈ SubReg j) pts k₀]
        exact filterPointList_mem (fun v ↦ v ∈ SubReg j) pts k₀
      exact ⟨filterIndexEmb (fun v ↦ v ∈ SubReg j) pts k₀, hmem.1, hmem.2⟩
    have hBad_prob (j : Fin d → Fin m) :
        μ.real (Bad j) = Real.exp (-(lam * w ^ (3 - τ) / (2 : ℝ) ^ d)) := by
      have hm_len : Measurable (fun pts : PointList (VertexState d) ↦ pts.1) :=
        measurable_from_pointList fun _ ↦ measurable_const
      have hm_filt : Measurable (filterPointList (fun v : VertexState d ↦ v ∈ SubReg j)) :=
        measurable_filterPointList (hSubReg_meas j)
      have hmap : μ.map (fun pts ↦ (filterPointList (fun v ↦ v ∈ SubReg j) pts).1) =
          Po(n.toNNReal * (vertexLaw d τ (SubReg j)).toNNReal) := by
        have hcomp :
            (fun pts : PointList (VertexState d) ↦
              (filterPointList (fun v ↦ v ∈ SubReg j) pts).1) =
              (fun p : PointList (VertexState d) ↦ p.1) ∘
                filterPointList (fun v ↦ v ∈ SubReg j) := rfl
        rw [hcomp, ← Measure.map_map hm_len hm_filt,
          map_filterPointList_poissonListLaw n.toNNReal (vertexLaw d τ) (hSubReg_meas j),
          map_fst_poissonListLaw]
      have hpre : Bad j =
          (fun pts ↦ (filterPointList (fun v ↦ v ∈ SubReg j) pts).1) ⁻¹' {0} := rfl
      have hrate : ((n.toNNReal * (vertexLaw d τ (SubReg j)).toNNReal : ℝ≥0) : ℝ) =
          lam * w ^ (3 - τ) / (2 : ℝ) ^ d := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hn.le, ENNReal.coe_toNNReal_eq_toReal,
          vertexLaw_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
          boxUniform_cell_toHalfOpenSet, weightMeasure_Ici hτ hw]
        dsimp only [gridSubCell]
        rw [ENNReal.toReal_ofReal (pow_nonneg hΔw.le d),
          ENNReal.toReal_ofReal (Real.rpow_nonneg hwpos.le _)]
        rw [subcellWidth_pow hd hn hlam hwpos]
        have hpow : w ^ (2 : ℝ) * w ^ (-(τ - 1)) = w ^ (3 - τ) := by
          rw [← Real.rpow_add hwpos]
          congr 1
          ring
        have hsq : w ^ (2 : ℕ) = w ^ (2 : ℝ) := (Real.rpow_two w).symm
        rw [hsq]
        have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
        field_simp [hn.ne', h2d]
        exact hpow
      have hm_comp : Measurable (fun pts : PointList (VertexState d) ↦
          (filterPointList (fun v ↦ v ∈ SubReg j) pts).1) := hm_len.comp hm_filt
      rw [hpre, measureReal_def,
        ← Measure.map_apply hm_comp (measurableSet_singleton 0),
        hmap, ← measureReal_def, poissonMeasure_real_singleton, hrate]
      simp
    have hcompl_le :
        μ.real Eᶜ ≤ ((m : ℝ) ^ d) * Real.exp (-(lam * w ^ (3 - τ) / (2 : ℝ) ^ d)) := by
      have h1 : μ.real Eᶜ ≤ μ.real (⋃ j : Fin d → Fin m, Bad j) :=
        measureReal_mono hcompl_sub
      have h2 : μ.real (⋃ j : Fin d → Fin m, Bad j) ≤ ∑ j : Fin d → Fin m, μ.real (Bad j) := by
        rw [measureReal_def]
        have hu : μ (⋃ j : Fin d → Fin m, Bad j) ≤ ∑ j : Fin d → Fin m, μ (Bad j) := by
          simpa using measure_biUnion_finset_le (μ := μ) Finset.univ Bad
        have hfin : ∑ j : Fin d → Fin m, μ (Bad j) ≠ ∞ :=
          ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top μ (Bad j)
        calc (μ (⋃ j, Bad j)).toReal
            ≤ (∑ j : Fin d → Fin m, μ (Bad j)).toReal := ENNReal.toReal_mono hfin hu
          _ = ∑ j : Fin d → Fin m, (μ (Bad j)).toReal :=
              ENNReal.toReal_sum fun j _ ↦ measure_ne_top μ (Bad j)
      refine (h1.trans h2).trans_eq ?_
      simp_rw [hBad_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
    have hmd_le : (m : ℝ) ^ d ≤ ((2 * C.width) ^ d / (lam * w ^ 2)) * n := by
      have hm_div : (m : ℝ) ≤ C.width / Δw := (le_div_iff₀ hΔw).mpr hm_le
      calc (m : ℝ) ^ d
          ≤ (C.width / Δw) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_div d
        _ = C.width ^ d / Δw ^ d := div_pow _ _ _
        _ = C.width ^ d / (lam * w ^ 2 / ((2 : ℝ) ^ d * n)) := by
            rw [subcellWidth_pow hd hn hlam hwpos]
        _ = ((2 * C.width) ^ d / (lam * w ^ 2)) * n := by
            rw [mul_pow]
            have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
            have hlw : lam * w ^ 2 ≠ 0 := by positivity
            field_simp [hn.ne', h2d, hlw]
    have hprob_compl : μ.real Eᶜ = 1 - μ.real E := probReal_compl_eq_one_sub hE_meas
    have hbound :
        μ.real Eᶜ ≤ ((2 * C.width) ^ d / (lam * w ^ 2)) *
          Real.exp (-(lam * w ^ (3 - τ) / (2 : ℝ) ^ d)) * n := by
      calc μ.real Eᶜ
          ≤ (m : ℝ) ^ d * Real.exp (-(lam * w ^ (3 - τ) / (2 : ℝ) ^ d)) := hcompl_le
        _ ≤ (((2 * C.width) ^ d / (lam * w ^ 2)) * n) *
              Real.exp (-(lam * w ^ (3 - τ) / (2 : ℝ) ^ d)) :=
            mul_le_mul_of_nonneg_right hmd_le (Real.exp_pos _).le
        _ = ((2 * C.width) ^ d / (lam * w ^ 2)) *
              Real.exp (-(lam * w ^ (3 - τ) / (2 : ℝ) ^ d)) * n := by ring
    linarith

end Papers.arxiv_2306_09506
