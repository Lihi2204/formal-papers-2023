module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lech Duraj, Ross J. Kang, Hoang La, Jonathan Narboni, Filip Pokrývka, Clément Rambaud, and
Amadeus Reinald, "The χ-binding function of d-directional segment graphs", arXiv:2309.06072,
https://arxiv.org/abs/2309.06072v1 (published in Discrete & Computational Geometry, 2025,
https://doi.org/10.1007/s00454-025-00737-2). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_06072.Defs
public import Papers.arxiv_2309_06072.IntervalGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Upper Bounds for $d$-Directional Segment Graphs

This module proves the upper bounds for the $\chi$-binding function of $d$-directional segment
graphs (`d`-DIR):
1. Single-slope planar segment families are interval graphs, hence perfect ($\chi = \omega$) and
   bipartite (`2`-colorable) when triangle-free.
2. Every $d$-directional segment graph $G$ satisfies $\chi(G) \le d \omega(G)$.
3. Every $d$-directional segment graph $G$ with odd clique number $\omega(G)$ satisfies
   $\chi(G) \le d(\omega(G) - 1) + 1$, via the Kostochka–Nešetřil coloring of
   $\omega$-uncovered vertices on each slope fiber.
4. Combining both parities gives $\chi(G) \le \mathrm{chiBindingDir}\,d\,\omega(G)$ for every
   finite $d$-directional segment graph.

## Main declarations

* `Papers.arxiv_2309_06072.parallelIntervalRepr`: interval representation on $\mathbb{R}$ of a
  finite
  planar segment family, placing distinct supporting-line intercepts into disjoint shifted blocks.
* `Papers.arxiv_2309_06072.segmentCoveringFinset`: finset of vertices whose segments contain a
  point
  $p \in \mathbb{R}^2$.
* `segmentIntersectionGraph_eq_intervalIntersectionGraph_parallelIntervalRepr`:
  a single-slope planar segment intersection graph equals the interval intersection graph of
  `parallelIntervalRepr`.
* `Papers.arxiv_2309_06072.colorable_two_of_same_slope_of_cliqueFree_three` and
  `Papers.arxiv_2309_06072.exists_bipartition_of_same_slope_of_cliqueFree_three`: triangle-free
  single-slope
  planar segment families are `2`-colorable and admit an explicit bipartition.
* `Papers.arxiv_2309_06072.colorable_cliqueNum_of_same_slope` and
  `Papers.arxiv_2309_06072.chromaticNumber_eq_cliqueNum_of_same_slope`: perfection of finite
  single-slope
  planar segment families.
* `Papers.arxiv_2309_06072.colorable_mul_cliqueNum_of_isDirectionalSegmentGraph` and
  `Papers.arxiv_2309_06072.chromaticNumber_le_mul_cliqueNum_of_isDirectionalSegmentGraph`: general
  $d\omega$
  upper bound.
* `Papers.arxiv_2309_06072.colorable_odd_cliqueNum_of_isDirectionalSegmentGraph` and
  `Papers.arxiv_2309_06072.chromaticNumber_le_of_isDirectionalSegmentGraph_of_odd`: odd-$\omega$
  upper bound
  $d(\omega - 1) + 1$.
* `Papers.arxiv_2309_06072.colorable_chiBindingDir_of_isDirectionalSegmentGraph` and
  `Papers.arxiv_2309_06072.chromaticNumber_le_chiBindingDir_of_isDirectionalSegmentGraph`:
  combined upper bound
  for all clique numbers.
* `Papers.arxiv_2309_06072.witnessSegments_odd_upper_bound`: non-degenerate `2`-DIR witness with
  odd clique
  number `3` illustrating the odd-$\omega$ bound.

## Source correspondence

* Section 1 (single-slope interval graphs and the $d\omega$ bound) and Section 3 (bipartiteness
  of triangle-free single-slope segment families) of Duraj, Kang, La, Narboni, Pokrývka,
  Rambaud, and Reinald, *The $\chi$-binding function of $d$-directional segment graphs*
  (`arXiv:2309.06072`).
* Section 5:
  `Papers.arxiv_2309_06072.colorable_odd_cliqueNum_of_isDirectionalSegmentGraph`,
  `Papers.arxiv_2309_06072.chromaticNumber_le_of_isDirectionalSegmentGraph_of_odd`.
* Section 1 (, upper bound for all $\omega$):
  `Papers.arxiv_2309_06072.colorable_chiBindingDir_of_isDirectionalSegmentGraph`,
  `Papers.arxiv_2309_06072.chromaticNumber_le_chiBindingDir_of_isDirectionalSegmentGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06072

open SimpleGraph

/-! ### Single-slope planar segment families are interval graphs -/

section ParallelIntervals

/-- An interval representation of a finite planar segment family `f` on `ℝ`, obtained by shifting
the 1D projection `[(f v).projLo, (f v).projHi]` of each segment into a block indexed by its
supporting-line intercept `(f v).intercept`. When all segments share a common slope, the interval
intersection graph of `parallelIntervalRepr f` equals `segmentIntersectionGraph f`. -/
noncomputable def parallelIntervalRepr {V : Type*} [Fintype V] (f : V → PlaneSegment) :
    V → ClosedInterval := by
  classical
  let M : ℝ := (∑ v : V, (|(f v).projLo| + |(f v).projHi|)) + 1
  let intercepts : Finset ℝ := Finset.univ.image fun v ↦ (f v).intercept
  let idx : ℝ → ℕ := fun c ↦
    if hc : c ∈ intercepts then (Fintype.equivFin intercepts ⟨c, hc⟩).val else 0
  exact fun v ↦
    let shift : ℝ := (idx (f v).intercept : ℝ) * (3 * M)
    ⟨shift + (f v).projLo, shift + (f v).projHi, add_le_add le_rfl (f v).projLo_le_projHi⟩

private lemma parallelIntervalRepr_spec {V : Type*} [Fintype V] (f : V → PlaneSegment) :
    ∃ (M : ℝ) (idx : ℝ → ℕ), 0 < M ∧
      (∀ v, |(f v).projLo| < M ∧ |(f v).projHi| < M) ∧
      (∀ u v, idx (f u).intercept = idx (f v).intercept →
        (f u).intercept = (f v).intercept) ∧
      (∀ v, (parallelIntervalRepr f v).lo =
          (idx (f v).intercept : ℝ) * (3 * M) + (f v).projLo ∧
        (parallelIntervalRepr f v).hi =
          (idx (f v).intercept : ℝ) * (3 * M) + (f v).projHi) := by
  classical
  let M : ℝ := (∑ v : V, (|(f v).projLo| + |(f v).projHi|)) + 1
  let intercepts : Finset ℝ := Finset.univ.image fun v ↦ (f v).intercept
  let idx : ℝ → ℕ := fun c ↦
    if hc : c ∈ intercepts then (Fintype.equivFin intercepts ⟨c, hc⟩).val else 0
  refine ⟨M, idx, ?_, ?_, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ v : V, (|(f v).projLo| + |(f v).projHi|) :=
      Finset.sum_nonneg fun v _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp only [M]
    linarith
  · intro v
    have hle : |(f v).projLo| + |(f v).projHi| ≤
        ∑ u : V, (|(f u).projLo| + |(f u).projHi|) :=
      Finset.single_le_sum (f := fun u ↦ |(f u).projLo| + |(f u).projHi|)
        (fun u _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ v)
    have hlo : 0 ≤ |(f v).projLo| := abs_nonneg _
    have hhi : 0 ≤ |(f v).projHi| := abs_nonneg _
    dsimp only [M]
    exact ⟨by linarith, by linarith⟩
  · intro u v heq
    have hu : (f u).intercept ∈ intercepts := Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have hv : (f v).intercept ∈ intercepts := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    dsimp only [idx] at heq
    simp only [hu, hv, ↓reduceDIte] at heq
    have hfin : Fintype.equivFin intercepts ⟨(f u).intercept, hu⟩ =
        Fintype.equivFin intercepts ⟨(f v).intercept, hv⟩ := Fin.ext heq
    exact congrArg Subtype.val ((Fintype.equivFin intercepts).injective hfin)
  · intro v
    exact ⟨rfl, rfl⟩

private lemma intercept_eq_of_shifted_inter_nonempty {V : Type*} [Fintype V]
    (f : V → PlaneSegment) {u v : V}
    (h : ((parallelIntervalRepr f u).toSet ∩ (parallelIntervalRepr f v).toSet).Nonempty) :
    (f u).intercept = (f v).intercept := by
  obtain ⟨M, idx, hM, hbound, hinj, hrepr⟩ := parallelIntervalRepr_spec f
  obtain ⟨x, hxu, hxv⟩ := h
  rw [ClosedInterval.mem_toSet_iff, (hrepr u).1, (hrepr u).2] at hxu
  rw [ClosedInterval.mem_toSet_iff, (hrepr v).1, (hrepr v).2] at hxv
  have hu_lo : -M < (f u).projLo := (abs_lt.mp (hbound u).1).1
  have hu_hi : (f u).projHi < M := (abs_lt.mp (hbound u).2).2
  have hv_lo : -M < (f v).projLo := (abs_lt.mp (hbound v).1).1
  have hv_hi : (f v).projHi < M := (abs_lt.mp (hbound v).2).2
  have hidx : idx (f u).intercept = idx (f v).intercept := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsucc : (idx (f u).intercept : ℝ) + 1 ≤ (idx (f v).intercept : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith
    · have hsucc : (idx (f v).intercept : ℝ) + 1 ≤ (idx (f u).intercept : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith
  exact hinj u v hidx

private lemma onLine_of_slope_eq_of_intercept_eq {S₁ S₂ : PlaneSegment}
    (hs : S₁.slope = S₂.slope) (hi : S₁.intercept = S₂.intercept)
    {p : ℝ × ℝ} (hp : S₁.onLine p) : S₂.onLine p := by
  have h1 : (match S₁.slope with
      | none => p.1 = S₁.intercept
      | some m => p.2 - m * p.1 = S₁.intercept) := hp
  change match S₂.slope with
    | none => p.1 = S₂.intercept
    | some m => p.2 - m * p.1 = S₂.intercept
  rw [← hs, ← hi]
  exact h1

/-- A finite family of planar segments sharing a common slope has the same intersection graph as
its shifted 1D interval representation `parallelIntervalRepr f`. -/
theorem segmentIntersectionGraph_eq_intervalIntersectionGraph_parallelIntervalRepr
    {V : Type*} [Fintype V] {f : V → PlaneSegment} {s : Option ℝ}
    (hs : ∀ v, (f v).slope = s) :
    segmentIntersectionGraph f = intervalIntersectionGraph (parallelIntervalRepr f) := by
  obtain ⟨M, idx, _, _, _, hrepr⟩ := parallelIntervalRepr_spec f
  ext u v
  simp only [segmentIntersectionGraph_adj, intervalIntersectionGraph_adj, and_congr_right_iff]
  intro _
  have hsl : (f u).slope = (f v).slope := (hs u).trans (hs v).symm
  constructor
  · intro hinter
    have hi : (f u).intercept = (f v).intercept := by
      by_contra hne
      exact Set.not_disjoint_iff.mpr hinter
        (PlaneSegment.disjoint_of_slope_eq_of_intercept_ne hsl hne)
    obtain ⟨t, htu, htv⟩ :=
      (PlaneSegment.inter_nonempty_iff_of_slope_eq_of_intercept_eq hsl hi).mp hinter
    refine ⟨(idx (f u).intercept : ℝ) * (3 * M) + t, ?_, ?_⟩
    · rw [ClosedInterval.mem_toSet_iff, (hrepr u).1, (hrepr u).2]
      exact ⟨add_le_add le_rfl htu.1, add_le_add le_rfl htu.2⟩
    · rw [ClosedInterval.mem_toSet_iff, (hrepr v).1, (hrepr v).2, ← hi]
      exact ⟨add_le_add le_rfl htv.1, add_le_add le_rfl htv.2⟩
  · intro hinter
    have hi : (f u).intercept = (f v).intercept := intercept_eq_of_shifted_inter_nonempty f hinter
    obtain ⟨x, hxu, hxv⟩ := hinter
    rw [ClosedInterval.mem_toSet_iff, (hrepr u).1, (hrepr u).2] at hxu
    rw [ClosedInterval.mem_toSet_iff, (hrepr v).1, (hrepr v).2] at hxv
    set shift := (idx (f u).intercept : ℝ) * (3 * M)
    refine (PlaneSegment.inter_nonempty_iff_of_slope_eq_of_intercept_eq hsl hi).mpr
      ⟨x - shift, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← hi] at hxv
    exact ⟨by linarith, by linarith⟩

/-- The finset of vertices whose planar segments contain the point `p : ℝ × ℝ`. -/
noncomputable def segmentCoveringFinset {V : Type*} [Fintype V] (f : V → PlaneSegment)
    (p : ℝ × ℝ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ p ∈ (f v).toSet

@[simp]
lemma mem_segmentCoveringFinset {V : Type*} [Fintype V] (f : V → PlaneSegment)
    (p : ℝ × ℝ) (v : V) :
    v ∈ segmentCoveringFinset f p ↔ p ∈ (f v).toSet := by
  classical simp [segmentCoveringFinset]

lemma isClique_segmentCoveringFinset {V : Type*} [Fintype V] (f : V → PlaneSegment)
    (p : ℝ × ℝ) :
    (segmentIntersectionGraph f).IsClique (segmentCoveringFinset f p : Set V) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, mem_segmentCoveringFinset] at hu hv
  exact ⟨huv, p, hu, hv⟩

/-- For any point `p : ℝ × ℝ` and any single-slope family `f`, there exists a real point `x`
whose interval-covering finset in `parallelIntervalRepr f` has the exact same vertices as
`segmentCoveringFinset f p`. -/
lemma exists_coveringFinset_eq_segmentCoveringFinset {V : Type*} [Fintype V]
    {f : V → PlaneSegment} {s : Option ℝ} (hs : ∀ v, (f v).slope = s) (p : ℝ × ℝ) :
    ∃ x : ℝ, coveringFinset (parallelIntervalRepr f) x = segmentCoveringFinset f p := by
  obtain ⟨M, idx, hM, hbound, _, hrepr⟩ := parallelIntervalRepr_spec f
  by_cases hne : (segmentCoveringFinset f p).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    rw [mem_segmentCoveringFinset] at hv₀
    have hv₀_coord := (PlaneSegment.mem_toSet_iff_onLine_and_coord (f v₀) p).mp hv₀
    rw [hs v₀] at hv₀_coord
    set shift₀ := (idx (f v₀).intercept : ℝ) * (3 * M)
    set x := shift₀ + PlaneSegment.lineCoord s p
    have hx₀ : x ∈ (parallelIntervalRepr f v₀).toSet := by
      rw [ClosedInterval.mem_toSet_iff, (hrepr v₀).1, (hrepr v₀).2]
      exact ⟨add_le_add le_rfl hv₀_coord.2.1, add_le_add le_rfl hv₀_coord.2.2⟩
    refine ⟨x, ?_⟩
    ext v
    rw [mem_coveringFinset, mem_segmentCoveringFinset]
    constructor
    · intro hxv
      have hi : (f v₀).intercept = (f v).intercept :=
        intercept_eq_of_shifted_inter_nonempty f ⟨x, hx₀, hxv⟩
      rw [ClosedInterval.mem_toSet_iff, (hrepr v).1, (hrepr v).2, ← hi] at hxv
      have hcoord : PlaneSegment.lineCoord (f v).slope p ∈
          Set.Icc (f v).projLo (f v).projHi := by
        rw [hs v]
        exact ⟨by linarith [hxv.1], by linarith [hxv.2]⟩
      exact (PlaneSegment.mem_toSet_iff_onLine_and_coord (f v) p).mpr
        ⟨onLine_of_slope_eq_of_intercept_eq ((hs v₀).trans (hs v).symm) hi hv₀_coord.1, hcoord⟩
    · intro hpv
      have hi : (f v₀).intercept = (f v).intercept := by
        by_contra hne_i
        exact Set.not_disjoint_iff.mpr ⟨p, hv₀, hpv⟩
          (PlaneSegment.disjoint_of_slope_eq_of_intercept_ne ((hs v₀).trans (hs v).symm) hne_i)
      have hv_coord := (PlaneSegment.mem_toSet_iff_onLine_and_coord (f v) p).mp hpv
      rw [hs v] at hv_coord
      rw [ClosedInterval.mem_toSet_iff, (hrepr v).1, (hrepr v).2, ← hi]
      exact ⟨add_le_add le_rfl hv_coord.2.1, add_le_add le_rfl hv_coord.2.2⟩
  · refine ⟨-M, ?_⟩
    ext v
    rw [mem_coveringFinset, mem_segmentCoveringFinset]
    have hnot : p ∉ (f v).toSet := fun hv ↦ hne ⟨v, (mem_segmentCoveringFinset f p v).mpr hv⟩
    have hnotx : -M ∉ (parallelIntervalRepr f v).toSet := by
      rw [ClosedInterval.mem_toSet_iff, (hrepr v).1]
      rintro ⟨hlo_le, _⟩
      have hshift : 0 ≤ (idx (f v).intercept : ℝ) * (3 * M) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hlo : -M < (f v).projLo := (abs_lt.mp (hbound v).1).1
      linarith
    exact iff_of_false hnotx hnot

/-- If a vertex `v` in a single-slope family contains point `p` and is not `ω`-uncovered in
`parallelIntervalRepr f`, then `ω < 2 * (segmentCoveringFinset f p).card + 1`. -/
lemma lt_two_mul_card_segmentCoveringFinset_add_one_of_not_isUncovered
    {V : Type*} [Fintype V] {f : V → PlaneSegment} {s : Option ℝ}
    (hs : ∀ v, (f v).slope = s) {ω : ℕ} {v : V} {p : ℝ × ℝ}
    (hp : p ∈ (f v).toSet) (hunc : ¬ IsUncovered (parallelIntervalRepr f) ω v) :
    ω < 2 * (segmentCoveringFinset f p).card + 1 := by
  obtain ⟨x, hx⟩ := exists_coveringFinset_eq_segmentCoveringFinset hs p
  have hx_mem : x ∈ (parallelIntervalRepr f v).toSet := by
    rw [← mem_coveringFinset, hx, mem_segmentCoveringFinset]
    exact hp
  rw [isUncovered_iff] at hunc
  push Not at hunc
  have hlt := hunc x hx_mem
  rwa [hx] at hlt

/-- Every finite triangle-free family of planar segments sharing a common slope has a `2`-colorable
intersection graph. -/
theorem colorable_two_of_same_slope_of_cliqueFree_three {V : Type*} [Finite V]
    {f : V → PlaneSegment} {s : Option ℝ} (hs : ∀ v, (f v).slope = s)
    (hcf : (segmentIntersectionGraph f).CliqueFree 3) :
    (segmentIntersectionGraph f).Colorable 2 := by
  have := Fintype.ofFinite V
  rw [segmentIntersectionGraph_eq_intervalIntersectionGraph_parallelIntervalRepr hs] at hcf ⊢
  exact colorable_two_of_cliqueFree_three_intervalIntersectionGraph (parallelIntervalRepr f) hcf

/-- Every finite triangle-free family of planar segments sharing a common slope admits a
bipartition into two independent sets of pairwise disjoint segments. -/
theorem exists_bipartition_of_same_slope_of_cliqueFree_three {V : Type*} [Finite V]
    {f : V → PlaneSegment} {s : Option ℝ} (hs : ∀ v, (f v).slope = s)
    (hcf : (segmentIntersectionGraph f).CliqueFree 3) :
    ∃ side : V → Bool,
      (segmentIntersectionGraph f).IsIndepSet {v | side v = false} ∧
      (segmentIntersectionGraph f).IsIndepSet {v | side v = true} := by
  obtain ⟨φ⟩ := colorable_two_of_same_slope_of_cliqueFree_three hs hcf
  refine ⟨fun v ↦ decide (φ v = 1), ?_, ?_⟩
  · intro u hu v hv huv hadj
    simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not] at hu hv
    have h0u : φ u = 0 := by omega
    have h0v : φ v = 0 := by omega
    exact φ.valid hadj (h0u.trans h0v.symm)
  · intro u hu v hv huv hadj
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hu hv
    exact φ.valid hadj (hu.trans hv.symm)

/-- Every finite family of planar segments sharing a common slope is colorable in its clique
number of colors. -/
theorem colorable_cliqueNum_of_same_slope {V : Type*} [Finite V]
    {f : V → PlaneSegment} {s : Option ℝ} (hs : ∀ v, (f v).slope = s) :
    (segmentIntersectionGraph f).Colorable (segmentIntersectionGraph f).cliqueNum := by
  have := Fintype.ofFinite V
  rw [segmentIntersectionGraph_eq_intervalIntersectionGraph_parallelIntervalRepr hs]
  exact colorable_intervalIntersectionGraph_cliqueNum (parallelIntervalRepr f)

/-- Perfection of finite single-slope planar segment graphs: the chromatic number equals the
clique number. -/
theorem chromaticNumber_eq_cliqueNum_of_same_slope {V : Type*} [Finite V]
    {f : V → PlaneSegment} {s : Option ℝ} (hs : ∀ v, (f v).slope = s) :
    (segmentIntersectionGraph f).chromaticNumber = ((segmentIntersectionGraph f).cliqueNum : ℕ∞) :=
  le_antisymm (colorable_cliqueNum_of_same_slope hs).chromaticNumber_le cliqueNum_le_chromaticNumber

end ParallelIntervals

/-! ### General $d \omega$ and odd-$\omega$ upper bounds -/

section UpperBounds

private lemma induce_segmentIntersectionGraph {V : Type*} (f : V → PlaneSegment)
    (P : V → Prop) :
    (segmentIntersectionGraph f).induce {w : V | P w} =
      segmentIntersectionGraph (fun v : {w : V // P w} ↦ f v.1) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [segmentIntersectionGraph_adj, Subtype.mk.injEq]

private lemma congr_subtype_fn {α β γ : Type*} {P : α → β → Prop}
    (F : ∀ b : β, {a : α // P a b} → γ) {b₁ b₂ : β} (hb : b₁ = b₂)
    (a : α) (h₁ : P a b₁) (h₂ : P a b₂) :
    F b₁ ⟨a, h₁⟩ = F b₂ ⟨a, h₂⟩ := by
  subst hb
  rfl

private lemma exists_coloring_same_slope_avoiding_zero {V : Type*} [Fintype V]
    (f : V → PlaneSegment) {s : Option ℝ} (hs : ∀ v, (f v).slope = s)
    {ω : ℕ} (hω : (segmentIntersectionGraph f).cliqueNum ≤ ω) :
    ∃ φ : (segmentIntersectionGraph f).Coloring (Fin ω),
      ∀ v, IsUncovered (parallelIntervalRepr f) ω v → (φ v).val ≠ 0 := by
  have hGeq := segmentIntersectionGraph_eq_intervalIntersectionGraph_parallelIntervalRepr hs
  have hω' : (intervalIntersectionGraph (parallelIntervalRepr f)).cliqueNum ≤ ω := hGeq ▸ hω
  obtain ⟨φ, hφ⟩ := exists_coloring_avoiding_zero_on_isUncovered (parallelIntervalRepr f) hω'
  exact ⟨Coloring.mk (fun v ↦ φ v) fun {u v} huv ↦ φ.valid (hGeq ▸ huv), hφ⟩

/-- Every finite $d$-directional segment graph `G` is `(d * G.cliqueNum)`-colorable. -/
theorem colorable_mul_cliqueNum_of_isDirectionalSegmentGraph {V : Type*} [Finite V]
    {d : ℕ} {G : SimpleGraph V} (hG : IsDirectionalSegmentGraph d G) :
    G.Colorable (d * G.cliqueNum) := by
  classical
  obtain ⟨f, slopes, hcard, hmem, rfl⟩ := hG
  let ω := (segmentIntersectionGraph f).cliqueNum
  have hfiber : ∀ s : Option ℝ,
      ∃ φ : (segmentIntersectionGraph (fun v : {w : V // (f w).slope = s} ↦ f v.1)).Coloring
        (Fin ω), True := by
    intro s
    have hle : (segmentIntersectionGraph (fun v : {w : V // (f w).slope = s} ↦ f v.1)).cliqueNum
        ≤ ω := by
      rw [← induce_segmentIntersectionGraph f (fun w ↦ (f w).slope = s)]
      exact cliqueNum_induce_le _
    have hcl :=
      (colorable_cliqueNum_of_same_slope
        (f := fun v : {w : V // (f w).slope = s} ↦ f v.1) (s := s) fun v ↦ v.2).mono hle
    exact ⟨hcl.some, trivial⟩
  let φ : ∀ s : Option ℝ,
      (segmentIntersectionGraph (fun v : {w : V // (f w).slope = s} ↦ f v.1)).Coloring (Fin ω) :=
    fun s ↦ (hfiber s).choose
  let Φ : (segmentIntersectionGraph f).Coloring (slopes × Fin ω) :=
    Coloring.mk (fun v ↦ (⟨(f v).slope, hmem v⟩, φ (f v).slope ⟨v, rfl⟩)) fun {u v} huv heq ↦ by
      have hslope : (f u).slope = (f v).slope := congrArg (Subtype.val ∘ Prod.fst) heq
      have hcol : φ (f u).slope ⟨u, rfl⟩ = φ (f v).slope ⟨v, rfl⟩ := congrArg Prod.snd heq
      have hcol' : φ (f u).slope ⟨u, rfl⟩ = φ (f u).slope ⟨v, hslope.symm⟩ :=
        hcol.trans (congr_subtype_fn (fun s x ↦ φ s x) hslope.symm v rfl hslope.symm)
      have hadj_s : (segmentIntersectionGraph (fun w : {w : V // (f w).slope = (f u).slope} ↦
          f w.1)).Adj ⟨u, rfl⟩ ⟨v, hslope.symm⟩ := by
        rw [segmentIntersectionGraph_adj] at huv ⊢
        exact ⟨fun h ↦ huv.1 (congrArg Subtype.val h), huv.2⟩
      exact (φ (f u).slope).valid hadj_s hcol'
  have hcard_le : Fintype.card (slopes × Fin ω) ≤ d * ω := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact Nat.mul_le_mul_right ω hcard
  exact Φ.colorable.mono hcard_le

/-- Every finite $d$-directional segment graph `G` has chromatic number at most
`d * G.cliqueNum`. -/
theorem chromaticNumber_le_mul_cliqueNum_of_isDirectionalSegmentGraph {V : Type*} [Finite V]
    {d : ℕ} {G : SimpleGraph V} (hG : IsDirectionalSegmentGraph d G) :
    G.chromaticNumber ≤ ((d * G.cliqueNum : ℕ) : ℕ∞) :=
  (colorable_mul_cliqueNum_of_isDirectionalSegmentGraph hG).chromaticNumber_le

/-- Every finite $d$-directional segment graph `G` with odd clique number is
`(d * (G.cliqueNum - 1) + 1)`-colorable. -/
theorem colorable_odd_cliqueNum_of_isDirectionalSegmentGraph {V : Type*} [Finite V]
    {d : ℕ} {G : SimpleGraph V} (hG : IsDirectionalSegmentGraph d G) (hodd : Odd G.cliqueNum) :
    G.Colorable (d * (G.cliqueNum - 1) + 1) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, slopes, hcard, hmem, rfl⟩ := hG
  let ω := (segmentIntersectionGraph f).cliqueNum
  have hfiber : ∀ s : Option ℝ,
      ∃ φ : (segmentIntersectionGraph (fun v : {w : V // (f w).slope = s} ↦ f v.1)).Coloring
          (Fin ω),
        ∀ v : {w : V // (f w).slope = s},
          IsUncovered
            (parallelIntervalRepr (fun w : {w : V // (f w).slope = s} ↦ f w.1)) ω v →
            (φ v).val ≠ 0 := by
    intro s
    have hle : (segmentIntersectionGraph (fun v : {w : V // (f w).slope = s} ↦ f v.1)).cliqueNum
        ≤ ω := by
      rw [← induce_segmentIntersectionGraph f (fun w ↦ (f w).slope = s)]
      exact cliqueNum_induce_le _
    exact exists_coloring_same_slope_avoiding_zero
      (fun v : {w : V // (f w).slope = s} ↦ f v.1) (fun v ↦ v.2) hle
  let φ : ∀ s : Option ℝ,
      (segmentIntersectionGraph (fun v : {w : V // (f w).slope = s} ↦ f v.1)).Coloring
        (Fin ω) :=
    fun s ↦ (hfiber s).choose
  have hφ : ∀ (s : Option ℝ) (v : {w : V // (f w).slope = s}),
      IsUncovered (parallelIntervalRepr (fun w : {w : V // (f w).slope = s} ↦ f w.1)) ω v →
        (φ s v).val ≠ 0 :=
    fun s ↦ (hfiber s).choose_spec
  let colorFn : V → Option (slopes × Fin (ω - 1)) := fun v ↦
    let c := φ (f v).slope ⟨v, rfl⟩
    if hc : c.val = 0 then none
    else some (⟨(f v).slope, hmem v⟩, ⟨c.val - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hc)
      c.isLt⟩)
  let Φ : (segmentIntersectionGraph f).Coloring (Option (slopes × Fin (ω - 1))) :=
    Coloring.mk colorFn fun {u v} huv heq ↦ by
      dsimp only [colorFn] at heq
      set cu := φ (f u).slope ⟨u, rfl⟩
      set cv := φ (f v).slope ⟨v, rfl⟩
      by_cases hcu : cu.val = 0 <;> by_cases hcv : cv.val = 0
      · have hsne : (f u).slope ≠ (f v).slope := by
          intro hslope
          have hcol : cu = φ (f u).slope ⟨v, hslope.symm⟩ := by
            have hce : cu = cv := Fin.ext (hcu.trans hcv.symm)
            exact hce.trans
              (congr_subtype_fn (fun s x ↦ φ s x) hslope.symm v rfl hslope.symm)
          have hadj_s : (segmentIntersectionGraph (fun w : {w : V // (f w).slope = (f u).slope} ↦
              f w.1)).Adj ⟨u, rfl⟩ ⟨v, hslope.symm⟩ := by
            rw [segmentIntersectionGraph_adj] at huv ⊢
            exact ⟨fun h ↦ huv.1 (congrArg Subtype.val h), huv.2⟩
          exact (φ (f u).slope).valid hadj_s hcol
        obtain ⟨p, hpu, hpv⟩ := (segmentIntersectionGraph_adj.mp huv).2
        have hunc_u : ¬ IsUncovered
            (parallelIntervalRepr (fun w : {w : V // (f w).slope = (f u).slope} ↦ f w.1))
            ω ⟨u, rfl⟩ := fun h ↦ hφ (f u).slope ⟨u, rfl⟩ h hcu
        have hunc_v : ¬ IsUncovered
            (parallelIntervalRepr (fun w : {w : V // (f w).slope = (f v).slope} ↦ f w.1))
            ω ⟨v, rfl⟩ := fun h ↦ hφ (f v).slope ⟨v, rfl⟩ h hcv
        have hlt_u := lt_two_mul_card_segmentCoveringFinset_add_one_of_not_isUncovered
          (f := fun w : {w : V // (f w).slope = (f u).slope} ↦ f w.1) (fun w ↦ w.2) hpu hunc_u
        have hlt_v := lt_two_mul_card_segmentCoveringFinset_add_one_of_not_isUncovered
          (f := fun w : {w : V // (f w).slope = (f v).slope} ↦ f w.1) (fun w ↦ w.2) hpv hunc_v
        obtain ⟨k, hk⟩ := hodd
        change ω = 2 * k + 1 at hk
        let Au : Finset V :=
          (segmentCoveringFinset (fun w : {w : V // (f w).slope = (f u).slope} ↦ f w.1) p).image
            Subtype.val
        let Av : Finset V :=
          (segmentCoveringFinset (fun w : {w : V // (f w).slope = (f v).slope} ↦ f w.1) p).image
            Subtype.val
        have hAu_card : k + 1 ≤ Au.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective]
          omega
        have hAv_card : k + 1 ≤ Av.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective]
          omega
        have hdisj : Disjoint Au Av := by
          rw [Finset.disjoint_left]
          intro w hwu hwv
          obtain ⟨⟨w₁, hw₁⟩, _, rfl⟩ := Finset.mem_image.mp hwu
          obtain ⟨⟨w₂, hw₂⟩, _, hweq⟩ := Finset.mem_image.mp hwv
          dsimp only at hweq
          subst hweq
          exact hsne (hw₁.symm.trans hw₂)
        have hsub : Au ∪ Av ⊆ segmentCoveringFinset f p := by
          intro w hw
          rw [mem_segmentCoveringFinset]
          rcases Finset.mem_union.mp hw with hwu | hwv
          · obtain ⟨⟨w', _⟩, hw', rfl⟩ := Finset.mem_image.mp hwu
            rw [mem_segmentCoveringFinset] at hw'
            exact hw'
          · obtain ⟨⟨w', _⟩, hw', rfl⟩ := Finset.mem_image.mp hwv
            rw [mem_segmentCoveringFinset] at hw'
            exact hw'
        have hle_ω : (Au ∪ Av).card ≤ ω :=
          ((isClique_segmentCoveringFinset f p).subset
            (Finset.coe_subset.mpr hsub)).card_le_cliqueNum
        rw [Finset.card_union_of_disjoint hdisj] at hle_ω
        omega
      · simp [hcu, hcv] at heq
      · simp [hcu, hcv] at heq
      · simp only [hcu, ↓reduceDIte, hcv, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq,
          Fin.mk.injEq] at heq
        have hslope : (f u).slope = (f v).slope := heq.1
        have hval : cu.val = cv.val := by omega
        have hcol : φ (f u).slope ⟨u, rfl⟩ = φ (f u).slope ⟨v, hslope.symm⟩ :=
          (Fin.ext hval).trans
            (congr_subtype_fn (fun s x ↦ φ s x) hslope.symm v rfl hslope.symm)
        have hadj_s : (segmentIntersectionGraph (fun w : {w : V // (f w).slope = (f u).slope} ↦
            f w.1)).Adj ⟨u, rfl⟩ ⟨v, hslope.symm⟩ := by
          rw [segmentIntersectionGraph_adj] at huv ⊢
          exact ⟨fun h ↦ huv.1 (congrArg Subtype.val h), huv.2⟩
        exact (φ (f u).slope).valid hadj_s hcol
  have hcard_le : Fintype.card (Option (slopes × Fin (ω - 1))) ≤ d * (ω - 1) + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (ω - 1) hcard) 1
  exact Φ.colorable.mono hcard_le

/-- Every finite $d$-directional segment graph `G` with odd clique number has chromatic number
at most `d * (G.cliqueNum - 1) + 1`. -/
theorem chromaticNumber_le_of_isDirectionalSegmentGraph_of_odd {V : Type*} [Finite V]
    {d : ℕ} {G : SimpleGraph V} (hG : IsDirectionalSegmentGraph d G) (hodd : Odd G.cliqueNum) :
    G.chromaticNumber ≤ ((d * (G.cliqueNum - 1) + 1 : ℕ) : ℕ∞) :=
  (colorable_odd_cliqueNum_of_isDirectionalSegmentGraph hG hodd).chromaticNumber_le

/-- Every finite $d$-directional segment graph `G` is `(chiBindingDir d G.cliqueNum)`-colorable. -/
theorem colorable_chiBindingDir_of_isDirectionalSegmentGraph {V : Type*} [Finite V]
    {d : ℕ} {G : SimpleGraph V} (hG : IsDirectionalSegmentGraph d G) :
    G.Colorable (chiBindingDir d G.cliqueNum) := by
  rcases Nat.even_or_odd G.cliqueNum with heven | hodd
  · rw [chiBindingDir_even heven]
    exact colorable_mul_cliqueNum_of_isDirectionalSegmentGraph hG
  · rw [chiBindingDir_odd hodd]
    exact colorable_odd_cliqueNum_of_isDirectionalSegmentGraph hG hodd

/-- Every finite $d$-directional segment graph `G` has chromatic number at most
`chiBindingDir d G.cliqueNum`. -/
theorem chromaticNumber_le_chiBindingDir_of_isDirectionalSegmentGraph {V : Type*} [Finite V]
    {d : ℕ} {G : SimpleGraph V} (hG : IsDirectionalSegmentGraph d G) :
    G.chromaticNumber ≤ (chiBindingDir d G.cliqueNum : ℕ∞) :=
  (colorable_chiBindingDir_of_isDirectionalSegmentGraph hG).chromaticNumber_le

end UpperBounds

/-! ### Non-degenerate intended-domain witness -/

section Witness

/-- A concrete 5-segment `2`-DIR family with clique number `3` (neither complete nor
triangle-free), witnessing the hypotheses of
`colorable_odd_cliqueNum_of_isDirectionalSegmentGraph`. -/
def witnessSegments : Fin 5 → PlaneSegment
  | 0 => ⟨(0, 0), (2, 0)⟩
  | 1 => ⟨(1, 0), (3, 0)⟩
  | 2 => ⟨(0.5, -1), (0.5, 1)⟩
  | 3 => ⟨(1.5, -1), (1.5, 1)⟩
  | 4 => ⟨(2.5, -1), (2.5, 1)⟩

private lemma witnessSegments_mem_slopes (v : Fin 5) :
    (witnessSegments v).slope ∈ ({some (0 : ℝ), none} : Finset (Option ℝ)) := by
  fin_cases v
  · change (if (0 : ℝ) = 2 then none else some (((0 : ℝ) - 0) / (2 - 0))) ∈ _
    norm_num
  · change (if (1 : ℝ) = 3 then none else some (((0 : ℝ) - 0) / (3 - 1))) ∈ _
    norm_num
  · change (if (0.5 : ℝ) = 0.5 then none
      else some (((1 : ℝ) - (-1)) / (0.5 - 0.5))) ∈ _
    simp
  · change (if (1.5 : ℝ) = 1.5 then none
      else some (((1 : ℝ) - (-1)) / (1.5 - 1.5))) ∈ _
    simp
  · change (if (2.5 : ℝ) = 2.5 then none
      else some (((1 : ℝ) - (-1)) / (2.5 - 2.5))) ∈ _
    simp

private lemma witnessSegments_three_not_adj_234 :
    ∀ u v : Fin 5, 2 ≤ u.val → 2 ≤ v.val → u ≠ v →
      ¬ (segmentIntersectionGraph witnessSegments).Adj u v := by
  intro u v hu hv huv hadj
  obtain ⟨p, hpu, hpv⟩ := (segmentIntersectionGraph_adj.mp hadj).2
  rw [PlaneSegment.mem_toSet_iff] at hpu hpv
  obtain ⟨t₁, _, rfl⟩ := hpu
  obtain ⟨t₂, _, hpt⟩ := hpv
  have hfst := congrArg Prod.fst hpt
  fin_cases u <;> fin_cases v <;> simp_all [witnessSegments] <;> linarith

/-- On `witnessSegments`, the intersection graph lies in `2`-DIR, has odd clique number `3`, and
satisfies `colorable_odd_cliqueNum_of_isDirectionalSegmentGraph` (`5`-colorability). -/
theorem witnessSegments_odd_upper_bound :
    IsDirectionalSegmentGraph 2 (segmentIntersectionGraph witnessSegments) ∧
      (segmentIntersectionGraph witnessSegments).cliqueNum = 3 ∧
      Odd (segmentIntersectionGraph witnessSegments).cliqueNum ∧
      (segmentIntersectionGraph witnessSegments).Colorable 5 := by
  have hdir : IsDirectionalSegmentGraph 2 (segmentIntersectionGraph witnessSegments) :=
    ⟨witnessSegments, {some 0, none}, by decide, witnessSegments_mem_slopes, rfl⟩
  have hmem15 : ∀ w ∈ ({0, 1, 3} : Finset (Fin 5)),
      ((1.5, 0) : ℝ × ℝ) ∈ (witnessSegments w).toSet := by
    intro w hw
    fin_cases w <;> simp at hw <;> rw [PlaneSegment.mem_toSet_iff]
    · exact ⟨0.75, ⟨by norm_num, by norm_num⟩, by ext <;> norm_num [witnessSegments]⟩
    · exact ⟨0.25, ⟨by norm_num, by norm_num⟩, by ext <;> norm_num [witnessSegments]⟩
    · exact ⟨0.5, ⟨by norm_num, by norm_num⟩, by ext <;> norm_num [witnessSegments]⟩
  have hclq3 : (segmentIntersectionGraph witnessSegments).IsClique
      ({0, 1, 3} : Finset (Fin 5)) :=
    fun u hu v hv huv ↦ ⟨huv, (1.5, 0), hmem15 u hu, hmem15 v hv⟩
  have hge3 : 3 ≤ (segmentIntersectionGraph witnessSegments).cliqueNum := by
    simpa using hclq3.card_le_cliqueNum
  have hle3 : (segmentIntersectionGraph witnessSegments).cliqueNum ≤ 3 := by
    classical
    obtain ⟨K, hK⟩ := (segmentIntersectionGraph witnessSegments).exists_isNClique_cliqueNum
    rw [← hK.card_eq]
    have hlow : (K ∩ ({0, 1} : Finset (Fin 5))).card ≤ 2 :=
      (Finset.card_le_card (Finset.inter_subset_right)).trans (by decide)
    have hhi : (K ∩ ({2, 3, 4} : Finset (Fin 5))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra hne
      rw [Finset.mem_inter] at hu hv
      have hadj : (segmentIntersectionGraph witnessSegments).Adj u v := hK.isClique hu.1 hv.1 hne
      have hu2 : 2 ≤ u.val := by fin_cases u <;> simp at hu ⊢
      have hv2 : 2 ≤ v.val := by fin_cases v <;> simp at hv ⊢
      exact witnessSegments_three_not_adj_234 u v hu2 hv2 hne hadj
    have hpart : K ⊆ K ∩ ({0, 1} : Finset (Fin 5)) ∪ K ∩ ({2, 3, 4} : Finset (Fin 5)) := by
      intro u hu
      fin_cases u
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, by decide⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, by decide⟩)
    exact (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans (by omega))
  have hω : (segmentIntersectionGraph witnessSegments).cliqueNum = 3 := le_antisymm hle3 hge3
  have hodd : Odd (segmentIntersectionGraph witnessSegments).cliqueNum := by
    rw [hω]
    exact ⟨1, rfl⟩
  have hcol : (segmentIntersectionGraph witnessSegments).Colorable 5 := by
    simpa [hω] using colorable_odd_cliqueNum_of_isDirectionalSegmentGraph hdir hodd
  exact ⟨hdir, hω, hodd, hcol⟩

end Witness

end Papers.arxiv_2309_06072
