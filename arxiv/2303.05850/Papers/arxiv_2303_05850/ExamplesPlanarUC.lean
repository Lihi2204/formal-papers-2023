module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, Boyan Zlatanov, "On the UC
   and UC* properties and the existence of best proximity points in metric spaces",
   arXiv:2303.05850 (v2), https://arxiv.org/abs/2303.05850. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2303_05850.ConvexityCharacterization
public import Papers.arxiv_2303_05850.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2303_05850.ProximityTheorems

/-!
# Planar Examples of $UC$, $BUC$, and Non-$UC$ Pairs in $(\mathbb{R}^2, \|\cdot\|_p)$

This module formalizes the two-dimensional geometric examples from Sections 2 and 3 of Zhelinski
and Zlatanov (`arXiv:2303.05850v2`), illustrating how property $UC$ and property $BUC$ depend on
the geometry of the unit ball of $(\mathbb{R}^2, \|\cdot\|_p)$ ($p \in \{1, 2, \infty\}$), the
shape of the subsets, and their relative positioning.

## Main declarations

- `ex15SetA`, `ex15SetB`, `ex15SetC`: the diamond $A = \{|x| + |y| \le 1\}$ and squares
  $B = [2, 4] \times [-1, 1]$, $C = [5, 7] \times [-1, 1]$ from Example 15 (Figure 1), with
  `_def` and `mem_*_iff` API lemmas.
- `setDist_ex15_AB_l1`, `hasUC_ex15_AB_l1`: in $(\mathbb{R}^2, \|\cdot\|_1)$,
  $\mathrm{dist}(A, B) = 1$ and $(A, B)$ satisfies property $UC$.
- `setDist_ex15_BC_linfty`, `not_hasUC_ex15_BC_linfty`: in $(\mathbb{R}^2, \|\cdot\|_\infty)$,
  $\mathrm{dist}(B, C) = 1$ and $(B, C)$ fails property $UC$.
- `hasUC_ex15_BC_l2`: in the Euclidean plane $(\mathbb{R}^2, \|\cdot\|_2)$, $(B, C)$ satisfies
  property $UC$.
- `ex16SetA`, `ex16SetB`, `ex16SetC`: the closed unit disk $A$, square $B$, and half-disk/wedge
  $C$ from Example 16 (Figure 2), with `_def` and `mem_*_iff` API lemmas.
- `setDist_ex16_AB_linfty`, `hasUC_ex16_AB_linfty`, `setDist_ex16_BC_linfty`,
  `hasUC_ex16_CB_linfty`, `not_hasUC_ex16_BC_linfty`, `hasUC_ex16_BC_l2`: set distances and
  $UC$ / non-$UC$ results for Example 16 in $(\mathbb{R}^2, \|\cdot\|_\infty)$ and
  $(\mathbb{R}^2, \|\cdot\|_2)$.
- `ex28SetA`, `ex28SetB`, `setDist_ex28`, `convex_ex28SetA`, `hasUC_ex28_l2`,
  `not_hasUC_ex28_linfty`, `hasBUC_ex28_l2`, `hasBUC_ex28_linfty`: the shifted hyperbolic
  regions $A = \{x > 1, y \ge (x - 1)^{-1}\}$ and $B = \{x < 0, y \ge |x|^{-1}\}$ from
  Example 28, satisfying $\mathrm{dist}(A, B) = 1$, $UC$ and $BUC$ in $(\mathbb{R}^2, \|\cdot\|_2)$,
  failure of $UC$ in $(\mathbb{R}^2, \|\cdot\|_\infty)$, and $BUC$ in
  $(\mathbb{R}^2, \|\cdot\|_\infty)$.

## Source correspondence

- `Annual_FMI_Zhelinski-Zlatanov-revised.tex` (`arXiv:2303.05850v2`):
  - `\label{Example:15}` (Figure 1, lines 197–217): `ex15SetA`, `ex15SetB`, `ex15SetC`,
    `setDist_ex15_AB_l1`, `hasUC_ex15_AB_l1`, `setDist_ex15_BC_linfty`,
    `not_hasUC_ex15_BC_linfty`, `hasUC_ex15_BC_l2`.
  - `\label{Example:16}` (Figure 2, lines 225–238): `ex16SetA`, `ex16SetB`, `ex16SetC`,
    `setDist_ex16_AB_linfty`, `hasUC_ex16_AB_linfty`, `setDist_ex16_BC_linfty`,
    `hasUC_ex16_CB_linfty`, `not_hasUC_ex16_BC_linfty`, `hasUC_ex16_BC_l2`.
  - `\label{Example:28}` (lines 399–413): `ex28SetA`, `ex28SetB`, `setDist_ex28`,
    `convex_ex28SetA`, `hasUC_ex28_l2`, `not_hasUC_ex28_linfty`, `hasBUC_ex28_l2`,
    `hasBUC_ex28_linfty`.

## Source discrepancies

- In `\label{Example:16}` (line 237), the text asserts that $(B, C)$ satisfies property $UC$ in
  $X_\infty = (\mathbb{R}^2, \|\cdot\|_\infty)$ by analogy with $(A, B)$. Because the round
  boundary of $C$ faces the flat vertical edge $x = 4$ of $B$, minimizing sequences
  $(c_n, b_n) \in C \times B$ force $c_n \to (5, 0)$ (so $(C, B)$ has property $UC$, formalized
  in `hasUC_ex16_CB_linfty`), whereas $b_n$ can oscillate vertically on $\{4\} \times [-1, 1]$
  (witnessed by $x_n = (4, 1)$, $z_n = (4, -1)$, $y_n = (5, 0)$ in `not_hasUC_ex16_BC_linfty`).
-/

@[expose] public section

namespace Papers.arxiv_2303_05850

open Filter Metric Set
open scoped Topology ENNReal

section PlanarHelpers

private def mkPt (p : ℝ≥0∞) (x y : ℝ) : PiLp p (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp p ![x, y]

@[simp]
private lemma mkPt_ofLp_zero (p : ℝ≥0∞) (x y : ℝ) : (mkPt p x y).ofLp 0 = x := rfl

@[simp]
private lemma mkPt_ofLp_one (p : ℝ≥0∞) (x y : ℝ) : (mkPt p x y).ofLp 1 = y := rfl

private lemma norm_l1_eq (u : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    ‖u‖ = |u.ofLp 0| + |u.ofLp 1| := by
  have hpos : (0 : ℝ) < ((1 : ℝ≥0∞)).toReal := by norm_num
  rw [PiLp.norm_eq_sum hpos, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma dist_l1_eq (u v : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    dist u v = |u.ofLp 0 - v.ofLp 0| + |u.ofLp 1 - v.ofLp 1| := by
  rw [dist_eq_norm, norm_l1_eq]
  rfl

private lemma norm_linfty_eq (u : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    ‖u‖ = max |u.ofLp 0| |u.ofLp 1| := by
  rw [PiLp.norm_eq_ciSup]
  simp only [Real.norm_eq_abs]
  apply le_antisymm
  · exact ciSup_le fun i ↦ by fin_cases i <;> simp
  · exact max_le
      (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |u.ofLp i|)) 0)
      (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |u.ofLp i|)) 1)

private lemma dist_linfty_eq (u v : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    dist u v = max |u.ofLp 0 - v.ofLp 0| |u.ofLp 1 - v.ofLp 1| := by
  rw [dist_eq_norm, norm_linfty_eq]
  rfl

private lemma tendsto_mkPt_of_coords {p : ℝ≥0∞}
    {u : ℕ → PiLp p (fun _ : Fin 2 ↦ ℝ)} {x y : ℝ}
    (h0 : Tendsto (fun n ↦ (u n).ofLp 0) atTop (𝓝 x))
    (h1 : Tendsto (fun n ↦ (u n).ofLp 1) atTop (𝓝 y)) :
    Tendsto u atTop (𝓝 (mkPt p x y)) := by
  have hpi : Tendsto (fun n ↦ (u n).ofLp) atTop (𝓝 ![x, y]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  exact (PiLp.continuous_toLp p (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hpi

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℝ}
    (h : Tendsto (fun n ↦ (f n) ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsq : (f n) ^ 2 < ε ^ 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (f n))] using hN n hn
  rw [Real.dist_eq, sub_zero]
  nlinarith [abs_nonneg (f n), sq_abs (f n)]

end PlanarHelpers

section Example15

/-- The closed $\ell_1$-unit ball $A = \{(x, y) \in \mathbb{R}^2 : |x| + |y| \le 1\}$ in
Example 15 (Figure 1). -/
def ex15SetA (p : ℝ≥0∞) : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
  {u | |u.ofLp 0| + |u.ofLp 1| ≤ 1}

/-- Unfolding identity for `ex15SetA`. -/
theorem ex15SetA_def (p : ℝ≥0∞) :
    ex15SetA p = {u : PiLp p (fun _ : Fin 2 ↦ ℝ) | |u.ofLp 0| + |u.ofLp 1| ≤ 1} := rfl

/-- Membership characterization for `ex15SetA`. -/
@[simp]
theorem mem_ex15SetA_iff {p : ℝ≥0∞} {u : PiLp p (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ ex15SetA p ↔ |u.ofLp 0| + |u.ofLp 1| ≤ 1 := Iff.rfl

/-- The closed square $B = [2, 4] \times [-1, 1]$ in Example 15 (Figure 1). -/
def ex15SetB (p : ℝ≥0∞) : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
  {u | 2 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 4 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 1}

/-- Unfolding identity for `ex15SetB`. -/
theorem ex15SetB_def (p : ℝ≥0∞) :
    ex15SetB p = {u : PiLp p (fun _ : Fin 2 ↦ ℝ) |
      2 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 4 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 1} := rfl

/-- Membership characterization for `ex15SetB`. -/
@[simp]
theorem mem_ex15SetB_iff {p : ℝ≥0∞} {u : PiLp p (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ ex15SetB p ↔ 2 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 4 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 1 := Iff.rfl

/-- The closed square $C = [5, 7] \times [-1, 1]$ in Example 15 (Figure 1). -/
def ex15SetC (p : ℝ≥0∞) : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
  {u | 5 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 7 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 1}

/-- Unfolding identity for `ex15SetC`. -/
theorem ex15SetC_def (p : ℝ≥0∞) :
    ex15SetC p = {u : PiLp p (fun _ : Fin 2 ↦ ℝ) |
      5 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 7 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 1} := rfl

/-- Membership characterization for `ex15SetC`. -/
@[simp]
theorem mem_ex15SetC_iff {p : ℝ≥0∞} {u : PiLp p (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ ex15SetC p ↔ 5 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 7 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 1 := Iff.rfl

private lemma ex15SetA_nonempty (p : ℝ≥0∞) : (ex15SetA p).Nonempty :=
  ⟨mkPt p 1 0, by simp⟩

private lemma ex15SetB_nonempty (p : ℝ≥0∞) : (ex15SetB p).Nonempty :=
  ⟨mkPt p 2 0, by simp; norm_num⟩

private lemma ex15SetC_nonempty (p : ℝ≥0∞) : (ex15SetC p).Nonempty :=
  ⟨mkPt p 5 0, by simp; norm_num⟩

private lemma convex_ex15SetB (p : ℝ≥0∞) : Convex ℝ (ex15SetB p) := by
  rintro u ⟨hu0_lo, hu0_hi, hu1_lo, hu1_hi⟩ v ⟨hv0_lo, hv0_hi, hv1_lo, hv1_hi⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 2 ≤ a * u.ofLp 0 + b * v.ofLp 0
    nlinarith
  · change a * u.ofLp 0 + b * v.ofLp 0 ≤ 4
    nlinarith
  · change -1 ≤ a * u.ofLp 1 + b * v.ofLp 1
    nlinarith
  · change a * u.ofLp 1 + b * v.ofLp 1 ≤ 1
    nlinarith

/-- In $(\mathbb{R}^2, \|\cdot\|_1)$, the sets $A$ and $B$ of Example 15 satisfy
$\mathrm{dist}(A, B) = 1$. -/
theorem setDist_ex15_AB_l1 : setDist (ex15SetA 1) (ex15SetB 1) = 1 := by
  apply le_antisymm
  · have ha : mkPt 1 1 0 ∈ ex15SetA 1 := by simp
    have hb : mkPt 1 2 0 ∈ ex15SetB 1 := by simp; norm_num
    have hdist : dist (mkPt 1 1 0) (mkPt 1 2 0) = 1 := by
      rw [dist_l1_eq]
      norm_num
    exact (setDist_le_dist ha hb).trans_eq hdist
  · rw [le_setDist_iff (ex15SetA_nonempty 1) (ex15SetB_nonempty 1)]
    rintro a ha b ⟨hb0, -, -, -⟩
    rw [dist_l1_eq]
    have ha0 : a.ofLp 0 ≤ 1 := by
      linarith [le_abs_self (a.ofLp 0), abs_nonneg (a.ofLp 1),
        show |a.ofLp 0| + |a.ofLp 1| ≤ 1 from ha]
    linarith [neg_le_abs (a.ofLp 0 - b.ofLp 0), abs_nonneg (a.ofLp 1 - b.ofLp 1)]

private lemma tendsto_ex15SetA_l1_of_tendsto_dist {a b : ℕ → PiLp 1 (fun _ : Fin 2 ↦ ℝ)}
    (ha : ∀ n, a n ∈ ex15SetA 1) (hb : ∀ n, b n ∈ ex15SetB 1)
    (hlim : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 1)) :
    Tendsto a atTop (𝓝 (mkPt 1 1 0)) := by
  have ha0_le : ∀ n, (a n).ofLp 0 ≤ 1 := fun n ↦ by
    linarith [le_abs_self ((a n).ofLp 0), abs_nonneg ((a n).ofLp 1),
      show |(a n).ofLp 0| + |(a n).ofLp 1| ≤ 1 from ha n]
  have ha0_lim : Tendsto (fun n ↦ (a n).ofLp 0) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n ↦ 2 - dist (a n) (b n)) atTop (𝓝 1) := by
      convert tendsto_const_nhds.sub hlim using 2
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_) ha0_le
    rw [dist_l1_eq]
    obtain ⟨hb0, -, -, -⟩ := hb n
    linarith [neg_le_abs ((a n).ofLp 0 - (b n).ofLp 0), abs_nonneg ((a n).ofLp 1 - (b n).ofLp 1)]
  have ha1_abs_lim : Tendsto (fun n ↦ |(a n).ofLp 1|) atTop (𝓝 0) := by
    have hup : Tendsto (fun n ↦ 1 - |(a n).ofLp 0|) atTop (𝓝 0) := by
      convert tendsto_const_nhds.sub ha0_lim.abs using 2
      norm_num
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ abs_nonneg _)
      (fun n ↦ by linarith [show |(a n).ofLp 0| + |(a n).ofLp 1| ≤ 1 from ha n])
  exact tendsto_mkPt_of_coords ha0_lim
    (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using ha1_abs_lim))

/-- **Example 15 (part 1)**: in $(\mathbb{R}^2, \|\cdot\|_1)$, the ordered pair $(A, B)$
satisfies property $UC$. -/
theorem hasUC_ex15_AB_l1 : HasUC (ex15SetA 1) (ex15SetB 1) := by
  refine ⟨ex15SetA_nonempty 1, ex15SetB_nonempty 1, fun x z y hx hz hy hxy hzy ↦ ?_⟩
  rw [setDist_ex15_AB_l1] at hxy hzy
  have hx_lim := tendsto_ex15SetA_l1_of_tendsto_dist hx hy hxy
  have hz_lim := tendsto_ex15SetA_l1_of_tendsto_dist hz hy hzy
  simpa using hx_lim.dist hz_lim

/-- In $(\mathbb{R}^2, \|\cdot\|_\infty)$, the squares $B$ and $C$ of Example 15 satisfy
$\mathrm{dist}(B, C) = 1$. -/
theorem setDist_ex15_BC_linfty : setDist (ex15SetB ⊤) (ex15SetC ⊤) = 1 := by
  apply le_antisymm
  · have hb : mkPt ⊤ 4 0 ∈ ex15SetB ⊤ := by simp; norm_num
    have hc : mkPt ⊤ 5 0 ∈ ex15SetC ⊤ := by simp; norm_num
    have hdist : dist (mkPt ⊤ 4 0) (mkPt ⊤ 5 0) = 1 := by
      rw [dist_linfty_eq]
      norm_num
    exact (setDist_le_dist hb hc).trans_eq hdist
  · rw [le_setDist_iff (ex15SetB_nonempty ⊤) (ex15SetC_nonempty ⊤)]
    rintro b ⟨-, hb0, -, -⟩ c ⟨hc0, -, -, -⟩
    rw [dist_linfty_eq]
    exact le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _))

/-- **Example 15 (part 2)**: in $(\mathbb{R}^2, \|\cdot\|_\infty)$, the ordered pair $(B, C)$
fails property $UC$. -/
theorem not_hasUC_ex15_BC_linfty : ¬ HasUC (ex15SetB ⊤) (ex15SetC ⊤) := by
  rintro ⟨-, -, huc⟩
  let x : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ mkPt ⊤ 4 (1 / 2)
  let z : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ mkPt ⊤ 4 (-(1 / 2))
  let y : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ mkPt ⊤ 5 0
  have hx : ∀ n, x n ∈ ex15SetB ⊤ := fun _ ↦ by simp [x]; norm_num
  have hz : ∀ n, z n ∈ ex15SetB ⊤ := fun _ ↦ by simp [z]; norm_num
  have hy : ∀ n, y n ∈ ex15SetC ⊤ := fun _ ↦ by simp [y]; norm_num
  have hxy :
      Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (setDist (ex15SetB ⊤) (ex15SetC ⊤))) := by
    rw [setDist_ex15_BC_linfty]
    have hconst : (fun n ↦ dist (x n) (y n)) = fun _ ↦ (1 : ℝ) := by
      ext n
      rw [dist_linfty_eq]
      norm_num [x, y]
    rw [hconst]
    exact tendsto_const_nhds
  have hzy :
      Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist (ex15SetB ⊤) (ex15SetC ⊤))) := by
    rw [setDist_ex15_BC_linfty]
    have hconst : (fun n ↦ dist (z n) (y n)) = fun _ ↦ (1 : ℝ) := by
      ext n
      rw [dist_linfty_eq]
      norm_num [z, y]
    rw [hconst]
    exact tendsto_const_nhds
  have hxz := huc x z y hx hz hy hxy hzy
  have hconst : (fun n ↦ dist (x n) (z n)) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [dist_linfty_eq]
    norm_num [x, z]
  rw [hconst] at hxz
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hxz)

/-- **Example 15 (part 3)**: in the Euclidean plane $(\mathbb{R}^2, \|\cdot\|_2)$, the ordered
pair $(B, C)$ satisfies property $UC$. -/
theorem hasUC_ex15_BC_l2 : HasUC (ex15SetB 2) (ex15SetC 2) :=
  hasUC_of_uniformConvexSpace (ex15SetB_nonempty 2) (ex15SetC_nonempty 2) (convex_ex15SetB 2)

end Example15

section Example16

/-- The closed Euclidean unit disk $A = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}$ in
Example 16 (Figure 2). -/
def ex16SetA (p : ℝ≥0∞) : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
  {u | (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 ≤ 1}

/-- Unfolding identity for `ex16SetA`. -/
theorem ex16SetA_def (p : ℝ≥0∞) :
    ex16SetA p = {u : PiLp p (fun _ : Fin 2 ↦ ℝ) | (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 ≤ 1} := rfl

/-- Membership characterization for `ex16SetA`. -/
@[simp]
theorem mem_ex16SetA_iff {p : ℝ≥0∞} {u : PiLp p (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ ex16SetA p ↔ (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 ≤ 1 := Iff.rfl

/-- The closed square $B = [2, 4] \times [-1, 1]$ in Example 16 (Figure 2). -/
def ex16SetB (p : ℝ≥0∞) : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
  ex15SetB p

/-- Unfolding identity for `ex16SetB`. -/
theorem ex16SetB_def (p : ℝ≥0∞) :
    ex16SetB p = {u : PiLp p (fun _ : Fin 2 ↦ ℝ) |
      2 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 4 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 1} := rfl

/-- Membership characterization for `ex16SetB`. -/
@[simp]
theorem mem_ex16SetB_iff {p : ℝ≥0∞} {u : PiLp p (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ ex16SetB p ↔ 2 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 4 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 1 ≤ 1 := Iff.rfl

/-- The set $C$ in Example 16 (Figure 2), formed by joining the left half-disk
$\{5 \le x \le 6, (x - 6)^2 + y^2 \le 1\}$ with the triangle $\{6 \le x \le 7, |y| \le 7 - x\}$. -/
def ex16SetC (p : ℝ≥0∞) : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
  {u | (5 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 6 ∧ (u.ofLp 0 - 6) ^ 2 + (u.ofLp 1) ^ 2 ≤ 1) ∨
    (6 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 7 ∧ |u.ofLp 1| ≤ 7 - u.ofLp 0)}

/-- Unfolding identity for `ex16SetC`. -/
theorem ex16SetC_def (p : ℝ≥0∞) :
    ex16SetC p = {u : PiLp p (fun _ : Fin 2 ↦ ℝ) |
      (5 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 6 ∧ (u.ofLp 0 - 6) ^ 2 + (u.ofLp 1) ^ 2 ≤ 1) ∨
        (6 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 7 ∧ |u.ofLp 1| ≤ 7 - u.ofLp 0)} := rfl

/-- Membership characterization for `ex16SetC`. -/
@[simp]
theorem mem_ex16SetC_iff {p : ℝ≥0∞} {u : PiLp p (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ ex16SetC p ↔
      (5 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 6 ∧ (u.ofLp 0 - 6) ^ 2 + (u.ofLp 1) ^ 2 ≤ 1) ∨
        (6 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 7 ∧ |u.ofLp 1| ≤ 7 - u.ofLp 0) := Iff.rfl

private lemma ex16SetA_nonempty (p : ℝ≥0∞) : (ex16SetA p).Nonempty :=
  ⟨mkPt p 1 0, by simp⟩

private lemma ex16SetC_nonempty (p : ℝ≥0∞) : (ex16SetC p).Nonempty :=
  ⟨mkPt p 5 0, Or.inl (by simp; norm_num)⟩

/-- In $(\mathbb{R}^2, \|\cdot\|_\infty)$, the sets $A$ and $B$ of Example 16 satisfy
$\mathrm{dist}(A, B) = 1$. -/
theorem setDist_ex16_AB_linfty : setDist (ex16SetA ⊤) (ex16SetB ⊤) = 1 := by
  apply le_antisymm
  · have ha : mkPt ⊤ 1 0 ∈ ex16SetA ⊤ := by simp
    have hb : mkPt ⊤ 2 0 ∈ ex16SetB ⊤ := by simp; norm_num
    have hdist : dist (mkPt ⊤ 1 0) (mkPt ⊤ 2 0) = 1 := by
      rw [dist_linfty_eq]
      norm_num
    exact (setDist_le_dist ha hb).trans_eq hdist
  · rw [ex16SetB, le_setDist_iff (ex16SetA_nonempty ⊤) (ex15SetB_nonempty ⊤)]
    rintro a ha b ⟨hb0, -, -, -⟩
    rw [dist_linfty_eq]
    have ha0 : a.ofLp 0 ≤ 1 := by
      nlinarith [sq_nonneg (a.ofLp 1), show (a.ofLp 0) ^ 2 + (a.ofLp 1) ^ 2 ≤ 1 from ha]
    exact le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _))

private lemma tendsto_ex16SetA_linfty_of_tendsto_dist {a b : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)}
    (ha : ∀ n, a n ∈ ex16SetA ⊤) (hb : ∀ n, b n ∈ ex16SetB ⊤)
    (hlim : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 1)) :
    Tendsto a atTop (𝓝 (mkPt ⊤ 1 0)) := by
  have ha0_le : ∀ n, (a n).ofLp 0 ≤ 1 := fun n ↦ by
    nlinarith [sq_nonneg ((a n).ofLp 1), show ((a n).ofLp 0) ^ 2 + ((a n).ofLp 1) ^ 2 ≤ 1 from ha n]
  have ha0_lim : Tendsto (fun n ↦ (a n).ofLp 0) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n ↦ 2 - dist (a n) (b n)) atTop (𝓝 1) := by
      convert tendsto_const_nhds.sub hlim using 2
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_) ha0_le
    rw [dist_linfty_eq]
    obtain ⟨hb0, -, -, -⟩ := hb n
    linarith [neg_le_abs ((a n).ofLp 0 - (b n).ofLp 0),
      le_max_left |(a n).ofLp 0 - (b n).ofLp 0| |(a n).ofLp 1 - (b n).ofLp 1|]
  have ha1_sq_lim : Tendsto (fun n ↦ ((a n).ofLp 1) ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun n ↦ 1 - ((a n).ofLp 0) ^ 2) atTop (𝓝 0) := by
      convert tendsto_const_nhds.sub (ha0_lim.pow 2) using 2
      norm_num
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ sq_nonneg _)
      (fun n ↦ by linarith [show ((a n).ofLp 0) ^ 2 + ((a n).ofLp 1) ^ 2 ≤ 1 from ha n])
  exact tendsto_mkPt_of_coords ha0_lim (tendsto_zero_of_sq_tendsto_zero ha1_sq_lim)

/-- **Example 16 (part 1)**: in $(\mathbb{R}^2, \|\cdot\|_\infty)$, the ordered pair $(A, B)$
satisfies property $UC$. -/
theorem hasUC_ex16_AB_linfty : HasUC (ex16SetA ⊤) (ex16SetB ⊤) := by
  refine ⟨ex16SetA_nonempty ⊤, ex15SetB_nonempty ⊤, fun x z y hx hz hy hxy hzy ↦ ?_⟩
  rw [setDist_ex16_AB_linfty] at hxy hzy
  have hx_lim := tendsto_ex16SetA_linfty_of_tendsto_dist hx hy hxy
  have hz_lim := tendsto_ex16SetA_linfty_of_tendsto_dist hz hy hzy
  simpa using hx_lim.dist hz_lim

/-- In $(\mathbb{R}^2, \|\cdot\|_\infty)$, the sets $B$ and $C$ of Example 16 satisfy
$\mathrm{dist}(B, C) = 1$. -/
theorem setDist_ex16_BC_linfty : setDist (ex16SetB ⊤) (ex16SetC ⊤) = 1 := by
  apply le_antisymm
  · have hb : mkPt ⊤ 4 0 ∈ ex16SetB ⊤ := by simp; norm_num
    have hc : mkPt ⊤ 5 0 ∈ ex16SetC ⊤ := Or.inl (by simp; norm_num)
    have hdist : dist (mkPt ⊤ 4 0) (mkPt ⊤ 5 0) = 1 := by
      rw [dist_linfty_eq]
      norm_num
    exact (setDist_le_dist hb hc).trans_eq hdist
  · rw [ex16SetB, le_setDist_iff (ex15SetB_nonempty ⊤) (ex16SetC_nonempty ⊤)]
    rintro b ⟨-, hb0, -, -⟩ c (⟨hc0, -, -⟩ | ⟨hc0, -, -⟩) <;>
    · rw [dist_linfty_eq]
      exact le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _))

private lemma tendsto_ex16SetC_linfty_of_tendsto_dist {c b : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)}
    (hc : ∀ n, c n ∈ ex16SetC ⊤) (hb : ∀ n, b n ∈ ex16SetB ⊤)
    (hlim : Tendsto (fun n ↦ dist (c n) (b n)) atTop (𝓝 1)) :
    Tendsto c atTop (𝓝 (mkPt ⊤ 5 0)) := by
  have hc0_ge : ∀ n, 5 ≤ (c n).ofLp 0 := fun n ↦ by
    rcases hc n with ⟨hc0, -, -⟩ | ⟨hc0, -, -⟩ <;> linarith
  have hc0_lim : Tendsto (fun n ↦ (c n).ofLp 0) atTop (𝓝 5) := by
    have hup : Tendsto (fun n ↦ 4 + dist (c n) (b n)) atTop (𝓝 5) := by
      convert tendsto_const_nhds.add hlim using 2
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hc0_ge (fun n ↦ ?_)
    rw [dist_linfty_eq]
    obtain ⟨-, hb0, -, -⟩ := hb n
    linarith [le_abs_self ((c n).ofLp 0 - (b n).ofLp 0),
      le_max_left |(c n).ofLp 0 - (b n).ofLp 0| |(c n).ofLp 1 - (b n).ofLp 1|]
  have hc_disk : ∀ᶠ n in atTop, ((c n).ofLp 0 - 6) ^ 2 + ((c n).ofLp 1) ^ 2 ≤ 1 := by
    filter_upwards [hc0_lim.eventually (eventually_lt_nhds (by norm_num : (5 : ℝ) < 6))] with n hn
    rcases hc n with ⟨-, -, hdisk⟩ | ⟨hc0, -, -⟩
    · exact hdisk
    · exfalso; linarith
  have hc1_sq_lim : Tendsto (fun n ↦ ((c n).ofLp 1) ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun n ↦ 1 - ((c n).ofLp 0 - 6) ^ 2) atTop (𝓝 0) := by
      convert tendsto_const_nhds.sub ((hc0_lim.sub_const 6).pow 2) using 2
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n ↦ sq_nonneg _) ?_
    filter_upwards [hc_disk] with n hn
    linarith
  exact tendsto_mkPt_of_coords hc0_lim (tendsto_zero_of_sq_tendsto_zero hc1_sq_lim)

/-- **Example 16 (part 2, oriented pair $(C, B)$)**: in $(\mathbb{R}^2, \|\cdot\|_\infty)$, the
ordered pair $(C, B)$ satisfies property $UC$. -/
theorem hasUC_ex16_CB_linfty : HasUC (ex16SetC ⊤) (ex16SetB ⊤) := by
  refine ⟨ex16SetC_nonempty ⊤, ex15SetB_nonempty ⊤, fun x z y hx hz hy hxy hzy ↦ ?_⟩
  have hd : setDist (ex16SetC ⊤) (ex16SetB ⊤) = 1 :=
    (setDist_comm _ _).trans setDist_ex16_BC_linfty
  rw [hd] at hxy hzy
  have hx_lim := tendsto_ex16SetC_linfty_of_tendsto_dist hx hy hxy
  have hz_lim := tendsto_ex16SetC_linfty_of_tendsto_dist hz hy hzy
  simpa using hx_lim.dist hz_lim

/-- **Example 16 (counterexample to the misstated orientation $(B, C)$)**: in
$(\mathbb{R}^2, \|\cdot\|_\infty)$, the ordered pair $(B, C)$ fails property $UC$. -/
theorem not_hasUC_ex16_BC_linfty : ¬ HasUC (ex16SetB ⊤) (ex16SetC ⊤) := by
  rintro ⟨-, -, huc⟩
  let x : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ mkPt ⊤ 4 1
  let z : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ mkPt ⊤ 4 (-1)
  let y : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ mkPt ⊤ 5 0
  have hx : ∀ n, x n ∈ ex16SetB ⊤ := fun _ ↦ by simp [x]; norm_num
  have hz : ∀ n, z n ∈ ex16SetB ⊤ := fun _ ↦ by simp [z]; norm_num
  have hy : ∀ n, y n ∈ ex16SetC ⊤ := fun _ ↦ Or.inl (by simp [y]; norm_num)
  have hxy :
      Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (setDist (ex16SetB ⊤) (ex16SetC ⊤))) := by
    rw [setDist_ex16_BC_linfty]
    have hconst : (fun n ↦ dist (x n) (y n)) = fun _ ↦ (1 : ℝ) := by
      ext n
      rw [dist_linfty_eq]
      norm_num [x, y]
    rw [hconst]
    exact tendsto_const_nhds
  have hzy :
      Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist (ex16SetB ⊤) (ex16SetC ⊤))) := by
    rw [setDist_ex16_BC_linfty]
    have hconst : (fun n ↦ dist (z n) (y n)) = fun _ ↦ (1 : ℝ) := by
      ext n
      rw [dist_linfty_eq]
      norm_num [z, y]
    rw [hconst]
    exact tendsto_const_nhds
  have hxz := huc x z y hx hz hy hxy hzy
  have hconst : (fun n ↦ dist (x n) (z n)) = fun _ ↦ (2 : ℝ) := by
    ext n
    rw [dist_linfty_eq]
    norm_num [x, z]
  rw [hconst] at hxz
  exact (by norm_num : (2 : ℝ) ≠ 0) (tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) hxz)

/-- **Example 16 (part 3)**: in the Euclidean plane $(\mathbb{R}^2, \|\cdot\|_2)$, the ordered
pair $(B, C)$ satisfies property $UC$. -/
theorem hasUC_ex16_BC_l2 : HasUC (ex16SetB 2) (ex16SetC 2) :=
  hasUC_of_uniformConvexSpace (ex15SetB_nonempty 2) (ex16SetC_nonempty 2) (convex_ex15SetB 2)

end Example16

section Example28

/-- The shifted hyperbolic region
$A = \{(x, y) \in \mathbb{R}^2 : x > 1, y \ge (x - 1)^{-1}\}$ in Example 28. -/
def ex28SetA (p : ℝ≥0∞) : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
  {u | 1 < u.ofLp 0 ∧ (u.ofLp 0 - 1)⁻¹ ≤ u.ofLp 1}

/-- Unfolding identity for `ex28SetA`. -/
theorem ex28SetA_def (p : ℝ≥0∞) :
    ex28SetA p = {u : PiLp p (fun _ : Fin 2 ↦ ℝ) |
      1 < u.ofLp 0 ∧ (u.ofLp 0 - 1)⁻¹ ≤ u.ofLp 1} := rfl

/-- Membership characterization for `ex28SetA`. -/
@[simp]
theorem mem_ex28SetA_iff {p : ℝ≥0∞} {u : PiLp p (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ ex28SetA p ↔ 1 < u.ofLp 0 ∧ (u.ofLp 0 - 1)⁻¹ ≤ u.ofLp 1 := Iff.rfl

/-- The reflected hyperbolic region $B = \{(x, y) \in \mathbb{R}^2 : x < 0, y \ge |x|^{-1}\}$ in
Example 28. -/
def ex28SetB (p : ℝ≥0∞) : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
  {u | u.ofLp 0 < 0 ∧ |u.ofLp 0|⁻¹ ≤ u.ofLp 1}

/-- Unfolding identity for `ex28SetB`. -/
theorem ex28SetB_def (p : ℝ≥0∞) :
    ex28SetB p = {u : PiLp p (fun _ : Fin 2 ↦ ℝ) |
      u.ofLp 0 < 0 ∧ |u.ofLp 0|⁻¹ ≤ u.ofLp 1} := rfl

/-- Membership characterization for `ex28SetB`. -/
@[simp]
theorem mem_ex28SetB_iff {p : ℝ≥0∞} {u : PiLp p (fun _ : Fin 2 ↦ ℝ)} :
    u ∈ ex28SetB p ↔ u.ofLp 0 < 0 ∧ |u.ofLp 0|⁻¹ ≤ u.ofLp 1 := Iff.rfl

private lemma ex28SetA_nonempty (p : ℝ≥0∞) : (ex28SetA p).Nonempty :=
  ⟨mkPt p 2 1, by simp; norm_num⟩

private lemma ex28SetB_nonempty (p : ℝ≥0∞) : (ex28SetB p).Nonempty :=
  ⟨mkPt p (-1) 1, by simp⟩

private lemma norm_mkPt_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    ‖mkPt p t 0‖ = |t| := by
  by_cases hp : p = ⊤
  · subst hp
    rw [norm_linfty_eq]
    simp [abs_nonneg]
  · have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [PiLp.norm_eq_sum hp0, Fin.sum_univ_two]
    simp [mkPt, hp0.ne', Real.zero_rpow hp0.ne', ← Real.rpow_mul (abs_nonneg _)]

/-- **Example 28 (set distance)**: in $(\mathbb{R}^2, \|\cdot\|_p)$ for every $p \ge 1$ (in
particular $p = 2$ and $p = \infty$), $\mathrm{dist}(A, B) = 1$. -/
theorem setDist_ex28 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    setDist (ex28SetA p) (ex28SetB p) = 1 := by
  apply le_antisymm
  · let a : ℕ → PiLp p (fun _ : Fin 2 ↦ ℝ) :=
      fun n ↦ mkPt p (1 + 1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
    let b : ℕ → PiLp p (fun _ : Fin 2 ↦ ℝ) :=
      fun n ↦ mkPt p (-(1 / ((n : ℝ) + 1))) ((n : ℝ) + 1)
    have ha : ∀ n, a n ∈ ex28SetA p := fun n ↦ by
      dsimp [a]
      simp only [mem_ex28SetA_iff, mkPt_ofLp_zero, mkPt_ofLp_one]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith, by simp⟩
    have hb : ∀ n, b n ∈ ex28SetB p := fun n ↦ by
      dsimp [b]
      simp only [mem_ex28SetB_iff, mkPt_ofLp_zero, mkPt_ofLp_one]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨neg_lt_zero.mpr hinv_pos, ?_⟩
      simp [abs_of_pos hn_pos]
    have hdist_eq : ∀ n, dist (a n) (b n) = 1 + 2 / ((n : ℝ) + 1) := fun n ↦ by
      have hdiff : a n - b n = mkPt p (1 + 2 / ((n : ℝ) + 1)) 0 := by
        ext i
        fin_cases i
        · simp [a, b]
          ring
        · simp [a, b]
      have hpos : 0 ≤ 1 + 2 / ((n : ℝ) + 1) := by positivity
      rw [dist_eq_norm, hdiff, norm_mkPt_zero, abs_of_nonneg hpos]
    have hlim : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 1) := by
      simp_rw [hdist_eq]
      have h0 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
    exact setDist_le_of_tendsto ha hb hlim
  · rw [le_setDist_iff (ex28SetA_nonempty p) (ex28SetB_nonempty p)]
    rintro a ⟨ha0, -⟩ b ⟨hb0, -⟩
    have h1 : (1 : ℝ) ≤ |a.ofLp 0 - b.ofLp 0| :=
      le_trans (by linarith) (le_abs_self _)
    have h2 : |a.ofLp 0 - b.ofLp 0| ≤ ‖a - b‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) 0
    exact (h1.trans h2).trans_eq (dist_eq_norm a b).symm

/-- The shifted hyperbolic region $A$ of Example 28 is convex in $(\mathbb{R}^2, \|\cdot\|_p)$. -/
theorem convex_ex28SetA (p : ℝ≥0∞) : Convex ℝ (ex28SetA p) := by
  rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b ha hb hab
  rw [mem_ex28SetA_iff]
  have hw0 : (a • u + b • v).ofLp 0 = a * u.ofLp 0 + b * v.ofLp 0 := rfl
  have hw1 : (a • u + b • v).ofLp 1 = a * u.ofLp 1 + b * v.ofLp 1 := rfl
  rw [hw0, hw1]
  have hs : 0 < u.ofLp 0 - 1 := sub_pos.mpr hu0
  have ht : 0 < v.ofLp 0 - 1 := sub_pos.mpr hv0
  have hst : 0 < a * (u.ofLp 0 - 1) + b * (v.ofLp 0 - 1) := by
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using ht
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hlin : a * u.ofLp 0 + b * v.ofLp 0 - 1 = a * (u.ofLp 0 - 1) + b * (v.ofLp 0 - 1) := by
    calc a * u.ofLp 0 + b * v.ofLp 0 - 1
        = a * u.ofLp 0 + b * v.ofLp 0 - (a + b) := by rw [hab]
      _ = a * (u.ofLp 0 - 1) + b * (v.ofLp 0 - 1) := by ring
  refine ⟨by linarith, ?_⟩
  rw [hlin]
  set s : ℝ := u.ofLp 0 - 1
  set t : ℝ := v.ofLp 0 - 1
  have hinv_le : (a * s + b * t)⁻¹ ≤ a * s⁻¹ + b * t⁻¹ := by
    rw [← one_div, div_le_iff₀ hst]
    have hdiff : (a * s + b * t) * (a * t + b * s) - s * t = a * b * (s - t) ^ 2 := by
      calc (a * s + b * t) * (a * t + b * s) - s * t
          = (a * s + b * t) * (a * t + b * s) - (a + b) ^ 2 * (s * t) := by rw [hab]; ring
        _ = a * b * (s - t) ^ 2 := by ring
    have hnum : s * t ≤ (a * s + b * t) * (a * t + b * s) := by
      nlinarith [mul_nonneg ha hb, sq_nonneg (s - t)]
    have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hs ht).le
    rw [div_self (mul_pos hs ht).ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [hs.ne', ht.ne']
  exact hinv_le.trans (by nlinarith)

/-- **Example 28 (part 1)**: in the Euclidean plane $(\mathbb{R}^2, \|\cdot\|_2)$, the ordered
pair $(A, B)$ satisfies property $UC$. -/
theorem hasUC_ex28_l2 : HasUC (ex28SetA 2) (ex28SetB 2) :=
  hasUC_of_uniformConvexSpace (ex28SetA_nonempty 2) (ex28SetB_nonempty 2) (convex_ex28SetA 2)

/-- **Example 28 (part 2)**: in $(\mathbb{R}^2, \|\cdot\|_\infty)$, the ordered pair $(A, B)$
fails property $UC$. -/
theorem not_hasUC_ex28_linfty : ¬ HasUC (ex28SetA ⊤) (ex28SetB ⊤) := by
  rintro ⟨-, -, huc⟩
  let x : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
    fun n ↦ mkPt ⊤ (1 / ((n : ℝ) + 1) + 1) ((n : ℝ) + 1)
  let z : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
    fun n ↦ mkPt ⊤ (1 / ((n : ℝ) + 1) + 1) ((n : ℝ) + 2)
  let y : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
    fun n ↦ mkPt ⊤ (-(1 / ((n : ℝ) + 1))) ((n : ℝ) + 1)
  have hx : ∀ n, x n ∈ ex28SetA ⊤ := fun n ↦ by
    dsimp [x]
    simp only [mem_ex28SetA_iff, mkPt_ofLp_zero, mkPt_ofLp_one]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, by simp⟩
  have hz : ∀ n, z n ∈ ex28SetA ⊤ := fun n ↦ by
    dsimp [z]
    simp only [mem_ex28SetA_iff, mkPt_ofLp_zero, mkPt_ofLp_one]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨by linarith, ?_⟩
    simp only [add_sub_cancel_right, one_div, inv_inv]
    linarith
  have hy : ∀ n, y n ∈ ex28SetB ⊤ := fun n ↦ by
    dsimp [y]
    simp only [mem_ex28SetB_iff, mkPt_ofLp_zero, mkPt_ofLp_one]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨neg_lt_zero.mpr hinv_pos, ?_⟩
    simp [abs_of_pos hn_pos]
  have hlim_seq : Tendsto (fun n : ℕ ↦ 1 + 2 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
  have hxy : Tendsto (fun n ↦ dist (x n) (y n)) atTop
      (𝓝 (setDist (ex28SetA ⊤) (ex28SetB ⊤))) := by
    rw [setDist_ex28]
    have hdist : ∀ n, dist (x n) (y n) = 1 + 2 / ((n : ℝ) + 1) := fun n ↦ by
      rw [dist_linfty_eq]
      dsimp [x, y]
      simp only [sub_self, abs_zero]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h0 : 0 ≤ 1 / ((n : ℝ) + 1) + 1 - -(1 / ((n : ℝ) + 1)) := by linarith
      rw [abs_of_nonneg h0, max_eq_left h0]
      ring
    simp_rw [hdist]
    exact hlim_seq
  have hzy : Tendsto (fun n ↦ dist (z n) (y n)) atTop
      (𝓝 (setDist (ex28SetA ⊤) (ex28SetB ⊤))) := by
    rw [setDist_ex28]
    have hdist : ∀ n, dist (z n) (y n) = 1 + 2 / ((n : ℝ) + 1) := fun n ↦ by
      rw [dist_linfty_eq]
      dsimp [z, y]
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      have h0 : 1 ≤ 1 / ((n : ℝ) + 1) + 1 - -(1 / ((n : ℝ) + 1)) := by linarith
      have h1 : (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 := by ring
      rw [h1, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      ring
    simp_rw [hdist]
    exact hlim_seq
  have hxz := huc x z y hx hz hy hxy hzy
  have hconst : (fun n ↦ dist (x n) (z n)) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [dist_linfty_eq]
    dsimp [x, z]
    simp only [sub_self, abs_zero]
    have h1 : (n : ℝ) + 1 - ((n : ℝ) + 2) = -1 := by ring
    rw [h1]
    norm_num
  rw [hconst] at hxz
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hxz)

/-- **Example 28 ($BUC$ property in $\ell^2$)**: in $(\mathbb{R}^2, \|\cdot\|_2)$, the ordered
pair $(A, B)$ satisfies property $BUC$. -/
theorem hasBUC_ex28_l2 : HasBUC (ex28SetA 2) (ex28SetB 2) :=
  hasUC_ex28_l2.hasBUC

/-- **Example 28 ($BUC$ property in $\ell^\infty$)**: in $(\mathbb{R}^2, \|\cdot\|_\infty)$, the
ordered pair $(A, B)$ satisfies property $BUC$ vacuously because no bounded sequence in $A$ can
form a minimizing pair with a sequence in $B$. -/
theorem hasBUC_ex28_linfty : HasBUC (ex28SetA ⊤) (ex28SetB ⊤) := by
  refine ⟨ex28SetA_nonempty ⊤, ex28SetB_nonempty ⊤, fun x z y hx _ hy hbx _ hxy _ ↦ ?_⟩
  exfalso
  rw [setDist_ex28] at hxy
  obtain ⟨M, hM⟩ := isBounded_iff_subset_closedBall (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) |>.mp hbx
  let K : ℝ := max M 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hlower : ∀ n, 1 + K⁻¹ ≤ dist (x n) (y n) := fun n ↦ by
    have hnorm : ‖x n‖ ≤ M := mem_closedBall_zero_iff.mp (hM (mem_range_self n))
    have hx1_le : (x n).ofLp 1 ≤ K := by
      have h1 : (x n).ofLp 1 ≤ ‖x n‖ := by
        rw [norm_linfty_eq]
        exact (le_abs_self _).trans (le_max_right _ _)
      exact h1.trans (hnorm.trans (le_max_left M 1))
    obtain ⟨hx0, hxinv⟩ := mem_ex28SetA_iff.mp (hx n)
    obtain ⟨hy0, -⟩ := mem_ex28SetB_iff.mp (hy n)
    have hx0_sub_pos : 0 < (x n).ofLp 0 - 1 := sub_pos.mpr hx0
    have hk_le_x : K⁻¹ ≤ (x n).ofLp 0 - 1 :=
      (inv_le_comm₀ hx0_sub_pos hK_pos).mp (hxinv.trans hx1_le)
    rw [dist_linfty_eq]
    have hdiff : 1 + K⁻¹ ≤ (x n).ofLp 0 - (y n).ofLp 0 := by linarith
    exact hdiff.trans ((le_abs_self _).trans (le_max_left _ _))
  have hlim_ge : 1 + K⁻¹ ≤ 1 := ge_of_tendsto hxy (Eventually.of_forall hlower)
  have hK_inv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
  linarith

end Example28

end Papers.arxiv_2303_05850
