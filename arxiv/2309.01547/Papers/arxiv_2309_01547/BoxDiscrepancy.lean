module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Periodic Box Indicators, Point Discrepancies, and Sub-Torus Means

For a dimension $d \in \mathbb{N}$, a point $X = (x_1, \dots, x_d) \in \mathbb{R}^d$, and a box
size vector $Y = (y_1, \dots, y_d) \in \mathbb{K}^d = [0, 1]^d$, M. M. Skriganov defines the
$\mathbb{Z}^d$-periodic single-point discrepancy function
$$L(X, Y) = \chi(X, Y) - v(Y),$$
where $\chi(X, Y) = \prod_{j=1}^d \chi(x_j, y_j)$ is the indicator of the periodic box union
$\mathscr{B}(Y) = \bigcup_{m \in \mathbb{Z}^d} \prod_{j=1}^d [m_j, y_j + m_j)$ and
$v(Y) = \prod_{j=1}^d y_j$, together with the partial discrepancy functions
$L_J(X, Y) = \chi_J(X, Y) - v_J(Y)$ and their mean values $\lambda_J(X)$ over the unit cube and
sub-tori $\mathbb{T}^{|J|}$ for subsets $J \subseteq \{1, \dots, d\}$.

## Main declarations

* `Papers.arxiv_2309_01547.fractBoxInd`, `Papers.arxiv_2309_01547.periodicBoxUnion`,
  `Papers.arxiv_2309_01547.prod_fractBoxInd_eq_indicator_periodicBoxUnion`:
  one-dimensional periodic box indicator $\chi(x, y)$ and identification of its coordinatewise
  product with the indicator of $\mathscr{B}(Y)$ for $Y \in [0, 1]^d$.
* `Papers.arxiv_2309_01547.partialBoxInd`, `Papers.arxiv_2309_01547.boxInd`,
  `Papers.arxiv_2309_01547.partialBoxVol`, `Papers.arxiv_2309_01547.boxVol`,
  `Papers.arxiv_2309_01547.partialPointDiscrepancy`,
  `Papers.arxiv_2309_01547.pointDiscrepancy`: partial and full box indicators $\chi_J, \chi$,
  volumes $v_J, v$, and single-point discrepancies $L_J(X, Y), L(X, Y)$ with periodicity, bounds,
  and integrability on $[0, 1]^d$.
* `Papers.arxiv_2309_01547.partialPointMean`, `Papers.arxiv_2309_01547.pointMean`,
  `Papers.arxiv_2309_01547.partialPointMean_eq_prod_sub`,
  `Papers.arxiv_2309_01547.pointMean_eq_prod_sub`,
  `Papers.arxiv_2309_01547.partialPointMean_eq_subcube_integral`,
  `Papers.arxiv_2309_01547.partialPointMean_eq_subtorus_integral`:
  mean values $\lambda_J(X), \lambda(X)$, their closed-form product expressions, and their
  sub-cube and sub-torus integral representations.

## Source correspondence

Formalizes lines 120–194 of M. M. Skriganov, *Discrepancies and their means*, `arXiv:2309.01547v1`:
* `\label{eq:1}`, `\label{eq:2}` (lines 124–153): `fractBoxInd`, `periodicBoxUnion`,
  `prod_fractBoxInd_eq_indicator_periodicBoxUnion`, `boxInd`, `boxVol`, `pointDiscrepancy`.
* `\label{eq:4}` (lines 155–160): `pointMean`, `pointMean_eq_prod_sub`.
* `\label{eq:5}`, `\label{eq:6}` (lines 162–194): `partialBoxInd`, `partialBoxVol`,
  `partialPointDiscrepancy`, `partialPointDiscrepancy_empty`, `partialPointDiscrepancy_univ`,
  `partialPointDiscrepancy_congr`, `partialPointMean`, `partialPointMean_eq_prod_sub`,
  `partialPointMean_eq_subcube_integral`, `partialPointMean_eq_subtorus_integral`,
  `partialPointMean_empty`, `partialPointMean_univ`, `partialPointMean_congr`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 1. Periodic Box Indicators, Volumes, and Single-Point Discrepancies -/

/-- One-dimensional periodic box indicator $\chi(x, y)$, equal to $1$ if $\{x\} < y$ and $0$
otherwise. -/
noncomputable def fractBoxInd (x y : ℝ) : ℝ :=
  if Int.fract x < y then 1 else 0

/-- Unfolds `fractBoxInd` to its `if`-expression in terms of `Int.fract`. -/
theorem fractBoxInd_def (x y : ℝ) :
    fractBoxInd x y = if Int.fract x < y then 1 else 0 := rfl

/-- When $\{x\} < y$, `fractBoxInd x y` evaluates to $1$. -/
@[simp, grind =] theorem fractBoxInd_of_lt {x y : ℝ} (h : Int.fract x < y) :
    fractBoxInd x y = 1 := ite_eq_left h

/-- When $y \le \{x\}$, `fractBoxInd x y` evaluates to $0$. -/
@[simp, grind =] theorem fractBoxInd_of_le {x y : ℝ} (h : y ≤ Int.fract x) :
    fractBoxInd x y = 0 := ite_eq_right (not_lt.mpr h)

/-- Periodicity of `fractBoxInd` under integer shifts in the first variable. -/
@[simp] theorem fractBoxInd_add_intCast (x : ℝ) (m : ℤ) (y : ℝ) :
    fractBoxInd (x + m) y = fractBoxInd x y := by
  simp [fractBoxInd_def, Int.fract_add_intCast]

/-- `fractBoxInd` is nonnegative everywhere. -/
theorem fractBoxInd_nonneg (x y : ℝ) : 0 ≤ fractBoxInd x y := by
  rw [fractBoxInd_def]; split_ifs <;> norm_num

/-- `fractBoxInd` is bounded above by $1$ everywhere. -/
theorem fractBoxInd_le_one (x y : ℝ) : fractBoxInd x y ≤ 1 := by
  rw [fractBoxInd_def]; split_ifs <;> norm_num

/-- When $y \le 0$, `fractBoxInd x y` vanishes for every $x \in \mathbb{R}$. -/
@[simp] theorem fractBoxInd_of_nonpos {y : ℝ} (hy : y ≤ 0) (x : ℝ) :
    fractBoxInd x y = 0 :=
  fractBoxInd_of_le (hy.trans (Int.fract_nonneg x))

/-- When $1 \le y$, `fractBoxInd x y` equals $1$ for every $x \in \mathbb{R}$. -/
@[simp] theorem fractBoxInd_of_one_le {y : ℝ} (hy : 1 ≤ y) (x : ℝ) :
    fractBoxInd x y = 1 :=
  fractBoxInd_of_lt ((Int.fract_lt_one x).trans_le hy)

/-- Joint Borel measurability of `fractBoxInd` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop] theorem measurable_fractBoxInd :
    Measurable fun p : ℝ × ℝ ↦ fractBoxInd p.1 p.2 :=
  Measurable.ite (measurableSet_lt (measurable_fract.comp measurable_fst) measurable_snd)
    measurable_const measurable_const

/-- The $\mathbb{Z}^d$-periodic union of half-open boxes
$\mathscr{B}(Y) = \bigcup_{m \in \mathbb{Z}^d} \prod_{j=1}^d [m_j, y_j + m_j) \subseteq
\mathbb{R}^d$. -/
def periodicBoxUnion {d : ℕ} (Y : Fin d → ℝ) : Set (Fin d → ℝ) :=
  ⋃ m : Fin d → ℤ, Set.pi Set.univ fun j ↦ Set.Ico (m j : ℝ) (Y j + m j)

/-- Unfolds `periodicBoxUnion` as an indexed union over $\mathbb{Z}^d$. -/
theorem periodicBoxUnion_def {d : ℕ} (Y : Fin d → ℝ) :
    periodicBoxUnion Y =
      ⋃ m : Fin d → ℤ, Set.pi Set.univ fun j ↦ Set.Ico (m j : ℝ) (Y j + m j) := rfl

/-- Membership in `periodicBoxUnion Y` unfolded coordinatewise over integer shifts. -/
@[simp, grind =] theorem mem_periodicBoxUnion_iff {d : ℕ} {Y X : Fin d → ℝ} :
    X ∈ periodicBoxUnion Y ↔
      ∃ m : Fin d → ℤ, ∀ j : Fin d, X j ∈ Set.Ico (m j : ℝ) (Y j + m j) := by
  simp [periodicBoxUnion_def]

private lemma mem_periodicBoxUnion_iff_forall_fract_lt {d : ℕ} {Y : Fin d → ℝ}
    (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) (X : Fin d → ℝ) :
    X ∈ periodicBoxUnion Y ↔ ∀ j : Fin d, Int.fract (X j) < Y j := by
  rw [mem_periodicBoxUnion_iff]
  constructor
  · rintro ⟨m, hm⟩ j
    obtain ⟨hm1, hm2⟩ := hm j
    have hy1 : Y j ≤ 1 := hY.2 j
    have hfl : ⌊X j⌋ = m j := Int.floor_eq_iff.mpr ⟨hm1, by linarith⟩
    rw [Int.fract, hfl]
    linarith
  · intro h
    refine ⟨fun j ↦ ⌊X j⌋, fun j ↦ ⟨Int.floor_le (X j), ?_⟩⟩
    have hj := h j
    rw [Int.fract] at hj
    linarith

/-- For every $Y \in [0, 1]^d$ and $X \in \mathbb{R}^d$, the product
$\prod_{j=1}^d \chi(x_j, y_j)$ coincides with the indicator of $\mathscr{B}(Y)$ at $X$. -/
theorem prod_fractBoxInd_eq_indicator_periodicBoxUnion {d : ℕ} {Y : Fin d → ℝ}
    (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) (X : Fin d → ℝ) :
    (∏ j : Fin d, fractBoxInd (X j) (Y j)) = (periodicBoxUnion Y).indicator 1 X := by
  by_cases hX : X ∈ periodicBoxUnion Y
  · rw [Set.indicator_of_mem hX, Pi.one_apply]
    have hall := (mem_periodicBoxUnion_iff_forall_fract_lt hY X).mp hX
    exact Finset.prod_eq_one fun j _ ↦ fractBoxInd_of_lt (hall j)
  · rw [Set.indicator_of_notMem hX]
    have hnot : ¬ ∀ j : Fin d, Int.fract (X j) < Y j :=
      fun hall ↦ hX ((mem_periodicBoxUnion_iff_forall_fract_lt hY X).mpr hall)
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ j) (fractBoxInd_of_le hj)

/-- Partial periodic box indicator $\chi_J(X, Y) = \prod_{j \in J} \chi(x_j, y_j)$ associated to a
coordinate subset $J \subseteq \{0, \dots, d - 1\}$. -/
noncomputable def partialBoxInd {d : ℕ} (J : Finset (Fin d)) (X Y : Fin d → ℝ) : ℝ :=
  ∏ j ∈ J, fractBoxInd (X j) (Y j)

/-- Unfolds `partialBoxInd`. -/
theorem partialBoxInd_def {d : ℕ} (J : Finset (Fin d)) (X Y : Fin d → ℝ) :
    partialBoxInd J X Y = ∏ j ∈ J, fractBoxInd (X j) (Y j) := rfl

/-- Full periodic box indicator $\chi(X, Y) = \prod_{j=1}^d \chi(x_j, y_j)$. -/
noncomputable def boxInd {d : ℕ} (X Y : Fin d → ℝ) : ℝ :=
  partialBoxInd Finset.univ X Y

/-- Unfolds `boxInd` in terms of `partialBoxInd`. -/
theorem boxInd_def {d : ℕ} (X Y : Fin d → ℝ) :
    boxInd X Y = partialBoxInd Finset.univ X Y := rfl

/-- On the empty coordinate set, `partialBoxInd ∅ X Y` equals $1$. -/
@[simp, grind =] theorem partialBoxInd_empty {d : ℕ} (X Y : Fin d → ℝ) :
    partialBoxInd ∅ X Y = 1 := rfl

/-- On the full coordinate set, `partialBoxInd Finset.univ X Y` coincides with `boxInd X Y`. -/
@[simp, grind =] theorem partialBoxInd_univ {d : ℕ} (X Y : Fin d → ℝ) :
    partialBoxInd Finset.univ X Y = boxInd X Y := rfl

/-- `partialBoxInd` is nonnegative everywhere. -/
theorem partialBoxInd_nonneg {d : ℕ} (J : Finset (Fin d)) (X Y : Fin d → ℝ) :
    0 ≤ partialBoxInd J X Y :=
  Finset.prod_nonneg fun j _ ↦ fractBoxInd_nonneg (X j) (Y j)

/-- `partialBoxInd` is bounded above by $1$ everywhere. -/
theorem partialBoxInd_le_one {d : ℕ} (J : Finset (Fin d)) (X Y : Fin d → ℝ) :
    partialBoxInd J X Y ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ fractBoxInd_nonneg (X j) (Y j))
    fun j _ ↦ fractBoxInd_le_one (X j) (Y j)

/-- Partial box volume $v_J(Y) = \prod_{j \in J} y_j$ for a coordinate subset $J$. -/
def partialBoxVol {d : ℕ} (J : Finset (Fin d)) (Y : Fin d → ℝ) : ℝ :=
  ∏ j ∈ J, Y j

/-- Unfolds `partialBoxVol`. -/
theorem partialBoxVol_def {d : ℕ} (J : Finset (Fin d)) (Y : Fin d → ℝ) :
    partialBoxVol J Y = ∏ j ∈ J, Y j := rfl

/-- Full box volume $v(Y) = \prod_{j=1}^d y_j$. -/
def boxVol {d : ℕ} (Y : Fin d → ℝ) : ℝ :=
  partialBoxVol Finset.univ Y

/-- Unfolds `boxVol` in terms of `partialBoxVol`. -/
theorem boxVol_def {d : ℕ} (Y : Fin d → ℝ) :
    boxVol Y = partialBoxVol Finset.univ Y := rfl

/-- On the empty coordinate set, `partialBoxVol ∅ Y` equals $1$. -/
@[simp, grind =] theorem partialBoxVol_empty {d : ℕ} (Y : Fin d → ℝ) :
    partialBoxVol ∅ Y = 1 := rfl

/-- On the full coordinate set, `partialBoxVol Finset.univ Y` coincides with `boxVol Y`. -/
@[simp, grind =] theorem partialBoxVol_univ {d : ℕ} (Y : Fin d → ℝ) :
    partialBoxVol Finset.univ Y = boxVol Y := rfl

/-- Nonnegativity of `partialBoxVol J Y` for $Y \in [0, 1]^d$. -/
theorem partialBoxVol_nonneg {d : ℕ} (J : Finset (Fin d)) {Y : Fin d → ℝ}
    (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) : 0 ≤ partialBoxVol J Y :=
  Finset.prod_nonneg fun j _ ↦ hY.1 j

/-- Upper bound $v_J(Y) \le 1$ for $Y \in [0, 1]^d$. -/
theorem partialBoxVol_le_one {d : ℕ} (J : Finset (Fin d)) {Y : Fin d → ℝ}
    (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) : partialBoxVol J Y ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ hY.1 j) fun j _ ↦ hY.2 j

/-- Partial single-point discrepancy $L_J(X, Y) = \chi_J(X, Y) - v_J(Y)$. -/
noncomputable def partialPointDiscrepancy {d : ℕ} (J : Finset (Fin d)) (X Y : Fin d → ℝ) : ℝ :=
  partialBoxInd J X Y - partialBoxVol J Y

/-- Full single-point discrepancy $L(X, Y) = \chi(X, Y) - v(Y)$. -/
noncomputable def pointDiscrepancy {d : ℕ} (X Y : Fin d → ℝ) : ℝ :=
  boxInd X Y - boxVol Y

/-- Unfolds `partialPointDiscrepancy`. -/
theorem partialPointDiscrepancy_def {d : ℕ} (J : Finset (Fin d)) (X Y : Fin d → ℝ) :
    partialPointDiscrepancy J X Y = partialBoxInd J X Y - partialBoxVol J Y := rfl

/-- Unfolds `pointDiscrepancy`. -/
theorem pointDiscrepancy_def {d : ℕ} (X Y : Fin d → ℝ) :
    pointDiscrepancy X Y = boxInd X Y - boxVol Y := rfl

/-- On the full coordinate set, `partialPointDiscrepancy` coincides with `pointDiscrepancy`. -/
@[simp, grind =] theorem partialPointDiscrepancy_univ {d : ℕ} (X Y : Fin d → ℝ) :
    partialPointDiscrepancy Finset.univ X Y = pointDiscrepancy X Y := rfl

/-- On the empty coordinate set, `partialPointDiscrepancy ∅ X Y` vanishes identically. -/
@[simp, grind =] theorem partialPointDiscrepancy_empty {d : ℕ} (X Y : Fin d → ℝ) :
    partialPointDiscrepancy ∅ X Y = 0 := sub_self 1

/-- `partialPointDiscrepancy J X Y` depends only on the coordinates of $X$ and $Y$ in $J$. -/
theorem partialPointDiscrepancy_congr {d : ℕ} {J : Finset (Fin d)}
    {X₁ X₂ Y₁ Y₂ : Fin d → ℝ} (hX : ∀ j ∈ J, X₁ j = X₂ j) (hY : ∀ j ∈ J, Y₁ j = Y₂ j) :
    partialPointDiscrepancy J X₁ Y₁ = partialPointDiscrepancy J X₂ Y₂ := by
  rw [partialPointDiscrepancy_def, partialPointDiscrepancy_def, partialBoxInd_def,
    partialBoxInd_def, partialBoxVol_def, partialBoxVol_def]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ by rw [hX j hj, hY j hj]
  · exact Finset.prod_congr rfl fun j hj ↦ hY j hj

/-- $\mathbb{Z}^d$-periodicity of `partialPointDiscrepancy` in $X$. -/
@[simp] theorem partialPointDiscrepancy_add_intCast {d : ℕ} (J : Finset (Fin d))
    (X : Fin d → ℝ) (m : Fin d → ℤ) (Y : Fin d → ℝ) :
    partialPointDiscrepancy J (X + fun j ↦ (m j : ℝ)) Y = partialPointDiscrepancy J X Y := by
  simp [partialPointDiscrepancy_def, partialBoxInd_def]

/-- $\mathbb{Z}^d$-periodicity of `pointDiscrepancy` in $X$. -/
@[simp] theorem pointDiscrepancy_add_intCast {d : ℕ} (X : Fin d → ℝ) (m : Fin d → ℤ)
    (Y : Fin d → ℝ) :
    pointDiscrepancy (X + fun j ↦ (m j : ℝ)) Y = pointDiscrepancy X Y :=
  partialPointDiscrepancy_add_intCast Finset.univ X m Y

/-- Pointwise bound $|L_J(X, Y)| \le 1$ for $Y \in [0, 1]^d$. -/
theorem abs_partialPointDiscrepancy_le_one {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ)
    {Y : Fin d → ℝ} (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |partialPointDiscrepancy J X Y| ≤ 1 := by
  rw [partialPointDiscrepancy_def, abs_le]
  have h1 := partialBoxInd_nonneg J X Y
  have h2 := partialBoxInd_le_one J X Y
  have h3 := partialBoxVol_nonneg J hY
  have h4 := partialBoxVol_le_one J hY
  constructor <;> linarith

/-- Pointwise bound $|L(X, Y)| \le 1$ for $Y \in [0, 1]^d$. -/
theorem abs_pointDiscrepancy_le_one {d : ℕ} (X : Fin d → ℝ)
    {Y : Fin d → ℝ} (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |pointDiscrepancy X Y| ≤ 1 :=
  abs_partialPointDiscrepancy_le_one Finset.univ X hY

/-- Borel measurability of `partialBoxInd J X` in $Y$. -/
@[fun_prop] theorem measurable_partialBoxInd {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    Measurable (partialBoxInd J X) :=
  Finset.measurable_prod J fun j _ ↦
    measurable_fractBoxInd.comp (measurable_const.prodMk (measurable_pi_apply j))

/-- Borel measurability of `partialBoxVol J`. -/
@[fun_prop] theorem measurable_partialBoxVol {d : ℕ} (J : Finset (Fin d)) :
    Measurable (partialBoxVol J) :=
  Finset.measurable_prod J fun j _ ↦ measurable_pi_apply j

/-- Borel measurability of `partialPointDiscrepancy J X` in $Y$. -/
@[fun_prop] theorem measurable_partialPointDiscrepancy {d : ℕ} (J : Finset (Fin d))
    (X : Fin d → ℝ) : Measurable (partialPointDiscrepancy J X) :=
  (measurable_partialBoxInd J X).sub (measurable_partialBoxVol J)

/-- Borel measurability of `pointDiscrepancy X` in $Y$. -/
@[fun_prop] theorem measurable_pointDiscrepancy {d : ℕ} (X : Fin d → ℝ) :
    Measurable (pointDiscrepancy X) :=
  measurable_partialPointDiscrepancy Finset.univ X

private lemma pi_Icc_zero_one_eq_univ_pi (ι : Type*) :
    Set.Icc (0 : ι → ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
  ext y
  simp [Set.mem_Icc, Pi.le_def]

private lemma measurableSet_pi_Icc_zero_one (ι : Type*) [Countable ι] :
    MeasurableSet (Set.Icc (0 : ι → ℝ) 1) := by
  rw [pi_Icc_zero_one_eq_univ_pi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma restrict_Icc_zero_one_eq_pi (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (Set.Icc (0 : ι → ℝ) 1) =
      Measure.pi fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
  rw [pi_Icc_zero_one_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]

private lemma volume_Icc_zero_one_pi (ι : Type*) [Fintype ι] :
    volume (Set.Icc (0 : ι → ℝ) 1) = 1 := by
  rw [pi_Icc_zero_one_eq_univ_pi, volume_pi_pi]
  simp [Real.volume_Icc]

private lemma integrableOn_partialBoxInd {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    IntegrableOn (partialBoxInd J X) (Set.Icc (0 : Fin d → ℝ) 1) := by
  have hvol : volume (Set.Icc (0 : Fin d → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one_pi]; exact ENNReal.one_lt_top
  refine IntegrableOn.of_bound hvol (measurable_partialBoxInd J X).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_pi_Icc_zero_one (Fin d))] with Y _
  rw [Real.norm_eq_abs, abs_of_nonneg (partialBoxInd_nonneg J X Y)]
  exact partialBoxInd_le_one J X Y

private lemma integrableOn_partialBoxVol {d : ℕ} (J : Finset (Fin d)) :
    IntegrableOn (partialBoxVol J) (Set.Icc (0 : Fin d → ℝ) 1) := by
  have hvol : volume (Set.Icc (0 : Fin d → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one_pi]; exact ENNReal.one_lt_top
  refine IntegrableOn.of_bound hvol (measurable_partialBoxVol J).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_pi_Icc_zero_one (Fin d))] with Y hY
  rw [Real.norm_eq_abs, abs_of_nonneg (partialBoxVol_nonneg J hY)]
  exact partialBoxVol_le_one J hY

/-- Lebesgue integrability of $Y \mapsto L_J(X, Y)$ over the unit cube $[0, 1]^d$. -/
theorem integrableOn_partialPointDiscrepancy {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    IntegrableOn (partialPointDiscrepancy J X) (Set.Icc (0 : Fin d → ℝ) 1) :=
  (integrableOn_partialBoxInd J X).sub (integrableOn_partialBoxVol J)

/-- Lebesgue integrability of $Y \mapsto L(X, Y)$ over the unit cube $[0, 1]^d$. -/
theorem integrableOn_pointDiscrepancy {d : ℕ} (X : Fin d → ℝ) :
    IntegrableOn (pointDiscrepancy X) (Set.Icc (0 : Fin d → ℝ) 1) :=
  integrableOn_partialPointDiscrepancy Finset.univ X

/-! ### 2. Mean Values on Cubes and Sub-Tori -/

/-- Partial single-point discrepancy mean value
$\lambda_J(X) = \int_{[0, 1]^d} L_J(X, Y)\, dY$. -/
noncomputable def partialPointMean {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) : ℝ :=
  ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, partialPointDiscrepancy J X Y

/-- Full single-point discrepancy mean value
$\lambda(X) = \int_{[0, 1]^d} L(X, Y)\, dY$. -/
noncomputable def pointMean {d : ℕ} (X : Fin d → ℝ) : ℝ :=
  ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, pointDiscrepancy X Y

/-- Unfolds `partialPointMean`. -/
theorem partialPointMean_def {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    partialPointMean J X =
      ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, partialPointDiscrepancy J X Y := rfl

/-- Unfolds `pointMean`. -/
theorem pointMean_def {d : ℕ} (X : Fin d → ℝ) :
    pointMean X = ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, pointDiscrepancy X Y := rfl

/-- On the full coordinate set, `partialPointMean` coincides with `pointMean`. -/
@[simp, grind =] theorem partialPointMean_univ {d : ℕ} (X : Fin d → ℝ) :
    partialPointMean Finset.univ X = pointMean X := rfl

/-- On the empty coordinate set, `partialPointMean ∅ X` vanishes identically. -/
@[simp, grind =] theorem partialPointMean_empty {d : ℕ} (X : Fin d → ℝ) :
    partialPointMean ∅ X = 0 := by
  simp [partialPointMean_def]

private lemma integral_Icc_fractBoxInd (x : ℝ) :
    ∫ y in Set.Icc (0 : ℝ) 1, fractBoxInd x y = 1 - Int.fract x := by
  have hind : (fun y : ℝ ↦ fractBoxInd x y) =
      (Set.Ioi (Int.fract x)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    by_cases h : Int.fract x < y
    · simp [fractBoxInd_of_lt h, Set.mem_Ioi.mpr h]
    · simp [fractBoxInd_of_le (not_lt.mp h), h]
  have hinter : Set.Ioi (Int.fract x) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (Int.fract x) 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (Int.fract_nonneg x).trans h1.le, h2⟩
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hinter, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Int.fract_lt_one x).le)]

private lemma integral_Icc_id : ∫ y in Set.Icc (0 : ℝ) 1, y = (2 : ℝ)⁻¹ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

private lemma setIntegral_Icc_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) :
    ∫ y in Set.Icc (0 : ι → ℝ) 1, ∏ i : ι, f i (y i) =
      ∏ i : ι, ∫ t in Set.Icc (0 : ℝ) 1, f i t := by
  have : ∀ _ : ι, IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  rw [restrict_Icc_zero_one_eq_pi, integral_fintype_prod_eq_prod]

/-- Closed-form formula $\lambda_J(X) = \prod_{j \in J} (1 - \{x_j\}) - 2^{-|J|}$. -/
theorem partialPointMean_eq_prod_sub {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    partialPointMean J X =
      (∏ j ∈ J, (1 - Int.fract (X j))) - ((2 : ℝ) ^ J.card)⁻¹ := by
  classical
  rw [partialPointMean_def]
  have hsub : ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, partialPointDiscrepancy J X Y =
      (∫ Y in Set.Icc (0 : Fin d → ℝ) 1, partialBoxInd J X Y) -
        ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, partialBoxVol J Y :=
    integral_sub (integrableOn_partialBoxInd J X) (integrableOn_partialBoxVol J)
  rw [hsub]
  have hInd : (fun Y : Fin d → ℝ ↦ partialBoxInd J X Y) =
      fun Y ↦ ∏ j : Fin d, (if j ∈ J then fractBoxInd (X j) (Y j) else 1) := by
    ext Y
    simp [partialBoxInd_def, Finset.prod_ite_mem]
  have hVol : (fun Y : Fin d → ℝ ↦ partialBoxVol J Y) =
      fun Y ↦ ∏ j : Fin d, (if j ∈ J then Y j else 1) := by
    ext Y
    simp [partialBoxVol_def, Finset.prod_ite_mem]
  rw [hInd, setIntegral_Icc_pi_prod (fun j t ↦ if j ∈ J then fractBoxInd (X j) t else 1),
    hVol, setIntegral_Icc_pi_prod (fun j t ↦ if j ∈ J then t else 1)]
  congr 1
  · calc
      (∏ j : Fin d, ∫ t in Set.Icc (0 : ℝ) 1, if j ∈ J then fractBoxInd (X j) t else 1)
        = ∏ j : Fin d, if j ∈ J then 1 - Int.fract (X j) else 1 := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ J
          · simp [hj, integral_Icc_fractBoxInd]
          · simp [hj]
      _ = ∏ j ∈ J, (1 - Int.fract (X j)) := by
          simp [Finset.prod_ite_mem]
  · calc
      (∏ j : Fin d, ∫ t in Set.Icc (0 : ℝ) 1, if j ∈ J then t else 1)
        = ∏ j : Fin d, if j ∈ J then (2 : ℝ)⁻¹ else 1 := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ J
          · simp [hj, integral_Icc_id]
          · simp [hj]
      _ = ∏ _j ∈ J, (2 : ℝ)⁻¹ := by
          simp [Finset.prod_ite_mem]
      _ = ((2 : ℝ) ^ J.card)⁻¹ := by
          rw [Finset.prod_const, inv_pow]

/-- Closed-form formula $\lambda(X) = \prod_{j=1}^d (1 - \{x_j\}) - 2^{-d}$. -/
theorem pointMean_eq_prod_sub {d : ℕ} (X : Fin d → ℝ) :
    pointMean X = (∏ j : Fin d, (1 - Int.fract (X j))) - ((2 : ℝ) ^ d)⁻¹ := by
  simpa [pointMean_def] using partialPointMean_eq_prod_sub Finset.univ X

/-- Sub-cube integral representation of $\lambda_J(X)$ over $[0, 1]^J$. -/
theorem partialPointMean_eq_subcube_integral {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    partialPointMean J X =
      ∫ yJ in Set.Icc (0 : J → ℝ) 1,
        ((∏ j : J, fractBoxInd (X j.1) (yJ j)) - ∏ j : J, yJ j) := by
  have hvol : volume (Set.Icc (0 : J → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one_pi]; exact ENNReal.one_lt_top
  have hint1 : IntegrableOn (fun yJ : J → ℝ ↦ ∏ j : J, fractBoxInd (X j.1) (yJ j))
      (Set.Icc (0 : J → ℝ) 1) := by
    refine IntegrableOn.of_bound hvol
      (Finset.measurable_prod Finset.univ fun j _ ↦
        measurable_fractBoxInd.comp (measurable_const.prodMk (measurable_pi_apply j))
      ).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_pi_Icc_zero_one J)] with yJ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ fractBoxInd_nonneg _ _)]
    exact Finset.prod_le_one₀ (fun j _ ↦ fractBoxInd_nonneg _ _)
      fun j _ ↦ fractBoxInd_le_one _ _
  have hint2 : IntegrableOn (fun yJ : J → ℝ ↦ ∏ j : J, yJ j) (Set.Icc (0 : J → ℝ) 1) := by
    refine IntegrableOn.of_bound hvol
      (Finset.measurable_prod Finset.univ fun j _ ↦ measurable_pi_apply j).aestronglyMeasurable
      1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_pi_Icc_zero_one J)] with yJ hyJ
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hyJ.1 j)]
    exact Finset.prod_le_one₀ (fun j _ ↦ hyJ.1 j) fun j _ ↦ hyJ.2 j
  rw [integral_sub hint1 hint2,
    setIntegral_Icc_pi_prod (fun j : J ↦ fractBoxInd (X j.1)),
    setIntegral_Icc_pi_prod (fun _ : J ↦ fun t : ℝ ↦ t),
    partialPointMean_eq_prod_sub]
  congr 1
  · simp_rw [integral_Icc_fractBoxInd]
    exact (Finset.prod_coe_sort J fun j ↦ 1 - Int.fract (X j)).symm
  · simp_rw [integral_Icc_id, Finset.prod_const, Finset.card_univ, Fintype.card_coe, inv_pow]

private lemma integral_haarAddCircle_equivIco (g : ℝ → ℝ) :
    ∫ z : UnitAddCircle, g ((AddCircle.equivIco (1 : ℝ) 0 z).1 : ℝ) ∂AddCircle.haarAddCircle =
      ∫ y in Set.Icc (0 : ℝ) 1, g y := by
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
  have hIoc : Set.Ioc (0 : ℝ) (0 + 1) = Set.Ioc (0 : ℝ) 1 := by rw [zero_add]
  rw [hhaar, ← UnitAddCircle.integral_preimage 0, hIoc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hy' : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy.1.le, by simpa using hy.2⟩
  rw [AddCircle.equivIco_coe_eq hy']

/-- Sub-torus integral representation of $\lambda_J(X)$ over
$\mathbb{T}^J = (\mathbb{R}/\mathbb{Z})^J$ equipped with the product probability Haar measure. -/
theorem partialPointMean_eq_subtorus_integral {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    partialPointMean J X =
      ∫ z : UnitAddTorus J,
        ((∏ j : J, fractBoxInd (X j.1) ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ)) -
          ∏ j : J, ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ))
        ∂Measure.pi (fun _ : J ↦ AddCircle.haarAddCircle) := by
  have hφ_meas : Measurable fun z : UnitAddCircle ↦ ((AddCircle.equivIco (1 : ℝ) 0 z).1 : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hint1 : Integrable
      (fun z : UnitAddTorus J ↦
        ∏ j : J, fractBoxInd (X j.1) ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ))
      (Measure.pi fun _ : J ↦ AddCircle.haarAddCircle) := by
    have hm : Measurable fun z : UnitAddTorus J ↦
        ∏ j : J, fractBoxInd (X j.1) ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        measurable_fractBoxInd.comp (measurable_const.prodMk (hφ_meas.comp (measurable_pi_apply j)))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ fractBoxInd_nonneg _ _)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ fractBoxInd_nonneg _ _)
      fun _ _ ↦ fractBoxInd_le_one _ _
  have hint2 : Integrable
      (fun z : UnitAddTorus J ↦ ∏ j : J, ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ))
      (Measure.pi fun _ : J ↦ AddCircle.haarAddCircle) := by
    have hm : Measurable fun z : UnitAddTorus J ↦
        ∏ j : J, ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ hφ_meas.comp (measurable_pi_apply j)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (AddCircle.equivIco (1 : ℝ) 0 (z j)).2.1)]
    exact Finset.prod_le_one₀
      (fun j _ ↦ (AddCircle.equivIco (1 : ℝ) 0 (z j)).2.1)
      fun j _ ↦ by linarith [(AddCircle.equivIco (1 : ℝ) 0 (z j)).2.2]
  rw [integral_sub hint1 hint2,
    integral_fintype_prod_eq_prod
      (fun (j : J) (z : UnitAddCircle) ↦
        fractBoxInd (X j.1) ((AddCircle.equivIco (1 : ℝ) 0 z).1 : ℝ)),
    integral_fintype_prod_eq_prod
      (fun (_ : J) (z : UnitAddCircle) ↦ ((AddCircle.equivIco (1 : ℝ) 0 z).1 : ℝ)),
    partialPointMean_eq_prod_sub]
  congr 1
  · simp_rw [integral_haarAddCircle_equivIco, integral_Icc_fractBoxInd]
    exact (Finset.prod_coe_sort J fun j ↦ 1 - Int.fract (X j)).symm
  · rw [Finset.prod_congr rfl fun _ _ ↦ integral_haarAddCircle_equivIco (fun y ↦ y)]
    simp_rw [integral_Icc_id, Finset.prod_const, Finset.card_univ, Fintype.card_coe, inv_pow]

/-- `partialPointMean J X` depends only on the coordinates of $X$ in $J$. -/
theorem partialPointMean_congr {d : ℕ} {J : Finset (Fin d)} {X₁ X₂ : Fin d → ℝ}
    (hX : ∀ j ∈ J, X₁ j = X₂ j) :
    partialPointMean J X₁ = partialPointMean J X₂ := by
  rw [partialPointMean_eq_prod_sub, partialPointMean_eq_prod_sub]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [hX j hj]

/-- $\mathbb{Z}^d$-periodicity of `partialPointMean`. -/
@[simp] theorem partialPointMean_add_intCast {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ)
    (m : Fin d → ℤ) :
    partialPointMean J (X + fun j ↦ (m j : ℝ)) = partialPointMean J X := by
  simp [partialPointMean_eq_prod_sub, Int.fract_add_intCast]

/-- $\mathbb{Z}^d$-periodicity of `pointMean`. -/
@[simp] theorem pointMean_add_intCast {d : ℕ} (X : Fin d → ℝ) (m : Fin d → ℤ) :
    pointMean (X + fun j ↦ (m j : ℝ)) = pointMean X :=
  partialPointMean_add_intCast Finset.univ X m

/-- Uniform bound $|\lambda_J(X)| \le 1$ for all $J$ and $X \in \mathbb{R}^d$. -/
theorem abs_partialPointMean_le_one {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    |partialPointMean J X| ≤ 1 := by
  rw [partialPointMean_eq_prod_sub, abs_le]
  have hp0 : 0 ≤ ∏ j ∈ J, (1 - Int.fract (X j)) :=
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (Int.fract_lt_one (X j)).le
  have hp1 : (∏ j ∈ J, (1 - Int.fract (X j))) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (Int.fract_lt_one (X j)).le)
      fun j _ ↦ sub_le_self 1 (Int.fract_nonneg (X j))
  have h20 : (0 : ℝ) ≤ ((2 : ℝ) ^ J.card)⁻¹ := by positivity
  have h21 : ((2 : ℝ) ^ J.card)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  constructor <;> linarith


end Papers.arxiv_2309_01547
