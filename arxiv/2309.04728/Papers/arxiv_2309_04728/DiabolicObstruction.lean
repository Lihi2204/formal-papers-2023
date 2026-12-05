module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Diabolic Composition Obstruction for Echo Consistency

This module formalizes the one-dimensional two-mode switching counterexample from Section 2.3 of
Peter Ashwin and Andrea Ceni, *"Transitions in echo index and dependence on input repetitions"*,
`arXiv:2309.04728`.

## Main declarations

- `diabolicOsc`, `diabolicBase`, `diabolicInterval`, `diabolicF0`, `diabolicF1`: the continuous
  base map $f : \mathbb{R} \to \mathbb{R}$ built from $F(x) = x + x^2 \sin(\pi / x)$ on $(-1, 1)$
  with slope $1/2$ tails on $|x| \ge 1$, and the shifted switching maps $f_0(x) = f(x) + 1$ and
  $f_1(x) = f(x - 1)$ on the invariant compact interval $[-2, 4]$.
- `eq_three_of_mem_diabolicInterval_of_diabolicF0_eq`, `hasDerivAt_diabolicF0_three`,
  `tendsto_iterate_diabolicF0`: $f_0$ has a unique globally attracting hyperbolic fixed point
  $x_0 = 3$ in $[-2, 4]$ with derivative $1/2$.
- `eq_neg_two_of_mem_diabolicInterval_of_diabolicF1_eq`, `hasDerivAt_diabolicF1_neg_two`,
  `tendsto_iterate_diabolicF1`: $f_1$ has a unique globally attracting hyperbolic fixed point
  $x_1 = -2$ in $[-2, 4]$ with derivative $1/2$.
- `unique_entireAttractorSeq_of_unique_attractor`: when each mode has a single local attractor,
  every bi-infinite input sequence admits a unique entire attractor sequence.
- `exists_criticalPt_diabolicBase_comp`, `exists_fixedPt_diabolicBase_comp_deriv_le_one`,
  `infinite_fixedPts_diabolicF0_comp_diabolicF1`, `infinite_entireSolutions_diabolicAltInput`:
  $f_0 \circ f_1$ admits infinitely many fixed points with derivative $\le 1$ (and infinitely
  many critical points with derivative $0$) accumulating at $x = 1$, producing infinitely many
  distinct $2$-periodic entire solutions under alternating input.

## Source correspondence

-  (Section 2.3): `diabolicOsc`, `diabolicBase`, `diabolicF0`, `diabolicF1`,
  `eq_three_of_mem_diabolicInterval_of_diabolicF0_eq`,
  `eq_neg_two_of_mem_diabolicInterval_of_diabolicF1_eq`, `tendsto_iterate_diabolicF0`,
  `tendsto_iterate_diabolicF1`, `infinite_fixedPts_diabolicF0_comp_diabolicF1`, and
  `infinite_entireSolutions_diabolicAltInput`.

## Formalization Notes

- In Section 2.3 of `arXiv:2309.04728v1`, the text writes "$f_1(x)$ and $f_2(x)$ each has a
  unique attracting fixed point, namely $x_0^0 = 3$, $x_1^0 = 2$" and "$f_0 \circ f_1 = f^2$".
  For $f_0(x) = f(x) + 1$ and $f_1(x) = f(x - 1)$, the unique fixed points are $x_0^0 = 3$ and
  $x_1^0 = -2$, and $(f_0 \circ f_1)(y + 1) = f(f(y)) + 1$ (conjugate via $x \mapsto x - 1$).
-/

@[expose] public section

namespace Papers.arxiv_2309_04728

/-! ### Base map and shifted switching maps -/

/-- Oscillatory core $F(x) = x + x^2 \sin(\pi / x)$ for $x \ne 0$, with $F(0) = 0$. -/
noncomputable def diabolicOsc (x : ℝ) : ℝ :=
  if x = 0 then 0 else x + x ^ 2 * Real.sin (Real.pi / x)

theorem diabolicOsc_def (x : ℝ) :
    diabolicOsc x = if x = 0 then 0 else x + x ^ 2 * Real.sin (Real.pi / x) := rfl

@[simp, grind =]
theorem diabolicOsc_zero : diabolicOsc 0 = 0 := by simp [diabolicOsc_def]

@[simp, grind =]
theorem diabolicOsc_apply_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    diabolicOsc x = x + x ^ 2 * Real.sin (Real.pi / x) := by simp [diabolicOsc_def, hx]

/-- `diabolicOsc` is an odd function on `ℝ`. -/
theorem diabolicOsc_odd (x : ℝ) : diabolicOsc (-x) = -diabolicOsc x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [diabolicOsc_apply_of_ne_zero hnx, diabolicOsc_apply_of_ne_zero hx,
      div_neg, Real.sin_neg]
    ring

/-- Upper envelope bound $|F(x)| \le |x| + x^2$ for `diabolicOsc`. -/
theorem abs_diabolicOsc_le (x : ℝ) : |diabolicOsc x| ≤ |x| + x ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [diabolicOsc_apply_of_ne_zero hx]
    calc
      |x + x ^ 2 * Real.sin (Real.pi / x)|
          ≤ |x| + |x ^ 2 * Real.sin (Real.pi / x)| := abs_add_le _ _
      _ = |x| + x ^ 2 * |Real.sin (Real.pi / x)| := by rw [abs_mul, abs_sq]
      _ ≤ |x| + x ^ 2 * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = |x| + x ^ 2 := by ring

private lemma diabolicOsc_mem_Ioo_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    diabolicOsc x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [diabolicOsc_apply_of_ne_zero hx0.ne']
  have hsin_ge : -1 ≤ Real.sin (Real.pi / x) := (abs_le.mp (Real.abs_sin_le_one _)).1
  have hlow : 0 < x + x ^ 2 * Real.sin (Real.pi / x) := by
    have : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
    nlinarith [sq_nonneg x]
  refine ⟨hlow, ?_⟩
  by_cases hhalf : x ≤ 1 / 2
  · have hsin_le : Real.sin (Real.pi / x) ≤ 1 := (abs_le.mp (Real.abs_sin_le_one _)).2
    nlinarith [sq_nonneg x]
  · push Not at hhalf
    have hpi_lt : Real.pi < Real.pi / x := by rw [lt_div_iff₀ hx0]; nlinarith [Real.pi_pos]
    have hlt_twopi : Real.pi / x < 2 * Real.pi := by rw [div_lt_iff₀ hx0]; nlinarith [Real.pi_pos]
    have hsin_neg : Real.sin (Real.pi / x) < 0 := by
      have hper : Real.sin (Real.pi / x - 2 * Real.pi) = Real.sin (Real.pi / x) := by simp
      rw [← hper]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    nlinarith [sq_pos_of_pos hx0]

/-- For $|x| < 1$, `diabolicOsc` maps into $(-1, 1)$. -/
theorem abs_diabolicOsc_lt_one_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : |diabolicOsc x| < 1 := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hmem := diabolicOsc_mem_Ioo_of_pos_lt_one (neg_pos.mpr hx0) (by rwa [abs_of_neg hx0] at hx)
    rw [diabolicOsc_odd] at hmem
    exact abs_lt.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · simp
  · have hmem := diabolicOsc_mem_Ioo_of_pos_lt_one hx0 (by rwa [abs_of_pos hx0] at hx)
    exact abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩

/-- On $(0, 1)$, `diabolicOsc` takes strictly positive values. -/
theorem diabolicOsc_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < diabolicOsc x :=
  (diabolicOsc_mem_Ioo_of_pos_lt_one hx0 hx1).1

private lemma continuous_diabolicOsc : Continuous diabolicOsc := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, diabolicOsc_zero, sub_zero]
    rw [Real.dist_eq, sub_zero] at hy
    have hy1 : |y| < 1 / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y| < ε / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    have hsq : y ^ 2 ≤ |y| := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    linarith [abs_diabolicOsc_le y]
  · have hcont : ContinuousAt (fun y : ℝ ↦ y + y ^ 2 * Real.sin (Real.pi / y)) x := by
      refine continuousAt_id.add ((continuousAt_id.pow 2).mul ?_)
      exact Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx)
    refine hcont.congr ?_
    filter_upwards [compl_singleton_mem_nhds hx] with y hy
    exact (diabolicOsc_apply_of_ne_zero hy).symm

/-- Continuous base map $f : \mathbb{R} \to \mathbb{R}$ matching `diabolicOsc` on $(-1, 1)$ and
having linear tails of slope $1/2$ on $|x| \ge 1$. -/
noncomputable def diabolicBase (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 + (x - 1) / 2
  else if x ≤ -1 then -1 + (x + 1) / 2
  else diabolicOsc x

theorem diabolicBase_def (x : ℝ) :
    diabolicBase x = if 1 ≤ x then 1 + (x - 1) / 2
      else if x ≤ -1 then -1 + (x + 1) / 2
      else diabolicOsc x := rfl

@[simp, grind =]
theorem diabolicBase_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    diabolicBase x = 1 + (x - 1) / 2 := by simp [diabolicBase_def, hx]

@[simp, grind =]
theorem diabolicBase_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    diabolicBase x = -1 + (x + 1) / 2 := by
  have h1 : ¬ 1 ≤ x := by linarith
  simp [diabolicBase_def, h1, hx]

/-- On $(-1, 1)$, `diabolicBase` agrees with `diabolicOsc`. -/
theorem diabolicBase_eq_diabolicOsc_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    diabolicBase x = diabolicOsc x := by
  rw [abs_lt] at hx
  have h1 : ¬ 1 ≤ x := by linarith
  have h2 : ¬ x ≤ -1 := by linarith
  simp [diabolicBase_def, h1, h2]

/-- `diabolicBase` is continuous on all of `ℝ`. -/
theorem continuous_diabolicBase : Continuous diabolicBase := by
  have h1 : Continuous (fun x : ℝ ↦ if 1 ≤ x then 1 + (x - 1) / 2 else diabolicOsc x) := by
    refine Continuous.if_le ?_ continuous_diabolicOsc continuous_const continuous_id ?_
    · exact continuous_const.add ((continuous_id.sub continuous_const).div_const 2)
    · intro x hx
      subst hx
      rw [diabolicOsc_apply_of_ne_zero one_ne_zero, div_one, Real.sin_pi]
      ring
  have h2 : Continuous (fun x : ℝ ↦ if x ≤ -1 then -1 + (x + 1) / 2
      else if 1 ≤ x then 1 + (x - 1) / 2 else diabolicOsc x) := by
    refine Continuous.if_le ?_ h1 continuous_id continuous_const ?_
    · exact continuous_const.add ((continuous_id.add continuous_const).div_const 2)
    · intro x hx
      have hnot1 : ¬ 1 ≤ x := by linarith
      rw [ite_eq_right hnot1, hx, diabolicOsc_apply_of_ne_zero (by norm_num),
        show Real.pi / (-1 : ℝ) = -Real.pi by ring, Real.sin_neg, Real.sin_pi]
      ring
  refine h2.congr fun x ↦ ?_
  by_cases hx1 : 1 ≤ x
  · have hnotm1 : ¬ x ≤ -1 := by linarith
    simp [hx1, hnotm1]
  · simp [diabolicBase_def, hx1]

/-- `diabolicBase` is an odd function on `ℝ`. -/
theorem diabolicBase_odd (x : ℝ) : diabolicBase (-x) = -diabolicBase x := by
  rcases le_total 1 x with hx1 | hx1
  · rw [diabolicBase_of_one_le hx1, diabolicBase_of_le_neg_one (by linarith)]; ring
  · rcases le_total x (-1) with hxm1 | hxm1
    · rw [diabolicBase_of_le_neg_one hxm1, diabolicBase_of_one_le (by linarith)]; ring
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · norm_num
      · rcases eq_or_lt_of_le hxm1 with rfl | hxm1'
        · norm_num
        · have habs : |x| < 1 := abs_lt.mpr ⟨hxm1', hx1'⟩
          have hnabs : |-x| < 1 := by rwa [abs_neg]
          rw [diabolicBase_eq_diabolicOsc_of_abs_lt_one hnabs,
            diabolicBase_eq_diabolicOsc_of_abs_lt_one habs, diabolicOsc_odd]

/-- `diabolicBase` maps $(0, 1)$ into $(0, 1)$. -/
theorem diabolicBase_mem_Ioo_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    diabolicBase x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [diabolicBase_eq_diabolicOsc_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hx1⟩)]
  exact diabolicOsc_mem_Ioo_of_pos_lt_one hx0 hx1

/-- Compact state interval $[-2, 4]$ invariant under both switching maps. -/
def diabolicInterval : Set ℝ := Set.Icc (-2 : ℝ) 4

theorem diabolicInterval_def : diabolicInterval = Set.Icc (-2 : ℝ) 4 := rfl

@[simp, grind =]
theorem mem_diabolicInterval_iff {x : ℝ} : x ∈ diabolicInterval ↔ -2 ≤ x ∧ x ≤ 4 := Iff.rfl

/-- First switching map $f_0(x) = f(x) + 1$. -/
noncomputable def diabolicF0 (x : ℝ) : ℝ := diabolicBase x + 1

theorem diabolicF0_def (x : ℝ) : diabolicF0 x = diabolicBase x + 1 := rfl

@[simp, grind =]
theorem diabolicF0_apply (x : ℝ) : diabolicF0 x = diabolicBase x + 1 := rfl

/-- `diabolicF0` is continuous on `ℝ`. -/
theorem continuous_diabolicF0 : Continuous diabolicF0 :=
  continuous_diabolicBase.add continuous_const

/-- `diabolicF0` maps `diabolicInterval` into itself. -/
theorem mapsTo_diabolicF0 : Set.MapsTo diabolicF0 diabolicInterval diabolicInterval := by
  intro x hx
  rw [mem_diabolicInterval_iff] at hx ⊢
  rw [diabolicF0_apply]
  rcases le_total 1 x with hx1 | hx1
  · rw [diabolicBase_of_one_le hx1]; constructor <;> linarith
  · rcases le_total x (-1) with hxm1 | hxm1
    · rw [diabolicBase_of_le_neg_one hxm1]; constructor <;> linarith
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · norm_num
      · rcases eq_or_lt_of_le hxm1 with rfl | hxm1'
        · norm_num
        · have hx_abs : |x| < 1 := abs_lt.mpr ⟨hxm1', hx1'⟩
          have habs := abs_lt.mp (abs_diabolicOsc_lt_one_of_abs_lt_one hx_abs)
          rw [diabolicBase_eq_diabolicOsc_of_abs_lt_one hx_abs]
          constructor <;> linarith

/-- Second switching map $f_1(x) = f(x - 1)$. -/
noncomputable def diabolicF1 (x : ℝ) : ℝ := diabolicBase (x - 1)

theorem diabolicF1_def (x : ℝ) : diabolicF1 x = diabolicBase (x - 1) := rfl

@[simp, grind =]
theorem diabolicF1_apply (x : ℝ) : diabolicF1 x = diabolicBase (x - 1) := rfl

/-- `diabolicF1` is continuous on `ℝ`. -/
theorem continuous_diabolicF1 : Continuous diabolicF1 :=
  continuous_diabolicBase.comp (continuous_id.sub continuous_const)

/-- `diabolicF1` maps `diabolicInterval` into itself. -/
theorem mapsTo_diabolicF1 : Set.MapsTo diabolicF1 diabolicInterval diabolicInterval := by
  intro x hx
  rw [mem_diabolicInterval_iff] at hx ⊢
  rw [diabolicF1_apply]
  rcases le_total 2 x with hx2 | hx2
  · rw [diabolicBase_of_one_le (by linarith)]; constructor <;> linarith
  · rcases le_total x 0 with hx0 | hx0
    · rw [diabolicBase_of_le_neg_one (by linarith)]; constructor <;> linarith
    · rcases eq_or_lt_of_le hx2 with rfl | hx2'
      · norm_num
      · rcases eq_or_lt_of_le hx0 with rfl | hx0'
        · norm_num
        · have hx1_abs : |x - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
          have habs := abs_lt.mp (abs_diabolicOsc_lt_one_of_abs_lt_one hx1_abs)
          rw [diabolicBase_eq_diabolicOsc_of_abs_lt_one hx1_abs]
          constructor <;> linarith


/-! ### Unique globally attracting hyperbolic fixed points of `f₀` and `f₁` -/

/-- `3` is a fixed point of `diabolicF0`. -/
theorem diabolicF0_three : diabolicF0 3 = 3 := by
  rw [diabolicF0_apply, diabolicBase_of_one_le (by norm_num)]
  norm_num

/-- `3` is the unique fixed point of `diabolicF0` in `diabolicInterval`. -/
theorem eq_three_of_mem_diabolicInterval_of_diabolicF0_eq {x : ℝ}
    (hx : x ∈ diabolicInterval) (hfix : diabolicF0 x = x) : x = 3 := by
  rw [mem_diabolicInterval_iff] at hx
  rw [diabolicF0_apply] at hfix
  rcases le_total 1 x with hx1 | hx1
  · rw [diabolicBase_of_one_le hx1] at hfix; linarith
  · rcases le_total x (-1) with hxm1 | hxm1
    · rw [diabolicBase_of_le_neg_one hxm1] at hfix; linarith
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · norm_num at hfix
      · rcases eq_or_lt_of_le hxm1 with rfl | hxm1'
        · norm_num at hfix
        · have hx_abs : |x| < 1 := abs_lt.mpr ⟨hxm1', hx1'⟩
          rw [diabolicBase_eq_diabolicOsc_of_abs_lt_one hx_abs] at hfix
          rcases le_or_gt x 0 with hx0 | hx0
          · have habs := abs_lt.mp (abs_diabolicOsc_lt_one_of_abs_lt_one hx_abs)
            linarith
          · have hpos := diabolicOsc_pos_of_mem_Ioo hx0 hx1'
            linarith

/-- At `x = 3`, `diabolicF0` has derivative `1 / 2`. -/
theorem hasDerivAt_diabolicF0_three : HasDerivAt diabolicF0 (1 / 2) 3 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 + (x - 1) / 2) + 1) (1 / 2) 3 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) / 2) (1 / 2) 3 := by
      simpa using ((hasDerivAt_id (3 : ℝ)).sub_const 1).div_const 2
    simpa using (h1.const_add 1).add_const 1
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ge_nhds (by norm_num : (1 : ℝ) < 3)] with x hx
  rw [diabolicF0_apply, diabolicBase_of_one_le hx]

private lemma iterate_diabolicF0_of_one_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ diabolicF0^[n] x ∧ diabolicF0^[n] x - 3 = (x - 3) / 2 ^ n := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply', diabolicF0_apply, diabolicBase_of_one_le ih.1]
    refine ⟨by linarith [ih.1], ?_⟩
    calc
      1 + (diabolicF0^[n] x - 1) / 2 + 1 - 3 = (diabolicF0^[n] x - 3) / 2 := by ring
      _ = ((x - 3) / 2 ^ n) / 2 := by rw [ih.2]
      _ = (x - 3) / 2 ^ (n + 1) := by rw [pow_succ]; ring

private lemma iterate_three_diabolicF0_ge_one {x : ℝ} (hx : x ∈ diabolicInterval) :
    1 ≤ diabolicF0^[3] x := by
  have hstep : ∀ y, 1 ≤ y → 1 ≤ diabolicF0 y := fun y hy1 ↦ by
    rw [diabolicF0_apply, diabolicBase_of_one_le hy1]; linarith
  have hpos : ∀ y, -1 < y → 0 < diabolicF0 y := fun y hym1 ↦ by
    rcases le_total 1 y with hy1 | hy1
    · linarith [hstep y hy1]
    · rcases eq_or_lt_of_le hy1 with rfl | hy1'
      · norm_num
      · have hy_abs : |y| < 1 := abs_lt.mpr ⟨hym1, hy1'⟩
        have habs := abs_lt.mp (abs_diabolicOsc_lt_one_of_abs_lt_one hy_abs)
        rw [diabolicF0_apply, diabolicBase_eq_diabolicOsc_of_abs_lt_one hy_abs]
        linarith
  have hgt1 : ∀ y, 0 < y → 1 ≤ diabolicF0 y := fun y hy0 ↦ by
    rcases le_total 1 y with hy1 | hy1
    · exact hstep y hy1
    · rcases eq_or_lt_of_le hy1 with rfl | hy1'
      · norm_num
      · have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith, hy1'⟩
        rw [diabolicF0_apply, diabolicBase_eq_diabolicOsc_of_abs_lt_one hy_abs]
        linarith [diabolicOsc_pos_of_mem_Ioo hy0 hy1']
  rw [mem_diabolicInterval_iff] at hx
  rcases le_total 1 x with hx1 | hx1
  · have ha : 1 ≤ diabolicF0^[1] x := by simpa using hstep x hx1
    have hb : 1 ≤ diabolicF0^[2] x := by rw [Function.iterate_succ_apply']; exact hstep _ ha
    rw [Function.iterate_succ_apply']; exact hstep _ hb
  · rcases lt_or_ge (-1) x with hym1 | hxm1
    · have ha : 0 < diabolicF0^[1] x := by simpa using hpos x hym1
      have hb : 1 ≤ diabolicF0^[2] x := by rw [Function.iterate_succ_apply']; exact hgt1 _ ha
      rw [Function.iterate_succ_apply']; exact hstep _ hb
    · have ha : -1 < diabolicF0^[1] x := by
        simp only [Function.iterate_one, diabolicF0_apply, diabolicBase_of_le_neg_one hxm1]
        linarith [hx.1]
      have hb : 0 < diabolicF0^[2] x := by rw [Function.iterate_succ_apply']; exact hpos _ ha
      rw [Function.iterate_succ_apply']; exact hgt1 _ hb

/-- Every orbit of `diabolicF0` starting in `diabolicInterval` converges to `3`. -/
theorem tendsto_iterate_diabolicF0 :
    ∀ x ∈ diabolicInterval, Filter.Tendsto (fun n ↦ diabolicF0^[n] x) Filter.atTop (nhds 3) := by
  intro x hx
  rw [← Filter.tendsto_add_atTop_iff_nat 3]
  have hge : 1 ≤ diabolicF0^[3] x := iterate_three_diabolicF0_ge_one hx
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (diabolicF0^[3] x - 3) * (1 / 2 : ℝ) ^ n + 3)
      Filter.atTop (nhds ((diabolicF0^[3] x - 3) * 0 + 3)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [Function.iterate_add_apply]
  have hiter := (iterate_diabolicF0_of_one_le hge n).2
  have hpow : (1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
  linarith [show (diabolicF0^[3] x - 3) * (1 / 2 : ℝ) ^ n = (diabolicF0^[3] x - 3) / 2 ^ n by
    rw [hpow, div_eq_mul_inv]]

private lemma diabolicF1_eq_one_sub_diabolicF0 (x : ℝ) :
    diabolicF1 x = 1 - diabolicF0 (1 - x) := by
  rw [diabolicF1_apply, diabolicF0_apply, show x - 1 = -(1 - x) by ring, diabolicBase_odd]
  ring

private lemma iterate_diabolicF1_eq (x : ℝ) (n : ℕ) :
    diabolicF1^[n] x = 1 - diabolicF0^[n] (1 - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      diabolicF1_eq_one_sub_diabolicF0, sub_sub_cancel]

private lemma diabolicF0_one_sub_mem_of_mem_diabolicInterval {x : ℝ} (hx : x ∈ diabolicInterval) :
    diabolicF0 (1 - x) ∈ diabolicInterval := by
  rw [mem_diabolicInterval_iff] at hx ⊢
  rw [diabolicF0_apply]
  rcases le_or_gt (1 - x) (-1) with hle | hgt
  · rw [diabolicBase_of_le_neg_one hle]; constructor <;> linarith
  · exact mem_diabolicInterval_iff.mp (mapsTo_diabolicF0 ⟨by linarith, by linarith⟩)

/-- `-2` is a fixed point of `diabolicF1`. -/
theorem diabolicF1_neg_two : diabolicF1 (-2) = -2 := by
  rw [diabolicF1_eq_one_sub_diabolicF0]
  norm_num [diabolicF0_three]

/-- `-2` is the unique fixed point of `diabolicF1` in `diabolicInterval`. -/
theorem eq_neg_two_of_mem_diabolicInterval_of_diabolicF1_eq {x : ℝ}
    (hx : x ∈ diabolicInterval) (hfix : diabolicF1 x = x) : x = -2 := by
  rw [diabolicF1_eq_one_sub_diabolicF0] at hfix
  have hfix0 : diabolicF0 (1 - x) = 1 - x := by linarith
  have hmem0 : 1 - x ∈ diabolicInterval := by
    rw [← hfix0]
    exact diabolicF0_one_sub_mem_of_mem_diabolicInterval hx
  have h3 := eq_three_of_mem_diabolicInterval_of_diabolicF0_eq hmem0 hfix0
  linarith

/-- At `x = -2`, `diabolicF1` has derivative `1 / 2`. -/
theorem hasDerivAt_diabolicF1_neg_two : HasDerivAt diabolicF1 (1 / 2) (-2) := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (-2) := by
    simpa using (hasDerivAt_id (-2 : ℝ)).const_sub 1
  have hd0 : HasDerivAt diabolicF0 (1 / 2) (1 - (-2 : ℝ)) := by
    norm_num
    exact hasDerivAt_diabolicF0_three
  have hcomp0 : HasDerivAt (diabolicF0 ∘ fun x : ℝ ↦ 1 - x) ((1 / 2) * (-1)) (-2 : ℝ) :=
    hd0.comp (-2 : ℝ) (by simpa [sub_neg_eq_add] using hsub)
  have hcomp : HasDerivAt (fun x : ℝ ↦ 1 - diabolicF0 (1 - x)) (1 / 2) (-2) :=
    (hcomp0.const_sub (1 : ℝ)).congr_deriv (by ring)
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall diabolicF1_eq_one_sub_diabolicF0)

/-- Every orbit of `diabolicF1` starting in `diabolicInterval` converges to `-2`. -/
theorem tendsto_iterate_diabolicF1 :
    ∀ x ∈ diabolicInterval, Filter.Tendsto (fun n ↦ diabolicF1^[n] x) Filter.atTop (nhds (-2)) := by
  intro x hx
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hmem0 := diabolicF0_one_sub_mem_of_mem_diabolicInterval hx
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 - diabolicF0^[n] (diabolicF0 (1 - x)))
      Filter.atTop (nhds (1 - 3)) :=
    tendsto_const_nhds.sub (tendsto_iterate_diabolicF0 _ hmem0)
  rw [show (1 : ℝ) - 3 = -2 by norm_num] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [iterate_diabolicF1_eq, Function.iterate_succ_apply]

/-- When every mode $i \in \mathrm{Fin}\ 2$ has a unique attractor index (`Fin 1`), every
bi-infinite input sequence `v : ℤ → Fin 2` admits a unique entire attractor sequence. -/
theorem unique_entireAttractorSeq_of_unique_attractor
    (P : Fin 2 → Fin 1 → Fin 2 → Fin 1) (v : ℤ → Fin 2) :
    ∃! a : ℤ → Fin 1, ∀ k : ℤ, a k = P (v (k - 1)) (a (k - 1)) (v k) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun a _ ↦ ?_⟩
  funext k
  exact Subsingleton.elim _ _

/-! ### Infinitely many fixed points and periodic entire solutions for `f₀ ∘ f₁` -/

/-- Every reciprocal $1 / m$ ($m \ge 2$) is a fixed point of `diabolicBase`. -/
theorem diabolicBase_one_div_nat {m : ℕ} (hm : 2 ≤ m) :
    diabolicBase (1 / (m : ℝ)) = 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hpos : 0 < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
  have hlt1 : 1 / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr hm_gt1
  have hdiv : Real.pi / (1 / (m : ℝ)) = (m : ℝ) * Real.pi := by field_simp
  rw [diabolicBase_eq_diabolicOsc_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hlt1⟩),
    diabolicOsc_apply_of_ne_zero hpos.ne', hdiv, Real.sin_nat_mul_pi]
  ring

private lemma hasDerivAt_diabolicOsc {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt diabolicOsc
      (1 + 2 * x * Real.sin (Real.pi / x) - Real.pi * Real.cos (Real.pi / x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.pi / y) (Real.pi * -(x ^ 2)⁻¹) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx).const_mul Real.pi
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi / y))
      (Real.cos (Real.pi / x) * (Real.pi * -(x ^ 2)⁻¹)) x :=
    (Real.hasDerivAt_sin (Real.pi / x)).comp x hdiv
  have hmul : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.sin (Real.pi / y))
      (2 * x * Real.sin (Real.pi / x) +
        x ^ 2 * (Real.cos (Real.pi / x) * (Real.pi * -(x ^ 2)⁻¹))) x :=
    h2.mul hsin
  have hval : 1 + (2 * x * Real.sin (Real.pi / x) +
      x ^ 2 * (Real.cos (Real.pi / x) * (Real.pi * -(x ^ 2)⁻¹))) =
      1 + 2 * x * Real.sin (Real.pi / x) - Real.pi * Real.cos (Real.pi / x) := by
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    field_simp [hx2]
    ring
  refine ((h1.add hmul).congr_deriv hval).congr_of_eventuallyEq ?_
  filter_upwards [compl_singleton_mem_nhds hx] with y hy
  exact diabolicOsc_apply_of_ne_zero hy

/-- Derivative of `diabolicBase` at any $x \in (-1, 1) \setminus \{0\}$. -/
theorem hasDerivAt_diabolicBase_of_abs_lt_one {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    HasDerivAt diabolicBase
      (1 + 2 * x * Real.sin (Real.pi / x) - Real.pi * Real.cos (Real.pi / x)) x := by
  refine (hasDerivAt_diabolicOsc hx0).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx1)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hy1 : |y| < 1 := by
    calc
      |y| = |(y - x) + x| := by ring_nf
      _ ≤ |y - x| + |x| := abs_add_le _ _
      _ < (1 - |x|) + |x| := by linarith
      _ = 1 := by ring
  exact diabolicBase_eq_diabolicOsc_of_abs_lt_one hy1

/-- At every even reciprocal $1 / (2k)$ ($k \ge 1$), `diabolicBase` has derivative $1 - \pi$. -/
theorem hasDerivAt_diabolicBase_one_div_two_mul {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt diabolicBase (1 - Real.pi) (1 / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < 2 * k := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    linarith
  have hk_gt1 : (1 : ℝ) < 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hx0 : (1 / (2 * (k : ℝ))) ≠ 0 := (one_div_pos.mpr hk_pos).ne'
  have hx1 : |1 / (2 * (k : ℝ))| < 1 := by
    rw [abs_of_pos (one_div_pos.mpr hk_pos)]
    exact (div_lt_one hk_pos).mpr hk_gt1
  have hdiv : Real.pi / (1 / (2 * (k : ℝ))) = ((2 * k : ℕ) : ℝ) * Real.pi := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hd := hasDerivAt_diabolicBase_of_abs_lt_one hx0 hx1
  rw [hdiv, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Even.neg_one_pow (even_two_mul k)] at hd
  simpa [sub_eq_add_neg] using hd

/-- At every even reciprocal $1 / (2k)$ ($k \ge 1$), `diabolicBase ∘ diabolicBase` has
expanding derivative $(1 - \pi)^2 > 1$. -/
theorem hasDerivAt_diabolicBase_comp_one_div_two_mul {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (diabolicBase ∘ diabolicBase) ((1 - Real.pi) ^ 2) (1 / (2 * (k : ℝ))) := by
  have hfix : diabolicBase (1 / (2 * (k : ℝ))) = 1 / (2 * (k : ℝ)) := by
    simpa [Nat.cast_mul] using diabolicBase_one_div_nat (m := 2 * k) (by omega)
  have hd := hasDerivAt_diabolicBase_one_div_two_mul hk
  have hd' : HasDerivAt diabolicBase (1 - Real.pi) (diabolicBase (1 / (2 * (k : ℝ)))) := by
    rwa [hfix]
  simpa [sq] using hd'.comp (1 / (2 * (k : ℝ))) hd

private lemma diabolicBase_eval_midpoint {k : ℕ} (hk : 2 ≤ k) :
    let yk : ℝ := 2 / (4 * (k : ℝ) - 1)
    1 / (2 * (k : ℝ)) < yk ∧ yk < 1 / (2 * (k : ℝ) - 1) ∧
    diabolicBase yk = yk - yk ^ 2 ∧ diabolicBase yk < 1 / (2 * (k : ℝ)) ∧
    (diabolicBase ∘ diabolicBase) yk < yk := by
  intro yk
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4k1 : 0 < 4 * (k : ℝ) - 1 := by linarith
  have h2k : 0 < 2 * (k : ℝ) := by linarith
  have h2km1 : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hyk_pos : 0 < yk := div_pos zero_lt_two h4k1
  have hlow : 1 / (2 * (k : ℝ)) < yk := by
    dsimp [yk]; rw [div_lt_div_iff₀ h2k h4k1]; linarith
  have hhigh : yk < 1 / (2 * (k : ℝ) - 1) := by
    dsimp [yk]; rw [div_lt_div_iff₀ h4k1 h2km1]; linarith
  have hyk_lt1 : yk < 1 := lt_trans hhigh ((div_lt_one h2km1).mpr (by linarith))
  have hdiv : Real.pi / yk = ((2 * k : ℕ) : ℝ) * Real.pi - Real.pi / 2 := by
    dsimp [yk]; rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp; ring
  have hsin : Real.sin (Real.pi / yk) = -1 := by
    rw [hdiv, Real.sin_sub_pi_div_two, Real.cos_nat_mul_pi, Even.neg_one_pow (even_two_mul k)]
  have heval : diabolicBase yk = yk - yk ^ 2 := by
    rw [diabolicBase_eq_diabolicOsc_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hyk_lt1⟩),
      diabolicOsc_apply_of_ne_zero hyk_pos.ne', hsin]
    ring
  have hsq_yk : yk ^ 2 = 4 / (4 * (k : ℝ) - 1) ^ 2 := by dsimp [yk]; rw [div_pow]; norm_num
  have hlt_bk : diabolicBase yk < 1 / (2 * (k : ℝ)) := by
    rw [heval, hsq_yk]
    dsimp [yk]
    rw [sub_lt_iff_lt_add]
    have hdiff : (4 * (k : ℝ) + 1) / (2 * (k : ℝ) * (4 * (k : ℝ) - 1) ^ 2) =
        1 / (2 * (k : ℝ)) + 4 / (4 * (k : ℝ) - 1) ^ 2 - 2 / (4 * (k : ℝ) - 1) := by
      field_simp [h2k.ne', h4k1.ne']
      ring
    have hpos : 0 < (4 * (k : ℝ) + 1) / (2 * (k : ℝ) * (4 * (k : ℝ) - 1) ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hcomp_lt : (diabolicBase ∘ diabolicBase) yk < yk := by
    change diabolicBase (diabolicBase yk) < yk
    have hz_pos : 0 < diabolicBase yk := by rw [heval]; nlinarith
    have hz_lt1 : diabolicBase yk < 1 := lt_trans hlt_bk (lt_trans hlow hyk_lt1)
    have hle_env : diabolicBase (diabolicBase yk) ≤ diabolicBase yk + (diabolicBase yk) ^ 2 := by
      rw [diabolicBase_eq_diabolicOsc_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hz_lt1⟩)]
      have habs := abs_diabolicOsc_le (diabolicBase yk)
      rw [abs_of_pos hz_pos] at habs
      exact le_trans (le_abs_self _) habs
    have hz_sq : (diabolicBase yk) ^ 2 < (1 / (2 * (k : ℝ))) ^ 2 := by
      nlinarith [one_div_pos.mpr h2k]
    have hden : 4 * (k : ℝ) ^ 2 * (4 * (k : ℝ) - 1) ^ 2 ≠ 0 := by positivity
    have hgap : (8 * (k : ℝ) - 1) / (4 * (k : ℝ) ^ 2 * (4 * (k : ℝ) - 1) ^ 2) =
        yk - (diabolicBase yk + (1 / (2 * (k : ℝ))) ^ 2) := by
      rw [heval, hsq_yk]
      dsimp [yk]
      apply mul_right_cancel₀ hden
      have h1 : (8 * (k : ℝ) - 1) / (4 * (k : ℝ) ^ 2 * (4 * (k : ℝ) - 1) ^ 2) *
          (4 * (k : ℝ) ^ 2 * (4 * (k : ℝ) - 1) ^ 2) = 8 * (k : ℝ) - 1 :=
        div_mul_cancel₀ _ hden
      have h2 : (2 / (4 * (k : ℝ) - 1) - (2 / (4 * (k : ℝ) - 1) - 4 / (4 * (k : ℝ) - 1) ^ 2 +
          (1 / (2 * (k : ℝ))) ^ 2)) * (4 * (k : ℝ) ^ 2 * (4 * (k : ℝ) - 1) ^ 2) =
          8 * (k : ℝ) - 1 := by
        field_simp [h2k.ne', h4k1.ne']
        ring
      exact h1.trans h2.symm
    have hgap_pos : 0 < (8 * (k : ℝ) - 1) / (4 * (k : ℝ) ^ 2 * (4 * (k : ℝ) - 1) ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith
  exact ⟨hlow, hhigh, heval, hlt_bk, hcomp_lt⟩

/-- For every $k \ge 2$, `diabolicBase` crosses $1 / (2k)$ inside $(1 / (2k), 1 / (2k - 1))$. -/
theorem exists_diabolicBase_eq_one_div_two_mul {k : ℕ} (hk : 2 ≤ k) :
    ∃ u ∈ Set.Ioo (1 / (2 * (k : ℝ))) (1 / (2 * (k : ℝ) - 1)),
      diabolicBase u = 1 / (2 * (k : ℝ)) := by
  obtain ⟨hlow, hhigh, _, hlt_bk, _⟩ := diabolicBase_eval_midpoint hk
  set yk : ℝ := 2 / (4 * (k : ℝ) - 1)
  set ak : ℝ := 1 / (2 * (k : ℝ) - 1)
  have hak : diabolicBase ak = ak := by
    have h := diabolicBase_one_div_nat (m := 2 * k - 1) (by omega)
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rwa [hcast] at h
  have hmem_ivt : 1 / (2 * (k : ℝ)) ∈ Set.Icc (diabolicBase yk) (diabolicBase ak) :=
    ⟨le_of_lt hlt_bk, by rw [hak]; exact le_of_lt (lt_trans hlow hhigh)⟩
  obtain ⟨u, hu_icc, hu_eq⟩ :=
    intermediate_value_Icc (le_of_lt hhigh) continuous_diabolicBase.continuousOn hmem_ivt
  have hu_ne_yk : u ≠ yk := fun h ↦ by subst h; linarith
  have hu_ne_ak : u ≠ ak := fun h ↦ by subst h; rw [hak] at hu_eq; linarith [lt_trans hlow hhigh]
  refine ⟨u, ⟨lt_trans hlow (lt_of_le_of_ne hu_icc.1 hu_ne_yk.symm),
    lt_of_le_of_ne hu_icc.2 hu_ne_ak⟩, hu_eq⟩

/-- For every $k \ge 2$, `diabolicBase` has an interior critical point $c_k \in (1/(2k), 1/(2k-1))$
where both `diabolicBase` and `diabolicBase ∘ diabolicBase` have derivative $0$. -/
theorem exists_criticalPt_diabolicBase_comp {k : ℕ} (hk : 2 ≤ k) :
    ∃ c ∈ Set.Ioo (1 / (2 * (k : ℝ))) (1 / (2 * (k : ℝ) - 1)),
      HasDerivAt diabolicBase 0 c ∧ HasDerivAt (diabolicBase ∘ diabolicBase) 0 c := by
  obtain ⟨u, hu, hu_eq⟩ := exists_diabolicBase_eq_one_div_two_mul hk
  set bk : ℝ := 1 / (2 * (k : ℝ))
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 * k := by linarith
  have h2km1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hbk : diabolicBase bk = bk := by
    simpa [bk, Nat.cast_mul] using diabolicBase_one_div_nat (m := 2 * k) (by omega)
  have hdiff_on : ∀ x ∈ Set.Ioo bk u, DifferentiableAt ℝ diabolicBase x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1, one_div_pos.mpr h2k]
    have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [one_div_pos.mpr h2k, hx.1],
      lt_trans hx.2 (lt_trans hu.2 ((div_lt_one h2km1).mpr (by linarith)))⟩
    exact (hasDerivAt_diabolicBase_of_abs_lt_one hx0 hx1).differentiableAt
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_hasDerivAt_eq_zero hu.1
    continuous_diabolicBase.continuousOn (hbk.trans hu_eq.symm)
    (fun x hx ↦ (hdiff_on x hx).hasDerivAt)
  have hc_has : HasDerivAt diabolicBase 0 c := hc_deriv ▸ (hdiff_on c hc_mem).hasDerivAt
  have hc_ioo : c ∈ Set.Ioo bk (1 / (2 * (k : ℝ) - 1)) := ⟨hc_mem.1, lt_trans hc_mem.2 hu.2⟩
  have hc_base := diabolicBase_mem_Ioo_of_mem_Ioo
    (lt_trans (one_div_pos.mpr h2k) hc_ioo.1)
    (lt_trans hc_ioo.2 ((div_lt_one h2km1).mpr (by linarith)))
  have hdiff_fc : DifferentiableAt ℝ diabolicBase (diabolicBase c) :=
    (hasDerivAt_diabolicBase_of_abs_lt_one hc_base.1.ne'
      (abs_lt.mpr ⟨by linarith [hc_base.1], hc_base.2⟩)).differentiableAt
  exact ⟨c, hc_ioo, hc_has, by simpa using hdiff_fc.hasDerivAt.comp c hc_has⟩

/-- For every $k \ge 2$, `diabolicBase ∘ diabolicBase` admits an interior fixed point
$p_k \in (1/(2k), 1/(2k - 1))$ with $\mathrm{deriv}(f \circ f)(p_k) \le 1$. -/
theorem exists_fixedPt_diabolicBase_comp_deriv_le_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ p ∈ Set.Ioo (1 / (2 * (k : ℝ))) (1 / (2 * (k : ℝ) - 1)),
      (diabolicBase ∘ diabolicBase) p = p ∧ deriv (diabolicBase ∘ diabolicBase) p ≤ 1 := by
  obtain ⟨hlow, hhigh, _, _, hcomp_lt⟩ := diabolicBase_eval_midpoint hk
  set bk : ℝ := 1 / (2 * (k : ℝ))
  set yk : ℝ := 2 / (4 * (k : ℝ) - 1)
  set h : ℝ → ℝ := diabolicBase ∘ diabolicBase
  have hbk : h bk = bk := by
    have h1 : diabolicBase bk = bk := by
      simpa [bk, Nat.cast_mul] using diabolicBase_one_div_nat (m := 2 * k) (by omega)
    simp [h, h1]
  have hd_bk : HasDerivAt h ((1 - Real.pi) ^ 2) bk :=
    hasDerivAt_diabolicBase_comp_one_div_two_mul (by omega)
  have hexp : 1 < (1 - Real.pi) ^ 2 := by have := Real.pi_gt_three; nlinarith
  have hev := (hasDerivAt_iff_tendsto_slope.mp hd_bk).eventually (lt_mem_nhds hexp)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr_spec⟩ := hev
  set δ : ℝ := min (r / 2) ((yk - bk) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hlow))
  have hδ_lt_yk : bk + δ < yk := by have : δ ≤ (yk - bk) / 2 := min_le_right _ _; linarith
  have hgt_on_ioc : ∀ y ∈ Set.Ioc bk (bk + δ), y < h y := fun y hy ↦ by
    have hdist : dist y bk < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      have : δ ≤ r / 2 := min_le_left _ _
      linarith [hy.2]
    have hsl := hr_spec hdist (ne_of_gt hy.1)
    rw [slope_def_field, hbk, lt_div_iff₀ (sub_pos.mpr hy.1)] at hsl
    linarith
  have hh_cont : Continuous h := continuous_diabolicBase.comp continuous_diabolicBase
  set S : Set ℝ := {y ∈ Set.Icc (bk + δ) yk | h y = y}
  have hS_ne : S.Nonempty := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (h yk - yk) (h (bk + δ) - (bk + δ)) :=
      ⟨by linarith, by linarith [hgt_on_ioc (bk + δ) ⟨by linarith, le_rfl⟩]⟩
    obtain ⟨q, hq_icc, hq_eq⟩ := intermediate_value_Icc' (le_of_lt hδ_lt_yk)
      (hh_cont.sub continuous_id).continuousOn h0_mem
    exact ⟨q, hq_icc, sub_eq_zero.mp hq_eq⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_eq hh_cont continuous_id)
  have hS_bdd : BddBelow S := ⟨bk + δ, fun _ hy ↦ hy.1.1⟩
  set p : ℝ := sInf S
  have hp_mem : p ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hp_gt_bk : bk < p := lt_of_lt_of_le (by linarith) hp_mem.1.1
  have hp_lt_yk : p < yk := lt_of_le_of_ne hp_mem.1.2 fun heq ↦ by
    have hfix := hp_mem.2; rw [heq] at hfix; linarith
  have hgt_left : ∀ y ∈ Set.Ioo bk p, y < h y := fun y hy ↦ by
    rcases le_or_gt y (bk + δ) with hyδ | hyδ
    · exact hgt_on_ioc y ⟨hy.1, hyδ⟩
    · by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hyS : y ∈ S := ⟨⟨le_of_lt hyδ, le_trans (le_of_lt hy.2) hp_mem.1.2⟩, heq⟩
        linarith [csInf_le hS_bdd hyS, hy.2]
      · have h0_mem : (0 : ℝ) ∈ Set.Icc (h y - y) (h (bk + δ) - (bk + δ)) :=
          ⟨by linarith, by linarith [hgt_on_ioc (bk + δ) ⟨by linarith, le_rfl⟩]⟩
        obtain ⟨q, hq_icc, hq_eq⟩ := intermediate_value_Icc' (le_of_lt hyδ)
          (hh_cont.sub continuous_id).continuousOn h0_mem
        have hqS : q ∈ S :=
          ⟨⟨hq_icc.1, le_trans hq_icc.2 (le_trans (le_of_lt hy.2) hp_mem.1.2)⟩,
            sub_eq_zero.mp hq_eq⟩
        linarith [csInf_le hS_bdd hqS, hq_icc.2, hy.2]
  have hp_ioo : p ∈ Set.Ioo bk (1 / (2 * (k : ℝ) - 1)) := ⟨hp_gt_bk, lt_trans hp_lt_yk hhigh⟩
  have hp_diff : DifferentiableAt ℝ h p := by
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h2k : (0 : ℝ) < 2 * k := by linarith
    have h2km1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have hp0 : p ≠ 0 := (lt_trans (one_div_pos.mpr h2k) hp_ioo.1).ne'
    have hp1 : |p| < 1 := abs_lt.mpr ⟨by linarith [one_div_pos.mpr h2k, hp_ioo.1],
      lt_trans hp_ioo.2 ((div_lt_one h2km1).mpr (by linarith))⟩
    have hbp := diabolicBase_mem_Ioo_of_mem_Ioo
      (lt_trans (one_div_pos.mpr h2k) hp_ioo.1)
      (lt_trans hp_ioo.2 ((div_lt_one h2km1).mpr (by linarith)))
    have hdiff1 : DifferentiableAt ℝ diabolicBase p :=
      (hasDerivAt_diabolicBase_of_abs_lt_one hp0 hp1).differentiableAt
    have hdiff2 : DifferentiableAt ℝ diabolicBase (diabolicBase p) :=
      (hasDerivAt_diabolicBase_of_abs_lt_one hbp.1.ne'
        (abs_lt.mpr ⟨by linarith [hbp.1], hbp.2⟩)).differentiableAt
    exact hdiff2.comp p hdiff1
  have hslope_tendsto :
      Filter.Tendsto (slope h p) (nhdsWithin p (Set.Ioo bk p)) (nhds (deriv h p)) :=
    (hasDerivAt_iff_tendsto_slope.mp hp_diff.hasDerivAt).mono_left
      (nhdsWithin_mono p fun _ hy ↦ ne_of_lt hy.2)
  have : Filter.NeBot (nhdsWithin p (Set.Ioo bk p)) := by
    rw [Filter.neBot_iff, ne_eq, nhdsWithin, Filter.inf_principal_eq_bot]
    intro hmem
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hmem
    set w := max ((bk + p) / 2) (p - ρ / 2)
    have hw_mem : w ∈ Metric.ball p ρ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : p - ρ < w := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have h2 : w < p := max_lt (by linarith) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hw_ioo : w ∈ Set.Ioo bk p :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    exact hρ_sub hw_mem hw_ioo
  have hderiv_le : deriv h p ≤ 1 := by
    refine le_of_tendsto hslope_tendsto ?_
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [slope_def_field, hp_mem.2, div_le_one_of_neg (sub_neg.mpr hy.2)]
    linarith [hgt_left y hy]
  exact ⟨p, hp_ioo, hp_mem.2, hderiv_le⟩

/-- Conjugacy identity $(f_0 \circ f_1)(y + 1) = (f \circ f)(y) + 1$. -/
theorem diabolicF0_comp_diabolicF1_add_one (y : ℝ) :
    (diabolicF0 ∘ diabolicF1) (y + 1) = (diabolicBase ∘ diabolicBase) y + 1 := by
  simp [Function.comp_apply]

/-- `diabolicF0 ∘ diabolicF1` has infinitely many fixed points in `diabolicInterval` with
derivative at most `1` (accumulating at `x = 1`). -/
theorem infinite_fixedPts_diabolicF0_comp_diabolicF1 :
    Set.Infinite {x ∈ diabolicInterval |
      (diabolicF0 ∘ diabolicF1) x = x ∧ deriv (diabolicF0 ∘ diabolicF1) x ≤ 1} := by
  choose p hp_mem hp_fix hp_deriv using
    fun k : {k : ℕ // 2 ≤ k} ↦ exists_fixedPt_diabolicBase_comp_deriv_le_one k.2
  let x : {k : ℕ // 2 ≤ k} → ℝ := fun k ↦ p k + 1
  have hx_inj : Function.Injective x := fun k₁ k₂ heq ↦ by
    have hp_eq : p k₁ = p k₂ := add_right_cancel heq
    by_contra hne
    have hval_ne : k₁.1 ≠ k₂.1 := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hk1_pos : (0 : ℝ) < 2 * k₁.1 := by
        have : (0 : ℝ) < k₁.1 := by exact_mod_cast (by omega : 0 < k₁.1)
        linarith
      have hk2_pos : (0 : ℝ) < 2 * k₂.1 - 1 := by
        have : (2 : ℝ) ≤ k₂.1 := by exact_mod_cast k₂.2
        linarith
      have hsep : 1 / (2 * (k₂.1 : ℝ) - 1) ≤ 1 / (2 * (k₁.1 : ℝ)) := by
        rw [div_le_div_iff₀ hk2_pos hk1_pos]
        have : (k₁.1 : ℝ) + 1 ≤ k₂.1 := by exact_mod_cast hlt
        linarith
      linarith [(hp_mem k₁).1, (hp_mem k₂).2, hp_eq]
    · have hk2_pos : (0 : ℝ) < 2 * k₂.1 := by
        have : (0 : ℝ) < k₂.1 := by exact_mod_cast (by omega : 0 < k₂.1)
        linarith
      have hk1_pos : (0 : ℝ) < 2 * k₁.1 - 1 := by
        have : (2 : ℝ) ≤ k₁.1 := by exact_mod_cast k₁.2
        linarith
      have hsep : 1 / (2 * (k₁.1 : ℝ) - 1) ≤ 1 / (2 * (k₂.1 : ℝ)) := by
        rw [div_le_div_iff₀ hk1_pos hk2_pos]
        have : (k₂.1 : ℝ) + 1 ≤ k₁.1 := by exact_mod_cast hgt
        linarith
      linarith [(hp_mem k₂).1, (hp_mem k₁).2, hp_eq]
  have hx_mem : ∀ k : {k : ℕ // 2 ≤ k}, x k ∈ {x ∈ diabolicInterval |
      (diabolicF0 ∘ diabolicF1) x = x ∧ deriv (diabolicF0 ∘ diabolicF1) x ≤ 1} := fun k ↦ by
    have hk_ge2 : (2 : ℝ) ≤ k.1 := by exact_mod_cast k.2
    have h2k : (0 : ℝ) < 2 * k.1 := by linarith
    have h2km1 : (0 : ℝ) < 2 * (k.1 : ℝ) - 1 := by linarith
    have hp_pos : 0 < p k := lt_trans (one_div_pos.mpr h2k) (hp_mem k).1
    have hp_lt1 : p k < 1 := lt_trans (hp_mem k).2 ((div_lt_one h2km1).mpr (by linarith))
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_diabolicInterval_iff]; dsimp [x]; constructor <;> linarith
    · change (diabolicF0 ∘ diabolicF1) (p k + 1) = p k + 1
      rw [diabolicF0_comp_diabolicF1_add_one, hp_fix k]
    · have hshift : (diabolicF0 ∘ diabolicF1) =
          fun z : ℝ ↦ (diabolicBase ∘ diabolicBase) (z - 1) + 1 := by
        ext z; simp
      have hd_shift : deriv (diabolicF0 ∘ diabolicF1) (x k) =
          deriv (diabolicBase ∘ diabolicBase) (p k) := by
        rw [hshift, deriv_add_const]
        dsimp [x]
        simpa [add_sub_cancel_right] using
          (deriv_comp_sub_const (diabolicBase ∘ diabolicBase) (1 : ℝ) (p k + 1))
      rw [hd_shift]; exact hp_deriv k
  have hinf_sub : Set.Infinite (Set.univ : Set {k : ℕ // 2 ≤ k}) :=
    Set.infinite_univ_iff.mpr (Set.infinite_coe_iff.mpr (Set.Ici_infinite (2 : ℕ)))
  exact (hinf_sub.image (hx_inj.injOn)).mono (Set.image_subset_iff.mpr fun k _ ↦ hx_mem k)

/-- Alternating two-symbol input sequence `..., 0, 1, 0, 1, ...` on `ℤ`. -/
def diabolicAltInput (n : ℤ) : Fin 2 := if Even n then 0 else 1

theorem diabolicAltInput_def (n : ℤ) :
    diabolicAltInput n = if Even n then 0 else 1 := rfl

@[simp, grind =]
theorem diabolicAltInput_apply (n : ℤ) :
    diabolicAltInput n = if Even n then 0 else 1 := rfl

/-- Candidate $2$-periodic orbit associated to a fixed point $x$ of $f_0 \circ f_1$. -/
noncomputable def diabolicAltOrbit (x : ℝ) (n : ℤ) : ℝ :=
  if Even n then diabolicF1 x else x

theorem diabolicAltOrbit_def (x : ℝ) (n : ℤ) :
    diabolicAltOrbit x n = if Even n then diabolicF1 x else x := rfl

@[simp, grind =]
theorem diabolicAltOrbit_apply (x : ℝ) (n : ℤ) :
    diabolicAltOrbit x n = if Even n then diabolicF1 x else x := rfl

/-- Under the alternating input `diabolicAltInput`, there are infinitely many distinct
$2$-periodic entire solutions contained in `diabolicInterval`. -/
theorem infinite_entireSolutions_diabolicAltInput :
    Set.Infinite {ξ : ℤ → ℝ | (∀ n : ℤ, ξ n ∈ diabolicInterval) ∧
      ∀ n : ℤ, (if diabolicAltInput n = 0 then diabolicF0 else diabolicF1) (ξ n) = ξ (n + 1)} := by
  let S := {x ∈ diabolicInterval |
    (diabolicF0 ∘ diabolicF1) x = x ∧ deriv (diabolicF0 ∘ diabolicF1) x ≤ 1}
  have hinj : Set.InjOn diabolicAltOrbit S := by
    intro x₁ _ x₂ _ heq
    have h1 := congr_fun heq 1
    rw [diabolicAltOrbit_apply, diabolicAltOrbit_apply] at h1
    exact (ite_eq_right (by norm_num : ¬ Even (1 : ℤ))).symm.trans
      (h1.trans (ite_eq_right (by norm_num : ¬ Even (1 : ℤ))))
  refine (infinite_fixedPts_diabolicF0_comp_diabolicF1.image hinj).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · dsimp [diabolicAltOrbit]
    split_ifs
    · exact mapsTo_diabolicF1 hx.1
    · exact hx.1
  · dsimp [diabolicAltInput, diabolicAltOrbit]
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa [Int.even_add_one] using hn
      simp only [hn, ↓reduceIte, hn1]
      exact hx.2.1
    · have hn1 : Even (n + 1) := by rw [Int.even_add_one]; exact hn
      simp only [hn, ↓reduceIte, hn1, Fin.one_eq_zero_iff, Nat.succ_ne_self, diabolicF1_apply]

end Papers.arxiv_2309_04728

end
