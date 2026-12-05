module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine

/-!
# Cubic Bézier Curves and Open Clamped C² Interpolating Splines

Formalization of §2.2, §2.2.1, and §3.1 (open curve interpolation) of *A Continuation Method for
Fitting a Bandlimited Curve to Points in the Plane* (`arXiv:2301.04241v1`) in Lean with standard
Lean axioms, developing general degree-$m$ and cubic Bézier curves over a normed real vector space
`E`, exact knot $C^1$/$C^2$ matching equivalences, and the open clamped tridiagonal cubic Bézier
spline (the closed periodic spline and planar witnesses live in
`Papers/arxiv_2301_04241/BezierClosed.lean`).

## Main declarations

- `bezierCurve`, `bezierCurve_eq_sum_intervalBernstein`,
  `bezierCurve_eq_compositeBernsteinPiece`, `bezierCurve_zero`, `bezierCurve_one`,
  `bezierCurve_mem_convexHull`, `contDiff_bezierCurve`: general degree-$m$ Bézier curves.
- `cubicBezier`, `cubicBezier_apply`, `cubicBezierDeriv`, `cubicBezierSecondDeriv`,
  `hasDerivAt_cubicBezier`, `deriv_cubicBezier`, `deriv_cubicBezier_zero`, `deriv_cubicBezier_one`,
  `hasDerivAt_deriv_cubicBezier`, `iteratedDeriv_two_cubicBezier`,
  `iteratedDeriv_two_cubicBezier_zero`, `iteratedDeriv_two_cubicBezier_one`,
  `contDiff_cubicBezier`: cubic Bézier curves and first/second derivative formulas.
- `cubicBezier_deriv_match_iff`, `cubicBezier_secondDeriv_match_iff`,
  `cubicBezier_c2_eliminated_iff`: exact knot $C^1$ and $C^2$ matching equivalences.
- `matrix_smul_sum_eq_iff_eq_inv`, `existsUnique_matrix_smul_sum_eq`: linear system inversion over
  a real vector space `E`.
- `openBezierMatrix`, `openBezierMatrix_strictlyRowDiagDominant`, `openBezierMatrix_isUnit`,
  `openBezierP1`, `openBezierP2`, `openCubicBezierSpline`, `openCubicBezierSpline_knot`,
  `openCubicBezierSpline_deriv_zero`, `openCubicBezierSpline_deriv_last`,
  `openCubicBezierSpline_contDiff`, `openCubicBezierSpline_contDiffOn`,
  `openCubicBezierSpline_unique_controlPoints`: open clamped $C^2$ cubic Bézier spline.

## Source correspondence

From `test131.tex` (`arXiv:2301.04241v1`, §2.2–§2.2.1,
lines 523–647; §3.1, lines 1049–1067):
- Lines 525–537: `bezierCurve`, `bezierCurve_zero`, `bezierCurve_one`.
- Lines 541–555 (including first ,  at lines 549–550):
  `cubicBezier`, `cubicBezier_apply`, `cubicBezier_zero`, `cubicBezier_one`.
- Lines 560–569: `hasDerivAt_cubicBezier`, `deriv_cubicBezier`, `iteratedDeriv_two_cubicBezier`.
- Lines 570–598: second  (line 573) &  (line 580) in
  `cubicBezier_deriv_match_iff`; second  (line 574) &
  (line 587) in `cubicBezier_secondDeriv_match_iff`;  (line 595) in
  `cubicBezier_c2_eliminated_iff`.
- Lines 599–647 (§2.2.1): / in `openBezier_left_slope_iff`;
  / in `openBezier_right_slope_iff`;  in
  `openBezier_last_c2_iff`; tridiagonal system in `openBezierMatrix` and `openCubicBezierSpline`.
- Lines 1060–1067 (§3.1):  in `openCubicBezierSpline_eqOn_Icc`.

## Formalization Notes

None.
-/

public section

namespace Polynomial

/-- Degree-`m` Bernstein basis function rescaled to the interval `[a, b]`. -/
noncomputable def intervalBernstein (a b : ℝ) (m : ℕ) (i : Fin (m + 1)) (t : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ m i).eval ((t - a) / (b - a))

/-- Definitional unfolding of `Polynomial.intervalBernstein`. -/
lemma intervalBernstein_def (a b : ℝ) (m : ℕ) (i : Fin (m + 1)) (t : ℝ) :
    intervalBernstein a b m i t = (bernsteinPolynomial ℝ m i).eval ((t - a) / (b - a)) := by rfl

/-- Single polynomial segment `k` of a composite Bernstein curve on knot grid `t`. -/
noncomputable def compositeBernsteinPiece {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (t : Fin (n + 1) → ℝ) (m : ℕ) (P : Fin (m + 1) → E) (k : Fin n) (s : ℝ) : E :=
  ∑ i : Fin (m + 1), intervalBernstein (t k.castSucc) (t k.succ) m i s • P i

/-- Pointwise evaluation formula for `Polynomial.compositeBernsteinPiece`. -/
lemma compositeBernsteinPiece_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (t : Fin (n + 1) → ℝ) (m : ℕ) (P : Fin (m + 1) → E) (k : Fin n) (s : ℝ) :
    compositeBernsteinPiece t m P k s =
      ∑ i : Fin (m + 1), intervalBernstein (t k.castSucc) (t k.succ) m i s • P i := by rfl

private lemma sum_intervalBernstein (a b : ℝ) (m : ℕ) (s : ℝ) :
    ∑ i : Fin (m + 1), intervalBernstein a b m i s = 1 := by
  simp only [intervalBernstein_def]
  rw [Fin.sum_univ_eq_sum_range (fun ν ↦ (bernsteinPolynomial ℝ m ν).eval ((s - a) / (b - a))),
    ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum ℝ m, Polynomial.eval_one]

/-- Constant control points yield a constant `compositeBernsteinPiece`. -/
lemma compositeBernsteinPiece_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (t : Fin (n + 1) → ℝ) (m : ℕ) (v : E) (k : Fin n) (s : ℝ) :
    compositeBernsteinPiece t m (fun _ ↦ v) k s = v := by
  rw [compositeBernsteinPiece_apply, ← Finset.sum_smul, sum_intervalBernstein, one_smul]

/-- Left knot evaluation of `compositeBernsteinPiece`. -/
lemma compositeBernsteinPiece_left {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (t : Fin (n + 1) → ℝ) (m : ℕ) (P : Fin (m + 1) → E) (k : Fin n) :
    compositeBernsteinPiece t m P k (t k.castSucc) = P 0 := by
  rw [compositeBernsteinPiece_apply]
  have h0 : ∀ i : Fin (m + 1),
      intervalBernstein (t k.castSucc) (t k.succ) m i (t k.castSucc) • P i =
        if i = 0 then P 0 else 0 := fun i ↦ by
    rw [intervalBernstein_def, sub_self, zero_div, bernsteinPolynomial.eval_at_0]
    by_cases hi : i = 0
    · subst hi; simp
    · have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi, hne]
  simp [h0]

/-- Right knot evaluation of `compositeBernsteinPiece`. -/
lemma compositeBernsteinPiece_right {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    {t : Fin (n + 1) → ℝ} (m : ℕ) (P : Fin (m + 1) → E) {k : Fin n}
    (hk : t k.castSucc < t k.succ) :
    compositeBernsteinPiece t m P k (t k.succ) = P (Fin.last m) := by
  rw [compositeBernsteinPiece_apply]
  have hdiv : (t k.succ - t k.castSucc) / (t k.succ - t k.castSucc) = 1 :=
    div_self (sub_ne_zero.mpr hk.ne')
  have h1 : ∀ i : Fin (m + 1),
      intervalBernstein (t k.castSucc) (t k.succ) m i (t k.succ) • P i =
        if i = Fin.last m then P (Fin.last m) else 0 := fun i ↦ by
    rw [intervalBernstein_def, hdiv, bernsteinPolynomial.eval_at_1]
    by_cases hi : i = Fin.last m
    · subst hi; simp [Fin.val_last]
    · have hne : (i : ℕ) ≠ m := fun h ↦ hi (Fin.ext h)
      simp [hi, hne]
  simp [h1]

/-- Convex-hull property for `compositeBernsteinPiece` on `[t k.castSucc, t k.succ]`. -/
lemma compositeBernsteinPiece_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {t : Fin (n + 1) → ℝ} (m : ℕ) (P : Fin (m + 1) → E) {k : Fin n}
    (hk : t k.castSucc < t k.succ) {s : ℝ} (hs : s ∈ Set.Icc (t k.castSucc) (t k.succ)) :
    compositeBernsteinPiece t m P k s ∈ convexHull ℝ (Set.range P) := by
  rw [compositeBernsteinPiece_apply]
  have hpos : 0 < t k.succ - t k.castSucc := sub_pos.mpr hk
  have hu0 : 0 ≤ (s - t k.castSucc) / (t k.succ - t k.castSucc) :=
    div_nonneg (sub_nonneg.mpr hs.1) hpos.le
  have hu1 : (s - t k.castSucc) / (t k.succ - t k.castSucc) ≤ 1 :=
    (div_le_one hpos).mpr (sub_le_sub_right hs.2 _)
  refine (convex_convexHull ℝ (Set.range P)).sum_mem
    (fun i _ ↦ ?_) (sum_intervalBernstein _ _ m s)
    (fun i _ ↦ subset_convexHull ℝ (Set.range P) ⟨i, rfl⟩)
  rw [intervalBernstein_def, bernsteinPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _))
    (pow_nonneg (sub_nonneg.mpr hu1) _)

/-- Segment index selector for a composite Bernstein spline on knot grid `t`. -/
noncomputable def compositeBernsteinIndex {n : ℕ} (hn : 0 < n) (t : Fin (n + 1) → ℝ)
    (s : ℝ) : Fin n :=
  letI := Classical.dec
  if s < t (⟨0, hn⟩ : Fin n).succ then ⟨0, hn⟩
  else if h : ∃ k : Fin n, s ∈ Set.Ico (t k.castSucc) (t k.succ) then h.choose
  else ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- When `s < t 1`, `compositeBernsteinIndex` selects segment `0`. -/
lemma compositeBernsteinIndex_of_lt_succ_zero {n : ℕ} (hn : 0 < n) (t : Fin (n + 1) → ℝ)
    {s : ℝ} (hs : s < t (⟨0, hn⟩ : Fin n).succ) :
    compositeBernsteinIndex hn t s = ⟨0, hn⟩ := by
  simp only [compositeBernsteinIndex, hs, ↓reduceIte]

/-- When `s ∈ [t k.castSucc, t k.succ)`, `compositeBernsteinIndex` selects `k`. -/
lemma compositeBernsteinIndex_eq_of_mem_Ico {n : ℕ} (hn : 0 < n) {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) {k : Fin n} {s : ℝ} (hs : s ∈ Set.Ico (t k.castSucc) (t k.succ)) :
    compositeBernsteinIndex hn t s = k := by
  classical
  by_cases hk0 : k = ⟨0, hn⟩
  · subst hk0
    exact compositeBernsteinIndex_of_lt_succ_zero hn t hs.2
  · have hkpos : (⟨0, hn⟩ : Fin n).succ ≤ k.castSucc := by
      change 1 ≤ k.val
      have : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      omega
    have hnotlt : ¬ s < t (⟨0, hn⟩ : Fin n).succ :=
      not_lt_of_ge (le_trans (ht.monotone hkpos) hs.1)
    have hex : ∃ j : Fin n, s ∈ Set.Ico (t j.castSucc) (t j.succ) := ⟨k, hs⟩
    simp only [compositeBernsteinIndex, hnotlt, ↓reduceIte, hex, ↓reduceDIte]
    have hj := hex.choose_spec
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : hex.choose.succ ≤ k.castSucc := by
        change hex.choose.val + 1 ≤ k.val; exact hlt
      exact not_lt_of_ge (le_trans (ht.monotone hle) hs.1) hj.2
    · have hle : k.succ ≤ hex.choose.castSucc := by
        change k.val + 1 ≤ hex.choose.val; exact hgt
      exact not_lt_of_ge (le_trans (ht.monotone hle) hj.1) hs.2

/-- When `t (Fin.last n) ≤ s`, `compositeBernsteinIndex` selects the last segment `n - 1`. -/
lemma compositeBernsteinIndex_of_last_le {n : ℕ} (hn : 0 < n) {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) {s : ℝ} (hs : t (Fin.last n) ≤ s) :
    compositeBernsteinIndex hn t s = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  classical
  have hnot : ¬ ∃ k : Fin n, s ∈ Set.Ico (t k.castSucc) (t k.succ) := by
    rintro ⟨k, _, hlt⟩
    have hle : k.succ ≤ Fin.last n := Fin.le_last _
    exact not_lt_of_ge (le_trans (ht.monotone hle) hs) hlt
  have hnotlt : ¬ s < t (⟨0, hn⟩ : Fin n).succ :=
    not_lt_of_ge (le_trans (ht.monotone (Fin.le_last _)) hs)
  simp only [compositeBernsteinIndex, hnotlt, ↓reduceIte, hnot, ↓reduceDIte]

/-- Composite degree-`m` Bernstein spline over knot grid `t`. -/
noncomputable def compositeBernstein {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (hn : 0 < n) (t : Fin (n + 1) → ℝ) (m : ℕ) (P : Fin n → Fin (m + 1) → E) (s : ℝ) : E :=
  compositeBernsteinPiece t m (P (compositeBernsteinIndex hn t s))
    (compositeBernsteinIndex hn t s) s

/-- Pointwise evaluation formula for `Polynomial.compositeBernstein`. -/
lemma compositeBernstein_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (hn : 0 < n) (t : Fin (n + 1) → ℝ) (m : ℕ) (P : Fin n → Fin (m + 1) → E) (s : ℝ) :
    compositeBernstein hn t m P s =
      compositeBernsteinPiece t m (P (compositeBernsteinIndex hn t s))
        (compositeBernsteinIndex hn t s) s := by rfl

/-- Knot continuity predicate: adjacent segments agree at their shared interior knot. -/
def IsKnotContinuous {E : Type*} {n : ℕ} (m : ℕ) (P : Fin n → Fin (m + 1) → E) : Prop :=
  ∀ k : Fin (n - 1),
    P ⟨k.val, by omega⟩ (Fin.last m) = P ⟨k.val + 1, by omega⟩ 0

/-- Characterization of `Polynomial.IsKnotContinuous`. -/
lemma isKnotContinuous_iff {E : Type*} {n : ℕ} (m : ℕ) (P : Fin n → Fin (m + 1) → E) :
    IsKnotContinuous m P ↔
      ∀ k : Fin (n - 1), P ⟨k.val, by omega⟩ (Fin.last m) = P ⟨k.val + 1, by omega⟩ 0 := by
  rfl

/-- Right endpoint evaluation of `compositeBernstein` at `t (Fin.last n)`. -/
lemma compositeBernstein_right {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (hn : 0 < n) {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (m : ℕ)
    (P : Fin n → Fin (m + 1) → E) :
    compositeBernstein hn t m P (t (Fin.last n)) =
      P ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (Fin.last m) := by
  rw [compositeBernstein_apply, compositeBernsteinIndex_of_last_le hn ht le_rfl]
  have hsucc : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).succ = Fin.last n :=
    Fin.ext (by simp [Fin.val_last]; omega)
  rw [← hsucc]
  exact compositeBernsteinPiece_right m _ (ht Fin.castSucc_lt_succ)

/-- On each closed segment `[t k.castSucc, t k.succ]`, a knot-continuous `compositeBernstein`
agrees with its `k`-th piece `compositeBernsteinPiece t m (P k) k`. -/
lemma compositeBernstein_eqOn_Icc {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (hn : 0 < n) {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (m : ℕ)
    {P : Fin n → Fin (m + 1) → E} (hP : IsKnotContinuous m P) (k : Fin n) {s : ℝ}
    (hs : s ∈ Set.Icc (t k.castSucc) (t k.succ)) :
    compositeBernstein hn t m P s = compositeBernsteinPiece t m (P k) k s := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [compositeBernsteinPiece_right m (P k) (ht Fin.castSucc_lt_succ)]
    by_cases hkn : k.val + 1 < n
    · let kn : Fin n := ⟨k.val + 1, hkn⟩
      have hcast : kn.castSucc = k.succ := Fin.ext rfl
      have hmem : t k.succ ∈ Set.Ico (t kn.castSucc) (t kn.succ) :=
        ⟨by rw [hcast], by rw [← hcast]; exact ht Fin.castSucc_lt_succ⟩
      rw [compositeBernstein_apply, compositeBernsteinIndex_eq_of_mem_Ico hn ht hmem,
        ← hcast, compositeBernsteinPiece_left]
      exact (hP ⟨k.val, by omega⟩).symm
    · have hk_eq : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      have hlast : k.succ = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hlast, compositeBernstein_right hn ht m P, ← hk_eq]
  · rw [compositeBernstein_apply, compositeBernsteinIndex_eq_of_mem_Ico hn ht ⟨hs.1, hlt⟩]

end Polynomial

namespace Papers.arxiv_2301_04241

open scoped ContDiff Topology

section GeneralBezier

variable {E : Type*}

/-- Degree-`m` Bézier curve in a real vector space `E` determined by control points
`P : Fin (m + 1) → E`. -/
noncomputable def bezierCurve [AddCommMonoid E] [Module ℝ E] (m : ℕ)
    (P : Fin (m + 1) → E) (t : ℝ) : E :=
  ∑ i : Fin (m + 1), (bernsteinPolynomial ℝ m i).eval t • P i

/-- Function-level definitional unfolding of `bezierCurve`. -/
lemma bezierCurve_def [AddCommMonoid E] [Module ℝ E] (m : ℕ) (P : Fin (m + 1) → E) :
    bezierCurve m P = fun t ↦
      ∑ i : Fin (m + 1), (bernsteinPolynomial ℝ m i).eval t • P i := by rfl

/-- Pointwise evaluation formula for `bezierCurve`. -/
lemma bezierCurve_apply [AddCommMonoid E] [Module ℝ E] (m : ℕ) (P : Fin (m + 1) → E) (t : ℝ) :
    bezierCurve m P t =
      ∑ i : Fin (m + 1), (bernsteinPolynomial ℝ m i).eval t • P i := by rfl

/-- Bridge from `bezierCurve` to interval Bernstein basis functions on `[0, 1]`. -/
theorem bezierCurve_eq_sum_intervalBernstein [AddCommMonoid E] [Module ℝ E] (m : ℕ)
    (P : Fin (m + 1) → E) (t : ℝ) :
    bezierCurve m P t = ∑ i : Fin (m + 1), Polynomial.intervalBernstein 0 1 m i t • P i := by
  simp [bezierCurve_apply, Polynomial.intervalBernstein_def]

/-- Bridge from `bezierCurve` to a single-segment `Polynomial.compositeBernsteinPiece` on
`[0, 1]`. -/
theorem bezierCurve_eq_compositeBernsteinPiece [AddCommGroup E] [Module ℝ E] (m : ℕ)
    (P : Fin (m + 1) → E) (t : ℝ) :
    bezierCurve m P t =
      Polynomial.compositeBernsteinPiece (fun i : Fin 2 ↦ (i : ℝ)) m P 0 t := by
  rw [bezierCurve_eq_sum_intervalBernstein, Polynomial.compositeBernsteinPiece_apply]
  simp

/-- Constant control points produce a constant Bézier curve. -/
@[simp]
theorem bezierCurve_const [AddCommGroup E] [Module ℝ E] (m : ℕ) (v : E) (t : ℝ) :
    bezierCurve m (fun _ ↦ v) t = v := by
  rw [bezierCurve_eq_compositeBernsteinPiece]
  exact Polynomial.compositeBernsteinPiece_const _ m v 0 t

/-- Initial endpoint interpolation: `bezierCurve m P 0 = P 0`. -/
@[simp, grind =]
theorem bezierCurve_zero [AddCommGroup E] [Module ℝ E] (m : ℕ) (P : Fin (m + 1) → E) :
    bezierCurve m P 0 = P 0 := by
  rw [bezierCurve_eq_compositeBernsteinPiece]
  simpa using Polynomial.compositeBernsteinPiece_left (fun i : Fin 2 ↦ (i : ℝ)) m P 0

/-- Terminal endpoint interpolation: `bezierCurve m P 1 = P (Fin.last m)`. -/
@[simp, grind =]
theorem bezierCurve_one [AddCommGroup E] [Module ℝ E] (m : ℕ) (P : Fin (m + 1) → E) :
    bezierCurve m P 1 = P (Fin.last m) := by
  rw [bezierCurve_eq_compositeBernsteinPiece]
  have h01 : (fun i : Fin 2 ↦ (i : ℝ)) (0 : Fin 1).castSucc <
      (fun i : Fin 2 ↦ (i : ℝ)) (0 : Fin 1).succ := by norm_num
  simpa using Polynomial.compositeBernsteinPiece_right (t := fun i : Fin 2 ↦ (i : ℝ)) m P h01

/-- Convex-hull property: for `t ∈ [0, 1]`, `bezierCurve m P t` lies in the convex hull of its
control points `Set.range P`. -/
theorem bezierCurve_mem_convexHull [AddCommGroup E] [Module ℝ E] (m : ℕ)
    (P : Fin (m + 1) → E) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    bezierCurve m P t ∈ convexHull ℝ (Set.range P) := by
  rw [bezierCurve_eq_compositeBernsteinPiece]
  have h01 : (fun i : Fin 2 ↦ (i : ℝ)) (0 : Fin 1).castSucc <
      (fun i : Fin 2 ↦ (i : ℝ)) (0 : Fin 1).succ := by norm_num
  exact Polynomial.compositeBernsteinPiece_mem_convexHull m P h01 (by simpa using ht)

/-- Every degree-`m` Bézier curve is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_bezierCurve [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    (P : Fin (m + 1) → E) : ContDiff ℝ ∞ (bezierCurve m P) := by
  rw [bezierCurve_def]
  refine ContDiff.sum fun i _ ↦ ?_
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  exact ((contDiff_const.mul (contDiff_id.pow _)).mul
    ((contDiff_const.sub contDiff_id).pow _)).smul contDiff_const

end GeneralBezier

section CubicBezier

variable {E : Type*}

/-- Cubic Bézier curve on `[0, 1]` with control points `P₀, P₁, P₂, P₃` in `E`. -/
noncomputable def cubicBezier [AddCommMonoid E] [Module ℝ E]
    (P₀ P₁ P₂ P₃ : E) (t : ℝ) : E :=
  bezierCurve 3 ![P₀, P₁, P₂, P₃] t

/-- Function-level definitional unfolding of `cubicBezier`. -/
lemma cubicBezier_def [AddCommMonoid E] [Module ℝ E] (P₀ P₁ P₂ P₃ : E) :
    cubicBezier P₀ P₁ P₂ P₃ = bezierCurve 3 ![P₀, P₁, P₂, P₃] := by rfl

/-- Explicit cubic Bernstein expansion of `cubicBezier P₀ P₁ P₂ P₃ t`. -/
theorem cubicBezier_apply [AddCommMonoid E] [Module ℝ E] (P₀ P₁ P₂ P₃ : E) (t : ℝ) :
    cubicBezier P₀ P₁ P₂ P₃ t =
      (1 - t) ^ 3 • P₀ + (3 * (1 - t) ^ 2 * t) • P₁ +
        (3 * (1 - t) * t ^ 2) • P₂ + t ^ 3 • P₃ := by
  rw [cubicBezier, bezierCurve_apply, Fin.sum_univ_four]
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  have h1 : (3 : ℝ) * t * (1 - t) ^ 2 = 3 * (1 - t) ^ 2 * t := by ring
  have h2 : (3 : ℝ) * t ^ 2 * (1 - t) = 3 * (1 - t) * t ^ 2 := by ring
  rw [h1, h2]

/-- Left endpoint of a cubic Bézier segment: `cubicBezier P₀ P₁ P₂ P₃ 0 = P₀`. -/
@[simp, grind =]
theorem cubicBezier_zero [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ P₃ : E) :
    cubicBezier P₀ P₁ P₂ P₃ 0 = P₀ := by
  rw [cubicBezier, bezierCurve_zero]; rfl

/-- Right endpoint of a cubic Bézier segment: `cubicBezier P₀ P₁ P₂ P₃ 1 = P₃`. -/
@[simp, grind =]
theorem cubicBezier_one [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ P₃ : E) :
    cubicBezier P₀ P₁ P₂ P₃ 1 = P₃ := by
  rw [cubicBezier, bezierCurve_one]; rfl

/-- Analytic first derivative expression `B'(t)` of `cubicBezier P₀ P₁ P₂ P₃`. -/
def cubicBezierDeriv [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ P₃ : E) (t : ℝ) : E :=
  (-3 * (1 - t) ^ 2) • P₀ + (3 * (3 * t ^ 2 - 4 * t + 1)) • P₁ +
    (3 * t * (2 - 3 * t)) • P₂ + (3 * t ^ 2) • P₃

/-- Definitional unfolding of `cubicBezierDeriv`. -/
lemma cubicBezierDeriv_def [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ P₃ : E) :
    cubicBezierDeriv P₀ P₁ P₂ P₃ = fun t ↦
      (-3 * (1 - t) ^ 2) • P₀ + (3 * (3 * t ^ 2 - 4 * t + 1)) • P₁ +
        (3 * t * (2 - 3 * t)) • P₂ + (3 * t ^ 2) • P₃ := by rfl

/-- Analytic second derivative expression `B''(t)` of `cubicBezier P₀ P₁ P₂ P₃`. -/
def cubicBezierSecondDeriv [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ P₃ : E) (t : ℝ) : E :=
  (6 * (1 - t)) • P₀ + (6 * (3 * t - 2)) • P₁ + (6 * (1 - 3 * t)) • P₂ + (6 * t) • P₃

/-- Definitional unfolding of `cubicBezierSecondDeriv`. -/
lemma cubicBezierSecondDeriv_def [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ P₃ : E) :
    cubicBezierSecondDeriv P₀ P₁ P₂ P₃ = fun t ↦
      (6 * (1 - t)) • P₀ + (6 * (3 * t - 2)) • P₁ + (6 * (1 - 3 * t)) • P₂ + (6 * t) • P₃ := by
  rfl

section CubicCalculus

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every cubic Bézier curve is `C^∞` on `ℝ`. -/
theorem contDiff_cubicBezier (P₀ P₁ P₂ P₃ : E) :
    ContDiff ℝ ∞ (cubicBezier P₀ P₁ P₂ P₃) :=
  contDiff_bezierCurve 3 ![P₀, P₁, P₂, P₃]

/-- First derivative of a cubic Bézier curve at every `t : ℝ`. -/
theorem hasDerivAt_cubicBezier (P₀ P₁ P₂ P₃ : E) (t : ℝ) :
    HasDerivAt (cubicBezier P₀ P₁ P₂ P₃) (cubicBezierDeriv P₀ P₁ P₂ P₃ t) t := by
  have hfun : cubicBezier P₀ P₁ P₂ P₃ = fun x ↦
      (1 - x) ^ 3 • P₀ + (3 * (1 - x) ^ 2 * x) • P₁ +
        (3 * (1 - x) * x ^ 2) • P₂ + x ^ 3 • P₃ := funext (cubicBezier_apply P₀ P₁ P₂ P₃)
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
    by simpa using (hasDerivAt_id' t).const_sub 1
  have hd0 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (-3 * (1 - t) ^ 2) t :=
    (h1.fun_pow 3).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun x : ℝ ↦ 3 * (1 - x) ^ 2 * x) (3 * (3 * t ^ 2 - 4 * t + 1)) t :=
    (((h1.fun_pow 2).const_mul (3 : ℝ)).mul (hasDerivAt_id' t)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 3 * (1 - x) * x ^ 2) (3 * t * (2 - 3 * t)) t :=
    ((h1.const_mul (3 : ℝ)).mul (hasDerivAt_pow 2 t)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t :=
    (hasDerivAt_pow 3 t).congr_deriv (by ring)
  exact (((hd0.smul_const P₀).add (hd1.smul_const P₁)).add (hd2.smul_const P₂)).add
    (hd3.smul_const P₃)

/-- Pointwise first derivative formula for `cubicBezier`. -/
theorem deriv_cubicBezier (P₀ P₁ P₂ P₃ : E) (t : ℝ) :
    deriv (cubicBezier P₀ P₁ P₂ P₃) t = cubicBezierDeriv P₀ P₁ P₂ P₃ t :=
  (hasDerivAt_cubicBezier P₀ P₁ P₂ P₃ t).deriv

/-- Explicit expanded first derivative formula for `cubicBezier`. -/
theorem deriv_cubicBezier_apply (P₀ P₁ P₂ P₃ : E) (t : ℝ) :
    deriv (cubicBezier P₀ P₁ P₂ P₃) t =
      (-3 * (1 - t) ^ 2) • P₀ + (3 * (3 * t ^ 2 - 4 * t + 1)) • P₁ +
        (3 * t * (2 - 3 * t)) • P₂ + (3 * t ^ 2) • P₃ :=
  deriv_cubicBezier P₀ P₁ P₂ P₃ t

/-- Endpoint derivative at `t = 0`: `B'(0) = 3 • (P₁ - P₀)`. -/
@[simp, grind =]
theorem deriv_cubicBezier_zero (P₀ P₁ P₂ P₃ : E) :
    deriv (cubicBezier P₀ P₁ P₂ P₃) 0 = (3 : ℝ) • (P₁ - P₀) := by
  rw [deriv_cubicBezier_apply]; norm_num; module

/-- Endpoint derivative at `t = 1`: `B'(1) = 3 • (P₃ - P₂)`. -/
@[simp, grind =]
theorem deriv_cubicBezier_one (P₀ P₁ P₂ P₃ : E) :
    deriv (cubicBezier P₀ P₁ P₂ P₃) 1 = (3 : ℝ) • (P₃ - P₂) := by
  rw [deriv_cubicBezier_apply]; norm_num; module

/-- Second derivative of a cubic Bézier curve via `HasDerivAt` of its first derivative. -/
theorem hasDerivAt_deriv_cubicBezier (P₀ P₁ P₂ P₃ : E) (t : ℝ) :
    HasDerivAt (deriv (cubicBezier P₀ P₁ P₂ P₃)) (cubicBezierSecondDeriv P₀ P₁ P₂ P₃ t) t := by
  have hfun : deriv (cubicBezier P₀ P₁ P₂ P₃) = cubicBezierDeriv P₀ P₁ P₂ P₃ :=
    funext (deriv_cubicBezier P₀ P₁ P₂ P₃)
  rw [hfun, cubicBezierDeriv_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
    by simpa using (hasDerivAt_id' t).const_sub 1
  have hd0 : HasDerivAt (fun x : ℝ ↦ -3 * (1 - x) ^ 2) (6 * (1 - t)) t :=
    ((h1.fun_pow 2).const_mul (-3 : ℝ)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun x : ℝ ↦ 3 * (3 * x ^ 2 - 4 * x + 1)) (6 * (3 * t - 2)) t :=
    ((((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).sub ((hasDerivAt_id' t).const_mul (4 : ℝ))).add_const
      (1 : ℝ) |>.const_mul (3 : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 3 * x * (2 - 3 * x)) (6 * (1 - 3 * t)) t := by
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 - 3 * x) (-3) t := by
      simpa using ((hasDerivAt_id' t).const_mul (3 : ℝ)).const_sub 2
    exact (((hasDerivAt_id' t).const_mul (3 : ℝ)).mul h2).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).congr_deriv (by ring)
  exact (((hd0.smul_const P₀).add (hd1.smul_const P₁)).add (hd2.smul_const P₂)).add
    (hd3.smul_const P₃)

/-- Second iterated derivative formula for `cubicBezier`. -/
theorem iteratedDeriv_two_cubicBezier (P₀ P₁ P₂ P₃ : E) (t : ℝ) :
    iteratedDeriv 2 (cubicBezier P₀ P₁ P₂ P₃) t = cubicBezierSecondDeriv P₀ P₁ P₂ P₃ t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_cubicBezier P₀ P₁ P₂ P₃ t).deriv

/-- Explicit expanded second iterated derivative formula for `cubicBezier`. -/
theorem iteratedDeriv_two_cubicBezier_apply (P₀ P₁ P₂ P₃ : E) (t : ℝ) :
    iteratedDeriv 2 (cubicBezier P₀ P₁ P₂ P₃) t =
      (6 * (1 - t)) • P₀ + (6 * (3 * t - 2)) • P₁ +
        (6 * (1 - 3 * t)) • P₂ + (6 * t) • P₃ :=
  iteratedDeriv_two_cubicBezier P₀ P₁ P₂ P₃ t

/-- Endpoint second derivative at `t = 0`: `B''(0) = 6 • (P₀ - 2 • P₁ + P₂)`. -/
@[simp, grind =]
theorem iteratedDeriv_two_cubicBezier_zero (P₀ P₁ P₂ P₃ : E) :
    iteratedDeriv 2 (cubicBezier P₀ P₁ P₂ P₃) 0 = (6 : ℝ) • (P₀ - (2 : ℝ) • P₁ + P₂) := by
  rw [iteratedDeriv_two_cubicBezier_apply]; norm_num; module

/-- Endpoint second derivative at `t = 1`: `B''(1) = 6 • (P₁ - 2 • P₂ + P₃)`. -/
@[simp, grind =]
theorem iteratedDeriv_two_cubicBezier_one (P₀ P₁ P₂ P₃ : E) :
    iteratedDeriv 2 (cubicBezier P₀ P₁ P₂ P₃) 1 = (6 : ℝ) • (P₁ - (2 : ℝ) • P₂ + P₃) := by
  rw [iteratedDeriv_two_cubicBezier_apply]; norm_num; module

end CubicCalculus

end CubicBezier

section KnotMatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eq_of_smul_eq_smul {c : ℝ} (hc : c ≠ 0) {x y : E} (h : c • x = c • y) :
    x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

/-- Exact $C^1$ knot matching equivalence (`eq:con1` ↔ `eq:res1` at lines 573 and 580):
`B_{prev}'(1) = B_{next}'(0)` holds if and only if `P_{prev,2} = 2 • C_{mid} - P_{next,1}`. -/
theorem cubicBezier_deriv_match_iff (Cprev Pprev₁ Pprev₂ Cmid Pnext₁ Pnext₂ Cnext : E) :
    deriv (cubicBezier Cprev Pprev₁ Pprev₂ Cmid) 1 =
        deriv (cubicBezier Cmid Pnext₁ Pnext₂ Cnext) 0 ↔
      Pprev₂ = (2 : ℝ) • Cmid - Pnext₁ := by
  rw [deriv_cubicBezier_one, deriv_cubicBezier_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := eq_of_smul_eq_smul (by norm_num : (3 : ℝ) ≠ 0) h
    have : Pprev₂ = (2 : ℝ) • Cmid - Pnext₁ - (Cmid - Pprev₂ - (Pnext₁ - Cmid)) := by module
    rw [h', sub_self, sub_zero] at this
    exact this
  · rw [h]; congr 1; module

/-- Exact $C^2$ knot matching equivalence (`eq:con2` ↔ `eq:res2` at lines 574 and 587):
`B_{prev}''(1) = B_{next}''(0)` holds if and only if
`P_{prev,1} + 2 • P_{next,1} = P_{next,2} + 2 • P_{prev,2}`. -/
theorem cubicBezier_secondDeriv_match_iff
    (Cprev Pprev₁ Pprev₂ Cmid Pnext₁ Pnext₂ Cnext : E) :
    iteratedDeriv 2 (cubicBezier Cprev Pprev₁ Pprev₂ Cmid) 1 =
        iteratedDeriv 2 (cubicBezier Cmid Pnext₁ Pnext₂ Cnext) 0 ↔
      Pprev₁ + (2 : ℝ) • Pnext₁ = Pnext₂ + (2 : ℝ) • Pprev₂ := by
  rw [iteratedDeriv_two_cubicBezier_one, iteratedDeriv_two_cubicBezier_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := eq_of_smul_eq_smul (by norm_num : (6 : ℝ) ≠ 0) h
    have hdiff := congrArg (· - (Cmid - (2 : ℝ) • Pnext₁ + Pnext₂)) h'
    rw [sub_self] at hdiff
    have : Pprev₁ + (2 : ℝ) • Pnext₁ =
        Pnext₂ + (2 : ℝ) • Pprev₂ +
          ((Pprev₁ - (2 : ℝ) • Pprev₂ + Cmid) - (Cmid - (2 : ℝ) • Pnext₁ + Pnext₂)) := by module
    rw [this, hdiff, add_zero]
  · have : (Pprev₁ - (2 : ℝ) • Pprev₂ + Cmid) - (Cmid - (2 : ℝ) • Pnext₁ + Pnext₂) =
        (Pprev₁ + (2 : ℝ) • Pnext₁) - (Pnext₂ + (2 : ℝ) • Pprev₂) := by module
    rw [h, sub_self] at this
    congr 1; exact sub_eq_zero.mp this

/-- Eliminated $C^2$ tridiagonal relation (`eq:res3` at line 595): given the $C^1$ matching
substitutions `P_{prev,2} = 2 • C_{mid} - P_{next,1}` and `P_{next,2} = 2 • C_{next} - P_{next2,1}`,
`B_{prev}''(1) = B_{next}''(0)` is equivalent to
`P_{prev,1} + 4 • P_{next,1} + P_{next2,1} = 4 • C_{mid} + 2 • C_{next}`. -/
theorem cubicBezier_c2_eliminated_iff
    (Cprev Pprev₁ Pprev₂ Cmid Pnext₁ Pnext₂ Cnext Pnext₂₁ : E)
    (hc1 : Pprev₂ = (2 : ℝ) • Cmid - Pnext₁)
    (hc2 : Pnext₂ = (2 : ℝ) • Cnext - Pnext₂₁) :
    iteratedDeriv 2 (cubicBezier Cprev Pprev₁ Pprev₂ Cmid) 1 =
        iteratedDeriv 2 (cubicBezier Cmid Pnext₁ Pnext₂ Cnext) 0 ↔
      Pprev₁ + (4 : ℝ) • Pnext₁ + Pnext₂₁ = (4 : ℝ) • Cmid + (2 : ℝ) • Cnext := by
  rw [cubicBezier_secondDeriv_match_iff, hc1, hc2]
  have hid : (Pprev₁ + (4 : ℝ) • Pnext₁ + Pnext₂₁) - ((4 : ℝ) • Cmid + (2 : ℝ) • Cnext) =
      (Pprev₁ + (2 : ℝ) • Pnext₁) -
        (((2 : ℝ) • Cnext - Pnext₂₁) + (2 : ℝ) • ((2 : ℝ) • Cmid - Pnext₁)) := by module
  rw [← sub_eq_zero, ← hid, sub_eq_zero]

/-- Gluing two `C²` functions at `a` when `g` agrees near `a` with `g₀` and the `0, 1, 2`-th
iterated derivatives of `f` and `g₀` match at `a`. -/
lemma contDiff_two_glue_at {f g g₀ : ℝ → E} (a : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hev : g =ᶠ[𝓝 a] g₀)
    (hjet : ∀ i ≤ 2, iteratedDeriv i f a = iteratedDeriv i g₀ a) :
    ContDiff ℝ 2 (fun t : ℝ ↦ if a ≤ t then f t else g t) := by
  let f' : ℝ → E := fun u ↦ f (u + a)
  let g' : ℝ → E := fun u ↦ g (u + a)
  have hf' : ContDiff ℝ 2 f' := hf.comp ((contDiff_id (n := 2)).add contDiff_const)
  have hg' : ContDiff ℝ 2 g' := hg.comp ((contDiff_id (n := 2)).add contDiff_const)
  have hjet' : ∀ i ≤ 2, iteratedDeriv i f' 0 = iteratedDeriv i g' 0 := fun i hi ↦ by
    have hev' : g' =ᶠ[𝓝 0] fun u ↦ g₀ (u + a) := by
      have h0 : ContinuousAt (fun u : ℝ ↦ u + a) 0 :=
        (continuous_id.add continuous_const).continuousAt
      rw [ContinuousAt, zero_add] at h0
      exact h0.eventually hev
    rw [hev'.iteratedDeriv_eq i]
    dsimp only [f']
    rw [iteratedDeriv_comp_add_const, iteratedDeriv_comp_add_const]
    dsimp only; rw [zero_add]
    exact hjet i hi
  have hcomp : ContDiff ℝ 2 (fun t : ℝ ↦ (fun u ↦ if 0 ≤ u then f' u else g' u) (t - a)) :=
    (ContDiff.if_nonneg hf' hg' hjet').comp ((contDiff_id (n := 2)).sub contDiff_const)
  rw [show (fun t : ℝ ↦ if a ≤ t then f t else g t) =
      fun t : ℝ ↦ (fun u ↦ if 0 ≤ u then f' u else g' u) (t - a) from funext fun t ↦ by
    by_cases hat : a ≤ t
    · simp [f', hat, sub_nonneg.mpr hat]
    · simp [g', hat, show ¬ (0 ≤ t - a) from fun h ↦ hat (sub_nonneg.mp h)]]
  exact hcomp

end KnotMatching

section MatrixInversion

/-- Over any real vector space `E`, if `A : Matrix m m ℝ` is a unit, then `∑ j, A i j • x j = b i`
is equivalent to `x i = ∑ j, A⁻¹ i j • b j`. -/
theorem matrix_smul_sum_eq_iff_eq_inv {m E : Type*} [Fintype m] [DecidableEq m]
    [AddCommGroup E] [Module ℝ E] {A : Matrix m m ℝ} (hA : IsUnit A) (x b : m → E) :
    (∀ i, ∑ j : m, A i j • x j = b i) ↔ (∀ i, x i = ∑ j : m, A⁻¹ i j • b j) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hmulL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hmulR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · calc
      x i = ∑ k : m, (1 : Matrix m m ℝ) i k • x k := by simp [Matrix.one_apply]
      _ = ∑ k : m, (∑ j : m, A⁻¹ i j * A j k) • x k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Matrix.mul_apply, hmulL]
      _ = ∑ j : m, A⁻¹ i j • ∑ k : m, A j k • x k := by
          simp_rw [Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
          simp_rw [← Finset.smul_sum]
      _ = ∑ j : m, A⁻¹ i j • b j := Finset.sum_congr rfl fun j _ ↦ by rw [h j]
  · calc
      ∑ j : m, A i j • x j = ∑ j : m, A i j • ∑ k : m, A⁻¹ j k • b k :=
          Finset.sum_congr rfl fun j _ ↦ by rw [h j]
      _ = ∑ k : m, (∑ j : m, A i j * A⁻¹ j k) • b k := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          simp_rw [← Finset.sum_smul]
      _ = ∑ k : m, (1 : Matrix m m ℝ) i k • b k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Matrix.mul_apply, hmulR]
      _ = b i := by simp [Matrix.one_apply]

/-- Unique solvability of `∑ j, A i j • x j = b i` over any real vector space `E` when
`IsUnit (A : Matrix m m ℝ)`. -/
theorem existsUnique_matrix_smul_sum_eq {m E : Type*} [Fintype m] [DecidableEq m]
    [AddCommGroup E] [Module ℝ E] {A : Matrix m m ℝ} (hA : IsUnit A) (b : m → E) :
    ∃! x : m → E, ∀ i, ∑ j : m, A i j • x j = b i :=
  ⟨fun i ↦ ∑ j : m, A⁻¹ i j • b j, (matrix_smul_sum_eq_iff_eq_inv hA _ b).mpr (fun _ ↦ rfl),
    fun y hy ↦ funext ((matrix_smul_sum_eq_iff_eq_inv hA y b).mp hy)⟩

end MatrixInversion

section OpenSpline

variable {E : Type*}

/-- Left boundary slope equivalence (`eq:bcon1` ↔ `eq:bres1` at lines 609 and 623):
`B₁'(0) = cLeft` holds iff `P₁₁ = (1 / 3) • (cLeft + 3 • C₀)`. -/
theorem openBezier_left_slope_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₀ P₁₁ P₁₂ C₁ cLeft : E) :
    deriv (cubicBezier C₀ P₁₁ P₁₂ C₁) 0 = cLeft ↔
      P₁₁ = (1 / 3 : ℝ) • (cLeft + (3 : ℝ) • C₀) := by
  rw [deriv_cubicBezier_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg ((1 / 3 : ℝ) • ·) h
    have hid : P₁₁ - (1 / 3 : ℝ) • (cLeft + (3 : ℝ) • C₀) =
        ((1 / 3 : ℝ) • (3 : ℝ) • (P₁₁ - C₀)) - (1 / 3 : ℝ) • cLeft := by module
    rw [h', sub_self] at hid
    exact sub_eq_zero.mp hid
  · rw [h]; module

/-- Right boundary slope equivalence (`eq:bcon2` ↔ `eq:bres2` at lines 616 and 630):
`Bₙ'(1) = cRight` holds iff `Pₙ₂ = (1 / 3) • (3 • Cₙ - cRight)`. -/
theorem openBezier_right_slope_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Cprev Pn₁ Pn₂ Cn cRight : E) :
    deriv (cubicBezier Cprev Pn₁ Pn₂ Cn) 1 = cRight ↔
      Pn₂ = (1 / 3 : ℝ) • ((3 : ℝ) • Cn - cRight) := by
  rw [deriv_cubicBezier_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg ((1 / 3 : ℝ) • ·) h
    have hid : Pn₂ - (1 / 3 : ℝ) • ((3 : ℝ) • Cn - cRight) =
        (1 / 3 : ℝ) • cRight - (1 / 3 : ℝ) • (3 : ℝ) • (Cn - Pn₂) := by module
    rw [h', sub_self] at hid
    exact sub_eq_zero.mp hid
  · rw [h]; module

/-- Eliminated terminal $C^2$ equation (`eq:bres3` at line 637): substituting `eq:res1` and
`eq:bres2` into `eq:res2` at the last interior knot gives
`P_{(n-1)1} + 4 • P_{n1} = 4 • C_{n-1} + C_n - (1 / 3) • cRight`. -/
theorem openBezier_last_c2_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Cprev Pprev₁ Pprev₂ Cmid Pn₁ Pn₂ Cn cRight : E)
    (hc1 : Pprev₂ = (2 : ℝ) • Cmid - Pn₁)
    (hright : Pn₂ = (1 / 3 : ℝ) • ((3 : ℝ) • Cn - cRight)) :
    iteratedDeriv 2 (cubicBezier Cprev Pprev₁ Pprev₂ Cmid) 1 =
        iteratedDeriv 2 (cubicBezier Cmid Pn₁ Pn₂ Cn) 0 ↔
      Pprev₁ + (4 : ℝ) • Pn₁ = (4 : ℝ) • Cmid + Cn - (1 / 3 : ℝ) • cRight := by
  rw [cubicBezier_secondDeriv_match_iff, hc1, hright]
  have hid : (Pprev₁ + (4 : ℝ) • Pn₁) - ((4 : ℝ) • Cmid + Cn - (1 / 3 : ℝ) • cRight) =
      (Pprev₁ + (2 : ℝ) • Pn₁) -
        ((1 / 3 : ℝ) • ((3 : ℝ) • Cn - cRight) + (2 : ℝ) • ((2 : ℝ) • Cmid - Pn₁)) := by module
  rw [← sub_eq_zero, ← hid, sub_eq_zero]

/-- `n × n` tridiagonal coefficient matrix for the open clamped cubic Bézier spline
(`P₁,₁, ..., P_{n,1}`): row `0` is `[1, 0, ...]`, interior rows `0 < i < n - 1` are
`[..., 1, 4, 1, ...]`, and the last row `i = n - 1` (`n ≥ 2`) is `[..., 1, 4]`. -/
def openBezierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j = i then 1 else 0)
    else if i.val + 1 < n then
      (if j.val + 1 = i.val then 1 else if j = i then 4 else if j.val = i.val + 1 then 1 else 0)
    else (if j.val + 1 = i.val then 1 else if j = i then 4 else 0)

/-- Definitional unfolding of `openBezierMatrix`. -/
lemma openBezierMatrix_def (n : ℕ) :
    openBezierMatrix n = Matrix.of fun i j ↦
      if i.val = 0 then (if j = i then 1 else 0)
      else if i.val + 1 < n then
        (if j.val + 1 = i.val then 1 else if j = i then 4 else if j.val = i.val + 1 then 1 else 0)
      else (if j.val + 1 = i.val then 1 else if j = i then 4 else 0) := by rfl

/-- Entrywise evaluation of `openBezierMatrix`. -/
@[simp, grind =]
lemma openBezierMatrix_apply (n : ℕ) (i j : Fin n) :
    openBezierMatrix n i j =
      if i.val = 0 then (if j = i then 1 else 0)
      else if i.val + 1 < n then
        (if j.val + 1 = i.val then 1 else if j = i then 4 else if j.val = i.val + 1 then 1 else 0)
      else (if j.val + 1 = i.val then 1 else if j = i then 4 else 0) := by rfl

private lemma sum_erase_ite_le_one {α : Type*} [Fintype α] [DecidableEq α] (i j₀ : α) :
    (∑ j ∈ Finset.univ.erase i, if j = j₀ then (1 : ℝ) else 0) ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
    fun _ _ _ ↦ by split_ifs <;> norm_num).trans ?_
  simp

/-- Every row of `openBezierMatrix n` has diagonal dominance margin at least `1`. -/
theorem openBezierMatrix_rowDomMargin_ge_one (n : ℕ) (i : Fin n) :
    1 ≤ (openBezierMatrix n).rowDomMargin i := by
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]
  by_cases hi0 : i.val = 0
  · have hdiag : ‖openBezierMatrix n i i‖ = 1 := by simp [hi0]
    have hoff : (∑ j ∈ Finset.univ.erase i, ‖openBezierMatrix n i j‖) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hi0, (Finset.mem_erase.mp hj).1]
    rw [hdiag, hoff]; norm_num
  · let prev : Fin n := ⟨i.val - 1, by omega⟩
    have hprev : ∀ j : Fin n, j.val + 1 = i.val → j = prev := fun j h ↦
      Fin.ext (by dsimp [prev]; omega)
    by_cases hin : i.val + 1 < n
    · let nxt : Fin n := ⟨i.val + 1, hin⟩
      have hnxt : ∀ j : Fin n, j.val = i.val + 1 → j = nxt := fun j h ↦
        Fin.ext (by dsimp [nxt]; omega)
      have hdiag : ‖openBezierMatrix n i i‖ = 4 := by simp [hi0, hin]
      have hle : ∀ j ∈ Finset.univ.erase i, ‖openBezierMatrix n i j‖ ≤
          (if j = prev then (1 : ℝ) else 0) + (if j = nxt then (1 : ℝ) else 0) := fun j hj ↦ by
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [openBezierMatrix_apply, hi0, ↓reduceIte, hin]
        by_cases h1 : j.val + 1 = i.val
        · rw [ite_eq_left h1, hprev j h1]; norm_num; split_ifs <;> norm_num
        · rw [ite_eq_right h1, ite_eq_right hne]
          by_cases h2 : j.val = i.val + 1
          · rw [ite_eq_left h2, hnxt j h2]; norm_num; split_ifs <;> norm_num
          · rw [ite_eq_right h2]; norm_num; split_ifs <;> norm_num
      have hoff : (∑ j ∈ Finset.univ.erase i, ‖openBezierMatrix n i j‖) ≤ 2 := by
        refine (Finset.sum_le_sum hle).trans ?_
        rw [Finset.sum_add_distrib]
        linarith [sum_erase_ite_le_one i prev, sum_erase_ite_le_one i nxt]
      rw [hdiag]; linarith
    · have hdiag : ‖openBezierMatrix n i i‖ = 4 := by simp [hi0, hin]
      have hle : ∀ j ∈ Finset.univ.erase i, ‖openBezierMatrix n i j‖ ≤
          if j = prev then (1 : ℝ) else 0 := fun j hj ↦ by
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [openBezierMatrix_apply, hi0, ↓reduceIte, hin]
        by_cases h1 : j.val + 1 = i.val
        · rw [ite_eq_left h1, hprev j h1]; norm_num
        · rw [ite_eq_right h1, ite_eq_right hne]; norm_num; split_ifs <;> norm_num
      have hoff : (∑ j ∈ Finset.univ.erase i, ‖openBezierMatrix n i j‖) ≤ 1 :=
        (Finset.sum_le_sum hle).trans (sum_erase_ite_le_one i prev)
      rw [hdiag]; linarith

/-- `openBezierMatrix n` is strictly row diagonally dominant for every `n : ℕ`. -/
theorem openBezierMatrix_strictlyRowDiagDominant (n : ℕ) :
    (openBezierMatrix n).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin zero_lt_one
    (openBezierMatrix_rowDomMargin_ge_one n)

/-- `openBezierMatrix n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem openBezierMatrix_isUnit (n : ℕ) : IsUnit (openBezierMatrix n) :=
  (openBezierMatrix_strictlyRowDiagDominant n).isUnit

/-- Right-hand side vector for the open clamped cubic Bézier spline tridiagonal system. -/
noncomputable def openBezierRhs [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (i : Fin n) : E :=
  if i.val = 0 then (1 / 3 : ℝ) • (cLeft + (3 : ℝ) • C 0)
  else if i.val + 1 < n then (4 : ℝ) • C i.castSucc + (2 : ℝ) • C i.succ
  else (4 : ℝ) • C i.castSucc + C i.succ - (1 / 3 : ℝ) • cRight

/-- Definitional unfolding of `openBezierRhs`. -/
lemma openBezierRhs_def [AddCommGroup E] [Module ℝ E] (n : ℕ) (C : Fin (n + 1) → E)
    (cLeft cRight : E) :
    openBezierRhs n C cLeft cRight = fun i ↦
      if i.val = 0 then (1 / 3 : ℝ) • (cLeft + (3 : ℝ) • C 0)
      else if i.val + 1 < n then (4 : ℝ) • C i.castSucc + (2 : ℝ) • C i.succ
      else (4 : ℝ) • C i.castSucc + C i.succ - (1 / 3 : ℝ) • cRight := by rfl

/-- Unique solution `P₁ : Fin n → E` for the first intermediate control points of the open
clamped cubic Bézier spline. -/
noncomputable def openBezierP1 [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (i : Fin n) : E :=
  ∑ j : Fin n, (openBezierMatrix n)⁻¹ i j • openBezierRhs n C cLeft cRight j

/-- Definitional unfolding of `openBezierP1`. -/
lemma openBezierP1_def [AddCommGroup E] [Module ℝ E] (n : ℕ) (C : Fin (n + 1) → E)
    (cLeft cRight : E) :
    openBezierP1 n C cLeft cRight = fun i ↦
      ∑ j : Fin n, (openBezierMatrix n)⁻¹ i j • openBezierRhs n C cLeft cRight j := by rfl

/-- Second intermediate control points `P₂ : Fin n → E` of the open clamped cubic Bézier spline,
determined by `eq:res1` at interior knots and `eq:bres2` at the right endpoint. -/
noncomputable def openBezierP2 [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (k : Fin n) : E :=
  if hk : k.val + 1 < n then
    (2 : ℝ) • C k.succ - openBezierP1 n C cLeft cRight ⟨k.val + 1, hk⟩
  else (1 / 3 : ℝ) • ((3 : ℝ) • C k.succ - cRight)

/-- Definitional unfolding of `openBezierP2`. -/
lemma openBezierP2_def [AddCommGroup E] [Module ℝ E] (n : ℕ) (C : Fin (n + 1) → E)
    (cLeft cRight : E) :
    openBezierP2 n C cLeft cRight = fun k ↦
      if hk : k.val + 1 < n then
        (2 : ℝ) • C k.succ - openBezierP1 n C cLeft cRight ⟨k.val + 1, hk⟩
      else (1 / 3 : ℝ) • ((3 : ℝ) • C k.succ - cRight) := by rfl

/-- Cubic Bézier segment control points `Fin n → Fin 4 → E` for the open clamped cubic spline. -/
noncomputable def openBezierControlPoints [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (k : Fin n) : Fin 4 → E :=
  ![C k.castSucc, openBezierP1 n C cLeft cRight k,
    openBezierP2 n C cLeft cRight k, C k.succ]

/-- Definitional unfolding of `openBezierControlPoints`. -/
lemma openBezierControlPoints_def [AddCommGroup E] [Module ℝ E] (n : ℕ) (C : Fin (n + 1) → E)
    (cLeft cRight : E) :
    openBezierControlPoints n C cLeft cRight = fun k ↦
      ![C k.castSucc, openBezierP1 n C cLeft cRight k,
        openBezierP2 n C cLeft cRight k, C k.succ] := by rfl

private lemma openBezierMatrix_smul_sum [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (x : Fin n → E) (i : Fin n) :
    ∑ j : Fin n, openBezierMatrix n i j • x j =
      if i.val = 0 then x i
      else if hin : i.val + 1 < n then
        x ⟨i.val - 1, by omega⟩ + (4 : ℝ) • x i + x ⟨i.val + 1, hin⟩
      else x ⟨i.val - 1, by omega⟩ + (4 : ℝ) • x i := by
  by_cases hi0 : i.val = 0
  · simp [openBezierMatrix_apply, hi0]
  · let prev : Fin n := ⟨i.val - 1, by omega⟩
    have hne_pi : prev ≠ i := Fin.ne_of_val_ne (by dsimp [prev]; omega)
    by_cases hin : i.val + 1 < n
    · let nxt : Fin n := ⟨i.val + 1, hin⟩
      have hne_ni : nxt ≠ i := Fin.ne_of_val_ne (by dsimp [nxt]; omega)
      have hne_pn : prev ≠ nxt := Fin.ne_of_val_ne (by dsimp [prev, nxt]; omega)
      have hsplit : ∀ j : Fin n, openBezierMatrix n i j • x j =
          (if j = prev then x prev else 0) + (if j = i then (4 : ℝ) • x i else 0) +
            (if j = nxt then x nxt else 0) := fun j ↦ by
        simp only [openBezierMatrix_apply, hi0, ↓reduceIte, hin]
        by_cases hjp : j = prev
        · rw [hjp]; simp [hne_pi, hne_pn, show prev.val + 1 = i.val by dsimp [prev]; omega]
        · by_cases hji : j = i
          · rw [hji]; simp [hne_pi.symm, hne_ni.symm]
          · by_cases hjn : j = nxt
            · rw [hjn]
              have h2 : nxt.val = i.val + 1 := by dsimp [nxt]
              simp [hne_ni, hne_pn.symm, h2]
            · simp [hjp, hji, hjn,
                show j.val + 1 ≠ i.val from fun h ↦ hjp (Fin.ext (by dsimp [prev]; omega)),
                show j.val ≠ i.val + 1 from fun h ↦ hjn (Fin.ext (by dsimp [nxt]; omega))]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp [hi0, hin, prev, nxt]
    · have hsplit : ∀ j : Fin n, openBezierMatrix n i j • x j =
          (if j = prev then x prev else 0) + (if j = i then (4 : ℝ) • x i else 0) := fun j ↦ by
        simp only [openBezierMatrix_apply, hi0, ↓reduceIte, hin]
        by_cases hjp : j = prev
        · rw [hjp]; simp [hne_pi, show prev.val + 1 = i.val by dsimp [prev]; omega]
        · by_cases hji : j = i
          · rw [hji]; simp [hne_pi.symm]
          · simp [hjp, hji,
              show j.val + 1 ≠ i.val from fun h ↦ hjp (Fin.ext (by dsimp [prev]; omega))]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp [hi0, hin, prev]

/-- Equivalence between the open tridiagonal linear system and `openBezierP1`. -/
theorem openBezier_system_eq_iff [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (P₁ : Fin n → E) :
    (∀ i : Fin n, ∑ j : Fin n, openBezierMatrix n i j • P₁ j = openBezierRhs n C cLeft cRight i) ↔
      P₁ = openBezierP1 n C cLeft cRight := by
  rw [matrix_smul_sum_eq_iff_eq_inv (openBezierMatrix_isUnit n), funext_iff]; rfl

/-- `openBezierP1` satisfies the open clamped tridiagonal system `openBezierMatrix`. -/
theorem openBezierP1_spec [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (i : Fin n) :
    ∑ j : Fin n, openBezierMatrix n i j • openBezierP1 n C cLeft cRight j =
      openBezierRhs n C cLeft cRight i :=
  (openBezier_system_eq_iff n C cLeft cRight (openBezierP1 n C cLeft cRight)).mpr rfl i

/-- Left boundary equation `openBezierP1 ... ⟨0, hn⟩ = (1 / 3) • (cLeft + 3 • C 0)`. -/
theorem openBezierP1_zero [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) :
    openBezierP1 n C cLeft cRight ⟨0, hn⟩ = (1 / 3 : ℝ) • (cLeft + (3 : ℝ) • C 0) := by
  have h := openBezierP1_spec n C cLeft cRight ⟨0, hn⟩
  rw [openBezierMatrix_smul_sum, openBezierRhs_def] at h
  simpa using h

/-- Interior tridiagonal equation for `openBezierP1` (`eq:res3`, line 595). -/
theorem openBezierP1_interior [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (C : Fin (n + 1) → E) (cLeft cRight : E) {i : Fin n} (hi0 : 0 < i.val)
    (hin : i.val + 1 < n) :
    openBezierP1 n C cLeft cRight ⟨i.val - 1, by omega⟩ +
        (4 : ℝ) • openBezierP1 n C cLeft cRight i +
        openBezierP1 n C cLeft cRight ⟨i.val + 1, hin⟩ =
      (4 : ℝ) • C i.castSucc + (2 : ℝ) • C i.succ := by
  have h := openBezierP1_spec n C cLeft cRight i
  rw [openBezierMatrix_smul_sum, openBezierRhs_def] at h
  simpa [show i.val ≠ 0 by omega, hin] using h

/-- Terminal tridiagonal equation for `openBezierP1` when `2 ≤ n` (`eq:bres3`, line 637). -/
theorem openBezierP1_last [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : 2 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) :
    openBezierP1 n C cLeft cRight ⟨n - 2, by omega⟩ +
        (4 : ℝ) • openBezierP1 n C cLeft cRight ⟨n - 1, by omega⟩ =
      (4 : ℝ) • C ⟨n - 1, by omega⟩ + C ⟨n, by omega⟩ - (1 / 3 : ℝ) • cRight := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have h := openBezierP1_spec n C cLeft cRight last
  rw [openBezierMatrix_smul_sum, openBezierRhs_def] at h
  have h0 : last.val ≠ 0 := by dsimp [last]; omega
  have hn' : ¬ (last.val + 1 < n) := by dsimp [last]; omega
  simp only [h0, hn', ↓reduceIte, ↓reduceDIte, last] at h
  have h1 : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
  have h2 : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := Fin.ext rfl
  have h3 : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
  rwa [h1, h2, h3] at h

/-- Exact $C^1$ knot matching for `openBezierControlPoints` at every interior knot. -/
theorem openBezier_knot_c1 [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (C : Fin (n + 1) → E) (cLeft cRight : E) (k : Fin (n - 1)) :
    let kp : Fin n := ⟨k.val, by omega⟩
    let kn : Fin n := ⟨k.val + 1, by omega⟩
    deriv (cubicBezier (C kp.castSucc) (openBezierP1 n C cLeft cRight kp)
        (openBezierP2 n C cLeft cRight kp) (C kp.succ)) 1 =
      deriv (cubicBezier (C kn.castSucc) (openBezierP1 n C cLeft cRight kn)
        (openBezierP2 n C cLeft cRight kn) (C kn.succ)) 0 := by
  intro kp kn
  have hcm : kp.succ = kn.castSucc := Fin.ext (by simp [kp, kn])
  rw [hcm, cubicBezier_deriv_match_iff, openBezierP2_def]
  simp [kp, kn, show k.val + 1 < n by omega]

/-- Exact $C^2$ knot matching for `openBezierControlPoints` at every interior knot. -/
theorem openBezier_knot_c2 [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (C : Fin (n + 1) → E) (cLeft cRight : E) (k : Fin (n - 1)) :
    let kp : Fin n := ⟨k.val, by omega⟩
    let kn : Fin n := ⟨k.val + 1, by omega⟩
    iteratedDeriv 2 (cubicBezier (C kp.castSucc) (openBezierP1 n C cLeft cRight kp)
        (openBezierP2 n C cLeft cRight kp) (C kp.succ)) 1 =
      iteratedDeriv 2 (cubicBezier (C kn.castSucc) (openBezierP1 n C cLeft cRight kn)
        (openBezierP2 n C cLeft cRight kn) (C kn.succ)) 0 := by
  intro kp kn
  have hcm : kp.succ = kn.castSucc := Fin.ext (by simp [kp, kn])
  rw [hcm]
  have hc1 : openBezierP2 n C cLeft cRight kp =
      (2 : ℝ) • C kn.castSucc - openBezierP1 n C cLeft cRight kn := by
    rw [openBezierP2_def]; simp [kp, kn, show k.val + 1 < n by omega]
  by_cases hkn : k.val + 2 < n
  · have hc2 : openBezierP2 n C cLeft cRight kn =
        (2 : ℝ) • C kn.succ - openBezierP1 n C cLeft cRight ⟨k.val + 2, hkn⟩ := by
      rw [openBezierP2_def]; simp [kn, hkn]
    rw [cubicBezier_c2_eliminated_iff _ _ _ _ _ _ _ _ hc1 hc2]
    simpa [kp, kn] using openBezierP1_interior C cLeft cRight (i := kn) (by dsimp [kn]; omega) hkn
  · have hr : openBezierP2 n C cLeft cRight kn =
        (1 / 3 : ℝ) • ((3 : ℝ) • C kn.succ - cRight) := by
      rw [openBezierP2_def]; simp [kn, hkn]
    rw [openBezier_last_c2_iff _ _ _ _ _ _ _ _ hc1 hr]
    have hl := openBezierP1_last (by omega : 2 ≤ n) C cLeft cRight
    rwa [show (⟨n - 2, by omega⟩ : Fin n) = kp from Fin.ext (by dsimp [kp]; omega),
      show (⟨n - 1, by omega⟩ : Fin n) = kn from Fin.ext (by dsimp [kn]; omega),
      show (⟨n - 1, by omega⟩ : Fin (n + 1)) = kn.castSucc from Fin.ext (by dsimp [kn]; omega),
      show (⟨n, by omega⟩ : Fin (n + 1)) = kn.succ from Fin.ext (by dsimp [kn]; omega)] at hl

/-- Open clamped $C^2$ cubic Bézier spline on `[0, n]` (`eq:initial1`, line 1062), defined via
`Polynomial.compositeBernstein` on the uniform integer knot grid `0, 1, ..., n`. -/
noncomputable def openCubicBezierSpline [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) : ℝ → E :=
  Polynomial.compositeBernstein (by omega : 0 < n) (fun i : Fin (n + 1) ↦ (i : ℝ)) 3
    (openBezierControlPoints n C cLeft cRight)

/-- Definitional unfolding of `openCubicBezierSpline`. -/
lemma openCubicBezierSpline_def [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) :
    openCubicBezierSpline n hn C cLeft cRight =
      Polynomial.compositeBernstein (by omega : 0 < n) (fun i : Fin (n + 1) ↦ (i : ℝ)) 3
        (openBezierControlPoints n C cLeft cRight) := by rfl

lemma strictMono_natCast_grid (n : ℕ) : StrictMono (fun i : Fin (n + 1) ↦ (i : ℝ)) :=
  fun _ _ h ↦ Nat.cast_lt.mpr h

lemma compositeBernsteinPiece_unit_eq_cubicBezier [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (P : Fin 4 → E) (k : Fin n) (s : ℝ) :
    Polynomial.compositeBernsteinPiece (fun i : Fin (n + 1) ↦ (i : ℝ)) 3 P k s =
      cubicBezier (P 0) (P 1) (P 2) (P 3) (s - (k : ℝ)) := by
  rw [Polynomial.compositeBernsteinPiece_apply, cubicBezier, bezierCurve_eq_sum_intervalBernstein]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.intervalBernstein_def, Polynomial.intervalBernstein_def]
  have harg : (s - ((k.castSucc : Fin (n + 1)) : ℝ)) /
      (((k.succ : Fin (n + 1)) : ℝ) - ((k.castSucc : Fin (n + 1)) : ℝ)) =
      ((s - (k : ℝ)) - 0) / (1 - 0) := by
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  have hP : P j = ![P 0, P 1, P 2, P 3] j := by fin_cases j <;> rfl
  rw [harg, hP]

/-- Knot continuity of `openBezierControlPoints`. -/
theorem isKnotContinuous_openBezierControlPoints [AddCommGroup E] [Module ℝ E] (n : ℕ)
    (C : Fin (n + 1) → E) (cLeft cRight : E) :
    Polynomial.IsKnotContinuous 3 (openBezierControlPoints n C cLeft cRight) := by
  rw [Polynomial.isKnotContinuous_iff]; intro k; simp [openBezierControlPoints_def]

/-- On each segment `[k, k + 1]`, `openCubicBezierSpline` agrees with the `k`-th shifted cubic
Bézier curve (`eq:initial1`, line 1062). -/
theorem openCubicBezierSpline_eqOn_Icc [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (k : Fin n) :
    Set.EqOn (openCubicBezierSpline n hn C cLeft cRight)
      (fun t ↦ cubicBezier (C k.castSucc) (openBezierP1 n C cLeft cRight k)
        (openBezierP2 n C cLeft cRight k) (C k.succ) (t - (k : ℝ)))
      (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  intro s hs
  have hs' : s ∈ Set.Icc ((fun i : Fin (n + 1) ↦ (i : ℝ)) k.castSucc)
      ((fun i : Fin (n + 1) ↦ (i : ℝ)) k.succ) := by simpa using hs
  rw [openCubicBezierSpline_def,
    Polynomial.compositeBernstein_eqOn_Icc (by omega) (strictMono_natCast_grid n) 3
      (isKnotContinuous_openBezierControlPoints n C cLeft cRight) k hs',
    compositeBernsteinPiece_unit_eq_cubicBezier]
  rfl

/-- Exact knot interpolation: `openCubicBezierSpline n hn C cLeft cRight (k : ℝ) = C k` for all
`k : Fin (n + 1)`. -/
@[simp, grind =]
theorem openCubicBezierSpline_knot [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (k : Fin (n + 1)) :
    openCubicBezierSpline n hn C cLeft cRight (k : ℝ) = C k := by
  by_cases hkn : k.val < n
  · let kf : Fin n := ⟨k.val, hkn⟩
    have hmem : (k : ℝ) ∈ Set.Icc (kf : ℝ) ((kf : ℝ) + 1) :=
      ⟨le_of_eq rfl, by dsimp [kf]; linarith⟩
    rw [openCubicBezierSpline_eqOn_Icc n hn C cLeft cRight kf hmem]
    simp [kf]
  · have hkl : k = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    subst hkl
    rw [openCubicBezierSpline_def]
    have hlast := Polynomial.compositeBernstein_right (by omega : 0 < n)
      (strictMono_natCast_grid n) 3 (openBezierControlPoints n C cLeft cRight)
    have hidx : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
    simpa [openBezierControlPoints_def, hidx] using hlast

private noncomputable def openPiece [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (m : ℕ) (t : ℝ) : E :=
  let k : Fin n := ⟨min m (n - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩
  cubicBezier (C k.castSucc) (openBezierP1 n C cLeft cRight k)
    (openBezierP2 n C cLeft cRight k) (C k.succ) (t - (k : ℝ))

private lemma openPiece_contDiff [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (m : ℕ) :
    ContDiff ℝ ∞ (openPiece n hn C cLeft cRight m) :=
  (contDiff_cubicBezier _ _ _ _).comp (contDiff_id.sub contDiff_const)

private noncomputable def openSplineGlue [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) : ℕ → ℝ → E
  | 0 => openPiece n hn C cLeft cRight 0
  | m + 1 => fun t ↦ if (m + 1 : ℝ) ≤ t then openPiece n hn C cLeft cRight (m + 1) t
      else openSplineGlue n hn C cLeft cRight m t

private lemma openSplineGlue_eq_of_le [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (m : ℕ) {t : ℝ} (ht : (m : ℝ) ≤ t) :
    openSplineGlue n hn C cLeft cRight m t = openPiece n hn C cLeft cRight m t := by
  cases m with
  | zero => rfl
  | succ m => push_cast at ht; simp [openSplineGlue, ht]

private lemma openSplineGlue_eq_of_lt [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (m : ℕ) {t : ℝ} (ht : t < 1) :
    openSplineGlue n hn C cLeft cRight m t = openPiece n hn C cLeft cRight 0 t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hnot : ¬ ((m + 1 : ℝ) ≤ t) := by
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    simp [openSplineGlue, hnot, ih]

private lemma openSplineGlue_eq_of_mem_Ico [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (m k : ℕ) (hkm : k ≤ m)
    {t : ℝ} (ht1 : (k : ℝ) ≤ t) (ht2 : t < (k : ℝ) + 1) :
    openSplineGlue n hn C cLeft cRight m t = openPiece n hn C cLeft cRight k t := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hklt
    · exact openSplineGlue_eq_of_le n hn C cLeft cRight (m + 1) (by exact_mod_cast ht1)
    · have hnot : ¬ ((m + 1 : ℝ) ≤ t) := by
        have hk1 : (k : ℝ) + 1 ≤ (m + 1 : ℝ) := by exact_mod_cast hklt
        linarith
      simp [openSplineGlue, hnot, ih (by omega)]

private lemma contDiff_openSplineGlue [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) {m : ℕ} (hm : m < n) :
    ContDiff ℝ 2 (openSplineGlue n hn C cLeft cRight m) := by
  induction m with
  | zero => exact (openPiece_contDiff n hn C cLeft cRight 0).of_le (by simp)
  | succ m ih =>
    have hf : ContDiff ℝ 2 (openPiece n hn C cLeft cRight (m + 1)) :=
      (openPiece_contDiff n hn C cLeft cRight (m + 1)).of_le (by simp)
    have hmem : ((m + 1 : ℕ) : ℝ) ∈ Set.Ioi (m : ℝ) := by
      simp only [Set.mem_Ioi, Nat.cast_add, Nat.cast_one, lt_add_iff_pos_right, zero_lt_one]
    have hev : openSplineGlue n hn C cLeft cRight m =ᶠ[𝓝 ((m + 1 : ℕ) : ℝ)]
        openPiece n hn C cLeft cRight m := by
      filter_upwards [isOpen_Ioi.mem_nhds hmem] with x hx
      exact openSplineGlue_eq_of_le n hn C cLeft cRight m (le_of_lt hx)
    have hjet : ∀ i ≤ 2, iteratedDeriv i (openPiece n hn C cLeft cRight (m + 1)) ((m + 1 : ℕ) : ℝ) =
        iteratedDeriv i (openPiece n hn C cLeft cRight m) ((m + 1 : ℕ) : ℝ) := by
      intro i hi
      let kp : Fin n := ⟨m, by omega⟩
      let kn : Fin n := ⟨m + 1, hm⟩
      have hpm : openPiece n hn C cLeft cRight m = fun t ↦
          cubicBezier (C kp.castSucc) (openBezierP1 n C cLeft cRight kp)
            (openBezierP2 n C cLeft cRight kp) (C kp.succ) (t - (kp : ℝ)) :=
        funext fun t ↦ by simp [openPiece, kp, Nat.min_eq_left (by omega : m ≤ n - 1)]
      have hpn : openPiece n hn C cLeft cRight (m + 1) = fun t ↦
          cubicBezier (C kn.castSucc) (openBezierP1 n C cLeft cRight kn)
            (openBezierP2 n C cLeft cRight kn) (C kn.succ) (t - (kn : ℝ)) :=
        funext fun t ↦ by simp [openPiece, kn, Nat.min_eq_left (by omega : m + 1 ≤ n - 1)]
      rw [hpm, hpn, iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const]
      dsimp only
      rw [show ((m + 1 : ℕ) : ℝ) - (kp : ℝ) = 1 by simp [kp],
        show ((m + 1 : ℕ) : ℝ) - (kn : ℝ) = 0 by simp [kn]]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · simp [kp, kn]
      · simp only [iteratedDeriv_one]; exact (openBezier_knot_c1 C cLeft cRight ⟨m, by omega⟩).symm
      · exact (openBezier_knot_c2 C cLeft cRight ⟨m, by omega⟩).symm
    simpa only [openSplineGlue, Nat.cast_add, Nat.cast_one] using
      contDiff_two_glue_at ((m + 1 : ℕ) : ℝ) hf (ih (by omega)) hev hjet

private lemma openCubicBezierSpline_eq_glue [AddCommGroup E] [Module ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → E) (cLeft cRight : E) (t : ℝ) :
    openCubicBezierSpline n hn C cLeft cRight t =
      openSplineGlue n hn C cLeft cRight (n - 1) t := by
  have hcomp : ∀ k : Fin n,
      Polynomial.compositeBernsteinPiece (fun i : Fin (n + 1) ↦ (i : ℝ)) 3
        (openBezierControlPoints n C cLeft cRight k) k t =
        openPiece n hn C cLeft cRight k.val t := fun k ↦ by
    rw [compositeBernsteinPiece_unit_eq_cubicBezier]
    simp [openPiece, openBezierControlPoints_def, Nat.min_eq_left (by omega : k.val ≤ n - 1)]
  rw [openCubicBezierSpline_def, Polynomial.compositeBernstein_apply, hcomp]
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hidx : Polynomial.compositeBernsteinIndex (by omega : 0 < n)
        (fun i : Fin (n + 1) ↦ (i : ℝ)) t = ⟨0, by omega⟩ :=
      Polynomial.compositeBernsteinIndex_of_lt_succ_zero (by omega) _ (by simpa using ht1)
    rw [hidx]; exact (openSplineGlue_eq_of_lt n hn C cLeft cRight (n - 1) ht1).symm
  · rcases lt_or_ge t (n : ℝ) with htn | htn
    · let k : ℕ := ⌊t⌋.toNat
      have hk_eq : (k : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
      have hkl : (k : ℝ) ≤ t := by exact_mod_cast hk_eq ▸ Int.floor_le t
      have hku : t < (k : ℝ) + 1 := by exact_mod_cast hk_eq ▸ Int.lt_floor_add_one t
      have hkn : k < n := by
        by_contra hge
        exact absurd (Nat.cast_le.mpr (Nat.le_of_not_lt hge))
          (not_le.mpr (lt_of_le_of_lt hkl htn))
      have hmem : t ∈ Set.Ico ((fun i : Fin (n + 1) ↦ (i : ℝ)) (⟨k, hkn⟩ : Fin n).castSucc)
          ((fun i : Fin (n + 1) ↦ (i : ℝ)) (⟨k, hkn⟩ : Fin n).succ) := by
        simpa using ⟨hkl, hku⟩
      rw [Polynomial.compositeBernsteinIndex_eq_of_mem_Ico (by omega)
        (strictMono_natCast_grid n) hmem]
      exact (openSplineGlue_eq_of_mem_Ico n hn C cLeft cRight (n - 1) k (by omega) hkl hku).symm
    · have hmem : (fun i : Fin (n + 1) ↦ (i : ℝ)) (Fin.last n) ≤ t := by
        simpa [Fin.val_last] using htn
      rw [Polynomial.compositeBernsteinIndex_of_last_le (by omega) (strictMono_natCast_grid n) hmem]
      exact (openSplineGlue_eq_of_le n hn C cLeft cRight (n - 1)
        (le_trans (by exact_mod_cast Nat.sub_le n 1) htn)).symm

/-- Global $C^2$ regularity of `openCubicBezierSpline` on `ℝ`. -/
theorem openCubicBezierSpline_contDiff [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (hn : 1 ≤ n) (C : Fin (n + 1) → E) (cLeft cRight : E) :
    ContDiff ℝ 2 (openCubicBezierSpline n hn C cLeft cRight) := by
  rw [show openCubicBezierSpline n hn C cLeft cRight =
      openSplineGlue n hn C cLeft cRight (n - 1) from
    funext (openCubicBezierSpline_eq_glue n hn C cLeft cRight)]
  exact contDiff_openSplineGlue n hn C cLeft cRight (by omega)

/-- Global $C^2$ regularity of `openCubicBezierSpline` on `[0, n]`. -/
theorem openCubicBezierSpline_contDiffOn [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (hn : 1 ≤ n) (C : Fin (n + 1) → E) (cLeft cRight : E) :
    ContDiffOn ℝ 2 (openCubicBezierSpline n hn C cLeft cRight) (Set.Icc 0 (n : ℝ)) :=
  (openCubicBezierSpline_contDiff n hn C cLeft cRight).contDiffOn

/-- Left boundary derivative `deriv S 0 = cLeft` (and `derivWithin S (Icc 0 n) 0 = cLeft`) for
`openCubicBezierSpline`. -/
theorem openCubicBezierSpline_deriv_zero [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (hn : 1 ≤ n) (C : Fin (n + 1) → E) (cLeft cRight : E) :
    deriv (openCubicBezierSpline n hn C cLeft cRight) 0 = cLeft ∧
      derivWithin (openCubicBezierSpline n hn C cLeft cRight) (Set.Icc 0 (n : ℝ)) 0 = cLeft := by
  have hev : openCubicBezierSpline n hn C cLeft cRight =ᶠ[𝓝 0]
      fun t ↦ cubicBezier (C 0) (openBezierP1 n C cLeft cRight ⟨0, hn⟩)
        (openBezierP2 n C cLeft cRight ⟨0, hn⟩) (C ⟨1, by omega⟩) t := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Iio 1)] with t ht
    rw [openCubicBezierSpline_eq_glue, openSplineGlue_eq_of_lt n hn C cLeft cRight (n - 1) ht]
    simp [openPiece, sub_zero]
  have hd0 := hasDerivAt_cubicBezier (C 0) (openBezierP1 n C cLeft cRight ⟨0, hn⟩)
    (openBezierP2 n C cLeft cRight ⟨0, hn⟩) (C ⟨1, by omega⟩) 0
  have hd : HasDerivAt (openCubicBezierSpline n hn C cLeft cRight) cLeft 0 := by
    refine (hd0.congr_deriv ?_).congr_of_eventuallyEq hev
    rw [← hd0.deriv]
    exact (openBezier_left_slope_iff _ _ _ _ cLeft).mpr (openBezierP1_zero hn C cLeft cRight)
  refine ⟨hd.deriv, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by exact_mod_cast hn) 0
    ⟨le_rfl, by exact_mod_cast Nat.zero_le n⟩)⟩

/-- Right boundary derivative `deriv S n = cRight` (and `derivWithin S (Icc 0 n) n = cRight`) for
`openCubicBezierSpline`. -/
theorem openCubicBezierSpline_deriv_last [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (hn : 1 ≤ n) (C : Fin (n + 1) → E) (cLeft cRight : E) :
    deriv (openCubicBezierSpline n hn C cLeft cRight) (n : ℝ) = cRight ∧
      derivWithin (openCubicBezierSpline n hn C cLeft cRight) (Set.Icc 0 (n : ℝ)) (n : ℝ) =
        cRight := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast Nat.sub_lt hn zero_lt_one
  have hev : openCubicBezierSpline n hn C cLeft cRight =ᶠ[𝓝 (n : ℝ)]
      fun t ↦ cubicBezier (C last.castSucc) (openBezierP1 n C cLeft cRight last)
        (openBezierP2 n C cLeft cRight last) (C last.succ) (t - (last : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by exact hlt : (n : ℝ) ∈ Set.Ioi ((n - 1 : ℕ) : ℝ))]
      with t ht
    rw [openCubicBezierSpline_eq_glue, openSplineGlue_eq_of_le n hn C cLeft cRight (n - 1)
      (le_of_lt ht)]
    simp [openPiece, last]
  have hs : (n : ℝ) - (last : ℝ) = 1 := by
    dsimp [last]
    rw [← Nat.cast_sub (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.cast_one]
  have hder0 := hasDerivAt_cubicBezier (C last.castSucc) (openBezierP1 n C cLeft cRight last)
    (openBezierP2 n C cLeft cRight last) (C last.succ) ((n : ℝ) - (last : ℝ))
  have hcomp : HasDerivAt (fun t ↦ cubicBezier (C last.castSucc)
      (openBezierP1 n C cLeft cRight last) (openBezierP2 n C cLeft cRight last)
      (C last.succ) (t - (last : ℝ))) cRight (n : ℝ) := by
    refine (hder0.scomp (n : ℝ)
      (by simpa using (hasDerivAt_id (n : ℝ)).sub_const (last : ℝ))).congr_deriv ?_
    rw [one_smul, ← hder0.deriv, hs]
    refine (openBezier_right_slope_iff _ _ _ _ cRight).mpr ?_
    rw [openBezierP2_def]; dsimp only
    rw [dite_eq_right (by dsimp [last]; omega)]
  have hd : HasDerivAt (openCubicBezierSpline n hn C cLeft cRight) cRight (n : ℝ) :=
    hcomp.congr_of_eventuallyEq hev
  refine ⟨hd.deriv, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by exact_mod_cast hn)
    (n : ℝ) ⟨by exact_mod_cast Nat.zero_le n, le_rfl⟩)⟩

/-- Uniqueness of the open clamped $C^2$ cubic Bézier spline control points: any choice of
intermediate control points `(P₁, P₂)` satisfying the left/right slope conditions (`eq:bcon1`,
`eq:bcon2`) and interior $C^1$/$C^2$ matching (`eq:con1`, `eq:con2`) agrees identically with
`(openBezierP1, openBezierP2)`. -/
theorem openCubicBezierSpline_unique_controlPoints [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (C : Fin (n + 1) → E) (cLeft cRight : E) (P₁ P₂ : Fin n → E)
    (hleft : deriv (cubicBezier (C (⟨0, hn⟩ : Fin n).castSucc)
      (P₁ ⟨0, hn⟩) (P₂ ⟨0, hn⟩) (C (⟨0, hn⟩ : Fin n).succ)) 0 = cLeft)
    (hright : deriv (cubicBezier (C (⟨n - 1, by omega⟩ : Fin n).castSucc)
      (P₁ ⟨n - 1, by omega⟩) (P₂ ⟨n - 1, by omega⟩)
      (C (⟨n - 1, by omega⟩ : Fin n).succ)) 1 = cRight)
    (hc1 : ∀ k : Fin (n - 1),
      let kp : Fin n := ⟨k.val, by omega⟩
      let kn : Fin n := ⟨k.val + 1, by omega⟩
      deriv (cubicBezier (C kp.castSucc) (P₁ kp) (P₂ kp) (C kp.succ)) 1 =
        deriv (cubicBezier (C kn.castSucc) (P₁ kn) (P₂ kn) (C kn.succ)) 0)
    (hc2 : ∀ k : Fin (n - 1),
      let kp : Fin n := ⟨k.val, by omega⟩
      let kn : Fin n := ⟨k.val + 1, by omega⟩
      iteratedDeriv 2 (cubicBezier (C kp.castSucc) (P₁ kp) (P₂ kp) (C kp.succ)) 1 =
        iteratedDeriv 2 (cubicBezier (C kn.castSucc) (P₁ kn) (P₂ kn) (C kn.succ)) 0) :
    P₁ = openBezierP1 n C cLeft cRight ∧ P₂ = openBezierP2 n C cLeft cRight := by
  have hc1_eq : ∀ k : Fin (n - 1), P₂ ⟨k.val, by omega⟩ =
      (2 : ℝ) • C ⟨k.val + 1, by omega⟩ - P₁ ⟨k.val + 1, by omega⟩ := fun k ↦ by
    have hk := hc1 k; dsimp only at hk
    rw [show (⟨k.val, by omega⟩ : Fin n).succ = (⟨k.val + 1, by omega⟩ : Fin n).castSucc from
      Fin.ext rfl, cubicBezier_deriv_match_iff] at hk
    simpa using hk
  have hr_eq : P₂ ⟨n - 1, by omega⟩ =
      (1 / 3 : ℝ) • ((3 : ℝ) • C ⟨n, by omega⟩ - cRight) := by
    have h := (openBezier_right_slope_iff _ _ _ _ cRight).mp hright
    rwa [show (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, by omega⟩ from
      Fin.ext (by simp; omega)] at h
  have hsys : ∀ i : Fin n, ∑ j : Fin n, openBezierMatrix n i j • P₁ j =
      openBezierRhs n C cLeft cRight i := fun i ↦ by
    rw [openBezierMatrix_smul_sum, openBezierRhs_def]
    dsimp only
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
      rw [ite_eq_left hi0, ite_eq_left hi0, hi_eq]
      exact (openBezier_left_slope_iff _ _ _ _ cLeft).mp hleft
    · let k : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      have hk2 := hc2 k; dsimp only at hk2
      have hsub1 : P₂ ⟨i.val - 1, by omega⟩ = (2 : ℝ) • C i.castSucc - P₁ i := by
        have hk' := hc1_eq k
        rwa [show (⟨k.val, by omega⟩ : Fin n) = ⟨i.val - 1, by omega⟩ from Fin.ext rfl,
          show (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = i.castSucc from
            Fin.ext (by change k.val + 1 = i.val; dsimp [k]; omega),
          show (⟨k.val + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp [k]; omega)] at hk'
      rw [show (⟨k.val, by omega⟩ : Fin n) = ⟨i.val - 1, by omega⟩ from Fin.ext rfl,
        show (⟨k.val + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp [k]; omega),
        show (⟨i.val - 1, by omega⟩ : Fin n).succ = i.castSucc from
          Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hk2
      by_cases hin : i.val + 1 < n
      · have hsub2 : P₂ i = (2 : ℝ) • C i.succ - P₁ ⟨i.val + 1, hin⟩ := by
          have hk' := hc1_eq ⟨i.val, by omega⟩
          rwa [show (⟨i.val, by omega⟩ : Fin n) = i from Fin.ext rfl,
            show (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = i.succ from Fin.ext rfl] at hk'
        rw [ite_eq_right hi0, dite_eq_left hin, ite_eq_right hi0, ite_eq_left hin]
        exact (cubicBezier_c2_eliminated_iff _ _ _ _ _ _ _ _ hsub1 hsub2).mp hk2
      · have hiv : i.val = n - 1 := by omega
        have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hiv
        have hsub2 : P₂ i = (1 / 3 : ℝ) • ((3 : ℝ) • C i.succ - cRight) := by
          rw [hi_eq]; rwa [show (⟨n, by omega⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).succ
            from Fin.ext (by simp; omega)] at hr_eq
        rw [ite_eq_right hi0, dite_eq_right hin, ite_eq_right hi0, ite_eq_right hin]
        exact (openBezier_last_c2_iff _ _ _ _ _ _ _ _ hsub1 hsub2).mp hk2
  have hp1 : P₁ = openBezierP1 n C cLeft cRight :=
    (openBezier_system_eq_iff n C cLeft cRight P₁).mp hsys
  refine ⟨hp1, funext fun k ↦ ?_⟩
  rw [openBezierP2_def]; dsimp only
  by_cases hk : k.val + 1 < n
  · have hk' := hc1_eq ⟨k.val, by omega⟩
    simp only [hp1] at hk'
    rw [dite_eq_left hk]
    rwa [show (⟨k.val, by omega⟩ : Fin n) = k from Fin.ext rfl,
      show (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = k.succ from Fin.ext rfl] at hk'
  · have hkv : k.val = n - 1 := by omega
    rw [dite_eq_right hk, show k = ⟨n - 1, by omega⟩ from Fin.ext hkv]
    rwa [show (⟨n, by omega⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).succ from
      Fin.ext (by simp; omega)] at hr_eq

end OpenSpline

end Papers.arxiv_2301_04241

