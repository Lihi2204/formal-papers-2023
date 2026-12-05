module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kin Cheong Sou, Henrik Sandberg, "Resilient
   Scheduling of Control Software Updates in Radial Power Distribution Systems",
   arXiv:2307.12277 (v1), https://arxiv.org/abs/2307.12277v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Planar Right Half-Disk Extrema and Polygonal Norm Bounds

This module formalizes the complex-plane geometry, closed right half-disk optimization results,
and polygonal norm upper bounds used in Kin Cheong Sou and Henrik Sandberg, *Resilient Scheduling
of Control Software Updates in Radial Power Distribution Systems* (`arXiv:2307.12277v1`).

## Main results

- **Right half-disk and exact Minkowski sum** (`\label{eqn:inverter_constraints}`, `main.tex`
  Appendix A proof of Lemma 2): `halfDisk`, `sum_mem_halfDisk`,
  `exists_sum_eq_of_mem_halfDisk_sum`, and `mem_halfDisk_sum_iff`.
- **Maximum distance to a right half-disk**: `halfDiskAngle`, `halfDiskMaxVal`, `le_halfDiskMaxVal`,
  `isGreatest_halfDisk_dist`, and `sSup_halfDisk_dist_eq`.
- **Linear extrema on a right half-disk**:
  `two_mul_add_le_two_mul_sqrt`, `isGreatest_halfDisk_linear`, and `isLeast_halfDisk_linear`.
- **Polygonal norm upper bound and Kronecker max-sum vectorization**: `polyCosVec`, `polySinVec`,
  `norm_complex_le_polygonal`, `polygonal_four_eq_abs_add_abs`, `kroneckerVec`,
  `kroneckerColMat`, `sup_add_sup_le_iff_forall`, `sup_add_sup_le_iff_kroneckerVec`,
  `sup_add_sup_le_iff_kronecker`, and `sup_add_sup_le_iff_matrix_kronecker`.

All declarations in this module rely strictly on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12277

open scoped Kronecker

/-! ### Internal norm helpers for rectangular complex numbers -/

private lemma re_add_I_mul_im (w : ℂ) : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by
  rw [mul_comm, Complex.re_add_im]

private lemma norm_ofReal_add_I_mul (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma norm_sq_ofReal_add_I_mul (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_ofReal_add_I_mul, Real.sq_sqrt (by positivity)]

private lemma le_iff_sq_le_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ y ↔ x ^ 2 ≤ y ^ 2 := by
  rw [sq_le_sq, abs_of_nonneg hx, abs_of_nonneg hy]

private lemma sq_add_sq_le_of_norm_le {p q r : ℝ} (h : ‖(p : ℂ) + Complex.I * (q : ℂ)‖ ≤ r) :
    p ^ 2 + q ^ 2 ≤ r ^ 2 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  rwa [← norm_sq_ofReal_add_I_mul, ← le_iff_sq_le_sq_of_nonneg (norm_nonneg _) hr]

private lemma abs_im_le_of_norm_le {p q r : ℝ} (h : ‖(p : ℂ) + Complex.I * (q : ℂ)‖ ≤ r) :
    |q| ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h
  have hsq : q ^ 2 ≤ r ^ 2 := by nlinarith [sq_add_sq_le_of_norm_le h]
  rwa [le_iff_sq_le_sq_of_nonneg (abs_nonneg q) hr, sq_abs]

/-! ### Closed right half-disk and exact Minkowski sum -/

/-- Closed right half-disk of radius `r` in the complex plane, modeling apparent-power injections
with nonnegative active power and magnitude at most `r`. -/
def halfDisk (r : ℝ) : Set ℂ :=
  {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ r}

/-- Unapplied set definition of `halfDisk`. -/
theorem halfDisk_def (r : ℝ) : halfDisk r = {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ r} := by rfl

/-- Membership characterization for `halfDisk`. -/
@[simp, grind =]
theorem mem_halfDisk_iff {r : ℝ} {w : ℂ} : w ∈ halfDisk r ↔ 0 ≤ w.re ∧ ‖w‖ ≤ r := by rfl

/-- Membership characterization for rectangular complex numbers `p + I * q` in `halfDisk r`. -/
theorem mem_halfDisk_ofReal_add_I_mul_iff {r p q : ℝ} :
    ((p : ℂ) + Complex.I * (q : ℂ)) ∈ halfDisk r ↔
      0 ≤ p ∧ ‖(p : ℂ) + Complex.I * (q : ℂ)‖ ≤ r := by
  simp

/-- The origin belongs to `halfDisk r` whenever `0 ≤ r`. -/
theorem zero_mem_halfDisk {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ∈ halfDisk r := by
  simp [hr]

/-- `halfDisk r` is nonempty if and only if `0 ≤ r`. -/
@[simp]
theorem halfDisk_nonempty_iff {r : ℝ} : (halfDisk r).Nonempty ↔ 0 ≤ r :=
  ⟨fun ⟨w, _, hw⟩ ↦ (norm_nonneg w).trans hw, fun hr ↦ ⟨0, zero_mem_halfDisk hr⟩⟩

/-- Monotonicity of `halfDisk` with respect to the radius. -/
theorem halfDisk_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : halfDisk r₁ ⊆ halfDisk r₂ :=
  fun _ hw ↦ ⟨hw.1, hw.2.trans h⟩

/-- Finite sums of elements from right half-disks lie in the right half-disk of summed radii. -/
theorem sum_mem_halfDisk {ι : Type*} (S : Finset ι) {z : ι → ℂ} {C : ι → ℝ}
    (hz : ∀ i ∈ S, z i ∈ halfDisk (C i)) :
    (∑ i ∈ S, z i) ∈ halfDisk (∑ i ∈ S, C i) := by
  rw [mem_halfDisk_iff, Complex.re_sum]
  exact ⟨Finset.sum_nonneg fun i hi ↦ (hz i hi).1,
    (norm_sum_le S z).trans (Finset.sum_le_sum fun i hi ↦ (hz i hi).2)⟩

/-- Proportional decomposition of any element of `halfDisk (∑ i ∈ S, C i)` into summands in the
individual right half-disks `halfDisk (C i)` supported on `S`. -/
theorem exists_sum_eq_of_mem_halfDisk_sum {ι : Type*} (S : Finset ι) {C : ι → ℝ}
    (hC : ∀ i ∈ S, 0 ≤ C i) {w : ℂ} (hw : w ∈ halfDisk (∑ i ∈ S, C i)) :
    ∃ pG qG : ι → ℝ,
      (∀ i ∈ S, 0 ≤ pG i ∧ ‖(pG i : ℂ) + Complex.I * (qG i : ℂ)‖ ≤ C i) ∧
        (∀ i, i ∉ S → pG i = 0 ∧ qG i = 0) ∧
        (∑ i ∈ S, ((pG i : ℂ) + Complex.I * (qG i : ℂ))) = w := by
  classical
  let R : ℝ := ∑ i ∈ S, C i
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg hC
  rcases hw with ⟨hw_re, hw_norm⟩
  by_cases hR0 : R = 0
  · have hw0 : w = 0 := norm_le_zero_iff.mp (hw_norm.trans_eq hR0)
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun i hi ↦ by simp [hC i hi],
      fun _ _ ↦ ⟨rfl, rfl⟩, by simp [hw0]⟩
  · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
    have hscale : ∀ c : ℝ, ((c * w.re : ℝ) : ℂ) + Complex.I * ((c * w.im : ℝ) : ℂ) =
        (c : ℂ) * w := fun c ↦ by nth_rw 3 [← re_add_I_mul_im w]; push_cast; ring
    refine ⟨fun i ↦ if i ∈ S then (C i / R) * w.re else 0,
      fun i ↦ if i ∈ S then (C i / R) * w.im else 0, ?_, fun i hi ↦ by simp [hi], ?_⟩
    · intro i hi
      have hdiv : 0 ≤ C i / R := div_nonneg (hC i hi) hR_pos.le
      simp only [hi, ↓reduceIte, hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiv]
      exact ⟨mul_nonneg hdiv hw_re,
        (mul_le_mul_of_nonneg_left hw_norm hdiv).trans_eq (div_mul_cancel₀ (C i) hR0)⟩
    · have hcongr : ∀ i ∈ S,
          (((if i ∈ S then (C i / R) * w.re else 0 : ℝ) : ℂ) +
            Complex.I * ((if i ∈ S then (C i / R) * w.im else 0 : ℝ) : ℂ)) =
            ((C i / R : ℝ) : ℂ) * w := fun i hi ↦ by simp only [hi, ↓reduceIte, hscale]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      have hreal : (∑ i ∈ S, C i / R) = 1 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hR0
      have hsum_one : (∑ i ∈ S, ((C i / R : ℝ) : ℂ)) = 1 := by exact_mod_cast hreal
      rw [hsum_one, one_mul]

/-- Exact Minkowski sum characterization of `halfDisk (∑ i ∈ S, C i)` over a finite index set. -/
theorem mem_halfDisk_sum_iff {ι : Type*} (S : Finset ι) {C : ι → ℝ} (hC : ∀ i ∈ S, 0 ≤ C i)
    {w : ℂ} :
    w ∈ halfDisk (∑ i ∈ S, C i) ↔
      ∃ z : ι → ℂ,
        (∀ i ∈ S, z i ∈ halfDisk (C i)) ∧ (∀ i, i ∉ S → z i = 0) ∧ (∑ i ∈ S, z i) = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨z, hz, _, hsum⟩ ↦ hsum ▸ sum_mem_halfDisk S hz⟩
  obtain ⟨pG, qG, hmem, hout, hsum⟩ := exists_sum_eq_of_mem_halfDisk_sum S hC hw
  refine ⟨fun i ↦ (pG i : ℂ) + Complex.I * (qG i : ℂ),
    fun i hi ↦ mem_halfDisk_ofReal_add_I_mul_iff.mpr (hmem i hi), fun i hi ↦ ?_, hsum⟩
  rcases hout i hi with ⟨hp, hq⟩; simp [hp, hq]

/-! ### Maximum distance from a point to a closed right half-disk -/

/-- Critical boundary angle associated with a target complex point `a + I * b` when maximizing
distance to a closed right half-disk: `arctan (b / a)` for `a ≠ 0`, `±π / 2` for `a = 0` with
`b ≠ 0`, and `0` at `(0, 0)`. -/
noncomputable def halfDiskAngle (a b : ℝ) : ℝ :=
  if a ≠ 0 then Real.arctan (b / a)
  else if 0 < b then Real.pi / 2
  else if b < 0 then -(Real.pi / 2)
  else 0

/-- Unapplied definition of `halfDiskAngle`. -/
theorem halfDiskAngle_def (a b : ℝ) :
    halfDiskAngle a b =
      if a ≠ 0 then Real.arctan (b / a)
      else if 0 < b then Real.pi / 2
      else if b < 0 then -(Real.pi / 2)
      else 0 := by rfl

/-- At the origin `(0, 0)`, `halfDiskAngle 0 0 = 0`. -/
@[simp]
theorem halfDiskAngle_zero_zero : halfDiskAngle 0 0 = 0 := by
  simp [halfDiskAngle_def]

/-- When `a ≠ 0`, `halfDiskAngle a b` equals `Real.arctan (b / a)`. -/
theorem halfDiskAngle_eq_arctan {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    halfDiskAngle a b = Real.arctan (b / a) := by
  simp [halfDiskAngle_def, ha]

/-- Along the positive imaginary axis (`a = 0`, `0 < b`), `halfDiskAngle 0 b = π / 2`. -/
theorem halfDiskAngle_zero_pos {b : ℝ} (hb : 0 < b) :
    halfDiskAngle 0 b = Real.pi / 2 := by
  simp [halfDiskAngle_def, hb]

/-- Along the negative imaginary axis (`a = 0`, `b < 0`), `halfDiskAngle 0 b = -π / 2`. -/
theorem halfDiskAngle_zero_neg {b : ℝ} (hb : b < 0) :
    halfDiskAngle 0 b = -(Real.pi / 2) := by
  simp [halfDiskAngle_def, hb.not_gt, hb]

/-- The cosine of `halfDiskAngle a b` is nonnegative, placing the stationary boundary point
inside the closed right half-plane (and on the imaginary axis when `a = 0, b ≠ 0`). -/
theorem cos_halfDiskAngle_nonneg (a b : ℝ) : 0 ≤ Real.cos (halfDiskAngle a b) := by
  rw [halfDiskAngle_def]
  split_ifs with ha hb hbn
  · rw [Real.cos_arctan]; positivity
  · simp [Real.cos_pi_div_two]
  · simp [Real.cos_neg, Real.cos_pi_div_two]
  · simp

/-- When `a ≠ 0`, `Real.cos (halfDiskAngle a b)` is strictly positive. -/
theorem cos_halfDiskAngle_pos_of_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    0 < Real.cos (halfDiskAngle a b) := by
  rw [halfDiskAngle_eq_arctan ha, Real.cos_arctan]
  positivity

/-- Closed-form maximum distance from `a + I * b` to `halfDisk r` over the two vertical boundary
endpoints and the stationary circular arc point. -/
noncomputable def halfDiskMaxVal (a b r : ℝ) : ℝ :=
  max
    (max ‖(a : ℂ) + Complex.I * ((b + r : ℝ) : ℂ)‖
      ‖(a : ℂ) + Complex.I * ((b - r : ℝ) : ℂ)‖)
    ‖(a : ℂ) + Complex.I * (b : ℂ) -
      (r : ℂ) * Complex.exp (Complex.I * (halfDiskAngle a b : ℂ))‖

/-- Explicit formula for `halfDiskMaxVal`. -/
theorem halfDiskMaxVal_def (a b r : ℝ) :
    halfDiskMaxVal a b r =
      max
        (max ‖(a : ℂ) + Complex.I * ((b + r : ℝ) : ℂ)‖
          ‖(a : ℂ) + Complex.I * ((b - r : ℝ) : ℂ)‖)
        ‖(a : ℂ) + Complex.I * (b : ℂ) -
          (r : ℂ) * Complex.exp (Complex.I * (halfDiskAngle a b : ℂ))‖ := by rfl

/-- Trigonometric expansion of `halfDiskMaxVal` rewriting `exp (I * θ)` in rectangular form. -/
theorem halfDiskMaxVal_eq_cos_sin (a b r : ℝ) :
    halfDiskMaxVal a b r =
      max (max ‖(a : ℂ) + Complex.I * ((b + r : ℝ) : ℂ)‖
          ‖(a : ℂ) + Complex.I * ((b - r : ℝ) : ℂ)‖)
        ‖(a : ℂ) + Complex.I * (b : ℂ) -
          (r : ℂ) * ((Real.cos (halfDiskAngle a b) : ℂ) +
            Complex.I * (Real.sin (halfDiskAngle a b) : ℂ))‖ := by
  have hexp : Complex.exp (Complex.I * (halfDiskAngle a b : ℂ)) =
      (Real.cos (halfDiskAngle a b) : ℂ) + Complex.I * (Real.sin (halfDiskAngle a b) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm]
  rw [halfDiskMaxVal_def, hexp]

/-- At zero radius, `halfDiskMaxVal a b 0` reduces to `‖a + I * b‖`. -/
@[simp]
theorem halfDiskMaxVal_zero_right (a b : ℝ) :
    halfDiskMaxVal a b 0 = ‖(a : ℂ) + Complex.I * (b : ℂ)‖ := by simp [halfDiskMaxVal_def]

/-- When the target point is the origin and `0 ≤ r`, `halfDiskMaxVal 0 0 r` equals `r`. -/
@[simp]
theorem halfDiskMaxVal_zero_left {r : ℝ} (hr : 0 ≤ r) : halfDiskMaxVal 0 0 r = r := by
  rw [halfDiskMaxVal_def]; simp [Real.norm_of_nonneg hr]

private lemma exp_halfDiskAngle_mem_halfDisk (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) * Complex.exp (Complex.I * (halfDiskAngle a b : ℂ)) ∈ halfDisk r := by
  have hexp : (r : ℂ) * Complex.exp (Complex.I * (halfDiskAngle a b : ℂ)) =
      ((r * Real.cos (halfDiskAngle a b) : ℝ) : ℂ) +
        Complex.I * ((r * Real.sin (halfDiskAngle a b) : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hexp, mem_halfDisk_ofReal_add_I_mul_iff, norm_ofReal_add_I_mul]
  refine ⟨mul_nonneg hr (cos_halfDiskAngle_nonneg a b), ?_⟩
  have htrig : (r * Real.cos (halfDiskAngle a b)) ^ 2 +
      (r * Real.sin (halfDiskAngle a b)) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (halfDiskAngle a b)
  rw [htrig, Real.sqrt_sq hr]

private lemma stationary_dist_eq_add_of_neg {a : ℝ} (ha : a < 0) (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(a : ℂ) + Complex.I * (b : ℂ) -
        (r : ℂ) * Complex.exp (Complex.I * (halfDiskAngle a b : ℂ))‖ =
      ‖(a : ℂ) + Complex.I * (b : ℂ)‖ + r := by
  let Z : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have ha_ne : a ≠ 0 := ha.ne
  have hZ_sq : Z ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hZ_pos : 0 < Z := Real.sqrt_pos.mpr (by nlinarith)
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hsqrt : Real.sqrt (1 + (b / a) ^ 2) = Z / (-a) := by
    have h1 : 1 + (b / a) ^ 2 = (Z / (-a)) ^ 2 := by
      rw [div_pow, div_pow, hZ_sq]; field_simp [ha_ne]
    rw [h1, Real.sqrt_sq (div_nonneg hZ_pos.le (neg_nonneg.mpr ha.le))]
  have hcos : Real.cos (halfDiskAngle a b) = -a / Z := by
    rw [halfDiskAngle_eq_arctan ha_ne, Real.cos_arctan, hsqrt]; field_simp [ha_ne, hZ_ne]
  have hsin : Real.sin (halfDiskAngle a b) = -b / Z := by
    rw [halfDiskAngle_eq_arctan ha_ne, Real.sin_arctan, hsqrt]; field_simp [ha_ne, hZ_ne]
  have hdiff : (a : ℂ) + Complex.I * (b : ℂ) -
        (r : ℂ) * Complex.exp (Complex.I * (halfDiskAngle a b : ℂ)) =
      ((a - r * Real.cos (halfDiskAngle a b) : ℝ) : ℂ) +
        Complex.I * ((b - r * Real.sin (halfDiskAngle a b) : ℝ) : ℂ) := by
    rw [mul_comm Complex.I (halfDiskAngle a b : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; push_cast; ring
  rw [hdiff, norm_ofReal_add_I_mul, norm_ofReal_add_I_mul, hcos, hsin]
  have hsq : (a - r * (-a / Z)) ^ 2 + (b - r * (-b / Z)) ^ 2 = (Z + r) ^ 2 := by
    calc (a - r * (-a / Z)) ^ 2 + (b - r * (-b / Z)) ^ 2
        = (a ^ 2 + b ^ 2) * (1 + r / Z) ^ 2 := by field_simp [hZ_ne]; ring
      _ = (Z + r) ^ 2 := by rw [← hZ_sq]; field_simp [hZ_ne]
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Every point `w ∈ halfDisk r` has distance at most `halfDiskMaxVal a b r` to `a + I * b`. -/
theorem le_halfDiskMaxVal {a b r : ℝ} {w : ℂ} (hw : w ∈ halfDisk r) :
    ‖((a : ℂ) + Complex.I * (b : ℂ)) - w‖ ≤ halfDiskMaxVal a b r := by
  rcases hw with ⟨hp, hw_norm⟩
  have hr : 0 ≤ r := (norm_nonneg w).trans hw_norm
  let z : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  rcases lt_or_ge a 0 with ha | ha
  · exact (norm_sub_le z w).trans ((by gcongr : ‖z‖ + ‖w‖ ≤ ‖z‖ + r).trans
      ((stationary_dist_eq_add_of_neg ha b hr).symm.trans_le (le_max_right _ _)))
  · let p : ℝ := w.re; let q : ℝ := w.im
    have hw_eq : w = (p : ℂ) + Complex.I * (q : ℂ) := (re_add_I_mul_im w).symm
    have hw_rect : ‖(p : ℂ) + Complex.I * (q : ℂ)‖ ≤ r := hw_eq ▸ hw_norm
    have hpq_sq : p ^ 2 + q ^ 2 ≤ r ^ 2 := sq_add_sq_le_of_norm_le hw_rect
    have hq_bounds : -r ≤ q ∧ q ≤ r := abs_le.mp (abs_im_le_of_norm_le hw_rect)
    have hsub : z - w = ((a - p : ℝ) : ℂ) + Complex.I * ((b - q : ℝ) : ℂ) := by
      rw [hw_eq]; push_cast; ring
    rcases le_or_gt 0 b with hb | hb
    · have hbound : ‖z - w‖ ≤ ‖(a : ℂ) + Complex.I * ((b + r : ℝ) : ℂ)‖ := by
        rw [le_iff_sq_le_sq_of_nonneg (norm_nonneg _) (norm_nonneg _), hsub,
          norm_sq_ofReal_add_I_mul, norm_sq_ofReal_add_I_mul]; nlinarith [hq_bounds.1]
      exact hbound.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hbound : ‖z - w‖ ≤ ‖(a : ℂ) + Complex.I * ((b - r : ℝ) : ℂ)‖ := by
        rw [le_iff_sq_le_sq_of_nonneg (norm_nonneg _) (norm_nonneg _), hsub,
          norm_sq_ofReal_add_I_mul, norm_sq_ofReal_add_I_mul]; nlinarith [hq_bounds.2]
      exact hbound.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Rectangular-pair upper-bound form of `le_halfDiskMaxVal`. -/
theorem le_halfDiskMaxVal_of_pair {a b r p q : ℝ} (hp : 0 ≤ p)
    (hpq : ‖(p : ℂ) + Complex.I * (q : ℂ)‖ ≤ r) :
    ‖((a : ℂ) + Complex.I * (b : ℂ)) - ((p : ℂ) + Complex.I * (q : ℂ))‖ ≤ halfDiskMaxVal a b r :=
  le_halfDiskMaxVal (mem_halfDisk_ofReal_add_I_mul_iff.mpr ⟨hp, hpq⟩)

private lemma exists_mem_halfDisk_eq_halfDiskMaxVal (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w ∈ halfDisk r, ‖((a : ℂ) + Complex.I * (b : ℂ)) - w‖ = halfDiskMaxVal a b r := by
  have hw1 : ((0 : ℝ) : ℂ) + Complex.I * ((-r : ℝ) : ℂ) ∈ halfDisk r := by
    rw [mem_halfDisk_ofReal_add_I_mul_iff, norm_ofReal_add_I_mul]
    exact ⟨le_rfl, by rw [show (0 : ℝ) ^ 2 + (-r) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr]⟩
  have hd1 : ‖((a : ℂ) + Complex.I * (b : ℂ)) - (((0 : ℝ) : ℂ) + Complex.I * ((-r : ℝ) : ℂ))‖ =
      ‖(a : ℂ) + Complex.I * ((b + r : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
  have hw2 : ((0 : ℝ) : ℂ) + Complex.I * (r : ℂ) ∈ halfDisk r := by
    rw [mem_halfDisk_ofReal_add_I_mul_iff, norm_ofReal_add_I_mul]
    exact ⟨le_rfl, by rw [show (0 : ℝ) ^ 2 + r ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr]⟩
  have hd2 : ‖((a : ℂ) + Complex.I * (b : ℂ)) - (((0 : ℝ) : ℂ) + Complex.I * (r : ℂ))‖ =
      ‖(a : ℂ) + Complex.I * ((b - r : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
  have hw3 := exp_halfDiskAngle_mem_halfDisk a b hr
  rw [halfDiskMaxVal_def]
  rcases max_choice (max ‖(a : ℂ) + Complex.I * ((b + r : ℝ) : ℂ)‖
        ‖(a : ℂ) + Complex.I * ((b - r : ℝ) : ℂ)‖)
      ‖(a : ℂ) + Complex.I * (b : ℂ) -
        (r : ℂ) * Complex.exp (Complex.I * (halfDiskAngle a b : ℂ))‖ with h12 | h3
  · rw [h12]
    rcases max_choice ‖(a : ℂ) + Complex.I * ((b + r : ℝ) : ℂ)‖
        ‖(a : ℂ) + Complex.I * ((b - r : ℝ) : ℂ)‖ with h1 | h2
    · exact ⟨_, hw1, hd1.trans h1.symm⟩
    · exact ⟨_, hw2, hd2.trans h2.symm⟩
  · exact ⟨_, hw3, h3.symm⟩

/-- For `0 ≤ r`, `halfDiskMaxVal a b r` is attained at some pair `(p, q)` in the closed right
half-disk. -/
theorem exists_halfDisk_eq_halfDiskMaxVal (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p q : ℝ, 0 ≤ p ∧ ‖(p : ℂ) + Complex.I * (q : ℂ)‖ ≤ r ∧
      ‖((a : ℂ) + Complex.I * (b : ℂ)) - ((p : ℂ) + Complex.I * (q : ℂ))‖ =
        halfDiskMaxVal a b r := by
  obtain ⟨w, hw, hdist⟩ := exists_mem_halfDisk_eq_halfDiskMaxVal a b hr
  exact ⟨w.re, w.im, hw.1, by simpa [re_add_I_mul_im] using hw.2,
    by simpa [re_add_I_mul_im] using hdist⟩

/-- Closed-form maximum distance from `a + I * b` over rectangular pairs `(p, q)` in the closed
right half-disk of radius `r ≥ 0`. -/
theorem isGreatest_halfDisk_dist (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun p : ℝ × ℝ ↦
        ‖((a : ℂ) + Complex.I * (b : ℂ)) - ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ r})
      (halfDiskMaxVal a b r) := by
  obtain ⟨p, q, hp, hpq, heq⟩ := exists_halfDisk_eq_halfDiskMaxVal a b hr
  exact ⟨⟨(p, q), ⟨hp, hpq⟩, heq⟩,
    fun _ ⟨⟨p, q⟩, ⟨hp, hpq⟩, h⟩ ↦ h ▸ le_halfDiskMaxVal_of_pair hp hpq⟩

/-- Strict-positivity specialization (`0 < r`) of `isGreatest_halfDisk_dist`. -/
theorem isGreatest_halfDisk_dist_of_pos (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    IsGreatest ((fun p : ℝ × ℝ ↦
        ‖((a : ℂ) + Complex.I * (b : ℂ)) - ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ r})
      (halfDiskMaxVal a b r) :=
  isGreatest_halfDisk_dist a b hr.le

/-- Complex-set form of `isGreatest_halfDisk_dist` directly over `halfDisk r`. -/
theorem isGreatest_halfDisk_dist_complex (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun w : ℂ ↦ ‖((a : ℂ) + Complex.I * (b : ℂ)) - w‖) '' halfDisk r)
      (halfDiskMaxVal a b r) := by
  obtain ⟨w, hw, heq⟩ := exists_mem_halfDisk_eq_halfDiskMaxVal a b hr
  exact ⟨⟨w, hw, heq⟩, fun _ ⟨w, hw, h⟩ ↦ h ▸ le_halfDiskMaxVal hw⟩

/-- Supremum formula for the distance from `a + I * b` to the closed right half-disk of radius
`r ≥ 0`. -/
theorem sSup_halfDisk_dist_eq (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    sSup ((fun p : ℝ × ℝ ↦
        ‖((a : ℂ) + Complex.I * (b : ℂ)) - ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ r}) =
      halfDiskMaxVal a b r :=
  (isGreatest_halfDisk_dist a b hr).isLUB.csSup_eq
    ⟨halfDiskMaxVal a b r, (isGreatest_halfDisk_dist a b hr).1⟩

/-- Complex-set supremum formula for the distance from `a + I * b` to `halfDisk r`. -/
theorem sSup_halfDisk_dist_complex_eq (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    sSup ((fun w : ℂ ↦ ‖((a : ℂ) + Complex.I * (b : ℂ)) - w‖) '' halfDisk r) =
      halfDiskMaxVal a b r :=
  (isGreatest_halfDisk_dist_complex a b hr).isLUB.csSup_eq
    ⟨halfDiskMaxVal a b r, (isGreatest_halfDisk_dist_complex a b hr).1⟩

/-! ### Linear extrema on a closed right half-disk -/

/-- Cauchy-Schwarz upper bound on `2 * R * p + 2 * X * q` over complex magnitude
`‖p + I * q‖ ≤ C`. -/
theorem two_mul_add_le_two_mul_sqrt {R X p q C : ℝ}
    (hpq : ‖(p : ℂ) + Complex.I * (q : ℂ)‖ ≤ C) :
    2 * R * p + 2 * X * q ≤ 2 * C * Real.sqrt (R ^ 2 + X ^ 2) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hpq
  have hpq_sq : p ^ 2 + q ^ 2 ≤ C ^ 2 := sq_add_sq_le_of_norm_le hpq
  let Z : ℝ := Real.sqrt (R ^ 2 + X ^ 2)
  have hZ_sq : Z ^ 2 = R ^ 2 + X ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |R * p + X * q| ≤ C * Z := by
    rw [le_iff_sq_le_sq_of_nonneg (abs_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _)), sq_abs]
    have hid : (R ^ 2 + X ^ 2) * (p ^ 2 + q ^ 2) - (R * p + X * q) ^ 2 =
        (R * q - X * p) ^ 2 := by ring
    have h1 : (R * p + X * q) ^ 2 ≤ (R ^ 2 + X ^ 2) * C ^ 2 :=
      (by nlinarith [hid] : (R * p + X * q) ^ 2 ≤ (R ^ 2 + X ^ 2) * (p ^ 2 + q ^ 2)).trans
        (mul_le_mul_of_nonneg_left hpq_sq (by positivity))
    exact h1.trans_eq (by rw [mul_pow, hZ_sq, mul_comm])
  linarith [le_abs_self (R * p + X * q)]

/-- Lower bound `-2 * X * C ≤ 2 * R * p + 2 * X * q` on the closed right half-disk when `0 ≤ R`
and `0 ≤ X`. -/
theorem neg_two_mul_le_two_mul_add {R X p q C : ℝ} (hR : 0 ≤ R) (hX : 0 ≤ X) (hp : 0 ≤ p)
    (hpq : ‖(p : ℂ) + Complex.I * (q : ℂ)‖ ≤ C) :
    -2 * X * C ≤ 2 * R * p + 2 * X * q := by
  have hq_lower : -C ≤ q := (abs_le.mp (abs_im_le_of_norm_le hpq)).1
  nlinarith

/-- Maximum of `2 * R * p + 2 * X * q` over the closed right half-disk of radius `C ≥ 0` when
`0 ≤ R`. -/
theorem isGreatest_halfDisk_linear {R X C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) :
    IsGreatest ((fun p : ℝ × ℝ ↦ 2 * R * p.1 + 2 * X * p.2) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ C})
      (2 * C * Real.sqrt (R ^ 2 + X ^ 2)) := by
  refine ⟨?_, fun _ ⟨⟨p, q⟩, ⟨_, hpq⟩, h⟩ ↦ h ▸ two_mul_add_le_two_mul_sqrt hpq⟩
  let Z : ℝ := Real.sqrt (R ^ 2 + X ^ 2)
  by_cases hZ0 : Z = 0
  · refine ⟨(0, 0), by simp [hC], ?_⟩
    change 2 * R * 0 + 2 * X * 0 = 2 * C * Z; rw [hZ0]; ring
  · have hZ_pos : 0 < Z := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hZ0)
    have hZ_sq : Z ^ 2 = R ^ 2 + X ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨(C * R / Z, C * X / Z), ⟨by positivity, ?_⟩, ?_⟩
    · rw [norm_ofReal_add_I_mul]
      have hsq : (C * R / Z) ^ 2 + (C * X / Z) ^ 2 = C ^ 2 := by
        calc
          (C * R / Z) ^ 2 + (C * X / Z) ^ 2 = C ^ 2 * ((R ^ 2 + X ^ 2) / Z ^ 2) := by ring
          _ = C ^ 2 := by rw [← hZ_sq, div_self (pow_ne_zero 2 hZ0), mul_one]
      rw [hsq, Real.sqrt_sq hC]
    · dsimp only
      calc
        2 * R * (C * R / Z) + 2 * X * (C * X / Z) = 2 * C * ((R ^ 2 + X ^ 2) / Z) := by ring
        _ = 2 * C * Z := by rw [← hZ_sq]; field_simp [hZ0]

/-- Supremum form of `isGreatest_halfDisk_linear`. -/
theorem sSup_halfDisk_linear_eq {R X C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) :
    sSup ((fun p : ℝ × ℝ ↦ 2 * R * p.1 + 2 * X * p.2) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ C}) =
      2 * C * Real.sqrt (R ^ 2 + X ^ 2) :=
  (isGreatest_halfDisk_linear (X := X) hR hC).isLUB.csSup_eq
    ⟨2 * C * Real.sqrt (R ^ 2 + X ^ 2), (isGreatest_halfDisk_linear (X := X) hR hC).1⟩

/-- Minimum of `2 * R * p + 2 * X * q` over the closed right half-disk of radius `C ≥ 0` when
`0 ≤ R` and `0 ≤ X`. -/
theorem isLeast_halfDisk_linear {R X C : ℝ} (hR : 0 ≤ R) (hX : 0 ≤ X) (hC : 0 ≤ C) :
    IsLeast ((fun p : ℝ × ℝ ↦ 2 * R * p.1 + 2 * X * p.2) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ C})
      (-2 * X * C) := by
  refine ⟨⟨(0, -C), ⟨le_rfl, ?_⟩, by ring⟩,
    fun _ ⟨⟨p, q⟩, ⟨hp, hpq⟩, h⟩ ↦ h ▸ neg_two_mul_le_two_mul_add hR hX hp hpq⟩
  rw [norm_ofReal_add_I_mul, show (0 : ℝ) ^ 2 + (-C) ^ 2 = C ^ 2 by ring, Real.sqrt_sq hC]

/-- Infimum form of `isLeast_halfDisk_linear`. -/
theorem sInf_halfDisk_linear_eq {R X C : ℝ} (hR : 0 ≤ R) (hX : 0 ≤ X) (hC : 0 ≤ C) :
    sInf ((fun p : ℝ × ℝ ↦ 2 * R * p.1 + 2 * X * p.2) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ C}) =
      -2 * X * C :=
  (isLeast_halfDisk_linear hR hX hC).isGLB.csInf_eq
    ⟨-2 * X * C, (isLeast_halfDisk_linear hR hX hC).1⟩

/-! ### Polygonal norm upper bound and Kronecker max-sum equivalence -/

/-- Cosine coefficient vector for the regular `N'`-gon outer polygonal norm bound. -/
noncomputable def polyCosVec (N' : ℕ) (k : Fin N') : ℝ :=
  Real.cos ((2 * ((k : ℕ) : ℝ) + 1) * Real.pi / (N' : ℝ)) / Real.cos (Real.pi / (N' : ℝ))

/-- Unapplied definition of `polyCosVec`. -/
theorem polyCosVec_def (N' : ℕ) :
    polyCosVec N' = fun k : Fin N' ↦
      Real.cos ((2 * ((k : ℕ) : ℝ) + 1) * Real.pi / (N' : ℝ)) /
        Real.cos (Real.pi / (N' : ℝ)) := by rfl

/-- Evaluation of `polyCosVec`. -/
@[simp]
theorem polyCosVec_apply (N' : ℕ) (k : Fin N') :
    polyCosVec N' k =
      Real.cos ((2 * ((k : ℕ) : ℝ) + 1) * Real.pi / (N' : ℝ)) /
        Real.cos (Real.pi / (N' : ℝ)) := by rfl

/-- Sine coefficient vector for the regular `N'`-gon outer polygonal norm bound. -/
noncomputable def polySinVec (N' : ℕ) (k : Fin N') : ℝ :=
  Real.sin ((2 * ((k : ℕ) : ℝ) + 1) * Real.pi / (N' : ℝ)) / Real.cos (Real.pi / (N' : ℝ))

/-- Unapplied definition of `polySinVec`. -/
theorem polySinVec_def (N' : ℕ) :
    polySinVec N' = fun k : Fin N' ↦
      Real.sin ((2 * ((k : ℕ) : ℝ) + 1) * Real.pi / (N' : ℝ)) /
        Real.cos (Real.pi / (N' : ℝ)) := by rfl

/-- Evaluation of `polySinVec`. -/
@[simp]
theorem polySinVec_apply (N' : ℕ) (k : Fin N') :
    polySinVec N' k =
      Real.sin ((2 * ((k : ℕ) : ℝ) + 1) * Real.pi / (N' : ℝ)) /
        Real.cos (Real.pi / (N' : ℝ)) := by rfl

/-- For `3 ≤ N'`, `Real.cos (Real.pi / N')` is strictly positive. -/
theorem cos_pi_div_pos {N' : ℕ} (hN' : 3 ≤ N') : 0 < Real.cos (Real.pi / (N' : ℝ)) := by
  have hN'_real : (3 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'
  have hpi : 0 < Real.pi := Real.pi_pos
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨by linarith [show 0 < Real.pi / (N' : ℝ) by positivity], ?_⟩
  exact (div_le_div_of_nonneg_left hpi.le (by norm_num) hN'_real).trans_lt (by linarith)

/-- Existential polygonal norm upper bound valid for every integer `3 ≤ N'`. -/
theorem exists_polygonal_ge_norm_of_three_le {N' : ℕ} (hN' : 3 ≤ N') (x y : ℝ) :
    ∃ k : Fin N',
      ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ≤ polyCosVec N' k * x + polySinVec N' k * y := by
  let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  by_cases hz : z = 0
  · have hx : x = 0 := by simpa [z] using congrArg Complex.re hz
    have hy : y = 0 := by simpa [z] using congrArg Complex.im hz
    exact ⟨⟨0, by omega⟩, by simp [hx, hy]⟩
  · let ψ : ℝ := Complex.arg z
    have hx_eq : x = ‖z‖ * Real.cos ψ := by simp [z, ψ]
    have hy_eq : y = ‖z‖ * Real.sin ψ := by simp [z, ψ]
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 0 < N')
    have hpi : 0 < Real.pi := Real.pi_pos
    let δ : ℝ := 2 * Real.pi / (N' : ℝ)
    have hδ_pos : 0 < δ := by positivity
    let m : ℤ := ⌊ψ / δ⌋
    have hm_le : (m : ℝ) * δ ≤ ψ := (le_div_iff₀ hδ_pos).mp (Int.floor_le (ψ / δ))
    have hlt_m : ψ < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (ψ / δ))
    let θm : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (N' : ℝ)
    have hdiff_abs : |ψ - θm| ≤ Real.pi / (N' : ℝ) := by
      rw [abs_le]
      have h1 : (m : ℝ) * δ = θm - Real.pi / (N' : ℝ) := by dsimp only [δ, θm]; ring
      have h2 : ((m : ℝ) + 1) * δ = θm + Real.pi / (N' : ℝ) := by dsimp only [δ, θm]; ring
      constructor <;> linarith
    let Nz : ℤ := (N' : ℤ)
    have hNz_pos : 0 < Nz := by change 0 < (N' : ℤ); omega
    let kNat : ℕ := (m % Nz).toNat
    have hkNat_cast : (kNat : ℤ) = m % Nz :=
      Int.toNat_of_nonneg (Int.emod_nonneg m hNz_pos.ne')
    have hkNat_lt : kNat < N' :=
      Int.ofNat_lt.mp (hkNat_cast.trans_lt (Int.emod_lt_of_pos m hNz_pos))
    let k : Fin N' := ⟨kNat, hkNat_lt⟩
    refine ⟨k, ?_⟩
    let qz : ℤ := m / Nz
    have hdiv_mod : (N' : ℝ) * (qz : ℝ) + ((k : ℕ) : ℝ) = (m : ℝ) := by
      have hint : Nz * qz + (kNat : ℤ) = m := by
        rw [hkNat_cast]; exact Int.mul_ediv_add_emod m Nz
      exact_mod_cast hint
    let φk : ℝ := (2 * ((k : ℕ) : ℝ) + 1) * Real.pi / (N' : ℝ)
    have hangle_shift : ψ - φk = (ψ - θm) + (qz : ℝ) * (2 * Real.pi) := by
      have hkm : (m : ℝ) - ((k : ℕ) : ℝ) = (N' : ℝ) * (qz : ℝ) := by linarith
      have hθφ : θm - φk = (qz : ℝ) * (2 * Real.pi) := by
        calc
          θm - φk = 2 * ((m : ℝ) - ((k : ℕ) : ℝ)) * Real.pi / (N' : ℝ) := by
            dsimp only [θm, φk]; ring
          _ = 2 * ((N' : ℝ) * (qz : ℝ)) * Real.pi / (N' : ℝ) := by rw [hkm]
          _ = (qz : ℝ) * (2 * Real.pi) := by field_simp [hN'_pos.ne']
      linarith
    have hpi_div_le_pi : Real.pi / (N' : ℝ) ≤ Real.pi :=
      div_le_self hpi.le (by exact_mod_cast (by omega : 1 ≤ N'))
    have hcos_ge : Real.cos (Real.pi / (N' : ℝ)) ≤ Real.cos (ψ - φk) := by
      rw [hangle_shift, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (ψ - θm)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hdiff_abs.trans hpi_div_le_pi⟩ ⟨by positivity, hpi_div_le_pi⟩ hdiff_abs
    rw [polyCosVec_apply, polySinVec_apply]
    change ‖z‖ ≤ Real.cos φk / Real.cos (Real.pi / (N' : ℝ)) * x +
      Real.sin φk / Real.cos (Real.pi / (N' : ℝ)) * y
    have hrhs : Real.cos φk / Real.cos (Real.pi / (N' : ℝ)) * x +
          Real.sin φk / Real.cos (Real.pi / (N' : ℝ)) * y =
        (‖z‖ * Real.cos (ψ - φk)) / Real.cos (Real.pi / (N' : ℝ)) := by
      rw [hx_eq, hy_eq, Real.cos_sub]; ring
    rw [hrhs, le_div_iff₀ (cos_pi_div_pos hN')]
    exact mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg z)

/-- Existential polygonal norm upper bound for `4 ≤ N'`. -/
theorem exists_polygonal_ge_norm {N' : ℕ} (hN' : 4 ≤ N') (x y : ℝ) :
    ∃ k : Fin N', ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ≤ polyCosVec N' k * x + polySinVec N' k * y :=
  exists_polygonal_ge_norm_of_three_le (by omega) x y

/-- Maximum-over-`Fin N'` polygonal norm upper bound for any `3 ≤ N'`. -/
theorem norm_complex_le_polygonal_of_three_le {N' : ℕ} (hN' : 3 ≤ N')
    (hne : (Finset.univ : Finset (Fin N')).Nonempty) (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ≤
      Finset.univ.sup' hne (fun k : Fin N' ↦ polyCosVec N' k * x + polySinVec N' k * y) := by
  obtain ⟨k, hk⟩ := exists_polygonal_ge_norm_of_three_le hN' x y
  exact hk.trans (Finset.le_sup' (fun j : Fin N' ↦ polyCosVec N' j * x + polySinVec N' j * y)
    (Finset.mem_univ k))

/-- Polygonal upper bound on the complex magnitude `‖x + I * y‖` for any `4 ≤ N'`. -/
theorem norm_complex_le_polygonal {N' : ℕ} (hN' : 4 ≤ N')
    (hne : (Finset.univ : Finset (Fin N')).Nonempty) (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ≤
      Finset.univ.sup' hne (fun k : Fin N' ↦ polyCosVec N' k * x + polySinVec N' k * y) :=
  norm_complex_le_polygonal_of_three_le (by omega) hne x y

private lemma poly_four_eval (x y : ℝ) :
    (polyCosVec 4 0 * x + polySinVec 4 0 * y = x + y) ∧
      (polyCosVec 4 1 * x + polySinVec 4 1 * y = -x + y) ∧
      (polyCosVec 4 2 * x + polySinVec 4 2 * y = -x - y) ∧
      (polyCosVec 4 3 * x + polySinVec 4 3 * y = x - y) := by
  have hd : Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
  have hc_ne : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hs_eq : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have ha0 : (2 * (((0 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / ((4 : ℕ) : ℝ) =
      Real.pi / 4 := by norm_num
  have ha1 : (2 * (((1 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / ((4 : ℕ) : ℝ) =
      Real.pi - Real.pi / 4 := by norm_num; ring
  have ha2 : (2 * (((2 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / ((4 : ℕ) : ℝ) =
      Real.pi / 4 + Real.pi := by norm_num; ring
  have ha3 : (2 * (((3 : Fin 4) : ℕ) : ℝ) + 1) * Real.pi / ((4 : ℕ) : ℝ) =
      -(Real.pi / 4) + 2 * Real.pi := by norm_num; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [polyCosVec_apply, polySinVec_apply, ha0, hd, hs_eq, div_self hc_ne]; ring
  · rw [polyCosVec_apply, polySinVec_apply, ha1, hd, Real.cos_pi_sub, Real.sin_pi_sub, hs_eq,
      neg_div, div_self hc_ne]; ring
  · rw [polyCosVec_apply, polySinVec_apply, ha2, hd, Real.cos_add_pi, Real.sin_add_pi, hs_eq,
      neg_div, div_self hc_ne]; ring
  · rw [polyCosVec_apply, polySinVec_apply, ha3, hd, Real.cos_add_two_pi, Real.cos_neg,
      Real.sin_add_two_pi, Real.sin_neg, hs_eq, neg_div, div_self hc_ne]; ring

/-- At `N' = 4`, the polygonal upper bound evaluates identically to `|x| + |y|`. -/
theorem polygonal_four_eq_abs_add_abs (x y : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin 4 ↦ polyCosVec 4 k * x + polySinVec 4 k * y) = |x| + |y| := by
  obtain ⟨h0, h1, h2, h3⟩ := poly_four_eval x y
  let f : Fin 4 → ℝ := fun k ↦ polyCosVec 4 k * x + polySinVec 4 k * y
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro k _; fin_cases k
    · change f 0 ≤ _; rw [show f 0 = x + y from h0]; linarith [le_abs_self x, le_abs_self y]
    · change f 1 ≤ _; rw [show f 1 = -x + y from h1]; linarith [neg_le_abs x, le_abs_self y]
    · change f 2 ≤ _; rw [show f 2 = -x - y from h2]; linarith [neg_le_abs x, neg_le_abs y]
    · change f 3 ≤ _; rw [show f 3 = x - y from h3]; linarith [le_abs_self x, neg_le_abs y]
  · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact (by rw [abs_of_nonneg hx, abs_of_nonneg hy, ← h0] : |x| + |y| = f 0) ▸
        Finset.le_sup' f (Finset.mem_univ 0)
    · exact (by rw [abs_of_nonneg hx, abs_of_nonpos hy, ← sub_eq_add_neg, ← h3] :
          |x| + |y| = f 3) ▸ Finset.le_sup' f (Finset.mem_univ 3)
    · exact (by rw [abs_of_nonpos hx, abs_of_nonneg hy, ← h1] : |x| + |y| = f 1) ▸
        Finset.le_sup' f (Finset.mem_univ 1)
    · exact (by rw [abs_of_nonpos hx, abs_of_nonpos hy, ← sub_eq_add_neg, ← h2] :
          |x| + |y| = f 2) ▸ Finset.le_sup' f (Finset.mem_univ 2)

/-- Kronecker product of two vectors indexed by `α` and `β`, viewed as a vector on `α × β`. -/
def kroneckerVec {α β : Type*} (u : α → ℝ) (v : β → ℝ) : α × β → ℝ := fun p ↦ u p.1 * v p.2

/-- Unapplied definition of `kroneckerVec`. -/
theorem kroneckerVec_def {α β : Type*} (u : α → ℝ) (v : β → ℝ) :
    kroneckerVec u v = fun p ↦ u p.1 * v p.2 := by rfl

/-- Evaluation of `kroneckerVec`. -/
@[simp, grind =]
theorem kroneckerVec_apply {α β : Type*} (u : α → ℝ) (v : β → ℝ) (p : α × β) :
    kroneckerVec u v p = u p.1 * v p.2 := by rfl

/-- Bridge identifying `kroneckerVec u v` with the entrywise evaluation of the matrix Kronecker
product of unit-column matrices `(Matrix.of fun i _ ↦ u i) ⊗ₖ (Matrix.of fun j _ ↦ v j)`. -/
theorem of_kronecker_of_apply {α β : Type*} (u : α → ℝ) (v : β → ℝ) (p : α × β)
    (q : Unit × Unit) :
    ((Matrix.of fun (i : α) (_ : Unit) ↦ u i) ⊗ₖ
      (Matrix.of fun (j : β) (_ : Unit) ↦ v j)) p q = kroneckerVec u v p := by
  rcases p with ⟨i, j⟩; rcases q with ⟨⟨⟩, ⟨⟩⟩; simp [Matrix.kroneckerMap_apply]

/-- Kronecker product of a column vector `u : α → ℝ` with a matrix `M : Matrix β γ ℝ`, viewed as
a matrix indexed by `(α × β)` and `γ`. -/
def kroneckerColMat {α β γ : Type*} (u : α → ℝ) (M : Matrix β γ ℝ) : Matrix (α × β) γ ℝ :=
  Matrix.of fun p k ↦ u p.1 * M p.2 k

/-- Unapplied definition of `kroneckerColMat`. -/
theorem kroneckerColMat_def {α β γ : Type*} (u : α → ℝ) (M : Matrix β γ ℝ) :
    kroneckerColMat u M = Matrix.of fun p k ↦ u p.1 * M p.2 k := by rfl

/-- Entrywise evaluation of `kroneckerColMat`. -/
@[simp, grind =]
theorem kroneckerColMat_apply {α β γ : Type*} (u : α → ℝ) (M : Matrix β γ ℝ) (p : α × β)
    (k : γ) : kroneckerColMat u M p k = u p.1 * M p.2 k := by rfl

/-- Bridge identifying `kroneckerColMat u M` with `(Matrix.of fun i _ ↦ u i) ⊗ₖ M`. -/
theorem of_kronecker_mat_apply {α β γ : Type*} (u : α → ℝ) (M : Matrix β γ ℝ) (p : α × β)
    (k : γ) :
    ((Matrix.of fun (i : α) (_ : Unit) ↦ u i) ⊗ₖ M) p ((), k) = kroneckerColMat u M p k := by
  rcases p with ⟨i, j⟩; simp [Matrix.kroneckerMap_apply]

/-- Mixed-product identity `(u ⊗ M) x = u ⊗ (M x)` for `kroneckerColMat` and `kroneckerVec`. -/
@[simp]
theorem kroneckerColMat_mulVec {α β γ : Type*} [Fintype γ] (u : α → ℝ) (M : Matrix β γ ℝ)
    (x : γ → ℝ) :
    (kroneckerColMat u M).mulVec x = kroneckerVec u (M.mulVec x) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, kroneckerColMat_apply, kroneckerVec_apply, mul_assoc,
    ← Finset.mul_sum]

/-- Equivalence between bounding the sum of two finite maxima and bounding all pairwise sums. -/
theorem sup_add_sup_le_iff_forall {α β : Type*} [Fintype α] [Fintype β]
    (ha : (Finset.univ : Finset α).Nonempty) (hb : (Finset.univ : Finset β).Nonempty)
    (x : α → ℝ) (y : β → ℝ) (z : ℝ) :
    Finset.univ.sup' ha x + Finset.univ.sup' hb y ≤ z ↔ ∀ (j : β) (i : α), x i + y j ≤ z := by
  refine ⟨fun h j i ↦ (add_le_add (Finset.le_sup' x (Finset.mem_univ i))
    (Finset.le_sup' y (Finset.mem_univ j))).trans h, fun h ↦ ?_⟩
  have hx : Finset.univ.sup' ha x ≤ z - Finset.univ.sup' hb y :=
    Finset.sup'_le ha x fun i _ ↦ by
      linarith [Finset.sup'_le hb y fun j _ ↦ show y j ≤ z - x i by linarith [h j i]]
  linarith

/-- Kronecker-vector characterization of `max_i x_i + max_j y_j ≤ z`. -/
theorem sup_add_sup_le_iff_kroneckerVec {N' N'' : ℕ} [Nonempty (Fin N')] [Nonempty (Fin N'')]
    (x : Fin N' → ℝ) (y : Fin N'' → ℝ) (z : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.sup' Finset.univ_nonempty y ≤ z ↔
      kroneckerVec (fun _ : Fin N'' ↦ (1 : ℝ)) x +
        kroneckerVec y (fun _ : Fin N' ↦ (1 : ℝ)) ≤ fun _ : Fin N'' × Fin N' ↦ z := by
  rw [sup_add_sup_le_iff_forall]
  exact ⟨fun h ⟨j, i⟩ ↦ by simpa [Pi.add_apply] using h j i,
    fun h j i ↦ by simpa [Pi.add_apply] using h (j, i)⟩

/-- Pairwise-bound characterization of `max_i x_i + max_j y_j ≤ z`. -/
theorem sup_add_sup_le_iff_kronecker {N' N'' : ℕ} [Nonempty (Fin N')] [Nonempty (Fin N'')]
    (x : Fin N' → ℝ) (y : Fin N'' → ℝ) (z : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.sup' Finset.univ_nonempty y ≤ z ↔
      ∀ (j : Fin N'') (i : Fin N'), x i + y j ≤ z :=
  sup_add_sup_le_iff_forall Finset.univ_nonempty Finset.univ_nonempty x y z

/-- Explicit `Matrix.kroneckerMap (*)` (`⊗ₖ`) column-matrix entrywise characterization of
`max_i x_i + max_j y_j ≤ z`. -/
theorem sup_add_sup_le_iff_matrix_kronecker {N' N'' : ℕ} [Nonempty (Fin N')] [Nonempty (Fin N'')]
    (x : Fin N' → ℝ) (y : Fin N'' → ℝ) (z : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty x + Finset.univ.sup' Finset.univ_nonempty y ≤ z ↔
      ∀ (p : Fin N'' × Fin N') (q : Unit × Unit),
        (((Matrix.of fun (_ : Fin N'') (_ : Unit) ↦ (1 : ℝ)) ⊗ₖ
            (Matrix.of fun (i : Fin N') (_ : Unit) ↦ x i)) +
          ((Matrix.of fun (j : Fin N'') (_ : Unit) ↦ y j) ⊗ₖ
            (Matrix.of fun (_ : Fin N') (_ : Unit) ↦ (1 : ℝ)))) p q ≤ z := by
  rw [sup_add_sup_le_iff_forall]
  exact ⟨fun h ⟨j, i⟩ ⟨⟨⟩, ⟨⟩⟩ ↦ by simpa [Matrix.add_apply, of_kronecker_of_apply] using h j i,
    fun h j i ↦ by simpa [Matrix.add_apply, of_kronecker_of_apply] using h (j, i) ((), ())⟩

end Papers.arxiv_2307_12277
