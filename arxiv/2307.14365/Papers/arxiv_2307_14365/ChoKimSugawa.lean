module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of logarithmic coefficients of inverse functions in certain classes of
   univalent functions", arXiv:2307.14365, https://arxiv.org/abs/2307.14365. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Cho–Kim–Sugawa Maximum Lemma for Quadratic Polynomials on the Closed Unit Disk

Formalization of Lemma 2.2 (Cho–Kim–Sugawa) from Sanju Mandal and
Molla Basir Ahamed, *Second Hankel determinant of logarithmic coefficients of inverse functions
in certain classes of univalent functions* (`arXiv:2307.14365`), under standard Lean axioms.

## Main declarations

- `choKimSugawaObj`, `choKimSugawaR`, `choKimSugawaMax`: objective, auxiliary `R(A, B, C)`,
  and supremum over `Metric.closedBall (0 : ℂ) 1`.
- `exists_choKimSugawaObj_eq_choKimSugawaMax`, `choKimSugawaObj_le_choKimSugawaMax`: disk
  attainment and upper bound.
- `choKimSugawaMax_eq_of_mul_nonneg`, `choKimSugawaMax_eq_of_mul_neg`: Case (i) (`0 ≤ A * C`)
  and Case (ii) (`A * C < 0`) exact formulas.
- `choKimSugawaObj_le_of_mul_nonneg`, `choKimSugawaObj_le_of_mul_neg`, and subcase corollaries.
-/

public section

namespace Papers.arxiv_2307_14365

open Complex Metric Set

/-! ### Definitions and Basic API -/

/-- Objective `‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2`. -/
noncomputable def choKimSugawaObj (A B C : ℝ) (z : ℂ) : ℝ :=
  ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2

theorem choKimSugawaObj_def (A B C : ℝ) : choKimSugawaObj A B C =
    fun z ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by
  ext z; rw [choKimSugawaObj]

@[simp, grind =]
theorem choKimSugawaObj_apply (A B C : ℝ) (z : ℂ) : choKimSugawaObj A B C z =
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 := by rw [choKimSugawaObj]

/-- Auxiliary boundary quantity `R(A, B, C)` in Case (ii) of the Cho–Kim–Sugawa lemma. -/
noncomputable def choKimSugawaR (A B C : ℝ) : ℝ :=
  if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
  else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
  else (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))

theorem choKimSugawaR_def : choKimSugawaR = fun A B C ↦
    if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
    else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
    else (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by ext A B C; rw [choKimSugawaR]

@[simp, grind =]
theorem choKimSugawaR_apply (A B C : ℝ) : choKimSugawaR A B C =
    if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
    else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
    else (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by rw [choKimSugawaR]

/-- Supremum of `choKimSugawaObj A B C` over `Metric.closedBall (0 : ℂ) 1`. -/
noncomputable def choKimSugawaMax (A B C : ℝ) : ℝ :=
  sSup (choKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1)

theorem choKimSugawaMax_def : choKimSugawaMax =
    fun A B C ↦ sSup (choKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1) := by
  ext A B C; rw [choKimSugawaMax]

theorem choKimSugawaMax_apply (A B C : ℝ) : choKimSugawaMax A B C =
    sSup (choKimSugawaObj A B C '' Metric.closedBall (0 : ℂ) 1) := by rw [choKimSugawaMax]

/-! ### Compactness Attainment and Symmetry -/

private lemma continuous_choKimSugawaObj (A B C : ℝ) : Continuous (choKimSugawaObj A B C) := by
  simp only [choKimSugawaObj_def]; fun_prop

/-- The supremum `choKimSugawaMax A B C` is attained on `Metric.closedBall (0 : ℂ) 1`. -/
theorem exists_choKimSugawaObj_eq_choKimSugawaMax (A B C : ℝ) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1, choKimSugawaObj A B C z = choKimSugawaMax A B C := by
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (continuous_choKimSugawaObj A B C).continuousOn
  refine ⟨z₀, hz₀, le_antisymm ?_ ?_⟩ <;> rw [choKimSugawaMax_apply]
  · exact le_csSup ⟨_, by rintro _ ⟨w, hw, rfl⟩; exact hmax hw⟩ ⟨z₀, hz₀, rfl⟩
  · exact csSup_le ⟨_, z₀, hz₀, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw)

/-- Pointwise upper bound on `choKimSugawaObj` by `choKimSugawaMax` on the closed unit disk. -/
theorem choKimSugawaObj_le_choKimSugawaMax {A B C : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    choKimSugawaObj A B C z ≤ choKimSugawaMax A B C := by
  rw [choKimSugawaMax_apply]
  exact le_csSup ((isCompact_closedBall (0 : ℂ) 1).image
    (continuous_choKimSugawaObj A B C)).bddAbove ⟨z, hz, rfl⟩

private lemma choKimSugawaMax_eq_of_bounds {A B C M : ℝ}
    (hub : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, choKimSugawaObj A B C z ≤ M)
    (hw : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, choKimSugawaObj A B C z = M) :
    choKimSugawaMax A B C = M := by
  obtain ⟨z₀, hz₀, rfl⟩ := hw
  refine le_antisymm ?_ (choKimSugawaObj_le_choKimSugawaMax hz₀)
  rw [choKimSugawaMax_apply]
  exact csSup_le ⟨_, z₀, hz₀, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hub w hw)

private lemma choKimSugawaMax_neg_all (A B C : ℝ) :
    choKimSugawaMax (-A) (-B) (-C) = choKimSugawaMax A B C := by
  have heq (z : ℂ) : choKimSugawaObj (-A) (-B) (-C) z = choKimSugawaObj A B C z := by
    simp only [choKimSugawaObj_apply, Complex.ofReal_neg]
    rw [show -(A : ℂ) + -(B : ℂ) * z + -(C : ℂ) * z ^ 2 =
      -((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) by ring, norm_neg]
  rw [choKimSugawaMax_apply, choKimSugawaMax_apply]; congr 1; ext y; simp only [mem_image, heq]

private lemma choKimSugawaMax_neg_mid (A B C : ℝ) :
    choKimSugawaMax A (-B) C = choKimSugawaMax A B C := by
  have heq (z : ℂ) : choKimSugawaObj A (-B) C (-z) = choKimSugawaObj A B C z := by
    simp only [choKimSugawaObj_apply, Complex.ofReal_neg, norm_neg]
    rw [show (A : ℂ) + -(B : ℂ) * -z + (C : ℂ) * (-z) ^ 2 =
      (A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2 by ring]
  rw [choKimSugawaMax_apply, choKimSugawaMax_apply]; congr 1; ext y; constructor <;>
    rintro ⟨z, hz, rfl⟩
  · exact ⟨-z, by simpa [mem_closedBall_zero_iff] using hz, by rw [← heq (-z), neg_neg]⟩
  · exact ⟨-z, by simpa [mem_closedBall_zero_iff] using hz, heq z⟩

private lemma choKimSugawaObj_ofReal (a b c t : ℝ) :
    choKimSugawaObj a b c (t : ℂ) = |a + b * t + c * t ^ 2| + 1 - t ^ 2 := by
  rw [choKimSugawaObj_apply, show (a : ℂ) + (b : ℂ) * (t : ℂ) + (c : ℂ) * (t : ℂ) ^ 2 =
    ((a + b * t + c * t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Case (i): `0 ≤ A * C` -/

private lemma abs_add_of_mul_nonneg {u v : ℝ} (huv : 0 ≤ u * v) : |u + v| = |u| + |v| := by
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have hv := nonneg_of_mul_nonneg_right huv hu
    rw [abs_of_pos hu, abs_of_nonneg hv, abs_of_nonneg (add_nonneg hu.le hv)]
  · simp
  · have hv := nonpos_of_mul_nonneg_right huv hu
    rw [abs_of_neg hu, abs_of_nonpos hv, abs_of_neg (add_neg_of_neg_of_nonpos hu hv)]; ring

private lemma exists_witness_mul_nonneg {A B C r : ℝ} (hAC : 0 ≤ A * C)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ∃ z ∈ Metric.closedBall (0 : ℂ) 1,
      choKimSugawaObj A B C z = 1 + |A| + |B| * r - (1 - |C|) * r ^ 2 := by
  obtain ⟨s, hs_sq, hs_abs, hn⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ |s| = 1 ∧
      0 ≤ (A + C * r ^ 2) * (s * B) := by
    rcases le_or_gt 0 ((A + C * r ^ 2) * B) with h | h
    · exact ⟨1, by norm_num, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by norm_num, by linarith⟩
  refine ⟨((s * r : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
    simpa [abs_mul, hs_abs, abs_of_nonneg hr0] using hr1), ?_⟩
  have hrew : A + B * (s * r) + C * (s * r) ^ 2 = (A + C * r ^ 2) + s * B * r := by
    linear_combination C * r ^ 2 * hs_sq
  rw [choKimSugawaObj_ofReal, hrew, abs_add_of_mul_nonneg (by nlinarith),
    abs_add_of_mul_nonneg (by nlinarith [sq_nonneg r]), mul_pow, hs_sq, one_mul]
  simp only [abs_mul, hs_abs, one_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg hr0]; ring

private lemma choKimSugawaObj_tri_le (A B C : ℝ) (z : ℂ) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ≤ |A| + |B| * ‖z‖ + |C| * ‖z‖ ^ 2 :=
  (norm_add_le _ _).trans (by
    gcongr
    · exact (norm_add_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])
    · simp [norm_pow, Complex.norm_real, Real.norm_eq_abs])

/-- **Cho–Kim–Sugawa maximum lemma, Case (i) (`0 ≤ A * C`).** -/
theorem choKimSugawaMax_eq_of_mul_nonneg {A B C : ℝ} (hAC : 0 ≤ A * C) :
    choKimSugawaMax A B C = if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
      else 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  split_ifs with hB
  · refine choKimSugawaMax_eq_of_bounds (fun z hz ↦ ?_) ?_
    · have htri := choKimSugawaObj_tri_le A B C z
      have hdiff : 0 ≤ |B| - (1 - |C|) * (1 + ‖z‖) := by
        rcases le_or_gt 0 (1 - |C|) with hc | hc
        · nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz]
        · linarith [mul_nonpos_of_nonpos_of_nonneg hc.le
            (by linarith [norm_nonneg z] : 0 ≤ 1 + ‖z‖), abs_nonneg B]
      rw [choKimSugawaObj_apply]
      nlinarith [mul_nonneg (sub_nonneg.mpr (mem_closedBall_zero_iff.mp hz)) hdiff]
    · obtain ⟨z, hz, hval⟩ := exists_witness_mul_nonneg (B := B) hAC zero_le_one le_rfl
      exact ⟨z, hz, by linarith⟩
  · push Not at hB; have hc : 0 < 1 - |C| := by linarith [abs_nonneg B]
    refine choKimSugawaMax_eq_of_bounds (fun z _ ↦ ?_) ?_
    · have htri := choKimSugawaObj_tri_le A B C z
      have hid : (1 + |A| + B ^ 2 / (4 * (1 - |C|))) -
          (|A| + |B| * ‖z‖ + |C| * ‖z‖ ^ 2 + 1 - ‖z‖ ^ 2) =
          (2 * (1 - |C|) * ‖z‖ - |B|) ^ 2 / (4 * (1 - |C|)) := by
        rw [← sq_abs B]; field_simp [hc.ne']; ring
      rw [choKimSugawaObj_apply]
      linarith [show 0 ≤ (2 * (1 - |C|) * ‖z‖ - |B|) ^ 2 / (4 * (1 - |C|)) by positivity]
    · obtain ⟨z, hz, hval⟩ := exists_witness_mul_nonneg (B := B) hAC
        (div_nonneg (abs_nonneg B) (by linarith)) ((div_le_one (by linarith)).mpr hB.le)
      exact ⟨z, hz, by rw [hval, ← sq_abs B]; field_simp [hc.ne']; ring⟩

/-! ### Case (ii): `A * C < 0`, Algebraic Core -/

private lemma normSq_quad_neg (a b c : ℝ) (z : ℂ) :
    ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 = (a + c * ‖z‖ ^ 2) ^ 2 +
      b ^ 2 * ‖z‖ ^ 2 + 2 * b * (a - c * ‖z‖ ^ 2) * z.re - 4 * a * c * z.re ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]; ring

private lemma four_ac_normSq_quad_neg (a b c : ℝ) (z : ℂ) :
    4 * a * c * ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 =
      (a + c * ‖z‖ ^ 2) ^ 2 * (4 * a * c + b ^ 2) -
        (4 * a * c * z.re - b * (a - c * ‖z‖ ^ 2)) ^ 2 := by rw [normSq_quad_neg]; ring

private lemma M_eq_div (a c : ℝ) (hc : c ≠ 0) :
    4 * a * c * (c⁻¹ ^ 2 - 1) = 4 * a * (1 - c ^ 2) / c := by field_simp

private lemma choKimSugawaObj_le_linear_rSq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ℂ) :
    choKimSugawaObj a b (-c) z ≤ 1 + a * Real.sqrt (1 + b ^ 2 / (4 * a * c)) +
      (c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) - 1) * ‖z‖ ^ 2 := by
  have h4ac : 0 < 4 * a * c := by positivity
  have hmul : 4 * a * c * ((a + c * ‖z‖ ^ 2) ^ 2 * (1 + b ^ 2 / (4 * a * c))) =
      (a + c * ‖z‖ ^ 2) ^ 2 * (4 * a * c + b ^ 2) := by field_simp [h4ac.ne']
  have hsq : 4 * a * c * ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 ≤
      4 * a * c * ((a + c * ‖z‖ ^ 2) * Real.sqrt (1 + b ^ 2 / (4 * a * c))) ^ 2 := by
    rw [four_ac_normSq_quad_neg, mul_pow, Real.sq_sqrt (by positivity), hmul]
    linarith [sq_nonneg (4 * a * c * z.re - b * (a - c * ‖z‖ ^ 2))]
  have hnorm := le_of_sq_le_sq ((mul_le_mul_iff_right₀ h4ac).mp hsq)
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  rw [choKimSugawaObj_apply]; linarith

private lemma linear_rSq_eq_at_root {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (r s : ℝ)
    (hs : s = 1 ∨ s = -1) (hval : 0 ≤ s * (a - c * r ^ 2) + b * r)
    (hroot : b * (s * (a - c * r ^ 2)) = 4 * a * c * r) :
    1 + a * Real.sqrt (1 + b ^ 2 / (4 * a * c)) +
        (c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) - 1) * r ^ 2 =
      1 + s * (a - c * r ^ 2) + b * r - r ^ 2 := by
  have h4ac : 0 < 4 * a * c := by positivity
  have hsq : ((a + c * r ^ 2) * Real.sqrt (1 + b ^ 2 / (4 * a * c))) ^ 2 =
      (s * (a - c * r ^ 2) + b * r) ^ 2 := by
    apply mul_left_cancel₀ h4ac.ne'; rw [← sub_eq_zero, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : 4 * a * c * ((a + c * r ^ 2) ^ 2 * (1 + b ^ 2 / (4 * a * c))) -
        4 * a * c * (s * (a - c * r ^ 2) + b * r) ^ 2 =
        (4 * a * c * r - b * (s * (a - c * r ^ 2))) ^ 2 := by
      field_simp [h4ac.ne']; rcases hs with rfl | rfl <;> ring
    rw [h1, hroot, sub_self, sq, mul_zero]
  have heq := le_antisymm (le_of_sq_le_sq hsq.le hval)
    (le_of_sq_le_sq hsq.symm.le (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
  linarith

private lemma choKimSugawaObj_le_real_branch {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 ≤ b)
    (z : ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) (hsign : 0 ≤ s * (a - c * ‖z‖ ^ 2))
    (hcrit : 4 * a * c * ‖z‖ ≤ b * (s * (a - c * ‖z‖ ^ 2))) :
    choKimSugawaObj a b (-c) z ≤ 1 + s * (a - c * ‖z‖ ^ 2) + b * ‖z‖ - ‖z‖ ^ 2 := by
  have hval : 0 ≤ s * (a - c * ‖z‖ ^ 2) + b * ‖z‖ := by nlinarith [norm_nonneg z]
  have hrx : s * z.re ≤ ‖z‖ := by
    have := abs_le.mp (abs_re_le_norm z); rcases hs with rfl | rfl <;> linarith
  have hdiff_sq : (s * (a - c * ‖z‖ ^ 2) + b * ‖z‖) ^ 2 -
      ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 =
      (‖z‖ - s * z.re) * (2 * b * (s * (a - c * ‖z‖ ^ 2)) - 4 * a * c * (‖z‖ + s * z.re)) := by
    rw [normSq_quad_neg]; rcases hs with rfl | rfl <;> ring
  have h4 := mul_le_mul_of_nonneg_left (show ‖z‖ + s * z.re ≤ 2 * ‖z‖ by linarith)
    (by positivity : 0 ≤ 4 * a * c)
  have hprod : 0 ≤ (‖z‖ - s * z.re) *
      (2 * b * (s * (a - c * ‖z‖ ^ 2)) - 4 * a * c * (‖z‖ + s * z.re)) :=
    mul_nonneg (by linarith) (by linarith)
  have hnorm := le_of_sq_le_sq (by linarith) hval; rw [choKimSugawaObj_apply]; linarith

private lemma c_mul_K_ge_one_iff {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    1 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) ↔ 4 * a * c * (c⁻¹ ^ 2 - 1) ≤ b ^ 2 := by
  have hK : (Real.sqrt (1 + b ^ 2 / (4 * a * c))) ^ 2 = 1 + b ^ 2 / (4 * a * c) :=
    Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) ↔
      1 ≤ c ^ 2 * (1 + b ^ 2 / (4 * a * c)) := ⟨fun h ↦ by
    have hsq : (1 : ℝ) ^ 2 ≤ (c * Real.sqrt (1 + b ^ 2 / (4 * a * c))) ^ 2 := by gcongr
    rw [mul_pow, hK] at hsq; linarith,
    fun h ↦ le_of_sq_le_sq (by rw [mul_pow, hK]; linarith)
      (mul_nonneg hc.le (Real.sqrt_nonneg _))⟩
  have hid : c ^ 2 * (1 + b ^ 2 / (4 * a * c)) - 1 =
      (c / (4 * a)) * (b ^ 2 - 4 * a * c * (c⁻¹ ^ 2 - 1)) := by field_simp [ha.ne', hc.ne']; ring
  have hpos : 0 < c / (4 * a) := by positivity
  rw [h1]; exact ⟨fun h ↦ by linarith [(mul_nonneg_iff_of_pos_left hpos).mp (by linarith :
    0 ≤ (c / (4 * a)) * (b ^ 2 - 4 * a * c * (c⁻¹ ^ 2 - 1)))],
    fun h ↦ by linarith [mul_nonneg hpos.le (sub_nonneg.mpr h)]⟩

private lemma quad_complete_sq_le {u v w t : ℝ} (hu : 0 < u) :
    w + v * t - u * t ^ 2 ≤ w + v ^ 2 / (4 * u) := by
  have hid : (w + v ^ 2 / (4 * u)) - (w + v * t - u * t ^ 2) = (2 * u * t - v) ^ 2 / (4 * u) := by
    field_simp [hu.ne']; ring
  linarith [show 0 ≤ (2 * u * t - v) ^ 2 / (4 * u) by positivity]

private lemma diff_one_add_sub_one_sub {a b c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    (1 + a + b ^ 2 / (4 * (1 + c))) - (1 - a + b ^ 2 / (4 * (1 - c))) =
      c / (2 * (1 - c ^ 2)) * (4 * a * c * (c⁻¹ ^ 2 - 1) - b ^ 2) := by
  have : 1 - c ^ 2 ≠ 0 := by nlinarith
  field_simp [hc.ne', show 1 - c ≠ 0 by linarith, show 1 + c ≠ 0 by linarith, this]; ring

private lemma quad_neg_boundary_le {a b c r : ℝ} (hb : 0 ≤ b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hB : 2 * (1 - c) ≤ b) : 1 - a + b * r - (1 - c) * r ^ 2 ≤ -a + b + c := by
  have hfac : (-a + b + c) - (1 - a + b * r - (1 - c) * r ^ 2) =
      (1 - r) * (b - (1 - c) * (1 + r)) := by ring
  have hdiff : 0 ≤ b - (1 - c) * (1 + r) := by
    rcases le_or_gt 0 (1 - c) with h1c | h1c
    · nlinarith
    · linarith [mul_nonpos_of_nonpos_of_nonneg h1c.le (by linarith : 0 ≤ 1 + r)]
  linarith [mul_nonneg (sub_nonneg.mpr hr1) hdiff]

private lemma exists_neg_root_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : 4 * a * c ≤ b * (c - a)) (hcK : 1 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)))
    {z : ℂ} (hcrit : b * |a - c * ‖z‖ ^ 2| < 4 * a * c * ‖z‖) : ∃ r₂ ∈ Set.Icc (0 : ℝ) 1,
      choKimSugawaObj a b (-c) z ≤ 1 - a + b * r₂ - (1 - c) * r₂ ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ b * (c * t ^ 2 - a) - 4 * a * c * t
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc zero_le_one
    (by fun_prop : ContinuousOn h (Set.Icc 0 1))
    (show (0 : ℝ) ∈ Set.Icc (h 0) (h 1) from ⟨by dsimp [h]; nlinarith, by dsimp [h]; linarith⟩)
  have hr₂_zero : b * (c * r₂ ^ 2 - a) = 4 * a * c * r₂ := by dsimp [h] at hr₂_eq; linarith
  have hcrit_r : h ‖z‖ ≤ 0 := by
    have := abs_sub_comm a (c * ‖z‖ ^ 2) ▸ le_abs_self (c * ‖z‖ ^ 2 - a); dsimp [h]; nlinarith
  have h1 : r₂ * (b * c * r₂ - 4 * a * c) = a * b := by linarith
  have h2 : 0 < b * c * r₂ - 4 * a * c :=
    pos_of_mul_pos_right (by linarith [mul_pos ha hb]) hr₂_mem.1
  have hdenom_pos : 0 < b * c * (‖z‖ + r₂) - 4 * a * c := by
    nlinarith [mul_nonneg (mul_nonneg hb.le hc.le) (norm_nonneg z)]
  have hr_le : ‖z‖ ≤ r₂ := by
    by_contra hlt
    have hid : (‖z‖ - r₂) * (b * c * (‖z‖ + r₂) - 4 * a * c) = h ‖z‖ - h r₂ := by dsimp [h]; ring
    nlinarith [not_le.mp hlt]
  have hobj_le := choKimSugawaObj_le_linear_rSq (b := b) ha hc z
  have hlin := mul_le_mul_of_nonneg_left
    (show ‖z‖ ^ 2 ≤ r₂ ^ 2 by nlinarith [hr₂_mem.1, norm_nonneg z])
    (show 0 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) - 1 by linarith)
  have hca₂ : 0 ≤ c * r₂ ^ 2 - a :=
    nonneg_of_mul_nonneg_right (by rw [hr₂_zero]; exact mul_nonneg (by positivity) hr₂_mem.1) hb
  have hroot₂ := linear_rSq_eq_at_root (b := b) ha hc r₂ (-1) (Or.inr rfl)
    (by nlinarith [mul_nonneg hb.le hr₂_mem.1]) (by linarith)
  exact ⟨r₂, hr₂_mem, by linarith⟩

private lemma exists_pos_root_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcK : c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) ≤ 1)
    {z : ℂ} (hcrit : b * |a - c * ‖z‖ ^ 2| < 4 * a * c * ‖z‖) :
    choKimSugawaObj a b (-c) z ≤ 1 + a + b ^ 2 / (4 * (1 + c)) := by
  let h : ℝ → ℝ := fun t ↦ 4 * a * c * t - b * (a - c * t ^ 2)
  have hh1 : 0 ≤ h (Real.sqrt (a / c)) := by
    dsimp [h]; rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hc.ne', sub_self, mul_zero,
      sub_zero]; positivity
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc (Real.sqrt_nonneg _)
    (by fun_prop : ContinuousOn h (Set.Icc 0 (Real.sqrt (a / c))))
    (show (0 : ℝ) ∈ Set.Icc (h 0) (h (Real.sqrt (a / c))) from ⟨by dsimp [h]; nlinarith, hh1⟩)
  have hr₁_zero : b * (a - c * r₁ ^ 2) = 4 * a * c * r₁ := by dsimp [h] at hr₁_eq; linarith
  have hcrit_r : 0 ≤ h ‖z‖ := by dsimp [h]; nlinarith [le_abs_self (a - c * ‖z‖ ^ 2)]
  have hdenom_pos : 0 < b * c * (‖z‖ + r₁) + 4 * a * c := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ b * c) (add_nonneg (norm_nonneg z) hr₁_mem.1)]
  have hr₁_le : r₁ ≤ ‖z‖ := by
    by_contra hlt
    have hid : (‖z‖ - r₁) * (b * c * (‖z‖ + r₁) + 4 * a * c) = h ‖z‖ - h r₁ := by dsimp [h]; ring
    nlinarith [not_le.mp hlt]
  have hobj_le := choKimSugawaObj_le_linear_rSq (b := b) ha hc z
  have hlin : (c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) - 1) * ‖z‖ ^ 2 ≤
      (c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) - 1) * r₁ ^ 2 := by
    have hr_sq : r₁ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [hr₁_mem.1, norm_nonneg z]
    nlinarith [show c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) - 1 ≤ 0 by linarith]
  have hac₁ : 0 ≤ a - c * r₁ ^ 2 :=
    nonneg_of_mul_nonneg_right (by rw [hr₁_zero]; exact mul_nonneg (by positivity) hr₁_mem.1) hb
  have hroot₁ := linear_rSq_eq_at_root (b := b) ha hc r₁ 1 (Or.inl rfl)
    (by nlinarith [mul_nonneg hb.le hr₁_mem.1]) (by linarith)
  have hq := quad_complete_sq_le (w := 1 + a) (v := b) (t := r₁) (u := 1 + c) (by linarith)
  linarith

private lemma ub_of_neg_root_region {a b c M : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : 4 * a * c ≤ b * (c - a)) (hcK : 1 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)))
    (hpos_ub : ∀ r ∈ Set.Icc (0 : ℝ) 1, 1 + a + b * r - (1 + c) * r ^ 2 ≤ M)
    (hneg_ub : ∀ r ∈ Set.Icc (0 : ℝ) 1, 1 - a + b * r - (1 - c) * r ^ 2 ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : choKimSugawaObj a b (-c) z ≤ M := by
  have hr1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  by_cases hcrit : 4 * a * c * ‖z‖ ≤ b * |a - c * ‖z‖ ^ 2|
  · rcases le_or_gt 0 (a - c * ‖z‖ ^ 2) with hac | hac
    · have hle := choKimSugawaObj_le_real_branch ha hc hb.le z 1 (Or.inl rfl) (by linarith)
        (by simpa [abs_of_nonneg hac] using hcrit)
      linarith [hpos_ub ‖z‖ ⟨norm_nonneg z, hr1⟩]
    · have hle := choKimSugawaObj_le_real_branch ha hc hb.le z (-1) (Or.inr rfl)
        (by linarith) (by simpa [abs_of_neg hac, neg_sub] using hcrit)
      linarith [hneg_ub ‖z‖ ⟨norm_nonneg z, hr1⟩]
  · obtain ⟨r₂, hr₂_mem, hr₂_le⟩ := exists_neg_root_le ha hb hc hbc hcK (not_le.mp hcrit)
    exact hr₂_le.trans (hneg_ub r₂ hr₂_mem)

private lemma lt_one_of_M_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hpos : 0 < 4 * a * c * (c⁻¹ ^ 2 - 1)) : c < 1 := by
  have hinv : 1 < c⁻¹ ^ 2 := by
    linarith [(mul_pos_iff_of_pos_left (by positivity : 0 < 4 * a * c)).mp hpos]
  have h1 : 1 * c ^ 2 < c⁻¹ ^ 2 * c ^ 2 := mul_lt_mul_of_pos_right hinv (by positivity)
  have hc2 : c⁻¹ ^ 2 * c ^ 2 = 1 := by field_simp [hc.ne']
  nlinarith

private lemma lt_one_and_R1_of_sq_lt_M {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hltM : b ^ 2 < 4 * a * c * (c⁻¹ ^ 2 - 1))
    (hnot2 : ¬ (b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * c * (c⁻¹ ^ 2 - 1)))) :
    c < 1 ∧ 4 * a * c < (a - c) * b := by
  have hle1 : 4 * (1 + c) ^ 2 ≤ b ^ 2 := by
    by_contra hlt1; exact hnot2 (lt_min (not_le.mp hlt1) hltM)
  have hc1 := lt_one_of_M_pos ha hc (lt_of_le_of_lt (sq_nonneg b) hltM)
  rw [M_eq_div a c hc.ne'] at hltM
  have h41 : c * b ^ 2 < 4 * a * (1 - c ^ 2) := by linarith [(lt_div_iff₀ hc).mp hltM]
  have h1 : 4 * c * (1 + c) ^ 2 < 4 * a * (1 - c) * (1 + c) := by nlinarith
  have h2 : c * (1 + c) < a * (1 - c) := by nlinarith
  exact ⟨hc1, by nlinarith⟩

/-! ### Case (ii): Five Subcase Proofs for Canonical Positive Parameters -/

private lemma branch1_ub_and_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hM : 4 * a * c * (c⁻¹ ^ 2 - 1) ≤ b ^ 2) (hB : b < 2 * (1 - c)) :
    choKimSugawaMax a b (-c) = 1 - a + b ^ 2 / (4 * (1 - c)) := by
  have hc1 : c < 1 := by linarith
  have hc_sub : 0 < 1 - c := by linarith
  have hcK : 1 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) := (c_mul_K_ge_one_iff ha hc).mpr hM
  have h2c : 0 < 2 - c := by linarith
  have h_low : 4 * a * (1 - c) ^ 2 / (2 - c) < b ^ 2 := by
    have hid : 4 * a * c * (c⁻¹ ^ 2 - 1) - 4 * a * (1 - c) ^ 2 / (2 - c) =
        8 * a * (1 - c) / (c * (2 - c)) := by field_simp [hc.ne', h2c.ne']; ring
    linarith [show 0 < 8 * a * (1 - c) / (c * (2 - c)) by positivity]
  have hb_pos : 0 < b := by
    nlinarith [sq_nonneg b, show 0 < 4 * a * (1 - c) ^ 2 / (2 - c) by positivity]
  have hbc_strict : 4 * a * c < b * (c - a) := by
    rw [M_eq_div a c hc.ne'] at hM
    have h41 : 4 * a * (1 - c ^ 2) ≤ c * b ^ 2 := by linarith [(div_le_iff₀ hc).mp hM]
    have h4b : 0 < 4 - (b + 2 * c) ^ 2 := by nlinarith
    have hid : 4 * (1 - c ^ 2) * (b * (c - a) - 4 * a * c) =
        b * c * (4 - (b + 2 * c) ^ 2) + (b + 4 * c) * (c * b ^ 2 - 4 * a * (1 - c ^ 2)) := by
      ring
    nlinarith [show 0 < b * c * (4 - (b + 2 * c) ^ 2) by positivity,
      show 0 ≤ (b + 4 * c) * (c * b ^ 2 - 4 * a * (1 - c ^ 2)) by nlinarith]
  refine choKimSugawaMax_eq_of_bounds (fun z hz ↦ ub_of_neg_root_region ha hb_pos hc
      hbc_strict.le hcK (fun r _ ↦ ?_) (fun _ _ ↦ quad_complete_sq_le hc_sub) hz) ?_
  · have hq := quad_complete_sq_le (w := 1 + a) (v := b) (t := r) (u := 1 + c) (by linarith)
    have hcmp : 1 + a + b ^ 2 / (4 * (1 + c)) ≤ 1 - a + b ^ 2 / (4 * (1 - c)) := by
      rw [← sub_nonneg, ← neg_sub, neg_nonneg, diff_one_add_sub_one_sub hc hc1]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc.le (by nlinarith)) (by linarith)
    linarith
  · let r₂ : ℝ := b / (2 * (1 - c))
    refine ⟨((-r₂ : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hb (by linarith))]
      exact (div_le_one (by linarith)).mpr hB.le), ?_⟩
    have hneg : a - b * r₂ - c * r₂ ^ 2 < 0 := by
      have hid : a - b * r₂ - c * r₂ ^ 2 = a - b ^ 2 * (2 - c) / (4 * (1 - c) ^ 2) := by
        dsimp [r₂]; field_simp [hc_sub.ne']; ring
      rw [hid, sub_lt_zero, lt_div_iff₀ (by positivity)]; linarith [(div_lt_iff₀ h2c).mp h_low]
    rw [choKimSugawaObj_ofReal,
      show a + b * (-r₂) + (-c) * (-r₂) ^ 2 = a - b * r₂ - c * r₂ ^ 2 by ring, abs_of_neg hneg]
    dsimp [r₂]; field_simp [hc_sub.ne']; ring

private lemma branch2_ub_and_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hB2 : b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * c * (c⁻¹ ^ 2 - 1))) :
    choKimSugawaMax a b (-c) = 1 + a + b ^ 2 / (4 * (1 + c)) := by
  have hb_lt : b < 2 * (1 + c) := by nlinarith [lt_of_lt_of_le hB2 (min_le_left _ _)]
  have hltM : b ^ 2 < 4 * a * c * (c⁻¹ ^ 2 - 1) := lt_of_lt_of_le hB2 (min_le_right _ _)
  have hc1 := lt_one_of_M_pos ha hc (lt_of_le_of_lt (sq_nonneg b) hltM)
  have hcK : c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) < 1 := by
    by_contra hge; exact absurd ((c_mul_K_ge_one_iff ha hc).mp (not_lt.mp hge)) hltM.not_ge
  refine choKimSugawaMax_eq_of_bounds (fun z _ ↦ ?_) ?_
  · by_cases hcrit : 4 * a * c * ‖z‖ ≤ b * |a - c * ‖z‖ ^ 2|
    · rcases le_or_gt 0 (a - c * ‖z‖ ^ 2) with hac | hac
      · have hle := choKimSugawaObj_le_real_branch ha hc hb z 1 (Or.inl rfl) (by linarith)
          (by simpa [abs_of_nonneg hac] using hcrit)
        linarith [quad_complete_sq_le (w := 1 + a) (v := b) (t := ‖z‖) (u := 1 + c) (by linarith)]
      · have hle := choKimSugawaObj_le_real_branch ha hc hb z (-1) (Or.inr rfl) (by linarith)
          (by simpa [abs_of_neg hac, neg_sub] using hcrit)
        have hq := quad_complete_sq_le (w := 1 - a) (v := b) (t := ‖z‖) (u := 1 - c)
          (sub_pos.mpr hc1)
        have hcmp : 1 - a + b ^ 2 / (4 * (1 - c)) ≤ 1 + a + b ^ 2 / (4 * (1 + c)) := by
          rw [← sub_nonneg, diff_one_add_sub_one_sub hc hc1]
          exact mul_nonneg (div_nonneg hc.le (by nlinarith)) (by linarith)
        linarith
    · by_cases hb0 : b = 0
      · have hle := choKimSugawaObj_le_linear_rSq (b := b) ha hc z
        rw [hb0] at hle ⊢
        simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, Real.sqrt_one,
          mul_one] at hle ⊢
        nlinarith [sq_nonneg ‖z‖]
      · exact exists_pos_root_le ha (lt_of_le_of_ne hb (Ne.symm hb0)) hc hcK.le (not_le.mp hcrit)
  · let r₁ : ℝ := b / (2 * (1 + c))
    refine ⟨(r₁ : ℂ), mem_closedBall_zero_iff.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb (by linarith))]
      exact (div_le_one (by linarith)).mpr hb_lt.le), ?_⟩
    have hpos : 0 ≤ a + b * r₁ - c * r₁ ^ 2 := by
      have hid : a + b * r₁ - c * r₁ ^ 2 =
          (4 * a * (1 + c) ^ 2 + (2 + c) * b ^ 2) / (4 * (1 + c) ^ 2) := by
        dsimp [r₁]; field_simp [show 1 + c ≠ 0 by linarith]; ring
      rw [hid]; positivity
    rw [choKimSugawaObj_ofReal,
      show a + b * r₁ + (-c) * r₁ ^ 2 = a + b * r₁ - c * r₁ ^ 2 by ring, abs_of_nonneg hpos]
    dsimp [r₁]; field_simp [show 1 + c ≠ 0 by linarith]; ring

private lemma branchR1_ub_and_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hnot2 : ¬ (b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * c * (c⁻¹ ^ 2 - 1))))
    (hR1 : c * (b + 4 * a) ≤ a * b) : choKimSugawaMax a b (-c) = a + b - c := by
  have h4ac_le : 4 * a * c ≤ (a - c) * b := by linarith
  have hca : c < a := by
    by_contra hle; have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hle)) hb
    nlinarith [show 0 < 4 * a * c by positivity]
  have hb_ge : 2 * (1 + c) ≤ b := by
    by_cases hlt : b ^ 2 < 4 * a * c * (c⁻¹ ^ 2 - 1)
    · have hle : 4 * (1 + c) ^ 2 ≤ b ^ 2 := by
        by_contra hlt1; exact hnot2 (lt_min (not_le.mp hlt1) hlt)
      nlinarith
    · have hb_gt : 4 * c < b := by nlinarith [mul_nonneg hc.le hb]
      rcases le_or_gt 1 c with hc1 | hc1
      · linarith
      · have hM := not_lt.mp hlt; rw [M_eq_div a c hc.ne'] at hM
        have h41 : 4 * a * (1 - c ^ 2) ≤ c * b ^ 2 := by linarith [(div_le_iff₀ hc).mp hM]
        have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
        have hmul1 : 4 * c * b * (1 - c ^ 2) ≤ 4 * a * (b - 4 * c) * (1 - c ^ 2) := by
          nlinarith [show c * b ≤ a * (b - 4 * c) by linarith]
        have hmul2 : 4 * a * (1 - c ^ 2) * (b - 4 * c) ≤ c * b ^ 2 * (b - 4 * c) :=
          mul_le_mul_of_nonneg_right h41 (by linarith)
        have : 4 * (1 - c ^ 2) ≤ b * (b - 4 * c) :=
          (mul_le_mul_iff_right₀ (mul_pos hc (by linarith : 0 < b))).mp (by linarith)
        nlinarith
  refine choKimSugawaMax_eq_of_bounds (fun z hz ↦ ?_) ?_
  · have hr1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hcrit : 4 * a * c * ‖z‖ ≤ b * (a - c * ‖z‖ ^ 2) := by
      have hid : b * (a - c * ‖z‖ ^ 2) - 4 * a * c * ‖z‖ =
          (1 - ‖z‖) * (b * a) + ‖z‖ * (b * (a - c) - 4 * a * c) + b * c * ‖z‖ * (1 - ‖z‖) := by
        ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (mul_nonneg hb ha.le),
        mul_nonneg (norm_nonneg z) (by linarith : 0 ≤ b * (a - c) - 4 * a * c),
        mul_nonneg (mul_nonneg (mul_nonneg hb hc.le) (norm_nonneg z)) (sub_nonneg.mpr hr1)]
    have hle := choKimSugawaObj_le_real_branch ha hc hb z 1 (Or.inl rfl)
      (by nlinarith [show ‖z‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg z]]) (by linarith)
    have hfac : (a + b - c) - (1 + a + b * ‖z‖ - (1 + c) * ‖z‖ ^ 2) =
        (1 - ‖z‖) * (b - (1 + c) * (1 + ‖z‖)) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hr1)
      (by nlinarith [norm_nonneg z] : 0 ≤ b - (1 + c) * (1 + ‖z‖))]
  · refine ⟨((1 : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by norm_num), ?_⟩
    rw [choKimSugawaObj_ofReal,
      show a + b * 1 + (-c) * 1 ^ 2 = a + b - c by ring, abs_of_nonneg (by linarith)]; ring

private lemma branchR2_ub_and_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hnot1 : ¬ (4 * a * c * (c⁻¹ ^ 2 - 1) ≤ b ^ 2 ∧ b < 2 * (1 - c)))
    (hnot2 : ¬ (b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * c * (c⁻¹ ^ 2 - 1))))
    (hR2 : a * b ≤ c * (b - 4 * a)) : choKimSugawaMax a b (-c) = -a + b + c := by
  have h4ac_le : 4 * a * c ≤ (c - a) * b := by linarith
  have hac_lt : a < c := by
    by_contra hle; have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hle)) hb
    nlinarith [show 0 < 4 * a * c by positivity]
  have hb_pos : 0 < b := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hb, mul_zero] at h4ac_le
    nlinarith [show 0 < 4 * a * c by positivity]
  have hM : 4 * a * c * (c⁻¹ ^ 2 - 1) ≤ b ^ 2 := by
    by_contra hltM
    nlinarith [lt_trans (by positivity : 0 < 4 * a * c)
      (lt_one_and_R1_of_sq_lt_M ha hb hc (not_le.mp hltM) hnot2).2]
  have hcK : 1 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) := (c_mul_K_ge_one_iff ha hc).mpr hM
  have hB_ge : 2 * (1 - c) ≤ b := by by_contra hlt; exact hnot1 ⟨hM, not_le.mp hlt⟩
  refine choKimSugawaMax_eq_of_bounds (fun z hz ↦ ub_of_neg_root_region ha hb_pos hc (by linarith)
      hcK (fun r hr ↦ ?_) (fun r hr ↦ quad_neg_boundary_le hb hr.1 hr.2 hB_ge) hz) ?_
  · rcases le_or_gt (2 * (1 + c)) b with hbig | hsmall
    · have hfac : (a + b - c) - (1 + a + b * r - (1 + c) * r ^ 2) =
          (1 - r) * (b - (1 + c) * (1 + r)) := by ring
      have hsub : 0 ≤ b - (1 + c) * (1 + r) := by
        linarith [mul_nonneg (by linarith : 0 ≤ 1 + c) (sub_nonneg.mpr hr.2)]
      linarith [mul_nonneg (sub_nonneg.mpr hr.2) hsub]
    · have hq := quad_complete_sq_le (w := 1 + a) (v := b) (t := r) (u := 1 + c) (by linarith)
      have hdiff : (b + 4 * c) * (4 * (1 + c) *
          ((-a + b + c) - (1 + a + b ^ 2 / (4 * (1 + c))))) =
          8 * (1 + c) * ((b + 4 * c) * (c - a) - 4 * c ^ 2) +
            (b - 2 * (1 - c)) * ((2 * (1 + c) - b) * b + 8 * c * (1 + c)) := by
        field_simp [show 1 + c ≠ 0 by linarith]; ring
      have hrhs : 0 ≤ (b + 4 * c) * (4 * (1 + c) *
          ((-a + b + c) - (1 + a + b ^ 2 / (4 * (1 + c))))) := by
        rw [hdiff]
        refine add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by linarith) ?_)
        exact add_nonneg (mul_nonneg (by linarith) hb) (by positivity)
      have hnn : 0 ≤ (-a + b + c) - (1 + a + b ^ 2 / (4 * (1 + c))) :=
        (mul_nonneg_iff_of_pos_left
          (show 0 < (b + 4 * c) * (4 * (1 + c)) by positivity)).mp (by linarith)
      linarith
  · refine ⟨((-1 : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by norm_num), ?_⟩
    rw [choKimSugawaObj_ofReal,
      show a + b * (-1) + (-c) * (-1) ^ 2 = a - b - c by ring, abs_of_neg (by linarith)]; ring

private lemma branchR3_ub_and_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hnot2 : ¬ (b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * c * (c⁻¹ ^ 2 - 1))))
    (hnotR1 : ¬ (c * (b + 4 * a) ≤ a * b)) (hnotR2 : ¬ (a * b ≤ c * (b - 4 * a))) :
    choKimSugawaMax a b (-c) = (c + a) * Real.sqrt (1 + b ^ 2 / (4 * a * c)) := by
  have hM : 4 * a * c * (c⁻¹ ^ 2 - 1) ≤ b ^ 2 := by
    by_contra hltM
    exact hnotR1 (by linarith [(lt_one_and_R1_of_sq_lt_M ha hb hc (not_le.mp hltM) hnot2).2])
  have hcK : 1 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) := (c_mul_K_ge_one_iff ha hc).mpr hM
  refine choKimSugawaMax_eq_of_bounds (fun z hz ↦ ?_) ?_
  · have hr1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz]
    have hle := choKimSugawaObj_le_linear_rSq (b := b) ha hc z
    linarith [mul_le_mul_of_nonneg_left hr1
      (by linarith : 0 ≤ c * Real.sqrt (1 + b ^ 2 / (4 * a * c)) - 1)]
  · have h4ac : 0 < 4 * a * c := by positivity
    have hcrit : b * |a - c| ≤ 4 * a * c := by
      rcases le_or_gt 0 (a - c) with h | h <;>
        [rw [abs_of_nonneg h]; rw [abs_of_neg h, neg_sub]] <;> linarith
    let x : ℝ := b * (a - c) / (4 * a * c)
    have hx_abs : |x| ≤ 1 := by
      rw [abs_div, abs_of_pos h4ac, abs_mul, abs_of_nonneg hb]; exact (div_le_one h4ac).mpr hcrit
    have hx_sq : x ^ 2 ≤ 1 := by rw [← sq_abs x]; nlinarith [hx_abs, abs_nonneg x]
    let z : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩
    have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]
      rw [Real.mul_self_sqrt (sub_nonneg.mpr hx_sq)]; ring
    refine ⟨z, mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg z, hz_norm_sq]), ?_⟩
    have hzero : 4 * a * c * z.re - b * (a - c * ‖z‖ ^ 2) = 0 := by
      change 4 * a * c * x - b * (a - c * ‖z‖ ^ 2) = 0
      rw [hz_norm_sq, mul_one]; dsimp [x]; field_simp [h4ac.ne']; ring
    have hsq : ‖(a : ℂ) + (b : ℂ) * z + ((-c : ℝ) : ℂ) * z ^ 2‖ ^ 2 =
        ((a + c) * Real.sqrt (1 + b ^ 2 / (4 * a * c))) ^ 2 := by
      apply mul_left_cancel₀ h4ac.ne'
      rw [four_ac_normSq_quad_neg, hzero, hz_norm_sq, mul_one, mul_pow,
        Real.sq_sqrt (by positivity)]
      field_simp [h4ac.ne']; ring
    have hnorm := le_antisymm
      (le_of_sq_le_sq hsq.le (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
    rw [choKimSugawaObj_apply, hnorm, hz_norm_sq]; ring

/-! ### Case (ii): Main Theorem and Pointwise Corollaries -/

private lemma choKimSugawaMax_eq_of_canon {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    choKimSugawaMax a b (-c) =
      if 4 * a * c * (c⁻¹ ^ 2 - 1) ≤ b ^ 2 ∧ b < 2 * (1 - c) then
        1 - a + b ^ 2 / (4 * (1 - c))
      else if b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * c * (c⁻¹ ^ 2 - 1)) then
        1 + a + b ^ 2 / (4 * (1 + c))
      else choKimSugawaR a b (-c) := by
  by_cases h1 : 4 * a * c * (c⁻¹ ^ 2 - 1) ≤ b ^ 2 ∧ b < 2 * (1 - c)
  · simp only [h1, and_self, ↓reduceIte]; exact branch1_ub_and_eq ha hb hc h1.1 h1.2
  · simp only [h1, ↓reduceIte]
    by_cases h2 : b ^ 2 < min (4 * (1 + c) ^ 2) (4 * a * c * (c⁻¹ ^ 2 - 1))
    · simp only [h2, ↓reduceIte]; exact branch2_ub_and_eq ha hb hc h2
    · simp only [h2, ↓reduceIte, choKimSugawaR_apply, abs_of_pos ha, abs_of_nonneg hb,
        abs_neg, abs_of_pos hc, abs_of_nonneg (mul_nonneg ha.le hb)]
      split_ifs with hR1 hR2
      · exact branchR1_ub_and_eq ha hb hc h2 hR1
      · exact branchR2_ub_and_eq ha hb hc h1 h2 hR2
      · rw [show 1 - b ^ 2 / (4 * a * -c) = 1 + b ^ 2 / (4 * a * c) by ring]
        exact branchR3_ub_and_eq ha hb hc h2 hR1 hR2

/-- **Cho–Kim–Sugawa maximum lemma, Case (ii) (`A * C < 0`).** -/
theorem choKimSugawaMax_eq_of_mul_neg {A B C : ℝ} (hAC : A * C < 0) :
    choKimSugawaMax A B C =
      if -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
        1 - |A| + B ^ 2 / (4 * (1 - |C|))
      else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)) then
        1 + |A| + B ^ 2 / (4 * (1 + |C|))
      else choKimSugawaR A B C := by
  have hred : ∀ A' B' C' : ℝ, 0 < A' → C' < 0 →
      choKimSugawaMax A' B' C' =
        if -4 * A' * C' * (C'⁻¹ ^ 2 - 1) ≤ B' ^ 2 ∧ |B'| < 2 * (1 - |C'|) then
          1 - |A'| + B' ^ 2 / (4 * (1 - |C'|))
        else if B' ^ 2 < min (4 * (1 + |C'|) ^ 2) (-4 * A' * C' * (C'⁻¹ ^ 2 - 1)) then
          1 + |A'| + B' ^ 2 / (4 * (1 + |C'|))
        else choKimSugawaR A' B' C' := by
    intro A' B' C' hA' hC'
    let c : ℝ := -C'
    have hc : 0 < c := by dsimp [c]; linarith
    have hC'_eq : C' = -c := by dsimp [c]; ring
    rcases le_or_gt 0 B' with hB' | hB'
    · have h := choKimSugawaMax_eq_of_canon hA' hB' hc
      rw [hC'_eq]; simpa [abs_of_pos hA', abs_of_nonneg hB', abs_of_pos hc, abs_neg] using h
    · have h := choKimSugawaMax_eq_of_canon hA' (show 0 ≤ -B' by linarith) hc
      rw [← choKimSugawaMax_neg_mid, hC'_eq]
      simpa [choKimSugawaR_apply, abs_of_pos hA', abs_of_pos hc, abs_neg, abs_of_neg hB']
        using h
  rcases lt_trichotomy A 0 with hA | rfl | hA
  · have h := hred (-A) (-B) (-C) (neg_pos.mpr hA) (neg_lt_zero.mpr (by nlinarith))
    rw [← choKimSugawaMax_neg_all]
    simpa only [choKimSugawaR_apply, abs_neg, neg_sq, show -4 * -A * -C = -4 * A * C by ring,
      show -A * -B = A * B by ring, show 4 * -A * -C = 4 * A * C by ring,
      show (-C)⁻¹ ^ 2 = C⁻¹ ^ 2 by rw [inv_neg, neg_sq]] using h
  · simp at hAC
  · exact hred A B C hA (by nlinarith)

/-- Pointwise bound from Case (i) of the Cho–Kim–Sugawa lemma (`0 ≤ A * C`). -/
theorem choKimSugawaObj_le_of_mul_nonneg {A B C : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hAC : 0 ≤ A * C) :
    choKimSugawaObj A B C z ≤ if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
      else 1 + |A| + B ^ 2 / (4 * (1 - |C|)) :=
  (choKimSugawaObj_le_choKimSugawaMax hz).trans_eq (choKimSugawaMax_eq_of_mul_nonneg hAC)

/-- Pointwise bound from Case (ii) of the Cho–Kim–Sugawa lemma (`A * C < 0`). -/
theorem choKimSugawaObj_le_of_mul_neg {A B C : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hAC : A * C < 0) :
    choKimSugawaObj A B C z ≤
      if -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
        1 - |A| + B ^ 2 / (4 * (1 - |C|))
      else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)) then
        1 + |A| + B ^ 2 / (4 * (1 + |C|))
      else choKimSugawaR A B C :=
  (choKimSugawaObj_le_choKimSugawaMax hz).trans_eq (choKimSugawaMax_eq_of_mul_neg hAC)

/-! ### Subcase Corollaries for Applications -/

/-- Branch 1 of `choKimSugawaR`: `|C| * (|B| + 4 * |A|) ≤ |A * B|`. -/
theorem choKimSugawaR_eq_first {A B C : ℝ} (h : |C| * (|B| + 4 * |A|) ≤ |A * B|) :
    choKimSugawaR A B C = |A| + |B| - |C| := by simp only [choKimSugawaR_apply, h, ↓reduceIte]

/-- Branch 2 of `choKimSugawaR`: `|A * B| ≤ |C| * (|B| - 4 * |A|)` (when `A * C ≠ 0`). -/
theorem choKimSugawaR_eq_second {A B C : ℝ} (hAC : A * C ≠ 0)
    (h : |A * B| ≤ |C| * (|B| - 4 * |A|)) : choKimSugawaR A B C = -|A| + |B| + |C| := by
  have hA : 0 < |A| := abs_pos.mpr (left_ne_zero_of_mul hAC)
  have hC : 0 < |C| := abs_pos.mpr (right_ne_zero_of_mul hAC)
  have hnot : ¬ (|C| * (|B| + 4 * |A|) ≤ |A * B|) := by nlinarith
  simp only [choKimSugawaR_apply, hnot, h, ↓reduceIte]

/-- Branch 3 (`otherwise`) of `choKimSugawaR`. -/
theorem choKimSugawaR_eq_sqrt {A B C : ℝ}
    (h1 : |A * B| < |C| * (|B| + 4 * |A|)) (h2 : |C| * (|B| - 4 * |A|) < |A * B|) :
    choKimSugawaR A B C = (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  simp only [choKimSugawaR_apply, h1.not_ge, h2.not_ge, ↓reduceIte]

/-- Case (i), linear boundary branch (`2 * (1 - |C|) ≤ |B|`). -/
theorem choKimSugawaObj_le_add_of_mul_nonneg {A B C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hAC : 0 ≤ A * C) (hB : 2 * (1 - |C|) ≤ |B|) :
    choKimSugawaObj A B C z ≤ |A| + |B| + |C| := by
  have h := choKimSugawaObj_le_of_mul_nonneg (B := B) (mem_closedBall_zero_iff.mpr hz) hAC
  rwa [ite_eq_left_iff.mpr fun hn ↦ absurd hB hn] at h

/-- Case (i), interior quadratic branch (`|B| < 2 * (1 - |C|)`). -/
theorem choKimSugawaObj_le_sq_of_mul_nonneg {A B C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hAC : 0 ≤ A * C) (hB : |B| < 2 * (1 - |C|)) :
    choKimSugawaObj A B C z ≤ 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  have h := choKimSugawaObj_le_of_mul_nonneg (B := B) (mem_closedBall_zero_iff.mpr hz) hAC
  rwa [ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le_of_gt hB)] at h

/-- Case (ii), first branch (`-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2` and `|B| < 2 * (1 - |C|)`). -/
theorem choKimSugawaObj_le_one_sub_of_mul_neg {A B C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hAC : A * C < 0)
    (h1 : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2) (h2 : |B| < 2 * (1 - |C|)) :
    choKimSugawaObj A B C z ≤ 1 - |A| + B ^ 2 / (4 * (1 - |C|)) := by
  have h := choKimSugawaObj_le_of_mul_neg (B := B) (mem_closedBall_zero_iff.mpr hz) hAC
  rwa [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨h1, h2⟩ hn] at h

/-- Case (ii), second branch (`B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))`). -/
theorem choKimSugawaObj_le_one_add_of_mul_neg {A B C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hAC : A * C < 0)
    (h : B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))) :
    choKimSugawaObj A B C z ≤ 1 + |A| + B ^ 2 / (4 * (1 + |C|)) := by
  have hle := choKimSugawaObj_le_of_mul_neg (B := B) (mem_closedBall_zero_iff.mpr hz) hAC
  rwa [ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦
      absurd (lt_of_lt_of_le h (min_le_right _ _)) (not_lt_of_ge h1),
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn] at hle

/-- Case (ii), `R(A, B, C)` branch. -/
theorem choKimSugawaObj_le_R_of_mul_neg {A B C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hAC : A * C < 0)
    (hB1 : 2 * (1 - |C|) ≤ |B|) (hB2 : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2) :
    choKimSugawaObj A B C z ≤ choKimSugawaR A B C := by
  have hle := choKimSugawaObj_le_of_mul_neg (B := B) (mem_closedBall_zero_iff.mpr hz) hAC
  rwa [ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ absurd hB1 (not_le_of_gt h2),
    ite_eq_right_iff.mpr fun h ↦
      absurd (lt_of_lt_of_le h (min_le_right _ _)) (not_lt_of_ge hB2)] at hle

/-- Case (ii), second sub-branch of `R(A, B, C)`: `-|A| + |B| + |C|`. -/
theorem choKimSugawaObj_le_neg_add_of_mul_neg {A B C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hAC : A * C < 0)
    (hB1 : 2 * (1 - |C|) ≤ |B|) (hB2 : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2)
    (hR : |A * B| ≤ |C| * (|B| - 4 * |A|)) :
    choKimSugawaObj A B C z ≤ -|A| + |B| + |C| :=
  (choKimSugawaObj_le_R_of_mul_neg hz hAC hB1 hB2).trans_eq (choKimSugawaR_eq_second hAC.ne hR)

/-- Case (ii), third sub-branch (`otherwise`) of `R(A, B, C)`. -/
theorem choKimSugawaObj_le_sqrt_of_mul_neg {A B C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hAC : A * C < 0)
    (hB1 : 2 * (1 - |C|) ≤ |B|) (hB2 : -4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2)
    (hR1 : |A * B| < |C| * (|B| + 4 * |A|)) (hR2 : |C| * (|B| - 4 * |A|) < |A * B|) :
    choKimSugawaObj A B C z ≤ (|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) :=
  (choKimSugawaObj_le_R_of_mul_neg hz hAC hB1 hB2).trans_eq (choKimSugawaR_eq_sqrt hR1 hR2)

/-- Case (ii), first sub-branch of `R(A, B, C)`: `|A| + |B| - |C|`. -/
theorem choKimSugawaObj_le_sub_of_mul_neg {A B C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hAC : A * C < 0)
    (hnot1 : ¬ (-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)))
    (hnot2 : ¬ (B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))))
    (hR : |C| * (|B| + 4 * |A|) ≤ |A * B|) :
    choKimSugawaObj A B C z ≤ |A| + |B| - |C| := by
  have hle := choKimSugawaObj_le_of_mul_neg (B := B) (mem_closedBall_zero_iff.mpr hz) hAC
  rwa [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot1,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot2, choKimSugawaR_eq_first hR] at hle

end Papers.arxiv_2307_14365
