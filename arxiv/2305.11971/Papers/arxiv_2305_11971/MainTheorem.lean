module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Manrique-Mirón, "Condition Number of
   Random Tridiagonal Toeplitz Matrix", arXiv:2305.11971, https://arxiv.org/abs/2305.11971.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11971.TridiagonalToeplitz
public import Papers.arxiv_2305_11971.AffineIntervalExtrema
public import Mathlib.Probability.Independence.Basic

import TauCeti.Analysis.Complex.Sqrt

/-!
# Asymptotic Joint Distribution of Extreme Singular Values and Eigenvalue Moduli

Formalizes Sections 2–3 of Paulo Manrique-Mirón, *"Condition Number of Random Tridiagonal
Toeplitz Matrix"* (`arXiv:2305.11971`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2305_11971

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

public section

/-! ### 1. Limit Random Variables `(W, V)` and `(𝒲, 𝒱)` -/

/-- Limit minimum singular value `W` for symmetric tridiagonal Toeplitz parameters `(a, b)`. -/
noncomputable def symmLimitMin (a b : ℝ) : ℝ := affineIntervalMin a (2 * |b|)

/-- Unapplied definitional equality for `symmLimitMin`. -/
theorem symmLimitMin_def : symmLimitMin = fun a b ↦ affineIntervalMin a (2 * |b|) := by
  unfold symmLimitMin; rfl

/-- Evaluation formula for `symmLimitMin`. -/
@[simp] theorem symmLimitMin_apply (a b : ℝ) :
    symmLimitMin a b = affineIntervalMin a (2 * |b|) := by
  unfold symmLimitMin; rfl

/-- Nonnegativity of `symmLimitMin`. -/
theorem symmLimitMin_nonneg (a b : ℝ) : 0 ≤ symmLimitMin a b :=
  affineIntervalMin_nonneg a (2 * |b|)

/-- Limit maximum singular value `V` for symmetric tridiagonal Toeplitz parameters `(a, b)`. -/
def symmLimitMax (a b : ℝ) : ℝ := affineAbsMax a (2 * |b|)

/-- Unapplied definitional equality for `symmLimitMax`. -/
theorem symmLimitMax_def : symmLimitMax = fun a b ↦ affineAbsMax a (2 * |b|) := by
  unfold symmLimitMax; rfl

/-- Evaluation formula for `symmLimitMax`. -/
theorem symmLimitMax_apply (a b : ℝ) : symmLimitMax a b = affineAbsMax a (2 * |b|) := by
  unfold symmLimitMax; rfl

/-- Nonnegativity of `symmLimitMax`. -/
theorem symmLimitMax_nonneg (a b : ℝ) : 0 ≤ symmLimitMax a b := affineAbsMax_nonneg a (2 * |b|)

/-- `symmLimitMin a b ≤ symmLimitMax a b`. -/
theorem symmLimitMin_le_symmLimitMax (a b : ℝ) : symmLimitMin a b ≤ symmLimitMax a b :=
  affineIntervalMin_le_affineAbsMax a (2 * |b|)

/-- Limit minimum eigenvalue modulus `𝒲` for non-symmetric parameters `(a, b, c)`. -/
noncomputable def nonsymmLimitMin (a b c : ℝ) : ℝ :=
  if 0 < b * c then affineIntervalMin a (2 * Real.sqrt (b * c)) else |a|

/-- Unapplied definitional equality for `nonsymmLimitMin`. -/
theorem nonsymmLimitMin_def :
    nonsymmLimitMin =
      fun a b c ↦ if 0 < b * c then affineIntervalMin a (2 * Real.sqrt (b * c)) else |a| := by
  unfold nonsymmLimitMin; rfl

/-- Evaluation formula for `nonsymmLimitMin`. -/
@[simp] theorem nonsymmLimitMin_apply (a b c : ℝ) :
    nonsymmLimitMin a b c =
      if 0 < b * c then affineIntervalMin a (2 * Real.sqrt (b * c)) else |a| := by
  unfold nonsymmLimitMin; rfl

/-- Nonnegativity of `nonsymmLimitMin`. -/
theorem nonsymmLimitMin_nonneg (a b c : ℝ) : 0 ≤ nonsymmLimitMin a b c := by
  rw [nonsymmLimitMin_apply]; split_ifs
  · exact affineIntervalMin_nonneg _ _
  · exact abs_nonneg a

/-- Limit maximum eigenvalue modulus `𝒱` for non-symmetric parameters `(a, b, c)`. -/
noncomputable def nonsymmLimitMax (a b c : ℝ) : ℝ :=
  if 0 < b * c then affineAbsMax a (2 * Real.sqrt (b * c)) else Real.sqrt (a ^ 2 - 4 * (b * c))

/-- Unapplied definitional equality for `nonsymmLimitMax`. -/
theorem nonsymmLimitMax_def :
    nonsymmLimitMax = fun a b c ↦
      if 0 < b * c then affineAbsMax a (2 * Real.sqrt (b * c))
      else Real.sqrt (a ^ 2 - 4 * (b * c)) := by
  unfold nonsymmLimitMax; rfl

/-- Evaluation formula for `nonsymmLimitMax`. -/
theorem nonsymmLimitMax_apply (a b c : ℝ) :
    nonsymmLimitMax a b c =
      if 0 < b * c then affineAbsMax a (2 * Real.sqrt (b * c))
      else Real.sqrt (a ^ 2 - 4 * (b * c)) := by
  unfold nonsymmLimitMax; rfl

/-- Nonnegativity of `nonsymmLimitMax`. -/
theorem nonsymmLimitMax_nonneg (a b c : ℝ) : 0 ≤ nonsymmLimitMax a b c := by
  rw [nonsymmLimitMax_apply]; split_ifs
  · exact affineAbsMax_nonneg _ _
  · exact Real.sqrt_nonneg _

/-- `nonsymmLimitMin a b c ≤ nonsymmLimitMax a b c`. -/
theorem nonsymmLimitMin_le_nonsymmLimitMax (a b c : ℝ) :
    nonsymmLimitMin a b c ≤ nonsymmLimitMax a b c := by
  rw [nonsymmLimitMin_apply, nonsymmLimitMax_apply]; split_ifs with hbc
  · exact affineIntervalMin_le_affineAbsMax _ _
  · push Not at hbc
    calc |a| = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
      _ ≤ Real.sqrt (a ^ 2 - 4 * (b * c)) := Real.sqrt_le_sqrt (by nlinarith)

/-- Complex-modulus endpoint minimum `μ = min {‖a - 2√(bc)‖, ‖a + 2√(bc)‖}` for
non-symmetric parameters `(a, b, c)`. -/
noncomputable def nonsymmEndpointMin (a b c : ℝ) : ℝ :=
  min ‖(a : ℂ) - 2 * Complex.sqrt ((b : ℂ) * c)‖ ‖(a : ℂ) + 2 * Complex.sqrt ((b : ℂ) * c)‖

/-- Unapplied definitional equality for `nonsymmEndpointMin`. -/
theorem nonsymmEndpointMin_def :
    nonsymmEndpointMin = fun (a b c : ℝ) ↦
      min ‖(a : ℂ) - 2 * Complex.sqrt ((b : ℂ) * c)‖
        ‖(a : ℂ) + 2 * Complex.sqrt ((b : ℂ) * c)‖ := by
  unfold nonsymmEndpointMin; rfl

/-- Evaluation formula for `nonsymmEndpointMin`. -/
@[simp] theorem nonsymmEndpointMin_apply (a b c : ℝ) :
    nonsymmEndpointMin a b c =
      min ‖(a : ℂ) - 2 * Complex.sqrt ((b : ℂ) * c)‖
        ‖(a : ℂ) + 2 * Complex.sqrt ((b : ℂ) * c)‖ := by
  unfold nonsymmEndpointMin; rfl

/-- Measurability of `ω ↦ symmLimitMin (X ω) (Y ω)`. -/
theorem measurable_symmLimitMin {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) : Measurable (fun ω ↦ symmLimitMin (X ω) (Y ω)) :=
  measurable_affineIntervalMin hX (measurable_const.mul hY.norm)

/-- Measurability of `ω ↦ symmLimitMax (X ω) (Y ω)`. -/
theorem measurable_symmLimitMax {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) : Measurable (fun ω ↦ symmLimitMax (X ω) (Y ω)) :=
  measurable_affineAbsMax hX (measurable_const.mul hY.norm)

/-- Measurability of `ω ↦ nonsymmLimitMin (X ω) (Y ω) (Z ω)`. -/
theorem measurable_nonsymmLimitMin {Ω : Type*} [MeasurableSpace Ω] {X Y Z : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    Measurable (fun ω ↦ nonsymmLimitMin (X ω) (Y ω) (Z ω)) := by
  have hprod : Measurable (fun ω ↦ Y ω * Z ω) := hY.mul hZ
  exact Measurable.ite (measurableSet_Ioi.preimage hprod)
    (measurable_affineIntervalMin hX (measurable_const.mul hprod.sqrt)) hX.norm

/-- Measurability of `ω ↦ nonsymmLimitMax (X ω) (Y ω) (Z ω)`. -/
theorem measurable_nonsymmLimitMax {Ω : Type*} [MeasurableSpace Ω] {X Y Z : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    Measurable (fun ω ↦ nonsymmLimitMax (X ω) (Y ω) (Z ω)) := by
  have hprod : Measurable (fun ω ↦ Y ω * Z ω) := hY.mul hZ
  exact Measurable.ite (measurableSet_Ioi.preimage hprod)
    (measurable_affineAbsMax hX (measurable_const.mul hprod.sqrt))
    ((hX.pow_const 2).sub (measurable_const.mul hprod)).sqrt

/-! ### 2. Finite-`n` Singular Values and Eigenvalue Moduli -/

/-- Exact Chebyshev-node minimum formula for `minSingularValue (symmTridiagToeplitz n a b)`. -/
theorem minSingularValue_symmTridiagToeplitz_eq_chebyshev {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    minSingularValue (symmTridiagToeplitz n (a : ℂ) (b : ℂ)) =
      affineChebyshevMin n a (2 * |b|) := by
  rw [minSingularValue_symmTridiagToeplitz hn a b, affineChebyshevMin_of_pos hn]
  congr 1; ext j; rw [symmTridiagSingularValue_def, chebyshevNode_apply, mul_assoc]

/-- Exact Chebyshev-node maximum formula for `maxSingularValue (symmTridiagToeplitz n a b)`. -/
theorem maxSingularValue_symmTridiagToeplitz_eq_chebyshev {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    maxSingularValue (symmTridiagToeplitz n (a : ℂ) (b : ℂ)) =
      affineChebyshevMax n a (2 * |b|) := by
  rw [maxSingularValue_symmTridiagToeplitz hn a b, affineChebyshevMax_of_pos hn]
  congr 1; ext j; rw [symmTridiagSingularValue_def, chebyshevNode_apply, mul_assoc]

private lemma complex_sqrt_ofReal_parts (r : ℝ) :
    let w := Complex.sqrt (r : ℂ)
    0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re ^ 2 - w.im ^ 2 = r ∧ 2 * w.re * w.im = 0 := by
  intro w; have hw2 : w ^ 2 = (r : ℂ) := Complex.sq_sqrt (r : ℂ)
  refine ⟨Complex.sqrt_re_nonneg (r : ℂ), Complex.sqrt_im_nonneg (by simp), ?_, ?_⟩
  · simpa [sq, Complex.mul_re] using congr_arg Complex.re hw2
  · have h := congr_arg Complex.im hw2
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at h; linarith

private lemma complex_sqrt_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  obtain ⟨hre, him, h1, h2⟩ := complex_sqrt_ofReal_parts r
  have him0 : (Complex.sqrt (r : ℂ)).im = 0 := by
    by_contra hne
    have hre0 : (Complex.sqrt (r : ℂ)).re = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact (mul_eq_zero.mp h).resolve_left two_ne_zero
      · exact absurd h hne
    nlinarith [lt_of_le_of_ne him (Ne.symm hne)]
  apply Complex.ext
  · rw [← Real.sqrt_sq hre]; congr 1; nlinarith
  · simpa using him0

private lemma complex_sqrt_ofReal_of_neg {r : ℝ} (hr : r < 0) :
    Complex.sqrt (r : ℂ) = ((Real.sqrt (-r) : ℝ) : ℂ) * Complex.I := by
  obtain ⟨hre, him, h1, h2⟩ := complex_sqrt_ofReal_parts r
  have hre0 : (Complex.sqrt (r : ℂ)).re = 0 := by
    by_contra hne
    have him0 : (Complex.sqrt (r : ℂ)).im = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) hne
      · exact h
    nlinarith [lt_of_le_of_ne hre (Ne.symm hne)]
  apply Complex.ext
  · simpa using hre0
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero, ← Real.sqrt_sq him]
    congr 1; nlinarith

private lemma norm_sub_add_two_sqrt_of_pos {a b c : ℝ} (hbc : 0 < b * c) :
    ‖(a : ℂ) - 2 * Complex.sqrt ((b : ℂ) * c)‖ = |a - 2 * Real.sqrt (b * c)| ∧
    ‖(a : ℂ) + 2 * Complex.sqrt ((b : ℂ) * c)‖ = |a + 2 * Real.sqrt (b * c)| := by
  rw [← Complex.ofReal_mul, complex_sqrt_ofReal_of_nonneg hbc.le]
  have h1 : (a : ℂ) - 2 * ((Real.sqrt (b * c) : ℝ) : ℂ) =
      ((a - 2 * Real.sqrt (b * c) : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : (a : ℂ) + 2 * ((Real.sqrt (b * c) : ℝ) : ℂ) =
      ((a + 2 * Real.sqrt (b * c) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨rfl, rfl⟩

private lemma norm_sub_add_two_sqrt_of_nonpos {a b c : ℝ} (hbc : b * c ≤ 0) :
    ‖(a : ℂ) - 2 * Complex.sqrt ((b : ℂ) * c)‖ = Real.sqrt (a ^ 2 - 4 * (b * c)) ∧
    ‖(a : ℂ) + 2 * Complex.sqrt ((b : ℂ) * c)‖ = Real.sqrt (a ^ 2 - 4 * (b * c)) := by
  rw [← Complex.ofReal_mul]; rcases lt_or_eq_of_le hbc with hneg | h0
  · rw [complex_sqrt_ofReal_of_neg hneg]
    have hsq : Real.sqrt (-(b * c)) ^ 2 = -(b * c) := Real.sq_sqrt (by linarith)
    constructor <;> · rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; nlinarith
  · rw [h0, Complex.ofReal_zero, Complex.sqrt_zero, mul_zero, sub_zero, add_zero,
      Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; simp

/-- Piecewise real form of `nonsymmEndpointMin` (`μ = min {‖a - 2√(bc)‖, ‖a + 2√(bc)‖}`). -/
theorem nonsymmEndpointMin_eq (a b c : ℝ) :
    nonsymmEndpointMin a b c =
      if 0 < b * c then affineAbsMin a (2 * Real.sqrt (b * c))
      else Real.sqrt (a ^ 2 - 4 * (b * c)) := by
  rw [nonsymmEndpointMin_apply]; split_ifs with hbc
  · obtain ⟨h1, h2⟩ := norm_sub_add_two_sqrt_of_pos (a := a) hbc; rw [h1, h2, affineAbsMin_apply]
  · obtain ⟨h1, h2⟩ := norm_sub_add_two_sqrt_of_nonpos (a := a) (not_lt.mp hbc)
    rw [h1, h2, min_self]

/-- Complex-modulus formula `M = max {‖a - 2√(bc)‖, ‖a + 2√(bc)‖}` for `nonsymmLimitMax`. -/
theorem nonsymmLimitMax_eq_max_norm_complex (a b c : ℝ) :
    nonsymmLimitMax a b c =
      max ‖(a : ℂ) - 2 * Complex.sqrt ((b : ℂ) * c)‖
        ‖(a : ℂ) + 2 * Complex.sqrt ((b : ℂ) * c)‖ := by
  rw [nonsymmLimitMax_apply]; split_ifs with hbc
  · obtain ⟨h1, h2⟩ := norm_sub_add_two_sqrt_of_pos (a := a) hbc; rw [h1, h2, affineAbsMax_apply]
  · obtain ⟨h1, h2⟩ := norm_sub_add_two_sqrt_of_nonpos (a := a) (not_lt.mp hbc)
    rw [h1, h2, max_self]

private lemma norm_tridiagEigenvalue_of_mul_eq_zero {n : ℕ} {a b c : ℝ} (hbc : b * c = 0)
    (j : Fin n) : ‖tridiagEigenvalue n (a : ℂ) (b : ℂ) (c : ℂ) j‖ = |a| := by
  have hmul : (b : ℂ) * (c : ℂ) = 0 := by rw [← Complex.ofReal_mul, hbc, Complex.ofReal_zero]
  simp [tridiagEigenvalue_def, hmul]

/-- Minimum eigenvalue modulus when `b * c = 0`. -/
theorem minAbsEigenvalue_tridiagToeplitz_of_mul_eq_zero {n : ℕ} (hn : 0 < n)
    {a b c : ℝ} (hbc : b * c = 0) :
    minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) = |a| := by
  rw [minAbsEigenvalue_tridiagToeplitz hn]
  simp_rw [norm_tridiagEigenvalue_of_mul_eq_zero hbc]; exact Finset.inf'_const _ _

/-- Maximum eigenvalue modulus when `b * c = 0`. -/
theorem maxAbsEigenvalue_tridiagToeplitz_of_mul_eq_zero {n : ℕ} (hn : 0 < n)
    {a b c : ℝ} (hbc : b * c = 0) :
    maxAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) = |a| := by
  rw [maxAbsEigenvalue_tridiagToeplitz hn]
  simp_rw [norm_tridiagEigenvalue_of_mul_eq_zero hbc]; exact Finset.sup'_const _ _

private lemma norm_tridiagEigenvalue_of_mul_nonneg {n : ℕ} {a b c : ℝ} (hbc : 0 ≤ b * c)
    (j : Fin n) :
    ‖tridiagEigenvalue n (a : ℂ) (b : ℂ) (c : ℂ) j‖ =
      |a + (2 * Real.sqrt (b * c)) * chebyshevNode n j| := by
  rw [tridiagEigenvalue_def, ← Complex.ofReal_mul, complex_sqrt_ofReal_of_nonneg hbc,
    chebyshevNode_apply]
  have hreal : (a : ℂ) + 2 * ((Real.sqrt (b * c) : ℝ) : ℂ) *
      (Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) : ℂ) =
      ((a + (2 * Real.sqrt (b * c)) *
        Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]

/-- Minimum eigenvalue modulus formula via `affineChebyshevMin` when `0 < b * c`. -/
theorem minAbsEigenvalue_tridiagToeplitz_of_mul_pos {n : ℕ} (hn : 0 < n)
    {a b c : ℝ} (hbc : 0 < b * c) :
    minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) =
      affineChebyshevMin n a (2 * Real.sqrt (b * c)) := by
  rw [minAbsEigenvalue_tridiagToeplitz hn, affineChebyshevMin_of_pos hn]
  congr 1; ext j; exact norm_tridiagEigenvalue_of_mul_nonneg hbc.le j

/-- Maximum eigenvalue modulus formula via `affineChebyshevMax` when `0 < b * c`. -/
theorem maxAbsEigenvalue_tridiagToeplitz_of_mul_pos {n : ℕ} (hn : 0 < n)
    {a b c : ℝ} (hbc : 0 < b * c) :
    maxAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) =
      affineChebyshevMax n a (2 * Real.sqrt (b * c)) := by
  rw [maxAbsEigenvalue_tridiagToeplitz hn, affineChebyshevMax_of_pos hn]
  congr 1; ext j; exact norm_tridiagEigenvalue_of_mul_nonneg hbc.le j

/-- Modulus of the `j`-th eigenvalue when `b * c < 0`. -/
theorem norm_tridiagEigenvalue_of_mul_neg {n : ℕ} {a b c : ℝ} (hbc : b * c < 0) (j : Fin n) :
    ‖tridiagEigenvalue n (a : ℂ) (b : ℂ) (c : ℂ) j‖ =
      Real.sqrt (a ^ 2 - 4 * (b * c) * chebyshevNode n j ^ 2) := by
  rw [tridiagEigenvalue_def, ← Complex.ofReal_mul, complex_sqrt_ofReal_of_neg hbc,
    chebyshevNode_apply, Complex.norm_def]
  congr 1; set θ := Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ); set s := Real.sqrt (-(b * c))
  have hre : ((a : ℂ) + 2 * ((s : ℂ) * Complex.I) * (Real.cos θ : ℂ)).re = a := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_re]; simp
  have him : ((a : ℂ) + 2 * ((s : ℂ) * Complex.I) * (Real.cos θ : ℂ)).im =
      2 * s * Real.cos θ := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_im]
    simp [-Complex.ofReal_cos]
  rw [Complex.normSq_apply, hre, him]
  have hsq : s ^ 2 = -(b * c) := Real.sq_sqrt (by linarith)
  calc a * a + (2 * s * Real.cos θ) * (2 * s * Real.cos θ)
      = a ^ 2 + 4 * s ^ 2 * Real.cos θ ^ 2 := by ring
    _ = a ^ 2 - 4 * (b * c) * Real.cos θ ^ 2 := by rw [hsq]; ring

private lemma abs_le_minAbsEigenvalue_of_mul_neg {n : ℕ} (hn : 0 < n)
    {a b c : ℝ} (hbc : b * c < 0) :
    |a| ≤ minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) := by
  rw [minAbsEigenvalue_tridiagToeplitz hn]; refine Finset.le_inf' _ _ fun j _ ↦ ?_
  rw [norm_tridiagEigenvalue_of_mul_neg hbc j, ← Real.sqrt_sq_eq_abs a]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (chebyshevNode n j)])

private lemma maxAbsEigenvalue_le_sqrt_of_mul_neg {n : ℕ} (hn : 0 < n) {a b c : ℝ}
    (hbc : b * c < 0) :
    maxAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) ≤
      Real.sqrt (a ^ 2 - 4 * (b * c)) := by
  rw [maxAbsEigenvalue_tridiagToeplitz hn]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
  rw [norm_tridiagEigenvalue_of_mul_neg hbc j, chebyshevNode_apply]
  exact Real.sqrt_le_sqrt
    (by nlinarith [Real.cos_sq_le_one (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ))])

/-- Convergence of `minAbsEigenvalue` to `|a|` when `b * c < 0`. -/
theorem tendsto_minAbsEigenvalue_tridiagToeplitz_of_mul_neg {a b c : ℝ} (hbc : b * c < 0) :
    Tendsto
      (fun n ↦ if hn : 0 < n then
        minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) else 0)
      atTop (nhds |a|) := by
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (a ^ 2 - 4 * (b * c) * (Real.pi / (n + 1 : ℝ)) ^ 2)
  have hu_lim : Tendsto u atTop (nhds |a|) := by
    have hrad : Tendsto (fun n : ℕ ↦ a ^ 2 - 4 * (b * c) * (Real.pi / (n + 1 : ℝ)) ^ 2)
        atTop (nhds (a ^ 2)) := by
      simpa using
        tendsto_const_nhds.sub ((tendsto_pi_div_nat_add_one.pow 2).const_mul (4 * (b * c)))
    simpa [u, Real.sqrt_sq_eq_abs] using hrad.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [hn, ↓reduceDIte]; exact abs_le_minAbsEigenvalue_of_mul_neg hn hbc
  · filter_upwards [eventually_gt_atTop 0] with n hn; simp only [hn, ↓reduceDIte]
    obtain ⟨j, hj⟩ := exists_chebyshevNode_dist_le hn (α := 0) ⟨by norm_num, by norm_num⟩
    rw [zero_sub, abs_neg] at hj
    have hcos_sq : chebyshevNode n j ^ 2 ≤ (Real.pi / (n + 1 : ℝ)) ^ 2 := by
      nlinarith [abs_nonneg (chebyshevNode n j), sq_abs (chebyshevNode n j)]
    calc minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ))
        ≤ ‖tridiagEigenvalue n (a : ℂ) (b : ℂ) (c : ℂ) j‖ := by
          rw [minAbsEigenvalue_tridiagToeplitz hn]; exact Finset.inf'_le _ (Finset.mem_univ j)
      _ = Real.sqrt (a ^ 2 - 4 * (b * c) * chebyshevNode n j ^ 2) :=
          norm_tridiagEigenvalue_of_mul_neg hbc j
      _ ≤ u n := Real.sqrt_le_sqrt (by nlinarith)

/-- Convergence of `maxAbsEigenvalue` to `√(a^2 - 4 b c)` when `b * c < 0`. -/
theorem tendsto_maxAbsEigenvalue_tridiagToeplitz_of_mul_neg {a b c : ℝ} (hbc : b * c < 0) :
    Tendsto
      (fun n ↦ if hn : 0 < n then
        maxAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) else 0)
      atTop (nhds (Real.sqrt (a ^ 2 - 4 * (b * c)))) := by
  let l : ℕ → ℝ := fun n ↦ Real.sqrt (a ^ 2 - 4 * (b * c) * (1 - 2 * (Real.pi / (n + 1 : ℝ))))
  have hl_lim : Tendsto l atTop (nhds (Real.sqrt (a ^ 2 - 4 * (b * c)))) := by
    have hinner : Tendsto (fun n : ℕ ↦ 1 - 2 * (Real.pi / (n + 1 : ℝ))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_pi_div_nat_add_one.const_mul 2)
    have hrad : Tendsto (fun n : ℕ ↦ a ^ 2 - 4 * (b * c) * (1 - 2 * (Real.pi / (n + 1 : ℝ))))
        atTop (nhds (a ^ 2 - 4 * (b * c))) := by
      simpa using tendsto_const_nhds.sub (hinner.const_mul (4 * (b * c)))
    exact hrad.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn; simp only [hn, ↓reduceDIte]
    obtain ⟨j, hj⟩ := exists_chebyshevNode_dist_le hn (α := 1) ⟨by norm_num, le_rfl⟩
    have hle1 : chebyshevNode n j ≤ 1 := by rw [chebyshevNode_apply]; exact Real.cos_le_one _
    have hge_m1 : -1 ≤ chebyshevNode n j := by rw [chebyshevNode_apply]; exact Real.neg_one_le_cos _
    have hdiff : 1 - chebyshevNode n j ≤ Real.pi / (n + 1 : ℝ) := by
      rwa [abs_of_nonneg (by linarith)] at hj
    have hsq_ge : 1 - 2 * (Real.pi / (n + 1 : ℝ)) ≤ chebyshevNode n j ^ 2 := by
      have hfac : 1 - chebyshevNode n j ^ 2 =
          (1 - chebyshevNode n j) * (1 + chebyshevNode n j) := by ring
      nlinarith
    calc l n ≤ Real.sqrt (a ^ 2 - 4 * (b * c) * chebyshevNode n j ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = ‖tridiagEigenvalue n (a : ℂ) (b : ℂ) (c : ℂ) j‖ :=
          (norm_tridiagEigenvalue_of_mul_neg hbc j).symm
      _ ≤ maxAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) := by
          rw [maxAbsEigenvalue_tridiagToeplitz hn]
          exact Finset.le_sup' (fun k : Fin n ↦ ‖tridiagEigenvalue n (a : ℂ) (b : ℂ) (c : ℂ) k‖)
            (Finset.mem_univ j)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [hn, ↓reduceDIte]; exact maxAbsEigenvalue_le_sqrt_of_mul_neg hn hbc

/-! ### 3. Main Joint Distribution Theorem (`thm:Jue04May1451`) and Marginals -/

private lemma affineRootInUnit_two_abs_iff (a b : ℝ) :
    affineRootInUnit a (2 * |b|) ↔ b ≠ 0 ∧ -a / |b| ∈ Set.Icc (-2 : ℝ) 2 := by
  rw [affineRootInUnit_iff]; refine and_congr (by simp [abs_eq_zero]) ?_
  have hdiv : -a / (2 * |b|) = (-a / |b|) / 2 := by ring
  rw [hdiv, Set.mem_Icc, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Theorem `thm:Jue04May1451`, Part 1**: Asymptotic joint distribution of the extreme
singular values `(σ_min, σ_max)` of a random symmetric tridiagonal Toeplitz matrix under the
boundary non-atom condition `P {ω | symmLimitMin (X ω) (Y ω) = x} = 0`. -/
theorem tendsto_jointCDF_symmTridiagToeplitz {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {x y : ℝ} (hno_atom : P {ω | symmLimitMin (X ω) (Y ω) = x} = 0) :
    Tendsto
      (fun n ↦ P.real {ω |
        minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ x ∧
        maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ y})
      atTop
      (nhds (P.real {ω | symmLimitMax (X ω) (Y ω) ≤ y} -
        P.real {ω | x < 0 ∧ 0 ≤ symmLimitMax (X ω) (Y ω) ∧ symmLimitMax (X ω) (Y ω) ≤ y ∧
          Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} -
        P.real {ω | x < affineAbsMin (X ω) (2 * |Y ω|) ∧
          affineAbsMin (X ω) (2 * |Y ω|) ≤ symmLimitMax (X ω) (Y ω) ∧
          symmLimitMax (X ω) (Y ω) ≤ y ∧
          ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)})) := by
  let Y' : Ω → ℝ := fun ω ↦ 2 * |Y ω|
  have hY' : Measurable Y' := measurable_const.mul hY.norm
  have hlim := tendsto_prob_affineChebyshev_le P hX hY' (x := x) (y := y) hno_atom
  have hcongr : (fun n ↦ P.real {ω |
      minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ x ∧
      maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ y}) =ᶠ[atTop]
      (fun n ↦ P.real {ω | affineChebyshevMin n (X ω) (Y' ω) ≤ x ∧
        affineChebyshevMax n (X ω) (Y' ω) ≤ y}) := by
    filter_upwards [eventually_gt_atTop 0] with n hn; congr 1; ext ω
    simp [Y', minSingularValue_symmTridiagToeplitz_eq_chebyshev hn,
      maxSingularValue_symmTridiagToeplitz_eq_chebyshev hn]
  let B : Set Ω := {ω | affineAbsMax (X ω) (Y' ω) ≤ y}
  let C : Set Ω := {ω | x < affineIntervalMin (X ω) (Y' ω) ∧ affineAbsMax (X ω) (Y' ω) ≤ y}
  have hBC_sub : C ⊆ B := fun _ h ↦ h.2
  have hBC_diff : B \ C =
      {ω | affineIntervalMin (X ω) (Y' ω) ≤ x ∧ affineAbsMax (X ω) (Y' ω) ≤ y} := by
    ext ω; simp only [B, C, Set.mem_sdiff, Set.mem_ofPred_eq, not_and]
    exact ⟨fun ⟨hy, hx⟩ ↦ ⟨by by_contra hlt; exact hx (not_le.mp hlt) hy, hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hy, fun hlt ↦ absurd hx (not_le.mpr hlt)⟩⟩
  have hC_meas : MeasurableSet C :=
    (measurableSet_Ioi.preimage (measurable_affineIntervalMin hX hY')).inter
      (measurableSet_Iic.preimage (measurable_affineAbsMax hX hY'))
  have hC_eq : C = {ω | ∀ α ∈ Set.Icc (-1 : ℝ) 1,
      x < |X ω + Y' ω * α| ∧ |X ω + Y' ω * α| ≤ y} := by
    ext ω; exact (forall_Icc_Ioc_iff (X ω) (Y' ω) x y).symm
  have hT1 : {ω | x < 0 ∧ 0 ≤ affineAbsMax (X ω) (Y' ω) ∧
      affineAbsMax (X ω) (Y' ω) ≤ y ∧ affineRootInUnit (X ω) (Y' ω)} =
      {ω | x < 0 ∧ 0 ≤ symmLimitMax (X ω) (Y ω) ∧ symmLimitMax (X ω) (Y ω) ≤ y ∧
        Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} := by
    ext ω; simp only [Set.mem_ofPred_eq, symmLimitMax_apply, Y', affineRootInUnit_two_abs_iff]
  have hT2 : {ω | x < affineAbsMin (X ω) (Y' ω) ∧
      affineAbsMin (X ω) (Y' ω) ≤ affineAbsMax (X ω) (Y' ω) ∧
      affineAbsMax (X ω) (Y' ω) ≤ y ∧ ¬affineRootInUnit (X ω) (Y' ω)} =
      {ω | x < affineAbsMin (X ω) (2 * |Y ω|) ∧
        affineAbsMin (X ω) (2 * |Y ω|) ≤ symmLimitMax (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) ≤ y ∧
        ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)} := by
    ext ω; simp only [Set.mem_ofPred_eq, symmLimitMax_apply, Y', affineRootInUnit_two_abs_iff]
  rw [← hBC_diff, measureReal_sdiff hBC_sub hC_meas, hC_eq,
    lemma_lem1427 P hX hY' x y, hT1, hT2] at hlim
  convert hlim.congr' hcongr.symm using 2; simp only [B, Y', symmLimitMax_apply]; ring

/-- Marginal CDF of `V = symmLimitMax X Y` (Section 3, `eq:mar25abr1150`). -/
theorem prob_symmLimitMax_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (y : ℝ) :
    P.real {ω | symmLimitMax (X ω) (Y ω) ≤ y} =
      P.real {ω | max |X ω - 2 * abs (Y ω)| |X ω + 2 * abs (Y ω)| ≤ y} := by
  simp only [symmLimitMax_apply, affineAbsMax_apply]

/-- Marginal CDF of `W = symmLimitMin X Y` (Section 3, `eq:mar25abr1150`). -/
theorem prob_symmLimitMin_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (x : ℝ) :
    P.real {ω | symmLimitMin (X ω) (Y ω) ≤ x} =
      1 - P.real {ω | x < 0 ∧ Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} -
        P.real {ω | x < affineAbsMin (X ω) (2 * |Y ω|) ∧
          ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)} := by
  let S : Set Ω := {ω | symmLimitMin (X ω) (Y ω) ≤ x}
  let R : Set Ω := {ω | Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2}
  have hS_meas : MeasurableSet S := measurableSet_Iic.preimage (measurable_symmLimitMin hX hY)
  have hR_meas : MeasurableSet R := by
    have heq : R = {ω | affineRootInUnit (X ω) (2 * |Y ω|)} := by
      ext ω; exact (affineRootInUnit_two_abs_iff (X ω) (Y ω)).symm
    rw [heq]; exact measurableSet_affineRootInUnit hX (measurable_const.mul hY.norm)
  have hSc : Sᶜ = {ω | x < symmLimitMin (X ω) (Y ω)} := by ext ω; simp [S]
  have hScR1 : Sᶜ ∩ R = {ω | x < 0 ∧ Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2} := by
    ext ω; simp only [hSc, R, Set.mem_inter_iff, Set.mem_ofPred_eq, symmLimitMin_apply]
    refine ⟨fun ⟨hx, hr⟩ ↦ ⟨?_, hr⟩, fun ⟨hx, hr⟩ ↦ ⟨?_, hr⟩⟩
    · rwa [affineIntervalMin_of_root ((affineRootInUnit_two_abs_iff _ _).mpr hr)] at hx
    · rwa [affineIntervalMin_of_root ((affineRootInUnit_two_abs_iff _ _).mpr hr)]
  have hScR2 : Sᶜ \ R =
      {ω | x < affineAbsMin (X ω) (2 * |Y ω|) ∧
        ¬(Y ω ≠ 0 ∧ -X ω / |Y ω| ∈ Set.Icc (-2 : ℝ) 2)} := by
    ext ω; simp only [hSc, R, Set.mem_sdiff, Set.mem_ofPred_eq, symmLimitMin_apply]
    refine ⟨fun ⟨hx, hr⟩ ↦ ⟨?_, hr⟩, fun ⟨hx, hr⟩ ↦ ⟨?_, hr⟩⟩
    · rwa [affineIntervalMin_of_not_root
        (fun h ↦ hr ((affineRootInUnit_two_abs_iff _ _).mp h))] at hx
    · rwa [affineIntervalMin_of_not_root
        (fun h ↦ hr ((affineRootInUnit_two_abs_iff _ _).mp h))]
  have hcompl : P.real S = 1 - P.real Sᶜ := by
    have h := measureReal_compl hS_meas (μ := P); rw [probReal_univ] at h; linarith
  rw [hcompl, ← Set.inter_union_sdiff Sᶜ R,
    measureReal_union disjoint_inf_sdiff (hS_meas.compl.diff hR_meas), hScR1, hScR2]; ring

private lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) := by
  simp_rw [← Finset.inf'_apply]
  exact Finset.inf'_induction hs f (fun _ hg _ hh ↦ hg.min hh) hf

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  simp_rw [← Finset.sup'_apply]
  exact Finset.sup'_induction hs f (fun _ hg _ hh ↦ hg.max hh) hf

private lemma measurableSet_exists_pos_of {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : 0 < n → Ω → Prop} (hP : ∀ hn : 0 < n, MeasurableSet {ω | P hn ω}) :
    MeasurableSet {ω | ∃ (hn : 0 < n), P hn ω} := by
  by_cases hn : 0 < n
  · convert hP hn using 1; ext ω; simp [hn]
  · have hemp : {ω | ∃ (hn : 0 < n), P hn ω} = ∅ := by ext ω; simp [hn]
    rw [hemp]; exact MeasurableSet.empty

private lemma measurable_norm_tridiagEigenvalue {Ω : Type*} [MeasurableSpace Ω] {X Y Z : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (n : ℕ) (j : Fin n) :
    Measurable (fun ω ↦ ‖tridiagEigenvalue n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ) j‖) := by
  have hprod : Measurable (fun ω ↦ Y ω * Z ω) := hY.mul hZ
  have heq : (fun ω ↦ ‖tridiagEigenvalue n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ) j‖) =
      fun ω ↦ if 0 ≤ Y ω * Z ω then
        |X ω + (2 * Real.sqrt (Y ω * Z ω)) * chebyshevNode n j|
      else Real.sqrt (X ω ^ 2 - 4 * (Y ω * Z ω) * chebyshevNode n j ^ 2) := by
    ext ω; split_ifs with hbc
    · exact norm_tridiagEigenvalue_of_mul_nonneg hbc j
    · push Not at hbc; exact norm_tridiagEigenvalue_of_mul_neg hbc j
  rw [heq]
  refine Measurable.ite (measurableSet_Ici.preimage hprod)
    (hX.add ((measurable_const.mul hprod.sqrt).mul measurable_const)).norm
    ((hX.pow_const 2).sub ((measurable_const.mul hprod).mul measurable_const)).sqrt

private lemma measurableSet_nonsymm_le {Ω : Type*} [MeasurableSpace Ω] {X Y Z : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (n : ℕ) (x y : ℝ) :
    MeasurableSet {ω | ∃ (hn : 0 < n),
      minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ x ∧
      maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ y} :=
  measurableSet_exists_pos_of fun hn ↦ by
    have hnorm := measurable_norm_tridiagEigenvalue hX hY hZ n
    simp_rw [minAbsEigenvalue_tridiagToeplitz hn, maxAbsEigenvalue_tridiagToeplitz hn]
    exact (measurableSet_Iic.preimage (measurable_finset_inf' _ fun j _ ↦ hnorm j)).inter
      (measurableSet_Iic.preimage (measurable_finset_sup' _ fun j _ ↦ hnorm j))

private noncomputable def nonsymmMinSeq (a b c : ℝ) (n : ℕ) : ℝ :=
  if hn : 0 < n then minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) else 0

private noncomputable def nonsymmMaxSeq (a b c : ℝ) (n : ℕ) : ℝ :=
  if hn : 0 < n then maxAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) else 0

private lemma tendsto_nonsymmMinSeq (a b c : ℝ) :
    Tendsto (nonsymmMinSeq a b c) atTop (nhds (nonsymmLimitMin a b c)) := by
  rw [nonsymmLimitMin_apply]; rcases lt_trichotomy (b * c) 0 with hneg | hzero | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    exact tendsto_minAbsEigenvalue_tridiagToeplitz_of_mul_neg hneg
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hzero.le)]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      simp [nonsymmMinSeq, hn, minAbsEigenvalue_tridiagToeplitz_of_mul_eq_zero hn hzero])
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact (tendsto_affineChebyshevMin a (2 * Real.sqrt (b * c))).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ by
        simp [nonsymmMinSeq, hn, minAbsEigenvalue_tridiagToeplitz_of_mul_pos hn hpos])

private lemma tendsto_nonsymmMaxSeq (a b c : ℝ) :
    Tendsto (nonsymmMaxSeq a b c) atTop (nhds (nonsymmLimitMax a b c)) := by
  rw [nonsymmLimitMax_apply]; rcases lt_trichotomy (b * c) 0 with hneg | hzero | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    exact tendsto_maxAbsEigenvalue_tridiagToeplitz_of_mul_neg hneg
  · have hrad : a ^ 2 - 4 * (b * c) = a ^ 2 := by rw [hzero]; ring
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hzero.le), hrad, Real.sqrt_sq_eq_abs]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      simp [nonsymmMaxSeq, hn, maxAbsEigenvalue_tridiagToeplitz_of_mul_eq_zero hn hzero])
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact (tendsto_affineChebyshevMax a (2 * Real.sqrt (b * c))).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ by
        simp [nonsymmMaxSeq, hn, maxAbsEigenvalue_tridiagToeplitz_of_mul_pos hn hpos])

private lemma nonsymm_bounds (a b c : ℝ) :
    (∀ᶠ n in atTop, nonsymmLimitMin a b c ≤ nonsymmMinSeq a b c n) ∧
    (∀ᶠ n in atTop, nonsymmMaxSeq a b c n ≤ nonsymmLimitMax a b c) := by
  rcases lt_trichotomy (b * c) 0 with hneg | hzero | hpos
  · rw [nonsymmLimitMin_apply, nonsymmLimitMax_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    exact ⟨(eventually_gt_atTop 0).mono fun n hn ↦ by
        simp [nonsymmMinSeq, hn, abs_le_minAbsEigenvalue_of_mul_neg hn hneg],
      (eventually_gt_atTop 0).mono fun n hn ↦ by
        simp [nonsymmMaxSeq, hn, maxAbsEigenvalue_le_sqrt_of_mul_neg hn hneg]⟩
  · have hrad : a ^ 2 - 4 * (b * c) = a ^ 2 := by rw [hzero]; ring
    rw [nonsymmLimitMin_apply, nonsymmLimitMax_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hzero.le),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hzero.le), hrad, Real.sqrt_sq_eq_abs]
    exact ⟨(eventually_gt_atTop 0).mono fun n hn ↦ by
        simp [nonsymmMinSeq, hn, minAbsEigenvalue_tridiagToeplitz_of_mul_eq_zero hn hzero],
      (eventually_gt_atTop 0).mono fun n hn ↦ by
        simp [nonsymmMaxSeq, hn, maxAbsEigenvalue_tridiagToeplitz_of_mul_eq_zero hn hzero]⟩
  · rw [nonsymmLimitMin_apply, nonsymmLimitMax_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hpos h, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    refine ⟨(eventually_gt_atTop 0).mono fun n hn ↦ ?_,
      (eventually_gt_atTop 0).mono fun n hn ↦ ?_⟩
    · simp only [nonsymmMinSeq, hn, ↓reduceDIte, minAbsEigenvalue_tridiagToeplitz_of_mul_pos hn
        hpos, affineChebyshevMin_of_pos hn]
      exact Finset.le_inf' _ _ fun j _ ↦ affineIntervalMin_le_apply _ _
        ⟨by rw [chebyshevNode_apply]; exact Real.neg_one_le_cos _,
          by rw [chebyshevNode_apply]; exact Real.cos_le_one _⟩
    · simp only [nonsymmMaxSeq, hn, ↓reduceDIte, maxAbsEigenvalue_tridiagToeplitz_of_mul_pos hn
        hpos, affineChebyshevMax_of_pos hn]
      exact Finset.sup'_le _ _ fun j _ ↦ apply_le_affineAbsMax _ _
        ⟨by rw [chebyshevNode_apply]; exact Real.neg_one_le_cos _,
          by rw [chebyshevNode_apply]; exact Real.cos_le_one _⟩

private lemma tendsto_nonsymm_indicator_of_ne {a b c x y : ℝ}
    (hne : nonsymmLimitMin a b c ≠ x) :
    Tendsto
      (fun n ↦ ({_u : Unit | ∃ (hn : 0 < n),
        minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) ≤ x ∧
        maxAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) ≤ y}).indicator
        (fun _ ↦ (1 : ℝ)) ())
      atTop
      (nhds (({_u : Unit | nonsymmLimitMin a b c ≤ x ∧ nonsymmLimitMax a b c ≤ y}).indicator
        (fun _ ↦ (1 : ℝ)) ())) := by
  let E : ℕ → Set Unit := fun n ↦ {_u : Unit | ∃ (hn : 0 < n),
    minAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) ≤ x ∧
    maxAbsEigenvalue hn (tridiagToeplitz n (a : ℂ) (b : ℂ) (c : ℂ)) ≤ y}
  let S : Set Unit := {_u : Unit | nonsymmLimitMin a b c ≤ x ∧ nonsymmLimitMax a b c ≤ y}
  obtain ⟨hge, hle⟩ := nonsymm_bounds a b c
  have hE_iff : ∀ n (hn : 0 < n), () ∈ E n ↔
      nonsymmMinSeq a b c n ≤ x ∧ nonsymmMaxSeq a b c n ≤ y := fun n hn ↦ by
    simp [E, nonsymmMinSeq, nonsymmMaxSeq, hn]
  by_cases hS : () ∈ S
  · rw [Set.indicator_of_mem hS]
    have hS' : nonsymmLimitMin a b c ≤ x ∧ nonsymmLimitMax a b c ≤ y := hS
    have htend := (tendsto_nonsymmMinSeq a b c).eventually
      (gt_mem_nhds (lt_of_le_of_ne hS'.1 hne))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, htend, hle] with n hn hflt hgle
    exact (Set.indicator_of_mem ((hE_iff n hn).mpr ⟨hflt.le, le_trans hgle hS'.2⟩)
      (fun _ ↦ (1 : ℝ))).symm
  · rw [Set.indicator_of_notMem hS]
    have hS' : x < nonsymmLimitMin a b c ∨ y < nonsymmLimitMax a b c := by
      change ¬(nonsymmLimitMin a b c ≤ x ∧ nonsymmLimitMax a b c ≤ y) at hS
      rwa [not_and_or, not_le, not_le] at hS
    refine tendsto_const_nhds.congr' ?_
    rcases hS' with hgt_x | hgt_y
    · filter_upwards [eventually_gt_atTop 0, hge] with n hn hfge
      have hnmem : () ∉ E n := fun h ↦ not_lt.mpr (le_trans hfge ((hE_iff n hn).mp h).1) hgt_x
      exact (Set.indicator_of_notMem hnmem (fun _ ↦ (1 : ℝ))).symm
    · have htend := (tendsto_nonsymmMaxSeq a b c).eventually (lt_mem_nhds hgt_y)
      filter_upwards [eventually_gt_atTop 0, htend] with n hn hggt
      have hnmem : () ∉ E n := fun h ↦ not_lt.mpr ((hE_iff n hn).mp h).2 hggt
      exact (Set.indicator_of_notMem hnmem (fun _ ↦ (1 : ℝ))).symm

private lemma prob_lt_nonsymmLimitMin_and {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) {Q : Ω → Prop} (hQ : MeasurableSet {ω | Q ω}) (x : ℝ) :
    P.real {ω | x < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧ Q ω} =
      P.real {ω | Y ω * Z ω = 0 ∧ x < |X ω| ∧ Q ω} +
      P.real {ω | 0 < Y ω * Z ω ∧
        -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧ x < 0 ∧ Q ω} +
      P.real {ω | 0 < Y ω * Z ω ∧
        -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
        x < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧ Q ω} +
      P.real {ω | Y ω * Z ω < 0 ∧ x < |X ω| ∧ Q ω} := by
  let E : Set Ω := {ω | x < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧ Q ω}
  have hE : MeasurableSet E :=
    (measurableSet_Ioi.preimage (measurable_nonsymmLimitMin hX hY hZ)).inter hQ
  have hprod : Measurable (fun ω ↦ Y ω * Z ω) := hY.mul hZ
  have h2s : Measurable (fun ω ↦ 2 * Real.sqrt (Y ω * Z ω)) := measurable_const.mul hprod.sqrt
  let P₁ : Set Ω := {ω | Y ω * Z ω = 0}
  let P₂ : Set Ω := {ω | 0 < Y ω * Z ω ∧ -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1}
  let P₃ : Set Ω := {ω | 0 < Y ω * Z ω ∧ -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1}
  let P₄ : Set Ω := {ω | Y ω * Z ω < 0}
  have hIcc_m : MeasurableSet {ω | -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1} :=
    measurableSet_Icc.preimage (hX.neg.div h2s)
  have hP₁_m : MeasurableSet P₁ := (measurableSet_singleton (0 : ℝ)).preimage hprod
  have hP₂_m : MeasurableSet P₂ := (measurableSet_Ioi.preimage hprod).inter hIcc_m
  have hP₃_m : MeasurableSet P₃ := (measurableSet_Ioi.preimage hprod).inter hIcc_m.compl
  have hP₄_m : MeasurableSet P₄ := measurableSet_Iio.preimage hprod
  have hpart : P₁ ∪ P₂ ∪ P₃ ∪ P₄ = Set.univ := by
    ext ω; simp only [P₁, P₂, P₃, P₄, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (Y ω * Z ω) 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl (Or.inl (Or.inl heq))
    · by_cases hm : -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1
      · exact Or.inl (Or.inl (Or.inr ⟨hgt, hm⟩))
      · exact Or.inl (Or.inr ⟨hgt, hm⟩)
  have hd₁₂ : Disjoint (E ∩ P₁) (E ∩ P₂) := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2, _⟩ ↦
    by change Y _ * Z _ = 0 at h1; linarith
  have hd₁₂₃ : Disjoint (E ∩ P₁ ∪ E ∩ P₂) (E ∩ P₃) := Set.disjoint_left.mpr fun _ h ⟨_, _, h3⟩ ↦
    h.elim (fun ⟨_, h1⟩ ↦ by change Y _ * Z _ = 0 at h1; linarith) fun ⟨_, _, h2⟩ ↦ h3 h2
  have hd₁₂₃₄ : Disjoint (E ∩ P₁ ∪ E ∩ P₂ ∪ E ∩ P₃) (E ∩ P₄) :=
    Set.disjoint_left.mpr fun _ h ⟨_, h4⟩ ↦ by
      change Y _ * Z _ < 0 at h4
      rcases h with (⟨_, h1⟩ | ⟨_, h2, _⟩) | ⟨_, h3, _⟩
      · change Y _ * Z _ = 0 at h1; linarith
      · linarith
      · linarith
  have hE_union : E = (E ∩ P₁ ∪ E ∩ P₂ ∪ E ∩ P₃) ∪ E ∩ P₄ := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
      ← Set.inter_union_distrib_left, hpart, Set.inter_univ]
  have hEP₁ : E ∩ P₁ = {ω | Y ω * Z ω = 0 ∧ x < |X ω| ∧ Q ω} := by
    ext ω; simp only [E, P₁, Set.mem_inter_iff, Set.mem_ofPred_eq, nonsymmLimitMin_apply]
    exact ⟨fun ⟨⟨hx, hq⟩, h0⟩ ↦ ⟨h0, by rwa [ite_eq_right_iff.mpr fun h ↦ by linarith] at hx, hq⟩,
      fun ⟨h0, hx, hq⟩ ↦ ⟨⟨by rwa [ite_eq_right_iff.mpr fun h ↦ by linarith], hq⟩, h0⟩⟩
  have hEP₂ : E ∩ P₂ = {ω | 0 < Y ω * Z ω ∧
      -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧ x < 0 ∧ Q ω} := by
    ext ω; simp only [E, P₂, Set.mem_inter_iff, Set.mem_ofPred_eq, nonsymmLimitMin_apply]
    exact ⟨fun ⟨⟨hx, hq⟩, hpos, hmem⟩ ↦ ⟨hpos, hmem, by
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
          affineIntervalMin_of_root ((affineRootInUnit_iff _ _).mpr ⟨by positivity, hmem⟩)] at hx,
        hq⟩,
      fun ⟨hpos, hmem, hx, hq⟩ ↦ ⟨⟨by
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
          affineIntervalMin_of_root ((affineRootInUnit_iff _ _).mpr ⟨by positivity, hmem⟩)],
        hq⟩, hpos, hmem⟩⟩
  have hEP₃ : E ∩ P₃ = {ω | 0 < Y ω * Z ω ∧
      -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
      x < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧ Q ω} := by
    ext ω; simp only [E, P₃, Set.mem_inter_iff, Set.mem_ofPred_eq, nonsymmLimitMin_apply]
    exact ⟨fun ⟨⟨hx, hq⟩, hpos, hnmem⟩ ↦ ⟨hpos, hnmem, by
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
          affineIntervalMin_of_not_root (fun h ↦ hnmem ((affineRootInUnit_iff _ _).mp h).2)] at hx,
        hq⟩,
      fun ⟨hpos, hnmem, hx, hq⟩ ↦ ⟨⟨by
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
          affineIntervalMin_of_not_root (fun h ↦ hnmem ((affineRootInUnit_iff _ _).mp h).2)],
        hq⟩, hpos, hnmem⟩⟩
  have hEP₄ : E ∩ P₄ = {ω | Y ω * Z ω < 0 ∧ x < |X ω| ∧ Q ω} := by
    ext ω; simp only [E, P₄, Set.mem_inter_iff, Set.mem_ofPred_eq, nonsymmLimitMin_apply]
    exact ⟨fun ⟨⟨hx, hq⟩, hneg⟩ ↦
        ⟨hneg, by rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)] at hx, hq⟩,
      fun ⟨hneg, hx, hq⟩ ↦
        ⟨⟨by rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)], hq⟩, hneg⟩⟩
  change P.real E = _; conv_lhs => rw [hE_union]
  rw [measureReal_union hd₁₂₃₄ (hE.inter hP₄_m), measureReal_union hd₁₂₃ (hE.inter hP₃_m),
    measureReal_union hd₁₂ (hE.inter hP₂_m), hEP₁, hEP₂, hEP₃, hEP₄]

/-- **Theorem `thm:Jue04May1451`, Part 2**: Asymptotic joint distribution of the extreme
eigenvalue moduli `(|λ|_min, |λ|_max)` of a random non-symmetric tridiagonal Toeplitz matrix
under the boundary non-atom condition `P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = x} = 0`. -/
theorem tendsto_jointCDF_nonsymmTridiagToeplitz {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) {x y : ℝ}
    (hno_atom : P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = x} = 0) :
    Tendsto
      (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ x ∧
        maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ y})
      atTop
      (nhds (P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} -
        P.real {ω | Y ω * Z ω = 0 ∧ x < |X ω| ∧ |X ω| ≤ y} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧
          x < 0 ∧ 0 ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
          x < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧
          affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} -
        P.real {ω | Y ω * Z ω < 0 ∧ x < |X ω| ∧
          |X ω| ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
          nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y})) := by
  let S : Set Ω := {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ x ∧
    nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Iic.preimage (measurable_nonsymmLimitMin hX hY hZ)).inter
      (measurableSet_Iic.preimage (measurable_nonsymmLimitMax hX hY hZ))
  have hae_neq : ∀ᵐ ω ∂P, nonsymmLimitMin (X ω) (Y ω) (Z ω) ≠ x := by
    rw [ae_iff]; simpa [not_not] using hno_atom
  have hlim := tendsto_measureReal_of_ae_indicator P
    (fun n ↦ measurableSet_nonsymm_le hX hY hZ n x y) hS_meas
    (hae_neq.mono fun ω hωx ↦ tendsto_nonsymm_indicator_of_ne (y := y) hωx)
  let B : Set Ω := {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y}
  let C : Set Ω := {ω | x < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
    nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y}
  have hB_meas : MeasurableSet B := measurableSet_Iic.preimage (measurable_nonsymmLimitMax hX hY hZ)
  have hC_meas : MeasurableSet C :=
    (measurableSet_Ioi.preimage (measurable_nonsymmLimitMin hX hY hZ)).inter hB_meas
  have hBC_sub : C ⊆ B := fun _ h ↦ h.2
  have hBC_diff : B \ C = S := by
    ext ω; simp only [B, C, S, Set.mem_sdiff, Set.mem_ofPred_eq, not_and]
    exact ⟨fun ⟨hy, hx⟩ ↦ ⟨by by_contra hlt; exact hx (not_le.mp hlt) hy, hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hy, fun hlt ↦ absurd hx (not_le.mpr hlt)⟩⟩
  have h1 : {ω | Y ω * Z ω = 0 ∧ x < |X ω| ∧ nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
      {ω | Y ω * Z ω = 0 ∧ x < |X ω| ∧ |X ω| ≤ y} := by
    ext ω; simp only [Set.mem_ofPred_eq, nonsymmLimitMax_apply]
    refine ⟨fun ⟨h0, hx, hy⟩ ↦ ?_, fun ⟨h0, hx, hy⟩ ↦ ?_⟩
    · have hrad : X ω ^ 2 - 4 * (Y ω * Z ω) = X ω ^ 2 := by rw [h0]; ring
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, hrad, Real.sqrt_sq_eq_abs] at hy
      exact ⟨h0, hx, hy⟩
    · have hrad : X ω ^ 2 - 4 * (Y ω * Z ω) = X ω ^ 2 := by rw [h0]; ring
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, hrad, Real.sqrt_sq_eq_abs]; exact ⟨h0, hx, hy⟩
  have h2 : {ω | 0 < Y ω * Z ω ∧ -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧
      x < 0 ∧ nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
      {ω | 0 < Y ω * Z ω ∧ -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧
        x < 0 ∧ 0 ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, nonsymmLimitMax_nonneg _ _ _, d⟩,
      fun ⟨a, b, c, _, d⟩ ↦ ⟨a, b, c, d⟩⟩
  have h3 : {ω | 0 < Y ω * Z ω ∧ -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
      x < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧
      nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
      {ω | 0 < Y ω * Z ω ∧ -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
        x < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ∧
        affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω)) ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hpos, hnmem, hx, hy⟩ ↦ ⟨hpos, hnmem, hx, ?_, hy⟩,
      fun ⟨a, b, c, _, d⟩ ↦ ⟨a, b, c, d⟩⟩
    rw [nonsymmLimitMax_apply, ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
      affineAbsMin_apply, affineAbsMax_apply]; exact min_le_max
  have h4 : {ω | Y ω * Z ω < 0 ∧ x < |X ω| ∧ nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
      {ω | Y ω * Z ω < 0 ∧ x < |X ω| ∧ |X ω| ≤ nonsymmLimitMax (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hneg, hx, hy⟩ ↦ ⟨hneg, hx, ?_, hy⟩, fun ⟨a, b, _, c⟩ ↦ ⟨a, b, c⟩⟩
    have hle := nonsymmLimitMin_le_nonsymmLimitMax (X ω) (Y ω) (Z ω)
    rwa [nonsymmLimitMin_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)] at hle
  rw [← hBC_diff, measureReal_sdiff hBC_sub hC_meas,
    prob_lt_nonsymmLimitMin_and P hX hY hZ hB_meas x, h1, h2, h3, h4] at hlim
  convert hlim using 2; dsimp [B]; ring

/-- Marginal CDF of `𝒲 = nonsymmLimitMin X Y Z` (Section 3, eq. on lines 221–222). -/
theorem prob_nonsymmLimitMin_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (x : ℝ) :
    P.real {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ x} =
      1 - P.real {ω | Y ω * Z ω = 0 ∧ x < |X ω|} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∈ Set.Icc (-1 : ℝ) 1 ∧ x < 0} -
        P.real {ω | 0 < Y ω * Z ω ∧
          -X ω / (2 * Real.sqrt (Y ω * Z ω)) ∉ Set.Icc (-1 : ℝ) 1 ∧
          x < affineAbsMin (X ω) (2 * Real.sqrt (Y ω * Z ω))} -
        P.real {ω | Y ω * Z ω < 0 ∧ x < |X ω|} := by
  let S : Set Ω := {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ x}
  have hS_meas : MeasurableSet S :=
    measurableSet_Iic.preimage (measurable_nonsymmLimitMin hX hY hZ)
  have hSc : Sᶜ = {ω | x < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧ True} := by ext ω; simp [S]
  have hcompl : P.real S = 1 - P.real Sᶜ := by
    have h := measureReal_compl hS_meas (μ := P); rw [probReal_univ] at h; linarith
  rw [hcompl, hSc, prob_lt_nonsymmLimitMin_and P hX hY hZ MeasurableSet.univ x]
  simp only [and_true]; ring

/-- Marginal CDF of `𝒱 = nonsymmLimitMax X Y Z` (Section 3, eq. `eq:mar25abr1150`). -/
theorem prob_nonsymmLimitMax_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y Z : Ω → ℝ) (y : ℝ) :
    P.real {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) ≤ y} =
      P.real {ω | max ‖(X ω : ℂ) - 2 * Complex.sqrt ((Y ω : ℂ) * Z ω)‖
        ‖(X ω : ℂ) + 2 * Complex.sqrt ((Y ω : ℂ) * Z ω)‖ ≤ y} := by
  simp_rw [nonsymmLimitMax_eq_max_norm_complex]

/-! ### 4. Probabilistic Condition-Number and Singularity Corollaries (`eq:Jue04May1539`) -/

/-- Tail probability lower bound `P(|λ|_max / |λ|_min ≥ z) ≤ P(κ(T_n) ≥ z)` (`eq:Jue04May1539`). -/
theorem prob_eigenRatio_ge_le_condNumber_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (X Y Z : Ω → ℝ) (z : ℝ) :
    P.real {ω | z ≤ maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} ≤
      P.real {ω | z ≤ condNumber (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} := by
  refine measureReal_mono fun ω hω ↦ ?_
  let A := tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)
  by_cases hmin0 : minAbsEigenvalue hn A = 0
  · have hσ0 : minSingularValue A = 0 :=
      (minSingularValue_eq_zero_iff_minAbsEigenvalue_eq_zero hn A).mpr hmin0
    have hrat0 : maxAbsEigenvalue hn A / minAbsEigenvalue hn A = 0 := by rw [hmin0, div_zero]
    have hcond0 : condNumber A = 0 := by rw [condNumber_def, hσ0, div_zero]
    change z ≤ maxAbsEigenvalue hn A / minAbsEigenvalue hn A at hω
    change z ≤ condNumber A; linarith
  · exact le_trans hω (condNumber_ge_eigenRatio_of_pos hn A
      (lt_of_le_of_ne (minAbsEigenvalue_nonneg hn A) (Ne.symm hmin0)))

/-- Singularity probability identity `P(σ_min(T_n) = 0) = P(|λ|_min(T_n) = 0)`. -/
theorem prob_minSingularValue_eq_zero_eq_prob_minAbsEigenvalue_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (hn : 0 < n) (X Y Z : Ω → ℝ) :
    P.real {ω | minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} =
      P.real {ω | minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} := by
  congr 1; ext ω; exact minSingularValue_eq_zero_iff_minAbsEigenvalue_eq_zero hn _

/-- Equality in `eq:Jue04May1539` for `n ≥ 2` when `|Y| = |Z|` almost surely. -/
theorem prob_eigenRatio_ge_eq_condNumber_ge_of_ae_abs_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (hn : 2 ≤ n) (X Y Z : Ω → ℝ)
    (hae : ∀ᵐ ω ∂P, |Y ω| = |Z ω|) (z : ℝ) :
    P.real {ω | z ≤ maxAbsEigenvalue (by omega)
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
        minAbsEigenvalue (by omega)
          (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} =
      P.real {ω | z ≤ condNumber (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} := by
  refine measureReal_congr ?_
  filter_upwards [hae] with ω hω
  have hnorm : ‖(Y ω : ℂ)‖ = ‖(Z ω : ℂ)‖ := by simpa using hω
  simp [condNumber_tridiagToeplitz_of_norm_eq hn hnorm]

/-- Nonsingular tail probability lower bound
`P(0 < |λ|_min(T_n) ∧ |λ|_max(T_n) / |λ|_min(T_n) ≥ z) ≤ P(0 < σ_min(T_n) ∧ κ(T_n) ≥ z)`
(`eq:Jue04May1539` with eq. `eq:cnA`). -/
theorem prob_isUnit_and_eigenRatio_ge_le_condNumber_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (X Y Z : Ω → ℝ) (z : ℝ) :
    P.real {ω |
        0 < minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ∧
        z ≤ maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
          minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} ≤
      P.real {ω |
        0 < minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ∧
        z ≤ condNumber (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} := by
  refine measureReal_mono fun ω ⟨hmin_pos, hz⟩ ↦ ?_
  let A := tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)
  exact ⟨(minSingularValue_pos_iff_isUnit hn A).mpr (isUnit_of_minAbsEigenvalue_pos hn A hmin_pos),
    le_trans hz (condNumber_ge_eigenRatio_of_pos hn A hmin_pos)⟩

/-- `+∞`-convention tail probability lower bound (`eq:Jue04May1539`), treating singular matrices as
having infinite eigenvalue ratio and condition number. -/
theorem prob_singular_or_eigenRatio_ge_le_condNumber_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (X Y Z : Ω → ℝ) (z : ℝ) :
    P.real {ω |
        minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0 ∨
        z ≤ maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
          minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} ≤
      P.real {ω |
        minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0 ∨
        z ≤ condNumber (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} := by
  refine measureReal_mono fun ω hω ↦ ?_
  let A := tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)
  rcases hω with hmin0 | hz
  · exact Or.inl ((minSingularValue_eq_zero_iff_minAbsEigenvalue_eq_zero hn A).mpr hmin0)
  · by_cases hmin0 : minAbsEigenvalue hn A = 0
    · exact Or.inl ((minSingularValue_eq_zero_iff_minAbsEigenvalue_eq_zero hn A).mpr hmin0)
    · exact Or.inr (le_trans hz (condNumber_ge_eigenRatio_of_pos hn A
        (lt_of_le_of_ne (minAbsEigenvalue_nonneg hn A) (Ne.symm hmin0))))

/-- Nonsingular equality in `eq:Jue04May1539` for `n ≥ 2` when `|Y| = |Z|` almost surely. -/
theorem prob_isUnit_and_eigenRatio_ge_eq_condNumber_ge_of_ae_abs_eq {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (hn : 2 ≤ n) (X Y Z : Ω → ℝ)
    (hae : ∀ᵐ ω ∂P, |Y ω| = |Z ω|) (z : ℝ) :
    P.real {ω |
        0 < minAbsEigenvalue (by omega)
          (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ∧
        z ≤ maxAbsEigenvalue (by omega)
            (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
          minAbsEigenvalue (by omega)
            (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} =
      P.real {ω |
        0 < minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ∧
        z ≤ condNumber (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} := by
  refine measureReal_congr ?_
  filter_upwards [hae] with ω hω
  let A := tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)
  have hnorm : ‖(Y ω : ℂ)‖ = ‖(Z ω : ℂ)‖ := by simpa using hω
  have hpos_iff : 0 < minAbsEigenvalue (by omega) A ↔ 0 < minSingularValue A :=
    ⟨fun h ↦ (minSingularValue_pos_iff_isUnit (by omega) A).mpr
        (isUnit_of_minAbsEigenvalue_pos (by omega) A h),
      fun h ↦ lt_of_lt_of_le h (minSingularValue_le_minAbsEigenvalue (by omega) A)⟩
  dsimp only [A] at hpos_iff
  simp only [hpos_iff, condNumber_tridiagToeplitz_of_norm_eq hn hnorm]

/-- `+∞`-convention equality in `eq:Jue04May1539` for `n ≥ 2` when `|Y| = |Z|` almost surely. -/
theorem prob_singular_or_eigenRatio_ge_eq_condNumber_ge_of_ae_abs_eq {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (hn : 2 ≤ n) (X Y Z : Ω → ℝ)
    (hae : ∀ᵐ ω ∂P, |Y ω| = |Z ω|) (z : ℝ) :
    P.real {ω |
        minAbsEigenvalue (by omega)
          (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0 ∨
        z ≤ maxAbsEigenvalue (by omega)
            (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
          minAbsEigenvalue (by omega)
            (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} =
      P.real {ω |
        minSingularValue (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0 ∨
        z ≤ condNumber (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))} := by
  refine measureReal_congr ?_
  filter_upwards [hae] with ω hω
  let A := tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)
  have hnorm : ‖(Y ω : ℂ)‖ = ‖(Z ω : ℂ)‖ := by simpa using hω
  simp only [A, ← minSingularValue_eq_zero_iff_minAbsEigenvalue_eq_zero (by omega) A,
    condNumber_tridiagToeplitz_of_norm_eq hn hnorm]

/-- Measurability of `ω ↦ minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ))`. -/
theorem measurable_minSingularValue_symmTridiagToeplitz {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (n : ℕ) :
    Measurable (fun ω ↦ minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · convert measurable_const (a := minSingularValue (0 : Matrix (Fin 0) (Fin 0) ℂ)) using 3
    exact Subsingleton.elim _ _
  · simp_rw [minSingularValue_symmTridiagToeplitz_eq_chebyshev hn, affineChebyshevMin_of_pos hn]
    exact measurable_finset_inf' _ fun _ _ ↦
      (hX.add ((measurable_const.mul hY.norm).mul measurable_const)).norm

/-- Measurability of `ω ↦ maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ))`. -/
theorem measurable_maxSingularValue_symmTridiagToeplitz {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (n : ℕ) :
    Measurable (fun ω ↦ maxSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · convert measurable_const (a := maxSingularValue (0 : Matrix (Fin 0) (Fin 0) ℂ)) using 3
    exact Subsingleton.elim _ _
  · simp_rw [maxSingularValue_symmTridiagToeplitz_eq_chebyshev hn, affineChebyshevMax_of_pos hn]
    exact measurable_finset_sup' _ fun _ _ ↦
      (hX.add ((measurable_const.mul hY.norm).mul measurable_const)).norm

/-- Measurability of `ω ↦ condNumber (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ))`. -/
theorem measurable_condNumber_symmTridiagToeplitz {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (n : ℕ) :
    Measurable (fun ω ↦ condNumber (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ))) := by
  simp_rw [condNumber_def]
  exact (measurable_maxSingularValue_symmTridiagToeplitz hX hY n).div
    (measurable_minSingularValue_symmTridiagToeplitz hX hY n)

/-- Measurability of
`ω ↦ minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))` for `0 < n`. -/
theorem measurable_minAbsEigenvalue_tridiagToeplitz {Ω : Type*} [MeasurableSpace Ω]
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {n : ℕ} (hn : 0 < n) :
    Measurable
      (fun ω ↦ minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))) := by
  simp_rw [minAbsEigenvalue_tridiagToeplitz hn]
  exact measurable_finset_inf' _ fun j _ ↦ measurable_norm_tridiagEigenvalue hX hY hZ n j

/-- Measurability of
`ω ↦ maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))` for `0 < n`. -/
theorem measurable_maxAbsEigenvalue_tridiagToeplitz {Ω : Type*} [MeasurableSpace Ω]
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {n : ℕ} (hn : 0 < n) :
    Measurable
      (fun ω ↦ maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ))) := by
  simp_rw [maxAbsEigenvalue_tridiagToeplitz hn]
  exact measurable_finset_sup' _ fun j _ ↦ measurable_norm_tridiagEigenvalue hX hY hZ n j

private lemma tendsto_minSingularValue_symmTridiagToeplitz (a b : ℝ) :
    Tendsto (fun n ↦ minSingularValue (symmTridiagToeplitz n (a : ℂ) (b : ℂ)))
      atTop (nhds (symmLimitMin a b)) := by
  rw [symmLimitMin_apply]
  refine (tendsto_affineChebyshevMin a (2 * |b|)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (minSingularValue_symmTridiagToeplitz_eq_chebyshev hn a b).symm

private lemma tendsto_maxSingularValue_symmTridiagToeplitz (a b : ℝ) :
    Tendsto (fun n ↦ maxSingularValue (symmTridiagToeplitz n (a : ℂ) (b : ℂ)))
      atTop (nhds (symmLimitMax a b)) := by
  rw [symmLimitMax_apply]
  refine (tendsto_affineChebyshevMax a (2 * |b|)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (maxSingularValue_symmTridiagToeplitz_eq_chebyshev hn a b).symm

private lemma tendsto_indicator_div_le_of_pos_limit {f g : ℕ → ℝ} {w v z : ℝ}
    (hf : Tendsto f atTop (nhds w)) (hg : Tendsto g atTop (nhds v))
    (hw_pos : 0 < w) (hne : v / w ≠ z) :
    Tendsto (fun n ↦ if g n / f n ≤ z then (1 : ℝ) else 0)
      atTop (nhds (if v / w ≤ z then (1 : ℝ) else 0)) := by
  have hrat := hg.div hf hw_pos.ne'
  by_cases hle : v / w ≤ z
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    exact tendsto_const_nhds.congr' <| (hrat.eventually (gt_mem_nhds
      (lt_of_le_of_ne hle hne))).mono fun n h ↦ (ite_eq_left_iff.mpr fun h' ↦ absurd h.le h').symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    exact tendsto_const_nhds.congr' <| (hrat.eventually (lt_mem_nhds
      (not_le.mp hle))).mono fun n h ↦
      (ite_eq_right_iff.mpr fun h' ↦ absurd h (not_lt.mpr h')).symm

private lemma tendsto_indicator_pos_and_div_le {f g : ℕ → ℝ} {w v z : ℝ}
    (hf_nonneg : ∀ᶠ n in atTop, 0 ≤ f n)
    (hf : Tendsto f atTop (nhds w)) (hg : Tendsto g atTop (nhds v))
    (hw : 0 ≤ w) (hv : 0 ≤ v) (h00 : w = 0 → v = 0 → ∀ᶠ n in atTop, f n = 0)
    (hne : ¬(0 < w ∧ v / w = z)) :
    Tendsto (fun n ↦ if 0 < f n ∧ g n / f n ≤ z then (1 : ℝ) else 0)
      atTop (nhds (if 0 < w ∧ v / w ≤ z then (1 : ℝ) else 0)) := by
  rcases lt_or_eq_of_le hw with hw_pos | hw0
  · have hrat := tendsto_indicator_div_le_of_pos_limit hf hg hw_pos fun h ↦ hne ⟨hw_pos, h⟩
    have hrhs : (if v / w ≤ z then (1 : ℝ) else 0) = if 0 < w ∧ v / w ≤ z then 1 else 0 := by
      simp only [hw_pos, true_and]
    rw [← hrhs]
    exact hrat.congr' ((hf.eventually (lt_mem_nhds hw_pos)).mono fun n hfn ↦ by
      simp only [hfn, true_and])
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.1]]
    rcases lt_or_eq_of_le hv with hv_pos | hv0
    · let M : ℝ := max z 0 + 1
      have hM_pos : 0 < M := by linarith [le_max_right z 0]
      have hz_lt_M : z < M := by linarith [le_max_left z 0]
      have hg_ev := hg.eventually (lt_mem_nhds (by linarith : v / 2 < v))
      have hf_ev := hf.eventually (gt_mem_nhds (by rw [← hw0]; positivity : w < (v / 2) / M))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hf_nonneg, hg_ev, hf_ev] with n _ hgn hfn_lt
      refine (ite_eq_right_iff.mpr fun ⟨hfn_pos, _⟩ ↦ ?_).symm
      have hmul : f n * M < v / 2 := (lt_div_iff₀ hM_pos).mp hfn_lt
      have hlt_M : M < g n / f n := (lt_div_iff₀ hfn_pos).mpr (by nlinarith)
      linarith
    · exact tendsto_const_nhds.congr' <| (h00 hw0.symm hv0.symm).mono fun n hfn0 ↦
        (ite_eq_right_iff.mpr fun ⟨hfn_pos, _⟩ ↦ by linarith).symm

/-- Asymptotic joint invertibility and condition-number CDF (`main.tex:194`) for random symmetric
tridiagonal Toeplitz matrices via the Continuous Mapping Theorem under the boundary non-atom
condition `P {ω | 0 < W ω ∧ V ω / W ω = z} = 0`. -/
theorem tendsto_prob_isUnit_and_condNumber_le_symmTridiagToeplitz
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {z : ℝ}
    (hno_atom : P {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) = z} = 0) :
    Tendsto
      (fun n ↦ P.real {ω |
        0 < minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ∧
        condNumber (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ z})
      atTop
      (nhds (P.real {ω | 0 < symmLimitMin (X ω) (Y ω) ∧
        symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z})) := by
  have hae_ne : ∀ᵐ ω ∂P, ¬(0 < symmLimitMin (X ω) (Y ω) ∧
      symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) = z) :=
    ae_iff.mpr <| by simpa [not_not] using hno_atom
  refine tendsto_measureReal_of_ae_indicator P
    (fun n ↦ (measurableSet_Ioi.preimage (measurable_minSingularValue_symmTridiagToeplitz hX hY
      n)).inter (measurableSet_Iic.preimage (measurable_condNumber_symmTridiagToeplitz hX hY n)))
    ((measurableSet_Ioi.preimage (measurable_symmLimitMin hX hY)).inter
      (measurableSet_Iic.preimage ((measurable_symmLimitMax hX hY).div
        (measurable_symmLimitMin hX hY))))
    (hae_ne.mono fun ω hω ↦ ?_)
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, condNumber_def]
  refine tendsto_indicator_pos_and_div_le
    (Filter.Eventually.of_forall fun _ ↦ minSingularValue_nonneg _)
    (tendsto_minSingularValue_symmTridiagToeplitz (X ω) (Y ω))
    (tendsto_maxSingularValue_symmTridiagToeplitz (X ω) (Y ω))
    (symmLimitMin_nonneg _ _) (symmLimitMax_nonneg _ _) (fun _ hV ↦ ?_) hω
  rw [symmLimitMax_apply, affineAbsMax_apply] at hV
  have h1 : X ω - 2 * |Y ω| = 0 := abs_nonpos_iff.mp (hV ▸ le_max_left _ _)
  have h2 : X ω + 2 * |Y ω| = 0 := abs_nonpos_iff.mp (hV ▸ le_max_right _ _)
  have hX0 : X ω = 0 := by linarith
  have hY0 : |Y ω| = 0 := by linarith
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [minSingularValue_symmTridiagToeplitz_eq_chebyshev hn, affineChebyshevMin_of_pos hn,
    hX0, hY0]
  simp only [mul_zero, zero_mul, add_zero, abs_zero]; exact Finset.inf'_const _ _

/-- Asymptotic non-singularity and condition-number CDF (`main.tex:194`) when
`P {ω | symmLimitMin (X ω) (Y ω) = 0} = 0`. -/
theorem tendsto_prob_condNumber_le_of_prob_symmLimitMin_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {z : ℝ}
    (hzero : P {ω | symmLimitMin (X ω) (Y ω) = 0} = 0)
    (hno_atom : P {ω | symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) = z} = 0) :
    Tendsto (fun n ↦ P.real {ω | 0 < minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ))})
        atTop (nhds 1) ∧
      Tendsto (fun n ↦ P.real {ω | condNumber (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) ≤ z})
        atTop (nhds (P.real {ω | symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≤ z})) := by
  have hae_pos : ∀ᵐ ω ∂P, 0 < symmLimitMin (X ω) (Y ω) :=
    (ae_iff.mpr <| by simpa [not_not] using hzero).mono fun _ h ↦
      lt_of_le_of_ne (symmLimitMin_nonneg _ _) (Ne.symm h)
  have hae_ne : ∀ᵐ ω ∂P, symmLimitMax (X ω) (Y ω) / symmLimitMin (X ω) (Y ω) ≠ z :=
    ae_iff.mpr <| by simpa [not_not] using hno_atom
  constructor
  · rw [← probReal_univ (μ := P)]
    refine tendsto_measureReal_of_ae_indicator P
      (fun n ↦ measurableSet_Ioi.preimage (measurable_minSingularValue_symmTridiagToeplitz hX hY n))
      MeasurableSet.univ (hae_pos.mono fun ω hω ↦ ?_)
    rw [Set.indicator_univ]; simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
    exact tendsto_const_nhds.congr' <|
      ((tendsto_minSingularValue_symmTridiagToeplitz (X ω) (Y ω)).eventually
        (lt_mem_nhds hω)).mono fun n hn ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hn h).symm
  · refine tendsto_measureReal_of_ae_indicator P
      (fun n ↦ measurableSet_Iic.preimage (measurable_condNumber_symmTridiagToeplitz hX hY n))
      (measurableSet_Iic.preimage ((measurable_symmLimitMax hX hY).div
        (measurable_symmLimitMin hX hY))) ?_
    filter_upwards [hae_pos, hae_ne] with ω hω hne
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, condNumber_def]
    exact tendsto_indicator_div_le_of_pos_limit
      (tendsto_minSingularValue_symmTridiagToeplitz (X ω) (Y ω))
      (tendsto_maxSingularValue_symmTridiagToeplitz (X ω) (Y ω)) hω hne

/-- Asymptotic joint nonzero-eigenvalue-modulus and eigenvalue-ratio CDF (`main.tex:194`) for
non-symmetric random tridiagonal Toeplitz matrices under
`P {ω | 0 < 𝒲 ω ∧ 𝒱 ω / 𝒲 ω = z} = 0`. -/
theorem tendsto_prob_nonsymm_eigenRatio_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) {z : ℝ}
    (hno_atom : P {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
      nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) = z} = 0) :
    Tendsto
      (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
        0 < minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ∧
        maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
          minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ z})
      atTop
      (nhds (P.real {ω | 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
        nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z})) := by
  have hae_ne : ∀ᵐ ω ∂P, ¬(0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) ∧
      nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) = z) :=
    ae_iff.mpr <| by simpa [not_not] using hno_atom
  refine tendsto_measureReal_of_ae_indicator P
    (fun n ↦ measurableSet_exists_pos_of fun hn ↦
      (measurableSet_Ioi.preimage (measurable_minAbsEigenvalue_tridiagToeplitz hX hY hZ hn)).inter
        (measurableSet_Iic.preimage ((measurable_maxAbsEigenvalue_tridiagToeplitz hX hY hZ hn).div
          (measurable_minAbsEigenvalue_tridiagToeplitz hX hY hZ hn))))
    ((measurableSet_Ioi.preimage (measurable_nonsymmLimitMin hX hY hZ)).inter
      (measurableSet_Iic.preimage ((measurable_nonsymmLimitMax hX hY hZ).div
        (measurable_nonsymmLimitMin hX hY hZ))))
    (hae_ne.mono fun ω hω ↦ ?_)
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  refine (tendsto_indicator_pos_and_div_le
    ((eventually_gt_atTop 0).mono fun n hn ↦ by
      simp only [nonsymmMinSeq, hn, ↓reduceDIte]; exact minAbsEigenvalue_nonneg hn _)
    (tendsto_nonsymmMinSeq (X ω) (Y ω) (Z ω)) (tendsto_nonsymmMaxSeq (X ω) (Y ω) (Z ω))
    (nonsymmLimitMin_nonneg _ _ _) (nonsymmLimitMax_nonneg _ _ _) (fun hw0 hv0 ↦ ?_)
    hω).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      simp [nonsymmMinSeq, nonsymmMaxSeq, hn])
  rcases lt_trichotomy (Y ω * Z ω) 0 with hneg | hzero | hpos
  · exfalso; rw [nonsymmLimitMax_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr
      hneg.le)] at hv0
    linarith [Real.sqrt_pos.mpr (show 0 < X ω ^ 2 - 4 * (Y ω * Z ω) by
      nlinarith [sq_nonneg (X ω)])]
  · rw [nonsymmLimitMin_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hzero.le)] at hw0
    exact (eventually_gt_atTop 0).mono fun n hn ↦ by
      simp [nonsymmMinSeq, hn, minAbsEigenvalue_tridiagToeplitz_of_mul_eq_zero hn hzero, hw0]
  · exfalso; rw [nonsymmLimitMax_apply, ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
      affineAbsMax_apply] at hv0
    have h1 : X ω - 2 * Real.sqrt (Y ω * Z ω) = 0 := abs_nonpos_iff.mp (hv0 ▸ le_max_left _ _)
    have h2 : X ω + 2 * Real.sqrt (Y ω * Z ω) = 0 := abs_nonpos_iff.mp (hv0 ▸ le_max_right _ _)
    linarith [Real.sqrt_pos.mpr hpos]

/-- Asymptotic eigenvalue-ratio CDF (`main.tex:194`) when
`P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} = 0`. -/
theorem tendsto_prob_nonsymm_eigenRatio_le_of_prob_min_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) {z : ℝ}
    (hzero : P {ω | nonsymmLimitMin (X ω) (Y ω) (Z ω) = 0} = 0)
    (hno_atom : P {ω | nonsymmLimitMax (X ω) (Y ω) (Z ω) /
      nonsymmLimitMin (X ω) (Y ω) (Z ω) = z} = 0) :
    Tendsto
      (fun n ↦ P.real {ω | ∃ (hn : 0 < n),
        maxAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) /
          minAbsEigenvalue hn (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) ≤ z})
      atTop
      (nhds (P.real {ω |
        nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≤ z})) := by
  have hae_pos : ∀ᵐ ω ∂P, 0 < nonsymmLimitMin (X ω) (Y ω) (Z ω) :=
    (ae_iff.mpr <| by simpa [not_not] using hzero).mono fun _ h ↦
      lt_of_le_of_ne (nonsymmLimitMin_nonneg _ _ _) (Ne.symm h)
  have hae_ne : ∀ᵐ ω ∂P,
      nonsymmLimitMax (X ω) (Y ω) (Z ω) / nonsymmLimitMin (X ω) (Y ω) (Z ω) ≠ z :=
    ae_iff.mpr <| by simpa [not_not] using hno_atom
  refine tendsto_measureReal_of_ae_indicator P
    (fun n ↦ measurableSet_exists_pos_of fun hn ↦ measurableSet_Iic.preimage
      ((measurable_maxAbsEigenvalue_tridiagToeplitz hX hY hZ hn).div
        (measurable_minAbsEigenvalue_tridiagToeplitz hX hY hZ hn)))
    (measurableSet_Iic.preimage ((measurable_nonsymmLimitMax hX hY hZ).div
      (measurable_nonsymmLimitMin hX hY hZ))) ?_
  filter_upwards [hae_pos, hae_ne] with ω hω hne
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  exact (tendsto_indicator_div_le_of_pos_limit (tendsto_nonsymmMinSeq (X ω) (Y ω) (Z ω))
    (tendsto_nonsymmMaxSeq (X ω) (Y ω) (Z ω)) hω hne).congr'
    ((eventually_gt_atTop 0).mono fun n hn ↦ by simp [nonsymmMinSeq, nonsymmMaxSeq, hn])

/-- For any `n ≥ 1`, if `X` has an atomless distribution and is independent of `Y * Z`,
then `tridiagToeplitz n X Y Z` is almost surely invertible
(`P(σ_min = 0) = 0` and `P(|λ|_min = 0) = 0`). -/
theorem prob_tridiagToeplitz_singular_eq_zero_of_indepFun_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hXT : IndepFun X (fun ω ↦ Y ω * Z ω) P)
    (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable (fun ω ↦ Y ω * Z ω) P)
    (hX_noAtom : ∀ r : ℝ, P {ω | X ω = r} = 0) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} = 0 ∧
    P.real {ω | minAbsEigenvalue (by omega)
        (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} = 0 := by
  have hn_pos : 0 < n := by omega
  let θ : Fin n → ℝ := fun j ↦ Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)
  let S : Set (ℝ × ℝ) := ⋃ j : Fin n,
    ({p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 + 2 * Real.sqrt p.2 * Real.cos (θ j) = 0} ∪
      {p : ℝ × ℝ | p.2 < 0 ∧ p.1 = 0 ∧ Real.cos (θ j) = 0})
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.union ?_ ?_
    · exact (measurableSet_Ici.preimage measurable_snd).inter
        ((measurableSet_singleton (0 : ℝ)).preimage
          (measurable_fst.add ((measurable_const.mul measurable_snd.sqrt).mul measurable_const)))
    · exact (measurableSet_Iio.preimage measurable_snd).inter
        (((measurableSet_singleton (0 : ℝ)).preimage measurable_fst).inter
          ((measurableSet_singleton (0 : ℝ)).preimage measurable_const))
  have hsub : {ω | minAbsEigenvalue hn_pos
      (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} ⊆
      (fun ω ↦ (X ω, Y ω * Z ω)) ⁻¹' S := by
    intro ω hω
    change minAbsEigenvalue hn_pos (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0 at hω
    rw [minAbsEigenvalue_tridiagToeplitz hn_pos] at hω
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ : Finset.univ.Nonempty)
      (fun j : Fin n ↦ ‖tridiagEigenvalue n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ) j‖)
    have hnorm0 : ‖tridiagEigenvalue n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ) j‖ = 0 := by
      rw [← hj, hω]
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    by_cases hbc : 0 ≤ Y ω * Z ω
    · refine Or.inl ⟨hbc, ?_⟩
      rw [norm_tridiagEigenvalue_of_mul_nonneg hbc j, abs_eq_zero, chebyshevNode_apply] at hnorm0
      simpa [θ, mul_assoc] using hnorm0
    · push Not at hbc
      refine Or.inr ⟨hbc, ?_⟩
      rw [norm_tridiagEigenvalue_of_mul_neg hbc j] at hnorm0
      have hrad : X ω ^ 2 - 4 * (Y ω * Z ω) * chebyshevNode n j ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by nlinarith [sq_nonneg (X ω), sq_nonneg (chebyshevNode n j)])).mp
          hnorm0
      have hx0 : X ω = 0 := by
        have hxsq : X ω ^ 2 = 0 := by nlinarith [sq_nonneg (X ω), sq_nonneg (chebyshevNode n j)]
        exact sq_eq_zero_iff.mp hxsq
      have hcos_sq : chebyshevNode n j ^ 2 = 0 := by
        have hmul : -(4 * (Y ω * Z ω)) * chebyshevNode n j ^ 2 = 0 := by
          nlinarith [sq_nonneg (X ω)]
        exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
      exact ⟨hx0, by simpa [θ, chebyshevNode_apply] using sq_eq_zero_iff.mp hcos_sq⟩
  have hP_S : P ((fun ω ↦ (X ω, Y ω * Z ω)) ⁻¹' S) = 0 := by
    have hind : P.map (fun ω ↦ (X ω, Y ω * Z ω)) =
        (P.map X).prod (P.map (fun ω ↦ Y ω * Z ω)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX_meas hT_meas).mp hXT
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX_meas).mpr ‹_›
    have : IsProbabilityMeasure (P.map (fun ω ↦ Y ω * Z ω)) :=
      (Measure.isProbabilityMeasure_map_iff hT_meas).mpr ‹_›
    rw [← Measure.map_apply_of_aemeasurable (hX_meas.prodMk hT_meas) hS_meas, hind,
      Measure.prod_apply_symm hS_meas]
    have hslice : ∀ t : ℝ, (P.map X) ((fun x ↦ (x, t)) ⁻¹' S) = 0 := by
      intro t
      let r : Fin n → ℝ := fun j ↦ if 0 ≤ t then -(2 * Real.sqrt t * Real.cos (θ j)) else 0
      have hsub_t : (fun x ↦ (x, t)) ⁻¹' S ⊆ ↑(Finset.univ.image r) := by
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨j, ⟨ht, hxeq⟩ | ⟨ht, hx0, _⟩⟩
        · refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
          simp only [r, ht, ↓reduceIte]; linarith
        · refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
          simp only [r, not_le.mpr ht, ↓reduceIte]
          exact hx0.symm
      have hfin : (P.map X) (↑(Finset.univ.image r) : Set ℝ) = 0 := by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.iUnion_singleton_eq_range]
        refine measure_iUnion_null fun j ↦ ?_
        rw [Measure.map_apply_of_aemeasurable hX_meas (measurableSet_singleton _)]
        exact hX_noAtom (r j)
      exact measure_mono_null hsub_t hfin
    simp_rw [hslice, lintegral_zero]
  have hP_eig0 : P {ω | minAbsEigenvalue hn_pos
      (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} = 0 :=
    measure_mono_null hsub hP_S
  have hPreal_eig0 : P.real {ω | minAbsEigenvalue hn_pos
      (tridiagToeplitz n (X ω : ℂ) (Y ω : ℂ) (Z ω : ℂ)) = 0} = 0 := by
    simp [measureReal_def, hP_eig0]
  refine ⟨?_, hPreal_eig0⟩
  rw [prob_minSingularValue_eq_zero_eq_prob_minAbsEigenvalue_eq_zero P hn_pos X Y Z]
  exact hPreal_eig0

/-- For any `n ≥ 1`, if `X` has an atomless distribution and is independent of `Y`,
then `symmTridiagToeplitz n X Y` is almost surely invertible (`P(σ_min = 0) = 0`). -/
theorem prob_symmTridiagToeplitz_singular_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P) (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hX_noAtom : ∀ r : ℝ, P {ω | X ω = r} = 0) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | minSingularValue (symmTridiagToeplitz n (X ω : ℂ) (Y ω : ℂ)) = 0} = 0 := by
  have hmul := (prob_tridiagToeplitz_singular_eq_zero_of_indepFun_mul (Y := Y) (Z := Y)
    (hXY.comp measurable_id (measurable_id.mul measurable_id))
    hX_meas (hY_meas.mul hY_meas) hX_noAtom hn).1
  simp_rw [symmTridiagToeplitz_def]
  exact hmul

end

end Papers.arxiv_2305_11971
