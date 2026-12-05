module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20257.ShiftDecomposition

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Slow-Phase Dyadic Discretization and Normalized Defect Weights

This module formalizes the short-interval slow-phase discretization, sampled weights `s_{a,m,i}`,
Euclidean weight norms `S_{a,i}`, normalized Gaposhkin weights `λ_k`, `R^{-i / 3}` max-weight
bounds, and uniform `≤ 1` dyadic-cell discretization error bounds in Section 4 of
Christoph Aistleitner, Lorenz Frühwirth, and Joscha Prochno, *Diophantine conditions in the law
of the iterated logarithm for lacunary systems*
(`arXiv:2310.20257`, `LiL_Lacunary.tex`, lines 619–683).

## Main declarations

* `Papers.«arxiv-2310.20257».cosSlowSample`, `Papers.«arxiv-2310.20257».sinSlowSample`,
  `Papers.«arxiv-2310.20257».cosWeightNorm`, `Papers.«arxiv-2310.20257».sinWeightNorm`,
  `Papers.«arxiv-2310.20257».cosNormWeight`, `Papers.«arxiv-2310.20257».sinNormWeight`: sampled
  slow
  weights on `[a / 2^{R^{i-1}}, (a + 1) / 2^{R^{i-1}}]`, Euclidean norms, and unit-`ℓ²`
  normalized block weights.
* `Papers.«arxiv-2310.20257».abs_slowCosWeight_sub_cosSlowSample_le`,
  `Papers.«arxiv-2310.20257».two_mul_abs_slowCosWeight_sub_cosSlowSample_le`,
  `Papers.«arxiv-2310.20257».abs_slowSinWeight_sub_sinSlowSample_le`,
  `Papers.«arxiv-2310.20257».cosSlowSample_le`, `Papers.«arxiv-2310.20257».sinSlowSample_le`,
  `Papers.«arxiv-2310.20257».cosWeightNorm_pos`, `Papers.«arxiv-2310.20257».sinWeightNorm_pos`,
  `Papers.«arxiv-2310.20257».cosWeightNorm_le`, `Papers.«arxiv-2310.20257».sinWeightNorm_le`,
  `Papers.«arxiv-2310.20257».sum_sq_cosNormWeight_eq_one`,
  `Papers.«arxiv-2310.20257».sum_sq_sinNormWeight_eq_one`,
  `Papers.«arxiv-2310.20257».cosNormWeight_le_sqrt_div`,
  `Papers.«arxiv-2310.20257».sinNormWeight_le_sqrt_div`,
  `Papers.«arxiv-2310.20257».eventually_cosNormWeight_le_rpow`,
  `Papers.«arxiv-2310.20257».eventually_sinNormWeight_le_rpow`,
  `Papers.«arxiv-2310.20257».eventually_cos_discretization_error_le_one`,
  `Papers.«arxiv-2310.20257».eventually_sin_discretization_error_le_one`,
  `Papers.«arxiv-2310.20257».exists_shiftDecomposition_witness_half`: Lipschitz bounds, `O(1 / d)`
  norm bounds, `R^{-i / 3}` max-weight bounds, `≤ 1` dyadic-cell discretization error bounds, and
  active witness.

## Source correspondence

* `arXiv:2310.20257`, `LiL_Lacunary.tex`, Section 4
  (`\label{sec_LIL}`):
  - `\label{sami_discrete}`, `\label{saim}`, `\label{lambda_size}` (lines 619–683):
    `Papers.«arxiv-2310.20257».cosSlowSample`, `Papers.«arxiv-2310.20257».sinSlowSample`,
    `Papers.«arxiv-2310.20257».cosWeightNorm`, `Papers.«arxiv-2310.20257».sinWeightNorm`,
    `Papers.«arxiv-2310.20257».cosNormWeight`, `Papers.«arxiv-2310.20257».sinNormWeight`,
    `Papers.«arxiv-2310.20257».abs_slowCosWeight_sub_cosSlowSample_le`,
    `Papers.«arxiv-2310.20257».cosSlowSample_le`, `Papers.«arxiv-2310.20257».cosWeightNorm_le`,
    `Papers.«arxiv-2310.20257».cosNormWeight_le_sqrt_div`,
    `Papers.«arxiv-2310.20257».eventually_cosNormWeight_le_rpow`,
    `Papers.«arxiv-2310.20257».eventually_cos_discretization_error_le_one`,
    `Papers.«arxiv-2310.20257».eventually_sin_discretization_error_le_one`.

## Formalization notes

* Incorporates the prefactor `2` from the repaired `\label{many_terms_2}` decomposition in
  `Papers.«arxiv-2310.20257».abs_two_mul_cos_discretization_error_le` and
  `Papers.«arxiv-2310.20257».eventually_cos_discretization_error_le_one`.
-/

public section

namespace Papers.arxiv_2310_20257

private lemma self_le_pow_sub_one {R i : ℕ} (hR : 2 ≤ R) (hi : 1 ≤ i) : i ≤ R ^ (i - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel]
  exact (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans (Nat.pow_le_pow_left hR n)


/-! ### 5. Slow-phase discretization, weights `λ_k`, and max-weight bounds -/

/-- Sampled cosine-squared slow weight `s_{a,m,i} = slowCosWeight d m (a / 2^{R^{i-1}})`. -/
noncomputable def cosSlowSample (d R a m i : ℕ) : ℝ :=
  slowCosWeight d m ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))

/-- Definitional unfolding of `cosSlowSample`. -/
theorem cosSlowSample_def (d R a m i : ℕ) :
    cosSlowSample d R a m i = slowCosWeight d m ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))) := by rfl

@[simp, grind =] theorem cosSlowSample_zero_d (R a m i : ℕ) : cosSlowSample 0 R a m i = 0 := by
  simp [cosSlowSample]
@[simp, grind =] theorem cosSlowSample_zero_a (d R m i : ℕ) : cosSlowSample d R 0 m i = 0 := by
  simp [cosSlowSample]
@[simp, grind =] theorem cosSlowSample_zero_m (d R a i : ℕ) : cosSlowSample d R a 0 i = 0 := by
  simp [cosSlowSample]

/-- Sampled sine slow weight `t_{a,m,i} = slowSinWeight d m (a / 2^{R^{i-1}})`. -/
noncomputable def sinSlowSample (d R a m i : ℕ) : ℝ :=
  slowSinWeight d m ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))

/-- Definitional unfolding of `sinSlowSample`. -/
theorem sinSlowSample_def (d R a m i : ℕ) :
    sinSlowSample d R a m i = slowSinWeight d m ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))) := by rfl

@[simp, grind =] theorem sinSlowSample_zero_d (R a m i : ℕ) : sinSlowSample 0 R a m i = 0 := by
  simp [sinSlowSample]
@[simp, grind =] theorem sinSlowSample_zero_a (d R m i : ℕ) : sinSlowSample d R 0 m i = 0 := by
  simp [sinSlowSample]
@[simp, grind =] theorem sinSlowSample_zero_m (d R a i : ℕ) : sinSlowSample d R a 0 i = 0 := by
  simp [sinSlowSample]

/-- Euclidean norm `S_{a,i} = (∑_{m=1}^{M(i)} #Δ_i^{(m)} s_{a,m,i}^2)^{1/2}` of the sampled
cosine-squared slow weights across `block R i`. -/
noncomputable def cosWeightNorm (d R : ℕ) (ε : ℝ) (a i : ℕ) : ℝ :=
  Real.sqrt
    (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
      ((subBlock R ε i m).card : ℝ) * (cosSlowSample d R a m i) ^ 2)

/-- Definitional unfolding of `cosWeightNorm`. -/
theorem cosWeightNorm_def (d R : ℕ) (ε : ℝ) (a i : ℕ) :
    cosWeightNorm d R ε a i =
      Real.sqrt
        (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          ((subBlock R ε i m).card : ℝ) * (cosSlowSample d R a m i) ^ 2) := by rfl

@[simp, grind =] theorem cosWeightNorm_zero_d (R : ℕ) (ε : ℝ) (a i : ℕ) :
    cosWeightNorm 0 R ε a i = 0 := by simp [cosWeightNorm]
@[simp, grind =] theorem cosWeightNorm_zero_a (d R : ℕ) (ε : ℝ) (i : ℕ) :
    cosWeightNorm d R ε 0 i = 0 := by simp [cosWeightNorm]
@[simp, grind =] theorem cosWeightNorm_zero_i (d R : ℕ) (ε : ℝ) (a : ℕ) :
    cosWeightNorm d R ε a 0 = 0 := by simp [cosWeightNorm]

/-- Nonnegativity of `cosWeightNorm`. -/
theorem cosWeightNorm_nonneg (d R : ℕ) (ε : ℝ) (a i : ℕ) : 0 ≤ cosWeightNorm d R ε a i :=
  Real.sqrt_nonneg _

/-- Euclidean norm `T_{a,i} = (∑_{m=1}^{M(i)} #Δ_i^{(m)} t_{a,m,i}^2)^{1/2}` of the sampled sine
slow weights across `block R i`. -/
noncomputable def sinWeightNorm (d R : ℕ) (ε : ℝ) (a i : ℕ) : ℝ :=
  Real.sqrt
    (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
      ((subBlock R ε i m).card : ℝ) * (sinSlowSample d R a m i) ^ 2)

/-- Definitional unfolding of `sinWeightNorm`. -/
theorem sinWeightNorm_def (d R : ℕ) (ε : ℝ) (a i : ℕ) :
    sinWeightNorm d R ε a i =
      Real.sqrt
        (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          ((subBlock R ε i m).card : ℝ) * (sinSlowSample d R a m i) ^ 2) := by rfl

@[simp, grind =] theorem sinWeightNorm_zero_d (R : ℕ) (ε : ℝ) (a i : ℕ) :
    sinWeightNorm 0 R ε a i = 0 := by simp [sinWeightNorm]
@[simp, grind =] theorem sinWeightNorm_zero_a (d R : ℕ) (ε : ℝ) (i : ℕ) :
    sinWeightNorm d R ε 0 i = 0 := by simp [sinWeightNorm]
@[simp, grind =] theorem sinWeightNorm_zero_i (d R : ℕ) (ε : ℝ) (a : ℕ) :
    sinWeightNorm d R ε a 0 = 0 := by simp [sinWeightNorm]

/-- Nonnegativity of `sinWeightNorm`. -/
theorem sinWeightNorm_nonneg (d R : ℕ) (ε : ℝ) (a i : ℕ) : 0 ≤ sinWeightNorm d R ε a i :=
  Real.sqrt_nonneg _

/-- Normalized cosine-squared sub-block weight `λ_k = s_{a,m,i} / S_{a,i}` for `k ∈ Δ_i^{(m)}`
(`m = subBlockIndex R ε k`). -/
noncomputable def cosNormWeight (d R : ℕ) (ε : ℝ) (a i k : ℕ) : ℝ :=
  cosSlowSample d R a (subBlockIndex R ε k) i / cosWeightNorm d R ε a i

/-- Definitional unfolding of `cosNormWeight`. -/
theorem cosNormWeight_def (d R : ℕ) (ε : ℝ) (a i k : ℕ) :
    cosNormWeight d R ε a i k =
      cosSlowSample d R a (subBlockIndex R ε k) i / cosWeightNorm d R ε a i := by
  rfl

/-- Evaluation of `cosNormWeight` on `k ∈ subBlock R ε i m` when `2 ≤ R`. -/
theorem cosNormWeight_eq_of_mem_subBlock {R i m k : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hk : k ∈ subBlock R ε i m) (d a : ℕ) :
    cosNormWeight d R ε a i k = cosSlowSample d R a m i / cosWeightNorm d R ε a i := by
  rw [cosNormWeight_def, (subBlockIndex_eq_of_mem_subBlock hR hk).2]

/-- Normalized sine sub-block weight `μ_k = t_{a,m,i} / T_{a,i}` for `k ∈ Δ_i^{(m)}`
(`m = subBlockIndex R ε k`). -/
noncomputable def sinNormWeight (d R : ℕ) (ε : ℝ) (a i k : ℕ) : ℝ :=
  sinSlowSample d R a (subBlockIndex R ε k) i / sinWeightNorm d R ε a i

/-- Definitional unfolding of `sinNormWeight`. -/
theorem sinNormWeight_def (d R : ℕ) (ε : ℝ) (a i k : ℕ) :
    sinNormWeight d R ε a i k =
      sinSlowSample d R a (subBlockIndex R ε k) i / sinWeightNorm d R ε a i := by
  rfl

/-- Evaluation of `sinNormWeight` on `k ∈ subBlock R ε i m` when `2 ≤ R`. -/
theorem sinNormWeight_eq_of_mem_subBlock {R i m k : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hk : k ∈ subBlock R ε i m) (d a : ℕ) :
    sinNormWeight d R ε a i k = sinSlowSample d R a m i / sinWeightNorm d R ε a i := by
  rw [sinNormWeight_def, (subBlockIndex_eq_of_mem_subBlock hR hk).2]

private lemma sum_range_two_pow_le_two_pow (d : ℕ) :
    ∑ j ∈ Finset.range d, (2 ^ j : ℝ) ≤ (2 ^ d : ℝ) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]

/-- Global Lipschitz estimate `|slowCosWeight d m x - slowCosWeight d m y| ≤ 2^d π m |x - y|`,
proved via `(sin u)^2 - (sin v)^2 = (cos(2 v) - cos(2 u)) / 2`. -/
theorem abs_slowCosWeight_sub_le (d m : ℕ) (x y : ℝ) :
    |slowCosWeight d m x - slowCosWeight d m y| ≤
      (2 ^ d : ℝ) * Real.pi * (m : ℝ) * |x - y| := by
  rw [slowCosWeight_def, slowCosWeight_def, ← Finset.sum_sub_distrib]
  have hsq_sub (u v : ℝ) : |(Real.sin u) ^ 2 - (Real.sin v) ^ 2| ≤ |u - v| := by
    have hid : (Real.sin u) ^ 2 - (Real.sin v) ^ 2 =
        (Real.cos (2 * v) - Real.cos (2 * u)) / 2 := by
      rw [Real.cos_two_mul, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq v]
    have hcos : |Real.cos (2 * v) - Real.cos (2 * u)| ≤ 2 * |u - v| :=
      (Real.abs_cos_sub_cos_le _ _).trans_eq
        (by rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos two_pos])
    rw [hid, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have hterm (j : ℕ) :
      |(Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x)) ^ 2 -
          (Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * y)) ^ 2| ≤
        (2 ^ j : ℝ) * Real.pi * (m : ℝ) * |x - y| :=
    (hsq_sub _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]; ring)
  calc
    |∑ j ∈ Finset.range d,
        ((Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x)) ^ 2 -
          (Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * y)) ^ 2)|
        ≤ ∑ j ∈ Finset.range d, (2 ^ j : ℝ) * Real.pi * (m : ℝ) * |x - y| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = (∑ j ∈ Finset.range d, (2 ^ j : ℝ)) * Real.pi * (m : ℝ) * |x - y| := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    _ ≤ (2 ^ d : ℝ) * Real.pi * (m : ℝ) * |x - y| := by
          gcongr; exact sum_range_two_pow_le_two_pow d

/-- Global Lipschitz estimate
`|slowSinWeight d m x - slowSinWeight d m y| ≤ 2^{d+1} π m |x - y|`. -/
theorem abs_slowSinWeight_sub_le (d m : ℕ) (x y : ℝ) :
    |slowSinWeight d m x - slowSinWeight d m y| ≤
      (2 ^ (d + 1) : ℝ) * Real.pi * (m : ℝ) * |x - y| := by
  rw [slowSinWeight_def, slowSinWeight_def, ← Finset.sum_sub_distrib]
  have hterm (j : ℕ) :
      |Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x) -
          Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * y)| ≤
        2 * ((2 ^ j : ℝ) * Real.pi * (m : ℝ) * |x - y|) :=
    (Real.abs_sin_sub_sin_le _ _).trans_eq
      (by rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]; ring)
  calc
    |∑ j ∈ Finset.range d,
        (Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x) -
          Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * y))|
        ≤ ∑ j ∈ Finset.range d, 2 * ((2 ^ j : ℝ) * Real.pi * (m : ℝ) * |x - y|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = 2 * ((∑ j ∈ Finset.range d, (2 ^ j : ℝ)) * Real.pi * (m : ℝ) * |x - y|) := by
          rw [← Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    _ ≤ 2 * ((2 ^ d : ℝ) * Real.pi * (m : ℝ) * |x - y|) := by
          gcongr; exact sum_range_two_pow_le_two_pow d
    _ = (2 ^ (d + 1) : ℝ) * Real.pi * (m : ℝ) * |x - y| := by rw [pow_succ']; ring

private lemma abs_sub_left_endpoint_le (a K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ K) (((a : ℝ) + 1) / (2 : ℝ) ^ K)) :
    |x - (a : ℝ) / (2 : ℝ) ^ K| ≤ 1 / (2 : ℝ) ^ K := by
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hsub : ((a : ℝ) + 1) / (2 : ℝ) ^ K - (a : ℝ) / (2 : ℝ) ^ K = 1 / (2 : ℝ) ^ K := by ring
  linarith [hx.2]

/-- Short-interval Lipschitz bound (`\label{sami_discrete}` sharpened by `1 / 2`): for all
`x ∈ [a / 2^{R^{i-1}}, (a + 1) / 2^{R^{i-1}}]`,
`|slowCosWeight d m x - cosSlowSample d R a m i| ≤ 2^d π m / 2^{R^{i-1}}`. -/
theorem abs_slowCosWeight_sub_cosSlowSample_le (d R a m i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
      (((a : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1)))) :
    |slowCosWeight d m x - cosSlowSample d R a m i| ≤
      (2 ^ d : ℝ) * Real.pi * (m : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) := by
  rw [cosSlowSample_def]
  calc
    |slowCosWeight d m x - slowCosWeight d m ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))|
        ≤ (2 ^ d : ℝ) * Real.pi * (m : ℝ) * |x - (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))| :=
          abs_slowCosWeight_sub_le d m x _
    _ ≤ (2 ^ d : ℝ) * Real.pi * (m : ℝ) * (1 / (2 : ℝ) ^ (R ^ (i - 1))) :=
          mul_le_mul_of_nonneg_left (abs_sub_left_endpoint_le a _ hx) (by positivity)
    _ = (2 ^ d : ℝ) * Real.pi * (m : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) := by ring

/-- Doubled short-interval Lipschitz bound matching `\label{sami_discrete}` with the prefactor `2`
restored: `2 |slowCosWeight d m x - cosSlowSample d R a m i| ≤ 2^{d+1} π m / 2^{R^{i-1}}`. -/
theorem two_mul_abs_slowCosWeight_sub_cosSlowSample_le (d R a m i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
      (((a : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1)))) :
    2 * |slowCosWeight d m x - cosSlowSample d R a m i| ≤
      (2 ^ (d + 1) : ℝ) * Real.pi * (m : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) :=
  (mul_le_mul_of_nonneg_left (abs_slowCosWeight_sub_cosSlowSample_le d R a m i hx)
    zero_le_two).trans_eq (by rw [pow_succ']; ring)

/-- Short-interval sine Lipschitz bound: for all `x ∈ [a / 2^{R^{i-1}}, (a + 1) / 2^{R^{i-1}}]`,
`|slowSinWeight d m x - sinSlowSample d R a m i| ≤ 2^{d+1} π m / 2^{R^{i-1}}`. -/
theorem abs_slowSinWeight_sub_sinSlowSample_le (d R a m i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
      (((a : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1)))) :
    |slowSinWeight d m x - sinSlowSample d R a m i| ≤
      (2 ^ (d + 1) : ℝ) * Real.pi * (m : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) := by
  rw [sinSlowSample_def]
  calc
    |slowSinWeight d m x - slowSinWeight d m ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))|
        ≤ (2 ^ (d + 1) : ℝ) * Real.pi * (m : ℝ) * |x - (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))| :=
          abs_slowSinWeight_sub_le d m x _
    _ ≤ (2 ^ (d + 1) : ℝ) * Real.pi * (m : ℝ) * (1 / (2 : ℝ) ^ (R ^ (i - 1))) :=
          mul_le_mul_of_nonneg_left (abs_sub_left_endpoint_le a _ hx) (by positivity)
    _ = (2 ^ (d + 1) : ℝ) * Real.pi * (m : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) := by ring

/-- Nonnegativity `0 ≤ s_{a,m,i}` for all `d, R, a, m, i`. -/
theorem cosSlowSample_nonneg (d R a m i : ℕ) : 0 ≤ cosSlowSample d R a m i :=
  slowCosWeight_nonneg d m _

private lemma slow_arg_le_div_ten_d {d R a m i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hi : 1 ≤ i)
    (hm2 : m ≤ subBlockCount ε i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)))
    {j : ℕ} (hj : j ≤ d) :
    Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))) ≤
      Real.pi * (2 ^ j : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ)) ∧
    Real.pi * (2 ^ j : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ)) ≤ Real.pi / (10 * (d : ℝ)) ∧
    2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))) < Real.pi := by
  have hM : (1 : ℝ) ≤ (subBlockCount ε i : ℝ) := by exact_mod_cast one_le_subBlockCount ε hi
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmR : (m : ℝ) ≤ (subBlockCount ε i : ℝ) := by exact_mod_cast hm2
  have hta := ha_le.trans (cutoffExp_bounds hd ε hi).2
  have h2j : (2 ^ j : ℝ) ≤ (2 ^ d : ℝ) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have h1 : Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))) ≤
      Real.pi * (2 ^ j : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ)) := calc
    Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
        ≤ Real.pi * (2 ^ j : ℝ) * (subBlockCount ε i : ℝ) *
            (1 / (10 * (d : ℝ) * (2 ^ d : ℝ) * (subBlockCount ε i : ℝ))) := by gcongr
    _ = Real.pi * (2 ^ j : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ)) := by field_simp
  have h2 : Real.pi * (2 ^ j : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ)) ≤ Real.pi / (10 * (d : ℝ)) := calc
    Real.pi * (2 ^ j : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ))
        ≤ Real.pi * (2 ^ d : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ)) := by gcongr
    _ = Real.pi / (10 * (d : ℝ)) := by field_simp
  have hdiv_le : Real.pi / (10 * (d : ℝ)) ≤ Real.pi / 10 := by gcongr; linarith
  exact ⟨h1, h2, by linarith [Real.pi_pos, h1.trans h2]⟩

/-- Smallness bound `s_{a,m,i} ≤ 1 / (10 d)` (`\label{saim}`) whenever `1 ≤ d`, `1 ≤ i`,
`m ≤ subBlockCount ε i`, and `a / 2^{R^{i-1}} ≤ 2^{-h_i}`. -/
theorem cosSlowSample_le {d R a m i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hi : 1 ≤ i)
    (hm2 : m ≤ subBlockCount ε i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    cosSlowSample d R a m i ≤ 1 / (10 * (d : ℝ)) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [cosSlowSample_def, slowCosWeight_def]
  have hterm (j : ℕ) (hj : j ∈ Finset.range d) :
      (Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))))) ^ 2 ≤
        Real.pi ^ 2 / (100 * (d : ℝ) ^ 2) := by
    obtain ⟨h1, h2, _⟩ :=
      slow_arg_le_div_ten_d hd hi hm2 ha_le (Nat.le_of_lt (Finset.mem_range.mp hj))
    exact Real.sin_sq_le_sq.trans
      ((pow_le_pow_left₀ (by positivity) (h1.trans h2) 2).trans_eq (by ring))
  have hpi_sq : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2; have := Real.pi_pos.le; nlinarith
  calc
    ∑ j ∈ Finset.range d,
        (Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))))) ^ 2
        ≤ ∑ _j ∈ Finset.range d, Real.pi ^ 2 / (100 * (d : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = Real.pi ^ 2 / (100 * (d : ℝ)) := by simp; field_simp
    _ ≤ 10 / (100 * (d : ℝ)) := by gcongr
    _ = 1 / (10 * (d : ℝ)) := by ring

/-- Nonnegativity `0 ≤ t_{a,m,i}` on `[0, 2^{-h_i}]` (`1 ≤ d`, `1 ≤ i`, `m ≤ subBlockCount ε i`,
`a / 2^{R^{i-1}} ≤ 2^{-h_i}`), since every harmonic argument lies in `[0, π / 5] ⊆ [0, π]`. -/
theorem sinSlowSample_nonneg {d R a m i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hi : 1 ≤ i)
    (hm2 : m ≤ subBlockCount ε i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    0 ≤ sinSlowSample d R a m i := by
  rw [sinSlowSample_def, slowSinWeight_def]
  exact Finset.sum_nonneg fun j hj ↦ Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (slow_arg_le_div_ten_d hd hi hm2 ha_le (Nat.le_of_lt (Finset.mem_range.mp hj))).2.2.le

/-- Smallness bound `t_{a,m,i} ≤ π / (5 d)` whenever `1 ≤ d`, `1 ≤ i`, `m ≤ subBlockCount ε i`,
and `a / 2^{R^{i-1}} ≤ 2^{-h_i}`. -/
theorem sinSlowSample_le {d R a m i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hi : 1 ≤ i)
    (hm2 : m ≤ subBlockCount ε i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    sinSlowSample d R a m i ≤ Real.pi / (5 * (d : ℝ)) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [sinSlowSample_def, slowSinWeight_def]
  have hterm (j : ℕ) (hj : j ∈ Finset.range d) :
      Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))) ≤
        2 * Real.pi * (2 ^ j : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ)) := by
    obtain ⟨h1, _, _⟩ :=
      slow_arg_le_div_ten_d hd hi hm2 ha_le (Nat.le_of_lt (Finset.mem_range.mp hj))
    have habs :
        |2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))| =
          2 * (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))) := by
      rw [abs_of_nonneg (by positivity)]; ring
    exact (le_abs_self _).trans ((Real.abs_sin_le_abs.trans_eq habs).trans
      ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq (by ring)))
  calc
    ∑ j ∈ Finset.range d,
        Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))))
        ≤ ∑ j ∈ Finset.range d, 2 * Real.pi * (2 ^ j : ℝ) / (10 * (d : ℝ) * (2 ^ d : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = 2 * Real.pi / (10 * (d : ℝ) * (2 ^ d : ℝ)) * ∑ j ∈ Finset.range d, (2 ^ j : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * Real.pi / (10 * (d : ℝ) * (2 ^ d : ℝ)) * (2 ^ d : ℝ) := by
          gcongr; exact sum_range_two_pow_le_two_pow d
    _ = Real.pi / (5 * (d : ℝ)) := by field_simp; ring

/-- Strict positivity `0 < s_{a,m,i}` for `1 ≤ d`, `1 ≤ a`, `1 ≤ m ≤ subBlockCount ε i`, `1 ≤ i`,
and `a / 2^{R^{i-1}} ≤ 2^{-h_i}` (isolating the `a = 0` vanishing boundary). -/
theorem cosSlowSample_pos_of_pos {d R a m i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (ha : 1 ≤ a)
    (hm1 : 1 ≤ m) (hm2 : m ≤ subBlockCount ε i) (hi : 1 ≤ i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    0 < cosSlowSample d R a m i := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hpos : 0 < Real.pi * (2 ^ (0 : ℕ) : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))) := by
    positivity
  have hlt := (slow_arg_le_div_ten_d hd hi hm2 ha_le (Nat.zero_le d)).2.2
  have h2 : 2 * Real.pi * (2 ^ (0 : ℕ) : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1))) =
      2 * (Real.pi * (2 ^ (0 : ℕ) : ℝ) * (m : ℝ) * ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))) := by ring
  rw [cosSlowSample_def, slowCosWeight_def]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_range.mpr hd,
    pow_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)) 2⟩

/-- Strict positivity `0 < t_{a,m,i}` for `1 ≤ d`, `1 ≤ a`, `1 ≤ m ≤ subBlockCount ε i`, `1 ≤ i`,
and `a / 2^{R^{i-1}} ≤ 2^{-h_i}` (isolating the `a = 0` vanishing boundary). -/
theorem sinSlowSample_pos_of_pos {d R a m i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (ha : 1 ≤ a)
    (hm1 : 1 ≤ m) (hm2 : m ≤ subBlockCount ε i) (hi : 1 ≤ i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    0 < sinSlowSample d R a m i := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  rw [sinSlowSample_def, slowSinWeight_def]
  exact Finset.sum_pos'
    (fun j hj ↦ Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (slow_arg_le_div_ten_d hd hi hm2 ha_le (Nat.le_of_lt (Finset.mem_range.mp hj))).2.2.le)
    ⟨0, Finset.mem_range.mpr hd, Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (slow_arg_le_div_ten_d hd hi hm2 ha_le (Nat.zero_le d)).2.2⟩

private lemma sum_card_subBlock_eq_pow (R : ℕ) (ε : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), (subBlock R ε i m).card = R ^ i := by
  rw [← Finset.card_biUnion ((pairwiseDisjoint_subBlock R ε i).subset (Set.subset_univ _)),
    biUnion_Icc_subBlock R ε hi, card_block R hi]

private lemma sqrt_sum_card_mul_sq_pos {R i : ℕ} (hR : 1 ≤ R) (ε : ℝ) (hi : 1 ≤ i) (w : ℕ → ℝ)
    (hw : ∀ m, 1 ≤ m → m ≤ subBlockCount ε i → 0 < w m) :
    0 < Real.sqrt
      (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2) := by
  have hex : ∃ m ∈ Finset.Icc 1 (subBlockCount ε i), 0 < (subBlock R ε i m).card := by
    by_contra hall; push Not at hall
    exact (Nat.pow_pos hR).ne' (sum_card_subBlock_eq_pow R ε hi ▸
      Finset.sum_eq_zero fun m hm ↦ Nat.le_zero.mp (hall m hm))
  obtain ⟨m, hm, hcard⟩ := hex
  have hw_pos := hw m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  have hcardR : (0 : ℝ) < ((subBlock R ε i m).card : ℝ) := Nat.cast_pos.mpr hcard
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨m, hm, by positivity⟩)

/-- Positivity `0 < S_{a,i}` (`1 ≤ d`, `1 ≤ R`, `1 ≤ a`, `1 ≤ i`, `a / 2^{R^{i-1}} ≤ 2^{-h_i}`). -/
theorem cosWeightNorm_pos {d R a i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 1 ≤ R) (ha : 1 ≤ a) (hi : 1 ≤ i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    0 < cosWeightNorm d R ε a i :=
  sqrt_sum_card_mul_sq_pos hR ε hi _ fun _ hm1 hm2 ↦ cosSlowSample_pos_of_pos hd ha hm1 hm2 hi ha_le

/-- Positivity `0 < T_{a,i}` (`1 ≤ d`, `1 ≤ R`, `1 ≤ a`, `1 ≤ i`, `a / 2^{R^{i-1}} ≤ 2^{-h_i}`). -/
theorem sinWeightNorm_pos {d R a i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 1 ≤ R) (ha : 1 ≤ a) (hi : 1 ≤ i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    0 < sinWeightNorm d R ε a i :=
  sqrt_sum_card_mul_sq_pos hR ε hi _ fun _ hm1 hm2 ↦ sinSlowSample_pos_of_pos hd ha hm1 hm2 hi ha_le

private lemma sqrt_sum_card_mul_sq_le (R : ℕ) (ε : ℝ) {i : ℕ} (hi : 1 ≤ i) (w : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ m, m ≤ subBlockCount ε i → 0 ≤ w m ∧ w m ≤ B) :
    Real.sqrt
        (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2) ≤
      B * (R : ℝ) ^ ((i : ℝ) / 2) := by
  have hsum_card :
      ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) = (R : ℝ) ^ i := by
    exact_mod_cast sum_card_subBlock_eq_pow R ε hi
  have hsum_le :
      ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2 ≤
        (R : ℝ) ^ i * B ^ 2 :=
    (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hw m (Finset.mem_Icc.mp hm).2).1 (hw m (Finset.mem_Icc.mp hm).2).2 2)
      (Nat.cast_nonneg _)).trans_eq (by rw [← Finset.sum_mul, hsum_card])
  have hsqrt_pow : Real.sqrt ((R : ℝ) ^ i) = (R : ℝ) ^ ((i : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (R : ℝ) i, ← Real.rpow_mul (Nat.cast_nonneg R)]
    congr 1; ring
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq
    (by rw [Real.sqrt_mul (by positivity), hsqrt_pow, Real.sqrt_sq hB, mul_comm])

/-- Euclidean norm bound `S_{a,i} ≤ R^{i / 2} / (10 d)` (`1 ≤ d`, `1 ≤ i`,
`a / 2^{R^{i-1}} ≤ 2^{-h_i}`). -/
theorem cosWeightNorm_le {d i : ℕ} (hd : 1 ≤ d) (R : ℕ) (ε : ℝ) (a : ℕ) (hi : 1 ≤ i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    cosWeightNorm d R ε a i ≤ (R : ℝ) ^ ((i : ℝ) / 2) / (10 * (d : ℝ)) :=
  (sqrt_sum_card_mul_sq_le R ε hi _ (by positivity) fun m hm2 ↦
    ⟨cosSlowSample_nonneg d R a m i, cosSlowSample_le hd hi hm2 ha_le⟩).trans_eq (by ring)

/-- Euclidean norm bound `T_{a,i} ≤ (π / (5 d)) R^{i / 2}` (`1 ≤ d`, `1 ≤ i`,
`a / 2^{R^{i-1}} ≤ 2^{-h_i}`). -/
theorem sinWeightNorm_le {d i : ℕ} (hd : 1 ≤ d) (R : ℕ) (ε : ℝ) (a : ℕ) (hi : 1 ≤ i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    sinWeightNorm d R ε a i ≤ (Real.pi / (5 * (d : ℝ))) * (R : ℝ) ^ ((i : ℝ) / 2) :=
  sqrt_sum_card_mul_sq_le R ε hi _ (by positivity) fun m hm2 ↦
    ⟨sinSlowSample_nonneg hd hi hm2 ha_le, sinSlowSample_le hd hi hm2 ha_le⟩

private lemma sum_sample_eq_sqrt_mul {R : ℕ} (hR : 2 ≤ R) (ε : ℝ) (i : ℕ) (w f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), w m * ∑ k ∈ subBlock R ε i m, f k =
      Real.sqrt
        (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2) *
      ∑ k ∈ block R i,
        (w (subBlockIndex R ε k) /
          Real.sqrt (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
            ((subBlock R ε i m).card : ℝ) * (w m) ^ 2)) * f k := by
  set S := Real.sqrt
    (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2)
  by_cases hS : S = 0
  · rw [hS, zero_mul]
    have hsum0 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ by positivity)).mp hS
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum0
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rcases mul_eq_zero.mp (hall m hm) with hcard0 | hsq0
    · simp [Finset.card_eq_zero.mp (by exact_mod_cast hcard0 : (subBlock R ε i m).card = 0)]
    · simp [sq_eq_zero_iff.mp hsq0]
  · rw [sum_block_subBlockIndex_eq_sum_subBlock hR ε i (fun k m ↦ (w m / S) * f k),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hS]

/-- Factoring identity `∑_{m=1}^{M(i)} s_{a,m,i} ∑_{k ∈ Δ_i^{(m)}} f k =
S_{a,i} ∑_{k ∈ Δ_i} λ_k f k` for `2 ≤ R` (holding unconditionally across all `a : ℕ`, including
`a = 0`). -/
theorem sum_cosSlowSample_eq_cosWeightNorm_mul (d : ℕ) {R : ℕ} (hR : 2 ≤ R) (ε : ℝ) (a i : ℕ)
    (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
        cosSlowSample d R a m i * ∑ k ∈ subBlock R ε i m, f k =
      cosWeightNorm d R ε a i * ∑ k ∈ block R i, cosNormWeight d R ε a i k * f k :=
  sum_sample_eq_sqrt_mul hR ε i (fun m ↦ cosSlowSample d R a m i) f

/-- Factoring identity `∑_{m=1}^{M(i)} t_{a,m,i} ∑_{k ∈ Δ_i^{(m)}} f k =
T_{a,i} ∑_{k ∈ Δ_i} μ_k f k` for `2 ≤ R` (holding unconditionally across all `a : ℕ`, including
`a = 0`). -/
theorem sum_sinSlowSample_eq_sinWeightNorm_mul (d : ℕ) {R : ℕ} (hR : 2 ≤ R) (ε : ℝ) (a i : ℕ)
    (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
        sinSlowSample d R a m i * ∑ k ∈ subBlock R ε i m, f k =
      sinWeightNorm d R ε a i * ∑ k ∈ block R i, sinNormWeight d R ε a i k * f k :=
  sum_sample_eq_sqrt_mul hR ε i (fun m ↦ sinSlowSample d R a m i) f

private lemma sum_sq_div_sqrt_eq_one {R i : ℕ} (hR : 2 ≤ R) (ε : ℝ) (w : ℕ → ℝ)
    (hpos : 0 < Real.sqrt
      (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2)) :
    ∑ k ∈ block R i,
      (w (subBlockIndex R ε k) /
        Real.sqrt (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          ((subBlock R ε i m).card : ℝ) * (w m) ^ 2)) ^ 2 = 1 := by
  set S := Real.sqrt
    (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2)
  rw [sum_block_subBlockIndex_eq_sum_subBlock hR ε i (fun _k m ↦ (w m / S) ^ 2)]
  have hinner (m : ℕ) :
      ∑ _k ∈ subBlock R ε i m, (w m / S) ^ 2 =
        (((subBlock R ε i m).card : ℝ) * (w m) ^ 2) / S ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, div_pow, mul_div_assoc]
  simp_rw [hinner, ← Finset.sum_div]
  have hsq : S ^ 2 =
      ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [← hsq, div_self (pow_ne_zero 2 hpos.ne')]

/-- Unit `ℓ²`-norm identity `∑_{k ∈ Δ_i} λ_k^2 = 1` for `1 ≤ d`, `2 ≤ R`, `1 ≤ a`, `1 ≤ i`, and
`a / 2^{R^{i-1}} ≤ 2^{-h_i}`. -/
theorem sum_sq_cosNormWeight_eq_one {d R a i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (ha : 1 ≤ a) (hi : 1 ≤ i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    ∑ k ∈ block R i, (cosNormWeight d R ε a i k) ^ 2 = 1 :=
  sum_sq_div_sqrt_eq_one hR ε _ (cosWeightNorm_pos hd (by omega) ha hi ha_le)

/-- Unit `ℓ²`-norm identity `∑_{k ∈ Δ_i} μ_k^2 = 1` for `1 ≤ d`, `2 ≤ R`, `1 ≤ a`, `1 ≤ i`, and
`a / 2^{R^{i-1}} ≤ 2^{-h_i}`. -/
theorem sum_sq_sinNormWeight_eq_one {d R a i : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (ha : 1 ≤ a) (hi : 1 ≤ i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    ∑ k ∈ block R i, (sinNormWeight d R ε a i k) ^ 2 = 1 :=
  sum_sq_div_sqrt_eq_one hR ε _ (sinWeightNorm_pos hd (by omega) ha hi ha_le)

/-- Nonnegativity of `cosNormWeight` for all parameters. -/
theorem cosNormWeight_nonneg (d R : ℕ) (ε : ℝ) (a i k : ℕ) : 0 ≤ cosNormWeight d R ε a i k :=
  div_nonneg (cosSlowSample_nonneg d R a _ i) (cosWeightNorm_nonneg d R ε a i)

/-- Nonnegativity of `sinNormWeight` on `block R i` when `1 ≤ d`, `2 ≤ R`, and
`a / 2^{R^{i-1}} ≤ 2^{-h_i}`. -/
theorem sinNormWeight_nonneg {d R a i k : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hk : k ∈ block R i)
    (ha_le : (a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ))) :
    0 ≤ sinNormWeight d R ε a i k := by
  have hi : 1 ≤ i := (mem_block_iff.mp hk).1
  have hm2 : subBlockIndex R ε k ≤ subBlockCount ε i := by
    simpa [blockIndex_eq_of_mem_block hR hk] using
      (subBlockIndex_bounds hR ε (one_le_of_mem_block hk)).2
  exact div_nonneg (sinSlowSample_nonneg hd hi hm2 ha_le) (sinWeightNorm_nonneg d R ε a i)

private lemma abs_sample_div_norm_le_sqrt_div {R i k : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hk : k ∈ block R i) (w : ℕ → ℝ) :
    |w (subBlockIndex R ε k) /
        Real.sqrt
          (∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) * (w m) ^ 2)| ≤
      Real.sqrt ((subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ))) := by
  have hi : 1 ≤ i := (mem_block_iff.mp hk).1
  set m : ℕ := subBlockIndex R ε k
  have hm_bounds : 1 ≤ m ∧ m ≤ subBlockCount ε i := by
    simpa [m, blockIndex_eq_of_mem_block hR hk] using
      subBlockIndex_bounds hR ε (one_le_of_mem_block hk)
  have hM_pos : (0 : ℝ) < (subBlockCount ε i : ℝ) := Nat.cast_pos.mpr (one_le_subBlockCount ε hi)
  have hsub_pos : 0 < (R : ℝ) ^ i - (subBlockCount ε i : ℝ) := by
    have hlt : (subBlockCount ε i : ℝ) < (R : ℝ) ^ i := by
      exact_mod_cast subBlockCount_lt_pow hR hε0 hi
    linarith
  have hcard_ge :
      ((R : ℝ) ^ i - (subBlockCount ε i : ℝ)) / (subBlockCount ε i : ℝ) ≤
        ((subBlock R ε i m).card : ℝ) := by
    have habs := (abs_le.mp (abs_card_subBlock_sub_div_le_one R hi hm_bounds.1 hm_bounds.2)).1
    have hrew : (R : ℝ) ^ i / (subBlockCount ε i : ℝ) - 1 =
        ((R : ℝ) ^ i - (subBlockCount ε i : ℝ)) / (subBlockCount ε i : ℝ) := by field_simp
    linarith
  have hcard_pos : 0 < ((subBlock R ε i m).card : ℝ) :=
    lt_of_lt_of_le (div_pos hsub_pos hM_pos) hcard_ge
  by_cases hw : w m = 0
  · simp only [hw, zero_div, abs_zero]; positivity
  · have hw_abs : 0 < |w m| := abs_pos.mpr hw
    let term : ℕ → ℝ := fun m' ↦ ((subBlock R ε i m').card : ℝ) * (w m') ^ 2
    have hsingle : term m ≤ ∑ m' ∈ Finset.Icc 1 (subBlockCount ε i), term m' :=
      Finset.single_le_sum (fun m' _ ↦ by dsimp [term]; positivity) (Finset.mem_Icc.mpr hm_bounds)
    have hnorm_ge :
        Real.sqrt ((subBlock R ε i m).card : ℝ) * |w m| ≤
          Real.sqrt (∑ m' ∈ Finset.Icc 1 (subBlockCount ε i), term m') :=
      (by dsimp [term]; rw [Real.sqrt_mul hcard_pos.le, Real.sqrt_sq_eq_abs] :
        Real.sqrt ((subBlock R ε i m).card : ℝ) * |w m| = Real.sqrt (term m)).trans_le
        (Real.sqrt_le_sqrt hsingle)
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      |w m| / Real.sqrt (∑ m' ∈ Finset.Icc 1 (subBlockCount ε i), term m')
          ≤ |w m| / (Real.sqrt ((subBlock R ε i m).card : ℝ) * |w m|) :=
            div_le_div_of_nonneg_left hw_abs.le (by positivity) hnorm_ge
      _ = 1 / Real.sqrt ((subBlock R ε i m).card : ℝ) := by field_simp [hw_abs.ne']
      _ ≤ 1 / Real.sqrt (((R : ℝ) ^ i - (subBlockCount ε i : ℝ)) / (subBlockCount ε i : ℝ)) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr (div_pos hsub_pos hM_pos))
              (Real.sqrt_le_sqrt hcard_ge)
      _ = Real.sqrt ((subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ))) := by
            rw [Real.sqrt_div hsub_pos.le, one_div_div, ← Real.sqrt_div hM_pos.le]

/-- Uniform absolute max-weight estimate
`|λ_k| ≤ √(M(i) / (R^i - M(i)))` (`\label{lambda_size}`) for all `k ∈ block R i` (`2 ≤ R`,
`0 ≤ ε`). -/
theorem abs_cosNormWeight_le_sqrt_div (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (a : ℕ) {i k : ℕ} (hk : k ∈ block R i) :
    |cosNormWeight d R ε a i k| ≤
      Real.sqrt ((subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ))) :=
  abs_sample_div_norm_le_sqrt_div hR hε0 hk (fun m ↦ cosSlowSample d R a m i)

/-- Max-weight estimate `λ_k ≤ √(M(i) / (R^i - M(i)))` (`\label{lambda_size}`) for all
`k ∈ block R i` (`2 ≤ R`, `0 ≤ ε`). -/
theorem cosNormWeight_le_sqrt_div (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (a : ℕ) {i k : ℕ} (hk : k ∈ block R i) :
    cosNormWeight d R ε a i k ≤
      Real.sqrt ((subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ))) :=
  (le_abs_self _).trans (abs_cosNormWeight_le_sqrt_div d hR hε0 a hk)

/-- Uniform absolute max-weight estimate
`|μ_k| ≤ √(M(i) / (R^i - M(i)))` for all `k ∈ block R i` (`2 ≤ R`, `0 ≤ ε`). -/
theorem abs_sinNormWeight_le_sqrt_div (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (a : ℕ) {i k : ℕ} (hk : k ∈ block R i) :
    |sinNormWeight d R ε a i k| ≤
      Real.sqrt ((subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ))) :=
  abs_sample_div_norm_le_sqrt_div hR hε0 hk (fun m ↦ sinSlowSample d R a m i)

/-- Max-weight estimate `μ_k ≤ √(M(i) / (R^i - M(i)))` for all `k ∈ block R i` (`2 ≤ R`,
`0 ≤ ε`). -/
theorem sinNormWeight_le_sqrt_div (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (a : ℕ) {i k : ℕ} (hk : k ∈ block R i) :
    sinNormWeight d R ε a i k ≤
      Real.sqrt ((subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ))) :=
  (le_abs_self _).trans (abs_sinNormWeight_le_sqrt_div d hR hε0 a hk)

private lemma two_mul_le_two_pow {i : ℕ} (hi : 1 ≤ i) : 2 * i ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    rw [pow_succ']; omega

private lemma six_mul_succ_le_two_pow {m : ℕ} (hm : 6 ≤ m) : 6 * (m + 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 6 ≤ 2 ^ k := le_trans (by omega : 6 ≤ 6 * (k + 1)) ih
    rw [pow_succ']; omega

private lemma sqrt_subBlockCount_div_le_rpow {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {i : ℕ} (hi : 18 ≤ i) :
    Real.sqrt ((subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ))) ≤
      (R : ℝ) ^ (-(i : ℝ) / 3) := by
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 18) hi
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  set m : ℕ := i / 3
  have h2i_nat : 2 * i ≤ R ^ m :=
    ((by dsimp [m]; omega : 2 * i ≤ 6 * (m + 1)).trans
      (six_mul_succ_le_two_pow (by dsimp [m]; omega))).trans (Nat.pow_le_pow_left hR m)
  have hm_le : (m : ℝ) ≤ (i : ℝ) / 3 := by
    have h3mR : 3 * (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.mul_div_le i 3
    linarith
  have h2i_rpow : 2 * (i : ℝ) ≤ (R : ℝ) ^ ((i : ℝ) / 3) := calc
    2 * (i : ℝ) ≤ (R : ℝ) ^ m := by exact_mod_cast h2i_nat
    _ = (R : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (R : ℝ) ^ ((i : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hR_ge1 hm_le
  have hM_le_i : (subBlockCount ε i : ℝ) ≤ (i : ℝ) := by
    exact_mod_cast subBlockCount_le_self hε0 hi1
  have h2i_pow : 2 * (i : ℝ) ≤ (R : ℝ) ^ i := by
    exact_mod_cast (two_mul_le_two_pow hi1).trans (Nat.pow_le_pow_left hR i)
  have hdenom_ge : (R : ℝ) ^ i / 2 ≤ (R : ℝ) ^ i - (subBlockCount ε i : ℝ) := by linarith
  have hquot :
      (subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ)) ≤
        ((R : ℝ) ^ (-(i : ℝ) / 3)) ^ 2 := calc
    (subBlockCount ε i : ℝ) / ((R : ℝ) ^ i - (subBlockCount ε i : ℝ))
        ≤ (i : ℝ) / ((R : ℝ) ^ i / 2) :=
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdenom_ge).trans
            (div_le_div_of_nonneg_right hM_le_i (by positivity))
    _ = 2 * (i : ℝ) / (R : ℝ) ^ i := by ring
    _ ≤ (R : ℝ) ^ ((i : ℝ) / 3) / (R : ℝ) ^ (i : ℝ) := by
          rw [Real.rpow_natCast]; exact div_le_div_of_nonneg_right h2i_rpow (by positivity)
    _ = (R : ℝ) ^ ((i : ℝ) / 3 - (i : ℝ)) := (Real.rpow_sub hR_pos _ _).symm
    _ = ((R : ℝ) ^ (-(i : ℝ) / 3)) ^ 2 := by
          rw [← Real.rpow_natCast ((R : ℝ) ^ _), ← Real.rpow_mul hR_pos.le]
          congr 1; push_cast; ring
  exact (Real.sqrt_le_sqrt hquot).trans_eq (Real.sqrt_sq (Real.rpow_nonneg hR_pos.le _))

/-- Asymptotic uniform max-weight bound `|λ_k| ≤ R^{-i / 3}` (`\label{lambda_size}`): for `2 ≤ R`
and `0 ≤ ε`, eventually in `i`, `|cosNormWeight d R ε a i k| ≤ R^{-i / 3}` holds uniformly across
all `d, a : ℕ` and `k ∈ block R i`. -/
theorem eventually_cosNormWeight_le_rpow {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in Filter.atTop, ∀ (d a : ℕ), ∀ k ∈ block R i,
      |cosNormWeight d R ε a i k| ≤ (R : ℝ) ^ (-(i : ℝ) / 3) := by
  filter_upwards [Filter.eventually_ge_atTop 18] with i hi d a k hk
  exact (abs_cosNormWeight_le_sqrt_div d hR hε0 a hk).trans
    (sqrt_subBlockCount_div_le_rpow hR hε0 hi)

/-- Asymptotic uniform sine max-weight bound `|μ_k| ≤ R^{-i / 3}`: for `2 ≤ R` and `0 ≤ ε`,
eventually in `i`, `|sinNormWeight d R ε a i k| ≤ R^{-i / 3}` holds uniformly across all
`d, a : ℕ` and `k ∈ block R i`. -/
theorem eventually_sinNormWeight_le_rpow {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in Filter.atTop, ∀ (d a : ℕ), ∀ k ∈ block R i,
      |sinNormWeight d R ε a i k| ≤ (R : ℝ) ^ (-(i : ℝ) / 3) := by
  filter_upwards [Filter.eventually_ge_atTop 18] with i hi d a k hk
  exact (abs_sinNormWeight_le_sqrt_div d hR hε0 a hk).trans
    (sqrt_subBlockCount_div_le_rpow hR hε0 hi)

private lemma abs_sum_sub_mul_trig_le (R : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) {i : ℕ} (hi : 1 ≤ i)
    (δ g : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L) (hδ : ∀ m, |δ m| ≤ L * (m : ℝ))
    (hg : ∀ k, |g k| ≤ 1) :
    |∑ m ∈ Finset.Icc 1 (subBlockCount ε i), δ m * ∑ k ∈ subBlock R ε i m, g k| ≤
      (R : ℝ) ^ i * L * (i : ℝ) := by
  have hM_le : subBlockCount ε i ≤ i := subBlockCount_le_self hε0 hi
  have hsum_card :
      ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ((subBlock R ε i m).card : ℝ) = (R : ℝ) ^ i := by
    exact_mod_cast sum_card_subBlock_eq_pow R ε hi
  have hterm (m : ℕ) (hm : m ∈ Finset.Icc 1 (subBlockCount ε i)) :
      |δ m * ∑ k ∈ subBlock R ε i m, g k| ≤ ((subBlock R ε i m).card : ℝ) * (L * (i : ℝ)) := by
    have hmR : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2.trans hM_le
    have hg_le : |∑ k ∈ subBlock R ε i m, g k| ≤ ((subBlock R ε i m).card : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hg k).trans_eq (by simp))
    rw [abs_mul, mul_comm ((subBlock R ε i m).card : ℝ)]
    exact mul_le_mul ((hδ m).trans (mul_le_mul_of_nonneg_left hmR hL)) hg_le (abs_nonneg _)
      (by positivity)
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_eq
    (by rw [← Finset.sum_mul, hsum_card]; ring)

/-- Explicit dyadic-cell discretization error bound for the repaired factor-`2` cosine-squared
defect sum: for `0 ≤ ε`, `1 ≤ i`, and `x ∈ [a / 2^{R^{i-1}}, (a + 1) / 2^{R^{i-1}}]`, the total
error is at most `R^i 2^{d+1} π i / 2^{R^{i-1}}`. -/
theorem abs_two_mul_cos_discretization_error_le (d R a : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
      (((a : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1)))) :
    |2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
        (slowCosWeight d m x - cosSlowSample d R a m i) *
          ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)| ≤
      (R : ℝ) ^ i * (2 ^ (d + 1) : ℝ) * Real.pi * (i : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) := by
  rw [abs_mul, abs_of_pos two_pos]
  have h1 := abs_sum_sub_mul_trig_le R hε0 hi
    (fun m ↦ slowCosWeight d m x - cosSlowSample d R a m i)
    (fun k ↦ Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x))
    (L := (2 ^ d : ℝ) * Real.pi / (2 : ℝ) ^ (R ^ (i - 1))) (by positivity)
    (fun m ↦ (abs_slowCosWeight_sub_cosSlowSample_le d R a m i hx).trans_eq (by ring))
    (fun _ ↦ Real.abs_cos_le_one _)
  refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq ?_
  rw [pow_succ']
  ring

/-- Explicit dyadic-cell discretization error bound for the sine defect sum: for `0 ≤ ε`, `1 ≤ i`,
and `x ∈ [a / 2^{R^{i-1}}, (a + 1) / 2^{R^{i-1}}]`, the total error is at most
`R^i 2^{d+1} π i / 2^{R^{i-1}}`. -/
theorem abs_sin_discretization_error_le (d R a : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
      (((a : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1)))) :
    |∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
        (slowSinWeight d m x - sinSlowSample d R a m i) *
          ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)| ≤
      (R : ℝ) ^ i * (2 ^ (d + 1) : ℝ) * Real.pi * (i : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) := by
  refine (abs_sum_sub_mul_trig_le R hε0 hi
    (fun m ↦ slowSinWeight d m x - sinSlowSample d R a m i)
    (fun k ↦ Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x))
    (L := (2 ^ (d + 1) : ℝ) * Real.pi / (2 : ℝ) ^ (R ^ (i - 1))) (by positivity)
    (fun m ↦ (abs_slowSinWeight_sub_sinSlowSample_le d R a m i hx).trans_eq (by ring))
    (fun _ ↦ Real.abs_sin_le_one _)).trans_eq ?_
  ring

private lemma cube_le_two_pow_of_ten_le {K : ℕ} (hK : 10 ≤ K) : K ^ 3 ≤ 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have h1 : 3 * n + 1 ≤ n ^ 2 := by nlinarith
      have h2 : 3 * n ^ 2 + (3 * n + 1) ≤ 4 * n ^ 2 := by linarith
      have h3 : 4 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega : 4 ≤ n)
      calc
        (n + 1) ^ 3 = n ^ 3 + (3 * n ^ 2 + (3 * n + 1)) := by ring
        _ ≤ n ^ 3 + n * n ^ 2 := Nat.add_le_add_left (h2.trans h3) _
        _ = 2 * n ^ 3 := by ring
    exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 n).symm)

private lemma eventually_discretization_bound_le_one (d : ℕ) {R : ℕ} (hR : 2 ≤ R) :
    ∀ᶠ i : ℕ in Filter.atTop,
      (R : ℝ) ^ i * (2 ^ (d + 1) : ℝ) * Real.pi * (i : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ 1 := by
  set C : ℕ := 4 * R * 2 ^ (d + 1)
  filter_upwards [Filter.eventually_ge_atTop (max 10 C)] with i hi
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 10) ((le_max_left 10 C).trans hi)
  set K : ℕ := R ^ (i - 1)
  have hK_ge_i : i ≤ K := self_le_pow_sub_one hR hi1
  have hK10 : 10 ≤ K := ((le_max_left 10 C).trans hi).trans hK_ge_i
  have hKC : C ≤ K := ((le_max_right 10 C).trans hi).trans hK_ge_i
  have hpow_i : R ^ i = R * K := by conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
  have hnat : C * K * i ≤ 2 ^ K := calc
    C * K * i ≤ K * K * K := Nat.mul_le_mul (Nat.mul_le_mul_right K hKC) hK_ge_i
    _ = K ^ 3 := by ring
    _ ≤ 2 ^ K := cube_le_two_pow_of_ten_le hK10
  rw [div_le_one (by positivity)]
  calc
    (R : ℝ) ^ i * (2 ^ (d + 1) : ℝ) * Real.pi * (i : ℝ)
        ≤ (R : ℝ) ^ i * (2 ^ (d + 1) : ℝ) * 4 * (i : ℝ) := by gcongr; exact Real.pi_le_four
    _ = ((C * K * i : ℕ) : ℝ) := by
          rw [show (R : ℝ) ^ i = ((R ^ i : ℕ) : ℝ) by norm_cast, hpow_i]
          dsimp [C]; push_cast; ring
    _ ≤ (2 : ℝ) ^ K := by exact_mod_cast hnat

/-- Uniform dyadic-cell discretization bound (`≤ 1`) for the repaired factor-`2` cosine-squared
defect sum: for `2 ≤ R` and `0 ≤ ε`, eventually in `i`, for every `a : ℕ` and
`x ∈ [a / 2^{R^{i-1}}, (a + 1) / 2^{R^{i-1}}]`, the discretization error is at most `1`. -/
theorem eventually_cos_discretization_error_le_one (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in Filter.atTop, ∀ (a : ℕ) {x : ℝ},
      x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
        (((a : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1))) →
      |2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          (slowCosWeight d m x - cosSlowSample d R a m i) *
            ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)| ≤ 1 := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_discretization_bound_le_one d hR] with i hi hbound a _ hx
  exact (abs_two_mul_cos_discretization_error_le d R a hε0 hi hx).trans hbound

/-- Uniform dyadic-cell discretization bound (`≤ 1`) for the sine defect sum: for `2 ≤ R` and
`0 ≤ ε`, eventually in `i`, for every `a : ℕ` and `x ∈ [a / 2^{R^{i-1}}, (a + 1) / 2^{R^{i-1}}]`,
the discretization error is at most `1`. -/
theorem eventually_sin_discretization_error_le_one (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in Filter.atTop, ∀ (a : ℕ) {x : ℝ},
      x ∈ Set.Icc ((a : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
        (((a : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1))) →
      |∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          (slowSinWeight d m x - sinSlowSample d R a m i) *
            ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)| ≤ 1 := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_discretization_bound_le_one d hR] with i hi hbound a _ hx
  exact (abs_sin_discretization_error_le d R a hε0 hi hx).trans hbound

/-! ### Active concrete witness (`ε = 1 / 2`, `R = chooseR (1 / 2)`, `d = chooseD (1 / 2) 1`) -/

/-- Concrete active witness on the constructed parameters `ε = 1 / 2`, `R = chooseR ε`,
`d = chooseD ε 1` exhibiting a large block index `i ≥ 1` where `cutoffExp d ε i < R ^ (i - 1)`,
`a = 1` satisfies `(a + 1) / 2^{R^{i-1}} ≤ 2^{-h_i}`, both norms `cosWeightNorm` and
`sinWeightNorm` are strictly positive with unit `ℓ²`-normalized weights bounded by `R^{-i / 3}`,
and both discretization errors on `[1 / 2^{R^{i-1}}, 2 / 2^{R^{i-1}}]` are at most `1`. -/
theorem exists_shiftDecomposition_witness_half :
    let ε : ℝ := 1 / 2
    let R : ℕ := chooseR ε
    let d : ℕ := chooseD ε 1
    ∃ i : ℕ, 1 ≤ i ∧
      cutoffExp d ε i < R ^ (i - 1) ∧
      (i : ℝ) ^ (-1 + 5 * ε / 6) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) ∧
      (((1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) ∧
      0 < cosWeightNorm d R ε 1 i ∧
      0 < sinWeightNorm d R ε 1 i ∧
      ∑ k ∈ block R i, (cosNormWeight d R ε 1 i k) ^ 2 = 1 ∧
      ∑ k ∈ block R i, (sinNormWeight d R ε 1 i k) ^ 2 = 1 ∧
      (∀ k ∈ block R i,
        |cosNormWeight d R ε 1 i k| ≤ (R : ℝ) ^ (-(i : ℝ) / 3) ∧
        |sinNormWeight d R ε 1 i k| ≤ (R : ℝ) ^ (-(i : ℝ) / 3)) ∧
      (∀ x ∈ Set.Icc (((1 : ℕ) : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)))
          ((((1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1))),
        |2 * ∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
            (slowCosWeight d m x - cosSlowSample d R 1 m i) *
              ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)| ≤ 1 ∧
        |∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
            (slowSinWeight d m x - sinSlowSample d R 1 m i) *
              ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)| ≤ 1) := by
  intro ε R d
  have hε : 0 < ε := by norm_num [ε]
  have hε1 : ε ≤ 1 := by norm_num [ε]
  have hR2 : 2 ≤ R := two_le_chooseR ε
  have hR1 : 1 ≤ R := le_trans (by decide : 1 ≤ 2) hR2
  have hd1 : 1 ≤ d := one_le_chooseD ε 1
  have hev_all :=
    (Filter.eventually_ge_atTop 1).and <|
    (eventually_cutoffExp_lt_pow_sub_one d hR2 hε.le).and <|
    (eventually_inv_two_pow_cutoffExp_ge hd1 hε hε1).and <|
    (eventually_cosNormWeight_le_rpow hR2 hε.le).and <|
    (eventually_sinNormWeight_le_rpow hR2 hε.le).and <|
    (eventually_cos_discretization_error_le_one d hR2 hε.le).and <|
    eventually_sin_discretization_error_le_one d hR2 hε.le
  obtain ⟨i, hi1, hlt, hcut_ge, hcos_w, hsin_w, hcos_disc, hsin_disc⟩ := hev_all.exists
  have ha_lt : 1 < 2 ^ (R ^ (i - 1) - cutoffExp d ε i) :=
    Nat.one_lt_pow (by omega) Nat.one_lt_two
  have ha_succ_le :
      (((1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) :=
    div_two_pow_succ_le_inv_cutoffExp_of_lt hlt.le ha_lt
  have ha_le : ((1 : ℕ) : ℝ) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) :=
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans ha_succ_le
  exact ⟨i, hi1, hlt, hcut_ge, ha_succ_le,
    cosWeightNorm_pos hd1 hR1 (le_refl 1) hi1 ha_le,
    sinWeightNorm_pos hd1 hR1 (le_refl 1) hi1 ha_le,
    sum_sq_cosNormWeight_eq_one hd1 hR2 (le_refl 1) hi1 ha_le,
    sum_sq_sinNormWeight_eq_one hd1 hR2 (le_refl 1) hi1 ha_le,
    fun k hk ↦ ⟨hcos_w d 1 k hk, hsin_w d 1 k hk⟩,
    fun _ hx ↦ ⟨hcos_disc 1 hx, hsin_disc 1 hx⟩⟩

end Papers.arxiv_2310_20257
