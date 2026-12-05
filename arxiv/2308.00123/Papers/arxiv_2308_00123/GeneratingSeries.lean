module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, William Craig, "On the
   distribution of the norm of partitions", arXiv:2308.00123, https://arxiv.org/abs/2308.00123,
   DOI: https://doi.org/10.1007/s11139-024-00969-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_00123/README.md.
-/

public import PaperLib.Combinatorics.Analytic.MeromorphicTransfer
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Papers.arxiv_2308_00123.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Moment Generating Series, Euler Product, and Meromorphic Continuation

Formal series `normMomentSeries`, radii `outerRadius` and `poleRadius`, holomorphic remainder
`nonThreeEulerProd`, unit-disc Euler product `momentEulerProd`, and simple poles `poleSet` with
polar asymptotics `isEquivalent_momentGenFun_at_pole` on `Metric.ball 0 (outerRadius ℓ)`
(`arXiv:2308.00123`, lines 231–243).

Erratum (`arXiv:2308.00123`, line 237): printed `2^{-1/2}` and `3^{-\ell/k}` correspond to
`outerRadius ℓ = 2^{-\ell/2}` and `poleRadius ℓ = 3^{-\ell/3}`.
-/

public section

namespace Papers.arxiv_2308_00123

open Filter
open scoped Asymptotics Topology PowerSeries PowerSeries.WithPiTopology

/-! ### Formal power series `normMomentSeries` and `Nat.Partition.genFun` -/

private lemma partitionNorm_pow_eq_prod {n : ℕ} (p : n.Partition) (ℓ : ℕ) :
    (partitionNorm p : ℂ) ^ ℓ = ∏ i ∈ p.parts.toFinset, ((i : ℂ) ^ ℓ) ^ p.parts.toFinsupp i := by
  rw [show (partitionNorm p : ℂ) = ((p.parts.toFinsupp.prod (· ^ ·) : ℕ) : ℂ) by
    exact_mod_cast partitionNorm_eq_toFinsupp_prod p, Finsupp.prod, Nat.cast_prod]
  push_cast; rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ pow_right_comm (i : ℂ) (p.parts.toFinsupp i) ℓ

/-- The formal generating series `F_ℓ(X) = ∑_{n ≥ 0} p(n) E_n(N^ℓ) X^n` in `PowerSeries ℂ`. -/
noncomputable def normMomentSeries (ℓ : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (partitionCount n : ℂ) * (normMoment n ℓ : ℂ)

/-- Definitional unfolding of `normMomentSeries`. -/
theorem normMomentSeries_def (ℓ : ℕ) :
    normMomentSeries ℓ = PowerSeries.mk fun n ↦ (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) := by
  rw [normMomentSeries]

@[simp] theorem coeff_normMomentSeries (ℓ n : ℕ) :
    PowerSeries.coeff n (normMomentSeries ℓ) = ∑ p : n.Partition, (partitionNorm p : ℂ) ^ ℓ := by
  rw [normMomentSeries, PowerSeries.coeff_mk]
  simpa using congrArg Complex.ofReal (partitionCount_mul_normMoment n ℓ)

@[simp] theorem constantCoeff_normMomentSeries (ℓ : ℕ) :
    PowerSeries.constantCoeff (normMomentSeries ℓ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_normMomentSeries]; simp

/-- Identification of `normMomentSeries ℓ` with `Nat.Partition.genFun` for `(i, c) ↦ (i^ℓ)^c`. -/
theorem normMomentSeries_eq_genFun (ℓ : ℕ) :
    normMomentSeries ℓ = Nat.Partition.genFun (fun i c ↦ ((i : ℂ) ^ ℓ) ^ c) := by
  ext n; rw [coeff_normMomentSeries, Nat.Partition.coeff_genFun]
  exact Finset.sum_congr rfl fun p _ ↦ by simpa [Finsupp.prod] using partitionNorm_pow_eq_prod p ℓ

/-- Formal Euler infinite-product identity for `normMomentSeries ℓ` in `PowerSeries ℂ`. -/
theorem hasProd_normMomentSeries (ℓ : ℕ) : HasProd (fun i : ℕ ↦ (1 : PowerSeries ℂ) +
      ∑' j : ℕ, ((i + 1 : ℂ) ^ ℓ) ^ (j + 1) • PowerSeries.X ^ ((i + 1) * (j + 1)))
    (normMomentSeries ℓ) := by
  rw [normMomentSeries_eq_genFun]
  simpa using Nat.Partition.hasProd_genFun (fun i c ↦ ((i : ℂ) ^ ℓ) ^ c)

/-! ### Minimum and monotonicity of `k ↦ k ^ (-ℓ / k)` -/

/-- The runner-up singularity radius `2 ^ (-ℓ / 2)` for `F_ℓ`, arising from `k = 2` and `4`. -/
noncomputable def outerRadius (ℓ : ℕ) : ℝ := (2 : ℝ) ^ (-((ℓ : ℝ) / 2))

/-- Definitional unfolding of `outerRadius`. -/
theorem outerRadius_def (ℓ : ℕ) : outerRadius ℓ = (2 : ℝ) ^ (-((ℓ : ℝ) / 2)) := by
  rw [outerRadius]

/-- For every `ℓ : ℕ`, `0 < outerRadius ℓ`. -/
theorem outerRadius_pos (ℓ : ℕ) : 0 < outerRadius ℓ := by rw [outerRadius]; positivity

/-- For every `ℓ ≥ 1`, `outerRadius ℓ < 1`. -/
theorem outerRadius_lt_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : outerRadius ℓ < 1 := by
  rw [outerRadius]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_lt_zero.mpr (div_pos (Nat.cast_pos.mpr hℓ) two_pos))

/-- The dominant pole radius `3 ^ (-ℓ / 3)` for `F_ℓ`, attained at `k = 3`. -/
noncomputable def poleRadius (ℓ : ℕ) : ℝ := (3 : ℝ) ^ (-((ℓ : ℝ) / 3))

/-- Definitional unfolding of `poleRadius`. -/
theorem poleRadius_def (ℓ : ℕ) : poleRadius ℓ = (3 : ℝ) ^ (-((ℓ : ℝ) / 3)) := by
  rw [poleRadius]

/-- For every `ℓ : ℕ`, `0 < poleRadius ℓ`. -/
theorem poleRadius_pos (ℓ : ℕ) : 0 < poleRadius ℓ := by rw [poleRadius]; positivity

/-- For every `ℓ ≥ 1`, `poleRadius ℓ < 1`. -/
theorem poleRadius_lt_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : poleRadius ℓ < 1 := by
  rw [poleRadius]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_lt_zero.mpr (div_pos (Nat.cast_pos.mpr hℓ) (by norm_num)))

private lemma rpow_neg_div_pow_mul (k ℓ m : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) ^ (-((ℓ : ℝ) / k))) ^ (k * m) = ((k : ℝ) ^ (ℓ * m))⁻¹ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, show -((ℓ : ℝ) / k) * ((k * m : ℕ) : ℝ) =
      -((ℓ * m : ℕ) : ℝ) by push_cast; field_simp, Real.rpow_neg hk0.le, Real.rpow_natCast]

/-- Elementary inequality `k ^ 2 < 2 ^ k` for all `k ≥ 5`. -/
theorem sq_lt_two_pow {k : ℕ} (hk : 5 ≤ k) : k ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => nlinarith [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring, pow_succ' 2 k]

/-- For every `ℓ ≥ 1`, `poleRadius ℓ < outerRadius ℓ`. -/
theorem poleRadius_lt_outerRadius {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : poleRadius ℓ < outerRadius ℓ := by
  have hp := rpow_neg_div_pow_mul 3 ℓ 2 (by decide); norm_num at hp
  have ho := rpow_neg_div_pow_mul 2 ℓ 3 (by decide); norm_num at ho
  exact lt_of_pow_lt_pow_left₀ 6 (outerRadius_pos ℓ).le (by
    rw [poleRadius, outerRadius, hp, ho, mul_comm ℓ 2, mul_comm ℓ 3, pow_mul, pow_mul]
    norm_num; exact inv_strictAnti₀ (by positivity)
      (pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)))

/-- For every `ℓ ≥ 1` and `k ≥ 1` with `k ≠ 3`, `outerRadius ℓ ≤ k ^ (-ℓ / k)`. -/
theorem outerRadius_le_pow_neg_div {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk1 : 1 ≤ k) (hk3 : k ≠ 3) :
    outerRadius ℓ ≤ (k : ℝ) ^ (-((ℓ : ℝ) / k)) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | hk5
  · simp [(outerRadius_lt_one hℓ).le]
  · simp [outerRadius]
  · rw [outerRadius]; push_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; ring_nf; rfl
  · have ho : (outerRadius ℓ) ^ (2 * k) = (((2 ^ k : ℕ) : ℝ)⁻¹) ^ ℓ := by
      have h := rpow_neg_div_pow_mul 2 ℓ k (by decide)
      push_cast at h; rw [outerRadius, h, mul_comm ℓ k, pow_mul, inv_pow]; push_cast; rfl
    have hk_eq : ((k : ℝ) ^ (-((ℓ : ℝ) / k))) ^ (2 * k) = (((k ^ 2 : ℕ) : ℝ)⁻¹) ^ ℓ := by
      rw [mul_comm 2 k, rpow_neg_div_pow_mul k ℓ 2 hk1, mul_comm ℓ 2, pow_mul, inv_pow]
      push_cast; rfl
    have hlt := pow_lt_pow_left₀ (inv_strictAnti₀ (by positivity)
      (by exact_mod_cast sq_lt_two_pow hk5 : ((k ^ 2 : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ)))
      (by positivity) (by omega : ℓ ≠ 0)
    rw [← ho, ← hk_eq] at hlt; exact (lt_of_pow_lt_pow_left₀ (2 * k) (by positivity) hlt).le

/-- For every `ℓ ≥ 1` and `k ≥ 1` with `k ≠ 3`, `poleRadius ℓ < k ^ (-ℓ / k)`. -/
theorem poleRadius_lt_pow_neg_div {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk1 : 1 ≤ k) (hk3 : k ≠ 3) :
    poleRadius ℓ < (k : ℝ) ^ (-((ℓ : ℝ) / k)) :=
  (poleRadius_lt_outerRadius hℓ).trans_le (outerRadius_le_pow_neg_div hℓ hk1 hk3)

/-- For every `ℓ ≥ 1`, `k ↦ k ^ (-ℓ / k)` is strictly increasing on `[3, ∞)`. -/
theorem strictMonoOn_rpow_neg_div {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    StrictMonoOn (fun k : ℝ ↦ k ^ (-((ℓ : ℝ) / k))) (Set.Ici 3) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hlog_gt1 : 1 < Real.log a := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) ha)
  have hlog_ba : Real.log (b / a) ≤ (b - a) / a := by
    simpa [div_sub_one ha_pos.ne'] using Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  have hmul : a * Real.log (b / a) < (b - a) * Real.log a :=
    (mul_lt_mul_of_pos_left (lt_of_le_of_lt hlog_ba (lt_mul_of_one_lt_right
      (div_pos (sub_pos.mpr hab) ha_pos) hlog_gt1)) ha_pos).trans_eq (by field_simp)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hmul
  have hdiv_log : Real.log b / b < Real.log a / a :=
    (div_lt_div_iff₀ hb_pos ha_pos).mpr (by linarith)
  have := mul_lt_mul_of_neg_right hdiv_log (neg_lt_zero.mpr (Nat.cast_pos.mpr hℓ))
  dsimp only; rw [Real.rpow_def_of_pos ha_pos, Real.rpow_def_of_pos hb_pos]
  exact Real.exp_lt_exp.mpr (by
    linarith [show Real.log a * -((ℓ : ℝ) / a) = Real.log a / a * -(ℓ : ℝ) by ring,
      show Real.log b * -((ℓ : ℝ) / b) = Real.log b / b * -(ℓ : ℝ) by ring])

/-- Exact classification of the denominator zeros `k ^ ℓ * q ^ k = 1` for `k ≥ 1`. -/
theorem mul_pow_eq_one_iff (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) (q : ℂ) :
    (k : ℂ) ^ ℓ * q ^ k = 1 ↔ ∃ j ∈ Finset.Icc 1 k,
      q = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) *
        (((k : ℝ) ^ (-((ℓ : ℝ) / k)) : ℝ) : ℂ) := by
  have hk_cne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let r : ℝ := (k : ℝ) ^ (-((ℓ : ℝ) / k))
  have hr_pow : (r : ℂ) ^ k = ((k : ℂ) ^ ℓ)⁻¹ := by
    simpa [r] using congrArg Complex.ofReal (rpow_neg_div_pow_mul k ℓ 1 hk)
  constructor
  · intro hq
    let w : ℂ := q / (r : ℂ)
    have hw_pow : w ^ k = 1 := by rw [div_pow, hr_pow, div_inv_eq_mul, mul_comm, hq]
    have hw_exp : Complex.exp (Complex.arg w * Complex.I) = w := by
      simpa [(pow_left_inj₀ (norm_nonneg w) zero_le_one (by omega : k ≠ 0)).mp
        (by simp [← norm_pow, hw_pow])] using Complex.norm_mul_exp_arg_mul_I w
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by rw [mul_assoc, Complex.exp_nat_mul, hw_exp,
      hw_pow] : Complex.exp (((k : ℂ) * (Complex.arg w : ℂ)) * Complex.I) = 1)
    have harg : (Complex.arg w : ℂ) = 2 * Real.pi * (m : ℂ) / (k : ℂ) := by
      have hdiv := congrArg (· / (Complex.I * (k : ℂ))) hm
      field_simp [Complex.I_ne_zero, hk_cne] at hdiv ⊢; linear_combination hdiv
    let j : ℕ := ((m - 1) % (k : ℤ)).toNat + 1
    have hrem_ge := Int.emod_nonneg (m - 1) (by omega : (k : ℤ) ≠ 0)
    have hrem_lt := Int.emod_lt_of_pos (m - 1) (by omega : (0 : ℤ) < k)
    obtain ⟨t, ht⟩ : ∃ t : ℤ, m = (j : ℤ) + (k : ℤ) * t :=
      ⟨(m - 1) / (k : ℤ), by have := Int.emod_add_mul_ediv (m - 1) (k : ℤ); omega⟩
    have hw_j : w = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) := by
      rw [← hw_exp, harg, show (2 * Real.pi * (m : ℂ) / (k : ℂ)) * Complex.I =
          2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ) + (t : ℂ) * (2 * Real.pi * Complex.I) by
        rw [(by exact_mod_cast ht : (m : ℂ) = (j : ℂ) + (k : ℂ) * (t : ℂ))]; field_simp [hk_cne],
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw_j ▸ (div_mul_cancel₀ q
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne')).symm⟩
  · rintro ⟨j, _, rfl⟩
    rw [mul_pow, ← Complex.exp_nat_mul, show (k : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) /
        (k : ℂ)) = ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hk_cne],
      Complex.exp_int_mul_two_pi_mul_I, one_mul, hr_pow, mul_inv_cancel₀ (pow_ne_zero ℓ hk_cne)]

/-! ### Analytic generating function `F_ℓ`, remainder `G_ℓ`, and unit-disc Euler product -/

/-- The sum of `N(p)^ℓ` over all partitions `p` of `n` not containing `3` as a part. -/
def nonThreeNormSum (ℓ n : ℕ) : ℕ :=
  ∑ p : n.Partition, if (3 : ℕ) ∉ p.parts then partitionNorm p ^ ℓ else 0

/-- Definitional unfolding of `nonThreeNormSum`. -/
theorem nonThreeNormSum_def (ℓ n : ℕ) : nonThreeNormSum ℓ n = ∑ p : n.Partition,
    if (3 : ℕ) ∉ p.parts then partitionNorm p ^ ℓ else 0 := by rw [nonThreeNormSum]

@[simp] theorem nonThreeNormSum_zero (ℓ : ℕ) : nonThreeNormSum ℓ 0 = 1 := by
  simp [nonThreeNormSum]

/-- `nonThreeNormSum ℓ n` is bounded above by `∑ p ⊢ n, N(p)^ℓ`. -/
theorem nonThreeNormSum_le_sum (ℓ n : ℕ) :
    nonThreeNormSum ℓ n ≤ ∑ p : n.Partition, partitionNorm p ^ ℓ :=
  Finset.sum_le_sum fun p _ ↦ by split_ifs <;> simp

/-- The `k`-th Euler factor `(1 - k^ℓ q^k)⁻¹` for `k ≠ 3`. -/
noncomputable def nonThreeEulerFactor (ℓ : ℕ) (k : NonThreePosNat) (q : ℂ) : ℂ :=
  (1 - (k.1 : ℂ) ^ ℓ * q ^ k.1)⁻¹

/-- Definitional unfolding of `nonThreeEulerFactor`. -/
theorem nonThreeEulerFactor_def (ℓ : ℕ) (k : NonThreePosNat) (q : ℂ) :
    nonThreeEulerFactor ℓ k q = (1 - (k.1 : ℂ) ^ ℓ * q ^ k.1)⁻¹ := by rw [nonThreeEulerFactor]

/-- The holomorphic remainder Euler product `∏_{k ≥ 1, k ≠ 3} (1 - k^ℓ q^k)⁻¹`. -/
noncomputable def nonThreeEulerProd (ℓ : ℕ) (q : ℂ) : ℂ :=
  ∏' k : NonThreePosNat, nonThreeEulerFactor ℓ k q

/-- Definitional unfolding of `nonThreeEulerProd`. -/
theorem nonThreeEulerProd_def (ℓ : ℕ) (q : ℂ) : nonThreeEulerProd ℓ q =
    ∏' k : NonThreePosNat, nonThreeEulerFactor ℓ k q := by rw [nonThreeEulerProd]

/-- The analytic moment generating function `F_ℓ(q) = (1 - 3^ℓ q^3)⁻¹ * nonThreeEulerProd ℓ q`. -/
noncomputable def momentGenFun (ℓ : ℕ) (q : ℂ) : ℂ :=
  (1 - (3 : ℂ) ^ ℓ * q ^ 3)⁻¹ * nonThreeEulerProd ℓ q

/-- Definitional unfolding of `momentGenFun`. -/
theorem momentGenFun_def (ℓ : ℕ) (q : ℂ) : momentGenFun ℓ q =
    (1 - (3 : ℂ) ^ ℓ * q ^ 3)⁻¹ * nonThreeEulerProd ℓ q := by rw [momentGenFun]

/-- The full Euler infinite product `∏_{k ≥ 1} (1 - k^ℓ q^k)⁻¹` indexed by `k : ℕ+`. -/
noncomputable def momentEulerProd (ℓ : ℕ) (q : ℂ) : ℂ :=
  ∏' k : ℕ+, (1 - (k.1 : ℂ) ^ ℓ * q ^ k.1)⁻¹

/-- Definitional unfolding of `momentEulerProd`. -/
theorem momentEulerProd_def (ℓ : ℕ) (q : ℂ) :
    momentEulerProd ℓ q = ∏' k : ℕ+, (1 - (k.1 : ℂ) ^ ℓ * q ^ k.1)⁻¹ := by rw [momentEulerProd]

private noncomputable def truncChar (ℓ : ℕ) (K : Finset ℕ) (i c : ℕ) : ℂ :=
  if i ∈ K then ((i : ℂ) ^ ℓ) ^ c else 0

private noncomputable def eulerPS (ℓ k : ℕ) : PowerSeries ℂ :=
  1 + ∑' j : ℕ, ((k : ℂ) ^ ℓ) ^ (j + 1) • PowerSeries.X ^ (k * (j + 1))

private lemma coeff_genFun_truncChar (ℓ : ℕ) (K : Finset ℕ) (n : ℕ) :
    (Nat.Partition.genFun (truncChar ℓ K)).coeff n =
      ∑ p : n.Partition, if ∀ m ∈ p.parts, m ∈ K then (partitionNorm p : ℂ) ^ ℓ else 0 := by
  rw [Nat.Partition.coeff_genFun]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rw [partitionNorm_pow_eq_prod]; exact Finset.prod_congr rfl fun i hi ↦ by
      simp [truncChar, hp i (Multiset.mem_toFinset.mp (by simpa using hi))]
  · push Not at hp; obtain ⟨m, hm, hmK⟩ := hp
    exact Finset.prod_eq_zero (by simpa [Multiset.mem_toFinset] using hm)
      (by simp [truncChar, hmK])

private lemma genFun_truncChar_eq_prod (ℓ : ℕ) {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) :
    Nat.Partition.genFun (truncChar ℓ K) = ∏ k ∈ K, eulerPS ℓ k := by
  classical
  rw [← (Nat.Partition.hasProd_genFun (truncChar ℓ K)).tprod_eq,
    tprod_eq_prod (s := K.image (· - 1)) fun i hi ↦ by
      simp [truncChar, show i + 1 ∉ K from
        fun h ↦ hi (Finset.mem_image.mpr ⟨i + 1, h, by simp⟩)],
    Finset.prod_image fun a ha b hb _ ↦ by have := hK a ha; have := hK b hb; omega]
  exact Finset.prod_congr rfl fun k hk ↦ by
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (hK k hk)
    simp [eulerPS, truncChar, hk1, hk]

private lemma coeff_eulerPS (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (eulerPS ℓ k).coeff n = if k ∣ n then ((k : ℂ) ^ ℓ) ^ (n / k) else 0 := by
  have hk0 : k ≠ 0 := by omega
  have hsum : Summable fun j : ℕ ↦ ((k : ℂ) ^ ℓ) ^ (j + 1) •
      (PowerSeries.X : PowerSeries ℂ) ^ (k * (j + 1)) := by
    simpa using Nat.Partition.summable_genFun_term' (fun i c ↦ ((i : ℂ) ^ ℓ) ^ c) hk0
  rw [eulerPS, map_add, hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℂ n)]
  simp_rw [map_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hk0]
  · simp only [PowerSeries.coeff_one, hn.ne', ↓reduceIte, zero_add]; split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd; rw [Nat.mul_div_right m hk, tsum_eq_single (m - 1)]
      · simp [Nat.sub_add_cancel (Nat.pos_of_mul_pos_left hn)]
      · intro j hj; simp [show k * m ≠ k * (j + 1) from fun h ↦
          hj (by have := Nat.eq_of_mul_eq_mul_left hk h; omega)]
    · simp [show ∀ j : ℕ, n ≠ k * (j + 1) from fun j h ↦ hdvd ⟨j + 1, h⟩]

private lemma hasSum_eulerPS_mul_pow (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) {q : ℂ}
    (hq : ‖(k : ℂ) ^ ℓ * q ^ k‖ < 1) :
    HasSum (fun n : ℕ ↦ (eulerPS ℓ k).coeff n * q ^ n) ((1 - (k : ℂ) ^ ℓ * q ^ k)⁻¹) ∧
      Summable (fun n : ℕ ↦ ‖(eulerPS ℓ k).coeff n * q ^ n‖) := by
  let x : ℂ := (k : ℂ) ^ ℓ * q ^ k
  have hgeom : HasSum (fun j : ℕ ↦ x ^ j) (1 - x)⁻¹ := by
    simpa only [Ring.inverse_eq_inv'] using hasSum_geometric_of_norm_lt_one hq
  let g : ℕ → ℕ := fun j ↦ k * j
  have hg_inj : Function.Injective g := mul_right_injective₀ (by omega)
  have hsupp : ∀ n : ℕ, n ∉ Set.range g → (eulerPS ℓ k).coeff n * q ^ n = 0 := fun n hn ↦ by
    simp [coeff_eulerPS ℓ hk n, show ¬ k ∣ n from fun ⟨j, hj⟩ ↦ hn ⟨j, hj.symm⟩]
  have hcomp (j : ℕ) : (eulerPS ℓ k).coeff (g j) * q ^ g j = x ^ j := by
    simp [g, x, coeff_eulerPS ℓ hk, dvd_mul_right, Nat.mul_div_right j hk, mul_pow,
      ← pow_mul, mul_comm ℓ j]
  refine ⟨by rw [← hg_inj.hasSum_iff hsupp]; exact hgeom.congr_fun hcomp,
    by rw [← hg_inj.summable_iff fun n hn ↦ by rw [hsupp n hn, norm_zero]]
       exact (summable_geometric_of_norm_lt_one hq).norm.congr
         fun j ↦ congrArg norm (hcomp j).symm⟩

private lemma hasSum_cauchy_antidiagonal {f g : ℕ → ℂ} {A B : ℂ} (hf : HasSum f A)
    (hg : HasSum g B) (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) (A * B) ∧
      Summable (fun n ↦ ‖∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2‖) := by
  have hns : Summable (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖) :=
    @summable_sum_mul_antidiagonal_of_summable_mul ℝ ℕ _ _ _ _ (fun n ↦ ‖f n‖) (fun n ↦ ‖g n‖)
      _ _ (summable_mul_of_summable_norm (f := fun n ↦ ‖f n‖) (g := fun n ↦ ‖g n‖)
        (by simpa using hfn) (by simpa using hgn))
  refine ⟨?_, hns.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_mul_le _ _)⟩
  rw [← hf.tsum_eq, ← hg.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn]
  exact (summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hfn hgn)).hasSum

private lemma hasSum_finset_prod_eulerPS_mul_pow (ℓ : ℕ) {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k)
    {q : ℂ} (hq : ∀ k ∈ K, ‖(k : ℂ) ^ ℓ * q ^ k‖ < 1) :
    HasSum (fun n : ℕ ↦ (∏ k ∈ K, eulerPS ℓ k).coeff n * q ^ n)
        (∏ k ∈ K, (1 - (k : ℂ) ^ ℓ * q ^ k)⁻¹) ∧
      Summable (fun n : ℕ ↦ ‖(∏ k ∈ K, eulerPS ℓ k).coeff n * q ^ n‖) := by
  classical
  induction K using Finset.induction with
  | empty =>
      simp only [Finset.prod_empty, PowerSeries.coeff_one, ite_mul, one_mul, zero_mul]
      exact ⟨(hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ by by_cases hn : n = 0 <;> simp [hn],
        summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [show n ≠ 0 by simpa using hn]⟩
  | insert k K' hk_not ih =>
      obtain ⟨ih_s, ih_n⟩ := ih (fun _ hm ↦ hK _ (Finset.mem_insert_of_mem hm))
        (fun _ hm ↦ hq _ (Finset.mem_insert_of_mem hm))
      obtain ⟨hk_s, hk_n⟩ := hasSum_eulerPS_mul_pow ℓ
        (hK k (Finset.mem_insert_self k K')) (hq k (Finset.mem_insert_self k K'))
      have hcauchy := hasSum_cauchy_antidiagonal hk_s ih_s hk_n ih_n
      simp_rw [Finset.prod_insert hk_not]
      have hcongr (n : ℕ) : ∑ ij ∈ Finset.antidiagonal n, ((eulerPS ℓ k).coeff ij.1 * q ^ ij.1) *
          ((∏ m ∈ K', eulerPS ℓ m).coeff ij.2 * q ^ ij.2) =
          (eulerPS ℓ k * ∏ m ∈ K', eulerPS ℓ m).coeff n * q ^ n := by
        rw [PowerSeries.coeff_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun ij hij ↦ by
          rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring
      exact ⟨hcauchy.1.congr_fun fun n ↦ (hcongr n).symm,
        hcauchy.2.congr fun n ↦ congrArg norm (hcongr n)⟩

/-- Finite-truncation product-sum bridge for any finite set `K` of positive parts. -/
theorem hasSum_restrictedNorm_mul_pow (ℓ : ℕ) {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {q : ℂ}
    (hq : ∀ k ∈ K, ‖(k : ℂ) ^ ℓ * q ^ k‖ < 1) : HasSum (fun n : ℕ ↦ (∑ p : n.Partition,
      if ∀ m ∈ p.parts, m ∈ K then (partitionNorm p : ℂ) ^ ℓ else 0) * q ^ n)
    (∏ k ∈ K, (1 - (k : ℂ) ^ ℓ * q ^ k)⁻¹) :=
  (hasSum_finset_prod_eulerPS_mul_pow ℓ hK hq).1.congr_fun fun n ↦ by
    rw [← genFun_truncChar_eq_prod ℓ hK, coeff_genFun_truncChar]

private lemma norm_inv_one_sub_sub_one_le {𝕜 : Type*} [NormedField 𝕜] {z : 𝕜}
    (hz : ‖z‖ ≤ 1 / 2) : ‖(1 - z)⁻¹ - 1‖ ≤ 2 * ‖z‖ := by
  have h1z : 1 / 2 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : 𝕜) z; rw [norm_one] at this; linarith
  have hne : 1 - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1z; linarith
  rw [show (1 - z)⁻¹ - 1 = z / (1 - z) by field_simp [hne]; exact sub_sub_cancel 1 z, norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg z) (by norm_num) h1z).trans_eq (by ring)

private lemma summable_norm_inv_one_sub_sub_one {ι 𝕜 : Type*} [NormedField 𝕜] {f : ι → 𝕜}
    (hsum : Summable fun i ↦ ‖f i‖) : Summable (fun i ↦ ‖(1 - f i)⁻¹ - 1‖) :=
  (hsum.mul_left 2).of_norm_bounded_eventually (by
    filter_upwards [hsum.tendsto_cofinite_zero.eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2)] with i hi
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_inv_one_sub_sub_one_le hi)

private lemma multipliable_inv_one_sub_of_summable {ι 𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {f : ι → 𝕜} (hsum : Summable fun i ↦ ‖f i‖) :
    Multipliable (fun i ↦ (1 - f i)⁻¹) := by
  simpa using multipliable_one_add_of_summable (summable_norm_inv_one_sub_sub_one hsum)

private lemma tprod_inv_one_sub_ne_zero_of_summable {ι 𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {f : ι → 𝕜} (hsum : Summable fun i ↦ ‖f i‖) (hne : ∀ i, 1 - f i ≠ 0) :
    (∏' i : ι, (1 - f i)⁻¹) ≠ 0 := by
  simpa using tprod_one_add_ne_zero_of_summable
    (fun i ↦ by rw [add_sub_cancel]; exact inv_ne_zero (hne i))
    (summable_norm_inv_one_sub_sub_one hsum)

/-- Summability of `∑_{k ≥ 1, k ≠ 3} ‖k ^ ℓ * q ^ k‖` on `Metric.ball 0 1`. -/
theorem summable_norm_nonThree_mul_pow (ℓ : ℕ) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun k : NonThreePosNat ↦ ‖(k.1 : ℂ) ^ ℓ * q ^ k.1‖) := by
  have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ ℓ * ‖q‖ ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one ℓ (by simpa using mem_ball_zero_iff.mp hq)
  exact (hnat.comp_injective Subtype.val_injective).congr fun k ↦ by simp [norm_pow]

private lemma norm_mul_pow_lt_one_of_nonThree {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (outerRadius ℓ)) (k : NonThreePosNat) :
    ‖(k.1 : ℂ) ^ ℓ * q ^ k.1‖ < 1 := by
  have hk_pos : (0 : ℝ) < k.1 := by exact_mod_cast k.2.1
  have hpow : ‖q‖ ^ k.1 < ((k.1 : ℝ) ^ ℓ)⁻¹ :=
    (by simpa using rpow_neg_div_pow_mul k.1 ℓ 1 k.2.1 :
      ((k.1 : ℝ) ^ (-((ℓ : ℝ) / k.1))) ^ k.1 = ((k.1 : ℝ) ^ ℓ)⁻¹) ▸ pow_lt_pow_left₀
        ((mem_ball_zero_iff.mp hq).trans_le (outerRadius_le_pow_neg_div hℓ k.2.1 k.2.2))
        (norm_nonneg q) (by have := k.2.1; omega)
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  exact (mul_lt_mul_of_pos_left hpow (pow_pos hk_pos ℓ)).trans_eq
    (mul_inv_cancel₀ (pow_ne_zero ℓ hk_pos.ne'))

/-- Unconditional convergence of `nonThreeEulerProd ℓ q` on `Metric.ball 0 (outerRadius ℓ)`. -/
theorem multipliable_nonThreeEulerFactor {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (outerRadius ℓ)) :
    Multipliable (fun k : NonThreePosNat ↦ nonThreeEulerFactor ℓ k q) :=
  multipliable_inv_one_sub_of_summable (summable_norm_nonThree_mul_pow ℓ
    (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hq).trans (outerRadius_lt_one hℓ))))

/-- Non-vanishing of `nonThreeEulerProd ℓ q` on `Metric.ball 0 (outerRadius ℓ)` for `1 ≤ ℓ`. -/
theorem nonThreeEulerProd_ne_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (outerRadius ℓ)) : nonThreeEulerProd ℓ q ≠ 0 :=
  tprod_inv_one_sub_ne_zero_of_summable (summable_norm_nonThree_mul_pow ℓ (mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hq).trans (outerRadius_lt_one hℓ)))) fun k h0 ↦ by
    have hlt := norm_mul_pow_lt_one_of_nonThree hℓ hq k
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; linarith

private lemma nonThreeErase_iff {n N : ℕ} (hn : n ≤ N) (p : n.Partition) :
    (∀ m ∈ p.parts, m ∈ (Finset.Icc 1 N).erase 3) ↔ (3 : ℕ) ∉ p.parts :=
  ⟨fun h h3 ↦ (Finset.mem_erase.mp (h 3 h3)).1 rfl, fun h3 m hm ↦ Finset.mem_erase.mpr
    ⟨fun hEq ↦ h3 (hEq ▸ hm),
      Finset.mem_Icc.mpr ⟨p.parts_pos (i := m) hm, (p.le_of_mem_parts hm).trans hn⟩⟩⟩

private lemma sum_nonThreeErase_complex (ℓ : ℕ) {n N : ℕ} (hn : n ≤ N) :
    (∑ p : n.Partition, if ∀ m ∈ p.parts, m ∈ (Finset.Icc 1 N).erase 3 then
        (partitionNorm p : ℂ) ^ ℓ else 0) = (nonThreeNormSum ℓ n : ℂ) := by
  rw [nonThreeNormSum]; push_cast
  exact Finset.sum_congr rfl fun p _ ↦ by simp only [nonThreeErase_iff hn p]

private lemma prod_nonThreeErase_eq {α : Type*} [CommMonoid α] (N : ℕ) (f : ℕ → α) :
    (∏ k ∈ (Finset.Icc 1 N).erase 3, f k) =
      ∏ k ∈ (Finset.Icc 1 N).subtype (fun k ↦ 1 ≤ k ∧ k ≠ 3), f k.1 :=
  Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1,
      (Finset.mem_erase.mp hk).1⟩) (fun _ hk ↦ Finset.mem_subtype.mpr (Finset.mem_erase.mp hk).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun k hk ↦ ⟨k.1, Finset.mem_erase.mpr
      ⟨k.2.2, Finset.mem_subtype.mp hk⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Absolute summability of the non-3 partition moment series on
`Metric.ball 0 (outerRadius ℓ)`. -/
theorem summable_norm_nonThreeNormSum_mul_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (outerRadius ℓ)) :
    Summable (fun n : ℕ ↦ ‖(nonThreeNormSum ℓ n : ℂ) * q ^ n‖) := by
  have hr_mem : (‖q‖ : ℂ) ∈ Metric.ball (0 : ℂ) (outerRadius ℓ) := by
    simpa [mem_ball_zero_iff, Complex.norm_of_nonneg (norm_nonneg q)] using hq
  have hreal_sum : Summable (fun k : NonThreePosNat ↦ ‖(k.1 : ℝ) ^ ℓ * ‖q‖ ^ k.1‖) :=
    (summable_norm_nonThree_mul_pow ℓ (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hr_mem).trans
      (outerRadius_lt_one hℓ)))).congr fun k ↦ by simp [norm_mul, norm_pow]
  have hge1 : ∀ k : NonThreePosNat, 1 ≤ (1 - (k.1 : ℝ) ^ ℓ * ‖q‖ ^ k.1)⁻¹ := fun k ↦ by
    have hlt := norm_mul_pow_lt_one_of_nonThree hℓ hr_mem k
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_of_nonneg (norm_nonneg q)] at hlt
    exact one_le_inv_iff₀.mpr ⟨by linarith, sub_le_self 1 (by positivity)⟩
  have hle : Summable (fun n : ℕ ↦ (nonThreeNormSum ℓ n : ℝ) * ‖q‖ ^ n) := by
    refine summable_of_sum_le (c := ∏' k : NonThreePosNat, (1 - (k.1 : ℝ) ^ ℓ * ‖q‖ ^ k.1)⁻¹)
      (fun _ ↦ by positivity) fun s ↦ ?_
    let N := s.sup id; let K : Finset ℕ := (Finset.Icc 1 N).erase 3
    have hK1 : ∀ k ∈ K, 1 ≤ k := fun k hk ↦ (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1
    let f : ℕ → ℝ := fun n ↦ ((∑ p : n.Partition,
        if ∀ m ∈ p.parts, m ∈ K then partitionNorm p ^ ℓ else 0 : ℕ) : ℝ) * ‖q‖ ^ n
    have hR : HasSum f (∏ k ∈ K, (1 - (k : ℝ) ^ ℓ * ‖q‖ ^ k)⁻¹) := by
      have hf_c (n : ℕ) : (f n : ℂ) = (∑ p : n.Partition,
          if ∀ m ∈ p.parts, m ∈ K then (partitionNorm p : ℂ) ^ ℓ else 0) * (‖q‖ : ℂ) ^ n := by
        dsimp [f]; push_cast; congr 1; exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      have hp_c : ((∏ k ∈ K, (1 - (k : ℝ) ^ ℓ * ‖q‖ ^ k)⁻¹ : ℝ) : ℂ) =
          ∏ k ∈ K, (1 - (k : ℂ) ^ ℓ * (‖q‖ : ℂ) ^ k)⁻¹ := by push_cast; rfl
      simpa only [← hf_c, ← hp_c, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.hasSum (hasSum_restrictedNorm_mul_pow ℓ hK1 fun k hk ↦
          norm_mul_pow_lt_one_of_nonThree hℓ hr_mem ⟨k, hK1 k hk, (Finset.mem_erase.mp hk).1⟩)
    rw [show ∑ n ∈ s, (nonThreeNormSum ℓ n : ℝ) * ‖q‖ ^ n = ∑ n ∈ s, f n from
      Finset.sum_congr rfl fun n hn ↦ by
        have hnN : n ≤ N := Finset.le_sup (f := id) hn
        dsimp [f, K]; rw [nonThreeNormSum]; congr 2
        exact Finset.sum_congr rfl fun p _ ↦ by simp only [nonThreeErase_iff hnN p]]
    refine (hR.summable.sum_le_tsum s fun n _ ↦ by positivity).trans (by
      rw [hR.tsum_eq, prod_nonThreeErase_eq N]
      exact ge_of_tendsto ((multipliable_inv_one_sub_of_summable hreal_sum).hasProd.mono_left
        (by rw [SummationFilter.unconditional_filter])) (Filter.eventually_atTop.mpr ⟨_,
          fun _ hSt ↦ Finset.prod_le_prod_of_subset_of_one_le₀ hSt
            (fun k _ ↦ zero_le_one.trans (hge1 k)) fun k _ _ ↦ hge1 k⟩))
  exact hle.congr fun n ↦ by rw [norm_mul, norm_pow, Complex.norm_natCast]

/-- Power-series convergence of `nonThreeNormSum ℓ` to `nonThreeEulerProd ℓ q` on
`Metric.ball 0 (outerRadius ℓ)`. -/
theorem hasSum_nonThreeNormSum_mul_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (outerRadius ℓ)) :
    HasSum (fun n : ℕ ↦ (nonThreeNormSum ℓ n : ℂ) * q ^ n) (nonThreeEulerProd ℓ q) := by
  have hbound := summable_norm_nonThreeNormSum_mul_pow hℓ hq
  let S : ℕ → Finset NonThreePosNat := fun N ↦ (Finset.Icc 1 N).subtype fun k ↦ 1 ≤ k ∧ k ≠ 3
  let F : ℕ → ℕ → ℂ := fun N n ↦ (∑ p : n.Partition,
    if ∀ m ∈ p.parts, m ∈ (Finset.Icc 1 N).erase 3 then (partitionNorm p : ℂ) ^ ℓ else 0) * q ^ n
  have htend_tsum : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, F N n) atTop
      (𝓝 (∑' n : ℕ, (nonThreeNormSum ℓ n : ℂ) * q ^ n)) :=
    tendsto_tsum_of_dominated_convergence hbound (fun n ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop n] with N hN
      dsimp only [F]; rw [sum_nonThreeErase_complex ℓ hN]))
      (Eventually.of_forall fun N n ↦ by
        dsimp only [F]; rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (by
          rw [nonThreeNormSum, Nat.cast_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs with h1 h2; · exact ((Finset.mem_erase.mp (h1 3 h2)).1 rfl).elim
          all_goals simp)) (by positivity))
  have hprod_eq (N : ℕ) : (∑' n : ℕ, F N n) = ∏ k ∈ S N, nonThreeEulerFactor ℓ k q := by
    have hK1 : ∀ k ∈ (Finset.Icc 1 N).erase 3, 1 ≤ k :=
      fun k hk ↦ (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1
    rw [(hasSum_restrictedNorm_mul_pow ℓ hK1 fun k hk ↦
      norm_mul_pow_lt_one_of_nonThree hℓ hq ⟨k, hK1 k hk, (Finset.mem_erase.mp hk).1⟩).tsum_eq]
    exact prod_nonThreeErase_eq N fun k ↦ (1 - (k : ℂ) ^ ℓ * q ^ k)⁻¹
  have hp := (multipliable_nonThreeEulerFactor hℓ hq).hasProd
  rw [HasProd, SummationFilter.unconditional_filter] at hp
  have htend_prod := hp.comp (Filter.tendsto_atTop_atTop.mpr fun T ↦ ⟨T.sup Subtype.val,
    fun N hN k hk ↦ Finset.mem_subtype.mpr (Finset.mem_Icc.mpr
      ⟨k.2.1, (Finset.le_sup (f := Subtype.val) hk).trans hN⟩)⟩ : Tendsto S atTop atTop)
  simp_rw [hprod_eq] at htend_tsum
  rw [nonThreeEulerProd, ← tendsto_nhds_unique htend_tsum htend_prod]; exact hbound.of_norm.hasSum

/-- Power-series representation of `nonThreeEulerProd ℓ` on `Metric.ball 0 (outerRadius ℓ)`. -/
theorem hasFPowerSeriesOnBall_nonThreeEulerProd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasFPowerSeriesOnBall (nonThreeEulerProd ℓ)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (nonThreeNormSum ℓ n : ℂ))
      0 (ENNReal.ofReal (outerRadius ℓ)) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (nonThreeNormSum ℓ n : ℂ)
  refine ⟨?_, ENNReal.ofReal_pos.mpr (outerRadius_pos ℓ), fun {y} hy ↦ ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top] at hr
    refine p.le_radius_of_summable_norm ((summable_norm_nonThreeNormSum_mul_pow hℓ (q := (r : ℂ))
      (mem_ball_zero_iff.mpr (by simpa [Complex.norm_of_nonneg r.2] using hr))).congr fun n ↦ ?_)
    dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]
  · rw [Metric.eball_ofReal] at hy
    simpa [p, zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hasSum_nonThreeNormSum_mul_pow hℓ hy

/-- Analyticity of `nonThreeEulerProd ℓ` on `Metric.ball 0 (outerRadius ℓ)` for `1 ≤ ℓ`. -/
theorem analyticOnNhd_nonThreeEulerProd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    AnalyticOnNhd ℂ (nonThreeEulerProd ℓ) (Metric.ball (0 : ℂ) (outerRadius ℓ)) := by
  simpa [Metric.eball_ofReal] using (hasFPowerSeriesOnBall_nonThreeEulerProd hℓ).analyticOnNhd

/-- Complex differentiability of `nonThreeEulerProd ℓ` on `Metric.ball 0 (outerRadius ℓ)`. -/
theorem differentiableOn_nonThreeEulerProd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    DifferentiableOn ℂ (nonThreeEulerProd ℓ) (Metric.ball (0 : ℂ) (outerRadius ℓ)) :=
  (analyticOnNhd_nonThreeEulerProd hℓ).differentiableOn

private lemma coeff_normMomentSeries_eq_cauchy (ℓ n : ℕ) :
    (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) =
      ∑ ij ∈ Finset.antidiagonal n, (eulerPS ℓ 3).coeff ij.1 * (nonThreeNormSum ℓ ij.2 : ℂ) := by
  let N := max n 3
  have hcoeff := congrArg (PowerSeries.coeff n) (show
      Nat.Partition.genFun (truncChar ℓ (Finset.Icc 1 N)) =
        eulerPS ℓ 3 * Nat.Partition.genFun (truncChar ℓ ((Finset.Icc 1 N).erase 3)) by
    rw [genFun_truncChar_eq_prod ℓ (fun _ hk ↦ (Finset.mem_Icc.mp hk).1),
      genFun_truncChar_eq_prod ℓ (fun _ hk ↦ (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1),
      Finset.mul_prod_erase (Finset.Icc 1 N) (eulerPS ℓ)
        (Finset.mem_Icc.mpr ⟨by omega, le_max_right n 3⟩)])
  rw [coeff_genFun_truncChar, PowerSeries.coeff_mul, Finset.sum_congr rfl fun p _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (fun m hm ↦ Finset.mem_Icc.mpr
        ⟨p.parts_pos hm, (p.le_of_mem_parts hm).trans (le_max_left n 3)⟩) h,
    show ∑ p : n.Partition, (partitionNorm p : ℂ) ^ ℓ =
        (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) by
      simpa using congrArg Complex.ofReal (partitionCount_mul_normMoment n ℓ).symm] at hcoeff
  rw [hcoeff]; exact Finset.sum_congr rfl fun ij hij ↦ congrArg _ (by
    rw [coeff_genFun_truncChar, sum_nonThreeErase_complex ℓ
      ((Finset.mem_antidiagonal.mp hij ▸ Nat.le_add_left ij.2 ij.1).trans (le_max_left n 3))])

private lemma hasSum_normMoment_mul_pow_and_norm {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (poleRadius ℓ)) :
    HasSum (fun n : ℕ ↦ (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) * q ^ n)
        (momentGenFun ℓ q) ∧
      Summable (fun n : ℕ ↦ ‖(partitionCount n : ℂ) * (normMoment n ℓ : ℂ) * q ^ n‖) := by
  have hq_norm : ‖q‖ < poleRadius ℓ := mem_ball_zero_iff.mp hq
  have hq3 : ‖((3 : ℕ) : ℂ) ^ ℓ * q ^ 3‖ < 1 := by
    have hp3 : (poleRadius ℓ) ^ 3 = ((3 : ℝ) ^ ℓ)⁻¹ := by
      rw [poleRadius]; simpa using rpow_neg_div_pow_mul 3 ℓ 1 (by decide)
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    exact (mul_lt_mul_of_pos_left (hp3 ▸ pow_lt_pow_left₀ hq_norm (norm_nonneg q) (by decide))
      (by positivity)).trans_eq (by push_cast; exact mul_inv_cancel₀ (by positivity))
  have h3 := hasSum_eulerPS_mul_pow ℓ (k := 3) (by decide) hq3
  have hq_outer : q ∈ Metric.ball (0 : ℂ) (outerRadius ℓ) :=
    mem_ball_zero_iff.mpr (hq_norm.trans (poleRadius_lt_outerRadius hℓ))
  have hcauchy := hasSum_cauchy_antidiagonal h3.1 (hasSum_nonThreeNormSum_mul_pow hℓ hq_outer)
    h3.2 (summable_norm_nonThreeNormSum_mul_pow hℓ hq_outer)
  have hcongr (n : ℕ) : ∑ ij ∈ Finset.antidiagonal n, ((eulerPS ℓ 3).coeff ij.1 * q ^ ij.1) *
      ((nonThreeNormSum ℓ ij.2 : ℂ) * q ^ ij.2) =
      (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) * q ^ n := by
    rw [coeff_normMomentSeries_eq_cauchy, Finset.sum_mul]; exact Finset.sum_congr rfl fun ij hij ↦
      by rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring
  exact ⟨(show (1 - ((3 : ℕ) : ℂ) ^ ℓ * q ^ 3)⁻¹ * nonThreeEulerProd ℓ q = momentGenFun ℓ q by
      rw [momentGenFun]; norm_cast) ▸ hcauchy.1.congr_fun fun n ↦ (hcongr n).symm,
    hcauchy.2.congr fun n ↦ congrArg norm (hcongr n)⟩

/-- Absolute summability of `∑ p(n) E_n(N^ℓ) q^n` on `Metric.ball 0 (poleRadius ℓ)`. -/
theorem summable_norm_normMoment_mul_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (poleRadius ℓ)) :
    Summable (fun n : ℕ ↦ ‖(partitionCount n : ℂ) * (normMoment n ℓ : ℂ) * q ^ n‖) :=
  (hasSum_normMoment_mul_pow_and_norm hℓ hq).2

/-- Power-series convergence `∑ p(n) E_n(N^ℓ) q^n = momentGenFun ℓ q` on
`Metric.ball 0 (poleRadius ℓ)`. -/
theorem hasSum_normMoment_mul_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (poleRadius ℓ)) : HasSum (fun n : ℕ ↦
      (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) * q ^ n) (momentGenFun ℓ q) :=
  (hasSum_normMoment_mul_pow_and_norm hℓ hq).1

/-- Summability of `∑_{k ≥ 1} ‖k ^ ℓ * q ^ k‖` on `Metric.ball 0 1`. -/
theorem summable_norm_pnat_mul_pow (ℓ : ℕ) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun k : ℕ+ ↦ ‖(k.1 : ℂ) ^ ℓ * q ^ k.1‖) := by
  have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ ℓ * ‖q‖ ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one ℓ (by simpa using mem_ball_zero_iff.mp hq)
  exact (hnat.comp_injective PNat.coe_injective).congr fun k ↦ by simp [norm_pow]; rfl

/-- Unconditional convergence of `momentEulerProd ℓ q` on `Metric.ball 0 1`. -/
theorem multipliable_momentEulerProd (ℓ : ℕ) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    Multipliable (fun k : ℕ+ ↦ (1 - (k.1 : ℂ) ^ ℓ * q ^ k.1)⁻¹) :=
  multipliable_inv_one_sub_of_summable (summable_norm_pnat_mul_pow ℓ hq)

/-- Non-vanishing of `momentEulerProd ℓ q` on `Metric.ball 0 1` avoiding denominator zeros. -/
theorem momentEulerProd_ne_zero (ℓ : ℕ) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1)
    (hzeros : ∀ k : ℕ+, 1 - (k.1 : ℂ) ^ ℓ * q ^ k.1 ≠ 0) : momentEulerProd ℓ q ≠ 0 :=
  tprod_inv_one_sub_ne_zero_of_summable (summable_norm_pnat_mul_pow ℓ hq) hzeros

/-- Agreement `momentGenFun ℓ q = momentEulerProd ℓ q` on `Metric.ball 0 1`. -/
theorem momentGenFun_eq_momentEulerProd (ℓ : ℕ) {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    momentGenFun ℓ q = momentEulerProd ℓ q := by
  let g : ℕ → ℂ := fun k ↦ (1 - (k : ℂ) ^ ℓ * q ^ k)⁻¹
  have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ ℓ * ‖q‖ ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one ℓ (by simpa using mem_ball_zero_iff.mp hq)
  have htail_mult : Multipliable fun n : ℕ ↦ g (n + 4) := multipliable_inv_one_sub_of_summable
    ((hnat.comp_injective (add_left_injective 4)).congr fun n ↦ by
      dsimp only [Function.comp_def]; rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast])
  have hfull : (g 1 * g 2 * g 3) * ∏' n : ℕ, g (n + 4) = momentEulerProd ℓ q := by
    have hp := htail_mult.prod_mul_tprod_nat_mul' (f := fun n ↦ g (n + 1)) (k := 3)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, ← tprod_pnat_eq_tprod_succ (f := g)] at hp; exact hp
  let h : ℕ → ℂ := fun | 0 => g 1 | 1 => g 2 | n + 2 => g (n + 4)
  let e : ℕ ≃ NonThreePosNat :=
    { toFun := fun | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | n + 2 => ⟨n + 4, by omega⟩
      invFun := fun k ↦ if k.1 ≤ 2 then k.1 - 1 else k.1 - 2
      left_inv := fun n ↦ by rcases n with _ | _ | n <;> simp
      right_inv := fun ⟨k, hk1, hk3⟩ ↦ by
        rcases (by omega : k = 1 ∨ k = 2 ∨ 4 ≤ k) with rfl | rfl | hk4
        exacts [rfl, rfl, by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk4; simp [show ¬ m + 4 ≤ 2 by omega]] }
  have hnon3 : (g 1 * g 2) * ∏' n : ℕ, g (n + 4) = nonThreeEulerProd ℓ q := by
    have hp := htail_mult.prod_mul_tprod_nat_mul' (f := h) (k := 2)
    simpa [Finset.prod_range_succ, show (∏' n : ℕ, h n) = nonThreeEulerProd ℓ q from
      (tprod_congr fun n ↦ by rcases n with _ | _ | n <;> rfl).trans
        (e.tprod_eq fun k ↦ nonThreeEulerFactor ℓ k q)] using hp
  rw [momentGenFun, ← hfull, ← hnon3]; dsimp only [g]; push_cast; ring

/-- Agreement `momentGenFun ℓ q = momentEulerProd ℓ q` on `Metric.ball 0 (poleRadius ℓ)`. -/
theorem momentGenFun_eq_momentEulerProd_of_mem_ball {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ}
    (hq : q ∈ Metric.ball (0 : ℂ) (poleRadius ℓ)) : momentGenFun ℓ q = momentEulerProd ℓ q :=
  momentGenFun_eq_momentEulerProd ℓ
    (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hq).trans (poleRadius_lt_one hℓ)))

/-- Complex differentiability of `momentEulerProd ℓ` at any `q₀ ∈ Metric.ball 0 1` avoiding
denominator zeros `k ^ ℓ * q₀ ^ k = 1`. -/
theorem differentiableAt_momentEulerProd (ℓ : ℕ) {q₀ : ℂ} (hq₀ : q₀ ∈ Metric.ball (0 : ℂ) 1)
    (hzeros : ∀ k : ℕ+, 1 - (k.1 : ℂ) ^ ℓ * q₀ ^ k.1 ≠ 0) :
    DifferentiableAt ℂ (momentEulerProd ℓ) q₀ := by
  let r : ℝ := (‖q₀‖ + 1) / 2
  have hq0_r : ‖q₀‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hq₀]
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) ^ ℓ * r ^ k
  have hu_sum : Summable u := summable_pow_mul_geometric_of_norm_lt_one ℓ (by
    dsimp [r]; rw [abs_of_nonneg (by positivity)]; linarith [mem_ball_zero_iff.mp hq₀])
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (hu_sum.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  let w : ℕ → ℂ → ℂ := fun n q ↦ ((n + K₀ + 1 : ℕ) : ℂ) ^ ℓ * q ^ (n + K₀ + 1)
  let tailF : ℕ → ℂ → ℂ := fun n q ↦ (1 - w n q)⁻¹
  have htail_le (n : ℕ) {q : ℂ} (hqU : q ∈ U) : ‖w n q‖ ≤ u (n + K₀ + 1) := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg q) (mem_ball_zero_iff.mp hqU).le _) (by positivity)
  have htail_ne (n : ℕ) {q : ℂ} (hqU : q ∈ U) : 1 - w n q ≠ 0 := fun h0 ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (w n q); rw [h0, norm_zero, norm_one] at h1
    linarith [(htail_le n hqU).trans (hK₀ _ (by omega))]
  have htail_cont : ∀ n : ℕ, ContinuousOn (fun q ↦ tailF n q - 1) U := fun n ↦
    ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow _))).inv₀
      (fun q hqU h0 ↦ htail_ne n hqU (by dsimp only [w]; exact h0))).sub continuousOn_const
  have hloc := ((hu_sum.comp_injective (add_left_injective (K₀ + 1))).mul_left
      2).hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball
    (Eventually.of_forall fun n q hqU ↦ by
      dsimp only [Function.comp_def]; rw [← add_assoc]
      exact (norm_inv_one_sub_sub_one_le ((htail_le n hqU).trans (hK₀ _ (by omega)))).trans
        (by linarith [htail_le n hqU])) htail_cont
  have htail_diff : DifferentiableOn ℂ (fun q ↦ ∏' n : ℕ, tailF n q) U := by
    refine (hloc.differentiableOn (Eventually.of_forall fun s ↦ ?_) Metric.isOpen_ball).congr
      fun q _ ↦ tprod_congr fun n ↦ (add_sub_cancel 1 (tailF n q)).symm
    have hterm : ∀ n ∈ s, DifferentiableOn ℂ (fun q ↦ 1 + (tailF n q - 1)) U := fun n _ q hqU ↦ by
      simp_rw [add_sub_cancel]; exact (((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const _).mul (differentiableAt_pow _))).inv
        (htail_ne n hqU)).differentiableWithinAt
    simpa only [Finset.prod_fn] using DifferentiableOn.finsetProd hterm
  have hhead_at : DifferentiableAt ℂ (∏ i ∈ Finset.range K₀,
      fun q : ℂ ↦ (1 - ((i + 1 : ℕ) : ℂ) ^ ℓ * q ^ (i + 1))⁻¹) q₀ :=
    DifferentiableAt.finsetProd fun i _ ↦ ((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const _).mul (differentiableAt_pow _))).inv (hzeros ⟨i + 1, by omega⟩)
  rw [Finset.prod_fn] at hhead_at
  refine (hhead_at.mul (htail_diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq0_r)))).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq0_r)] with q hqU
  have htail_mult : Multipliable fun n : ℕ ↦ tailF n q := multipliable_inv_one_sub_of_summable
    ((hu_sum.comp_injective (add_left_injective (K₀ + 1))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ by dsimp only [Function.comp_def]; simpa [add_assoc] using htail_le n hqU)
  have hp := htail_mult.prod_mul_tprod_nat_mul'
    (f := fun n ↦ (1 - ((n + 1 : ℕ) : ℂ) ^ ℓ * q ^ (n + 1))⁻¹) (k := K₀)
  rw [show (∏' n : ℕ, (1 - ((n + 1 : ℕ) : ℂ) ^ ℓ * q ^ (n + 1))⁻¹) = momentEulerProd ℓ q from
    (tprod_pnat_eq_tprod_succ (f := fun k : ℕ ↦ (1 - (k : ℂ) ^ ℓ * q ^ k)⁻¹)).symm] at hp
  simpa [tailF, w, add_right_comm] using hp.symm

/-- Complex differentiability of `momentEulerProd ℓ` on the singularity-free locus
of `|q| < 1`. -/
theorem differentiableOn_momentEulerProd (ℓ : ℕ) :
    DifferentiableOn ℂ (momentEulerProd ℓ)
      {q ∈ Metric.ball (0 : ℂ) 1 | ∀ k : ℕ+, 1 - (k.1 : ℂ) ^ ℓ * q ^ k.1 ≠ 0} :=
  fun _ hq ↦ (differentiableAt_momentEulerProd ℓ hq.1 hq.2).differentiableWithinAt

/-! ### Simple poles of `F_ℓ` on `Metric.ball 0 (outerRadius ℓ)` -/

/-- The `j`-th dominant pole `ζ_j = exp(2π i j / 3) * 3^(-ℓ / 3)` of `F_ℓ(q)`. -/
noncomputable def polePoint (ℓ j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 3) * (3 : ℂ) ^ (-((ℓ : ℂ) / 3))

/-- Definitional unfolding of `polePoint`. -/
theorem polePoint_def (ℓ j : ℕ) : polePoint ℓ j = Complex.exp (2 * Real.pi * Complex.I *
    (j : ℂ) / 3) * (3 : ℂ) ^ (-((ℓ : ℂ) / 3)) := by rw [polePoint]

/-- Expresses `polePoint ℓ j` using the real radius `(poleRadius ℓ : ℂ)`. -/
theorem polePoint_eq_exp_mul_poleRadius (ℓ j : ℕ) : polePoint ℓ j =
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 3) * (poleRadius ℓ : ℂ) := by
  rw [polePoint, poleRadius, Complex.ofReal_cpow (by norm_num)]; push_cast; rfl

/-- The finite set `{ζ_1, ζ_2, ζ_3}` of dominant simple poles of `F_ℓ`. -/
noncomputable def poleSet (ℓ : ℕ) : Finset ℂ := {polePoint ℓ 1, polePoint ℓ 2, polePoint ℓ 3}

/-- Definitional unfolding of `poleSet`. -/
theorem poleSet_def (ℓ : ℕ) :
    poleSet ℓ = {polePoint ℓ 1, polePoint ℓ 2, polePoint ℓ 3} := by rw [poleSet]

/-- The normalized polar coefficient `c(ζ) = (1 / 3) * nonThreeEulerProd ℓ ζ` on `poleSet ℓ`. -/
noncomputable def poleCoeff (ℓ : ℕ) (ζ : ℂ) : ℂ := (1 / 3 : ℂ) * nonThreeEulerProd ℓ ζ

/-- Definitional unfolding of `poleCoeff`. -/
theorem poleCoeff_def (ℓ : ℕ) (ζ : ℂ) :
    poleCoeff ℓ ζ = (1 / 3 : ℂ) * nonThreeEulerProd ℓ ζ := by rw [poleCoeff]

/-- Every `polePoint ℓ j` satisfies `3 ^ ℓ * (polePoint ℓ j) ^ 3 = 1`. -/
theorem polePoint_cube (ℓ j : ℕ) : (3 : ℂ) ^ ℓ * (polePoint ℓ j) ^ 3 = 1 := by
  rw [polePoint_eq_exp_mul_poleRadius, mul_pow, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) *
      (2 * Real.pi * Complex.I * (j : ℂ) / 3) = ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    show (poleRadius ℓ : ℂ) ^ 3 = ((3 : ℂ) ^ ℓ)⁻¹ by
      simpa [poleRadius] using congrArg Complex.ofReal (rpow_neg_div_pow_mul 3 ℓ 1 (by decide)),
    mul_inv_cancel₀ (pow_ne_zero ℓ (by norm_num))]

/-- Every `polePoint ℓ j` has modulus `poleRadius ℓ`. -/
theorem norm_polePoint (ℓ j : ℕ) : ‖polePoint ℓ j‖ = poleRadius ℓ := by
  rw [polePoint_eq_exp_mul_poleRadius, norm_mul, Complex.norm_of_nonneg (poleRadius_pos ℓ).le,
    show Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 3) = Complex.exp
      (((2 * Real.pi * (j : ℝ) / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring_nf,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Every `polePoint ℓ j` is nonzero. -/
theorem polePoint_ne_zero (ℓ j : ℕ) : polePoint ℓ j ≠ 0 := fun h0 ↦
  (poleRadius_pos ℓ).ne (by simpa [h0] using norm_polePoint ℓ j)

/-- The three poles `polePoint ℓ 1`, `polePoint ℓ 2`, `polePoint ℓ 3` are pairwise distinct. -/
theorem polePoint_injOn (ℓ : ℕ) : Set.InjOn (polePoint ℓ) {1, 2, 3} := by
  intro i hi j hj hij; simp only [polePoint_eq_exp_mul_poleRadius] at hij
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (poleRadius_pos ℓ).ne') hij)
  have hint : (i : ℤ) = (j : ℤ) + 3 * m := by
    have h := congrArg (· * (3 / (2 * Real.pi * Complex.I))) hm
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at h
    exact_mod_cast (by linear_combination h : (i : ℂ) = (j : ℂ) + 3 * (m : ℂ))
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega

/-- Exact characterization of zeros of `1 - 3^ℓ * q^3 = 0` as membership in `poleSet ℓ`. -/
theorem one_sub_three_pow_mul_cube_eq_zero_iff {ℓ : ℕ} {q : ℂ} :
    1 - (3 : ℂ) ^ ℓ * q ^ 3 = 0 ↔ q ∈ poleSet ℓ := by
  rw [sub_eq_zero, eq_comm, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
    mul_pow_eq_one_iff ℓ (k := 3) (by decide) q, poleSet]
  simp only [Nat.cast_ofNat, ← poleRadius_def, ← polePoint_eq_exp_mul_poleRadius]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases (by rw [Finset.mem_Icc] at hj; omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;>
      simp
  · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    exacts [⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩, ⟨3, by simp, rfl⟩]

/-- Every `polePoint ℓ j` lies in `poleSet ℓ`. -/
theorem polePoint_mem_poleSet (ℓ j : ℕ) : polePoint ℓ j ∈ poleSet ℓ :=
  one_sub_three_pow_mul_cube_eq_zero_iff.mp (sub_eq_zero.mpr (polePoint_cube ℓ j).symm)

/-- Expresses `nonThreeEulerProd ℓ (polePoint ℓ j)` as `∏' k, momentConstFactor ℓ j k`. -/
theorem nonThreeEulerProd_polePoint_eq (ℓ j : ℕ) :
    nonThreeEulerProd ℓ (polePoint ℓ j) = ∏' k : NonThreePosNat, momentConstFactor ℓ j k := by
  rw [nonThreeEulerProd]; refine tprod_congr fun k ↦ ?_
  have hr : (poleRadius ℓ : ℂ) ^ k.1 = (3 : ℂ) ^ (-(((k.1 : ℂ) * (ℓ : ℂ)) / 3)) := by
    rw [poleRadius, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Complex.ofReal_cpow (by norm_num)]; push_cast; ring_nf
  rw [nonThreeEulerFactor, momentConstFactor_def, polePoint_eq_exp_mul_poleRadius, mul_pow,
    ← Complex.exp_nat_mul, hr, show (k.1 : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / 3) =
      2 * Real.pi * Complex.I * (j : ℂ) * (k.1 : ℂ) / 3 by ring]; ring_nf

/-- Explicit product form of `poleCoeff ℓ (polePoint ℓ j)`. -/
theorem poleCoeff_polePoint_eq (ℓ j : ℕ) : poleCoeff ℓ (polePoint ℓ j) =
    (1 / 3 : ℂ) * ∏' k : NonThreePosNat, momentConstFactor ℓ j k := by
  rw [poleCoeff, nonThreeEulerProd_polePoint_eq]

/-- For `1 ≤ ℓ`, `nonThreeEulerProd ℓ (polePoint ℓ j)` is nonzero. -/
theorem nonThreeEulerProd_polePoint_ne_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℕ) :
    nonThreeEulerProd ℓ (polePoint ℓ j) ≠ 0 := nonThreeEulerProd_ne_zero hℓ <|
  mem_ball_zero_iff.mpr ((norm_polePoint ℓ j).symm ▸ poleRadius_lt_outerRadius hℓ)

/-- For `1 ≤ ℓ`, `poleCoeff ℓ (polePoint ℓ j)` is nonzero. -/
theorem poleCoeff_polePoint_ne_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℕ) :
    poleCoeff ℓ (polePoint ℓ j) ≠ 0 :=
  mul_ne_zero (by norm_num) (nonThreeEulerProd_polePoint_ne_zero hℓ j)

/-- Simple-pole meromorphic structure of `momentGenFun ℓ` on `Metric.ball 0 (outerRadius ℓ)`. -/
theorem hasSimplePolesOnBall_momentGenFun {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Combinatorics.Analytic.HasSimplePolesOnBall
      (momentGenFun ℓ) (poleSet ℓ) (poleCoeff ℓ) (outerRadius ℓ) := by
  have hmem_prop : ∀ ζ ∈ poleSet ℓ, ζ ∈ Metric.ball (0 : ℂ) (outerRadius ℓ) ∧ ζ ≠ 0 := by
    intro ζ hζ; simp only [poleSet, Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl <;> exact ⟨mem_ball_zero_iff.mpr
      ((norm_polePoint ℓ _).symm ▸ poleRadius_lt_outerRadius hℓ), polePoint_ne_zero ℓ _⟩
  refine ⟨outerRadius_pos ℓ, hmem_prop, fun q hq ↦ ?_, fun ζ hζ ↦ ?_⟩
  · exact ((((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const _).mul
        (differentiableAt_pow 3))).inv (mt one_sub_three_pow_mul_cube_eq_zero_iff.mp hq.2)).mul
      ((differentiableOn_nonThreeEulerProd hℓ).differentiableAt
        (Metric.isOpen_ball.mem_nhds hq.1))).differentiableWithinAt
  · obtain ⟨hζ_ball, hζ0⟩ := hmem_prop ζ hζ
    have hquad_cont : ContinuousAt (fun q : ℂ ↦ (1 + q / ζ + (q / ζ) ^ 2)⁻¹) ζ :=
      ContinuousAt.inv₀ ((continuousAt_const.add (continuousAt_id.div_const ζ)).add
        ((continuousAt_id.div_const ζ).pow 2)) (by rw [div_self hζ0]; norm_num)
    have hlim : Tendsto (fun q : ℂ ↦ (1 + q / ζ + (q / ζ) ^ 2)⁻¹ * nonThreeEulerProd ℓ q)
        (𝓝[≠] ζ) (𝓝 (poleCoeff ℓ ζ)) :=
      (show (1 + ζ / ζ + (ζ / ζ) ^ 2)⁻¹ * nonThreeEulerProd ℓ ζ = poleCoeff ℓ ζ by
        rw [div_self hζ0, poleCoeff]; ring_nf) ▸ (hquad_cont.mul
        ((differentiableOn_nonThreeEulerProd hℓ).differentiableAt
          (Metric.isOpen_ball.mem_nhds hζ_ball)).continuousAt).continuousWithinAt
    refine hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with q hq_ne
      rw [momentGenFun, show 1 - (3 : ℂ) ^ ℓ * q ^ 3 = (1 - q / ζ) * (1 + q / ζ + (q / ζ) ^ 2) by
        rw [eq_inv_of_mul_eq_one_left (sub_eq_zero.mp
          (one_sub_three_pow_mul_cube_eq_zero_iff.mpr hζ)).symm, div_pow]; field_simp [hζ0]; ring,
        mul_inv, mul_comm (1 + q / ζ + (q / ζ) ^ 2)⁻¹, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ fun h0 ↦ hq_ne ((div_eq_one_iff_eq hζ0).mp (sub_eq_zero.mp h0).symm),
        one_mul, mul_comm])

/-- Meromorphic continuation of `momentGenFun ℓ` to `Metric.ball 0 (outerRadius ℓ)`. -/
theorem meromorphicOn_momentGenFun {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    MeromorphicOn (momentGenFun ℓ) (Metric.ball (0 : ℂ) (outerRadius ℓ)) :=
  (hasSimplePolesOnBall_momentGenFun hℓ).meromorphicOn

/-- Polar asymptotic equivalence of `momentGenFun ℓ` at `polePoint ℓ j` for every `ℓ ≥ 1`. -/
theorem isEquivalent_momentGenFun_at_pole {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℕ) :
    momentGenFun ℓ ~[nhdsWithin (polePoint ℓ j) {polePoint ℓ j}ᶜ] (fun q ↦
      ((1 / 3 : ℂ) * ∏' k : NonThreePosNat, momentConstFactor ℓ j k) /
        (1 - q / polePoint ℓ j)) := by
  simpa only [poleCoeff_polePoint_eq] using (hasSimplePolesOnBall_momentGenFun
    hℓ).isEquivalent_at_pole (polePoint_mem_poleSet ℓ j) (poleCoeff_polePoint_ne_zero hℓ j)

end Papers.arxiv_2308_00123
