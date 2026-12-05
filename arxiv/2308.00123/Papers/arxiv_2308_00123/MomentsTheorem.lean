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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2308_00123.Defs
public import Papers.arxiv_2308_00123.GeneratingSeries

import PaperLib.Combinatorics.Analytic.MeromorphicTransfer
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Moment Asymptotics for the Partition Norm

Proves Theorem 1.2 of Bridges and Craig (`arXiv:2308.00123`) by
applying multi-pole meromorphic singularity transfer (`Combinatorics.Analytic.HasSimplePolesOnBall`)
to `momentGenFun ℓ` on `Metric.ball 0 (outerRadius ℓ)`:

1. **Polar sum identification**: `sum_poleSet_poleCoeff_mul_inv_pow` and
   `sum_poleSet_poleCoeff_mul_inv_div_pow` express the three-pole residue sum in terms of
   `momentConst ℓ (n % 3)` and `3 ^ (ℓ * n / 3)`.
2. **Exponentially small remainder and limit**: `isLittleO_partitionCount_mul_normMoment_sub` and
   `tendsto_rescaled_normMoment_sub_momentConst` establish `o(ρ ^ (-n))` remainders for every
   `0 < ρ < outerRadius ℓ` and convergence of `(p(n) * E_n(N^ℓ)) * 3 ^ (-ℓ n / 3)` to
   `c_ℓ^{(n % 3)}`.
3. **Reality and strict positivity of `c_ℓ^{(n_0)}`**: `momentConst_im_eq_zero`,
   `momentConst_re_pos`, and `exists_pos_le_norm_momentConst` deduce from Proposition 1.1
   (`maxPartitionNorm_real_eq`) along arithmetic progressions `3 * m + n₀ % 3` that
   `c_ℓ^{(n_0)} ∈ (0, ∞)` for every `ℓ ≥ 1`.
4. **Main asymptotic theorem**: `partitionCount_mul_normMoment_isEquivalent`,
   `normMoment_isEquivalent_complex`, `normMoment_isEquivalent`, and `normMomentInt_isEquivalent`
   prove `E_n(N^ℓ) ~ c_ℓ^{(n_0)} * 3 ^ (ℓ * n / 3) / p(n)` as `n → ∞`.

All results in this module hold under standard Lean axioms.

## Main declarations

- `sum_poleSet_poleCoeff_mul_inv_pow`, `sum_poleSet_poleCoeff_mul_inv_div_pow`.
- `isLittleO_partitionCount_mul_normMoment_sub`, `tendsto_rescaled_normMoment_sub_momentConst`.
- `momentConst_im_eq_zero`, `momentConst_re_pos`, `momentConst_ne_zero`,
  `momentConst_ofReal_re`, `exists_pos_le_norm_momentConst`.
- `partitionCount_mul_normMoment_isEquivalent`, `normMoment_isEquivalent_complex`,
  `normMoment_isEquivalent`, `normMomentInt_isEquivalent`, `normMomentInt_isEquivalent_int`.

## Source correspondence

Source: `main.tex` (`arXiv:2308.00123`):
- Theorem 1.2 (, lines 193–202) and Proof (lines 230–245):
  `partitionCount_mul_normMoment_isEquivalent`, `normMoment_isEquivalent_complex`,
  `normMoment_isEquivalent`, `normMomentInt_isEquivalent`, `normMomentInt_isEquivalent_int`.
- Remark 1.3(1) error-term bound (line 207): `isLittleO_partitionCount_mul_normMoment_sub`.

## Formalization Notes

None beyond the continuation-disc bound `2^{-\ell/2}` (`GeneratingSeries.lean`).
-/

public section

open Asymptotics Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_2308_00123

/-! ### Polar sum identification and remainder bounds -/

private lemma poleRadius_pow_eq_rpow (ℓ n : ℕ) :
    (poleRadius ℓ) ^ n = (3 : ℝ) ^ (-(((ℓ : ℝ) * (n : ℝ)) / 3)) := by
  rw [poleRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma inv_poleRadius_pow_eq_rpow (ℓ n : ℕ) :
    ((poleRadius ℓ) ^ n)⁻¹ = (3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) := by
  rw [poleRadius_pow_eq_rpow, ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

private lemma poleRadius_pow_mul_rpow (ℓ n : ℕ) :
    (3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) * (poleRadius ℓ) ^ n = 1 := by
  rw [← inv_poleRadius_pow_eq_rpow, inv_mul_cancel₀ (pow_ne_zero n (poleRadius_pos ℓ).ne')]

private lemma poleSet_eq_image_Icc (ℓ : ℕ) :
    poleSet ℓ = (Finset.Icc (1 : ℕ) 3).image (polePoint ℓ) := by
  rw [poleSet_def]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> simp

private lemma polePoint_injOn_Icc (ℓ : ℕ) :
    Set.InjOn (polePoint ℓ) ((Finset.Icc (1 : ℕ) 3 : Finset ℕ) : Set ℕ) := by
  intro a ha b hb hab
  have ha' : a ∈ ({1, 2, 3} : Set ℕ) := by
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha
    rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;> simp
  have hb' : b ∈ ({1, 2, 3} : Set ℕ) := by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hb
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl <;> simp
  exact polePoint_injOn ℓ ha' hb' hab

/-- Exact identification of the three-pole residue sum over `poleSet ℓ` with
`momentConst ℓ (n % 3) * 3 ^ (ℓ * n / 3)`. -/
theorem sum_poleSet_poleCoeff_mul_inv_pow (ℓ n : ℕ) :
    ∑ ζ ∈ poleSet ℓ, poleCoeff ℓ ζ * (ζ ^ n)⁻¹ =
      momentConst ℓ (n % 3) * (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) := by
  rw [poleSet_eq_image_Icc, Finset.sum_image (by
    intro a ha b hb hab
    exact polePoint_injOn_Icc ℓ ha hb hab)]
  have hterm (j : ℕ) :
      poleCoeff ℓ (polePoint ℓ j) * ((polePoint ℓ j) ^ n)⁻¹ =
        (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) / 3)) *
          ((1 / 3 : ℂ) * ∏' k : NonThreePosNat, momentConstFactor ℓ j k)) *
          (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) := by
    rw [poleCoeff_polePoint_eq, polePoint_eq_exp_mul_poleRadius, mul_pow, mul_inv,
      mul_comm ((Complex.exp _ ^ n)⁻¹), ← Complex.exp_nat_mul, ← Complex.exp_neg]
    have hexp :
        -((n : ℕ) * (2 * Real.pi * Complex.I * (j : ℂ) / 3)) =
          -(2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) / 3) := by
      ring
    have hr :
        ((poleRadius ℓ : ℂ) ^ n)⁻¹ = (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow, Complex.ofReal_inv] using
        congrArg Complex.ofReal (inv_poleRadius_pow_eq_rpow ℓ n)
    rw [hexp, hr]
    ring
  calc
    ∑ j ∈ Finset.Icc (1 : ℕ) 3, poleCoeff ℓ (polePoint ℓ j) * ((polePoint ℓ j) ^ n)⁻¹
        = ∑ j ∈ Finset.Icc (1 : ℕ) 3,
            (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) / 3)) *
              ((1 / 3 : ℂ) * ∏' k : NonThreePosNat, momentConstFactor ℓ j k)) *
              (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (∑ j ∈ Finset.Icc (1 : ℕ) 3,
            Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) / 3)) *
              ((1 / 3 : ℂ) * ∏' k : NonThreePosNat, momentConstFactor ℓ j k)) *
          (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) := (Finset.sum_mul _ _ _).symm
    _ = momentConst ℓ n * (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) := by
          rw [← momentConst_def]
    _ = momentConst ℓ (n % 3) * (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) := by
          rw [momentConst_mod_three]

/-- Normalized oscillatory prefactor sum on the circle `‖ζ‖ = poleRadius ℓ` equals
`momentConst ℓ (n % 3)`. -/
theorem sum_poleSet_poleCoeff_mul_inv_div_pow (ℓ n : ℕ) :
    ∑ ζ ∈ poleSet ℓ, poleCoeff ℓ ζ * ((ζ / (poleRadius ℓ : ℂ)) ^ n)⁻¹ =
      momentConst ℓ (n % 3) := by
  have hsum :
      ∑ ζ ∈ poleSet ℓ, poleCoeff ℓ ζ * ((ζ / (poleRadius ℓ : ℂ)) ^ n)⁻¹ =
        (∑ ζ ∈ poleSet ℓ, poleCoeff ℓ ζ * (ζ ^ n)⁻¹) * (poleRadius ℓ : ℂ) ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [div_pow, inv_div, div_eq_mul_inv]
    ring
  rw [hsum, sum_poleSet_poleCoeff_mul_inv_pow, mul_assoc,
    show (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) * (poleRadius ℓ : ℂ) ^ n = 1 by
      simpa [Complex.ofReal_pow, Complex.ofReal_mul] using
        congrArg Complex.ofReal (poleRadius_pow_mul_rpow ℓ n),
    mul_one]

/-- Exponentially small remainder after subtracting the dominant three-pole asymptotic for every
`0 < ρ < outerRadius ℓ`. -/
theorem isLittleO_partitionCount_mul_normMoment_sub {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < outerRadius ℓ) :
    (fun n : ℕ ↦ (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) -
        momentConst ℓ (n % 3) * (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ)) =o[atTop]
      (fun n : ℕ ↦ ((ρ : ℂ) ^ n)⁻¹) := by
  have hpoles := hasSimplePolesOnBall_momentGenFun hℓ
  have ho := hpoles.isLittleO_coeff_sub_sum_inv_pow (poleRadius_pos ℓ)
    (poleRadius_lt_outerRadius hℓ).le
    (fun ζ hζ ↦ by
      simp only [poleSet_def, Finset.mem_insert, Finset.mem_singleton] at hζ
      rcases hζ with rfl | rfl | rfl <;> rw [norm_polePoint])
    (fun z hz ↦ hasSum_normMoment_mul_pow hℓ hz) hρ0 hρ
  refine ho.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.sub_apply]
  rw [sum_poleSet_poleCoeff_mul_inv_pow]

/-- Rescaled coefficient remainder `(p(n) * E_n(N^ℓ)) * 3 ^ (-ℓ n / 3) - c_ℓ^{(n % 3)}` tends to
`0` as `n → ∞`. -/
theorem tendsto_rescaled_normMoment_sub_momentConst {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun n : ℕ ↦
        (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) *
          (((3 : ℝ) ^ (-(((ℓ : ℝ) * (n : ℝ)) / 3)) : ℝ) : ℂ) -
          momentConst ℓ (n % 3))
      atTop (nhds 0) := by
  have hpoles := hasSimplePolesOnBall_momentGenFun hℓ
  have hlim := hpoles.tendsto_norm_coeff_sub_mul_pow (poleRadius_pos ℓ)
    (poleRadius_lt_outerRadius hℓ).le
    (fun ζ hζ ↦ by
      simp only [poleSet_def, Finset.mem_insert, Finset.mem_singleton] at hζ
      rcases hζ with rfl | rfl | rfl <;> rw [norm_polePoint])
    (fun z hz ↦ hasSum_normMoment_mul_pow hℓ hz)
    (poleRadius_pos ℓ) (poleRadius_lt_outerRadius hℓ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hlim.congr fun n ↦ ?_
  have hpr : (poleRadius ℓ) ^ n = (3 : ℝ) ^ (-(((ℓ : ℝ) * (n : ℝ)) / 3)) :=
    poleRadius_pow_eq_rpow ℓ n
  have hmul :
      ((partitionCount n : ℂ) * (normMoment n ℓ : ℂ) -
          ∑ ζ ∈ poleSet ℓ, poleCoeff ℓ ζ * (ζ ^ n)⁻¹) *
        ((poleRadius ℓ : ℂ) ^ n) =
      (partitionCount n : ℂ) * (normMoment n ℓ : ℂ) *
        (((3 : ℝ) ^ (-(((ℓ : ℝ) * (n : ℝ)) / 3)) : ℝ) : ℂ) -
        momentConst ℓ (n % 3) := by
    have h1 : (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) * (poleRadius ℓ : ℂ) ^ n = 1 := by
      simpa [Complex.ofReal_pow, Complex.ofReal_mul] using
        congrArg Complex.ofReal (poleRadius_pow_mul_rpow ℓ n)
    have h2 : (poleRadius ℓ : ℂ) ^ n = (((3 : ℝ) ^ (-(((ℓ : ℝ) * (n : ℝ)) / 3)) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow] using congrArg Complex.ofReal hpr
    rw [sum_poleSet_poleCoeff_mul_inv_pow, sub_mul, mul_assoc (momentConst _ _), h1, mul_one, h2]
  rw [← hmul, norm_mul, norm_pow, Complex.norm_of_nonneg (poleRadius_pos ℓ).le]

/-! ### Reality and strict positivity of `momentConst ℓ n₀` -/

private lemma rpow_neg_mul_maxPartitionNorm_pow_ge {ℓ n : ℕ} (hn : 1 < n) :
    (4 * (3 : ℝ) ^ (-(4 / 3 : ℝ))) ^ ℓ ≤
      (maxPartitionNorm n : ℝ) ^ ℓ * (3 : ℝ) ^ (-(((ℓ : ℝ) * (n : ℝ)) / 3)) := by
  have hbase_le : 4 * (3 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ (maxPartitionNorm n : ℝ) *
      (3 : ℝ) ^ (-((n : ℝ) / 3)) := by
    rw [maxPartitionNorm_real_eq hn]
    have h4_le_2 : 4 * (3 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 2 * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _),
        ← Real.rpow_natCast ((3 : ℝ) ^ _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2_le_1 : 2 * (3 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), one_pow]
      norm_num
    split_ifs with h0 h1
    · rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      exact h4_le_2.trans h2_le_1
    · rw [mul_assoc, ← Real.rpow_add (by norm_num),
        show ((n : ℝ) - 4) / 3 + -((n : ℝ) / 3) = -(4 / 3 : ℝ) by ring]
    · rw [mul_assoc, ← Real.rpow_add (by norm_num),
        show ((n : ℝ) - 2) / 3 + -((n : ℝ) / 3) = -(2 / 3 : ℝ) by ring]
      exact h4_le_2
  have hmul := pow_le_pow_left₀ (by positivity) hbase_le ℓ
  rw [mul_pow (maxPartitionNorm n : ℝ) ((3 : ℝ) ^ _),
    ← Real.rpow_natCast ((3 : ℝ) ^ (-((n : ℝ) / 3))),
    ← Real.rpow_mul (by norm_num)] at hmul
  simpa [show -((n : ℝ) / 3) * (ℓ : ℝ) = -(((ℓ : ℝ) * (n : ℝ)) / 3) by ring] using hmul

private lemma rescaled_normMoment_ge_const {ℓ n : ℕ} (hn : 1 < n) :
    (4 * (3 : ℝ) ^ (-(4 / 3 : ℝ))) ^ ℓ ≤
      (partitionCount n : ℝ) * normMoment n ℓ * (3 : ℝ) ^ (-(((ℓ : ℝ) * (n : ℝ)) / 3)) := by
  obtain ⟨p, hp⟩ := exists_partitionNorm_eq_maxPartitionNorm n
  have hle : (maxPartitionNorm n : ℝ) ^ ℓ ≤ (partitionCount n : ℝ) * normMoment n ℓ := by
    rw [partitionCount_mul_normMoment, ← hp]
    exact Finset.single_le_sum (f := fun q : n.Partition ↦ (partitionNorm q : ℝ) ^ ℓ)
      (fun q _ ↦ pow_nonneg (Nat.cast_nonneg _) ℓ) (Finset.mem_univ p)
  exact (rpow_neg_mul_maxPartitionNorm_pow_ge hn).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

private lemma tendsto_rescaled_subseq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n₀ : ℕ) :
    Tendsto (fun m : ℕ ↦
        (((partitionCount (3 * m + n₀ % 3) : ℝ) * normMoment (3 * m + n₀ % 3) ℓ *
          (3 : ℝ) ^ (-(((ℓ : ℝ) * ((3 * m + n₀ % 3 : ℕ) : ℝ)) / 3)) : ℝ) : ℂ))
      atTop (nhds (momentConst ℓ n₀)) := by
  let sub : ℕ → ℕ := fun m ↦ 3 * m + n₀ % 3
  have hsub_atTop : Tendsto sub atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ ?_⟩
    dsimp [sub]; omega
  have hsub_lim := (tendsto_rescaled_normMoment_sub_momentConst hℓ).comp hsub_atTop
  have hmod (m : ℕ) : momentConst ℓ (sub m % 3) = momentConst ℓ n₀ := by
    have hrem : sub m % 3 = n₀ % 3 := by dsimp [sub]; omega
    rw [hrem, momentConst_mod_three]
  have hsub_add := hsub_lim.add_const (momentConst ℓ n₀)
  rw [zero_add] at hsub_add
  refine hsub_add.congr fun m ↦ ?_
  dsimp only [Function.comp_def, sub]
  rw [hmod m]
  push_cast
  rw [sub_add_cancel]

/-- For every `ℓ ≥ 1` and `n₀ : ℕ`, the asymptotic moment constant `momentConst ℓ n₀` has zero
imaginary part. -/
theorem momentConst_im_eq_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n₀ : ℕ) :
    (momentConst ℓ n₀).im = 0 := by
  have him := (Complex.continuous_im.tendsto _).comp (tendsto_rescaled_subseq hℓ n₀)
  simp only [Function.comp_def, Complex.ofReal_im] at him
  exact tendsto_nhds_unique (tendsto_const_nhds) him |>.symm

/-- For every `ℓ ≥ 1` and `n₀ : ℕ`, the real part of `momentConst ℓ n₀` is strictly positive
(bounded below by `(4 * 3 ^ (-4/3)) ^ ℓ`). -/
theorem momentConst_re_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n₀ : ℕ) :
    0 < (momentConst ℓ n₀).re := by
  have hre := (Complex.continuous_re.tendsto _).comp (tendsto_rescaled_subseq hℓ n₀)
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  have hge : ∀ᶠ m : ℕ in atTop,
      (4 * (3 : ℝ) ^ (-(4 / 3 : ℝ))) ^ ℓ ≤
        (partitionCount (3 * m + n₀ % 3) : ℝ) * normMoment (3 * m + n₀ % 3) ℓ *
          (3 : ℝ) ^ (-(((ℓ : ℝ) * ((3 * m + n₀ % 3 : ℕ) : ℝ)) / 3)) := by
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ rescaled_normMoment_ge_const (by omega)⟩
  have hlim_ge : (4 * (3 : ℝ) ^ (-(4 / 3 : ℝ))) ^ ℓ ≤ (momentConst ℓ n₀).re :=
    ge_of_tendsto hre hge
  exact lt_of_lt_of_le (by positivity) hlim_ge

/-- For every `ℓ ≥ 1` and `n₀ : ℕ`, `momentConst ℓ n₀` is nonzero. -/
theorem momentConst_ne_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n₀ : ℕ) :
    momentConst ℓ n₀ ≠ 0 := by
  intro h0
  have hpos := momentConst_re_pos hℓ n₀
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For every `ℓ ≥ 1` and `n₀ : ℕ`, `momentConst ℓ n₀` equals the real cast of its real part. -/
theorem momentConst_ofReal_re {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n₀ : ℕ) :
    ((momentConst ℓ n₀).re : ℂ) = momentConst ℓ n₀ :=
  Complex.ext rfl (momentConst_im_eq_zero hℓ n₀).symm

/-- Uniform positive lower bound on `‖momentConst ℓ (n % 3)‖` across all `n : ℕ`. -/
theorem exists_pos_le_norm_momentConst {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ δ > 0, ∀ n : ℕ, δ ≤ ‖momentConst ℓ (n % 3)‖ := by
  let δ : ℝ := min (momentConst ℓ 0).re (min (momentConst ℓ 1).re (momentConst ℓ 2).re)
  have hδ : 0 < δ :=
    lt_min (momentConst_re_pos hℓ 0) (lt_min (momentConst_re_pos hℓ 1) (momentConst_re_pos hℓ 2))
  refine ⟨δ, hδ, fun n ↦ ?_⟩
  have hre_le : (momentConst ℓ (n % 3)).re ≤ ‖momentConst ℓ (n % 3)‖ := by
    conv_rhs =>
      rw [← momentConst_ofReal_re hℓ (n % 3), Complex.norm_of_nonneg (momentConst_re_pos hℓ _).le]
  refine le_trans ?_ hre_le
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h]
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-! ### Main asymptotic formula (Theorem 1.2) -/

/-- Asymptotic equivalence for `p(n) * E_n(N^ℓ)` over `ℂ` for every `ℓ ≥ 1`. -/
theorem partitionCount_mul_normMoment_isEquivalent {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ (partitionCount n : ℂ) * (normMoment n ℓ : ℂ)) ~[atTop]
      (fun n : ℕ ↦ momentConst ℓ (n % 3) * (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ)) := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_le_norm_momentConst hℓ
  have hpoles := hasSimplePolesOnBall_momentGenFun hℓ
  have heq := hpoles.isEquivalent_coeff_of_sphere (poleRadius_pos ℓ) (poleRadius_lt_outerRadius hℓ)
    (fun ζ hζ ↦ by
      simp only [poleSet_def, Finset.mem_insert, Finset.mem_singleton] at hζ
      rcases hζ with rfl | rfl | rfl <;> rw [norm_polePoint])
    (fun z hz ↦ hasSum_normMoment_mul_pow hℓ hz)
    ⟨δ, hδ0, Eventually.of_forall fun n ↦ by
      rw [sum_poleSet_poleCoeff_mul_inv_div_pow]
      exact hδ n⟩
  exact heq.congr_right (Eventually.of_forall fun n ↦ sum_poleSet_poleCoeff_mul_inv_pow ℓ n)

/-- Complex-valued asymptotic equivalence `E_n(N^ℓ) ~ c_ℓ^{(n % 3)} * 3 ^ (ℓ n / 3) / p(n)`
for every `ℓ ≥ 1`. -/
theorem normMoment_isEquivalent_complex {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ (normMoment n ℓ : ℂ)) ~[atTop]
      (fun n : ℕ ↦ momentConst ℓ (n % 3) *
        (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) / (partitionCount n : ℂ)) := by
  have hdiv := (partitionCount_mul_normMoment_isEquivalent hℓ).div
    (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (partitionCount n : ℂ)) (l := atTop))
  refine hdiv.congr_left (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [mul_div_cancel_left₀ _ (partitionCount_cast_ne_zero n)]

/-- Real-valued asymptotic equivalence `E_n(N^ℓ) ~ (c_ℓ^{(n % 3)}).re * 3 ^ (ℓ n / 3) / p(n)`
for every `ℓ ≥ 1` (Theorem 1.2). -/
theorem normMoment_isEquivalent {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ normMoment n ℓ) ~[atTop]
      (fun n : ℕ ↦ (momentConst ℓ (n % 3)).re * (3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) /
        (partitionCount n : ℝ)) := by
  have hc := normMoment_isEquivalent_complex hℓ
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at hc ⊢
  · have hcomp := (Complex.continuous_re.tendsto 1).comp hc
    simp only [Function.comp_def, Complex.one_re] at hcomp
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Pi.div_apply]
    have hre_eq :
        (normMoment n ℓ : ℂ) /
            (momentConst ℓ (n % 3) * (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) /
              (partitionCount n : ℂ)) =
          ((normMoment n ℓ /
            ((momentConst ℓ (n % 3)).re * (3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) /
              (partitionCount n : ℝ)) : ℝ) : ℂ) := by
      rw [← momentConst_ofReal_re hℓ (n % 3)]
      push_cast
      rfl
    rw [hre_eq, Complex.ofReal_re]
  · refine Eventually.of_forall fun n h0 ↦ ?_
    have hnum : (momentConst ℓ (n % 3)).re * (3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) ≠ 0 :=
      mul_ne_zero (momentConst_re_pos hℓ (n % 3)).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne'
    exact div_ne_zero hnum (partitionCount_cast_ne_zero n) h0
  · refine Eventually.of_forall fun n h0 ↦ ?_
    have hnum :
        momentConst ℓ (n % 3) * (((3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (momentConst_ne_zero hℓ (n % 3))
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne')
    exact div_ne_zero hnum (partitionCount_cast_ne_zero n) h0

/-- Integer-exponent version of Theorem 1.2 for `ℓ : ℤ` with `1 ≤ ℓ` and `n : ℕ`. -/
theorem normMomentInt_isEquivalent {ℓ : ℤ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ normMomentInt n ℓ) ~[atTop]
      (fun n : ℕ ↦ (momentConstInt ℓ (n % 3 : ℕ)).re *
        (3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) / (partitionCount n : ℝ)) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by decide) hℓ
  have hℓnat : 1 ≤ ℓ.toNat := by omega
  have hmain := normMoment_isEquivalent hℓnat
  refine (hmain.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  · exact (normMomentInt_eq_toNat n hℓ0).symm
  · dsimp only
    have hcast_l : (ℓ.toNat : ℝ) = (ℓ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hℓ0
    rw [hcast_l, ← momentConstInt_natCast ℓ.toNat (n % 3), Int.toNat_of_nonneg hℓ0]

/-- Integer-indexed version of Theorem 1.2 for `ℓ : ℤ` with `1 ≤ ℓ` and `n : ℤ → ∞`, using the
least residue `n % 3`. -/
theorem normMomentInt_isEquivalent_int {ℓ : ℤ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℤ ↦ normMomentInt n.toNat ℓ) ~[atTop]
      (fun n : ℤ ↦ (momentConstInt ℓ (n % 3)).re *
        (3 : ℝ) ^ (((ℓ : ℝ) * (n : ℝ)) / 3) / (partitionCount n.toNat : ℝ)) := by
  have htend : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℤ), fun n hn ↦ by omega⟩
  have hcomp := (normMomentInt_isEquivalent hℓ).comp_tendsto htend
  refine hcomp.congr_right ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
  dsimp only [Function.comp_def]
  have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  have hmod : ((n.toNat % 3 : ℕ) : ℤ) = n % 3 := by omega
  have hnr : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnat
  rw [hmod, hnr]

/-- Intended-domain witness verifying the joint conclusion of `normMoment_isEquivalent` at
`ℓ = 1` and `ℓ = 2` together with real positivity of `momentConst`. -/
theorem momentsTheorem_one_two_witness :
    ((fun n : ℕ ↦ normMoment n 1) ~[atTop]
      (fun n : ℕ ↦ (momentConst 1 (n % 3)).re * (3 : ℝ) ^ (((1 : ℝ) * (n : ℝ)) / 3) /
        (partitionCount n : ℝ))) ∧
    ((fun n : ℕ ↦ normMoment n 2) ~[atTop]
      (fun n : ℕ ↦ (momentConst 2 (n % 3)).re * (3 : ℝ) ^ (((2 : ℝ) * (n : ℝ)) / 3) /
        (partitionCount n : ℝ))) ∧
    (0 < (momentConst 1 0).re ∧ 0 < (momentConst 1 1).re ∧ 0 < (momentConst 1 2).re) :=
  ⟨by simpa using normMoment_isEquivalent (ℓ := 1) (by decide),
    by simpa using normMoment_isEquivalent (ℓ := 2) (by decide),
    momentConst_re_pos (by decide) 0, momentConst_re_pos (by decide) 1,
    momentConst_re_pos (by decide) 2⟩

end Papers.arxiv_2308_00123
