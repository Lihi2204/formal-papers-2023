module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# Fourier Inversion, Lattice Local Limit Theorem, and Difference Bounds for Walks on `ℕ`

This module develops Fourier-analytic tools for finite-variance random walks on `ℕ` with
positive mass at `0` and unit step mean, used to analyze critical Galton–Watson leaf counts:

1. **Characteristic functions, variance, and lattice period**: `walkCharFun`, `centeredCharFun`,
   `walkVariance`, `walkPeriod`, multiplicativity under convolution powers
   (`walkCharFun_convolutionPower`), strict contraction of `‖centeredCharFun ν θ‖` away from
   `0` on `[-π / d, π / d]` (`exists_norm_centeredCharFun_le_of_le_abs`), global quadratic bound
   (`norm_centeredCharFun_sub_one_le`, `exists_norm_centeredCharFun_sub_one_le`), local
   quadratic limit at `0` (`tendsto_centeredCharFun_sub_one_div_sq`), and Gaussian decay on
   `[-π / d, π / d]` (`exists_norm_centeredCharFun_le_exp_neg_on_Icc`).
2. **Exact Fourier inversion and period reduction**: Fourier inversion for convolution powers
   (`convolutionPower_real_eq_integral`), vanishing outside the lattice period
   (`convolutionPower_real_eq_zero_of_not_dvd`), and period-reduced integral formula on the
   critical diagonal `n = d * q + 1`, `m = d * q` (`convolutionPower_real_diag_eq_integral_period`).
3. **Local limit theorem and quantitative difference/ratio bounds**: convergence of
   `√n · (ν^{*n})({n - 1})` (`tendsto_sqrt_mul_convolutionPower_diag`), two-sided `O(n^{-1/2})`
   bounds (`exists_bounds_convolutionPower_diag`), first-difference bound along the diagonal
   (`exists_diff_bound_convolutionPower_diag`), uniform relative-error bound for shifted diagonal
   ratios (`exists_uniform_ratio_bound_convolutionPower`), and ratio convergence
   (`tendsto_ratio_convolutionPower_diag`, `tendsto_ratio_convolutionPower_of_dvd`).

## Main declarations

- `Papers.arxiv_2305_03690.walkCharFun`, `Papers.arxiv_2305_03690.centeredCharFun`,
  `Papers.arxiv_2305_03690.walkVariance`, `Papers.arxiv_2305_03690.walkPeriod`.
- `Papers.arxiv_2305_03690.walkCharFun_convolutionPower`,
  `Papers.arxiv_2305_03690.exists_norm_centeredCharFun_le_of_le_abs`,
  `Papers.arxiv_2305_03690.tendsto_centeredCharFun_sub_one_div_sq`.
- `Papers.arxiv_2305_03690.convolutionPower_real_eq_integral`,
  `Papers.arxiv_2305_03690.convolutionPower_real_eq_zero_of_not_dvd`,
  `Papers.arxiv_2305_03690.convolutionPower_real_diag_eq_integral_period`.
- `Papers.arxiv_2305_03690.tendsto_sqrt_mul_convolutionPower_diag`,
  `Papers.arxiv_2305_03690.exists_bounds_convolutionPower_diag`,
  `Papers.arxiv_2305_03690.exists_diff_bound_convolutionPower_diag`,
  `Papers.arxiv_2305_03690.exists_uniform_ratio_bound_convolutionPower`,
  `Papers.arxiv_2305_03690.tendsto_ratio_convolutionPower_of_dvd`.

## Source correspondence

Supports the asymptotic leaf-count estimates in Boris Pittel, *Counting subtrees of the
branching process tree by the number of leaves*, `arXiv:2305.03690v1` (Section 1, equation
`(1.05)` at `main.tex:114`, and Section 4 at `main.tex:302–339`), proved under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_03690

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### Characteristic Functions, Variance, and Lattice Period -/

/-- Characteristic function of a measure `ν` on `ℕ`, evaluated at real frequency `θ : ℝ`. -/
@[expose] noncomputable def walkCharFun (ν : Measure ℕ) (θ : ℝ) : ℂ :=
  ∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) ∂ν

theorem walkCharFun_def (ν : Measure ℕ) (θ : ℝ) :
    walkCharFun ν θ = ∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) ∂ν := rfl

@[simp, grind =] theorem walkCharFun_apply (ν : Measure ℕ) (θ : ℝ) :
    walkCharFun ν θ = ∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) ∂ν := rfl

/-- Centered characteristic function `exp(-i θ) · walkCharFun ν θ` of a unit-mean measure `ν` on
`ℕ`, corresponding to shifted steps `k - 1`. -/
@[expose] noncomputable def centeredCharFun (ν : Measure ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (θ : ℂ)) * walkCharFun ν θ

theorem centeredCharFun_def (ν : Measure ℕ) (θ : ℝ) :
    centeredCharFun ν θ = Complex.exp (-Complex.I * (θ : ℂ)) * walkCharFun ν θ := rfl

@[simp, grind =] theorem centeredCharFun_apply (ν : Measure ℕ) (θ : ℝ) :
    centeredCharFun ν θ = Complex.exp (-Complex.I * (θ : ℂ)) * walkCharFun ν θ := rfl

/-- Variance of a unit-mean step distribution `ν` on `ℕ`, defined as
`∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂ν`. -/
@[expose] noncomputable def walkVariance (ν : Measure ℕ) : ℝ :=
  ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂ν

theorem walkVariance_def (ν : Measure ℕ) :
    walkVariance ν = ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂ν := rfl

@[simp, grind =] theorem walkVariance_apply (ν : Measure ℕ) :
    walkVariance ν = ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂ν := rfl

/-- Additive subgroup of `ℤ` generated by all `m : ℕ` carrying positive mass under `ν`. -/
@[expose] def walkSupportSubgroup (ν : Measure ℕ) : AddSubgroup ℤ :=
  AddSubgroup.closure {k : ℤ | ∃ m : ℕ, (m : ℤ) = k ∧ 0 < ν.real {m}}

theorem walkSupportSubgroup_def (ν : Measure ℕ) : walkSupportSubgroup ν =
    AddSubgroup.closure {k : ℤ | ∃ m : ℕ, (m : ℤ) = k ∧ 0 < ν.real {m}} := rfl

/-- Lattice period of a measure `ν` on `ℕ`, defined as the nonnegative generator of
`walkSupportSubgroup ν`. -/
@[expose] noncomputable def walkPeriod (ν : Measure ℕ) : ℕ :=
  ((Classical.choose (walkSupportSubgroup ν).isAddCyclic.exists_generator :
    walkSupportSubgroup ν) : ℤ).natAbs

theorem walkPeriod_def (ν : Measure ℕ) : walkPeriod ν =
    ((Classical.choose (walkSupportSubgroup ν).isAddCyclic.exists_generator :
      walkSupportSubgroup ν) : ℤ).natAbs := rfl

private lemma norm_cexp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Relation between `walkCharFun ν` and the characteristic function of the pushforward measure
on `ℝ`. -/
theorem walkCharFun_eq_charFun_map (ν : Measure ℕ) (θ : ℝ) :
    walkCharFun ν θ = charFun (ν.map (Nat.cast : ℕ → ℝ)) θ := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  rw [walkCharFun_apply, charFun_apply_real, integral_map hcast.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only [Function.comp_def]; congr 1; push_cast; ring

/-- The characteristic function of the `n`-th convolution power `ν.convolutionPower n` is
`walkCharFun ν θ ^ n`. -/
theorem walkCharFun_convolutionPower (ν : Measure ℕ) [IsFiniteMeasure ν] (n : ℕ) (θ : ℝ) :
    walkCharFun (ν.convolutionPower n) θ = walkCharFun ν θ ^ n := by
  have hmap : (ν.convolutionPower n).map (Nat.cast : ℕ → ℝ) =
      (ν.map (Nat.cast : ℕ → ℝ)).convolutionPower n := by
    simpa using Measure.map_convolutionPower ν (Nat.castAddMonoidHom ℝ)
      (measurable_of_countable _) n
  rw [walkCharFun_eq_charFun_map, walkCharFun_eq_charFun_map, hmap,
    Measure.charFun_convolutionPower]

theorem walkCharFun_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] : walkCharFun ν 0 = 1 := by
  simp [walkCharFun_apply]

theorem centeredCharFun_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    centeredCharFun ν 0 = 1 := by
  simp [centeredCharFun_apply]

theorem norm_walkCharFun_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (θ : ℝ) :
    ‖walkCharFun ν θ‖ ≤ 1 := by
  rw [walkCharFun_eq_charFun_map]; exact norm_charFun_le_one _

theorem norm_centeredCharFun_eq (ν : Measure ℕ) (θ : ℝ) :
    ‖centeredCharFun ν θ‖ = ‖walkCharFun ν θ‖ := by
  rw [centeredCharFun_apply, norm_mul,
    show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
    norm_cexp_I_mul_real, one_mul]

theorem norm_centeredCharFun_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (θ : ℝ) :
    ‖centeredCharFun ν θ‖ ≤ 1 := by
  rw [norm_centeredCharFun_eq]; exact norm_walkCharFun_le_one ν θ

theorem continuous_walkCharFun (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Continuous (walkCharFun ν) := by
  rw [show walkCharFun ν = fun θ : ℝ ↦ charFun (ν.map (Nat.cast : ℕ → ℝ)) θ from
    funext (walkCharFun_eq_charFun_map ν)]
  exact continuous_charFun

theorem continuous_centeredCharFun (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Continuous (centeredCharFun ν) :=
  (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ))).mul
    (continuous_walkCharFun ν)

theorem centeredCharFun_eq_integral (ν : Measure ℕ) (θ : ℝ) :
    centeredCharFun ν θ = ∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) ∂ν := by
  rw [centeredCharFun_apply, walkCharFun_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only; rw [← Complex.exp_add]; congr 1; ring

/-- Every atom `m` with positive mass `0 < ν.real {m}` is divisible by `walkPeriod ν`. -/
theorem walkPeriod_dvd_of_pos {ν : Measure ℕ} {m : ℕ} (hm : 0 < ν.real {m}) :
    walkPeriod ν ∣ m := by
  have hg := Classical.choose_spec (walkSupportSubgroup ν).isAddCyclic.exists_generator
  obtain ⟨k, hk⟩ := hg ⟨(m : ℤ), AddSubgroup.subset_closure ⟨m, rfl, hm⟩⟩
  have hmul : k * ((Classical.choose
      (walkSupportSubgroup ν).isAddCyclic.exists_generator : walkSupportSubgroup ν) : ℤ) =
      (m : ℤ) := by
    simpa [zsmul_eq_mul] using congrArg Subtype.val hk
  exact Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr ⟨k, by rw [mul_comm]; exact hmul.symm⟩)

private lemma intCast_walkPeriod_mem_walkSupportSubgroup (ν : Measure ℕ) :
    ((walkPeriod ν : ℕ) : ℤ) ∈ walkSupportSubgroup ν := by
  let g := Classical.choose (walkSupportSubgroup ν).isAddCyclic.exists_generator
  rcases Int.natAbs_eq (g : ℤ) with hpos | hneg
  · rw [walkPeriod_def]; exact hpos ▸ g.2
  · have hneg_mem : -(g : ℤ) ∈ walkSupportSubgroup ν := neg_mem g.2
    have hcast : ((g : ℤ).natAbs : ℤ) = -(g : ℤ) := by omega
    rw [walkPeriod_def, hcast]
    exact hneg_mem

private lemma integrable_natCast_of_mean {ν : Measure ℕ}
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1) : Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
  Integrable.of_integral_ne_zero (by rw [hmean]; exact one_ne_zero)

private lemma integrable_sub_one_sq {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1) (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) ν := by
  rw [show (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) = fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 by
    ext k; ring]
  exact (hvar.sub ((integrable_natCast_of_mean hmean).const_mul 2)).add (integrable_const 1)

/-- For any unit-mean probability measure `ν` on `ℕ`, the lattice period `walkPeriod ν` is
strictly positive. -/
theorem walkPeriod_pos {ν : Measure ℕ}
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1) : 0 < walkPeriod ν := by
  by_contra hle
  have hd0 : walkPeriod ν = 0 := Nat.eq_zero_of_not_pos hle
  have hzero : ∀ m : ℕ, m ≠ 0 → ν.real {m} = 0 := fun m hm_ne ↦ by
    by_contra hne
    have hdvd : walkPeriod ν ∣ m :=
      walkPeriod_dvd_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne))
    rw [hd0, zero_dvd_iff] at hdvd; exact hm_ne hdvd
  have hint : ∫ k : ℕ, (k : ℝ) ∂ν = 0 := by
    rw [integral_countable (integrable_natCast_of_mean hmean)]
    have hfun0 : (fun k : ℕ ↦ ν.real {k} • (k : ℝ)) = fun _ ↦ 0 := by
      ext k; rcases eq_or_ne k 0 with rfl | hk_ne
      · simp
      · simp [hzero k hk_ne]
    rw [hfun0, tsum_zero]
  linarith

/-- For a unit-mean finite-variance probability measure `ν` on `ℕ` with `0 < ν.real {0}`, the
variance `walkVariance ν` is strictly positive. -/
theorem walkVariance_pos {ν : Measure ℕ} [IsFiniteMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) : 0 < walkVariance ν := by
  have hle : ν.real {0} ≤ walkVariance ν := by
    calc ν.real {0}
        = ∫ _ in ({0} : Set ℕ), (1 : ℝ) ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ k in ({0} : Set ℕ), ((k : ℝ) - 1) ^ 2 ∂ν := by
          refine setIntegral_congr_fun (measurableSet_singleton 0) fun k hk ↦ ?_
          rw [Set.mem_singleton_iff] at hk; subst hk; norm_num
      _ ≤ ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂ν :=
          setIntegral_le_integral (integrable_sub_one_sq hmean hvar)
            (ae_of_all _ fun k ↦ sq_nonneg _)
      _ = walkVariance ν := rfl
  exact h0.trans_le hle

private lemma eq_one_of_norm_eq_one_of_re_eq_one {w : ℂ} (hnorm : ‖w‖ = 1) (hre : w.re = 1) :
    w = 1 := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hnsq := Complex.normSq_eq_norm_sq w
    rw [hnorm, one_pow, Complex.normSq_apply, ← sq, ← sq] at hnsq; exact hnsq
  exact Complex.ext hre (sq_eq_zero_iff.mp (by rw [hre, one_pow] at hsq; linarith))

private lemma norm_centeredCharFun_lt_one_of_mem_Icc_ne_zero {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    {θ : ℝ} (hmem : θ ∈ Set.Icc (-Real.pi / (walkPeriod ν : ℝ)) (Real.pi / (walkPeriod ν : ℝ)))
    (hne : θ ≠ 0) : ‖centeredCharFun ν θ‖ < 1 := by
  rw [norm_centeredCharFun_eq]
  refine lt_of_le_of_ne (norm_walkCharFun_le_one ν θ) fun hnorm1 ↦ ?_
  let z : ℂ := walkCharFun ν θ
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm1]; exact one_ne_zero)
  have hzinv_norm : ‖z⁻¹‖ = 1 := by rw [norm_inv, hnorm1, inv_one]
  have hunit : ∀ k : ℕ, ‖z⁻¹ * Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))‖ = 1 := fun k ↦ by
    rw [norm_mul, hzinv_norm, one_mul,
      show Complex.I * (θ : ℂ) * (k : ℂ) = Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      norm_cexp_I_mul_real]
  let f : ℕ → ℝ := fun k ↦ 1 - (z⁻¹ * Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))).re
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    dsimp only [f]; linarith [(Complex.re_le_norm _).trans (hunit k).le]
  have hf_int : Integrable f ν := by
    refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 2
      (ae_of_all _ fun k ↦ ?_)
    dsimp only [f]; rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn k)]
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hunit k).le)]
  have hint_cexp : Integrable (fun k : ℕ ↦ Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) ν := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun k ↦ ?_)
    rw [show Complex.I * (θ : ℂ) * (k : ℂ) = Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      norm_cexp_I_mul_real]
  have hf_integral : ∫ k : ℕ, f k ∂ν = 0 := by
    have h2 : ∫ k : ℕ, (z⁻¹ * Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))).re ∂ν = 1 := by
      change ∫ k : ℕ, Complex.reCLM (z⁻¹ * Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) ∂ν = 1
      rw [Complex.reCLM.integral_comp_comm (hint_cexp.const_mul z⁻¹), integral_const_mul]
      change (z⁻¹ * z).re = 1; rw [inv_mul_cancel₀ hz_ne, Complex.one_re]
    refine (integral_sub (integrable_const (1 : ℝ))
      (Complex.reCLM.integrable_comp (hint_cexp.const_mul z⁻¹))).trans ?_
    rw [integral_const, smul_eq_mul, probReal_univ, mul_one]
    change 1 - ∫ k : ℕ, (z⁻¹ * Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))).re ∂ν = 0
    rw [h2, sub_self]
  have hatom : ∀ k : ℕ, 0 < ν.real {k} →
      Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) = z := fun k hk_pos ↦ by
    have hle0 : ν.real {k} * f k ≤ 0 := by
      calc ν.real {k} * f k
          = ∫ _ in ({k} : Set ℕ), f k ∂ν := by rw [setIntegral_const, smul_eq_mul]
        _ = ∫ x in ({k} : Set ℕ), f x ∂ν := by
            refine setIntegral_congr_fun (measurableSet_singleton k) fun x hx ↦ ?_
            rw [Set.mem_singleton_iff] at hx; subst hx; rfl
        _ ≤ ∫ x : ℕ, f x ∂ν := setIntegral_le_integral hf_int (ae_of_all _ hf_nn)
        _ = 0 := hf_integral
    have hfk0 : f k = 0 :=
      (mul_eq_zero.mp (le_antisymm hle0 (mul_nonneg measureReal_nonneg (hf_nn k)))).resolve_left
        hk_pos.ne'
    have hw1 := eq_one_of_norm_eq_one_of_re_eq_one (hunit k) (by dsimp only [f] at hfk0; linarith)
    calc Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))
        = z * (z⁻¹ * Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
      _ = z := by rw [hw1, mul_one]
  have hz1 : z = 1 := by simpa using (hatom 0 h0).symm
  let H : AddSubgroup ℤ :=
    { carrier := {m : ℤ | Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) = 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Int.cast_add] at ha hb ⊢
        rw [mul_add, Complex.exp_add, ha, hb, mul_one]
      neg_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, Int.cast_neg] at ha ⊢
        rw [mul_neg, Complex.exp_neg, ha, inv_one] }
  have hsub : walkSupportSubgroup ν ≤ H :=
    (AddSubgroup.closure_le H).2 fun m ⟨k, hk_eq, hk_pos⟩ ↦ by
      subst hk_eq
      change Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) = 1
      exact (hatom k hk_pos).trans hz1
  have hd_exp : Complex.exp (Complex.I * (θ : ℂ) * ((walkPeriod ν : ℕ) : ℂ)) = 1 :=
    hsub (intCast_walkPeriod_mem_walkSupportSubgroup ν)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hd_exp
  have hreal : θ * (walkPeriod ν : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    have hL : (Complex.I * (θ : ℂ) * ((walkPeriod ν : ℕ) : ℂ)).im = θ * (walkPeriod ν : ℝ) := by
      simp [Complex.mul_im]
    have hR : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      simp [Complex.mul_im]
    rw [hL, hR] at him; exact him
  have hd_pos : (0 : ℝ) < (walkPeriod ν : ℝ) := Nat.cast_pos.mpr (walkPeriod_pos hmean)
  have hprod_le : θ * (walkPeriod ν : ℝ) ≤ Real.pi :=
    (mul_le_mul_of_nonneg_right hmem.2 hd_pos.le).trans_eq (div_mul_cancel₀ _ hd_pos.ne')
  have hprod_ge : -Real.pi ≤ θ * (walkPeriod ν : ℝ) :=
    (div_mul_cancel₀ _ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right hmem.1 hd_pos.le)
  have hn_lt_one : n < 1 := by rw [← Int.cast_lt (R := ℝ)]; push_cast; nlinarith [Real.pi_pos]
  have hn_gt_neg_one : -1 < n := by rw [← Int.cast_lt (R := ℝ)]; push_cast; nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, zero_mul] at hreal
  exact hne ((mul_eq_zero.mp hreal).resolve_right hd_pos.ne')

/-- Strict uniform contraction of `‖centeredCharFun ν θ‖` away from `0` on `[-π / d, π / d]`,
where `d = walkPeriod ν`. -/
theorem exists_norm_centeredCharFun_le_of_le_abs {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ θ ∈ Set.Icc (-Real.pi / (walkPeriod ν : ℝ)) (Real.pi / (walkPeriod ν : ℝ)),
        δ ≤ |θ| → ‖centeredCharFun ν θ‖ ≤ ρ := by
  let d : ℝ := (walkPeriod ν : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (walkPeriod_pos hmean)
  by_cases hcase : Real.pi / d < δ
  · refine ⟨0, le_rfl, zero_lt_one, fun θ hmem habs ↦ ?_⟩
    have habs_le : |θ| ≤ Real.pi / d :=
      abs_le.mpr ⟨by linarith [hmem.1, show -Real.pi / d = -(Real.pi / d) by ring], hmem.2⟩
    linarith
  · push Not at hcase
    let K : Set ℝ := Set.Icc (-Real.pi / d) (Real.pi / d) ∩ {θ : ℝ | δ ≤ |θ|}
    have hK_compact : IsCompact K :=
      isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    have hK_nonempty : K.Nonempty := by
      refine ⟨δ, ⟨?_, hcase⟩, by change δ ≤ |δ|; rw [abs_of_pos hδ_pos]⟩
      have hneg : -Real.pi / d ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hd_pos.le
      linarith
    obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
      hK_compact.exists_isMaxOn hK_nonempty (continuous_centeredCharFun ν).norm.continuousOn
    refine ⟨‖centeredCharFun ν θ₀‖, norm_nonneg _, ?_, fun θ hmem habs ↦ hθ₀_max ⟨hmem, habs⟩⟩
    have hθ₀_ne : θ₀ ≠ 0 := fun h0_eq ↦ by
      have hle : δ ≤ |θ₀| := hθ₀_mem.2; rw [h0_eq, abs_zero] at hle; linarith
    exact norm_centeredCharFun_lt_one_of_mem_Icc_ne_zero h0 hmean hθ₀_mem.1 hθ₀_ne

private lemma hasDerivAt_cexp_I_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  simpa [mul_comm] using hlin.cexp

private lemma norm_cexp_I_mul_ofReal_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.I * Complex.exp (Complex.I * (s : ℂ))) volume 0 x :=
    (by fun_prop : Continuous fun s : ℝ ↦
      Complex.I * Complex.exp (Complex.I * (s : ℂ))).intervalIntegrable 0 x
  have heq :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_cexp_I_mul t) hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at heq
  rw [← heq]
  calc ‖∫ s in (0 : ℝ)..x, Complex.I * Complex.exp (Complex.I * (s : ℂ))‖
      ≤ |∫ _ in (0 : ℝ)..x, (1 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ fun s ↦ ?_)
          ((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 x)
        rw [norm_mul, Complex.norm_I, one_mul, norm_cexp_I_mul_real]
    _ = |x| := by simp

private lemma norm_cexp_I_mul_ofReal_sub_one_sub_I_mul_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)‖ ≤ x ^ 2 / 2 := by
  let F : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)
  let f : ℝ → ℂ := fun s ↦ Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)
  have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt F (f t) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    convert ((hasDerivAt_cexp_I_mul t).sub_const 1).sub h2 using 1
    dsimp only [f]; ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous f).intervalIntegrable 0 x)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at heq
  change ‖F x‖ ≤ x ^ 2 / 2; rw [← heq]
  rcases le_total 0 x with hx | hx
  · calc ‖∫ s in (0 : ℝ)..x, f s‖
        ≤ |∫ s in (0 : ℝ)..x, s| := by
          refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
            (continuous_id.intervalIntegrable 0 x)
          refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
          rw [Set.uIoc_of_le hx] at hs
          dsimp only [f]; rw [norm_mul, Complex.norm_I, one_mul]
          exact (norm_cexp_I_mul_ofReal_sub_one_le s).trans_eq (abs_of_pos hs.1)
      _ = x ^ 2 / 2 := by
          rw [integral_id, zero_pow two_ne_zero, sub_zero,
            abs_of_nonneg (div_nonneg (sq_nonneg x) zero_le_two)]
  · calc ‖∫ s in (0 : ℝ)..x, f s‖
        ≤ |∫ s in (0 : ℝ)..x, -s| := by
          refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
            (continuous_neg.intervalIntegrable 0 x)
          refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
          rw [Set.uIoc_of_ge hx] at hs
          dsimp only [f]; rw [norm_mul, Complex.norm_I, one_mul]
          exact (norm_cexp_I_mul_ofReal_sub_one_le s).trans_eq (abs_of_nonpos hs.2)
      _ = x ^ 2 / 2 := by
          rw [intervalIntegral.integral_neg, integral_id, zero_pow two_ne_zero, sub_zero,
            abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg x) zero_le_two)]

private lemma norm_cexp_I_mul_ofReal_quadratic_rem_le_cube (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) + (x : ℂ) ^ 2 / 2‖ ≤
      |x| ^ 3 / 6 := by
  let G : ℝ → ℂ := fun s ↦
    Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ) + (s : ℂ) ^ 2 / 2
  let g : ℝ → ℂ := fun s ↦
    Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt G (g t) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have h3 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 / 2) (t : ℂ) t := by
      simpa using ((hasDerivAt_pow 2 t).ofReal_comp).div_const 2
    convert (((hasDerivAt_cexp_I_mul t).sub_const 1).sub h2).add h3 using 1
    dsimp only [g]; ring_nf; rw [Complex.I_sq]; ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous g).intervalIntegrable 0 x)
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero] at heq
  change ‖G x‖ ≤ |x| ^ 3 / 6; rw [← heq]
  calc ‖∫ s in (0 : ℝ)..x, g s‖
      ≤ |∫ s in (0 : ℝ)..x, s ^ 2 / 2| := by
        refine intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ fun s ↦ ?_)
          ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 / 2).intervalIntegrable 0 x)
        dsimp only [g]; rw [norm_mul, Complex.norm_I, one_mul]
        exact norm_cexp_I_mul_ofReal_sub_one_sub_I_mul_le s
    _ = |x ^ 3 / 6| := by
        rw [intervalIntegral.integral_div, integral_pow]
        norm_num; rw [div_div, show (3 : ℝ) * 2 = 6 by norm_num]
    _ = |x| ^ 3 / 6 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]

private lemma norm_cexp_I_mul_ofReal_quadratic_rem_le_sq (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) + (x : ℂ) ^ 2 / 2‖ ≤
      x ^ 2 := by
  calc ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) + (x : ℂ) ^ 2 / 2‖
      ≤ ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)‖ + ‖(x : ℂ) ^ 2 / 2‖ :=
        norm_add_le _ _
    _ ≤ x ^ 2 / 2 + x ^ 2 / 2 := by
        refine add_le_add (norm_cexp_I_mul_ofReal_sub_one_sub_I_mul_le x) ?_
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_ofNat]
    _ = x ^ 2 := by ring

private lemma centeredCharFun_sub_one_eq_integral {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1) (θ : ℝ) :
    centeredCharFun ν θ - 1 =
      ∫ k : ℕ, (Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1 -
        Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) ∂ν := by
  have hint_cexp : Integrable
      (fun k : ℕ ↦ Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1))) ν := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun k ↦ ?_)
    rw [show Complex.I * (θ : ℂ) * ((k : ℂ) - 1) =
        Complex.I * ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_I_mul_real]
  have hint_lin_real : Integrable (fun k : ℕ ↦ (k : ℝ) - 1) ν :=
    (integrable_natCast_of_mean hmean).sub (integrable_const 1)
  have hint_lin : Integrable (fun k : ℕ ↦ Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) ν := by
    have hcoe : Integrable (fun k : ℕ ↦ (((k : ℝ) - 1 : ℝ) : ℂ)) ν :=
      Complex.ofRealCLM.integrable_comp hint_lin_real
    simpa [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one] using
      hcoe.const_mul (Complex.I * (θ : ℂ))
  have hint_lin_zero : ∫ k : ℕ, Complex.I * (θ : ℂ) * ((k : ℂ) - 1) ∂ν = 0 := by
    have hcoe_eq : (fun k : ℕ ↦ Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) =
        fun k : ℕ ↦ (Complex.I * (θ : ℂ)) * (((k : ℝ) - 1 : ℝ) : ℂ) := by
      ext k; push_cast; rfl
    have hcoe_int : ∫ k : ℕ, Complex.ofRealCLM ((k : ℝ) - 1) ∂ν =
        Complex.ofRealCLM (∫ k : ℕ, ((k : ℝ) - 1) ∂ν) :=
      Complex.ofRealCLM.integral_comp_comm hint_lin_real
    have hmean_sub : ∫ k : ℕ, ((k : ℝ) - 1) ∂ν = 0 := by
      rw [integral_sub (integrable_natCast_of_mean hmean) (integrable_const 1), hmean]; simp
    rw [hcoe_eq, integral_const_mul]
    change (Complex.I * (θ : ℂ)) * ∫ k : ℕ, Complex.ofRealCLM ((k : ℝ) - 1) ∂ν = 0
    rw [hcoe_int, hmean_sub]; simp
  have h1 : ∫ k : ℕ, (Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1) ∂ν =
      (∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) ∂ν) - 1 := by
    simpa using integral_sub hint_cexp (integrable_const (1 : ℂ))
  have h2 : ∫ k : ℕ, (Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1 -
        Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) ∂ν =
      (∫ k : ℕ, (Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1) ∂ν) -
        ∫ k : ℕ, Complex.I * (θ : ℂ) * ((k : ℂ) - 1) ∂ν :=
    integral_sub (hint_cexp.sub (integrable_const 1)) hint_lin
  rw [centeredCharFun_eq_integral, h2, h1, hint_lin_zero, sub_zero]

/-- Global quadratic upper bound `‖centeredCharFun ν θ - 1‖ ≤ (walkVariance ν / 2) * θ ^ 2`. -/
theorem norm_centeredCharFun_sub_one_le {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) (θ : ℝ) :
    ‖centeredCharFun ν θ - 1‖ ≤ (walkVariance ν / 2) * θ ^ 2 := by
  rw [centeredCharFun_sub_one_eq_integral hmean θ]
  have hint_dom : Integrable (fun k : ℕ ↦ (θ ^ 2 / 2) * ((k : ℝ) - 1) ^ 2) ν :=
    (integrable_sub_one_sq hmean hvar).const_mul (θ ^ 2 / 2)
  have hpt : ∀ k : ℕ, ‖Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1 -
      Complex.I * (θ : ℂ) * ((k : ℂ) - 1)‖ ≤ (θ ^ 2 / 2) * ((k : ℝ) - 1) ^ 2 := fun k ↦ by
    rw [show Complex.I * (θ : ℂ) * ((k : ℂ) - 1) =
        Complex.I * ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) by push_cast; ring]
    exact (norm_cexp_I_mul_ofReal_sub_one_sub_I_mul_le _).trans_eq (by ring)
  calc ‖∫ k : ℕ, (Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1 -
          Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) ∂ν‖
      ≤ ∫ k : ℕ, ‖Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1 -
          Complex.I * (θ : ℂ) * ((k : ℂ) - 1)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ k : ℕ, (θ ^ 2 / 2) * ((k : ℝ) - 1) ^ 2 ∂ν :=
        integral_mono (hint_dom.mono' (measurable_of_countable _).aestronglyMeasurable
          (ae_of_all _ fun k ↦ by
            simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt k))
          hint_dom hpt
    _ = (walkVariance ν / 2) * θ ^ 2 := by rw [integral_const_mul, ← walkVariance_apply]; ring

/-- Existence of a global quadratic constant `C₁ > 0` bounding `‖centeredCharFun ν θ - 1‖`. -/
theorem exists_norm_centeredCharFun_sub_one_le {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    ∃ C₁ > 0, ∀ θ : ℝ, ‖centeredCharFun ν θ - 1‖ ≤ C₁ * θ ^ 2 :=
  ⟨walkVariance ν / 2, half_pos (walkVariance_pos h0 hmean hvar),
    norm_centeredCharFun_sub_one_le hmean hvar⟩

/-- Local quadratic limit `(centeredCharFun ν θ - 1) / θ ^ 2 → -walkVariance ν / 2` as `θ → 0`. -/
theorem tendsto_centeredCharFun_sub_one_div_sq {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    Tendsto (fun θ : ℝ ↦ (centeredCharFun ν θ - 1) / (θ : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 (-((walkVariance ν : ℂ) / 2))) := by
  let F : ℝ → ℕ → ℂ := fun θ k ↦
    (Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1 -
      Complex.I * (θ : ℂ) * ((k : ℂ) - 1) +
      ((θ : ℂ) * ((k : ℂ) - 1)) ^ 2 / 2) / (θ : ℂ) ^ 2
  have hF_dom : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ∀ᵐ k ∂ν, ‖F θ k‖ ≤ ((k : ℝ) - 1) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    refine ae_of_all _ fun k ↦ ?_
    dsimp only [F]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_le_iff₀ (sq_pos_of_ne_zero hθ),
      show Complex.I * (θ : ℂ) * ((k : ℂ) - 1) =
        Complex.I * ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) by push_cast; ring,
      show ((θ : ℂ) * ((k : ℂ) - 1)) ^ 2 / 2 =
        ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) ^ 2 / 2 by push_cast; ring]
    exact (norm_cexp_I_mul_ofReal_quadratic_rem_le_sq _).trans_eq (by ring)
  have hF_lim : ∀ᵐ k ∂ν, Tendsto (fun θ : ℝ ↦ F θ k) (𝓝[≠] 0) (𝓝 0) := by
    refine ae_of_all _ fun k ↦ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ‖F θ k‖ ≤ |θ| * |(k : ℝ) - 1| ^ 3 / 6 := by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      dsimp only [F]
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        show Complex.I * (θ : ℂ) * ((k : ℂ) - 1) =
          Complex.I * ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) by push_cast; ring,
        show ((θ : ℂ) * ((k : ℂ) - 1)) ^ 2 / 2 =
          ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) ^ 2 / 2 by push_cast; ring]
      calc ‖Complex.exp (Complex.I * ((θ * ((k : ℝ) - 1) : ℝ) : ℂ)) - 1 -
              Complex.I * ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) +
              ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) ^ 2 / 2‖ / θ ^ 2
          ≤ |θ * ((k : ℝ) - 1)| ^ 3 / 6 / θ ^ 2 :=
            div_le_div_of_nonneg_right
              (norm_cexp_I_mul_ofReal_quadratic_rem_le_cube _) (sq_nonneg θ)
        _ = |θ| * |(k : ℝ) - 1| ^ 3 / 6 := by
            rw [abs_mul, mul_pow, ← sq_abs θ]; field_simp [abs_ne_zero.mpr hθ]
    have h0' : Tendsto (fun θ : ℝ ↦ |θ|) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_abs.tendsto (0 : ℝ))
    exact squeeze_zero' (Eventually.of_forall fun θ ↦ norm_nonneg _) hbound
      (by simpa [mul_div_assoc] using h0'.mul_const (|(k : ℝ) - 1| ^ 3 / 6))
  have hdct : Tendsto (fun θ : ℝ ↦ ∫ k : ℕ, F θ k ∂ν) (𝓝[≠] 0) (𝓝 0) := by
    rw [← integral_zero (ℕ) (ℂ) (μ := ν)]
    exact tendsto_integral_filter_of_dominated_convergence (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2)
      (Eventually.of_forall fun θ ↦ (measurable_of_countable (F θ)).aestronglyMeasurable)
      hF_dom (integrable_sub_one_sq hmean hvar) hF_lim
  have heq : ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      (centeredCharFun ν θ - 1) / (θ : ℂ) ^ 2 =
        (∫ k : ℕ, F θ k ∂ν) - ((walkVariance ν : ℂ) / 2) := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    have hint1 : Integrable (fun k : ℕ ↦
        Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) - 1 -
          Complex.I * (θ : ℂ) * ((k : ℂ) - 1)) ν := by
      refine (integrable_sub_one_sq hmean hvar).const_mul (θ ^ 2 / 2) |>.mono'
        (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun k ↦ ?_)
      simp only [show Complex.I * (θ : ℂ) * ((k : ℂ) - 1) =
          Complex.I * ((θ * ((k : ℝ) - 1) : ℝ) : ℂ) by push_cast; ring]
      exact (norm_cexp_I_mul_ofReal_sub_one_sub_I_mul_le _).trans_eq (by ring)
    have hint2 : Integrable (fun k : ℕ ↦ ((θ : ℂ) * ((k : ℂ) - 1)) ^ 2 / 2) ν := by
      have hcoe : Integrable (fun k : ℕ ↦ ((((k : ℝ) - 1) ^ 2 : ℝ) : ℂ)) ν :=
        Complex.ofRealCLM.integrable_comp (integrable_sub_one_sq hmean hvar)
      have hrew : (fun k : ℕ ↦ ((θ : ℂ) * ((k : ℂ) - 1)) ^ 2 / 2) =
          fun k : ℕ ↦ ((θ : ℂ) ^ 2 / 2) * ((((k : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
        ext k; push_cast; ring
      rw [hrew]; exact hcoe.const_mul _
    have hF_rew : ∫ k : ℕ, F θ k ∂ν =
        (centeredCharFun ν θ - 1) / (θ : ℂ) ^ 2 + ((walkVariance ν : ℂ) / 2) := by
      dsimp only [F]
      rw [integral_div, integral_add hint1 hint2, ← centeredCharFun_sub_one_eq_integral hmean θ]
      have hvar_c : ∫ k : ℕ, ((θ : ℂ) * ((k : ℂ) - 1)) ^ 2 / 2 ∂ν =
          ((θ : ℂ) ^ 2 / 2) * (walkVariance ν : ℂ) := by
        have hrew : (fun k : ℕ ↦ ((θ : ℂ) * ((k : ℂ) - 1)) ^ 2 / 2) =
            fun k : ℕ ↦ ((θ : ℂ) ^ 2 / 2) * Complex.ofRealCLM (((k : ℝ) - 1) ^ 2) := by
          ext k; simp; ring
        have hcoe_int : ∫ a : ℕ, Complex.ofRealCLM (((a : ℝ) - 1) ^ 2) ∂ν =
            Complex.ofRealCLM (∫ a : ℕ, ((a : ℝ) - 1) ^ 2 ∂ν) :=
          Complex.ofRealCLM.integral_comp_comm (integrable_sub_one_sq hmean hvar)
        rw [hrew, integral_const_mul, hcoe_int]; rfl
      rw [hvar_c, add_div]; congr 1; field_simp [hθ_ne]
    rw [hF_rew, add_sub_cancel_right]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  simpa using hdct.sub_const ((walkVariance ν : ℂ) / 2)

/-- Local exponential upper bound `‖centeredCharFun ν θ‖ ≤ exp(-(walkVariance ν / 4) * θ ^ 2)`
for `|θ| ≤ δ` on a small neighborhood `0 < δ ≤ π / walkPeriod ν`. -/
theorem exists_norm_centeredCharFun_le_exp_neg {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi / (walkPeriod ν : ℝ) ∧
      ∀ θ : ℝ, |θ| ≤ δ → ‖centeredCharFun ν θ‖ ≤ Real.exp (-(walkVariance ν / 4) * θ ^ 2) := by
  let σSq := walkVariance ν
  have hσ_pos : 0 < σSq := walkVariance_pos h0 hmean hvar
  have hcomp : Tendsto (fun θ : ℝ ↦ ((centeredCharFun ν θ - 1) / (θ : ℂ) ^ 2).re)
      (𝓝[≠] 0) (𝓝 (-walkVariance ν / 2)) := by
    have ht := (Complex.reCLM.continuous.tendsto (-((walkVariance ν : ℂ) / 2))).comp
      (tendsto_centeredCharFun_sub_one_div_sq hmean hvar)
    have hre_val : Complex.reCLM (-((walkVariance ν : ℂ) / 2)) = -walkVariance ν / 2 := by
      simp [neg_div]
    rw [hre_val] at ht; exact ht
  have hre_lim : Tendsto (fun θ : ℝ ↦ ((centeredCharFun ν θ).re - 1) / θ ^ 2)
      (𝓝[≠] 0) (𝓝 (-σSq / 2)) := by
    rw [show -σSq / 2 = -walkVariance ν / 2 by rfl]
    refine hcomp.congr' (Eventually.of_forall fun θ ↦ ?_)
    rw [show (θ : ℂ) ^ 2 = ((θ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
  have hlt_ineq : -σSq / 2 < -3 * σSq / 8 := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hre_lim.eventually (Iio_mem_nhds hlt_ineq)))
  let δ : ℝ := min (δ₁ / 2) (min (4 / (5 * Real.sqrt σSq)) (Real.pi / (walkPeriod ν : ℝ)))
  have hd_pos : (0 : ℝ) < (walkPeriod ν : ℝ) := Nat.cast_pos.mpr (walkPeriod_pos hmean)
  refine ⟨δ, by positivity, min_le_right _ _ |>.trans (min_le_right _ _), fun θ hθ ↦ ?_⟩
  rcases eq_or_ne θ 0 with rfl | hθ_ne
  · simp
  · have hθ_lt : dist θ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      exact hθ.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos))
    have hre_bound := hδ₁ hθ_lt hθ_ne
    have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ_ne
    have hre_le : (centeredCharFun ν θ).re ≤ 1 - (3 * σSq / 8) * θ ^ 2 := by
      rw [div_lt_iff₀ hθ2_pos] at hre_bound; linarith
    have hθ_small : |θ| ≤ 4 / (5 * Real.sqrt σSq) :=
      hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθ2_le : θ ^ 2 ≤ 16 / (25 * σSq) := by
      have hpos45 : 0 < 4 / (5 * Real.sqrt σSq) := by positivity
      have hsq : |θ| ^ 2 ≤ (4 / (5 * Real.sqrt σSq)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg θ]) hθ_small
      rw [sq_abs] at hsq
      refine hsq.trans_eq (by rw [div_pow, mul_pow, Real.sq_sqrt hσ_pos.le]; ring)
    have hre_nonneg : 0 ≤ (centeredCharFun ν θ).re := by
      have habs_re : |(centeredCharFun ν θ).re - 1| ≤ (σSq / 2) * θ ^ 2 :=
        (Complex.abs_re_le_norm (centeredCharFun ν θ - 1)).trans
          (norm_centeredCharFun_sub_one_le hmean hvar θ)
      have h2 : (σSq / 2) * θ ^ 2 ≤ 1 := by
        calc (σSq / 2) * θ ^ 2
            ≤ (σSq / 2) * (16 / (25 * σSq)) := mul_le_mul_of_nonneg_left hθ2_le (by positivity)
          _ = 8 / 25 := by field_simp [hσ_pos.ne']; norm_num
          _ ≤ 1 := by norm_num
      linarith [(abs_le.mp habs_re).1]
    have him_bound : |(centeredCharFun ν θ).im| ≤ (σSq / 2) * θ ^ 2 := by
      dsimp only [σSq]
      simpa using (Complex.abs_im_le_norm (centeredCharFun ν θ - 1)).trans
        (norm_centeredCharFun_sub_one_le hmean hvar θ)
    have hnorm_sq : ‖centeredCharFun ν θ‖ ^ 2 ≤ (Real.exp (-(σSq / 4) * θ ^ 2)) ^ 2 := by
      have hnsq : ‖centeredCharFun ν θ‖ ^ 2 =
          (centeredCharFun ν θ).re ^ 2 + (centeredCharFun ν θ).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      have hre_sq : (centeredCharFun ν θ).re ^ 2 ≤ (1 - (3 * σSq / 8) * θ ^ 2) ^ 2 :=
        sq_le_sq' (by linarith) hre_le
      have him_sq : (centeredCharFun ν θ).im ^ 2 ≤ ((σSq / 2) * θ ^ 2) ^ 2 :=
        sq_le_sq' (neg_le_of_abs_le him_bound) (le_of_abs_le him_bound)
      have hquartic : (25 * σSq ^ 2 / 64) * θ ^ 4 ≤ (σSq / 4) * θ ^ 2 := by
        calc (25 * σSq ^ 2 / 64) * θ ^ 4
            = ((25 * σSq ^ 2 / 64) * θ ^ 2) * θ ^ 2 := by ring
          _ ≤ ((25 * σSq ^ 2 / 64) * (16 / (25 * σSq))) * θ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hθ2_le (by positivity)) hθ2_pos.le
          _ = (σSq / 4) * θ ^ 2 := by field_simp [hσ_pos.ne']; norm_num
      calc ‖centeredCharFun ν θ‖ ^ 2
          = (centeredCharFun ν θ).re ^ 2 + (centeredCharFun ν θ).im ^ 2 := hnsq
        _ ≤ (1 - (3 * σSq / 8) * θ ^ 2) ^ 2 + ((σSq / 2) * θ ^ 2) ^ 2 :=
            add_le_add hre_sq him_sq
        _ = 1 - (3 * σSq / 4) * θ ^ 2 + (25 * σSq ^ 2 / 64) * θ ^ 4 := by ring
        _ ≤ 1 - (σSq / 2) * θ ^ 2 := by linarith
        _ ≤ Real.exp (-(σSq / 2) * θ ^ 2) := by
            linarith [Real.add_one_le_exp (-(σSq / 2) * θ ^ 2)]
        _ = (Real.exp (-(σSq / 4) * θ ^ 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact le_of_sq_le_sq hnorm_sq (Real.exp_pos _).le

/-- Uniform Gaussian decay `‖centeredCharFun ν θ‖ ≤ exp(-κ * θ ^ 2)` on the entire fundamental
period interval `[-π / d, π / d]`, where `d = walkPeriod ν`. -/
theorem exists_norm_centeredCharFun_le_exp_neg_on_Icc {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ θ ∈ Set.Icc (-Real.pi / (walkPeriod ν : ℝ)) (Real.pi / (walkPeriod ν : ℝ)),
        ‖centeredCharFun ν θ‖ ≤ Real.exp (-κ * θ ^ 2) := by
  obtain ⟨δ, hδ_pos, hδ_le, hlocal⟩ := exists_norm_centeredCharFun_le_exp_neg h0 hmean hvar
  let d : ℝ := (walkPeriod ν : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (walkPeriod_pos hmean)
  obtain ⟨ρ, hρ_nonneg, hρ_lt_one, houter⟩ := exists_norm_centeredCharFun_le_of_le_abs h0 hmean
    hδ_pos
  by_cases hρ0 : ρ = 0
  · refine ⟨walkVariance ν / 4, by linarith [walkVariance_pos h0 hmean hvar], fun θ hmem ↦ ?_⟩
    rcases le_or_gt |θ| δ with hle | hgt
    · exact hlocal θ hle
    · exact (by simpa [hρ0] using houter θ hmem hgt.le : ‖centeredCharFun ν θ‖ ≤ 0).trans
        (Real.exp_pos _).le
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nonneg (Ne.symm hρ0)
    let cρ : ℝ := -Real.log ρ / (Real.pi / d) ^ 2
    have hcρ_pos : 0 < cρ :=
      div_pos (neg_pos.mpr (Real.log_neg hρ_pos hρ_lt_one))
        (sq_pos_of_pos (div_pos Real.pi_pos hd_pos))
    let κ : ℝ := min (walkVariance ν / 4) cρ
    have hκ_pos : 0 < κ := lt_min (by linarith [walkVariance_pos h0 hmean hvar]) hcρ_pos
    refine ⟨κ, hκ_pos, fun θ hmem ↦ ?_⟩
    rcases le_or_gt |θ| δ with hle | hgt
    · exact (hlocal θ hle).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg θ)))
    · refine (houter θ hmem hgt.le).trans ?_
      have habs_le : |θ| ≤ Real.pi / d :=
        abs_le.mpr ⟨by linarith [hmem.1, show -Real.pi / d = -(Real.pi / d) by ring], hmem.2⟩
      have hsq_le : θ ^ 2 ≤ (Real.pi / d) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg θ, div_pos Real.pi_pos hd_pos]) habs_le
      calc ρ = Real.exp (Real.log ρ) := (Real.exp_log hρ_pos).symm
        _ = Real.exp (-cρ * (Real.pi / d) ^ 2) := by
            dsimp only [cρ]
            have hne : (Real.pi / d) ^ 2 ≠ 0 := (sq_pos_of_pos (div_pos Real.pi_pos hd_pos)).ne'
            congr 1; field_simp [hne]
        _ ≤ Real.exp (-cρ * θ ^ 2) :=
            Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hsq_le hcρ_pos.le])
        _ ≤ Real.exp (-κ * θ ^ 2) :=
            Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg θ))

/-! ### Exact Fourier Inversion and Period Vanishing -/

/-- Compact Fourier inversion on `[-π, π]` for point masses of `ν.convolutionPower n`. -/
theorem convolutionPower_real_eq_integral (ν : Measure ℕ) [IsProbabilityMeasure ν] (n m : ℕ) :
    ((ν.convolutionPower n).real {m} : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (θ : ℂ) * (m : ℂ)) * walkCharFun ν θ ^ n := by
  let Y : ℕ → ℤ := fun k ↦ (k : ℤ)
  have hinv := ProbabilityTheory.ofReal_measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun
    (ν.convolutionPower n) (measurable_of_countable Y) (m : ℤ)
  have hset : {k : ℕ | Y k = (m : ℤ)} = {m} := by ext k; simp [Y]
  have hfn : (fun k : ℕ ↦ (Y k : ℝ)) = (Nat.cast : ℕ → ℝ) := funext fun k ↦ by simp [Y]
  rw [hset, hfn] at hinv
  rw [hinv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  rw [← walkCharFun_eq_charFun_map, walkCharFun_convolutionPower]
  simp

private lemma dvd_of_convolutionPower_real_pos (ν : Measure ℕ) [IsFiniteMeasure ν] :
    ∀ n m : ℕ, 0 < (ν.convolutionPower n).real {m} → walkPeriod ν ∣ m
  | 0, m, hpos => by
      rw [Measure.convolutionPower_zero] at hpos
      by_cases hm0 : m = 0
      · subst hm0; exact dvd_zero _
      · have hzero : (Measure.dirac (0 : ℕ)).real {m} = 0 := by
          rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton m)]
          simp [hm0]
        linarith
  | n + 1, m, hpos => by
      rw [Measure.convolutionPower_succ] at hpos
      have hne_zero : ((ν.convolutionPower n) ∗ ν) {m} ≠ 0 := fun hz ↦ by
        have hreal0 : ((ν.convolutionPower n) ∗ ν).real {m} = 0 := by simp [measureReal_def, hz]
        linarith
      rw [Measure.conv_apply_singleton_nat] at hne_zero
      obtain ⟨j, hj_mem, hj_prod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_zero
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hj_pos : 0 < (ν.convolutionPower n).real {j} :=
        ENNReal.toReal_pos (mul_ne_zero_iff.mp hj_prod).1 (measure_ne_top _ _)
      have hm_pos : 0 < ν.real {m - j} :=
        ENNReal.toReal_pos (mul_ne_zero_iff.mp hj_prod).2 (measure_ne_top _ _)
      rw [← Nat.add_sub_of_le hj_le]
      exact Nat.dvd_add (dvd_of_convolutionPower_real_pos ν n j hj_pos)
        (walkPeriod_dvd_of_pos hm_pos)

/-- Vanishing of convolution-power point masses outside multiples of `walkPeriod ν`. -/
theorem convolutionPower_real_eq_zero_of_not_dvd (ν : Measure ℕ) [IsFiniteMeasure ν]
    {n m : ℕ} (hm : ¬ walkPeriod ν ∣ m) : (ν.convolutionPower n).real {m} = 0 := by
  by_contra hne
  exact hm (dvd_of_convolutionPower_real_pos ν n m
    (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)))

/-- Periodicity of `walkCharFun ν` with period `2π / walkPeriod ν`. -/
theorem walkCharFun_periodic_period (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Function.Periodic (walkCharFun ν) (2 * Real.pi / (walkPeriod ν : ℝ)) := by
  intro θ
  by_cases hd0 : walkPeriod ν = 0
  · simp [hd0]
  · have hdR_ne : (walkPeriod ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hint1 : Integrable (fun k : ℕ ↦ Complex.exp (Complex.I *
        ((θ + 2 * Real.pi / (walkPeriod ν : ℝ) : ℝ) : ℂ) * (k : ℂ))) ν := by
      refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (ae_of_all _ fun k ↦ ?_)
      rw [show Complex.I * ((θ + 2 * Real.pi / (walkPeriod ν : ℝ) : ℝ) : ℂ) * (k : ℂ) =
          Complex.I * (((θ + 2 * Real.pi / (walkPeriod ν : ℝ)) * (k : ℝ) : ℝ) : ℂ) by
            push_cast; ring,
        norm_cexp_I_mul_real]
    have hint2 : Integrable (fun k : ℕ ↦ Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) ν := by
      refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (ae_of_all _ fun k ↦ ?_)
      rw [show Complex.I * (θ : ℂ) * (k : ℂ) = Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ) by
          push_cast; ring,
        norm_cexp_I_mul_real]
    rw [walkCharFun_apply, walkCharFun_apply, integral_countable hint1, integral_countable hint2]
    refine tsum_congr fun k ↦ ?_
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := {k})) with hk0 | hkpos
    · simp [← hk0]
    · obtain ⟨r, rfl⟩ := walkPeriod_dvd_of_pos hkpos
      congr 1
      have harg : Complex.I * ((θ + 2 * Real.pi / (walkPeriod ν : ℝ) : ℝ) : ℂ) *
            ((walkPeriod ν * r : ℕ) : ℂ) =
          Complex.I * (θ : ℂ) * ((walkPeriod ν * r : ℕ) : ℂ) +
            (r : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hdR_ne]
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Integral of a `(2π / d)`-periodic continuous function over `[-π, π]` equals `d` times its
integral over `[-π / d, π / d]`. -/
theorem setIntegral_Icc_periodic_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 0 < d) {f : ℝ → E} (hf_per : Function.Periodic f (2 * Real.pi / (d : ℝ)))
    (hf_cont : Continuous f) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ =
      (d : ℝ) • ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)), f θ := by
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdR_ne : (d : ℝ) ≠ 0 := hdR_pos.ne'
  let T : ℝ := 2 * Real.pi / (d : ℝ)
  have hf_int : ∀ t₁ t₂ : ℝ, IntervalIntegrable f volume t₁ t₂ :=
    fun t₁ t₂ ↦ hf_cont.intervalIntegrable t₁ t₂
  have hpi_add : -Real.pi + (d : ℤ) • T = Real.pi := by
    rw [zsmul_eq_mul, Int.cast_natCast]; dsimp only [T]; field_simp [hdR_ne]; ring
  have hper_int : ∫ θ in (-Real.pi)..Real.pi, f θ =
      (d : ℝ) • ∫ θ in (-Real.pi / (d : ℝ))..(Real.pi / (d : ℝ)), f θ := by
    have hend : -Real.pi / (d : ℝ) + T = Real.pi / (d : ℝ) := by dsimp only [T]; ring
    calc ∫ θ in (-Real.pi)..Real.pi, f θ
        = ∫ θ in (-Real.pi)..(-Real.pi + (d : ℤ) • T), f θ := by rw [hpi_add]
      _ = (d : ℤ) • ∫ θ in (-Real.pi)..(-Real.pi + T), f θ :=
          hf_per.intervalIntegral_add_zsmul_eq (d : ℤ) (-Real.pi) hf_int
      _ = (d : ℤ) • ∫ θ in (-Real.pi / (d : ℝ))..(-Real.pi / (d : ℝ) + T), f θ := by
          rw [hf_per.intervalIntegral_add_eq (-Real.pi) (-Real.pi / (d : ℝ))]
      _ = (d : ℝ) • ∫ θ in (-Real.pi / (d : ℝ))..(Real.pi / (d : ℝ)), f θ := by
          rw [hend, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ d]
  have hle_big : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hle_small : -Real.pi / (d : ℝ) ≤ Real.pi / (d : ℝ) :=
    div_le_div_of_nonneg_right hle_big hdR_pos.le
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_big,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_small]
  exact hper_int

/-- Period-reduced Fourier inversion formula along the critical diagonal `n = walkPeriod ν * q + 1`,
`m = walkPeriod ν * q`. -/
theorem convolutionPower_real_diag_eq_integral_period (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1) (q : ℕ) :
    ((ν.convolutionPower (walkPeriod ν * q + 1)).real {walkPeriod ν * q} : ℂ) =
      ((walkPeriod ν : ℂ) / (2 * Real.pi : ℂ)) *
        ∫ θ in Set.Icc (-Real.pi / (walkPeriod ν : ℝ)) (Real.pi / (walkPeriod ν : ℝ)),
          Complex.exp (Complex.I * (θ : ℂ)) *
            centeredCharFun ν θ ^ (walkPeriod ν * q + 1) := by
  let d : ℕ := walkPeriod ν
  have hd_pos : 0 < d := walkPeriod_pos hmean
  have hdC_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let n : ℕ := d * q + 1
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ)) * centeredCharFun ν θ ^ n
  have hg_eq : ∀ θ : ℝ,
      Complex.exp (-Complex.I * (θ : ℂ) * ((d * q : ℕ) : ℂ)) * walkCharFun ν θ ^ n = g θ :=
    fun θ ↦ by
      dsimp only [g]
      rw [centeredCharFun_apply, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2; simp only [n]; push_cast; ring
  have hg_per : Function.Periodic g (2 * Real.pi / (d : ℝ)) := fun θ ↦ by
    rw [← hg_eq (θ + 2 * Real.pi / (d : ℝ)), ← hg_eq θ, walkCharFun_periodic_period ν θ]
    congr 1
    have harg : -Complex.I * ((θ + 2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * ((d * q : ℕ) : ℂ) =
        -Complex.I * (θ : ℂ) * ((d * q : ℕ) : ℂ) +
          ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hdC_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))).mul
      ((continuous_centeredCharFun ν).pow n)
  have hIcc_big : ∫ θ in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (-Complex.I * (θ : ℂ) * ((d * q : ℕ) : ℂ)) * walkCharFun ν θ ^ n =
      ∫ θ in Set.Icc (-Real.pi) Real.pi, g θ :=
    setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ hg_eq θ
  rw [convolutionPower_real_eq_integral ν n (d * q), hIcc_big,
    setIntegral_Icc_periodic_eq hd_pos hg_per hg_cont, Complex.real_smul, Complex.ofReal_natCast]
  dsimp only [g, n, d]
  field_simp [hdC_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-! ### Local Limit Theorem and Quantitative Difference and Ratio Bounds -/

private lemma rescaled_setIntegral_Icc {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (f : ℝ → ℂ) :
    (r : ℂ) * ∫ θ in Set.Icc (-Real.pi / d) (Real.pi / d), f θ =
      ∫ s in Set.Icc (-Real.pi * r / d) (Real.pi * r / d), f (s / r) := by
  have hcomp := intervalIntegral.integral_comp_div
    (f := f) (a := -Real.pi * r / d) (b := Real.pi * r / d) (c := r) hr.ne'
  have ha : (-Real.pi * r / d) / r = -Real.pi / d := by field_simp [hr.ne', hd.ne']
  have hb : (Real.pi * r / d) / r = Real.pi / d := by field_simp [hr.ne', hd.ne']
  rw [ha, hb, Complex.real_smul] at hcomp
  have hle1 : -Real.pi / d ≤ Real.pi / d :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hd.le
  have hle2 : -Real.pi * r / d ≤ Real.pi * r / d :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, hr]) hd.le
  rw [intervalIntegral.integral_of_le hle1, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hle2, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hcomp
  exact hcomp.symm

private lemma tendsto_centeredCharFun_div_sqrt_pow {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ centeredCharFun ν (s / Real.sqrt (n : ℝ)) ^ n)
      atTop (𝓝 (Complex.exp (-((walkVariance ν * s ^ 2 / 2 : ℝ) : ℂ)))) := by
  rcases eq_or_ne s 0 with rfl | hs_ne
  · simp
  · have hrew : (fun n : ℕ ↦ centeredCharFun ν (s / Real.sqrt (n : ℝ)) ^ n) =
        fun n : ℕ ↦ (1 + (centeredCharFun ν (s / Real.sqrt (n : ℝ)) - 1)) ^ n := by
      ext n; simp
    rw [hrew]
    refine Complex.tendsto_one_add_pow_exp_of_tendsto ?_
    let u : ℕ → ℝ := fun n ↦ s / Real.sqrt (n : ℝ)
    have hu_lim0 : Tendsto u atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hu_within : Tendsto u atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hu_lim0, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_ne_zero hs_ne (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hquad : Tendsto
        (fun n : ℕ ↦ (s : ℂ) ^ 2 * ((centeredCharFun ν (u n) - 1) / (u n : ℂ) ^ 2))
        atTop (𝓝 ((s : ℂ) ^ 2 * (-((walkVariance ν : ℂ) / 2)))) :=
      ((tendsto_centeredCharFun_sub_one_div_sq hmean hvar).comp hu_within).const_mul ((s : ℂ) ^ 2)
    have htarget : (s : ℂ) ^ 2 * (-((walkVariance ν : ℂ) / 2)) =
        -((walkVariance ν * s ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [htarget] at hquad
    refine hquad.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hu_ne : (u n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hs_ne hr_pos.ne')
    have hu_sq : (u n : ℂ) ^ 2 = (s : ℂ) ^ 2 / (n : ℂ) := by
      dsimp only [u]
      rw [Complex.ofReal_div, div_pow,
        show ((Real.sqrt (n : ℝ) : ℂ) ^ 2) = ((Real.sqrt (n : ℝ) ^ 2 : ℝ) : ℂ) by
          rw [Complex.ofReal_pow],
        Real.sq_sqrt hn_pos.le, Complex.ofReal_natCast]
    dsimp only [u] at hu_sq ⊢
    rw [hu_sq]
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    field_simp [hn_c, hs_c]

private lemma walk_diag_params {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    0 < walkPeriod ν ∧ (0 : ℝ) < (walkPeriod ν : ℝ) ∧ 0 < walkVariance ν ∧
      ∃ κ > 0, ∀ θ ∈ Set.Icc (-Real.pi / (walkPeriod ν : ℝ)) (Real.pi / (walkPeriod ν : ℝ)),
        ‖centeredCharFun ν θ‖ ≤ Real.exp (-κ * θ ^ 2) :=
  ⟨walkPeriod_pos hmean, Nat.cast_pos.mpr (walkPeriod_pos hmean), walkVariance_pos h0 hmean hvar,
    exists_norm_centeredCharFun_le_exp_neg_on_Icc h0 hmean hvar⟩

/-- Lattice local central limit theorem along the critical diagonal:
`√n · (ν^{*n})({n - 1}) → walkPeriod ν / √(2π · walkVariance ν)` along
`n = walkPeriod ν * q + 1`. -/
theorem tendsto_sqrt_mul_convolutionPower_diag {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    Tendsto (fun q : ℕ ↦
        Real.sqrt ((walkPeriod ν * q + 1 : ℕ) : ℝ) *
          (ν.convolutionPower (walkPeriod ν * q + 1)).real {walkPeriod ν * q})
      atTop (𝓝 ((walkPeriod ν : ℝ) / Real.sqrt (2 * Real.pi * walkVariance ν))) := by
  let d : ℕ := walkPeriod ν
  let σSq : ℝ := walkVariance ν
  obtain ⟨hd_pos, hdR_pos, hσ_pos, κ, hκ_pos, hκ_bound⟩ := walk_diag_params h0 hmean hvar
  let n : ℕ → ℕ := fun q ↦ d * q + 1
  let r : ℕ → ℝ := fun q ↦ Real.sqrt ((n q : ℕ) : ℝ)
  have hn_tendsto : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ by dsimp only [n]; nlinarith⟩
  have hr_tendsto : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_tendsto)
  let I : ℕ → Set ℝ := fun q ↦ Set.Icc (-Real.pi * r q / (d : ℝ)) (Real.pi * r q / (d : ℝ))
  let F : ℕ → ℝ → ℂ := fun q s ↦
    (I q).indicator (fun x ↦
      Complex.exp (Complex.I * ((x / r q : ℝ) : ℂ)) * centeredCharFun ν (x / r q) ^ n q) s
  let G : ℝ → ℂ := fun s ↦ Complex.exp (-((σSq * s ^ 2 / 2 : ℝ) : ℂ))
  have hF_meas : ∀ q : ℕ, AEStronglyMeasurable (F q) volume := fun q ↦
    ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * ((x / r q : ℝ) : ℂ))).mul
      (((continuous_centeredCharFun ν).comp (continuous_id.div_const (r q))).pow
        (n q))).aestronglyMeasurable.indicator measurableSet_Icc
  have hF_dom : ∀ q : ℕ, ∀ᵐ s ∂volume, ‖F q s‖ ≤ Real.exp (-κ * s ^ 2) := fun q ↦
    ae_of_all _ fun s ↦ by
      dsimp only [F]
      by_cases hs : s ∈ I q
      · rw [Set.indicator_of_mem hs, norm_mul, norm_cexp_I_mul_real, one_mul, norm_pow]
        have hn_pos : (0 : ℝ) < (n q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hr_pos : 0 < r q := Real.sqrt_pos.mpr hn_pos
        have hmem_θ : s / r q ∈ Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)) := by
          refine ⟨?_, ?_⟩
          · calc -Real.pi / (d : ℝ)
                = (-Real.pi * r q / (d : ℝ)) / r q := by field_simp [hr_pos.ne', hdR_pos.ne']
              _ ≤ s / r q := div_le_div_of_nonneg_right hs.1 hr_pos.le
          · calc s / r q
                ≤ (Real.pi * r q / (d : ℝ)) / r q := div_le_div_of_nonneg_right hs.2 hr_pos.le
              _ = Real.pi / (d : ℝ) := by field_simp [hr_pos.ne', hdR_pos.ne']
        calc ‖centeredCharFun ν (s / r q)‖ ^ n q
            ≤ (Real.exp (-κ * (s / r q) ^ 2)) ^ n q :=
              pow_le_pow_left₀ (norm_nonneg _) (hκ_bound (s / r q) hmem_θ) (n q)
          _ = Real.exp (-κ * s ^ 2) := by
              rw [← Real.exp_nat_mul]; congr 1
              rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      · rw [Set.indicator_of_notMem hs, norm_zero]
        exact (Real.exp_pos _).le
  have hF_lim : ∀ᵐ s ∂volume, Tendsto (fun q : ℕ ↦ F q s) atTop (𝓝 (G s)) :=
    ae_of_all _ fun s ↦ by
      have hlim_exp : Tendsto (fun q : ℕ ↦ Complex.exp (Complex.I * ((s / r q : ℝ) : ℂ)))
          atTop (𝓝 1) := by
        have h0 : Tendsto (fun q : ℕ ↦ s / r q) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop hr_tendsto
        have hcont : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) := by fun_prop
        have hcomp := (hcont.tendsto 0).comp h0
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hcomp; exact hcomp
      have hlim_pow : Tendsto (fun q : ℕ ↦ centeredCharFun ν (s / r q) ^ n q)
          atTop (𝓝 (G s)) :=
        (tendsto_centeredCharFun_div_sqrt_pow hmean hvar s).comp hn_tendsto
      have hlim_prod := hlim_exp.mul hlim_pow
      rw [one_mul] at hlim_prod
      refine hlim_prod.congr' ?_
      have h_large : ∀ᶠ q : ℕ in atTop, |s| ≤ (Real.pi / (d : ℝ)) * r q :=
        (Tendsto.const_mul_atTop (div_pos Real.pi_pos hdR_pos) hr_tendsto).eventually_ge_atTop |s|
      filter_upwards [h_large] with q hq
      have habs := abs_le.mp hq
      have hs_mem : s ∈ I q :=
        ⟨by linarith [habs.1, show -Real.pi * r q / (d : ℝ) = -((Real.pi / (d : ℝ)) * r q) by ring],
         by linarith [habs.2, show Real.pi * r q / (d : ℝ) = (Real.pi / (d : ℝ)) * r q by ring]⟩
      exact (Set.indicator_of_mem hs_mem (fun x : ℝ ↦
        Complex.exp (Complex.I * ((x / r q : ℝ) : ℂ)) * centeredCharFun ν (x / r q) ^ n q)).symm
  have hdct : Tendsto (fun q : ℕ ↦ ∫ s : ℝ, F q s) atTop (𝓝 (∫ s : ℝ, G s)) :=
    tendsto_integral_of_dominated_convergence (fun s : ℝ ↦ Real.exp (-κ * s ^ 2))
      hF_meas (integrable_exp_neg_mul_sq hκ_pos) hF_dom hF_lim
  have hint_eq : ∀ q : ℕ,
      ((r q * (ν.convolutionPower (n q)).real {d * q} : ℝ) : ℂ) =
        ((d : ℂ) / (2 * Real.pi : ℂ)) * ∫ s : ℝ, F q s := fun q ↦ by
    have hr_pos : 0 < r q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
    rw [Complex.ofReal_mul, convolutionPower_real_diag_eq_integral_period ν hmean q]
    have hresc := rescaled_setIntegral_Icc hdR_pos hr_pos
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) * centeredCharFun ν θ ^ n q)
    have hind : ∫ s : ℝ, F q s = ∫ s in I q,
        Complex.exp (Complex.I * ((s / r q : ℝ) : ℂ)) * centeredCharFun ν (s / r q) ^ n q :=
      integral_indicator measurableSet_Icc
    rw [hind, ← hresc]; ring
  have hgauss : ∫ s : ℝ, G s = ((2 * Real.pi / Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ) := by
    have hg0 := ProbabilityTheory.ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp hσ_pos 0
    have hrew : (∫ s : ℝ, Complex.exp (-Complex.I * (s : ℂ) * ((0 : ℝ) : ℂ)) *
        Complex.exp (-((σSq * s ^ 2 / 2 : ℝ) : ℂ))) = ∫ s : ℝ, G s :=
      integral_congr_ae (ae_of_all _ fun s ↦ by simp [G])
    rw [hrew] at hg0
    have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hmul := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) hg0
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_c, one_mul] at hmul
    rw [← hmul]; push_cast; simp [div_eq_mul_inv, σSq]
  have hcomplex_lim : Tendsto
      (fun q : ℕ ↦ ((r q * (ν.convolutionPower (n q)).real {d * q} : ℝ) : ℂ))
      atTop (𝓝 (((d : ℝ) / Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ)) := by
    have h1 := hdct.const_mul ((d : ℂ) / (2 * Real.pi : ℂ))
    have h2 : ((d : ℂ) / (2 * Real.pi : ℂ)) * ∫ s : ℝ, G s =
        (((d : ℝ) / Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ) := by
      rw [hgauss]; push_cast; field_simp [Real.pi_ne_zero]
    rw [h2] at h1
    exact h1.congr fun q ↦ (hint_eq q).symm
  have hre := (Complex.reCLM.continuous.tendsto
    (((d : ℝ) / Real.sqrt (2 * Real.pi * σSq) : ℝ) : ℂ)).comp hcomplex_lim
  exact hre.congr fun q ↦ by simp [r, n, d]

private lemma setIntegral_Icc_exp_neg_mul_nat_sq_le {d κ : ℝ} (hκ : 0 < κ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in Set.Icc (-Real.pi / d) (Real.pi / d), Real.exp (-κ * (n : ℝ) * θ ^ 2) ≤
      Real.sqrt (Real.pi / κ) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha_pos : 0 < κ * (n : ℝ) := mul_pos hκ hn_pos
  have hint : Integrable (fun θ : ℝ ↦ Real.exp (-κ * (n : ℝ) * θ ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq ha_pos
  calc ∫ θ in Set.Icc (-Real.pi / d) (Real.pi / d), Real.exp (-κ * (n : ℝ) * θ ^ 2)
      ≤ ∫ θ : ℝ, Real.exp (-κ * (n : ℝ) * θ ^ 2) :=
        setIntegral_le_integral hint (ae_of_all _ fun θ ↦ (Real.exp_pos _).le)
    _ = Real.sqrt (Real.pi / (κ * (n : ℝ))) := by
        simpa [neg_mul] using integral_gaussian (κ * (n : ℝ))
    _ = Real.sqrt (Real.pi / κ) / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul hκ.le]; ring

private lemma setIntegral_Icc_sq_mul_exp_neg_mul_nat_sq_le {d κ : ℝ} (hκ : 0 < κ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in Set.Icc (-Real.pi / d) (Real.pi / d), θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2) ≤
      (2 * Real.sqrt (2 * Real.pi / κ) / κ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha_pos : 0 < κ * (n : ℝ) / 2 := by positivity
  have hpoint : ∀ θ : ℝ, θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2) ≤
      (2 / (κ * (n : ℝ))) * Real.exp (-(κ * (n : ℝ) / 2) * θ ^ 2) := fun θ ↦ by
    have hexp_le : (κ * (n : ℝ) / 2) * θ ^ 2 ≤ Real.exp ((κ * (n : ℝ) / 2) * θ ^ 2) := by
      linarith [Real.add_one_le_exp ((κ * (n : ℝ) / 2) * θ ^ 2)]
    have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-κ * (n : ℝ) * θ ^ 2)).le
    rw [← Real.exp_add, show (κ * (n : ℝ) / 2) * θ ^ 2 + -κ * (n : ℝ) * θ ^ 2 =
      -(κ * (n : ℝ) / 2) * θ ^ 2 by ring] at hmul
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / (κ * (n : ℝ)))
    refine le_trans ?_ hdiv
    have hne : κ * (n : ℝ) ≠ 0 := (mul_pos hκ hn_pos).ne'
    have heq : (2 / (κ * (n : ℝ))) * ((κ * (n : ℝ) / 2) * θ ^ 2 *
        Real.exp (-κ * (n : ℝ) * θ ^ 2)) = θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2) := by
      field_simp [hne]
    rw [heq]
  have hint_dom : Integrable
      (fun θ : ℝ ↦ (2 / (κ * (n : ℝ))) * Real.exp (-(κ * (n : ℝ) / 2) * θ ^ 2)) :=
    (integrable_exp_neg_mul_sq ha_pos).const_mul _
  have hint_lhs : Integrable (fun θ : ℝ ↦ θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2)) :=
    hint_dom.mono' (by fun_prop) (ae_of_all _ fun θ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg θ) (Real.exp_pos _).le)]; exact hpoint θ)
  calc ∫ θ in Set.Icc (-Real.pi / d) (Real.pi / d), θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2)
      ≤ ∫ θ : ℝ, θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2) :=
        setIntegral_le_integral hint_lhs
          (ae_of_all _ fun θ ↦ mul_nonneg (sq_nonneg θ) (Real.exp_pos _).le)
    _ ≤ ∫ θ : ℝ, (2 / (κ * (n : ℝ))) * Real.exp (-(κ * (n : ℝ) / 2) * θ ^ 2) :=
        integral_mono hint_lhs hint_dom hpoint
    _ = (2 / (κ * (n : ℝ))) * Real.sqrt (Real.pi / (κ * (n : ℝ) / 2)) := by
        rw [integral_const_mul, integral_gaussian (κ * (n : ℝ) / 2)]
    _ = (2 * Real.sqrt (2 * Real.pi / κ) / κ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hsq_eq : Real.pi / (κ * (n : ℝ) / 2) = (2 * Real.pi / κ) / (n : ℝ) := by
          field_simp [hκ.ne', hn_pos.ne']
        rw [hsq_eq, Real.sqrt_div (by positivity)]; ring

/-- Two-sided `O(n^{-1/2})` quantitative bounds on `(ν.convolutionPower n).real {n - 1}`:
a universal upper bound for all `n ≥ 1`, and a matching lower bound along `n = walkPeriod ν * q + 1`
for all sufficiently large `q`. -/
theorem exists_bounds_convolutionPower_diag {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ q₀ : ℕ,
      (∀ n ≥ 1, (ν.convolutionPower n).real {n - 1} ≤ C₀ / Real.sqrt (n : ℝ)) ∧
      (∀ q ≥ q₀, let n := walkPeriod ν * q + 1
        c₀ / Real.sqrt (n : ℝ) ≤ (ν.convolutionPower n).real {n - 1}) := by
  let d : ℕ := walkPeriod ν
  let σSq : ℝ := walkVariance ν
  obtain ⟨hd_pos, _, hσ_pos, κ, hκ_pos, hκ_bound⟩ := walk_diag_params h0 hmean hvar
  let C₀ : ℝ := ((d : ℝ) / (2 * Real.pi)) * Real.sqrt (Real.pi / κ)
  let L : ℝ := (d : ℝ) / Real.sqrt (2 * Real.pi * σSq)
  have hL_pos : 0 < L := by positivity
  obtain ⟨q₀, hq₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_sqrt_mul_convolutionPower_diag h0 hmean hvar) (L / 2) (half_pos hL_pos)
  refine ⟨L / 2, half_pos hL_pos, C₀, by positivity, q₀, ?_, ?_⟩
  · intro n hn
    have hnorm_eq : (ν.convolutionPower n).real {n - 1} =
        ‖((ν.convolutionPower n).real {n - 1} : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖centeredCharFun ν θ‖ ^ n)
        (2 * Real.pi / (d : ℝ)) := fun θ ↦ by
      dsimp only
      rw [norm_centeredCharFun_eq, norm_centeredCharFun_eq, walkCharFun_periodic_period ν θ]
    have hcont : Continuous (fun θ : ℝ ↦ ‖centeredCharFun ν θ‖ ^ n) :=
      (continuous_centeredCharFun ν).norm.pow n
    have hcont_exp : Continuous (fun θ : ℝ ↦ Real.exp (-κ * (n : ℝ) * θ ^ 2)) := by fun_prop
    have hIcc_le : ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
        ‖centeredCharFun ν θ‖ ^ n ≤
        ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
          Real.exp (-κ * (n : ℝ) * θ ^ 2) := by
      refine setIntegral_mono_on hcont.continuousOn.integrableOn_Icc
        hcont_exp.continuousOn.integrableOn_Icc measurableSet_Icc fun θ hθ ↦ ?_
      calc ‖centeredCharFun ν θ‖ ^ n
          ≤ (Real.exp (-κ * θ ^ 2)) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hκ_bound θ hθ) n
        _ = Real.exp (-κ * (n : ℝ) * θ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2pi_norm : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (ν.convolutionPower n).real {n - 1}
        = (2 * Real.pi)⁻¹ * ‖∫ θ in Set.Icc (-Real.pi) Real.pi,
            Complex.exp (-Complex.I * (θ : ℂ) * ((n - 1 : ℕ) : ℂ)) * walkCharFun ν θ ^ n‖ := by
          rw [hnorm_eq, convolutionPower_real_eq_integral ν n (n - 1), norm_mul, h2pi_norm]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, ‖centeredCharFun ν θ‖ ^ n := by
          refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
            (by positivity)
          refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
          rw [norm_mul, show -Complex.I * (θ : ℂ) * ((n - 1 : ℕ) : ℂ) =
              Complex.I * ((-(θ * ((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) by push_cast; ring,
            norm_cexp_I_mul_real, one_mul, norm_pow, norm_centeredCharFun_eq]
      _ = ((d : ℝ) / (2 * Real.pi)) * ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
            ‖centeredCharFun ν θ‖ ^ n := by
          rw [setIntegral_Icc_periodic_eq hd_pos hper hcont, smul_eq_mul]; ring
      _ ≤ ((d : ℝ) / (2 * Real.pi)) * (Real.sqrt (Real.pi / κ) / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hIcc_le.trans
            (setIntegral_Icc_exp_neg_mul_nat_sq_le hκ_pos hn)) (by positivity)
      _ = C₀ / Real.sqrt (n : ℝ) := by dsimp only [C₀]; ring
  · intro q hq n
    have hdist := hq₀ q hq; rw [Real.dist_eq] at hdist
    have hr_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by dsimp only [n]; omega))
    have hmul_ge : L / 2 ≤ Real.sqrt (n : ℝ) * (ν.convolutionPower n).real {n - 1} := by
      have h1 : L - L / 2 ≤ Real.sqrt ((d * q + 1 : ℕ) : ℝ) *
          (ν.convolutionPower (d * q + 1)).real {d * q} := by linarith [(abs_lt.mp hdist).1]
      dsimp only [n]; rw [Nat.add_sub_cancel _ 1]; linarith
    exact (div_le_iff₀ hr_pos).mpr (by rw [mul_comm]; exact hmul_ge)

private lemma norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) (r : ℕ) :
    ‖z ^ r - 1‖ ≤ (r : ℝ) * ‖z - 1‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [show z ^ (r + 1) - 1 = z * (z ^ r - 1) + (z - 1) by ring]
      calc ‖z * (z ^ r - 1) + (z - 1)‖
          ≤ ‖z‖ * ‖z ^ r - 1‖ + ‖z - 1‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ 1 * ((r : ℝ) * ‖z - 1‖) + ‖z - 1‖ :=
            add_le_add (mul_le_mul hz ih (norm_nonneg _) zero_le_one) le_rfl
        _ = ((r + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; ring

/-- First-difference bound along the diagonal `n ↦ (ν.convolutionPower n).real {n - 1}` for
increments `r` divisible by `walkPeriod ν`:
`|(ν^{*(n + r)})({n + r - 1}) - (ν^{*n})({n - 1})| ≤ C₁ * r / (n * √n)`. -/
theorem exists_diff_bound_convolutionPower_diag {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    ∃ C₁ > 0, ∀ n ≥ 1, ∀ r : ℕ, walkPeriod ν ∣ r →
      |(ν.convolutionPower (n + r)).real {n + r - 1} -
        (ν.convolutionPower n).real {n - 1}| ≤
        C₁ * (r : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  let d : ℕ := walkPeriod ν
  let σSq : ℝ := walkVariance ν
  obtain ⟨hd_pos, hdR_pos, hσ_pos, κ, hκ_pos, hκ_bound⟩ := walk_diag_params h0 hmean hvar
  let C₁ : ℝ := ((d : ℝ) / (2 * Real.pi)) * (σSq / 2) * (2 * Real.sqrt (2 * Real.pi / κ) / κ)
  refine ⟨C₁, by positivity, fun n hn r hr_dvd ↦ ?_⟩
  by_cases hn_dvd : d ∣ (n - 1)
  · obtain ⟨q, hq⟩ := hn_dvd
    obtain ⟨s, hs⟩ := hr_dvd
    have hn_eq : n = d * q + 1 := by omega
    have hnr_eq : n + r = d * (q + s) + 1 := by rw [hn_eq, hs]; ring
    have hnr_sub : n + r - 1 = d * (q + s) := by rw [hnr_eq, Nat.add_sub_cancel]
    have hinv1 := convolutionPower_real_diag_eq_integral_period ν hmean (q + s)
    have hinv2 := convolutionPower_real_diag_eq_integral_period ν hmean q
    rw [← hnr_eq, ← hnr_sub] at hinv1; rw [← hn_eq, ← hq] at hinv2
    have hint1 : IntegrableOn (fun θ : ℝ ↦
        Complex.exp (Complex.I * (θ : ℂ)) * centeredCharFun ν θ ^ (n + r))
        (Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ))) :=
      ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))).mul
        ((continuous_centeredCharFun ν).pow (n + r))).continuousOn.integrableOn_Icc
    have hint2 : IntegrableOn (fun θ : ℝ ↦
        Complex.exp (Complex.I * (θ : ℂ)) * centeredCharFun ν θ ^ n)
        (Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ))) :=
      ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))).mul
        ((continuous_centeredCharFun ν).pow n)).continuousOn.integrableOn_Icc
    have hdiff_c :
        (((ν.convolutionPower (n + r)).real {n + r - 1} -
          (ν.convolutionPower n).real {n - 1} : ℝ) : ℂ) =
          ((d : ℂ) / (2 * Real.pi : ℂ)) *
            ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
              Complex.exp (Complex.I * (θ : ℂ)) * centeredCharFun ν θ ^ n *
                (centeredCharFun ν θ ^ r - 1) := by
      rw [Complex.ofReal_sub, hinv1, hinv2, ← mul_sub, ← integral_sub hint1 hint2]
      congr 1; refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_; rw [pow_add]; ring
    have hcont_dom : Continuous fun θ : ℝ ↦
        (r : ℝ) * (σSq / 2) * (θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2)) := by fun_prop
    have hcont_norm : Continuous (fun θ : ℝ ↦
        ‖Complex.exp (Complex.I * (θ : ℂ)) * centeredCharFun ν θ ^ n *
          (centeredCharFun ν θ ^ r - 1)‖) :=
      (((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))).mul
        ((continuous_centeredCharFun ν).pow n)).mul
        (((continuous_centeredCharFun ν).pow r).sub continuous_const)).norm
    have hIcc_bound :
        ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
          ‖Complex.exp (Complex.I * (θ : ℂ)) * centeredCharFun ν θ ^ n *
            (centeredCharFun ν θ ^ r - 1)‖ ≤
          (r : ℝ) * (σSq / 2) *
            ∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
              θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hcont_norm.continuousOn.integrableOn_Icc
        hcont_dom.continuousOn.integrableOn_Icc measurableSet_Icc fun θ hθ ↦ ?_
      rw [norm_mul, norm_mul, norm_cexp_I_mul_real, one_mul, norm_pow]
      have h1 : ‖centeredCharFun ν θ‖ ^ n ≤ Real.exp (-κ * (n : ℝ) * θ ^ 2) := by
        calc ‖centeredCharFun ν θ‖ ^ n
            ≤ (Real.exp (-κ * θ ^ 2)) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hκ_bound θ hθ) n
          _ = Real.exp (-κ * (n : ℝ) * θ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : ‖centeredCharFun ν θ ^ r - 1‖ ≤ (r : ℝ) * ((σSq / 2) * θ ^ 2) :=
        (norm_pow_sub_one_le (norm_centeredCharFun_le_one ν θ) r).trans
          (mul_le_mul_of_nonneg_left (norm_centeredCharFun_sub_one_le hmean hvar θ)
            (Nat.cast_nonneg r))
      calc ‖centeredCharFun ν θ‖ ^ n * ‖centeredCharFun ν θ ^ r - 1‖
          ≤ Real.exp (-κ * (n : ℝ) * θ ^ 2) * ((r : ℝ) * ((σSq / 2) * θ ^ 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
        _ = (r : ℝ) * (σSq / 2) * (θ ^ 2 * Real.exp (-κ * (n : ℝ) * θ ^ 2)) := by ring
    have hcoeff_norm : ‖(d : ℂ) / (2 * Real.pi : ℂ)‖ = (d : ℝ) / (2 * Real.pi) := by
      rw [norm_div, show (d : ℂ) = ((d : ℝ) : ℂ) by rfl,
        show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hdR_pos.le,
        Real.norm_of_nonneg (by positivity)]
    calc |(ν.convolutionPower (n + r)).real {n + r - 1} -
            (ν.convolutionPower n).real {n - 1}|
        = ((d : ℝ) / (2 * Real.pi)) *
            ‖∫ θ in Set.Icc (-Real.pi / (d : ℝ)) (Real.pi / (d : ℝ)),
              Complex.exp (Complex.I * (θ : ℂ)) * centeredCharFun ν θ ^ n *
                (centeredCharFun ν θ ^ r - 1)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c, norm_mul, hcoeff_norm]
      _ ≤ ((d : ℝ) / (2 * Real.pi)) * ((r : ℝ) * (σSq / 2) *
            ((2 * Real.sqrt (2 * Real.pi / κ) / κ) / ((n : ℝ) * Real.sqrt (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
            (hIcc_bound.trans (mul_le_mul_of_nonneg_left
              (setIntegral_Icc_sq_mul_exp_neg_mul_nat_sq_le hκ_pos hn)
              (by positivity)))) (by positivity)
      _ = C₁ * (r : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by dsimp only [C₁]; ring
  · have hnr_not_dvd : ¬ d ∣ (n + r - 1) := fun hdvd ↦ by
      rw [show n + r - 1 = n - 1 + r by omega] at hdvd
      exact hn_dvd ((Nat.dvd_add_left hr_dvd).mp hdvd)
    rw [convolutionPower_real_eq_zero_of_not_dvd ν hnr_not_dvd,
      convolutionPower_real_eq_zero_of_not_dvd ν hn_dvd, sub_zero, abs_zero]
    positivity

/-- Uniform relative-error bound for shifted diagonal ratios along `n = walkPeriod ν * q + 1`
when `1 ≤ t ≤ n / 2` and `walkPeriod ν ∣ (t - 1)`. -/
theorem exists_uniform_ratio_bound_convolutionPower {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : 0 < ν.real {0}) (hmean : ∫ k : ℕ, (k : ℝ) ∂ν = 1)
    (hvar : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    ∃ C₂ > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ t : ℕ,
      1 ≤ t → t ≤ (walkPeriod ν * q + 1) / 2 → walkPeriod ν ∣ (t - 1) →
      let n := walkPeriod ν * q + 1
      let m := n - t + 1
      |(ν.convolutionPower m).real {m - 1} / (ν.convolutionPower n).real {n - 1} - 1| ≤
        C₂ * ((t : ℝ) / (n : ℝ) + 1 / Real.sqrt (n : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, _, _, q₁, _, hlower⟩ := exists_bounds_convolutionPower_diag h0 hmean hvar
  obtain ⟨C₁, hC₁_pos, hdiff⟩ := exists_diff_bound_convolutionPower_diag h0 hmean hvar
  let C₂ : ℝ := 2 * Real.sqrt 2 * C₁ / c₀
  refine ⟨C₂, by positivity, max q₁ 1, fun q hq t ht1 ht_half ht_dvd ↦ ?_⟩
  dsimp only
  let n : ℕ := walkPeriod ν * q + 1
  let m : ℕ := n - t + 1
  have hq1 : q₁ ≤ q := (le_max_left q₁ 1).trans hq
  have hq_ge1 : 1 ≤ q := (le_max_right q₁ 1).trans hq
  have hd_pos : 0 < walkPeriod ν := walkPeriod_pos hmean
  have hn_ge2 : 2 ≤ n := by dsimp only [n]; nlinarith
  have hm_ge1 : 1 ≤ m := by dsimp only [m]; omega
  have hn_le_2m : n ≤ 2 * m := by dsimp only [m]; omega
  have hmr_eq : m + (t - 1) = n := by dsimp only [m]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpn_ge : c₀ / Real.sqrt (n : ℝ) ≤ (ν.convolutionPower n).real {n - 1} := hlower q hq1
  have hpn_pos : 0 < (ν.convolutionPower n).real {n - 1} :=
    lt_of_lt_of_le (div_pos hc₀_pos hsqrt_n_pos) hpn_ge
  have hdiff_m := hdiff m hm_ge1 (t - 1) ht_dvd
  rw [hmr_eq] at hdiff_m
  have hm_lower : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn_le_2m
    linarith
  have hsqrt_m_lower : Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_div hn_pos.le]; exact Real.sqrt_le_sqrt hm_lower
  have hm_prod_lower : (n : ℝ) * Real.sqrt (n : ℝ) / (2 * Real.sqrt 2) ≤
      (m : ℝ) * Real.sqrt (m : ℝ) :=
    (by ring : (n : ℝ) * Real.sqrt (n : ℝ) / (2 * Real.sqrt 2) =
      ((n : ℝ) / 2) * (Real.sqrt (n : ℝ) / Real.sqrt 2)).le.trans
      (mul_le_mul hm_lower hsqrt_m_lower (by positivity) hm_pos.le)
  have hnum_le : |(ν.convolutionPower m).real {m - 1} - (ν.convolutionPower n).real {n - 1}| ≤
      (2 * Real.sqrt 2 * C₁) * (t : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [abs_sub_comm]
    calc |(ν.convolutionPower n).real {n - 1} - (ν.convolutionPower m).real {m - 1}|
        ≤ C₁ * ((t - 1 : ℕ) : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) := hdiff_m
      _ ≤ C₁ * (t : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ) / (2 * Real.sqrt 2)) := by
          gcongr; exact Nat.sub_le t 1
      _ = (2 * Real.sqrt 2 * C₁) * (t : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [div_div_eq_mul_div]; ring
  rw [div_sub_one hpn_pos.ne', abs_div, abs_of_pos hpn_pos]
  calc |(ν.convolutionPower m).real {m - 1} - (ν.convolutionPower n).real {n - 1}| /
          (ν.convolutionPower n).real {n - 1}
      ≤ ((2 * Real.sqrt 2 * C₁) * (t : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) /
          (c₀ / Real.sqrt (n : ℝ)) := by gcongr
    _ = C₂ * ((t : ℝ) / (n : ℝ)) := by
        dsimp only [C₂]; field_simp [hsqrt_n_pos.ne', hn_pos.ne', hc₀_pos.ne']
    _ ≤ C₂ * ((t : ℝ) / (n : ℝ) + 1 / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) by positivity])
          (by positivity)

end Papers.arxiv_2305_03690
