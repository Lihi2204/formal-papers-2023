module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Cioslowski, Oliver M. Brown, Tomasz
   Maciazek, "Natural orbitals and their occupation numbers for free anyons in the magnetic
   gauge", arXiv:2309.14023 (v1), https://arxiv.org/abs/2309.14023v1, DOI:
   https://doi.org/10.1103/PhysRevA.109.023316. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ClusterPt

/-!
# Large-Argument Hankel Asymptotic and Bessel Orthogonality

Formalization of the Bessel-function inputs used in Section  of
Cioslowski, Brown, and Maciążek, *Natural orbitals and their occupation numbers for free anyons in
the magnetic gauge* (`arXiv:2309.14023v1`):

* Eq. (23): the large-argument Hankel asymptotic approximation of `J_ν(z)` with explicit
  `O(z^{-3/2})` error bound (`besselJ_hankel_approx`, `besselJ_hankel_isBigO`,
  `besselJ_natCast_hankel_isBigO`).
* Eq. (31): orthogonality and normalization of rescaled Bessel functions
  `z ↦ J_l(μ_{n} z)` on `(0, 1)` with weight `z` for both natural-number and integer orders
  (`integral_mul_besselJNatZero_mul_eq`, `integral_mul_besselJNatZero_int_mul_eq`).
-/

namespace Papers.arxiv_2309_14023

open scoped Real Asymptotics Filter Topology

public section

/-! ### Large-argument Hankel asymptotic (Eq. (23)) -/

/-- Explicit `O(z^{-3/2})` large-argument Hankel approximation of `Real.besselJ ν z` for
`-1 / 2 < ν` and `1 ≤ z` (Eq. (23)). -/
theorem besselJ_hankel_approx {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C ≥ 0, ∀ z : ℝ, 1 ≤ z →
      |Real.besselJ ν z -
          Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (2 * ν + 1) * Real.pi / 4)| ≤
        C * z ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  refine ⟨C₀ + Real.sqrt (2 / Real.pi) * |Real.hankelCoeff ν 1|, by positivity, fun z hz ↦ ?_⟩
  have hz0 : 0 < z := by linarith
  have heven : Real.hankelEvenPoly ν 1 z = 1 := by
    rw [Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero, zero_add, pow_zero, one_mul,
      Real.hankelCoeff_zero, one_mul, pow_zero, inv_one]
  have hodd : Real.hankelOddPoly ν 1 z = Real.hankelCoeff ν 1 * z⁻¹ := by
    rw [Real.hankelOddPoly_succ, Real.hankelOddPoly_zero, zero_add, pow_zero, one_mul, pow_one]
  have hphase : Real.hankelPhase ν z = z - (2 * ν + 1) * Real.pi / 4 := by
    rw [Real.hankelPhase_def]; ring
  have hcos : Real.hankelCosApprox ν 1 z -
      Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (2 * ν + 1) * Real.pi / 4) =
      -(Real.sqrt (2 / (Real.pi * z)) * Real.sin (Real.hankelPhase ν z) *
        Real.hankelCoeff ν 1 * z⁻¹) := by
    rw [Real.hankelCosApprox_def, heven, hodd, hphase]; ring
  have hsqrt_inv : Real.sqrt (2 / (Real.pi * z)) * z⁻¹ =
      Real.sqrt (2 / Real.pi) * z ^ (-(3 / 2 : ℝ)) := by
    have hrpow : (Real.sqrt z)⁻¹ * z⁻¹ = z ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz0.le, ← Real.rpow_neg_one z,
        ← Real.rpow_add hz0]
      congr 1; ring
    rw [show 2 / (Real.pi * z) = (2 / Real.pi) * z⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_assoc, hrpow]
  have htail : |Real.hankelCosApprox ν 1 z -
      Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (2 * ν + 1) * Real.pi / 4)| ≤
      Real.sqrt (2 / Real.pi) * |Real.hankelCoeff ν 1| * z ^ (-(3 / 2 : ℝ)) := by
    rw [hcos, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hz0.le)]
    calc Real.sqrt (2 / (Real.pi * z)) * |Real.sin (Real.hankelPhase ν z)| *
          |Real.hankelCoeff ν 1| * z⁻¹
        ≤ Real.sqrt (2 / (Real.pi * z)) * 1 * |Real.hankelCoeff ν 1| * z⁻¹ := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (Real.sqrt (2 / (Real.pi * z)) * z⁻¹) * |Real.hankelCoeff ν 1| := by ring
      _ = Real.sqrt (2 / Real.pi) * |Real.hankelCoeff ν 1| * z ^ (-(3 / 2 : ℝ)) := by
          rw [hsqrt_inv]; ring
  have hhead : |Real.besselJ ν z - Real.hankelCosApprox ν 1 z| ≤
      C₀ * z ^ (-(3 / 2 : ℝ)) := by
    have hrpow : z ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) ≤ z ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
    exact (hbd z hz).trans (mul_le_mul_of_nonneg_left hrpow hC₀)
  calc |Real.besselJ ν z -
        Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (2 * ν + 1) * Real.pi / 4)|
      ≤ |Real.besselJ ν z - Real.hankelCosApprox ν 1 z| +
          |Real.hankelCosApprox ν 1 z -
            Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (2 * ν + 1) * Real.pi / 4)| :=
        abs_sub_le _ _ _
    _ ≤ C₀ * z ^ (-(3 / 2 : ℝ)) +
          Real.sqrt (2 / Real.pi) * |Real.hankelCoeff ν 1| * z ^ (-(3 / 2 : ℝ)) :=
        add_le_add hhead htail
    _ = (C₀ + Real.sqrt (2 / Real.pi) * |Real.hankelCoeff ν 1|) * z ^ (-(3 / 2 : ℝ)) := by
        ring

/-- Asymptotic big-`O` form of Eq. (23) for `Real.besselJ ν` (`-1 / 2 < ν`) as `z → ∞`. -/
theorem besselJ_hankel_isBigO {ν : ℝ} (hν : -1 / 2 < ν) :
    (fun z : ℝ ↦ Real.besselJ ν z -
        Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (2 * ν + 1) * Real.pi / 4))
      =O[Filter.atTop] fun z : ℝ ↦ z ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := besselJ_hankel_approx hν
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun z hz ↦ ?_⟩⟩
  have hnonneg : 0 ≤ z ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbd z hz

/-- Integer-order specialization of Eq. (23) for `l : ℕ`. -/
theorem besselJ_natCast_hankel_isBigO (l : ℕ) :
    (fun z : ℝ ↦ Real.besselJ (l : ℝ) z -
        Real.sqrt (2 / (Real.pi * z)) * Real.cos (z - (2 * (l : ℝ) + 1) * Real.pi / 4))
      =O[Filter.atTop] fun z : ℝ ↦ z ^ (-(3 / 2 : ℝ)) :=
  besselJ_hankel_isBigO (by linarith [Nat.cast_nonneg (α := ℝ) l])

/-! ### Smooth scaled Bessel ODE, Wronskian, and energy antiderivatives -/

private lemma continuous_besselJ_natCast (l : ℕ) :
    Continuous (Real.besselJ (l : ℝ)) := by
  simpa using Real.continuous_besselJ_int (l : ℤ)

private lemma continuous_deriv_besselJ_natCast (l : ℕ) :
    Continuous (deriv (Real.besselJ (l : ℝ))) := by
  simpa using (Real.contDiff_besselJ_int (l : ℤ)).continuous_deriv (by simp)

private lemma continuous_deriv_deriv_besselJ_natCast (l : ℕ) :
    Continuous (deriv (deriv (Real.besselJ (l : ℝ)))) := by
  have h := (Real.contDiff_besselJ_int (l : ℤ)).iterate_deriv 2
  simpa [Function.iterate_succ, Function.iterate_zero] using h.continuous

private lemma scaled_besselJ_ode (l : ℕ) (μ z : ℝ) :
    z ^ 2 * (μ ^ 2 * deriv (deriv (Real.besselJ (l : ℝ))) (μ * z)) +
        z * (μ * deriv (Real.besselJ (l : ℝ)) (μ * z)) +
        (μ ^ 2 * z ^ 2 - (l : ℝ) ^ 2) * Real.besselJ (l : ℝ) (μ * z) = 0 := by
  have hode := Real.sq_mul_deriv_deriv_besselJ_int_add (l : ℤ) (μ * z)
  simp only [Int.cast_natCast] at hode
  linear_combination hode

private noncomputable def besselWronskian (l : ℕ) (μ₁ μ₂ z : ℝ) : ℝ :=
  z * (deriv (fun t : ℝ ↦ Real.besselJ (l : ℝ) (μ₁ * t)) z * Real.besselJ (l : ℝ) (μ₂ * z) -
    Real.besselJ (l : ℝ) (μ₁ * z) * deriv (fun t : ℝ ↦ Real.besselJ (l : ℝ) (μ₂ * t)) z)

private lemma hasDerivAt_besselWronskian (l : ℕ) (μ₁ μ₂ z : ℝ) :
    HasDerivAt (besselWronskian l μ₁ μ₂)
      ((μ₂ ^ 2 - μ₁ ^ 2) * z *
        Real.besselJ (l : ℝ) (μ₁ * z) * Real.besselJ (l : ℝ) (μ₂ * z)) z := by
  let u₁ : ℝ → ℝ := fun t ↦ Real.besselJ (l : ℝ) (μ₁ * t)
  let u₂ : ℝ → ℝ := fun t ↦ Real.besselJ (l : ℝ) (μ₂ * t)
  let u₁' : ℝ → ℝ := fun t ↦ deriv u₁ t
  let u₂' : ℝ → ℝ := fun t ↦ deriv u₂ t
  let u₁'' : ℝ → ℝ := fun t ↦ μ₁ ^ 2 * deriv (deriv (Real.besselJ (l : ℝ))) (μ₁ * t)
  let u₂'' : ℝ → ℝ := fun t ↦ μ₂ ^ 2 * deriv (deriv (Real.besselJ (l : ℝ))) (μ₂ * t)
  let dW : ℝ → ℝ := fun t ↦
    (u₁' t * u₂ t - u₁ t * u₂' t) + t * (u₁'' t * u₂ t - u₁ t * u₂'' t)
  have hu₁' : ∀ t, u₁' t = μ₁ * deriv (Real.besselJ (l : ℝ)) (μ₁ * t) := fun t ↦
    (Real.hasDerivAt_besselJ_natCast_mul l μ₁ t).deriv
  have hu₂' : ∀ t, u₂' t = μ₂ * deriv (Real.besselJ (l : ℝ)) (μ₂ * t) := fun t ↦
    (Real.hasDerivAt_besselJ_natCast_mul l μ₂ t).deriv
  have h1 : HasDerivAt u₁ (u₁' z) z := by
    rw [hu₁']; exact Real.hasDerivAt_besselJ_natCast_mul l μ₁ z
  have h2 : HasDerivAt u₂ (u₂' z) z := by
    rw [hu₂']; exact Real.hasDerivAt_besselJ_natCast_mul l μ₂ z
  have hd1 : HasDerivAt u₁' (u₁'' z) z := Real.hasDerivAt_deriv_besselJ_natCast_mul l μ₁ z
  have hd2 : HasDerivAt u₂' (u₂'' z) z := Real.hasDerivAt_deriv_besselJ_natCast_mul l μ₂ z
  have hW : HasDerivAt (besselWronskian l μ₁ μ₂) (dW z) z := by
    have hmul := (hasDerivAt_id' z).mul ((hd1.mul h2).sub (h1.mul hd2))
    refine hmul.congr_deriv ?_
    dsimp only [dW, Pi.sub_apply, Pi.mul_apply]
    ring
  have hdW_eq : dW = fun t : ℝ ↦ (μ₂ ^ 2 - μ₁ ^ 2) * t * u₁ t * u₂ t := by
    have hcu₁ : Continuous u₁ :=
      (continuous_besselJ_natCast l).comp (continuous_const.mul continuous_id)
    have hcu₂ : Continuous u₂ :=
      (continuous_besselJ_natCast l).comp (continuous_const.mul continuous_id)
    have hcu₁' : Continuous u₁' := by
      rw [show u₁' = fun t ↦ μ₁ * deriv (Real.besselJ (l : ℝ)) (μ₁ * t) from funext hu₁']
      exact continuous_const.mul
        ((continuous_deriv_besselJ_natCast l).comp (continuous_const.mul continuous_id))
    have hcu₂' : Continuous u₂' := by
      rw [show u₂' = fun t ↦ μ₂ * deriv (Real.besselJ (l : ℝ)) (μ₂ * t) from funext hu₂']
      exact continuous_const.mul
        ((continuous_deriv_besselJ_natCast l).comp (continuous_const.mul continuous_id))
    have hcu₁'' : Continuous u₁'' :=
      continuous_const.mul
        ((continuous_deriv_deriv_besselJ_natCast l).comp (continuous_const.mul continuous_id))
    have hcu₂'' : Continuous u₂'' :=
      continuous_const.mul
        ((continuous_deriv_deriv_besselJ_natCast l).comp (continuous_const.mul continuous_id))
    have hcdW : Continuous dW :=
      ((hcu₁'.mul hcu₂).sub (hcu₁.mul hcu₂')).add
        (continuous_id.mul ((hcu₁''.mul hcu₂).sub (hcu₁.mul hcu₂'')))
    have hcrhs : Continuous (fun t : ℝ ↦ (μ₂ ^ 2 - μ₁ ^ 2) * t * u₁ t * u₂ t) :=
      (((continuous_const.mul continuous_id).mul hcu₁).mul hcu₂)
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hcdW hcrhs fun t ht ↦ ?_
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    have hode₁ := scaled_besselJ_ode l μ₁ t
    have hode₂ := scaled_besselJ_ode l μ₂ t
    rw [← hu₁' t] at hode₁
    rw [← hu₂' t] at hode₂
    apply mul_left_cancel₀ ht0
    dsimp only [dW, u₁, u₂, u₁'', u₂''] at *
    linear_combination u₂ t * hode₁ - u₁ t * hode₂
  rwa [congrFun hdW_eq z] at hW

private noncomputable def besselEnergy (l : ℕ) (μ z : ℝ) : ℝ :=
  (z ^ 2 * (deriv (fun t : ℝ ↦ Real.besselJ (l : ℝ) (μ * t)) z) ^ 2 +
    (μ ^ 2 * z ^ 2 - (l : ℝ) ^ 2) * (Real.besselJ (l : ℝ) (μ * z)) ^ 2) / 2

private lemma hasDerivAt_besselEnergy (l : ℕ) (μ z : ℝ) :
    HasDerivAt (besselEnergy l μ) (μ ^ 2 * z * (Real.besselJ (l : ℝ) (μ * z)) ^ 2) z := by
  let u : ℝ → ℝ := fun t ↦ Real.besselJ (l : ℝ) (μ * t)
  let u' : ℝ → ℝ := fun t ↦ deriv u t
  let u'' : ℝ := μ ^ 2 * deriv (deriv (Real.besselJ (l : ℝ))) (μ * z)
  have hu' : u' z = μ * deriv (Real.besselJ (l : ℝ)) (μ * z) :=
    (Real.hasDerivAt_besselJ_natCast_mul l μ z).deriv
  have hu : HasDerivAt u (u' z) z := by
    rw [hu']; exact Real.hasDerivAt_besselJ_natCast_mul l μ z
  have hdu' : HasDerivAt u' u'' z := Real.hasDerivAt_deriv_besselJ_natCast_mul l μ z
  have hz2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z ^ 1) z := hasDerivAt_pow 2 z
  have hcoeff : HasDerivAt (fun t : ℝ ↦ μ ^ 2 * t ^ 2 - (l : ℝ) ^ 2)
      (μ ^ 2 * (2 * z ^ 1)) z :=
    ((hz2.const_mul (μ ^ 2)).sub_const ((l : ℝ) ^ 2))
  have hE := (((hz2.mul (hdu'.pow 2)).add (hcoeff.mul (hu.pow 2))).div_const 2)
  refine hE.congr_deriv ?_
  have hode := scaled_besselJ_ode l μ z
  rw [← hu'] at hode
  dsimp only [Pi.pow_apply, Pi.mul_apply]
  linear_combination u' z * hode

private lemma besselEnergy_zero (l : ℕ) (μ : ℝ) : besselEnergy l μ 0 = 0 := by
  simp only [besselEnergy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, zero_sub]
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · have hJ0 : Real.besselJ (l : ℝ) 0 = 0 := by
      rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced, zero_div, zero_pow hl, zero_mul]
    rw [hJ0]; ring

private lemma integral_mul_besselJNatZero_mul_zero (l : ℕ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂) :
    (∫ z in (0 : ℝ)..1,
      z * Real.besselJ (l : ℝ) (Real.besselJNatZero l n₁ * z) *
        Real.besselJ (l : ℝ) (Real.besselJNatZero l n₂ * z)) = 0 := by
  set μ₁ := Real.besselJNatZero l n₁
  set μ₂ := Real.besselJNatZero l n₂
  have hμ_ne : μ₁ ≠ μ₂ := (Real.strictMono_besselJNatZero l).injective.ne hne
  have hμ₁_pos : 0 < μ₁ := Real.besselJNatZero_pos l hn₁
  have hμ₂_pos : 0 < μ₂ := Real.besselJNatZero_pos l hn₂
  have hdiff_ne : μ₂ ^ 2 - μ₁ ^ 2 ≠ 0 := by
    have hfac : μ₂ ^ 2 - μ₁ ^ 2 = (μ₂ - μ₁) * (μ₂ + μ₁) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hμ_ne.symm) (by linarith)
  have hint : IntervalIntegrable
      (fun z : ℝ ↦ (μ₂ ^ 2 - μ₁ ^ 2) * z * Real.besselJ (l : ℝ) (μ₁ * z) *
        Real.besselJ (l : ℝ) (μ₂ * z))
      MeasureTheory.volume 0 1 := by
    refine (Continuous.intervalIntegrable ?_ 0 1)
    exact (((continuous_const.mul continuous_id).mul
      ((continuous_besselJ_natCast l).comp (continuous_const.mul continuous_id))).mul
      ((continuous_besselJ_natCast l).comp (continuous_const.mul continuous_id)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hasDerivAt_besselWronskian l μ₁ μ₂ z) hint
  have hW0 : besselWronskian l μ₁ μ₂ 0 = 0 := by simp [besselWronskian]
  have hW1 : besselWronskian l μ₁ μ₂ 1 = 0 := by
    simp only [besselWronskian, one_mul, mul_one]
    rw [Real.besselJ_besselJNatZero l hn₁, Real.besselJ_besselJNatZero l hn₂]
    ring
  rw [hW0, hW1, sub_zero] at hftc
  have hpull : (∫ z in (0 : ℝ)..1,
      (μ₂ ^ 2 - μ₁ ^ 2) * z * Real.besselJ (l : ℝ) (μ₁ * z) *
        Real.besselJ (l : ℝ) (μ₂ * z)) =
      (μ₂ ^ 2 - μ₁ ^ 2) * ∫ z in (0 : ℝ)..1,
        z * Real.besselJ (l : ℝ) (μ₁ * z) * Real.besselJ (l : ℝ) (μ₂ * z) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext z; ring
  rw [hpull] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left hdiff_ne

private lemma integral_mul_besselJNatZero_sq (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ z in (0 : ℝ)..1,
      z * Real.besselJ (l : ℝ) (Real.besselJNatZero l n * z) *
        Real.besselJ (l : ℝ) (Real.besselJNatZero l n * z)) =
      (deriv (Real.besselJ (l : ℝ)) (Real.besselJNatZero l n)) ^ 2 / 2 := by
  set μ := Real.besselJNatZero l n
  have hμ_pos : 0 < μ := Real.besselJNatZero_pos l hn
  have hint : IntervalIntegrable
      (fun z : ℝ ↦ μ ^ 2 * z * (Real.besselJ (l : ℝ) (μ * z)) ^ 2)
      MeasureTheory.volume 0 1 := by
    refine (Continuous.intervalIntegrable ?_ 0 1)
    exact (continuous_const.mul continuous_id).mul
      (((continuous_besselJ_natCast l).comp (continuous_const.mul continuous_id)).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hasDerivAt_besselEnergy l μ z) hint
  have hE1 : besselEnergy l μ 1 = μ ^ 2 * (deriv (Real.besselJ (l : ℝ)) μ) ^ 2 / 2 := by
    have hd1 : deriv (fun t : ℝ ↦ Real.besselJ (l : ℝ) (μ * t)) 1 =
        μ * deriv (Real.besselJ (l : ℝ)) μ := by
      simpa [mul_one] using (Real.hasDerivAt_besselJ_natCast_mul l μ 1).deriv
    rw [besselEnergy, one_pow, mul_one, mul_one, Real.besselJ_besselJNatZero l hn, hd1]
    ring
  rw [besselEnergy_zero, sub_zero, hE1] at hftc
  have hpull : (∫ z in (0 : ℝ)..1, μ ^ 2 * z * (Real.besselJ (l : ℝ) (μ * z)) ^ 2) =
      μ ^ 2 * ∫ z in (0 : ℝ)..1,
        z * Real.besselJ (l : ℝ) (μ * z) * Real.besselJ (l : ℝ) (μ * z) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext z; ring
  rw [hpull] at hftc
  have hrhs : μ ^ 2 * (deriv (Real.besselJ (l : ℝ)) μ) ^ 2 / 2 =
      μ ^ 2 * ((deriv (Real.besselJ (l : ℝ)) μ) ^ 2 / 2) := by ring
  rw [hrhs] at hftc
  exact mul_left_cancel₀ (pow_ne_zero 2 hμ_pos.ne') hftc

/-! ### Bessel orthogonality on `(0, 1)` (Eq. (31), ) -/

/-- Orthogonality and normalization of rescaled Bessel functions `z ↦ J_l(μ_{n} z)` on `(0, 1)`
with weight `z` for `l : ℕ` and positive zeros `μ_n = Real.besselJNatZero l n`
(Eq. (31), ). -/
theorem integral_mul_besselJNatZero_mul_eq (l : ℕ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (∫ z in (0 : ℝ)..1,
      z * Real.besselJ (l : ℝ) (Real.besselJNatZero l n₁ * z) *
        Real.besselJ (l : ℝ) (Real.besselJNatZero l n₂ * z)) =
      if n₁ = n₂ then
        (deriv (Real.besselJ (l : ℝ)) (Real.besselJNatZero l n₁)) ^ 2 / 2
      else 0 := by
  by_cases h : n₁ = n₂
  · subst h
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
    exact integral_mul_besselJNatZero_sq l hn₁
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    exact integral_mul_besselJNatZero_mul_zero l hn₁ hn₂ h

/-- Integer-order extension of Eq. (31) for `l : ℤ`, using
`J_{-m}(x) = (-1)^m J_m(x)`. -/
theorem integral_mul_besselJNatZero_int_mul_eq (l : ℤ) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (∫ z in (0 : ℝ)..1,
      z * Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n₁ * z) *
        Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n₂ * z)) =
      if n₁ = n₂ then
        (deriv (Real.besselJ (l.natAbs : ℝ)) (Real.besselJNatZero l.natAbs n₁)) ^ 2 / 2
      else 0 := by
  rcases le_or_gt 0 l with hl | hl
  · have hcast : (l : ℝ) = (l.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hl]
    rw [hcast]
    exact integral_mul_besselJNatZero_mul_eq l.natAbs hn₁ hn₂
  · have hneg : l = -(l.natAbs : ℤ) := by omega
    have hJ : ∀ x : ℝ, Real.besselJ (l : ℝ) x =
        (-1 : ℝ) ^ (l.natAbs : ℤ) * Real.besselJ (l.natAbs : ℝ) x := fun x ↦ by
      have h := Real.besselJ_neg_int (l.natAbs : ℤ) x
      simpa only [← hneg, Int.cast_natCast] using h
    have hint : (fun z : ℝ ↦
        z * Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n₁ * z) *
          Real.besselJ (l : ℝ) (Real.besselJNatZero l.natAbs n₂ * z)) =
        fun z : ℝ ↦
          z * Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n₁ * z) *
            Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n₂ * z) := by
      ext z
      rw [hJ, hJ]
      have hsign : (-1 : ℝ) ^ (l.natAbs : ℤ) * (-1 : ℝ) ^ (l.natAbs : ℤ) = 1 := by
        rw [← mul_zpow]; norm_num
      calc z * ((-1 : ℝ) ^ (l.natAbs : ℤ) *
              Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n₁ * z)) *
            ((-1 : ℝ) ^ (l.natAbs : ℤ) *
              Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n₂ * z))
          = ((-1 : ℝ) ^ (l.natAbs : ℤ) * (-1 : ℝ) ^ (l.natAbs : ℤ)) *
              (z * Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n₁ * z) *
                Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n₂ * z)) := by ring
        _ = z * Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n₁ * z) *
              Real.besselJ (l.natAbs : ℝ) (Real.besselJNatZero l.natAbs n₂ * z) := by
            rw [hsign, one_mul]
    rw [hint]
    exact integral_mul_besselJNatZero_mul_eq l.natAbs hn₁ hn₂

end

end Papers.arxiv_2309_14023
