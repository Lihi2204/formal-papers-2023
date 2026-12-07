module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.AnalyticSeries
public import Papers.arxiv_2304_06316.FareyArcs
public import Papers.arxiv_2304_06316.ModularTransform
public import Papers.arxiv_2304_06316.ParameterBounds
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Papers.arxiv_2304_06316.BesselLaplace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Primitive

/-!
# Farey-Chord Contour Deformation and Tail Estimates for $k$-Colored Partitions

This module isolates the Farey-arc integrand, modular transformation along Farey chords, vertical-
line contour deformation to the inverse-Laplace modified-Bessel integral, and chord tail bounds
supporting the convergent Hardy--Ramanujan--Rademacher series of Iskander, Jain, and Talvola for
$p_k(n)$ (`1 ≤ k ≤ 12`, `n ≥ 1`) in `main.tex` (`arXiv:2304.06316v1`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».circleIntegrand`, `Papers.«arxiv-2304.06316».circleIntegrand_def`,
  `Papers.«arxiv-2304.06316».mainChordIntegrand`,
  `Papers.«arxiv-2304.06316».mainChordIntegrand_def`
- `Papers.«arxiv-2304.06316».coloredPartitionCount_eq_circleIntegrand_integral`
- `Papers.«arxiv-2304.06316».continuous_circleIntegrand`,
  `Papers.«arxiv-2304.06316».periodic_circleIntegrand`,
  `Papers.«arxiv-2304.06316».continuous_mainChordIntegrand`
- `Papers.«arxiv-2304.06316».farey_chord_integrand_eq`,
  `Papers.«arxiv-2304.06316».norm_farey_tail_integrand_le`
- `Papers.«arxiv-2304.06316».rademacher_sym_chord_error_le`,
  `Papers.«arxiv-2304.06316».norm_mainChordIntegrand_tail_arc_le`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Eq. (3.15) (`L774--782`): supporting circle-method contour integration and Farey tail bounds
    for `coloredPartitionCount`.

## Formalization notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2304_06316

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped BigOperators Nat Real Topology

/-- Circle-method integrand `(q; q)_∞^{-k} q^{-n}` evaluated at `q = exp(-2πy + 2πit)`. -/
noncomputable def circleIntegrand (k n : ℕ) (y t : ℝ) : ℂ :=
  (TauCeti.qPochhammerInf
    (Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)))
    (Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))))⁻¹ ^ k *
    Complex.exp (2 * Real.pi * (n : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

/-- Definitional unfolding of `circleIntegrand`. -/
theorem circleIntegrand_def (k n : ℕ) (y t : ℝ) :
    circleIntegrand k n y t =
      (TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)))
        (Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))))⁻¹ ^ k *
        Complex.exp (2 * Real.pi * (n : ℂ) * (y : ℂ) -
          2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by rfl

/-- Leading Farey-chord integrand `z^{k/2} exp(2πz(n - k/24)/p + kπ/(12pz))` for `p_k(n)`. -/
noncomputable def mainChordIntegrand (k n p m : ℕ) (Φ : ℝ) : ℂ :=
  chordZ p m Φ ^ ((k : ℂ) / 2) *
    Complex.exp (2 * Real.pi / (p : ℂ) * (chordZ p m Φ * ((n : ℂ) - (k : ℂ) / 24)) +
      (k : ℂ) * Real.pi / (12 * (p : ℂ) * chordZ p m Φ))

/-- Definitional unfolding of `mainChordIntegrand`. -/
theorem mainChordIntegrand_def (k n p m : ℕ) (Φ : ℝ) :
    mainChordIntegrand k n p m Φ =
      chordZ p m Φ ^ ((k : ℂ) / 2) *
        Complex.exp (2 * Real.pi / (p : ℂ) * (chordZ p m Φ * ((n : ℂ) - (k : ℂ) / 24)) +
          (k : ℂ) * Real.pi / (12 * (p : ℂ) * chordZ p m Φ)) := by rfl

/-- Cauchy integral formula expressing `coloredPartitionCount k n` as the `[0, 1]` integral of
`circleIntegrand k n y` for any `0 < y`. -/
theorem coloredPartitionCount_eq_circleIntegrand_integral (k n : ℕ) {y : ℝ} (hy : 0 < y) :
    (coloredPartitionCount k n : ℂ) = ∫ t in (0 : ℝ)..1, circleIntegrand k n y t :=
  coloredPartitionCount_eq_integral k n hy

private noncomputable def contourIntegrandF (k n p : ℕ) (w : ℂ) : ℂ :=
  let c₁ : ℝ := 2 * Real.pi / (p : ℝ) * ((n : ℝ) - (k : ℝ) / 24)
  let c₂ : ℝ := 2 * Real.pi / (p : ℝ) * ((k : ℝ) / 24)
  Complex.exp ((c₂ : ℂ) * w + (c₁ : ℂ) / w) * w ^ (-((k : ℂ) / 2 + 2))

/-- Continuity of `circleIntegrand k n y` on `ℝ` for `0 < y`. -/
theorem continuous_circleIntegrand (k n : ℕ) {y : ℝ} (hy : 0 < y) :
    Continuous (circleIntegrand k n y) := by
  let q_fn : ℝ → ℂ := fun t ↦
    Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))
  have hq_norm : ∀ t : ℝ, ‖q_fn t‖ < 1 := fun t ↦ by
    have hre : (-2 * (Real.pi : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)).re =
        -2 * Real.pi * y := by
      rw [show -2 * (Real.pi : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ) =
        (((-2 * Real.pi * y : ℝ) : ℂ)) + (((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I by
          push_cast; ring]
      simp
    rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hP_diff : DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf z z)
      (Metric.ball 0 1) := by
    have htprod := TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
      differentiableOn_id (fun z hz ↦ by rwa [Metric.mem_ball, dist_zero_right] at hz)
      differentiableOn_id
    refine ((differentiableOn_const 1).sub differentiableOn_id |>.mul htprod).congr fun z _ ↦ ?_
    rw [TauCeti.qPochhammerInf_def]; simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  have hP_cont : Continuous (fun t : ℝ ↦ TauCeti.qPochhammerInf (q_fn t) (q_fn t)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hP_diff.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; exact hq_norm t))).comp
      (by fun_prop : Continuous q_fn).continuousAt
  exact ((hP_cont.inv₀ fun t ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hq_norm t)
    (hq_norm t)).pow k).mul (by fun_prop)

/-- Unit periodicity of `circleIntegrand k n y`. -/
theorem periodic_circleIntegrand (k n : ℕ) (y : ℝ) :
    Function.Periodic (circleIntegrand k n y) 1 := fun t ↦ by
  dsimp only [circleIntegrand]
  have hq : Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) := by
    rw [show -2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ) =
        (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) +
          ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hw : Complex.exp (2 * Real.pi * (n : ℂ) * (y : ℂ) -
        2 * Real.pi * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * (n : ℂ) * (y : ℂ) -
        2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
    rw [show 2 * Real.pi * (n : ℂ) * (y : ℂ) -
          2 * Real.pi * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ) =
        (2 * Real.pi * (n : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) +
          ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hq, hw]

/-- Continuity of `mainChordIntegrand k n p m` on `ℝ` for `1 ≤ p` and `1 ≤ m`. -/
theorem continuous_mainChordIntegrand (k n p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    Continuous (mainChordIntegrand k n p m) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_cont : Continuous (fun Φ : ℝ ↦ chordZ p m Φ) := by
    simp_rw [chordZ_def]
    exact continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  refine continuous_iff_continuousAt.mpr fun Φ ↦ ?_
  have hz_re : 0 < (chordZ p m Φ).re := by rw [chordZ_re]; positivity
  rw [show mainChordIntegrand k n p m = fun t : ℝ ↦
      chordZ p m t ^ ((k : ℂ) / 2) *
        Complex.exp (2 * Real.pi / (p : ℂ) * (chordZ p m t * ((n : ℂ) - (k : ℂ) / 24)) +
          (k : ℂ) * Real.pi / (12 * (p : ℂ) * chordZ p m t)) from rfl]
  exact (ContinuousAt.cpow hz_cont.continuousAt continuousAt_const (Or.inl hz_re)).mul
    (ContinuousAt.cexp (((continuous_const.mul (hz_cont.mul continuous_const)).continuousAt).add
      (continuousAt_const.div (continuous_const.mul hz_cont).continuousAt
        (mul_ne_zero (mul_ne_zero (by norm_num) hpC) (chordZ_ne_zero hp hm Φ)))))

private lemma differentiableOn_contourIntegrandF (k n p : ℕ) :
    DifferentiableOn ℂ (contourIntegrandF k n p) {w : ℂ | 0 < w.re} :=
  fun w (hw : 0 < w.re) ↦ by
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    change DifferentiableWithinAt ℂ (fun w : ℂ ↦ _) {w : ℂ | 0 < w.re} w
    exact (((differentiableAt_id.const_mul _).add
      ((differentiableAt_const _).div differentiableAt_id hw0)).cexp.mul
      (differentiableAt_id.cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hw)))).differentiableWithinAt

private lemma norm_cpow_of_re_pos_local {w : ℂ} (hw : 0 < w.re) (s : ℝ) :
    ‖w ^ (s : ℂ)‖ = ‖w‖ ^ s := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw0)]
  congr 1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]

/-- Exact Farey-arc transformation of `circleIntegrand` in terms of `mainChordIntegrand`. -/
theorem farey_chord_integrand_eq {k n p h N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N)
    (hh : h ∈ coprimeResidues p) (Φ : ℝ) :
    let z : ℂ := chordZ p (N ^ 2) Φ
    let q₂ : ℂ := Complex.exp (2 * Real.pi * Complex.I * tauTwo (modNegInv (h : ℤ) p) p z)
    circleIntegrand k n (1 / (N : ℝ) ^ 2) ((h : ℝ) / (p : ℝ) + Φ) =
      dedekindOmega (h : ℤ) p ^ k *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
        (mainChordIntegrand k n p (N ^ 2) Φ * (TauCeti.qPochhammerInf q₂ q₂)⁻¹ ^ k) := by
  intro z q₂
  dsimp only [circleIntegrand, mainChordIntegrand]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : 1 ≤ N ^ 2 := by nlinarith
  have hz_re : 0 < z.re := by dsimp [z]; rw [chordZ_re]; positivity
  have hz0 : z ≠ 0 := chordZ_ne_zero hp hm1 Φ
  have hcop : Nat.Coprime h p := by
    have hh' := hh; rw [coprimeResidues_def, Finset.mem_filter] at hh'; exact hh'.2
  have hcopZ : Int.gcd (h : ℤ) p = 1 := by simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one
  have hq1 : -2 * Real.pi * ((1 / (N : ℝ) ^ 2 : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * (((h : ℝ) / (p : ℝ) + Φ : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * tauOne (h : ℤ) p z := by
    dsimp [z]; rw [tauOne_def, chordZ_def]; push_cast; field_simp [hpC, hNC]
    ring_nf
    simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  have hw1 : 2 * Real.pi * (n : ℂ) * ((1 / (N : ℝ) ^ 2 : ℝ) : ℂ) -
        2 * Real.pi * Complex.I * (n : ℂ) * (((h : ℝ) / (p : ℝ) + Φ : ℝ) : ℂ) =
      -2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) +
        2 * Real.pi * (n : ℂ) * z / (p : ℂ) := by
    dsimp [z]; rw [chordZ_def]; push_cast; field_simp [hpC, hNC]; ring
  rw [hq1, hw1, inv_pow,
    inv_pow_qPochhammerInf_tauOne_eq k hp (mul_modNegInv_modEq_neg_one hcopZ) hz_re, ← inv_pow]
  have hexp_split :
      Complex.exp ((k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z)) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) +
          2 * Real.pi * (n : ℂ) * z / (p : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24)) +
          (k : ℂ) * Real.pi / (12 * (p : ℂ) * z)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp [hpC, hz0]; ring
  linear_combination (z ^ ((k : ℂ) / 2) * dedekindOmega (h : ℤ) p ^ k *
    (TauCeti.qPochhammerInf q₂ q₂)⁻¹ ^ k) * hexp_split

/-- Uniform Farey-arc bound on the `q₂`-tail integrand for `1 ≤ k ≤ 12`. -/
theorem norm_farey_tail_integrand_le {k n p h N : ℕ} (hk12 : k ≤ 12)
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hpN : p ≤ N) (Φ : ℝ)
    (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1))) :
    let z : ℂ := chordZ p (N ^ 2) Φ
    let q₂ : ℂ := Complex.exp (2 * Real.pi * Complex.I * tauTwo (modNegInv (h : ℤ) p) p z)
    ‖dedekindOmega (h : ℤ) p ^ k *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ)) *
        (mainChordIntegrand k n p (N ^ 2) Φ * ((TauCeti.qPochhammerInf q₂ q₂)⁻¹ ^ k - 1))‖ ≤
      (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
        Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 24) * constC1 k := by
  intro z q₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm1 : 1 ≤ N ^ 2 := by nlinarith
  have hm_sqrt : Nat.sqrt (N ^ 2) = N := by rw [sq]; exact Nat.sqrt_eq N
  have hΦ' : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt (N ^ 2) : ℝ) + 1)) := by rwa [hm_sqrt]
  have hpN' : p ≤ Nat.sqrt (N ^ 2) := by rwa [hm_sqrt]
  have hz_re : 0 < z.re := by dsimp [z]; rw [chordZ_re]; positivity
  have hz_norm : ‖z‖ ≤ Real.sqrt 2 / (N : ℝ) := by
    have hbd := norm_chordZ_le hp hm1 hpN' hΦ'
    have hsq : Real.sqrt (2 / ((N ^ 2 : ℕ) : ℝ)) = Real.sqrt 2 / (N : ℝ) := by
      push_cast; rw [Real.sqrt_div zero_le_two, Real.sqrt_sq hN_pos.le]
    rwa [hsq] at hbd
  have hz_cpow : ‖z ^ ((k : ℂ) / 2)‖ ≤ (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) := by
    rw [show ((k : ℂ) / 2) = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_of_re_pos_local hz_re ((k : ℝ) / 2)]
    exact Real.rpow_le_rpow (norm_nonneg z) hz_norm (by positivity)
  have hq2_le : ‖q₂‖ ≤ Real.exp (-Real.pi) := by
    dsimp only [q₂, z]; rw [tauTwo_def]; exact norm_q1_le_exp_neg_pi _ hp hm1 hpN' hΦ'
  have hq2_lt : ‖q₂‖ < 1 :=
    lt_of_le_of_lt hq2_le (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  let E : ℂ := Complex.exp ((k : ℂ) * Real.pi / (12 * (p : ℂ) * z))
  have hhasSum := ((hasSum_nat_add_iff' (f := fun m : ℕ ↦ (coloredPartitionCount k m : ℂ) *
      q₂ ^ m) 1).mpr (hasSum_coloredPartitionCount_mul_pow k hq2_lt)).mul_left E
  simp only [Finset.sum_range_one, pow_zero, mul_one, coloredPartitionCount_zero_right,
    Nat.cast_one] at hhasSum
  have hhasSum' : HasSum (fun m : ℕ ↦ (coloredPartitionCount k (m + 1) : ℂ) * (E * q₂ ^ (m + 1)))
      (E * ((TauCeti.qPochhammerInf q₂ q₂)⁻¹ ^ k - 1)) := hhasSum.congr_fun fun m ↦ by ring
  have hre_inv : (p : ℝ) / 2 ≤ ((1 : ℂ) / z).re := re_inv_chordZ_ge_half_mul hp hm1 hpN' hΦ'
  have hE_q2_norm : ∀ m : ℕ, ‖E * q₂ ^ (m + 1)‖ ≤
      Real.exp ((k : ℝ) * Real.pi / 24) * Real.exp (-Real.pi * ((m : ℝ) + 1)) := fun m ↦ by
    dsimp only [E, q₂]; rw [tauTwo_def, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.norm_exp,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsplit : (k : ℂ) * Real.pi / (12 * (p : ℂ) * z) +
          ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I *
            (((modNegInv (h : ℤ) p : ℂ) + Complex.I / z) / (p : ℂ))) =
        ((2 * ((m : ℝ) + 1) * Real.pi * (modNegInv (h : ℤ) p : ℝ) / (p : ℝ) : ℝ) : ℂ) *
            Complex.I +
          ((((k : ℝ) / 12 - 2 * ((m : ℝ) + 1)) * (Real.pi / (p : ℝ)) : ℝ) : ℂ) *
            ((1 : ℂ) / z) := by
      push_cast; linear_combination (2 * Real.pi * ((m : ℂ) + 1) / ((p : ℂ) * z)) * Complex.I_mul_I
    rw [hsplit, Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_add,
      Complex.re_ofReal_mul]
    have hfac_nonpos : ((k : ℝ) / 12 - 2 * ((m : ℝ) + 1)) * (Real.pi / (p : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by
        have : (k : ℝ) ≤ 12 := mod_cast hk12; have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith) (by positivity)
    have hle := mul_le_mul_of_nonpos_left hre_inv hfac_nonpos
    have hrhs : ((k : ℝ) / 12 - 2 * ((m : ℝ) + 1)) * (Real.pi / (p : ℝ)) * ((p : ℝ) / 2) =
        (k : ℝ) * Real.pi / 24 + -Real.pi * ((m : ℝ) + 1) := by field_simp [hp_pos.ne']; ring
    linarith
  have hE_q2_le : ∀ m : ℕ, ‖(coloredPartitionCount k (m + 1) : ℂ) * (E * q₂ ^ (m + 1))‖ ≤
      Real.exp ((k : ℝ) * Real.pi / 24) *
        ((coloredPartitionCount k (m + 1) : ℝ) * Real.exp (-Real.pi * ((m : ℝ) + 1))) := fun m ↦ by
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hE_q2_norm m) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hE_q2_sum :
      Summable (fun m : ℕ ↦ ‖(coloredPartitionCount k (m + 1) : ℂ) * (E * q₂ ^ (m + 1))‖) :=
    ((summable_constC1 k).mul_left (Real.exp ((k : ℝ) * Real.pi / 24))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hE_q2_le
  have htail_bd : ‖E * ((TauCeti.qPochhammerInf q₂ q₂)⁻¹ ^ k - 1)‖ ≤
      Real.exp ((k : ℝ) * Real.pi / 24) * constC1 k := by
    rw [← hhasSum'.tsum_eq]
    refine (norm_tsum_le_tsum_norm hE_q2_sum).trans ?_
    rw [constC1_def, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hE_q2_le hE_q2_sum
      ((summable_constC1 k).mul_left (Real.exp ((k : ℝ) * Real.pi / 24)))
  have hexp_main_bd :
      ‖Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24)))‖ ≤
        Real.exp (2 * Real.pi * (n : ℝ)) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hc1 : (2 * Real.pi / (p : ℂ)) = (((2 * Real.pi / (p : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    have hc2 : ((n : ℂ) - (k : ℂ) / 24) = ((((n : ℝ) - (k : ℝ) / 24 : ℝ)) : ℂ) := by
      push_cast; rfl
    have hre : (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24))).re =
        2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) / (N : ℝ) ^ 2 := by
      rw [hc1, hc2, Complex.re_ofReal_mul, mul_comm z, Complex.re_ofReal_mul]
      dsimp [z]; rw [chordZ_re]; push_cast; field_simp [hp_pos.ne', hN_pos.ne']
    rw [hre]
    rcases n with _ | n
    · simp only [Nat.cast_zero, zero_sub, mul_zero]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 24 by positivity])) (by positivity)
    · have hnk0 : 0 ≤ ((n + 1 : ℕ) : ℝ) - (k : ℝ) / 24 := by
        have : (k : ℝ) ≤ 12 := mod_cast hk12; push_cast; linarith
      calc 2 * Real.pi * (((n + 1 : ℕ) : ℝ) - (k : ℝ) / 24) / (N : ℝ) ^ 2
          ≤ 2 * Real.pi * (((n + 1 : ℕ) : ℝ) - (k : ℝ) / 24) :=
            div_le_self (mul_nonneg (by positivity) hnk0) (mod_cast hm1)
        _ ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
            nlinarith [Real.pi_pos, show (0 : ℝ) ≤ (k : ℝ) / 24 by positivity]
  have homega_norm : ‖dedekindOmega (h : ℤ) p ^ k *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ))‖ = 1 := by
    rw [norm_mul, norm_pow, norm_dedekindOmega, one_pow, one_mul, Complex.norm_exp,
      show -2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) =
        (((-2 * Real.pi * (n : ℝ) * (h : ℝ) / (p : ℝ) : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  have hsplit_fac : mainChordIntegrand k n p (N ^ 2) Φ *
        ((TauCeti.qPochhammerInf q₂ q₂)⁻¹ ^ k - 1) =
      z ^ ((k : ℂ) / 2) * Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24))) *
        (E * ((TauCeti.qPochhammerInf q₂ q₂)⁻¹ ^ k - 1)) := by
    dsimp only [mainChordIntegrand, E]; rw [Complex.exp_add]; ring
  rw [norm_mul, homega_norm, one_mul, hsplit_fac, norm_mul, norm_mul]
  calc _ ≤ (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) * Real.exp (2 * Real.pi * (n : ℝ)) *
        (Real.exp ((k : ℝ) * Real.pi / 24) * constC1 k) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

private lemma integrable_one_add_sq_rpow_neg_local {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) := by
  have hcont : Continuous (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hIoi : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(s + 1)) (by linarith) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + u ^ 2) ^ (-(s + 1) / 2)
        ≤ (u ^ 2) ^ (-(s + 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) (by linarith) (by linarith)
      _ = u ^ (-(s + 1)) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]; congr 1; ring
  have hIio : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) (Set.Iio (-1)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 := by
      ext u; simp only [Set.mem_preimage, Homeomorph.coe_neg, Set.mem_Iio, Set.mem_Ioi]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [Homeomorph.coe_neg, show Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 from hpre]
    exact hIoi.congr_fun (fun u _ ↦ by simp [Function.comp_apply]) measurableSet_Ioi
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iio (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 by
    ext u; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    rcases lt_or_ge u (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt u 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2]
  exact (hIio.union hcont.integrableOn_Icc).union hIoi

private lemma one_add_mul_I_ne_zero_local (u : ℝ) : (1 : ℂ) + (u : ℂ) * Complex.I ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))

private lemma ofReal_pos_mul_cpow_local {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hz), Complex.log_ofReal_mul hr hz,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hrC]
  congr 2; rw [Complex.ofReal_log hr.le]

private lemma rademacher_sym_chord_eq_vertical_segment {k n p N : ℕ} (_hn1 : 1 ≤ n) (hp1 : 1 ≤ p)
    (hN1 : 1 ≤ N) :
    let d : ℝ := ((p : ℝ) / (N : ℝ) ^ 2) ^ 2 + (1 / (2 * (N : ℝ))) ^ 2
    let γ : ℝ := ((p : ℝ) / (N : ℝ) ^ 2) / d
    let V₀ : ℝ := (1 / (2 * (N : ℝ))) / d
    ∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
        mainChordIntegrand k n p (N ^ 2) Φ =
      (1 / (p : ℂ)) *
        ∫ v in (-V₀)..V₀, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I) := by
  intro d γ V₀
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hγ_pos : 0 < γ := div_pos (by positivity) hd_pos
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  let c₁ : ℝ := 2 * Real.pi / (p : ℝ) * ((n : ℝ) - (k : ℝ) / 24)
  let c₂ : ℝ := 2 * Real.pi / (p : ℝ) * ((k : ℝ) / 24)
  have hneg := intervalIntegral.integral_comp_neg
    (a := -(1 / (2 * (p : ℝ) * (N : ℝ)))) (b := 1 / (2 * (p : ℝ) * (N : ℝ)))
    (fun Φ : ℝ ↦
      (((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) ^ ((k : ℂ) / 2)) *
        Complex.exp ((c₁ : ℂ) * ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) +
          (c₂ : ℂ) * 1 / ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ))))
  rw [neg_neg] at hneg
  have hchord1 :
      ∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
          mainChordIntegrand k n p (N ^ 2) Φ =
        ∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
          (((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) ^ ((k : ℂ) / 2)) *
            Complex.exp ((c₁ : ℂ) * ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) +
              (c₂ : ℂ) * 1 / ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ))) := by
    rw [← hneg]
    refine intervalIntegral.integral_congr fun Φ _ ↦ ?_
    dsimp only [mainChordIntegrand, c₁, c₂]; rw [chordZ_def]
    push_cast
    have hz_eq : (p : ℂ) / (N : ℂ) ^ 2 - Complex.I * (p : ℂ) * (Φ : ℂ) =
        (p : ℂ) / (N : ℂ) ^ 2 + Complex.I * (p : ℂ) * -(Φ : ℂ) := by ring
    rw [hz_eq]; congr 1; congr 1; field_simp [hpC]; ring
  have hmul := intervalIntegral.integral_comp_mul_left
    (a := -(1 / (2 * (p : ℝ) * (N : ℝ)))) (b := 1 / (2 * (p : ℝ) * (N : ℝ)))
    (f := fun y : ℝ ↦
      (((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2)) *
        Complex.exp ((c₁ : ℂ) * ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) +
          (c₂ : ℂ) * 1 / ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)))) hp.ne'
  have hb1 : (p : ℝ) * -(1 / (2 * (p : ℝ) * (N : ℝ))) = -(1 / (2 * (N : ℝ))) := by
    field_simp [hp.ne', hN.ne']
  have hb2 : (p : ℝ) * (1 / (2 * (p : ℝ) * (N : ℝ))) = 1 / (2 * (N : ℝ)) := by
    field_simp [hp.ne', hN.ne']
  rw [hb1, hb2, Complex.real_smul, Complex.ofReal_inv] at hmul
  have hchord2 :
      ∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
          mainChordIntegrand k n p (N ^ 2) Φ =
        (1 / (p : ℂ)) * ∫ y in (-(1 / (2 * (N : ℝ))))..(1 / (2 * (N : ℝ))),
          (((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2)) *
            Complex.exp ((c₁ : ℂ) * ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) +
              (c₂ : ℂ) * 1 / ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ))) := by
    have hmul' :
        ∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
            (((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) ^ ((k : ℂ) / 2)) *
              Complex.exp ((c₁ : ℂ) * ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) +
                  Complex.I * (p : ℂ) * (Φ : ℂ)) +
                (c₂ : ℂ) * 1 / ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) +
                  Complex.I * (p : ℂ) * (Φ : ℂ))) =
          (p : ℂ)⁻¹ * ∫ y in (-(1 / (2 * (N : ℝ))))..(1 / (2 * (N : ℝ))),
            (((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2)) *
              Complex.exp ((c₁ : ℂ) * ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) +
                (c₂ : ℂ) * 1 / ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ))) := by
      have hp_inv : (p : ℂ)⁻¹ = (((p : ℝ) : ℂ))⁻¹ := by push_cast; rfl
      rw [hp_inv, ← hmul]
      refine intervalIntegral.integral_congr fun Φ _ ↦ ?_
      push_cast; simp only [mul_assoc]
    rw [hchord1, hmul', ← one_div]
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  obtain ⟨G, hG⟩ := TauCeti.Contour.isExactOn_of_starConvex
    (isOpen_lt continuous_const Complex.continuous_re)
    ((convex_halfSpace_re_gt 0).starConvex (x := (1 : ℂ)) (by change 0 < (1 : ℂ).re; norm_num))
    (differentiableOn_contourIntegrandF k n p)
  let σ : ℝ → ℂ := fun y ↦ ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ))⁻¹
  have hz_re : ∀ y : ℝ, 0 < ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)).re := fun y ↦ by
    have hre : ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)).re =
        (p : ℝ) / ((N ^ 2 : ℕ) : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      simp
    rw [hre]; positivity
  have hσ_mem : ∀ y : ℝ, σ y ∈ Ω := fun y ↦ by
    change 0 < (σ y).re; rw [Complex.inv_re]
    exact div_pos (hz_re y) (Complex.normSq_pos.mpr (by
      intro h0; have := hz_re y; rw [h0] at this; simp at this))
  have hGσ_deriv : ∀ y : ℝ,
      HasDerivAt (fun u : ℝ ↦ Complex.I * G (σ u))
        ((((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2)) *
          Complex.exp ((c₁ : ℂ) * ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) +
            (c₂ : ℂ) * 1 / ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)))) y := fun y ↦ by
    set z : ℂ := (p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)
    have hz0 : z ≠ 0 := by
      intro h0; have := hz_re y; change 0 < z.re at this; rw [h0] at this; simp at this
    have hd_z : HasDerivAt (fun u : ℝ ↦ (p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (u : ℂ))
        Complex.I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_add
        ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ))
    have hd_σ : HasDerivAt σ (-Complex.I / z ^ 2) y := by convert hd_z.inv hz0 using 1
    refine (((hG (σ y) (hσ_mem y)).comp y hd_σ).const_mul Complex.I).congr_deriv ?_
    have hz_arg : z.arg ≠ Real.pi :=
      Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr (Or.inl (hz_re y)))
    have hpow : (z⁻¹) ^ (-((k : ℂ) / 2 + 2)) * (z ^ 2)⁻¹ = z ^ ((k : ℂ) / 2) := by
      rw [Complex.inv_cpow z _ hz_arg, ← Complex.cpow_neg, ← Complex.cpow_ofNat z 2,
        ← Complex.cpow_neg, ← Complex.cpow_add _ _ hz0]
      congr 1; ring
    change Complex.I * (contourIntegrandF k n p z⁻¹ * (-Complex.I / z ^ 2)) = _
    dsimp only [contourIntegrandF]
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    calc Complex.I *
          (Complex.exp ((c₂ : ℂ) * z⁻¹ + (c₁ : ℂ) / z⁻¹) * (z⁻¹) ^ (-((k : ℂ) / 2 + 2)) *
            (-Complex.I / z ^ 2))
        = (Complex.I * (-Complex.I)) * (((z⁻¹) ^ (-((k : ℂ) / 2 + 2)) * (z ^ 2)⁻¹) *
            Complex.exp ((c₁ : ℂ) * z + (c₂ : ℂ) * 1 / z)) := by
          rw [div_inv_eq_mul, ← div_eq_mul_inv (c₂ : ℂ), add_comm ((c₂ : ℂ) / z),
            div_eq_mul_inv (-Complex.I), mul_one]
          ring
      _ = z ^ ((k : ℂ) / 2) * Complex.exp ((c₁ : ℂ) * z + (c₂ : ℂ) * 1 / z) := by
          rw [hI, one_mul, hpow]
  have hint_chord : IntervalIntegrable
      (fun y : ℝ ↦ (((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2)) *
        Complex.exp ((c₁ : ℂ) * ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ)) +
          (c₂ : ℂ) * 1 / ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ))))
      volume (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) := by
    refine ContinuousOn.intervalIntegrable fun y _ ↦ ContinuousAt.continuousWithinAt ?_
    have hz_re_y := hz_re y
    have hz0 : (p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (y : ℂ) ≠ 0 := by
      intro h0; rw [h0] at hz_re_y; simp at hz_re_y
    have hlin : Continuous fun u : ℝ ↦ (p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (u : ℂ) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact (ContinuousAt.cpow hlin.continuousAt continuousAt_const (Or.inl hz_re_y)).mul
      (ContinuousAt.cexp (((continuous_const.mul hlin).continuousAt).add
        (continuousAt_const.div hlin.continuousAt hz0)))
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hGσ_deriv y) hint_chord
  have hτ_mem : ∀ v : ℝ, (γ : ℂ) + (v : ℂ) * Complex.I ∈ Ω := fun v ↦ by
    change 0 < ((γ : ℂ) + (v : ℂ) * Complex.I).re; simp [hγ_pos]
  have hGτ_deriv : ∀ v : ℝ,
      HasDerivAt (fun u : ℝ ↦ -Complex.I * G ((γ : ℂ) + (u : ℂ) * Complex.I))
        (contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) v := fun v ↦ by
    have hd_τ : HasDerivAt (fun u : ℝ ↦ (γ : ℂ) + (u : ℂ) * Complex.I) Complex.I v := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I).const_add (γ : ℂ)
    exact (((hG _ (hτ_mem v)).comp v hd_τ).const_mul (-Complex.I)).congr_deriv (by
      calc -Complex.I * (contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I) * Complex.I)
          = (-Complex.I * Complex.I) *
              contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I) := by ring
        _ = contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I) := by simp)
  have hint_vert : IntervalIntegrable
      (fun v : ℝ ↦ contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) volume (-V₀) V₀ := by
    refine ContinuousOn.intervalIntegrable fun v _ ↦ ContinuousAt.continuousWithinAt ?_
    have hw_re : 0 < ((γ : ℂ) + (v : ℂ) * Complex.I).re := hτ_mem v
    have hw0 : (γ : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by intro h0; rw [h0] at hw_re; simp at hw_re
    have hlin : Continuous fun u : ℝ ↦ (γ : ℂ) + (u : ℂ) * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (ContinuousAt.cexp (((continuous_const.mul hlin).continuousAt).add
      (continuousAt_const.div hlin.continuousAt hw0))).mul
      (ContinuousAt.cpow hlin.continuousAt continuousAt_const (Or.inl hw_re))
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hGτ_deriv v) hint_vert
  have hend_eq : ∀ s : ℝ, s = 1 / (2 * (N : ℝ)) ∨ s = -(1 / (2 * (N : ℝ))) →
      (σ s = (γ : ℂ) + ((-s / d : ℝ) : ℂ) * Complex.I) := fun s _ ↦ by
    dsimp only [σ, γ]
    have hprod : ((p : ℂ) / ((N ^ 2 : ℕ) : ℂ) + Complex.I * (s : ℂ)) *
        ((p : ℂ) / (N : ℂ) ^ 2 / (d : ℂ) + Complex.I * (-(s : ℂ) / (d : ℂ))) = 1 := by
      push_cast
      have hs_sq : (s : ℝ) ^ 2 = (1 / (2 * (N : ℝ))) ^ 2 := by
        rcases ‹s = _ ∨ s = _› with rfl | rfl <;> ring
      have hd_eq : (d : ℂ) = ((p : ℂ) / (N : ℂ) ^ 2) ^ 2 + (s : ℂ) ^ 2 := by
        dsimp [d]; rw [← hs_sq]; push_cast; rfl
      have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      rw [mul_div_assoc', ← add_div, mul_div_assoc', div_eq_one_iff_eq hdC]
      calc ((p : ℂ) / (N : ℂ) ^ 2 + Complex.I * (s : ℂ)) *
            ((p : ℂ) / (N : ℂ) ^ 2 + Complex.I * -(s : ℂ))
          = ((p : ℂ) / (N : ℂ) ^ 2) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
        _ = ((p : ℂ) / (N : ℂ) ^ 2) ^ 2 + (s : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = (d : ℂ) := hd_eq.symm
    rw [inv_eq_of_mul_eq_one_right hprod]; push_cast; ring
  have hend_pos : σ (1 / (2 * (N : ℝ))) = (γ : ℂ) + ((-V₀ : ℝ) : ℂ) * Complex.I := by
    simpa [V₀, neg_div] using hend_eq (1 / (2 * (N : ℝ))) (Or.inl rfl)
  have hend_neg : σ (-(1 / (2 * (N : ℝ)))) = (γ : ℂ) + (V₀ : ℂ) * Complex.I := by
    simpa [V₀, neg_div, neg_neg] using hend_eq (-(1 / (2 * (N : ℝ)))) (Or.inr rfl)
  rw [hchord2, hftc1, hftc2, hend_pos, hend_neg]; ring

private lemma rademacher_vertical_line_eq {k n p : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hn1 : 1 ≤ n)
    (hp1 : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    (1 / (p : ℂ)) * (∫ v : ℝ, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) =
      ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
        ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) / (p : ℝ) *
        Real.besselI ((k : ℝ) / 2 + 1)
          (4 * Real.pi / (p : ℝ) * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℝ) :
        ℂ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hν_pos : (0 : ℝ) < (k : ℝ) / 2 + 1 := by positivity
  have hnk_pos : 0 < (n : ℝ) - (k : ℝ) / 24 := by
    have : (1 : ℝ) ≤ n := mod_cast hn1; have : (k : ℝ) ≤ 12 := mod_cast hk12; linarith
  let c₁ : ℝ := 2 * Real.pi / (p : ℝ) * ((n : ℝ) - (k : ℝ) / 24)
  let c₂ : ℝ := 2 * Real.pi / (p : ℝ) * ((k : ℝ) / 24)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  set A : ℝ := c₂ * γ
  set B : ℝ := c₁ / γ
  have hA : 0 < A := mul_pos hc₂ hγ
  have hB : 0 < B := div_pos hc₁ hγ
  have hsub := Measure.integral_comp_mul_left
    (g := fun u : ℝ ↦
      Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) + (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 + 1 : ℝ) : ℂ) + 1))) γ⁻¹
  rw [inv_inv, abs_of_pos hγ, Complex.real_smul] at hsub
  have hcongr :
      (∫ v : ℝ, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) =
        ((γ ^ (-((k : ℝ) / 2 + 1)) : ℝ) : ℂ) *
          ∫ u : ℝ,
            Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) +
                (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
              ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 + 1 : ℝ) : ℂ) + 1)) := by
    have hmul_γ :
        ((γ ^ (-((k : ℝ) / 2 + 1)) : ℝ) : ℂ) *
          ∫ u : ℝ,
            Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) +
                (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
              ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 + 1 : ℝ) : ℂ) + 1)) =
        ((γ ^ (-((k : ℝ) / 2 + 2)) : ℝ) : ℂ) *
          ((γ : ℂ) * ∫ u : ℝ,
            Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) +
                (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
              ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 + 1 : ℝ) : ℂ) + 1))) := by
      rw [← mul_assoc]; congr 1
      rw [← Complex.ofReal_mul, show -((k : ℝ) / 2 + 1) = -((k : ℝ) / 2 + 2) + 1 by ring,
        Real.rpow_add hγ, Real.rpow_one]
    rw [hmul_γ, ← hsub, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [contourIntegrandF, A, B]
    have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have hw_eq : (γ : ℂ) + (v : ℂ) * Complex.I =
        (γ : ℂ) * (1 + ((γ⁻¹ * v : ℝ) : ℂ) * Complex.I) := by push_cast; field_simp [hγC]
    have hpow_γ : ((γ : ℂ) + (v : ℂ) * Complex.I) ^ (-((k : ℂ) / 2 + 2)) =
        ((γ ^ (-((k : ℝ) / 2 + 2)) : ℝ) : ℂ) *
          ((1 : ℂ) + ((γ⁻¹ * v : ℝ) : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 + 1 : ℝ) : ℂ) + 1)) := by
      rw [hw_eq, ofReal_pos_mul_cpow_local hγ (one_add_mul_I_ne_zero_local _)]
      have h1 : -((k : ℂ) / 2 + 2) = ((-((k : ℝ) / 2 + 2) : ℝ) : ℂ) := by push_cast; ring
      have h2 : -((((k : ℝ) / 2 + 1 : ℝ) : ℂ) + 1) = -((k : ℂ) / 2 + 2) := by push_cast; ring
      rw [h2, h1, Complex.ofReal_cpow hγ.le]
    have hexp_eq :
        (c₂ : ℂ) * ((γ : ℂ) + (v : ℂ) * Complex.I) + (c₁ : ℂ) / ((γ : ℂ) + (v : ℂ) * Complex.I) =
          ((c₂ * γ : ℝ) : ℂ) * (1 + ((γ⁻¹ * v : ℝ) : ℂ) * Complex.I) +
            ((c₁ / γ : ℝ) : ℂ) / (1 + ((γ⁻¹ * v : ℝ) : ℂ) * Complex.I) := by
      rw [hw_eq]; push_cast; field_simp [hγC, one_add_mul_I_ne_zero_local (γ⁻¹ * v)]
    rw [hpow_γ, hexp_eq]; ring
  rw [hcongr, integral_cexp_add_inv_div_one_add_mul_I_cpow hν_pos hA hB,
    show (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hAB_ratio :
      γ ^ (-((k : ℝ) / 2 + 1)) * (A / B) ^ (((k : ℝ) / 2 + 1) / 2) =
        ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) := by
    have hAB_eq : A / B = γ ^ 2 * (((k : ℝ) / 24) / ((n : ℝ) - (k : ℝ) / 24)) := by
      dsimp [A, B, c₁, c₂]; field_simp [hp.ne', hγ.ne', hnk_pos.ne']
    rw [hAB_eq, Real.mul_rpow (sq_nonneg γ) (by positivity), ← Real.rpow_natCast γ 2,
      ← Real.rpow_mul hγ.le, show ((2 : ℕ) : ℝ) * (((k : ℝ) / 2 + 1) / 2) = (k : ℝ) / 2 + 1 by
        norm_num; ring, ← mul_assoc, ← Real.rpow_add hγ, neg_add_cancel, Real.rpow_zero, one_mul,
      Real.div_rpow (by positivity) hnk_pos.le,
      show (((k : ℝ) / 2 + 1) / 2) = (k : ℝ) / 4 + 1 / 2 by ring,
      div_eq_mul_inv, ← Real.rpow_neg hnk_pos.le, mul_comm]
  have hAB_prod :
      2 * Real.sqrt (A * B) =
        4 * Real.pi / (p : ℝ) * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24)) := by
    have hprod_eq : 4 * (A * B) =
        (4 * Real.pi / (p : ℝ)) ^ 2 * ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24)) := by
      dsimp [A, B, c₁, c₂]; field_simp [hp.ne', hγ.ne']; ring
    calc 2 * Real.sqrt (A * B) = Real.sqrt 4 * Real.sqrt (A * B) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      _ = Real.sqrt (4 * (A * B)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = _ := by rw [hprod_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hAB_prod]
  calc 1 / (p : ℝ) *
        (γ ^ (-((k : ℝ) / 2 + 1)) * (2 * Real.pi * (A / B) ^ (((k : ℝ) / 2 + 1) / 2) *
          Real.besselI ((k : ℝ) / 2 + 1)
            (4 * Real.pi / (p : ℝ) * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24)))))
      = 2 * Real.pi * (γ ^ (-((k : ℝ) / 2 + 1)) * (A / B) ^ (((k : ℝ) / 2 + 1) / 2)) / (p : ℝ) *
          Real.besselI ((k : ℝ) / 2 + 1)
            (4 * Real.pi / (p : ℝ) * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) := by
          ring
    _ = _ := by rw [hAB_ratio]; ring

/-- Small-arc error bound between the symmetric Farey-chord integral of `mainChordIntegrand` and
the modified-Bessel Rademacher summand (`1 ≤ k ≤ 12`, `n ≥ 1`, `1 ≤ p ≤ N`). -/
theorem rademacher_sym_chord_error_le {k n p N : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hn1 : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    ‖(∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
          mainChordIntegrand k n p (N ^ 2) Φ) -
        ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) / (p : ℝ) *
          Real.besselI ((k : ℝ) / 2 + 1)
            (4 * Real.pi / (p : ℝ) * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℝ) :
          ℂ)‖ ≤
      (2 / (p : ℝ)) * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) /
        ((k : ℝ) / 2 + 1) * ((2 / 5 : ℝ) * (N : ℝ)) ^ (-((k : ℝ) / 2 + 1)) := by
  have hN1 : 1 ≤ N := hp1.trans hpN
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : 0 < (n : ℝ) - (k : ℝ) / 24 := by
    have : (1 : ℝ) ≤ n := mod_cast hn1; have : (k : ℝ) ≤ 12 := mod_cast hk12; linarith
  set d : ℝ := ((p : ℝ) / (N : ℝ) ^ 2) ^ 2 + (1 / (2 * (N : ℝ))) ^ 2
  set γ : ℝ := ((p : ℝ) / (N : ℝ) ^ 2) / d
  set V₀ : ℝ := (1 / (2 * (N : ℝ))) / d
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hγ_pos : 0 < γ := div_pos (by positivity) hd_pos
  have hV₀_pos : 0 < V₀ := div_pos (by positivity) hd_pos
  have hd_lb : 1 / (4 * (N : ℝ) ^ 2) ≤ d := by
    dsimp [d]
    have h1 : (1 / (2 * (N : ℝ))) ^ 2 = 1 / (4 * (N : ℝ) ^ 2) := by ring
    linarith [sq_nonneg ((p : ℝ) / (N : ℝ) ^ 2)]
  have hd_ub : d ≤ 5 / (4 * (N : ℝ) ^ 2) := by
    dsimp [d]
    have hpR : (p : ℝ) ≤ (N : ℝ) := mod_cast hpN
    have h1 : ((p : ℝ) / (N : ℝ) ^ 2) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : (p : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hp.le hpR 2
      nlinarith [sq_nonneg (N : ℝ)]
    calc ((p : ℝ) / (N : ℝ) ^ 2) ^ 2 + (1 / (2 * (N : ℝ))) ^ 2
        ≤ 1 / (N : ℝ) ^ 2 + (1 / (2 * (N : ℝ))) ^ 2 := add_le_add h1 le_rfl
      _ = 5 / (4 * (N : ℝ) ^ 2) := by ring
  have hV₀_ge : (2 / 5 : ℝ) * (N : ℝ) ≤ V₀ := by
    dsimp [V₀]
    calc (2 / 5 : ℝ) * (N : ℝ) = (1 / (2 * (N : ℝ))) / (5 / (4 * (N : ℝ) ^ 2)) := by
          field_simp [hN.ne']; ring
      _ ≤ (1 / (2 * (N : ℝ))) / d := div_le_div_of_nonneg_left (by positivity) hd_pos hd_ub
  let c₁ : ℝ := 2 * Real.pi / (p : ℝ) * ((n : ℝ) - (k : ℝ) / 24)
  let c₂ : ℝ := 2 * Real.pi / (p : ℝ) * ((k : ℝ) / 24)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₂γ_le : c₂ * γ ≤ (k : ℝ) * Real.pi / 3 := by
    have hγp : γ / (p : ℝ) ≤ 4 := by
      dsimp [γ]
      calc ((p : ℝ) / (N : ℝ) ^ 2) / d / (p : ℝ) = (1 / (N : ℝ) ^ 2) / d := by
            field_simp [hp.ne', hN.ne']
        _ ≤ (1 / (N : ℝ) ^ 2) / (1 / (4 * (N : ℝ) ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hd_lb
        _ = 4 := by field_simp [hN.ne']
    dsimp [c₂]
    calc 2 * Real.pi / (p : ℝ) * ((k : ℝ) / 24) * γ =
          (2 * Real.pi * ((k : ℝ) / 24)) * (γ / (p : ℝ)) := by ring
      _ ≤ (2 * Real.pi * ((k : ℝ) / 24)) * 4 := mul_le_mul_of_nonneg_left hγp (by positivity)
      _ = (k : ℝ) * Real.pi / 3 := by ring
  have htail_norm : ∀ {v : ℝ}, V₀ ≤ |v| →
      ‖contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) *
          (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) / 2 + 2) / 2) := by
    intro v hv
    dsimp only [contourIntegrandF]
    have hw_re : ((γ : ℂ) + (v : ℂ) * Complex.I).re = γ := by simp
    have hw_norm : ‖(γ : ℂ) + (v : ℂ) * Complex.I‖ = Real.sqrt (γ ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
    have hexp_re :
        ((c₂ : ℂ) * ((γ : ℂ) + (v : ℂ) * Complex.I) +
          (c₁ : ℂ) / ((γ : ℂ) + (v : ℂ) * Complex.I)).re =
          c₂ * γ + c₁ * (γ / (γ ^ 2 + v ^ 2)) := by
      rw [Complex.add_re, Complex.re_ofReal_mul, hw_re, div_eq_mul_inv, Complex.re_ofReal_mul,
        Complex.inv_re, hw_re, Complex.normSq_apply]; simp [sq]
    have hcpow_norm :
        ‖((γ : ℂ) + (v : ℂ) * Complex.I) ^ (-((k : ℂ) / 2 + 2))‖ =
          (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) / 2 + 2) / 2) := by
      rw [show -((k : ℂ) / 2 + 2) = ((-((k : ℝ) / 2 + 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_real, hw_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [norm_mul, Complex.norm_exp, hexp_re, hcpow_norm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have hγV_eq : γ ^ 2 + V₀ ^ 2 = 1 / d := by
      dsimp [γ, V₀, d]; field_simp [hd_pos.ne', hN.ne']
    have hv_sq : V₀ ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hV₀_pos.le hv 2
    have hx_le : γ / (γ ^ 2 + v ^ 2) ≤ (p : ℝ) / (N : ℝ) ^ 2 := by
      calc γ / (γ ^ 2 + v ^ 2) ≤ γ / (γ ^ 2 + V₀ ^ 2) :=
            div_le_div_of_nonneg_left hγ_pos.le (by positivity) (by linarith)
        _ = (p : ℝ) / (N : ℝ) ^ 2 := by rw [hγV_eq]; dsimp [γ]; field_simp [hd_pos.ne']
    have hc₁_le : c₁ * (γ / (γ ^ 2 + v ^ 2)) ≤ 2 * Real.pi * (n : ℝ) := by
      calc c₁ * (γ / (γ ^ 2 + v ^ 2)) ≤ c₁ * ((p : ℝ) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hx_le hc₁.le
        _ = 2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) / (N : ℝ) ^ 2 := by
            dsimp [c₁]; field_simp [hp.ne', hN.ne']
        _ ≤ 2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) :=
            div_le_self (by positivity) (by exact_mod_cast (by nlinarith : 1 ≤ N ^ 2))
        _ ≤ 2 * Real.pi * (n : ℝ) := by nlinarith [Real.pi_pos]
    linarith
  have hint_all :
      Integrable (fun v : ℝ ↦ contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) := by
    have hdom : Integrable (fun v : ℝ ↦
        Real.exp (c₂ * γ + c₁ / γ) * (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) / 2 + 2) / 2)) := by
      have h1 := (integrable_one_add_sq_rpow_neg_local (s := (k : ℝ) / 2 + 1)
        (by positivity)).comp_mul_left' (inv_ne_zero hγ_pos.ne')
      refine (h1.const_mul (Real.exp (c₂ * γ + c₁ / γ) * γ ^ (-((k : ℝ) / 2 + 2)))).congr
        (Eventually.of_forall fun v ↦ ?_)
      dsimp only [Function.comp_apply]
      have hsq : γ ^ 2 + v ^ 2 = γ ^ 2 * (1 + (γ⁻¹ * v) ^ 2) := by field_simp [hγ_pos.ne']
      rw [show -(((k : ℝ) / 2 + 1) + 1) / 2 = -((k : ℝ) / 2 + 2) / 2 by ring, hsq,
        Real.mul_rpow (sq_nonneg γ) (by positivity), ← Real.rpow_natCast γ 2,
        ← Real.rpow_mul hγ_pos.le, show ((2 : ℕ) : ℝ) * (-((k : ℝ) / 2 + 2) / 2) =
          -((k : ℝ) / 2 + 2) by norm_num; ring]
      ring
    refine hdom.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
    · refine (continuous_iff_continuousAt.mpr fun v ↦ ?_).aestronglyMeasurable
      have hw_re : 0 < ((γ : ℂ) + (v : ℂ) * Complex.I).re := by simp [hγ_pos]
      have hw0 : (γ : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by intro h0; rw [h0] at hw_re; simp at hw_re
      have hlin : Continuous fun u : ℝ ↦ (γ : ℂ) + (u : ℂ) * Complex.I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (ContinuousAt.cexp (((continuous_const.mul hlin).continuousAt).add
        (continuousAt_const.div hlin.continuousAt hw0))).mul
        (ContinuousAt.cpow hlin.continuousAt continuousAt_const (Or.inl hw_re))
    · dsimp only [contourIntegrandF]
      have hw_re : ((γ : ℂ) + (v : ℂ) * Complex.I).re = γ := by simp
      have hw_norm : ‖(γ : ℂ) + (v : ℂ) * Complex.I‖ = Real.sqrt (γ ^ 2 + v ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      have hexp_re :
          ((c₂ : ℂ) * ((γ : ℂ) + (v : ℂ) * Complex.I) +
            (c₁ : ℂ) / ((γ : ℂ) + (v : ℂ) * Complex.I)).re =
            c₂ * γ + c₁ * (γ / (γ ^ 2 + v ^ 2)) := by
        rw [Complex.add_re, Complex.re_ofReal_mul, hw_re, div_eq_mul_inv, Complex.re_ofReal_mul,
          Complex.inv_re, hw_re, Complex.normSq_apply]; simp [sq]
      have hcpow_norm :
          ‖((γ : ℂ) + (v : ℂ) * Complex.I) ^ (-((k : ℂ) / 2 + 2))‖ =
            (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) / 2 + 2) / 2) := by
        rw [show -((k : ℂ) / 2 + 2) = ((-((k : ℝ) / 2 + 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_real, hw_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [norm_mul, Complex.norm_exp, hexp_re, hcpow_norm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      have hdiv_le : γ / (γ ^ 2 + v ^ 2) ≤ 1 / γ := by
        rw [div_le_div_iff₀ (by positivity) hγ_pos]; nlinarith [sq_nonneg v]
      linarith [mul_le_mul_of_nonneg_left hdiv_le hc₁.le, show c₁ * (1 / γ) = c₁ / γ by ring]
  have hsplit_univ :
      (∫ v : ℝ, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) =
        (∫ v in Set.Iio (-V₀), contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) +
          (∫ v in (-V₀)..V₀, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) +
          (∫ v in Set.Ioi V₀, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := -V₀),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn,
      integral_Iic_eq_integral_Iio, ← Set.Ioc_union_Ioi_eq_Ioi (by linarith : -V₀ ≤ V₀),
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn,
      ← intervalIntegral.integral_of_le (by linarith : -V₀ ≤ V₀), add_assoc]
  have herr_eq :
      (∫ Φ in (-(1 / (2 * (p : ℝ) * (N : ℝ))))..(1 / (2 * (p : ℝ) * (N : ℝ))),
          mainChordIntegrand k n p (N ^ 2) Φ) -
        ((2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) ^ (-((k : ℝ) / 4 + 1 / 2)) *
          ((k : ℝ) / 24) ^ ((k : ℝ) / 4 + 1 / 2) / (p : ℝ) *
          Real.besselI ((k : ℝ) / 2 + 1)
            (4 * Real.pi / (p : ℝ) * Real.sqrt ((k : ℝ) / 24 * ((n : ℝ) - (k : ℝ) / 24))) : ℝ) :
          ℂ) =
      -(1 / (p : ℂ)) *
        ((∫ v in Set.Iio (-V₀), contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) +
          (∫ v in Set.Ioi V₀, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I))) := by
    rw [rademacher_sym_chord_eq_vertical_segment hn1 hp1 hN1,
      ← rademacher_vertical_line_eq hk1 hk12 hn1 hp1 hγ_pos, hsplit_univ]; ring
  have hrpow_v_int : IntegrableOn (fun v : ℝ ↦ v ^ (-((k : ℝ) / 2 + 2))) (Set.Ioi V₀) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hV₀_pos
  have hrpow_int : IntegrableOn (fun v : ℝ ↦ Real.exp (2 * Real.pi * (n : ℝ) +
      (k : ℝ) * Real.pi / 3) * v ^ (-((k : ℝ) / 2 + 2))) (Set.Ioi V₀) :=
    hrpow_v_int.const_mul _
  have hnorm_v : ∀ v ∈ Set.Ioi V₀,
      Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) *
          (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) / 2 + 2) / 2) ≤
        Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) * v ^ (-((k : ℝ) / 2 + 2)) := by
    intro v (hv : V₀ < v)
    have hv0 : 0 < v := hV₀_pos.trans hv
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) / 2 + 2) / 2)
        ≤ (v ^ 2) ^ (-((k : ℝ) / 2 + 2) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hv0) (by linarith [sq_nonneg γ]) (by linarith)
      _ = v ^ (-((k : ℝ) / 2 + 2)) := by
          rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le]; congr 1; ring
  have htail_pos_bd :
      ‖∫ v in Set.Ioi V₀, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) *
          ∫ v in Set.Ioi V₀, v ^ (-((k : ℝ) / 2 + 2)) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le hrpow_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : V₀ < v)
    exact (htail_norm ((le_of_lt hv).trans (le_abs_self v))).trans (hnorm_v v hv)
  have htail_neg_bd :
      ‖∫ v in Set.Iio (-V₀), contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) *
          ∫ v in Set.Ioi V₀, v ^ (-((k : ℝ) / 2 + 2)) := by
    have hneg_eq :
        (∫ v in Set.Iio (-V₀), contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) =
          ∫ v in Set.Ioi V₀, contourIntegrandF k n p ((γ : ℂ) + ((-v : ℝ) : ℂ) * Complex.I) := by
      have hsub := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun v : ℝ ↦ contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) (Set.Iio (-V₀))
      have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Iio (-V₀) = Set.Ioi V₀ := by
        ext v; simp only [Set.mem_preimage, Homeomorph.coe_neg, Set.mem_Iio, Set.mem_Ioi]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [Homeomorph.coe_neg] at hpre; rw [hpre] at hsub; simpa using hsub.symm
    rw [hneg_eq, ← integral_const_mul]
    refine norm_integral_le_of_norm_le hrpow_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : V₀ < v)
    have habs : V₀ ≤ |-v| := by rw [abs_neg, abs_of_pos (hV₀_pos.trans hv)]; exact hv.le
    have hb := htail_norm habs
    simp only [neg_sq] at hb
    exact hb.trans (hnorm_v v hv)
  have hval : ∫ v in Set.Ioi V₀, v ^ (-((k : ℝ) / 2 + 2)) =
      V₀ ^ (-((k : ℝ) / 2 + 1)) / ((k : ℝ) / 2 + 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hV₀_pos]
    have hexp : -((k : ℝ) / 2 + 2) + 1 = -((k : ℝ) / 2 + 1) := by ring
    rw [hexp, neg_div, div_neg, neg_neg]
  have hV₀_rpow : V₀ ^ (-((k : ℝ) / 2 + 1)) ≤ ((2 / 5 : ℝ) * (N : ℝ)) ^ (-((k : ℝ) / 2 + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hV₀_ge (by linarith)
  rw [herr_eq, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (p : ℝ) *
        ‖(∫ v in Set.Iio (-V₀), contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)) +
          ∫ v in Set.Ioi V₀, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ 1 / (p : ℝ) *
          (‖∫ v in Set.Iio (-V₀), contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)‖ +
            ‖∫ v in Set.Ioi V₀, contourIntegrandF k n p ((γ : ℂ) + (v : ℂ) * Complex.I)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ 1 / (p : ℝ) * (2 * (Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) *
          ∫ v in Set.Ioi V₀, v ^ (-((k : ℝ) / 2 + 2)))) := by
        gcongr; linarith [htail_neg_bd, htail_pos_bd]
    _ = 1 / (p : ℝ) * (2 * (Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) *
          (V₀ ^ (-((k : ℝ) / 2 + 1)) / ((k : ℝ) / 2 + 1)))) := by rw [hval]
    _ ≤ 1 / (p : ℝ) * (2 * (Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) *
          (((2 / 5 : ℝ) * (N : ℝ)) ^ (-((k : ℝ) / 2 + 1)) / ((k : ℝ) / 2 + 1)))) := by gcongr
    _ = (2 / (p : ℝ)) * Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) /
          ((k : ℝ) / 2 + 1) * ((2 / 5 : ℝ) * (N : ℝ)) ^ (-((k : ℝ) / 2 + 1)) := by ring

/-- Pointwise bound on `mainChordIntegrand` on the Farey-arc tail `1/(2pN) ≤ |Φ| ≤ 1/(p(N+1))`. -/
theorem norm_mainChordIntegrand_tail_arc_le {k n p N : ℕ} (hk12 : k ≤ 12) (hp1 : 1 ≤ p)
    (hpN : p ≤ N) {Φ : ℝ} (hΦ_lb : 1 / (2 * (p : ℝ) * (N : ℝ)) ≤ |Φ|)
    (hΦ_ub : |Φ| ≤ 1 / ((p : ℝ) * ((N : ℝ) + 1))) :
    ‖mainChordIntegrand k n p (N ^ 2) Φ‖ ≤
      (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) *
        Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) := by
  have hN1 : 1 ≤ N := hp1.trans hpN
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm1 : 1 ≤ N ^ 2 := by nlinarith
  have hm_sqrt : Nat.sqrt (N ^ 2) = N := by rw [sq]; exact Nat.sqrt_eq N
  have hΦ' : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt (N ^ 2) : ℝ) + 1)) := by rwa [hm_sqrt]
  have hpN' : p ≤ Nat.sqrt (N ^ 2) := by rwa [hm_sqrt]
  set z : ℂ := chordZ p (N ^ 2) Φ
  have hz_re : 0 < z.re := by dsimp [z]; rw [chordZ_re]; positivity
  have hz_norm : ‖z‖ ≤ Real.sqrt 2 / (N : ℝ) := by
    have hbd := norm_chordZ_le hp1 hm1 hpN' hΦ'
    have hsq : Real.sqrt (2 / ((N ^ 2 : ℕ) : ℝ)) = Real.sqrt 2 / (N : ℝ) := by
      push_cast; rw [Real.sqrt_div zero_le_two, Real.sqrt_sq hN.le]
    rwa [hsq] at hbd
  have hz_cpow : ‖z ^ ((k : ℂ) / 2)‖ ≤ (Real.sqrt 2 / (N : ℝ)) ^ ((k : ℝ) / 2) := by
    rw [show ((k : ℂ) / 2) = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_of_re_pos_local hz_re ((k : ℝ) / 2)]
    exact Real.rpow_le_rpow (norm_nonneg z) hz_norm (by positivity)
  have hre_inv : ((1 : ℂ) / z).re ≤ 4 * (p : ℝ) := by
    dsimp [z]; rw [one_div, Complex.inv_re, Complex.normSq_apply, chordZ_re, chordZ_im]
    have hpΦ_ge : 1 / (2 * (N : ℝ)) ≤ |(p : ℝ) * Φ| := by
      rw [abs_mul, abs_of_pos hp]
      calc 1 / (2 * (N : ℝ)) = (p : ℝ) * (1 / (2 * (p : ℝ) * (N : ℝ))) := by
            field_simp [hp.ne']
        _ ≤ (p : ℝ) * |Φ| := by gcongr
    have hden_ge : 1 / (4 * (N : ℝ) ^ 2) ≤ ((p : ℝ) * Φ) ^ 2 := by
      rw [show 1 / (4 * (N : ℝ) ^ 2) = (1 / (2 * (N : ℝ))) ^ 2 by ring, ← sq_abs ((p : ℝ) * Φ)]
      exact pow_le_pow_left₀ (by positivity) hpΦ_ge 2
    have hden : 1 / (4 * (N : ℝ) ^ 2) ≤ ((p : ℝ) / (N : ℝ) ^ 2) ^ 2 + ((p : ℝ) * Φ) ^ 2 := by
      linarith [sq_nonneg ((p : ℝ) / (N : ℝ) ^ 2)]
    push_cast
    simp only [← sq, neg_sq]
    calc (p : ℝ) / (N : ℝ) ^ 2 / (((p : ℝ) / (N : ℝ) ^ 2) ^ 2 + ((p : ℝ) * Φ) ^ 2)
        ≤ ((p : ℝ) / (N : ℝ) ^ 2) / (1 / (4 * (N : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * (p : ℝ) := by field_simp [hN.ne']
  have hexp_bd : ‖Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24)) +
        (k : ℂ) * Real.pi / (12 * (p : ℂ) * z))‖ ≤
      Real.exp (2 * Real.pi * (n : ℝ) + (k : ℝ) * Real.pi / 3) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hc1 : (2 * Real.pi / (p : ℂ)) = (((2 * Real.pi / (p : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    have hc2 : ((n : ℂ) - (k : ℂ) / 24) = ((((n : ℝ) - (k : ℝ) / 24 : ℝ)) : ℂ) := by
      push_cast; rfl
    have hc3 : (k : ℂ) * Real.pi / (12 * (p : ℂ) * z) =
        (((k : ℝ) * Real.pi / (12 * (p : ℝ)) : ℝ) : ℂ) * ((1 : ℂ) / z) := by
      push_cast; ring
    have hre1 : (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24))).re =
        2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) / (N : ℝ) ^ 2 := by
      rw [hc1, hc2, Complex.re_ofReal_mul, mul_comm z, Complex.re_ofReal_mul]
      dsimp [z]; rw [chordZ_re]; push_cast; field_simp [hp.ne', hN.ne']
    have hre2 : ((k : ℂ) * Real.pi / (12 * (p : ℂ) * z)).re =
        (k : ℝ) * Real.pi / (12 * (p : ℝ)) * ((1 : ℂ) / z).re := by
      rw [hc3, Complex.re_ofReal_mul]
    rw [Complex.add_re, hre1, hre2]
    have h1 : 2 * Real.pi * ((n : ℝ) - (k : ℝ) / 24) / (N : ℝ) ^ 2 ≤ 2 * Real.pi * (n : ℝ) := by
      rcases n with _ | n
      · simp only [Nat.cast_zero, zero_sub, mul_zero]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 24 by positivity])) (by positivity)
      · have hnk0 : 0 ≤ ((n + 1 : ℕ) : ℝ) - (k : ℝ) / 24 := by
          have : (k : ℝ) ≤ 12 := mod_cast hk12; push_cast; linarith
        calc 2 * Real.pi * (((n + 1 : ℕ) : ℝ) - (k : ℝ) / 24) / (N : ℝ) ^ 2
            ≤ 2 * Real.pi * (((n + 1 : ℕ) : ℝ) - (k : ℝ) / 24) :=
              div_le_self (mul_nonneg (by positivity) hnk0) (mod_cast hm1)
          _ ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
              nlinarith [Real.pi_pos, show (0 : ℝ) ≤ (k : ℝ) / 24 by positivity]
    have h2 : (k : ℝ) * Real.pi / (12 * (p : ℝ)) * ((1 : ℂ) / z).re ≤ (k : ℝ) * Real.pi / 3 :=
      (mul_le_mul_of_nonneg_left hre_inv (by positivity)).trans_eq (by
        field_simp [hp.ne']; ring)
    linarith
  dsimp only [mainChordIntegrand]; rw [norm_mul]
  exact mul_le_mul hz_cpow hexp_bd (norm_nonneg _) (by positivity)

end Papers.arxiv_2304_06316
