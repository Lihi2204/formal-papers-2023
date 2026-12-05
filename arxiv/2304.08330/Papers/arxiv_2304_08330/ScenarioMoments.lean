module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Liu, Andrea Turrini, Moritz Hahn, Bai
   Xue, Lijun Zhang, "Scenario Approach for Parametric Markov Models", arXiv:2304.08330,
   https://arxiv.org/abs/2304.08330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Beta Integrals, Moment-Measure Tail Bounds, and Chernoff Sample Complexity

This module proves the analytic and measure-theoretic core underlying the Campi–Garatti–Prandini
scenario sample-complexity bound (Theorem 1, `thm:PACnumberOfSamples`, `main.tex:485-492`)
strictly under standard Lean axioms:

1. Elementary Beta integrals `∫ v in t..1, (1 - v)^a * (v - t)^b` via integration by parts,
   together with the Beta-tail / binomial-tail identity
   `C(N, d) * ∫ v in ε..1, (1 - v)^(N - d) * d * v^(d - 1) = ∑_{i < d} C(N, i) ε^i (1 - ε)^(N - i)`.
2. The moment-measure tail inequality (`moment_measure_tail_le`): for any family of finite measures
   `μ_0, ..., μ_d` supported on `[0, 1]` satisfying the scenario partition identity
   `∑_{k ≤ d} C(N, k) ∫⁻ (1 - v)^(N - k) dμ_k = 1` for all `N ≥ d`, the measure identity
   `μ_d + ν_q = ν_beta` follows from compact Hausdorff moment determinacy
   (`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`), yielding the exact Campi–Garatti
   binomial tail bound for all `N ≥ d` and `ε ∈ [0, 1]`.
3. The Chernoff bound (`binomial_tail_le_eta_of_sample_bound`) showing that
   `l ≥ (2 / ε) * (log (1 / η) + m)` implies `∑_{i ≤ m} C(l, i) ε^i (1 - ε)^(l - i) ≤ η`.

## Main results

* `Papers.arxiv_2304_08330.integral_one_sub_pow_mul_sub_pow`: shifted integer Beta integral.
* `Papers.arxiv_2304_08330.choose_mul_beta_tail_eq_binomial_tail`: Beta-tail to binomial-tail
  identity.
* `Papers.arxiv_2304_08330.moment_measure_tail_le`: Campi–Garatti moment-measure tail bound.
* `Papers.arxiv_2304_08330.binomial_tail_le_eta_of_sample_bound`: explicit sample-size bound
  for `l ≥ (2 / ε) * (ln (1 / η) + m)`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2304_08330

/-! ### Elementary Shifted Beta Integrals and Beta-Binomial Tail Identity -/

/-- Shifted integer Beta integral on `[t, 1]` (`t ≤ 1`):
`∫ v in t..1, (1 - v)^a * (v - t)^b = (1 - t)^(a + b + 1) * (a! * b! / (a + b + 1)!)`. -/
theorem integral_one_sub_pow_mul_sub_pow (a b : ℕ) {t : ℝ} :
    ∫ v in t..1, (1 - v) ^ a * (v - t) ^ b =
      (1 - t) ^ (a + b + 1) * ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have hcomp : ∫ v in t..1, (1 - v) ^ a = ∫ u in (0 : ℝ)..(1 - t), u ^ a := by
      have h :=
        intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ a) (1 : ℝ) (a := t) (b := 1)
      simpa using h
    rw [hcomp, integral_pow]
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ha, ha1]
    ring
  | succ b ih =>
    let u : ℝ → ℝ := fun v => (v - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun v => ((b + 1 : ℕ) : ℝ) * (v - t) ^ b
    let w : ℝ → ℝ := fun v => -((1 - v) ^ (a + 1) / ((a + 1 : ℕ) : ℝ))
    let w' : ℝ → ℝ := fun v => (1 - v) ^ a
    have hu : ∀ x ∈ Set.uIcc t 1, HasDerivAt u (u' x) x := fun x _ => by
      have h1 : HasDerivAt (fun v : ℝ => v - t) 1 x := (hasDerivAt_id x).sub_const t
      have h2 := (hasDerivAt_pow (b + 1) (x - t)).comp x h1
      have hval : ((b + 1 : ℕ) : ℝ) * (x - t) ^ (b + 1 - 1) * 1 = u' x := by
        simp [u']
      rwa [hval] at h2
    have hw : ∀ x ∈ Set.uIcc t 1, HasDerivAt w (w' x) x := fun x _ => by
      have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) x := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id x).neg).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun v : ℝ => (1 - v) ^ (a + 1))
          (((a + 1 : ℕ) : ℝ) * (1 - x) ^ a * -1) x :=
        (hasDerivAt_pow (a + 1) (1 - x)).comp x h1
      have h3 : HasDerivAt w (-(((a + 1 : ℕ) : ℝ) * (1 - x) ^ a * -1 / ((a + 1 : ℕ) : ℝ))) x :=
        (h2.div_const ((a + 1 : ℕ) : ℝ)).neg
      have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hval : -(((a + 1 : ℕ) : ℝ) * (1 - x) ^ a * -1 / ((a + 1 : ℕ) : ℝ)) = w' x := by
        simp only [w']; field_simp [hne]
      rwa [hval] at h3
    have hu'_int : IntervalIntegrable u' volume t 1 :=
      (Continuous.intervalIntegrable (by fun_prop) t 1)
    have hw'_int : IntervalIntegrable w' volume t 1 :=
      (Continuous.intervalIntegrable (by fun_prop) t 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hw hu'_int hw'_int
    have hbd : u 1 * w 1 - u t * w t = 0 := by
      simp [u, w]
    have hcomm : (∫ v in t..1, (1 - v) ^ a * (v - t) ^ (b + 1)) =
        ∫ v in t..1, u v * w' v := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp [u, w', mul_comm]
    rw [hcomm, hibp, hbd, zero_sub]
    have hrhs : (∫ v in t..1, u' v * w v) =
        -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ v in t..1, (1 - v) ^ (a + 1) * (v - t) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [u', w]
      ring
    rw [hrhs, neg_mul, neg_neg, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx]
    have hne_a1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_fac : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_a : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_b : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac_a, hfac_b]
    field_simp [hne_a1, hne_fac]

/-- Beta-tail to binomial-tail identity: for `1 ≤ d ≤ N` and any `ε : ℝ`,
`C(N, d) * ∫ v in ε..1, (1 - v)^(N - d) * (d * v^(d - 1))` equals
`∑_{i < d} C(N, i) ε^i (1 - ε)^(N - i)`. -/
theorem choose_mul_beta_tail_eq_binomial_tail {d N : ℕ} (hd : 1 ≤ d) (hN : d ≤ N) (ε : ℝ) :
    (N.choose d : ℝ) * (∫ v in ε..1, (1 - v) ^ (N - d) * ((d : ℝ) * v ^ (d - 1))) =
      ∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    simp only [zero_add, Nat.choose_one_right, Nat.sub_self, pow_zero, mul_one,
      Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, one_mul]
    have hN1 : 1 ≤ N := hN
    have hbeta := integral_one_sub_pow_mul_sub_pow (N - 1) 0 (t := ε)
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one] at hbeta
    rw [hbeta]
    have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN1
    rw [hsub]
    have hfac : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
      have hnat : N.factorial = N * (N - 1).factorial := by
        conv_lhs => rw [← hsub, Nat.factorial_succ]
        rw [hsub]
      exact_mod_cast hnat
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfacne : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    field_simp [hNne, hfacne]
  | succ k ih =>
    have hle_prev : k + 1 ≤ N := by omega
    have hN_sub_pos : ((N - (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let u : ℝ → ℝ := fun v => v ^ (k + 1)
    let u' : ℝ → ℝ := fun v => ((k + 1 : ℕ) : ℝ) * v ^ k
    let w : ℝ → ℝ := fun v => -((1 - v) ^ (N - (k + 1)) / ((N - (k + 1) : ℕ) : ℝ))
    let w' : ℝ → ℝ := fun v => (1 - v) ^ (N - (k + 2))
    have hu : ∀ x ∈ Set.uIcc ε 1, HasDerivAt u (u' x) x := fun x _ => by
      simpa [u, u'] using hasDerivAt_pow (k + 1) x
    have hw : ∀ x ∈ Set.uIcc ε 1, HasDerivAt w (w' x) x := fun x _ => by
      have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) x := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id x).neg).const_add (1 : ℝ)
      have hpow : N - (k + 1) - 1 = N - (k + 2) := by omega
      have h2 := (hasDerivAt_pow (N - (k + 1)) (1 - x)).comp x h1
      have h3 := (h2.div_const ((N - (k + 1) : ℕ) : ℝ)).neg
      have hval : -(((N - (k + 1) : ℕ) : ℝ) * (1 - x) ^ (N - (k + 1) - 1) * -1 /
          ((N - (k + 1) : ℕ) : ℝ)) = w' x := by
        simp only [w', hpow]; field_simp [hN_sub_pos]
      rwa [hval] at h3
    have hu'_int : IntervalIntegrable u' volume ε 1 :=
      Continuous.intervalIntegrable (by fun_prop) ε 1
    have hw'_int : IntervalIntegrable w' volume ε 1 :=
      Continuous.intervalIntegrable (by fun_prop) ε 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hw hu'_int hw'_int
    have hrew : (∫ v in ε..1, (1 - v) ^ (N - (k + 2)) * (((k + 2 : ℕ) : ℝ) * v ^ (k + 1))) =
        ((k + 2 : ℕ) : ℝ) * ∫ v in ε..1, u v * w' v := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [u, w']; ring
    have hw1 : w 1 = 0 := by
      have hpos : N - (k + 1) ≠ 0 := by omega
      simp [w, zero_pow hpos]
    have hrhs_int : (∫ v in ε..1, u' v * w v) =
        -(1 / ((N - (k + 1) : ℕ) : ℝ)) *
          ∫ v in ε..1, (1 - v) ^ (N - (k + 1)) * (((k + 1 : ℕ) : ℝ) * v ^ k) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [u', w]; ring
    have hchoose_id : (N.choose (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) =
        (N.choose (k + 1) : ℝ) * ((N - (k + 1) : ℕ) : ℝ) := by
      have hnat : N.choose (k + 2) * (k + 2) = N.choose (k + 1) * (N - (k + 1)) :=
        Nat.choose_succ_right_eq N (k + 1)
      have hcast : ((N.choose (k + 2) * (k + 2) : ℕ) : ℝ) =
          ((N.choose (k + 1) * (N - (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_mul] using hcast
    have hstep :
        (N.choose (k + 2) : ℝ) *
            (∫ v in ε..1, (1 - v) ^ (N - (k + 2)) * (((k + 2 : ℕ) : ℝ) * v ^ (k + 1))) =
          (N.choose (k + 1) : ℝ) * ε ^ (k + 1) * (1 - ε) ^ (N - (k + 1)) +
            (N.choose (k + 1) : ℝ) *
              ∫ v in ε..1, (1 - v) ^ (N - (k + 1)) * (((k + 1 : ℕ) : ℝ) * v ^ k) := by
      rw [hrew, ← mul_assoc, hchoose_id, hibp, hw1, mul_zero, zero_sub, hrhs_int]
      simp only [u, w]
      set I := ∫ v in ε..1, (1 - v) ^ (N - (k + 1)) * (((k + 1 : ℕ) : ℝ) * v ^ k)
      field_simp [hN_sub_pos]
      ring
    have hidx1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hidx2 : k + 1 - 1 = k := by omega
    have hstep' :
        (N.choose (k + 1 + 1) : ℝ) *
            (∫ v in ε..1, (1 - v) ^ (N - (k + 1 + 1)) *
              (((k + 1 + 1 : ℕ) : ℝ) * v ^ (k + 1 + 1 - 1))) =
          (N.choose (k + 1) : ℝ) * ε ^ (k + 1) * (1 - ε) ^ (N - (k + 1)) +
            (N.choose (k + 1) : ℝ) *
              ∫ v in ε..1, (1 - v) ^ (N - (k + 1)) * (((k + 1 : ℕ) : ℝ) * v ^ (k + 1 - 1)) := by
      simpa only [hidx1, hidx2] using hstep
    rw [hstep', ih (by omega) hle_prev, add_comm, ← Finset.sum_range_succ]

/-! ### Moment-Measure Tail Inequality (Campi–Garatti Core) -/

/-- Set lintegral of `(1 - v)^a * (v - t)^b` over `Set.Ioc t 1` (`t ≤ 1`). -/
private theorem setLIntegral_one_sub_pow_mul_sub_pow (a b : ℕ) {t : ℝ} (ht : t ≤ 1) :
    ∫⁻ v in Set.Ioc t 1, ENNReal.ofReal ((1 - v) ^ a * (v - t) ^ b) =
      ENNReal.ofReal ((1 - t) ^ (a + b + 1) *
        ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ))) := by
  have hcont : Continuous (fun v : ℝ => (1 - v) ^ a * (v - t) ^ b) := by fun_prop
  have hnonneg : ∀ v ∈ Set.Ioc t 1, 0 ≤ (1 - v) ^ a * (v - t) ^ b := fun v hv =>
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hv.2) _) (pow_nonneg (sub_nonneg.mpr (le_of_lt hv.1)) _)
  have hint : IntegrableOn (fun v : ℝ => (1 - v) ^ a * (v - t) ^ b) (Set.Ioc t 1) volume :=
    hcont.integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)]
  rw [← intervalIntegral.integral_of_le ht]
  rw [integral_one_sub_pow_mul_sub_pow a b]

/-- Set lintegral of `(1 - v)^a * (v - t)^b` over `Set.Icc t 1` (`t ≤ 1`). -/
private theorem setLIntegral_Icc_one_sub_pow_mul_sub_pow (a b : ℕ) {t : ℝ} (ht : t ≤ 1) :
    ∫⁻ v in Set.Icc t 1, ENNReal.ofReal ((1 - v) ^ a * (v - t) ^ b) =
      ENNReal.ofReal ((1 - t) ^ (a + b + 1) *
        ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ))) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact setLIntegral_one_sub_pow_mul_sub_pow a b ht

/-- Moment-measure tail inequality (Campi–Garatti): if finite measures `μ_0, ..., μ_d` on `ℝ`
(`1 ≤ d`) are supported on `[0, 1]` and satisfy
`∑_{k ≤ d} C(N, k) ∫⁻_{v ∈ [0, 1]} (1 - v)^(N - k) dμ_k = 1` for every `N ≥ d`, then for every
`N ≥ d` and `ε ∈ [0, 1]`,
`∑_{k ≤ d} C(N, k) ∫⁻_{v ∈ (ε, 1]} (1 - v)^(N - k) dμ_k ≤ ∑_{i < d} C(N, i) ε^i (1 - ε)^(N - i)`.
-/
theorem moment_measure_tail_le {d : ℕ} (hd : 1 ≤ d)
    (μ : Fin (d + 1) → Measure ℝ) [∀ k, IsFiniteMeasure (μ k)]
    (hsupp : ∀ k, μ k (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ N : ℕ, d ≤ N →
      ∑ k : Fin (d + 1), (N.choose k.1 : ℝ≥0∞) *
        ∫⁻ v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ (N - k.1)) ∂(μ k) = 1)
    {N : ℕ} (hN : d ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∑ k : Fin (d + 1), (N.choose k.1 : ℝ≥0∞) *
        ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - k.1)) ∂(μ k) ≤
      ENNReal.ofReal
        (∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)) := by
  -- Step 1: Define the reference Beta(d, 1) measure and the convolution measure `νq` on `[0, 1]`.
  let vol01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let cCoeff (k : Fin d) : ℝ :=
    (d.factorial : ℝ) / (((k.1.factorial * (d - k.1 - 1).factorial : ℕ) : ℝ))
  have hcCoeff_nonneg : ∀ k : Fin d, 0 ≤ cCoeff k := fun k => by
    unfold cCoeff; positivity
  let qTerm (k : Fin d) (v : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (cCoeff k) *
      ∫⁻ t in Set.Icc (0 : ℝ) v, ENNReal.ofReal ((v - t) ^ (d - k.1 - 1)) ∂(μ k.castSucc)
  let q (v : ℝ) : ℝ≥0∞ := ∑ k : Fin d, qTerm k v
  let betaDens (v : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) * v ^ (d - 1))
  let νq : Measure ℝ := vol01.withDensity q
  let νbeta : Measure ℝ := vol01.withDensity betaDens
  -- Measurability of `q` and `betaDens`.
  have hmeas_qTerm : ∀ k : Fin d, Measurable (qTerm k) := fun k => by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have hf : Measurable (fun p : ℝ × ℝ =>
        Set.indicator {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}
          (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ (d - k.1 - 1))) p) :=
      (ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).pow_const _)).indicator
        hset
    have hlint := hf.lintegral_prod_right' (ν := μ k.castSucc)
    have heq : (fun v : ℝ =>
        ∫⁻ t in Set.Icc (0 : ℝ) v, ENNReal.ofReal ((v - t) ^ (d - k.1 - 1)) ∂(μ k.castSucc)) =
        fun v => ∫⁻ t, Set.indicator {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}
          (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ (d - k.1 - 1))) (v, t)
          ∂(μ k.castSucc) := by
      ext v
      rw [← lintegral_indicator measurableSet_Icc]
      rfl
    exact (measurable_const.mul (heq ▸ hlint))
  have hmeas_q : Measurable q := Finset.measurable_sum _ fun k _ => hmeas_qTerm k
  have hmeas_beta : Measurable betaDens :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  -- Step 2: Key Tonelli computation of `∫⁻ v in Set.Ioc a 1, (1 - v)^r dνq` for `a ∈ [0, 1]`.
  have hνq_tail : ∀ (r : ℕ) {a : ℝ}, 0 ≤ a → a ≤ 1 →
      ∫⁻ v in Set.Ioc a 1, ENNReal.ofReal ((1 - v) ^ r) ∂νq =
        ∑ k : Fin d,
          ENNReal.ofReal (((d.factorial * r.factorial : ℕ) : ℝ) /
              (((k.1.factorial * (d + r - k.1).factorial : ℕ) : ℝ))) *
            (∫⁻ t in Set.Ioc a 1, ENNReal.ofReal ((1 - t) ^ (d + r - k.1)) ∂(μ k.castSucc)) +
        ∑ k : Fin d,
          ENNReal.ofReal (cCoeff k) *
            ∫⁻ t in Set.Icc (0 : ℝ) a,
              (∫⁻ v in Set.Ioc a 1,
                ENNReal.ofReal ((1 - v) ^ r * (v - t) ^ (d - k.1 - 1))) ∂(μ k.castSucc) := by
    intro r a ha0 ha1
    have hsub_Ioc : Set.Ioc a 1 ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ hv => ⟨le_trans ha0 (le_of_lt hv.1), hv.2⟩
    have hmeas_pow : Measurable (fun v : ℝ => ENNReal.ofReal ((1 - v) ^ r)) := by fun_prop
    have h1 : ∫⁻ v in Set.Ioc a 1, ENNReal.ofReal ((1 - v) ^ r) ∂νq =
        ∫⁻ v in Set.Ioc a 1, q v * ENNReal.ofReal ((1 - v) ^ r) := by
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_q hmeas_pow measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub_Ioc]
      rfl
    rw [h1]
    simp_rw [q, Finset.sum_mul]
    rw [lintegral_finsetSum (f := fun k v => qTerm k v * ENNReal.ofReal ((1 - v) ^ r)) _
      fun k _ => (hmeas_qTerm k).mul hmeas_pow]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_inner :
        ∫⁻ v in Set.Ioc a 1, qTerm k v * ENNReal.ofReal ((1 - v) ^ r) =
          ENNReal.ofReal (cCoeff k) *
            ∫⁻ t in Set.Icc (0 : ℝ) 1,
              (∫⁻ v in Set.Ioc (max a t) 1,
                ENNReal.ofReal ((1 - v) ^ r * (v - t) ^ (d - k.1 - 1))) ∂(μ k.castSucc) := by
      simp_rw [qTerm, mul_assoc]
      rw [lintegral_const_mul _ (by
        exact (by
          have := hmeas_qTerm k
          -- use direct measurability of the inner integral
          have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
            (measurableSet_le measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst)
          have hf : Measurable (fun p : ℝ × ℝ =>
              Set.indicator {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}
                (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ (d - k.1 - 1))) p) :=
            (ENNReal.measurable_ofReal.comp
              ((measurable_fst.sub measurable_snd).pow_const _)).indicator
              hset
          have heq : (fun v : ℝ =>
              ∫⁻ t in Set.Icc (0 : ℝ) v, ENNReal.ofReal ((v - t) ^ (d - k.1 - 1)) ∂(μ k.castSucc)) =
              fun v => ∫⁻ t, Set.indicator {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}
                (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ (d - k.1 - 1))) (v, t)
                ∂(μ k.castSucc) := by
            ext v
            rw [← lintegral_indicator measurableSet_Icc]
            rfl
          exact (heq ▸ hf.lintegral_prod_right').mul
            (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const _))))]
      congr 1
      -- Rewrite as double lintegral on `(Set.Ioc a 1) × (Set.Icc 0 1)` and swap via Tonelli.
      let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
      have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
      let F : ℝ → ℝ → ℝ≥0∞ := fun v t =>
        if t ≤ v then ENNReal.ofReal ((1 - v) ^ r * (v - t) ^ (d - k.1 - 1)) else 0
      have hF_meas : Measurable (Function.uncurry F) := by
        have hF_eq : Function.uncurry F = S.indicator
            (fun p : ℝ × ℝ => ENNReal.ofReal ((1 - p.1) ^ r * (p.1 - p.2) ^ (d - k.1 - 1))) := by
          ext ⟨v, t⟩; simp [F, S, Set.indicator]
        rw [hF_eq]
        exact (ENNReal.measurable_ofReal.comp
          (((measurable_const.sub measurable_fst).pow_const _).mul
            ((measurable_fst.sub measurable_snd).pow_const _))).indicator hS
      have hLHS :
          (∫⁻ v in Set.Ioc a 1,
            (∫⁻ t in Set.Icc (0 : ℝ) v, ENNReal.ofReal ((v - t) ^ (d - k.1 - 1)) ∂(μ k.castSucc)) *
              ENNReal.ofReal ((1 - v) ^ r)) =
          ∫⁻ v in Set.Ioc a 1, ∫⁻ t in Set.Icc (0 : ℝ) 1, F v t ∂(μ k.castSucc) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
        have hmeas_t : Measurable (fun t : ℝ => ENNReal.ofReal ((v - t) ^ (d - k.1 - 1))) := by
          fun_prop
        rw [← lintegral_mul_const _ hmeas_t]
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_iff.mpr (hsupp k.castSucc)] with t ht
        have ht0 : 0 ≤ t := ht.1
        by_cases htv : t ≤ v
        · have hvt : 0 ≤ (v - t) ^ (d - k.1 - 1) := pow_nonneg (sub_nonneg.mpr htv) _
          have hmemv : t ∈ Set.Icc (0 : ℝ) v := ⟨ht0, htv⟩
          simp only [Set.indicator_of_mem hmemv, Set.indicator_of_mem ht, F, htv, ↓reduceIte,
            ← ENNReal.ofReal_mul hvt, mul_comm]
        · have hnotv : t ∉ Set.Icc (0 : ℝ) v := fun h => htv h.2
          simp only [Set.indicator_of_notMem hnotv, Set.indicator_of_mem ht, F, htv, ↓reduceIte]
      rw [hLHS, lintegral_lintegral_swap hF_meas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      have hsplit : (∫⁻ v in Set.Ioc a 1, F v t) =
          ∫⁻ v in Set.Ioc (max a t) 1, ENNReal.ofReal ((1 - v) ^ r * (v - t) ^ (d - k.1 - 1)) := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr_ae ?_
        have hne : ∀ᵐ v : ℝ, v ≠ t := by
          rw [ae_iff]; simp
        filter_upwards [hne] with v hvt
        by_cases hva : v ∈ Set.Ioc a 1
        · by_cases htv : t ≤ v
          · have hlt : t < v := lt_of_le_of_ne htv (Ne.symm hvt)
            have hmem : v ∈ Set.Ioc (max a t) 1 := ⟨max_lt hva.1 hlt, hva.2⟩
            simp [Set.indicator_of_mem hva, Set.indicator_of_mem hmem, F, htv]
          · have hnot : v ∉ Set.Ioc (max a t) 1 :=
              fun h => htv (le_of_lt (lt_of_le_of_lt (le_max_right a t) h.1))
            simp [Set.indicator_of_mem hva, Set.indicator_of_notMem hnot, F, htv]
        · have hnot : v ∉ Set.Ioc (max a t) 1 :=
            fun h => hva ⟨lt_of_le_of_lt (le_max_left a t) h.1, h.2⟩
          simp [Set.indicator_of_notMem hva, Set.indicator_of_notMem hnot]
      exact hsplit
    rw [h_inner]
    -- Split `Set.Icc 0 1 = Set.Icc 0 a ∪ Set.Ioc a 1`.
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) a ∪ Set.Ioc a 1 :=
      (Set.Icc_union_Ioc_eq_Icc ha0 ha1).symm
    have hdisj : Disjoint (Set.Icc (0 : ℝ) a) (Set.Ioc a 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2.1
    rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc, lintegral_add_measure, mul_add,
      add_comm]
    congr 1
    · -- On `t ∈ Set.Ioc a 1`, `max a t = t`, so the inner integral evaluates via our Beta lemma!
      have hcongr :
          ∫⁻ t in Set.Ioc a 1,
              (∫⁻ v in Set.Ioc (max a t) 1,
                ENNReal.ofReal ((1 - v) ^ r * (v - t) ^ (d - k.1 - 1))) ∂(μ k.castSucc) =
          ∫⁻ t in Set.Ioc a 1,
              ENNReal.ofReal ((1 - t) ^ (d + r - k.1) *
                ((r.factorial * (d - k.1 - 1).factorial : ℝ) /
                  ((d + r - k.1).factorial : ℝ))) ∂(μ k.castSucc) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [max_eq_right (le_of_lt ht.1), setLIntegral_one_sub_pow_mul_sub_pow r (d - k.1 - 1) ht.2]
        have hidx : r + (d - k.1 - 1) + 1 = d + r - k.1 := by omega
        rw [hidx]
      rw [hcongr]
      have hconst_nn : 0 ≤ (r.factorial * (d - k.1 - 1).factorial : ℝ) /
          ((d + r - k.1).factorial : ℝ) := by positivity
      have hpull :
          ∫⁻ t in Set.Ioc a 1,
              ENNReal.ofReal ((1 - t) ^ (d + r - k.1) *
                ((r.factorial * (d - k.1 - 1).factorial : ℝ) /
                  ((d + r - k.1).factorial : ℝ))) ∂(μ k.castSucc) =
          ENNReal.ofReal ((r.factorial * (d - k.1 - 1).factorial : ℝ) /
              ((d + r - k.1).factorial : ℝ)) *
            ∫⁻ t in Set.Ioc a 1, ENNReal.ofReal ((1 - t) ^ (d + r - k.1)) ∂(μ k.castSucc) := by
        have hmeas_t : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ (d + r - k.1))) := by
          fun_prop
        rw [← lintegral_const_mul _ hmeas_t]
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [← ENNReal.ofReal_mul hconst_nn, mul_comm]
      rw [hpull, ← mul_assoc, ← ENNReal.ofReal_mul (hcCoeff_nonneg k)]
      congr 2
      unfold cCoeff
      have hfac1 : ((d - k.1 - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac3 : ((d + r - k.1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hfac1, hfac2, hfac3]
    · -- On `t ∈ Set.Icc 0 a`, `max a t = a`.
      congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [max_eq_left ht.2]
  -- Step 3: Evaluate the `r`-th `(1 - v)`-moment of `νq` and `νbeta` on `[0, 1]`.
  have hνq_Icc : ∀ r : ℕ,
      ∫⁻ v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ r) ∂νq =
        ∑ k : Fin d,
          ENNReal.ofReal (((d.factorial * r.factorial : ℕ) : ℝ) /
              (((k.1.factorial * (d + r - k.1).factorial : ℕ) : ℝ))) *
            (∫⁻ t in Set.Icc (0 : ℝ) 1,
              ENNReal.ofReal ((1 - t) ^ (d + r - k.1)) ∂(μ k.castSucc)) := by
    intro r
    have hvol0 : νq {0} = 0 := by
      rw [withDensity_apply _ (MeasurableSet.singleton 0)]
      have hres0 : vol01.restrict ({0} : Set ℝ) = 0 := by
        rw [Measure.restrict_eq_zero, Measure.restrict_apply (MeasurableSet.singleton 0)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton 0)
      simp [hres0]
    have hIcc_eq_Ioc : ∫⁻ v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ r) ∂νq =
        ∫⁻ v in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ r) ∂νq := by
      have hunion : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · rintro ⟨hx0, hx1⟩
          rcases eq_or_lt_of_le hx0 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hx1⟩
        · rintro (rfl | ⟨hlt, hx1⟩)
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨le_of_lt hlt, hx1⟩
      have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioc (0 : ℝ) 1) := by
        simp [Set.disjoint_singleton_left]
      rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc, lintegral_add_measure,
        Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure, zero_add]
    rw [hIcc_eq_Ioc, hνq_tail r le_rfl zero_le_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    -- Combine `{0}` (from `Set.Icc 0 0`) and `Set.Ioc 0 1` into `Set.Icc 0 1`!
    have hzero_term :
        ENNReal.ofReal (cCoeff k) *
            ∫⁻ t in Set.Icc (0 : ℝ) 0,
              (∫⁻ v in Set.Ioc (0 : ℝ) 1,
                ENNReal.ofReal ((1 - v) ^ r * (v - t) ^ (d - k.1 - 1))) ∂(μ k.castSucc) =
          ENNReal.ofReal (((d.factorial * r.factorial : ℕ) : ℝ) /
              (((k.1.factorial * (d + r - k.1).factorial : ℕ) : ℝ))) *
            ∫⁻ t in ({0} : Set ℝ), ENNReal.ofReal ((1 - t) ^ (d + r - k.1)) ∂(μ k.castSucc) := by
      rw [Set.Icc_self, Measure.restrict_singleton, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      simp only [smul_eq_mul]
      rw [setLIntegral_one_sub_pow_mul_sub_pow r (d - k.1 - 1) zero_le_one]
      have hidx : r + (d - k.1 - 1) + 1 = d + r - k.1 := by omega
      rw [hidx]
      simp only [sub_zero, one_pow, one_mul, ENNReal.ofReal_one, mul_one]
      rw [mul_left_comm (ENNReal.ofReal (cCoeff k)),
        ← ENNReal.ofReal_mul (hcCoeff_nonneg k), mul_comm (μ k.castSucc {0})]
      congr 2
      unfold cCoeff
      have hfac1 : ((d - k.1 - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac3 : ((d + r - k.1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hfac1, hfac2, hfac3]
    rw [hzero_term, ← mul_add]
    congr 1
    have hunion : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨hx0, hx1⟩
        rcases eq_or_lt_of_le hx0 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hx1⟩
      · rintro (rfl | ⟨hlt, hx1⟩)
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨le_of_lt hlt, hx1⟩
    have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioc (0 : ℝ) 1) := by
      simp [Set.disjoint_singleton_left]
    rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc, lintegral_add_measure, add_comm]
  -- Step 4: Evaluate `∫⁻ v in Set.Icc 0 1, (1 - v)^r dνbeta`.
  have hνbeta_Icc : ∀ r : ℕ,
      ∫⁻ v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ r) ∂νbeta =
        ENNReal.ofReal (1 / (((d + r).choose d : ℕ) : ℝ)) := by
    intro r
    have hmeas_pow : Measurable (fun v : ℝ => ENNReal.ofReal ((1 - v) ^ r)) := by fun_prop
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_beta hmeas_pow measurableSet_Icc]
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
    simp only [Pi.mul_apply]
    have hcongr :
        ∫⁻ v in Set.Icc (0 : ℝ) 1, betaDens v * ENNReal.ofReal ((1 - v) ^ r) =
          ENNReal.ofReal (d : ℝ) *
            ∫⁻ v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ r * (v - 0) ^ (d - 1)) := by
      have hmeas_integrand :
          Measurable (fun v : ℝ => ENNReal.ofReal ((1 - v) ^ r * (v - 0) ^ (d - 1))) := by
        fun_prop
      rw [← lintegral_const_mul _ hmeas_integrand]
      refine setLIntegral_congr_fun measurableSet_Icc fun v hv => ?_
      have hv0 : 0 ≤ (v : ℝ) ^ (d - 1) := pow_nonneg hv.1 _
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      simp only [betaDens, sub_zero]
      rw [← ENNReal.ofReal_mul (mul_nonneg hd0 hv0), ← ENNReal.ofReal_mul hd0]
      congr 1; ring
    rw [hcongr, setLIntegral_Icc_one_sub_pow_mul_sub_pow r (d - 1) zero_le_one]
    have hidx : r + (d - 1) + 1 = d + r := by omega
    rw [hidx]
    simp only [sub_zero, one_pow, one_mul, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    congr 1
    have hchoose : (((d + r).choose d : ℕ) : ℝ) * (d.factorial : ℝ) * (r.factorial : ℝ) =
        ((d + r).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ d + r by omega)
      have hsub : d + r - d = r := by omega
      rw [hsub] at h
      exact_mod_cast h
    have hfac_d : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
      have h : d - 1 + 1 = d := by omega
      have hnat : d.factorial = d * (d - 1).factorial := by
        conv_lhs => rw [← h, Nat.factorial_succ]
        rw [h]
      exact_mod_cast hnat
    have hne1 : ((d + r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (((d + r).choose d : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hne3 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hne2]
    calc
      (d : ℝ) * ((r.factorial * (d - 1).factorial : ℝ) / ((d + r).factorial : ℝ)) *
          (((d + r).choose d : ℕ) : ℝ)
        = ((((d + r).choose d : ℕ) : ℝ) * ((d : ℝ) * ((d - 1).factorial : ℝ)) *
            (r.factorial : ℝ)) / ((d + r).factorial : ℝ) := by ring
      _ = (((d + r).choose d : ℕ) : ℝ) * (d.factorial : ℝ) * (r.factorial : ℝ) /
            ((d + r).factorial : ℝ) := by rw [← hfac_d]
      _ = ((d + r).factorial : ℝ) / ((d + r).factorial : ℝ) := by rw [hchoose]
      _ = 1 := div_self hne1
  -- Step 5: Match `(1 - v)^r` lintegrals of `μ (Fin.last d) + νq` and `νbeta` for all `r : ℕ`.
  have hlint_eq : ∀ r : ℕ,
      ∫⁻ v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ r) ∂(μ (Fin.last d) + νq) =
        ∫⁻ v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ r) ∂νbeta := by
    intro r
    rw [Measure.restrict_add, lintegral_add_measure, hνq_Icc r, hνbeta_Icc r]
    have hchoose_pos : (0 : ℝ) < (((d + r).choose d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hchoose_ne0 : (((d + r).choose d : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hchoose_ne_top : (((d + r).choose d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    -- Multiply both sides by `C(d + r, d)`.
    have hmul :
        (((d + r).choose d : ℕ) : ℝ≥0∞) *
            ((∫⁻ v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - v) ^ r) ∂(μ (Fin.last d))) +
              ∑ k : Fin d,
                ENNReal.ofReal (((d.factorial * r.factorial : ℕ) : ℝ) /
                    (((k.1.factorial * (d + r - k.1).factorial : ℕ) : ℝ))) *
                  ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (d + r - k.1))
                    ∂(μ k.castSucc)) =
          (((d + r).choose d : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (1 / (((d + r).choose d : ℕ) : ℝ)) := by
      have hrhs : (((d + r).choose d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (1 / (((d + r).choose d : ℕ) : ℝ)) = 1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (le_of_lt hchoose_pos)]
        rw [mul_one_div_cancel (ne_of_gt hchoose_pos), ENNReal.ofReal_one]
      rw [hrhs, mul_add, Finset.mul_sum]
      have hsum_id :
          ∑ k : Fin d, (((d + r).choose d : ℕ) : ℝ≥0∞) *
              (ENNReal.ofReal (((d.factorial * r.factorial : ℕ) : ℝ) /
                  (((k.1.factorial * (d + r - k.1).factorial : ℕ) : ℝ))) *
                ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (d + r - k.1))
                  ∂(μ k.castSucc)) =
          ∑ k : Fin d, (((d + r).choose k.1 : ℕ) : ℝ≥0∞) *
              ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (d + r - k.1))
                ∂(μ k.castSucc) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (le_of_lt hchoose_pos)]
        congr 1
        have h1 : (((d + r).choose d : ℕ) : ℝ) * (d.factorial : ℝ) * (r.factorial : ℝ) =
            ((d + r).factorial : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ d + r by omega)
          have hsub : d + r - d = r := by omega
          rw [hsub] at h
          exact_mod_cast h
        have h2 : (((d + r).choose k.1 : ℕ) : ℝ) * (k.1.factorial : ℝ) *
            ((d + r - k.1).factorial : ℝ) = ((d + r).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k.1 ≤ d + r by omega)
        have hne_k : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne_drk : ((d + r - k.1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        rw [mul_div_assoc', div_eq_iff (mul_ne_zero hne_k hne_drk)]
        linarith
      rw [hsum_id]
      have hmom_dr := hmom (d + r) (by omega)
      rw [Fin.sum_univ_castSucc] at hmom_dr
      have hsub_dr : d + r - d = r := by omega
      simp only [Fin.val_last, hsub_dr] at hmom_dr
      rw [add_comm]
      exact hmom_dr
    exact (ENNReal.mul_right_inj hchoose_ne0 hchoose_ne_top).mp hmul
  -- Step 6: Support & finiteness of `μ (Fin.last d) + νq` and `νbeta`, then Hausdorff moment ext.
  have hsupp_νq : νq (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    have : vol01.restrict (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      simp [vol01, Measure.restrict_restrict measurableSet_Icc.compl]
    simp [this]
  have hsupp_lhs : (μ (Fin.last d) + νq) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [hsupp (Fin.last d), hsupp_νq]
  have hsupp_rhs : νbeta (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    have : vol01.restrict (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      simp [vol01, Measure.restrict_restrict measurableSet_Icc.compl]
    simp [this]
  have hfin_rhs : IsFiniteMeasure νbeta := by
    constructor
    have h0 := hνbeta_Icc 0
    simp only [pow_zero, ENNReal.ofReal_one, add_zero, Nat.choose_self, Nat.cast_one,
      div_one] at h0
    have htot : νbeta Set.univ = νbeta (Set.Icc (0 : ℝ) 1) := by
      have := measure_add_measure_compl (μ := νbeta) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      rw [hsupp_rhs, add_zero] at this
      exact this.symm
    rw [htot, ← setLIntegral_one, h0]
    exact ENNReal.one_lt_top
  have hfin_lhs : IsFiniteMeasure (μ (Fin.last d) + νq) := by
    constructor
    have h0 := hlint_eq 0
    simp only [pow_zero, ENNReal.ofReal_one] at h0
    have htot1 : (μ (Fin.last d) + νq) Set.univ = (μ (Fin.last d) + νq) (Set.Icc (0 : ℝ) 1) := by
      have := measure_add_measure_compl (μ := μ (Fin.last d) + νq) (s := Set.Icc (0 : ℝ) 1)
        measurableSet_Icc
      rw [hsupp_lhs, add_zero] at this
      exact this.symm
    have htot2 : νbeta Set.univ = νbeta (Set.Icc (0 : ℝ) 1) := by
      have := measure_add_measure_compl (μ := νbeta) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      rw [hsupp_rhs, add_zero] at this
      exact this.symm
    rw [htot1, ← setLIntegral_one, h0, setLIntegral_one, ← htot2]
    exact measure_lt_top νbeta Set.univ
  have hres_lhs : (μ (Fin.last d) + νq).restrict (Set.Icc (0 : ℝ) 1) = μ (Fin.last d) + νq :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp_lhs)
  have hres_rhs : νbeta.restrict (Set.Icc (0 : ℝ) 1) = νbeta :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp_rhs)
  have hboch_one_sub : ∀ r : ℕ,
      ∫ v, (1 - v) ^ r ∂(μ (Fin.last d) + νq) = ∫ v, (1 - v) ^ r ∂νbeta := by
    intro r
    have hset1 : ∫ v, (1 - v) ^ r ∂(μ (Fin.last d) + νq) =
        ∫ v in Set.Icc (0 : ℝ) 1, (1 - v) ^ r ∂(μ (Fin.last d) + νq) := by
      rw [hres_lhs]
    have hset2 : ∫ v, (1 - v) ^ r ∂νbeta = ∫ v in Set.Icc (0 : ℝ) 1, (1 - v) ^ r ∂νbeta := by
      rw [hres_rhs]
    rw [hset1, hset2]
    have hcont : Continuous (fun v : ℝ => (1 - v) ^ r) := by fun_prop
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem (μ := μ (Fin.last d) + νq)
        (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        (fun v hv => pow_nonneg (sub_nonneg.mpr hv.2) r))
      hcont.aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem (μ := νbeta)
        (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        (fun v hv => pow_nonneg (sub_nonneg.mpr hv.2) r))
      hcont.aestronglyMeasurable
    rw [h1, h2, hlint_eq r]
  have hboch_pow : ∀ n : ℕ,
      ∫ v, v ^ n ∂(μ (Fin.last d) + νq) = ∫ v, v ^ n ∂νbeta := by
    intro n
    have hexp : ∀ v : ℝ, v ^ n =
        ∑ r ∈ Finset.range (n + 1), ((n.choose r : ℝ) * (-1 : ℝ) ^ r) * (1 - v) ^ r := fun v => by
      have h := add_pow (-(1 - v)) (1 : ℝ) n
      have hv : -(1 - v) + 1 = v := by ring
      rw [hv] at h
      rw [h]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    simp_rw [hexp]
    have hint1 : ∀ r ∈ Finset.range (n + 1),
        Integrable (fun v : ℝ => ((n.choose r : ℝ) * (-1 : ℝ) ^ r) * (1 - v) ^ r)
          (μ (Fin.last d) + νq) := fun r _ => by
      have hc : Continuous (fun v : ℝ => ((n.choose r : ℝ) * (-1 : ℝ) ^ r) * (1 - v) ^ r) := by
        fun_prop
      have hion : IntegrableOn (fun v : ℝ => ((n.choose r : ℝ) * (-1 : ℝ) ^ r) * (1 - v) ^ r)
          (Set.Icc (0 : ℝ) 1) (μ (Fin.last d) + νq) := hc.integrableOn_Icc
      exact hres_lhs ▸ hion
    have hint2 : ∀ r ∈ Finset.range (n + 1),
        Integrable (fun v : ℝ => ((n.choose r : ℝ) * (-1 : ℝ) ^ r) * (1 - v) ^ r) νbeta :=
      fun r _ => by
      have hc : Continuous (fun v : ℝ => ((n.choose r : ℝ) * (-1 : ℝ) ^ r) * (1 - v) ^ r) := by
        fun_prop
      have hion : IntegrableOn (fun v : ℝ => ((n.choose r : ℝ) * (-1 : ℝ) ^ r) * (1 - v) ^ r)
          (Set.Icc (0 : ℝ) 1) νbeta := hc.integrableOn_Icc
      exact hres_rhs ▸ hion
    rw [integral_finsetSum _ hint1, integral_finsetSum _ hint2]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, integral_const_mul, hboch_one_sub r]
  have hmeas_eq : μ (Fin.last d) + νq = νbeta :=
    TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
      hsupp_lhs hsupp_rhs hboch_pow
  -- Step 7: Integrate `(1 - v)^(N - d)` over `(ε, 1]` against `μ (Fin.last d) + νq = νbeta`.
  have htail_eq :
      ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂(μ (Fin.last d)) +
        ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂νq =
      ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂νbeta := by
    rw [← lintegral_add_measure, ← Measure.restrict_add, hmeas_eq]
  have hνbeta_tail :
      (N.choose d : ℝ≥0∞) * ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂νbeta =
        ENNReal.ofReal
          (∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)) := by
    have hsub_Ioc : Set.Ioc ε 1 ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ hv => ⟨le_trans hε0 (le_of_lt hv.1), hv.2⟩
    have hmeas_pow : Measurable (fun v : ℝ => ENNReal.ofReal ((1 - v) ^ (N - d))) := by fun_prop
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_beta hmeas_pow measurableSet_Ioc]
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub_Ioc]
    simp only [Pi.mul_apply]
    have hcongr :
        ∫⁻ v in Set.Ioc ε 1, betaDens v * ENNReal.ofReal ((1 - v) ^ (N - d)) =
          ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d) * ((d : ℝ) * v ^ (d - 1))) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      have hv0 : 0 ≤ (v : ℝ) := le_trans hε0 (le_of_lt hv.1)
      have hd0 : 0 ≤ (d : ℝ) * v ^ (d - 1) := mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hv0 _)
      simp only [betaDens, ← ENNReal.ofReal_mul hd0, mul_comm]
    rw [hcongr]
    have hcont : Continuous (fun v : ℝ => (1 - v) ^ (N - d) * ((d : ℝ) * v ^ (d - 1))) := by
      fun_prop
    have hnn : ∀ v ∈ Set.Ioc ε 1, 0 ≤ (1 - v) ^ (N - d) * ((d : ℝ) * v ^ (d - 1)) := fun v hv =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hv.2) _)
        (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (le_trans hε0 (le_of_lt hv.1)) _))
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
    rw [← intervalIntegral.integral_of_le hε1, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [choose_mul_beta_tail_eq_binomial_tail hd hN ε]
  -- Drop the nonnegative `[0, ε]` remainder from `hνq_tail (N - d)` and conclude!
  have hνq_ge :
      ∑ k : Fin d, (N.choose k.1 : ℝ≥0∞) *
          ∫⁻ t in Set.Ioc ε 1, ENNReal.ofReal ((1 - t) ^ (N - k.1)) ∂(μ k.castSucc) ≤
        (N.choose d : ℝ≥0∞) * ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂νq := by
    rw [hνq_tail (N - d) hε0 hε1, mul_add]
    refine le_trans ?_ le_self_add
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    have hidx : d + (N - d) - k.1 = N - k.1 := by omega
    rw [hidx]
    have hcoeff_eq :
        (N.choose d : ℝ≥0∞) *
            ENNReal.ofReal (((d.factorial * (N - d).factorial : ℕ) : ℝ) /
              (((k.1.factorial * (N - k.1).factorial : ℕ) : ℝ))) =
          (N.choose k.1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have h1 : (N.choose d : ℝ) * (d.factorial : ℝ) * ((N - d).factorial : ℝ) =
          (N.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hN
      have h2 : (N.choose k.1 : ℝ) * (k.1.factorial : ℝ) * ((N - k.1).factorial : ℝ) =
          (N.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k.1 ≤ N by omega)
      have hne_k : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_Nk : ((N - k.1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      rw [mul_div_assoc', div_eq_iff (mul_ne_zero hne_k hne_Nk)]
      linarith
    rw [hcoeff_eq]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last]
  calc
    (∑ k : Fin d, (N.choose k.1 : ℝ≥0∞) *
          ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - k.1)) ∂(μ k.castSucc)) +
        (N.choose d : ℝ≥0∞) *
          ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂(μ (Fin.last d))
      ≤ (N.choose d : ℝ≥0∞) * ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂νq +
          (N.choose d : ℝ≥0∞) *
            ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂(μ (Fin.last d)) :=
        add_le_add hνq_ge le_rfl
    _ = (N.choose d : ℝ≥0∞) *
          (∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂(μ (Fin.last d)) +
            ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂νq) := by
        rw [add_comm, mul_add]
    _ = (N.choose d : ℝ≥0∞) *
          ∫⁻ v in Set.Ioc ε 1, ENNReal.ofReal ((1 - v) ^ (N - d)) ∂νbeta := by rw [htail_eq]
    _ = ENNReal.ofReal
          (∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)) := hνbeta_tail

/-! ### Chernoff Sample Complexity Bound -/

/-- Explicit Chernoff tail bound (`main.tex:489`): whenever `ε ∈ (0, 1]`, `0 < η`, and
`l ≥ (2 / ε) * (ln (1 / η) + m)`, the binomial tail satisfies
`∑_{i ≤ m} C(l, i) * ε^i * (1 - ε)^(l - i) ≤ η`. -/
theorem binomial_tail_le_eta_of_sample_bound {m l : ℕ} {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η)
    (hl : (2 / ε) * (Real.log (1 / η) + (m : ℝ)) ≤ (l : ℝ)) :
    ∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * ε ^ i * (1 - ε) ^ (l - i) ≤ η := by
  have h1e : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (l.choose i : ℝ) * ε ^ i * (1 - ε) ^ (l - i) ≤
        (2 : ℝ) ^ m * ((l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i)) := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := by
      exact pow_le_pow_right₀ (by norm_num) him
    have hpow : ε ^ i = (2 : ℝ) ^ i * (ε / 2) ^ i := by
      rw [← mul_pow]; congr 1; ring
    have hnn : 0 ≤ (l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i) := by
      positivity
    calc
      (l.choose i : ℝ) * ε ^ i * (1 - ε) ^ (l - i)
        = (2 : ℝ) ^ i * ((l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i)) := by
            rw [hpow]; ring
      _ ≤ (2 : ℝ) ^ m * ((l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i)) :=
            mul_le_mul_of_nonneg_right h2 hnn
  have hsum1 :
      ∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * ε ^ i * (1 - ε) ^ (l - i) ≤
        (2 : ℝ) ^ m *
          ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i) := by
    calc
      ∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * ε ^ i * (1 - ε) ^ (l - i)
        ≤ ∑ i ∈ Finset.range (m + 1),
            (2 : ℝ) ^ m * ((l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i)) :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ m *
            ∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ m *
            ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : Finset.range (min (m + 1) (l + 1)) ⊆ Finset.range (l + 1) :=
            Finset.range_mono (min_le_right _ _)
          have hcut :
              ∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i) =
                ∑ i ∈ Finset.range (min (m + 1) (l + 1)),
                  (l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i) := by
            symm
            refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun i hi hnot => ?_
            have hil : l < i := by
              simp only [Finset.mem_range] at hi hnot
              omega
            rw [Nat.choose_eq_zero_of_lt hil]
            simp
          rw [hcut]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
  have hbinom :
      ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (l - i) =
        (1 - ε / 2) ^ l := by
    have h := add_pow (ε / 2) (1 - ε) l
    have hadd : ε / 2 + (1 - ε) = 1 - ε / 2 := by ring
    rw [hadd] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hexp1 : (1 - ε / 2) ^ l ≤ Real.exp (-(l : ℝ) * (ε / 2)) := by
    have hbase : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
      linarith [Real.add_one_le_exp (-(ε / 2))]
    have hnn : 0 ≤ 1 - ε / 2 := by linarith
    calc
      (1 - ε / 2) ^ l ≤ (Real.exp (-(ε / 2))) ^ l := pow_le_pow_left₀ hnn hbase l
      _ = Real.exp ((l : ℝ) * (-(ε / 2))) := (Real.exp_nat_mul _ l).symm
      _ = Real.exp (-(l : ℝ) * (ε / 2)) := by ring_nf
  have hlog_bound : Real.log (1 / η) + (m : ℝ) ≤ (l : ℝ) * (ε / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ ε / 2 by positivity)
    have hcancel : (ε / 2) * (2 / ε) = 1 := by field_simp [ne_of_gt hε0]
    linarith [show (ε / 2) * ((2 / ε) * (Real.log (1 / η) + (m : ℝ))) =
        Real.log (1 / η) + (m : ℝ) by rw [← mul_assoc, hcancel, one_mul]]
  have hexp2 : Real.exp (-(l : ℝ) * (ε / 2)) ≤ η * Real.exp (-(m : ℝ)) := by
    have hle : -(l : ℝ) * (ε / 2) ≤ -(Real.log (1 / η) + (m : ℝ)) := by linarith
    calc
      Real.exp (-(l : ℝ) * (ε / 2))
        ≤ Real.exp (-(Real.log (1 / η) + (m : ℝ))) := Real.exp_le_exp.mpr hle
      _ = Real.exp (-Real.log (1 / η)) * Real.exp (-(m : ℝ)) := by
          rw [neg_add, Real.exp_add]
      _ = η * Real.exp (-(m : ℝ)) := by
          rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη0]
  have h2e : (2 : ℝ) ^ m * Real.exp (-(m : ℝ)) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (2 : ℝ) ^ m * Real.exp (-(m : ℝ))
        ≤ (Real.exp 1) ^ m * Real.exp (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 m) (Real.exp_pos _).le
      _ = Real.exp (m : ℝ) * Real.exp (-(m : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_one]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    ∑ i ∈ Finset.range (m + 1), (l.choose i : ℝ) * ε ^ i * (1 - ε) ^ (l - i)
      ≤ (2 : ℝ) ^ m * (1 - ε / 2) ^ l := by rwa [hbinom] at hsum1
    _ ≤ (2 : ℝ) ^ m * Real.exp (-(l : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hexp1 (by positivity)
    _ ≤ (2 : ℝ) ^ m * (η * Real.exp (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp2 (by positivity)
    _ = η * ((2 : ℝ) ^ m * Real.exp (-(m : ℝ))) := by ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left h2e hη0.le
    _ = η := mul_one η

end Papers.arxiv_2304_08330
