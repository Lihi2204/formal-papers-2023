module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Papers.arxiv_2312_16143.ImplicitBiasOps
public import Papers.arxiv_2312_16143.SpectralBias

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Weight Matrix `S_i` Representation and Error-Function Asymptotics (`prop:S`)

This module formalizes the weight matrix representation and `erf` regime asymptotics (`prop:S`)
of Pierfrancesco Beneventano, *"On the Trajectories of SGD Without Replacement"*
(`arXiv:2312.16143v1`):

- `sWeight`, `sWeight_eq_closed` (repaired truncation upper limit `i + 1` via `range (i + 2)`),
  and `biasWeightOp_apply_eigenvector` linking `sWeight` directly to `biasWeightOp`,
- `propSPhi0` and `propSPhi1` (defined via `TauCeti.Real.erf`), `propSPhi0_taylor_bounds`,
  `propSPhi1_taylor_bounds`, and `tendsto_sqrt_mul_propSPhi0_atTop`
  (`propSPhi0 H ~ √(π / H)` algebraically as `H → ∞`).

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function MeasureTheory Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2312_16143

/-! ### Weight matrix `S_i` and error-function asymptotics (`prop:S`) -/

section PropS

/-- Spectral eigenvalue of `biasWeightOp` from `prop:S`:
`(η² / (2 η k)) ∑_{j=i+2}^k C(k, j) (-η μ)^{j - i - 2}`. -/
def sWeight (η : ℝ) (k i : ℕ) (μ : ℝ) : ℝ :=
  (η ^ 2 / (2 * (η * k))) *
    ∑ j ∈ Finset.Icc (i + 2) k, (Nat.choose k j : ℝ) * (-η * μ) ^ (j - i - 2)

/-- Defining formula for `sWeight`. -/
theorem sWeight_def (η : ℝ) (k i : ℕ) (μ : ℝ) :
    sWeight η k i μ =
      (η ^ 2 / (2 * (η * k))) *
        ∑ j ∈ Finset.Icc (i + 2) k, (Nat.choose k j : ℝ) * (-η * μ) ^ (j - i - 2) := rfl

/-- `biasWeightOp` acts on any eigenvector of `H` with eigenvalue `sWeight η k i μ` (`η ≠ 0`). -/
theorem biasWeightOp_apply_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {H : E →L[ℝ] E} (hH : H.toLinearMap.IsSymmetric) {hn : Module.finrank ℝ E = n}
    {η : ℝ} (hη : η ≠ 0) (k i : ℕ) (q : Fin n) :
    biasWeightOp H η k i (hH.eigenvectorBasis hn q) =
      sWeight η k i (hH.eigenvalues hn q) • hH.eigenvectorBasis hn q := by
  rw [biasWeightOp_def, smul_apply, hessWeightSum_apply_eigenvector hH η k i q, smul_smul,
    sWeight_def]
  congr 1
  have hpre : (2 : ℝ)⁻¹ * η / (k : ℝ) = η ^ 2 / (2 * (η * k)) := by
    by_cases hk : (k : ℝ) = 0
    · simp [hk]
    · field_simp [hη, hk]
  rw [hpre]

/-- Repaired truncation identity for `sWeight` (`prop:S`): subtracting terms `0..i+1`
(`Finset.range (i + 2)`), repairing the paper's `i - 1` upper limit. -/
theorem sWeight_eq_closed {k i : ℕ} (hi : i + 2 ≤ k) (η μ : ℝ) :
    (-η * μ) ^ (i + 2) *
        ∑ j ∈ Finset.Icc (i + 2) k, (Nat.choose k j : ℝ) * (-η * μ) ^ (j - i - 2) =
      (1 - η * μ) ^ k - ∑ j ∈ Finset.range (i + 2), (Nat.choose k j : ℝ) * (-η * μ) ^ j := by
  have hbin : (1 - η * μ) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (-η * μ) ^ j := by
    rw [show 1 - η * μ = -η * μ + 1 by ring, add_pow]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have hsplit : Finset.range (k + 1) = Finset.range (i + 2) ∪ Finset.Icc (i + 2) k := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (i + 2)) (Finset.Icc (i + 2) k) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
  rw [hbin, hsplit, Finset.sum_union hdisj, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : i + 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [show (-η * μ) ^ (i + 2) * ((Nat.choose k j : ℝ) * (-η * μ) ^ (j - i - 2)) =
      (Nat.choose k j : ℝ) * ((-η * μ) ^ (i + 2) * (-η * μ) ^ (j - i - 2)) by ring,
    ← pow_add, show i + 2 + (j - i - 2) = j by omega]

private theorem exp_neg_poly_upper2 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hd2 : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt (fun s => (1 - s + s ^ 2 / 2) - Real.exp (-s))
        (Real.exp (-t) - (1 - t)) (interior (Set.Ici 0)) t := fun t _ => by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)
    have h2 := h1.sub (hasDerivAt_neg t).exp
    refine h2.hasDerivWithinAt.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hm2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop) hd2
    fun t _ => by have := Real.add_one_le_exp (-t); linarith
  have h2 := hm2 (Set.mem_Ici.mpr le_rfl) hy hy
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at h2
  linarith

private theorem exp_neg_poly_lower3 {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have hd3 : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt (fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
        ((1 - t + t ^ 2 / 2) - Real.exp (-t)) (interior (Set.Ici 0)) t := fun t _ => by
    have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)
    have h2 := (hasDerivAt_neg t).exp.sub h1
    refine h2.hasDerivWithinAt.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hm3 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop) hd3
    fun t ht => by
      have ht0 : (0 : ℝ) ≤ t := interior_subset ht
      linarith [exp_neg_poly_upper2 ht0]
  have h3 := hm3 (Set.mem_Ici.mpr le_rfl) hy hy
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at h3
  linarith

private theorem exp_neg_poly_upper4 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
  have hd4 : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt (fun s => (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s))
        (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (interior (Set.Ici 0)) t :=
    fun t _ => by
      have h1 := ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)
      have h2 := h1.sub (hasDerivAt_neg t).exp
      refine h2.hasDerivWithinAt.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
  have hm4 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop) hd4
    fun t ht => by
      have ht0 : (0 : ℝ) ≤ t := interior_subset ht
      linarith [exp_neg_poly_lower3 ht0]
  have h4 := hm4 (Set.mem_Ici.mpr le_rfl) hy hy
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at h4
  linarith

/-- Normalized zeroth-order `H`-factor from `prop:S`:
`H⁻¹ (√(π H) erf(√H) + exp(-H) - 1)`. -/
def propSPhi0 (H : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * H) * TauCeti.Real.erf (Real.sqrt H) + Real.exp (-H) - 1) / H

/-- Defining formula for `propSPhi0`. -/
theorem propSPhi0_def (H : ℝ) :
    propSPhi0 H =
      (Real.sqrt (Real.pi * H) * TauCeti.Real.erf (Real.sqrt H) + Real.exp (-H) - 1) / H :=
  rfl

/-- Normalized first-order `H`-factor from `prop:S`:
`(√π / (2 √H)) erf(√H)`. -/
def propSPhi1 (H : ℝ) : ℝ :=
  (Real.sqrt Real.pi / (2 * Real.sqrt H)) * TauCeti.Real.erf (Real.sqrt H)

/-- Defining formula for `propSPhi1`. -/
theorem propSPhi1_def (H : ℝ) :
    propSPhi1 H = (Real.sqrt Real.pi / (2 * Real.sqrt H)) * TauCeti.Real.erf (Real.sqrt H) :=
  rfl

private theorem integral_erf_taylor_bounds {H : ℝ} (hH : 0 < H) :
    Real.sqrt H - H * Real.sqrt H / 3 + H ^ 2 * Real.sqrt H / 10 - H ^ 3 * Real.sqrt H / 42 ≤
        ∫ t in (0 : ℝ)..Real.sqrt H, Real.exp (-t ^ 2) ∧
      ∫ t in (0 : ℝ)..Real.sqrt H, Real.exp (-t ^ 2) ≤
        Real.sqrt H - H * Real.sqrt H / 3 + H ^ 2 * Real.sqrt H / 10 := by
  let s := Real.sqrt H
  have hs0 : 0 ≤ s := Real.sqrt_nonneg H
  have hs2 : s ^ 2 = H := Real.sq_sqrt hH.le
  have hs3 : s ^ 3 = H * s := by rw [pow_succ', hs2, mul_comm]
  have hs5 : s ^ 5 = H ^ 2 * s := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ', show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2,
      mul_comm]
  have hs7 : s ^ 7 = H ^ 3 * s := by
    rw [show (7 : ℕ) = 6 + 1 by rfl, pow_succ', show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hs2,
      mul_comm]
  have hlo : ∫ t in (0 : ℝ)..s, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) ≤
      ∫ t in (0 : ℝ)..s, Real.exp (-t ^ 2) :=
    intervalIntegral.integral_mono_on hs0 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => by
        have h := exp_neg_poly_lower3 (sq_nonneg t)
        rw [← pow_mul, ← pow_mul] at h
        simpa [Nat.reduceMul] using h
  have hhi : ∫ t in (0 : ℝ)..s, Real.exp (-t ^ 2) ≤
      ∫ t in (0 : ℝ)..s, (1 - t ^ 2 + t ^ 4 / 2) :=
    intervalIntegral.integral_mono_on hs0 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => by
        have h := exp_neg_poly_upper2 (sq_nonneg t)
        rw [← pow_mul] at h
        simpa [Nat.reduceMul] using h
  have hI_lo : ∫ t in (0 : ℝ)..s, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) =
      s - H * s / 3 + H ^ 2 * s / 10 - H ^ 3 * s / 42 := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h4 : IntervalIntegrable (fun t : ℝ => t ^ 4 / 2) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h6 : IntervalIntegrable (fun t : ℝ => t ^ 6 / 6) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub (h0.sub h2 |>.add h4) h6,
      intervalIntegral.integral_add (h0.sub h2) h4,
      intervalIntegral.integral_sub h0 h2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      intervalIntegral.integral_div, _root_.integral_pow]
    rw [hs3, hs5, hs7]
    ring
  have hI_hi : ∫ t in (0 : ℝ)..s, (1 - t ^ 2 + t ^ 4 / 2) =
      s - H * s / 3 + H ^ 2 * s / 10 := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h4 : IntervalIntegrable (fun t : ℝ => t ^ 4 / 2) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add (h0.sub h2) h4,
      intervalIntegral.integral_sub h0 h2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      intervalIntegral.integral_div, _root_.integral_pow]
    rw [hs3, hs5]
    ring
  rw [hI_lo] at hlo; rw [hI_hi] at hhi
  exact ⟨hlo, hhi⟩

/-- Small-`H` Taylor sandwich bounds for `propSPhi1` (`prop:S` first-order term). -/
theorem propSPhi1_taylor_bounds {H : ℝ} (hH : 0 < H) :
    1 - H / 3 + H ^ 2 / 10 - H ^ 3 / 42 ≤ propSPhi1 H ∧
      propSPhi1 H ≤ 1 - H / 3 + H ^ 2 / 10 := by
  have hs : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hphi : propSPhi1 H = (∫ t in (0 : ℝ)..Real.sqrt H, Real.exp (-t ^ 2)) / Real.sqrt H := by
    rw [propSPhi1_def, TauCeti.Real.erf_def]
    field_simp [hpi, hs.ne']
  obtain ⟨hlo, hhi⟩ := integral_erf_taylor_bounds hH
  rw [hphi]
  refine ⟨(le_div_iff₀ hs).mpr (by nlinarith), (div_le_iff₀ hs).mpr (by nlinarith)⟩

/-- Small-`H` Taylor sandwich bounds for `propSPhi0` (`prop:S` zeroth-order term). -/
theorem propSPhi0_taylor_bounds {H : ℝ} (hH : 0 < H) :
    1 - H / 6 + H ^ 2 / 30 - H ^ 3 / 21 ≤ propSPhi0 H ∧
      propSPhi0 H ≤ 1 - H / 6 + H ^ 2 / 30 + H ^ 3 / 24 := by
  have hs : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hmul : Real.sqrt (Real.pi * H) * TauCeti.Real.erf (Real.sqrt H) =
      2 * Real.sqrt H * ∫ t in (0 : ℝ)..Real.sqrt H, Real.exp (-t ^ 2) := by
    rw [TauCeti.Real.erf_def, Real.sqrt_mul Real.pi_pos.le]
    field_simp [hpi]
  obtain ⟨hlo, hhi⟩ := integral_erf_taylor_bounds hH
  have hexp_lo := exp_neg_poly_lower3 hH.le
  have hexp_hi := exp_neg_poly_upper4 hH.le
  have hs2 : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH.le
  have hnum_lo : 2 * Real.sqrt H *
        (Real.sqrt H - H * Real.sqrt H / 3 + H ^ 2 * Real.sqrt H / 10 - H ^ 3 * Real.sqrt H / 42) =
      2 * H - 2 * H ^ 2 / 3 + 2 * H ^ 3 / 10 - 2 * H ^ 4 / 42 := by
    calc 2 * Real.sqrt H *
          (Real.sqrt H - H * Real.sqrt H / 3 + H ^ 2 * Real.sqrt H / 10 -
            H ^ 3 * Real.sqrt H / 42)
        = (2 - 2 * H / 3 + 2 * H ^ 2 / 10 - 2 * H ^ 3 / 42) *
            (Real.sqrt H * Real.sqrt H) := by ring
      _ = (2 - 2 * H / 3 + 2 * H ^ 2 / 10 - 2 * H ^ 3 / 42) * H := by rw [hs2]
      _ = 2 * H - 2 * H ^ 2 / 3 + 2 * H ^ 3 / 10 - 2 * H ^ 4 / 42 := by ring
  have hnum_hi : 2 * Real.sqrt H *
        (Real.sqrt H - H * Real.sqrt H / 3 + H ^ 2 * Real.sqrt H / 10) =
      2 * H - 2 * H ^ 2 / 3 + 2 * H ^ 3 / 10 := by
    calc 2 * Real.sqrt H * (Real.sqrt H - H * Real.sqrt H / 3 + H ^ 2 * Real.sqrt H / 10)
        = (2 - 2 * H / 3 + 2 * H ^ 2 / 10) * (Real.sqrt H * Real.sqrt H) := by ring
      _ = (2 - 2 * H / 3 + 2 * H ^ 2 / 10) * H := by rw [hs2]
      _ = 2 * H - 2 * H ^ 2 / 3 + 2 * H ^ 3 / 10 := by ring
  rw [propSPhi0_def, hmul]
  refine ⟨(le_div_iff₀ hH).mpr ?_, (div_le_iff₀ hH).mpr ?_⟩
  · have hm1 : 2 * H - 2 * H ^ 2 / 3 + 2 * H ^ 3 / 10 - 2 * H ^ 4 / 42 ≤
        2 * Real.sqrt H * ∫ t in (0 : ℝ)..Real.sqrt H, Real.exp (-t ^ 2) := by
      rw [← hnum_lo]
      exact mul_le_mul_of_nonneg_left hlo (by positivity)
    linarith [hexp_lo]
  · have hm2 : 2 * Real.sqrt H * ∫ t in (0 : ℝ)..Real.sqrt H, Real.exp (-t ^ 2) ≤
        2 * H - 2 * H ^ 2 / 3 + 2 * H ^ 3 / 10 := by
      rw [← hnum_hi]
      exact mul_le_mul_of_nonneg_left hhi (by positivity)
    linarith [hexp_hi]

/-- Exact asymptotic law (`prop:S`): `√(H / π) * propSPhi0 H → 1` as `H → ∞`, so
`propSPhi0 H ~ √(π / H)` decays algebraically as `H^{-1/2}` (not exponentially as `e^{-H}`). -/
theorem tendsto_sqrt_mul_propSPhi0_atTop :
    Tendsto (fun H => Real.sqrt (H / Real.pi) * propSPhi0 H) atTop (𝓝 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have heq : ∀ᶠ H in atTop,
      TauCeti.Real.erf (Real.sqrt H) + (Real.exp (-H) - 1) / Real.sqrt (Real.pi * H) =
        Real.sqrt (H / Real.pi) * propSPhi0 H := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with H hH
    rw [propSPhi0_def, Real.sqrt_div hH.le, Real.sqrt_mul hpi.le]
    have hsH : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    field_simp [hH.ne', hsH, hspi]
    rw [Real.sq_sqrt hH.le]
    ring
  have h1 : Tendsto (fun H => TauCeti.Real.erf (Real.sqrt H)) atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun H => (Real.exp (-H) - 1) / Real.sqrt (Real.pi * H)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun H : ℝ => Real.exp (-H) - 1) atTop (𝓝 (0 - 1)) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).sub_const 1
    have hden : Tendsto (fun H : ℝ => Real.sqrt (Real.pi * H)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hpi)
    exact hnum.div_atTop hden
  exact Tendsto.congr' heq (by simpa using h1.add h2)

end PropS

end Papers.arxiv_2312_16143
