module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Haine, "On a generalization of Jacobi's
   elegantissima", arXiv:2305.06717, https://arxiv.org/abs/2305.06717, DOI:
   https://doi.org/10.1016/j.physd.2023.133894. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.InfiniteProduct
public import Papers.arxiv_2305_06717.ImaginaryTime
public import Papers.arxiv_2305_06717.LandenIteration

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Lemaître's Generalized Elegantissima and Circulatory Series Formulas

Lean formalization (under standard Lean axioms) of Sections 1, 3, and 4 (and the Section 5 Step 4
unification) of Luc Haine, *"On a generalization of Jacobi's elegantissima"* (`arXiv:2305.06717`).

* **Cayley arctangent-exponential identity**:
  `cexp (((-1 : ℝ) ^ n : ℝ) * (2 i arctan a)) = (1 + (-1)^n i a) / (1 - (-1)^n i a)`.
* **Lemaître's generalized elegantissima (Section 3)**: exact real identity
  for all `t : ℝ`, `0 < R`, `0 < k < 1` equating `θ_osc(t - T / 4)` to the alternating arctangent
  `q'`-series, obtained from Jacobi's infinite product `\label{ojt}` at `k'` in imaginary time
  `z = i (t / √R) + K'` via `\label{pisn}`,
  pinned at `t = 0` via the alternating-series bound `0 < B(0) < 2 π`, extended to `[-T / 4, T / 4]`
  by the intermediate value theorem and continuity, and extended to all `t : ℝ` via the half-period
  reflection law `f(t + 2 K √R) = 2 π - f(t)`.
* **Jacobi's elegantissima (Section 1)**: specialization at `t = 0` for
  `π - α` and complementary swap `k ↔ k'` yielding
  `arcsin k / 4 = ∑' n : ℕ, (-1) ^ n * arctan √(q ^ (2 n + 1))`.
* **Circulatory arctangent series (Section 4)**: exact real identity for all
  `t : ℝ`, `0 < R`, `0 < k < 1` equating `θ_circ(t - T / 2)` to the Greenhill-product arctangent
  `q'`-series via `\label{pisn}`, IVT on
  `[-T / 2, T / 2]`, and the `2 π`-quasi-periodicity `f(t + T) = f(t) + 2 π`.
* **Section 5 Step 4 unification**: independent Landen-iteration derivation of
  `\label{legantissima}` from Section 4 and `tsum_circulatory_sub_eq_tsum_oscillatory_landenDesc`,
  together with concrete non-degenerate witnesses at `R = 1`, `k = 3 / 5`.

## Main declarations

* Cayley identities: `Pendulum.cexp_two_mul_I_mul_arctan`,
  `Pendulum.cexp_neg_two_mul_I_mul_arctan`, `Pendulum.cexp_neg_one_pow_two_mul_I_mul_arctan`.
* Generalized elegantissima and Jacobi's elegantissima:
  `Pendulum.summable_oscillatory_arctan_series`,
  `Pendulum.oscillatoryAscAngle_sub_quarter_period_eq_tsum`,
  `Pendulum.oscillatoryAscAngle_sub_quarter_period_angle_eq_tsum`,
  `Pendulum.pi_sub_two_mul_arcsin_eq_tsum`, `Pendulum.summable_jacobi_elegantissima_series`,
  `Pendulum.two_mul_arcsin_eq_tsum`, `Pendulum.arcsin_div_four_eq_tsum`.
* Circulatory series formula: `Pendulum.circulatoryAscAngle_sub_half_period_eq_tsum`,
  `Pendulum.circulatoryAscAngle_sub_half_period_angle_eq_tsum`.
* Landen unification and witnesses:
  `Pendulum.oscillatoryAscAngle_sub_quarter_period_eq_tsum_via_landen`,
  `Pendulum.benchmark_generalized_elegantissima_three_fifths`.

## Source correspondence

Coverage of `main.tex`:
* Section 1 (`lines 46–58`) and Section 3 (`lines 212–224`):
  `Pendulum.pi_sub_two_mul_arcsin_eq_tsum`, `Pendulum.summable_jacobi_elegantissima_series`,
  `Pendulum.two_mul_arcsin_eq_tsum`, `Pendulum.arcsin_div_four_eq_tsum`.
* Section 3 (`lines 154–211`):
  `Pendulum.cexp_two_mul_I_mul_arctan`, `Pendulum.cexp_neg_one_pow_two_mul_I_mul_arctan`,
  `Pendulum.summable_oscillatory_arctan_series`,
  `Pendulum.oscillatoryAscAngle_sub_quarter_period_eq_tsum`,
  `Pendulum.oscillatoryAscAngle_sub_quarter_period_angle_eq_tsum`.
* Section 4 (`lines 225–265`):
  `Pendulum.circulatoryAscAngle_sub_half_period_eq_tsum`,
  `Pendulum.circulatoryAscAngle_sub_half_period_angle_eq_tsum`.
* Section 5, Step 4 (`lines 448–458`):
  `Pendulum.oscillatoryAscAngle_sub_quarter_period_eq_tsum_via_landen`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06717

namespace Pendulum

open Complex Filter JacobiElliptic Set Topology TauCeti TauCeti.Real
open scoped Real

/-! ### 1. Cayley arctangent-exponential identity and branch/series helpers -/

/-- Cayley exponential identity `exp(2 i arctan a) = (1 + i a) / (1 - i a)` for `a : ℝ`. -/
theorem cexp_two_mul_I_mul_arctan (a : ℝ) :
    Complex.exp (2 * Complex.I * (Real.arctan a : ℂ)) =
      (1 + Complex.I * (a : ℂ)) / (1 - Complex.I * (a : ℂ)) := by
  have hs_pos : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs_ne : ((1 / √(1 + a ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (one_div_ne_zero hs_pos.ne')
  have hm_ne : 1 - Complex.I * (a : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
      Complex.zero_re] at hre
    exact one_ne_zero hre
  have hpos : Complex.exp (Complex.I * (Real.arctan a : ℂ)) =
      ((1 / √(1 + a ^ 2) : ℝ) : ℂ) * (1 + Complex.I * (a : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan]
    push_cast; ring
  have hneg : Complex.exp (-Complex.I * (Real.arctan a : ℂ)) =
      ((1 / √(1 + a ^ 2) : ℝ) : ℂ) * (1 - Complex.I * (a : ℂ)) := by
    rw [show -Complex.I * (Real.arctan a : ℂ) = ((-Real.arctan a : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    push_cast; ring
  have hsplit : 2 * Complex.I * (Real.arctan a : ℂ) =
      Complex.I * (Real.arctan a : ℂ) - (-Complex.I * (Real.arctan a : ℂ)) := by ring
  rw [hsplit, Complex.exp_sub, hpos, hneg]
  field_simp [hs_ne, hm_ne]

/-- Complementary Cayley identity `exp(-2 i arctan a) = (1 - i a) / (1 + i a)` for `a : ℝ`. -/
theorem cexp_neg_two_mul_I_mul_arctan (a : ℝ) :
    Complex.exp (-2 * Complex.I * (Real.arctan a : ℂ)) =
      (1 - Complex.I * (a : ℂ)) / (1 + Complex.I * (a : ℂ)) := by
  have hrew : -2 * Complex.I * (Real.arctan a : ℂ) = -(2 * Complex.I * (Real.arctan a : ℂ)) := by
    ring
  rw [hrew, Complex.exp_neg, cexp_two_mul_I_mul_arctan, inv_div]

/-- Alternating Cayley identity
`exp((-1)^n * 2 i arctan a) = (1 + (-1)^n i a) / (1 - (-1)^n i a)` for `n : ℕ` and `a : ℝ`. -/
theorem cexp_neg_one_pow_two_mul_I_mul_arctan (n : ℕ) (a : ℝ) :
    Complex.exp ((((-1 : ℝ) ^ n : ℝ) : ℂ) * (2 * Complex.I * (Real.arctan a : ℂ))) =
      (1 + (-1 : ℂ) ^ n * Complex.I * (a : ℂ)) /
        (1 - (-1 : ℂ) ^ n * Complex.I * (a : ℂ)) := by
  rcases Nat.even_or_odd n with hn | hn
  · have hr : (-1 : ℝ) ^ n = 1 := hn.neg_one_pow
    have hc : (-1 : ℂ) ^ n = 1 := hn.neg_one_pow
    rw [hr, hc, Complex.ofReal_one, one_mul, one_mul, cexp_two_mul_I_mul_arctan]
  · have hr : (-1 : ℝ) ^ n = -1 := hn.neg_one_pow
    have hc : (-1 : ℂ) ^ n = -1 := hn.neg_one_pow
    rw [hr, hc, Complex.ofReal_neg, Complex.ofReal_one]
    rw [show (-1 : ℂ) * (2 * Complex.I * (Real.arctan a : ℂ)) =
        -2 * Complex.I * (Real.arctan a : ℂ) by ring, cexp_neg_two_mul_I_mul_arctan]
    ring

private lemma summable_arctan_rpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℝ}
    (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℕ ↦ Real.arctan (q ^ (a * (n : ℝ) + b) * c)) := by
  have hqa0 : 0 < q ^ a := Real.rpow_pos_of_pos hq0 a
  have hqa1 : q ^ a < 1 := Real.rpow_lt_one hq0.le hq1 ha
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hqa0.le hqa1).mul_left (q ^ b * |c|)) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  calc |Real.arctan (q ^ (a * (n : ℝ) + b) * c)|
      ≤ |q ^ (a * (n : ℝ) + b) * c| := Real.abs_arctan_le_abs
    _ = (q ^ b * |c|) * (q ^ a) ^ n := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq0 _), Real.rpow_add hq0,
        Real.rpow_mul hq0.le, Real.rpow_natCast]; ring

private lemma continuous_tsum_arctan_rpow_exp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℝ)
    (s : ℕ → ℝ) (hs : ∀ n, |s n| ≤ 4) :
    Continuous (fun t : ℝ ↦
      ∑' n : ℕ, s n * (Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t)) +
        Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t)))) := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  set M : ℝ := |t₀| + 1
  have hcont_on : ContinuousOn (fun t : ℝ ↦
      ∑' n : ℕ, s n * (Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t)) +
        Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t)))) (Icc (-M) M) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ 8 * (q ^ (1 / 2 : ℝ) * Real.exp (|c| * M)) * q ^ n)
      (fun n ↦ ?_) ?_ fun n t ht ↦ ?_
    · fun_prop
    · exact (summable_geometric_of_lt_one hq0.le hq1).mul_left
        (8 * (q ^ (1 / 2 : ℝ) * Real.exp (|c| * M)))
    · have hct : |c * t| ≤ |c| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ht) (abs_nonneg c)
      have h1 : Real.exp (c * t) ≤ Real.exp (|c| * M) :=
        Real.exp_le_exp.2 (abs_le.1 hct).2
      have h2 : Real.exp (-c * t) ≤ Real.exp (|c| * M) :=
        Real.exp_le_exp.2 (by rw [neg_mul]; linarith [(abs_le.1 hct).1])
      have hqpow : q ^ ((n : ℝ) + 1 / 2) = q ^ (1 / 2 : ℝ) * q ^ n := by
        rw [Real.rpow_add hq0, Real.rpow_natCast, mul_comm]
      have ha1 : |Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t))| ≤
          q ^ (1 / 2 : ℝ) * Real.exp (|c| * M) * q ^ n :=
        Real.abs_arctan_le_abs.trans <| by
          rw [abs_of_nonneg (by positivity), hqpow]
          have : q ^ (1 / 2 : ℝ) * q ^ n * Real.exp (c * t) ≤
              q ^ (1 / 2 : ℝ) * q ^ n * Real.exp (|c| * M) := by gcongr
          linarith
      have ha2 : |Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t))| ≤
          q ^ (1 / 2 : ℝ) * Real.exp (|c| * M) * q ^ n :=
        Real.abs_arctan_le_abs.trans <| by
          rw [abs_of_nonneg (by positivity), hqpow]
          have : q ^ (1 / 2 : ℝ) * q ^ n * Real.exp (-c * t) ≤
              q ^ (1 / 2 : ℝ) * q ^ n * Real.exp (|c| * M) := by gcongr
          linarith
      rw [Real.norm_eq_abs, abs_mul]
      calc |s n| * |Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t)) +
              Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t))|
          ≤ 4 * (|Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t))| +
              |Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t))|) :=
            mul_le_mul (hs n) (abs_add_le _ _) (abs_nonneg _) (by norm_num)
        _ ≤ 4 * (q ^ (1 / 2 : ℝ) * Real.exp (|c| * M) * q ^ n +
              q ^ (1 / 2 : ℝ) * Real.exp (|c| * M) * q ^ n) := by gcongr
        _ = 8 * (q ^ (1 / 2 : ℝ) * Real.exp (|c| * M)) * q ^ n := by ring
  exact hcont_on.continuousAt
    (Icc_mem_nhds (by dsimp only [M]; linarith [neg_abs_le t₀])
      (by dsimp only [M]; linarith [le_abs_self t₀]))

private lemma continuous_tsum_arctan_rpow_exp_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℝ) :
    Continuous (fun t : ℝ ↦
      ∑' n : ℕ, 4 * (Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t)) -
        Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t)))) := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  set M : ℝ := |t₀| + 1
  have hcont_on : ContinuousOn (fun t : ℝ ↦
      ∑' n : ℕ, 4 * (Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t)) -
        Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t)))) (Icc (-M) M) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ 8 * (q ^ (1 / 2 : ℝ) * Real.exp (|c| * M)) * q ^ n)
      (fun n ↦ ?_) ?_ fun n t ht ↦ ?_
    · fun_prop
    · exact (summable_geometric_of_lt_one hq0.le hq1).mul_left
        (8 * (q ^ (1 / 2 : ℝ) * Real.exp (|c| * M)))
    · have hct : |c * t| ≤ |c| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ht) (abs_nonneg c)
      have h1 : Real.exp (c * t) ≤ Real.exp (|c| * M) :=
        Real.exp_le_exp.2 (abs_le.1 hct).2
      have h2 : Real.exp (-c * t) ≤ Real.exp (|c| * M) :=
        Real.exp_le_exp.2 (by rw [neg_mul]; linarith [(abs_le.1 hct).1])
      have hqpow : q ^ ((n : ℝ) + 1 / 2) = q ^ (1 / 2 : ℝ) * q ^ n := by
        rw [Real.rpow_add hq0, Real.rpow_natCast, mul_comm]
      have ha1 : |Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t))| ≤
          q ^ (1 / 2 : ℝ) * Real.exp (|c| * M) * q ^ n :=
        Real.abs_arctan_le_abs.trans <| by
          rw [abs_of_nonneg (by positivity), hqpow]
          have : q ^ (1 / 2 : ℝ) * q ^ n * Real.exp (c * t) ≤
              q ^ (1 / 2 : ℝ) * q ^ n * Real.exp (|c| * M) := by gcongr
          linarith
      have ha2 : |Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t))| ≤
          q ^ (1 / 2 : ℝ) * Real.exp (|c| * M) * q ^ n :=
        Real.abs_arctan_le_abs.trans <| by
          rw [abs_of_nonneg (by positivity), hqpow]
          have : q ^ (1 / 2 : ℝ) * q ^ n * Real.exp (-c * t) ≤
              q ^ (1 / 2 : ℝ) * q ^ n * Real.exp (|c| * M) := by gcongr
          linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos four_pos]
      calc 4 * |Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t)) -
              Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t))|
          ≤ 4 * (|Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (c * t))| +
              |Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-c * t))|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) four_pos.le
        _ ≤ 4 * (q ^ (1 / 2 : ℝ) * Real.exp (|c| * M) * q ^ n +
              q ^ (1 / 2 : ℝ) * Real.exp (|c| * M) * q ^ n) := by gcongr
        _ = 8 * (q ^ (1 / 2 : ℝ) * Real.exp (|c| * M)) * q ^ n := by ring
  exact hcont_on.continuousAt
    (Icc_mem_nhds (by dsimp only [M]; linarith [neg_abs_le t₀])
      (by dsimp only [M]; linarith [le_abs_self t₀]))

private lemma continuous_eq_zero_of_zero_of_exists_int_mul {f : ℝ → ℝ} {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hf_cont : Continuous f) (hf0 : f 0 = 0)
    (hf_int : ∀ t ∈ Ioo (-L) L, ∃ m : ℤ, f t = m * c) :
    ∀ t ∈ Icc (-L) L, f t = 0 := by
  have hIoo : ∀ t ∈ Ioo (-L) L, f t = 0 := by
    intro t ht
    by_contra hne
    obtain ⟨m, hm⟩ := hf_int t ht
    have hm_ne : m ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hm)
    have ht0 : (0 : ℝ) ∈ Ioo (-L) L := ⟨by linarith, hL⟩
    have hsub : uIcc 0 t ⊆ Ioo (-L) L := fun s hs ↦ by
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [ht0.1, ht.1], by linarith [ht0.2, ht.2]⟩
    have hm_cases : c / 2 ∈ Icc (f 0) (f t) ∨ -(c / 2) ∈ Icc (f t) (f 0) := by
      rcases Int.lt_or_lt_of_ne hm_ne with hm_neg | hm_pos
      · right
        have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
        rw [hf0, hm, mem_Icc]
        exact ⟨by nlinarith, by linarith⟩
      · left
        have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        rw [hf0, hm, mem_Icc]
        exact ⟨by linarith, by nlinarith⟩
    rcases hm_cases with hmem | hmem
    · obtain ⟨s, hs_u, hs_eq⟩ :=
        intermediate_value_uIcc hf_cont.continuousOn (Set.Icc_subset_uIcc hmem)
      obtain ⟨k, hk⟩ := hf_int s (hsub hs_u)
      have h2k : (2 * k : ℤ) = 1 := by
        have hre : ((2 * k : ℤ) : ℝ) * c = 1 * c := by push_cast; linarith [hk, hs_eq]
        exact_mod_cast mul_right_cancel₀ hc.ne' hre
      omega
    · obtain ⟨s, hs_u, hs_eq⟩ :=
        intermediate_value_uIcc hf_cont.continuousOn
          (Set.uIcc_comm (f 0) (f t) ▸ Set.Icc_subset_uIcc hmem)
      obtain ⟨k, hk⟩ := hf_int s (hsub hs_u)
      have h2k : (2 * k : ℤ) = -1 := by
        have hre : ((2 * k : ℤ) : ℝ) * c = (-1) * c := by push_cast; linarith [hk, hs_eq]
        exact_mod_cast mul_right_cancel₀ hc.ne' hre
      omega
  have hclosed : IsClosed {t : ℝ | f t = 0} := isClosed_eq hf_cont continuous_const
  have hclosure : closure (Ioo (-L) L) = Icc (-L) L := closure_Ioo (by linarith)
  intro t ht
  rw [← hclosure] at ht
  exact hclosed.closure_subset_iff.2 hIoo ht

private lemma eq_zero_of_add_period_neg_or_pos {D : ℝ → ℝ} {p sgn : ℝ} (hp : 0 < p)
    (hsgn : sgn = 1 ∨ sgn = -1) (hstep : ∀ s, D (s + p) = sgn * D s)
    (hIcc : ∀ s ∈ Icc (-(p / 2)) (p / 2), D s = 0) (t : ℝ) : D t = 0 := by
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsub : ∀ s, D (s - p) = 0 ↔ D s = 0 := fun s ↦ by
    have h := hstep (s - p)
    rw [sub_add_cancel] at h
    constructor <;> intro h0
    · rw [h, h0, mul_zero]
    · rw [h0] at h; exact (mul_eq_zero.1 h.symm).resolve_left hsgn_ne
  have hadd : ∀ s, D (s + p) = 0 ↔ D s = 0 := fun s ↦ by
    rw [hstep s]
    exact ⟨fun h ↦ (mul_eq_zero.1 h).resolve_left hsgn_ne, fun h ↦ by rw [h, mul_zero]⟩
  have hint : ∀ (n : ℤ) (s : ℝ), D s = 0 → D (s + n * p) = 0 := fun n ↦ by
    refine Int.induction_on n (fun s hs ↦ by simpa using hs) (fun n ih s hs ↦ ?_)
      (fun n ih s hs ↦ ?_)
    · rw [show s + ((n + 1 : ℤ) : ℝ) * p = (s + (n : ℝ) * p) + p by push_cast; ring]
      exact (hadd _).2 (ih s hs)
    · rw [show s + ((-n - 1 : ℤ) : ℝ) * p = (s + ((-n : ℤ) : ℝ) * p) - p by push_cast; ring]
      exact (hsub _).2 (ih s hs)
  set m : ℤ := ⌊t / p + 1 / 2⌋
  set s : ℝ := t - m * p
  have hm1 : (m : ℝ) ≤ t / p + 1 / 2 := Int.floor_le _
  have hm2 : t / p + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hs_mem : s ∈ Icc (-(p / 2)) (p / 2) := by
    have h1 : -(1 / 2 : ℝ) ≤ t / p - m := by linarith
    have h2 : t / p - m ≤ 1 / 2 := by linarith
    have hs_eq : s = (t / p - m) * p := by dsimp only [s]; field_simp [hp.ne']
    rw [hs_eq]
    exact ⟨by nlinarith, by nlinarith⟩
  rw [show t = s + m * p by dsimp only [s]; ring]
  exact hint m s (hIcc s hs_mem)

private lemma four_pi_dvd_sub_of_cexp_eq {A B : ℝ}
    (h : Complex.exp (Complex.I * ((A / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((B / 2 : ℝ) : ℂ))) :
    ∃ m : ℤ, A - B = m * (4 * Real.pi) := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ?_⟩
  rw [show (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
    (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hm
  have hmul := congr_arg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, one_mul, add_zero, zero_add] at hmul
  linarith

/-! ### 2. Generalized elegantissima (Section 3) and Jacobi's elegantissima (Section 1) -/

/-- Summability of the alternating arctangent `q'`-series in Lemaître's generalized elegantissima
for `0 < k < 1`. -/
theorem summable_oscillatory_arctan_series {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (R t : ℝ) :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * 4 *
      (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
          Real.exp (Real.pi * t / (2 * legendreK (complementaryModulus k) * √R))) +
        Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
          Real.exp (-Real.pi * t / (2 * legendreK (complementaryModulus k) * √R))))) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hq0 : 0 < ellipticNome (complementaryModulus k) := ellipticNome_pos _
  have hq1 : ellipticNome (complementaryModulus k) < 1 :=
    ellipticNome_lt_one (complementaryModulus_pos hk) (complementaryModulus_lt_one hk0.ne')
  have hs1 := summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2)
    (Real.exp (Real.pi * t / (2 * legendreK (complementaryModulus k) * √R)))
  have hs2 := summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2)
    (Real.exp (-Real.pi * t / (2 * legendreK (complementaryModulus k) * √R)))
  refine ((hs1.add hs2).mul_left 4).norm.of_norm_bounded fun n ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (four_pos : (0 : ℝ) < 4), le_refl]

private lemma ellipticNome_compl_rpow_half_inv_eq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.exp (Real.pi * legendreK k / legendreK (complementaryModulus k)) =
      (ellipticNome (complementaryModulus k))⁻¹ := by
  rw [ellipticNome_def, complementaryModulus_complementaryModulus hk0.le hk1.le,
    ← Real.exp_neg]
  congr 1; ring

private lemma oscillatory_tsum_shift {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (t : ℝ) :
    let q' := ellipticNome (complementaryModulus k)
    let K' := legendreK (complementaryModulus k)
    let K := legendreK k
    let u := Real.pi * t / (2 * K' * √R)
    (∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
      (Real.arctan (q' ^ ((n : ℝ) + 1 / 2) *
          Real.exp (Real.pi * (t + 2 * K * √R) / (2 * K' * √R))) +
        Real.arctan (q' ^ ((n : ℝ) + 1 / 2) *
          Real.exp (-Real.pi * (t + 2 * K * √R) / (2 * K' * √R))))) =
      2 * Real.pi - ∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
        (Real.arctan (q' ^ ((n : ℝ) + 1 / 2) * Real.exp u) +
          Real.arctan (q' ^ ((n : ℝ) + 1 / 2) * Real.exp (-u))) := by
  intro q' K' K u
  have hk : k ^ 2 < 1 := by nlinarith
  have hK' : K' ≠ 0 := (legendreK_pos (complementaryModulus_sq_lt_one hk0.ne')).ne'
  have hR_sqrt : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have hq0 : 0 < q' := ellipticNome_pos _
  have hq1 : q' < 1 :=
    ellipticNome_lt_one (complementaryModulus_pos hk) (complementaryModulus_lt_one hk0.ne')
  have hq_inv : Real.exp (Real.pi * K / K') = q'⁻¹ :=
    ellipticNome_compl_rpow_half_inv_eq hk0 hk1
  have hq_pos : Real.exp (-(Real.pi * K / K')) = q' := by
    rw [Real.exp_neg, hq_inv, inv_inv]
  have hu_plus : Real.pi * (t + 2 * K * √R) / (2 * K' * √R) = u + Real.pi * K / K' := by
    dsimp only [u]; field_simp [hK', hR_sqrt]
  have hu_minus : -Real.pi * (t + 2 * K * √R) / (2 * K' * √R) = -u + -(Real.pi * K / K') := by
    dsimp only [u]; field_simp [hK', hR_sqrt]; ring
  let fp : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * 4 * Real.arctan (q' ^ ((n : ℝ) + 1 / 2) * Real.exp u)
  let fm : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * 4 * Real.arctan (q' ^ ((n : ℝ) + 1 / 2) * Real.exp (-u))
  let gp : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * 4 * Real.arctan (q' ^ ((n : ℝ) + 1 / 2) *
      Real.exp (Real.pi * (t + 2 * K * √R) / (2 * K' * √R)))
  let gm : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * 4 * Real.arctan (q' ^ ((n : ℝ) + 1 / 2) *
      Real.exp (-Real.pi * (t + 2 * K * √R) / (2 * K' * √R)))
  have hsum_fp : Summable fp := by
    have h := (summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2) (Real.exp u)).mul_left 4
    refine h.norm.of_norm_bounded fun n ↦ ?_
    simp only [fp, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      le_refl]
  have hsum_fm : Summable fm := by
    have h := (summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2) (Real.exp (-u))).mul_left 4
    refine h.norm.of_norm_bounded fun n ↦ ?_
    simp only [fm, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      le_refl]
  have hsum_gp : Summable gp := by
    have h := (summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2)
      (Real.exp (Real.pi * (t + 2 * K * √R) / (2 * K' * √R)))).mul_left 4
    refine h.norm.of_norm_bounded fun n ↦ ?_
    simp only [gp, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      le_refl]
  have hsum_gm : Summable gm := by
    have h := (summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2)
      (Real.exp (-Real.pi * (t + 2 * K * √R) / (2 * K' * √R)))).mul_left 4
    refine h.norm.of_norm_bounded fun n ↦ ?_
    simp only [gm, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      le_refl]
  have hgp_succ (n : ℕ) : gp (n + 1) = -fp n := by
    dsimp only [gp, fp]
    rw [hu_plus, Real.exp_add, hq_inv]
    have hpow : q' ^ (((n + 1 : ℕ) : ℝ) + 1 / 2) * (Real.exp u * q'⁻¹) =
        q' ^ ((n : ℝ) + 1 / 2) * Real.exp u := by
      rw [show (((n + 1 : ℕ) : ℝ) + 1 / 2) = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.rpow_add hq0 (((n : ℝ) + 1 / 2)) 1, Real.rpow_one]
      field_simp [hq0.ne']
    rw [hpow, pow_succ]; ring
  have hgm_eq (n : ℕ) : gm n = -fm (n + 1) := by
    dsimp only [gm, fm]
    rw [hu_minus, Real.exp_add, hq_pos]
    have hpow : q' ^ ((n : ℝ) + 1 / 2) * (Real.exp (-u) * q') =
        q' ^ (((n + 1 : ℕ) : ℝ) + 1 / 2) * Real.exp (-u) := by
      rw [show (((n + 1 : ℕ) : ℝ) + 1 / 2) = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.rpow_add hq0 (((n : ℝ) + 1 / 2)) 1, Real.rpow_one]
      ring
    rw [hpow, pow_succ]; ring
  have hgp0 : gp 0 = 2 * Real.pi - fm 0 := by
    dsimp only [gp, fm]
    rw [hu_plus, Real.exp_add, hq_inv]
    have hx : 0 < q' ^ ((0 : ℕ) + 1 / 2 : ℝ) * Real.exp (-u) :=
      mul_pos (Real.rpow_pos_of_pos hq0 _) (Real.exp_pos _)
    have hinv : q' ^ (((0 : ℕ) : ℝ) + 1 / 2) * (Real.exp u * q'⁻¹) =
        1 / (q' ^ (((0 : ℕ) : ℝ) + 1 / 2) * Real.exp (-u)) := by
      have hq_sq : q' ^ (1 / 2 : ℝ) * q' ^ (1 / 2 : ℝ) = q' := by
        rw [← Real.rpow_add hq0]; norm_num
      have hq_inv : q' ^ (1 / 2 : ℝ) * q'⁻¹ = (q' ^ (1 / 2 : ℝ))⁻¹ :=
        eq_inv_of_mul_eq_one_left <| by
          rw [mul_assoc, mul_comm q'⁻¹, ← mul_assoc, hq_sq, mul_inv_cancel₀ hq0.ne']
      rw [Nat.cast_zero, zero_add, Real.exp_neg, mul_left_comm, hq_inv]
      exact eq_one_div_of_mul_eq_one_left <| by
        rw [mul_assoc (Real.exp u), ← mul_assoc ((q' ^ (1 / 2 : ℝ))⁻¹),
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hq0 _).ne', one_mul,
          mul_inv_cancel₀ (Real.exp_pos u).ne']
    rw [hinv, pow_zero, one_mul, four_mul_arctan_one_div hx]
  have hSp : (∑' n : ℕ, gp n) = 2 * Real.pi - fm 0 - ∑' n : ℕ, fp n := by
    rw [hsum_gp.tsum_eq_zero_add, hgp0]
    simp only [hgp_succ, tsum_neg]
    ring
  have hSm : (∑' n : ℕ, gm n) = fm 0 - ∑' n : ℕ, fm n := by
    have hfm := hsum_fm.tsum_eq_zero_add
    have htail : (∑' n : ℕ, gm n) = -(∑' n : ℕ, fm (n + 1)) := by
      simp only [hgm_eq, tsum_neg]
    rw [hfm, htail]; ring
  have hL : (∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
      (Real.arctan (q' ^ ((n : ℝ) + 1 / 2) *
          Real.exp (Real.pi * (t + 2 * K * √R) / (2 * K' * √R))) +
        Real.arctan (q' ^ ((n : ℝ) + 1 / 2) *
          Real.exp (-Real.pi * (t + 2 * K * √R) / (2 * K' * √R))))) =
      (∑' n : ℕ, gp n) + ∑' n : ℕ, gm n := by
    rw [← hsum_gp.tsum_add hsum_gm]
    exact tsum_congr fun n ↦ by dsimp only [gp, gm]; ring
  have hR' : (∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
      (Real.arctan (q' ^ ((n : ℝ) + 1 / 2) * Real.exp u) +
        Real.arctan (q' ^ ((n : ℝ) + 1 / 2) * Real.exp (-u)))) =
      (∑' n : ℕ, fp n) + ∑' n : ℕ, fm n := by
    rw [← hsum_fp.tsum_add hsum_fm]
    exact tsum_congr fun n ↦ by dsimp only [fp, fm]; ring
  rw [hL, hR', hSp, hSm]; ring

/-- **Lemaître's generalized elegantissima**: for all `0 < R`, `0 < k < 1`, and `t : ℝ`,
the oscillatory ascending-vertical angle `θ(t - T / 4)` equals the alternating arctangent
`q'`-series `∑' n : ℕ, (-1)^n * 4 * (arctan(q'^(n+1/2) e^u) + arctan(q'^(n+1/2) e^{-u}))`
with `u = π t / (2 K'(k) √R)`. -/
theorem oscillatoryAscAngle_sub_quarter_period_eq_tsum {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) (t : ℝ) :
    oscillatoryAscAngle R k (t - oscillatoryPeriod R k / 4) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
        (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * t / (2 * legendreK (complementaryModulus k) * √R))) +
          Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * t / (2 * legendreK (complementaryModulus k) * √R)))) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hk_abs : |k| ≤ 1 := by rw [abs_of_pos hk0]; exact hk1.le
  let k' := complementaryModulus k
  have hk'0 : 0 < k' := complementaryModulus_pos hk
  have hk'1 : k' < 1 := complementaryModulus_lt_one hk0.ne'
  have hk'_sq : k' ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  have hk'' : complementaryModulus k' = k := complementaryModulus_complementaryModulus hk0.le hk1.le
  have hK' : 0 < legendreK k' := legendreK_pos hk'_sq
  have hK : 0 < legendreK k := legendreK_pos hk
  have hR_pos : 0 < √R := Real.sqrt_pos.2 hR
  have hq'0 : 0 < ellipticNome k' := ellipticNome_pos _
  have hq'1 : ellipticNome k' < 1 := ellipticNome_lt_one hk'0 hk'1
  let A : ℝ → ℝ := fun s ↦ oscillatoryAscAngle R k (s - oscillatoryPeriod R k / 4)
  let B : ℝ → ℝ := fun s ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
    (Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
        Real.exp (Real.pi * s / (2 * legendreK k' * √R))) +
      Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
        Real.exp (-Real.pi * s / (2 * legendreK k' * √R))))
  have hA_int (s : ℝ) (hs : s ∈ Ioo (-(legendreK k * √R)) (legendreK k * √R)) :
      ∃ m : ℤ, (A s - B s) = m * (4 * Real.pi) := by
    have hs_abs : |s| < legendreK k * √R := abs_lt.2 hs
    let z : ℂ := Complex.I * ((s / √R : ℝ) : ℂ) + (legendreK k' : ℂ)
    have hdiv_lt : |s / √R| < legendreK k := by
      rw [abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos]
      exact hs_abs
    have hz : |z.im| < legendreK (complementaryModulus k') := by
      rw [hk'']
      dsimp only [z]
      rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      simpa using hdiv_lt
    have hprod := hasProd_complexJacobiDn_add_I_mul_sn hk'0 hk'1 hz
    have hw_im : |((s / √R : ℝ) : ℂ).im| < legendreK (complementaryModulus k) := by
      rw [Complex.ofReal_im, abs_zero]; exact hK'
    have hw_re : |((s / √R : ℝ) : ℂ).re| < legendreK k := by
      rw [Complex.ofReal_re]; exact hdiv_lt
    have hsn_im := complexJacobiSn_sub_legendreK_eq_imaginary hk0 hk1 hw_im hw_re
    have hdn_im := complexJacobiDn_sub_legendreK_eq_imaginary hk0 hk1 hw_im hw_re
    have hlhs : complexJacobiDn k' z + Complex.I * (k' : ℂ) * complexJacobiSn k' z =
        Complex.exp (Complex.I * ((A s / 2 : ℝ) : ℂ)) := by
      have hdn_val : complexJacobiDn k' z =
          -(k : ℂ) * complexJacobiSn k (((s / √R : ℝ) : ℂ) - (legendreK k : ℂ)) := by
        rw [hsn_im]; have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
        field_simp [hk_ne]; ring
      have hsn_val : (k' : ℂ) * complexJacobiSn k' z =
          complexJacobiDn k (((s / √R : ℝ) : ℂ) - (legendreK k : ℂ)) := by
        simpa [z, k'] using hdn_im.symm
      have harg_real : ((s / √R : ℝ) : ℂ) - (legendreK k : ℂ) =
          (((s - oscillatoryPeriod R k / 4) / √R : ℝ) : ℂ) := by
        rw [oscillatoryPeriod_def]; push_cast; field_simp [hR_pos.ne']
      rw [show complexJacobiDn k' z + Complex.I * (k' : ℂ) * complexJacobiSn k' z =
          complexJacobiDn k' z + Complex.I * ((k' : ℂ) * complexJacobiSn k' z) by ring,
        hdn_val, hsn_val, harg_real, complexJacobiSn_ofReal hk, complexJacobiDn_ofReal hk,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← cos_half_oscillatoryAscAngle hk_abs R (s - oscillatoryPeriod R k / 4),
        ← sin_half_oscillatoryAscAngle R k (s - oscillatoryPeriod R k / 4)]
      change (Real.cos (A s / 2) : ℂ) + Complex.I * (Real.sin (A s / 2) : ℂ) =
        Complex.exp (Complex.I * ((A s / 2 : ℝ) : ℂ))
      rw [mul_comm Complex.I ((A s / 2 : ℝ) : ℂ), Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    have hv_val : Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k' : ℂ))) =
        Complex.I * (Real.exp (-Real.pi * s / (2 * legendreK k' * √R)) : ℂ) := by
      have harg : Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k' : ℂ)) =
          (Real.pi : ℂ) / 2 * Complex.I +
            ((-Real.pi * s / (2 * legendreK k' * √R) : ℝ) : ℂ) := by
        dsimp only [z]
        push_cast
        have hK'_c : (legendreK k' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK'.ne'
        have hI : Complex.I * (Real.pi : ℂ) *
            (Complex.I * ((s : ℂ) / (√R : ℂ)) + (legendreK k' : ℂ)) =
            (Real.pi : ℂ) * Complex.I * (legendreK k' : ℂ) -
              (Real.pi : ℂ) * (s : ℂ) / (√R : ℂ) := by
          calc Complex.I * (Real.pi : ℂ) *
                (Complex.I * ((s : ℂ) / (√R : ℂ)) + (legendreK k' : ℂ))
              = (Real.pi : ℂ) * Complex.I * (legendreK k' : ℂ) +
                  (Complex.I * Complex.I) * (Real.pi : ℂ) * ((s : ℂ) / (√R : ℂ)) := by ring
            _ = _ := by rw [Complex.I_mul_I]; ring
        rw [hI, sub_div, mul_div_mul_right _ _ hK'_c, div_div,
          show (√R : ℂ) * (2 * (legendreK k' : ℂ)) = 2 * (legendreK k' : ℂ) * (√R : ℂ) by ring]
        ring
      rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp]
    have hv_inv : (Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k' : ℂ))))⁻¹ =
        -Complex.I * (Real.exp (Real.pi * s / (2 * legendreK k' * √R)) : ℂ) := by
      rw [hv_val, mul_inv_rev, Complex.inv_I, ← Complex.ofReal_inv, ← Real.exp_neg,
        mul_comm _ (-Complex.I)]
      congr 2; ring
    let bTerm : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * 4 *
      (Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
          Real.exp (Real.pi * s / (2 * legendreK k' * √R))) +
        Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
          Real.exp (-Real.pi * s / (2 * legendreK k' * √R))))
    have hsumB : HasSum bTerm (B s) := (summable_oscillatory_arctan_series hk0 hk1 R s).hasSum
    have hsumB_c : HasSum (fun n : ℕ ↦ Complex.I * ((bTerm n / 2 : ℝ) : ℂ))
        (Complex.I * ((B s / 2 : ℝ) : ℂ)) :=
      (Complex.hasSum_ofReal.2 (hsumB.div_const 2)).mul_left Complex.I
    have hprod_c := hsumB_c.cexp
    have hterm_eq : (fun n : ℕ ↦ Complex.exp (Complex.I * ((bTerm n / 2 : ℝ) : ℂ))) =
        fun m : ℕ ↦
          let qpow : ℂ := ((ellipticNome k' ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ)
          let v : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k' : ℂ)))
          ((1 + (-1 : ℂ) ^ (m + 1) * qpow * v⁻¹) * (1 - (-1 : ℂ) ^ (m + 1) * qpow * v)) /
          ((1 - (-1 : ℂ) ^ (m + 1) * qpow * v⁻¹) * (1 + (-1 : ℂ) ^ (m + 1) * qpow * v)) := by
      ext m
      dsimp only [bTerm]
      set a₁ := ellipticNome k' ^ ((m : ℝ) + 1 / 2) *
        Real.exp (Real.pi * s / (2 * legendreK k' * √R))
      set a₂ := ellipticNome k' ^ ((m : ℝ) + 1 / 2) *
        Real.exp (-Real.pi * s / (2 * legendreK k' * √R))
      have hsplit : Complex.I * ((((-1 : ℝ) ^ m * 4 *
            (Real.arctan a₁ + Real.arctan a₂) / 2 : ℝ) : ℂ)) =
          ((((-1 : ℝ) ^ m : ℝ) : ℂ) * (2 * Complex.I * (Real.arctan a₁ : ℂ))) +
            ((((-1 : ℝ) ^ m : ℝ) : ℂ) * (2 * Complex.I * (Real.arctan a₂ : ℂ))) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, cexp_neg_one_pow_two_mul_I_mul_arctan,
        cexp_neg_one_pow_two_mul_I_mul_arctan, hv_inv, hv_val]
      have ha1_c : (a₁ : ℂ) = ((ellipticNome k' ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (Real.exp (Real.pi * s / (2 * legendreK k' * √R)) : ℂ) := by
        dsimp only [a₁]; push_cast; rfl
      have ha2_c : (a₂ : ℂ) = ((ellipticNome k' ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (Real.exp (-Real.pi * s / (2 * legendreK k' * √R)) : ℂ) := by
        dsimp only [a₂]; push_cast; rfl
      rw [ha1_c, ha2_c, pow_succ, div_mul_div_comm]
      congr 1 <;> ring
    rw [Function.comp_def, hterm_eq] at hprod_c
    rw [hlhs] at hprod
    exact four_pi_dvd_sub_of_cexp_eq (hprod.unique hprod_c)
  have hB0_bounds : 0 < B 0 ∧ B 0 < 2 * Real.pi := by
    let a : ℕ → ℝ := fun n ↦ 8 * Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2))
    have ha_pos (n : ℕ) : 0 < a n :=
      mul_pos (by norm_num) (Real.arctan_pos.2 (Real.rpow_pos_of_pos hq'0 _))
    have ha_strictAnti (n : ℕ) : a (n + 1) < a n := by
      refine mul_lt_mul_of_pos_left (Real.arctan_strictMono ?_) (by norm_num)
      rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.rpow_add hq'0 ((n : ℝ) + 1 / 2) 1, Real.rpow_one]
      exact mul_lt_of_lt_one_right (Real.rpow_pos_of_pos hq'0 _) hq'1
    have ha_sum : Summable a :=
      ((summable_arctan_rpow_mul hq'0 hq'1 one_pos (b := 1 / 2) 1).congr fun n ↦ by
        simp).mul_left 8
    let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * a n
    have hf_sum : Summable f := by
      refine ha_sum.norm.of_norm_bounded fun n ↦ ?_
      simp [f, Real.norm_eq_abs, abs_of_pos (ha_pos n)]
    have heven : Summable (fun n : ℕ ↦ f (2 * n)) :=
      hf_sum.comp_injective (fun _ _ h ↦ by omega)
    have hodd : Summable (fun n : ℕ ↦ f (2 * n + 1)) :=
      hf_sum.comp_injective (fun _ _ h ↦ by omega)
    have he (m : ℕ) : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have ho (m : ℕ) : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hB0_eq : B 0 = ∑' n : ℕ, f n := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [f, a]; simp only [mul_zero, zero_div, Real.exp_zero, mul_one]; ring
    have hpair_pos : Summable (fun n : ℕ ↦ a (2 * n) - a (2 * n + 1)) := by
      refine (heven.add hodd).congr fun n ↦ ?_
      simp [f, he n, ho n, sub_eq_add_neg]
    have hB0_pair : B 0 = ∑' n : ℕ, (a (2 * n) - a (2 * n + 1)) := by
      rw [hB0_eq, ← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
      refine tsum_congr fun n ↦ ?_
      simp [f, he n, ho n, sub_eq_add_neg]
    have hpos : 0 < B 0 := by
      rw [hB0_pair, hpair_pos.tsum_eq_zero_add]
      have h0 : 0 < a 0 - a 1 := sub_pos.2 (ha_strictAnti 0)
      have htail : 0 ≤ ∑' n : ℕ, (a (2 * (n + 1)) - a (2 * (n + 1) + 1)) :=
        tsum_nonneg fun n ↦ sub_nonneg.2 (ha_strictAnti _).le
      linarith
    have hf_tail_sum : Summable (fun n : ℕ ↦ f (n + 1)) :=
      (summable_nat_add_iff 1).2 hf_sum
    have hte : Summable (fun n : ℕ ↦ f (2 * n + 1)) :=
      hf_tail_sum.comp_injective (fun _ _ h ↦ by omega)
    have hto : Summable (fun n : ℕ ↦ f (2 * n + 2)) :=
      hf_tail_sum.comp_injective (fun _ _ h ↦ by omega)
    have htail_pair : Summable (fun n : ℕ ↦ a (2 * n + 2) - a (2 * n + 1)) := by
      refine (hte.add hto).congr fun n ↦ ?_
      simp [f, sub_eq_add_neg, add_comm]
    have hB0_upper : B 0 = a 0 + ∑' n : ℕ, (a (2 * n + 2) - a (2 * n + 1)) := by
      rw [hB0_eq, hf_sum.tsum_eq_zero_add]
      have hf0 : f 0 = a 0 := by simp [f]
      rw [hf0, ← tsum_even_add_odd hte hto, ← hte.tsum_add hto]
      congr 1
      refine tsum_congr fun n ↦ ?_
      simp [f, sub_eq_add_neg, add_comm]
    have hlt_a0 : B 0 < a 0 := by
      rw [hB0_upper, htail_pair.tsum_eq_zero_add]
      have h0 : a 2 - a 1 < 0 := sub_neg.2 (ha_strictAnti 1)
      have htail : ∑' n : ℕ, (a (2 * (n + 1) + 2) - a (2 * (n + 1) + 1)) ≤ 0 :=
        tsum_nonpos fun n ↦ sub_nonpos.2 (ha_strictAnti _).le
      linarith
    have ha0_lt : a 0 < 2 * Real.pi := by
      dsimp only [a]
      rw [Nat.cast_zero, zero_add]
      have hlt1 : ellipticNome k' ^ (1 / 2 : ℝ) < 1 :=
        Real.rpow_lt_one hq'0.le hq'1 (by norm_num)
      have hatan : Real.arctan (ellipticNome k' ^ (1 / 2 : ℝ)) < Real.pi / 4 := by
        rw [← Real.arctan_one]
        exact Real.arctan_strictMono hlt1
      linarith
    exact ⟨hpos, hlt_a0.trans ha0_lt⟩
  have hD0 : A 0 - B 0 = 0 := by
    have hA0 : A 0 = Real.pi - 2 * Real.arcsin k := by
      dsimp only [A]
      rw [zero_sub, oscillatoryAscAngle_def, show -(oscillatoryPeriod R k / 4) =
          -oscillatoryPeriod R k / 4 by ring, oscillatoryMotion_neg_quarter_period hR hk]
      ring
    have hA0_pos : 0 < A 0 := by
      rw [hA0]; linarith [Real.arcsin_lt_pi_div_two.2 hk1]
    have hA0_lt : A 0 < Real.pi := by
      rw [hA0]; linarith [Real.arcsin_pos.2 hk0]
    obtain ⟨m, hm⟩ := hA_int 0 ⟨by linarith [mul_pos hK hR_pos], mul_pos hK hR_pos⟩
    have hm_bound : -(1 / 2 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 / 4 := by
      constructor <;> nlinarith [Real.pi_pos, hB0_bounds.1, hB0_bounds.2, hA0_pos, hA0_lt, hm]
    have hm_int : (-1 : ℤ) < m ∧ m < 1 := by
      constructor
      · exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
      · exact_mod_cast (by linarith : (m : ℝ) < 1)
    have hm0 : m = 0 := by omega
    rw [hm, hm0, Int.cast_zero, zero_mul]
  have hA_cont : Continuous A := by
    have hosc_cont : Continuous (oscillatoryMotion R k) :=
      continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_oscillatoryMotion hk R s).continuousAt
    exact continuous_const.add (hosc_cont.comp (continuous_id.sub continuous_const))
  have hB_cont : Continuous B := by
    simpa [B, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      continuous_tsum_arctan_rpow_exp hq'0 hq'1 (Real.pi / (2 * legendreK k' * √R))
        (fun n ↦ (-1 : ℝ) ^ n * 4) fun n ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (four_pos : (0 : ℝ) < 4)]
  have hIcc : ∀ s ∈ Icc (-(legendreK k * √R)) (legendreK k * √R), A s - B s = 0 :=
    continuous_eq_zero_of_zero_of_exists_int_mul (mul_pos hK hR_pos)
      (mul_pos (by norm_num) Real.pi_pos) (hA_cont.sub hB_cont) hD0 hA_int
  have hA_shift (s : ℝ) : A (s + 2 * legendreK k * √R) = 2 * Real.pi - A s := by
    dsimp only [A]
    have harg : ((s + 2 * legendreK k * √R) - oscillatoryPeriod R k / 4) / √R =
        ((s - oscillatoryPeriod R k / 4) / √R) + 2 * legendreK k := by
      field_simp [hR_pos.ne']; ring
    have hsn : jacobiSn k (((s - oscillatoryPeriod R k / 4) / √R) + 2 * legendreK k) =
        -jacobiSn k ((s - oscillatoryPeriod R k / 4) / √R) := by
      rw [jacobiSn_def, jacobiAm_add_two_mul_legendreK hk, Real.sin_add_pi, ← jacobiSn_def]
    rw [oscillatoryAscAngle_def, oscillatoryAscAngle_def, oscillatoryMotion_def,
      oscillatoryMotion_def, harg, hsn, mul_neg, Real.arcsin_neg]
    ring
  have hB_shift (s : ℝ) : B (s + 2 * legendreK k * √R) = 2 * Real.pi - B s := by
    simpa [B, k', mul_assoc, neg_div] using oscillatory_tsum_shift hR hk0 hk1 s
  have hD_step (s : ℝ) : (A (s + 2 * legendreK k * √R) - B (s + 2 * legendreK k * √R)) =
      (-1) * (A s - B s) := by
    rw [hA_shift s, hB_shift s]; ring
  have hIcc' : ∀ s ∈ Icc (-((2 * legendreK k * √R) / 2)) ((2 * legendreK k * √R) / 2),
      A s - B s = 0 := fun s hs ↦
    hIcc s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfinal := eq_zero_of_add_period_neg_or_pos (D := fun s ↦ A s - B s)
    (p := 2 * legendreK k * √R) (mul_pos (mul_pos two_pos hK) hR_pos) (Or.inr rfl)
    hD_step hIcc' t
  exact sub_eq_zero.1 hfinal

/-- Modulo `2 π` (`Real.Angle`) form of Lemaître's generalized elegantissima (`0 < R`,
`0 < k < 1`). -/
theorem oscillatoryAscAngle_sub_quarter_period_angle_eq_tsum {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) (t : ℝ) :
    (oscillatoryAscAngle R k (t - oscillatoryPeriod R k / 4) : Real.Angle) =
      ((∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
        (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * t / (2 * legendreK (complementaryModulus k) * √R))) +
          Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * t / (2 * legendreK (complementaryModulus k) * √R)))) : ℝ) :
        Real.Angle) :=
  congr_arg ((↑) : ℝ → Real.Angle)
    (oscillatoryAscAngle_sub_quarter_period_eq_tsum hR hk0 hk1 t)

private lemma rpow_half_add_eq_sqrt_pow (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    q ^ ((n : ℝ) + 1 / 2) = √(q ^ (2 * n + 1)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q (2 * n + 1), ← Real.rpow_mul hq]
  congr 1; push_cast; ring

/-- Complementary maximum-oscillation identity
`π - 2 arcsin k = 8 ∑_{n=0}^∞ (-1)^n arctan √(q'^(2n+1))` for `0 < k < 1`. -/
theorem pi_sub_two_mul_arcsin_eq_tsum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.pi - 2 * Real.arcsin k = ∑' n : ℕ,
      (-1 : ℝ) ^ n * 8 * Real.arctan √(ellipticNome (complementaryModulus k) ^ (2 * n + 1)) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hgen := oscillatoryAscAngle_sub_quarter_period_eq_tsum (R := 1) one_pos hk0 hk1 0
  rw [zero_sub, oscillatoryAscAngle_def, show -(oscillatoryPeriod 1 k / 4) =
      -oscillatoryPeriod 1 k / 4 by ring, oscillatoryMotion_neg_quarter_period one_pos hk] at hgen
  have hpi : Real.pi + -2 * Real.arcsin k = Real.pi - 2 * Real.arcsin k := by ring
  rw [hpi] at hgen
  refine hgen.trans (tsum_congr fun n ↦ ?_)
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
  rw [rpow_half_add_eq_sqrt_pow _ (ellipticNome_pos _).le]
  ring

/-- Summability of Jacobi's classical elegantissima series for `0 < k < 1`. -/
theorem summable_jacobi_elegantissima_series {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.arctan √(ellipticNome k ^ (2 * n + 1))) := by
  have hq0 : 0 < ellipticNome k := ellipticNome_pos k
  have hq1 : ellipticNome k < 1 := ellipticNome_lt_one hk0 hk1
  have hsum := summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2) 1
  refine hsum.norm.of_norm_bounded fun n ↦ ?_
  rw [← rpow_half_add_eq_sqrt_pow _ hq0.le]
  simp [Real.norm_eq_abs]

/-- **Jacobi's elegantissima (doubled)**: `2 arcsin k = ∑_{n=0}^∞ (-1)^n * 8 * arctan √(q^(2n+1))`
for `0 < k < 1`. -/
theorem two_mul_arcsin_eq_tsum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    2 * Real.arcsin k =
      ∑' n : ℕ, (-1 : ℝ) ^ n * 8 * Real.arctan √(ellipticNome k ^ (2 * n + 1)) := by
  have hk : k ^ 2 < 1 := by nlinarith
  let k' := complementaryModulus k
  have hk'0 : 0 < k' := complementaryModulus_pos hk
  have hk'1 : k' < 1 := complementaryModulus_lt_one hk0.ne'
  have hk'' : complementaryModulus k' = k := complementaryModulus_complementaryModulus hk0.le hk1.le
  have harc : Real.pi - 2 * Real.arcsin k' = 2 * Real.arcsin k := by
    have hk'eq : k' = √(1 - k ^ 2) := complementaryModulus_def k
    rw [hk'eq, ← Real.arccos_eq_arcsin hk0.le, Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  have h := pi_sub_two_mul_arcsin_eq_tsum hk'0 hk'1
  rwa [harc, hk''] at h

/-- **Jacobi's elegantissima**:
`arcsin k / 4 = ∑' n : ℕ, (-1)^n * arctan √(q^(2n+1))` for `0 < k < 1`. -/
theorem arcsin_div_four_eq_tsum {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Real.arcsin k / 4 =
      ∑' n : ℕ, (-1 : ℝ) ^ n * Real.arctan √(ellipticNome k ^ (2 * n + 1)) := by
  have hsum := summable_jacobi_elegantissima_series hk0 hk1
  have h2 := two_mul_arcsin_eq_tsum hk0 hk1
  have hmul : (∑' n : ℕ, (-1 : ℝ) ^ n * 8 * Real.arctan √(ellipticNome k ^ (2 * n + 1))) =
      8 * ∑' n : ℕ, (-1 : ℝ) ^ n * Real.arctan √(ellipticNome k ^ (2 * n + 1)) := by
    rw [← hsum.tsum_mul_left 8]
    exact tsum_congr fun n ↦ by ring
  rw [hmul] at h2
  linarith

/-! ### 3. Circulatory motion series (Section 4) and Section 5 unification -/

private lemma tsum_arctan_rpow_exp_shift {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {u δ : ℝ}
    (hδ : Real.exp δ = q⁻¹) :
    (∑' n : ℕ, 4 * (Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (u + δ)) -
        Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-(u + δ))))) =
      (∑' n : ℕ, 4 * (Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp u) -
        Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-u)))) + 2 * Real.pi := by
  have hq_pos : Real.exp (-δ) = q := by rw [Real.exp_neg, hδ, inv_inv]
  let fp : ℕ → ℝ := fun n ↦ 4 * Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp u)
  let fm : ℕ → ℝ := fun n ↦ 4 * Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-u))
  let gp : ℕ → ℝ := fun n ↦ 4 * Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (u + δ))
  let gm : ℕ → ℝ := fun n ↦ 4 * Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-(u + δ)))
  have hsum_fp : Summable fp :=
    ((summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2) (Real.exp u)).congr fun n ↦ by
      rw [one_mul]).mul_left 4
  have hsum_fm : Summable fm :=
    ((summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2) (Real.exp (-u))).congr fun n ↦ by
      rw [one_mul]).mul_left 4
  have hsum_gp : Summable gp :=
    ((summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2) (Real.exp (u + δ))).congr fun n ↦ by
      rw [one_mul]).mul_left 4
  have hsum_gm : Summable gm :=
    ((summable_arctan_rpow_mul hq0 hq1 one_pos (b := 1 / 2)
      (Real.exp (-(u + δ)))).congr fun n ↦ by rw [one_mul]).mul_left 4
  have hgp_succ (n : ℕ) : gp (n + 1) = fp n := by
    dsimp only [gp, fp]
    rw [Real.exp_add, hδ]
    have hpow : q ^ (((n + 1 : ℕ) : ℝ) + 1 / 2) * (Real.exp u * q⁻¹) =
        q ^ ((n : ℝ) + 1 / 2) * Real.exp u := by
      rw [show (((n + 1 : ℕ) : ℝ) + 1 / 2) = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.rpow_add hq0 ((n : ℝ) + 1 / 2) 1, Real.rpow_one]
      field_simp [hq0.ne']
    rw [hpow]
  have hgm_eq (n : ℕ) : gm n = fm (n + 1) := by
    dsimp only [gm, fm]
    rw [neg_add, Real.exp_add, hq_pos]
    have hpow : q ^ ((n : ℝ) + 1 / 2) * (Real.exp (-u) * q) =
        q ^ (((n + 1 : ℕ) : ℝ) + 1 / 2) * Real.exp (-u) := by
      rw [show (((n + 1 : ℕ) : ℝ) + 1 / 2) = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.rpow_add hq0 ((n : ℝ) + 1 / 2) 1, Real.rpow_one]
      ring
    rw [hpow]
  have hgp0 : gp 0 = 2 * Real.pi - fm 0 := by
    dsimp only [gp, fm]
    rw [Real.exp_add, hδ]
    have hx : 0 < q ^ (((0 : ℕ) : ℝ) + 1 / 2) * Real.exp (-u) :=
      mul_pos (Real.rpow_pos_of_pos hq0 _) (Real.exp_pos _)
    have hinv : q ^ (((0 : ℕ) : ℝ) + 1 / 2) * (Real.exp u * q⁻¹) =
        1 / (q ^ (((0 : ℕ) : ℝ) + 1 / 2) * Real.exp (-u)) := by
      have hq_sq : q ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) = q := by
        rw [← Real.rpow_add hq0]; norm_num
      have hq_inv : q ^ (1 / 2 : ℝ) * q⁻¹ = (q ^ (1 / 2 : ℝ))⁻¹ :=
        eq_inv_of_mul_eq_one_left <| by
          rw [mul_assoc, mul_comm q⁻¹, ← mul_assoc, hq_sq, mul_inv_cancel₀ hq0.ne']
      rw [Nat.cast_zero, zero_add, Real.exp_neg, mul_left_comm, hq_inv]
      exact eq_one_div_of_mul_eq_one_left <| by
        rw [mul_assoc (Real.exp u), ← mul_assoc ((q ^ (1 / 2 : ℝ))⁻¹),
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hq0 _).ne', one_mul,
          mul_inv_cancel₀ (Real.exp_pos u).ne']
    rw [hinv, four_mul_arctan_one_div hx]
  have hSp : (∑' n : ℕ, gp n) = 2 * Real.pi - fm 0 + ∑' n : ℕ, fp n := by
    rw [hsum_gp.tsum_eq_zero_add, hgp0]
    exact congr_arg ((2 * Real.pi - fm 0) + ·) (tsum_congr hgp_succ)
  have hSm : (∑' n : ℕ, gm n) = (∑' n : ℕ, fm n) - fm 0 := by
    have hfm := hsum_fm.tsum_eq_zero_add
    have htail : (∑' n : ℕ, gm n) = ∑' n : ℕ, fm (n + 1) := tsum_congr hgm_eq
    linarith [hfm, htail]
  calc (∑' n : ℕ, 4 * (Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (u + δ)) -
          Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-(u + δ)))))
      = ∑' n : ℕ, (gp n - gm n) := tsum_congr fun n ↦ by dsimp only [gp, gm]; ring
    _ = (∑' n : ℕ, gp n) - ∑' n : ℕ, gm n := hsum_gp.tsum_sub hsum_gm
    _ = (2 * Real.pi - fm 0 + ∑' n : ℕ, fp n) - ((∑' n : ℕ, fm n) - fm 0) := by rw [hSp, hSm]
    _ = ((∑' n : ℕ, fp n) - ∑' n : ℕ, fm n) + 2 * Real.pi := by ring
    _ = (∑' n : ℕ, (fp n - fm n)) + 2 * Real.pi := by rw [← hsum_fp.tsum_sub hsum_fm]
    _ = (∑' n : ℕ, 4 * (Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp u) -
          Real.arctan (q ^ ((n : ℝ) + 1 / 2) * Real.exp (-u)))) + 2 * Real.pi := by
        congr 1; exact tsum_congr fun n ↦ by dsimp only [fp, fm]; ring

private lemma circulatory_tsum_shift {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    (t : ℝ) :
    (∑' n : ℕ, 4 *
        (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * (t + circulatoryPeriod R k) /
              (2 * k * legendreK (complementaryModulus k) * √R))) -
          Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * (t + circulatoryPeriod R k) /
              (2 * k * legendreK (complementaryModulus k) * √R))))) =
      (∑' n : ℕ, 4 *
        (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * t / (2 * k * legendreK (complementaryModulus k) * √R))) -
          Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * t / (2 * k * legendreK (complementaryModulus k) * √R))))) +
        2 * Real.pi := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK' : legendreK (complementaryModulus k) ≠ 0 :=
    (legendreK_pos (complementaryModulus_sq_lt_one hk0.ne')).ne'
  have hR_sqrt : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have hq0 : 0 < ellipticNome (complementaryModulus k) := ellipticNome_pos _
  have hq1 : ellipticNome (complementaryModulus k) < 1 :=
    ellipticNome_lt_one (complementaryModulus_pos hk) (complementaryModulus_lt_one hk0.ne')
  set u := Real.pi * t / (2 * k * legendreK (complementaryModulus k) * √R)
  set δ := Real.pi * legendreK k / legendreK (complementaryModulus k)
  have hu_plus : Real.pi * (t + circulatoryPeriod R k) /
      (2 * k * legendreK (complementaryModulus k) * √R) = u + δ := by
    simp only [u, δ, circulatoryPeriod_def]; field_simp [hk0.ne', hK', hR_sqrt]
  have hu_minus : -Real.pi * (t + circulatoryPeriod R k) /
      (2 * k * legendreK (complementaryModulus k) * √R) = -(u + δ) := by
    simp only [u, δ, circulatoryPeriod_def]; field_simp [hk0.ne', hK', hR_sqrt]
  have hu_neg : -Real.pi * t / (2 * k * legendreK (complementaryModulus k) * √R) = -u := by
    simp only [u]; ring
  have hshift := tsum_arctan_rpow_exp_shift hq0 hq1 (ellipticNome_compl_rpow_half_inv_eq hk0 hk1)
    (u := u)
  rw [← hu_minus, ← hu_plus, ← hu_neg] at hshift
  dsimp only [u] at hshift
  exact hshift

/-- **Circulatory arctangent series formula**: for all `0 < R`, `0 < k < 1`, and `t : ℝ`,
the circulatory ascending-vertical angle `θ(t - T / 2)` equals
`∑' n : ℕ, 4 * (arctan(q'^(n+1/2) e^u) - arctan(q'^(n+1/2) e^{-u}))`
with `u = π t / (2 k K'(k) √R)`. -/
theorem circulatoryAscAngle_sub_half_period_eq_tsum {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) (t : ℝ) :
    circulatoryAscAngle R k (t - circulatoryPeriod R k / 2) =
      ∑' n : ℕ, 4 *
        (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * t / (2 * k * legendreK (complementaryModulus k) * √R))) -
          Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * t / (2 * k * legendreK (complementaryModulus k) * √R)))) := by
  have hk : k ^ 2 < 1 := by nlinarith
  let k' := complementaryModulus k
  have hk'0 : 0 < k' := complementaryModulus_pos hk
  have hk'1 : k' < 1 := complementaryModulus_lt_one hk0.ne'
  have hk'_sq : k' ^ 2 < 1 := complementaryModulus_sq_lt_one hk0.ne'
  have hk'' : complementaryModulus k' = k := complementaryModulus_complementaryModulus hk0.le hk1.le
  have hK' : 0 < legendreK k' := legendreK_pos hk'_sq
  have hK : 0 < legendreK k := legendreK_pos hk
  have hR_pos : 0 < √R := Real.sqrt_pos.2 hR
  have hq'0 : 0 < ellipticNome k' := ellipticNome_pos _
  have hq'1 : ellipticNome k' < 1 := ellipticNome_lt_one hk'0 hk'1
  let A : ℝ → ℝ := fun s ↦ circulatoryAscAngle R k (s - circulatoryPeriod R k / 2)
  let C : ℝ → ℝ := fun s ↦ ∑' n : ℕ, 4 *
    (Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
        Real.exp (Real.pi * s / (2 * k * legendreK k' * √R))) -
      Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
        Real.exp (-Real.pi * s / (2 * k * legendreK k' * √R))))
  have hA_int (s : ℝ)
      (hs : s ∈ Ioo (-(k * legendreK k * √R)) (k * legendreK k * √R)) :
      ∃ m : ℤ, (A s - C s) = m * (4 * Real.pi) := by
    have hs_abs : |s| < k * legendreK k * √R := abs_lt.2 hs
    let z : ℂ := Complex.I * ((s / (k * √R) : ℝ) : ℂ) + (legendreK k' : ℂ)
    have hdiv_lt : |s / (k * √R)| < legendreK k := by
      rw [abs_div, abs_of_pos (mul_pos hk0 hR_pos), div_lt_iff₀ (mul_pos hk0 hR_pos)]
      nlinarith [hs_abs]
    have hz : |z.im| < legendreK (complementaryModulus k') := by
      rw [hk'']
      dsimp only [z]
      rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      simpa using hdiv_lt
    have hprod := hasProd_complexJacobiDn_sub_cn_div hk'0 hk'1 hz
    have hw_im : |((s / (k * √R) : ℝ) : ℂ).im| < legendreK (complementaryModulus k) := by
      rw [Complex.ofReal_im, abs_zero]; exact hK'
    have hw_re : |((s / (k * √R) : ℝ) : ℂ).re| < legendreK k := by
      rw [Complex.ofReal_re]; exact hdiv_lt
    have hsn_im := complexJacobiSn_sub_legendreK_eq_imaginary hk0 hk1 hw_im hw_re
    have hcn_im := complexJacobiCn_sub_legendreK_eq_imaginary hk0 hk1 hw_im hw_re
    have hlhs : (complexJacobiDn k' z - (k' : ℂ) * complexJacobiCn k' z) /
          (complementaryModulus k' : ℂ) =
        Complex.exp (Complex.I * ((A s / 2 : ℝ) : ℂ)) := by
      have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
      have hk'_ne : (k' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk'0.ne'
      have hdn_val : complexJacobiDn k' z / (k : ℂ) =
          -complexJacobiSn k (((s / (k * √R) : ℝ) : ℂ) - (legendreK k : ℂ)) := by
        rw [hsn_im]; field_simp [hk_ne]; ring
      have hcn_val : -(k' : ℂ) * complexJacobiCn k' z / (k : ℂ) =
          Complex.I * complexJacobiCn k (((s / (k * √R) : ℝ) : ℂ) - (legendreK k : ℂ)) := by
        rw [hcn_im]
        have hI2 : Complex.I * (Complex.I * ((k' : ℂ) / (k : ℂ)) *
              complexJacobiCn k' z) =
            Complex.I ^ 2 * ((k' : ℂ) / (k : ℂ)) * complexJacobiCn k' z := by ring
        rw [hI2, Complex.I_sq]; ring
      have harg_real : ((s / (k * √R) : ℝ) : ℂ) - (legendreK k : ℂ) =
          (((s - circulatoryPeriod R k / 2) / (k * √R) : ℝ) : ℂ) := by
        rw [circulatoryPeriod_def]; push_cast; field_simp [hk0.ne', hR_pos.ne']
      rw [show (complexJacobiDn k' z - (k' : ℂ) * complexJacobiCn k' z) /
            (complementaryModulus k' : ℂ) =
          complexJacobiDn k' z / (k : ℂ) + -(k' : ℂ) * complexJacobiCn k' z / (k : ℂ) by
          rw [hk'']; ring,
        hdn_val, hcn_val, harg_real, complexJacobiSn_ofReal hk, complexJacobiCn_ofReal hk,
        ← Complex.ofReal_neg,
        ← cos_half_circulatoryAscAngle R k (s - circulatoryPeriod R k / 2),
        ← sin_half_circulatoryAscAngle R k (s - circulatoryPeriod R k / 2)]
      change (Real.cos (A s / 2) : ℂ) + Complex.I * (Real.sin (A s / 2) : ℂ) =
        Complex.exp (Complex.I * ((A s / 2 : ℝ) : ℂ))
      rw [mul_comm Complex.I ((A s / 2 : ℝ) : ℂ), Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    have hv_val : Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k' : ℂ))) =
        Complex.I * (Real.exp (-Real.pi * s / (2 * k * legendreK k' * √R)) : ℂ) := by
      have harg : Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k' : ℂ)) =
          (Real.pi : ℂ) / 2 * Complex.I +
            ((-Real.pi * s / (2 * k * legendreK k' * √R) : ℝ) : ℂ) := by
        dsimp only [z]
        push_cast
        have hK'_c : (legendreK k' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK'.ne'
        have hI : Complex.I * (Real.pi : ℂ) *
            (Complex.I * ((s : ℂ) / ((k : ℂ) * (√R : ℂ))) + (legendreK k' : ℂ)) =
            (Real.pi : ℂ) * Complex.I * (legendreK k' : ℂ) -
              (Real.pi : ℂ) * (s : ℂ) / ((k : ℂ) * (√R : ℂ)) := by
          calc Complex.I * (Real.pi : ℂ) *
                (Complex.I * ((s : ℂ) / ((k : ℂ) * (√R : ℂ))) + (legendreK k' : ℂ))
              = (Real.pi : ℂ) * Complex.I * (legendreK k' : ℂ) +
                  (Complex.I * Complex.I) * (Real.pi : ℂ) *
                    ((s : ℂ) / ((k : ℂ) * (√R : ℂ))) := by ring
            _ = _ := by rw [Complex.I_mul_I]; ring
        rw [hI, sub_div, mul_div_mul_right _ _ hK'_c, div_div,
          show ((k : ℂ) * (√R : ℂ)) * (2 * (legendreK k' : ℂ)) =
            2 * (k : ℂ) * (legendreK k' : ℂ) * (√R : ℂ) by ring]
        ring
      rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp]
    have hv_inv : (Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k' : ℂ))))⁻¹ =
        -Complex.I * (Real.exp (Real.pi * s / (2 * k * legendreK k' * √R)) : ℂ) := by
      rw [hv_val, mul_inv_rev, Complex.inv_I, ← Complex.ofReal_inv, ← Real.exp_neg,
        mul_comm _ (-Complex.I)]
      congr 2; ring
    let cTerm : ℕ → ℝ := fun n ↦ 4 * (Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
        Real.exp (Real.pi * s / (2 * k * legendreK k' * √R))) -
      Real.arctan (ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
        Real.exp (-Real.pi * s / (2 * k * legendreK k' * √R))))
    have hsumC : HasSum cTerm (C s) := by
      have hs : Summable cTerm := by
        simpa only [cTerm, k', complementaryModulus_def] using
          summable_circulatory_arctan_series hk0 hk1 R s
      exact hs.hasSum
    have hsumC_c : HasSum (fun n : ℕ ↦ Complex.I * ((cTerm n / 2 : ℝ) : ℂ))
        (Complex.I * ((C s / 2 : ℝ) : ℂ)) :=
      (Complex.hasSum_ofReal.2 (hsumC.div_const 2)).mul_left Complex.I
    have hprod_c := hsumC_c.cexp
    have hterm_eq : (fun n : ℕ ↦ Complex.exp (Complex.I * ((cTerm n / 2 : ℝ) : ℂ))) =
        fun n : ℕ ↦
          let qpow : ℂ := ((ellipticNome k' ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ)
          let v : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k' : ℂ)))
          ((1 - qpow * v⁻¹) * (1 - qpow * v)) / ((1 + qpow * v⁻¹) * (1 + qpow * v)) := by
      ext n
      dsimp only [cTerm]
      set a₁ := ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
        Real.exp (Real.pi * s / (2 * k * legendreK k' * √R))
      set a₂ := ellipticNome k' ^ ((n : ℝ) + 1 / 2) *
        Real.exp (-Real.pi * s / (2 * k * legendreK k' * √R))
      have hsplit : Complex.I * (((4 * (Real.arctan a₁ - Real.arctan a₂) / 2 : ℝ) : ℂ)) =
          (2 * Complex.I * (Real.arctan a₁ : ℂ)) + (-2 * Complex.I * (Real.arctan a₂ : ℂ)) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, cexp_two_mul_I_mul_arctan, cexp_neg_two_mul_I_mul_arctan,
        hv_inv, hv_val]
      have ha1_c : (a₁ : ℂ) = ((ellipticNome k' ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (Real.exp (Real.pi * s / (2 * k * legendreK k' * √R)) : ℂ) := by
        dsimp only [a₁]; push_cast; rfl
      have ha2_c : (a₂ : ℂ) = ((ellipticNome k' ^ ((n : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (Real.exp (-Real.pi * s / (2 * k * legendreK k' * √R)) : ℂ) := by
        dsimp only [a₂]; push_cast; rfl
      rw [ha1_c, ha2_c, div_mul_div_comm]
      congr 1 <;> ring
    rw [Function.comp_def, hterm_eq] at hprod_c
    rw [hlhs] at hprod
    exact four_pi_dvd_sub_of_cexp_eq (hprod.unique hprod_c)
  have hD0 : A 0 - C 0 = 0 := by
    have hA0 : A 0 = 0 := by
      dsimp only [A]
      rw [zero_sub, circulatoryAscAngle_def, show -(circulatoryPeriod R k / 2) =
          -(circulatoryPeriod R k / 2) by rfl, circulatoryMotion_neg,
        circulatoryMotion_half_period hR hk0.ne' hk, add_neg_cancel]
    have hC0 : C 0 = 0 := by simp [C]
    rw [hA0, hC0, sub_zero]
  have hA_cont : Continuous A := by
    have hcirc_cont : Continuous (circulatoryMotion R k) :=
      continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_circulatoryMotion hk R s).continuousAt
    exact continuous_const.add (hcirc_cont.comp (continuous_id.sub continuous_const))
  have hC_cont : Continuous C := by
    simpa [C, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      continuous_tsum_arctan_rpow_exp_sub hq'0 hq'1 (Real.pi / (2 * k * legendreK k' * √R))
  have hIcc : ∀ s ∈ Icc (-(k * legendreK k * √R)) (k * legendreK k * √R), A s - C s = 0 :=
    continuous_eq_zero_of_zero_of_exists_int_mul (mul_pos (mul_pos hk0 hK) hR_pos)
      (mul_pos (by norm_num) Real.pi_pos) (hA_cont.sub hC_cont) hD0 hA_int
  have hA_shift (s : ℝ) : A (s + circulatoryPeriod R k) = A s + 2 * Real.pi := by
    dsimp only [A]
    rw [show s + circulatoryPeriod R k - circulatoryPeriod R k / 2 =
        (s - circulatoryPeriod R k / 2) + circulatoryPeriod R k by ring,
      circulatoryAscAngle_add_period hR hk0.ne' hk]
  have hC_shift (s : ℝ) : C (s + circulatoryPeriod R k) = C s + 2 * Real.pi := by
    simpa [C, k', mul_assoc] using circulatory_tsum_shift hR hk0 hk1 s
  have hD_step (s : ℝ) : (A (s + circulatoryPeriod R k) - C (s + circulatoryPeriod R k)) =
      1 * (A s - C s) := by
    rw [hA_shift s, hC_shift s]; ring
  have hIcc' : ∀ s ∈ Icc (-(circulatoryPeriod R k / 2)) (circulatoryPeriod R k / 2),
      A s - C s = 0 := fun s hs ↦ by
    rw [circulatoryPeriod_def] at hs
    exact hIcc s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfinal := eq_zero_of_add_period_neg_or_pos (D := fun s ↦ A s - C s)
    (p := circulatoryPeriod R k) (circulatoryPeriod_pos hR hk0 hk1) (Or.inl rfl) hD_step hIcc' t
  exact sub_eq_zero.1 hfinal

/-- Modulo `2 π` (`Real.Angle`) form of the circulatory arctangent series formula
(`0 < R`, `0 < k < 1`). -/
theorem circulatoryAscAngle_sub_half_period_angle_eq_tsum {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) (t : ℝ) :
    (circulatoryAscAngle R k (t - circulatoryPeriod R k / 2) : Real.Angle) =
      ((∑' n : ℕ, 4 *
        (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * t / (2 * k * legendreK (complementaryModulus k) * √R))) -
          Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * t / (2 * k * legendreK (complementaryModulus k) * √R)))) : ℝ) :
        Real.Angle) :=
  congr_arg ((↑) : ℝ → Real.Angle)
    (circulatoryAscAngle_sub_half_period_eq_tsum hR hk0 hk1 t)

/-- Section 5 Step 4 derivation of Lemaître's generalized elegantissima from the circulatory series
formula and Landen's transformation (`0 < R`, `0 < k < 1`). -/
theorem oscillatoryAscAngle_sub_quarter_period_eq_tsum_via_landen {R k : ℝ} (hR : 0 < R)
    (hk0 : 0 < k) (hk1 : k < 1) (t : ℝ) :
    oscillatoryAscAngle R k (t - oscillatoryPeriod R k / 4) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
        (Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * t / (2 * legendreK (complementaryModulus k) * √R))) +
          Real.arctan (ellipticNome (complementaryModulus k) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * t / (2 * legendreK (complementaryModulus k) * √R)))) := by
  let k₁ := landenAscModulus k
  let R₁ := R / k
  have hk₁_mem : k₁ ∈ Ioo 0 1 := landenAscModulus_mem_Ioo hk0 hk1
  have hR₁ : 0 < R₁ := div_pos hR hk0
  have hdesc : landenDescModulus k₁ = k := landenDescModulus_landenAscModulus hk0.le hk1.le
  have hR_eq : landenDescModulus k₁ * R₁ = R := by
    rw [hdesc]; exact mul_div_cancel₀ R hk0.ne'
  have hdiff := oscillatoryAscAngle_sub_quarter_period_eq_sub_circulatoryAscAngle
    hR₁ hk₁_mem.1 hk₁_mem.2 t
  dsimp only at hdiff
  rw [hR_eq, hdesc] at hdiff
  have hp := circulatoryAscAngle_sub_half_period_eq_tsum hR₁ hk₁_mem.1 hk₁_mem.2
    (t + circulatoryPeriod R₁ k₁ / 4)
  have hm := circulatoryAscAngle_sub_half_period_eq_tsum hR₁ hk₁_mem.1 hk₁_mem.2
    (t - circulatoryPeriod R₁ k₁ / 4)
  have hrearr := tsum_circulatory_sub_eq_tsum_oscillatory_landenDesc hR₁ hk₁_mem.1 hk₁_mem.2 t
  dsimp only at hrearr
  rw [hR_eq, hdesc] at hrearr
  rw [hdiff, hp, hm]
  exact hrearr

/-- Non-degenerate standing-assumption witness (`R = 1`, `k = 3 / 5`) instantiating Lemaître's
generalized elegantissima, Jacobi's elegantissima, and the circulatory series formula. -/
theorem benchmark_generalized_elegantissima_three_fifths (t : ℝ) :
    (oscillatoryAscAngle 1 (3 / 5) (t - oscillatoryPeriod 1 (3 / 5) / 4) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * 4 *
        (Real.arctan (ellipticNome (complementaryModulus (3 / 5)) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * t / (2 * legendreK (complementaryModulus (3 / 5)) * √1))) +
          Real.arctan (ellipticNome (complementaryModulus (3 / 5)) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * t / (2 * legendreK (complementaryModulus (3 / 5)) * √1))))) ∧
    (Real.arcsin (3 / 5) / 4 =
      ∑' n : ℕ, (-1 : ℝ) ^ n * Real.arctan √(ellipticNome (3 / 5) ^ (2 * n + 1))) ∧
    (circulatoryAscAngle 1 (3 / 5) (t - circulatoryPeriod 1 (3 / 5) / 2) =
      ∑' n : ℕ, 4 *
        (Real.arctan (ellipticNome (complementaryModulus (3 / 5)) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (Real.pi * t /
              (2 * (3 / 5) * legendreK (complementaryModulus (3 / 5)) * √1))) -
          Real.arctan (ellipticNome (complementaryModulus (3 / 5)) ^ ((n : ℝ) + 1 / 2) *
            Real.exp (-Real.pi * t /
              (2 * (3 / 5) * legendreK (complementaryModulus (3 / 5)) * √1))))) :=
  ⟨oscillatoryAscAngle_sub_quarter_period_eq_tsum one_pos (by norm_num) (by norm_num) t,
    arcsin_div_four_eq_tsum (by norm_num) (by norm_num),
    circulatoryAscAngle_sub_half_period_eq_tsum one_pos (by norm_num) (by norm_num) t⟩

end Pendulum

end Papers.arxiv_2305_06717

end
