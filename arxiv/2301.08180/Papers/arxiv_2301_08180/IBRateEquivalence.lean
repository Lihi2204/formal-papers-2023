module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Papers.arxiv_2301_08180.IBAlternativeRate

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Truncated-Poisson Boundary Rates, KL Decomposition, and Exponential Tilting for `(L, IB)`

Boundary endpoint evaluations for the truncated-Poisson Legendre rate functions `I_{≤ κ}` and
`I_{> κ}`, discrete KL conditioning decomposition with respect to `Poi(b p)`, Donsker–Varadhan
lower bounds, and exponential tilting on `[0, κ]` and `(κ, ∞)` for slotted ALOHA under local
access `(L)` and interference-based success `(IB)`. These bridge `alohaRateLIBAlt`
(`\eqref{ratefctalternate}`) and `alohaRateLIB` (`\eqref{Idefmicro}`), whose full-space equality
`alohaRateLIBAlt_eq_alohaRateLIB` is proved in `IBRateGluing`.

## Main declarations

- **Endpoint values of `alohaRateIBLower` and `alohaRateIBUpper`**:
  `alohaRateIBLower_zero`, `alohaRateIBLower_coe`, `alohaRateIBUpper_add_one`.
- **Discrete `ℕ` measure, Poisson conditioning & KL decomposition**:
  `discreteProbMeasure`, `klDiv_poisson_decomp`, `klDiv_poisson_eq_of_support`,
  `alohaCramerRateIBLower_le_klDiv`, `alohaCramerRateIBUpper_le_klDiv`.
- **Exponential tilting & Cramér `.toReal` identities**:
  `exists_tilt_lower`, `exists_tilt_upper`, `klDiv_tilted_cond_poisson_eq`,
  `bddAbove_rateIBLower`, `bddAbove_rateIBUpper`, `alohaCramerRateIBLower_toReal_eq`,
  `alohaCramerRateIBUpper_toReal_eq`.

## Source correspondence

- `main.tex`, Section 2.3 (`\label{sec-ProofThm1}`,
  `\eqref{ratefctalternate}`, line 673): boundary values, KL decomposition, and exponential tilting
  comparing `\widetilde{I}_{L,IB}(a, s, r)` and `I_{L,IB}(a, s, r)` (glued in `IBRateGluing.lean`).

## Formalization Notes

None. -/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2301_08180

/-! ### 1. Boundary endpoint values of `alohaRateIBLower` and `alohaRateIBUpper` -/

section EndpointValues

/-- Summability of `exp(z k) / k!` over `ℕ`. -/
theorem summable_exp_mul_div_factorial (z : ℝ) :
    Summable fun k : ℕ ↦ Real.exp (z * (k : ℝ)) / (k.factorial : ℝ) := by
  have h : (fun k : ℕ ↦ Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)) =
      fun k : ℕ ↦ (Real.exp z) ^ k / (k.factorial : ℝ) := by
    ext k; rw [← Real.exp_nat_mul, mul_comm]
  rw [h]; exact Real.summable_pow_div_factorial (Real.exp z)

/-- Summability of `exp(z i) / i!` over `{i : ℕ // κ < i}`. -/
theorem summable_exp_mul_div_factorial_Ioi (κ : ℕ) (z : ℝ) :
    Summable fun i : {i : ℕ // κ < i} ↦ Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ) :=
  (summable_exp_mul_div_factorial z).subtype _

/-- Positivity of the truncated tilted sum `∑_{i ≤ κ} exp(z i) / i!`. -/
theorem sum_exp_mul_div_factorial_Iic_pos (κ : ℕ) (z : ℝ) :
    0 < ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < Real.exp (z * (0 : ℕ)) / ((0 : ℕ).factorial : ℝ))
    (Finset.single_le_sum (f := fun i : ℕ ↦ Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
      (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (Finset.mem_Iic.mpr (Nat.zero_le κ)))

/-- Positivity of the tail tilted sum `∑_{i > κ} exp(z i) / i!`. -/
theorem tsum_exp_mul_div_factorial_Ioi_pos (κ : ℕ) (z : ℝ) :
    0 < ∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ) :=
  lt_of_lt_of_le (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    ((summable_exp_mul_div_factorial_Ioi κ z).le_tsum ⟨κ + 1, Nat.lt_succ_self κ⟩
      fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))

private lemma rateIBLower_le_log_factorial (κ : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hxκ : x ≤ (κ : ℝ))
    (z : ℝ) :
    x * z - Real.log (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)) ≤
      Real.log (κ.factorial : ℝ) := by
  have hlog := Real.log_le_log
    (div_pos (Real.exp_pos (z * (κ : ℝ))) (Nat.cast_pos.mpr (Nat.factorial_pos κ)))
    (Finset.single_le_sum (f := fun i : ℕ ↦ Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
      (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (Finset.mem_Iic.mpr (le_rfl : κ ≤ κ)))
  rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)),
    Real.log_exp] at hlog
  by_cases hz : 0 ≤ z
  · linarith [mul_le_mul_of_nonneg_right hxκ hz]
  · push Not at hz
    have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) := by
      simpa using Finset.single_le_sum
        (f := fun i : ℕ ↦ Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
        (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (Finset.mem_Iic.mpr (Nat.zero_le κ))
    have hlog1 := Real.log_nonneg h1
    have hxz := mul_nonpos_of_nonneg_of_nonpos hx₀ hz.le
    have hfac : 0 ≤ Real.log (κ.factorial : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.factorial_pos κ)))
    linarith

private lemma ereal_eq_coe_of_le_of_forall_pos {L : EReal} {c : ℝ}
    (hle : L ≤ (c : EReal)) (hge : ∀ ε : ℝ, 0 < ε → ((c - ε : ℝ) : EReal) ≤ L) :
    L = (c : EReal) := by
  refine le_antisymm hle ?_; by_contra hlt; push Not at hlt
  have hbot : L ≠ ⊥ := fun hb ↦ by
    have h1 := hge 1 one_pos; rw [hb] at h1; exact not_le_of_gt (EReal.bot_lt_coe (c - 1)) h1
  have hL : (L.toReal : EReal) = L := EReal.coe_toReal (ne_top_of_lt hlt) hbot
  have hlt' : L.toReal < c := EReal.coe_lt_coe_iff.mp (hL.symm ▸ hlt)
  have hcontra : ((c - (c - L.toReal) / 2 : ℝ) : EReal) ≤ (L.toReal : EReal) :=
    hL.symm ▸ hge ((c - L.toReal) / 2) (by linarith)
  rw [EReal.coe_le_coe_iff] at hcontra; linarith

private lemma factorial_mul_factorial_le_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ (a + b), Nat.factorial_succ b]
    calc a.factorial * ((b + 1) * b.factorial)
        = (b + 1) * (a.factorial * b.factorial) := by ring
      _ ≤ (a + b + 1) * (a + b).factorial := Nat.mul_le_mul (by omega) ih

/-- Boundary value of `alohaRateIBLower` at `x = 0`: `I_{≤ κ}(0) = 0`. -/
theorem alohaRateIBLower_zero (κ : ℕ) : alohaRateIBLower κ 0 = 0 := by
  rw [alohaRateIBLower_def]
  refine ereal_eq_coe_of_le_of_forall_pos (sSup_le fun _ ⟨z, _, hz⟩ ↦ ?_) fun ε hε ↦ ?_
  · subst hz; dsimp only; rw [EReal.coe_le_coe_iff]
    have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) := by
      simpa using Finset.single_le_sum
        (f := fun i : ℕ ↦ Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
        (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (Finset.mem_Iic.mpr (Nat.zero_le κ))
    linarith [Real.log_nonneg h1]
  · set z := min 0 (Real.log ((Real.exp ε - 1) / ((κ : ℝ) + 1)))
    have hz0 : z ≤ 0 := min_le_left _ _
    have hEz : Real.exp z ≤ (Real.exp ε - 1) / ((κ : ℝ) + 1) :=
      (Real.exp_le_exp.mpr (min_le_right _ _)).trans_eq
        (Real.exp_log (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)) (by positivity)))
    have hD_le : ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) ≤ Real.exp ε := by
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have htail : ∑ k ∈ Finset.range κ, Real.exp (z * ((k + 1 : ℕ) : ℝ)) /
          ((k + 1).factorial : ℝ) ≤ ((κ : ℝ) + 1) * Real.exp z := by
        calc ∑ k ∈ Finset.range κ, Real.exp (z * ((k + 1 : ℕ) : ℝ)) / ((k + 1).factorial : ℝ)
            ≤ ∑ _ ∈ Finset.range κ, Real.exp z := Finset.sum_le_sum fun k _ ↦ by
              have hfac : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) :=
                Nat.one_le_cast.mpr (Nat.factorial_pos (k + 1))
              have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
              exact (div_le_self (Real.exp_pos _).le hfac).trans
                (Real.exp_le_exp.mpr (by nlinarith))
          _ = (κ : ℝ) * Real.exp z := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((κ : ℝ) + 1) * Real.exp z := by nlinarith [(Real.exp_pos z).le]
      have hmul := (mul_le_mul_of_nonneg_left hEz (by positivity : 0 ≤ (κ : ℝ) + 1)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
      linarith
    have hlog := (Real.log_le_log (sum_exp_mul_div_factorial_Iic_pos κ z) hD_le).trans_eq
      (Real.log_exp ε)
    refine le_trans ?_ (le_sSup ⟨z, trivial, rfl⟩)
    rw [EReal.coe_le_coe_iff]; linarith

/-- Boundary value of `alohaRateIBLower` at `x = κ`: `I_{≤ κ}(κ) = log (κ!)`. -/
theorem alohaRateIBLower_coe (κ : ℕ) :
    alohaRateIBLower κ (κ : ℝ) = (Real.log (κ.factorial : ℝ) : EReal) := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simpa using alohaRateIBLower_zero 0
  rw [alohaRateIBLower_def]
  have hfac_pos : (0 : ℝ) < (κ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos κ)
  refine ereal_eq_coe_of_le_of_forall_pos (sSup_le fun _ ⟨z, _, hz⟩ ↦ ?_) fun ε hε ↦ ?_
  · subst hz; dsimp only; rw [EReal.coe_le_coe_iff]
    exact rateIBLower_le_log_factorial κ (Nat.cast_nonneg κ) le_rfl z
  · have hexp_sub : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    set z := max 0 (Real.log (((κ : ℝ) * (κ.factorial : ℝ)) / (Real.exp ε - 1)))
    have hz0 : 0 ≤ z := le_max_left _ _
    have hEmz : Real.exp (-z) ≤ (Real.exp ε - 1) / ((κ : ℝ) * (κ.factorial : ℝ)) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos z) (div_pos hexp_sub (by positivity)), inv_div]
      exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (le_max_right _ _))
    have hD_le : ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) ≤
        (Real.exp (z * (κ : ℝ)) / (κ.factorial : ℝ)) * Real.exp ε := by
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
      have hsum_range : ∑ i ∈ Finset.range κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ) ≤
          (κ : ℝ) * Real.exp (z * (κ : ℝ)) * Real.exp (-z) := by
        calc ∑ i ∈ Finset.range κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)
            ≤ ∑ _ ∈ Finset.range κ, Real.exp (z * (κ : ℝ)) * Real.exp (-z) :=
              Finset.sum_le_sum fun i hi ↦ by
                have hik : (i : ℝ) + 1 ≤ (κ : ℝ) := by
                  exact_mod_cast (Finset.mem_range.mp hi : i < κ)
                have hfac : (1 : ℝ) ≤ (i.factorial : ℝ) :=
                  Nat.one_le_cast.mpr (Nat.factorial_pos i)
                exact (div_le_self (Real.exp_pos _).le hfac).trans
                  ((Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_add _ _))
          _ = (κ : ℝ) * Real.exp (z * (κ : ℝ)) * Real.exp (-z) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hmul := (mul_le_mul_of_nonneg_left hEmz (by positivity :
          0 ≤ (κ : ℝ) * (κ.factorial : ℝ))).trans_eq (mul_div_cancel₀ _ (by positivity))
      calc (∑ i ∈ Finset.range κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)) +
            Real.exp (z * (κ : ℝ)) / (κ.factorial : ℝ)
          ≤ (κ : ℝ) * Real.exp (z * (κ : ℝ)) * Real.exp (-z) +
              Real.exp (z * (κ : ℝ)) / (κ.factorial : ℝ) := add_le_add hsum_range le_rfl
        _ = (Real.exp (z * (κ : ℝ)) / (κ.factorial : ℝ)) *
              (1 + (κ : ℝ) * (κ.factorial : ℝ) * Real.exp (-z)) := by field_simp; ring
        _ ≤ (Real.exp (z * (κ : ℝ)) / (κ.factorial : ℝ)) * Real.exp ε :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hlog := Real.log_le_log (sum_exp_mul_div_factorial_Iic_pos κ z) hD_le
    rw [Real.log_mul (div_pos (Real.exp_pos _) hfac_pos).ne' (Real.exp_pos ε).ne',
      Real.log_div (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp, Real.log_exp] at hlog
    refine le_trans ?_ (le_sSup ⟨z, trivial, rfl⟩)
    rw [EReal.coe_le_coe_iff]; linarith

/-- Boundary value of `alohaRateIBUpper` at `x = κ + 1`: `I_{> κ}(κ + 1) = log ((κ + 1)!)`. -/
theorem alohaRateIBUpper_add_one (κ : ℕ) :
    alohaRateIBUpper κ ((κ : ℝ) + 1) = (Real.log ((κ + 1).factorial : ℝ) : EReal) := by
  rw [alohaRateIBUpper_def]
  have hfac_pos : (0 : ℝ) < ((κ + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (κ + 1))
  refine ereal_eq_coe_of_le_of_forall_pos (sSup_le fun _ ⟨z, _, hz⟩ ↦ ?_) fun ε hε ↦ ?_
  · subst hz; dsimp only; rw [EReal.coe_le_coe_iff]
    have hlog := Real.log_le_log (div_pos (Real.exp_pos _) hfac_pos)
      ((summable_exp_mul_div_factorial_Ioi κ z).le_tsum ⟨κ + 1, Nat.lt_succ_self κ⟩
        fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    rw [Real.log_div (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp, Nat.cast_add, Nat.cast_one]
      at hlog
    linarith
  · set z := min 0 (Real.log ((Real.exp ε - 1) / Real.exp 1))
    have hz0 : z ≤ 0 := min_le_left _ _
    have hEz : Real.exp z ≤ (Real.exp ε - 1) / Real.exp 1 :=
      (Real.exp_le_exp.mpr (min_le_right _ _)).trans_eq
        (Real.exp_log (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)) (Real.exp_pos 1)))
    let e : ℕ ≃ {i : ℕ // κ < i} :=
      { toFun := fun m ↦ ⟨κ + 1 + m, Nat.lt_of_lt_of_le (Nat.lt_succ_self κ) (Nat.le_add_right _ _)⟩
        invFun := fun i ↦ i.1 - (κ + 1)
        left_inv := fun m ↦ Nat.add_sub_cancel_left (κ + 1) m
        right_inv := fun i ↦ Subtype.ext (Nat.add_sub_of_le (Nat.succ_le_of_lt i.2)) }
    have hsum_e : Summable fun m : ℕ ↦
        Real.exp (z * ((κ + 1 + m : ℕ) : ℝ)) / ((κ + 1 + m).factorial : ℝ) :=
      (summable_exp_mul_div_factorial z).comp_injective
        (fun m₁ m₂ (h : κ + 1 + m₁ = κ + 1 + m₂) ↦ by omega)
    have hD_shift :
        ∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ) =
          Real.exp (z * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ) +
          ∑' m : ℕ, Real.exp (z * ((κ + 2 + m : ℕ) : ℝ)) / ((κ + 2 + m).factorial : ℝ) := by
      have htsum : (∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) =
          ∑' m : ℕ, Real.exp (z * ((κ + 1 + m : ℕ) : ℝ)) / ((κ + 1 + m).factorial : ℝ) := by
        rw [← Equiv.tsum_eq e fun i : {i : ℕ // κ < i} ↦
          Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)]
        exact tsum_congr fun _ ↦ rfl
      rw [htsum, hsum_e.tsum_eq_zero_add, add_zero]
      congr 1; refine tsum_congr fun m ↦ ?_; rw [show κ + 1 + (m + 1) = κ + 2 + m by omega]
    have h_exp1 : (∑' m : ℕ, (1 : ℝ) ^ m / (m.factorial : ℝ)) = Real.exp 1 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hterm_le : ∀ m : ℕ,
        Real.exp (z * ((κ + 2 + m : ℕ) : ℝ)) / ((κ + 2 + m).factorial : ℝ) ≤
          (Real.exp (z * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ)) *
            Real.exp z * ((1 : ℝ) ^ m / (m.factorial : ℝ)) := fun m ↦ by
      have hfac_m : ((κ + 1).factorial : ℝ) * (m.factorial : ℝ) ≤
          ((κ + 2 + m).factorial : ℝ) := by
        exact_mod_cast
          (factorial_mul_factorial_le_add (κ + 1) m).trans (Nat.factorial_le (by omega))
      have hnum : Real.exp (z * ((κ + 2 + m : ℕ) : ℝ)) ≤
          Real.exp (z * ((κ + 1 : ℕ) : ℝ)) * Real.exp z := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        push_cast; nlinarith
      calc Real.exp (z * ((κ + 2 + m : ℕ) : ℝ)) / ((κ + 2 + m).factorial : ℝ)
          ≤ (Real.exp (z * ((κ + 1 : ℕ) : ℝ)) * Real.exp z) /
              (((κ + 1).factorial : ℝ) * (m.factorial : ℝ)) :=
            div_le_div₀ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hnum
              (by positivity) hfac_m
        _ = (Real.exp (z * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ)) *
              Real.exp z * ((1 : ℝ) ^ m / (m.factorial : ℝ)) := by rw [one_pow]; ring
    have hsum_lhs : Summable fun m : ℕ ↦
        Real.exp (z * ((κ + 2 + m : ℕ) : ℝ)) / ((κ + 2 + m).factorial : ℝ) :=
      (summable_exp_mul_div_factorial z).comp_injective
        (fun m₁ m₂ (h : κ + 2 + m₁ = κ + 2 + m₂) ↦ by omega)
    have htail_le :
        ∑' m : ℕ, Real.exp (z * ((κ + 2 + m : ℕ) : ℝ)) / ((κ + 2 + m).factorial : ℝ) ≤
          (Real.exp (z * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ)) *
            (Real.exp z * Real.exp 1) := by
      refine (hsum_lhs.tsum_le_tsum hterm_le
        ((Real.summable_pow_div_factorial 1).mul_left _)).trans_eq ?_
      rw [tsum_mul_left, h_exp1, mul_assoc]
    have hD_le :
        ∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ) ≤
          (Real.exp (z * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ)) * Real.exp ε := by
      have hmul := (mul_le_mul_of_nonneg_right hEz (Real.exp_pos 1).le).trans_eq
        (div_mul_cancel₀ _ (Real.exp_pos 1).ne')
      rw [hD_shift]
      calc Real.exp (z * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ) +
            ∑' m : ℕ, Real.exp (z * ((κ + 2 + m : ℕ) : ℝ)) / ((κ + 2 + m).factorial : ℝ)
          ≤ (Real.exp (z * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ)) *
              (1 + Real.exp z * Real.exp 1) := by linarith
        _ ≤ (Real.exp (z * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ)) * Real.exp ε :=
            mul_le_mul_of_nonneg_left (by linarith)
              (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    have hlog := Real.log_le_log (tsum_exp_mul_div_factorial_Ioi_pos κ z) hD_le
    rw [Real.log_mul (div_pos (Real.exp_pos _) hfac_pos).ne' (Real.exp_pos ε).ne',
      Real.log_div (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp, Real.log_exp,
      Nat.cast_add, Nat.cast_one] at hlog
    refine le_trans ?_ (le_sSup ⟨z, trivial, rfl⟩)
    rw [EReal.coe_le_coe_iff]; linarith

end EndpointValues

/-! ### 2. Discrete KL decomposition and exponential tilting -/

section VariationalEquivalence

/-- Singleton probability under conditioning `μ[|S]` for `k ∈ S`. -/
theorem cond_real_singleton_of_mem {μ : Measure ℕ} {S : Set ℕ} {k : ℕ}
    (hk : k ∈ S) : (μ[|S]).real {k} = μ.real {k} / μ.real S := by
  rw [Measure.real, Measure.real, Measure.real, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply (measurableSet_singleton k),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hk), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div]

/-- Singleton probability under conditioning `μ[|S]` vanishes for `k ∉ S`. -/
theorem cond_real_singleton_of_notMem {μ : Measure ℕ} {S : Set ℕ} {k : ℕ} (hk : k ∉ S) :
    (μ[|S]).real {k} = 0 := by
  rw [Measure.real, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply (measurableSet_singleton k),
    Set.singleton_inter_eq_empty.mpr hk]; simp

/-- Finite sum of real singleton masses equals the real measure of the finite set. -/
theorem nat_sum_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] (s : Finset ℕ) :
    (∑ i ∈ s, μ.real {i}) = μ.real (↑s) := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), ← sum_measure_singleton]

/-- Positivity of `Poi(α)([0, κ])` for `0 ≤ α`. -/
theorem poissonMeasure_real_Iic_pos {α : ℝ} (hα : 0 ≤ α) (κ : ℕ) :
    0 < (poissonMeasure (Real.toNNReal α)).real (Set.Iic κ) := by
  rw [← Finset.coe_Iic, ← nat_sum_measureReal_singleton]
  have h0 : 0 < (poissonMeasure (Real.toNNReal α)).real {0} := by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hα]; positivity
  exact h0.trans_le (Finset.single_le_sum
    (f := fun i : ℕ ↦ (poissonMeasure (Real.toNNReal α)).real {i})
    (fun _ _ ↦ measureReal_nonneg) (Finset.mem_Iic.mpr (Nat.zero_le κ)))

/-- Positivity of `Poi(α)((κ, ∞))` for `0 < α`. -/
theorem poissonMeasure_real_Ioi_pos {α : ℝ} (hα : 0 < α) (κ : ℕ) :
    0 < (poissonMeasure (Real.toNNReal α)).real (Set.Ioi κ) := by
  have hpos : 0 < (poissonMeasure (Real.toNNReal α)).real {κ + 1} := by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le]; positivity
  exact hpos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr (Nat.lt_succ_self κ)))

/-- Complement mass identity `μ.real Sᶜ = 1 - μ.real S` for probability measures on `ℕ`. -/
theorem nat_probReal_compl (μ : Measure ℕ) [IsProbabilityMeasure μ] (S : Set ℕ) :
    μ.real Sᶜ = 1 - μ.real S := by
  have h1 : μ S + μ Sᶜ = 1 := by
    rw [measure_add_measure_compl MeasurableSet.of_discrete, measure_univ]
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (measure_ne_top μ S) (measure_ne_top μ Sᶜ), ENNReal.toReal_one] at h2
  simp only [Measure.real]; linarith

/-- Upper bound `μ.real S ≤ 1` for probability measures on `ℕ`. -/
theorem nat_probReal_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (S : Set ℕ) :
    μ.real S ≤ 1 := by
  have h := nat_probReal_compl μ S
  linarith [measureReal_nonneg (μ := μ) (s := Sᶜ)]

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (htop : (∑' i : ι, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f :=
  summable_of_sum_le hf0 fun s ↦ by
    rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hf0 i),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf0 i]
    exact ENNReal.toReal_mono htop (CompleteLattice.summable.sum_le_tsum s fun _ _ ↦ bot_le)

/-- Summability of `k ↦ f k * μ.real {k}` for integrable functions on a finite measure on `ℕ`. -/
theorem nat_summable_mul_real_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf : Integrable f μ) : Summable fun k : ℕ ↦ f k * μ.real {k} := by
  have hnorm : Summable fun k : ℕ ↦ ‖f k‖ * μ.real {k} := by
    refine summable_of_tsum_ofReal_ne_top
      (fun _ ↦ mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) ?_
    have heq : (fun k : ℕ ↦ ENNReal.ofReal (‖f k‖ * μ.real {k})) =
        fun k : ℕ ↦ ‖f k‖ₑ * μ {k} := by
      ext k; rw [ENNReal.ofReal_mul (norm_nonneg _), Real.eNorm_eq_ofReal_abs,
        Real.norm_eq_abs, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {k})]
    rw [heq, ← lintegral_countable']; exact hf.2.ne
  refine Summable.of_norm_bounded hnorm fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs]

/-- Integrability on a finite measure on `ℕ` for nonnegative functions with summable weights. -/
theorem nat_integrable_of_nonneg (μ : Measure ℕ) [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hsum : Summable fun k : ℕ ↦ f k * μ.real {k}) :
    Integrable f μ := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have heq : (fun k : ℕ ↦ ‖f k‖ₑ * μ {k}) =
      fun k : ℕ ↦ ENNReal.ofReal (f k * μ.real {k}) := by
    ext k; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 k), ENNReal.ofReal_mul (hf0 k),
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {k})]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (f := fun k : ℕ ↦ f k * μ.real {k})
    (fun k ↦ mul_nonneg (hf0 k) ENNReal.toReal_nonneg) hsum]
  exact ENNReal.ofReal_lt_top

/-- Representation of a Lebesgue integral over a finite measure on `ℕ` as a `tsum`. -/
theorem nat_integral_eq_tsum (μ : Measure ℕ) [IsFiniteMeasure μ] {f : ℕ → ℝ}
    (hf : Integrable f μ) : (∫ k : ℕ, f k ∂μ) = ∑' k : ℕ, f k * μ.real {k} := by
  have hpart : ∀ (g : ℕ → ℝ), Integrable g μ → (∀ k, 0 ≤ g k) →
      (∫ k : ℕ, g k ∂μ) = ∑' k : ℕ, g k * μ.real {k} := fun g hg hg0 ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable,
      lintegral_countable']
    have heq : (fun k : ℕ ↦ ENNReal.ofReal (g k) * μ {k}) =
        fun k : ℕ ↦ ENNReal.ofReal (g k * μ.real {k}) := by
      ext k; rw [ENNReal.ofReal_mul (hg0 k), Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ {k})]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (f := fun k : ℕ ↦ g k * μ.real {k})
      (fun k ↦ mul_nonneg (hg0 k) measureReal_nonneg) (nat_summable_mul_real_singleton μ hg),
      ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg (hg0 k) measureReal_nonneg)]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have hpos_int : Integrable (fun k : ℕ ↦ max (f k) 0) μ := hf.pos_part
  have hneg_int : Integrable (fun k : ℕ ↦ max (-f k) 0) μ := hf.neg_part
  have hpos' : (∫⁻ a : ℕ, ENNReal.ofReal (f a) ∂μ).toReal = ∫ k : ℕ, max (f k) 0 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun k : ℕ ↦ max (f k) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _) hpos_int.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun k ↦ ?_
    rcases le_total 0 (f k) with hk | hk
    · simp [max_eq_left hk]
    · simp [max_eq_right hk, ENNReal.ofReal_of_nonpos hk]
  have hneg' : (∫⁻ a : ℕ, ENNReal.ofReal (-f a) ∂μ).toReal = ∫ k : ℕ, max (-f k) 0 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun k : ℕ ↦ max (-f k) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _) hneg_int.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun k ↦ ?_
    rcases le_total 0 (-f k) with hk | hk
    · simp [max_eq_left hk]
    · simp [max_eq_right hk, ENNReal.ofReal_of_nonpos hk]
  rw [hpos', hneg', hpart _ hpos_int (fun _ ↦ le_max_right _ _),
    hpart _ hneg_int (fun _ ↦ le_max_right _ _),
    ← (nat_summable_mul_real_singleton μ hpos_int).tsum_sub
      (nat_summable_mul_real_singleton μ hneg_int)]
  refine tsum_congr fun k ↦ ?_
  rcases le_total 0 (f k) with hk | hk
  · simp [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk)]
  · simp [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk)]

/-- Total singleton mass `∑' k, μ.real {k} = 1` for a probability measure on `ℕ`. -/
theorem probMeasure_real_tsum_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (∑' k : ℕ, μ.real {k}) = 1 := by
  simpa [integral_const, probReal_univ] using
    (nat_integral_eq_tsum μ (integrable_const (1 : ℝ))).symm

/-- `HasSum` version of `probMeasure_real_tsum_one`. -/
theorem probMeasure_real_hasSum_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
  have h := (nat_summable_mul_real_singleton μ (integrable_const (1 : ℝ))).hasSum
  simp only [one_mul] at h; rwa [probMeasure_real_tsum_one] at h

/-- Extensionality for finite measures on `ℕ` from real singleton masses. -/
theorem measure_eq_of_real_singleton_eq {μ ν : Measure ℕ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ k : ℕ, μ.real {k} = ν.real {k}) : μ = ν := by
  refine Measure.ext_of_singleton fun k : ℕ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {k}),
    ← ENNReal.ofReal_toReal (measure_ne_top ν {k}), ← Measure.real, ← Measure.real, h k]

private lemma tsum_pow_div_factorial (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Series formula for `klDiv μ ν` on `ℕ` supported on a set `S` where `ν` is positive. -/
theorem klDiv_nat_eq_tsum_of_support (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set ℕ) (hμS : ∀ k ∉ S, μ {k} = 0) (hνS : ∀ k ∉ S, ν {k} = 0)
    (hνpos : ∀ k ∈ S, ν {k} ≠ 0) :
    klDiv μ ν =
      ∑' k : S, ENNReal.ofReal (klFun (μ.real {k.1} / ν.real {k.1})) * ν {k.1} := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [← Measure.sum_smul_dirac μ, Measure.sum_apply _ hs, tsum_eq_zero_iff]
    intro k; by_cases hkS : k ∈ S
    · by_cases hks : k ∈ s
      · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hks) hs0) (hνpos k hkS)
      · simp [hks]
    · simp [hμS k hkS]
  rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_countable',
    ← tsum_subtype_eq_of_support_subset
      (f := fun k : ℕ ↦ ENNReal.ofReal (klFun (μ.rnDeriv ν k).toReal) * ν {k}) (s := S)
      (fun k hk ↦ by_contra fun hkS ↦ by simp [hνS k hkS] at hk)]
  refine tsum_congr fun k ↦ ?_; congr 2
  have hrd : μ.rnDeriv ν k.1 * ν {k.1} = μ {k.1} := by
    have h1 : (ν.withDensity (μ.rnDeriv ν)) {k.1} = μ {k.1} :=
      congrArg (fun m ↦ m {k.1}) (Measure.withDensity_rnDeriv_eq μ ν hac)
    rw [withDensity_apply _ (measurableSet_singleton k.1), lintegral_countable'] at h1
    have hsing : (∑' a : ℕ, μ.rnDeriv ν a * (ν.restrict {k.1}) {a}) =
        μ.rnDeriv ν k.1 * ν {k.1} := by
      rw [tsum_eq_single k.1 (fun a ha ↦ by simp [ha]),
        Measure.restrict_apply (measurableSet_singleton k.1), Set.inter_self]
    rwa [hsing] at h1
  have hrd_eq : μ.rnDeriv ν k.1 = μ {k.1} / ν {k.1} := by
    rw [← hrd, ENNReal.mul_div_cancel_right (hνpos k.1 k.2) (measure_ne_top ν {k.1})]
  rw [hrd_eq, Measure.real, Measure.real, ENNReal.toReal_div]

private lemma klFun_mul_div_mul {r Z u v : ℝ} (hr : 0 < r) (hZ : 0 < Z) (hu : 0 ≤ u) (hv : 0 < v) :
    klFun (r * u / (Z * v)) * (Z * v) =
      r * (klFun (u / v) * v) + (r * Real.log (r / Z)) * u + (Z - r) * v := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp [klFun_zero]; ring
  · have hdiv : r * u / (Z * v) = (r / Z) * (u / v) := by ring
    rw [klFun_apply, klFun_apply, hdiv, Real.log_mul (div_pos hr hZ).ne' (div_pos hu' hv).ne']
    field_simp; ring

/-- Nonnegativity of `r * log (r / Z) + Z - r` for positive `r, Z`. -/
theorem mul_log_div_add_sub_nonneg {r Z : ℝ} (hr : 0 < r) (hZ : 0 < Z) :
    0 ≤ r * Real.log (r / Z) + Z - r := by
  have hkl := mul_nonneg hZ.le (klFun_nonneg (div_nonneg hr.le hZ.le))
  rw [klFun_apply] at hkl
  have : Z * ((r / Z) * Real.log (r / Z) + 1 - r / Z) = r * Real.log (r / Z) + Z - r := by
    field_simp
  linarith

private lemma tsum_klFun_cond_eq (μ π : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure π] (S : Set ℕ)
    (hμS : 0 < μ.real S) (hπS : 0 < π.real S) (hπpos : ∀ k ∈ S, π {k} ≠ 0) :
    (∑' k : S, ENNReal.ofReal (klFun (μ.real {k.1} / π.real {k.1})) * π {k.1}) =
      ENNReal.ofReal (μ.real S) * klDiv (μ[|S]) (π[|S]) +
        ENNReal.ofReal (μ.real S * Real.log (μ.real S / π.real S) + π.real S - μ.real S) := by
  let r := μ.real S; let Z := π.real S; let μS := μ[|S]; let πS := π[|S]
  have hμS_prob : IsProbabilityMeasure μS := ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
    have : r = 0 := by simp [r, Measure.real, h0]
    linarith
  have hπS_prob : IsProbabilityMeasure πS := ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
    have : Z = 0 := by simp [Z, Measure.real, h0]
    linarith
  have hμ_sing : ∀ k ∈ S, μ.real {k} = r * μS.real {k} := fun k hk ↦ by
    dsimp only [μS, r]; rw [cond_real_singleton_of_mem hk, mul_div_cancel₀ _ hμS.ne']
  have hπ_sing : ∀ k ∈ S, π.real {k} = Z * πS.real {k} := fun k hk ↦ by
    dsimp only [πS, Z]; rw [cond_real_singleton_of_mem hk, mul_div_cancel₀ _ hπS.ne']
  have hπS_pos : ∀ k ∈ S, πS {k} ≠ 0 := fun k hk ↦ by
    simp only [πS, ProbabilityTheory.cond, smul_apply,
      Measure.restrict_apply (measurableSet_singleton k),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hk), smul_eq_mul, ne_eq, mul_eq_zero,
      ENNReal.inv_eq_zero]
    push Not; exact ⟨measure_ne_top π S, hπpos k hk⟩
  have hμS_sub_sum : (∑' k : S, μS.real {k.1}) = 1 := by
    rw [tsum_subtype_eq_of_support_subset (f := fun k : ℕ ↦ μS.real {k}) (s := S)
      (fun k hk ↦ by_contra fun hnk ↦ hk (cond_real_singleton_of_notMem hnk))]
    exact probMeasure_real_tsum_one μS
  have hπS_sub_sum : (∑' k : S, πS.real {k.1}) = 1 := by
    rw [tsum_subtype_eq_of_support_subset (f := fun k : ℕ ↦ πS.real {k}) (s := S)
      (fun k hk ↦ by_contra fun hnk ↦ hk (cond_real_singleton_of_notMem hnk))]
    exact probMeasure_real_tsum_one πS
  have hμS_sub : Summable fun k : S ↦ μS.real {k.1} :=
    ((nat_summable_mul_real_singleton μS (integrable_const (1 : ℝ))).subtype
      (fun k : ℕ ↦ k ∈ S)).congr fun _ ↦ one_mul _
  have hπS_sub : Summable fun k : S ↦ πS.real {k.1} :=
    ((nat_summable_mul_real_singleton πS (integrable_const (1 : ℝ))).subtype
      (fun k : ℕ ↦ k ∈ S)).congr fun _ ↦ one_mul _
  let a : S → ℝ := fun k ↦ klFun (μ.real {k.1} / π.real {k.1}) * π.real {k.1}
  let b : S → ℝ := fun k ↦ r * (klFun (μS.real {k.1} / πS.real {k.1}) * πS.real {k.1})
  let c : S → ℝ := fun k ↦ (r * Real.log (r / Z)) * μS.real {k.1} + (Z - r) * πS.real {k.1}
  have habc : ∀ k : S, a k = b k + c k := fun k ↦ by
    dsimp only [a, b, c, r, Z]; rw [hμ_sing k.1 k.2, hπ_sing k.1 k.2]
    exact (klFun_mul_div_mul hμS hπS ENNReal.toReal_nonneg
      (ENNReal.toReal_pos (hπS_pos k.1 k.2) (measure_ne_top πS {k.1}))).trans (add_assoc _ _ _)
  have hc_sum : Summable c := (hμS_sub.mul_left _).add (hπS_sub.mul_left _)
  have hc_tsum : (∑' k : S, c k) = r * Real.log (r / Z) + Z - r := by
    rw [((hμS_sub.mul_left _).tsum_add (hπS_sub.mul_left _)), tsum_mul_left, tsum_mul_left,
      hμS_sub_sum, hπS_sub_sum]; ring
  have ha0 : ∀ k : S, 0 ≤ a k := fun _ ↦
    mul_nonneg (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg
  have hb0 : ∀ k : S, 0 ≤ b k := fun _ ↦ mul_nonneg hμS.le
    (mul_nonneg (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg)
  have hlhs_eq : (∑' k : S, ENNReal.ofReal (klFun (μ.real {k.1} / π.real {k.1})) * π {k.1}) =
      ∑' k : S, ENNReal.ofReal (a k) := tsum_congr fun k ↦ by
    rw [show π {k.1} = ENNReal.ofReal (π.real {k.1}) from
        (ENNReal.ofReal_toReal (measure_ne_top π {k.1})).symm,
      ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))]
  have hrhs_kl : ENNReal.ofReal r * klDiv μS πS = ∑' k : S, ENNReal.ofReal (b k) := by
    rw [klDiv_nat_eq_tsum_of_support μS πS S
      (fun k hk ↦ by simp [μS, ProbabilityTheory.cond,
        Measure.restrict_apply (measurableSet_singleton k), Set.singleton_inter_eq_empty.mpr hk])
      (fun k hk ↦ by simp [πS, ProbabilityTheory.cond,
        Measure.restrict_apply (measurableSet_singleton k), Set.singleton_inter_eq_empty.mpr hk])
      hπS_pos, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show πS {k.1} = ENNReal.ofReal (πS.real {k.1}) from
        (ENNReal.ofReal_toReal (measure_ne_top πS {k.1})).symm,
      ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)),
      ← ENNReal.ofReal_mul hμS.le]
  rw [hlhs_eq, hrhs_kl]
  by_cases hb_sum : Summable b
  · have ha_sum : Summable a := by
      have : a = fun k ↦ b k + c k := funext habc; rw [this]; exact hb_sum.add hc_sum
    rw [← ENNReal.ofReal_tsum_of_nonneg ha0 ha_sum, ← ENNReal.ofReal_tsum_of_nonneg hb0 hb_sum,
      ← ENNReal.ofReal_add (tsum_nonneg hb0) (mul_log_div_add_sub_nonneg hμS hπS)]
    congr 1; simp_rw [habc]; rw [hb_sum.tsum_add hc_sum, hc_tsum]
  · have ha_nsum : ¬ Summable a := fun ha_sum ↦ hb_sum (by
      have : b = fun k ↦ a k - c k := funext fun k ↦ by linarith [habc k]
      rw [this]; exact ha_sum.sub hc_sum)
    have htop_a : (∑' k : S, ENNReal.ofReal (a k)) = ⊤ := by
      by_contra hnt; exact ha_nsum (summable_of_tsum_ofReal_ne_top ha0 hnt)
    have htop_b : (∑' k : S, ENNReal.ofReal (b k)) = ⊤ := by
      by_contra hnt; exact hb_sum (summable_of_tsum_ofReal_ne_top hb0 hnt)
    rw [htop_a, htop_b, top_add]

/-- Conditioning decomposition of `klDiv μ (Poi(b p))` across `[0, κ]` and `(κ, ∞)`. -/
theorem klDiv_poisson_decomp {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    (μ : ProbabilityMeasure ℕ)
    (hr₀ : 0 < (μ : Measure ℕ).real (Set.Iic κ))
    (hr₁ : (μ : Measure ℕ).real (Set.Iic κ) < 1) :
    let r := (μ : Measure ℕ).real (Set.Iic κ)
    let Z₁ := (poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)
    let Z₂ := (poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)
    klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) =
      ENNReal.ofReal r * klDiv ((μ : Measure ℕ)[|Set.Iic κ]) (alohaCondPoissonLower b p κ) +
      ENNReal.ofReal (1 - r) * klDiv ((μ : Measure ℕ)[|Set.Ioi κ]) (alohaCondPoissonUpper b p κ) +
      ENNReal.ofReal (r * Real.log (r / Z₁) + (1 - r) * Real.log ((1 - r) / Z₂)) := by
  intro r Z₁ Z₂
  have hα : 0 < b * p := mul_pos hb hp
  let π := poissonMeasure (Real.toNNReal (b * p))
  have hZ₁ := poissonMeasure_real_Iic_pos hα.le κ
  have hZ₂ := poissonMeasure_real_Ioi_pos hα κ
  have hr₂ : 0 < 1 - r := sub_pos.mpr hr₁
  have hμ_Ioi : (μ : Measure ℕ).real (Set.Ioi κ) = 1 - r := by
    dsimp only [r]; rw [← Set.compl_Iic, nat_probReal_compl]
  have hπ_pos : ∀ k : ℕ, π {k} ≠ 0 := fun k ↦ by
    rw [poissonMeasure_singleton]
    have : Real.toNNReal (b * p) ≠ 0 := (Real.toNNReal_pos.mpr hα).ne'
    positivity
  rw [klDiv_nat_eq_tsum_of_support (μ : Measure ℕ) π Set.univ (by simp) (by simp)
    (fun k _ ↦ hπ_pos k),
    tsum_univ (f := fun k : ℕ ↦
      ENNReal.ofReal (klFun ((μ : Measure ℕ).real {k} / π.real {k})) * π {k}),
    ← Summable.tsum_add_tsum_compl (s := Set.Iic κ) CompleteLattice.summable
      CompleteLattice.summable,
    Set.compl_Iic]
  have hlow := tsum_klFun_cond_eq (μ : Measure ℕ) π (Set.Iic κ) hr₀ hZ₁ (fun k _ ↦ hπ_pos k)
  have hhigh := tsum_klFun_cond_eq (μ : Measure ℕ) π (Set.Ioi κ)
    (hμ_Ioi ▸ hr₂) hZ₂ (fun k _ ↦ hπ_pos k)
  rw [hμ_Ioi] at hhigh
  rw [alohaCondPoissonLower_def, alohaCondPoissonUpper_def]
  change _ + _ = ENNReal.ofReal r * klDiv ((μ : Measure ℕ)[|Set.Iic κ]) (π[|Set.Iic κ]) +
    ENNReal.ofReal (1 - r) * klDiv ((μ : Measure ℕ)[|Set.Ioi κ]) (π[|Set.Ioi κ]) + _
  rw [hlow, hhigh, add_add_add_comm, ← ENNReal.ofReal_add (mul_log_div_add_sub_nonneg hr₀ hZ₁)
    (mul_log_div_add_sub_nonneg hr₂ hZ₂)]
  have hZ_sum : Z₁ + Z₂ = 1 := by
    dsimp only [Z₁, Z₂]; rw [← Set.compl_Iic, nat_probReal_compl]; ring
  have hsum_c : (r * Real.log (r / Z₁) + Z₁ - r) +
      ((1 - r) * Real.log ((1 - r) / Z₂) + Z₂ - (1 - r)) =
      r * Real.log (r / Z₁) + (1 - r) * Real.log ((1 - r) / Z₂) := by linarith
  rw [hsum_c]

/-- Relative entropy identity for `μ` supported on `S` against `Poi(b p)` and `Poi(b p)[|S]`. -/
theorem klDiv_poisson_eq_of_support {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    (μ : ProbabilityMeasure ℕ) (S : Set ℕ) (hS : MeasurableSet S)
    (hsupp : (μ : Measure ℕ) Sᶜ = 0) :
    let π := poissonMeasure (Real.toNNReal (b * p))
    klDiv (μ : Measure ℕ) π =
      klDiv (μ : Measure ℕ) (π[|S]) + ENNReal.ofReal (-Real.log (π.real S)) := by
  intro π
  have hα : 0 < b * p := mul_pos hb hp
  have hπ_pos : ∀ k : ℕ, π {k} ≠ 0 := fun k ↦ by
    rw [poissonMeasure_singleton]
    have : Real.toNNReal (b * p) ≠ 0 := (Real.toNNReal_pos.mpr hα).ne'
    positivity
  have hμS1 : (μ : Measure ℕ).real S = 1 := by
    have hc := nat_probReal_compl (μ : Measure ℕ) S
    have hc0 : (μ : Measure ℕ).real Sᶜ = 0 := by rw [Measure.real, hsupp, ENNReal.toReal_zero]
    linarith
  have hπS_pos : 0 < π.real S := by
    have hne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measureReal_empty] at hμS1; linarith
    obtain ⟨k₀, hk₀⟩ := hne
    have hpos0 : 0 < π.real {k₀} := by
      rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le]; positivity
    exact hpos0.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hk₀))
  have hcond_eq : (μ : Measure ℕ)[|S] = (μ : Measure ℕ) := by
    rw [ProbabilityTheory.cond, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
    have hμ1 : (μ : Measure ℕ) S = 1 := by
      have : (μ : Measure ℕ) S + (μ : Measure ℕ) Sᶜ = 1 := by
        rw [measure_add_measure_compl hS, measure_univ]
      rwa [hsupp, add_zero] at this
    rw [hμ1, inv_one, one_smul]
  rw [klDiv_nat_eq_tsum_of_support (μ : Measure ℕ) π Set.univ (by simp) (by simp)
    (fun k _ ↦ hπ_pos k),
    tsum_univ (f := fun k : ℕ ↦
      ENNReal.ofReal (klFun ((μ : Measure ℕ).real {k} / π.real {k})) * π {k}),
    ← Summable.tsum_add_tsum_compl (s := S) CompleteLattice.summable CompleteLattice.summable]
  have hS_term := tsum_klFun_cond_eq (μ : Measure ℕ) π S (hμS1 ▸ zero_lt_one) hπS_pos
    (fun k _ ↦ hπ_pos k)
  rw [hμS1, hcond_eq, ENNReal.ofReal_one, one_mul, one_mul, one_div, Real.log_inv] at hS_term
  have hSc_term : (∑' k : (Sᶜ : Set ℕ),
      ENNReal.ofReal (klFun ((μ : Measure ℕ).real {k.1} / π.real {k.1})) * π {k.1}) =
      ENNReal.ofReal (π.real Sᶜ) := by
    have hzero : ∀ k : (Sᶜ : Set ℕ), (μ : Measure ℕ).real {k.1} = 0 := fun k ↦ by
      simp [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr k.2) hsupp]
    have hterm : (fun k : (Sᶜ : Set ℕ) ↦
        ENNReal.ofReal (klFun ((μ : Measure ℕ).real {k.1} / π.real {k.1})) * π {k.1}) =
        fun k : (Sᶜ : Set ℕ) ↦ π {k.1} := by
      ext k; simp [hzero k, klFun_zero]
    rw [hterm, Measure.real, ENNReal.ofReal_toReal (measure_ne_top π Sᶜ)]
    calc (∑' k : (Sᶜ : Set ℕ), π {k.1})
        = ∑' k : (Sᶜ : Set ℕ), (π.restrict Sᶜ) {k.1} := tsum_congr fun k ↦ by
            rw [Measure.restrict_apply (measurableSet_singleton k.1),
              Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr k.2)]
      _ = ∑' k : ℕ, (1 : ℝ≥0∞) * (π.restrict Sᶜ) {k} := by
            simp_rw [one_mul]; exact tsum_subtype_eq_of_support_subset
              (f := fun k : ℕ ↦ (π.restrict Sᶜ) {k}) (s := Sᶜ)
              fun k hk ↦ by_contra fun hnk ↦ by
                simp [Set.singleton_inter_eq_empty.mpr hnk] at hk
      _ = ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂(π.restrict Sᶜ) := (lintegral_countable' _).symm
      _ = π Sᶜ := by rw [lintegral_one, Measure.restrict_apply_univ]
  rw [hS_term, hSc_term, add_assoc, ← ENNReal.ofReal_add]
  · have hcompl : π.real Sᶜ = 1 - π.real S := nat_probReal_compl π S
    congr 2; linarith
  · have h1 := mul_log_div_add_sub_nonneg zero_lt_one hπS_pos
    rw [one_div, Real.log_inv, one_mul] at h1; exact h1
  · exact ENNReal.toReal_nonneg

/-- Donsker–Varadhan lower bound for `alohaCramerRateIBLower` by relative entropy against
`alohaCondPoissonLower`. -/
theorem alohaCramerRateIBLower_le_klDiv {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    (μ₁ : ProbabilityMeasure ℕ) (hsupp : (μ₁ : Measure ℕ) (Set.Iic κ)ᶜ = 0)
    {x₁ : ℝ} (hmean : (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ₁ : Measure ℕ).real {k}) = x₁) :
    alohaCramerRateIBLower b p κ x₁ ≤ klDiv (μ₁ : Measure ℕ) (alohaCondPoissonLower b p κ) := by
  have _ : IsProbabilityMeasure (alohaCondPoissonLower b p κ) :=
    isProbabilityMeasure_alohaCondPoissonLower hb hp κ
  rw [alohaCramerRateIBLower_def]; refine sSup_le ?_; rintro _ ⟨y, _, rfl⟩
  have hsupp_sing : ∀ k ∉ Finset.Iic κ, (μ₁ : Measure ℕ) {k} = 0 := fun k hk ↦
    measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hk)) hsupp
  have hint1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ₁ : Measure ℕ) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable',
      tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ by simp [hsupp_sing k hk]]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦
      ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top (μ₁ : Measure ℕ) {i})
  have hf_int : Integrable (fun k : ℕ ↦ y * (k : ℝ)) (μ₁ : Measure ℕ) := hint1.const_mul y
  have hf_eq : ∫ k : ℕ, y * (k : ℝ) ∂(μ₁ : Measure ℕ) = x₁ * y := by
    rw [integral_const_mul, mul_comm]; congr 1
    rw [nat_integral_eq_tsum _ hint1,
      tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ by simp [Measure.real, hsupp_sing k hk], ← hmean]
  have hef_int : Integrable (fun k : ℕ ↦ Real.exp (y * (k : ℝ))) (alohaCondPoissonLower b p κ) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable',
      tsum_eq_sum (s := Finset.Iic κ) fun k hk ↦ by
        simp [alohaCondPoissonLower_def, ProbabilityTheory.cond,
          Set.singleton_inter_eq_empty.mpr (by simpa using hk : k ∉ Set.Iic κ)]]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦
      ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top (alohaCondPoissonLower b p κ) {i})
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := (μ₁ : Measure ℕ)) (ν := alohaCondPoissonLower b p κ) hf_int hef_int
  rwa [hf_eq] at hdv

/-- Donsker–Varadhan lower bound for `alohaCramerRateIBUpper` by relative entropy against
`alohaCondPoissonUpper`. -/
theorem alohaCramerRateIBUpper_le_klDiv {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    (μ₂ : ProbabilityMeasure ℕ) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ₂ : Measure ℕ))
    {x₂ : ℝ} (hmean : ∫ k : ℕ, (k : ℝ) ∂(μ₂ : Measure ℕ) = x₂) :
    alohaCramerRateIBUpper b p κ x₂ ≤ klDiv (μ₂ : Measure ℕ) (alohaCondPoissonUpper b p κ) := by
  have hα : 0 < b * p := mul_pos hb hp
  have _ : IsProbabilityMeasure (alohaCondPoissonUpper b p κ) :=
    isProbabilityMeasure_alohaCondPoissonUpper hb hp κ
  rw [alohaCramerRateIBUpper_def]; refine sSup_le ?_; rintro _ ⟨y, _, rfl⟩
  have hf_eq : ∫ k : ℕ, y * (k : ℝ) ∂(μ₂ : Measure ℕ) = x₂ * y := by
    rw [integral_const_mul, hmean, mul_comm]
  have hef_int : Integrable (fun k : ℕ ↦ Real.exp (y * (k : ℝ))) (alohaCondPoissonUpper b p κ) := by
    let z := y + Real.log (b * p)
    have hyz : y = z - Real.log (b * p) := by dsimp only [z]; ring
    rw [hyz]; refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
      lintegral_countable']
    let Z := (poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)
    have hterm : ∀ k : ℕ,
        Real.exp ((z - Real.log (b * p)) * (k : ℝ)) * (alohaCondPoissonUpper b p κ).real {k} =
          {k : ℕ | κ < k}.indicator
            (fun k : ℕ ↦ Real.exp (-(b * p)) / Z *
              (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ))) k := fun k ↦ by
      rw [alohaCondPoissonUpper_real_singleton]
      by_cases hk : κ < k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Set.indicator_of_mem hk,
          poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le, sub_mul, Real.exp_sub,
          mul_comm (Real.log (b * p)), Real.exp_nat_mul, Real.exp_log hα]
        have hpow : (b * p) ^ k ≠ 0 := pow_ne_zero k hα.ne'; dsimp only [Z]; field_simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Set.indicator_of_notMem hk, mul_zero]
    have hsum : Summable fun k : ℕ ↦
        Real.exp ((z - Real.log (b * p)) * (k : ℝ)) * (alohaCondPoissonUpper b p κ).real {k} := by
      simp_rw [hterm]
      exact summable_subtype_iff_indicator.mp ((summable_exp_mul_div_factorial_Ioi κ z).mul_left _)
    have heq : (fun k : ℕ ↦ ENNReal.ofReal (Real.exp ((z - Real.log (b * p)) * (k : ℝ))) *
        (alohaCondPoissonUpper b p κ) {k}) =
        fun k : ℕ ↦ ENNReal.ofReal (Real.exp ((z - Real.log (b * p)) * (k : ℝ)) *
          (alohaCondPoissonUpper b p κ).real {k}) := by
      ext k; rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ {k})]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (f := fun k : ℕ ↦ Real.exp ((z - Real.log (b * p)) * (k : ℝ)) *
        (alohaCondPoissonUpper b p κ).real {k})
      (fun k ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) hsum]
    exact ENNReal.ofReal_lt_top
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := (μ₂ : Measure ℕ)) (ν := alohaCondPoissonUpper b p κ) (hint.const_mul y) hef_int
  rwa [hf_eq] at hdv

/-- Discrete probability measure on `ℕ` constructed from nonnegative weights summing to `1`. -/
def discreteProbMeasure (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hsum : HasSum w 1) : ProbabilityMeasure ℕ where
  val := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k
  property := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]⟩

/-- Underlying measure of `discreteProbMeasure`. -/
theorem discreteProbMeasure_def (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hsum : HasSum w 1) :
    (discreteProbMeasure w hw0 hsum : Measure ℕ) =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k := by
  simp [discreteProbMeasure]

/-- Evaluation of `discreteProbMeasure` on an arbitrary subset of `ℕ`. -/
theorem discreteProbMeasure_apply (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hsum : HasSum w 1) (s : Set ℕ) :
    (discreteProbMeasure w hw0 hsum : Measure ℕ) s =
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k) s := by
  rw [discreteProbMeasure_def]

/-- Singleton real probability under `discreteProbMeasure` equals the weight `w k`. -/
theorem discreteProbMeasure_real_singleton (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hsum : HasSum w 1) (k : ℕ) :
    (discreteProbMeasure w hw0 hsum : Measure ℕ).real {k} = w k := by
  rw [Measure.real, discreteProbMeasure_apply, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k (fun i hik ↦ by simp [Ne.symm hik])]
  simp [ENNReal.toReal_ofReal (hw0 k)]

/-- Existence of an exponential tilting parameter `z` achieving any mean `0 < x < κ` on
`{0, ..., κ}`. -/
theorem exists_tilt_lower (κ : ℕ) {x : ℝ} (hx₀ : 0 < x) (hxκ : x < (κ : ℝ)) :
    ∃ z : ℝ, (∑ i ∈ Finset.Iic κ, (i : ℝ) * (Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))) /
      (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)) = x := by
  have hκ1 : 1 ≤ κ := by
    by_contra h0; push Not at h0; simp only [Nat.lt_one_iff] at h0; subst h0; simp at hxκ; linarith
  let N₁ : ℝ → ℝ := fun z ↦
    ∑ i ∈ Finset.Iic κ, (i : ℝ) * (Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))
  let D₁ : ℝ → ℝ := fun z ↦ ∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ)
  let g₁ : ℝ → ℝ := fun z ↦ N₁ z / D₁ z
  have hg₁_cont : Continuous g₁ := by
    dsimp only [g₁, N₁, D₁]
    fun_prop (disch := intro z; exact (sum_exp_mul_div_factorial_Iic_pos κ z).ne')
  let C₁ : ℝ := (κ : ℝ) * ((κ : ℝ) + 1) + 1
  let z_minus : ℝ := min 0 (Real.log (x / C₁) - 1)
  have hz_minus_le0 : z_minus ≤ 0 := min_le_left _ _
  have hg₁_minus : g₁ z_minus < x := by
    have hD : 1 ≤ D₁ z_minus := by
      simpa [D₁] using Finset.single_le_sum
        (f := fun i : ℕ ↦ Real.exp (z_minus * (i : ℝ)) / (i.factorial : ℝ))
        (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (Finset.mem_Iic.mpr (Nat.zero_le κ))
    have hN : N₁ z_minus ≤ ((κ : ℝ) + 1) * (κ : ℝ) * Real.exp z_minus := by
      calc N₁ z_minus ≤ ∑ i ∈ Finset.Iic κ, (κ : ℝ) * Real.exp z_minus := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · simp only [CharP.cast_eq_zero, mul_zero, Real.exp_zero, Nat.factorial_zero,
                Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, mul_one]
              exact mul_nonneg (Nat.cast_nonneg κ) (Real.exp_pos z_minus).le
            · have hiκ : (i : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr (Finset.mem_Iic.mp hi)
              have hfac : (1 : ℝ) ≤ (i.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos i)
              have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hipos
              exact (mul_le_mul hiκ (div_le_self (Real.exp_pos _).le hfac)
                (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Nat.cast_nonneg _))
        _ = ((κ : ℝ) + 1) * (κ : ℝ) * Real.exp z_minus := by
            rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]; push_cast; ring
    have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
    have hEz : Real.exp z_minus < x / C₁ :=
      (Real.exp_le_exp.mpr (min_le_right _ _)).trans_lt
        ((Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (div_pos hx₀ hC₁_pos)))
    have hN_lt : N₁ z_minus < x := by
      have : N₁ z_minus ≤ C₁ * Real.exp z_minus := by
        dsimp only [C₁] at hN ⊢; nlinarith [(Real.exp_pos z_minus).le]
      exact this.trans_lt ((mul_lt_mul_of_pos_left hEz hC₁_pos).trans_eq
        (mul_div_cancel₀ x hC₁_pos.ne'))
    calc g₁ z_minus ≤ N₁ z_minus / 1 := div_le_div_of_nonneg_left
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))) zero_lt_one hD
      _ = N₁ z_minus := div_one _
      _ < x := hN_lt
  let C₂ : ℝ := (κ : ℝ) ^ 2 * (κ.factorial : ℝ) + 1
  let z_plus : ℝ := max 0 (Real.log (C₂ / ((κ : ℝ) - x)) + 1)
  have hz_plus_ge0 : 0 ≤ z_plus := le_max_left _ _
  have hg₁_plus : x < g₁ z_plus := by
    have hD_pos : 0 < D₁ z_plus := sum_exp_mul_div_factorial_Iic_pos κ z_plus
    have hdiff : (κ : ℝ) * D₁ z_plus - N₁ z_plus =
        ∑ i ∈ Finset.range κ, ((κ : ℝ) - (i : ℝ)) *
          (Real.exp (z_plus * (i : ℝ)) / (i.factorial : ℝ)) := by
      dsimp only [D₁, N₁]
      rw [← Nat.range_succ_eq_Iic, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
      simp only [sub_self, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdiff_le : (κ : ℝ) * D₁ z_plus - N₁ z_plus ≤
        (κ : ℝ) ^ 2 * Real.exp (z_plus * ((κ - 1 : ℕ) : ℝ)) := by
      rw [hdiff]
      calc ∑ i ∈ Finset.range κ, ((κ : ℝ) - (i : ℝ)) *
            (Real.exp (z_plus * (i : ℝ)) / (i.factorial : ℝ))
          ≤ ∑ i ∈ Finset.range κ, (κ : ℝ) * Real.exp (z_plus * ((κ - 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) i])
              ((div_le_self (Real.exp_pos _).le (Nat.one_le_cast.mpr (Nat.factorial_pos i))).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) hz_plus_ge0)))
              (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = (κ : ℝ) ^ 2 * Real.exp (z_plus * ((κ - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hD_ge : Real.exp (z_plus * (κ : ℝ)) / (κ.factorial : ℝ) ≤ D₁ z_plus :=
      Finset.single_le_sum (f := fun i : ℕ ↦ Real.exp (z_plus * (i : ℝ)) / (i.factorial : ℝ))
        (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (Finset.mem_Iic.mpr le_rfl)
    have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
    have hκ_eq : ((κ - 1 : ℕ) : ℝ) + 1 = (κ : ℝ) := by rw [Nat.cast_sub hκ1]; push_cast; ring
    have hEz_plus : C₂ / ((κ : ℝ) - x) < Real.exp z_plus :=
      (Real.exp_log (div_pos hC₂_pos (sub_pos.mpr hxκ))).symm.trans_lt
        ((Real.exp_lt_exp.mpr (by linarith)).trans_le (Real.exp_le_exp.mpr (le_max_right _ _)))
    have hquot : ((κ : ℝ) ^ 2 * Real.exp (z_plus * ((κ - 1 : ℕ) : ℝ))) /
        (Real.exp (z_plus * (κ : ℝ)) / (κ.factorial : ℝ)) =
        ((κ : ℝ) ^ 2 * (κ.factorial : ℝ)) * Real.exp (-z_plus) := by
      have hpow : z_plus * (κ : ℝ) = z_plus * ((κ - 1 : ℕ) : ℝ) + z_plus := by rw [← hκ_eq]; ring
      rw [hpow, Real.exp_add, Real.exp_neg]
      have h1 : Real.exp (z_plus * ((κ - 1 : ℕ) : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have h2 : Real.exp z_plus ≠ 0 := (Real.exp_pos _).ne'
      have h3 : (κ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)
      field_simp
    have hgap : (κ : ℝ) - g₁ z_plus < (κ : ℝ) - x := by
      calc (κ : ℝ) - g₁ z_plus = ((κ : ℝ) * D₁ z_plus - N₁ z_plus) / D₁ z_plus := by
            dsimp only [g₁]; field_simp
        _ ≤ ((κ : ℝ) ^ 2 * Real.exp (z_plus * ((κ - 1 : ℕ) : ℝ))) /
              (Real.exp (z_plus * (κ : ℝ)) / (κ.factorial : ℝ)) :=
            div_le_div₀ (by positivity) hdiff_le
              (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos κ))) hD_ge
        _ = ((κ : ℝ) ^ 2 * (κ.factorial : ℝ)) * Real.exp (-z_plus) := hquot
        _ ≤ C₂ * Real.exp (-z_plus) := by dsimp only [C₂]; nlinarith [(Real.exp_pos (-z_plus)).le]
        _ < C₂ * (((κ : ℝ) - x) / C₂) := by
            refine mul_lt_mul_of_pos_left ?_ hC₂_pos
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (div_pos (sub_pos.mpr hxκ) hC₂_pos),
              inv_div]; exact hEz_plus
        _ = (κ : ℝ) - x := mul_div_cancel₀ _ hC₂_pos.ne'
    linarith
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (hz_minus_le0.trans hz_plus_ge0)
    hg₁_cont.continuousOn ⟨hg₁_minus.le, hg₁_plus.le⟩
  exact ⟨z, hz⟩

/-- Summability of `k * exp(z k) / k!` over `ℕ`. -/
theorem summable_nat_mul_exp_div_factorial (z : ℝ) :
    Summable fun k : ℕ ↦ (k : ℝ) * (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)) := by
  have h1 : Summable fun m : ℕ ↦
      Real.exp z * (Real.exp (z * (m : ℝ)) / (m.factorial : ℝ)) :=
    (summable_exp_mul_div_factorial z).mul_left _
  rw [← summable_nat_add_iff 1]
  convert h1 using 1; ext m
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    show z * ((m : ℝ) + 1) = z + z * (m : ℝ) by ring, Real.exp_add]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

private lemma tsum_comp_le_tsum_of_inj {α β : Type*} {f : β → ℝ} (hf : Summable f)
    (hf0 : ∀ b, 0 ≤ f b) {g : α → β} (hg : Function.Injective g) :
    (∑' a : α, f (g a)) ≤ ∑' b : β, f b := by
  let e : α ≃ Set.range g := Equiv.ofInjective g hg
  calc (∑' a : α, f (g a)) = ∑' y : Set.range g, f y.1 := e.tsum_eq (fun y : Set.range g ↦ f y.1)
    _ ≤ ∑' b : β, f b := Summable.tsum_subtype_le f (Set.range g) hf0 hf

/-- Existence of an exponential tilting parameter `z` achieving any mean `x > κ + 1` on
`{k : ℕ // κ < k}`. -/
theorem exists_tilt_upper (κ : ℕ) {x : ℝ} (hx : (κ : ℝ) + 1 < x) :
    ∃ z : ℝ, (∑' i : {i : ℕ // κ < i},
        (i.1 : ℝ) * (Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ))) /
      (∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) = x := by
  let N₂ : ℝ → ℝ := fun z ↦
    ∑' i : {i : ℕ // κ < i}, (i.1 : ℝ) * (Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ))
  let D₂ : ℝ → ℝ := fun z ↦
    ∑' i : {i : ℕ // κ < i}, Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)
  let g₂ : ℝ → ℝ := fun z ↦ N₂ z / D₂ z
  have hN₂_sum : ∀ z : ℝ, Summable fun i : {i : ℕ // κ < i} ↦
      (i.1 : ℝ) * (Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ)) :=
    fun z ↦ (summable_nat_mul_exp_div_factorial z).subtype _
  have hg₂_cont : Continuous g₂ := by
    refine Continuous.div ?_ ?_ (fun z ↦ (tsum_exp_mul_div_factorial_Ioi_pos κ z).ne')
    · rw [continuous_iff_continuousAt]; intro z₀; let R := |z₀| + 1
      refine ContinuousOn.continuousAt (continuousOn_tsum
        (fun i ↦ by fun_prop) (hN₂_sum R) fun i z hz ↦ ?_)
        (Icc_mem_nhds (a := z₀ - 1) (b := z₀ + 1) (by linarith) (by linarith))
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))]
      have hzR : z ≤ R := by have := hz.2; have := le_abs_self z₀; dsimp only [R]; linarith
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hzR (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    · rw [continuous_iff_continuousAt]; intro z₀; let R := |z₀| + 1
      refine ContinuousOn.continuousAt (continuousOn_tsum
        (fun i ↦ by fun_prop) (summable_exp_mul_div_factorial_Ioi κ R) fun i z hz ↦ ?_)
        (Icc_mem_nhds (a := z₀ - 1) (b := z₀ + 1) (by linarith) (by linarith))
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))]
      have hzR : z ≤ R := by have := hz.2; have := le_abs_self z₀; dsimp only [R]; linarith
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hzR (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  let C₁ : ℝ := ((κ + 1).factorial : ℝ) * Real.exp 1
  let z_minus : ℝ := min 0 (Real.log ((x - ((κ : ℝ) + 1)) / C₁) - 1)
  have hz_minus_le0 : z_minus ≤ 0 := min_le_left _ _
  have hg₂_minus : g₂ z_minus < x := by
    have hD_pos : 0 < D₂ z_minus := tsum_exp_mul_div_factorial_Ioi_pos κ z_minus
    have hD_ge : Real.exp (z_minus * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ) ≤ D₂ z_minus :=
      (summable_exp_mul_div_factorial_Ioi κ z_minus).le_tsum ⟨κ + 1, Nat.lt_succ_self κ⟩
        fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
    have hdiff_eq : N₂ z_minus - ((κ : ℝ) + 1) * D₂ z_minus =
        ∑' i : {i : ℕ // κ < i},
          ((i.1 : ℝ) - ((κ : ℝ) + 1)) * (Real.exp (z_minus * (i.1 : ℝ)) / (i.1.factorial : ℝ)) := by
      dsimp only [N₂, D₂]
      rw [← tsum_mul_left, ← (hN₂_sum z_minus).tsum_sub
        ((summable_exp_mul_div_factorial_Ioi κ z_minus).mul_left _)]
      exact tsum_congr fun i ↦ by ring
    have he_inj : Function.Injective (fun i : {i : ℕ // κ < i} ↦ i.1 - 1) := by
      intro i j hij; dsimp only at hij; exact Subtype.ext (by have := i.2; have := j.2; omega)
    let e : {i : ℕ // κ < i} ↪ ℕ := ⟨fun i ↦ i.1 - 1, he_inj⟩
    have hdiff_le : N₂ z_minus - ((κ : ℝ) + 1) * D₂ z_minus ≤
        Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) * Real.exp 1 := by
      rw [hdiff_eq]
      let u : {i : ℕ // κ < i} → ℝ := fun i ↦
        Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) *
          ((1 : ℝ) ^ (i.1 - 1) / ((i.1 - 1).factorial : ℝ))
      have hterm : ∀ i : {i : ℕ // κ < i},
          ((i.1 : ℝ) - ((κ : ℝ) + 1)) * (Real.exp (z_minus * (i.1 : ℝ)) / (i.1.factorial : ℝ)) ≤
            u i := fun i ↦ by
        dsimp only [u]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.2) with h_eq | h_gt
        · rw [← h_eq, Nat.cast_succ, sub_self, zero_mul]; positivity
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have := i.2; omega : i.1 ≠ 0)
          have hcoeff : ((i.1 : ℝ) - ((κ : ℝ) + 1)) / (i.1.factorial : ℝ) ≤
              (1 : ℝ) ^ (i.1 - 1) / ((i.1 - 1).factorial : ℝ) := by
            rw [one_pow, hm, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
              ← div_div]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) κ]
          have hsub_nonneg : 0 ≤ (i.1 : ℝ) - ((κ : ℝ) + 1) := by
            have : (κ : ℝ) + 1 ≤ (i.1 : ℝ) := by
              exact_mod_cast (by have := i.2; omega : κ + 1 ≤ i.1)
            linarith
          have hexp_le : Real.exp (z_minus * (i.1 : ℝ)) ≤
              Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ hz_minus_le0)
            exact_mod_cast (by omega : κ + 2 ≤ i.1)
          calc ((i.1 : ℝ) - ((κ : ℝ) + 1)) * (Real.exp (z_minus * (i.1 : ℝ)) / (i.1.factorial : ℝ))
              = Real.exp (z_minus * (i.1 : ℝ)) *
                  (((i.1 : ℝ) - ((κ : ℝ) + 1)) / (i.1.factorial : ℝ)) := by ring
            _ ≤ Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) *
                  ((1 : ℝ) ^ (i.1 - 1) / ((i.1 - 1).factorial : ℝ)) :=
                mul_le_mul hexp_le hcoeff (div_nonneg hsub_nonneg (Nat.cast_nonneg _))
                  (Real.exp_pos _).le
      have hu_sum : Summable u :=
        ((Real.summable_pow_div_factorial 1).comp_injective e.injective).mul_left _
      have hdiff_sum : Summable fun i : {i : ℕ // κ < i} ↦
          ((i.1 : ℝ) - ((κ : ℝ) + 1)) * (Real.exp (z_minus * (i.1 : ℝ)) / (i.1.factorial : ℝ)) :=
        Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (by
          have : (κ : ℝ) + 1 ≤ (i.1 : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt i.2 : κ + 1 ≤ i.1)
          linarith) (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))) hterm hu_sum
      calc ∑' i : {i : ℕ // κ < i},
            ((i.1 : ℝ) - ((κ : ℝ) + 1)) * (Real.exp (z_minus * (i.1 : ℝ)) / (i.1.factorial : ℝ))
          ≤ ∑' i : {i : ℕ // κ < i}, u i := hdiff_sum.tsum_le_tsum hterm hu_sum
        _ = Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) *
              ∑' i : {i : ℕ // κ < i}, (1 : ℝ) ^ (e i) / ((e i).factorial : ℝ) := tsum_mul_left
        _ ≤ Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) *
              ∑' m : ℕ, (1 : ℝ) ^ m / (m.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj (Real.summable_pow_div_factorial 1)
              (fun _ ↦ by positivity) e.injective) (Real.exp_pos _).le
        _ = Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) * Real.exp 1 := by
            rw [tsum_pow_div_factorial 1]
    have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
    have hEz : Real.exp z_minus < (x - ((κ : ℝ) + 1)) / C₁ :=
      (Real.exp_le_exp.mpr (min_le_right _ _)).trans_lt
        ((Real.exp_lt_exp.mpr (by linarith)).trans_eq
          (Real.exp_log (div_pos (sub_pos.mpr hx) hC₁_pos)))
    have hquot : (Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) * Real.exp 1) /
        (Real.exp (z_minus * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ)) =
        C₁ * Real.exp z_minus := by
      have hpow : z_minus * ((κ + 2 : ℕ) : ℝ) = z_minus * ((κ + 1 : ℕ) : ℝ) + z_minus := by
        push_cast; ring
      rw [hpow, Real.exp_add]; dsimp only [C₁]
      have h1 : Real.exp (z_minus * ((κ + 1 : ℕ) : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have h2 : (((κ + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    have hgap : g₂ z_minus - ((κ : ℝ) + 1) < x - ((κ : ℝ) + 1) := by
      calc g₂ z_minus - ((κ : ℝ) + 1) = (N₂ z_minus - ((κ : ℝ) + 1) * D₂ z_minus) / D₂ z_minus := by
            dsimp only [g₂]; field_simp
        _ ≤ (Real.exp (z_minus * ((κ + 2 : ℕ) : ℝ)) * Real.exp 1) /
              (Real.exp (z_minus * ((κ + 1 : ℕ) : ℝ)) / ((κ + 1).factorial : ℝ)) :=
            div_le_div₀ (by positivity) hdiff_le
              (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos (κ + 1)))) hD_ge
        _ = C₁ * Real.exp z_minus := hquot
        _ < C₁ * ((x - ((κ : ℝ) + 1)) / C₁) := mul_lt_mul_of_pos_left hEz hC₁_pos
        _ = x - ((κ : ℝ) + 1) := mul_div_cancel₀ _ hC₁_pos.ne'
    linarith
  let z_plus : ℝ := max 1 (Real.log ((κ : ℝ) + x + 1))
  have hz_plus_ge1 : 1 ≤ z_plus := le_max_left _ _
  have hg₂_plus : x < g₂ z_plus := by
    have hD_pos : 0 < D₂ z_plus := tsum_exp_mul_div_factorial_Ioi_pos κ z_plus
    have htot_exp : (∑' k : ℕ, Real.exp (z_plus * (k : ℝ)) / (k.factorial : ℝ)) =
        Real.exp (Real.exp z_plus) := by
      rw [← tsum_pow_div_factorial (Real.exp z_plus)]
      exact tsum_congr fun k ↦ by rw [← Real.exp_nat_mul, mul_comm]
    have hD_le : D₂ z_plus ≤ Real.exp (Real.exp z_plus) :=
      (Summable.tsum_subtype_le (fun k : ℕ ↦ Real.exp (z_plus * (k : ℝ)) / (k.factorial : ℝ))
        {k : ℕ | κ < k} (fun _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (summable_exp_mul_div_factorial z_plus)).trans_eq htot_exp
    have hN_tot : (∑' k : ℕ, (k : ℝ) * (Real.exp (z_plus * (k : ℝ)) / (k.factorial : ℝ))) =
        Real.exp z_plus * Real.exp (Real.exp z_plus) := by
      rw [← (summable_nat_mul_exp_div_factorial z_plus).sum_add_tsum_nat_add 1]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_add]
      have hterm : ∀ m : ℕ,
          ((m + 1 : ℕ) : ℝ) * (Real.exp (z_plus * ((m + 1 : ℕ) : ℝ)) / ((m + 1).factorial : ℝ)) =
            Real.exp z_plus * ((Real.exp z_plus) ^ m / (m.factorial : ℝ)) := fun m ↦ by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← Real.exp_nat_mul, mul_comm (m : ℝ),
          ← mul_div_assoc (Real.exp z_plus), ← Real.exp_add]
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hpow : z_plus + z_plus * (m : ℝ) = z_plus * ((m : ℝ) + 1) := by ring
        rw [hpow, ← mul_div_assoc, mul_div_mul_left _ _ hm1]
      simp_rw [hterm, tsum_mul_left, tsum_pow_div_factorial (Real.exp z_plus)]
    have hN_split : N₂ z_plus +
        ∑ i ∈ Finset.Iic κ, (i : ℝ) * (Real.exp (z_plus * (i : ℝ)) / (i.factorial : ℝ)) =
        Real.exp z_plus * Real.exp (Real.exp z_plus) := by
      have hsp := (summable_nat_mul_exp_div_factorial z_plus).sum_add_tsum_compl
        (s := Finset.Iic κ)
      let e : {k : ℕ // κ < k} ≃ ↑(Finset.Iic κ : Set ℕ)ᶜ :=
        Equiv.subtypeEquivRight fun k ↦ by simp
      have heq : (∑' k : ↑(Finset.Iic κ : Set ℕ)ᶜ,
          (k.1 : ℝ) * (Real.exp (z_plus * (k.1 : ℝ)) / (k.1.factorial : ℝ))) = N₂ z_plus :=
        (e.tsum_eq fun k : ↑(Finset.Iic κ : Set ℕ)ᶜ ↦
          (k.1 : ℝ) * (Real.exp (z_plus * (k.1 : ℝ)) / (k.1.factorial : ℝ))).symm
      rw [heq, hN_tot] at hsp; linarith
    have hN_low_le : ∑ i ∈ Finset.Iic κ,
        (i : ℝ) * (Real.exp (z_plus * (i : ℝ)) / (i.factorial : ℝ)) ≤
        (κ : ℝ) * Real.exp (Real.exp z_plus) := by
      calc ∑ i ∈ Finset.Iic κ, (i : ℝ) * (Real.exp (z_plus * (i : ℝ)) / (i.factorial : ℝ))
          ≤ ∑ i ∈ Finset.Iic κ, (κ : ℝ) * (Real.exp (z_plus * (i : ℝ)) / (i.factorial : ℝ)) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.mem_Iic.mp hi))
              (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        _ = (κ : ℝ) * ∑ i ∈ Finset.Iic κ, Real.exp (z_plus * (i : ℝ)) / (i.factorial : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (κ : ℝ) * Real.exp (Real.exp z_plus) := mul_le_mul_of_nonneg_left
            (((summable_exp_mul_div_factorial z_plus).sum_le_tsum (Finset.Iic κ)
              fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)).trans htot_exp.le)
            (Nat.cast_nonneg _)
    have hEz : (κ : ℝ) + x < Real.exp z_plus :=
      (by linarith : (κ : ℝ) + x < (κ : ℝ) + x + 1).trans_le
        ((Real.exp_log (by linarith [Nat.cast_nonneg (α := ℝ) κ])).symm.trans_le
          (Real.exp_le_exp.mpr (le_max_right _ _)))
    have hprod : x * D₂ z_plus < N₂ z_plus := by
      have h1 : x * D₂ z_plus ≤ x * Real.exp (Real.exp z_plus) :=
        mul_le_mul_of_nonneg_left hD_le (by linarith [Nat.cast_nonneg (α := ℝ) κ])
      have h2 : x * Real.exp (Real.exp z_plus) <
          (Real.exp z_plus - (κ : ℝ)) * Real.exp (Real.exp z_plus) :=
        mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      linarith
    exact (lt_div_iff₀ hD_pos).mpr hprod
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (hz_minus_le0.trans (by linarith))
    hg₂_cont.continuousOn ⟨hg₂_minus.le, hg₂_plus.le⟩
  exact ⟨z, hz⟩

/-- Exact KL divergence formula for an exponentially tilted distribution supported on `S` against
the conditioned Poisson measure `Poi(b p)[|S]`. -/
theorem klDiv_tilted_cond_poisson_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    (S : Set ℕ) (hS : MeasurableSet S)
    (hπS : 0 < (poissonMeasure (Real.toNNReal (b * p))).real S)
    (z x D : ℝ) (hD : 0 < D)
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hwsum : HasSum w 1)
    (hw_mem : ∀ k ∈ S, w k = (Real.exp (z * (k : ℝ)) / (k.factorial : ℝ)) / D)
    (hw_not : ∀ k ∉ S, w k = 0)
    (hint_x : Summable fun k : ℕ ↦ (k : ℝ) * w k)
    (hx_eq : (∑' k : ℕ, (k : ℝ) * w k) = x)
    (hInt : ∫ k : ℕ, Real.exp ((z - Real.log (b * p)) * (k : ℝ))
      ∂((poissonMeasure (Real.toNNReal (b * p)))[|S]) =
      Real.exp (-(b * p)) / (poissonMeasure (Real.toNNReal (b * p))).real S * D) :
    let μ := discreteProbMeasure w hw0 hwsum
    (μ : Measure ℕ) Sᶜ = 0 ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
      (∫ k : ℕ, (k : ℝ) ∂(μ : Measure ℕ)) = x ∧
      klDiv (μ : Measure ℕ) ((poissonMeasure (Real.toNNReal (b * p)))[|S]) =
        ENNReal.ofReal (x * (z - Real.log (b * p)) -
          Real.log (∫ k : ℕ, Real.exp ((z - Real.log (b * p)) * (k : ℝ))
            ∂((poissonMeasure (Real.toNNReal (b * p)))[|S]))) := by
  intro μ
  have hμ_sing : ∀ k : ℕ, (μ : Measure ℕ).real {k} = w k :=
    fun k ↦ discreteProbMeasure_real_singleton w hw0 hwsum k
  have hα : 0 < b * p := mul_pos hb hp
  let π := poissonMeasure (Real.toNNReal (b * p))
  let πS := π[|S]
  have hπS_prob : IsProbabilityMeasure πS := ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
    have : π.real S = 0 := by simp [Measure.real, h0]
    linarith
  have hπS_pos : ∀ k ∈ S, πS {k} ≠ 0 := fun k hk ↦ by
    have hpos_real : 0 < πS.real {k} := by
      rw [cond_real_singleton_of_mem hk, poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le]
      exact div_pos (div_pos (mul_pos (Real.exp_pos _) (pow_pos hα k))
        (Nat.cast_pos.mpr (Nat.factorial_pos k))) hπS
    intro h0; simp [Measure.real, h0] at hpos_real
  have hsupp : (μ : Measure ℕ) Sᶜ = 0 := by
    rw [← Measure.sum_smul_dirac (μ : Measure ℕ), Measure.sum_apply _ hS.compl, tsum_eq_zero_iff]
    intro k; by_cases hk : k ∈ S
    · simp [Set.notMem_compl_iff.mpr hk]
    · have hwk : (μ : Measure ℕ) {k} = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ {k}), ← Measure.real,
          hμ_sing k, hw_not k hk, ENNReal.ofReal_zero]
      simp [hwk]
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) := by
    refine nat_integrable_of_nonneg _ (fun _ ↦ Nat.cast_nonneg _) ?_
    simp_rw [hμ_sing]; exact hint_x
  have hmean : (∫ k : ℕ, (k : ℝ) ∂(μ : Measure ℕ)) = x := by
    rw [nat_integral_eq_tsum _ hint]; simp_rw [hμ_sing]; exact hx_eq
  refine ⟨hsupp, hint, hmean, ?_⟩
  let y := z - Real.log (b * p)
  rw [klDiv_nat_eq_tsum_of_support (μ : Measure ℕ) πS S
    (fun k hk ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ {k}), ← Measure.real,
        hμ_sing k, hw_not k hk, ENNReal.ofReal_zero])
    (fun k hk ↦ by simp [πS, ProbabilityTheory.cond,
      Measure.restrict_apply (measurableSet_singleton k), Set.singleton_inter_eq_empty.mpr hk])
    hπS_pos]
  have hratio : ∀ k : S,
      (μ : Measure ℕ).real {k.1} / πS.real {k.1} =
        Real.exp (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) := fun k ↦ by
    rw [hμ_sing k.1, hw_mem k.1 k.2, cond_real_singleton_of_mem k.2,
      poissonMeasure_real_singleton, Real.coe_toNNReal _ hα.le, hInt,
      Real.exp_sub, Real.exp_log (mul_pos (div_pos (Real.exp_pos _) hπS) hD)]
    dsimp only [y, π, πS]
    rw [sub_mul, Real.exp_sub, mul_comm (Real.log (b * p)), Real.exp_nat_mul, Real.exp_log hα]
    have hpow : (b * p) ^ k.1 ≠ 0 := pow_ne_zero k.1 hα.ne'
    have hfac : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
    have hD_ne : D ≠ 0 := hD.ne'; have hπS_ne : π.real S ≠ 0 := hπS.ne'
    field_simp
  have hkl_val : ∀ k : S,
      klFun ((μ : Measure ℕ).real {k.1} / πS.real {k.1}) * πS.real {k.1} =
        (μ : Measure ℕ).real {k.1} *
          (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) +
          πS.real {k.1} - (μ : Measure ℕ).real {k.1} := fun k ↦ by
    have hrat := hratio k
    rw [hrat, klFun_apply, Real.log_exp]
    have hπk_ne : πS.real {k.1} ≠ 0 :=
      (ENNReal.toReal_pos (hπS_pos k.1 k.2) (measure_ne_top πS {k.1})).ne'
    have hdiv_eq : Real.exp (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) *
        πS.real {k.1} = (μ : Measure ℕ).real {k.1} := by
      rw [← hrat, div_mul_cancel₀ _ hπk_ne]
    calc (Real.exp (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) *
            (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) + 1 -
          Real.exp (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS))) *
          πS.real {k.1}
        = (Real.exp (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) *
            πS.real {k.1}) * (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) +
          πS.real {k.1} -
          Real.exp (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) *
            πS.real {k.1} := by ring
      _ = (μ : Measure ℕ).real {k.1} *
            (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) +
            πS.real {k.1} - (μ : Measure ℕ).real {k.1} := by
          rw [hdiv_eq]
  have hterm_eq : ∀ k : S,
      ENNReal.ofReal (klFun ((μ : Measure ℕ).real {k.1} / πS.real {k.1})) * πS {k.1} =
        ENNReal.ofReal ((μ : Measure ℕ).real {k.1} *
          (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) +
          πS.real {k.1} - (μ : Measure ℕ).real {k.1}) := fun k ↦ by
    rw [show πS {k.1} = ENNReal.ofReal (πS.real {k.1}) from
        (ENNReal.ofReal_toReal (measure_ne_top πS {k.1})).symm,
      ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))]
    exact congrArg ENNReal.ofReal (hkl_val k)
  simp_rw [hterm_eq]
  have h1_sub : Summable fun k : S ↦ y * ((k.1 : ℝ) * (μ : Measure ℕ).real {k.1}) := by
    simp_rw [hμ_sing]
    exact (hint_x.subtype (fun k : ℕ ↦ k ∈ S)).mul_left y
  have h2_sub : Summable fun k : S ↦
      (μ : Measure ℕ).real {k.1} * Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS) := by
    simp_rw [hμ_sing]
    exact (hwsum.summable.subtype (fun k : ℕ ↦ k ∈ S)).mul_right _
  have hπS_tot : (∑' k : ℕ, πS {k}) = 1 := calc
    (∑' k : ℕ, πS {k}) = ∑' k : ℕ, (1 : ℝ≥0∞) * πS {k} := by simp
    _ = ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂πS := (lintegral_countable' _).symm
    _ = 1 := by rw [lintegral_one, measure_univ]
  have h3_sub : Summable fun k : S ↦ πS.real {k.1} := by
    have hne_top : (∑' k : S, πS {k.1}) ≠ ∞ := by
      have hle : (∑' k : S, πS {k.1}) ≤ ∑' k : ℕ, πS {k} :=
        tsum_comp_le_tsum_of_injective Subtype.val_injective (fun k : ℕ ↦ πS {k})
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq hπS_tot)
    exact ENNReal.summable_toReal hne_top
  have h4_sub : Summable fun k : S ↦ (μ : Measure ℕ).real {k.1} := by
    simp_rw [hμ_sing]; exact hwsum.summable.subtype (fun k : ℕ ↦ k ∈ S)
  have hrew : (fun k : S ↦ (μ : Measure ℕ).real {k.1} *
      (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) +
      πS.real {k.1} - (μ : Measure ℕ).real {k.1}) =
      fun k : S ↦ y * ((k.1 : ℝ) * (μ : Measure ℕ).real {k.1}) -
        (μ : Measure ℕ).real {k.1} * Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS) +
        πS.real {k.1} - (μ : Measure ℕ).real {k.1} := by
    ext k; ring
  have hnonneg_term : ∀ k : S, 0 ≤ (μ : Measure ℕ).real {k.1} *
      (y * (k.1 : ℝ) - Real.log (∫ j : ℕ, Real.exp (y * (j : ℝ)) ∂πS)) +
      πS.real {k.1} - (μ : Measure ℕ).real {k.1} := fun k ↦ by
    rw [← hkl_val k]
    exact mul_nonneg (klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))
      measureReal_nonneg
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg_term
    (by rw [hrew]; exact ((h1_sub.sub h2_sub).add h3_sub).sub h4_sub)]
  congr 1
  have hmean_sub : (∑' k : S, (k.1 : ℝ) * (μ : Measure ℕ).real {k.1}) = x := by
    rw [← hmean, nat_integral_eq_tsum _ hint]
    exact tsum_subtype_eq_of_support_subset
      (f := fun k : ℕ ↦ (k : ℝ) * (μ : Measure ℕ).real {k}) (s := S)
      fun k hk ↦ by_contra fun hnk ↦ by
        simp only [Function.mem_support, ne_eq] at hk
        rw [hμ_sing k, hw_not k hnk, mul_zero] at hk; exact hk rfl
  have hprob_sub : (∑' k : S, (μ : Measure ℕ).real {k.1}) = 1 := by
    simp_rw [hμ_sing]
    rw [tsum_subtype_eq_of_support_subset (f := w) (s := S) fun k hk ↦ by_contra fun hnk ↦
      hk (hw_not k hnk)]
    exact hwsum.tsum_eq
  have hπS_sub : (∑' k : S, πS.real {k.1}) = 1 := by
    have hofReal : ENNReal.ofReal (∑' k : S, πS.real {k.1}) = ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (f := fun k : S ↦ πS.real {k.1})
        (fun _ ↦ measureReal_nonneg) h3_sub, ENNReal.ofReal_one]
      have h1 : (fun k : S ↦ ENNReal.ofReal (πS.real {k.1})) = fun k : S ↦ πS {k.1} := by
        ext k; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top πS {k.1})]
      rw [h1, tsum_subtype_eq_of_support_subset (f := fun k : ℕ ↦ πS {k}) (s := S)
        (fun k hk ↦ by_contra fun hnk ↦ by
          simp [πS, ProbabilityTheory.cond, Set.singleton_inter_eq_empty.mpr hnk] at hk),
        hπS_tot]
    have htoReal := congrArg ENNReal.toReal hofReal
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at htoReal
    exact htoReal.trans (ENNReal.toReal_ofReal zero_le_one)
  rw [hrew, ((h1_sub.sub h2_sub).add h3_sub).tsum_sub h4_sub,
    (h1_sub.sub h2_sub).tsum_add h3_sub, h1_sub.tsum_sub h2_sub,
    tsum_mul_left, tsum_mul_right, hmean_sub, hprob_sub, hπS_sub]; ring

/-- Conversion between `EReal` supremum `.toReal` and `ℝ` supremum for bounded-above maps. -/
theorem ereal_sSup_toReal_eq {f : ℝ → ℝ} (hbdd : BddAbove (f '' Set.univ)) :
    (sSup ((fun z : ℝ ↦ (f z : EReal)) '' Set.univ)).toReal = sSup (f '' Set.univ) := by
  obtain ⟨M, hM⟩ := hbdd
  set S := sSup ((fun z : ℝ ↦ (f z : EReal)) '' Set.univ)
  have hS : (S.toReal : EReal) = S := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (sSup_le fun _ ⟨z, _, hz⟩ ↦ hz ▸ EReal.coe_le_coe_iff.mpr (hM ⟨z, trivial, rfl⟩)))
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot (f 0)) (le_sSup ⟨0, trivial, rfl⟩))
  refine le_antisymm ?_ ?_
  · rw [← EReal.coe_le_coe_iff, hS]
    exact sSup_le fun _ ⟨z, _, hz⟩ ↦
      hz ▸ EReal.coe_le_coe_iff.mpr (le_csSup ⟨M, hM⟩ ⟨z, trivial, rfl⟩)
  · refine csSup_le ⟨f 0, 0, trivial, rfl⟩ ?_; rintro _ ⟨z, _, rfl⟩
    rw [← EReal.coe_le_coe_iff, hS]; exact le_sSup ⟨z, trivial, rfl⟩

/-- Upper boundedness of the supremand defining `alohaRateIBLower κ x` for `x ∈ [0, κ]`. -/
theorem bddAbove_rateIBLower (κ : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hxκ : x ≤ (κ : ℝ)) :
    BddAbove ((fun z : ℝ ↦ x * z -
      Real.log (∑ i ∈ Finset.Iic κ, Real.exp (z * (i : ℝ)) / (i.factorial : ℝ))) '' Set.univ) :=
  ⟨Real.log (κ.factorial : ℝ), fun _ ⟨z, _, hz⟩ ↦ hz ▸ rateIBLower_le_log_factorial κ hx₀ hxκ z⟩

/-- Upper boundedness of the supremand defining `alohaRateIBUpper κ x` for `κ + 1 ≤ x`. -/
theorem bddAbove_rateIBUpper (κ : ℕ) {x : ℝ} (hx : (κ : ℝ) + 1 ≤ x) :
    BddAbove ((fun z : ℝ ↦ x * z -
      Real.log (∑' i : {i : ℕ // κ < i},
        Real.exp (z * (i.1 : ℝ)) / (i.1.factorial : ℝ))) '' Set.univ) := by
  let m := ⌊x⌋₊ + 1
  have hm_gt : x < (m : ℝ) := by dsimp only [m]; push_cast; exact Nat.lt_floor_add_one x
  have hm_κ : κ < m :=
    Nat.lt_of_succ_lt (by exact_mod_cast (by linarith : (κ : ℝ) + 1 < (m : ℝ)))
  refine ⟨max (Real.log ((κ + 1).factorial : ℝ)) (Real.log (m.factorial : ℝ)), ?_⟩
  rintro _ ⟨z, _, rfl⟩
  by_cases hz0 : z ≤ 0
  · have hlog := Real.log_le_log
      (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos (κ + 1))))
      ((summable_exp_mul_div_factorial_Ioi κ z).le_tsum ⟨κ + 1, Nat.lt_succ_self κ⟩
        fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (κ + 1))),
      Real.log_exp, Nat.cast_add, Nat.cast_one] at hlog
    have hxz : x * z ≤ ((κ : ℝ) + 1) * z := mul_le_mul_of_nonpos_right hx hz0
    dsimp only
    linarith [le_max_left (Real.log ((κ + 1).factorial : ℝ)) (Real.log (m.factorial : ℝ))]
  · push Not at hz0
    have hlog := Real.log_le_log
      (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      ((summable_exp_mul_div_factorial_Ioi κ z).le_tsum ⟨m, hm_κ⟩
        fun _ _ ↦ div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    rw [Real.log_div (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
      Real.log_exp] at hlog
    have hxz : x * z ≤ (m : ℝ) * z := mul_le_mul_of_nonneg_right hm_gt.le hz0.le
    dsimp only
    linarith [le_max_right (Real.log ((κ + 1).factorial : ℝ)) (Real.log (m.factorial : ℝ))]

/-- Explicit `.toReal` shift evaluation of `alohaCramerRateIBLower` on `[0, κ]`. -/
theorem alohaCramerRateIBLower_toReal_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {x : ℝ} (hx₀ : 0 ≤ x) (hxκ : x ≤ (κ : ℝ)) :
    (alohaCramerRateIBLower b p κ x).toReal = b * p - x * Real.log (b * p) +
      Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ)) +
      (alohaRateIBLower κ x).toReal := by
  have _ : IsProbabilityMeasure (alohaCondPoissonLower b p κ) :=
    isProbabilityMeasure_alohaCondPoissonLower hb hp κ
  have hInt0 := integral_exp_alohaCondPoissonLower hb hp κ (Real.log (b * p))
  simp only [sub_self, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hInt0
  have hlog0 := congrArg Real.log hInt0
  rw [Real.log_one, Real.log_mul (div_ne_zero (Real.exp_pos _).ne'
    (poissonMeasure_real_Iic_pos (mul_pos hb hp).le κ).ne')
    (sum_exp_mul_div_factorial_Iic_pos κ _).ne',
    Real.log_div (Real.exp_pos _).ne' (poissonMeasure_real_Iic_pos (mul_pos hb hp).le κ).ne',
    Real.log_exp] at hlog0
  have hfbdd := bddAbove_rateIBLower κ hx₀ hxκ
  have hle := le_csSup hfbdd ⟨Real.log (b * p), trivial, rfl⟩
  dsimp only at hle
  rw [alohaCramerRateIBLower_eq_ofReal_shift hb hp κ hx₀ hxκ, ENNReal.toReal_ofReal]
  rw [alohaRateIBLower_def, ereal_sSup_toReal_eq hfbdd]; linarith

/-- Explicit `.toReal` shift evaluation of `alohaCramerRateIBUpper` on `[κ + 1, ∞)`. -/
theorem alohaCramerRateIBUpper_toReal_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ)
    {x : ℝ} (hx : (κ : ℝ) + 1 ≤ x) :
    (alohaCramerRateIBUpper b p κ x).toReal = b * p - x * Real.log (b * p) +
      Real.log ((poissonMeasure (Real.toNNReal (b * p))).real (Set.Ioi κ)) +
      (alohaRateIBUpper κ x).toReal := by
  have _ : IsProbabilityMeasure (alohaCondPoissonUpper b p κ) :=
    isProbabilityMeasure_alohaCondPoissonUpper hb hp κ
  have hInt0 := integral_exp_alohaCondPoissonUpper hb hp κ (Real.log (b * p))
  simp only [sub_self, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hInt0
  have hlog0 := congrArg Real.log hInt0
  rw [Real.log_one, Real.log_mul (div_ne_zero (Real.exp_pos _).ne'
    (poissonMeasure_real_Ioi_pos (mul_pos hb hp) κ).ne')
    (tsum_exp_mul_div_factorial_Ioi_pos κ _).ne',
    Real.log_div (Real.exp_pos _).ne' (poissonMeasure_real_Ioi_pos (mul_pos hb hp) κ).ne',
    Real.log_exp] at hlog0
  have hfbdd := bddAbove_rateIBUpper κ hx
  have hle := le_csSup hfbdd ⟨Real.log (b * p), trivial, rfl⟩
  dsimp only at hle
  rw [alohaCramerRateIBUpper_eq_ofReal_shift hb hp κ hx, ENNReal.toReal_ofReal]
  rw [alohaRateIBUpper_def, ereal_sSup_toReal_eq hfbdd]; linarith

end VariationalEquivalence

end Papers.arxiv_2301_08180
