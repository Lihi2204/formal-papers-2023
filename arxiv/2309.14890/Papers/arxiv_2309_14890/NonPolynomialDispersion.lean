module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2309_14890.GeneralDispersion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymptotically Polynomial Dispersion and Linearized Boussinesq (Section 3.4, Part 1)

Formalizes Section 3.4 Case 1 and the linearized Boussinesq analysis of `arXiv:2309.14890`
(`fkoqy.tex:1009-1075`):
1. Case 1 ($\sqrt{\varphi(k)} = P(k) + O(k^{-1})$): cosine difference estimate `(3.29)`
   (`nonPoly_cos_diff_norm_le`), velocity decomposition `nonPolyII - polyLeadII =`
   `II^{(1)} + II^{(2)} + II^{(3)}` (`nonPoly_II_part1_norm_le`, `nonPoly_II_part2_norm_le`,
   `nonPoly_II_part3_norm_le`, `nonPoly_II_sub_polyLeadII_norm_le`), and the denominator note for
   `fkoqy.tex:1030` (`fkoqy_1030_intermediate_denom_note`).
2. Linearized Boussinesq equation (`\label{bs}`, `fkoqy.tex:1042-1047`): `boussinesqFreq`,
   `boussinesqAbsFreq`, two-term $O(k^{-2})$ expansion (`boussinesq_two_term_asymptotics`),
   leading remainder limit $\sqrt{3}/2$ (`boussinesq_sub_leading_tendsto`), non-$O(k^{-1})$ proof
   (`boussinesq_not_isBigO_inv`), phase-shifted cosine bound (`boussinesq_cos_phase_shift`), and
   Boussinesq cosine/velocity approximation (`boussinesq_case1_approximation`).

## Source notes

1. `fkoqy.tex:1030`: prints $\varphi(k)$ instead of $\sqrt{\varphi(k)}$ in the denominator of the
   $O(k^{-(2N+2)})$ bound for $\mathrm{II}^{(1)}$ (`fkoqy_1030_intermediate_denom_note`).
2. `fkoqy.tex:1042-1047`: for $k > 0$, $k\sqrt{\frac{1}{3} k^2 + 1} = \frac{1}{\sqrt{3}} k^2 +
   \frac{\sqrt{3}}{2} + O(k^{-2})$, so the remainder against $\frac{1}{\sqrt{3}} k^2$ converges to
   $\frac{\sqrt{3}}{2} \neq 0$ rather than $O(k^{-1})$ (`boussinesq_two_term_asymptotics`,
   `boussinesq_not_isBigO_inv`), while the phase-shifted polynomial $\frac{1}{\sqrt{3}} k^2 +
   \frac{\sqrt{3}}{2}$ matches $|k|\sqrt{\frac{1}{3} k^2 + 1}$ to $O(k^{-2})$ for all $k \neq 0$
   (`boussinesq_case1_approximation`). All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

/-! ### 0. Shared Asymptotic and Summability Helpers -/

private lemma natAbs_cast_eq_abs_np (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

private lemma norm_cexp_I_mul_np (k : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma summable_inv_natAbs_pow_np {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m) := by
  refine (Real.summable_one_div_int_pow.mpr one_lt_two).of_nonneg_of_le
    (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    rw [natAbs_cast_eq_abs_np]
    calc
      1 / |(k : ℝ)| ^ m ≤ 1 / |(k : ℝ)| ^ 2 :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by rwa [← natAbs_cast_eq_abs_np]) hm)
      _ = 1 / (k : ℝ) ^ 2 := by rw [sq_abs]

private lemma one_le_tsum_inv_natAbs_pow_np {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m := by
  have hs := summable_inv_natAbs_pow_np hm
  have h1 := Summable.le_tsum hs (1 : ℤ) fun k _ ↦ by split_ifs <;> positivity
  simpa using h1

private lemma tsum_inv_natAbs_pow_anti {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm : m₁ ≤ m₂) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m₂) ≤
      ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m₁ := by
  refine (summable_inv_natAbs_pow_np (le_trans hm₁ hm)).tsum_le_tsum (fun k ↦ ?_)
    (summable_inv_natAbs_pow_np hm₁)
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk1 hm)

private lemma polynomial_eval_sub_leading_le_np (P : Polynomial ℝ) {k : ℤ} (hk : k ≠ 0) :
    |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| ≤
      (∑ m ∈ Finset.range P.natDegree, |P.coeff m|) * (k.natAbs : ℝ) ^ (P.natDegree - 1) := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← natAbs_cast_eq_abs_np]; exact_mod_cast Int.natAbs_pos.mpr hk
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff,
    add_sub_cancel_right]
  calc
    |∑ m ∈ Finset.range P.natDegree, P.coeff m * (k : ℝ) ^ m|
      ≤ ∑ m ∈ Finset.range P.natDegree, |P.coeff m * (k : ℝ) ^ m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range P.natDegree, |P.coeff m| * (k.natAbs : ℝ) ^ (P.natDegree - 1) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [abs_mul, abs_pow, ← natAbs_cast_eq_abs_np]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by rwa [natAbs_cast_eq_abs_np]) (Nat.le_pred_of_lt
            (Finset.mem_range.mp hm))) (abs_nonneg _)
    _ = (∑ m ∈ Finset.range P.natDegree, |P.coeff m|) * (k.natAbs : ℝ) ^ (P.natDegree - 1) :=
        (Finset.sum_mul _ _ _).symm

private lemma exists_bound_polynomial_eval_np (P : Polynomial ℝ) (hN : 1 ≤ P.natDegree) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℤ, K ≤ k.natAbs →
      (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree ≤ |P.eval (k : ℝ)| := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hc_pos : 0 < |P.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  let A : ℝ := ∑ m ∈ Finset.range P.natDegree, |P.coeff m|
  let K : ℕ := Nat.ceil (2 * A / |P.leadingCoeff|) + 1
  refine ⟨K, by omega, fun k hkK ↦ ?_⟩
  have hk0 : k ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hkR : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk0)
  have hK_le : 2 * A / |P.leadingCoeff| ≤ (k.natAbs : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (2 * A / |P.leadingCoeff|) ≤ k.natAbs))
  have hA_le : A ≤ (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) := by
    have h1 := (div_le_iff₀ hc_pos).mp hK_le
    linarith
  have hsub := polynomial_eval_sub_leading_le_np P hk0
  have hpow :
      (k.natAbs : ℝ) ^ P.natDegree = (k.natAbs : ℝ) ^ (P.natDegree - 1) * (k.natAbs : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have hrem : |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| ≤
      (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree := by
    calc
      |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree|
        ≤ A * (k.natAbs : ℝ) ^ (P.natDegree - 1) := hsub
      _ ≤ ((|P.leadingCoeff| / 2) * (k.natAbs : ℝ)) * (k.natAbs : ℝ) ^ (P.natDegree - 1) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree := by rw [hpow]; ring
  have hlead : |P.leadingCoeff * (k : ℝ) ^ P.natDegree| =
      |P.leadingCoeff| * (k.natAbs : ℝ) ^ P.natDegree := by
    rw [abs_mul, abs_pow, ← natAbs_cast_eq_abs_np]
  have htri := abs_sub_abs_le_abs_sub (P.leadingCoeff * (k : ℝ) ^ P.natDegree) (P.eval (k : ℝ))
  rw [abs_sub_comm, hlead] at htri
  linarith

private lemma exists_lower_bound_nonPoly {ω : ℤ → ℝ} {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree)
    {K : ℕ} {Cω : ℝ}
    (hω : ∀ k : ℤ, K ≤ k.natAbs → |ω k - P.eval (k : ℝ)| ≤ Cω / (k.natAbs : ℝ)) :
    ∃ K₁ : ℕ, 1 ≤ K₁ ∧ K ≤ K₁ ∧ ∀ k : ℤ, K₁ ≤ k.natAbs →
      (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree ≤ |P.eval (k : ℝ)| ∧
      (|P.leadingCoeff| / 4) * (k.natAbs : ℝ) ^ P.natDegree ≤ |ω k| := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hc_pos : 0 < |P.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  obtain ⟨Kp, hKp1, hKp⟩ := exists_bound_polynomial_eval_np P (by omega)
  let K₁ : ℕ := max (max K Kp) (Nat.ceil (4 * max Cω 0 / |P.leadingCoeff|) + 1)
  refine ⟨K₁, by omega, le_trans (le_max_left _ _) (le_max_left _ _), fun k hkK₁ ↦ ?_⟩
  have hk0 : k ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk0
  have hP_bd := hKp k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkK₁)
  have hω_bd := hω k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkK₁)
  have hK_le : 4 * max Cω 0 / |P.leadingCoeff| ≤ (k.natAbs : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
      Nat.ceil (4 * max Cω 0 / |P.leadingCoeff|) ≤ k.natAbs))
  have hC_le : max Cω 0 ≤ (|P.leadingCoeff| / 4) * (k.natAbs : ℝ) := by
    have h1 := (div_le_iff₀ hc_pos).mp hK_le
    linarith
  have hdiff_le : |ω k - P.eval (k : ℝ)| ≤ (|P.leadingCoeff| / 4) * (k.natAbs : ℝ) ^ P.natDegree :=
    calc
      |ω k - P.eval (k : ℝ)| ≤ Cω / (k.natAbs : ℝ) := hω_bd
      _ ≤ max Cω 0 / 1 := div_le_div₀ (le_max_right _ _) (le_max_left _ _) zero_lt_one hk1
      _ = max Cω 0 := div_one _
      _ ≤ (|P.leadingCoeff| / 4) * (k.natAbs : ℝ) := hC_le
      _ = (|P.leadingCoeff| / 4) * (k.natAbs : ℝ) ^ 1 := by rw [pow_one]
      _ ≤ (|P.leadingCoeff| / 4) * (k.natAbs : ℝ) ^ P.natDegree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by omega)) (by positivity)
  have htri := abs_sub_abs_le_abs_sub (P.eval (k : ℝ)) (ω k)
  rw [abs_sub_comm] at htri
  exact ⟨hP_bd, by linarith⟩

private lemma summable_fourier_div_bound_np {a : ℤ → ℂ} {C : ℝ}
    (ha : ∀ k : ℤ, k ≠ 0 → ‖a k‖ ≤ C / (k.natAbs : ℝ)) {m : ℕ} (hm : 1 ≤ m)
    {d : ℤ → ℝ} {c : ℝ} (hc : 0 < c) (K : ℕ)
    (hd : ∀ k : ℤ, K ≤ k.natAbs → c * (k.natAbs : ℝ) ^ m ≤ |d k|)
    (s : ℤ → ℝ) (hs : ∀ k : ℤ, |s k| ≤ 1) (x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 ∨ d k = 0 then (0 : ℂ) else
      a k * (s k : ℂ) / (d k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  let K' : ℕ := max K 1
  let B : ℝ := max (max C 0 / c)
    ((Finset.Icc (-(K' : ℤ)) K').sup' ⟨0, by simp⟩ fun k ↦
      if k = 0 ∨ d k = 0 then 0 else (‖a k‖ / |d k|) * (k.natAbs : ℝ) ^ (m + 1))
  have hB : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  refine Summable.of_norm_bounded ((summable_inv_natAbs_pow_np (m := 2) le_rfl).mul_left B)
    fun k ↦ ?_
  by_cases h0 : k = 0 ∨ d k = 0
  · simp only [h0, ↓reduceIte, norm_zero]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, mul_zero, le_rfl]
    · simp only [hk, ↓reduceIte]; positivity
  · push Not at h0
    have hk : k ≠ 0 := h0.1
    have hdk : d k ≠ 0 := h0.2
    simp only [hk, hdk, or_self, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, norm_cexp_I_mul_np, mul_one]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    have hnum : ‖a k‖ * |s k| / |d k| ≤ ‖a k‖ / |d k| :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hs k)) (abs_nonneg _)
    have hbd_k : ‖a k‖ / |d k| ≤ B / (k.natAbs : ℝ) ^ (m + 1) := by
      by_cases hkK : K' ≤ k.natAbs
      · have hd_le := hd k (le_trans (le_max_left _ _) hkK)
        have hd_pos : 0 < |d k| := abs_pos.mpr hdk
        have ha_le : ‖a k‖ ≤ max C 0 / (k.natAbs : ℝ) :=
          (ha k hk).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
        calc
          ‖a k‖ / |d k| ≤ (max C 0 / (k.natAbs : ℝ)) / (c * (k.natAbs : ℝ) ^ m) :=
            div_le_div₀ (by positivity) ha_le (by positivity) hd_le
          _ = (max C 0 / c) / (k.natAbs : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
          _ ≤ B / (k.natAbs : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hmem : k ∈ Finset.Icc (-(K' : ℤ)) K' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsup := Finset.le_sup' (f := fun j : ℤ ↦
          if j = 0 ∨ d j = 0 then 0 else (‖a j‖ / |d j|) * (j.natAbs : ℝ) ^ (m + 1)) hmem
        simp only [hk, hdk, or_self, ↓reduceIte] at hsup
        have hsupB : (‖a k‖ / |d k|) * (k.natAbs : ℝ) ^ (m + 1) ≤ B := hsup.trans (le_max_right _ _)
        exact (le_div_iff₀ (by positivity)).mpr hsupB
    calc
      ‖a k‖ * |s k| / |d k| ≤ B / (k.natAbs : ℝ) ^ (m + 1) := hnum.trans hbd_k
      _ ≤ B / (k.natAbs : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_right₀ hk1 (by omega : 2 ≤ m + 1))
      _ = B * (1 / (k.natAbs : ℝ) ^ 2) := by rw [mul_one_div]

/-! ### 1. Section 3.4 Case 1: Asymptotically Integral-Polynomial Dispersion -/

/-- $k$-th Fourier mode difference between cosine propagation with frequency $\omega(k)$ and
polynomial frequency $P(k)$ (`fkoqy.tex:1016`). -/
def nonPolyCosDiffTerm (ω : ℤ → ℝ) (P : Polynomial ℝ) (f : ℝ → ℂ) (t x : ℝ) (k : ℤ) : ℂ :=
  periodicFourierCoeff f k * (Real.cos (ω k * t) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
    periodicFourierCoeff f k * (Real.cos (P.eval (k : ℝ) * t) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem nonPolyCosDiffTerm_def :
    nonPolyCosDiffTerm =
      fun (ω : ℤ → ℝ) (P : Polynomial ℝ) (f : ℝ → ℂ) (t x : ℝ) (k : ℤ) ↦
        periodicFourierCoeff f k * (Real.cos (ω k * t) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
          periodicFourierCoeff f k * (Real.cos (P.eval (k : ℝ) * t) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

@[simp]
theorem nonPolyCosDiffTerm_apply (ω : ℤ → ℝ) (P : Polynomial ℝ) (f : ℝ → ℂ) (t x : ℝ) (k : ℤ) :
    nonPolyCosDiffTerm ω P f t x k =
      periodicFourierCoeff f k * (Real.cos (ω k * t) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
        periodicFourierCoeff f k * (Real.cos (P.eval (k : ℝ) * t) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

private lemma norm_nonPolyCosDiffTerm_eq (ω : ℤ → ℝ) (P : Polynomial ℝ) (f : ℝ → ℂ)
    (t x : ℝ) (k : ℤ) :
    ‖nonPolyCosDiffTerm ω P f t x k‖ =
      ‖periodicFourierCoeff f k‖ * |Real.cos (ω k * t) - Real.cos (P.eval (k : ℝ) * t)| := by
  have hfac : nonPolyCosDiffTerm ω P f t x k =
      periodicFourierCoeff f k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        ((Real.cos (ω k * t) - Real.cos (P.eval (k : ℝ) * t) : ℝ) : ℂ) := by
    rw [nonPolyCosDiffTerm_apply]
    push_cast
    ring
  rw [hfac, norm_mul, norm_mul, norm_cexp_I_mul_np, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Estimate `(3.29)` (`fkoqy.tex:1015-1018`)**: when
$\omega(k) = P(k) + O(k^{-1})$ as $|k| \to \infty$ and $f$ has bounded variation on $[0, 2\pi]$,
the cosine difference series is absolutely summable and its termwise sum, `tsum`, and symmetric
partial-sum differences are bounded by $C (1 + |t|) \sum_{k \neq 0} |k|^{-2}$. -/
theorem nonPoly_cos_diff_norm_le {ω : ℤ → ℝ} {P : Polynomial ℝ} {K : ℕ} {Cω : ℝ}
    (hω : ∀ k : ℤ, K ≤ k.natAbs → |ω k - P.eval (k : ℝ)| ≤ Cω / (k.natAbs : ℝ))
    {f : ℝ → ℂ} (hbv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ,
      Summable (nonPolyCosDiffTerm ω P f t x) ∧
      (∑' k : ℤ, ‖nonPolyCosDiffTerm ω P f t x k‖) ≤
        C * (1 + |t|) * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) ∧
      ‖∑' k : ℤ, nonPolyCosDiffTerm ω P f t x k‖ ≤
        C * (1 + |t|) * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) ∧
      ∀ M : ℕ,
        ‖symmFourierPartialSum (fun k ↦ periodicFourierCoeff f k * (Real.cos (ω k * t) : ℂ)) M x -
          symmFourierPartialSum
            (fun k ↦ periodicFourierCoeff f k * (Real.cos (P.eval (k : ℝ) * t) : ℂ)) M x‖ ≤
          C * (1 + |t|) * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) := by
  obtain ⟨Cf, _, hbd_f⟩ := periodicFourierCoeff_le_div_natAbs hbv
  let K' : ℕ := max K 1
  let C₀ : ℝ := 2 * ‖periodicFourierCoeff f 0‖
  let C_tail : ℝ := Cf * max Cω 0
  let C_fin : ℝ := (Finset.Icc (-(K' : ℤ)) K').sup' ⟨0, by simp⟩ fun k ↦
    if k = 0 then 0 else 2 * ‖periodicFourierCoeff f k‖ * (k.natAbs : ℝ) ^ 2
  let C₁ : ℝ := max C_tail C_fin
  let C : ℝ := C₀ + C₁
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := le_trans (by dsimp [C_tail]; positivity) (le_max_left _ _)
  have hC : 0 ≤ C := add_nonneg hC₀ hC₁
  refine ⟨C, hC, fun t x ↦ ?_⟩
  let dom₀ : ℤ → ℝ := fun k ↦ if k = 0 then C₀ * (1 + |t|) else 0
  let dom₁ : ℤ → ℝ := fun k ↦ (C₁ * (1 + |t|)) * (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2)
  let dom : ℤ → ℝ := fun k ↦ dom₀ k + dom₁ k
  have hdom₀_sum : Summable dom₀ :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun k hk ↦
      by simp [dom₀, show k ≠ 0 by simpa using hk]
  have hdom₁_sum : Summable dom₁ :=
    (summable_inv_natAbs_pow_np (m := 2) le_rfl).mul_left (C₁ * (1 + |t|))
  have hdom_sum : Summable dom := hdom₀_sum.add hdom₁_sum
  have hterm (k : ℤ) : ‖nonPolyCosDiffTerm ω P f t x k‖ ≤ dom k := by
    rw [norm_nonPolyCosDiffTerm_eq]
    by_cases hk : k = 0
    · subst hk
      have hcos2 : |Real.cos (ω 0 * t) - Real.cos (P.eval 0 * t)| ≤ 2 :=
        (abs_sub _ _).trans
          (by linarith [Real.abs_cos_le_one (ω 0 * t), Real.abs_cos_le_one (P.eval 0 * t)])
      simp only [dom, dom₀, dom₁, Int.cast_zero, ↓reduceIte, mul_zero, add_zero]
      calc
        ‖periodicFourierCoeff f 0‖ * |Real.cos (ω 0 * t) - Real.cos (P.eval 0 * t)|
          ≤ ‖periodicFourierCoeff f 0‖ * 2 :=
            mul_le_mul_of_nonneg_left hcos2 (norm_nonneg _)
        _ = C₀ * 1 := by dsimp [C₀]; ring
        _ ≤ C₀ * (1 + |t|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg t)) hC₀
    · simp only [dom, dom₀, dom₁, hk, ↓reduceIte, zero_add]
      have hkn_pos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
      by_cases hkK : K' ≤ k.natAbs
      · have hωk := hω k (le_trans (le_max_left _ _) hkK)
        have hfk := hbd_f k hk
        have hcos := Real.abs_cos_sub_cos_le (ω k * t) (P.eval (k : ℝ) * t)
        rw [← sub_mul, abs_mul] at hcos
        calc
          ‖periodicFourierCoeff f k‖ * |Real.cos (ω k * t) - Real.cos (P.eval (k : ℝ) * t)|
            ≤ (Cf / (k.natAbs : ℝ)) * ((Cω / (k.natAbs : ℝ)) * |t|) :=
              mul_le_mul hfk (hcos.trans (mul_le_mul_of_nonneg_right hωk (abs_nonneg t)))
                (abs_nonneg _) (by positivity)
          _ ≤ (Cf / (k.natAbs : ℝ)) * ((max Cω 0 / (k.natAbs : ℝ)) * (1 + |t|)) := by
              gcongr
              · exact le_max_left _ _
              · exact le_add_of_nonneg_left zero_le_one
          _ = C_tail * (1 + |t|) * (1 / (k.natAbs : ℝ) ^ 2) := by
              dsimp [C_tail]; ring
          _ ≤ C₁ * (1 + |t|) * (1 / (k.natAbs : ℝ) ^ 2) := by
              gcongr; exact le_max_left _ _
      · have hmem : k ∈ Finset.Icc (-(K' : ℤ)) K' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsup := Finset.le_sup' (f := fun j : ℤ ↦
          if j = 0 then 0 else 2 * ‖periodicFourierCoeff f j‖ * (j.natAbs : ℝ) ^ 2) hmem
        simp only [hk, ↓reduceIte] at hsup
        have hcos2 : |Real.cos (ω k * t) - Real.cos (P.eval (k : ℝ) * t)| ≤ 2 :=
          (abs_sub _ _).trans
            (by linarith [Real.abs_cos_le_one (ω k * t), Real.abs_cos_le_one (P.eval (k : ℝ) * t)])
        calc
          ‖periodicFourierCoeff f k‖ * |Real.cos (ω k * t) - Real.cos (P.eval (k : ℝ) * t)|
            ≤ ‖periodicFourierCoeff f k‖ * 2 :=
              mul_le_mul_of_nonneg_left hcos2 (norm_nonneg _)
          _ = (2 * ‖periodicFourierCoeff f k‖ * (k.natAbs : ℝ) ^ 2) *
                (1 / (k.natAbs : ℝ) ^ 2) := by
              field_simp [hkn_pos.ne']
          _ ≤ C₁ * 1 * (1 / (k.natAbs : ℝ) ^ 2) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (hsup.trans (le_max_right _ _)) (by positivity)
          _ ≤ C₁ * (1 + |t|) * (1 / (k.natAbs : ℝ) ^ 2) := by
              gcongr; exact le_add_of_nonneg_right (abs_nonneg t)
  have hs_diff : Summable (nonPolyCosDiffTerm ω P f t x) :=
    Summable.of_norm_bounded hdom_sum hterm
  have hS2 : 1 ≤ ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2 :=
    one_le_tsum_inv_natAbs_pow_np le_rfl
  have hdom₀_tsum : (∑' k : ℤ, dom₀ k) = C₀ * (1 + |t|) :=
    tsum_eq_single (0 : ℤ) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
  have hsum_bd : (∑' k : ℤ, ‖nonPolyCosDiffTerm ω P f t x k‖) ≤
      C * (1 + |t|) * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) := by
    calc
      ∑' k : ℤ, ‖nonPolyCosDiffTerm ω P f t x k‖
        ≤ ∑' k : ℤ, dom k := hs_diff.norm.tsum_le_tsum hterm hdom_sum
      _ = (∑' k : ℤ, dom₀ k) + ∑' k : ℤ, dom₁ k := hdom₀_sum.tsum_add hdom₁_sum
      _ = C₀ * (1 + |t|) + (C₁ * (1 + |t|)) *
            (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) := by
          rw [hdom₀_tsum]; dsimp only [dom₁]; rw [tsum_mul_left]
      _ ≤ (C₀ * (1 + |t|)) * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) +
            (C₁ * (1 + |t|)) *
              (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) :=
          add_le_add (le_mul_of_one_le_right (mul_nonneg hC₀ (by positivity)) hS2) le_rfl
      _ = C * (1 + |t|) * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) := by
          dsimp [C]; ring
  refine ⟨hs_diff, hsum_bd, (norm_tsum_le_tsum_norm hs_diff.norm).trans hsum_bd, fun M ↦ ?_⟩
  have hpart :
      symmFourierPartialSum (fun k ↦ periodicFourierCoeff f k * (Real.cos (ω k * t) : ℂ)) M x -
        symmFourierPartialSum
          (fun k ↦ periodicFourierCoeff f k * (Real.cos (P.eval (k : ℝ) * t) : ℂ)) M x =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, nonPolyCosDiffTerm ω P f t x k := by
    simp only [symmFourierPartialSum_apply, ← Finset.sum_sub_distrib, nonPolyCosDiffTerm_apply]
  rw [hpart]
  calc
    ‖∑ k ∈ Finset.Icc (-(M : ℤ)) M, nonPolyCosDiffTerm ω P f t x k‖
      ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖nonPolyCosDiffTerm ω P f t x k‖ := norm_sum_le _ _
    _ ≤ ∑' k : ℤ, ‖nonPolyCosDiffTerm ω P f t x k‖ :=
        hs_diff.norm.sum_le_tsum _ fun k _ ↦ norm_nonneg _
    _ ≤ C * (1 + |t|) * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) := hsum_bd

/-- Velocity series $\sum_{k \neq 0} \frac{\widehat{g}(k)}{\omega(k)} \sin(\omega(k) t) e^{i k x}$
for a general dispersion frequency $\omega(k)$ (`fkoqy.tex:1021`). -/
def nonPolyII (ω : ℤ → ℝ) (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 ∨ ω k = 0 then 0 else
    periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem nonPolyII_def :
    nonPolyII = fun (ω : ℤ → ℝ) (g : ℝ → ℂ) (t x : ℝ) ↦
      ∑' k : ℤ, if k = 0 ∨ ω k = 0 then 0 else
        periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

@[simp]
theorem nonPolyII_apply (ω : ℤ → ℝ) (g : ℝ → ℂ) (t x : ℝ) :
    nonPolyII ω g t x = ∑' k : ℤ, if k = 0 ∨ ω k = 0 then 0 else
      periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

/-- Intermediate velocity series $\sum_{k \neq 0} \frac{\widehat{g}(k)}{P(k)} \sin(\omega(k) t)
e^{i k x}$ splitting $\mathrm{II}_\omega - \mathrm{II}_P = \mathrm{II}^{(1)} + \mathrm{II}^{(2)}$
(`fkoqy.tex:1022-1023`). -/
def nonPolyMidII (ω : ℤ → ℝ) (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 ∨ P.eval (k : ℝ) = 0 then 0 else
    periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((P.eval (k : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem nonPolyMidII_def :
    nonPolyMidII = fun (ω : ℤ → ℝ) (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) ↦
      ∑' k : ℤ, if k = 0 ∨ P.eval (k : ℝ) = 0 then 0 else
        periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((P.eval (k : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

@[simp]
theorem nonPolyMidII_apply (ω : ℤ → ℝ) (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) :
    nonPolyMidII ω P g t x = ∑' k : ℤ, if k = 0 ∨ P.eval (k : ℝ) = 0 then 0 else
      periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((P.eval (k : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

theorem summable_nonPolyII_term {ω : ℤ → ℝ} {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree)
    {K : ℕ} {Cω : ℝ}
    (hω : ∀ k : ℤ, K ≤ k.natAbs → |ω k - P.eval (k : ℝ)| ≤ Cω / (k.natAbs : ℝ))
    {g : ℝ → ℂ} (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 ∨ ω k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  obtain ⟨Cg, _, hCg⟩ := periodicFourierCoeff_le_div_natAbs hbv
  obtain ⟨K₁, _, _, hbd⟩ := exists_lower_bound_nonPoly hN hω
  have hc_pos : 0 < |P.leadingCoeff| / 4 := by
    have := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0); positivity
  exact summable_fourier_div_bound_np hCg (by omega : 1 ≤ P.natDegree) hc_pos K₁
    (fun k hk ↦ (hbd k hk).2) (fun k ↦ Real.sin (ω k * t)) (fun k ↦ Real.abs_sin_le_one _) x

theorem summable_nonPolyMidII_term {ω : ℤ → ℝ} {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree)
    {g : ℝ → ℂ} (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((P.eval (k : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  obtain ⟨Cg, _, hCg⟩ := periodicFourierCoeff_le_div_natAbs hbv
  obtain ⟨Kp, _, hKp⟩ := exists_bound_polynomial_eval_np P (by omega)
  have hc_pos : 0 < |P.leadingCoeff| / 2 :=
    half_pos (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  exact summable_fourier_div_bound_np hCg (by omega : 1 ≤ P.natDegree) hc_pos Kp hKp
    (fun k ↦ Real.sin (ω k * t)) (fun k ↦ Real.abs_sin_le_one _) x

/-- **Estimate for $\mathrm{II}^{(1)}$ (`fkoqy.tex:1030`)**: replacing $\omega(k) =
\sqrt{\varphi(k)}$ in the denominator by $P(k)$ yields a uniform $O(|k|^{-(2N+2)})$ remainder. -/
theorem nonPoly_II_part1_norm_le {ω : ℤ → ℝ} {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree)
    {K : ℕ} {Cω : ℝ}
    (hω : ∀ k : ℤ, K ≤ k.natAbs → |ω k - P.eval (k : ℝ)| ≤ Cω / (k.natAbs : ℝ))
    {g : ℝ → ℂ} (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ,
      ‖nonPolyII ω g t x - nonPolyMidII ω P g t x‖ ≤
        C * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2) := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Cg, _, hbd_g⟩ := periodicFourierCoeff_le_div_natAbs hbv
  obtain ⟨K₁, _, hKK₁, hbd⟩ := exists_lower_bound_nonPoly hN hω
  let C_tail : ℝ := 8 * Cg * max Cω 0 / |P.leadingCoeff| ^ 2
  let finTerm : ℤ → ℝ := fun k ↦
    ((if k = 0 ∨ ω k = 0 then 0 else ‖periodicFourierCoeff g k‖ / |ω k|) +
      (if k = 0 ∨ P.eval (k : ℝ) = 0 then 0 else ‖periodicFourierCoeff g k‖ / |P.eval (k : ℝ)|)) *
      (k.natAbs : ℝ) ^ (2 * P.natDegree + 2)
  let C : ℝ := max C_tail ((Finset.Icc (-(K₁ : ℤ)) K₁).sup' ⟨0, by simp⟩ finTerm)
  have hC : 0 ≤ C := le_trans (by dsimp [C_tail]; positivity) (le_max_left _ _)
  refine ⟨C, hC, fun t x ↦ ?_⟩
  rw [nonPolyII_apply, nonPolyMidII_apply,
    ← (summable_nonPolyII_term hN hω hbv t x).tsum_sub (summable_nonPolyMidII_term hN hbv t x)]
  have hterm (k : ℤ) :
      ‖(if k = 0 ∨ ω k = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
        (if k = 0 ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((P.eval (k : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))‖ ≤
        C * (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2)) := by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hkn_pos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
      by_cases hkK₁ : K₁ ≤ k.natAbs
      · have hP_bd := (hbd k hkK₁).1
        have hω_bd := (hbd k hkK₁).2
        have hω_err := hω k (le_trans hKK₁ hkK₁)
        have hP_ne : P.eval (k : ℝ) ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hP_bd
          have hc_pos : 0 < |P.leadingCoeff| / 2 := half_pos (abs_pos.mpr hc0)
          linarith [mul_pos hc_pos (pow_pos hkn_pos P.natDegree)]
        have hω_ne : ω k ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hω_bd
          have hc_pos : 0 < |P.leadingCoeff| / 4 := by positivity
          linarith [mul_pos hc_pos (pow_pos hkn_pos P.natDegree)]
        simp only [hω_ne, hP_ne, or_self, ↓reduceIte]
        have hωC : ((ω k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_ne
        have hPC : ((P.eval (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP_ne
        have heq :
            periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
              periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((P.eval (k : ℝ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
              periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
                ((((P.eval (k : ℝ) : ℝ) : ℂ) - ((ω k : ℝ) : ℂ)) /
                  (((ω k : ℝ) : ℂ) * ((P.eval (k : ℝ) : ℝ) : ℂ))) := by
          field_simp [hωC, hPC]
        rw [heq, norm_mul, norm_mul, norm_mul, norm_div, norm_cexp_I_mul_np, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          show ((P.eval (k : ℝ) : ℝ) : ℂ) - ((ω k : ℝ) : ℂ) =
            ((P.eval (k : ℝ) - ω k : ℝ) : ℂ) by push_cast; rfl,
          show ((ω k : ℝ) : ℂ) * ((P.eval (k : ℝ) : ℝ) : ℂ) =
            ((ω k * P.eval (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
          abs_mul]
        have hsin := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (ω k * t))
          (norm_nonneg (periodicFourierCoeff g k))
        have hstep1 :
            ‖periodicFourierCoeff g k‖ * |Real.sin (ω k * t)| *
                (|ω k - P.eval (k : ℝ)| / (|ω k| * |P.eval (k : ℝ)|)) ≤
              ‖periodicFourierCoeff g k‖ * |ω k - P.eval (k : ℝ)| / (|ω k| * |P.eval (k : ℝ)|) := by
          calc
            ‖periodicFourierCoeff g k‖ * |Real.sin (ω k * t)| *
                (|ω k - P.eval (k : ℝ)| / (|ω k| * |P.eval (k : ℝ)|))
              ≤ ‖periodicFourierCoeff g k‖ * 1 *
                  (|ω k - P.eval (k : ℝ)| / (|ω k| * |P.eval (k : ℝ)|)) :=
                mul_le_mul_of_nonneg_right hsin (by positivity)
            _ = _ := by ring
        refine hstep1.trans ?_
        have hden_le : (|P.leadingCoeff| ^ 2 / 8) * (k.natAbs : ℝ) ^ (2 * P.natDegree) ≤
            |ω k| * |P.eval (k : ℝ)| := by
          calc
            (|P.leadingCoeff| ^ 2 / 8) * (k.natAbs : ℝ) ^ (2 * P.natDegree)
              = ((|P.leadingCoeff| / 4) * (k.natAbs : ℝ) ^ P.natDegree) *
                  ((|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree) := by
                rw [two_mul, pow_add]; ring
            _ ≤ |ω k| * |P.eval (k : ℝ)| :=
                mul_le_mul hω_bd hP_bd (by positivity) (by positivity)
        have hnum_le : ‖periodicFourierCoeff g k‖ * |ω k - P.eval (k : ℝ)| ≤
            (Cg * max Cω 0) / (k.natAbs : ℝ) ^ 2 := by
          calc
            ‖periodicFourierCoeff g k‖ * |ω k - P.eval (k : ℝ)|
              ≤ (Cg / (k.natAbs : ℝ)) * (max Cω 0 / (k.natAbs : ℝ)) :=
                mul_le_mul (hbd_g k hk) (hω_err.trans (div_le_div_of_nonneg_right
                  (le_max_left _ _) (by positivity))) (abs_nonneg _) (by positivity)
            _ = (Cg * max Cω 0) / (k.natAbs : ℝ) ^ 2 := by ring
        calc
          ‖periodicFourierCoeff g k‖ * |ω k - P.eval (k : ℝ)| / (|ω k| * |P.eval (k : ℝ)|)
            ≤ ((Cg * max Cω 0) / (k.natAbs : ℝ) ^ 2) /
                ((|P.leadingCoeff| ^ 2 / 8) * (k.natAbs : ℝ) ^ (2 * P.natDegree)) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
          _ = C_tail * (1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2)) := by
              dsimp [C_tail]
              rw [pow_add]
              field_simp [hkn_pos.ne', abs_ne_zero.mpr hc0]
          _ ≤ C * (1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hmem : k ∈ Finset.Icc (-(K₁ : ℤ)) K₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsup := Finset.le_sup' (f := finTerm) hmem
        have hbd1 :
            ‖if False ∨ ω k = 0 then (0 : ℂ) else
              periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤
              if False ∨ ω k = 0 then 0 else ‖periodicFourierCoeff g k‖ / |ω k| := by
          by_cases hωk : ω k = 0
          · simp [hωk]
          · simp only [hωk, or_self, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
              Real.norm_eq_abs, norm_cexp_I_mul_np, mul_one]
            exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
              (Real.abs_sin_le_one _)) (abs_nonneg _)
        have hbd2 :
            ‖if False ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
              periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) /
                  ((P.eval (k : ℝ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤
              if False ∨ P.eval (k : ℝ) = 0 then 0 else
                ‖periodicFourierCoeff g k‖ / |P.eval (k : ℝ)| := by
          by_cases hPk : P.eval (k : ℝ) = 0
          · simp [hPk]
          · simp only [hPk, or_self, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
              Real.norm_eq_abs, norm_cexp_I_mul_np, mul_one]
            exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
              (Real.abs_sin_le_one _)) (abs_nonneg _)
        calc
          ‖(if False ∨ ω k = 0 then (0 : ℂ) else
              periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
              (if False ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
                periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) /
                    ((P.eval (k : ℝ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))‖
            ≤ ‖if False ∨ ω k = 0 then (0 : ℂ) else
                  periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ +
                ‖if False ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
                  periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) /
                      ((P.eval (k : ℝ) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ := norm_sub_le _ _
          _ ≤ (if False ∨ ω k = 0 then 0 else ‖periodicFourierCoeff g k‖ / |ω k|) +
                (if False ∨ P.eval (k : ℝ) = 0 then 0 else
                  ‖periodicFourierCoeff g k‖ / |P.eval (k : ℝ)|) := add_le_add hbd1 hbd2
          _ = finTerm k * (1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2)) := by
              dsimp only [finTerm]; simp only [hk]; field_simp [hkn_pos.ne']
          _ ≤ C * (1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2)) :=
              mul_le_mul_of_nonneg_right (hsup.trans (le_max_right _ _)) (by positivity)
  have hs_diff :=
    (summable_nonPolyII_term hN hω hbv t x).sub (summable_nonPolyMidII_term (ω := ω) hN hbv t x)
  have hs_rhs := (summable_inv_natAbs_pow_np (m := 2 * P.natDegree + 2) (by omega)).mul_left C
  calc
    ‖∑' k : ℤ, _‖ ≤ ∑' k : ℤ, ‖_‖ := norm_tsum_le_tsum_norm hs_diff.norm
    _ ≤ ∑' k : ℤ, C * (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2)) :=
        hs_diff.norm.tsum_le_tsum hterm hs_rhs
    _ = C * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2) :=
        tsum_mul_left

/-- **Note on `fkoqy.tex:1030`**: in the intermediate denominator of $\mathrm{II}^{(1)}$, the
difference $\frac{1}{\sqrt{\varphi(k)}} - \frac{1}{P(k)} = \frac{P(k) - \sqrt{\varphi(k)}}{P(k)
\sqrt{\varphi(k)}}$ has denominator $|P(k) \sqrt{\varphi(k)}|$ rather than the printed
$|P(k) \varphi(k)|$ (for example, at $P(k) = k^2$, $\sqrt{\varphi(k)} = k^2$, and $k = 2$,
$|P(k)\sqrt{\varphi(k)}| = 16 \neq 64 = |P(k)\varphi(k)|$). -/
theorem fkoqy_1030_intermediate_denom_note :
    let P : Polynomial ℝ := (Polynomial.X : Polynomial ℝ) ^ 2
    let sqrtPhi : ℝ → ℝ := fun k ↦ k ^ 2
    let phi : ℝ → ℝ := fun k ↦ (sqrtPhi k) ^ 2
    |P.eval 2 * sqrtPhi 2| = 16 ∧
    |P.eval 2 * phi 2| = 64 ∧
    |P.eval 2 * sqrtPhi 2| ≠ |P.eval 2 * phi 2| := by
  norm_num

/-- **Estimate for $\mathrm{II}^{(2)}$ (`fkoqy.tex:1032`)**: replacing $\sin(\omega(k) t)$ by
$\sin(P(k) t)$ yields a $C (1 + |t|) \sum_{k \neq 0} |k|^{-(N+2)}$ remainder. -/
theorem nonPoly_II_part2_norm_le {ω : ℤ → ℝ} {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree)
    {K : ℕ} {Cω : ℝ}
    (hω : ∀ k : ℤ, K ≤ k.natAbs → |ω k - P.eval (k : ℝ)| ≤ Cω / (k.natAbs : ℝ))
    {g : ℝ → ℂ} (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ,
      ‖nonPolyMidII ω P g t x - polyII P g t x‖ ≤
        C * (1 + |t|) *
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2) := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Cg, _, hbd_g⟩ := periodicFourierCoeff_le_div_natAbs hbv
  obtain ⟨Kp, _, hKp⟩ := exists_bound_polynomial_eval_np P (by omega)
  let K₁ : ℕ := max K Kp
  let C_tail : ℝ := 2 * Cg * max Cω 0 / |P.leadingCoeff|
  let finTerm : ℤ → ℝ := fun k ↦
    (if k = 0 ∨ P.eval (k : ℝ) = 0 then 0 else
      2 * (‖periodicFourierCoeff g k‖ / |P.eval (k : ℝ)|)) *
      (k.natAbs : ℝ) ^ (P.natDegree + 2)
  let C : ℝ := max C_tail ((Finset.Icc (-(K₁ : ℤ)) K₁).sup' ⟨0, by simp⟩ finTerm)
  have hC : 0 ≤ C := le_trans (by dsimp [C_tail]; positivity) (le_max_left _ _)
  refine ⟨C, hC, fun t x ↦ ?_⟩
  rw [nonPolyMidII_apply, polyII_apply,
    ← (summable_nonPolyMidII_term hN hbv t x).tsum_sub (summable_polyII_term hN hbv t x)]
  have hterm (k : ℤ) :
      ‖(if k = 0 ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((P.eval (k : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
        (if k = 0 ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
              ((P.eval (k : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))‖ ≤
        C * (1 + |t|) *
          (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
    by_cases hk : k = 0
    · simp [hk]
    · by_cases hPk : P.eval (k : ℝ) = 0
      · simp only [hk, hPk, or_true, ↓reduceIte, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hC (by positivity)) (by positivity)
      · simp only [hk, hPk, or_self, ↓reduceIte]
        have hkn_pos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
        have hfac :
            periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((P.eval (k : ℝ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
              periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
                  ((P.eval (k : ℝ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
              periodicFourierCoeff g k *
                ((Real.sin (ω k * t) - Real.sin (P.eval (k : ℝ) * t) : ℝ) : ℂ) /
                ((P.eval (k : ℝ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
          push_cast; ring
        rw [hfac, norm_mul, norm_div, norm_mul, norm_cexp_I_mul_np, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hkK₁ : K₁ ≤ k.natAbs
        · have hP_bd := hKp k (le_trans (le_max_right _ _) hkK₁)
          have hω_err := hω k (le_trans (le_max_left _ _) hkK₁)
          have hsin := Real.abs_sin_sub_sin_le (ω k * t) (P.eval (k : ℝ) * t)
          rw [← sub_mul, abs_mul] at hsin
          have hnum_le : ‖periodicFourierCoeff g k‖ *
                |Real.sin (ω k * t) - Real.sin (P.eval (k : ℝ) * t)| ≤
              (Cg * max Cω 0 * (1 + |t|)) / (k.natAbs : ℝ) ^ 2 := by
            calc
              ‖periodicFourierCoeff g k‖ * |Real.sin (ω k * t) - Real.sin (P.eval (k : ℝ) * t)|
                ≤ (Cg / (k.natAbs : ℝ)) * ((max Cω 0 / (k.natAbs : ℝ)) * (1 + |t|)) := by
                  refine mul_le_mul (hbd_g k hk) ?_ (abs_nonneg _) (by positivity)
                  exact hsin.trans (mul_le_mul (hω_err.trans (div_le_div_of_nonneg_right
                    (le_max_left _ _) (by positivity))) (le_add_of_nonneg_left zero_le_one)
                    (abs_nonneg t) (by positivity))
              _ = (Cg * max Cω 0 * (1 + |t|)) / (k.natAbs : ℝ) ^ 2 := by ring
          calc
            ‖periodicFourierCoeff g k‖ * |Real.sin (ω k * t) - Real.sin (P.eval (k : ℝ) * t)| /
                |P.eval (k : ℝ)|
              ≤ ((Cg * max Cω 0 * (1 + |t|)) / (k.natAbs : ℝ) ^ 2) /
                  ((|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree) :=
                div_le_div₀ (by positivity) hnum_le (by positivity) hP_bd
            _ = C_tail * (1 + |t|) * (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
                dsimp [C_tail]
                rw [pow_add]
                field_simp [hkn_pos.ne', abs_ne_zero.mpr hc0]
            _ ≤ C * (1 + |t|) * (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
                gcongr; exact le_max_left _ _
        · have hmem : k ∈ Finset.Icc (-(K₁ : ℤ)) K₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsup := Finset.le_sup' (f := finTerm) hmem
          simp only [finTerm, hk, hPk, or_self, ↓reduceIte] at hsup
          have hsin2 : |Real.sin (ω k * t) - Real.sin (P.eval (k : ℝ) * t)| ≤ 2 :=
            (abs_sub _ _).trans (by
              linarith [Real.abs_sin_le_one (ω k * t), Real.abs_sin_le_one (P.eval (k : ℝ) * t)])
          calc
            ‖periodicFourierCoeff g k‖ * |Real.sin (ω k * t) - Real.sin (P.eval (k : ℝ) * t)| /
                |P.eval (k : ℝ)|
              ≤ ‖periodicFourierCoeff g k‖ * 2 / |P.eval (k : ℝ)| :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsin2 (norm_nonneg _))
                  (abs_nonneg _)
            _ = (2 * (‖periodicFourierCoeff g k‖ / |P.eval (k : ℝ)|) *
                  (k.natAbs : ℝ) ^ (P.natDegree + 2)) *
                  (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
                field_simp [hkn_pos.ne']
            _ ≤ C * 1 * (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (hsup.trans (le_max_right _ _)) (by positivity)
            _ ≤ C * (1 + |t|) * (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
                gcongr; exact le_add_of_nonneg_right (abs_nonneg t)
  have hs_diff :=
    (summable_nonPolyMidII_term (ω := ω) hN hbv t x).sub (summable_polyII_term hN hbv t x)
  have hs_rhs := (summable_inv_natAbs_pow_np (m := P.natDegree + 2) (by omega)).mul_left
    (C * (1 + |t|))
  calc
    ‖∑' k : ℤ, _‖ ≤ ∑' k : ℤ, ‖_‖ := norm_tsum_le_tsum_norm hs_diff.norm
    _ ≤ ∑' k : ℤ, (C * (1 + |t|)) *
          (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) :=
        hs_diff.norm.tsum_le_tsum hterm hs_rhs
    _ = C * (1 + |t|) *
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2) :=
        tsum_mul_left

/-- **Estimate for $\mathrm{II}^{(3)}$ (`fkoqy.tex:1034`)**: replacing $P(k)$ in the denominator of
`polyII` by its leading term $c_N k^N$ yields a uniform $O(|k|^{-(N+2)})$ remainder. -/
theorem nonPoly_II_part3_norm_le {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree) {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ,
      ‖polyII P g t x - polyLeadII P g t x‖ ≤
        C * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2) :=
  polyII_sub_polyLeadII_norm_le hN hbv

/-- **Combined velocity error bound (`fkoqy.tex:1038`)**: when $\omega(k) = P(k) + O(k^{-1})$
with $N = \deg P \ge 2$ and $g$ has bounded variation on $[0, 2\pi]$,
$\|\mathrm{II}_\omega(t, x) - \mathrm{II}_{P,\mathrm{lead}}(t, x)\| \le C (1 + |t|)
\sum_{k \neq 0} |k|^{-(N+2)}$. -/
theorem nonPoly_II_sub_polyLeadII_norm_le {ω : ℤ → ℝ} {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree)
    {K : ℕ} {Cω : ℝ}
    (hω : ∀ k : ℤ, K ≤ k.natAbs → |ω k - P.eval (k : ℝ)| ≤ Cω / (k.natAbs : ℝ))
    {g : ℝ → ℂ} (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ,
      ‖nonPolyII ω g t x - polyLeadII P g t x‖ ≤
        C * (1 + |t|) *
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := nonPoly_II_part1_norm_le hN hω hbv
  obtain ⟨C₂, _, h2⟩ := nonPoly_II_part2_norm_le hN hω hbv
  obtain ⟨C₃, hC₃, h3⟩ := nonPoly_II_part3_norm_le hN hbv
  refine ⟨C₁ + C₂ + C₃, by linarith, fun t x ↦ ?_⟩
  let S_N : ℝ := ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)
  have hS_anti :
      (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2)) ≤ S_N :=
    tsum_inv_natAbs_pow_anti (by omega) (by omega)
  have h1' : ‖nonPolyII ω g t x - nonPolyMidII ω P g t x‖ ≤ C₁ * (1 + |t|) * S_N :=
    calc
      ‖nonPolyII ω g t x - nonPolyMidII ω P g t x‖
        ≤ C₁ * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (2 * P.natDegree + 2) :=
          h1 t x
      _ ≤ C₁ * S_N := mul_le_mul_of_nonneg_left hS_anti hC₁
      _ = C₁ * 1 * S_N := by ring
      _ ≤ C₁ * (1 + |t|) * S_N := by gcongr; exact le_add_of_nonneg_right (abs_nonneg t)
  have h3' : ‖polyII P g t x - polyLeadII P g t x‖ ≤ C₃ * (1 + |t|) * S_N :=
    calc
      ‖polyII P g t x - polyLeadII P g t x‖
        ≤ C₃ * S_N := h3 t x
      _ = C₃ * 1 * S_N := by ring
      _ ≤ C₃ * (1 + |t|) * S_N := by gcongr; exact le_add_of_nonneg_right (abs_nonneg t)
  have htri : ‖nonPolyII ω g t x - polyLeadII P g t x‖ ≤
      ‖nonPolyII ω g t x - nonPolyMidII ω P g t x‖ +
        ‖nonPolyMidII ω P g t x - polyII P g t x‖ +
        ‖polyII P g t x - polyLeadII P g t x‖ := by
    calc
      ‖nonPolyII ω g t x - polyLeadII P g t x‖
        = ‖(nonPolyII ω g t x - polyII P g t x) + (polyII P g t x - polyLeadII P g t x)‖ := by
          ring_nf
      _ ≤ ‖nonPolyII ω g t x - polyII P g t x‖ + ‖polyII P g t x - polyLeadII P g t x‖ :=
          norm_add_le _ _
      _ = ‖(nonPolyII ω g t x - nonPolyMidII ω P g t x) +
            (nonPolyMidII ω P g t x - polyII P g t x)‖ +
          ‖polyII P g t x - polyLeadII P g t x‖ := by ring_nf
      _ ≤ ‖nonPolyII ω g t x - nonPolyMidII ω P g t x‖ +
            ‖nonPolyMidII ω P g t x - polyII P g t x‖ +
            ‖polyII P g t x - polyLeadII P g t x‖ :=
          add_le_add_left (norm_add_le _ _) _
  exact (htri.trans (add_le_add (add_le_add h1' (h2 t x)) h3')).trans_eq (by ring)

/-! ### 2. Linearized Boussinesq Equation (`\label{bs}`, `fkoqy.tex:1042-1047`) -/

/-- Positive signed branch $\omega(k) = k \sqrt{\frac{1}{3} k^2 + 1}$ of the linearized Boussinesq
dispersion relation (`\label{bs}`, `fkoqy.tex:1044-1046`). -/
def boussinesqFreq (k : ℤ) : ℝ :=
  (k : ℝ) * Real.sqrt ((1 / 3 : ℝ) * (k : ℝ) ^ 2 + 1)

theorem boussinesqFreq_def :
    boussinesqFreq = fun (k : ℤ) ↦ (k : ℝ) * Real.sqrt ((1 / 3 : ℝ) * (k : ℝ) ^ 2 + 1) := by
  rfl

@[simp]
theorem boussinesqFreq_apply (k : ℤ) :
    boussinesqFreq k = (k : ℝ) * Real.sqrt ((1 / 3 : ℝ) * (k : ℝ) ^ 2 + 1) := by
  rfl

/-- Even modulus $\sqrt{\varphi(k)} = |k| \sqrt{\frac{1}{3} k^2 + 1}$ appearing in
$\cos(\omega(k) t)$ and $\sin(\omega(k) t) / \omega(k)$ for the linearized Boussinesq equation. -/
def boussinesqAbsFreq (k : ℤ) : ℝ :=
  |(k : ℝ)| * Real.sqrt ((1 / 3 : ℝ) * (k : ℝ) ^ 2 + 1)

theorem boussinesqAbsFreq_def :
    boussinesqAbsFreq = fun (k : ℤ) ↦ |(k : ℝ)| * Real.sqrt ((1 / 3 : ℝ) * (k : ℝ) ^ 2 + 1) := by
  rfl

@[simp]
theorem boussinesqAbsFreq_apply (k : ℤ) :
    boussinesqAbsFreq k = |(k : ℝ)| * Real.sqrt ((1 / 3 : ℝ) * (k : ℝ) ^ 2 + 1) := by
  rfl

theorem cos_boussinesqFreq_eq (k : ℤ) (t : ℝ) :
    Real.cos (boussinesqFreq k * t) = Real.cos (boussinesqAbsFreq k * t) := by
  rcases le_total 0 (k : ℝ) with hk | hk
  · rw [boussinesqFreq_apply, boussinesqAbsFreq_apply, abs_of_nonneg hk]
  · rw [boussinesqFreq_apply, boussinesqAbsFreq_apply, abs_of_nonpos hk, neg_mul, neg_mul,
      Real.cos_neg]

private lemma boussinesq_pos_sub_leading_eq {x : ℝ} (hx : 0 < x) :
    x * Real.sqrt ((1 / 3 : ℝ) * x ^ 2 + 1) - (1 / Real.sqrt 3) * x ^ 2 =
      1 / (Real.sqrt (1 / 3 + 1 / x ^ 2) + 1 / Real.sqrt 3) := by
  let A : ℝ := Real.sqrt (1 / 3 + 1 / x ^ 2)
  let B : ℝ := 1 / Real.sqrt 3
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hA_sq : A ^ 2 = 1 / 3 + 1 / x ^ 2 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = 1 / 3 := by dsimp [B]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hsqrt : Real.sqrt ((1 / 3 : ℝ) * x ^ 2 + 1) = x * A := by
    rw [show (1 / 3 : ℝ) * x ^ 2 + 1 = x ^ 2 * (1 / 3 + 1 / x ^ 2) by field_simp [hx.ne'],
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  rw [hsqrt]
  calc
    x * (x * A) - (1 / Real.sqrt 3) * x ^ 2
      = x ^ 2 * (A - B) := by dsimp [B]; ring
    _ = x ^ 2 * ((A ^ 2 - B ^ 2) / (A + B)) := by
        rw [sq_sub_sq, mul_div_cancel_left₀ _ hAB_pos.ne']
    _ = x ^ 2 * ((1 / x ^ 2) / (A + B)) := by
        rw [hA_sq, hB_sq]
        ring_nf
    _ = 1 / (A + B) := by
        field_simp [hx.ne', hAB_pos.ne']

private lemma boussinesq_rat_identity {A B x : ℝ} (hAB : A + B ≠ 0) (hB : B ≠ 0)
    (hsq : B ^ 2 - A ^ 2 = -1 / x ^ 2) :
    1 / (A + B) - 1 / (2 * B) = (-1 / x ^ 2) / ((A + B) ^ 2 * (2 * B)) := by
  field_simp [hAB, hB]
  linear_combination hsq

/-- **Two-term $O(k^{-2})$ Boussinesq expansion (`fkoqy.tex:1046`)**: for every $k > 0$,
$k \sqrt{\frac{1}{3} k^2 + 1} = \frac{1}{\sqrt{3}} k^2 + \frac{\sqrt{3}}{2} + O(k^{-2})$ with
explicit remainder bound $\le \frac{3\sqrt{3}}{8 k^2}$. -/
theorem boussinesq_two_term_asymptotics {k : ℤ} (hk : 0 < k) :
    |boussinesqFreq k - ((1 / Real.sqrt 3) * (k : ℝ) ^ 2 + Real.sqrt 3 / 2)| ≤
      (3 * Real.sqrt 3 / 8) / (k : ℝ) ^ 2 := by
  have hx : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
  let x : ℝ := (k : ℝ)
  let A : ℝ := Real.sqrt (1 / 3 + 1 / x ^ 2)
  let B : ℝ := 1 / Real.sqrt 3
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
  have hA_sq : A ^ 2 = 1 / 3 + 1 / x ^ 2 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = 1 / 3 := by dsimp [B]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have h2B_eq : Real.sqrt 3 / 2 = 1 / (2 * B) := by
    dsimp [B]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 3)]
  have hdiff_eq : boussinesqFreq k - ((1 / Real.sqrt 3) * x ^ 2 + Real.sqrt 3 / 2) =
      (-1 / x ^ 2) / ((A + B) ^ 2 * (2 * B)) := by
    rw [boussinesqFreq_apply, sub_add_eq_sub_sub]
    change x * Real.sqrt ((1 / 3 : ℝ) * x ^ 2 + 1) - (1 / Real.sqrt 3) * x ^ 2 -
        Real.sqrt 3 / 2 =
      (-1 / x ^ 2) / ((A + B) ^ 2 * (2 * B))
    rw [boussinesq_pos_sub_leading_eq hx, h2B_eq]
    exact boussinesq_rat_identity hAB_pos.ne' hB_pos.ne' (by rw [hA_sq, hB_sq]; ring)
  rw [hdiff_eq, abs_div, abs_of_pos (by positivity : 0 < (A + B) ^ 2 * (2 * B)),
    show |-1 / x ^ 2| = 1 / x ^ 2 by rw [abs_div, abs_neg, abs_one, abs_of_pos (sq_pos_of_pos hx)]]
  have hden_ge : 8 / (3 * Real.sqrt 3) ≤ (A + B) ^ 2 * (2 * B) := by
    have hB_lt_A : B < A := by
      nlinarith [hA_sq, hB_sq, show (0 : ℝ) < 1 / x ^ 2 by positivity]
    have hAB_ge : 2 * B ≤ A + B := by linarith
    have h1 : (2 * B) ^ 2 * (2 * B) ≤ (A + B) ^ 2 * (2 * B) := by gcongr
    have h2 : (2 * B) ^ 2 * (2 * B) = 8 / (3 * Real.sqrt 3) := by
      calc
        (2 * B) ^ 2 * (2 * B) = 8 / (Real.sqrt 3) ^ 3 := by dsimp [B]; ring
        _ = 8 / ((Real.sqrt 3) ^ 2 * Real.sqrt 3) := by ring_nf
        _ = 8 / (3 * Real.sqrt 3) := by rw [hs3]
    linarith
  calc
    (1 / x ^ 2) / ((A + B) ^ 2 * (2 * B))
      ≤ (1 / x ^ 2) / (8 / (3 * Real.sqrt 3)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = (3 * Real.sqrt 3 / 8) / x ^ 2 := by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- **Boussinesq two-term bound for `boussinesqAbsFreq` across all $k \neq 0$**: for every
$k \in \mathbb{Z} \setminus \{0\}$,
$||k|\sqrt{\frac{1}{3} k^2 + 1} - (\frac{1}{\sqrt{3}} k^2 + \frac{\sqrt{3}}{2})| \le
\frac{3\sqrt{3}}{8 |k|}$. -/
theorem boussinesqAbsFreq_sub_poly_le {k : ℤ} (hk : k ≠ 0) :
    let P : Polynomial ℝ :=
      Polynomial.C (1 / Real.sqrt 3) * Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 3 / 2)
    |boussinesqAbsFreq k - P.eval (k : ℝ)| ≤ (3 * Real.sqrt 3 / 8) / (k.natAbs : ℝ) := by
  dsimp only
  let P : Polynomial ℝ :=
    Polynomial.C (1 / Real.sqrt 3) * Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 3 / 2)
  have hP_eval (m : ℤ) : P.eval (m : ℝ) = (1 / Real.sqrt 3) * (m : ℝ) ^ 2 + Real.sqrt 3 / 2 := by
    simp [P]
  have hk_abs_pos : (0 : ℤ) < (k.natAbs : ℤ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
  have hmain := boussinesq_two_term_asymptotics hk_abs_pos
  have habs_eq : boussinesqAbsFreq k = boussinesqFreq (k.natAbs : ℤ) := by
    rw [boussinesqAbsFreq_apply, boussinesqFreq_apply, Int.cast_natCast, natAbs_cast_eq_abs_np,
      sq_abs]
  have hP_eq : P.eval (k : ℝ) = (1 / Real.sqrt 3) * ((k.natAbs : ℤ) : ℝ) ^ 2 + Real.sqrt 3 / 2 := by
    rw [hP_eval, Int.cast_natCast, natAbs_cast_eq_abs_np, sq_abs]
  rw [habs_eq, hP_eq, Int.cast_natCast]
  have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
  have hsq : (k.natAbs : ℝ) ≤ (k.natAbs : ℝ) ^ 2 := by nlinarith
  exact hmain.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)

/-- **Boussinesq leading-remainder limit (`fkoqy.tex:1046`)**: the difference between
`boussinesqFreq k` and its leading quadratic term $\frac{1}{\sqrt{3}} k^2$ converges to
$\frac{\sqrt{3}}{2} \neq 0$ as $k \to \infty$. -/
theorem boussinesq_sub_leading_tendsto :
    Tendsto (fun k : ℕ ↦ boussinesqFreq (k : ℤ) - (1 / Real.sqrt 3) * (k : ℝ) ^ 2)
      atTop (𝓝 (Real.sqrt 3 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖(boussinesqFreq (k : ℤ) - (1 / Real.sqrt 3) * (k : ℝ) ^ 2) - Real.sqrt 3 / 2‖ ≤
        (3 * Real.sqrt 3 / 8) / (k : ℝ) ^ 2 := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have h2 := boussinesq_two_term_asymptotics (Nat.cast_pos.mpr (by omega : 0 < k))
    rw [Int.cast_natCast] at h2
    rw [Real.norm_eq_abs]
    simpa [sub_sub] using h2
  have htend0 : Tendsto (fun k : ℕ ↦ (3 * Real.sqrt 3 / 8) / (k : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound htend0

/-- **Non-$O(k^{-1})$ disproof for Boussinesq leading remainder (`fkoqy.tex:1046`)**:
$k\sqrt{\frac{1}{3} k^2 + 1} - \frac{1}{\sqrt{3}} k^2$ is $\Theta(1)$ (converging to
$\frac{\sqrt{3}}{2}$) and hence is not $O(k^{-1})$. -/
theorem boussinesq_not_isBigO_inv :
    ¬ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      |boussinesqFreq (k : ℤ) - (1 / Real.sqrt 3) * (k : ℝ) ^ 2| ≤ C / (k : ℝ) := by
  rintro ⟨C, hC⟩
  let N : ℕ := Nat.ceil (8 * max C 0 / Real.sqrt 3) + 1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by positivity)
  have h2 := boussinesq_two_term_asymptotics (Nat.cast_pos.mpr (by omega : 0 < N))
  rw [Int.cast_natCast] at h2
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hrem : |boussinesqFreq (N : ℤ) - (1 / Real.sqrt 3) * (N : ℝ) ^ 2 - Real.sqrt 3 / 2| ≤
      3 * Real.sqrt 3 / 8 := by
    have hsub : boussinesqFreq (N : ℤ) - (1 / Real.sqrt 3) * (N : ℝ) ^ 2 - Real.sqrt 3 / 2 =
        boussinesqFreq (N : ℤ) - ((1 / Real.sqrt 3) * (N : ℝ) ^ 2 + Real.sqrt 3 / 2) := by ring
    rw [hsub]
    exact h2.trans (div_le_self (by positivity) hN_sq)
  have hlower : Real.sqrt 3 / 8 ≤
      |boussinesqFreq (N : ℤ) - (1 / Real.sqrt 3) * (N : ℝ) ^ 2| := by
    have hle := (abs_sub_le_iff.mp hrem).2
    have hpos : Real.sqrt 3 / 8 ≤ boussinesqFreq (N : ℤ) - (1 / Real.sqrt 3) * (N : ℝ) ^ 2 := by
      linarith
    exact hpos.trans (le_abs_self _)
  have hupper := hC N hN1
  have hC_lt : C / (N : ℝ) < Real.sqrt 3 / 8 := by
    have hN_gt : 8 * max C 0 / Real.sqrt 3 < (N : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
    have h1 : 8 * max C 0 < (N : ℝ) * Real.sqrt 3 := (div_lt_iff₀ hs3_pos).mp hN_gt
    have h2' : max C 0 < (Real.sqrt 3 / 8) * (N : ℝ) := by linarith
    have h3 : C < (Real.sqrt 3 / 8) * (N : ℝ) := lt_of_le_of_lt (le_max_left C 0) h2'
    exact (div_lt_iff₀ hN_pos).mpr h3
  exact absurd hupper (not_le_of_gt (lt_of_lt_of_le hC_lt hlower))

/-- **Phase-shifted Boussinesq cosine bound (`fkoqy.tex:1046`)**: for all $k > 0$ and
$t \in \mathbb{R}$,
$\left|\cos\left(k\sqrt{\frac{1}{3} k^2 + 1}\, t\right) - \cos\left(\left(\frac{1}{\sqrt{3}} k^2
+ \frac{\sqrt{3}}{2}\right) t\right)\right| \le \frac{3\sqrt{3}}{8} \frac{|t|}{k^2}$. -/
theorem boussinesq_cos_phase_shift (t : ℝ) {k : ℤ} (hk : 0 < k) :
    |Real.cos (boussinesqFreq k * t) -
        Real.cos (((1 / Real.sqrt 3) * (k : ℝ) ^ 2 + Real.sqrt 3 / 2) * t)| ≤
      (3 * Real.sqrt 3 / 8) * |t| / (k : ℝ) ^ 2 := by
  have hcos := Real.abs_cos_sub_cos_le (boussinesqFreq k * t)
    (((1 / Real.sqrt 3) * (k : ℝ) ^ 2 + Real.sqrt 3 / 2) * t)
  rw [← sub_mul, abs_mul] at hcos
  calc
    |Real.cos (boussinesqFreq k * t) -
        Real.cos (((1 / Real.sqrt 3) * (k : ℝ) ^ 2 + Real.sqrt 3 / 2) * t)|
      ≤ ((3 * Real.sqrt 3 / 8) / (k : ℝ) ^ 2) * |t| :=
        hcos.trans (mul_le_mul_of_nonneg_right (boussinesq_two_term_asymptotics hk) (abs_nonneg t))
    _ = (3 * Real.sqrt 3 / 8) * |t| / (k : ℝ) ^ 2 := by ring

/-- **Boussinesq Case-1 revival approximation (`fkoqy.tex:1046`)**: comparing `boussinesqAbsFreq`
against the phase-shifted quadratic polynomial $P_{\mathrm{bs}}(k) = \frac{1}{\sqrt{3}} k^2 +
\frac{\sqrt{3}}{2}$ yields an $O((1 + |t|) \sum_{k \neq 0} k^{-2})$ bound for the cosine series and
an $O((1 + |t|) \sum_{k \neq 0} k^{-4})$ bound for the velocity series. -/
theorem boussinesq_case1_approximation {f g : ℝ → ℂ}
    (hbv_f : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi)))
    (hbv_g : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    let P_bs : Polynomial ℝ :=
      Polynomial.C (1 / Real.sqrt 3) * Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 3 / 2)
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t x : ℝ,
      ‖∑' k : ℤ, nonPolyCosDiffTerm boussinesqAbsFreq P_bs f t x k‖ ≤
        C₁ * (1 + |t|) * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 2) ∧
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ t x : ℝ,
      ‖nonPolyII boussinesqAbsFreq g t x - polyLeadII P_bs g t x‖ ≤
        C₂ * (1 + |t|) * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 4) := by
  dsimp only
  let P_bs : Polynomial ℝ :=
    Polynomial.C (1 / Real.sqrt 3) * Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 3 / 2)
  have hω : ∀ k : ℤ, 1 ≤ k.natAbs →
      |boussinesqAbsFreq k - P_bs.eval (k : ℝ)| ≤ (3 * Real.sqrt 3 / 8) / (k.natAbs : ℝ) :=
    fun k hk ↦ boussinesqAbsFreq_sub_poly_le (Int.natAbs_pos.mp (by omega))
  have hdeg : P_bs.natDegree = 2 := by
    dsimp only [P_bs]
    have hc : (1 / Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X_pow 2 (1 / Real.sqrt 3) hc]
  obtain ⟨C₁, hC₁, hcos⟩ := nonPoly_cos_diff_norm_le hω hbv_f
  obtain ⟨C₂, hC₂, hii⟩ := nonPoly_II_sub_polyLeadII_norm_le (by rw [hdeg]) hω hbv_g
  rw [hdeg] at hii
  exact ⟨⟨C₁, hC₁, fun t x ↦ (hcos t x).2.2.1⟩, ⟨C₂, hC₂, hii⟩⟩

end

end Papers.arxiv_2309_14890
