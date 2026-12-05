module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Taekyun Kim, Dae San Kim, and Hye Kyung Kim, "Multi-Stirling
numbers of the second kind", arXiv:2303.00275 (2023-03-01),
https://arxiv.org/abs/2303.00275. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_00275/README.md. -/

public import Papers.arxiv_2303_00275.Defs
public import Papers.arxiv_2303_00275.MultiPolylogSeries
public import Papers.arxiv_2303_00275.MultiSpecialNumbers

import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Repaired Identities and Counterexamples for Theorems 6 and 7 (`arXiv:2303.00275`)

Formalizes the generating-series substitution \eqref{eq33}–\eqref{eq36}
(`subst_log_multiStirlingSecondSeries`, `coeff_subst_log_multiStirlingSecondSeries`), the sharp
repairs (`repaired_theorem6`, `theorem6_repaired`, `repaired_theorem7`, `theorem7_repaired`),
concrete counterexamples and disproofs (`theorem6_printed_counterexample`,
`theorem6_printed_disproof`, `theorem7_printed_counterexample`, `theorem7_printed_disproof`) for
the printed statements in `main.tex` (lines 450–459 and 485–494),
and the standing-hypothesis non-vacuity witness `exists_errata_and_repairs_witness`, strictly inside
`namespace Papers.arxiv_2303_00275`.
-/

@[expose] public section

namespace Papers.arxiv_2303_00275

open Finset

private lemma constantCoeff_one_sub_exp :
    PowerSeries.constantCoeff (1 - PowerSeries.exp ℚ) = 0 := by
  simp [PowerSeries.constantCoeff_exp]

private lemma hasSubst_one_sub_exp : PowerSeries.HasSubst (1 - PowerSeries.exp ℚ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_one_sub_exp

private lemma hasSubst_neg_X : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

private lemma evalNegHom_eq_subst_neg_X (f : PowerSeries ℚ) :
    PowerSeries.evalNegHom f = f.subst (-PowerSeries.X) := by
  change PowerSeries.rescale (-1 : ℚ) f = f.subst (-PowerSeries.X)
  rw [PowerSeries.rescale_eq_subst, neg_one_smul]

private lemma subst_neg_series {a f : PowerSeries ℚ} (ha : PowerSeries.HasSubst a) :
    (-f).subst a = -(f.subst a) := by
  rw [← PowerSeries.coe_substAlgHom ha, map_neg, PowerSeries.coe_substAlgHom]

private lemma constantCoeff_innerExpSub :
    PowerSeries.constantCoeff (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) = 0 := by
  rw [map_sub, PowerSeries.constantCoeff_one,
    PowerSeries.constantCoeff_subst_exp constantCoeff_one_sub_exp, sub_self]

private lemma hasSubst_innerExpSub :
    PowerSeries.HasSubst (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_innerExpSub

private lemma subst_log_innerExpSub :
    (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ) : PowerSeries ℚ).subst
        (PowerSeries.log ℚ) =
      1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
  have hlog1 : (1 - PowerSeries.exp ℚ : PowerSeries ℚ).subst (PowerSeries.log ℚ) =
      -PowerSeries.X := by
    rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_one,
      PowerSeries.subst_exp_log ℚ]
    ring
  have hsub :
      (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ) : PowerSeries ℚ).subst
          (PowerSeries.log ℚ) =
        1 - PowerSeries.subst (PowerSeries.log ℚ)
          (PowerSeries.subst (1 - PowerSeries.exp ℚ) (PowerSeries.exp ℚ)) := by
    rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_one]
  rw [hsub, PowerSeries.subst_comp_subst_apply hasSubst_one_sub_exp PowerSeries.HasSubst.log,
    hlog1, ← evalNegHom_eq_subst_neg_X]

private lemma multiStirlingSecond_div_factorial (k : List ℤ) (n : ℕ) :
    multiStirlingSecond k n / (n.factorial : ℚ) =
      PowerSeries.coeff n (multiStirlingSecondSeries k) := by
  rw [multiStirlingSecond_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma multiStirlingSecond_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    multiStirlingSecond k n = 0 := by
  have hdvd : (PowerSeries.X : PowerSeries ℚ) ^ k.length ∣ multiStirlingSecondSeries k := by
    rw [multiStirlingSecondSeries_def]
    exact PowerSeries.X_pow_dvd_subst constantCoeff_innerExpSub
      ⟨shiftedMultiLogSeries k, (X_pow_mul_shiftedMultiLogSeries k).symm⟩
  rw [multiStirlingSecond_def, PowerSeries.X_pow_dvd_iff.mp hdvd n h, mul_zero]

private lemma multiStirlingSecond_one_one_three : multiStirlingSecond [1, 1] 3 = 3 := by
  have hU := PowerSeries.hasSubst_one_sub_exp_neg
  have hE := PowerSeries.HasSubst.exp_sub_one (A := ℚ)
  have hneg : (-PowerSeries.X : PowerSeries ℚ).subst (PowerSeries.exp ℚ - 1) =
      1 - PowerSeries.exp ℚ := by
    rw [subst_neg_series hE, PowerSeries.subst_X hE]; ring
  have hinner :
      (-PowerSeries.X : PowerSeries ℚ).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
        (PowerSeries.exp ℚ - 1).subst (-PowerSeries.X) := by
    rw [subst_neg_series hU, PowerSeries.subst_X hU, PowerSeries.subst_sub hasSubst_neg_X,
      PowerSeries.subst_one, evalNegHom_eq_subst_neg_X]; ring
  have hlog : (-PowerSeries.evalNegHom (PowerSeries.log ℚ)).subst
      (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = PowerSeries.X := by
    rw [subst_neg_series hU, evalNegHom_eq_subst_neg_X (PowerSeries.log ℚ),
      PowerSeries.subst_comp_subst_apply hasSubst_neg_X hU, hinner,
      ← PowerSeries.subst_comp_subst_apply hE hasSubst_neg_X,
      PowerSeries.subst_log_exp_sub_one ℚ, PowerSeries.subst_X hasSubst_neg_X, neg_neg]
  have hcomp : (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ) : PowerSeries ℚ).subst
      (PowerSeries.exp ℚ - 1) = 1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ) := by
    rw [PowerSeries.subst_sub hE, PowerSeries.subst_one, evalNegHom_eq_subst_neg_X,
      PowerSeries.subst_comp_subst_apply hasSubst_neg_X hE, hneg]
  have hser : multiStirlingSecondSeries (List.replicate 2 1) =
    PowerSeries.stirlingSecondPow ℚ 2 := by
    rw [multiStirlingSecondSeries_def]
    change (multiLogSeries ℚ (List.replicate 2 1)).subst
      (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) = _
    rw [← hcomp, ← PowerSeries.subst_comp_subst_apply hU hE, multiLogSeries_replicate_one,
      PowerSeries.subst_smul hU, PowerSeries.subst_pow hU, hlog,
      PowerSeries.subst_smul hE, PowerSeries.subst_pow hE, PowerSeries.subst_X hE,
      PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [multiStirlingSecond_def, show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, hser,
    PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3))]
  decide

/-! ### Generating-series substitution \eqref{eq33}–\eqref{eq36} -/

/-- Compositional generating-series identity for equations (33)–(36) of `arXiv:2303.00275`:
$\mathcal{S}_2^{(k)}(\log(1 + X)) = \mathrm{Li}_k(1 - e^{-X})$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem subst_log_multiStirlingSecondSeries (k : List ℤ) :
    (multiStirlingSecondSeries k).subst (PowerSeries.log ℚ) =
      (multiLogSeries ℚ k).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) := by
  rw [multiStirlingSecondSeries_def]
  change PowerSeries.subst (PowerSeries.log ℚ)
      (PowerSeries.subst (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ))
        (multiLogSeries ℚ k)) = _
  rw [PowerSeries.subst_comp_subst_apply hasSubst_innerExpSub PowerSeries.HasSubst.log,
    subst_log_innerExpSub]

/-- Coefficient extraction for $\mathcal{S}_2^{(k)}(\log(1 + X))$ at $X^n$ (equations (33) and
(35) of `arXiv:2303.00275`). -/
theorem coeff_subst_log_multiStirlingSecondSeries (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n ((multiStirlingSecondSeries k).subst (PowerSeries.log ℚ)) =
      (n.factorial : ℚ)⁻¹ *
        ∑ m ∈ Finset.Icc k.length n,
          multiStirlingSecond k m * (Nat.signedStirlingFirst n m : ℚ) := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.log ℚ) = 0 := by simp
  rw [PowerSeries.coeff_subst_eq_sum_range _ hconst n]
  have hsum :
      (∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff m (multiStirlingSecondSeries k) •
            PowerSeries.coeff n ((PowerSeries.log ℚ) ^ m)) =
        ∑ m ∈ Finset.range (n + 1),
          (n.factorial : ℚ)⁻¹ *
            (multiStirlingSecond k m * (Nat.signedStirlingFirst n m : ℚ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← multiStirlingSecond_div_factorial, smul_eq_mul,
      PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_stirlingFirstPow, Algebra.algebraMap_self, RingHom.id_apply]
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  rw [hsum, ← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_subset
      (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
      fun m hm hnot ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hlt : m < k.length := by rw [Finset.mem_Icc] at hnot; omega
  rw [multiStirlingSecond_eq_zero_of_lt hlt, zero_mul]

/-! ### Theorem 6: sharp repair, counterexample, and disproof -/

private lemma coeff_one_sub_X_pow (r l : ℕ) :
    PowerSeries.coeff l ((1 - PowerSeries.X : PowerSeries ℚ) ^ r) =
      (r.choose l : ℚ) * (-1 : ℚ) ^ l := by
  induction r generalizing l with
  | zero => cases l <;> simp
  | succ r ih =>
    cases l with
    | zero =>
      rw [pow_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_zero_mul_X, ih 0]; simp
    | succ m =>
      rw [pow_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, ih (m + 1), ih m,
        Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℚ) m]
      ring

/-- **Repaired Theorem 6** of `arXiv:2303.00275` (equations (33)–(34)): replacing the printed
$\genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r}$ on the LHS with
$\genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r}$. -/
theorem repaired_theorem6 (k : List ℤ) (n : ℕ) :
    ∑ m ∈ Finset.Icc k.length n,
        multiStirlingSecond k m * (Nat.signedStirlingFirst n m : ℚ) =
      ∑ m ∈ Finset.Icc k.length n,
        ((n.factorial : ℚ) / (m.factorial : ℚ)) * multiLah k m *
          (k.length.choose (n - m) : ℚ) * (-1 : ℚ) ^ (n - m) := by
  have hid := subst_log_multiStirlingSecondSeries k
  rw [← one_sub_X_pow_mul_multiLahSeries k, mul_comm] at hid
  have hc := congrArg (PowerSeries.coeff n) hid
  rw [coeff_subst_log_multiStirlingSecondSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (fun x : ℚ ↦ (n.factorial : ℚ) * x) hc
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul] at hmul
  conv_rhs at hmul => rw [Finset.mul_sum]
  dsimp only at hmul
  rw [hmul]
  have hsum :
      (∑ m ∈ Finset.range (n + 1),
          (n.factorial : ℚ) *
            (PowerSeries.coeff m (multiLahSeries k) *
              PowerSeries.coeff (n - m) ((1 - PowerSeries.X : PowerSeries ℚ) ^ k.length))) =
        ∑ m ∈ Finset.range (n + 1),
          ((n.factorial : ℚ) / (m.factorial : ℚ)) * multiLah k m *
            (k.length.choose (n - m) : ℚ) * (-1 : ℚ) ^ (n - m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_multiLahSeries, coeff_one_sub_X_pow]; ring
  rw [hsum]
  symm
  refine Finset.sum_subset
      (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
      fun m hm hnot ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hlt : m < k.length := by rw [Finset.mem_Icc] at hnot; omega
  rw [multiLah_eq_zero_of_lt hlt, mul_zero, zero_mul, zero_mul]

/-- **Repaired Theorem 6** stated with the explicit paper domain guard $r = |k| \le n$
(`main.tex` line 452). -/
theorem theorem6_repaired {k : List ℤ} {n : ℕ} (_ : k.length ≤ n) :
    ∑ m ∈ Finset.Icc k.length n,
        multiStirlingSecond k m * (Nat.signedStirlingFirst n m : ℚ) =
      ∑ m ∈ Finset.Icc k.length n,
        ((n.factorial : ℚ) / (m.factorial : ℚ)) * multiLah k m *
          (k.length.choose (n - m) : ℚ) * (-1 : ℚ) ^ (n - m) :=
  repaired_theorem6 k n

/-- Concrete counterexample showing that the printed LHS of Theorem 6 of `arXiv:2303.00275`
(`main.tex` line 455) fails at $k = [1, 1], r = 2, n = 3$: LHS $= -6 \neq 0 =$ RHS. -/
theorem theorem6_printed_counterexample :
    (∑ m ∈ Finset.Icc 2 3,
        multiStirlingSecond [1, 1] 3 * (Nat.signedStirlingFirst 3 m : ℚ)) = -6 ∧
      (∑ m ∈ Finset.Icc 2 3,
        ((3 : ℕ).factorial : ℚ) / (m.factorial : ℚ) * multiLah [1, 1] m *
          ((2 : ℕ).choose (3 - m) : ℚ) * (-1 : ℚ) ^ (3 - m)) = 0 ∧
      (∑ m ∈ Finset.Icc 2 3,
          multiStirlingSecond [1, 1] 3 * (Nat.signedStirlingFirst 3 m : ℚ)) ≠
        ∑ m ∈ Finset.Icc 2 3,
          ((3 : ℕ).factorial : ℚ) / (m.factorial : ℚ) * multiLah [1, 1] m *
            ((2 : ℕ).choose (3 - m) : ℚ) * (-1 : ℚ) ^ (3 - m) := by
  have hs132 : Nat.signedStirlingFirst 3 2 = -3 := by decide
  have hs133 : Nat.signedStirlingFirst 3 3 = 1 := by decide
  have hl2 : multiLah [1, 1] 2 = 1 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiLah_replicate_one]; decide
  have hl3 : multiLah [1, 1] 3 = 6 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiLah_replicate_one]; decide
  have hlhs : (∑ m ∈ Finset.Icc 2 3,
      multiStirlingSecond [1, 1] 3 * (Nat.signedStirlingFirst 3 m : ℚ)) = -6 := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide),
      multiStirlingSecond_one_one_three, hs132, hs133]
    norm_num
  have hrhs : (∑ m ∈ Finset.Icc 2 3,
      ((3 : ℕ).factorial : ℚ) / (m.factorial : ℚ) * multiLah [1, 1] m *
        ((2 : ℕ).choose (3 - m) : ℚ) * (-1 : ℚ) ^ (3 - m)) = 0 := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide), hl2, hl3]
    norm_num [Nat.factorial]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Formal disproof of the printed statement of Theorem 6 in `arXiv:2303.00275`
(`main.tex` lines 450–459). -/
theorem theorem6_printed_disproof :
    ¬ ∀ (k : List ℤ) (n : ℕ), k.length ≤ n →
      (∑ m ∈ Finset.Icc k.length n,
          multiStirlingSecond k n * (Nat.signedStirlingFirst n m : ℚ)) =
        ∑ m ∈ Finset.Icc k.length n,
          ((n.factorial : ℚ) / (m.factorial : ℚ)) * multiLah k m *
            (k.length.choose (n - m) : ℚ) * (-1 : ℚ) ^ (n - m) :=
  fun h ↦ theorem6_printed_counterexample.2.2 (h [1, 1] 3 (by decide))

/-! ### Theorem 7: sharp repair, counterexample, and disproof -/

private lemma coeff_one_sub_exp_neg_pow (r j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ r) =
      (-1 : ℚ) ^ r * ((r.factorial : ℚ) *
        ((-1 : ℚ) ^ j * (Nat.stirlingSecond j r : ℚ) / (j.factorial : ℚ))) := by
  have h1 : (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ) : PowerSeries ℚ) =
      (-1 : ℚ) • PowerSeries.evalNegHom (PowerSeries.exp ℚ - 1) := by
    rw [PowerSeries.smul_eq_C_mul, map_sub, map_one, map_neg, map_one]; ring
  rw [h1, smul_pow, ← map_pow PowerSeries.evalNegHom,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    Nat.cast_smul_eq_nsmul ℚ r.factorial, map_nsmul,
    PowerSeries.coeff_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul,
    PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_stirlingSecondPow,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **Repaired Theorem 7** of `arXiv:2303.00275` (equations (35)–(36)): replacing the printed
$\genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r}$ on the LHS with
$\genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_r}$. -/
theorem repaired_theorem7 (k : List ℤ) (n : ℕ) :
    (1 / (k.length.factorial : ℚ)) *
        ∑ m ∈ Finset.Icc k.length n,
          multiStirlingSecond k m * (Nat.signedStirlingFirst n m : ℚ) =
      ∑ j ∈ Finset.Icc k.length n,
        (Nat.stirlingSecond j k.length : ℚ) * (-1 : ℚ) ^ (j - k.length) *
          (n.choose j : ℚ) * multiBernoulli k (n - j) := by
  have hid := subst_log_multiStirlingSecondSeries k
  rw [← one_sub_exp_neg_pow_mul_multiBernoulliSeries k] at hid
  have hc := congrArg (PowerSeries.coeff n) hid
  rw [coeff_subst_log_multiStirlingSecondSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hr0 : (k.length.factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.length)
  have hmul := congrArg (fun x : ℚ ↦ (n.factorial : ℚ) / (k.length.factorial : ℚ) * x) hc
  have hleft : (n.factorial : ℚ) / (k.length.factorial : ℚ) *
      ((n.factorial : ℚ)⁻¹ *
        ∑ m ∈ Finset.Icc k.length n,
          multiStirlingSecond k m * (Nat.signedStirlingFirst n m : ℚ)) =
      (1 / (k.length.factorial : ℚ)) *
        ∑ m ∈ Finset.Icc k.length n,
          multiStirlingSecond k m * (Nat.signedStirlingFirst n m : ℚ) := by field_simp
  rw [hleft] at hmul
  conv_rhs at hmul => rw [Finset.mul_sum]
  dsimp only at hmul
  have hsum :
      (∑ j ∈ Finset.range (n + 1),
          (n.factorial : ℚ) / (k.length.factorial : ℚ) *
            (PowerSeries.coeff j ((1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ k.length) *
              PowerSeries.coeff (n - j) (multiBernoulliSeries k))) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond j k.length : ℚ) * (-1 : ℚ) ^ (j + k.length) *
            (n.choose j : ℚ) * multiBernoulli k (n - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_one_sub_exp_neg_pow, ← multiBernoulli_div_factorial]
    have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : ((n - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [pow_add]; field_simp; rw [← hch]; ring
  rw [hsum] at hmul
  rw [hmul]
  trans ∑ j ∈ Finset.Icc k.length n,
      (Nat.stirlingSecond j k.length : ℚ) * (-1 : ℚ) ^ (j + k.length) *
        (n.choose j : ℚ) * multiBernoulli k (n - j)
  · symm
    refine Finset.sum_subset
        (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
        fun j hj hnot ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlt : j < k.length := by rw [Finset.mem_Icc] at hnot; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k.length ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_eq : j + k.length = (j - k.length) + 2 * k.length := by omega
    rw [hj_eq, pow_add, pow_mul]; norm_num

/-- **Repaired Theorem 7** stated with the explicit paper domain guard $r = |k| \le n$
(`main.tex` line 487). -/
theorem theorem7_repaired {k : List ℤ} {n : ℕ} (_ : k.length ≤ n) :
    (1 / (k.length.factorial : ℚ)) *
        ∑ m ∈ Finset.Icc k.length n,
          multiStirlingSecond k m * (Nat.signedStirlingFirst n m : ℚ) =
      ∑ j ∈ Finset.Icc k.length n,
        (Nat.stirlingSecond j k.length : ℚ) * (-1 : ℚ) ^ (j - k.length) *
          (n.choose j : ℚ) * multiBernoulli k (n - j) :=
  repaired_theorem7 k n

/-- Concrete counterexample showing that the printed LHS of Theorem 7 of `arXiv:2303.00275`
(`main.tex` line 490) fails at $k = [1, 1], r = 2, n = 3$: LHS $= -3 \neq 0 =$ RHS. -/
theorem theorem7_printed_counterexample :
    (1 / ((2 : ℕ).factorial : ℚ)) *
        (∑ m ∈ Finset.Icc 2 3,
          multiStirlingSecond [1, 1] 3 * (Nat.signedStirlingFirst 3 m : ℚ)) = -3 ∧
      (∑ j ∈ Finset.Icc 2 3,
        (Nat.stirlingSecond j 2 : ℚ) * (-1 : ℚ) ^ (j - 2) *
          ((3 : ℕ).choose j : ℚ) * multiBernoulli [1, 1] (3 - j)) = 0 ∧
      (1 / ((2 : ℕ).factorial : ℚ)) *
          (∑ m ∈ Finset.Icc 2 3,
            multiStirlingSecond [1, 1] 3 * (Nat.signedStirlingFirst 3 m : ℚ)) ≠
        ∑ j ∈ Finset.Icc 2 3,
          (Nat.stirlingSecond j 2 : ℚ) * (-1 : ℚ) ^ (j - 2) *
            ((3 : ℕ).choose j : ℚ) * multiBernoulli [1, 1] (3 - j) := by
  have hb0 : multiBernoulli [1, 1] 0 = 1 / 2 := by
    rw [multiBernoulli_zero_right_eq_prod]; simp [Fin.prod_univ_two]; norm_num
  have hb1 : multiBernoulli [1, 1] 1 = 1 / 2 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl,
      multiBernoulli_replicate_one_eq_eval, Polynomial.higherOrderBernoulli_one_right]; norm_num
  have hlhs : (1 / ((2 : ℕ).factorial : ℚ)) *
      (∑ m ∈ Finset.Icc 2 3,
        multiStirlingSecond [1, 1] 3 * (Nat.signedStirlingFirst 3 m : ℚ)) = -3 := by
    rw [theorem6_printed_counterexample.1]; norm_num [Nat.factorial]
  have hrhs : (∑ j ∈ Finset.Icc 2 3,
      (Nat.stirlingSecond j 2 : ℚ) * (-1 : ℚ) ^ (j - 2) *
        ((3 : ℕ).choose j : ℚ) * multiBernoulli [1, 1] (3 - j)) = 0 := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide), hb0, hb1]
    norm_num [Nat.stirlingSecond]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Formal disproof of the printed statement of Theorem 7 in `arXiv:2303.00275`
(`main.tex` lines 485–494). -/
theorem theorem7_printed_disproof :
    ¬ ∀ (k : List ℤ) (n : ℕ), k.length ≤ n →
      (1 / (k.length.factorial : ℚ)) *
          (∑ m ∈ Finset.Icc k.length n,
            multiStirlingSecond k n * (Nat.signedStirlingFirst n m : ℚ)) =
        ∑ j ∈ Finset.Icc k.length n,
          (Nat.stirlingSecond j k.length : ℚ) * (-1 : ℚ) ^ (j - k.length) *
            (n.choose j : ℚ) * multiBernoulli k (n - j) :=
  fun h ↦ theorem7_printed_counterexample.2.2 (h [1, 1] 3 (by decide))

/-! ### Standing-hypothesis non-vacuity witness -/

private lemma multiStirlingSecond_two_neg_one_two : multiStirlingSecond [2, -1] 2 = 4 := by
  rw [multiStirlingSecond_def, multiStirlingSecondSeries_def]
  change ((2 : ℕ).factorial : ℚ) * PowerSeries.coeff 2
      ((multiLogSeries ℚ [2, -1]).subst
        (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ))) = 4
  rw [PowerSeries.coeff_subst_eq_sum_range _ constantCoeff_innerExpSub 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : PowerSeries.coeff 0 (multiLogSeries ℚ [2, -1]) = 0 := by
    simp [multiLogCoeff_eq_zero_of_lt (by decide : 0 < ([2, -1] : List ℤ).length)]
  have hc1 : PowerSeries.coeff 1 (multiLogSeries ℚ [2, -1]) = 0 := by
    simp [multiLogCoeff_eq_zero_of_lt (by decide : 1 < ([2, -1] : List ℤ).length)]
  have hc2 : PowerSeries.coeff 2 (multiLogSeries ℚ [2, -1]) = 2 := by
    simp [multiLogCoeff_two_neg_one_two]
  have hu0 : PowerSeries.coeff 0
      (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ) : PowerSeries ℚ) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_innerExpSub]
  have hu1 : PowerSeries.coeff 1
      (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ) : PowerSeries ℚ) = 1 := by
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.one_ne_zero),
      PowerSeries.coeff_one_subst constantCoeff_one_sub_exp,
      Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_exp, map_sub,
      PowerSeries.coeff_one, ite_eq_right (Nat.one_ne_zero), PowerSeries.coeff_exp]
    norm_num
  have hu2 : PowerSeries.coeff 2
      ((1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ) : PowerSeries ℚ) ^ 2) = 1 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hu0, hu1]
  rw [hc0, hc1, hc2, smul_eq_mul, smul_eq_mul, smul_eq_mul, zero_mul, zero_mul, hu2]
  norm_num [Nat.factorial]

/-- Standing-hypothesis non-vacuity witness confirming that `repaired_theorem6` and
`repaired_theorem7` are jointly inhabited on mixed signed $k = [2, -1]$ and on $k = [1, 1]$ with
nonzero multi-Stirling and multi-Bernoulli values. -/
theorem exists_errata_and_repairs_witness :
    ([2, -1] : List ℤ).length = 2 ∧
      multiStirlingSecond [2, -1] 2 = 4 ∧
      multiStirlingSecond [1, 1] 3 = 3 ∧
      multiBernoulli [2, -1] 0 = 2 ∧
      (∑ m ∈ Finset.Icc ([2, -1] : List ℤ).length 2,
          multiStirlingSecond [2, -1] m * (Nat.signedStirlingFirst 2 m : ℚ)) =
        ∑ m ∈ Finset.Icc ([2, -1] : List ℤ).length 2,
          (((2 : ℕ).factorial : ℚ) / (m.factorial : ℚ)) * multiLah [2, -1] m *
            (([2, -1] : List ℤ).length.choose (2 - m) : ℚ) * (-1 : ℚ) ^ (2 - m) ∧
      (1 / (([2, -1] : List ℤ).length.factorial : ℚ)) *
          ∑ m ∈ Finset.Icc ([2, -1] : List ℤ).length 2,
            multiStirlingSecond [2, -1] m * (Nat.signedStirlingFirst 2 m : ℚ) =
        ∑ j ∈ Finset.Icc ([2, -1] : List ℤ).length 2,
          (Nat.stirlingSecond j ([2, -1] : List ℤ).length : ℚ) *
            (-1 : ℚ) ^ (j - ([2, -1] : List ℤ).length) *
            ((2 : ℕ).choose j : ℚ) * multiBernoulli [2, -1] (2 - j) := by
  refine ⟨rfl, multiStirlingSecond_two_neg_one_two, multiStirlingSecond_one_one_three, ?_,
    repaired_theorem6 [2, -1] 2, repaired_theorem7 [2, -1] 2⟩
  rw [multiBernoulli_zero_right_eq_prod]; simp [Fin.prod_univ_two]; norm_num

end Papers.arxiv_2303_00275
