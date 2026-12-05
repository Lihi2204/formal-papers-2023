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

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Multi-Bernoulli, Multi-Lah, and Multi-Stirling Numbers of the First Kind

This module formalizes the three companion special-number families introduced via the multiple
polylogarithm in Section 1 and Section 2 of `arXiv:2303.00275`, strictly inside
`namespace Papers.arxiv_2303_00275`:

1. Multi-Bernoulli numbers $B_n^{(k_1, \dots, k_r)}$ (equation (7)), together with their
   specializations to `Bernoulli.intPolyBernoulli` at $r = 1$ and to higher-order Bernoulli numbers
   and polynomials at $k = \{1\}^r$;
2. Multi-Lah numbers $L^{(k_1, \dots, k_r)}(n, r)$ (equation (8)), together with the generating
   function (10) and specialization (9) to `Nat.lahNumber` at $k = \{1\}^r$;
3. Unsigned and signed multi-Stirling numbers of the first kind
   $\genfrac{[}{]}{0pt}{}{n}{k_1, \dots, k_r}$ (equation (28)) and $S^{(k_1, \dots, k_r)}(n, r)$
   (equation (11)), their sign relation generalizing (14), their specializations (29) and
   $S^{(\{1\}^r)}(n, r) = s(n, r)$ to `Nat.stirlingFirst` and `Nat.signedStirlingFirst`, and the
   classical Pochhammer basis recalls (12)–(14).
-/

@[expose] public section

namespace Papers.arxiv_2303_00275

open Finset PaperLib

private lemma evalNegHom_eq_rescale_neg_one {A : Type*} [CommRing A] (f : PowerSeries A) :
    PowerSeries.evalNegHom f = PowerSeries.rescale (-1 : A) f :=
  rfl

private lemma constantCoeff_one_sub_exp_neg :
    PowerSeries.constantCoeff (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = 0 := by
  rw [map_sub, PowerSeries.constantCoeff_one, evalNegHom_eq_rescale_neg_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, sub_self]

private lemma one_sub_exp_neg_ne_zero :
    (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ) : PowerSeries ℚ) ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.one_ne_zero), evalNegHom_eq_rescale_neg_one,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at hc
  norm_num at hc

private lemma subst_neg_series {a f : PowerSeries ℚ} (ha : PowerSeries.HasSubst a) :
    (-f).subst a = -(f.subst a) := by
  rw [← PowerSeries.coe_substAlgHom ha, map_neg, PowerSeries.coe_substAlgHom]

private lemma subst_one_sub_exp_neg_neg_evalNegHom_log :
    (-PowerSeries.evalNegHom (PowerSeries.log ℚ)).subst
        (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = PowerSeries.X := by
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (S := ℚ) (by simp)
  have hU := PowerSeries.hasSubst_one_sub_exp_neg
  have hlog : PowerSeries.evalNegHom (PowerSeries.log ℚ) =
      (PowerSeries.log ℚ).subst (-PowerSeries.X) := by
    rw [evalNegHom_eq_rescale_neg_one, PowerSeries.rescale_eq_subst, neg_one_smul]
  have hexp : PowerSeries.evalNegHom (PowerSeries.exp ℚ) =
      (PowerSeries.exp ℚ).subst (-PowerSeries.X) := by
    rw [evalNegHom_eq_rescale_neg_one, PowerSeries.rescale_eq_subst, neg_one_smul]
  have hinner :
      (-PowerSeries.X : PowerSeries ℚ).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
        (PowerSeries.exp ℚ - 1).subst (-PowerSeries.X) := by
    rw [subst_neg_series hU, PowerSeries.subst_X hU, PowerSeries.subst_sub hnegX,
      PowerSeries.subst_one, hexp]
    ring
  rw [subst_neg_series hU, hlog, PowerSeries.subst_comp_subst_apply hnegX hU, hinner,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hnegX,
    PowerSeries.subst_log_exp_sub_one ℚ, PowerSeries.subst_X hnegX, neg_neg]

private lemma X_pow_mul_shiftedMultiLogSeries' (k : List ℤ) :
    (PowerSeries.X : PowerSeries ℚ) ^ k.length * shiftedMultiLogSeries k = multiLogSeries ℚ k := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_multiLog]
  split_ifs with h
  · simp [Nat.sub_add_cancel h]
  · simp [MultiLogarithm.multiLogCoeff_eq_zero_of_lt (Nat.lt_of_not_ge h)]

private lemma multiLogSeries_replicate_one' (r : ℕ) :
    multiLogSeries ℚ (List.replicate r 1) =
      (1 / (r.factorial : ℚ)) • (-PowerSeries.evalNegHom (PowerSeries.log ℚ)) ^ r :=
  (PowerSeries.multiLog_replicate_one (R := ℚ) r).trans (by simp [PowerSeries.evalNegHom])

private lemma subst_one_sub_exp_neg_multiLogSeries_replicate_one (r : ℕ) :
    (multiLogSeries ℚ (List.replicate r 1)).subst
        (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
      (1 / (r.factorial : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ r := by
  rw [multiLogSeries_replicate_one', PowerSeries.subst_smul PowerSeries.hasSubst_one_sub_exp_neg,
    PowerSeries.subst_pow PowerSeries.hasSubst_one_sub_exp_neg,
    subst_one_sub_exp_neg_neg_evalNegHom_log]

private lemma multiLogCoeff_length' (k : List ℤ) :
    multiLogCoeff k k.length = ∏ i : Fin k.length, (((i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ := by
  have hst := MultiLogarithm.multiStirlingFirst_length k
  rw [MultiLogarithm.multiStirlingFirst_def, div_eq_mul_inv, ← Finset.prod_inv_distrib] at hst
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.length)) hst

private lemma evalNegHom_bernoulli_mul_one_sub_exp_neg :
    PowerSeries.evalNegHom (bernoulliPowerSeries ℚ) *
        (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = PowerSeries.X := by
  have h := congrArg PowerSeries.evalNegHom (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  rw [map_mul, map_sub, map_one, PowerSeries.evalNegHom_X] at h
  have h1 : PowerSeries.evalNegHom (bernoulliPowerSeries ℚ) *
      (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
      -(PowerSeries.evalNegHom (bernoulliPowerSeries ℚ) *
        (PowerSeries.evalNegHom (PowerSeries.exp ℚ) - 1)) := by ring
  rw [h1, h, neg_neg]

private lemma one_sub_exp_neg_pow_mul_higherOrderBernoulliPoly (r : ℕ) :
    (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ r *
        PowerSeries.higherOrderBernoulliPoly r (r : ℚ) = PowerSeries.X ^ r := by
  rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp]
  have hexp_mul : PowerSeries.evalNegHom (PowerSeries.exp ℚ) ^ r *
      PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) = 1 := by
    have hres := congrArg (PowerSeries.rescale (-1 : ℚ))
      (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) r)
    rw [map_pow, PowerSeries.rescale_rescale] at hres
    have hpow : PowerSeries.evalNegHom (PowerSeries.exp ℚ) ^ r =
        PowerSeries.rescale (-(r : ℚ)) (PowerSeries.exp ℚ) := by
      simpa [evalNegHom_eq_rescale_neg_one, mul_neg_one] using hres
    rw [hpow, PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel]
    simp [PowerSeries.rescale_zero, PowerSeries.constantCoeff_exp]
  have h1 : (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ) : PowerSeries ℚ) =
      PowerSeries.evalNegHom (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
    rw [mul_sub, mul_one, mul_comm, PowerSeries.exp_mul_exp_neg_eq_one]
  have hB : bernoulliPowerSeries ℚ ^ r * (PowerSeries.exp ℚ - 1) ^ r = PowerSeries.X ^ r := by
    rw [← mul_pow, bernoulliPowerSeries_mul_exp_sub_one]
  rw [h1, mul_pow, ← mul_assoc, mul_right_comm (PowerSeries.evalNegHom (PowerSeries.exp ℚ) ^ r),
    mul_assoc _ (bernoulliPowerSeries ℚ ^ r), hB, mul_right_comm, hexp_mul, one_mul]

section MultiBernoulli

/-- Dividing `multiBernoulli k n` by $n!$ recovers the $n$-th coefficient of
`multiBernoulliSeries k`. -/
theorem multiBernoulli_div_factorial (k : List ℤ) (n : ℕ) :
    multiBernoulli k n / (n.factorial : ℚ) = PowerSeries.coeff n (multiBernoulliSeries k) := by
  rw [multiBernoulli_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Constant coefficient $B_0^{(k_1, \dots, k_r)} = \prod_{i=0}^{r-1} (i + 1)^{-k_i}$. -/
@[simp, grind =]
theorem constantCoeff_multiBernoulliSeries (k : List ℤ) :
    PowerSeries.constantCoeff (multiBernoulliSeries k) = multiLogCoeff k k.length := by
  have h0 : MvPowerSeries.constantCoeff (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = 0 := by
    rw [← PowerSeries.constantCoeff_eq, constantCoeff_one_sub_exp_neg]
  rw [multiBernoulliSeries_def, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0, Algebra.algebraMap_self_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftedMultiLogSeries, zero_add]

/-- At the empty index list, `multiBernoulliSeries [] = 1`. -/
@[simp, grind =]
theorem multiBernoulliSeries_nil : multiBernoulliSeries [] = 1 := by
  rw [multiBernoulliSeries_def]
  have hshift : shiftedMultiLogSeries [] = 1 := by
    ext n
    cases n <;> simp
  rw [hshift, PowerSeries.subst_one]

/-- Empty-index multi-Bernoulli numbers: $B_n^{()} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem multiBernoulli_nil (n : ℕ) : multiBernoulli [] n = if n = 0 then 1 else 0 := by
  rw [multiBernoulli_def, multiBernoulliSeries_nil, PowerSeries.coeff_one]
  cases n <;> simp

/-- Defining functional identity (equation (7)):
$(1 - e^{-X})^{|k|} \mathcal{B}^{(k)}(X) = \mathrm{Li}_k(1 - e^{-X})$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_exp_neg_pow_mul_multiBernoulliSeries (k : List ℤ) :
    (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ k.length * multiBernoulliSeries k =
      (multiLogSeries ℚ k).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) := by
  rw [multiBernoulliSeries_def, ← X_pow_mul_shiftedMultiLogSeries' k,
    PowerSeries.subst_mul PowerSeries.hasSubst_one_sub_exp_neg,
    PowerSeries.subst_pow PowerSeries.hasSubst_one_sub_exp_neg,
    PowerSeries.subst_X PowerSeries.hasSubst_one_sub_exp_neg]

/-- Series expansion of `multiBernoulliSeries` (equation (7) of the paper). -/
theorem multiBernoulliSeries_eq_mk (k : List ℤ) :
    multiBernoulliSeries k = PowerSeries.mk fun n ↦ multiBernoulli k n / (n.factorial : ℚ) := by
  ext n
  rw [PowerSeries.coeff_mk, multiBernoulli_div_factorial]

/-- Zeroth multi-Bernoulli number:
$B_0^{(k_1, \dots, k_r)} = \prod_{i=0}^{r-1} (i + 1)^{-k_i}$. -/
theorem multiBernoulli_zero_right_eq_prod (k : List ℤ) :
    multiBernoulli k 0 = ∏ i : Fin k.length, (((i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ := by
  rw [multiBernoulli_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_multiBernoulliSeries,
    multiLogCoeff_length']

/-- Every multi-Bernoulli number at index $n = 0$ is nonzero: $B_0^{(k_1, \dots, k_r)} \neq 0$. -/
theorem multiBernoulli_zero_right_ne_zero (k : List ℤ) : multiBernoulli k 0 ≠ 0 := by
  rw [multiBernoulli_zero_right_eq_prod, Finset.prod_ne_zero_iff]
  intro i _
  exact inv_ne_zero (zpow_ne_zero _ (Nat.cast_add_one_pos i.1).ne')

/-- Depth-$1$ specialization to Kaneko's `PowerSeries.intPolyBernoulliSeries`. -/
@[simp, grind =]
theorem multiBernoulliSeries_singleton (a : ℤ) :
    multiBernoulliSeries [a] = PowerSeries.intPolyBernoulliSeries a := by
  have h1 := one_sub_exp_neg_pow_mul_multiBernoulliSeries [a]
  have hsing : multiLogSeries ℚ [a] = PowerSeries.polylogSeries a := by
    ext n
    cases n with
    | zero => simp [PowerSeries.coeff_polylogSeries_zero, PowerSeries.coeff_multiLog]
    | succ m => simp [PowerSeries.coeff_multiLog]
  rw [List.length_singleton, pow_one, hsing,
    PowerSeries.subst_one_sub_exp_neg_polylogSeries] at h1
  exact mul_left_cancel₀ one_sub_exp_neg_ne_zero h1

/-- Depth-$1$ specialization to Kaneko's poly-Bernoulli numbers: $B_n^{([a])} = B_n^{(a)}$. -/
@[simp, grind =]
theorem multiBernoulli_singleton (a : ℤ) (n : ℕ) :
    multiBernoulli [a] n = Bernoulli.intPolyBernoulli a n := by
  rw [multiBernoulli_def, multiBernoulliSeries_singleton, PowerSeries.coeff_intPolyBernoulliSeries,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Repeated-unit specialization $\mathcal{B}^{(\{1\}^r)}(X) =
$\frac{1}{r!} \mathcal{B}^{(r)}(-X)$. -/
theorem multiBernoulliSeries_replicate_one (r : ℕ) :
    multiBernoulliSeries (List.replicate r 1) =
      (1 / (r.factorial : ℚ)) • PowerSeries.evalNegHom (PowerSeries.higherOrderBernoulli ℚ r) := by
  have hL := one_sub_exp_neg_pow_mul_multiBernoulliSeries (List.replicate r 1)
  rw [List.length_replicate, subst_one_sub_exp_neg_multiLogSeries_replicate_one] at hL
  refine mul_left_cancel₀ (pow_ne_zero r one_sub_exp_neg_ne_zero) ?_
  rw [hL, mul_smul_comm, PowerSeries.higherOrderBernoulli_eq_pow, map_pow,
    mul_comm _ (PowerSeries.evalNegHom _ ^ r), ← mul_pow, evalNegHom_bernoulli_mul_one_sub_exp_neg]

/-- Polynomial evaluation form $\mathcal{B}^{(\{1\}^r)}(X) = \frac{1}{r!} \mathcal{B}^{(r)}(r, X)$
(line 139 of the paper). -/
theorem multiBernoulliSeries_replicate_one_eq_poly (r : ℕ) :
    multiBernoulliSeries (List.replicate r 1) =
      (1 / (r.factorial : ℚ)) • PowerSeries.higherOrderBernoulliPoly r (r : ℚ) := by
  have hL := one_sub_exp_neg_pow_mul_multiBernoulliSeries (List.replicate r 1)
  rw [List.length_replicate, subst_one_sub_exp_neg_multiLogSeries_replicate_one] at hL
  refine mul_left_cancel₀ (pow_ne_zero r one_sub_exp_neg_ne_zero) ?_
  rw [hL, mul_smul_comm, one_sub_exp_neg_pow_mul_higherOrderBernoulliPoly]

/-- Repeated-unit specialization $B_n^{(\{1\}^r)} = \frac{1}{r!} (-1)^n B_n^{(r)}$
(lines 84 and 139). -/
theorem multiBernoulli_replicate_one (r n : ℕ) :
    multiBernoulli (List.replicate r 1) n =
      (-1 : ℚ) ^ n * _root_.higherOrderBernoulli r n / (r.factorial : ℚ) := by
  rw [multiBernoulli_def, multiBernoulliSeries_replicate_one, PowerSeries.coeff_smul, smul_eq_mul,
    evalNegHom_eq_rescale_neg_one, PowerSeries.coeff_rescale,
    PowerSeries.coeff_higherOrderBernoulli, Algebra.algebraMap_self, RingHom.id_apply]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Polynomial-evaluation specialization $B_n^{(\{1\}^r)} = \frac{1}{r!} B_n^{(r)}(r)$
(line 139). -/
theorem multiBernoulli_replicate_one_eq_eval (r n : ℕ) :
    multiBernoulli (List.replicate r 1) n =
      (Polynomial.higherOrderBernoulli r n).eval (r : ℚ) / (r.factorial : ℚ) := by
  rw [multiBernoulli_def, multiBernoulliSeries_replicate_one_eq_poly, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

end MultiBernoulli

section MultiLah

/-- Dividing `multiLah k n` by $n!$ recovers the $n$-th coefficient of `multiLahSeries k`. -/
theorem multiLah_div_factorial (k : List ℤ) (n : ℕ) :
    multiLah k n / (n.factorial : ℚ) = PowerSeries.coeff n (multiLahSeries k) := by
  rw [multiLah_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At the empty index list, `multiLahSeries [] = 1`. -/
@[simp, grind =]
theorem multiLahSeries_nil : multiLahSeries [] = 1 := by
  rw [multiLahSeries_def, List.length_nil, PowerSeries.invOneSubPow_zero, Units.val_one, one_mul,
    PowerSeries.multiLog_nil, PowerSeries.subst_one]

/-- Empty-index multi-Lah numbers: $L^{()}(n, 0) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem multiLah_nil (n : ℕ) : multiLah [] n = if n = 0 then 1 else 0 := by
  rw [multiLah_def, multiLahSeries_nil, PowerSeries.coeff_one]
  cases n <;> simp

/-- Multiplication by $(1 - X)^{|k|}$ clears the denominator in `multiLahSeries`:
$(1 - X)^{|k|} \mathcal{L}^{(k)}(X) = \mathrm{Li}_k(1 - e^{-X})$. -/
theorem one_sub_X_pow_mul_multiLahSeries (k : List ℤ) :
    (1 - PowerSeries.X) ^ k.length * multiLahSeries k =
      (multiLogSeries ℚ k).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) := by
  rw [multiLahSeries_def, ← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    (PowerSeries.invOneSubPow ℚ k.length).inv_val, one_mul]

/-- Divisibility of `multiLahSeries k` by $X^{|k|}$. -/
theorem X_pow_dvd_multiLahSeries (k : List ℤ) :
    (PowerSeries.X : PowerSeries ℚ) ^ k.length ∣ multiLahSeries k := by
  rw [multiLahSeries_def]
  refine dvd_mul_of_dvd_right ?_ _
  change (PowerSeries.X : PowerSeries ℚ) ^ k.length ∣
    (multiLogSeries ℚ k).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ))
  rw [← X_pow_mul_shiftedMultiLogSeries' k,
    PowerSeries.subst_mul PowerSeries.hasSubst_one_sub_exp_neg,
    PowerSeries.subst_pow PowerSeries.hasSubst_one_sub_exp_neg,
    PowerSeries.subst_X PowerSeries.hasSubst_one_sub_exp_neg]
  exact dvd_mul_of_dvd_left
    (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr constantCoeff_one_sub_exp_neg) k.length) _

/-- Vanishing of coefficients below depth $|k|$ in `multiLahSeries k`. -/
theorem coeff_multiLahSeries_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    PowerSeries.coeff n (multiLahSeries k) = 0 :=
  PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_multiLahSeries k) n h

/-- Vanishing of multi-Lah numbers below depth $|k|$: $L^{(k)}(n, |k|) = 0$ for $n < |k|$. -/
theorem multiLah_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    multiLah k n = 0 := by
  rw [multiLah_def, coeff_multiLahSeries_eq_zero_of_lt h, mul_zero]

/-- Coefficient formula $[X^n]\mathcal{L}^{(k)}(X) = L^{(k)}(n, |k|) / n!$. -/
@[simp, grind =]
theorem coeff_multiLahSeries (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (multiLahSeries k) = multiLah k n / (n.factorial : ℚ) :=
  (multiLah_div_factorial k n).symm

/-- Series expansion of `multiLahSeries` (equation (8) of the paper). -/
theorem multiLahSeries_eq_mk (k : List ℤ) :
    multiLahSeries k = PowerSeries.mk fun n ↦ multiLah k n / (n.factorial : ℚ) := by
  ext n
  simp

/-- Specialization $\mathcal{L}^{(\{1\}^r)}(X) = \frac{1}{r!} \left(\frac{X}{1 - X}\right)^r$
(equation (10)). -/
theorem multiLahSeries_replicate_one (r : ℕ) :
    multiLahSeries (List.replicate r 1) =
      (1 / (r.factorial : ℚ)) •
        ((PowerSeries.X : PowerSeries ℚ) ^ r * (PowerSeries.invOneSubPow ℚ r).val) := by
  rw [multiLahSeries_def, List.length_replicate]
  change (PowerSeries.invOneSubPow ℚ r).val *
      (multiLogSeries ℚ (List.replicate r 1)).subst
        (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = _
  rw [subst_one_sub_exp_neg_multiLogSeries_replicate_one, mul_smul_comm, mul_comm]

/-- Coefficient formula $\frac{1}{r!} \left(\frac{X}{1 - X}\right)^r =
\sum_{n=r}^{\infty} L(n, r) \frac{X^n}{n!}$ (equation (10)). -/
theorem coeff_inv_factorial_smul_X_pow_mul_invOneSubPow (n r : ℕ) :
    PowerSeries.coeff n
        ((1 / (r.factorial : ℚ)) •
          ((PowerSeries.X : PowerSeries ℚ) ^ r * (PowerSeries.invOneSubPow ℚ r).val)) =
      (Nat.lahNumber n r : ℚ) / (n.factorial : ℚ) := by
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hrn
  · cases r with
    | zero =>
      rw [PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one]
      cases n with
      | zero => simp
      | succ m => simp [Nat.lahNumber_succ_zero]
    | succ r' =>
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hrn)
      rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        Nat.add_sub_cancel]
      have hfac := Nat.factorial_mul_lahNumber (Nat.succ_pos (n' + r')) (Nat.succ_pos r')
      simp only [Nat.succ_eq_add_one, ← add_assoc, Nat.add_sub_cancel] at hfac ⊢
      have hfacq : ((r' + 1).factorial : ℚ) * (Nat.lahNumber (n' + r' + 1) (r' + 1) : ℚ) =
          ((n' + r' + 1).factorial : ℚ) * ((n' + r').choose r' : ℚ) := by exact_mod_cast hfac
      rw [show (Nat.choose (r' + n') r' : ℚ) = ((n' + r').choose r' : ℚ) by
        rw [Nat.choose_symm_add, add_comm r' n', Nat.choose_symm_add]]
      have hr0 : ((r' + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn0 : ((n' + r' + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp; linarith
  · rw [Nat.lahNumber_eq_zero_of_lt (Nat.lt_of_not_ge hrn), Nat.cast_zero, zero_div, mul_zero]

/-- Repeated-unit specialization $L^{(\{1\}^r)}(n, r) = L(n, r)$ (equation (9)). -/
theorem multiLah_replicate_one (r n : ℕ) :
    multiLah (List.replicate r 1) n = (Nat.lahNumber n r : ℚ) := by
  rw [multiLah_def, multiLahSeries_replicate_one, coeff_inv_factorial_smul_X_pow_mul_invOneSubPow,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end MultiLah

section MultiStirlingFirst

/-- Definitional unfolding of `unsignedMultiStirlingFirst`. -/
theorem unsignedMultiStirlingFirst_def (k : List ℤ) (n : ℕ) :
    unsignedMultiStirlingFirst k n = (n.factorial : ℚ) * multiLogCoeff k n :=
  MultiLogarithm.multiStirlingFirst_def k n

/-- Dividing `unsignedMultiStirlingFirst k n` by $n!$ recovers `multiLogCoeff k n`. -/
theorem unsignedMultiStirlingFirst_div_factorial (k : List ℤ) (n : ℕ) :
    unsignedMultiStirlingFirst k n / (n.factorial : ℚ) = multiLogCoeff k n := by
  rw [unsignedMultiStirlingFirst_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Vanishing of `unsignedMultiStirlingFirst k n` for $n < |k|$. -/
theorem unsignedMultiStirlingFirst_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    unsignedMultiStirlingFirst k n = 0 :=
  MultiLogarithm.multiStirlingFirst_eq_zero_of_lt h

/-- Empty-index unsigned multi-Stirling numbers of the first kind:
$\genfrac{[}{]}{0pt}{}{n}{\varnothing} = \delta_{n, 0}$. -/
theorem unsignedMultiStirlingFirst_nil (n : ℕ) :
    unsignedMultiStirlingFirst [] n = if n = 0 then 1 else 0 :=
  MultiLogarithm.multiStirlingFirst_nil n

/-- Diagonal value at depth $n = |k|$:
$\genfrac{[}{]}{0pt}{}{r}{k_1, \dots, k_r} = r! \prod_{i=0}^{r-1} (i + 1)^{-k_i}$. -/
theorem unsignedMultiStirlingFirst_length (k : List ℤ) :
    unsignedMultiStirlingFirst k k.length =
      (k.length.factorial : ℚ) * ∏ i : Fin k.length, (((i : ℕ) + 1 : ℚ) ^ k[i])⁻¹ := by
  rw [unsignedMultiStirlingFirst_def, multiLogCoeff_length']

/-- Coefficient extraction for `multiLogSeries ℚ k` (equation (28)). -/
theorem coeff_multiLogSeries_eq_unsignedMultiStirlingFirst (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (multiLogSeries ℚ k) =
      unsignedMultiStirlingFirst k n / (n.factorial : ℚ) :=
  PowerSeries.coeff_multiLog_eq_multiStirlingFirst (R := ℚ) k n

/-- Series expansion of `multiLogSeries ℚ k` in unsigned multi-Stirling numbers of the first
kind (equation (28)). -/
theorem multiLogSeries_eq_mk_unsignedMultiStirlingFirst (k : List ℤ) :
    multiLogSeries ℚ k =
      PowerSeries.mk fun n ↦ unsignedMultiStirlingFirst k n / (n.factorial : ℚ) := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_multiLogSeries_eq_unsignedMultiStirlingFirst]

/-- Repeated-unit specialization $\genfrac{[}{]}{0pt}{}{n}{\{1\}^r} = \genfrac{[}{]}{0pt}{}{n}{r}$
(equation (29)). -/
theorem unsignedMultiStirlingFirst_replicate_one (r n : ℕ) :
    unsignedMultiStirlingFirst (List.replicate r 1) n = (Nat.stirlingFirst n r : ℚ) :=
  MultiLogarithm.multiStirlingFirst_replicate_one r n

/-- Dividing `signedMultiStirlingFirst k n` by $n!$ recovers the $n$-th coefficient of
$(-1)^{|k|} \mathrm{Li}_k(-X)$. -/
theorem signedMultiStirlingFirst_div_factorial (k : List ℤ) (n : ℕ) :
    signedMultiStirlingFirst k n / (n.factorial : ℚ) =
      PowerSeries.coeff n
        ((-1 : ℚ) ^ k.length • PowerSeries.evalNegHom (multiLogSeries ℚ k)) := by
  rw [signedMultiStirlingFirst_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Vanishing of `signedMultiStirlingFirst k n` for $n < |k|$. -/
theorem signedMultiStirlingFirst_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    signedMultiStirlingFirst k n = 0 := by
  rw [signedMultiStirlingFirst_def, PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul,
    evalNegHom_eq_rescale_neg_one, PowerSeries.coeff_rescale, PowerSeries.coeff_multiLog,
    MultiLogarithm.multiLogCoeff_eq_zero_of_lt h, map_zero, mul_zero, mul_zero, mul_zero]

/-- Empty-index signed multi-Stirling numbers of the first kind:
$S^{(\varnothing)}(n, 0) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem signedMultiStirlingFirst_nil (n : ℕ) :
    signedMultiStirlingFirst [] n = if n = 0 then 1 else 0 := by
  rw [signedMultiStirlingFirst_def, List.length_nil, pow_zero, one_smul,
    PowerSeries.multiLog_nil, map_one, PowerSeries.coeff_one]
  cases n <;> simp

/-- Series expansion of $(-1)^{|k|} \mathrm{Li}_k(-X)$ in signed multi-Stirling numbers of the
first kind (equation (11)). -/
theorem signedMultiPolylogSeries_eq_mk_multiStirlingFirst (k : List ℤ) :
    (-1 : ℚ) ^ k.length • PowerSeries.evalNegHom (multiLogSeries ℚ k) =
      PowerSeries.mk fun n ↦ signedMultiStirlingFirst k n / (n.factorial : ℚ) := by
  ext n
  rw [PowerSeries.coeff_mk, signedMultiStirlingFirst_div_factorial]

/-- Sign relation $S^{(k)}(n, |k|) = (-1)^{n - |k|} \genfrac{[}{]}{0pt}{}{n}{k}$
(generalizing equation (14)). -/
theorem signedMultiStirlingFirst_eq_neg_one_pow_mul_unsigned (k : List ℤ) (n : ℕ) :
    signedMultiStirlingFirst k n = (-1 : ℚ) ^ (n - k.length) * unsignedMultiStirlingFirst k n := by
  by_cases hkn : k.length ≤ n
  · rw [signedMultiStirlingFirst_def, unsignedMultiStirlingFirst_def, PowerSeries.smul_eq_C_mul,
      PowerSeries.coeff_C_mul, evalNegHom_eq_rescale_neg_one, PowerSeries.coeff_rescale,
      PowerSeries.coeff_multiLog, Algebra.algebraMap_self, RingHom.id_apply]
    have hpow : (-1 : ℚ) ^ k.length * (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - k.length) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, pow_add]
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    linear_combination (multiLogCoeff k n * (n.factorial : ℚ)) * hpow
  · have hlt : n < k.length := Nat.lt_of_not_ge hkn
    rw [signedMultiStirlingFirst_eq_zero_of_lt hlt, unsignedMultiStirlingFirst_eq_zero_of_lt hlt,
      mul_zero]

/-- Sign relation $\genfrac{[}{]}{0pt}{}{n}{k} = (-1)^{n - |k|} S^{(k)}(n, |k|)$
(generalizing equation (14)). -/
theorem unsignedMultiStirlingFirst_eq_neg_one_pow_mul_signed (k : List ℤ) (n : ℕ) :
    unsignedMultiStirlingFirst k n = (-1 : ℚ) ^ (n - k.length) * signedMultiStirlingFirst k n := by
  rw [signedMultiStirlingFirst_eq_neg_one_pow_mul_unsigned, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]

/-- Repeated-unit specialization $S^{(\{1\}^r)}(n, r) = S_1(n, r)$ (line 173). -/
theorem signedMultiStirlingFirst_replicate_one (r n : ℕ) :
    signedMultiStirlingFirst (List.replicate r 1) n = (Nat.signedStirlingFirst n r : ℚ) := by
  rw [signedMultiStirlingFirst_eq_neg_one_pow_mul_unsigned, List.length_replicate,
    unsignedMultiStirlingFirst_replicate_one, Nat.signedStirlingFirst_def]
  push_cast
  rfl

/-- Recall of the descending Pochhammer expansion in signed Stirling numbers of the first kind
(equation (12)). -/
theorem descPochhammer_eq_sum_signedStirlingFirst (R : Type*) [Ring R] (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • (Polynomial.X : Polynomial R) ^ k :=
  _root_.descPochhammer_eq_sum_signedStirlingFirst R n

/-- Recall of the ascending Pochhammer expansion in unsigned Stirling numbers of the first kind
(equation (13)). -/
theorem ascPochhammer_eq_sum_stirlingFirst (S : Type*) [Semiring S] (n : ℕ) :
    ascPochhammer S n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : S) • (Polynomial.X : Polynomial S) ^ k :=
  _root_.ascPochhammer_eq_sum_stirlingFirst S n

/-- Recall of the sign relation between signed and unsigned Stirling numbers of the first kind
(equation (14)). -/
theorem signedStirlingFirst_eq_neg_one_pow_mul_stirlingFirst (n k : ℕ) :
    Nat.signedStirlingFirst n k = (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ) :=
  Nat.signedStirlingFirst_def n k

end MultiStirlingFirst

/-- Concrete intended-domain witness on mixed signed multi-index $k = [2, -1]$: verifies nonzero
$B_0^{[2, -1]} = 2$, $L^{[2, -1]}(1, 2) = 0$, $L^{[2, -1]}(2, 2) = 4$, and
$\genfrac{[}{]}{0pt}{}{2}{2, -1} = 4 \neq 1 = \genfrac{[}{]}{0pt}{}{2}{1, 1}$. -/
theorem exists_multiSpecialNumbers_witness :
    multiBernoulli [2, -1] 0 = 2 ∧
      multiLah [2, -1] 1 = 0 ∧
      unsignedMultiStirlingFirst [2, -1] 2 = 4 ∧
      unsignedMultiStirlingFirst [1, 1] 2 = 1 := by
  refine ⟨?_, multiLah_eq_zero_of_lt (by decide : 1 < ([2, -1] : List ℤ).length), ?_, ?_⟩
  · rw [multiBernoulli_zero_right_eq_prod]; simp [Fin.prod_univ_two]; norm_num
  · change unsignedMultiStirlingFirst [2, -1] ([2, -1] : List ℤ).length = 4
    rw [unsignedMultiStirlingFirst_length (k := [2, -1])]; simp [Fin.prod_univ_two]; norm_num
  · rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl,
      unsignedMultiStirlingFirst_replicate_one]
    exact congrArg Nat.cast (Nat.stirlingFirst_self 2)

end Papers.arxiv_2303_00275
