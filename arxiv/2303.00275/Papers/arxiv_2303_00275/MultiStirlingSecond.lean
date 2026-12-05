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
public import Papers.arxiv_2303_00275.FubiniPolynomial
public import Papers.arxiv_2303_00275.MultiPolylogSeries
public import Papers.arxiv_2303_00275.MultiSpecialNumbers

import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Multi-Stirling Numbers of the Second Kind

This module formalizes Section 2 of `arXiv:2303.00275` through Theorem 5 strictly inside
`namespace Papers.arxiv_2303_00275`, proved under standard Lean axioms:

- **Generating series and coefficients (`\eqref{eq18}`)**:
  `multiStirlingSecondSeries` and `multiStirlingSecond`, vanishing below depth $|k|$, diagonal
  equality with `unsignedMultiStirlingFirst`, and power-series expansion.
- **Differential recurrence and repeated-unit closed forms (`\eqref{eq19}`–`\eqref{eq23}`,
  Theorem 1)**:
  `derivative_multiStirlingSecondSeries_append_one`, `multiStirlingSecondSeries_replicate_one`,
  explicit formulas at depths $2$ and $3$, and `theorem1_multiStirlingSecond_replicate_one`
  showing $\genfrac{\{}{\}}{0pt}{}{n}{\{1\}^r} = \genfrac{\{}{\}}{0pt}{}{n}{r}$.
- **Appended-unit identity (`\eqref{eq24}`–`\eqref{eq25}`, Theorem 2)**:
  `theorem2_multiStirlingSecond_append_one_succ` giving
  $\genfrac{\{}{\}}{0pt}{}{n + 1}{k_1, \dots, k_{r-1}, 1} =
  \sum_{m=r-1}^n \binom{n}{m} \genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_{r-1}}$.
- **Expansion in unsigned multi-Stirling numbers of the first kind (`\eqref{eq30}`, Theorem 4)**:
  `theorem4_multiStirlingSecond`.
- **Multi-Lah and Fubini convolution (`\eqref{eq31}`–`\eqref{eq32}`, Theorem 5)**:
  `subst_exp_sub_one_multiLahSeries` and `theorem5_sum_stirlingSecond_mul_multiLah`.
-/

@[expose] public section

namespace Papers.arxiv_2303_00275

open Finset PaperLib

private lemma constantCoeff_one_sub_exp :
    PowerSeries.constantCoeff (1 - PowerSeries.exp ℚ) = 0 := by
  simp [PowerSeries.constantCoeff_exp]

private lemma hasSubst_one_sub_exp :
    PowerSeries.HasSubst (1 - PowerSeries.exp ℚ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_one_sub_exp

private lemma constantCoeff_innerExpSub :
    PowerSeries.constantCoeff (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) = 0 := by
  rw [map_sub, PowerSeries.constantCoeff_one,
    PowerSeries.constantCoeff_subst_exp constantCoeff_one_sub_exp, sub_self]

private lemma hasSubst_innerExpSub :
    PowerSeries.HasSubst (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_innerExpSub

private lemma coeff_one_sub_exp_pow (m n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.exp ℚ) ^ m) =
      (-1 : ℚ) ^ m * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) / (n.factorial : ℚ) := by
  have hneg : (1 - PowerSeries.exp ℚ : PowerSeries ℚ) = (-1 : ℚ) • (PowerSeries.exp ℚ - 1) := by
    rw [PowerSeries.smul_eq_C_mul, map_neg, map_one]
    ring
  rw [hneg, smul_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
    PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply]
  ring

private lemma subst_neg_series {a f : PowerSeries ℚ} (ha : PowerSeries.HasSubst a) :
    (-f).subst a = -(f.subst a) := by
  rw [← PowerSeries.coe_substAlgHom ha, map_neg, PowerSeries.coe_substAlgHom]

private lemma subst_innerExpSub_neg_evalNegHom_log :
    (-PowerSeries.evalNegHom (PowerSeries.log ℚ)).subst
        (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) =
      PowerSeries.exp ℚ - 1 := by
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hlog : PowerSeries.evalNegHom (PowerSeries.log ℚ) =
      (PowerSeries.log ℚ).subst (-PowerSeries.X) := by
    rw [PowerSeries.evalNegHom, PowerSeries.rescale_eq_subst, neg_one_smul]
  have hinner : (-PowerSeries.X : PowerSeries ℚ).subst
      (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) =
      (PowerSeries.exp ℚ - 1).subst (1 - PowerSeries.exp ℚ) := by
    rw [subst_neg_series hasSubst_innerExpSub, PowerSeries.subst_X hasSubst_innerExpSub,
      PowerSeries.subst_sub hasSubst_one_sub_exp, PowerSeries.subst_one]
    ring
  rw [subst_neg_series hasSubst_innerExpSub, hlog,
    PowerSeries.subst_comp_subst_apply hnegX hasSubst_innerExpSub, hinner,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hasSubst_one_sub_exp,
    PowerSeries.subst_log_exp_sub_one ℚ, PowerSeries.subst_X hasSubst_one_sub_exp]
  ring

private lemma subst_exp_sub_one_evalNegHom_exp :
    (PowerSeries.evalNegHom (PowerSeries.exp ℚ)).subst (PowerSeries.exp ℚ - 1) =
      (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ) := by
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hexp : PowerSeries.evalNegHom (PowerSeries.exp ℚ) =
      (PowerSeries.exp ℚ).subst (-PowerSeries.X) := by
    rw [PowerSeries.evalNegHom, PowerSeries.rescale_eq_subst, neg_one_smul]
  have hneg : (-PowerSeries.X : PowerSeries ℚ).subst (PowerSeries.exp ℚ - 1) =
      1 - PowerSeries.exp ℚ := by
    rw [subst_neg_series PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one]
    ring
  rw [hexp, PowerSeries.subst_comp_subst_apply hnegX PowerSeries.HasSubst.exp_sub_one, hneg]

private lemma coeff_one_innerExpSub :
    PowerSeries.coeff 1 (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) = 1 := by
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.one_ne_zero),
    zero_sub, PowerSeries.coeff_one_subst constantCoeff_one_sub_exp, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coeff_exp, map_sub, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.one_ne_zero), PowerSeries.coeff_exp]
  norm_num

/-! ### Generating series and coefficient API (`\eqref{eq18}`) -/

/-- At the empty index list, `multiStirlingSecondSeries [] = 1`. -/
@[simp, grind =]
theorem multiStirlingSecondSeries_nil : multiStirlingSecondSeries [] = 1 := by
  rw [multiStirlingSecondSeries_def, PowerSeries.multiLog_nil, PowerSeries.subst_one]

/-- Divisibility of `multiStirlingSecondSeries k` by $X^{|k|}$. -/
theorem X_pow_dvd_multiStirlingSecondSeries (k : List ℤ) :
    (PowerSeries.X : PowerSeries ℚ) ^ k.length ∣ multiStirlingSecondSeries k := by
  rw [multiStirlingSecondSeries_def]
  exact PowerSeries.X_pow_dvd_subst constantCoeff_innerExpSub
    ⟨shiftedMultiLogSeries k, (X_pow_mul_shiftedMultiLogSeries k).symm⟩

/-- Vanishing below depth $|k|$ in `multiStirlingSecondSeries k`. -/
theorem coeff_multiStirlingSecondSeries_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    PowerSeries.coeff n (multiStirlingSecondSeries k) = 0 :=
  PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_multiStirlingSecondSeries k) n h

/-- Constant term of `multiStirlingSecondSeries k` is $1$ when $k = []$ and $0$ otherwise. -/
@[simp, grind =]
theorem constantCoeff_multiStirlingSecondSeries (k : List ℤ) :
    PowerSeries.constantCoeff (multiStirlingSecondSeries k) = if k = [] then 1 else 0 := by
  cases k with
  | nil => simp
  | cons a ks =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (List.cons_ne_nil a ks)),
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_multiStirlingSecondSeries_eq_zero_of_lt (by simp)]

/-- Leading depth-$|k|$ coefficient of `multiStirlingSecondSeries k`:
$[X^{|k|}]\mathrm{Li}_k(1 - e^{1 - e^X}) = [X^{|k|}]\mathrm{Li}_k(X)$. -/
theorem coeff_length_multiStirlingSecondSeries (k : List ℤ) :
    PowerSeries.coeff k.length (multiStirlingSecondSeries k) = multiLogCoeff k k.length := by
  have hord : (k.length : ℕ∞) ≤ (multiLogSeries ℚ k).order :=
    PowerSeries.nat_le_order _ _ fun m hm ↦ by
      rw [coeff_multiLogSeries, Algebra.algebraMap_self, RingHom.id_apply]
      exact multiLogCoeff_eq_zero_of_lt hm
  rw [multiStirlingSecondSeries_def]
  change PowerSeries.coeff k.length
    ((multiLogSeries ℚ k).subst (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ))) = _
  rw [PowerSeries.coeff_subst_eq_mul_pow constantCoeff_innerExpSub hord,
    Algebra.algebraMap_self, RingHom.id_apply, coeff_multiLogSeries, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_one_innerExpSub, one_pow, mul_one]

/-- Dividing `multiStirlingSecond k n` by $n!$ recovers the $n$-th coefficient of
`multiStirlingSecondSeries k`. -/
theorem multiStirlingSecond_div_factorial (k : List ℤ) (n : ℕ) :
    multiStirlingSecond k n / (n.factorial : ℚ) =
      PowerSeries.coeff n (multiStirlingSecondSeries k) := by
  rw [multiStirlingSecond_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Vanishing below depth $|k|$: $\genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r} = 0$ for
$n < |k|$. -/
theorem multiStirlingSecond_eq_zero_of_lt {k : List ℤ} {n : ℕ} (h : n < k.length) :
    multiStirlingSecond k n = 0 := by
  rw [multiStirlingSecond_def, coeff_multiStirlingSecondSeries_eq_zero_of_lt h, mul_zero]

/-- Empty-index multi-Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{n}{\varnothing} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem multiStirlingSecond_nil (n : ℕ) : multiStirlingSecond [] n = if n = 0 then 1 else 0 := by
  rw [multiStirlingSecond_def, multiStirlingSecondSeries_nil, PowerSeries.coeff_one]
  cases n <;> simp

/-- Diagonal value at depth $n = |k|$:
$\genfrac{\{}{\}}{0pt}{}{r}{k_1, \dots, k_r} = \genfrac{[}{]}{0pt}{}{r}{k_1, \dots, k_r}$. -/
theorem multiStirlingSecond_length (k : List ℤ) :
    multiStirlingSecond k k.length = unsignedMultiStirlingFirst k k.length := by
  rw [multiStirlingSecond_def, coeff_length_multiStirlingSecondSeries,
    unsignedMultiStirlingFirst_def]

/-- The diagonal multi-Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{r}{k}$ is
strictly nonzero for every index tuple $k \in \mathbb{Z}^r$. -/
theorem multiStirlingSecond_length_ne_zero (k : List ℤ) :
    multiStirlingSecond k k.length ≠ 0 := by
  rw [multiStirlingSecond_def, coeff_length_multiStirlingSecondSeries]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.length))
    (multiLogCoeff_length_ne_zero k)

/-- Series expansion of `multiStirlingSecondSeries` (`\eqref{eq18}`). -/
theorem multiStirlingSecondSeries_eq_mk (k : List ℤ) :
    multiStirlingSecondSeries k =
      PowerSeries.mk fun n ↦ multiStirlingSecond k n / (n.factorial : ℚ) := by
  ext n
  rw [PowerSeries.coeff_mk, multiStirlingSecond_div_factorial]

/-- Coefficient extraction for `multiStirlingSecondSeries`. -/
@[simp, grind =]
theorem coeff_multiStirlingSecondSeries (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (multiStirlingSecondSeries k) =
      multiStirlingSecond k n / (n.factorial : ℚ) :=
  (multiStirlingSecond_div_factorial k n).symm

/-! ### Differential recurrence and closed forms (`\eqref{eq19}`–`\eqref{eq23}`) -/

/-- Formal derivative identity (`\eqref{eq19}`):
$\frac{d}{dX} \mathrm{Li}_{k_1, \dots, k_{r-1}, 1}(1 - e^{1 - e^X}) =
e^X \mathrm{Li}_{k_1, \dots, k_{r-1}}(1 - e^{1 - e^X})$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem derivative_multiStirlingSecondSeries_append_one (ks : List ℤ) :
    PowerSeries.derivative (multiStirlingSecondSeries (ks ++ [1])) =
      PowerSeries.exp ℚ * multiStirlingSecondSeries ks := by
  let U : PowerSeries ℚ := 1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)
  have hU_deriv : PowerSeries.derivative U = PowerSeries.exp ℚ * (1 - U) := by
    have h1 : PowerSeries.derivative (1 - PowerSeries.exp ℚ) = -PowerSeries.exp ℚ := by
      rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_exp, zero_sub]
    dsimp only [U]
    rw [map_sub, PowerSeries.derivative_one, zero_sub,
      PowerSeries.derivative_subst hasSubst_one_sub_exp, PowerSeries.derivative_exp, h1]
    ring
  have hsub_1mX : (1 - PowerSeries.X : PowerSeries ℚ).subst U = 1 - U := by
    rw [PowerSeries.subst_sub hasSubst_innerExpSub, PowerSeries.subst_one,
      PowerSeries.subst_X hasSubst_innerExpSub]
  calc
    PowerSeries.derivative (multiStirlingSecondSeries (ks ++ [1]))
        = (PowerSeries.derivative (multiLogSeries ℚ (ks ++ [1]))).subst U *
            PowerSeries.derivative U :=
          PowerSeries.derivative_subst hasSubst_innerExpSub
    _ = PowerSeries.exp ℚ * ((1 - PowerSeries.X : PowerSeries ℚ).subst U *
          (PowerSeries.derivative (multiLogSeries ℚ (ks ++ [1]))).subst U) := by
          rw [hU_deriv, hsub_1mX]
          ring
    _ = PowerSeries.exp ℚ *
          ((1 - PowerSeries.X) *
            PowerSeries.derivative (multiLogSeries ℚ (ks ++ [1]))).subst U := by
          rw [PowerSeries.subst_mul hasSubst_innerExpSub]
    _ = PowerSeries.exp ℚ * multiStirlingSecondSeries ks := by
          rw [one_sub_X_mul_derivative_multiLogSeries_concat_one, multiStirlingSecondSeries_def]

/-- Repeated-unit power identity (`\eqref{eq23}`):
$\mathrm{Li}_{\{1\}^r}(1 - e^{1 - e^X}) = \frac{1}{r!}(e^X - 1)^r$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem multiStirlingSecondSeries_replicate_one (r : ℕ) :
    multiStirlingSecondSeries (List.replicate r 1) =
      (1 / (r.factorial : ℚ)) • (PowerSeries.exp ℚ - 1) ^ r := by
  rw [multiStirlingSecondSeries_def]
  change (multiLogSeries ℚ (List.replicate r 1)).subst _ = _
  rw [multiLogSeries_replicate_one, PowerSeries.subst_smul hasSubst_innerExpSub,
    PowerSeries.subst_pow hasSubst_innerExpSub, subst_innerExpSub_neg_evalNegHom_log]

/-- Identification of `multiStirlingSecondSeries (List.replicate r 1)` with
`PowerSeries.stirlingSecondPow ℚ r` (`\eqref{eq23}`). -/
theorem multiStirlingSecondSeries_replicate_one_eq_stirlingSecondPow (r : ℕ) :
    multiStirlingSecondSeries (List.replicate r 1) = PowerSeries.stirlingSecondPow ℚ r := by
  rw [multiStirlingSecondSeries_replicate_one,
    stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- Derivative identity at depth $2$ for $(1, 1)$ (`\eqref{eq20}`):
$\frac{d}{dX} \mathrm{Li}_{1, 1}(1 - e^{1 - e^X}) = e^X (e^X - 1)$. -/
theorem derivative_multiStirlingSecondSeries_two_ones :
    PowerSeries.derivative (multiStirlingSecondSeries [1, 1]) =
      PowerSeries.exp ℚ * (PowerSeries.exp ℚ - 1) := by
  have h := derivative_multiStirlingSecondSeries_append_one [1]
  have h1 : multiStirlingSecondSeries [1] = PowerSeries.exp ℚ - 1 := by
    simpa [List.replicate_one] using multiStirlingSecondSeries_replicate_one 1
  simpa [h1] using h

/-- Closed form at depth $2$ for $(1, 1)$ (`\eqref{eq21}`):
$\mathrm{Li}_{1, 1}(1 - e^{1 - e^X}) = \frac{1}{2!}(e^X - 1)^2$. -/
theorem multiStirlingSecondSeries_two_ones :
    multiStirlingSecondSeries [1, 1] = (1 / 2 : ℚ) • (PowerSeries.exp ℚ - 1) ^ 2 := by
  simpa [Nat.factorial] using multiStirlingSecondSeries_replicate_one 2

/-- Closed form at depth $3$ for $(1, 1, 1)$ (`\eqref{eq22}`):
$\mathrm{Li}_{1, 1, 1}(1 - e^{1 - e^X}) = \frac{1}{3!}(e^X - 1)^3$. -/
theorem multiStirlingSecondSeries_three_ones :
    multiStirlingSecondSeries [1, 1, 1] = (1 / 6 : ℚ) • (PowerSeries.exp ℚ - 1) ^ 3 := by
  simpa [Nat.factorial] using multiStirlingSecondSeries_replicate_one 3

/-! ### Theorems 1, 2, 4, and 5 -/

/-- **Theorem 1** of `arXiv:2303.00275` for all $n, r \in \mathbb{N}$:
$\genfrac{\{}{\}}{0pt}{}{n}{\{1\}^r} = \genfrac{\{}{\}}{0pt}{}{n}{r}$ (`Nat.stirlingSecond n r`). -/
theorem multiStirlingSecond_replicate_one (r n : ℕ) :
    multiStirlingSecond (List.replicate r 1) n = (Nat.stirlingSecond n r : ℚ) := by
  rw [multiStirlingSecond_def, multiStirlingSecondSeries_replicate_one_eq_stirlingSecondPow,
    PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- **Theorem 1** of `arXiv:2303.00275` (`main.tex` lines 267–275): for $n, r \ge 0$ with
$n \ge r$, $\genfrac{\{}{\}}{0pt}{}{n}{\{1\}^r} = \genfrac{\{}{\}}{0pt}{}{n}{r}$. -/
theorem theorem1_multiStirlingSecond_replicate_one {r n : ℕ} (_ : r ≤ n) :
    multiStirlingSecond (List.replicate r 1) n = (Nat.stirlingSecond n r : ℚ) :=
  multiStirlingSecond_replicate_one r n

private lemma sum_Icc_eq_sum_range_of_lt_zero {f : ℕ → ℚ} {r n : ℕ} (hf : ∀ m < r, f m = 0) :
    ∑ m ∈ Finset.Icc r n, f m = ∑ m ∈ Finset.range (n + 1), f m := by
  refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)) fun m hm hnot ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hlt : m < r := by
    rw [Finset.mem_Icc] at hnot
    omega
  exact hf m hlt

private lemma factorial_mul_div_mul_div {n m : ℕ} (hmn : m ≤ n) (a b : ℚ) :
    (n.factorial : ℚ) * ((a / (m.factorial : ℚ)) * (b / ((n - m).factorial : ℚ))) =
      (n.choose m : ℚ) * a * b := by
  have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm0 : ((n - m).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  field_simp
  rw [← hch]
  ring

/-- **Theorem 2** of `arXiv:2303.00275` (`\eqref{eq24}`–`\eqref{eq25}`) for all
$ks \in \mathbb{Z}^{r-1}$ and $n \in \mathbb{N}$:
$\genfrac{\{}{\}}{0pt}{}{n + 1}{k_1, \dots, k_{r-1}, 1} =
\sum_{m = r - 1}^n \binom{n}{m} \genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_{r-1}}$. -/
theorem multiStirlingSecond_append_one_succ (ks : List ℤ) (n : ℕ) :
    multiStirlingSecond (ks ++ [1]) (n + 1) =
      ∑ m ∈ Finset.Icc ks.length n, (n.choose m : ℚ) * multiStirlingSecond ks m := by
  have hc := congrArg (PowerSeries.coeff n)
    (derivative_multiStirlingSecondSeries_append_one ks)
  rw [mul_comm (PowerSeries.exp ℚ), PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_n : ((n + 1 : ℕ).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hlhs : (n.factorial : ℚ) *
      (PowerSeries.coeff (n + 1) (multiStirlingSecondSeries (ks ++ [1])) * ((n : ℚ) + 1)) =
      multiStirlingSecond (ks ++ [1]) (n + 1) := by
    rw [← multiStirlingSecond_div_factorial, Nat.factorial_succ]
    push_cast
    field_simp
  have hmul := congrArg (fun x : ℚ ↦ (n.factorial : ℚ) * x) hc
  rw [hlhs, Finset.mul_sum] at hmul
  dsimp only at hmul
  rw [hmul, sum_Icc_eq_sum_range_of_lt_zero (fun m hm ↦ by
    rw [multiStirlingSecond_eq_zero_of_lt hm, mul_zero])]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
    ← multiStirlingSecond_div_factorial, factorial_mul_div_mul_div hmn, mul_one]

/-- **Theorem 2** of `arXiv:2303.00275` (`main.tex` lines 299–308; `\eqref{eq24}`–`\eqref{eq25}`):
for $n \ge 0$ and $r \ge 0$ with $n + 1 \ge r$,
$\genfrac{\{}{\}}{0pt}{}{n + 1}{k_1, \dots, k_{r-1}, 1} =
\sum_{m = r - 1}^n \binom{n}{m} \genfrac{\{}{\}}{0pt}{}{m}{k_1, \dots, k_{r-1}}$. -/
theorem theorem2_multiStirlingSecond_append_one_succ {ks : List ℤ} {n : ℕ} (_ : ks.length ≤ n) :
    multiStirlingSecond (ks ++ [1]) (n + 1) =
      ∑ m ∈ Finset.Icc ks.length n, (n.choose m : ℚ) * multiStirlingSecond ks m :=
  multiStirlingSecond_append_one_succ ks n

/-- **Theorem 4** of `arXiv:2303.00275` (`\eqref{eq30}`) for all $k \in \mathbb{Z}^r$ and
$n \in \mathbb{N}$:
$\genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r} =
\sum_{l=r}^n \sum_{m=r}^l (-1)^{l - m} \genfrac{\{}{\}}{0pt}{}{n}{l}
\genfrac{\{}{\}}{0pt}{}{l}{m} \genfrac{[}{]}{0pt}{}{m}{k_1, \dots, k_r}$. -/
theorem multiStirlingSecond_eq_sum_stirlingSecond_mul_unsignedMultiStirlingFirst (k : List ℤ)
    (n : ℕ) :
    multiStirlingSecond k n =
      ∑ l ∈ Finset.Icc k.length n, ∑ m ∈ Finset.Icc k.length l,
        (-1 : ℚ) ^ (l - m) * (Nat.stirlingSecond n l : ℚ) * (Nat.stirlingSecond l m : ℚ) *
          unsignedMultiStirlingFirst k m := by
  let g : ℕ → ℚ := fun l ↦ (l.factorial : ℚ)⁻¹ *
    ∑ m ∈ Finset.range (l + 1),
      (-1 : ℚ) ^ m * (Nat.stirlingSecond l m : ℚ) * unsignedMultiStirlingFirst k m
  have hsub1 : (multiLogSeries ℚ k).subst ((1 : PowerSeries ℚ) - PowerSeries.exp ℚ) =
      PowerSeries.mk g := by
    ext l
    rw [PowerSeries.coeff_subst_eq_sum_range _ constantCoeff_one_sub_exp l,
      PowerSeries.coeff_mk]
    dsimp only [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_multiLogSeries, Algebra.algebraMap_self, RingHom.id_apply,
      ← unsignedMultiStirlingFirst_div_factorial, smul_eq_mul, coeff_one_sub_exp_pow]
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    field_simp
  have hcomp : multiStirlingSecondSeries k =
      PowerSeries.subst ((1 : PowerSeries ℚ) - PowerSeries.exp ℚ)
        ((multiLogSeries ℚ k).subst ((1 : PowerSeries ℚ) - PowerSeries.exp ℚ)) := by
    have hinner :
        PowerSeries.subst ((1 : PowerSeries ℚ) - PowerSeries.exp ℚ)
            ((1 : PowerSeries ℚ) - PowerSeries.exp ℚ) =
          1 - (PowerSeries.exp ℚ).subst ((1 : PowerSeries ℚ) - PowerSeries.exp ℚ) := by
      rw [PowerSeries.subst_sub hasSubst_one_sub_exp, PowerSeries.subst_one]
    symm
    change PowerSeries.subst _ (PowerSeries.subst _ (multiLogSeries ℚ k)) = _
    rw [PowerSeries.subst_comp_subst_apply hasSubst_one_sub_exp hasSubst_one_sub_exp, hinner,
      ← multiStirlingSecondSeries_def]
  have hcoeff := congrArg (PowerSeries.coeff n) hcomp
  rw [hsub1, PowerSeries.coeff_subst_eq_sum_range _ constantCoeff_one_sub_exp n,
    ← multiStirlingSecond_div_factorial] at hcoeff
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (fun x : ℚ ↦ (n.factorial : ℚ) * x) hcoeff
  rw [mul_div_cancel₀ _ hn0, Finset.mul_sum] at hmul
  rw [hmul, sum_Icc_eq_sum_range_of_lt_zero (fun l hlt ↦ Finset.sum_eq_zero fun m hm ↦ by
    have hml : m ≤ l := (Finset.mem_Icc.mp hm).2
    rw [unsignedMultiStirlingFirst_eq_zero_of_lt (lt_of_le_of_lt hml hlt), mul_zero])]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_Icc_eq_sum_range_of_lt_zero (fun m hlt ↦ by
    rw [unsignedMultiStirlingFirst_eq_zero_of_lt hlt, mul_zero])]
  dsimp only [g]
  rw [PowerSeries.coeff_mk, smul_eq_mul, coeff_one_sub_exp_pow]
  have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  generalize hS : (∑ m ∈ Finset.range (l + 1),
      (-1 : ℚ) ^ m * (Nat.stirlingSecond l m : ℚ) * unsignedMultiStirlingFirst k m) = S
  have hcancel : (n.factorial : ℚ) * (((l.factorial : ℚ)⁻¹ * S) *
      ((-1 : ℚ) ^ l * (l.factorial : ℚ) * (Nat.stirlingSecond n l : ℚ) / (n.factorial : ℚ))) =
      (-1 : ℚ) ^ l * (Nat.stirlingSecond n l : ℚ) * S := by
    field_simp
  rw [hcancel, ← hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : (-1 : ℚ) ^ (l + m) = (-1 : ℚ) ^ (l - m) := by
    have hl_eq : l + m = (l - m) + 2 * m := by omega
    rw [hl_eq, pow_add, pow_mul]
    norm_num
  calc
    (-1 : ℚ) ^ l * (Nat.stirlingSecond n l : ℚ) *
        ((-1 : ℚ) ^ m * (Nat.stirlingSecond l m : ℚ) * unsignedMultiStirlingFirst k m)
        = (-1 : ℚ) ^ (l + m) * (Nat.stirlingSecond n l : ℚ) * (Nat.stirlingSecond l m : ℚ) *
            unsignedMultiStirlingFirst k m := by rw [pow_add]; ring
    _ = (-1 : ℚ) ^ (l - m) * (Nat.stirlingSecond n l : ℚ) * (Nat.stirlingSecond l m : ℚ) *
          unsignedMultiStirlingFirst k m := by rw [hpow]

/-- **Theorem 4** of `arXiv:2303.00275` (`main.tex` lines 388–397; `\eqref{eq30}`): for
$n, r \in \mathbb{N}$ with $n \ge r$,
$\genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r} =
\sum_{l=r}^n \sum_{m=r}^l (-1)^{l - m} \genfrac{\{}{\}}{0pt}{}{n}{l}
\genfrac{\{}{\}}{0pt}{}{l}{m} \genfrac{[}{]}{0pt}{}{m}{k_1, \dots, k_r}$. -/
theorem theorem4_multiStirlingSecond {k : List ℤ} {n : ℕ} (_ : k.length ≤ n) :
    multiStirlingSecond k n =
      ∑ l ∈ Finset.Icc k.length n, ∑ m ∈ Finset.Icc k.length l,
        (-1 : ℚ) ^ (l - m) * (Nat.stirlingSecond n l : ℚ) * (Nat.stirlingSecond l m : ℚ) *
          unsignedMultiStirlingFirst k m :=
  multiStirlingSecond_eq_sum_stirlingSecond_mul_unsignedMultiStirlingFirst k n

/-- Formal generating function identity for Theorem 5 (`\eqref{eq31}`–`\eqref{eq32}`):
$\mathcal{L}^{(k)}(e^X - 1) = \mathcal{S}_2^{(k)}(X) \cdot \mathcal{F}^{(|k|)}(1; X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem subst_exp_sub_one_multiLahSeries (k : List ℤ) :
    (multiLahSeries k).subst (PowerSeries.exp ℚ - 1) =
      multiStirlingSecondSeries k * fubiniOrderSeries ℚ k.length 1 := by
  have h1 : (2 - PowerSeries.exp ℚ : PowerSeries ℚ) ^ k.length *
      (multiLahSeries k).subst (PowerSeries.exp ℚ - 1) =
      multiStirlingSecondSeries k := by
    have hL := congrArg (PowerSeries.subst (PowerSeries.exp ℚ - 1))
      (one_sub_X_pow_mul_multiLahSeries k)
    have hsub1 : ((1 - PowerSeries.X : PowerSeries ℚ) ^ k.length).subst
        (PowerSeries.exp ℚ - 1) =
        (2 - PowerSeries.exp ℚ : PowerSeries ℚ) ^ k.length := by
      rw [PowerSeries.subst_pow PowerSeries.HasSubst.exp_sub_one,
        PowerSeries.subst_sub PowerSeries.HasSubst.exp_sub_one, PowerSeries.subst_one,
        PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one]
      congr 1
      ring
    have hsub2 :
        PowerSeries.subst (PowerSeries.exp ℚ - 1)
            (PowerSeries.subst
              ((1 : PowerSeries ℚ) - PowerSeries.evalNegHom (PowerSeries.exp ℚ))
              (multiLogSeries ℚ k)) =
          multiStirlingSecondSeries k := by
      rw [PowerSeries.subst_comp_subst_apply PowerSeries.hasSubst_one_sub_exp_neg
          PowerSeries.HasSubst.exp_sub_one,
        PowerSeries.subst_sub PowerSeries.HasSubst.exp_sub_one, PowerSeries.subst_one,
        subst_exp_sub_one_evalNegHom_exp, ← multiStirlingSecondSeries_def]
    change PowerSeries.subst (PowerSeries.exp ℚ - 1) _ =
        PowerSeries.subst (PowerSeries.exp ℚ - 1)
          (PowerSeries.subst _ (multiLogSeries ℚ k)) at hL
    rwa [PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one, hsub1, hsub2] at hL
  calc
    (multiLahSeries k).subst (PowerSeries.exp ℚ - 1)
        = (fubiniOrderSeries ℚ k.length 1 * (2 - PowerSeries.exp ℚ) ^ k.length) *
            (multiLahSeries k).subst (PowerSeries.exp ℚ - 1) := by
          rw [mul_comm (fubiniOrderSeries ℚ k.length 1),
            two_sub_exp_pow_mul_fubiniOrderSeries_one, one_mul]
    _ = fubiniOrderSeries ℚ k.length 1 *
          ((2 - PowerSeries.exp ℚ) ^ k.length *
            (multiLahSeries k).subst (PowerSeries.exp ℚ - 1)) := by ring
    _ = multiStirlingSecondSeries k * fubiniOrderSeries ℚ k.length 1 := by rw [h1, mul_comm]

/-- **Theorem 5** of `arXiv:2303.00275` (`\eqref{eq31}`–`\eqref{eq32}`) for all
$k \in \mathbb{Z}^r$ and $n \in \mathbb{N}$:
$\sum_{m=r}^n \genfrac{\{}{\}}{0pt}{}{n}{m} L^{(k)}(m, r) =
\sum_{m=r}^n \genfrac{\{}{\}}{0pt}{}{m}{k} \binom{n}{m} F_{n-m}^{(r)}(1)$. -/
theorem sum_stirlingSecond_mul_multiLah (k : List ℤ) (n : ℕ) :
    ∑ m ∈ Finset.Icc k.length n, (Nat.stirlingSecond n m : ℚ) * multiLah k m =
      ∑ m ∈ Finset.Icc k.length n,
        multiStirlingSecond k m * (n.choose m : ℚ) *
          (fubiniOrder k.length (n - m)).eval 1 := by
  have hc := congrArg (PowerSeries.coeff n) (subst_exp_sub_one_multiLahSeries k)
  have hconst : PowerSeries.constantCoeff (PowerSeries.exp ℚ - 1) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  rw [PowerSeries.coeff_subst_eq_sum_range _ hconst n, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (fun x : ℚ ↦ (n.factorial : ℚ) * x) hc
  rw [Finset.mul_sum, Finset.mul_sum] at hmul
  dsimp only at hmul
  simp only [Nat.succ_eq_add_one] at hmul
  have hlhs :
      (∑ m ∈ Finset.range (n + 1), (Nat.stirlingSecond n m : ℚ) * multiLah k m) =
        ∑ m ∈ Finset.range (n + 1),
          (n.factorial : ℚ) *
            (PowerSeries.coeff m (multiLahSeries k) •
              PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ m)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_multiLahSeries, smul_eq_mul,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
      smul_eq_mul, PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  have hrhs :
      (∑ m ∈ Finset.range (n + 1),
          multiStirlingSecond k m * (n.choose m : ℚ) *
            (fubiniOrder k.length (n - m)).eval 1) =
        ∑ m ∈ Finset.range (n + 1),
          (n.factorial : ℚ) *
            (PowerSeries.coeff m (multiStirlingSecondSeries k) *
              PowerSeries.coeff (n - m) (fubiniOrderSeries ℚ k.length 1)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [coeff_multiStirlingSecondSeries, coeff_fubiniOrderSeries,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, inv_mul_eq_div, factorial_mul_div_mul_div hmn]
    ring
  rw [sum_Icc_eq_sum_range_of_lt_zero (fun m hm ↦ by rw [multiLah_eq_zero_of_lt hm, mul_zero]),
    sum_Icc_eq_sum_range_of_lt_zero (fun m hm ↦ by
      rw [multiStirlingSecond_eq_zero_of_lt hm, zero_mul, zero_mul]), hlhs, hrhs, hmul]

/-- **Theorem 5** of `arXiv:2303.00275` (`main.tex` lines 421–428; `\eqref{eq31}`–`\eqref{eq32}`):
for $n, r \in \mathbb{N}$ with $n \ge r$,
$\sum_{m=r}^n \genfrac{\{}{\}}{0pt}{}{n}{m} L^{(k)}(m, r) =
\sum_{m=r}^n \genfrac{\{}{\}}{0pt}{}{m}{k} \binom{n}{m} F_{n-m}^{(r)}(1)$. -/
theorem theorem5_sum_stirlingSecond_mul_multiLah {k : List ℤ} {n : ℕ} (_ : k.length ≤ n) :
    ∑ m ∈ Finset.Icc k.length n, (Nat.stirlingSecond n m : ℚ) * multiLah k m =
      ∑ m ∈ Finset.Icc k.length n,
        multiStirlingSecond k m * (n.choose m : ℚ) *
          (fubiniOrder k.length (n - m)).eval 1 :=
  sum_stirlingSecond_mul_multiLah k n

/-! ### Non-vacuity witness -/

/-- Concrete intended-domain witness for `multiStirlingSecond` at mixed signed multi-index
$k = [2, -1]$: verifies $\genfrac{\{}{\}}{0pt}{}{1}{2, -1} = 0$,
$\genfrac{\{}{\}}{0pt}{}{2}{2, -1} = 4 \neq 1 = \genfrac{\{}{\}}{0pt}{}{2}{1, 1}$, and
Theorem 2 recurrence at $n = 2, ks = [2]$ yielding $\genfrac{\{}{\}}{0pt}{}{3}{2, 1} = 5 / 2$. -/
theorem exists_multiStirlingSecond_witness :
    multiStirlingSecond [2, -1] 1 = 0 ∧
      multiStirlingSecond [2, -1] 2 = 4 ∧
      multiStirlingSecond [1, 1] 2 = 1 ∧
      multiStirlingSecond [2, 1] 3 = 5 / 2 := by
  have h1 : multiStirlingSecond [2, -1] 1 = 0 :=
    multiStirlingSecond_eq_zero_of_lt (by decide : 1 < ([2, -1] : List ℤ).length)
  have h2 : multiStirlingSecond [2, -1] 2 = 4 := by
    change multiStirlingSecond [2, -1] ([2, -1] : List ℤ).length = 4
    rw [multiStirlingSecond_length (k := [2, -1])]
    exact exists_multiSpecialNumbers_witness.2.2.1
  have h3 : multiStirlingSecond [1, 1] 2 = 1 := by
    rw [show ([1, 1] : List ℤ) = List.replicate 2 1 from rfl, multiStirlingSecond_replicate_one]
    exact congrArg Nat.cast (Nat.stirlingSecond_self 2)
  have h4 : multiStirlingSecond [2, 1] 3 = 5 / 2 := by
    rw [show ([2, 1] : List ℤ) = [2] ++ [1] from rfl, multiStirlingSecond_append_one_succ]
    simp only [List.length_singleton]
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    have hm1 : multiStirlingSecond [2] 1 = 1 := by
      change multiStirlingSecond [2] ([2] : List ℤ).length = 1
      rw [multiStirlingSecond_length (k := [2]), unsignedMultiStirlingFirst_length (k := [2])]
      simp
    have hm2 : multiStirlingSecond [2] 2 = 1 / 2 := by
      have ht4 := multiStirlingSecond_eq_sum_stirlingSecond_mul_unsignedMultiStirlingFirst [2] 2
      simp only [List.length_singleton] at ht4
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at ht4
      have hu1 : unsignedMultiStirlingFirst [2] 1 = 1 := by
        change unsignedMultiStirlingFirst [2] ([2] : List ℤ).length = 1
        rw [unsignedMultiStirlingFirst_length (k := [2])]
        simp
      have hu2 : unsignedMultiStirlingFirst [2] 2 = 1 / 2 := by
        rw [unsignedMultiStirlingFirst_def, multiLogCoeff_singleton]
        norm_num
      rw [show Finset.Icc 1 1 = {1} by decide, show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_singleton, Finset.sum_pair (by decide), hu1, hu2] at ht4
      norm_num [Nat.stirlingSecond_self, Nat.stirlingSecond_one_right] at ht4
      exact ht4
    rw [hm1, hm2]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

end Papers.arxiv_2303_00275
