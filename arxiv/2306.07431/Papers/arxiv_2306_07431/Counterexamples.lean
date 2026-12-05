module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v1), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07431.Derivatives
public import Papers.arxiv_2306_07431.Convergence
public import Papers.arxiv_2306_07431.SpecializationsAndInfProd
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Counterexamples for Section 1–3 Source Discrepancies (`arXiv:2306.07431v1`)

Concrete counterexamples on canonical carriers ($\mathbb{Z}$, $\mathbb{C}$) under all standing
assumptions ($s, t, u, v \ne 0$) of Ronald Orozco López (`arXiv:2306.07431v1`) for Sections 1–3:
1. `erratum_q_binom_param_counterexample` (Sec. 1, lines 89–93): $(s,t,u,v) = (q,1,q,1)$ gives
   $7/9 \ne 14/9$.
2. `erratum_jacobsthal_list_counterexample` (Sec. 2.1, line 122): $\{3\}_{1,2} = J_3 = 3 \ne 2$.
3. `erratum_lucas_six_counterexample` (Sec. 2.1, line 151): $\langle 6 \rangle_{1,1} = 18 \ne 20$.
4. `erratum_neg_fibo_branch_counterexample` (Sec. 2.1 line 186, Sec. 2.2 line 237): branch cuts at
   $(-3, -2, 1/2)$.
5. `erratum_fibonomial_scale_branch_counterexample` (Sec. 2.2 line 220, Thm. 1(4) line 415):
   negative-scaling branch failures for $\fibonomial{\alpha}{n}$ and `deformedBinomSeries`.
6. `erratum_classical_binom_pow_typo` (Sec. 3.1, line 388): `classicalBinomPow 1 2 1 1 2 = 5 ≠ 8`.
7. `erratum_infProd_div_counterexample` (Sec. 3.1 lines 397, 402; Sec. 3.3 line 572): divergent
   infinite products at $(3, -2, 1, 1/3)$ and $-\binom{1/2}{2} \ne -\binom{1}{2}$ typo.
8. `erratum_binom_symm_and_singularity_counterexample` (Thm. 1, lines 416 & 418): asymmetry at
   $(3, -2, 1, 1/4, 1, 1, -1)$ and divergence to $-\infty$ along $x_m = -(1/4)^m \to 0$.
9. `erratum_convergence_radius_branch` (Thm. 2(2), line 474): divergence at
   $(1, 2, -i, 2, -i, 1)$ inside the printed radius.
10. `erratum_stDeriv_sub_and_iter_counterexample` (Thm. 4(3) line 511, Thm. 5(2) line 535).
-/

namespace Papers.arxiv_2306_07431

open Filter Topology

public section

/-! ### Private Complex-Power and Evaluation Helpers -/

private lemma posReal_mul_cpow' {a : ℝ} (ha : 0 < a) (z β : ℂ) :
    ((a : ℂ) * z) ^ β = (a : ℂ) ^ β * z ^ β := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  by_cases hβ : β = 0; · simp [hβ]
  by_cases hz : z = 0; · simp [hz, Complex.zero_cpow hβ]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hz), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
  congr 1; rw [Complex.log_mul ha0 hz (by
    rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩)]; ring

private lemma neg_one_cpow_half : (-1 : ℂ) ^ ((1 : ℂ) / 2) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma neg_one_cpow_neg_half : (-1 : ℂ) ^ (-(1 : ℂ) / 2) = -Complex.I := by
  rw [show -(1 : ℂ) / 2 = -((1 : ℂ) / 2) by ring, Complex.cpow_neg,
    neg_one_cpow_half, Complex.inv_I]

private lemma ofReal_cpow_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; norm_num

private lemma ofReal_cpow_half_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt (-x) : ℂ) * Complex.I := by
  have hnx : 0 < -x := neg_pos.mpr hx
  rw [show (x : ℂ) = ((-x : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
    posReal_mul_cpow' hnx (-1) ((1 : ℂ) / 2), ofReal_cpow_half_of_nonneg hnx.le,
    neg_one_cpow_half]

private lemma phi_three_neg_two : phi 3 (-2) = 2 ∧ phi' 3 (-2) = 1 := by
  have hd : ((3 : ℂ) ^ 2 + 4 * (-2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 := by
    rw [show (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 by norm_num, Complex.one_cpow]
  exact ⟨by simp only [phi_def, hd]; norm_num, by simp only [phi'_def, hd]; norm_num⟩

private lemma phi_one_two : phi 1 2 = 2 ∧ phi' 1 2 = -1 := by
  have hd : ((1 : ℂ) ^ 2 + 4 * 2) ^ ((1 : ℂ) / 2) = 3 := by
    rw [show (1 : ℂ) ^ 2 + 4 * 2 = ((3 ^ 2 : ℝ) : ℂ) by norm_num,
      ofReal_cpow_half_of_nonneg (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨by simp only [phi_def, hd]; norm_num, by simp only [phi'_def, hd]; norm_num⟩

private lemma phi_neg_one_two : phi (-1) 2 = 1 ∧ phi' (-1) 2 = -2 := by
  have hd : ((-1 : ℂ) ^ 2 + 4 * 2) ^ ((1 : ℂ) / 2) = 3 := by
    rw [show (-1 : ℂ) ^ 2 + 4 * 2 = ((3 ^ 2 : ℝ) : ℂ) by norm_num,
      ofReal_cpow_half_of_nonneg (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨by simp only [phi_def, hd]; norm_num, by simp only [phi'_def, hd]; norm_num⟩

private lemma genFib_three_neg_two_eq (α : ℂ) : genFib 3 (-2) α = (2 : ℂ) ^ α - 1 := by
  simp only [genFib_def, phi_three_neg_two.1, phi_three_neg_two.2, Complex.one_cpow]; norm_num

private lemma norm_tsum_le_geom {f : ℕ → ℂ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ m : ℕ, ‖f m‖ ≤ C * r ^ m) :
    Summable f ∧ ‖∑' m : ℕ, f m‖ ≤ C / (1 - r) := by
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hg
  refine ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf hg).trans_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma norm_neg_one_cpow_ofReal (r : ℝ) : ‖(-1 : ℂ) ^ (r : ℂ)‖ = 1 := by
  rw [Complex.norm_cpow_of_ne_zero (by norm_num)]; simp

private lemma one_le_norm_sub_div_three {a b : ℂ}
    (h : (‖a‖ = 2 ∧ ‖b‖ = 1) ∨ (‖a‖ = 1 ∧ ‖b‖ = 2)) {j : ℕ} :
    (1 : ℝ) ≤ ‖a ^ (j + 2) - b ^ (j + 2)‖ / 3 := by
  rw [one_le_div (by norm_num)]
  have step : ∀ {x y : ℂ}, ‖x‖ = 2 → ‖y‖ = 1 → 3 ≤ ‖x ^ (j + 2) - y ^ (j + 2)‖ := by
    intro x y hx hy
    have h4 : (4 : ℝ) ≤ 2 ^ (j + 2) :=
      (show (4 : ℝ) = 2 ^ 2 by norm_num).symm ▸ pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 := norm_sub_norm_le (x ^ (j + 2)) (y ^ (j + 2))
    rw [norm_pow, hx, norm_pow, hy, one_pow] at h1; linarith
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact step ha hb
  · rw [norm_sub_rev]; exact step hb ha

private lemma norm_fibonomial_two_bound (k : ℕ) :
    ‖fibonomial 1 2 ((1 : ℂ) / 2) k‖ ≤ 1 ∧ ‖fibonomial (-1) 2 ((1 : ℂ) / 2) k‖ ≤ 1 := by
  have h2bd : ∀ m : ℕ, ‖(2 : ℂ) ^ ((1 : ℂ) / 2 - m)‖ ≤ 2 := fun m => by
    rw [Complex.norm_cpow_of_ne_zero (by norm_num), show (2 : ℂ).arg = 0 by simp]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) m] : ((1 : ℂ) / 2 - (m : ℂ)).re ≤ 1)
  have hstep : ∀ s : ℂ, s = 1 ∨ s = -1 → ∀ k : ℕ, ‖fibonomial s 2 ((1 : ℂ) / 2) k‖ ≤ 1 :=
    fun s hs k => by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [fibonomial_succ, norm_mul, norm_div]
        have hnum : ‖genFib s 2 ((1 : ℂ) / 2 - m)‖ ≤ 1 := by
          have hn1 : ‖(-1 : ℂ) ^ ((1 : ℂ) / 2 - m)‖ = 1 := by
            rw [show (1 : ℂ) / 2 - (m : ℂ) = ((1 / 2 - (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
              norm_neg_one_cpow_ofReal]
          rcases hs with rfl | rfl
          · rw [genFib_def, phi_one_two.1, phi_one_two.2, show (2 : ℂ) - (-1 : ℂ) = 3 by norm_num,
              norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num, div_le_one (by norm_num)]
            exact (norm_sub_le _ _).trans (by linarith [h2bd m])
          · rw [genFib_def, phi_neg_one_two.1, phi_neg_one_two.2,
              show (1 : ℂ) - (-2 : ℂ) = 3 by norm_num, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num,
              div_le_one (by norm_num), Complex.one_cpow,
              show (-2 : ℂ) = ((2 : ℝ) : ℂ) * (-1 : ℂ) by norm_num,
              posReal_mul_cpow' (by norm_num : (0 : ℝ) < 2)]
            have hm2 :
                ‖((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2 - m) * (-1 : ℂ) ^ ((1 : ℂ) / 2 - m)‖ ≤ 2 := by
              rw [norm_mul, hn1, mul_one]; simpa using h2bd m
            exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
        have hden : (1 : ℝ) ≤ ‖genFib s 2 ((m : ℂ) + 1)‖ := by
          rcases m with _ | j
          · rw [Nat.cast_zero, zero_add]
            rcases hs with rfl | rfl <;> rw [genFib_one (by norm_num)] <;> norm_num
          · rw [show ((j + 1 : ℕ) : ℂ) + 1 = ((j + 2 : ℕ) : ℂ) by push_cast; ring, genFib_def,
              Complex.cpow_natCast, Complex.cpow_natCast, norm_div]
            rcases hs with rfl | rfl
            · rw [phi_one_two.1, phi_one_two.2, show (2 : ℂ) - (-1 : ℂ) = 3 by norm_num,
                show ‖(3 : ℂ)‖ = 3 by norm_num]
              exact one_le_norm_sub_div_three (Or.inl (by norm_num))
            · rw [phi_neg_one_two.1, phi_neg_one_two.2, show (1 : ℂ) - (-2 : ℂ) = 3 by norm_num,
                show ‖(3 : ℂ)‖ = 3 by norm_num]
              exact one_le_norm_sub_div_three (Or.inr (by norm_num))
        exact (mul_le_mul ih (div_le_one_of_le₀ (hnum.trans hden) (norm_nonneg _))
          (by positivity) (by norm_num)).trans_eq (mul_one 1)
  exact ⟨hstep 1 (Or.inl rfl) k, hstep (-1) (Or.inr rfl) k⟩

private lemma fibonomial_three_neg_two_neg_one (k : ℕ) :
    fibonomial 3 (-2) (-1 : ℂ) k = (-1 : ℂ) ^ k * (1 / 2 : ℂ) ^ ((k + 1).choose 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [fibonomial_succ, ih, genFib_three_neg_two_eq, genFib_three_neg_two_eq,
      show (-1 : ℂ) - m = -(((m + 1 : ℕ) : ℂ)) by push_cast; ring,
      show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_neg,
      Complex.cpow_natCast]
    have hp : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hp1 : (2 : ℂ) ^ (m + 1) - 1 ≠ 0 := fun h => by
      have hn := congrArg norm (sub_eq_zero.mp h)
      rw [norm_pow, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
      linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : m + 1 ≠ 0)]
    have hq : ((2 : ℂ) ^ (m + 1))⁻¹ - 1 = -((1 / 2 : ℂ) ^ (m + 1)) * ((2 : ℂ) ^ (m + 1) - 1) := by
      rw [one_div, inv_pow]; field_simp [hp]; ring
    rw [hq, mul_div_cancel_right₀ _ hp1, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right,
      pow_add, pow_succ]; ring

private lemma add_three_le_choose_two (m : ℕ) : m + 3 ≤ (m + 3).choose 2 := by
  rw [Nat.choose_two_right, show m + 3 - 1 = m + 2 by omega]
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)

/-! ### Section 1–3 Counterexamples -/

/-- Counterexample 1 (Section 1, lines 89–93): at $(q, x, y, n) = (1/2, 1, 1/3, 2)$, the printed
$(s, t, u, v) = (q, 1, q, 1)$ specialization evaluates to $7/9 \ne 14/9$. -/
theorem erratum_q_binom_param_counterexample :
    deformedBinomPow (1 / 2) 1 (1 / 2) 1 1 (1 / 3) 2 = 7 / 9 ∧
    pqAddPow 1 (1 / 2) 1 (1 / 3) 2 = 14 / 9 ∧
    deformedBinomPow (1 / 2) 1 (1 / 2) 1 1 (1 / 3) 2 ≠ pqAddPow 1 (1 / 2) 1 (1 / 3) 2 := by
  have hd : (1 / 2 : ℂ) ^ 2 + 4 * 1 ≠ 0 := by norm_num
  have hgf2 : genFib (1 / 2) 1 2 = 1 / 2 := by
    simpa using (genFib_natCast hd 2).trans (genFibSeq_two (1 / 2 : ℂ) 1)
  have hL : deformedBinomPow (1 / 2) 1 (1 / 2) 1 1 (1 / 3) 2 = 7 / 9 := by
    rw [deformedBinomPow_two hd (by rw [hgf2]; norm_num), hgf2]; norm_num
  have hR : pqAddPow 1 (1 / 2) 1 (1 / 3) 2 = 14 / 9 := by
    simp only [pqAddPow_def, Finset.prod_range_succ]; norm_num
  rw [hL, hR]; exact ⟨rfl, rfl, by norm_num⟩

/-- Counterexample 2 (Section 2.1, line 122): $\{3\}_{1,2} = J_3 = 3 \ne 2$. -/
theorem erratum_jacobsthal_list_counterexample :
    genFibSeq (1 : ℤ) 2 3 = 3 ∧ Nat.jacobsthal 3 = 3 ∧ (3 : ℤ) ≠ 2 := by
  refine ⟨by rw [genFibSeq_three]; norm_num, ?_, by decide⟩
  rw [Nat.jacobsthal_def]; simp [Nat.jacobsthal_one]

/-- Counterexample 3 (Section 2.1 table `tab:my_label`, line 151): at $(s, t) = (1, 1)$,
$\langle 6 \rangle_{1,1} = 18 \ne 20$. -/
theorem erratum_lucas_six_counterexample :
    genLucasSeq (1 : ℂ) 1 6 ≠
      (1 : ℂ) ^ 6 + 6 * 1 ^ 4 * 1 + 11 * 1 ^ 2 * 1 ^ 2 + 2 * 1 ^ 3 := by
  rw [genLucasSeq_six]; norm_num

/-- Counterexample 4 (Section 2.1 `eqn_neg_fibo` line 186 & Section 2.2 `prop_neg_bino` line 237):
at $s = -3, t = -2, \alpha = 1/2$, branch cuts flip the signs of $\{-\alpha\}_{s,t}$ and
$\fibonomial{-\alpha}{k}_{s,t}$. -/
theorem erratum_neg_fibo_branch_counterexample :
    genFib (-3) (-2) (-(1 : ℂ) / 2) ≠
      -((-(-2 : ℂ)) ^ (-(1 : ℂ) / 2)) * genFib (-3) (-2) ((1 : ℂ) / 2) ∧
    fibonomial (-3) (-2) (-(1 : ℂ) / 2) 1 ≠
      (-1 : ℂ) ^ 1 * (-(-2 : ℂ)) ^ (-((1 : ℂ) / 2) * 1 - (Nat.choose 1 2 : ℕ)) *
        fibonomial (-3) (-2) ((1 : ℂ) / 2 + 1 - 1) 1 := by
  have hd0 : (-3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0 := by norm_num
  have hdisc : ((-3 : ℂ) ^ 2 + 4 * (-2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 := by
    rw [show (-3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 by norm_num, Complex.one_cpow]
  have hφ : phi (-3) (-2) = -1 := by simp only [phi_def, hdisc]; norm_num
  have hφ' : phi' (-3) (-2) = -2 := by simp only [phi'_def, hdisc]; norm_num
  have h2_half : (-2 : ℂ) ^ ((1 : ℂ) / 2) = (2 : ℂ) ^ ((1 : ℂ) / 2) * Complex.I := by
    rw [show (-2 : ℂ) = ((2 : ℝ) : ℂ) * (-1 : ℂ) by norm_num,
      posReal_mul_cpow' (by norm_num : (0 : ℝ) < 2), neg_one_cpow_half]; norm_num
  have h2_nhalf : (-2 : ℂ) ^ (-(1 : ℂ) / 2) = (2 : ℂ) ^ (-(1 : ℂ) / 2) * (-Complex.I) := by
    rw [show (-2 : ℂ) = ((2 : ℝ) : ℂ) * (-1 : ℂ) by norm_num,
      posReal_mul_cpow' (by norm_num : (0 : ℝ) < 2), neg_one_cpow_neg_half]; norm_num
  have hprod2 : (2 : ℂ) ^ (-(1 : ℂ) / 2) * (2 : ℂ) ^ ((1 : ℂ) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num),
      show -(1 : ℂ) / 2 + (1 : ℂ) / 2 = 0 by ring, Complex.cpow_zero]
  have h1 : genFib (-3) (-2) (-(1 : ℂ) / 2) ≠
      -((-(-2 : ℂ)) ^ (-(1 : ℂ) / 2)) * genFib (-3) (-2) ((1 : ℂ) / 2) := by
    simp only [genFib_def, hφ, hφ', neg_one_cpow_half, neg_one_cpow_neg_half, h2_half, h2_nhalf,
      show -(-2 : ℂ) = 2 by norm_num, show (-1 : ℂ) - (-2 : ℂ) = 1 by norm_num, div_one]
    intro heq
    have hrel : 2 * Complex.I * ((2 : ℂ) ^ (-(1 : ℂ) / 2) - 1) = 0 := by
      calc 2 * Complex.I * ((2 : ℂ) ^ (-(1 : ℂ) / 2) - 1) =
          (-Complex.I - (2 : ℂ) ^ (-(1 : ℂ) / 2) * -Complex.I) -
            (-((2 : ℂ) ^ (-(1 : ℂ) / 2)) *
              (Complex.I - (2 : ℂ) ^ ((1 : ℂ) / 2) * Complex.I)) +
            Complex.I * ((2 : ℂ) ^ (-(1 : ℂ) / 2) * (2 : ℂ) ^ ((1 : ℂ) / 2) - 1) := by ring
        _ = 0 := by rw [heq, hprod2]; ring
    have hsq : ((2 : ℂ) ^ (-(1 : ℂ) / 2)) ^ (2 : ℕ) = (1 : ℂ) ^ (2 : ℕ) := congrArg (· ^ 2) <|
      sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left fun h2I =>
        Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left (by norm_num)))
    rw [← Complex.cpow_mul_nat, show (-(1 : ℂ) / 2) * (2 : ℕ) = (-1 : ℂ) by norm_num,
      Complex.cpow_neg_one, one_pow] at hsq
    norm_num at hsq
  refine ⟨h1, ?_⟩
  rw [fibonomial_one hd0, fibonomial_one hd0, show (Nat.choose 1 2 : ℕ) = 0 from rfl,
    show -((1 : ℂ) / 2) * 1 - ((0 : ℕ) : ℂ) = -(1 : ℂ) / 2 by simp; ring,
    show (1 : ℂ) / 2 + 1 - 1 = (1 : ℂ) / 2 by ring, pow_one]
  simpa using h1

/-- Counterexample 5 (Section 2.2 `prop_fibo_def` line 220 & Theorem 1(4) line 415):
principal-branch cuts break rescaling for $\fibonomial{\alpha}{n}$ at $(-1, 1, 1, 1/2, 1)$ and for
`deformedBinomSeries` at $(a, s, t, u, v, x, y, \alpha) = (-1, 1, 2, 1, 1, 1, 1/64, 1/2)$. -/
theorem erratum_fibonomial_scale_branch_counterexample :
    fibonomial (-1) 1 ((1 : ℂ) / 2) 1 ≠
      (-1 : ℂ) ^ ((1 : ℂ) * ((1 : ℂ) / 2 - 1)) * fibonomial 1 1 ((1 : ℂ) / 2) 1 ∧
    deformedBinomSeries (-1) 2 (-1) (-1) 1 (1 / 64) ((1 : ℂ) / 2) ≠
      (-1 : ℂ) ^ chooseTwo ((1 : ℂ) / 2) *
        deformedBinomSeries 1 2 1 1 1 (1 / 64) ((1 : ℂ) / 2) := by
  refine ⟨?_, ?_⟩
  · have hr1 : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h5 : (5 : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt 5 : ℂ) := by
      simpa using ofReal_cpow_half_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)
    have hL : 0 < (fibonomial (-1) 1 ((1 : ℂ) / 2) 1).re := by
      rw [fibonomial_one (by norm_num), genFib_def, phi_sub_phi', phi_def, phi'_def,
        show (-1 : ℂ) ^ 2 + 4 * 1 = 5 by norm_num, h5,
        show ((-1 : ℂ) + (Real.sqrt 5 : ℂ)) / 2 = (((-1 + Real.sqrt 5) / 2 : ℝ) : ℂ) by
          push_cast; ring,
        show ((-1 : ℂ) - (Real.sqrt 5 : ℂ)) / 2 = (((-1 - Real.sqrt 5) / 2 : ℝ) : ℂ) by
          push_cast; ring,
        ofReal_cpow_half_of_nonneg (x := (-1 + Real.sqrt 5) / 2) (by linarith),
        ofReal_cpow_half_of_neg (x := (-1 - Real.sqrt 5) / 2) (by linarith),
        Complex.div_ofReal_re]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, Complex.ofReal_im]
      exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
    have hR : ((-1 : ℂ) ^ ((1 : ℂ) * ((1 : ℂ) / 2 - 1)) *
        fibonomial 1 1 ((1 : ℂ) / 2) 1).re < 0 := by
      rw [show (1 : ℂ) * ((1 : ℂ) / 2 - 1) = -(1 : ℂ) / 2 by ring, neg_one_cpow_neg_half,
        fibonomial_one (by norm_num), genFib_def, phi_sub_phi', phi_def, phi'_def,
        show (1 : ℂ) ^ 2 + 4 * 1 = 5 by norm_num, h5,
        show ((1 : ℂ) + (Real.sqrt 5 : ℂ)) / 2 = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) by
          push_cast; ring,
        show ((1 : ℂ) - (Real.sqrt 5 : ℂ)) / 2 = (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) by
          push_cast; ring,
        ofReal_cpow_half_of_nonneg (x := (1 + Real.sqrt 5) / 2) (by linarith),
        ofReal_cpow_half_of_neg (x := (1 - Real.sqrt 5) / 2) (by linarith),
        neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, neg_neg, Complex.div_ofReal_im]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_sub]
      exact div_neg_of_neg_of_pos
        (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))) (by linarith)
    intro heq; have hre := congrArg Complex.re heq; linarith
  let fL : ℕ → ℂ := fun k =>
    fibonomial (-1) 2 ((1 : ℂ) / 2) k * (-1 : ℂ) ^ chooseTwo ((1 : ℂ) / 2 - k) *
      (-1 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ ((1 : ℂ) / 2 - k) * (1 / 64 : ℂ) ^ k
  let fR : ℕ → ℂ := fun k =>
    fibonomial 1 2 ((1 : ℂ) / 2) k * (1 : ℂ) ^ chooseTwo ((1 : ℂ) / 2 - k) *
      (1 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ ((1 : ℂ) / 2 - k) * (1 / 64 : ℂ) ^ k
  have hfL_bd : ∀ m : ℕ, ‖fL (m + 2)‖ ≤ (1 / 4096 : ℝ) * (1 / 64 : ℝ) ^ m := fun m => by
    have hch1 : ‖(-1 : ℂ) ^ chooseTwo ((1 : ℂ) / 2 - ↑(m + 2))‖ = 1 := by
      rw [show chooseTwo ((1 : ℂ) / 2 - ↑(m + 2)) =
        (((1 / 2 - ((m + 2 : ℕ) : ℝ)) * (1 / 2 - ((m + 2 : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ) by
          simp only [chooseTwo_def]; push_cast; ring, norm_neg_one_cpow_ofReal]
    have hch2 : ‖(-1 : ℂ) ^ chooseTwo ↑(m + 2)‖ = 1 := by
      rw [chooseTwo_natCast, Complex.cpow_natCast, norm_pow, norm_neg, norm_one, one_pow]
    dsimp only [fL]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hch1, hch2, Complex.one_cpow, norm_one,
      mul_one, mul_one, mul_one, norm_pow, show ‖(1 / 64 : ℂ)‖ = 1 / 64 by norm_num, pow_add]
    have := (norm_fibonomial_two_bound (m + 2)).2
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) m]
  have hfR_bd : ∀ m : ℕ, ‖fR (m + 2)‖ ≤ (1 / 4096 : ℝ) * (1 / 64 : ℝ) ^ m := fun m => by
    dsimp only [fR]
    simp only [Complex.one_cpow, mul_one, norm_mul, norm_pow,
      show ‖(1 / 64 : ℂ)‖ = 1 / 64 by norm_num, pow_add]
    have := (norm_fibonomial_two_bound (m + 2)).1
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) m]
  have ⟨hsL2, hbdL⟩ := norm_tsum_le_geom (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num) hfL_bd
  have ⟨hsR2, hbdR⟩ := norm_tsum_le_geom (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num) hfR_bd
  have hsL : Summable fL := (summable_nat_add_iff 2).mp hsL2
  have hsR : Summable fR := (summable_nat_add_iff 2).mp hsR2
  have hsplitL : deformedBinomSeries (-1) 2 (-1) (-1) 1 (1 / 64) ((1 : ℂ) / 2) =
      fL 0 + fL 1 + ∑' m : ℕ, fL (m + 2) := by
    rw [deformedBinomSeries_def]; change ∑' k, fL k = _
    rw [hsL.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsL).tsum_eq_zero_add, add_assoc]
  have hsplitR : deformedBinomSeries 1 2 1 1 1 (1 / 64) ((1 : ℂ) / 2) =
      fR 0 + fR 1 + ∑' m : ℕ, fR (m + 2) := by
    rw [deformedBinomSeries_def]; change ∑' k, fR k = _
    rw [hsR.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsR).tsum_eq_zero_add, add_assoc]
  let w : ℂ := (-1 : ℂ) ^ chooseTwo ((1 : ℂ) / 2)
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [show chooseTwo ((1 : ℂ) / 2) = ((-1 / 8 : ℝ) : ℂ) by norm_num [chooseTwo_def],
      norm_neg_one_cpow_ofReal]
  have hf0 : fL 0 = w * fR 0 := by simp [fL, fR, w]
  have hdiff1 : fL 1 - w * fR 1 = w * ((2 * Complex.I / 3) * (1 / 64)) := by
    dsimp only [fL, fR, w]
    have hch_sub : (-1 : ℂ) ^ chooseTwo ((1 : ℂ) / 2 - 1) =
        (-1 : ℂ) ^ chooseTwo ((1 : ℂ) / 2) * Complex.I := by
      rw [show chooseTwo ((1 : ℂ) / 2 - 1) = chooseTwo ((1 : ℂ) / 2) + (1 : ℂ) / 2 by
        simp [chooseTwo_def]; ring, Complex.cpow_add _ _ (by norm_num), neg_one_cpow_half]
    have hf_n1 : fibonomial (-1) 2 ((1 : ℂ) / 2) 1 =
        (1 - (2 : ℂ) ^ ((1 : ℂ) / 2) * Complex.I) / 3 := by
      rw [fibonomial_one (by norm_num), genFib_def, phi_neg_one_two.1, phi_neg_one_two.2,
        show (1 : ℂ) - (-2 : ℂ) = 3 by norm_num, Complex.one_cpow,
        show (-2 : ℂ) = ((2 : ℝ) : ℂ) * (-1 : ℂ) by norm_num,
        posReal_mul_cpow' (by norm_num : (0 : ℝ) < 2), neg_one_cpow_half]; norm_num
    have hf_11 : fibonomial 1 2 ((1 : ℂ) / 2) 1 = ((2 : ℂ) ^ ((1 : ℂ) / 2) - Complex.I) / 3 := by
      rw [fibonomial_one (by norm_num), genFib_def, phi_one_two.1, phi_one_two.2,
        show (2 : ℂ) - (-1 : ℂ) = 3 by norm_num, neg_one_cpow_half]
    simp only [Nat.cast_one, chooseTwo_one, Complex.cpow_zero, Complex.one_cpow, pow_one,
      mul_one, hch_sub, hf_n1, hf_11]; ring_nf; rw [Complex.I_sq]; ring
  intro heq; rw [hsplitL, hsplitR, mul_add, mul_add, hf0] at heq
  have hrel : fL 1 - w * fR 1 = w * (∑' m : ℕ, fR (m + 2)) - ∑' m : ℕ, fL (m + 2) := by
    linear_combination heq
  have hlow : (1 / 96 : ℝ) ≤ ‖fL 1 - w * fR 1‖ := by
    rw [hdiff1, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_I, hw_norm]; norm_num
  have htri := norm_sub_le (w * ∑' m : ℕ, fR (m + 2)) (∑' m : ℕ, fL (m + 2))
  rw [norm_mul, hw_norm, one_mul] at htri; rw [hrel] at hlow; linarith

/-- Counterexample 6 (Section 3.1, line 388): `classicalBinomPow 1 2 1 1 2 = 5 ≠ 8`. -/
theorem erratum_classical_binom_pow_typo :
    classicalBinomPow 1 2 1 1 2 = 5 ∧
      classicalBinomPow 1 2 1 1 2 ≠
        ∑ k ∈ Finset.range 3,
          ((Nat.choose 2 k : ℕ) : ℂ) * (1 : ℂ) ^ ((2 - k).choose 2) *
            (2 : ℂ) ^ (Nat.choose 2 2) * (1 : ℂ) ^ (2 - k) * (1 : ℂ) ^ k := by
  have hlhs : classicalBinomPow 1 2 1 1 2 = 5 := by
    simp only [classicalBinomPow_def, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hrhs : (∑ k ∈ Finset.range 3,
      ((Nat.choose 2 k : ℕ) : ℂ) * (1 : ℂ) ^ ((2 - k).choose 2) *
        (2 : ℂ) ^ (Nat.choose 2 2) * (1 : ℂ) ^ (2 - k) * (1 : ℂ) ^ k) = 8 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [hlhs, hrhs]; exact ⟨rfl, by norm_num⟩

/-- Counterexample 7 (Section 3.1 lines 397, 402; Section 3.3 line 572): divergent infinite
products at $(3, -2, 1, 1/3)$ and $-\binom{1/2}{2} \ne -\binom{1}{2}$ exponent typo. -/
theorem erratum_infProd_div_counterexample :
    ¬ Multipliable (fun k : ℕ => phi 3 (-2) ^ k * 1 + phi' 3 (-2) ^ k * (1 / 3)) ∧
    (∀ a : ℂ, a ≠ 0 →
      ¬ HasProd (fun k : ℕ => phi 3 (-2) ^ k * 1 + phi' 3 (-2) ^ k * (1 / 3)) a) ∧
    deformedBinomSeries 3 (-2) (phi 3 (-2)) (phi' 3 (-2)) 1 (1 / 3) 1 ≠
      deformedInfProd 3 (-2) 1 (1 / 3) /
        deformedInfProd 3 (-2) (1 * phi 3 (-2) ^ (1 : ℂ))
          ((1 / 3) * phi' 3 (-2) ^ (1 : ℂ)) ∧
    ¬ Multipliable (fun k : ℕ =>
      phi 3 (-2) ^ k * (phi 3 (-2) ^ (1 / 2 : ℂ)) +
        phi' 3 (-2) ^ k *
          ((-(-2 : ℂ)) ^ (1 / 2 : ℂ) * phi 3 (-2) ^ (-1 : ℂ) * (1 / 3))) ∧
    deformedBinomSeries 3 (-2) 1 (-(-2 : ℂ)) 1 (1 / 3) 1 ≠
      phi 3 (-2) ^ (-chooseTwo (1 : ℂ)) *
        (deformedInfProd 3 (-2) 1 (phi 3 (-2) ^ ((1 : ℂ) - 1) * (1 / 3)) /
          deformedInfProd 3 (-2) (phi 3 (-2) ^ (1 : ℂ))
            ((-(-2 : ℂ)) ^ (1 : ℂ) * phi 3 (-2) ^ (-1 : ℂ) * (1 / 3))) ∧
    phi 3 (-2) ^ (-chooseTwo ((1 / 2 : ℂ))) ≠
      phi 3 (-2) ^ (-chooseTwo ((1 : ℕ) : ℂ)) := by
  have hφ := phi_three_neg_two.1; have hφ' := phi_three_neg_two.2
  have hφ_gt : 1 < ‖phi 3 (-2)‖ := by rw [hφ]; norm_num
  have hlt : ‖phi' 3 (-2)‖ < ‖phi 3 (-2)‖ := by rw [hφ, hφ']; norm_num
  have hnotm : ∀ {x y : ℂ}, x ≠ 0 → (∀ k : ℕ, (2 : ℂ) ^ k * x + (1 : ℂ) ^ k * y ≠ 0) →
      ¬ Multipliable (fun k : ℕ => phi 3 (-2) ^ k * x + phi' 3 (-2) ^ k * y) :=
    fun hx hne => not_multipliable_deformedInfProd_of_norm_gt_one hφ_gt hlt hx _ fun k => by
      rw [hφ, hφ']; exact hne k
  have hc1 := hnotm one_ne_zero fun k => by
    rw [show (2 : ℂ) ^ k * 1 + (1 : ℂ) ^ k * (1 / 3) = (((2 : ℝ) ^ k + 1 / 3 : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hnotm2 := hnotm (x := 1 * phi 3 (-2) ^ (1 : ℂ)) (y := (1 / 3) * phi' 3 (-2) ^ (1 : ℂ))
    (by rw [hφ]; norm_num) fun k => by
      rw [hφ, hφ', Complex.cpow_one, Complex.cpow_one, show (2 : ℂ) ^ k * (1 * 2) +
        (1 : ℂ) ^ k * ((1 / 3) * 1) = (((2 : ℝ) ^ k * 2 + 1 / 3 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hinf1 : deformedInfProd 3 (-2) 1 (1 / 3) = 1 := by
    rw [deformedInfProd_def]; exact tprod_eq_one_of_not_multipliable hc1
  have hinf2 : deformedInfProd 3 (-2) 2 (1 / 3) = 1 := by
    have h := tprod_eq_one_of_not_multipliable hnotm2
    rw [← deformedInfProd_def, hφ, hφ', Complex.cpow_one, Complex.cpow_one, one_mul, mul_one] at h
    exact h
  have h1 : (1 : ℂ) = ((1 : ℕ) : ℂ) := by norm_num
  refine ⟨hc1, fun _ ha => not_hasProd_ne_zero_deformedInfProd_of_norm_gt_one
    hφ_gt hlt one_ne_zero (1 / 3) ha, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [h1, deformedBinomSeries_natCast, deformedBinomPow_one (by norm_num)]
    rw [hφ, hφ', Complex.cpow_one, Complex.cpow_one, one_mul, mul_one, hinf1, hinf2]; norm_num
  · refine hnotm
      (by rw [hφ]; exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))) fun k => ?_
    have h2r : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
      simpa using ofReal_cpow_half_of_nonneg (x := 2) (by norm_num)
    rw [hφ, show -(-2 : ℂ) = 2 by norm_num, h2r, Complex.cpow_neg_one,
      show (2 : ℂ) ^ k * (Real.sqrt 2 : ℂ) +
        (1 : ℂ) ^ k * ((Real.sqrt 2 : ℂ) * (2 : ℂ)⁻¹ * (1 / 3)) =
        (((2 : ℝ) ^ k * Real.sqrt 2 + Real.sqrt 2 / 6 : ℝ) : ℂ) by push_cast; ring]
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  · conv_lhs => rw [h1, deformedBinomSeries_natCast, deformedBinomPow_one (by norm_num)]
    rw [chooseTwo_one, neg_zero, Complex.cpow_zero, sub_self, Complex.cpow_zero, one_mul,
      one_mul, hφ, Complex.cpow_one, show (-(-2 : ℂ)) ^ (1 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) * (1 / 3) =
        1 / 3 by rw [Complex.cpow_one, Complex.cpow_neg_one]; norm_num, hinf1, hinf2]; norm_num
  · rw [hφ, Nat.cast_one, chooseTwo_one, neg_zero, Complex.cpow_zero,
      show -chooseTwo (1 / 2 : ℂ) = (1 / 8 : ℂ) by simp [chooseTwo_def]; ring]
    intro h; have h8 := congrArg (· ^ (8 : ℕ)) h
    rw [← Complex.cpow_mul_nat, one_pow, show (1 / 8 : ℂ) * (8 : ℕ) = 1 by norm_num,
      Complex.cpow_one] at h8
    norm_num at h8

/-- Counterexample 8 (Section 3.2 Theorem 1, lines 416 & 418): asymmetry at
$(3, -2, 1, 1/4, 1, 1, -1)$ and divergence to $-\infty$ along $x_m = -(1/4)^m \to 0$. -/
theorem erratum_binom_symm_and_singularity_counterexample :
    (Summable (fun k : ℕ =>
        fibonomial 3 (-2) (-1 : ℂ) k * (1 : ℂ) ^ chooseTwo (-1 - k) *
          (1 / 4 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ ((-1 : ℂ) - k) * (1 : ℂ) ^ k) ∧
      Summable (fun k : ℕ =>
        fibonomial 3 (-2) (-1 : ℂ) k * (1 / 4 : ℂ) ^ chooseTwo (-1 - k) *
          (1 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ ((-1 : ℂ) - k) * (1 : ℂ) ^ k) ∧
      deformedBinomSeries 3 (-2) 1 (1 / 4) 1 1 (-1) ≠
        deformedBinomSeries 3 (-2) (1 / 4) 1 1 1 (-1)) ∧
    ((∀ k : ℕ, fibonomial 3 (-2) (-1 : ℂ) k ≠ 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        Summable (fun k : ℕ =>
          fibonomial 3 (-2) (-1 : ℂ) k * (1 : ℂ) ^ chooseTwo (-1 - k) *
            (1 : ℂ) ^ chooseTwo k * (-((1 / 4 : ℂ) ^ m)) ^ ((-1 : ℂ) - k) * (1 : ℂ) ^ k) ∧
        (deformedBinomSeries 3 (-2) 1 1 (-((1 / 4 : ℂ) ^ m)) 1 (-1)).re ≤ -(4 ^ m : ℝ)) ∧
      ∀ L : ℂ, ¬ Tendsto (fun x : ℂ => deformedBinomSeries 3 (-2) 1 1 x 1 (-1))
        (nhdsWithin 0 ({0}ᶜ)) (nhds L)) := by
  let fL : ℕ → ℂ := fun k =>
    fibonomial 3 (-2) (-1 : ℂ) k * (1 : ℂ) ^ chooseTwo (-1 - k) *
      (1 / 4 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ ((-1 : ℂ) - k) * (1 : ℂ) ^ k
  let fR : ℕ → ℂ := fun k =>
    fibonomial 3 (-2) (-1 : ℂ) k * (1 / 4 : ℂ) ^ chooseTwo (-1 - k) *
      (1 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ ((-1 : ℂ) - k) * (1 : ℂ) ^ k
  have hfL_eq : ∀ k : ℕ, fL k =
      (-1 : ℂ) ^ k * (1 / 2 : ℂ) ^ ((k + 1).choose 2) * (1 / 4 : ℂ) ^ (k.choose 2) := fun k => by
    dsimp only [fL]
    rw [fibonomial_three_neg_two_neg_one, Complex.one_cpow, Complex.one_cpow, one_pow,
      chooseTwo_natCast, Complex.cpow_natCast]; ring
  have hfR_eq : ∀ k : ℕ, fR k =
      (-1 : ℂ) ^ k * (1 / 2 : ℂ) ^ ((k + 1).choose 2) * (1 / 4 : ℂ) ^ ((k + 2).choose 2) :=
    fun k => by
      dsimp only [fR]
      have hch : chooseTwo (-1 - (k : ℂ)) = (((k + 2).choose 2 : ℕ) : ℂ) := by
        rw [← chooseTwo_natCast (k + 2)]; simp only [chooseTwo_def]; push_cast; ring
      rw [fibonomial_three_neg_two_neg_one, hch, Complex.cpow_natCast, Complex.one_cpow,
        Complex.one_cpow, one_pow]; ring
  have hfL_bd : ∀ m : ℕ, ‖fL (m + 2)‖ ≤ (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ m := fun m => by
    rw [hfL_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (add_three_le_choose_two m)
    have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (Nat.choose_pos (by omega : 2 ≤ m + 2))
    rw [pow_add] at h1; linarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hfR_bd : ∀ m : ℕ, ‖fR (m + 1)‖ ≤ (1 / 128 : ℝ) * (1 / 4 : ℝ) ^ m := fun m => by
    rw [hfR_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.choose_pos (by omega : 2 ≤ m + 2))
    have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (add_three_le_choose_two m)
    rw [pow_add] at h2; linarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have ⟨hsL2, hbdL⟩ := norm_tsum_le_geom (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hfL_bd
  have ⟨hsR1, hbdR⟩ := norm_tsum_le_geom (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hfR_bd
  have hsL : Summable fL := (summable_nat_add_iff 2).mp hsL2
  have hsR : Summable fR := (summable_nat_add_iff 1).mp hsR1
  have hneq1 : deformedBinomSeries 3 (-2) 1 (1 / 4) 1 1 (-1) ≠
      deformedBinomSeries 3 (-2) (1 / 4) 1 1 1 (-1) := by
    have hL_eq : deformedBinomSeries 3 (-2) 1 (1 / 4) 1 1 (-1) = 1 / 2 + ∑' m, fL (m + 2) := by
      rw [deformedBinomSeries_def]; change ∑' k, fL k = _
      rw [hsL.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsL).tsum_eq_zero_add,
        hfL_eq 0, hfL_eq 1]; norm_num; ring
    have hR_eq : deformedBinomSeries 3 (-2) (1 / 4) 1 1 1 (-1) = 1 / 4 + ∑' m, fR (m + 1) := by
      rw [deformedBinomSeries_def]; change ∑' k, fR k = _
      rw [hsR.tsum_eq_zero_add, hfR_eq 0]; norm_num
    have hreL : (7 / 16 : ℝ) ≤ (deformedBinomSeries 3 (-2) 1 (1 / 4) 1 1 (-1)).re := by
      have habs := (abs_le.mp ((Complex.abs_re_le_norm _).trans hbdL)).1
      rw [hL_eq, Complex.add_re]; norm_num at habs ⊢; linarith
    have hreR : (deformedBinomSeries 3 (-2) (1 / 4) 1 1 1 (-1)).re ≤ 25 / 96 := by
      have habs := (abs_le.mp ((Complex.abs_re_le_norm _).trans hbdR)).2
      rw [hR_eq, Complex.add_re]; norm_num at habs ⊢; linarith
    intro h; have hr := congrArg Complex.re h; linarith
  have hfib_ne : ∀ k : ℕ, fibonomial 3 (-2) (-1 : ℂ) k ≠ 0 := fun k => by
    rw [fibonomial_three_neg_two_neg_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hpart2 : ∀ m : ℕ,
      Summable (fun k : ℕ =>
        fibonomial 3 (-2) (-1 : ℂ) k * (1 : ℂ) ^ chooseTwo (-1 - k) *
          (1 : ℂ) ^ chooseTwo k * (-((1 / 4 : ℂ) ^ m)) ^ ((-1 : ℂ) - k) * (1 : ℂ) ^ k) ∧
      (deformedBinomSeries 3 (-2) 1 1 (-((1 / 4 : ℂ) ^ m)) 1 (-1)).re ≤ -(4 ^ m : ℝ) := by
    intro m; set x : ℂ := -((1 / 4 : ℂ) ^ m)
    have hx_inv : x⁻¹ = -((4 : ℂ) ^ m) := by
      dsimp only [x]; rw [inv_neg, one_div, inv_pow, inv_inv]
    have hpow_eq : ∀ k : ℕ, x ^ ((-1 : ℂ) - k) = x⁻¹ * (x⁻¹) ^ k := fun k => by
      rw [show (-1 : ℂ) - k = ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast, zpow_neg, zpow_natCast, pow_succ', mul_inv, inv_pow]
    have hfk32 : ∀ k : ℕ, 1 ≤ k → genFib 3 (-2) k ≠ 0 := fun k hk h0 => by
      rw [genFib_three_neg_two_eq, Complex.cpow_natCast] at h0
      have hn := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_pow, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
      linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : k ≠ 0)]
    have hsum : Summable (fun k : ℕ =>
        fibonomial 3 (-2) (-1 : ℂ) k * (1 : ℂ) ^ chooseTwo (-1 - k) *
          (1 : ℂ) ^ chooseTwo k * x ^ ((-1 : ℂ) - k) * (1 : ℂ) ^ k) :=
      ((deformedBinom_summable_of_mul_lt (v := (1 : ℂ)) (by norm_num) (by norm_num) one_ne_zero
        hfk32 (by rw [phi_three_neg_two.1, phi_three_neg_two.2]; norm_num) (by norm_num) (-1)
        x⁻¹).mul_left x⁻¹).congr fun k => by
          simp only [deformedBinomCoeff_def, one_pow, mul_one, hpow_eq]; ring
    let g : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ ((k + 1).choose 2) * ((4 : ℝ) ^ m) ^ (k + 1)
    have hterm : ∀ k : ℕ, fibonomial 3 (-2) (-1 : ℂ) k * (1 : ℂ) ^ chooseTwo (-1 - k) *
        (1 : ℂ) ^ chooseTwo k * x ^ ((-1 : ℂ) - k) * (1 : ℂ) ^ k = -((g k : ℝ) : ℂ) := fun k => by
      rw [fibonomial_three_neg_two_neg_one, Complex.one_cpow, Complex.one_cpow, one_pow,
        hpow_eq, hx_inv, ← pow_succ', neg_eq_neg_one_mul, mul_pow]
      have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) = -1 := by
        rw [pow_succ', mul_left_comm, ← mul_pow]; norm_num
      dsimp only [g]; push_cast
      linear_combination (1 / 2 : ℂ) ^ ((k + 1).choose 2) * ((4 : ℂ) ^ m) ^ (k + 1) * hsign
    have hg_sum : Summable g := (Complex.reCLM.summable hsum).neg.congr fun k => by
      rw [Complex.reCLM_apply, hterm]; simp
    have hre_eq : (deformedBinomSeries 3 (-2) 1 1 x 1 (-1)).re = -(∑' k : ℕ, g k) := by
      rw [deformedBinomSeries_def, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
      simp_rw [Complex.reCLM_apply, hterm, Complex.neg_re, Complex.ofReal_re, tsum_neg]
    exact ⟨hsum, by
      linarith [show (4 ^ m : ℝ) ≤ ∑' k, g k by
        simpa [g] using hg_sum.le_tsum 0 fun k _ => by dsimp only [g]; positivity]⟩
  have hno_lim : ∀ L : ℂ, ¬ Tendsto (fun x : ℂ => deformedBinomSeries 3 (-2) 1 1 x 1 (-1))
      (nhdsWithin 0 ({0}ᶜ)) (nhds L) := fun L hL => by
    let seq : ℕ → ℂ := fun m => -((1 / 4 : ℂ) ^ (m + 1))
    have hseq : Tendsto seq atTop (nhdsWithin 0 ({0}ᶜ)) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa [Function.comp_def, seq, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
            (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)),
       Eventually.of_forall fun m => by simp [seq]⟩
    have hev_le : ∀ᶠ m : ℕ in atTop,
        (deformedBinomSeries 3 (-2) 1 1 (seq m) 1 (-1)).re ≤ L.re - 1 :=
      ((tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
        (tendsto_add_atTop_nat 1))) (1 - L.re)).mono fun m hm => by
          have hbm :
              (deformedBinomSeries 3 (-2) 1 1 (seq m) 1 (-1)).re ≤ -((4 : ℝ) ^ (m + 1)) := by
            simpa [seq] using (hpart2 (m + 1)).2
          dsimp only [Function.comp_def] at hm; linarith
    linarith [le_of_tendsto
      (Complex.continuous_re.continuousAt.tendsto.comp (hL.comp hseq)) hev_le]
  exact ⟨⟨hsL, hsR, hneq1⟩, hfib_ne, fun m _ => hpart2 m, hno_lim⟩

/-- Counterexample 9 (Section 3.2 Theorem 2(2), line 474): at
$(s, t, u, v, \alpha, x) = (1, 2, -i, 2, -i, 1)$, divergence occurs inside the printed radius. -/
theorem erratum_convergence_radius_branch :
    (2 : ℂ) ≠ 0 ∧ (1 : ℂ) ^ 2 + 4 * 2 ≠ 0 ∧ (-Complex.I) ≠ 0 ∧
      (∀ k : ℕ, 1 ≤ k → genFib 1 2 k ≠ 0) ∧
      ‖(-Complex.I) * 2‖ = ‖(2 : ℂ)‖ ∧
      (0 < ‖phi' 1 2 / phi 1 2‖ ∧ ‖phi' 1 2 / phi 1 2‖ < 1) ∧
      ‖(1 : ℂ)‖ <
        ‖(phi 1 2 / phi' 1 2) * ((-Complex.I) / phi' 1 2) ^ ((-Complex.I) - 1)‖ ∧
      ¬ Summable (fun k : ℕ =>
        deformedBinomCoeff 1 2 (-Complex.I) 2 (-Complex.I) k * (1 : ℂ) ^ k) := by
  have hd : (1 : ℂ) ^ 2 + 4 * 2 ≠ 0 := by norm_num
  have hφ := phi_one_two.1; have hφ' := phi_one_two.2
  have hφ_sub : phi 1 2 - phi' 1 2 = 3 := by rw [hφ, hφ']; norm_num
  have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h3norm : ‖(3 : ℂ)‖ = 3 := by norm_num
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib 1 2 k ≠ 0 := fun k hk h0 => by
    rw [genFib_def, hφ, hφ', show (2 : ℂ) - (-1 : ℂ) = 3 by norm_num, Complex.cpow_natCast,
      Complex.cpow_natCast, div_eq_zero_iff] at h0
    rcases h0 with hsub | h3
    · have hn := congrArg norm (sub_eq_zero.mp hsub)
      rw [norm_pow, norm_pow, norm_neg, norm_one, one_pow, h2norm] at hn
      linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : k ≠ 0)]
    · norm_num at h3
  have huv : ‖(-Complex.I) * 2‖ = ‖(2 : ℂ)‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hq : 0 < ‖phi' 1 2 / phi 1 2‖ ∧ ‖phi' 1 2 / phi 1 2‖ < 1 := by
    rw [hφ, hφ', norm_div, norm_neg, norm_one, h2norm]; norm_num
  have hnorm_I_pow : ‖Complex.I ^ ((-Complex.I) - 1)‖ = Real.exp (Real.pi / 2) := by
    rw [Complex.norm_cpow_of_ne_zero Complex.I_ne_zero, Complex.arg_I]; simp [Real.exp_neg]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hexp_half_gt : 5 / 2 < Real.exp (Real.pi / 2) := by
    linarith [Real.add_one_le_exp (Real.pi / 2)]
  have hexp_pi_gt : 4 < Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi]
  have hrad : ‖(1 : ℂ)‖ <
      ‖(phi 1 2 / phi' 1 2) * ((-Complex.I) / phi' 1 2) ^ ((-Complex.I) - 1)‖ := by
    rw [hφ, hφ', show (-Complex.I) / (-1 : ℂ) = Complex.I by ring, norm_mul, norm_div,
      h2norm, norm_neg, norm_one, div_one, hnorm_I_pow]; linarith
  refine ⟨by norm_num, hd, neg_ne_zero.mpr Complex.I_ne_zero, hfk, huv, hq, hrad, ?_⟩
  intro hsum
  set c : ℕ → ℂ := fun k => deformedBinomCoeff 1 2 (-Complex.I) 2 (-Complex.I) k
  have hnorm_negI_pow : ‖(-Complex.I) ^ ((-Complex.I) - 1)‖ = (Real.exp (Real.pi / 2))⁻¹ := by
    rw [Complex.norm_cpow_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.arg_neg_I]; simp
  have hnorm_neg1_pow : ∀ k : ℕ, ‖(-1 : ℂ) ^ (-Complex.I - k)‖ = Real.exp Real.pi := fun k => by
    rw [Complex.norm_cpow_of_ne_zero (by norm_num), Complex.arg_neg_one]; simp [Real.exp_neg]
  have hnorm_two_pow : ∀ k : ℕ, ‖(2 : ℂ) ^ (-Complex.I - k)‖ = ((2 : ℝ) ^ k)⁻¹ := fun k => by
    rw [Complex.norm_cpow_of_ne_zero (by norm_num)]; simp [Real.rpow_neg, Real.rpow_natCast]
  have hc1_ne : c 1 ≠ 0 := by
    have hf_ne : genFib 1 2 (-Complex.I) ≠ 0 := fun h0 => by
      rw [genFib_def, hφ, hφ', div_eq_zero_iff] at h0
      rcases h0 with hsub | h3
      · have hn := congrArg norm (sub_eq_zero.mp hsub)
        have h0' := hnorm_neg1_pow 0; have h2' := hnorm_two_pow 0
        simp only [Nat.cast_zero, sub_zero, pow_zero, inv_one] at h0' h2'; linarith
      · norm_num at h3
    dsimp only [c]; rw [deformedBinomCoeff_def, fibonomial_one hd]
    simp only [Nat.cast_one, chooseTwo_one, Complex.cpow_zero, mul_one]
    exact mul_ne_zero hf_ne
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr Complex.I_ne_zero)))
  have hstep : ∀ k : ℕ, 1 ≤ k → ‖c k‖ ≤ ‖c (k + 1)‖ := fun k hk => by
    dsimp only [c]
    rw [norm_deformedBinomCoeff_succ (neg_ne_zero.mpr Complex.I_ne_zero) hfk (-Complex.I) k,
      huv, h2norm, hnorm_negI_pow, div_inv_eq_mul]
    have hnum_ge : (Real.exp Real.pi - 1 / 2) / 3 ≤ ‖genFib 1 2 (-Complex.I - k)‖ := by
      rw [genFib_def, hφ_sub, norm_div, h3norm, hφ, hφ']
      have htri := norm_sub_norm_le ((-1 : ℂ) ^ (-Complex.I - k)) ((2 : ℂ) ^ (-Complex.I - k))
      rw [norm_sub_rev, hnorm_neg1_pow, hnorm_two_pow] at htri
      have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num)
          (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
      linarith
    have hden_le : ‖genFib 1 2 ((k : ℂ) + 1)‖ ≤ ((5 / 2 : ℝ) * (2 : ℝ) ^ k) / 3 := by
      rw [genFib_def, hφ_sub, norm_div, h3norm, hφ, hφ',
        show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.cpow_natCast, Complex.cpow_natCast]
      have htri := norm_sub_le ((2 : ℂ) ^ (k + 1)) ((-1 : ℂ) ^ (k + 1))
      rw [norm_pow, norm_pow, norm_neg, norm_one, one_pow, h2norm] at htri
      have hk4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
        (show (4 : ℝ) = 2 ^ 2 by norm_num).symm ▸ pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
      linarith
    have hden_pos : 0 < ‖genFib 1 2 ((k : ℂ) + 1)‖ :=
      norm_pos_iff.mpr (by simpa [Nat.cast_succ] using hfk (k + 1) (by omega))
    have hp : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hquot_ge : (2 / 5 : ℝ) * (Real.exp Real.pi - 1 / 2) / (2 : ℝ) ^ k ≤
        ‖genFib 1 2 (-Complex.I - k)‖ / ‖genFib 1 2 ((k : ℂ) + 1)‖ := by
      have h1 := div_le_div₀ (norm_nonneg _) hnum_ge hden_pos hden_le
      have h2 : (2 / 5 : ℝ) * (Real.exp Real.pi - 1 / 2) / (2 : ℝ) ^ k =
          (Real.exp Real.pi - 1 / 2) / 3 / (((5 / 2 : ℝ) * (2 : ℝ) ^ k) / 3) := by field_simp [hp]
      linarith
    have hfac_ge : (1 : ℝ) ≤ (‖genFib 1 2 (-Complex.I - k)‖ / ‖genFib 1 2 ((k : ℂ) + 1)‖) *
        ((2 : ℝ) ^ k * Real.exp (Real.pi / 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hquot_ge
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) (Real.exp_pos (Real.pi / 2)).le)
      have heq : (2 / 5 : ℝ) * (Real.exp Real.pi - 1 / 2) / (2 : ℝ) ^ k *
          ((2 : ℝ) ^ k * Real.exp (Real.pi / 2)) =
          (2 / 5 : ℝ) * (Real.exp Real.pi - 1 / 2) * Real.exp (Real.pi / 2) := by field_simp [hp]
      have hnum_ge' : (7 / 2 : ℝ) ≤ Real.exp Real.pi - 1 / 2 := by linarith
      have hexp_nn : 0 ≤ Real.exp (Real.pi / 2) := (Real.exp_pos _).le
      nlinarith
    calc ‖c k‖ = ‖c k‖ * 1 := (mul_one _).symm
      _ ≤ ‖c k‖ * ((‖genFib 1 2 (-Complex.I - k)‖ / ‖genFib 1 2 ((k : ℂ) + 1)‖) *
          ((2 : ℝ) ^ k * Real.exp (Real.pi / 2))) :=
        mul_le_mul_of_nonneg_left hfac_ge (norm_nonneg _)
      _ = _ := by dsimp only [c]; ring
  have hmono : ∀ m : ℕ, ‖c 1‖ ≤ ‖c (1 + m)‖ := Nat.rec (by simp) fun j ih =>
    ih.trans (by simpa [Nat.add_assoc] using hstep (1 + j) (by omega))
  have hev : ∀ᶠ k : ℕ in atTop, ‖c 1‖ ≤ ‖c k * (1 : ℂ) ^ k‖ :=
    eventually_atTop.mpr ⟨1, fun k hk => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; simpa [one_pow, mul_one] using hmono m⟩
  exact (norm_pos_iff.mpr hc1_ne).not_ge
    (ge_of_tendsto (by simpa using hsum.tendsto_atTop_zero.norm) hev)

/-- Counterexample 10 (Section 3.2 Theorem 4(3) line 511 & Theorem 5(2) line 535):
degree-$2$ evaluations at $(s, t) = (3, -2)$ refute the printed $\oplus$ sign in Theorem 4(3) and
the $v^4$ and $u^{\binom{k}{2}}$ factors in Theorem 5(2). -/
theorem erratum_stDeriv_sub_and_iter_counterexample :
    stDeriv 3 (-2) (fun z => deformedSubBinomSeries 3 (-2) 1 1 1 z 2) 1 ≠
      -genFib 3 (-2) 2 * deformedBinomSeries 3 (-2) 1 1 1 (1 * 1) (2 - 1) ∧
    stDerivIter 3 (-2) 1 (fun z => deformedBinomSeries 3 (-2) 1 2 1 z 2) 1 ≠
      (1 : ℂ) ^ chooseTwo 1 * genFibFactorial 3 (-2) 1 * fibonomial 3 (-2) 2 1 *
        deformedBinomSeries 3 (-2) 1 2 1 ((2 : ℂ) ^ 4) (2 - 1) ∧
    stDerivIter 3 (-2) 2 (fun z => deformedBinomSeries 3 (-2) 1 2 1 z 2) 1 ≠
      (1 : ℂ) ^ chooseTwo 2 * genFibFactorial 3 (-2) 2 * fibonomial 3 (-2) 2 2 *
        deformedBinomSeries 3 (-2) 1 2 1 ((2 : ℂ) ^ 2 * 1) (2 - 2) := by
  have hd : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0 := by norm_num
  have hφ := phi_three_neg_two.1; have hφ' := phi_three_neg_two.2
  have hf1 : genFib 3 (-2) 1 = 1 := genFib_one hd
  have hf2 : genFib 3 (-2) 2 = 3 := by have h := genFib_three_neg_two_eq 2; norm_num at h; exact h
  have hfac1 : genFibFactorial 3 (-2) 1 = 1 := by
    rw [genFibFactorial_succ, genFibFactorial_zero, one_mul]; simpa using hf1
  have hfac2 : genFibFactorial 3 (-2) 2 = 3 := by
    rw [genFibFactorial_succ, hfac1, one_mul, Nat.cast_one, show (1 : ℂ) + 1 = 2 by norm_num, hf2]
  have hbin21 : fibonomial 3 (-2) 2 1 = 3 := by rw [fibonomial_one hd, hf2]
  have hbin22 : fibonomial 3 (-2) 2 2 = 1 := fibonomial_self (by rw [hfac2]; norm_num)
  have hpoly2 : ∀ v z : ℂ, deformedBinomSeries 3 (-2) 1 v 1 z 2 = 1 + 3 * z + v * z ^ 2 := by
    intro v z; rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, deformedBinomSeries_natCast]
    simp only [Nat.cast_ofNat]; rw [deformedBinomPow_two hd (by rw [hf2]; norm_num), hf2]; ring
  have hpoly1 : ∀ v w : ℂ, deformedBinomSeries 3 (-2) 1 v 1 w 1 = 1 + w := fun v w => by
    rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, deformedBinomSeries_natCast]
    simp only [Nat.cast_one]; rw [deformedBinomPow_one hd]
  have hpoly0 : ∀ v w : ℂ, deformedBinomSeries 3 (-2) 1 v 1 w 0 = 1 := fun v w => by
    rw [show (0 : ℂ) = ((0 : ℕ) : ℂ) by norm_num,
      deformedBinomSeries_natCast, deformedBinomPow_zero]
  have hfun : (fun z => deformedBinomSeries 3 (-2) 1 2 1 z 2) =
      fun z => 1 + 3 * z + 2 * z ^ 2 := funext (hpoly2 2)
  have hc1 : stDeriv 3 (-2) (fun z => deformedSubBinomSeries 3 (-2) 1 1 1 z 2) 1 ≠
      -genFib 3 (-2) 2 * deformedBinomSeries 3 (-2) 1 1 1 (1 * 1) (2 - 1) := by
    have hsub : (fun z => deformedSubBinomSeries 3 (-2) 1 1 1 z 2) =
        fun z => 1 - 3 * z + z ^ 2 := by ext z; rw [deformedSubBinomSeries_def, hpoly2]; ring
    rw [hsub, show (2 : ℂ) - 1 = 1 by norm_num, hpoly1, hf2,
      stDeriv_of_disc_ne_zero hd _ one_ne_zero, hφ, hφ']; norm_num
  have hc2 : stDerivIter 3 (-2) 1 (fun z => deformedBinomSeries 3 (-2) 1 2 1 z 2) 1 ≠
      (1 : ℂ) ^ chooseTwo 1 * genFibFactorial 3 (-2) 1 * fibonomial 3 (-2) 2 1 *
        deformedBinomSeries 3 (-2) 1 2 1 ((2 : ℂ) ^ 4) (2 - 1) := by
    rw [hfun, show (2 : ℂ) - 1 = 1 by norm_num, hpoly1, hfac1, hbin21,
      stDerivIter_succ, stDerivIter_zero, stDeriv_of_disc_ne_zero hd _ one_ne_zero, hφ, hφ']
    norm_num
  have hc3 : stDerivIter 3 (-2) 2 (fun z => deformedBinomSeries 3 (-2) 1 2 1 z 2) 1 ≠
      (1 : ℂ) ^ chooseTwo 2 * genFibFactorial 3 (-2) 2 * fibonomial 3 (-2) 2 2 *
        deformedBinomSeries 3 (-2) 1 2 1 ((2 : ℂ) ^ 2 * 1) (2 - 2) := by
    have hstep1 : stDerivIter 3 (-2) 1 (fun z => 1 + 3 * z + 2 * z ^ 2) = fun z => 3 + 6 * z := by
      ext z; rw [stDerivIter_succ, stDerivIter_zero]
      by_cases hz : z = 0
      · subst hz; rw [stDeriv_at_zero hd]
        have hd0 : HasDerivAt (fun w : ℂ => 1 + 3 * w + 2 * w ^ 2) 3 0 := by
          convert (((hasDerivAt_id (0 : ℂ)).const_mul 3).const_add 1).add
            ((hasDerivAt_pow 2 (0 : ℂ)).const_mul 2) using 1 <;> [rfl; norm_num]
        rw [hd0.deriv]; ring
      · rw [stDeriv_of_disc_ne_zero hd _ hz, hφ, hφ']; field_simp [hz]; ring
    rw [hfun, show (2 : ℂ) - 2 = 0 by norm_num, hpoly0, hfac2, hbin22,
      stDerivIter_succ, hstep1, stDeriv_of_disc_ne_zero hd _ one_ne_zero, hφ, hφ']
    norm_num
  exact ⟨hc1, hc2, hc3⟩

end

end Papers.arxiv_2306_07431
