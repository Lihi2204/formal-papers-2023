module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v3), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07431.CatalanGeneratingFunctions
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Section 5 Counterexamples for Source Discrepancies (`arXiv:2306.07431v3`)

Concrete counterexamples on canonical carriers ($\mathbb{C}$, $\mathbb{R}$) under all standing
assumptions ($s \ne 0$, $t \ne 0$, $\lvert v \rvert \le \lvert t \rvert$, $0 < q < 1$).
-/

namespace Papers.arxiv_2306_07431

open Filter Topology

public section

/-! ### Private Helpers -/

private lemma norm_tsum_le_geom {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hf : ∀ m : ℕ, ‖f m‖ ≤ C * r ^ m) :
    Summable f ∧ ‖∑' m : ℕ, f m‖ ≤ C / (1 - r) := by
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hg
  refine ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf hg).trans_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma hasDerivAt_tsum_zero {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun m : ℕ => ‖c (m + 2)‖ * r ^ m)) :
    HasDerivAt (fun x : ℂ => ∑' n : ℕ, c n * x ^ n) (c 1) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  have h0 : (∑' n : ℕ, c n * (0 : ℂ) ^ n) = c 0 := by rw [tsum_eq_single 0] <;> simp_all
  set M : ℝ := ∑' m : ℕ, ‖c (m + 2)‖ * r ^ m
  have hM : 0 ≤ M := tsum_nonneg fun m => by positivity
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < min r (ε / (M + 1)))]
    with x hx
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx; obtain ⟨hxr, hxε⟩ := hx
  have htail : Summable (fun m : ℕ => ‖c (m + 2) * x ^ m‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun m => by rw [norm_mul, norm_pow]; gcongr) hsum
  have hall : Summable (fun n : ℕ => c n * x ^ n) := (summable_nat_add_iff 2).mp <|
    (htail.of_norm.mul_left (x ^ 2)).congr fun m => by rw [pow_add]; ring
  rw [zero_add, h0, hall.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hall).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, pow_one, smul_eq_mul, zero_add]
  have hts : (∑' m : ℕ, c (m + 2) * x ^ (m + 2)) = x ^ 2 * ∑' m : ℕ, c (m + 2) * x ^ m := by
    rw [← tsum_mul_left]; exact tsum_congr fun m => by rw [pow_add]; ring
  have hbd : ‖∑' m : ℕ, c (m + 2) * x ^ m‖ ≤ M := (norm_tsum_le_tsum_norm htail).trans <|
    htail.tsum_le_tsum (fun m => by rw [norm_mul, norm_pow]; gcongr) hsum
  rw [show (c 0 + (c 1 * x + ∑' m : ℕ, c (m + 2) * x ^ (m + 2))) - c 0 - x * c 1 =
      x ^ 2 * ∑' m : ℕ, c (m + 2) * x ^ m by rw [hts]; ring, norm_mul, norm_pow]
  calc ‖x‖ ^ 2 * ‖∑' m : ℕ, c (m + 2) * x ^ m‖ ≤ ‖x‖ ^ 2 * M := by gcongr
    _ ≤ ‖x‖ * ((ε / (M + 1)) * (M + 1)) := by rw [sq, mul_assoc]; gcongr; linarith
    _ = ε * ‖x‖ := by rw [div_mul_cancel₀ ε (by linarith), mul_comm]

private lemma phi_three_neg_two : phi 3 (-2) = 2 ∧ phi' 3 (-2) = 1 := by
  have hd : ((3 : ℂ) ^ 2 + 4 * (-2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 := by
    rw [show (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 by norm_num, Complex.one_cpow]
  exact ⟨by simp only [phi_def, hd]; norm_num, by simp only [phi'_def, hd]; norm_num⟩

private lemma genFib_three_neg_two_eq (α : ℂ) : genFib 3 (-2) α = (2 : ℂ) ^ α - 1 := by
  simp only [genFib_def, phi_three_neg_two.1, phi_three_neg_two.2, Complex.one_cpow]; norm_num

private lemma genLucas_three_neg_two_eq (α : ℂ) : genLucas 3 (-2) α = (2 : ℂ) ^ α + 1 := by
  simp only [genLucas_def, phi_three_neg_two.1, phi_three_neg_two.2, Complex.one_cpow]

private lemma genFib_three_neg_two_nat (k : ℕ) :
    genFib 3 (-2) k = (((2 : ℝ) ^ k - 1 : ℝ) : ℂ) := by
  rw [genFib_three_neg_two_eq, Complex.cpow_natCast]; push_cast; rfl

private lemma norm_genFib_three_neg_two_nat (k : ℕ) : ‖genFib 3 (-2) k‖ = (2 : ℝ) ^ k - 1 := by
  rw [genFib_three_neg_two_nat, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))]

private lemma two_cpow_half_eq_sqrt : (2 : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; norm_num

private lemma two_mul_choose_two_succ (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

private lemma one_le_norm_genFib_three_neg_two_succ (m : ℕ) :
    (1 : ℝ) ≤ ‖genFib 3 (-2) ((m : ℂ) + 1)‖ := by
  rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, norm_genFib_three_neg_two_nat,
    pow_succ]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); linarith

private lemma fibonomial_three_neg_two_bound (N k : ℕ) (hk : k ≤ N) :
    ‖fibonomial 3 (-2) N k‖ ≤ (2 : ℝ) ^ (k * N) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [fibonomial_succ, norm_mul, norm_div]; have hm := Nat.le_of_succ_le hk
    have hnum : ‖genFib 3 (-2) ((N : ℂ) - m)‖ ≤ (2 : ℝ) ^ N := by
      rw [← Nat.cast_sub hm, norm_genFib_three_neg_two_nat]
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le N m)]
    have hq : ‖genFib 3 (-2) ((N : ℂ) - m)‖ / ‖genFib 3 (-2) ((m : ℂ) + 1)‖ ≤
        (2 : ℝ) ^ N := div_le_of_le_mul₀ (by positivity) (by positivity)
      (by nlinarith [one_le_norm_genFib_three_neg_two_succ m, show (0 : ℝ) ≤ 2 ^ N by positivity])
    exact (mul_le_mul (ih hm) hq (by positivity) (by positivity)).trans_eq
      (by rw [← pow_add]; congr 1; ring)

private lemma fibonomial_three_neg_two_double_bound (N : ℕ) :
    ‖fibonomial 3 (-2) (2 * (N : ℂ)) N‖ ≤ (2 : ℝ) ^ (2 * N ^ 2) := by
  rw [show (2 : ℂ) * (N : ℂ) = ((2 * N : ℕ) : ℂ) by push_cast; rfl]
  exact (fibonomial_three_neg_two_bound (2 * N) N (by omega)).trans
    (pow_le_pow_right₀ (by norm_num) (by nlinarith))

private lemma norm_genFib_three_neg_two_half_sub (m : ℕ) :
    ‖genFib 3 (-2) ((1 : ℂ) / 2 - m)‖ ≤ 1 := by
  rw [genFib_three_neg_two_eq,
    show (1 : ℂ) / 2 - m = (((1 / 2 - m : ℝ) : ℂ)) by push_cast; rfl,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num),
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hle2 : (2 : ℝ) ^ ((1 : ℝ) / 2 - m) ≤ 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) / 2 - m ≤ 1)
  exact ⟨by linarith [show (0 : ℝ) ≤ 2 ^ ((1 : ℝ) / 2 - m) by positivity], by linarith⟩

private lemma fibonomial_three_neg_two_half_bound (k : ℕ) :
    ‖fibonomial 3 (-2) (1 / 2 : ℂ) k‖ ≤ 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [fibonomial_succ, norm_mul, norm_div]
    have hq : ‖genFib 3 (-2) ((1 / 2 : ℂ) - m)‖ / ‖genFib 3 (-2) ((m : ℂ) + 1)‖ ≤ 1 :=
      div_le_of_le_mul₀ (by positivity) (by positivity) (by
        linarith [norm_genFib_three_neg_two_half_sub m, one_le_norm_genFib_three_neg_two_succ m])
    exact (mul_le_mul ih hq (by positivity) (by positivity)).trans_eq (one_mul 1)

private lemma centralAuxL_three_neg_two_eq_ofReal (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (4 : ℝ) ^ n ∧ centralAuxL 3 (-2) n = (r : ℂ) := by
  obtain ⟨ht, hd, _, hfk, _, _, _⟩ := fibonomial_half_and_neg_half_witness
  let d1 : ℝ := ∏ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 1) + 1)
  let d2 : ℝ := ∏ j ∈ Finset.range n, ((2 : ℝ) ^ j * Real.sqrt 2 + 1)
  let r : ℝ := (2 : ℝ) ^ (-((n : ℝ) ^ 2 / 2)) * (4 : ℝ) ^ n / (d1 * d2)
  have hd1 : 1 ≤ d1 := Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_left (by positivity)
  have hd2 : 1 ≤ d2 := Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_left (by positivity)
  have hp : (2 : ℝ) ^ (-((n : ℝ) ^ 2 / 2)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -((n : ℝ) ^ 2 / 2) ≤ 0 by linarith [sq_nonneg (n : ℝ)])
  refine ⟨r, div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity))
    (by nlinarith), div_le_of_le_mul₀ (by nlinarith) (by positivity) ((mul_le_of_le_one_left
    (by positivity) hp).trans (le_mul_of_one_le_right (by positivity) (by nlinarith))), ?_⟩
  rw [centralAuxL_eq_pqAddPow ht hd hfk n, genLucasFactorial_def, pqAddPow_def,
    phi_three_neg_two.1, phi_three_neg_two.2, Complex.one_cpow,
    show (-(-2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num,
    show -((n : ℂ) ^ 2 / 2) = (((-((n : ℝ) ^ 2 / 2) : ℝ)) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by norm_num)]
  dsimp only [r, d1, d2]; push_cast; congr 2
  · exact Finset.prod_congr rfl fun j _ => by
      rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, genLucas_three_neg_two_eq,
        Complex.cpow_natCast]
  · exact Finset.prod_congr rfl fun j _ => by rw [two_cpow_half_eq_sqrt, one_pow, mul_one]

private lemma centralAuxL_three_neg_two_norm_le (n : ℕ) :
    ‖centralAuxL 3 (-2) n‖ ≤ (4 : ℝ) ^ n := by
  obtain ⟨r, hr0, hrle, heq⟩ := centralAuxL_three_neg_two_eq_ofReal n
  rw [heq, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrle

private lemma fibonomial_three_neg_two_nonneg_real (N k : ℕ) (hk : k ≤ N) :
    ∃ r : ℝ, 0 ≤ r ∧ fibonomial 3 (-2) N k = (r : ℂ) := by
  refine ⟨(∏ j ∈ Finset.range k, ((2 : ℝ) ^ (N - j) - 1)) /
      (∏ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1) - 1)),
    div_nonneg (Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
      (Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num))), ?_⟩
  rw [fibonomial_def, genFibFactorial_def]; push_cast; congr 1 <;>
    exact Finset.prod_congr rfl fun j hj => by
      first
      | rw [← Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hk), genFib_three_neg_two_nat]
      | rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, genFib_three_neg_two_nat]
      push_cast; rfl

private lemma hasDerivAt_deformedSubBinom_zero (α : ℂ)
    (hc : ∀ n : ℕ, ‖fibonomial 3 (-2) α n * (1 / 16 : ℂ) ^ chooseTwo n‖ ≤ (4 : ℝ) ^ n) :
    HasDerivAt (fun x : ℂ => deformedSubBinomSeries 3 (-2) 1 (1 / 16) 1 x α)
      (-genFib 3 (-2) α) 0 ∧ deformedSubBinomSeries 3 (-2) 1 (1 / 16) 1 0 α = 1 := by
  let cf : ℕ → ℂ := fun n => fibonomial 3 (-2) α n * (1 / 16 : ℂ) ^ chooseTwo n * (-1 : ℂ) ^ n
  have hfeq : (fun x : ℂ => deformedSubBinomSeries 3 (-2) 1 (1 / 16) 1 x α) =
      fun x : ℂ => ∑' n : ℕ, cf n * x ^ n := by
    ext x; simp only [deformedSubBinomSeries_def, deformedBinomSeries_def, Complex.one_cpow,
      mul_one, cf]
    exact tsum_congr fun n => by rw [← neg_one_mul x, mul_pow]; ring
  have hsum : Summable (fun m : ℕ => ‖cf (m + 2)‖ * (1 / 16 : ℝ) ^ m) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => by
      calc ‖cf (m + 2)‖ * (1 / 16 : ℝ) ^ m ≤ (4 : ℝ) ^ (m + 2) * (1 / 16 : ℝ) ^ m := by
            gcongr; simpa [cf, norm_mul, norm_pow, norm_neg, norm_one] using hc (m + 2)
        _ = 16 * (1 / 4 : ℝ) ^ m := by
            rw [pow_add, mul_comm ((4 : ℝ) ^ m), mul_assoc, ← mul_pow]; norm_num)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 16)
  have hd0 := hasDerivAt_tsum_zero (r := 1 / 16) (by norm_num) hsum
  rw [show cf 1 = -genFib 3 (-2) α by dsimp only [cf]; rw [Nat.cast_one,
    fibonomial_one (by norm_num), chooseTwo_one, Complex.cpow_zero, mul_one, pow_one,
    mul_neg_one], ← hfeq] at hd0
  refine ⟨hd0, ?_⟩
  rw [deformedSubBinomSeries_def, deformedBinomSeries_def, tsum_eq_single 0] <;> simp_all

private lemma hasDerivAt_deformedSubRootSeries_zero :
    HasDerivAt (fun x : ℂ => deformedSubRootSeries 3 (-2) (1 / 16) x 1 2)
      (-genFib 3 (-2) ((1 : ℂ) / 2)) 0 ∧ deformedSubRootSeries 3 (-2) (1 / 16) 0 1 2 = 1 := by
  simpa only [deformedSubRootSeries_def, Nat.cast_one, Nat.cast_ofNat] using
    hasDerivAt_deformedSubBinom_zero ((1 : ℂ) / 2) fun n => by
      rw [norm_mul, chooseTwo_natCast, Complex.cpow_natCast, norm_pow,
        show ‖(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) by norm_num]
      exact (mul_le_mul (fibonomial_three_neg_two_half_bound n) (pow_le_one₀ (by norm_num)
        (by norm_num)) (by positivity) (by norm_num)).trans (by
          simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))

/-! ### Five Counterexamples for Section 5 Source Discrepancies (`arXiv:2306.07431v3`) -/

/-- Counterexample 1 (Section 5.1, line 718): substituting $x = 1/4$ into Theorem 8 omits the
factor $(1/4)^{n+1}$ inside the sum, disproved at $(s, t, v) = (3, -2, 1/256)$. -/
theorem erratum_sqrt_one_missing_quarter :
    deformedRootSeries 3 (-2) (1 / 256 : ℂ) 1 1 2 ≠
      1 + 4 * genFib 3 (-2) ((1 : ℂ) / 2) *
        ∑' n : ℕ, fibonomial 3 (-2) (2 * (n + 1)) (n + 1) *
          ((-1 : ℂ) ^ n * centralAuxL 3 (-2) n /
            (genLucas 3 (-2) (n + 1) * genFib 3 (-2) (2 * (n + 1) - 1))) *
          (1 / 256 : ℂ) ^ chooseTwo (n + 1) := by
  obtain ⟨ht, hd, harg, hfk, hlk, hden, _⟩ := fibonomial_half_and_neg_half_witness
  have hsum : Summable (fun k : ℕ =>
      fibonomial 3 (-2) ((1 : ℂ) / 2) k * (1 / 256 : ℂ) ^ chooseTwo k * (1 : ℂ) ^ k) :=
    (deformedBinom_summable_of_mul_lt ht hd one_ne_zero hfk
      (by rw [phi_three_neg_two.1, phi_three_neg_two.2]; norm_num)
      (by norm_num : ‖(1 : ℂ) * (1 / 256 : ℂ)‖ < ‖(-2 : ℂ)‖) ((1 : ℂ) / 2) 1).congr
      fun k => by simp [deformedBinomCoeff_def, Complex.one_cpow]
  let a : ℕ → ℂ := fun n => fibonomial 3 (-2) (2 * (n + 1)) (n + 1) *
    ((-1 : ℂ) ^ n * centralAuxL 3 (-2) n /
      (genLucas 3 (-2) (n + 1) * genFib 3 (-2) (2 * (n + 1) - 1))) *
    (1 / 256 : ℂ) ^ chooseTwo (n + 1)
  have ha0 : a 0 = 1 := by
    simp only [a, Nat.cast_zero, zero_add, mul_one, pow_zero, centralAuxL_zero, chooseTwo_one,
      Complex.cpow_zero]
    rw [show (2 : ℂ) - 1 = 1 by norm_num, fibonomial_one hd, genFib_one hd, mul_one,
      genFib_three_neg_two_eq, genLucas_three_neg_two_eq]; norm_num
  have ha_bound : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ (1 / 4 : ℝ) ^ n := fun n hn => by
    dsimp only [a]; rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      show 2 * (((n + 1 : ℕ) : ℂ)) - 1 = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
      norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, genLucas_three_neg_two_eq, Complex.cpow_natCast,
      show (2 : ℂ) ^ (n + 1) + 1 = (((2 : ℝ) ^ (n + 1) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_genFib_three_neg_two_nat,
      chooseTwo_natCast, Complex.cpow_natCast, norm_pow,
      show ‖(1 / 256 : ℂ)‖ = ((2 : ℝ) ^ 8)⁻¹ by norm_num, inv_pow, ← pow_mul,
      show 8 * (n + 1).choose 2 = 4 * n * (n + 1) by
        have := two_mul_choose_two_succ n; nlinarith]
    have h2a := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ n + 1)
    have h2b := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ 2 * n + 1)
    norm_num at h2a h2b
    have h35 : (35 : ℝ) ≤ ((2 : ℝ) ^ (n + 1) + 1) * ((2 : ℝ) ^ (2 * n + 1) - 1) := by nlinarith
    have hfib := fibonomial_three_neg_two_double_bound (n + 1)
    have hL := centralAuxL_three_neg_two_norm_le n
    have hexp : 2 * (n + 1) ^ 2 + 2 * n + 2 * n ≤ 4 * n * (n + 1) + 5 := by
      have : 0 ≤ ((n : ℤ) - 1) ^ 2 := sq_nonneg _; zify; nlinarith
    calc _ ≤ (2 : ℝ) ^ (2 * (n + 1) ^ 2) * ((4 : ℝ) ^ n / 35) *
          ((2 : ℝ) ^ (4 * n * (n + 1)))⁻¹ := by gcongr
      _ ≤ (1 / 4 : ℝ) ^ n := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, one_div_pow, ← pow_mul,
            show (2 : ℝ) ^ (2 * (n + 1) ^ 2) * ((2 : ℝ) ^ (2 * n) / 35) *
              ((2 : ℝ) ^ (4 * n * (n + 1)))⁻¹ = (2 : ℝ) ^ (2 * (n + 1) ^ 2 + 2 * n) /
              (35 * (2 : ℝ) ^ (4 * n * (n + 1))) by rw [pow_add]; ring,
            div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact (pow_le_pow_right₀ (by norm_num) hexp).trans (by
            rw [pow_add]; norm_num; linarith [show 0 ≤ (2 : ℝ) ^ (4 * n * (n + 1)) by positivity])
  obtain ⟨hsum_a_tail, htail_R⟩ := norm_tsum_le_geom (f := fun m => a (m + 1)) (C := 1 / 4)
    (r := 1 / 4) (by norm_num) (by norm_num) fun m =>
      (ha_bound (m + 1) (by omega)).trans_eq (by ring)
  obtain ⟨hsum_L_tail, htail_L⟩ := norm_tsum_le_geom
    (f := fun m => a (m + 1) * ((1 : ℂ) / 4) ^ (m + 2)) (C := 1 / 16) (r := 1 / 4)
    (by norm_num) (by norm_num) fun m => by
      rw [norm_mul, norm_pow, show ‖((1 : ℂ) / 4)‖ = (1 / 4 : ℝ) by norm_num]
      have h1 := (ha_bound (m + 1) (by omega)).trans (pow_le_one₀ (by norm_num) (by norm_num))
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by
        rw [one_mul, pow_add]; ring)
  have hg_c : 4 * genFib 3 (-2) ((1 : ℂ) / 2) = (((4 * (Real.sqrt 2 - 1) : ℝ)) : ℂ) := by
    rw [genFib_three_neg_two_eq, two_cpow_half_eq_sqrt]; push_cast; ring
  norm_num at htail_R htail_L
  have hre_R := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_R)).1
  have hre_L := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_L)).2
  intro heq; rw [deformedSqrtSeries_one_eq ht hd harg hfk hlk hden (1 / 256 : ℂ) hsum] at heq
  have hre := congrArg Complex.re heq
  change (1 + 4 * genFib 3 (-2) ((1 : ℂ) / 2) * ∑' n : ℕ, a n * ((1 : ℂ) / 4) ^ (n + 1)).re =
      (1 + 4 * genFib 3 (-2) ((1 : ℂ) / 2) * ∑' n : ℕ, a n).re at hre
  rw [((summable_nat_add_iff 1).mp hsum_L_tail).tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mp hsum_a_tail).tsum_eq_zero_add,
    ha0, one_mul, pow_one, hg_c] at hre
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.div_ofNat_re] at hre
  have hlo : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  nlinarith only [hre, hre_R, hre_L, hlo, hhi]

/-- Counterexample 2 (Section 5.1, line 722): the printed $(1,q)$-analog contains a spurious
factor $4$ and $(-\sqrt{q}; q)_n$ instead of $(-\sqrt{q}; q)_{n-1}$, disproved at $q = 1/16$. -/
theorem erratum_sqrt_q_analog_counterexample :
    deformedRootSeries (1 + (1 / 16 : ℝ)) (-(1 / 16 : ℝ)) (1 / 16 : ℝ) 1 1 2 ≠
      1 + 4 * QCalculus.qNumber (1 / 16 : ℝ) ((1 : ℂ) / 2) *
        ∑' n : ℕ, (-1 : ℂ) ^ n *
          (TauCeti.qPochhammer ((1 / 16 : ℂ) ^ 2) ((1 / 16 : ℂ) ^ 2) (n + 1) *
            TauCeti.qPochhammer (1 / 16 : ℂ) ((1 / 16 : ℂ) ^ 2) (n + 1) /
            (TauCeti.qPochhammer (1 / 16 : ℂ) (1 / 16) (n + 1) ^ 2 *
              TauCeti.qPochhammer (-(1 / 16 : ℂ)) (1 / 16) (n + 1) *
              TauCeti.qPochhammer (-(Real.sqrt (1 / 16) : ℝ) : ℂ) (1 / 16) (n + 1))) *
          ((1 / 16 : ℂ) ^ ((n : ℂ) / 2) * (1 - (1 / 16 : ℝ)) /
            (1 - (1 / 16 : ℂ) ^ (2 * n + 1))) := by
  have hsqrt16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow_n : ∀ n : ℕ, ((1 / 16 : ℂ) ^ ((n : ℂ) / 2)) = (1 / 4 : ℂ) ^ n := fun n => by
    rw [show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by norm_num,
      show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by norm_num),
      show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (1 / 4 : ℝ) 2,
      ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = n by push_cast; ring,
      Real.rpow_natCast]; push_cast; rfl
  have hqnum : QCalculus.qNumber (1 / 16 : ℝ) ((1 : ℂ) / 2) = 4 / 5 := by
    rw [QCalculus.qNumber_def]; push_cast
    have h1 := hpow_n 1; norm_num at h1; rw [h1]; norm_num
  let Pnum : ℕ → ℝ := fun n => TauCeti.qPochhammer (1 / 16 : ℝ) ((1 / 16) ^ 2) n
  let Pden : ℕ → ℝ := fun n => TauCeti.qPochhammer ((1 / 16 : ℝ) ^ 2) (1 / 16) n
  let Proot : ℕ → ℝ := fun n => TauCeti.qPochhammer (-(1 / 4 : ℝ)) (1 / 16) n
  have hPnum_pos : ∀ n, 0 < Pnum n :=
    fun n => TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n
  have hPnum_le : ∀ n, Pnum n ≤ 1 := fun n => by
    dsimp only [Pnum]; rw [TauCeti.qPochhammer_def]
    exact Finset.prod_le_one₀ (fun k _ => sub_nonneg.mpr <|
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (by norm_num)) fun k _ => sub_le_self _ (by positivity)
  have hPden_ge : ∀ n, 239 / 240 + (1 / 240) * (1 / 16 : ℝ) ^ n ≤ Pden n := fun n => by
    induction n with
    | zero => simp [Pden]; norm_num
    | succ m ih =>
      dsimp only [Pden] at ih ⊢; rw [TauCeti.qPochhammer_succ, pow_succ']
      have hu0 : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ m := by positivity
      have hu1 : (1 / 16 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpos : 0 ≤ 1 - (1 / 16 : ℝ) ^ 2 * (1 / 16 : ℝ) ^ m := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right ih hpos]
  have hPden_lb : ∀ n, 239 / 240 ≤ Pden n := fun n =>
    by linarith [hPden_ge n, show (0 : ℝ) ≤ (1 / 16 : ℝ) ^ n by positivity]
  have hProot_ge : ∀ n, 1 ≤ Proot n := fun n => by
    dsimp only [Proot]; rw [TauCeti.qPochhammer_def]
    exact Finset.one_le_prod₀ fun k _ => by
      linarith [show 0 ≤ (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ k by positivity]
  have hcoe : ∀ (a q : ℝ) (m : ℕ), ((TauCeti.qPochhammer a q m : ℝ) : ℂ) =
      TauCeti.qPochhammer (a : ℂ) (q : ℂ) m := fun a q m => by
    change Complex.ofRealHom (TauCeti.qPochhammer a q m) = _; rw [TauCeti.map_qPochhammer]; rfl
  have hq_cancel : ∀ n p : ℕ,
      (-1 : ℂ) ^ n *
        (TauCeti.qPochhammer ((1 / 16 : ℂ) ^ 2) ((1 / 16 : ℂ) ^ 2) (n + 1) *
          TauCeti.qPochhammer (1 / 16 : ℂ) ((1 / 16 : ℂ) ^ 2) (n + 1) /
          (TauCeti.qPochhammer (1 / 16 : ℂ) (1 / 16) (n + 1) ^ 2 *
            TauCeti.qPochhammer (-(1 / 16 : ℂ)) (1 / 16) (n + 1) *
            TauCeti.qPochhammer (-(1 / 4 : ℂ)) (1 / 16) p)) *
        ((1 / 16 : ℂ) ^ ((n : ℂ) / 2) * (1 - (1 / 16 : ℂ)) / (1 - (1 / 16 : ℂ) ^ (2 * n + 1))) =
      (((-1 : ℝ) ^ n * (Pnum n / (Pden n * Proot p)) * (1 / 4 : ℝ) ^ n : ℝ) : ℂ) := by
    intro n p
    have hp2 : 0 < TauCeti.qPochhammer (-(1 / 16 : ℝ)) (1 / 16) (n + 1) :=
      TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) (n + 1)
    have hp3 : 0 < Pden n := by linarith [hPden_lb n]
    have hp4 : 0 < Proot p := by linarith [hProot_ge p]
    have h1q : (1 : ℝ) - (1 / 16 : ℝ) ^ (2 * n + 1) ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)).ne'
    rw [hpow_n n, show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
    simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← hcoe,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1; dsimp only [Pnum, Pden, Proot] at hp3 hp4 ⊢
    rw [QCalculus.qPochhammer_sq_sq, TauCeti.qPochhammer_succ (1 / 16 : ℝ) ((1 / 16) ^ 2) n,
      show (1 / 16 : ℝ) * ((1 / 16 : ℝ) ^ 2) ^ n = (1 / 16 : ℝ) ^ (2 * n + 1) by
        rw [← pow_mul, pow_add, pow_one]; ring,
      TauCeti.qPochhammer_succ_left (1 / 16 : ℝ) (1 / 16) n,
      show (1 / 16 : ℝ) * (1 / 16 : ℝ) = (1 / 16 : ℝ) ^ 2 by ring]
    field_simp [hp2.ne', hp3.ne', hp4.ne', h1q]
  let u : ℕ → ℕ → ℝ := fun n p => (-1 : ℝ) ^ n * (Pnum n / (Pden n * Proot p)) * (1 / 4 : ℝ) ^ n
  have htail_bound : ∀ f : ℕ → ℕ, Summable (fun m => u (m + 1) (f m)) ∧
      ‖∑' m : ℕ, u (m + 1) (f m)‖ ≤ 60 / 239 / (1 - 1 / 4) := fun f =>
    norm_tsum_le_geom (C := 60 / 239) (r := 1 / 4) (by norm_num) (by norm_num) fun m => by
      have h1 := hPden_lb (m + 1); have h2 := hProot_ge (f m)
      have hd : 0 < Pden (m + 1) * Proot (f m) := by nlinarith
      dsimp only [u]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (div_nonneg (hPnum_pos _).le hd.le), abs_of_nonneg (by positivity)]
      have hdiv : Pnum (m + 1) / (Pden (m + 1) * Proot (f m)) ≤ 240 / 239 := by
        rw [div_le_iff₀ hd]; have := hPnum_le (m + 1); nlinarith
      exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by rw [pow_succ']; ring)
  obtain ⟨hsum_t_tail, ht_norm⟩ := htail_bound fun m => m + 1
  obtain ⟨hsum_s_tail, hs_norm⟩ := htail_bound fun m => m + 2
  intro heq; rw [deformedSqrtSeries_one_q_analog (by norm_num) (by norm_num), hqnum] at heq
  push_cast [hsqrt16] at heq
  rw [tsum_congr fun n => hq_cancel n n, tsum_congr fun n => hq_cancel n (n + 1),
    ← Complex.ofReal_tsum, ← Complex.ofReal_tsum] at heq
  have hreal : (1 + (4 / 5 : ℝ) * ∑' n : ℕ, u n n) =
      1 + (16 / 5 : ℝ) * ∑' n : ℕ, u n (n + 1) :=
    Complex.ofReal_injective <| by
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div]
      norm_num; dsimp only [u]; linear_combination heq
  have hu00 : u 0 0 = 1 := by
    simp only [u, Pnum, Pden, Proot, pow_zero, mul_one, TauCeti.qPochhammer_zero, div_one]
  have hu01 : u 0 1 = 4 / 5 := by
    simp only [u, Pnum, Pden, Proot, pow_zero, one_mul, mul_one,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]; norm_num
  have hsum_t : Summable (fun n => u n n) := (summable_nat_add_iff 1).mp hsum_t_tail
  have hsum_s : Summable (fun n => u n (n + 1)) :=
    (summable_nat_add_iff 1).mp (hsum_s_tail.congr fun m => by simp only [Nat.add_assoc])
  rw [hsum_t.tsum_eq_zero_add, hsum_s.tsum_eq_zero_add, hu00, hu01] at hreal
  norm_num at ht_norm hs_norm
  linarith only [hreal, (abs_le.mp (by simpa only [Real.norm_eq_abs] using ht_norm)).2,
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using hs_norm)).1]

/-- Counterexample 3 (Section 5.1, line 753 & Section 5.2, Theorem 11, line 784): at
$(s, t, v) = (3, -2, 1/16)$, $x = \pm 1/8$ gives $2S \ne S$, and omitting $x$ in the
denominator of Theorem 11 makes the LHS derivative at $0$ vanish while the RHS does not. -/
theorem erratum_half_sum_and_catalan_deriv_counterexample :
    (deformedRecipRootSeries 3 (-2) (1 / 16) (1 / 2 : ℂ) 1 2 +
        deformedSubRecipRootSeries 3 (-2) (1 / 16) (1 / 2 : ℂ) 1 2 ≠
      ∑' n : ℕ, (1 / 64 : ℂ) ^ n * fibonomial 3 (-2) (4 * n) (2 * n) *
        centralAuxL 3 (-2) (2 * n) * (1 / 16 : ℂ) ^ chooseTwo (2 * n)) ∧
    (deriv (fun x : ℂ =>
        (4 * genFib 3 (-2) (1 / 2 : ℂ) * phi 3 (-2) * x -
          (1 - deformedSubRootSeries 3 (-2) (1 / 16) (4 * phi 3 (-2) * x) 1 2) *
            deformedSubRootSeries 3 (-2) (1 / 16) (4 * (1 / 16) * x) 1 2) /
          (2 * phi 3 (-2) * phi' 3 (-2) *
            deformedSubRootSeries 3 (-2) (1 / 16) (4 * (1 / 16) * x) 1 2)) 0 ≠
      deriv (fun x : ℂ =>
        2 * genFib 3 (-2) (1 / 2 : ℂ) *
          ∑' n : ℕ, (fibonomial 3 (-2) (2 * n) n / genFib 3 (-2) (n + 1)) *
            genFib 3 (-2) n * centralAuxL 3 (-2) n *
            (1 / 16 : ℂ) ^ chooseTwo (n + 1) * x ^ n) 0) := by
  obtain ⟨ht, hd, harg, hfk, hlk, hden, hhalf, _, _, hsum_pos, hsum_alt, _⟩ :=
    catalan_gf_joint_witness
  constructor
  · have hsum_dbl := deformedInvSqrtSeries_half_sum ht hd harg hfk hlk hden (1 / 16 : ℂ)
      hsum_pos hsum_alt
    let c : ℕ → ℂ := fun n => (1 / 64 : ℂ) ^ n * fibonomial 3 (-2) (4 * n) (2 * n) *
      centralAuxL 3 (-2) (2 * n) * (1 / 16 : ℂ) ^ chooseTwo (2 * n)
    have hS_sum : Summable c :=
      (((hsum_alt.add hsum_pos).comp_injective
        (fun i j (h : 2 * i = 2 * j) => by omega)).div_const 2).congr fun n => by
        dsimp only [Function.comp_def, c]
        rw [show (-1 : ℂ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, show (8 : ℂ) ^ (2 * n) =
          (64 : ℂ) ^ n by rw [pow_mul]; norm_num, one_div_pow, show (2 : ℂ) * ((2 * n : ℕ) : ℂ) =
          4 * (n : ℂ) by push_cast; ring]; push_cast; ring
    have hterm_real : ∀ n : ℕ, ∃ r : ℝ, 0 ≤ r ∧ c n = (r : ℂ) := fun n => by
      obtain ⟨rF, _, hF⟩ := fibonomial_three_neg_two_nonneg_real (4 * n) (2 * n) (by omega)
      obtain ⟨rL, _, _, hL⟩ := centralAuxL_three_neg_two_eq_ofReal (2 * n)
      refine ⟨(1 / 64 : ℝ) ^ n * rF * rL * (1 / 16 : ℝ) ^ ((2 * n).choose 2), by positivity, ?_⟩
      dsimp only [c]; rw [show (4 : ℂ) * (n : ℂ) = ((4 * n : ℕ) : ℂ) by push_cast; rfl,
        show (2 : ℂ) * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl, hF, hL,
        chooseTwo_natCast, Complex.cpow_natCast]; push_cast; rfl
    choose a ha_nonneg ha_eq using hterm_real
    have ha_sum : Summable a := Summable.of_norm <| hS_sum.norm.congr fun n => by
      rw [ha_eq n, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg n)]
    have ha0 : a 0 = 1 := Complex.ofReal_injective (by simpa [c] using (ha_eq 0).symm)
    rw [hsum_dbl, show (∑' n : ℕ, (1 / (64 : ℂ) ^ n) * fibonomial 3 (-2) (4 * n) (2 * n) *
        centralAuxL 3 (-2) (2 * n) * (1 / 16 : ℂ) ^ chooseTwo (2 * n)) = ∑' n : ℕ, c n from
      tsum_congr fun n => by dsimp only [c]; rw [one_div_pow],
      tsum_congr ha_eq, ← Complex.ofReal_tsum]
    intro heq
    linarith [ha0 ▸ ha_sum.le_tsum 0 (fun n _ => ha_nonneg n), Complex.ofReal_injective
      (by simpa using heq : ((2 * ∑' n : ℕ, a n : ℝ) : ℂ) = ((∑' n : ℕ, a n : ℝ) : ℂ))]
  · let f : ℂ → ℂ := fun y => deformedSubRootSeries 3 (-2) (1 / 16) y 1 2
    obtain ⟨hf_deriv, hf0⟩ : HasDerivAt f (-genFib 3 (-2) (1 / 2 : ℂ)) 0 ∧ f 0 = 1 :=
      hasDerivAt_deformedSubRootSeries_zero
    have hL_deriv : deriv (fun x : ℂ =>
        (4 * genFib 3 (-2) (1 / 2 : ℂ) * phi 3 (-2) * x -
          (1 - f (4 * phi 3 (-2) * x)) * f (4 * (1 / 16) * x)) /
          (2 * phi 3 (-2) * phi' 3 (-2) * f (4 * (1 / 16) * x))) 0 = 0 := by
      simp only [phi_three_neg_two.1, phi_three_neg_two.2,
        show ∀ x : ℂ, f (4 * (1 / 16) * x) = f ((1 / 4) * x) from fun x => by ring_nf,
        show ∀ x : ℂ, f (4 * 2 * x) = f (8 * x) from fun x => by ring_nf]
      have hd_scale (k : ℂ) :
          HasDerivAt (fun x : ℂ => f (k * x)) (-genFib 3 (-2) (1 / 2 : ℂ) * k) 0 :=
        (by simpa only [mul_zero] using hf_deriv :
          HasDerivAt f (-genFib 3 (-2) (1 / 2 : ℂ)) (k * 0)).comp 0
          (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul k)
      have hd_num : HasDerivAt (fun x : ℂ =>
          4 * genFib 3 (-2) (1 / 2 : ℂ) * 2 * x - (1 - f (8 * x)) * f ((1 / 4) * x)) 0 0 := by
        have hlin : HasDerivAt (fun x : ℂ => 4 * genFib 3 (-2) (1 / 2 : ℂ) * 2 * x)
            (4 * genFib 3 (-2) (1 / 2 : ℂ) * 2) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul _
        convert hlin.sub (((hd_scale 8).const_sub 1).mul (hd_scale (1 / 4))) using 1
        simp only [mul_zero, hf0, sub_self, zero_mul, add_zero]; ring
      change deriv ((fun x : ℂ => 4 * genFib 3 (-2) (1 / 2 : ℂ) * 2 * x -
          (1 - f (8 * x)) * f ((1 / 4) * x)) / fun x : ℂ => 2 * 2 * 1 * f ((1 / 4) * x)) 0 = 0
      rw [(hd_num.div ((hd_scale (1 / 4)).const_mul (2 * 2 * 1)) (by simp [hf0])).deriv]
      simp [hf0]
    let cR : ℕ → ℂ := fun n => (fibonomial 3 (-2) (2 * n) n / genFib 3 (-2) (n + 1)) *
      genFib 3 (-2) n * centralAuxL 3 (-2) n * (1 / 16 : ℂ) ^ chooseTwo (n + 1)
    have hcR_bound : ∀ n : ℕ, ‖cR n‖ ≤ 1 := fun n => by
      dsimp only [cR]; cases n with
      | zero => simp
      | succ m =>
        let k := m + 1
        have hratio : ‖genFib 3 (-2) k‖ ≤ ‖genFib 3 (-2) ((k : ℂ) + 1)‖ := by
          rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
            norm_genFib_three_neg_two_nat, norm_genFib_three_neg_two_nat]
          linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ k + 1)]
        have hv : ‖(1 / 16 : ℂ) ^ chooseTwo ((k : ℂ) + 1)‖ =
            ((2 : ℝ) ^ (2 * (k * (k + 1))))⁻¹ := by
          rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, chooseTwo_natCast,
            Complex.cpow_natCast, norm_pow, show ‖(1 / 16 : ℂ)‖ = ((2 : ℝ) ^ 4)⁻¹ by norm_num,
            inv_pow, ← pow_mul, show 4 * (k + 1).choose 2 = 2 * (k * (k + 1)) by
              nlinarith [two_mul_choose_two_succ k]]
        have hfib := fibonomial_three_neg_two_double_bound k
        have hL := centralAuxL_three_neg_two_norm_le k
        rw [norm_mul, norm_mul, norm_mul, norm_div, hv]
        calc _ ≤ ((2 : ℝ) ^ (2 * k ^ 2) / ‖genFib 3 (-2) ((k : ℂ) + 1)‖) *
              ‖genFib 3 (-2) ((k : ℂ) + 1)‖ * (4 : ℝ) ^ k *
              ((2 : ℝ) ^ (2 * (k * (k + 1))))⁻¹ := by gcongr
          _ = 1 := by
              rw [div_mul_cancel₀ _ (lt_of_lt_of_le (by norm_num)
                (one_le_norm_genFib_three_neg_two_succ k)).ne',
                show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_inv_eq_one₀ (by positivity),
                ← pow_add]; congr 1; ring
    have hR_sum : Summable (fun m : ℕ => ‖cR (m + 2)‖ * (1 / 2 : ℝ) ^ m) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) (fun m =>
        (mul_le_mul_of_nonneg_right (hcR_bound (m + 2)) (by positivity)).trans_eq (one_mul _))
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hcR1 : cR 1 = centralAuxL 3 (-2) 1 / 16 := by
      dsimp only [cR]; rw [show (2 : ℂ) * ((1 : ℕ) : ℂ) = 2 by norm_num, Nat.cast_one,
        show (1 : ℂ) + 1 = 2 by norm_num, fibonomial_one hd, genFib_three_neg_two_eq 2,
        genFib_one hd, show chooseTwo 2 = 1 by simp [chooseTwo_def]; norm_num, Complex.cpow_one]
      norm_num; ring
    obtain ⟨rL1, hrL1_pos, _, hrL1_eq⟩ := centralAuxL_three_neg_two_eq_ofReal 1
    have hL1_ne : centralAuxL 3 (-2) 1 ≠ 0 := hrL1_eq ▸ Complex.ofReal_ne_zero.mpr hrL1_pos.ne'
    have hR_deriv : deriv (fun x : ℂ => 2 * genFib 3 (-2) (1 / 2 : ℂ) * ∑' n : ℕ, cR n * x ^ n)
        0 = 2 * genFib 3 (-2) (1 / 2 : ℂ) * (centralAuxL 3 (-2) 1 / 16) := by
      rw [((hasDerivAt_tsum_zero (r := 1 / 2) (by norm_num) hR_sum).const_mul _).deriv, hcR1]
    dsimp only [f] at hL_deriv; dsimp only [cR] at hR_deriv; rw [hL_deriv, hR_deriv]
    exact Ne.symm (mul_ne_zero (mul_ne_zero (by norm_num) hhalf)
      (div_ne_zero hL1_ne (by norm_num)))

/-- Counterexample 4 (Section 5.2, Theorem 11, line 784): at $(s, t, v) = (3, -2, 1/16)$,
$\sqrt[(2)]{(1 \ominus_{1,v} x)_{s,t}^{(-1)}} \ne 1 / \sqrt[(2)]{(1 \ominus_{1,v} x)_{s,t}}$,
since both equal $1$ at $x = 0$ while their product has nonzero derivative at $x = 0$. -/
theorem erratum_recip_root_ne_inv_root :
    deriv (fun x : ℂ =>
      deformedSubRecipRootSeries 3 (-2) (1 / 16) x 1 2 *
        deformedSubRootSeries 3 (-2) (1 / 16) x 1 2) 0 ≠ 0 ∧
    (fun x : ℂ => deformedSubRecipRootSeries 3 (-2) (1 / 16) x 1 2) ≠
      (fun x : ℂ => 1 / deformedSubRootSeries 3 (-2) (1 / 16) x 1 2) := by
  let f : ℂ → ℂ := fun x => deformedSubRecipRootSeries 3 (-2) (1 / 16) x 1 2
  let g : ℂ → ℂ := fun x => deformedSubRootSeries 3 (-2) (1 / 16) x 1 2
  obtain ⟨hg_deriv, hg0⟩ := hasDerivAt_deformedSubRootSeries_zero
  obtain ⟨hf_deriv, hf0⟩ : HasDerivAt f (-genFib 3 (-2) (-((1 : ℂ) / 2))) 0 ∧ f 0 = 1 := by
    simpa only [f, deformedSubRecipRootSeries_def, Nat.cast_one, Nat.cast_ofNat] using
      hasDerivAt_deformedSubBinom_zero (-((1 : ℂ) / 2)) fun n => by
        rw [norm_mul, chooseTwo_natCast, Complex.cpow_natCast, norm_pow,
          show ‖(1 / 16 : ℂ)‖ = ((2 : ℝ) ^ 4)⁻¹ by norm_num, inv_pow, ← pow_mul,
          show -((1 : ℂ) / 2) = -(1 : ℂ) / 2 by ring, fibonomial_neg_half_three_neg_two n,
          norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow,
          show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
        have hch : 2 * n ^ 2 = 4 * n.choose 2 + 2 * n := by
          cases n with | zero => simp | succ m => nlinarith [two_mul_choose_two_succ m]
        calc 1 / (4 : ℝ) ^ n * ‖fibonomial 3 (-2) (2 * ↑n) n‖ * ‖centralAuxL 3 (-2) n‖ *
              ((2 : ℝ) ^ (4 * n.choose 2))⁻¹
            ≤ 1 / (4 : ℝ) ^ n * (2 : ℝ) ^ (2 * n ^ 2) * (4 : ℝ) ^ n *
                ((2 : ℝ) ^ (4 * n.choose 2))⁻¹ := by
              gcongr <;> [exact fibonomial_three_neg_two_double_bound n;
                exact centralAuxL_three_neg_two_norm_le n]
          _ = (4 : ℝ) ^ n := by
              rw [hch, pow_add, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]; field_simp
  have hprod_deriv : deriv (fun x : ℂ => f x * g x) 0 ≠ 0 := by
    rw [show (fun x : ℂ => f x * g x) = f * g by rfl, (hf_deriv.mul hg_deriv).deriv, hf0, hg0,
      mul_one, one_mul]
    intro heq
    have hsum : (Real.sqrt 2)⁻¹ + Real.sqrt 2 - 2 = 0 := by
      have h1 : genFib 3 (-2) (-((1 : ℂ) / 2)) + genFib 3 (-2) ((1 : ℂ) / 2) = 0 := by
        linear_combination -heq
      rw [genFib_three_neg_two_eq, genFib_three_neg_two_eq, Complex.cpow_neg,
        two_cpow_half_eq_sqrt] at h1
      exact Complex.ofReal_injective (by push_cast; linear_combination h1)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hm := congrArg (· * Real.sqrt 2) hsum
    field_simp [hne] at hm
    nlinarith [sq_nonneg (2 * Real.sqrt 2 - 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hprod_deriv, fun hfg => hprod_deriv ?_⟩
  change f = fun x => 1 / g x at hfg
  have hev : (fun x : ℂ => f x * g x) =ᶠ[nhds 0] fun _ => (1 : ℂ) :=
    (hg_deriv.continuousAt.eventually_ne (by rw [hg0]; exact one_ne_zero)).mono fun x hgx => by
      dsimp only; rw [congrFun hfg x, one_div_mul_cancel hgx]
  rw [hev.deriv_eq, deriv_const]

/-- Counterexample 5 (Section 5.1, line 726): at $(s, t, v) = (3, -2, 2)$
($v = -t$, $\varphi_{3,-2} = 2$, $\varphi'_{3,-2} = 1$), the LHS square-root series
$\sqrt[(2)]{(1 \oplus_{1,2} 1)_{3,-2}}$ converges (`Summable`), whereas both RHS infinite
products fail to be multipliable or converge to any nonzero value, and under `tprod` totalization
$\mathrm{Re}(\mathrm{LHS}) > 11/10 > 2^{1/8} = \mathrm{RHS}$. -/
theorem erratum_sqrt_infProd_counterexample :
    Summable (fun k : ℕ =>
      deformedBinomCoeff 3 (-2) 1 2 ((1 : ℂ) / 2) k * (1 : ℂ) ^ k) ∧
    ¬ Multipliable (fun k : ℕ =>
      phi 3 (-2) ^ k * 1 + phi' 3 (-2) ^ k * (phi 3 (-2) ^ (-(1 : ℂ) / 2))) ∧
    ¬ Multipliable (fun k : ℕ =>
      phi 3 (-2) ^ k * (phi 3 (-2) ^ ((1 : ℂ) / 2)) +
        phi' 3 (-2) ^ k *
          (phi' 3 (-2) ^ ((1 : ℂ) / 2) * phi 3 (-2) ^ (-(1 : ℂ) / 2))) ∧
    (∀ a : ℂ, a ≠ 0 →
      ¬ HasProd (fun k : ℕ =>
        phi 3 (-2) ^ k * 1 + phi' 3 (-2) ^ k * (phi 3 (-2) ^ (-(1 : ℂ) / 2))) a) ∧
    (∀ a : ℂ, a ≠ 0 →
      ¬ HasProd (fun k : ℕ =>
        phi 3 (-2) ^ k * (phi 3 (-2) ^ ((1 : ℂ) / 2)) +
          phi' 3 (-2) ^ k *
            (phi' 3 (-2) ^ ((1 : ℂ) / 2) * phi 3 (-2) ^ (-(1 : ℂ) / 2))) a) ∧
    deformedRootSeries 3 (-2) 2 1 1 2 ≠
      phi 3 (-2) ^ ((1 : ℂ) / 8) *
        (deformedInfProd 3 (-2) 1 (phi 3 (-2) ^ (-(1 : ℂ) / 2)) /
          deformedInfProd 3 (-2) (phi 3 (-2) ^ ((1 : ℂ) / 2))
            (phi' 3 (-2) ^ ((1 : ℂ) / 2) * phi 3 (-2) ^ (-(1 : ℂ) / 2))) := by
  obtain ⟨ht, hd, _, hfk, _, _, _⟩ := fibonomial_half_and_neg_half_witness
  obtain ⟨hφ, hφ'⟩ := phi_three_neg_two
  have hsum_c := deformedBinom_summable_of_mul_eq_lt_one (v := 2) ht hd one_ne_zero hfk
    (by rw [hφ, hφ']; norm_num) (by norm_num) ((1 : ℂ) / 2) 1
    (by rw [hφ, hφ', Complex.one_cpow, Complex.one_cpow]; norm_num)
  have hinv_sqrt : (2 : ℂ) ^ (-(1 : ℂ) / 2) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [show -(1 : ℂ) / 2 = -((1 : ℂ) / 2) by ring, Complex.cpow_neg, two_cpow_half_eq_sqrt]; simp
  have hφ_gt : 1 < ‖phi 3 (-2)‖ := by rw [hφ]; norm_num
  have hφ'_lt : ‖phi' 3 (-2)‖ < ‖phi 3 (-2)‖ := by rw [hφ, hφ']; norm_num
  have hφ_ne : phi 3 (-2) ^ ((1 : ℂ) / 2) ≠ 0 := by rw [hφ, two_cpow_half_eq_sqrt]; simp
  have hre_ne {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h => by simp [h] at hz
  have h2_c (k : ℕ) : (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  have hm1 := not_multipliable_deformedInfProd_of_norm_gt_one hφ_gt hφ'_lt one_ne_zero
    (phi 3 (-2) ^ (-(1 : ℂ) / 2)) fun k => hre_ne <| by
      rw [hφ, hφ', hinv_sqrt, one_pow, mul_one, one_mul, h2_c, ← Complex.ofReal_add,
        Complex.ofReal_re]; positivity
  have hm2 := not_multipliable_deformedInfProd_of_norm_gt_one hφ_gt hφ'_lt hφ_ne
    (phi' 3 (-2) ^ ((1 : ℂ) / 2) * phi 3 (-2) ^ (-(1 : ℂ) / 2)) fun k => hre_ne <| by
      rw [hφ, hφ', two_cpow_half_eq_sqrt, hinv_sqrt, Complex.one_cpow, one_pow, one_mul,
        one_mul, h2_c, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]; positivity
  refine ⟨hsum_c, hm1, hm2,
    fun _ => not_hasProd_ne_zero_deformedInfProd_of_norm_gt_one hφ_gt hφ'_lt one_ne_zero _,
    fun _ => not_hasProd_ne_zero_deformedInfProd_of_norm_gt_one hφ_gt hφ'_lt hφ_ne _, ?_⟩
  let c : ℕ → ℂ := fun k => fibonomial 3 (-2) ((1 : ℂ) / 2) k * (2 : ℂ) ^ chooseTwo k
  have hc_sum : Summable c := hsum_c.congr fun k => by simp [deformedBinomCoeff_def, c]
  have hlo : (141 / 100 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 2 < 10 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc_bd : ∀ m : ℕ, ‖c (m + 2)‖ ≤ (1 / 10 : ℝ) * (2 / 3 : ℝ) ^ m := fun m => by
    induction m with
    | zero =>
      have hmul : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      have hc2 : c 2 = (((Real.sqrt 2 - 1) * ((Real.sqrt 2)⁻¹ - 1) * (2 / 3) : ℝ) : ℂ) := by
        dsimp only [c]; rw [fibonomial_succ _ _ _ 1, Nat.cast_one, fibonomial_one hd,
          show (1 : ℂ) / 2 - 1 = -(1 : ℂ) / 2 by ring, genFib_three_neg_two_eq,
          genFib_three_neg_two_eq, two_cpow_half_eq_sqrt, hinv_sqrt, show (1 : ℂ) + 1 =
            ((2 : ℕ) : ℂ) by norm_num, genFib_three_neg_two_nat, chooseTwo_natCast 2,
          Complex.cpow_natCast]; push_cast; norm_num; ring
      rw [zero_add, hc2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by linarith), abs_of_nonpos (by nlinarith)]; norm_num; nlinarith
    | succ m ih =>
      let k := m + 2
      have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
        le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ k))
      have hstep : (‖genFib 3 (-2) ((1 : ℂ) / 2 - k)‖ /
            ‖genFib 3 (-2) ((k : ℂ) + 1)‖) * (2 : ℝ) ^ k ≤ 2 / 3 := by
        rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
          norm_genFib_three_neg_two_nat, pow_succ' (2 : ℝ) k, mul_comm, ← mul_div_assoc,
          div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [norm_genFib_three_neg_two_half_sub k, show 0 ≤ (2 : ℝ) ^ k by positivity]
      have hratio : ‖c (k + 1)‖ = ‖c k‖ * ((‖genFib 3 (-2) ((1 : ℂ) / 2 - k)‖ /
          ‖genFib 3 (-2) ((k : ℂ) + 1)‖) * (2 : ℝ) ^ k) := by
        simpa [c, deformedBinomCoeff_def, mul_assoc] using
          norm_deformedBinomCoeff_succ (s := 3) (t := -2) (u := 1) (v := 2) one_ne_zero hfk _ k
      exact (hratio ▸ mul_le_mul ih hstep (by positivity) (by positivity)).trans_eq
        (by rw [pow_succ]; ring)
  have htail := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_tsum_le_geom
    (f := fun m => c (m + 2)) (C := 1 / 10) (r := 2 / 3) (by norm_num) (by norm_num) hc_bd).2)).1
  have hL : (deformedRootSeries 3 (-2) 2 1 1 2).re = Real.sqrt 2 + (∑' m : ℕ, c (m + 2)).re := by
    rw [show deformedRootSeries 3 (-2) 2 1 1 2 = ∑' k : ℕ, c k by
        simp [deformedRootSeries_def, deformedBinomSeries_def, c],
      hc_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hc_sum).tsum_eq_zero_add, zero_add]
    simp only [c, Nat.cast_zero, Nat.cast_one, fibonomial_zero, chooseTwo_zero, fibonomial_one hd,
      chooseTwo_one, Complex.cpow_zero, mul_one, genFib_three_neg_two_eq, two_cpow_half_eq_sqrt,
      Nat.add_assoc, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]; ring
  intro heq; have hre := congrArg Complex.re heq
  rw [hL, deformedInfProd_def, deformedInfProd_def, tprod_eq_one_of_not_multipliable hm1,
    tprod_eq_one_of_not_multipliable hm2, div_one, mul_one, hφ,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show (1 : ℂ) / 8 = ((1 / 8 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num), Complex.ofReal_re] at hre
  linarith [(Real.rpow_lt_rpow (by norm_num) (by norm_num : (2 : ℝ) < (11 / 10 : ℝ) ^ 8)
    (by norm_num : (0 : ℝ) < 1 / 8)).trans_eq (by rw [show (1 : ℝ) / 8 = ((8 : ℕ) : ℝ)⁻¹ by
      norm_num, Real.pow_rpow_inv_natCast (by norm_num) (by simp)])]

end

end Papers.arxiv_2306_07431
