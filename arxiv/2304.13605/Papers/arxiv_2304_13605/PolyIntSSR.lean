module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13605.SumOfLogs

/-!
# Polynomial-Integer Lower Bound for Sum of Square Roots and Non-Vacuity Witnesses

Formalizes Related Work Theorem 2 (`thm:SSR_PolynomialInteger`, Kayal–Saha 2012,
`arxiv.tex:167-172`) from Louis Gaillard and Gorav Jindal, *On the Order of Power Series and the
Sum of Square Roots Problem* (`arXiv:2304.13605`), together with unconditional non-degenerate
joint-hypothesis witnesses across the power-series and polynomial-integer theorems, all under
standard Lean axioms.

## Main results

- `abs_sum_sqrt_poly_int_ge` (`thm:SSR_PolynomialInteger`, `arxiv.tex:167-172`): polynomial-integer
  gap lower bound $|S| \ge X^{-q(n, d)}$ for nonzero signed sums of square roots
  $S = \sum_{i=1}^n \delta_i \sqrt{a_i}$ when $X \ge (B + 1)^{p(n, d)}$.
- `witness_order_sum_log_poly`: non-degenerate witness for `order_sum_log_poly` (`prop:log`).
-/

public section

namespace Papers.arxiv_2304_13605

open PowerSeries Finset
open scoped Polynomial BigOperators

/-! ### Binomial-series helpers for $\sqrt{1 + u}$ -/

private lemma choose_succ_real (r : ℝ) (k : ℕ) :
    Ring.choose r (k + 1) = Ring.choose r k * (r - (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, pow_zero, pow_one, smul_eq_mul, smul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul, mul_inv]
  simp only [nsmul_one]
  ring

private lemma abs_choose_half_le_one (k : ℕ) : |Ring.choose (1 / 2 : ℝ) k| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hden : |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
    rw [choose_succ_real, abs_div, abs_mul, hden]
    have hnum : |(1 / 2 : ℝ) - (k : ℝ)| ≤ (k : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_one (Nat.cast_pos.mpr (Nat.succ_pos k))]
    calc |Ring.choose (1 / 2 : ℝ) k| * |(1 / 2 : ℝ) - (k : ℝ)|
        ≤ 1 * ((k : ℝ) + 1) := mul_le_mul ih hnum (abs_nonneg _) zero_le_one
      _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma abs_choose_half_succ_le_half (k : ℕ) :
    |Ring.choose (1 / 2 : ℝ) (k + 1)| ≤ 1 / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hden : |((k + 1 + 1 : ℕ) : ℝ)| = ((k + 1 + 1 : ℕ) : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos (k + 1)))
    rw [choose_succ_real, abs_div, abs_mul, hden]
    have hnum : |(1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)| ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
      push_cast; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    calc |Ring.choose (1 / 2 : ℝ) (k + 1)| * |(1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)| /
          ((k + 1 + 1 : ℕ) : ℝ)
        ≤ (1 / 2) * ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) := by gcongr
      _ = 1 / 2 := mul_div_cancel_right₀ (1 / 2) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

private lemma exists_int_two_pow_mul_factorial_mul_choose_half (k : ℕ) :
    ∃ z : ℤ, ((2 ^ k * k.factorial : ℕ) : ℝ) * Ring.choose (1 / 2 : ℝ) k = (z : ℝ) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * (1 - 2 * (k : ℤ)), ?_⟩
    rw [choose_succ_real]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hstep : ((2 ^ (k + 1) * (k + 1).factorial : ℕ) : ℝ) =
        ((2 ^ k * k.factorial : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hstep]
    calc ((2 ^ k * k.factorial : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ)) *
          (Ring.choose (1 / 2 : ℝ) k * ((1 / 2 : ℝ) - (k : ℝ)) / ((k + 1 : ℕ) : ℝ))
        = (((2 ^ k * k.factorial : ℕ) : ℝ) * Ring.choose (1 / 2 : ℝ) k) *
            (1 - 2 * (k : ℝ)) := by field_simp [hk1]
      _ = (z : ℝ) * (1 - 2 * (k : ℝ)) := by rw [hz]
      _ = ((z * (1 - 2 * (k : ℤ)) : ℤ) : ℝ) := by push_cast; ring

private lemma hasSum_choose_half_mul_pow_eq_sqrt {u : ℝ} (hu : |u| ≤ 1 / 2) :
    HasSum (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) k * u ^ k) (Real.sqrt (1 + u)) := by
  have hnorm : Summable (fun k : ℕ ↦ ‖Ring.choose (1 / 2 : ℝ) k * u ^ k‖) := by
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |Ring.choose (1 / 2 : ℝ) k| * |u| ^ k ≤ 1 * (1 / 2) ^ k :=
          mul_le_mul (abs_choose_half_le_one k) (pow_le_pow_left₀ (abs_nonneg u) hu k)
            (pow_nonneg (abs_nonneg u) k) zero_le_one
      _ = (1 / 2) ^ k := one_mul _
  have hsum : Summable (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) k * u ^ k) := hnorm.of_norm
  set s : ℝ := ∑' k : ℕ, Ring.choose (1 / 2 : ℝ) k * u ^ k
  have hs_sq : s * s = 1 + u := by
    rw [show s * s = ∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n,
        (Ring.choose (1 / 2 : ℝ) ij.1 * u ^ ij.1) * (Ring.choose (1 / 2 : ℝ) ij.2 * u ^ ij.2) from
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
    have hcoeff : ∀ n : ℕ,
        ∑ ij ∈ Finset.antidiagonal n,
          (Ring.choose (1 / 2 : ℝ) ij.1 * u ^ ij.1) * (Ring.choose (1 / 2 : ℝ) ij.2 * u ^ ij.2) =
        Ring.choose (1 : ℝ) n * u ^ n := by
      intro n
      have hcv := Ring.add_choose_eq (R := ℝ) (r := 1 / 2) (s := 1 / 2) n (Commute.all _ _)
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hcv
      rw [hcv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hij, pow_add]
      ring
    simp_rw [hcoeff]
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have hs_nonneg : 0 ≤ s := by
    have hshift : s = 1 + ∑' k : ℕ, Ring.choose (1 / 2 : ℝ) (k + 1) * u ^ (k + 1) := by
      dsimp only [s]
      rw [hsum.tsum_eq_zero_add]
      simp
    have htail_norm : Summable (fun k : ℕ ↦ ‖Ring.choose (1 / 2 : ℝ) (k + 1) * u ^ (k + 1)‖) :=
      (summable_nat_add_iff 1).mpr hnorm
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) (1 / 2) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_left (1 / 4 : ℝ)
      norm_num at hg
      exact hg
    have htail_le : |∑' k : ℕ, Ring.choose (1 / 2 : ℝ) (k + 1) * u ^ (k + 1)| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
      refine (htail_norm.tsum_le_tsum (fun k ↦ ?_) hgeom.summable).trans hgeom.tsum_eq.le
      rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ']
      calc |Ring.choose (1 / 2 : ℝ) (k + 1)| * (|u| * |u| ^ k)
          ≤ (1 / 2) * ((1 / 2) * (1 / 2) ^ k) := by
            gcongr
            exact abs_choose_half_succ_le_half k
        _ = (1 / 4) * (1 / 2) ^ k := by ring
    linarith [(abs_le.mp htail_le).1]
  have hs_eq : s = Real.sqrt (1 + u) := by
    rw [← hs_sq, Real.sqrt_mul_self hs_nonneg]
  exact hs_eq ▸ hsum.hasSum

/-! ### Open Problem 4 (`pb:SSR_lower_bd`) and Theorem 2 (`thm:SSR_PolynomialInteger`) -/

/-- Problem 4 (`pb:SSR_lower_bd`, `arxiv.tex:152-155`): open number-theoretic conjecture asking
whether there exists a bivariate polynomial $q(n, B)$ such that every nonzero signed sum of
square roots $S = \sum_{i=1}^n \delta_i \sqrt{a_i}$ with $\delta_i \in \{-1, 1\}$ and
$1 \le a_i < 2^B$ satisfies $|S| \ge 2^{-q(n, B)}$. -/
@[expose] def SSRLowerBoundConjecture : Prop :=
  ∃ q : MvPolynomial (Fin 2) ℤ,
    ∀ (n B : ℕ) (δ : Fin n → ℤ) (a : Fin n → ℕ),
      (∀ i, δ i = 1 ∨ δ i = -1) →
      (∀ i, 1 ≤ a i ∧ a i < 2 ^ B) →
      (∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)) ≠ 0 →
      1 / (2 : ℝ) ^ (MvPolynomial.eval ![(n : ℤ), (B : ℤ)] q) ≤
        |∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)|

private lemma abs_intCast_le_of_natAbs_le {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B) :
    |(z : ℝ)| ≤ (B : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast h

private lemma polyint_ssr_exp_bounds {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) :
    let M : ℕ := 2 * d * n ^ 2 + n
    let P1 : ℕ := 20 * (M + 2) ^ 2
    let P2 : ℕ := 2 * (M + 2) ^ 2
    3 ≤ M ∧ d ≤ M ∧ n ≤ M ∧ M + 3 ≤ P1 ∧ M ^ 2 + M + 1 ≤ P1 ∧ M + 1 ≤ P2 := by
  intro M P1 P2
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hdn2 : d ≤ 2 * d * n ^ 2 := by nlinarith
  refine ⟨by dsimp [M]; nlinarith, by dsimp [M]; omega, by dsimp [M]; omega,
    by dsimp [P1]; nlinarith, by dsimp [P1]; nlinarith, by dsimp [P2]; nlinarith⟩

private lemma polyint_ssr_tail_exp_le (M t : ℕ) (ht : 1 ≤ t) :
    2 * ((t + 1) + M + (M + 2) * (M + t + 1) + M + M ^ 2) ≤ 20 * (M + 2) ^ 2 * t := by
  nlinarith

/-- Theorem 2 (`thm:SSR_PolynomialInteger`, Kayal–Saha 2012, `arxiv.tex:167-172`):
polynomial-integer lower bound for nonzero signed sums of square roots. There exist fixed
bivariate integer polynomials $p(n, d)$ and $q(n, d)$ such that whenever
$S = \sum_{i=1}^n \delta_i \sqrt{a_i} \neq 0$ with $\delta_i \in \{-1, 1\}$,
$a_i = X^{d_i} + \sum_{j=1}^{d_i} b_{j, i} X^{d_i - j} > 0$, $d_i > 0$,
$B \ge \max(|b_{j,i}|, 1)$, $d \ge d_i$, and $X \ge (B + 1)^{p(n, d)}$, we have
$|S| \ge X^{-q(n, d)}$. -/
theorem abs_sum_sqrt_poly_int_ge :
    ∃ p q : MvPolynomial (Fin 2) ℤ,
      ∀ (n : ℕ) (δ : Fin n → ℤ) (deg : Fin n → ℕ) (b : (i : Fin n) → Fin (deg i) → ℤ)
        (X : ℕ) (a : Fin n → ℕ) (B d : ℕ),
        (∀ i, δ i = 1 ∨ δ i = -1) →
        (∀ i, 0 < deg i) →
        0 < X →
        (∀ i, 0 < a i) →
        (∀ i, (a i : ℤ) = (X : ℤ) ^ deg i +
          ∑ j : Fin (deg i), b i j * (X : ℤ) ^ (deg i - 1 - j.val)) →
        1 ≤ B →
        (∀ i (j : Fin (deg i)), (b i j).natAbs ≤ B) →
        (∀ i, deg i ≤ d) →
        ((B + 1 : ℕ) : ℝ) ^ (MvPolynomial.eval ![(n : ℤ), (d : ℤ)] p) ≤ (X : ℝ) →
        (∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)) ≠ 0 →
        1 / (X : ℝ) ^ (MvPolynomial.eval ![(n : ℤ), (d : ℤ)] q) ≤
          |∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)| := by
  let Mpoly : MvPolynomial (Fin 2) ℤ :=
    2 * MvPolynomial.X 1 * (MvPolynomial.X 0) ^ 2 + MvPolynomial.X 0
  let pPoly : MvPolynomial (Fin 2) ℤ := 20 * (Mpoly + 2) ^ 2
  let qPoly : MvPolynomial (Fin 2) ℤ := 2 * (Mpoly + 2) ^ 2
  refine ⟨pPoly, qPoly, fun n δ deg b X a B d hδ hdeg_pos hX_pos ha_pos ha_eq hB1 hb_le hd_le
      hX_B hS ↦ ?_⟩
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    exact hS (by simp)
  have hd_pos : 1 ≤ d := (hdeg_pos ⟨0, hn_pos⟩).trans_le (hd_le ⟨0, hn_pos⟩)
  set M : ℕ := 2 * d * n ^ 2 + n
  have hexpb := polyint_ssr_exp_bounds hn_pos hd_pos
  have hM_ge3 : 3 ≤ M := hexpb.1
  have hp_eval : MvPolynomial.eval ![(n : ℤ), (d : ℤ)] pPoly = ((20 * (M + 2) ^ 2 : ℕ) : ℤ) := by
    simp only [pPoly, Mpoly, map_mul, map_pow, map_add, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, M]
    push_cast; rfl
  have hq_eval : MvPolynomial.eval ![(n : ℤ), (d : ℤ)] qPoly = ((2 * (M + 2) ^ 2 : ℕ) : ℤ) := by
    simp only [qPoly, Mpoly, map_mul, map_pow, map_add, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, M]
    push_cast; rfl
  rw [hp_eval, zpow_natCast] at hX_B
  rw [hq_eval, zpow_natCast]
  set P1 : ℕ := 20 * (M + 2) ^ 2
  set P2 : ℕ := 2 * (M + 2) ^ 2
  set K : ℕ := B + 1
  have hK2 : 2 ≤ K := by omega
  have hX_ge_K_nat : K ^ P1 ≤ X := by
    have h1 : ((K ^ P1 : ℕ) : ℝ) ≤ (X : ℝ) := by
      rw [Nat.cast_pow]
      exact hX_B
    exact Nat.cast_le.mp h1
  have hX_rpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX_pos
  have hX_ge1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  set y : ℝ := 1 / Real.sqrt (X : ℝ)
  have hy_pos : 0 < y := by positivity
  have hy_sq : y ^ 2 = 1 / (X : ℝ) := by
    simp only [y, one_div_pow, Real.sq_sqrt hX_rpos.le]
  have hy_le1 : y ≤ 1 := by
    rw [show y = 1 / Real.sqrt (X : ℝ) from rfl, div_le_one (Real.sqrt_pos.mpr hX_rpos)]
    exact Real.one_le_sqrt.mpr hX_ge1_r
  let qInt : Fin n → ℤ[X] := fun i ↦
    ∑ r : Fin (deg i), Polynomial.C (b i r) * Polynomial.X ^ (2 * (r.val + 1))
  let qR : Fin n → ℝ[X] := fun i ↦
    ∑ r : Fin (deg i), Polynomial.C (b i r : ℝ) * Polynomial.X ^ (2 * (r.val + 1))
  let qpos : Fin n → ℝ[X] := fun i ↦
    ∑ r : Fin (deg i), Polynomial.C |(b i r : ℝ)| * Polynomial.X ^ (2 * (r.val + 1))
  let qC : Fin n → ℂ[X] := fun i ↦ (qR i).map Complex.ofRealHom
  let fC : Fin n → ℂ[X] := fun i ↦ 1 + qC i
  let gC : Fin n → ℂ[X] := fun i ↦ Polynomial.X ^ (d - deg i)
  have hqR_map : ∀ i, qR i = (qInt i).map (Int.castRingHom ℝ) := by
    intro i
    simp only [qR, qInt, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom]
  have hqR_coeff : ∀ i m, (qR i).coeff m =
      ∑ r : Fin (deg i), (b i r : ℝ) * (if m = 2 * (r.val + 1) then 1 else 0) := by
    intro i m
    change Polynomial.lcoeff ℝ m (qR i) = _
    simp only [qR, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hqpos_coeff : ∀ i m, (qpos i).coeff m =
      ∑ r : Fin (deg i), |(b i r : ℝ)| * (if m = 2 * (r.val + 1) then 1 else 0) := by
    intro i m
    change Polynomial.lcoeff ℝ m (qpos i) = _
    simp only [qpos, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
  have hqR_eval : ∀ i z, (qR i).eval z =
      ∑ r : Fin (deg i), (b i r : ℝ) * z ^ (2 * (r.val + 1)) := by
    intro i z
    change Polynomial.evalRingHom z (qR i) = _
    simp only [qR, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
  have hqpos_eval : ∀ i z, (qpos i).eval z =
      ∑ r : Fin (deg i), |(b i r : ℝ)| * z ^ (2 * (r.val + 1)) := by
    intro i z
    change Polynomial.evalRingHom z (qpos i) = _
    simp only [qpos, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
  have hqR0 : ∀ i, (qR i).coeff 0 = 0 := by
    intro i
    rw [hqR_coeff]
    exact Finset.sum_eq_zero fun r _ ↦ by simp
  have hqC0 : ∀ i, (qC i).coeff 0 = 0 := by
    intro i
    simp [qC, Polynomial.coeff_map, hqR0 i]
  have hmaj : ∀ i m, |(qR i).coeff m| ≤ (qpos i).coeff m := by
    intro i m
    rw [hqR_coeff, hqpos_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    split_ifs <;> simp
  have hBd1_le_K : B * d + 1 ≤ K ^ (M + 2) := by
    have hd_le_M : d ≤ M := hexpb.2.1
    calc B * d + 1 ≤ B * (d + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ K * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ K * K ^ (M + 1) :=
          Nat.mul_le_mul_left K (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hK2 _))
      _ = K ^ (M + 2) := (pow_succ' K (M + 1)).symm
  have hqpos_half : ∀ i, (qpos i).eval y ≤ 1 / 2 := by
    intro i
    have h1 : (qpos i).eval y ≤ (B : ℝ) * (d : ℝ) / (X : ℝ) := by
      rw [hqpos_eval]
      have hterm : ∀ r : Fin (deg i),
          |(b i r : ℝ)| * y ^ (2 * (r.val + 1)) ≤ (B : ℝ) * (1 / (X : ℝ)) := by
        intro r
        have hbr : |(b i r : ℝ)| ≤ (B : ℝ) := abs_intCast_le_of_natAbs_le (hb_le i r)
        have hypow : y ^ (2 * (r.val + 1)) ≤ 1 / (X : ℝ) := by
          rw [pow_mul, hy_sq, pow_succ]
          calc (1 / (X : ℝ)) ^ r.val * (1 / (X : ℝ))
              ≤ 1 * (1 / (X : ℝ)) := mul_le_mul_of_nonneg_right
                (pow_le_one₀ (by positivity) (div_le_one_of_le₀ hX_ge1_r hX_rpos.le))
                  (by positivity)
            _ = 1 / (X : ℝ) := one_mul _
        exact mul_le_mul hbr hypow (pow_nonneg hy_pos.le _) (Nat.cast_nonneg B)
      calc ∑ r : Fin (deg i), |(b i r : ℝ)| * y ^ (2 * (r.val + 1))
          ≤ ∑ _r : Fin (deg i), (B : ℝ) * (1 / (X : ℝ)) := Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (deg i : ℝ) * ((B : ℝ) * (1 / (X : ℝ))) := by simp
        _ ≤ (d : ℝ) * ((B : ℝ) * (1 / (X : ℝ))) := by gcongr; exact_mod_cast hd_le i
        _ = (B : ℝ) * (d : ℝ) / (X : ℝ) := by ring
    refine h1.trans ?_
    rw [div_le_div_iff₀ hX_rpos (by norm_num : (0 : ℝ) < 2)]
    have h2Bd : 2 * (B * d) ≤ X := by
      calc 2 * (B * d) ≤ K * (B * d + 1) := Nat.mul_le_mul hK2 (by omega)
        _ ≤ K * K ^ (M + 2) := Nat.mul_le_mul_left K hBd1_le_K
        _ = K ^ (M + 3) := (pow_succ' K (M + 2)).symm
        _ ≤ K ^ P1 := Nat.pow_le_pow_right (by omega) hexpb.2.2.2.1
        _ ≤ X := hX_ge_K_nat
    have h2r : (2 * (B * d) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2Bd
    linarith
  have hqR_abs_half : ∀ i, |(qR i).eval y| ≤ 1 / 2 := by
    intro i
    refine (?_ : |(qR i).eval y| ≤ (qpos i).eval y).trans (hqpos_half i)
    rw [hqR_eval, hqpos_eval]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_of_nonneg hy_pos.le]
  let sC : Fin n → ℂ⟦X⟧ := fun i ↦
    (PowerSeries.binomialSeries ℂ ((1 / 2 : ℝ) : ℂ)).subst (qC i : ℂ⟦X⟧)
  have hsC_sq : ∀ i, (sC i) ^ 2 = (fC i : ℂ⟦X⟧) := by
    intro i
    have hsub : PowerSeries.HasSubst (qC i : ℂ⟦X⟧) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hqC0 i])
    rw [sq, ← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add]
    have h1 : (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) = ((1 : ℕ) : ℂ) := by norm_num
    rw [h1, PowerSeries.binomialSeries_nat, pow_one, PowerSeries.subst_add hsub,
      ← PowerSeries.coe_substAlgHom hsub, map_one, PowerSeries.substAlgHom_X hsub]
    simp [fC]
  let P_ser : ℂ⟦X⟧ := ∑ i : Fin n, PowerSeries.C (δ i : ℂ) * (gC i : ℂ⟦X⟧) * sC i
  let cTerm : Fin n → ℕ → ℝ := fun i j ↦
    if d - deg i ≤ j then
      ∑ k ∈ Finset.range (j - (d - deg i) + 1),
        Ring.choose (1 / 2 : ℝ) k * ((qR i) ^ k).coeff (j - (d - deg i))
    else 0
  let cTotal : ℕ → ℝ := fun j ↦ ∑ i : Fin n, (δ i : ℝ) * cTerm i j
  have hcoeff_P : ∀ j : ℕ, PowerSeries.coeff j P_ser = (cTotal j : ℂ) := by
    intro j
    simp only [P_ser, cTotal, map_sum, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_intCast,
      mul_assoc, PowerSeries.coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [gC, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul']
    dsimp only [cTerm]
    split_ifs with hle
    · rw [coeff_subst_poly_of_coeff_zero _ (qC i) (hqC0 i)]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
      have hchoose : Ring.choose (1 / 2 : ℂ) k = ((Ring.choose (1 / 2 : ℝ) k : ℝ) : ℂ) := by
        simpa using (Ring.map_choose Complex.ofRealHom (1 / 2 : ℝ) k).symm
      have hqpow : ((qC i) ^ k).coeff (j - (d - deg i)) =
          (((qR i) ^ k).coeff (j - (d - deg i)) : ℂ) := by
        simp only [qC, ← Polynomial.map_pow, Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
      rw [hchoose, hqpow]
    · simp
  have hsqrt_eq : ∀ i : Fin n,
      y ^ d * Real.sqrt (a i : ℝ) = y ^ (d - deg i) * Real.sqrt (1 + (qR i).eval y) := by
    intro i
    have hsplit : y ^ d = y ^ (d - deg i) * y ^ deg i := by
      rw [← pow_add, Nat.sub_add_cancel (hd_le i)]
    rw [hsplit, mul_assoc]
    congr 1
    have h1q : 1 + (qR i).eval y = (a i : ℝ) / (X : ℝ) ^ deg i := by
      have hXpow_ne : (X : ℝ) ^ deg i ≠ 0 := pow_ne_zero _ hX_rpos.ne'
      have hai : (a i : ℝ) = (X : ℝ) ^ deg i +
          ∑ r : Fin (deg i), (b i r : ℝ) * (X : ℝ) ^ (deg i - 1 - r.val) := by
        exact_mod_cast ha_eq i
      rw [hai, add_div, div_self hXpow_ne, Finset.sum_div, hqR_eval]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hexp : (r.val + 1) + (deg i - 1 - r.val) = deg i := by omega
      rw [pow_mul, hy_sq, one_div_pow, mul_div_assoc]
      congr 1
      rw [eq_div_iff hXpow_ne, one_div, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hX_rpos.ne'),
        ← pow_add, hexp]
    have hsqrt_Xpow : Real.sqrt ((X : ℝ) ^ deg i) = (Real.sqrt (X : ℝ)) ^ deg i := by
      induction deg i with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hX_rpos.le k), ih, pow_succ]
    rw [h1q, Real.sqrt_div (Nat.cast_nonneg (a i)), hsqrt_Xpow]
    simp only [y, one_div_pow]
    ring
  have hhasSum_i : ∀ i : Fin n,
      HasSum (fun j ↦ cTerm i j * y ^ j) (y ^ d * Real.sqrt (a i : ℝ)) := by
    intro i
    have hbase := hasSum_subst_eval_of_majorant (hqR0 i) (hmaj i)
      abs_choose_half_le_one hy_pos.le (hqpos_half i)
      (hasSum_choose_half_mul_pow_eq_sqrt (hqR_abs_half i))
    have hmul := hbase.mul_left (y ^ (d - deg i))
    rw [← hsqrt_eq i] at hmul
    have hzero : ∑ j ∈ Finset.range (d - deg i), cTerm i j * y ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hlt : j < d - deg i := Finset.mem_range.mp hj
        simp only [cTerm, Nat.not_le.mpr hlt, ↓reduceIte, zero_mul]
    have hmul' : HasSum (fun m ↦ cTerm i (m + (d - deg i)) * y ^ (m + (d - deg i)))
        (y ^ d * Real.sqrt (a i : ℝ) - ∑ j ∈ Finset.range (d - deg i), cTerm i j * y ^ j) := by
      rw [hzero, sub_zero]
      refine hmul.congr_fun fun m ↦ ?_
      have hge : d - deg i ≤ m + (d - deg i) := Nat.le_add_left _ _
      simp only [cTerm, hge, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_add]
      ring
    exact (hasSum_nat_add_iff' (d - deg i) (f := fun j ↦ cTerm i j * y ^ j)).mp hmul'
  have hhasSum_P : HasSum (fun j ↦ cTotal j * y ^ j)
      (y ^ d * ∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)) := by
    have hsum_all := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
      (hhasSum_i i).mul_left (δ i : ℝ)
    have hrhs : ∑ i : Fin n, (δ i : ℝ) * (y ^ d * Real.sqrt (a i : ℝ)) =
        y ^ d * ∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrhs] at hsum_all
    refine hsum_all.congr_fun fun j ↦ ?_
    simp only [cTotal, Finset.sum_mul, mul_assoc]
  have hP_ne : P_ser ≠ 0 := by
    intro h0
    have hcz : ∀ j, cTotal j = 0 := fun j ↦ by
      have hc := hcoeff_P j
      rw [h0, map_zero] at hc
      exact Complex.ofReal_eq_zero.mp hc.symm
    have hval0 : y ^ d * ∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ) = 0 :=
      hhasSum_P.unique (by simp [hcz])
    exact (mul_eq_zero.mp hval0).elim (pow_ne_zero d hy_pos.ne') hS
  have hfC_deg : ∀ i, (fC i).natDegree ≤ 2 * d := by
    intro i
    refine (Polynomial.natDegree_add_le 1 (qC i)).trans ?_
    simp only [Polynomial.natDegree_one, max_le_iff]
    refine ⟨by omega, Polynomial.natDegree_map_le.trans ?_⟩
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_X_pow]; have := hd_le i; omega)
  have hgC_deg : ∀ i, (gC i).natDegree ≤ 2 * d := by
    intro i
    simp only [gC, Polynomial.natDegree_X_pow]
    omega
  have hfC0 : ∀ i, (fC i).eval 0 ≠ 0 := by
    intro i
    simp [fC, ← Polynomial.coeff_zero_eq_eval_zero, hqC0 i]
  have hP_ser_smul : P_ser = ∑ i : Fin n, (δ i : ℂ) • ((gC i : ℂ⟦X⟧) * sC i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, mul_assoc]
    rfl
  have hord_le : P_ser.order ≤ (M : ℕ∞) := by
    rw [hP_ser_smul] at hP_ne ⊢
    have h := order_sum_sqrt_poly (n := n) (d := 2 * d)
      (fun i ↦ (δ i : ℂ)) fC gC sC hfC_deg hgC_deg hfC0 hsC_sq hP_ne
    simpa [M] using h
  set ℓ : ℕ := P_ser.order.toNat
  have hℓ_le : ℓ ≤ M := by
    have hcast : (ℓ : ℕ∞) ≤ (M : ℕ∞) := by
      rw [PowerSeries.coe_toNat_order hP_ne]
      exact hord_le
    exact_mod_cast hcast
  have hcℓ_ne : cTotal ℓ ≠ 0 := fun h0 ↦
    PowerSeries.coeff_order hP_ne (by rw [hcoeff_P ℓ, h0, Complex.ofReal_zero])
  have hlead_int : ∃ Z : ℤ, ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) * cTotal ℓ = (Z : ℝ) := by
    have hchoose_int : ∀ k ≤ ℓ, ∃ z : ℤ,
        ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) * Ring.choose (1 / 2 : ℝ) k = (z : ℝ) := by
      intro k hk
      obtain ⟨z₀, hz₀⟩ := exists_int_two_pow_mul_factorial_mul_choose_half k
      have hdvd : (2 ^ k * k.factorial) ∣ (2 ^ ℓ * ℓ.factorial) :=
        Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hk) (Nat.factorial_dvd_factorial hk)
      refine ⟨((2 ^ ℓ * ℓ.factorial / (2 ^ k * k.factorial) : ℕ) : ℤ) * z₀, ?_⟩
      have hfac : ((2 ^ ℓ * ℓ.factorial / (2 ^ k * k.factorial) : ℕ) : ℝ) *
          ((2 ^ k * k.factorial : ℕ) : ℝ) = ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [← hfac, mul_assoc, hz₀, Int.cast_mul, Int.cast_natCast]
    have hterm_int : ∀ i : Fin n, ∃ Z_i : ℤ,
        ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) * ((δ i : ℝ) * cTerm i ℓ) = (Z_i : ℝ) := by
      intro i
      dsimp only [cTerm]
      split_ifs with hle
      · have hinner : ∀ k ∈ Finset.range (ℓ - (d - deg i) + 1),
            ∃ z : ℤ, ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) *
              (Ring.choose (1 / 2 : ℝ) k * ((qR i) ^ k).coeff (ℓ - (d - deg i))) = (z : ℝ) := by
          intro k hk
          have hk_le : k ≤ ℓ := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            omega
          obtain ⟨z, hz⟩ := hchoose_int k hk_le
          refine ⟨z * ((qInt i) ^ k).coeff (ℓ - (d - deg i)), ?_⟩
          have hq_cast : ((qR i) ^ k).coeff (ℓ - (d - deg i)) =
              ((((qInt i) ^ k).coeff (ℓ - (d - deg i)) : ℤ) : ℝ) := by
            rw [hqR_map i, ← Polynomial.map_pow, Polynomial.coeff_map, Int.coe_castRingHom]
          rw [hq_cast, ← mul_assoc, hz, Int.cast_mul]
        choose zf hzf using hinner
        refine ⟨δ i * ∑ k ∈ (Finset.range (ℓ - (d - deg i) + 1)).attach, zf k.1 k.2, ?_⟩
        rw [mul_left_comm, Finset.mul_sum, ← Finset.sum_attach (Finset.range (ℓ - (d - deg i) + 1)),
          Int.cast_mul, Int.cast_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ hzf k.1 k.2
      · exact ⟨0, by simp⟩
    choose Zf hZf using hterm_int
    refine ⟨∑ i : Fin n, Zf i, ?_⟩
    simp only [cTotal, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hZf i
  have hSℓ_lb : y ^ ℓ / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) ≤ |cTotal ℓ * y ^ ℓ| := by
    obtain ⟨Z, hZ⟩ := hlead_int
    have hD_pos : (0 : ℝ) < ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (Nat.factorial_pos ℓ))
    have hZ_ne : Z ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hZ
      exact (mul_eq_zero.mp hZ).elim hD_pos.ne' hcℓ_ne
    have hZ1 : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hZ_ne
    have hclb : 1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) ≤ |cTotal ℓ| := by
      rw [div_le_iff₀ hD_pos, mul_comm]
      calc (1 : ℝ) ≤ |(Z : ℝ)| := hZ1
        _ = |((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) * cTotal ℓ| := by rw [← hZ]
        _ = ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) * |cTotal ℓ| := by rw [abs_mul, abs_of_pos hD_pos]
    rw [abs_mul, abs_of_pos (pow_pos hy_pos ℓ)]
    calc y ^ ℓ / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) =
          (1 / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)) * y ^ ℓ := by ring
      _ ≤ |cTotal ℓ| * y ^ ℓ := mul_le_mul_of_nonneg_right hclb (pow_nonneg hy_pos.le ℓ)
  have hBd1_ge2 : (2 : ℝ) ≤ (B : ℝ) * (d : ℝ) + 1 := by
    have h1 : 1 ≤ B * d := Nat.mul_pos (by omega) (by omega)
    have : 2 ≤ B * d + 1 := by omega
    exact_mod_cast this
  have hcoeff_ub : ∀ j : ℕ, |cTotal j| ≤ (n : ℝ) * ((B : ℝ) * (d : ℝ) + 1) ^ (j + 1) := by
    intro j
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin n, |(δ i : ℝ) * cTerm i j| ≤ ((B : ℝ) * (d : ℝ) + 1) ^ (j + 1) := by
      intro i
      rw [abs_mul]
      have hδ1 : |(δ i : ℝ)| = 1 := by rcases hδ i with h | h <;> simp [h]
      rw [hδ1, one_mul]
      dsimp only [cTerm]
      split_ifs with hle
      · have hqpos1 : (qpos i).eval 1 ≤ (B : ℝ) * (d : ℝ) + 1 := by
          rw [hqpos_eval]
          simp only [one_pow, mul_one]
          calc ∑ r : Fin (deg i), |(b i r : ℝ)|
              ≤ ∑ _r : Fin (deg i), (B : ℝ) := Finset.sum_le_sum fun r _ ↦
                abs_intCast_le_of_natAbs_le (hb_le i r)
            _ = (deg i : ℝ) * (B : ℝ) := by simp
            _ ≤ (d : ℝ) * (B : ℝ) := by gcongr; exact_mod_cast hd_le i
            _ ≤ (B : ℝ) * (d : ℝ) + 1 := by linarith
        have hnn : ∀ m, 0 ≤ (qpos i).coeff m := fun m ↦ (abs_nonneg _).trans (hmaj i m)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
          ((sum_range_pow_le_pow_succ hBd1_ge2 (j - (d - deg i))).trans
            (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [abs_mul]
        have hqpow : |((qR i) ^ k).coeff (j - (d - deg i))| ≤ ((B : ℝ) * (d : ℝ) + 1) ^ k := by
          calc |((qR i) ^ k).coeff (j - (d - deg i))|
              ≤ ((qpos i) ^ k).coeff (j - (d - deg i)) :=
                abs_coeff_pow_le_majorant (qR i) (qpos i) (hmaj i) k _
            _ ≤ ((qpos i) ^ k).eval 1 :=
                coeff_le_eval_one_of_nonneg _ (coeff_nonneg_pow_of_nonneg _ hnn k) _
            _ = ((qpos i).eval 1) ^ k := by rw [Polynomial.eval_pow]
            _ ≤ ((B : ℝ) * (d : ℝ) + 1) ^ k := by
                gcongr
                rw [hqpos_eval]
                exact Finset.sum_nonneg fun _ _ ↦ by positivity
        exact (mul_le_mul (abs_choose_half_le_one k) hqpow (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      · rw [abs_zero]; positivity
    calc ∑ i : Fin n, |(δ i : ℝ) * cTerm i j|
        ≤ ∑ _i : Fin n, ((B : ℝ) * (d : ℝ) + 1) ^ (j + 1) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * ((B : ℝ) * (d : ℝ) + 1) ^ (j + 1) := by simp
  have htail : ∀ t : ℕ, 1 ≤ t →
      |cTotal (ℓ + t) * y ^ (ℓ + t)| ≤ |cTotal ℓ * y ^ ℓ| / 2 ^ (t + 1) := by
    intro t ht
    have hbase_nat :
        (2 ^ (t + 1) * n * (B * d + 1) ^ (ℓ + t + 1) * (2 ^ ℓ * ℓ.factorial)) ^ 2 ≤ X ^ t := by
      have hn_le_M : n ≤ M := hexpb.2.2.1
      have hfac_le : ℓ.factorial ≤ K ^ (M ^ 2) :=
        (Nat.factorial_le hℓ_le).trans (nat_factorial_le_pow_sq hK2)
      have hinner : 2 ^ (t + 1) * n * (B * d + 1) ^ (ℓ + t + 1) * (2 ^ ℓ * ℓ.factorial) ≤
          K ^ ((t + 1) + M + (M + 2) * (M + t + 1) + M + M ^ 2) := by
        have h1 : 2 ^ (t + 1) ≤ K ^ (t + 1) := Nat.pow_le_pow_left hK2 (t + 1)
        have h2 : n ≤ K ^ M :=
          hn_le_M.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hK2 _))
        have h3 : (B * d + 1) ^ (ℓ + t + 1) ≤ K ^ ((M + 2) * (M + t + 1)) := by
          calc (B * d + 1) ^ (ℓ + t + 1) ≤ (B * d + 1) ^ (M + t + 1) :=
                Nat.pow_le_pow_right (by positivity) (by omega)
            _ ≤ (K ^ (M + 2)) ^ (M + t + 1) := Nat.pow_le_pow_left hBd1_le_K _
            _ = K ^ ((M + 2) * (M + t + 1)) := (pow_mul K _ _).symm
        have h4 : 2 ^ ℓ ≤ K ^ M :=
          (Nat.pow_le_pow_right (by norm_num) hℓ_le).trans (Nat.pow_le_pow_left hK2 M)
        calc 2 ^ (t + 1) * n * (B * d + 1) ^ (ℓ + t + 1) * (2 ^ ℓ * ℓ.factorial)
            ≤ K ^ (t + 1) * K ^ M * K ^ ((M + 2) * (M + t + 1)) * (K ^ M * K ^ (M ^ 2)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) (Nat.mul_le_mul h4 hfac_le)
          _ = K ^ ((t + 1) + M + (M + 2) * (M + t + 1) + M + M ^ 2) := by
              simp only [← pow_add, Nat.add_assoc]
      have hexp_le : 2 * ((t + 1) + M + (M + 2) * (M + t + 1) + M + M ^ 2) ≤ P1 * t :=
        polyint_ssr_tail_exp_le M t ht
      calc (2 ^ (t + 1) * n * (B * d + 1) ^ (ℓ + t + 1) * (2 ^ ℓ * ℓ.factorial)) ^ 2
          ≤ (K ^ ((t + 1) + M + (M + 2) * (M + t + 1) + M + M ^ 2)) ^ 2 :=
            Nat.pow_le_pow_left hinner 2
        _ = K ^ (2 * ((t + 1) + M + (M + 2) * (M + t + 1) + M + M ^ 2)) := by
            rw [← pow_mul, mul_comm]
        _ ≤ K ^ (P1 * t) := Nat.pow_le_pow_right (by omega) hexp_le
        _ = (K ^ P1) ^ t := pow_mul K P1 t
        _ ≤ X ^ t := Nat.pow_le_pow_left hX_ge_K_nat t
    have hmul_le :
        (2 : ℝ) ^ (t + 1) * (n : ℝ) * ((B : ℝ) * (d : ℝ) + 1) ^ (ℓ + t + 1) *
          ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) ≤ (Real.sqrt (X : ℝ)) ^ t := by
      have hsq :
          ((2 : ℝ) ^ (t + 1) * (n : ℝ) * ((B : ℝ) * (d : ℝ) + 1) ^ (ℓ + t + 1) *
            ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)) ^ 2 ≤ ((Real.sqrt (X : ℝ)) ^ t) ^ 2 := by
        rw [← pow_mul, mul_comm t 2, pow_mul, Real.sq_sqrt hX_rpos.le]
        exact_mod_cast hbase_nat
      exact le_of_sq_le_sq hsq (by positivity)
    calc |cTotal (ℓ + t) * y ^ (ℓ + t)|
        = |cTotal (ℓ + t)| * y ^ (ℓ + t) := by rw [abs_mul, abs_of_pos (pow_pos hy_pos _)]
      _ ≤ ((n : ℝ) * ((B : ℝ) * (d : ℝ) + 1) ^ (ℓ + t + 1)) * (y ^ ℓ * y ^ t) := by
            rw [pow_add]; gcongr; exact hcoeff_ub (ℓ + t)
      _ ≤ (y ^ ℓ / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)) / 2 ^ (t + 1) := by
            have hD_pos : (0 : ℝ) < ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (Nat.factorial_pos ℓ))
            have hsqt_pos : (0 : ℝ) < (Real.sqrt (X : ℝ)) ^ t :=
              pow_pos (Real.sqrt_pos.mpr hX_rpos) t
            rw [show y ^ t = 1 / (Real.sqrt (X : ℝ)) ^ t by simp [y]]
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (t + 1)), le_div_iff₀ hD_pos]
            calc (n : ℝ) * ((B : ℝ) * (d : ℝ) + 1) ^ (ℓ + t + 1) *
                  (y ^ ℓ * (1 / (Real.sqrt (X : ℝ)) ^ t)) * 2 ^ (t + 1) *
                  ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)
                = ((2 : ℝ) ^ (t + 1) * (n : ℝ) * ((B : ℝ) * (d : ℝ) + 1) ^ (ℓ + t + 1) *
                    ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)) / (Real.sqrt (X : ℝ)) ^ t * y ^ ℓ := by ring
              _ ≤ (Real.sqrt (X : ℝ)) ^ t / (Real.sqrt (X : ℝ)) ^ t * y ^ ℓ := by gcongr
              _ = y ^ ℓ := by rw [div_self hsqt_pos.ne', one_mul]
      _ ≤ |cTotal ℓ * y ^ ℓ| / 2 ^ (t + 1) := by gcongr
  have hzero_lt : ∀ j < ℓ, cTotal j * y ^ j = 0 := by
    intro j hj
    have hc0 : PowerSeries.coeff j P_ser = 0 := PowerSeries.coeff_of_lt_order_toNat j hj
    rw [hcoeff_P j] at hc0
    rw [Complex.ofReal_eq_zero.mp hc0, zero_mul]
  have hyS_ge : |cTotal ℓ * y ^ ℓ| / 2 ≤
      |y ^ d * ∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)| :=
    abs_ge_half_lead_of_geom_tail hhasSum_P hzero_lt htail
  have hS_ge_hyS : |y ^ d * ∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)| ≤
      |∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)| := by
    rw [abs_mul, abs_of_pos (pow_pos hy_pos d)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hy_pos.le hy_le1)
  have hsqrt_le_X : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    rw [Real.sqrt_le_left hX_rpos.le]
    exact le_self_pow₀ hX_ge1_r two_ne_zero
  have hy_ge_invX : 1 / (X : ℝ) ≤ y :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hX_rpos) hsqrt_le_X
  have hdenom_le : 2 * (2 ^ ℓ * ℓ.factorial) * X ^ ℓ ≤ X ^ P2 := by
    have h2D : 2 * (2 ^ ℓ * ℓ.factorial) ≤ X := by
      calc 2 * (2 ^ ℓ * ℓ.factorial)
          ≤ K * (K ^ M * K ^ (M ^ 2)) := Nat.mul_le_mul hK2
              (Nat.mul_le_mul
                ((Nat.pow_le_pow_right (by norm_num) hℓ_le).trans (Nat.pow_le_pow_left hK2 M))
                ((Nat.factorial_le hℓ_le).trans (nat_factorial_le_pow_sq hK2)))
        _ = K ^ (M ^ 2 + M + 1) := by simp only [← pow_add, ← pow_succ']; congr 1; omega
        _ ≤ K ^ P1 := Nat.pow_le_pow_right (by omega) hexpb.2.2.2.2.1
        _ ≤ X := hX_ge_K_nat
    calc 2 * (2 ^ ℓ * ℓ.factorial) * X ^ ℓ ≤ X * X ^ M :=
          Nat.mul_le_mul h2D (Nat.pow_le_pow_right hX_pos hℓ_le)
      _ = X ^ (M + 1) := (pow_succ' X M).symm
      _ ≤ X ^ P2 := Nat.pow_le_pow_right hX_pos hexpb.2.2.2.2.2
  calc 1 / (X : ℝ) ^ P2
      ≤ 1 / ((2 : ℝ) * ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) * (X : ℝ) ^ ℓ) := by
        gcongr; exact_mod_cast hdenom_le
    _ = ((1 / (X : ℝ)) ^ ℓ / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)) / 2 := by
        rw [one_div_pow]; ring
    _ ≤ (y ^ ℓ / ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)) / 2 := by
        gcongr
    _ ≤ |cTotal ℓ * y ^ ℓ| / 2 := by gcongr
    _ ≤ |y ^ d * ∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)| := hyS_ge
    _ ≤ |∑ i : Fin n, (δ i : ℝ) * Real.sqrt (a i : ℝ)| := hS_ge_hyS

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness for `order_sum_log_poly` (`prop:log`):
$S(x) = \log(1 + x) - \log(1 + x + x^2) \neq 0$ has $n = 2$, $d = 2$, $f_i(0) = 1 > 0$,
and $\mathrm{ord}(S) \le 4$. -/
theorem witness_order_sum_log_poly :
    ∃ (c : Fin 2 → ℝ) (f : Fin 2 → ℝ[X]),
      (∀ i, (f i).natDegree ≤ 2) ∧ (∀ i, 0 < (f i).eval 0) ∧
      (∑ i, PowerSeries.C (c i) * logPoly (f i)) ≠ 0 ∧
      (∑ i, PowerSeries.C (c i) * logPoly (f i)).order ≤ ((2 * 2 : ℕ) : ℕ∞) := by
  let c : Fin 2 → ℝ := ![1, -1]
  let f : Fin 2 → ℝ[X] := ![1 + Polynomial.X, 1 + Polynomial.X + Polynomial.X ^ 2]
  have hdeg : ∀ i, (f i).natDegree ≤ 2 := by
    intro i; fin_cases i
    · dsimp [f]; compute_degree!
    · dsimp [f]; compute_degree!
  have hf0 : ∀ i, 0 < (f i).eval 0 := by
    intro i; fin_cases i <;> simp [f]
  have hS : ∑ i, PowerSeries.C (c i) * logPoly (f i) ≠ 0 := by
    intro h0
    have h2 := congrArg (PowerSeries.coeff 2) h0
    have hlog1 : logPoly (f 0) = (PowerSeries.log ℝ).subst (PowerSeries.X : ℝ⟦X⟧) := by
      rw [logPoly_eq_subst_of_eval_zero_eq_one (by simp [f])]
      simp [f]
    have hlog2 : logPoly (f 1) =
        (PowerSeries.log ℝ).subst ((Polynomial.X + Polynomial.X ^ 2 : ℝ[X]) : ℝ⟦X⟧) := by
      rw [logPoly_eq_subst_of_eval_zero_eq_one (by simp [f])]
      simp [f, add_assoc]
    have hc1 : PowerSeries.coeff 2 (logPoly (f 0)) = -1 / 2 := by
      rw [hlog1, PowerSeries.X_subst, PowerSeries.coeff_log]
      norm_num
    have hc2 : PowerSeries.coeff 2 (logPoly (f 1)) = 1 / 2 := by
      rw [hlog2, coeff_subst_poly_of_coeff_zero _ _ (by simp)]
      have hsq : ((Polynomial.X + Polynomial.X ^ 2 : ℝ[X]) ^ 2).coeff 2 = 1 := by
        have hpoly : (Polynomial.X + Polynomial.X ^ 2 : ℝ[X]) ^ 2 =
            Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by ring
        rw [hpoly]
        simp [Polynomial.coeff_X_pow]
      have hlin : ((Polynomial.X + Polynomial.X ^ 2 : ℝ[X]) ^ 1).coeff 2 = 1 := by
        simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hsq, hlin,
        PowerSeries.coeff_log, PowerSeries.coeff_log, PowerSeries.coeff_log]
      norm_num
    simp only [Fin.sum_univ_two, map_add, PowerSeries.coeff_C_mul, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, hc1, hc2, map_zero] at h2
    norm_num at h2
  exact ⟨c, f, hdeg, hf0, hS, order_sum_log_poly c f hdeg hf0 hS⟩

end Papers.arxiv_2304_13605
