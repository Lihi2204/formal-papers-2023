module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2303_10290.Defs
public import Papers.arxiv_2303_10290.PochhammerBounds
public import Papers.arxiv_2303_10290.SphereMoments

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tail Bounds and Inverse Asymptotics for the Bingham Normalizing Constant

Explicit non-asymptotic and asymptotic tail bounds for the zonal polynomial remainder $R_m(\Sigma)$,
positivity of $\Psi_d(\Sigma)$ in high dimension, and explicit non-asymptotic and asymptotic
expansions for $[\Psi_d(\Sigma)]^{-1}$ under standard Lean axioms.

## Main declarations

- `binghamTailRemainder_abs_le` and `binghamTailRemainder_isBigO`: explicit upper bound and
  $O(d^{-m(1-r)/2})$ rate for $R_m(\Sigma)$.
- `binghamNormalizingConst_pos_of_large_dim`: positivity of $\Psi_d(\Sigma)$ for
  $d > (6 \gamma_2^2)^{1/(1-r)}$.
- `binghamNormalizingConst_inv_sub_bound` and `binghamNormalizingConst_inv_isBigO`: explicit
  remainder bound and $O(d^{-(1-r)})$ asymptotic expansion for $[\Psi_d(\Sigma)]^{-1}$.

## Source correspondence

- `main.tex` (`arXiv:2303.10290`), Section 2 and Appendix A.1:
  Proposition `prop_Ck_series_tail_bound` and Corollary
  `cor_inverse_normaliz_const`.

## Formalization notes

None in this module; see `Papers/arxiv_2303_10290/README.md` (`## Formalization Notes`) for
discrepancies in later displays.
-/

public section

open Filter Asymptotics MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_10290

/-! ### Remainder Tail Bounds and Asymptotics -/

private lemma rpow_sub_one_pos {r : ℝ} (hr1 : r < 1) : 0 < 1 - r := by linarith
private lemma gamma1_pos : 0 < gamma1 := by rw [gamma1_def]; positivity
private lemma gamma2_pos {γ0 : ℝ} (hγ0 : 0 < γ0) : 0 < gamma2 γ0 := by
  rw [gamma2_def]; exact mul_pos hγ0 gamma1_pos

private lemma large_dim_geo_ratio_le_half {γ0 r d : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    (hd : (2 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) ≤ d) :
    gamma2 γ0 ^ 2 * d ^ (-(1 - r)) ≤ 1 / 2 := by
  have h1r : 0 < 1 - r := rpow_sub_one_pos hr1; have hg2_pos := gamma2_pos hγ0
  have hbase_pos : 0 < 2 * gamma2 γ0 ^ 2 := by positivity
  have hd_pos : 0 < d := lt_of_lt_of_le (Real.rpow_pos_of_pos hbase_pos _) hd
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hd h1r.le
  rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel h1r.ne', Real.rpow_one] at hpow
  rw [Real.rpow_neg hd_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hd_pos _)]; linarith

private lemma factorial_tail_ratio_le {m k : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (((k + m - 1).factorial : ℝ)) / (((k + m).factorial : ℝ)) ≤
      Real.sqrt (2 / ((m + 1).factorial : ℝ)) * (1 / Real.sqrt (k.factorial : ℝ)) := by
  set n : ℕ := k + m; have hn1 : 1 ≤ n := by omega
  have hprod_pos : 0 < ((n * n.factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.factorial_pos n))
  have hlhs_eq : Real.sqrt ((n - 1).factorial : ℝ) / (n.factorial : ℝ) =
      1 / Real.sqrt ((n * n.factorial : ℕ) : ℝ) := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_div_mul_eq_div,
      eq_div_iff (Real.sqrt_ne_zero'.mpr hprod_pos),
      show ((n * n.factorial : ℕ) : ℝ) = (n.factorial : ℝ) ^ 2 / ((n - 1).factorial : ℝ) by
        have h1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
        push_cast; rw [h1]; field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))],
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    field_simp [(Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))))]
  rw [hlhs_eq]
  have hdvd : (m + 1) * m.factorial * k.factorial ≤ 2 * (n * n.factorial) := by
    have hmk_le : m.factorial * k.factorial ≤ n.factorial := by
      simpa [n, Nat.add_comm] using Nat.le_of_dvd
        (Nat.factorial_pos (m + k)) (Nat.factorial_mul_factorial_dvd_factorial_add m k)
    calc (m + 1) * m.factorial * k.factorial = (m + 1) * (m.factorial * k.factorial) := by ring
      _ ≤ (2 * n) * n.factorial := Nat.mul_le_mul (by omega) hmk_le
      _ = 2 * (n * n.factorial) := by ring
  have hcast_ineq : (((m + 1).factorial : ℝ) * (k.factorial : ℝ)) ≤
      2 * ((n * n.factorial : ℕ) : ℝ) := by rw [Nat.factorial_succ]; exact_mod_cast hdvd
  have hfrac_le : 1 / ((n * n.factorial : ℕ) : ℝ) ≤
      (2 / ((m + 1).factorial : ℝ)) * (1 / (k.factorial : ℝ)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hprod_pos (by positivity)]; linarith
  have hsqrt := Real.sqrt_le_sqrt hfrac_le
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
    Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt

/-- Explicit upper bound on the remainder $R_m(S)$ (Proposition `prop_Ck_series_tail_bound`):
for $d \ge 2$, $m \ge 1$, $\|S\|_F \le \gamma_0 d^{r/2}$ with $\gamma_0 > 0$ and $r < 1$
(strictly generalizing the paper's $0 \le r < 1$), and $d \ge (2 \gamma_2^2)^{1/(1-r)}$,
$|R_m(S)| \le \frac{\gamma_3 \gamma_2^m}{[(m+1)!]^{1/2}} d^{-m(1-r)/2}$. -/
theorem binghamTailRemainder_abs_le {d m : ℕ} (hd2 : 2 ≤ d) (hm : 1 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (hnorm : ‖S‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    (hd : (2 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) ≤ (d : ℝ)) :
    |binghamTailRemainder d m S| ≤
      (gamma3 * gamma2 γ0 ^ m / Real.sqrt ((m + 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hg1_pos := gamma1_pos; have hg2_pos := gamma2_pos hγ0
  set q : ℝ := gamma2 γ0 ^ 2 * (d : ℝ) ^ (-(1 - r)); have hq_nonneg : 0 ≤ q := by positivity
  have hq_le : q ≤ 1 / 2 := large_dim_geo_ratio_le_half hγ0 hr1 hd
  set B : ℝ := gamma2 γ0 ^ m * (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2)
  set C₀ : ℝ := gamma1⁻¹ * Real.sqrt (2 / ((m + 1).factorial : ℝ)) * B
  let term : ℕ → ℝ := fun k ↦
    (risingFactorial (1 / 2) (k + m) / risingFactorial ((d : ℝ) / 2) (k + m)) *
      (zonalPolyOnePart (k + m) S / ((k + m).factorial : ℝ))
  let dom : ℕ → ℝ := fun k ↦ C₀ * ((1 / Real.sqrt (k.factorial : ℝ)) * (Real.sqrt q) ^ k)
  have hterm_le : ∀ k : ℕ, |term k| ≤ dom k := by
    intro k; set n : ℕ := k + m; have hn1 : 1 ≤ n := by omega
    have hrf_half : 0 < risingFactorial (1 / 2) n := risingFactorial_pos (by norm_num) n
    have hrf_d : 0 < risingFactorial ((d : ℝ) / 2) n := risingFactorial_pos (by positivity) n
    have h1 : |term k| ≤ (risingFactorial (Real.sqrt (d : ℝ) / 2) n /
          risingFactorial ((d : ℝ) / 2) n) * (‖S‖ ^ n / (n.factorial : ℝ)) := by
      have h_abs : |term k| = (risingFactorial (1 / 2) n / risingFactorial ((d : ℝ) / 2) n) *
          (|zonalPolyOnePart n S| / (n.factorial : ℝ)) := by
        dsimp only [term]; rw [abs_mul, abs_div, abs_div, abs_of_pos hrf_half, abs_of_pos hrf_d,
          abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ _)]
      have h_zonal := div_le_div_of_nonneg_right (abs_zonalPolyOnePart_le (by omega : 1 ≤ d) n hS)
        (Nat.cast_nonneg n.factorial)
      rw [h_abs]; refine (mul_le_mul_of_nonneg_left h_zonal
        (div_nonneg hrf_half.le hrf_d.le)).trans_eq ?_; field_simp [hrf_half.ne', hrf_d.ne']
    have h4 := risingFactorial_half_sqrt_div_le hn1 hd1
    have h5 : ‖S‖ ^ n ≤ γ0 ^ n * (d : ℝ) ^ ((n : ℝ) * r / 2) :=
      (pow_le_pow_left₀ (norm_nonneg S) hnorm n).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (r / 2)) n, ← Real.rpow_mul hd_pos.le]
        ring_nf)
    have hg_pow : gamma1 ^ (n - 1) * γ0 ^ n = gamma1⁻¹ * (gamma2 γ0) ^ n := by
      rw [gamma2_def, mul_pow, show n = (n - 1) + 1 by omega, pow_succ, pow_succ]
      simp only [Nat.add_sub_cancel]; field_simp [hg1_pos.ne']
    have hsqrt_q : Real.sqrt q = gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2) := by
      dsimp [q]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg2_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hd_pos.le]; ring_nf
    have hq_pow :
        B * (Real.sqrt q) ^ k = (gamma2 γ0) ^ n * (d : ℝ) ^ (-(n : ℝ) * (1 - r) / 2) := by
      dsimp [B]; rw [hsqrt_q, mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 - r) / 2)) k,
        ← Real.rpow_mul hd_pos.le, mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hd_pos]
      congr 2 <;> [ring; (simp [n]; ring)]
    have hd_combine : (d : ℝ) ^ (-(n : ℝ) / 2) * (d : ℝ) ^ ((n : ℝ) * r / 2) =
        (d : ℝ) ^ (-(n : ℝ) * (1 - r) / 2) := by rw [← Real.rpow_add hd_pos]; congr 1; ring
    have h6 := factorial_tail_ratio_le (k := k) hm
    calc |term k| ≤ (risingFactorial (Real.sqrt (d : ℝ) / 2) n /
            risingFactorial ((d : ℝ) / 2) n) * (‖S‖ ^ n / (n.factorial : ℝ)) := h1
      _ ≤ (gamma1 ^ (n - 1) * Real.sqrt ((n - 1).factorial : ℝ) * (d : ℝ) ^ (-(n : ℝ) / 2)) *
            ((γ0 ^ n * (d : ℝ) ^ ((n : ℝ) * r / 2)) / (n.factorial : ℝ)) := by gcongr
      _ = gamma1⁻¹ * (Real.sqrt ((n - 1).factorial : ℝ) / (n.factorial : ℝ)) *
            ((gamma2 γ0) ^ n * (d : ℝ) ^ (-(n : ℝ) * (1 - r) / 2)) := by
          rw [show gamma1 ^ (n - 1) * Real.sqrt ((n - 1).factorial : ℝ) *
                (d : ℝ) ^ (-(n : ℝ) / 2) *
                (γ0 ^ n * (d : ℝ) ^ ((n : ℝ) * r / 2) / (n.factorial : ℝ)) =
              (gamma1 ^ (n - 1) * γ0 ^ n) *
                (Real.sqrt ((n - 1).factorial : ℝ) / (n.factorial : ℝ)) *
                ((d : ℝ) ^ (-(n : ℝ) / 2) * (d : ℝ) ^ ((n : ℝ) * r / 2)) by ring,
            hg_pow, hd_combine]; ring
      _ = gamma1⁻¹ * (Real.sqrt ((n - 1).factorial : ℝ) / (n.factorial : ℝ)) *
            (B * (Real.sqrt q) ^ k) := by rw [hq_pow]
      _ ≤ gamma1⁻¹ * (Real.sqrt (2 / ((m + 1).factorial : ℝ)) *
            (1 / Real.sqrt (k.factorial : ℝ))) * (B * (Real.sqrt q) ^ k) := by gcongr
      _ = dom k := by dsimp only [dom, C₀]; ring
  have hsumm_dom : Summable dom := by
    refine ((summable_geometric_of_lt_one (Real.sqrt_nonneg q)
      (by rw [Real.sqrt_lt' zero_lt_one]; linarith)).mul_left C₀).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    have hinv_le : 1 / Real.sqrt (k.factorial : ℝ) ≤ 1 := div_le_one_of_le₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_pos k))
      (by positivity)
    dsimp only [dom]; gcongr
    exact (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans_eq (one_mul _)
  have htsum_dom_le : ∑' k : ℕ, dom k ≤ C₀ * Real.sqrt (2 * Real.exp 1) := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦ ?_
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ by positivity).trans ?_
    dsimp only [dom]; rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum1 : (∑ k ∈ Finset.range N, (1 / Real.sqrt (k.factorial : ℝ)) ^ 2) ≤ Real.exp 1 := by
      simpa [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using
        Real.sum_le_exp_of_nonneg zero_le_one N
    have hsum2 : (∑ k ∈ Finset.range N, ((Real.sqrt q) ^ k) ^ 2) ≤ 2 := by
      refine (Finset.sum_le_sum (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) fun k _ ↦ ?_).trans ?_
      · rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hq_nonneg]
        exact pow_le_pow_left₀ hq_nonneg hq_le k
      · rw [geom_sum_eq (by norm_num)]; have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
        norm_num; linarith
    have hsq_le : (∑ k ∈ Finset.range N, 1 / Real.sqrt (k.factorial : ℝ) * Real.sqrt q ^ k) ^ 2 ≤
        2 * Real.exp 1 :=
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k : ℕ ↦ 1 / Real.sqrt (k.factorial : ℝ)) (fun k : ℕ ↦ (Real.sqrt q) ^ k)).trans
        ((mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Real.exp_pos 1).le).trans_eq (by ring))
    exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt hsq_le)
  have hconst_le : C₀ * Real.sqrt (2 * Real.exp 1) ≤
      (gamma3 * gamma2 γ0 ^ m / Real.sqrt ((m + 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) := by
    dsimp only [C₀, B]; rw [gamma3_def, Real.sqrt_div (by positivity)]
    have h2_id : Real.sqrt 2 * Real.sqrt (2 * Real.exp 1) = 2 * Real.sqrt (Real.exp 1) := by
      rw [Real.sqrt_mul zero_le_two, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    have hnum_le : 2 * Real.sqrt (Real.exp 1) ≤ 2 * Real.sqrt (2 * Real.exp 1) := by
      gcongr; linarith [Real.exp_pos 1]
    rw [show gamma1⁻¹ * (Real.sqrt 2 / Real.sqrt ((m + 1).factorial : ℝ)) *
          (gamma2 γ0 ^ m * (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2)) * Real.sqrt (2 * Real.exp 1) =
        ((2 * Real.sqrt (Real.exp 1)) / gamma1 * gamma2 γ0 ^ m /
          Real.sqrt ((m + 1).factorial : ℝ)) * (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) by
      rw [← h2_id]; field_simp [hg1_pos.ne',
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))))]]; gcongr
  have hsumm_abs : Summable fun k : ℕ ↦ |term k| :=
    hsumm_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
  have hnorm_le : ‖∑' k : ℕ, term k‖ ≤ ∑' k : ℕ, |term k| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (Summable.of_abs hsumm_abs).norm
  rw [binghamTailRemainder_def]
  exact hnorm_le.trans
    ((hsumm_abs.tsum_le_tsum hterm_le hsumm_dom).trans (htsum_dom_le.trans hconst_le))

/-- Asymptotic tail rate $R_m(\Sigma_d) = O(d^{-m(1-r)/2})$ as $d \to \infty$
(Proposition `prop_Ck_series_tail_bound`). -/
theorem binghamTailRemainder_isBigO {m : ℕ} (hm : 1 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    (S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ d, 2 ≤ d → (S d).IsSymm)
    (hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ γ0 * (d : ℝ) ^ (r / 2)) :
    (fun d : ℕ ↦ binghamTailRemainder d m (S d)) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨gamma3 * gamma2 γ0 ^ m / Real.sqrt ((m + 1).factorial : ℝ), ?_⟩
  let N : ℕ := max 2 (Nat.ceil ((2 * gamma2 γ0 ^ 2) ^ (1 / (1 - r))))
  filter_upwards [Filter.eventually_ge_atTop N] with d hdN
  have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hdN
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hd_pos _)]
  exact binghamTailRemainder_abs_le hd2 hm hγ0 hr1 (hS d hd2)
    (hnorm d hd2) ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hdN)))

/-! ### Positivity and Asymptotic Expansion of the Inverse Normalizing Constant -/

private lemma two_sqrt_exp_one_div_gamma1_lt_sqrt_six :
    2 * Real.sqrt (Real.exp 1) / gamma1 < Real.sqrt 6 := by
  have hg1_pos := gamma1_pos; rw [div_lt_iff₀ hg1_pos]
  have hsqrt3 : (1.73 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hg1_sq : gamma1 ^ 2 = gamma1 + 1 / 2 := by
    rw [gamma1_def]; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq : (2 * Real.sqrt (Real.exp 1)) ^ 2 < (Real.sqrt 6 * gamma1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Real.exp_pos 1).le, mul_pow, Real.sq_sqrt (by norm_num), hg1_sq,
      gamma1_def]; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.sqrt_nonneg (Real.exp 1),
    mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)) hg1_pos]

private lemma abs_tail_one_le_of_large_dim {d : ℕ} (hd2 : 2 ≤ d)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (hnorm : ‖S‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    (hd : (6 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) < (d : ℝ)) :
    |binghamTailRemainder d 1 S| ≤
      (2 * Real.sqrt (Real.exp 1) / gamma1) * (gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2)) ∧
    (2 * Real.sqrt (Real.exp 1) / gamma1) * (gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2)) <
      (2 * Real.sqrt (Real.exp 1) / gamma1) / Real.sqrt 6 := by
  have h1r : 0 < 1 - r := rpow_sub_one_pos hr1
  have hg1_pos := gamma1_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hb := binghamTailRemainder_abs_le hd2 le_rfl hγ0 hr1 hS hnorm
    ((Real.rpow_le_rpow (by positivity) (by nlinarith [gamma2_pos hγ0])
      (by positivity)).trans hd.le)
  have hconst1 : (gamma3 * gamma2 γ0 ^ 1 / Real.sqrt ((1 + 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(1 : ℕ) * (1 - r) / 2) =
      (2 * Real.sqrt (Real.exp 1) / gamma1) * (gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2)) := by
    rw [gamma3_def]; norm_num [Nat.factorial]
    field_simp [(by positivity : Real.sqrt 2 ≠ 0), hg1_pos.ne']
  rw [hconst1] at hb; refine ⟨hb, ?_⟩
  have hpow6 := Real.rpow_lt_rpow (by positivity) hd h1r
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1r.ne', Real.rpow_one] at hpow6
  have hsq_lt : (gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2)) ^ 2 < 1 / 6 := by
    rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 - r) / 2)) 2, ← Real.rpow_mul hd_pos.le]
    push_cast; rw [show -(1 - r) / 2 * 2 = -(1 - r) by ring, Real.rpow_neg hd_pos.le,
      mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hd_pos _)]; linarith
  have hfactor_lt : gamma2 γ0 * (d : ℝ) ^ (-(1 - r) / 2) < (Real.sqrt 6)⁻¹ := by
    have hsq6 : ((Real.sqrt 6)⁻¹) ^ 2 = 1 / 6 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    nlinarith [Real.rpow_nonneg hd_pos.le (-(1 - r) / 2), hsq_lt, hsq6,
      (by positivity : (0 : ℝ) < (Real.sqrt 6)⁻¹)]
  rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hfactor_lt (by positivity)

/-- Positivity of $\Psi_d(S)$ for sufficiently large dimension $d > (6 \gamma_2^2)^{1/(1-r)}$
(Corollary `cor_inverse_normaliz_const`). -/
theorem binghamNormalizingConst_pos_of_large_dim {d : ℕ} (hd2 : 2 ≤ d)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (hnorm : ‖S‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    (hd : (6 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) < (d : ℝ)) :
    0 < binghamNormalizingConst d S := by
  have : NeZero d := ⟨by omega⟩
  rw [binghamNormalizingConst_eq_partial_sum_add_remainder hS 1]
  simp only [Finset.range_one, Finset.sum_singleton, risingFactorial_zero, div_self one_ne_zero,
    zonalPolyOnePart_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  obtain ⟨_, hR1_lt⟩ := abs_tail_one_le_of_large_dim hd2 hγ0 hr1 hS hnorm hd
  have h_lt_one : (2 * Real.sqrt (Real.exp 1) / gamma1) / Real.sqrt 6 < 1 :=
    (div_lt_one (by positivity)).mpr two_sqrt_exp_one_div_gamma1_lt_sqrt_six
  linarith [neg_abs_le (binghamTailRemainder d 1 S)]

/-- Explicit non-asymptotic remainder bound for $[\Psi_d(S)]^{-1}$
(Corollary `cor_inverse_normaliz_const`): for $d \ge 2$, $l \ge 2$, $\|S\|_F \le \gamma_0 d^{r/2}$,
and $d > (6 \gamma_2^2)^{1/(1-r)}$,
$\left|[\Psi_d(S)]^{-1} - \left(1 - \sum_{j=1}^{l-1} \frac{(1/2)_j}{(d/2)_j}
\frac{C_{(j)}(S)}{j!}\right)\right| \le C(l, \gamma_0) d^{-(1-r)}$. -/
theorem binghamNormalizingConst_inv_sub_bound {d l : ℕ} (hd2 : 2 ≤ d) (hl : 2 ≤ l)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (hnorm : ‖S‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    (hd : (6 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) < (d : ℝ)) :
    |(binghamNormalizingConst d S)⁻¹ -
      (1 - ∑ j ∈ Finset.Ico 1 l,
        (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
          (zonalPolyOnePart j S / (j.factorial : ℝ)))| ≤
      (gamma3 * gamma2 γ0 ^ l / Real.sqrt ((l + 1).factorial : ℝ) +
        (2 * Real.sqrt (Real.exp 1) * gamma2 γ0 / gamma1) ^ 2 *
          (1 - (2 * Real.sqrt (Real.exp 1) / gamma1) / Real.sqrt 6)⁻¹) *
        (d : ℝ) ^ (-(1 - r)) := by
  set c₀ : ℝ := (2 * Real.sqrt (Real.exp 1) / gamma1) / Real.sqrt 6
  have hc₀_lt : c₀ < 1 := by
    dsimp [c₀]; rw [div_lt_one (by positivity)]; exact two_sqrt_exp_one_div_gamma1_lt_sqrt_six
  set C₁ : ℝ := 2 * Real.sqrt (Real.exp 1) * gamma2 γ0 / gamma1
  set C_l : ℝ := gamma3 * gamma2 γ0 ^ l / Real.sqrt ((l + 1).factorial : ℝ)
  have hC_l_nonneg : 0 ≤ C_l := by
    have := gamma1_pos; have := gamma2_pos hγ0; dsimp [C_l]; rw [gamma3_def]; positivity
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  set R₁ : ℝ := binghamTailRemainder d 1 S; set R_l : ℝ := binghamTailRemainder d l S
  have hpsi_1 : binghamNormalizingConst d S = 1 + R₁ := by
    rw [binghamNormalizingConst_eq_partial_sum_add_remainder hS 1]; simp [R₁]
  have hR₁_split : R₁ = (∑ j ∈ Finset.Ico 1 l,
      (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
        (zonalPolyOnePart j S / (j.factorial : ℝ))) + R_l := by
    have hpsi_l := binghamNormalizingConst_eq_partial_sum_add_remainder hS l
    rw [Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ l)]
    simp only [Finset.range_one, Finset.sum_singleton, risingFactorial_zero, div_self one_ne_zero,
      zonalPolyOnePart_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at hpsi_l ⊢
    linarith [hpsi_1]
  have hpsi_pos : 0 < 1 + R₁ :=
    hpsi_1 ▸ binghamNormalizingConst_pos_of_large_dim hd2 hγ0 hr1 hS hnorm hd
  have hid : (binghamNormalizingConst d S)⁻¹ -
      (1 - ∑ j ∈ Finset.Ico 1 l,
        (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
          (zonalPolyOnePart j S / (j.factorial : ℝ))) = -R_l + R₁ ^ 2 * (1 + R₁)⁻¹ := by
    simpa [hpsi_1, hR₁_split] using (by field_simp [ne_of_gt hpsi_pos]; ring :
      (1 + R₁)⁻¹ - (1 - (R₁ - R_l)) = -R_l + R₁ ^ 2 * (1 + R₁)⁻¹)
  obtain ⟨hR₁_le, hR₁_lt⟩ := abs_tail_one_le_of_large_dim hd2 hγ0 hr1 hS hnorm hd
  have hinv_le : (1 + R₁)⁻¹ ≤ (1 - c₀)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith [neg_abs_le R₁, hR₁_le.trans hR₁_lt.le])
  have hR₁_sq_le : R₁ ^ 2 * (1 + R₁)⁻¹ ≤ C₁ ^ 2 * (1 - c₀)⁻¹ * (d : ℝ) ^ (-(1 - r)) := by
    have h1 : |R₁| ≤ C₁ * (d : ℝ) ^ (-(1 - r) / 2) := hR₁_le.trans_eq (by dsimp [C₁]; ring)
    have h2 : R₁ ^ 2 ≤ C₁ ^ 2 * (d : ℝ) ^ (-(1 - r)) :=
      (sq_abs R₁).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 - r) / 2)) 2,
          ← Real.rpow_mul hd_pos.le]; ring_nf))
    exact (mul_le_mul h2 hinv_le (inv_nonneg.mpr hpsi_pos.le) (by positivity)).trans_eq (by ring)
  have hRl_le : |R_l| ≤ C_l * (d : ℝ) ^ (-(1 - r)) := by
    have hexp_le : (d : ℝ) ^ (-(l : ℝ) * (1 - r) / 2) ≤ (d : ℝ) ^ (-(1 - r)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by
        have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        nlinarith [show 0 ≤ 1 - r by linarith])
    exact (binghamTailRemainder_abs_le hd2 (by omega : 1 ≤ l) hγ0 hr1 hS hnorm
      ((Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)).trans hd.le)).trans
      (mul_le_mul_of_nonneg_left hexp_le hC_l_nonneg)
  have habs := abs_add_le (-R_l) (R₁ ^ 2 * (1 + R₁)⁻¹)
  rw [hid]
  rw [abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hpsi_pos.le))] at habs
  linarith [hRl_le, hR₁_sq_le]

/-- Asymptotic expansion of the inverse normalizing constant $[\Psi_d(\Sigma_d)]^{-1}$
(Corollary `cor_inverse_normaliz_const`): for $l \ge 2$ and $\|\Sigma_d\|_F \le \gamma_0 d^{r/2}$,
$[\Psi_d(\Sigma_d)]^{-1} = 1 - \sum_{j=1}^{l-1} \frac{(1/2)_j}{(d/2)_j}
\frac{C_{(j)}(\Sigma_d)}{j!} + O(d^{-(1-r)})$. -/
theorem binghamNormalizingConst_inv_isBigO {l : ℕ} (hl : 2 ≤ l)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    (S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ d, 2 ≤ d → (S d).IsSymm)
    (hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ γ0 * (d : ℝ) ^ (r / 2)) :
    (fun d : ℕ ↦ (binghamNormalizingConst d (S d))⁻¹ -
      (1 - ∑ j ∈ Finset.Ico 1 l,
        (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
          (zonalPolyOnePart j (S d) / (j.factorial : ℝ)))) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (-(1 - r)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨gamma3 * gamma2 γ0 ^ l / Real.sqrt ((l + 1).factorial : ℝ) +
    (2 * Real.sqrt (Real.exp 1) * gamma2 γ0 / gamma1) ^ 2 *
      (1 - (2 * Real.sqrt (Real.exp 1) / gamma1) / Real.sqrt 6)⁻¹, ?_⟩
  let N : ℕ := max 2 (Nat.floor ((6 * gamma2 γ0 ^ 2) ^ (1 / (1 - r))) + 1)
  filter_upwards [Filter.eventually_ge_atTop N] with d hdN
  have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hdN
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_gt6 : (6 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) < (d : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast le_trans (le_max_right _ _) hdN)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hd_pos _)]
  exact binghamNormalizingConst_inv_sub_bound hd2 hl hγ0 hr1 (hS d hd2) (hnorm d hd2) hd_gt6

end Papers.arxiv_2303_10290
