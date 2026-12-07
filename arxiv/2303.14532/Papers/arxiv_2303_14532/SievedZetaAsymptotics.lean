module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, "Stringent bounds for the
   non-zero Bernoulli numbers", arXiv:2303.14532 (v7), https://arxiv.org/abs/2303.14532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Real Riemann Zeta Function, Prime-Sieved Zeta Series, and Logarithmic Derivatives

This module formalizes the real restriction $\zeta(x) = \mathrm{Re}\,\zeta_{\mathbb{C}}(x)$
for $x > 1$, the prime-sieved zeta function
$\zeta_m(x) = \left(\prod_{n < m} (1 - p_n^{-x})\right) \zeta(x)$, its Dirichlet series expansion,
asymptotics as $x \to \infty$, tail upper bounds, and logarithmic derivatives via the von Mangoldt
function for Section 2 of Yogesh J. Bagul, "Stringent bounds for the non-zero Bernoulli numbers"
(`arXiv:2303.14532v7`).

## Main declarations
* `Papers.arxiv_2303_14532.zetaReal`: real restriction of $\zeta(x)$ for $x > 1$.
* `Papers.arxiv_2303_14532.sievedZetaReal`: prime-sieved real zeta function $\zeta_m(x)$.
* `Papers.arxiv_2303_14532.tendsto_nthPrime_pow_mul_sievedZetaReal_sub_one_atTop`:
  $p_m^x (\zeta_m(x) - 1) \to 1$ as $x \to \infty$.
* `Papers.arxiv_2303_14532.deriv_sievedZetaReal_div`:
  $\zeta_m'(x) / \zeta_m(x) = -\sum_{n=0}^\infty \frac{\log p_{m+n}}{p_{m+n}^x - 1}$.
* `Papers.arxiv_2303_14532.sievedZetaReal_sub_one_le`:
  $\zeta_m(x) - 1 \le \frac{1}{p_m^{x-2}(p_m - 1)}$ for $x \ge 2$.
-/

namespace Papers.arxiv_2303_14532

open scoped Nat

public section

/-- The real Riemann zeta function $\zeta(x) := \mathrm{Re}\,\zeta_{\mathbb{C}}(x)$. -/
@[expose] noncomputable def zetaReal (x : ℝ) : ℝ := (riemannZeta (x : ℂ)).re

/-- Definitional formula for `zetaReal`. -/
theorem zetaReal_def (x : ℝ) : zetaReal x = (riemannZeta (x : ℂ)).re := rfl

/-- Strict positivity of `zetaReal x` for $x > 1$. -/
theorem zetaReal_pos {x : ℝ} (hx : 1 < x) : 0 < zetaReal x := riemannZeta_re_pos_of_one_lt hx

/-- Dirichlet series representation $\zeta(x) = \sum_{n=0}^\infty \frac{1}{n^x}$ for $x > 1$. -/
theorem zetaReal_eq_tsum {x : ℝ} (hx : 1 < x) : zetaReal x = ∑' n : ℕ, 1 / (n : ℝ) ^ x := by
  rw [zetaReal_def, zeta_eq_tsum_one_div_nat_cpow (by simpa using hx)]
  have hterm : ∀ n : ℕ, 1 / (n : ℂ) ^ (x : ℂ) = ((1 / (n : ℝ) ^ x : ℝ) : ℂ) := fun n ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_div,
      Complex.ofReal_one]
  simp_rw [hterm, ← Complex.ofReal_tsum]; rfl

/-- Strict lower bound $1 < \zeta(x)$ for $x > 1$. -/
theorem one_lt_zetaReal {x : ℝ} (hx : 1 < x) : 1 < zetaReal x := by
  rw [zetaReal_eq_tsum hx]
  have hle := (Real.summable_one_div_nat_rpow.mpr hx).sum_le_tsum ({1, 2} : Finset ℕ)
    fun _ _ ↦ by positivity
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hle
  simp only [Nat.cast_one, Real.one_rpow, div_one] at hle
  linarith [show (0 : ℝ) < 1 / ((2 : ℕ) : ℝ) ^ x by positivity]

/-- Euler's Basel value $\zeta(2) = \pi^2 / 6$. -/
theorem zetaReal_two : zetaReal 2 = Real.pi ^ 2 / 6 := by
  rw [zetaReal_def, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, riemannZeta_two]; norm_cast

/-- Euler's even-zeta relation expressing $\zeta(2k)$ in terms of $|B_{2k}|$ for $k \ge 1$. -/
theorem zetaReal_two_mul_nat {k : ℕ} (hk : 1 ≤ k) :
    zetaReal (2 * k) =
      (2 * Real.pi) ^ (2 * k) / (2 * ((2 * k)! : ℝ)) * |(_root_.bernoulli (2 * k) : ℝ)| := by
  have hx : (1 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 1 < 2 * k)
  rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, zetaReal_eq_tsum hx]
  simp_rw [Real.rpow_natCast]; rw [Bernoulli.abs_bernoulli_two_mul_eq_zeta hk]
  field_simp [pow_ne_zero (2 * k) (by positivity : (2 * Real.pi) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)) : ((2 * k)! : ℝ) ≠ 0)]

end

private lemma mem_range_lt {a b : ℕ} (h : a ∈ Finset.range b) : a < b := Finset.mem_range.mp h
private lemma nth_prime_two_le (n : ℕ) : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
private lemma nth_prime_pos (n : ℕ) : 0 < Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).pos
private lemma nth_prime_cast_pos (n : ℕ) : (0 : ℝ) < Nat.nth Nat.Prime n :=
  Nat.cast_pos.mpr (nth_prime_pos n)
private lemma one_lt_nth_prime_cast (n : ℕ) : (1 : ℝ) < Nat.nth Nat.Prime n := by
  exact_mod_cast (Nat.prime_nth_prime n).one_lt
private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime
private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have h0 : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← h0, Nat.nth_count Nat.prime_two]
private lemma nth_prime_ge_add_two (n : ℕ) : n + 2 ≤ Nat.nth Nat.Prime n := by
  induction n with
  | zero => rw [nth_prime_zero]
  | succ n ih => have := nth_prime_strictMono (Nat.lt_add_one n); omega
private lemma nth_prime_rpow_sub_one_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (Nat.nth Nat.Prime n : ℝ) ^ x - 1 := by
  linarith [Real.one_lt_rpow (one_lt_nth_prime_cast n) hx]

public section

/-- The prime-sieved real zeta function
$\zeta_m(x) := \left(\prod_{n < m} (1 - p_n^{-x})\right) \zeta(x)$. -/
@[expose] noncomputable def sievedZetaReal (m : ℕ) (x : ℝ) : ℝ :=
  (∏ n ∈ Finset.range m, (1 - (Nat.nth Nat.Prime n : ℝ) ^ (-x))) * zetaReal x

/-- Definitional formula for `sievedZetaReal`. -/
theorem sievedZetaReal_def (m : ℕ) (x : ℝ) :
    sievedZetaReal m x =
      (∏ n ∈ Finset.range m, (1 - (Nat.nth Nat.Prime n : ℝ) ^ (-x))) * zetaReal x := rfl

/-- At $m = 0$, `sievedZetaReal 0 x = zetaReal x`. -/
@[simp] theorem sievedZetaReal_zero (x : ℝ) : sievedZetaReal 0 x = zetaReal x := by
  simp [sievedZetaReal]

/-- Recurrence $\zeta_{m+1}(x) = (1 - p_m^{-x}) \zeta_m(x)$. -/
theorem sievedZetaReal_succ (m : ℕ) (x : ℝ) :
    sievedZetaReal (m + 1) x = (1 - (Nat.nth Nat.Prime m : ℝ) ^ (-x)) * sievedZetaReal m x := by
  simp only [sievedZetaReal, Finset.prod_range_succ]; ring

end

private lemma one_sub_nthPrime_rpow_neg_pos (n : ℕ) {x : ℝ} (hx : 1 < x) :
    0 < 1 - (Nat.nth Nat.Prime n : ℝ) ^ (-x) := by
  linarith [Real.rpow_lt_one_of_one_lt_of_neg (one_lt_nth_prime_cast n) (by linarith : -x < 0)]

public section

/-- Strict positivity of `sievedZetaReal m x` for $x > 1$. -/
theorem sievedZetaReal_pos {m : ℕ} {x : ℝ} (hx : 1 < x) : 0 < sievedZetaReal m x :=
  mul_pos (Finset.prod_pos fun n _ ↦ one_sub_nthPrime_rpow_neg_pos n hx) (zetaReal_pos hx)

/-- Sieved Dirichlet series `HasSum` representation for `sievedZetaReal m x` ($x > 1$). -/
theorem hasSum_sievedZetaReal (m : ℕ) {x : ℝ} (hx : 1 < x) :
    HasSum (fun d : ℕ ↦
      if (∀ n ∈ Finset.range m, ¬ Nat.nth Nat.Prime n ∣ d) ∧ d ≠ 0 then
        1 / (d : ℝ) ^ x else 0) (sievedZetaReal m x) := by
  induction m with
  | zero =>
    rw [sievedZetaReal_zero, zetaReal_eq_tsum hx]
    refine (Real.summable_one_div_nat_rpow.mpr hx).hasSum.congr_fun fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd
    · simp [Real.zero_rpow (by linarith : x ≠ 0)]
    · simp [hd]
  | succ m ih =>
    let P : ℕ → Prop := fun d ↦ (∀ n ∈ Finset.range m, ¬ Nat.nth Nat.Prime n ∣ d) ∧ d ≠ 0
    let P1 : ℕ → Prop := fun d ↦ (∀ n ∈ Finset.range (m + 1), ¬ Nat.nth Nat.Prime n ∣ d) ∧ d ≠ 0
    let f : ℕ → ℝ := fun d ↦ if P d then 1 / (d : ℝ) ^ x else 0
    let p := Nat.nth Nat.Prime m; have hp : Nat.Prime p := Nat.prime_nth_prime m
    let f_div : ℕ → ℝ := fun d ↦ if p ∣ d then f d else 0
    have hP_mul : ∀ k : ℕ, P (p * k) ↔ P k := fun k ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨fun n hn hdvd ↦ h1 n hn (dvd_mul_of_dvd_right hdvd p),
        right_ne_zero_of_mul h2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨fun n hn hdvd ↦ by
         rcases (Nat.prime_nth_prime n).dvd_mul.mp hdvd with hnp | hnk
         · have hltp : Nat.nth Nat.Prime n < p := nth_prime_strictMono (mem_range_lt hn)
           exact absurd ((hp.dvd_iff_eq (Nat.prime_nth_prime n).ne_one).mp hnp) hltp.ne.symm
         · exact h1 n hn hnk, mul_ne_zero hp.ne_zero h2⟩⟩
    have h_mult : HasSum (f_div ∘ fun k : ℕ ↦ p * k) ((p : ℝ) ^ (-x) * sievedZetaReal m x) := by
      refine (ih.mul_left ((p : ℝ) ^ (-x))).congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply, f_div, f]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right p k) h)]
      by_cases hPk : P k
      · have hPpk : P (p * k) := (hP_mul k).mpr hPk
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hPpk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hPk h)]
        simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg k),
          Real.rpow_neg (Nat.cast_nonneg p)]; rw [one_div, mul_inv, ← one_div, ← one_div]
      · have hPpk : ¬ P (p * k) := fun h ↦ hPk ((hP_mul k).mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hPpk),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hPk), mul_zero]
    have hf_div : HasSum f_div ((p : ℝ) ^ (-x) * sievedZetaReal m x) := by
      refine ((mul_right_injective₀ hp.ne_zero).hasSum_iff ?_).mp h_mult
      intro d hd; dsimp only [f_div]; split_ifs with hpd
      · rcases hpd with ⟨k, rfl⟩; exact absurd ⟨k, rfl⟩ hd
      · rfl
    rw [sievedZetaReal_succ, sub_mul, one_mul]
    refine (ih.sub hf_div).congr_fun fun d ↦ ?_
    change (if P1 d then 1 / (d : ℝ) ^ x else 0) = f d - f_div d
    dsimp only [f_div, f]
    by_cases hP1 : P1 d
    · have hPd : P d := ⟨fun n hn ↦ hP1.1 n (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (mem_range_lt hn))), hP1.2⟩
      have hndvd : ¬ p ∣ d := hP1.1 m (Finset.mem_range.mpr (Nat.lt_add_one m))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hPd h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP1)]
      by_cases hPd : P d
      · have hdvd : p ∣ d := by
          by_contra hndvd; apply hP1; refine ⟨fun n hn ↦ ?_, hPd.2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range_lt hn) with hlt | rfl
          · exact hPd.1 n (Finset.mem_range.mpr hlt)
          · exact hndvd
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hPd h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), sub_self]
      · simp [hPd]

/-- Topological sum formula for `sievedZetaReal m x` ($x > 1$). -/
theorem sievedZetaReal_eq_tsum (m : ℕ) {x : ℝ} (hx : 1 < x) :
    sievedZetaReal m x =
      ∑' d : ℕ, if (∀ n ∈ Finset.range m, ¬ Nat.nth Nat.Prime n ∣ d) ∧ d ≠ 0 then
        1 / (d : ℝ) ^ x else 0 :=
  (hasSum_sievedZetaReal m hx).tsum_eq.symm

/-- Strict lower bound $1 < \zeta_m(x)$ for all $m \in \mathbb{N}$ and $x > 1$. -/
theorem one_lt_sievedZetaReal {m : ℕ} {x : ℝ} (hx : 1 < x) : 1 < sievedZetaReal m x := by
  have hhas := hasSum_sievedZetaReal m hx; rw [← hhas.tsum_eq]
  let p := Nat.nth Nat.Prime m; have hp : Nat.Prime p := Nat.prime_nth_prime m
  have hle := hhas.summable.sum_le_tsum ({1, p} : Finset ℕ) fun d _ ↦ by split_ifs <;> positivity
  rw [Finset.sum_pair hp.ne_one.symm] at hle
  have h1_cond : (∀ n ∈ Finset.range m, ¬ Nat.nth Nat.Prime n ∣ 1) ∧ (1 : ℕ) ≠ 0 :=
    ⟨fun n _ h ↦ (Nat.prime_nth_prime n).not_dvd_one h, one_ne_zero⟩
  have hp_cond : (∀ n ∈ Finset.range m, ¬ Nat.nth Nat.Prime n ∣ p) ∧ p ≠ 0 :=
    ⟨fun n hn h ↦ by
      have hltp : Nat.nth Nat.Prime n < p := nth_prime_strictMono (mem_range_lt hn)
      exact absurd ((hp.dvd_iff_eq (Nat.prime_nth_prime n).ne_one).mp h) hltp.ne.symm, hp.ne_zero⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1_cond h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hp_cond h)] at hle
  simp only [Nat.cast_one, Real.one_rpow, div_one] at hle
  have hp_pos : (0 : ℝ) < 1 / (Nat.nth Nat.Prime m : ℝ) ^ x :=
    one_div_pos.mpr (Real.rpow_pos_of_pos (nth_prime_cast_pos m) x)
  dsimp only [p] at hle; linarith

/-- Antitonicity of `m ↦ sievedZetaReal m x` for fixed $x > 1$. -/
theorem sievedZetaReal_antitone {x : ℝ} (hx : 1 < x) :
    Antitone (fun m : ℕ ↦ sievedZetaReal m x) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_; rw [sievedZetaReal_succ]
  have hp_pos := Real.rpow_pos_of_pos (nth_prime_cast_pos m) (-x)
  exact mul_le_of_le_one_left (sievedZetaReal_pos hx).le (by linarith)

/-- Antitonicity of `x ↦ sievedZetaReal m x` on $(1, \infty)$. -/
theorem sievedZetaReal_antitone_right (m : ℕ) {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    sievedZetaReal m y ≤ sievedZetaReal m x := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  rw [sievedZetaReal_eq_tsum m hx, sievedZetaReal_eq_tsum m hy]
  refine (hasSum_sievedZetaReal m hy).summable.tsum_le_tsum (fun d ↦ ?_)
    (hasSum_sievedZetaReal m hx).summable
  split_ifs with hd
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd.2)
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hd_pos x)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.2) hxy)
  · exact le_rfl

/-- Exact value of `sievedZetaReal m 2` for $m \ge 1$. -/
theorem sievedZetaReal_two_eq {m : ℕ} (hm : 1 ≤ m) :
    sievedZetaReal m 2 = Real.pi ^ 2 / 8 * ∏ n ∈ Finset.Icc 1 (m - 1),
      ((Nat.nth Nat.Prime n : ℝ) ^ 2 - 1) / (Nat.nth Nat.Prime n : ℝ) ^ 2 := by
  rw [sievedZetaReal_def, zetaReal_two]
  have hrange : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.prod_insert (by simp)]
  have h0 : 1 - (Nat.nth Nat.Prime 0 : ℝ) ^ (-(2 : ℝ)) = 3 / 4 := by
    rw [nth_prime_zero, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]; norm_num
  have hprod : ∏ n ∈ Finset.Icc 1 (m - 1), (1 - (Nat.nth Nat.Prime n : ℝ) ^ (-(2 : ℝ))) =
      ∏ n ∈ Finset.Icc 1 (m - 1),
        ((Nat.nth Nat.Prime n : ℝ) ^ 2 - 1) / (Nat.nth Nat.Prime n : ℝ) ^ 2 :=
    Finset.prod_congr rfl fun n _ ↦ by
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_natCast]; field_simp [(nth_prime_cast_pos n).ne']
  rw [h0, hprod]; ring

end

private lemma nthPrime_le_of_not_dvd_lt {m d : ℕ}
    (hd : ∀ n ∈ Finset.range m, ¬ Nat.nth Nat.Prime n ∣ d) (hd1 : 1 < d) :
    Nat.nth Nat.Prime m ≤ d := by
  have hmin_prime : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_le : m ≤ Nat.count Nat.Prime d.minFac := by
    by_contra hlt; push Not at hlt
    exact hd (Nat.count Nat.Prime d.minFac) (Finset.mem_range.mpr hlt)
      (by rw [Nat.nth_count hmin_prime]; exact Nat.minFac_dvd d)
  calc Nat.nth Nat.Prime m
    _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime d.minFac) := nth_prime_strictMono.monotone hm_le
    _ = d.minFac := Nat.nth_count hmin_prime
    _ ≤ d := Nat.minFac_le (by omega)

public section

/-- Leading asymptotic $p_m^x (\zeta_m(x) - 1) \to 1$ as $x \to \infty$. -/
theorem tendsto_nthPrime_pow_mul_sievedZetaReal_sub_one_atTop (m : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (Nat.nth Nat.Prime m : ℝ) ^ x * (sievedZetaReal m x - 1))
      Filter.atTop (nhds 1) := by
  let p := Nat.nth Nat.Prime m; have hp : Nat.Prime p := Nat.prime_nth_prime m
  let P : ℕ → Prop := fun d ↦ (∀ n ∈ Finset.range m, ¬ Nat.nth Nat.Prime n ∣ d) ∧ d ≠ 0
  let tail : ℝ → ℕ → ℝ := fun x d ↦ if P d ∧ p < d then ((p : ℝ) / (d : ℝ)) ^ x else 0
  have heq : ∀ᶠ x : ℝ in Filter.atTop,
      (p : ℝ) ^ x * (sievedZetaReal m x - 1) = 1 + ∑' d : ℕ, tail x d := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have h1_cond : P 1 := ⟨fun n _ h ↦ (Nat.prime_nth_prime n).not_dvd_one h, one_ne_zero⟩
    have hp_cond : P p := ⟨fun n hn h ↦ by
      have hltp : Nat.nth Nat.Prime n < p := nth_prime_strictMono (mem_range_lt hn)
      exact absurd ((hp.dvd_iff_eq (Nat.prime_nth_prime n).ne_one).mp h) hltp.ne.symm, hp.ne_zero⟩
    have hhas1 : HasSum (fun d : ℕ ↦ if P d ∧ 1 < d then 1 / (d : ℝ) ^ x else 0)
        (sievedZetaReal m x - 1) := by
      refine ((hasSum_sievedZetaReal m hx).sub (hasSum_ite_eq 1 (1 : ℝ))).congr_fun fun d ↦ ?_
      rcases eq_or_ne d 1 with rfl | hd1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (Nat.lt_irrefl 1)),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1_cond h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_one, Real.one_rpow, div_one,
          sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1), sub_zero]
        by_cases hPd : P d
        · have h1d : 1 < d := by have := hPd.2; omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hPd, h1d⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hPd h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hPd),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hPd)]
    have hhasp : HasSum (fun d : ℕ ↦ if P d ∧ p < d then 1 / (d : ℝ) ^ x else 0)
        (sievedZetaReal m x - 1 - 1 / (p : ℝ) ^ x) := by
      refine (hhas1.sub (hasSum_ite_eq p (1 / (p : ℝ) ^ x))).congr_fun fun d ↦ ?_
      rcases eq_or_ne d p with rfl | hdp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (Nat.lt_irrefl p)),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp_cond, hp.one_lt⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdp), sub_zero]
        by_cases hPd : P d
        · by_cases hlt : p < d
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hPd, hlt⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hPd, lt_trans hp.one_lt hlt⟩ h)]
          · have hnot : ¬ (P d ∧ 1 < d) := fun ⟨_, h1d⟩ ↦
              hlt (lt_of_le_of_ne (nthPrime_le_of_not_dvd_lt hPd.1 h1d) (Ne.symm hdp))
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hlt),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hPd),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hPd)]
    have hsum_eq : ∑' d : ℕ, tail x d =
        (p : ℝ) ^ x * (sievedZetaReal m x - 1 - 1 / (p : ℝ) ^ x) := by
      rw [← (hhasp.mul_left ((p : ℝ) ^ x)).tsum_eq]; refine tsum_congr fun d ↦ ?_
      simp only [tail]; split_ifs
      · rw [Real.div_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg d)]; ring
      · ring
    rw [hsum_eq]; field_simp [(Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) x).ne']; ring
  have hbound_sum : Summable (fun d : ℕ ↦ if p < d then ((p : ℝ) / (d : ℝ)) ^ (2 : ℝ) else 0) := by
    refine ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)).mul_left
      ((p : ℝ) ^ (2 : ℝ))).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun d ↦ ?_)
    split_ifs
    · rw [Real.div_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg d)]; ring_nf; exact le_rfl
    · positivity
  have hlim : Filter.Tendsto (fun x : ℝ ↦ ∑' d : ℕ, tail x d) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun d ↦ ?_) ?_
    · simp only [tail]; split_ifs with hd
      · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_trans hp.pos hd.2)
        have hpos := div_pos (Nat.cast_pos.mpr hp.pos) hd0
        exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith)
          (by rw [div_lt_one hd0]; exact_mod_cast hd.2)
      · exact tendsto_const_nhds
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx d
      simp only [tail, Real.norm_eq_abs]; split_ifs with hd1 hd2
      · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_trans hp.pos hd1.2)
        have hpos : 0 < (p : ℝ) / (d : ℝ) := div_pos (Nat.cast_pos.mpr hp.pos) hd0
        rw [abs_of_nonneg (Real.rpow_nonneg hpos.le x)]
        exact Real.rpow_le_rpow_of_exponent_ge hpos
          (by rw [div_le_one hd0]; exact_mod_cast hd1.2.le) hx
      · exact absurd hd1.2 hd2
      · simp only [abs_zero]
        exact Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
      · simp
  refine Filter.Tendsto.congr' (heq.mono fun _ hx ↦ hx.symm) ?_
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlim

/-- Limit $\lim_{x \to \infty} \zeta_m(x) = 1$ for every $m \in \mathbb{N}$. -/
theorem tendsto_sievedZetaReal_atTop (m : ℕ) :
    Filter.Tendsto (sievedZetaReal m) Filter.atTop (nhds 1) := by
  let p := Nat.nth Nat.Prime m
  have h2 : Filter.Tendsto (fun x : ℝ ↦ (p : ℝ) ^ (-x)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atTop_of_base_gt_one (p : ℝ) (one_lt_nth_prime_cast m)).inv_tendsto_atTop.congr
      fun x ↦ (Real.rpow_neg (Nat.cast_nonneg p) x).symm
  have hprod : Filter.Tendsto (fun x : ℝ ↦ sievedZetaReal m x - 1) Filter.atTop (nhds 0) := by
    have hmul := h2.mul (tendsto_nthPrime_pow_mul_sievedZetaReal_sub_one_atTop m)
    rw [zero_mul] at hmul; refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
    dsimp only [p]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    field_simp [(Real.rpow_pos_of_pos (nth_prime_cast_pos m) x).ne']
  simpa using hprod.add (tendsto_const_nhds (x := (1 : ℝ)))

end

private lemma ofReal_ne_one_of_one_lt {x : ℝ} (hx : 1 < x) : (x : ℂ) ≠ 1 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith

public section

/-- Differentiability of `zetaReal` at every $x > 1$. -/
theorem differentiableAt_zetaReal {x : ℝ} (hx : 1 < x) : DifferentiableAt ℝ zetaReal x :=
  Complex.reCLM.differentiableAt.comp x
    (((differentiableAt_riemannZeta (ofReal_ne_one_of_one_lt hx)).restrictScalars ℝ).comp x
      Complex.ofRealCLM.differentiableAt)

end

private lemma deriv_zetaReal_eq_re {x : ℝ} (hx : 1 < x) :
    deriv zetaReal x = (deriv riemannZeta (x : ℂ)).re := by
  have hd1 := (differentiableAt_riemannZeta (ofReal_ne_one_of_one_lt hx)).hasDerivAt.comp x
    Complex.ofRealCLM.hasDerivAt
  change deriv (Complex.reCLM ∘ riemannZeta ∘ Complex.ofReal) x = (deriv riemannZeta (x : ℂ)).re
  simpa [Function.comp_def] using
    ((Complex.reCLM.hasFDerivAt.comp x hd1.hasFDerivAt).hasDerivAt).deriv

public section

/-- Logarithmic derivative of `zetaReal` for $x > 1$:
$\frac{\zeta'(x)}{\zeta(x)} = -\sum_{p} \frac{\log p}{p^x - 1}$. -/
theorem deriv_zetaReal_div_zetaReal {x : ℝ} (hx : 1 < x) :
    deriv zetaReal x / zetaReal x =
      -∑' p : Nat.Primes, Real.log (p : ℝ) / ((p : ℝ) ^ x - 1) := by
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hx'
  have hL_re : (LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (x : ℂ)).re =
      -(deriv zetaReal x / zetaReal x) := by
    rw [hL, deriv_zetaReal_eq_re hx,
      show riemannZeta (x : ℂ) = (zetaReal x : ℂ) from
        Complex.ext rfl (riemannZeta_im_eq_zero_of_one_lt hx),
      Complex.div_ofReal_re, Complex.neg_re, neg_div]
  have hL_series : (LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (x : ℂ)).re =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x := by
    simp only [LSeries]
    have hterm : ∀ n : ℕ,
        LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) (x : ℂ) n =
          ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x : ℝ) : ℂ) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, Real.zero_rpow (by linarith : x ≠ 0)]
      · simp [LSeries.term, hn, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp_rw [hterm, ← Complex.ofReal_tsum]; rfl
  have hsum_von : Summable (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x) := by
    refine (ArithmeticFunction.LSeriesSummable_vonMangoldt hx').norm.of_nonneg_of_le
      (fun _ ↦ by positivity) (fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow (by linarith : x ≠ 0)]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) x), le_rfl]
  have hsupp : Function.support (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x) ⊆
      {n | IsPrimePow n} := fun n hn ↦ by
    simp only [Function.mem_support, ne_eq, div_eq_zero_iff, not_or] at hn
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.1
  have hprime_pow := tsum_eq_tsum_primes_of_support_subset_prime_powers hsum_von hsupp
  have hgeom : ∀ p : Nat.Primes,
      (∑' k : ℕ, ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) /
        (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ x) = Real.log (p : ℝ) / ((p : ℝ) ^ x - 1) := fun p ↦ by
    have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hterm_k : ∀ k : ℕ,
        ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) /
          (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ x =
        Real.log (p : ℝ) * ((p : ℝ) ^ (-x) * ((p : ℝ) ^ (-x)) ^ k) := fun k ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime p.prop, Nat.cast_pow,
        ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hp_pos.le, Nat.cast_add, Nat.cast_one,
        show -(((k : ℝ) + 1) * x) = -x + (-x) * (k : ℝ) by ring,
        Real.rpow_add hp_pos, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    simp_rw [hterm_k, tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le (-x))
      (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))]
    rw [Real.rpow_neg hp_pos.le]
    field_simp [(Real.rpow_pos_of_pos hp_pos x).ne',
      (by linarith [Real.one_lt_rpow hp (by linarith : 0 < x)] : (p : ℝ) ^ x - 1 ≠ 0),
      (by linarith [Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith : -x < 0)] :
        1 - (p : ℝ) ^ (-x) ≠ 0)]
  linarith [hL_re, hL_series, hprime_pow.trans (tsum_congr hgeom)]

end

private lemma differentiable_one_sub_nthPrime_rpow (n : ℕ) :
    Differentiable ℝ (fun x : ℝ ↦ 1 - (Nat.nth Nat.Prime n : ℝ) ^ (-x)) := fun x ↦
  (HasDerivAt.const_rpow (nth_prime_cast_pos n) (hasDerivAt_neg x)).differentiableAt.const_sub 1

private lemma deriv_one_sub_nthPrime_rpow_div (n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ 1 - (Nat.nth Nat.Prime n : ℝ) ^ (-t)) x /
      (1 - (Nat.nth Nat.Prime n : ℝ) ^ (-x)) =
      Real.log (Nat.nth Nat.Prime n : ℝ) / ((Nat.nth Nat.Prime n : ℝ) ^ x - 1) := by
  let p : ℝ := Nat.nth Nat.Prime n
  have hp1 : 1 < p := one_lt_nth_prime_cast n; have hp_pos : 0 < p := by linarith
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - p ^ (-t)) (Real.log p * p ^ (-x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub
      (HasDerivAt.const_rpow hp_pos (hasDerivAt_neg x))).congr_deriv (by ring)
  rw [hd.deriv, Real.rpow_neg hp_pos.le]
  have hpx_ne : p ^ x ≠ 0 := (Real.rpow_pos_of_pos hp_pos x).ne'
  have h1m : 1 - (p ^ x)⁻¹ = (p ^ x - 1) / p ^ x := by rw [sub_div, div_self hpx_ne, one_div]
  rw [h1m]
  dsimp only [p] at hpx_ne ⊢
  field_simp [hpx_ne]

public section

/-- Differentiability of `sievedZetaReal m` at every $x > 1$. -/
theorem differentiableAt_sievedZetaReal (m : ℕ) {x : ℝ} (hx : 1 < x) :
    DifferentiableAt ℝ (sievedZetaReal m) x := by
  induction m with
  | zero =>
    rw [show sievedZetaReal 0 = zetaReal from funext sievedZetaReal_zero]
    exact differentiableAt_zetaReal hx
  | succ m ih =>
    rw [show sievedZetaReal (m + 1) = fun t ↦ (1 - (Nat.nth Nat.Prime m : ℝ) ^ (-t)) *
      sievedZetaReal m t from funext fun t ↦ sievedZetaReal_succ m t]
    exact (differentiable_one_sub_nthPrime_rpow m x).mul ih

end

private noncomputable def nthPrimeEquiv : ℕ ≃ Nat.Primes where
  toFun n := ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n⟩
  invFun p := Nat.count Nat.Prime p.1
  left_inv n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  right_inv p := Subtype.ext (Nat.nth_count p.2)

public section

/-- Summability of $\sum_{n=0}^\infty \frac{\log p_{m+n}}{p_{m+n}^x - 1}$ for $x > 1$. -/
theorem summable_log_nthPrime_div_rpow_sub_one (m : ℕ) {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ ↦
      Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) := by
  obtain ⟨δ, hδ0, hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 + δ < x := ⟨(x - 1) / 2, by linarith, by linarith⟩
  have hsum_base := ((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < x - δ)).comp_injective
    (add_left_injective 1)).mul_left (2 / δ)
  refine hsum_base.of_nonneg_of_le (fun n ↦ div_nonneg
    (Real.log_nonneg (one_lt_nth_prime_cast (m + n)).le)
    (nth_prime_rpow_sub_one_pos (m + n) (by linarith)).le) (fun n ↦ ?_)
  let p : ℝ := Nat.nth Nat.Prime (m + n)
  have hp2 : (2 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast nth_prime_two_le (m + n)
  have hp_pos : 0 < p := by linarith
  have h2x : (2 : ℝ) ≤ (2 : ℝ) ^ x := by
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpx : (2 : ℝ) ≤ p ^ x :=
    h2x.trans (Real.rpow_le_rpow (by norm_num) hp2 (by linarith : 0 ≤ x))
  have hpδ : (0 : ℝ) < p ^ δ := Real.rpow_pos_of_pos hp_pos δ
  have hlog : Real.log p ≤ p ^ δ / δ := by
    have h1 := Real.log_le_sub_one_of_pos hpδ; rw [Real.log_rpow hp_pos] at h1
    rw [le_div_iff₀ hδ0]; linarith
  have hterm : Real.log p / (p ^ x - 1) ≤ (2 / δ) * (1 / p ^ (x - δ)) := by
    have h1 : Real.log p / (p ^ x - 1) ≤ (p ^ δ / δ) / ((1 / 2) * p ^ x) :=
      (div_le_div_of_nonneg_right hlog (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    rw [Real.rpow_sub hp_pos]
    have hident : (p ^ δ / δ) / ((1 / 2) * p ^ x) = (2 / δ) * (1 / (p ^ x / p ^ δ)) := by
      field_simp [hδ0.ne', (Real.rpow_pos_of_pos hp_pos x).ne', hpδ.ne']
    linarith [h1, hident]
  have hnp : ((n + 1 : ℕ) : ℝ) ≤ p := by
    have := nth_prime_ge_add_two (m + n); dsimp only [p]; exact_mod_cast (by omega)
  exact hterm.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow (by positivity) hnp (by linarith : 0 ≤ x - δ))) (by positivity))

/-- Logarithmic derivative of `sievedZetaReal m` for $x > 1$:
$\frac{\zeta_m'(x)}{\zeta_m(x)} = -\sum_{n=0}^\infty \frac{\log p_{m+n}}{p_{m+n}^x - 1}$. -/
theorem deriv_sievedZetaReal_div {m : ℕ} {x : ℝ} (hx : 1 < x) :
    deriv (sievedZetaReal m) x / sievedZetaReal m x =
      -∑' n : ℕ,
        Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1) := by
  induction m with
  | zero =>
    rw [congrArg (deriv · x) (funext sievedZetaReal_zero), sievedZetaReal_zero,
      deriv_zetaReal_div_zetaReal hx]; congr 1
    rw [← Equiv.tsum_eq nthPrimeEquiv]
    exact tsum_congr fun n ↦ by rw [Nat.zero_add]; rfl
  | succ m ih =>
    have heq : sievedZetaReal (m + 1) = fun t ↦
        (1 - (Nat.nth Nat.Prime m : ℝ) ^ (-t)) * sievedZetaReal m t :=
      funext fun t ↦ sievedZetaReal_succ m t
    have hv1 : 1 - (Nat.nth Nat.Prime m : ℝ) ^ (-x) ≠ 0 :=
      (one_sub_nthPrime_rpow_neg_pos m hx).ne'
    have hv2 : sievedZetaReal m x ≠ 0 := (sievedZetaReal_pos hx).ne'
    conv_lhs => arg 1; rw [heq, deriv_fun_mul (differentiable_one_sub_nthPrime_rpow m x)
      (differentiableAt_sievedZetaReal m hx)]
    rw [sievedZetaReal_succ]
    have hsplit : deriv (fun t : ℝ ↦ 1 - (Nat.nth Nat.Prime m : ℝ) ^ (-t)) x *
        sievedZetaReal m x + (1 - (Nat.nth Nat.Prime m : ℝ) ^ (-x)) *
        deriv (sievedZetaReal m) x =
        (deriv (fun t : ℝ ↦ 1 - (Nat.nth Nat.Prime m : ℝ) ^ (-t)) x /
          (1 - (Nat.nth Nat.Prime m : ℝ) ^ (-x)) +
          deriv (sievedZetaReal m) x / sievedZetaReal m x) *
          ((1 - (Nat.nth Nat.Prime m : ℝ) ^ (-x)) * sievedZetaReal m x) := by field_simp [hv1, hv2]
    rw [hsplit, mul_div_cancel_right₀ _ (mul_ne_zero hv1 hv2),
      deriv_one_sub_nthPrime_rpow_div m x, ih,
      (summable_log_nthPrime_div_rpow_sub_one m hx).tsum_eq_zero_add]
    simp only [Nat.add_zero]
    rw [tsum_congr fun n ↦ by rw [show m + (n + 1) = m + 1 + n by omega]]; ring

end

private lemma sievedZetaReal_sub_succ_eq (k : ℕ) {x : ℝ} (hx : 1 < x) :
    sievedZetaReal k x - sievedZetaReal (k + 1) x =
      sievedZetaReal (k + 1) x / ((Nat.nth Nat.Prime k : ℝ) ^ x - 1) := by
  rw [sievedZetaReal_succ, Real.rpow_neg (Nat.cast_nonneg _)]
  field_simp [(Real.rpow_pos_of_pos (nth_prime_cast_pos k) x).ne',
    (nth_prime_rpow_sub_one_pos k (by linarith)).ne']; ring

private lemma tendsto_sievedZetaReal_shift_atTop (m : ℕ) {x : ℝ} (hx : 1 < x) :
    Filter.Tendsto (fun N : ℕ ↦ sievedZetaReal (m + N) x) Filter.atTop (nhds 1) := by
  have hsum_zeta := Real.summable_one_div_nat_rpow.mpr hx
  have htail : Filter.Tendsto (fun N : ℕ ↦ ∑' d : ℕ, if N < d then 1 / (d : ℝ) ^ x else 0)
      Filter.atTop (nhds 0) := by
    rw [show nhds (0 : ℝ) = nhds (∑' _ : ℕ, (0 : ℝ)) by simp]
    refine tendsto_tsum_of_dominated_convergence hsum_zeta (fun d ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (d + 1)] with N hN
      rw [ite_eq_right_iff.mpr (by omega)]
    · filter_upwards with N d; rw [Real.norm_eq_abs]; split_ifs
      · exact (abs_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))).le
      · rw [abs_zero]; exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add htail)
    (fun N ↦ (one_lt_sievedZetaReal hx).le) (fun N ↦ ?_)
  rw [sievedZetaReal_eq_tsum (m + N) hx]
  have h1_sum : HasSum (fun d : ℕ ↦ if d = 1 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 1 (1 : ℝ)
  have htail_sum : Summable (fun d : ℕ ↦ if N < d then 1 / (d : ℝ) ^ x else 0) :=
    hsum_zeta.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by
        split_ifs
        · exact le_rfl
        · exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc (∑' d : ℕ, if (∀ n ∈ Finset.range (m + N), ¬ Nat.nth Nat.Prime n ∣ d) ∧ d ≠ 0 then
          1 / (d : ℝ) ^ x else 0)
    _ ≤ ∑' d : ℕ, ((if d = 1 then (1 : ℝ) else 0) + (if N < d then 1 / (d : ℝ) ^ x else 0)) := by
        refine (hasSum_sievedZetaReal (m + N) hx).summable.tsum_le_tsum (fun d ↦ ?_)
          (h1_sum.summable.add htail_sum)
        by_cases hd : (∀ n ∈ Finset.range (m + N), ¬ Nat.nth Nat.Prime n ∣ d) ∧ d ≠ 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
          by_cases h1d : d = 1
          · subst h1d; simp only [Nat.cast_one, Real.one_rpow, div_one, ↓reduceIte]
            split_ifs <;> linarith
          · have hNd : N < d := by
              have h1 := nthPrime_le_of_not_dvd_lt hd.1 (by have := hd.2; omega)
              have h2 := nth_prime_ge_add_two (m + N); omega
            simp only [h1d, hNd, ↓reduceIte]; linarith
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
          by_cases h1d : d = 1 <;> by_cases hNd : N < d <;>
            simp only [h1d, hNd, ↓reduceIte] <;> positivity
    _ = (∑' d : ℕ, if d = 1 then (1 : ℝ) else 0) +
          ∑' d : ℕ, if N < d then 1 / (d : ℝ) ^ x else 0 := h1_sum.summable.tsum_add htail_sum
    _ = 1 + ∑' d : ℕ, if N < d then 1 / (d : ℝ) ^ x else 0 := by rw [h1_sum.tsum_eq]

private lemma hasSum_diff_atTop_zero {g : ℕ → ℝ} (hant : Antitone g)
    (hlim : Filter.Tendsto g Filter.atTop (nhds 0)) : HasSum (fun n ↦ g n - g (n + 1)) (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (hant (Nat.le_add_right n 1)))]
  simp_rw [Finset.sum_range_sub' g]; simpa using tendsto_const_nhds.sub hlim

private lemma hasSum_inv_sub_inv_step {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    HasSum (fun n : ℕ ↦ 1 / (a + c * (n : ℝ)) - 1 / (a + c * ((n + 1 : ℕ) : ℝ)))
      (1 / a) := by
  have h := hasSum_diff_atTop_zero
    (fun m n hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr))
    (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left Filter.atTop a
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)))
  simpa using h

private lemma inv_pred_sub_inv_nonneg {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) :=
  sub_nonneg.mpr (one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : d - 1 ≤ d)))

private lemma rpow_sub_two_mul_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a ^ (x - 2) * a ^ 2 = a ^ x := by
  rw [show a ^ (2 : ℕ) = a ^ (2 : ℝ) by norm_num, ← Real.rpow_add ha, sub_add_cancel]

public section

/-- Telescoping expansion
$\zeta_m(x) - 1 = \sum_{n=0}^\infty \frac{\zeta_{m+n+1}(x)}{p_{m+n}^x - 1}$ for $x > 1$. -/
theorem hasSum_sievedZetaReal_sub_one (m : ℕ) {x : ℝ} (hx : 1 < x) :
    HasSum (fun n : ℕ ↦
      sievedZetaReal (m + n + 1) x / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1))
      (sievedZetaReal m x - 1) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦
    div_nonneg (sievedZetaReal_pos hx).le (nth_prime_rpow_sub_one_pos (m + n) (by linarith)).le)]
  have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      sievedZetaReal (m + n + 1) x / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) =
      sievedZetaReal m x - sievedZetaReal (m + N) x := fun N ↦ by
    have hterm : ∀ n : ℕ,
        sievedZetaReal (m + n + 1) x / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1) =
          sievedZetaReal (m + n) x - sievedZetaReal (m + (n + 1)) x := fun n ↦ by
      rw [show m + (n + 1) = m + n + 1 by omega]; exact (sievedZetaReal_sub_succ_eq (m + n) hx).symm
    simp_rw [hterm]; exact Finset.sum_range_sub' (fun n ↦ sievedZetaReal (m + n) x) N
  simp_rw [hpart]; simpa using tendsto_const_nhds.sub (tendsto_sievedZetaReal_shift_atTop m hx)

/-- Tail upper bound $\zeta_k(x) - 1 \le \frac{1}{p_k^{x-2}(p_k - 1)}$ for all $k \in \mathbb{N}$
and $x \ge 2$. -/
theorem sievedZetaReal_sub_one_le (k : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    sievedZetaReal k x - 1 ≤
      1 / ((Nat.nth Nat.Prime k : ℝ) ^ (x - 2) * ((Nat.nth Nat.Prime k : ℝ) - 1)) := by
  let p := Nat.nth Nat.Prime k; have hp2 : 2 ≤ p := nth_prime_two_le k
  have hsub1 : HasSum (fun d : ℕ ↦
      if (∀ n ∈ Finset.range k, ¬ Nat.nth Nat.Prime n ∣ d) ∧ 1 < d then
        1 / (d : ℝ) ^ x else 0) (sievedZetaReal k x - 1) := by
    refine ((hasSum_sievedZetaReal k (by linarith)).sub
      (hasSum_ite_eq 1 (1 : ℝ))).congr_fun fun d ↦ ?_
    rcases eq_or_ne d 1 with rfl | hd1
    · have h1 : (∀ n ∈ Finset.range k, ¬ Nat.nth Nat.Prime n ∣ 1) ∧ (1 : ℕ) ≠ 0 :=
        ⟨fun n _ ↦ (Nat.prime_nth_prime n).not_dvd_one, one_ne_zero⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (Nat.lt_irrefl 1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_one, Real.one_rpow, div_one, sub_self]
    · simp [hd1, (by omega : 1 < d ↔ d ≠ 0)]
  let g : ℕ → ℝ := fun d ↦
    if p ≤ d then (1 / (p : ℝ) ^ (x - 2)) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) else 0
  have hg_nonneg : ∀ d : ℕ, 0 ≤ g d := fun d ↦ by
    dsimp only [g]; split_ifs with hpd
    · exact mul_nonneg (by positivity) (inv_pred_sub_inv_nonneg (by omega))
    · exact le_rfl
  have hg_sum : Summable g := by
    have hsq : Summable (fun d : ℕ ↦
        if 2 ≤ d then 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) else 0) := by
      refine ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)).mul_left
        2).of_nonneg_of_le
        (fun d ↦ by
          by_cases hd : 2 ≤ d
          · simp only [hd, ↓reduceIte]; exact inv_pred_sub_inv_nonneg hd
          · simp [hd])
        (fun d ↦ ?_)
      split_ifs with hd
      · rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
        rw [div_sub_div _ _ hd1_pos.ne' hd_pos.ne', Real.rpow_two,
          show 2 * (1 / (d : ℝ) ^ 2) = 2 / (d : ℝ) ^ 2 by ring,
          div_le_div_iff₀ (mul_pos hd1_pos hd_pos) (sq_pos_of_pos hd_pos)]; nlinarith
      · positivity
    exact (hsq.mul_left (1 / (p : ℝ) ^ (x - 2))).of_nonneg_of_le hg_nonneg fun d ↦ by
      by_cases hpd : p ≤ d
      · have h2d : 2 ≤ d := by omega
        simp [g, hpd, h2d]
      · by_cases h2d : 2 ≤ d
        · simp only [g, hpd, h2d, ↓reduceIte]
          exact mul_nonneg (by positivity) (inv_pred_sub_inv_nonneg h2d)
        · simp [g, hpd, h2d]
  have hle_tel : sievedZetaReal k x - 1 ≤ ∑' d : ℕ, g d := by
    rw [← hsub1.tsum_eq]; refine hsub1.summable.tsum_le_tsum (fun d ↦ ?_) hg_sum
    dsimp only [g]; split_ifs with hd hpd
    · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow : (p : ℝ) ^ (x - 2) * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ x := by
        rw [← rpow_sub_two_mul_sq hd0 x]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast hpd) (by linarith)) (sq_nonneg _)
      have h1 := one_div_le_one_div_of_le
        (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) (sq_pos_of_pos hd0)) hpow
      rw [← one_div_mul_one_div] at h1
      have h2 : 1 / (d : ℝ) ^ 2 ≤ 1 / (((d - 1 : ℕ) : ℝ)) - 1 / (d : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
          linarith
        rw [div_sub_div _ _ hd1_pos.ne' hd0.ne',
          div_le_div_iff₀ (sq_pos_of_pos hd0) (mul_pos hd1_pos hd0)]; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    · exfalso; exact hpd (nthPrime_le_of_not_dvd_lt hd.1 hd.2)
    · exact mul_nonneg (by positivity) (inv_pred_sub_inv_nonneg (by omega))
    · exact le_rfl
  have htel_val : ∑' d : ℕ, g d = 1 / ((p : ℝ) ^ (x - 2) * ((p : ℝ) - 1)) := by
    rw [← hg_sum.sum_add_tsum_compl (s := Finset.range p),
      Finset.sum_eq_zero fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h
        (not_le.mpr (mem_range_lt hd)), zero_add]
    let e : ℕ ≃ {d : ℕ // d ∈ ((Finset.range p : Set ℕ)ᶜ)} :=
      { toFun := fun n ↦ ⟨p + n, by simp⟩, invFun := fun d ↦ d.1 - p,
        left_inv := fun n ↦ by simp,
        right_inv := fun d ↦ Subtype.ext (Nat.add_sub_of_le (not_lt.mp (by simpa using d.2))) }
    rw [← Equiv.tsum_eq e]
    have hterm_n : ∀ n : ℕ, g (e n) = (1 / (p : ℝ) ^ (x - 2)) *
        (1 / (((p : ℝ) - 1) + 1 * (n : ℝ)) -
          1 / (((p : ℝ) - 1) + 1 * ((n + 1 : ℕ) : ℝ))) := fun n ↦ by
      have he_val : (e n : ℕ) = p + n := rfl
      rw [he_val]; dsimp only [g]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right p n) h),
        Nat.cast_sub (by omega : 1 ≤ p + n)]; push_cast; ring_nf
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    simp_rw [hterm_n, tsum_mul_left, (hasSum_inv_sub_inv_step hp1_pos zero_lt_one).tsum_eq,
      one_div_mul_one_div]
  dsimp only [p] at htel_val; linarith

/-- Uniform upper bound $\zeta_k(x) \le 2$ for all $k \in \mathbb{N}$ and $x \ge 2$. -/
theorem sievedZetaReal_le_two (k : ℕ) {x : ℝ} (hx : 2 ≤ x) : sievedZetaReal k x ≤ 2 := by
  have h1 := sievedZetaReal_sub_one_le k hx
  have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast nth_prime_two_le k
  have hpow1 := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ Nat.nth Nat.Prime k)
    (by linarith : 0 ≤ x - 2)
  have hden : (1 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) ^ (x - 2) * ((Nat.nth Nat.Prime k : ℝ) - 1) := by
    nlinarith
  linarith [div_le_one_of_le₀ hden (by linarith : (0 : ℝ) ≤ _)]

end

end Papers.arxiv_2303_14532
