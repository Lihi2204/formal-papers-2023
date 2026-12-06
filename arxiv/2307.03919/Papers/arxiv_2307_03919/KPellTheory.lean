module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.KPell
public import PaperLib.Data.Int.KPellBinet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.Basic

/-!
# Generalized $k$-Pell Root Bounds, Irreducibility, Height, and Asymptotics

This module formalizes the analytic and algebraic properties of the $k$-generalized Pell sequence
`Int.kPellStdSeq k`, its characteristic polynomial `Int.kPellCharPoly k`, its dominant positive
real root `Int.kPellRoot k`, and its Binet coefficient `Int.kPellBinetCoeff k` from Section 2.1
(and Section 3) of Bibhu Prasad Tripathy and Bijan Kumar Patel, *"Common terms of generalized Pell
and Narayana's cows sequences"* (`arXiv:2307.03919`).

## Main declarations

* `Papers.arxiv_2307_03919.abs_sq_sub_three_mul_add_one_le_norm`,
  `Papers.arxiv_2307_03919.abs_sq_sub_three_mul_add_one_lt_norm`,
  `Papers.arxiv_2307_03919.norm_kPellCharPoly_root_le`,
  `Papers.arxiv_2307_03919.norm_kPellCharPoly_root_lt_one`,
  `Papers.arxiv_2307_03919.irreducible_kPellCharPoly`,
  `Papers.arxiv_2307_03919.irreducible_kPellCharPoly_rat`: unit-disk containment for all
  non-dominant complex roots of $\Psi_k(X)$ and irreducibility of $\Psi_k(X)$ over $\mathbb{Z}$
  and $\mathbb{Q}$ for $k \ge 2$.
* `Papers.arxiv_2307_03919.kPellBinetCoeff_kPellRoot_gt`,
  `Papers.arxiv_2307_03919.kPellBinetCoeff_kPellRoot_lt`,
  `Papers.arxiv_2307_03919.norm_kPellBinetCoeff_lt_one`,
  `Papers.arxiv_2307_03919.lemma_2_1`: dominant Binet coefficient enclosure
  $0.276 < g_k(\gamma) < 0.5$ and unit-disk bound $|g_k(\gamma_i)| < 1$ for conjugate roots.
* `Papers.arxiv_2307_03919.goldenRatio_sq_mul_one_sub_lt_kPellRoot`,
  `Papers.arxiv_2307_03919.kPellRoot_zpow_sub_two_le`,
  `Papers.arxiv_2307_03919.kPellStdSeq_eq_fib`,
  `Papers.arxiv_2307_03919.not_isIntegral_kPellBinetCoeff_two`: dominant root lower bound
  $\varphi^2(1 - \varphi^{-k}) < \gamma(k)$, two-sided power enclosure
  $\gamma^{n-2} \le P_n^{(k)} \le \gamma^{n-1}$, Fibonacci identification
  $P_n^{(k)} = F_{2n-1}$ for $1 \le n \le k + 1$, and non-integrality counterexample
  $\neg \mathrm{IsIntegral}\,\mathbb{Z}\,(g_2(\gamma(2)))$.
* `Papers.arxiv_2307_03919.mahlerMeasure_kPellRoot`,
  `Papers.arxiv_2307_03919.absLogHeight₁_kPellRoot_eq`,
  `Papers.arxiv_2307_03919.absLogHeight₁_kPellRoot_lt`,
  `Papers.arxiv_2307_03919.absLogHeight₁_kPellBinetCoeff_lt`: Mahler measure and absolute
  logarithmic heights $h(\gamma(k)) = (\log \gamma(k)) / k$ and
  $h(g_k(\gamma(k))) < 4k \log \varphi + k \log(k + 1)$.
* `Papers.arxiv_2307_03919.lemma_2_2`: Bravo–Herrera asymptotic estimate
  $g_k(\gamma)\gamma^n = \frac{\varphi^{2n}}{\varphi + 2}(1 + \xi)$ with $|\xi| < 4 / \varphi^{k/2}$
  for $k \ge 30$ and $1 \le n < \varphi^{k/2}$.

## Source correspondence

* `main.tex`:
  - Section 2.1, equations `(2.3)`–`(2.9)` and Lemmas 2.1 & 2.2.
  - Section 3, line 235 (`kPellStdSeq_eq_fib`) and line 279 (`not_isIntegral_kPellBinetCoeff_two`).

## Formalization Notes

* In Section 3.2 (line 279) of `arXiv:2307.03919`, the proof that $\Lambda_1 \ne 0$ asserts that
  $g_k(\gamma)$ is an algebraic integer if $\Lambda_1 = 0$; in fact at $k = 2$,
  $g_2(\gamma(2)) = \sqrt{2} / 4$ has square $1 / 8$ and is not an algebraic integer
  (`not_isIntegral_kPellBinetCoeff_two`).
-/

@[expose] public section

namespace Papers.arxiv_2307_03919

open Finset NumberField Polynomial Real
open scoped IntermediateField

/-! ### 1. Non-dominant root unit-disk containment and irreducibility of `Ψ_k(X)` -/

private lemma norm_sq_quad_sub_real_quad_sq (z : ℂ) :
    ‖z ^ 2 - 3 * z + 1‖ ^ 2 - (‖z‖ ^ 2 - 3 * ‖z‖ + 1) ^ 2 =
      (‖z‖ - z.re) * (6 * (‖z‖ ^ 2 + 1) - 4 * (‖z‖ + z.re)) := by
  set r : ℝ := ‖z‖
  have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have him2 : z.im ^ 2 = r ^ 2 - z.re ^ 2 := by linarith
  have hsplit : z ^ 2 - 3 * z + 1 =
      ((z.re ^ 2 - z.im ^ 2 - 3 * z.re + 1 : ℝ) : ℂ) +
        ((2 * z.re * z.im - 3 * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [sq]; ring
  have him_fac : (2 * z.re * z.im - 3 * z.im) ^ 2 = z.im ^ 2 * (2 * z.re - 3) ^ 2 := by ring
  rw [← Complex.normSq_eq_norm_sq, hsplit, Complex.normSq_add_mul_I, him_fac, him2]
  ring

private lemma six_mul_sq_add_one_sub_four_mul_pos (z : ℂ) :
    0 < 6 * (‖z‖ ^ 2 + 1) - 4 * (‖z‖ + z.re) := by
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hsq : 0 ≤ (‖z‖ - 2 / 3) ^ 2 := sq_nonneg _
  linarith

/-- Elementary algebraic norm inequality for any complex number $z \in \mathbb{C}$:
`|\|z\|^2 - 3\|z\| + 1| \le \|z^2 - 3z + 1\|`. -/
theorem abs_sq_sub_three_mul_add_one_le_norm (z : ℂ) :
    |‖z‖ ^ 2 - 3 * ‖z‖ + 1| ≤ ‖z ^ 2 - 3 * z + 1‖ := by
  have hdiff : 0 ≤ ‖z ^ 2 - 3 * z + 1‖ ^ 2 - (‖z‖ ^ 2 - 3 * ‖z‖ + 1) ^ 2 := by
    rw [norm_sq_quad_sub_real_quad_sq]
    exact mul_nonneg (sub_nonneg.mpr (Complex.re_le_norm z))
      (six_mul_sq_add_one_sub_four_mul_pos z).le
  have hsq : |‖z‖ ^ 2 - 3 * ‖z‖ + 1| ^ 2 ≤ ‖z ^ 2 - 3 * z + 1‖ ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (‖z‖ ^ 2 - 3 * ‖z‖ + 1), norm_nonneg (z ^ 2 - 3 * z + 1)]

/-- Strict algebraic norm inequality whenever $z \in \mathbb{C}$ is not a nonnegative real
number ($z \ne \|z\|$). -/
theorem abs_sq_sub_three_mul_add_one_lt_norm {z : ℂ} (hne : z ≠ (‖z‖ : ℂ)) :
    |‖z‖ ^ 2 - 3 * ‖z‖ + 1| < ‖z ^ 2 - 3 * z + 1‖ := by
  have hre_lt : z.re < ‖z‖ := by
    refine lt_of_le_of_ne (Complex.re_le_norm z) fun heq ↦ hne ?_
    have him2 : z.im ^ 2 = 0 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, ← heq] at h
      nlinarith
    exact Complex.ext heq (sq_eq_zero_iff.mp him2)
  have hdiff : 0 < ‖z ^ 2 - 3 * z + 1‖ ^ 2 - (‖z‖ ^ 2 - 3 * ‖z‖ + 1) ^ 2 := by
    rw [norm_sq_quad_sub_real_quad_sq]
    exact mul_pos (sub_pos.mpr hre_lt) (six_mul_sq_add_one_sub_four_mul_pos z)
  have hsq : |‖z‖ ^ 2 - 3 * ‖z‖ + 1| ^ 2 < ‖z ^ 2 - 3 * z + 1‖ ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (‖z‖ ^ 2 - 3 * ‖z‖ + 1), norm_nonneg (z ^ 2 - 3 * z + 1)]

private lemma aeval_kPellCharPoly_eq_pow_mul_inv_sum_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : 0 < x) :
    aeval x (Int.kPellCharPoly k) =
      x ^ k * (1 - 2 * x⁻¹ - ∑ j ∈ range (k - 1), (x ^ (k - j))⁻¹) := by
  rw [Int.aeval_kPellCharPoly_eq hk, mul_sub, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  · congr 1
    have hk1 : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    calc 2 * x ^ (k - 1) = 2 * x ^ (k - 1) * (x * x⁻¹) := by rw [mul_inv_cancel₀ hx.ne', mul_one]
      _ = x ^ (k - 1) * x * (2 * x⁻¹) := by ring
      _ = x ^ k * (2 * x⁻¹) := by rw [← hk1]
  · refine sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := by have := mem_range.mp hj; omega
    have hpow : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjle]
    rw [hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (k - j) hx.ne'), mul_one]

private lemma aeval_kPellCharPoly_div_pow_strictMono_real {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    aeval x (Int.kPellCharPoly k) / x ^ k < aeval y (Int.kPellCharPoly k) / y ^ k := by
  have hy : 0 < y := hx.trans hxy
  rw [aeval_kPellCharPoly_eq_pow_mul_inv_sum_real hk hx,
    aeval_kPellCharPoly_eq_pow_mul_inv_sum_real hk hy,
    mul_div_cancel_left₀ _ (pow_ne_zero k hx.ne'),
    mul_div_cancel_left₀ _ (pow_ne_zero k hy.ne')]
  have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
  have hsum : ∑ j ∈ range (k - 1), (y ^ (k - j))⁻¹ ≤ ∑ j ∈ range (k - 1), (x ^ (k - j))⁻¹ :=
    sum_le_sum fun j _ ↦ inv_anti₀ (pow_pos hx (k - j)) (pow_le_pow_left₀ hx.le hxy.le (k - j))
  linarith

private lemma lt_kPellRoot_of_aeval_neg {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (heval : aeval x (Int.kPellCharPoly k) < 0) : x < Int.kPellRoot k := by
  by_contra! hle
  have hdiv : aeval x (Int.kPellCharPoly k) / x ^ k < 0 :=
    div_neg_of_neg_of_pos heval (pow_pos hx k)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [Int.aeval_kPellRoot hk, zero_div] at hdiv; exact lt_irrefl 0 hdiv
  · have hmono := aeval_kPellCharPoly_div_pow_strictMono_real
      (by omega : 1 ≤ k) (Int.kPellRoot_pos hk) hlt
    rw [Int.aeval_kPellRoot hk, zero_div] at hmono; linarith

private lemma aeval_ofReal_kPellCharPoly {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    aeval (r : ℂ) (Int.kPellCharPoly k) = ((aeval r (Int.kPellCharPoly k) : ℝ) : ℂ) := by
  rw [Int.aeval_kPellCharPoly_eq hk, Int.aeval_kPellCharPoly_eq hk]; push_cast; rfl

/-- Every complex root $z \in \mathbb{C}$ of $\Psi_k(X)$ ($k \ge 2$) has modulus at most
$\alpha(k)$ (`Int.kPellRoot k`). -/
theorem norm_kPellCharPoly_root_le {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (Int.kPellCharPoly k) = 0) : ‖z‖ ≤ Int.kPellRoot k := by
  by_contra! hlt
  have hr_pos : 0 < ‖z‖ := (Int.kPellRoot_pos hk).trans hlt
  have hzpow : z ^ k = 2 * z ^ (k - 1) + ∑ j ∈ range (k - 1), z ^ j := by
    have h := hz; rw [Int.aeval_kPellCharPoly_eq (by omega), sub_sub] at h; exact sub_eq_zero.mp h
  have hsum_norm : ‖∑ j ∈ range (k - 1), z ^ j‖ ≤ ∑ j ∈ range (k - 1), ‖z‖ ^ j :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ norm_pow z j)
  have htri : ‖z‖ ^ k ≤ 2 * ‖z‖ ^ (k - 1) + ∑ j ∈ range (k - 1), ‖z‖ ^ j := by
    calc ‖z‖ ^ k = ‖z ^ k‖ := (norm_pow z k).symm
      _ = ‖2 * z ^ (k - 1) + ∑ j ∈ range (k - 1), z ^ j‖ := by rw [hzpow]
      _ ≤ ‖2 * z ^ (k - 1)‖ + ‖∑ j ∈ range (k - 1), z ^ j‖ := norm_add_le _ _
      _ ≤ 2 * ‖z‖ ^ (k - 1) + ∑ j ∈ range (k - 1), ‖z‖ ^ j := by
          rw [norm_mul, Complex.norm_ofNat, norm_pow]; linarith
  have heval_le : aeval ‖z‖ (Int.kPellCharPoly k) ≤ 0 := by
    rw [Int.aeval_kPellCharPoly_eq (by omega)]; linarith
  have hmono := aeval_kPellCharPoly_div_pow_strictMono_real
    (by omega : 1 ≤ k) (Int.kPellRoot_pos hk) hlt
  rw [Int.aeval_kPellRoot hk, zero_div] at hmono
  linarith [div_nonpos_of_nonpos_of_nonneg heval_le (pow_pos hr_pos k).le]

/-- Every non-dominant complex root $z \ne \alpha(k)$ of $\Psi_k(X)$ ($k \ge 2$) lies strictly
inside the open unit disk (`‖z‖ < 1`). -/
theorem norm_kPellCharPoly_root_lt_one {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (Int.kPellCharPoly k) = 0) (hne : z ≠ (Int.kPellRoot k : ℂ)) :
    ‖z‖ < 1 := by
  by_contra! hr1
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_le : r ≤ Int.kPellRoot k := norm_kPellCharPoly_root_le hk hz
  have hr_lt_φ2 : r < Real.goldenRatio ^ 2 := hr_le.trans_lt (Int.kPellRoot_lt_goldenRatio_sq hk)
  have hquad_neg : r ^ 2 - 3 * r + 1 < 0 := by
    have hq := Real.goldenRatio_quad_eq_zero
    have hfac : r ^ 2 - 3 * r + 1 =
        (r - Real.goldenRatio ^ 2) * (r - (3 - Real.goldenRatio ^ 2)) := by
      calc r ^ 2 - 3 * r + 1
          = (r - Real.goldenRatio ^ 2) * (r - (3 - Real.goldenRatio ^ 2)) +
              ((Real.goldenRatio ^ 2) ^ 2 - 3 * Real.goldenRatio ^ 2 + 1) := by
            generalize Real.goldenRatio ^ 2 = g; ring
        _ = (r - Real.goldenRatio ^ 2) * (r - (3 - Real.goldenRatio ^ 2)) := by rw [hq, add_zero]
    have hφ1 : 1 < Real.goldenRatio ^ 2 := Real.one_lt_goldenRatio_sq
    rw [hfac]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hr_lt_φ2) (by nlinarith)
  have heval_le : aeval r (Int.kPellCharPoly k) ≤ 0 := by
    rcases eq_or_lt_of_le hr_le with heq | hlt
    · rw [heq, Int.aeval_kPellRoot hk]
    · have hmono := aeval_kPellCharPoly_div_pow_strictMono_real (by omega : 1 ≤ k) hr_pos hlt
      rw [Int.aeval_kPellRoot hk, zero_div] at hmono
      exact (div_neg_iff.mp hmono).resolve_left
        (fun h ↦ absurd h.2 (pow_pos hr_pos k).not_gt) |>.1.le
  have hfact_le : r ^ (k - 1) * (r ^ 2 - 3 * r + 1) + 1 ≤ 0 := by
    rw [← Int.sub_one_mul_aeval_kPellCharPoly_factored hk r]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1) heval_le
  have hreal_prod : 1 ≤ r ^ (k - 1) * |r ^ 2 - 3 * r + 1| := by
    rw [abs_of_neg hquad_neg]; linarith
  have hc_prod : r ^ (k - 1) * ‖z ^ 2 - 3 * z + 1‖ = 1 := by
    have hcz := Int.pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero hk hz
    calc r ^ (k - 1) * ‖z ^ 2 - 3 * z + 1‖
        = ‖z ^ (k - 1)‖ * ‖z ^ 2 - 3 * z + 1‖ := by rw [norm_pow]
      _ = ‖z ^ (k - 1) * (z ^ 2 - 3 * z + 1)‖ := (norm_mul _ _).symm
      _ = 1 := by rw [hcz, norm_neg, norm_one]
  have hpow_pos : 0 < r ^ (k - 1) := pow_pos hr_pos (k - 1)
  have hnorm_le : ‖z ^ 2 - 3 * z + 1‖ ≤ |r ^ 2 - 3 * r + 1| := by nlinarith
  have hz_eq : z = (r : ℂ) := by
    by_contra hne_real
    linarith [abs_sq_sub_three_mul_add_one_lt_norm hne_real]
  have hr_root : aeval r (Int.kPellCharPoly k) = 0 := by
    have hcast := aeval_ofReal_kPellCharPoly (by omega : 1 ≤ k) r
    rw [← hz_eq, hz] at hcast
    exact Complex.ofReal_eq_zero.mp hcast.symm
  exact hne (hz_eq.trans (congrArg Complex.ofReal (Int.kPellRoot_unique hk hr_pos hr_root)))

private lemma multiset_prod_norm (s : Multiset ℂ) : (s.map norm).prod = ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_map_norm_prod_le_one (t : Multiset ℂ) (ht : ∀ w ∈ t, ‖w‖ ≤ 1) :
    (t.map norm).prod ≤ 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have ha := ht a (Multiset.mem_cons_self a t)
    have hrest := ih fun w hw ↦ ht w (Multiset.mem_cons_of_mem hw)
    nlinarith [norm_nonneg a]

private lemma eval_zero_multiset_prod (s : Multiset ℂ) :
    (s.map fun w : ℂ ↦ X - C w).prod.eval 0 = (s.map fun w : ℂ ↦ -w).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma not_dvd_kPellCharPoly_of_natDegree_pos_of_aeval_ne_zero {k : ℕ} (hk : 2 ≤ k)
    {q : ℤ[X]} (hdvd : q ∣ Int.kPellCharPoly k) (hdeg : 1 ≤ q.natDegree)
    (hroot : aeval (Int.kPellRoot k : ℂ) q ≠ 0) : False := by
  have hp_mon : (Int.kPellCharPoly k).Monic := Int.monic_kPellCharPoly k
  have hq_unit : IsUnit q.leadingCoeff :=
    isUnit_of_dvd_one (hp_mon.leadingCoeff ▸ Polynomial.leadingCoeff_dvd_leadingCoeff hdvd)
  obtain ⟨q₀, hdvd₀, hmon₀, hdeg₀, hroot₀⟩ :
      ∃ q₀ : ℤ[X], q₀ ∣ Int.kPellCharPoly k ∧ q₀.Monic ∧ 1 ≤ q₀.natDegree ∧
        aeval (Int.kPellRoot k : ℂ) q₀ ≠ 0 := by
    rcases Int.isUnit_iff.mp hq_unit with hq1 | hq1
    · exact ⟨q, hdvd, hq1, hdeg, hroot⟩
    · exact ⟨-q, neg_dvd.mpr hdvd, by rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hq1,
        neg_neg], by rwa [Polynomial.natDegree_neg], by rwa [map_neg, neg_ne_zero]⟩
  set qC : ℂ[X] := q₀.map (Int.castRingHom ℂ)
  have hqC_mon : qC.Monic := hmon₀.map (Int.castRingHom ℂ)
  have hsplit : qC.Splits := IsAlgClosed.splits qC
  have hcard_pos : 0 < qC.roots.card := by
    rw [← hsplit.natDegree_eq_card_roots]; dsimp [qC]; rw [hmon₀.natDegree_map]; omega
  obtain ⟨w₀, hw₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
  have hw_lt : ∀ w ∈ qC.roots, ‖w‖ < 1 := by
    intro w hw
    have hqw : aeval w q₀ = 0 := by
      have hr : (q₀.map (algebraMap ℤ ℂ)).IsRoot w := (Polynomial.mem_roots hqC_mon.ne_zero).mp hw
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hr
    have hpw : aeval w (Int.kPellCharPoly k) = 0 := by
      obtain ⟨r, hr⟩ := hdvd₀; rw [hr, map_mul, hqw, zero_mul]
    exact norm_kPellCharPoly_root_lt_one hk hpw (by rintro rfl; exact hroot₀ hqw)
  have hprod_lt : (qC.roots.map norm).prod < 1 := by
    rw [← Multiset.cons_erase hw₀, Multiset.map_cons, Multiset.prod_cons]
    have hw0 : ‖w₀‖ < 1 := hw_lt w₀ hw₀
    have ht_le : ((qC.roots.erase w₀).map norm).prod ≤ 1 :=
      multiset_map_norm_prod_le_one (qC.roots.erase w₀)
        fun w hw ↦ (hw_lt w (Multiset.mem_of_mem_erase hw)).le
    nlinarith [norm_nonneg w₀]
  have hnorm0 : ‖qC.eval 0‖ < 1 := by
    have heval0 : qC.eval 0 = (qC.roots.map fun w : ℂ ↦ -w).prod := by
      rw [← eval_zero_multiset_prod]
      exact congrArg (Polynomial.eval 0) (hsplit.eq_prod_roots_of_monic hqC_mon)
    rw [heval0, ← multiset_prod_norm, Multiset.map_map]
    simpa only [Function.comp_def, norm_neg] using hprod_lt
  have hq0_coeff : q₀.coeff 0 = 0 := by
    have hev : qC.eval 0 = ((q₀.coeff 0 : ℤ) : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]; rfl
    rw [hev, Complex.norm_intCast] at hnorm0
    have hlt1 : q₀.coeff 0 < 1 := by exact_mod_cast (abs_lt.mp hnorm0).2
    have hgt1 : -1 < q₀.coeff 0 := by exact_mod_cast (abs_lt.mp hnorm0).1
    omega
  have hp0_coeff : (Int.kPellCharPoly k).coeff 0 = 0 := by
    obtain ⟨r, hr⟩ := hdvd₀; rw [hr, Polynomial.mul_coeff_zero, hq0_coeff, zero_mul]
  have hfact0 := Int.sub_one_mul_aeval_kPellCharPoly_factored hk (0 : ℤ)
  rw [zero_pow (by omega), zero_mul, zero_add] at hfact0
  have haev0 : aeval (0 : ℤ) (Int.kPellCharPoly k) = 0 := by
    simpa [aeval_def, eval₂_at_zero] using hp0_coeff
  rw [haev0, mul_zero] at hfact0
  omega

/-- For $k \ge 2$, the characteristic polynomial $\Psi_k(X)$ (`Int.kPellCharPoly k`) is
irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) :
    Irreducible (Int.kPellCharPoly k) := by
  set p := Int.kPellCharPoly k
  have hp_mon : p.Monic := Int.monic_kPellCharPoly k
  have hp_deg : p.natDegree = k := Int.natDegree_kPellCharPoly k
  have hp_nunit : ¬ IsUnit p := fun hu ↦ by
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hp_nunit, fun a b hab ↦ ?_⟩
  by_contra! hboth
  rcases hboth with ⟨hna, hnb⟩
  have ha_unit_lc : IsUnit a.leadingCoeff :=
    isUnit_of_dvd_one
      (hp_mon.leadingCoeff ▸ hab ▸ Polynomial.leadingCoeff_dvd_leadingCoeff ⟨b, rfl⟩)
  have hb_unit_lc : IsUnit b.leadingCoeff :=
    isUnit_of_dvd_one
      (hp_mon.leadingCoeff ▸ hab ▸ Polynomial.leadingCoeff_dvd_leadingCoeff ⟨a, mul_comm a b⟩)
  have ha_deg : 1 ≤ a.natDegree := by
    by_contra! h0
    have haC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : a.natDegree = 0)
    rw [haC, Polynomial.leadingCoeff_C] at ha_unit_lc
    exact hna (haC ▸ RingHom.isUnit_map C ha_unit_lc)
  have hb_deg : 1 ≤ b.natDegree := by
    by_contra! h0
    have hbC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : b.natDegree = 0)
    rw [hbC, Polynomial.leadingCoeff_C] at hb_unit_lc
    exact hnb (hbC ▸ RingHom.isUnit_map C hb_unit_lc)
  set α : ℂ := (Int.kPellRoot k : ℂ)
  have hα_root : aeval α p = 0 := by
    have hcast := aeval_ofReal_kPellCharPoly (by omega : 1 ≤ k) (Int.kPellRoot k)
    rwa [Int.aeval_kPellRoot hk, Complex.ofReal_zero] at hcast
  have hderiv_ne : aeval α (derivative p) ≠ 0 :=
    Int.aeval_derivative_kPellCharPoly_ne_zero hk hα_root
  by_cases ha_root : aeval α a = 0
  · have hb_root : aeval α b ≠ 0 := by
      intro hbr
      have hderiv_eq : derivative p = derivative a * b + a * derivative b := by
        rw [hab, derivative_mul]
      have h0 : aeval α (derivative p) = 0 := by
        rw [hderiv_eq, map_add, map_mul, map_mul, ha_root, hbr, mul_zero, zero_mul, add_zero]
      exact hderiv_ne h0
    exact not_dvd_kPellCharPoly_of_natDegree_pos_of_aeval_ne_zero hk
      ⟨a, hab.trans (mul_comm a b)⟩ hb_deg hb_root
  · exact not_dvd_kPellCharPoly_of_natDegree_pos_of_aeval_ne_zero hk ⟨b, hab⟩ ha_deg ha_root

/-- For $k \ge 2$, the characteristic polynomial $\Psi_k(X)$ (`Int.kPellCharPoly k`) is
irreducible over $\mathbb{Q}$. -/
theorem irreducible_kPellCharPoly_rat {k : ℕ} (hk : 2 ≤ k) :
    Irreducible ((Int.kPellCharPoly k).map (Int.castRingHom ℚ)) :=
  (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (Int.monic_kPellCharPoly k)).mp
    (irreducible_kPellCharPoly hk)

/-- For $k \ge 2$, the dominant root $\alpha(k)$ (`Int.kPellRoot k`) is an algebraic integer. -/
theorem isIntegral_kPellRoot {k : ℕ} (hk : 2 ≤ k) : IsIntegral ℤ (Int.kPellRoot k) :=
  ⟨Int.kPellCharPoly k, Int.monic_kPellCharPoly k, Int.aeval_kPellRoot hk⟩

/-- For $k \ge 2$, the rational minimal polynomial of `Int.kPellRoot k` is
`(Int.kPellCharPoly k).map (Int.castRingHom ℚ)`. -/
theorem minpoly_rat_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℚ (Int.kPellRoot k) = (Int.kPellCharPoly k).map (Int.castRingHom ℚ) := by
  have haev : aeval (Int.kPellRoot k) ((Int.kPellCharPoly k).map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact Int.aeval_kPellRoot hk
  exact (minpoly.eq_of_irreducible_of_monic (irreducible_kPellCharPoly_rat hk) haev
    ((Int.monic_kPellCharPoly k).map (Int.castRingHom ℚ))).symm

/-- For $k \ge 2$, the integer minimal polynomial of `Int.kPellRoot k` is
`Int.kPellCharPoly k`. -/
theorem minpoly_int_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℤ (Int.kPellRoot k) = Int.kPellCharPoly k := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (isIntegral_kPellRoot hk),
    minpoly_rat_kPellRoot hk]
  rfl

/-! ### 2. Lemma 2.1: Binet coefficient bounds for dominant and conjugate roots -/

/-- For $k \ge 2$, the dominant Binet coefficient satisfies $0.276 < g_k(\alpha(k))$. -/
theorem kPellBinetCoeff_kPellRoot_gt {k : ℕ} (hk : 2 ≤ k) :
    (0.276 : ℝ) < Int.kPellBinetCoeff k (Int.kPellRoot k) :=
  Int.kPellBinetCoeff_kPellRoot_gt hk

/-- For $k \ge 2$, the dominant Binet coefficient satisfies $g_k(\alpha(k)) < 0.5$. -/
theorem kPellBinetCoeff_kPellRoot_lt {k : ℕ} (hk : 2 ≤ k) :
    Int.kPellBinetCoeff k (Int.kPellRoot k) < 0.5 := by
  linarith [Int.kPellBinetCoeff_kPellRoot_lt hk]

private lemma norm_kPellBinetCoeff_eq_two {z : ℂ}
    (hz : aeval z (Int.kPellCharPoly 2) = 0) :
    ‖Int.kPellBinetCoeff 2 z‖ < 1 := by
  have hz2 : z ^ 2 - 2 * z - 1 = 0 := by
    have h := hz; rw [Int.aeval_kPellCharPoly_eq (by norm_num)] at h; simpa using h
  have hsub_sq : (z - 1) ^ 2 = 2 := by linear_combination hz2
  have hden_eq : ((2 : ℂ) + 1) * z ^ 2 - 3 * (2 : ℂ) * z + ((2 : ℂ) - 1) = 4 := by
    linear_combination 3 * hz2
  have hnum_lt : ‖z - 1‖ < 2 := by
    have hsq : ‖z - 1‖ ^ 2 = 2 := by rw [← norm_pow, hsub_sq, Complex.norm_ofNat]
    nlinarith [norm_nonneg (z - 1)]
  rw [Int.kPellBinetCoeff_def]; push_cast; rw [hden_eq, norm_div, Complex.norm_ofNat]; linarith

private lemma norm_kPellBinetCoeff_three {z : ℂ}
    (hz : aeval z (Int.kPellCharPoly 3) = 0) (hne : z ≠ (Int.kPellRoot 3 : ℂ)) :
    ‖Int.kPellBinetCoeff 3 z‖ < 1 := by
  have hk : (2 : ℕ) ≤ 3 := by norm_num
  set γ : ℝ := Int.kPellRoot 3
  have hγ_pos : 0 < γ := Int.kPellRoot_pos hk
  have hγ_gt2 : 2 < γ := Int.two_lt_kPellRoot hk
  have hγ_lt3 : γ < 3 := Int.kPellRoot_lt_three hk
  have hγ_eq : γ ^ 3 - 2 * γ ^ 2 - γ - 1 = 0 := by
    have h := Int.aeval_kPellRoot hk
    rw [Int.aeval_kPellCharPoly_eq (by norm_num)] at h
    simp [Finset.sum_range_succ] at h; linear_combination h
  have hγ_inv : γ ^ 2 - 2 * γ - 1 = γ⁻¹ := by field_simp [hγ_pos.ne']; linarith
  have hz_eq : z ^ 3 - 2 * z ^ 2 - z - 1 = 0 := by
    have h := hz; rw [Int.aeval_kPellCharPoly_eq (by norm_num)] at h
    simp [Finset.sum_range_succ] at h; linear_combination h
  have hfac : (z - (γ : ℂ)) * (z ^ 2 + ((γ : ℂ) - 2) * z + ((γ⁻¹ : ℝ) : ℂ)) = 0 := by
    have hinvC : ((γ⁻¹ : ℝ) : ℂ) = (γ : ℂ) ^ 2 - 2 * (γ : ℂ) - 1 := by
      rw [← hγ_inv]; push_cast; ring
    rw [hinvC]
    have hcalc : (z - (γ : ℂ)) * (z ^ 2 + ((γ : ℂ) - 2) * z + ((γ : ℂ) ^ 2 - 2 * (γ : ℂ) - 1)) =
        (z ^ 3 - 2 * z ^ 2 - z - 1) - ((γ ^ 3 - 2 * γ ^ 2 - γ - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcalc, hz_eq, hγ_eq]; simp
  have hquad : z ^ 2 + ((γ : ℂ) - 2) * z + ((γ⁻¹ : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hre := congr_arg Complex.re hquad
  have him := congr_arg Complex.im hquad
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, sub_zero,
    Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_im] at hre him
  have him_fac : z.im * (2 * z.re + (γ - 2)) = 0 := by linarith
  have hdisc : (γ - 2) ^ 2 - 4 * γ⁻¹ < 0 := by
    have h1 : (γ - 2) ^ 2 < 1 := by nlinarith
    have h2 : (1 : ℝ) < 4 * γ⁻¹ := by rw [mul_comm, inv_mul_eq_div, lt_div_iff₀ hγ_pos]; linarith
    linarith
  have hzim_ne : z.im ≠ 0 := by
    intro h0; rw [h0] at hre
    have hsq : (2 * z.re + (γ - 2)) ^ 2 = (γ - 2) ^ 2 - 4 * γ⁻¹ := by linarith
    nlinarith [sq_nonneg (2 * z.re + (γ - 2))]
  have hlin : 2 * z.re + (γ - 2) = 0 := (mul_eq_zero.mp him_fac).resolve_left hzim_ne
  have hnorm_sq : ‖z‖ ^ 2 = γ⁻¹ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linear_combination -hre + z.re * hlin
  have hzne : z ≠ 0 := Int.ne_zero_of_aeval_kPellCharPoly_eq_zero hk hz
  have hid : z ^ 2 * (((3 : ℂ) + 1) * z ^ 2 - 3 * (3 : ℂ) * z + ((3 : ℂ) - 1)) =
      z ^ 4 - z ^ 2 - 3 := by
    linear_combination 3 * Int.pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero hk hz
  have h2 : ‖z‖ ^ 2 < 1 / 2 := by rw [hnorm_sq, inv_lt_comm₀ hγ_pos (by norm_num)]; linarith
  have h4 : ‖z‖ ^ 4 < 1 / 4 := by nlinarith
  have hden_gt : 2 < ‖z ^ 2‖ * ‖((3 : ℂ) + 1) * z ^ 2 - 3 * (3 : ℂ) * z + ((3 : ℂ) - 1)‖ := by
    rw [← norm_mul, hid]
    have h3 : (3 : ℝ) = ‖(z ^ 4 - z ^ 2 - 3) - (z ^ 4 - z ^ 2)‖ := by
      rw [show (z ^ 4 - z ^ 2 - 3) - (z ^ 4 - z ^ 2) = (-3 : ℂ) by ring, norm_neg,
        Complex.norm_ofNat]
    have htri1 := h3 ▸ norm_sub_le (z ^ 4 - z ^ 2 - 3) (z ^ 4 - z ^ 2)
    have htri2 : ‖z ^ 4 - z ^ 2‖ ≤ ‖z ^ 4‖ + ‖z ^ 2‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow] at htri2; linarith
  have hnum_lt : ‖z ^ 2‖ * ‖z - 1‖ < 2 := by
    rw [norm_pow]
    have htri : ‖z - 1‖ < 2 := by
      have h := norm_sub_le z 1
      have hz1 : ‖z‖ < 1 := norm_kPellCharPoly_root_lt_one hk hz hne
      rw [norm_one] at h; linarith
    nlinarith [norm_nonneg z, norm_nonneg (z - 1)]
  have hz2_pos : 0 < ‖z ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hzne)
  have hlt : ‖z - 1‖ < ‖((3 : ℂ) + 1) * z ^ 2 - 3 * (3 : ℂ) * z + ((3 : ℂ) - 1)‖ :=
    lt_of_mul_lt_mul_left (hnum_lt.trans hden_gt) hz2_pos.le
  rw [Int.kPellBinetCoeff_def]; push_cast; rw [norm_div]
  exact (div_lt_one ((norm_nonneg _).trans_lt hlt)).mpr hlt

/-- **Lemma 2.1**: for every $k \ge 2$ and every non-dominant complex root
$z \ne \alpha(k)$ of $\Psi_k(X)$, the Binet coefficient satisfies $\|g_k(z)\| < 1$. -/
theorem norm_kPellBinetCoeff_lt_one {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (Int.kPellCharPoly k) = 0) (hne : z ≠ (Int.kPellRoot k : ℂ)) :
    ‖Int.kPellBinetCoeff k z‖ < 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact norm_kPellBinetCoeff_eq_two hz
  · rcases eq_or_lt_of_le (by omega : 3 ≤ k) with rfl | hk4
    · exact norm_kPellBinetCoeff_three hz hne
    · have hzne : z ≠ 0 := Int.ne_zero_of_aeval_kPellCharPoly_eq_zero hk hz
      have hnorm_lt : ‖z‖ < 1 := norm_kPellCharPoly_root_lt_one hk hz hne
      have hprod := Int.pow_sub_one_mul_quad_eq_neg_one_of_aeval_kPellCharPoly_eq_zero hk hz
      have hid : z ^ (k - 1) * (((k : ℂ) + 1) * z ^ 2 - 3 * (k : ℂ) * z + ((k : ℂ) - 1)) =
          z ^ (k + 1) - z ^ (k - 1) - (k : ℂ) := by
        have hk1 : z ^ (k + 1) = z ^ (k - 1) * z ^ 2 := by
          rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
        rw [hk1]; linear_combination (k : ℂ) * hprod
      have hden_gt : (2 : ℝ) <
          ‖z ^ (k - 1)‖ * ‖((k : ℂ) + 1) * z ^ 2 - 3 * (k : ℂ) * z + ((k : ℂ) - 1)‖ := by
        rw [← norm_mul, hid]
        have htri1 : (k : ℝ) ≤
            ‖z ^ (k + 1) - z ^ (k - 1) - (k : ℂ)‖ + ‖z ^ (k + 1) - z ^ (k - 1)‖ := by
          simpa using norm_sub_le (z ^ (k + 1) - z ^ (k - 1) - (k : ℂ)) (z ^ (k + 1) - z ^ (k - 1))
        have htri2 : ‖z ^ (k + 1) - z ^ (k - 1)‖ ≤ ‖z ^ (k + 1)‖ + ‖z ^ (k - 1)‖ :=
          norm_sub_le _ _
        rw [norm_pow, norm_pow] at htri2
        have hp1 : ‖z‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg z) hnorm_lt (by omega)
        have hp2 : ‖z‖ ^ (k - 1) < 1 := pow_lt_one₀ (norm_nonneg z) hnorm_lt (by omega)
        have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        linarith
      have hnum_lt : ‖z ^ (k - 1)‖ * ‖z - 1‖ < 2 := by
        rw [norm_pow]
        have hp_le : ‖z‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hnorm_lt.le
        have htri : ‖z - 1‖ < 2 := by have h := norm_sub_le z 1; rw [norm_one] at h; linarith
        nlinarith [norm_nonneg (z - 1)]
      have hzk_pos : 0 < ‖z ^ (k - 1)‖ := norm_pos_iff.mpr (pow_ne_zero (k - 1) hzne)
      have hlt : ‖z - 1‖ < ‖((k : ℂ) + 1) * z ^ 2 - 3 * (k : ℂ) * z + ((k : ℂ) - 1)‖ :=
        lt_of_mul_lt_mul_left (hnum_lt.trans hden_gt) hzk_pos.le
      rw [Int.kPellBinetCoeff_def, norm_div]
      exact (div_lt_one ((norm_nonneg _).trans_lt hlt)).mpr hlt

/-- Combined statement of **Lemma 2.1**: for every $k \ge 2$,
$0.276 < g_k(\alpha(k)) < 0.5$ and $\|g_k(z)\| < 1$ for every non-dominant root $z$ of $\Psi_k(X)$.
-/
theorem lemma_2_1 {k : ℕ} (hk : 2 ≤ k) :
    (0.276 : ℝ) < Int.kPellBinetCoeff k (Int.kPellRoot k) ∧
      Int.kPellBinetCoeff k (Int.kPellRoot k) < 0.5 ∧
      ∀ z : ℂ, aeval z (Int.kPellCharPoly k) = 0 →
        z ≠ (Int.kPellRoot k : ℂ) → ‖Int.kPellBinetCoeff k z‖ < 1 :=
  ⟨kPellBinetCoeff_kPellRoot_gt hk, kPellBinetCoeff_kPellRoot_lt hk,
    fun _ hz hne ↦ norm_kPellBinetCoeff_lt_one hk hz hne⟩

/-! ### 3. Growth inequalities, Fibonacci range, and non-integrality erratum witness -/

private lemma three_halves_lt_goldenRatio : (3 : ℝ) / 2 < Real.goldenRatio := by
  have hsqrt5 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : (5 : ℝ) / 2 < Real.goldenRatio ^ 2 := by rw [Real.goldenRatio_sq_eq]; linarith
  nlinarith [Real.goldenRatio_pos]

private lemma goldenRatio_lt_two : Real.goldenRatio < 2 := by
  have hsqrt5 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.goldenRatio ^ 2 < 3 := by rw [Real.goldenRatio_sq_eq]; linarith
  nlinarith [Real.goldenRatio_pos]

private lemma nat_lt_goldenRatio_pow {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) < Real.goldenRatio ^ k := by
  have hφ_gt := three_halves_lt_goldenRatio
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk3
    · rw [Nat.cast_ofNat, Real.goldenRatio_sq]; linarith
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      have hm : 2 ≤ m := by omega
      have ihm := ih m (by omega) hm
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [pow_succ', Nat.cast_add, Nat.cast_one]
      nlinarith [Real.goldenRatio_pos]

/-- Lower bound $\varphi^2(1 - \varphi^{-k}) < \alpha(k)$ on the dominant root for all $k \ge 2$. -/
theorem goldenRatio_sq_mul_one_sub_lt_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    Real.goldenRatio ^ 2 * (1 - Real.goldenRatio ^ (-(k : ℤ))) < Int.kPellRoot k := by
  set φ : ℝ := Real.goldenRatio
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  set u : ℝ := φ ^ (-(k : ℤ))
  set x : ℝ := φ ^ 2 * (1 - u)
  have hφu2 : φ ^ 2 * u = φ ^ (2 - (k : ℤ)) := by
    dsimp [u]; rw [← zpow_natCast φ 2, ← zpow_add₀ hφ_pos.ne']; rfl
  have hx_eq : x = φ ^ 2 - φ ^ (2 - (k : ℤ)) := by dsimp [x]; rw [mul_sub, mul_one, hφu2]
  have hx_gt_one : 1 < x := by
    have h2k : φ ^ (2 - (k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hφ1.le (by omega)
    have hφ2 : 2 < φ ^ 2 := by rw [Real.goldenRatio_sq]; linarith
    linarith
  have hquad_fac : x ^ 2 - 3 * x + 1 =
      -(φ ^ 2 * u) * (Real.sqrt 5 - φ ^ (2 - (k : ℤ))) := by
    have hq := Real.goldenRatio_quad_eq_zero
    have hdiff : φ ^ 2 - (3 - φ ^ 2) = Real.sqrt 5 := by rw [Real.goldenRatio_sq_eq]; ring
    have h1 : x ^ 2 - 3 * x + 1 = (x - φ ^ 2) * (x - (3 - φ ^ 2)) := by
      calc x ^ 2 - 3 * x + 1
          = (x - φ ^ 2) * (x - (3 - φ ^ 2)) + ((φ ^ 2) ^ 2 - 3 * φ ^ 2 + 1) := by
              generalize φ ^ 2 = g; ring
        _ = (x - φ ^ 2) * (x - (3 - φ ^ 2)) := by rw [hq, add_zero]
    have h2 : x - φ ^ 2 = -(φ ^ 2 * u) := by rw [hx_eq, sub_sub_cancel_left, hφu2]
    have h3 : x - (3 - φ ^ 2) = Real.sqrt 5 - φ ^ (2 - (k : ℤ)) := by
      rw [hx_eq, ← hdiff]; ring
    rw [h1, h2, h3]
  have hpow_mul : x ^ (k - 1) * (φ ^ 2 * u) = φ ^ k * (1 - u) ^ (k - 1) := by
    have hx_pow : x ^ (k - 1) = φ ^ (2 * (k - 1)) * (1 - u) ^ (k - 1) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 (k - 1)]
    have hφ_pow : φ ^ (2 * (k - 1)) * φ ^ 2 * u = φ ^ k := by
      rw [← zpow_natCast φ (2 * (k - 1)), ← zpow_natCast φ 2, ← zpow_add₀ hφ_pos.ne',
        ← zpow_add₀ hφ_pos.ne', ← zpow_natCast φ k]
      congr 1; omega
    calc x ^ (k - 1) * (φ ^ 2 * u)
        = (φ ^ (2 * (k - 1)) * φ ^ 2 * u) * (1 - u) ^ (k - 1) := by rw [hx_pow]; ring
      _ = φ ^ k * (1 - u) ^ (k - 1) := by rw [hφ_pow]
  have hbern : φ ^ k - ((k : ℝ) - 1) ≤ φ ^ k * (1 - u) ^ (k - 1) := by
    have hu_lt1 : u < 1 := zpow_lt_one_of_neg₀ hφ1 (by omega)
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) (k - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ← sub_eq_add_neg] at h1
    have h1' : 1 - ((k : ℝ) - 1) * u ≤ (1 - u) ^ (k - 1) := by linarith
    have h2 : φ ^ k * (1 - ((k : ℝ) - 1) * u) ≤ φ ^ k * (1 - u) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left h1' (pow_pos hφ_pos k).le
    have hφu : φ ^ k * u = 1 := by
      rw [← zpow_natCast φ k, ← zpow_add₀ hφ_pos.ne', add_neg_cancel, zpow_zero]
    have h2' : φ ^ k * (1 - ((k : ℝ) - 1) * u) = φ ^ k - ((k : ℝ) - 1) := by
      linear_combination -((k : ℝ) - 1) * hφu
    linarith
  have h1_lt_left : 1 < φ ^ k * (1 - u) ^ (k - 1) := by
    have hnat := nat_lt_goldenRatio_pow hk; linarith
  have h1_lt_right : 1 < Real.sqrt 5 - φ ^ (2 - (k : ℤ)) := by
    have h2k : φ ^ (2 - (k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hφ1.le (by omega)
    have hsqrt5 : 2 < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hprod_gt : 1 < x ^ (k - 1) * (φ ^ 2 * u) * (Real.sqrt 5 - φ ^ (2 - (k : ℤ))) := by
    rw [hpow_mul]; nlinarith
  have hfact_neg : x ^ (k - 1) * (x ^ 2 - 3 * x + 1) + 1 < 0 := by rw [hquad_fac]; linarith
  have heval_neg : aeval x (Int.kPellCharPoly k) < 0 := by
    have hfact := Int.sub_one_mul_aeval_kPellCharPoly_factored hk x; nlinarith
  exact lt_kPellRoot_of_aeval_neg hk (zero_lt_one.trans hx_gt_one) heval_neg

/-- Two-sided enclosure $\varphi^2(1 - \varphi^{-k}) < \alpha(k) < \varphi^2$ for the dominant
$k$-Pell root (`k ≥ 2`). -/
theorem kPellRoot_bounds {k : ℕ} (hk : 2 ≤ k) :
    Real.goldenRatio ^ 2 * (1 - Real.goldenRatio ^ (-(k : ℤ))) < Int.kPellRoot k ∧
      Int.kPellRoot k < Real.goldenRatio ^ 2 :=
  ⟨goldenRatio_sq_mul_one_sub_lt_kPellRoot hk, Int.kPellRoot_lt_goldenRatio_sq hk⟩

/-- Equation `(2.5)`: for $k \ge 2$ and all $n \in \mathbb{Z}$,
$|P_n^{(k)} - g_k(\alpha(k)) \alpha(k)^n| < 1 / 2$. -/
theorem abs_kPellStdSeq_sub_binet_lt_half {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    |(Int.kPellStdSeq k n : ℝ) -
        Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n| < 1 / 2 :=
  (Int.isKPellSequence_kPellStdSeq k).abs_sub_kPellBinetCoeff_mul_zpow_lt_half hk n

/-- Equation `(2.6)`: decomposition
$P_n^{(k)} = g_k(\alpha(k)) \alpha(k)^n + e_k(n)$ with $|e_k(n)| \le 1 / 2$. -/
theorem kPellBinetError_eq_and_abs_le_half {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (Int.kPellStdSeq k n : ℝ) =
        Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n +
          Int.kPellBinetError k (Int.kPellStdSeq k) n ∧
      |Int.kPellBinetError k (Int.kPellStdSeq k) n| ≤ 1 / 2 := by
  refine ⟨by rw [Int.kPellBinetError_apply]; ring, ?_⟩
  rw [Int.kPellBinetError_apply]
  exact (abs_kPellStdSeq_sub_binet_lt_half hk n).le

/-- Equation `(2.7)`: for all $k \ge 2$ and $n \ge 1$,
$\alpha(k)^{n - 2} \le P_n^{(k)} \le \alpha(k)^{n - 1}$. -/
theorem kPellRoot_zpow_sub_two_le {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 1 ≤ n) :
    Int.kPellRoot k ^ (n - 2) ≤ (Int.kPellStdSeq k n : ℝ) ∧
      (Int.kPellStdSeq k n : ℝ) ≤ Int.kPellRoot k ^ (n - 1) := by
  refine ⟨?_, (Int.isKPellSequence_kPellStdSeq k).le_kPellRoot_zpow_sub_one hk n⟩
  set α : ℝ := Int.kPellRoot k
  have hα1 : 1 < α := Int.one_lt_kPellRoot hk
  have hα_pos : 0 < α := Int.kPellRoot_pos hk
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Int.kPellStdSeq_one, Int.cast_one, show (1 : ℤ) - 2 = -1 by ring, zpow_neg_one]
    exact (inv_lt_one_of_one_lt₀ hα1).le
  · have hpow_ge1 : 1 ≤ α ^ (n - 2) := one_le_zpow₀ hα1.le (by omega)
    have hpow_split : α ^ n = α ^ (n - 2) * α ^ 2 := by
      rw [← zpow_natCast α 2, ← zpow_add₀ hα_pos.ne']; congr 1; omega
    have hbinet := abs_kPellStdSeq_sub_binet_lt_half hk n
    have hlow_binet : Int.kPellBinetCoeff k α * α ^ n - 1 / 2 < (Int.kPellStdSeq k n : ℝ) := by
      linarith [(abs_sub_lt_iff.mp hbinet).2]
    have hsqrt2 : (7 : ℝ) / 5 < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hα_gt : (12 : ℝ) / 5 < α := by linarith [Int.one_add_sqrt_two_le_kPellRoot hk]
    have hα2_gt : (144 : ℝ) / 25 < α ^ 2 := by nlinarith
    have hg_gt : (0.276 : ℝ) < Int.kPellBinetCoeff k α := kPellBinetCoeff_kPellRoot_gt hk
    have hprod_gt : 1 / 2 < Int.kPellBinetCoeff k α * α ^ 2 - 1 := by nlinarith
    have hmul_gt : 1 / 2 < α ^ (n - 2) * (Int.kPellBinetCoeff k α * α ^ 2 - 1) := by nlinarith
    rw [hpow_split] at hlow_binet; linarith

/-- Fibonacci identification in the initial range $1 \le n \le k + 1$:
$P_n^{(k)} = F_{2n - 1}$. -/
theorem kPellStdSeq_eq_fib {k n : ℕ} (hk : 2 ≤ k) (hn1 : 1 ≤ n) (hnk : n ≤ k + 1) :
    Int.kPellStdSeq k n = (Nat.fib (2 * n - 1) : ℤ) := by
  have hP := Int.isKPellSequence_kPellStdSeq k
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · simp [Int.kPellStdSeq_one]
    · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
      · norm_num [Int.kPellStdSeq_two, Nat.fib_add_two]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
        have hm2 : 2 ≤ m := by omega
        have hstep := hP.apply_add_one hk (by omega : 2 ≤ (m : ℤ))
        have hzero : Int.kPellStdSeq k ((m : ℤ) - (k : ℤ)) = 0 :=
          hP.eq_zero_of_nonpos (by omega)
        rw [hzero, sub_zero] at hstep
        have ihm1 := ih m (by omega) (by omega) (by omega)
        have ihm2 := ih (m - 1) (by omega) (by omega) (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
          show ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) by omega, ihm1, ihm2] at hstep
        have h1 : Nat.fib ((2 * m - 1) + 2) =
            Nat.fib (2 * m - 1) + Nat.fib ((2 * m - 1) + 1) := Nat.fib_add_two
        have h2 : Nat.fib ((2 * m - 2) + 2) =
            Nat.fib (2 * m - 2) + Nat.fib ((2 * m - 2) + 1) := Nat.fib_add_two
        have h3 : Nat.fib ((2 * m - 3) + 2) =
            Nat.fib (2 * m - 3) + Nat.fib ((2 * m - 3) + 1) := Nat.fib_add_two
        rw [show (2 * m - 1) + 2 = 2 * (m + 1) - 1 by omega,
          show (2 * m - 1) + 1 = 2 * m by omega] at h1
        rw [show (2 * m - 2) + 2 = 2 * m by omega,
          show (2 * m - 2) + 1 = 2 * m - 1 by omega] at h2
        rw [show (2 * m - 3) + 2 = 2 * m - 1 by omega,
          show (2 * m - 3) + 1 = 2 * m - 2 by omega,
          show 2 * m - 3 = 2 * (m - 1) - 1 by omega] at h3
        have hfibZ : (Nat.fib (2 * (m + 1) - 1) : ℤ) + (Nat.fib (2 * (m - 1) - 1) : ℤ) =
            3 * (Nat.fib (2 * m - 1) : ℤ) := by
          exact_mod_cast (by omega :
            Nat.fib (2 * (m + 1) - 1) + Nat.fib (2 * (m - 1) - 1) = 3 * Nat.fib (2 * m - 1))
        linarith

/-- Erratum counterexample for Section 3.2 (line 279) of `arXiv:2307.03919`:
at $k = 2$, $g_2(\alpha(2)) = \sqrt{2} / 4$ has square $1 / 8$, so it is not an algebraic integer.
-/
theorem not_isIntegral_kPellBinetCoeff_two :
    ¬ IsIntegral ℤ (Int.kPellBinetCoeff 2 (Int.kPellRoot 2)) := by
  intro hint
  set α : ℝ := Int.kPellRoot 2
  have hα2 : α ^ 2 - 2 * α - 1 = 0 := by
    have h := Int.aeval_kPellRoot (by norm_num : 2 ≤ 2)
    rw [Int.aeval_kPellCharPoly_eq (by norm_num)] at h; simpa [α] using h
  have hden_eq : ((2 : ℝ) + 1) * α ^ 2 - 3 * (2 : ℝ) * α + ((2 : ℝ) - 1) = 4 := by
    linear_combination 3 * hα2
  have hc_eq : Int.kPellBinetCoeff 2 α = (α - 1) / 4 := by
    rw [Int.kPellBinetCoeff_def]; push_cast; rw [hden_eq]
  have hc_sq : Int.kPellBinetCoeff 2 α ^ 2 = ((1 / 8 : ℚ) : ℝ) := by
    rw [hc_eq]
    have hsub : (α - 1) ^ 2 = 2 := by linear_combination hα2
    calc ((α - 1) / 4) ^ 2 = (α - 1) ^ 2 / 16 := by ring
      _ = 2 / 16 := by rw [hsub]
      _ = ((1 / 8 : ℚ) : ℝ) := by norm_num
  have hint_sq : IsIntegral ℤ ((1 / 8 : ℚ) : ℝ) := by rw [← hc_sq]; exact hint.pow 2
  have hint_rat : IsIntegral ℤ (1 / 8 : ℚ) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)).mp hint_sq
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
  have hz_eq : (z : ℚ) = 1 / 8 := by simpa using hz
  have hz_int : (8 : ℤ) * z = 1 := by
    exact_mod_cast (show (8 : ℚ) * (z : ℚ) = 1 by rw [hz_eq]; ring)
  omega

/-! ### 4. Logarithmic heights of `α(k)` and `g_k(α(k))` -/

/-- For $k \ge 2$, the Mahler measure of the dominant root $\alpha(k)$ equals $\alpha(k)$. -/
theorem mahlerMeasure_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.mahlerMeasure (Int.kPellRoot k) = Int.kPellRoot k := by
  set α : ℝ := Int.kPellRoot k
  have hint : IsIntegral ℤ α := isIntegral_kPellRoot hk
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
    TauCeti.primitiveMinpoly_eq_minpoly_int hint, minpoly_int_kPellRoot hk,
    (Int.monic_kPellCharPoly k).leadingCoeff, Int.cast_one, one_mul]
  have haroots : (minpoly ℚ α).aroots ℂ = ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).roots := by
    rw [minpoly_rat_kPellRoot hk, Polynomial.aroots_def, Polynomial.map_map]; rfl
  set s : Multiset ℂ := ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).roots
  have hs_nodup : s.Nodup := Int.nodup_roots_map_complex_kPellCharPoly hk
  have hpC_mon : ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).Monic :=
    (Int.monic_kPellCharPoly k).map (algebraMap ℤ ℂ)
  have hα_mem : (α : ℂ) ∈ s := by
    rw [Polynomial.mem_roots hpC_mon.ne_zero, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap]
    have hcast := aeval_ofReal_kPellCharPoly (by omega : 1 ≤ k) α
    rwa [Int.aeval_kPellRoot hk, Complex.ofReal_zero] at hcast
  have herase_prod : ((s.erase (α : ℂ)).map fun w : ℂ ↦ max 1 ‖w‖).prod = 1 := by
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    have hw_ne : w ≠ (α : ℂ) := fun heq ↦ Multiset.Nodup.notMem_erase hs_nodup (heq ▸ hw)
    have hw_root : aeval w (Int.kPellCharPoly k) = 0 := by
      have hr := (Polynomial.mem_roots hpC_mon.ne_zero).mp (Multiset.mem_of_mem_erase hw)
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hr
    exact max_eq_left (norm_kPellCharPoly_root_lt_one hk hw_root hw_ne).le
  rw [haroots, ← Multiset.cons_erase hα_mem, Multiset.map_cons, Multiset.prod_cons, herase_prod,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (Int.kPellRoot_pos hk).le]
  exact max_eq_right (Int.one_lt_kPellRoot hk).le

/-- Exact absolute logarithmic height of the dominant root $\alpha(k)$ for $k \ge 2$:
$h(\alpha(k)) = \frac{\log \alpha(k)}{k}$. -/
theorem absLogHeight₁_kPellRoot_eq {k : ℕ} (hk : 2 ≤ k) :
    absLogHeight₁ (Int.kPellRoot k) = Real.log (Int.kPellRoot k) / (k : ℝ) := by
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (Int.kPellRoot k)
  rw [mahlerMeasure_kPellRoot hk, minpoly_rat_kPellRoot hk,
    (Int.monic_kPellCharPoly k).natDegree_map, Int.natDegree_kPellCharPoly k] at hlog
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]; linarith

/-- Upper bound $h(\alpha(k)) < \frac{2 \log \varphi}{k}$ on the absolute logarithmic height of
$\alpha(k)$ for $k \ge 2$. -/
theorem absLogHeight₁_kPellRoot_lt {k : ℕ} (hk : 2 ≤ k) :
    absLogHeight₁ (Int.kPellRoot k) < 2 * Real.log Real.goldenRatio / (k : ℝ) := by
  rw [absLogHeight₁_kPellRoot_eq hk]
  have hlog_lt : Real.log (Int.kPellRoot k) < 2 * Real.log Real.goldenRatio := by
    have hlt := Real.log_lt_log (Int.kPellRoot_pos hk) (Int.kPellRoot_lt_goldenRatio_sq hk)
    rwa [Real.log_pow, Nat.cast_ofNat] at hlt
  exact div_lt_div_of_pos_right hlog_lt (by positivity)

/-- Equation `(2.8)`: for all $k \ge 2$, the absolute logarithmic height of
$g_k(\alpha(k))$ satisfies
$h(g_k(\alpha(k))) < 4k \log \varphi + k \log(k + 1)$. -/
theorem absLogHeight₁_kPellBinetCoeff_lt {k : ℕ} (hk : 2 ≤ k) :
    absLogHeight₁ (Int.kPellBinetCoeff k (Int.kPellRoot k)) <
      4 * (k : ℝ) * Real.log Real.goldenRatio + (k : ℝ) * Real.log ((k : ℝ) + 1) := by
  set α : ℝ := Int.kPellRoot k
  have hint_rat : IsIntegral ℚ α := (isIntegral_kPellRoot hk).tower_top
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint_rat
  have : NumberField ℚ⟮α⟯ := {}
  set αK : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
  have hαK_coe : algebraMap ℚ⟮α⟯ ℝ αK = α := IntermediateField.AdjoinSimple.algebraMap_gen ℚ α
  have hαK_int : IsIntegral ℤ αK := by
    rw [← isIntegral_algebraMap_iff (R := ℤ) (A := ℚ⟮α⟯) (B := ℝ)]
    simpa [hαK_coe] using isIntegral_kPellRoot hk
  set uK : ℚ⟮α⟯ := αK - 1
  set vK : ℚ⟮α⟯ := ((k : ℚ⟮α⟯) + 1) * αK ^ 2 - 3 * (k : ℚ⟮α⟯) * αK + ((k : ℚ⟮α⟯) - 1)
  have hk_int : IsIntegral ℤ (k : ℚ⟮α⟯) := isIntegral_natCast k
  have h3_int : IsIntegral ℤ ((3 : ℕ) : ℚ⟮α⟯) := isIntegral_natCast 3
  set uO : 𝓞 ℚ⟮α⟯ := ⟨uK, hαK_int.sub isIntegral_one⟩
  set vO : 𝓞 ℚ⟮α⟯ := ⟨vK, (((hk_int.add isIntegral_one).mul (hαK_int.pow 2)).sub
    ((h3_int.mul hk_int).mul hαK_int)).add (hk_int.sub isIntegral_one)⟩
  have huK_coe : algebraMap ℚ⟮α⟯ ℝ uK = α - 1 := by simp only [uK, map_sub, map_one, hαK_coe]
  have hvK_coe : algebraMap ℚ⟮α⟯ ℝ vK =
      ((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1) := by
    simp only [vK, map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one, hαK_coe]
  have hvK_ne : vK ≠ 0 := by
    intro h0
    have hR : algebraMap ℚ⟮α⟯ ℝ vK = 0 := by rw [h0, map_zero]
    rw [hvK_coe] at hR
    have hpos : 0 < Int.kPellBinetCoeff k α := Int.kPellBinetCoeff_kPellRoot_pos hk
    rw [Int.kPellBinetCoeff_def, hR, div_zero] at hpos; exact lt_irrefl 0 hpos
  have hy_ne : ![uO, vO] ≠ 0 := fun h0 ↦ hvK_ne (congr_arg Subtype.val (congr_fun h0 1))
  set C : ℝ := 5 * ((k : ℝ) + 1) * Real.goldenRatio ^ 4
  have hC_nonneg : 0 ≤ C := by positivity [Real.goldenRatio_pos]
  have hαK_root : aeval αK (Int.kPellCharPoly k) = 0 := by
    apply (algebraMap ℚ⟮α⟯ ℝ).injective
    rw [map_zero, Int.aeval_kPellCharPoly_eq (by omega)]
    simp only [map_sub, map_mul, map_pow, map_sum, map_ofNat, hαK_coe]
    have h := Int.aeval_kPellRoot hk; rwa [Int.aeval_kPellCharPoly_eq (by omega)] at h
  have hplace : ∀ (i : Fin 2) (w : InfinitePlace ℚ⟮α⟯), w (![uO, vO] i) ≤ C := by
    intro i w
    rw [← InfinitePlace.norm_embedding_eq]
    set φ : ℚ⟮α⟯ →+* ℂ := w.embedding
    have hφ_root : aeval (φ αK) (Int.kPellCharPoly k) = 0 := by
      have h := congr_arg φ hαK_root; rw [map_zero] at h
      rw [Int.aeval_kPellCharPoly_eq (by omega : 1 ≤ k)] at h ⊢
      simpa only [map_sub, map_mul, map_pow, map_sum, map_ofNat] using h
    have hnorm_α : ‖φ αK‖ ≤ Real.goldenRatio ^ 2 := by
      by_cases heq : φ αK = (α : ℂ)
      · rw [heq, Complex.norm_real, Real.norm_of_nonneg (Int.kPellRoot_pos hk).le]
        exact (Int.kPellRoot_lt_goldenRatio_sq hk).le
      · exact (norm_kPellCharPoly_root_lt_one hk hφ_root heq).le.trans
          Real.one_lt_goldenRatio_sq.le
    have hφ_pos : 1 < Real.goldenRatio ^ 2 := Real.one_lt_goldenRatio_sq
    have hφ4 : Real.goldenRatio ^ 2 ≤ Real.goldenRatio ^ 4 := by
      calc Real.goldenRatio ^ 2 ≤ (Real.goldenRatio ^ 2) ^ 2 :=
            le_self_pow₀ hφ_pos.le (by norm_num)
        _ = Real.goldenRatio ^ 4 := by ring
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h5k : (15 : ℝ) ≤ 5 * ((k : ℝ) + 1) := by linarith
    fin_cases i
    · change ‖φ uK‖ ≤ C
      rw [show φ uK = φ αK - 1 by simp only [uK, map_sub, map_one]]
      have htri : ‖φ αK - 1‖ ≤ ‖φ αK‖ + 1 := by simpa using norm_sub_le (φ αK) 1
      have hle : Real.goldenRatio ^ 2 + 1 ≤ C := by dsimp [C]; nlinarith
      linarith
    · change ‖φ vK‖ ≤ C
      rw [show φ vK = ((k : ℂ) + 1) * φ αK ^ 2 - 3 * (k : ℂ) * φ αK + ((k : ℂ) - 1) by
        simp only [vK, map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one]]
      have h1 := norm_add_le (((k : ℂ) + 1) * φ αK ^ 2 - 3 * (k : ℂ) * φ αK) ((k : ℂ) - 1)
      have h2 := norm_sub_le (((k : ℂ) + 1) * φ αK ^ 2) (3 * (k : ℂ) * φ αK)
      have hn1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
        rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hn2 : ‖3 * (k : ℂ)‖ = 3 * (k : ℝ) := by
        rw [show 3 * (k : ℂ) = ((3 * (k : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hn3 : ‖(k : ℂ) - 1‖ = (k : ℝ) - 1 := by
        rw [show (k : ℂ) - 1 = (((k : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [norm_mul, norm_pow, hn1, norm_mul, hn2] at h2; rw [hn3] at h1
      have hsq : ‖φ αK‖ ^ 2 ≤ Real.goldenRatio ^ 4 := by
        calc ‖φ αK‖ ^ 2 ≤ (Real.goldenRatio ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_α 2
          _ = Real.goldenRatio ^ 4 := by ring
      have hpoly_le : ((k : ℝ) + 1) * ‖φ αK‖ ^ 2 + 3 * (k : ℝ) * ‖φ αK‖ + ((k : ℝ) - 1) ≤
          ((k : ℝ) + 1) * Real.goldenRatio ^ 4 +
            3 * (k : ℝ) * Real.goldenRatio ^ 2 + ((k : ℝ) - 1) := by
        nlinarith [norm_nonneg (φ αK)]
      have hC_ge : ((k : ℝ) + 1) * Real.goldenRatio ^ 4 +
          3 * (k : ℝ) * Real.goldenRatio ^ 2 + ((k : ℝ) - 1) ≤ C := by dsimp [C]; nlinarith
      linarith
  have hmulH := mulHeight_le_pow_finrank_of_forall_le hy_ne hplace
  have hdivH : Height.mulHeight₁ (uK / vK) ≤ C ^ Module.finrank ℚ ℚ⟮α⟯ := by
    have h := Height.mulHeight₁_div_le_mulHeight (fun i : Fin 2 ↦ (![uO, vO] i : ℚ⟮α⟯)) 0 1
    change Height.mulHeight₁ (uK / vK) ≤ _ at h; exact h.trans hmulH
  have hcoe_div : algebraMap ℚ⟮α⟯ ℝ (uK / vK) = Int.kPellBinetCoeff k α := by
    rw [map_div₀, huK_coe, hvK_coe, Int.kPellBinetCoeff_def]
  have habsM : absMulHeight₁ (Int.kPellBinetCoeff k α) ≤ C := by
    rw [← hcoe_div, absMulHeight₁_map, absMulHeight₁_eq_rpow]
    calc Height.mulHeight₁ (uK / vK) ^ (Module.finrank ℚ ℚ⟮α⟯ : ℝ)⁻¹
        ≤ (C ^ Module.finrank ℚ ℚ⟮α⟯) ^ (Module.finrank ℚ ℚ⟮α⟯ : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Height.mulHeight₁_nonneg _) hdivH (by positivity)
      _ = C := Real.pow_rpow_inv_natCast hC_nonneg Module.finrank_pos.ne'
  have habsM_pos : 0 < absMulHeight₁ (Int.kPellBinetCoeff k α) := by
    rw [← hcoe_div, absMulHeight₁_map, absMulHeight₁_eq_rpow]
    exact Real.rpow_pos_of_pos (Height.mulHeight₁_pos _) _
  have hlog_le : absLogHeight₁ (Int.kPellBinetCoeff k α) ≤ Real.log C := by
    rw [absLogHeight₁]; exact Real.log_le_log habsM_pos habsM
  have hC_lt : C < ((k : ℝ) + 1) ^ k * Real.goldenRatio ^ (4 * k) := by
    have hφ4_gt : (5 : ℝ) < Real.goldenRatio ^ 4 := by
      linarith [pow_lt_pow_left₀ three_halves_lt_goldenRatio (by norm_num) (by norm_num : 4 ≠ 0)]
    have hk1_ge : (3 : ℝ) ≤ ((k : ℝ) + 1) ^ (k - 1) := by
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ ((k : ℝ) + 1) ^ (k - 1) := pow_le_pow_left₀ (by norm_num) (by linarith) (k - 1)
    have hφ4_pow : Real.goldenRatio ^ 4 ≤ (Real.goldenRatio ^ 4) ^ (k - 1) :=
      le_self_pow₀ (by linarith) (by omega)
    have h5_lt : (5 : ℝ) < ((k : ℝ) + 1) ^ (k - 1) * (Real.goldenRatio ^ 4) ^ (k - 1) := by
      linarith [mul_le_mul hk1_ge (hφ4_gt.le.trans hφ4_pow) (by norm_num) (by positivity)]
    calc C = 5 * (((k : ℝ) + 1) * Real.goldenRatio ^ 4) := by dsimp [C]; ring
      _ < (((k : ℝ) + 1) ^ (k - 1) * (Real.goldenRatio ^ 4) ^ (k - 1)) *
            (((k : ℝ) + 1) * Real.goldenRatio ^ 4) :=
          mul_lt_mul_of_pos_right h5_lt (by positivity [Real.goldenRatio_pos])
      _ = (((k : ℝ) + 1) ^ (k - 1) * ((k : ℝ) + 1)) *
            ((Real.goldenRatio ^ 4) ^ (k - 1) * Real.goldenRatio ^ 4) := by ring
      _ = ((k : ℝ) + 1) ^ k * Real.goldenRatio ^ (4 * k) := by
          rw [← pow_succ, ← pow_succ, show k - 1 + 1 = k by omega, ← pow_mul]
  have hlog_lt : Real.log C <
      4 * (k : ℝ) * Real.log Real.goldenRatio + (k : ℝ) * Real.log ((k : ℝ) + 1) := by
    have hlt := Real.log_lt_log (by positivity [Real.goldenRatio_pos]) hC_lt
    dsimp [C] at hlt ⊢
    rw [Real.log_mul (by positivity) (by positivity [Real.goldenRatio_pos]),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rw [Real.log_mul (by positivity) (by positivity [Real.goldenRatio_pos]),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity [Real.goldenRatio_pos]),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlt
    push_cast at hlt ⊢; linarith
  exact hlog_le.trans_lt hlog_lt

/-! ### 5. Lemma 2.2: Bravo–Herrera asymptotic estimate for `k ≥ 30` -/

private lemma nat_sq_le_two_pow_sub_two {k : ℕ} (hk : 10 ≤ k) : k ^ 2 ≤ 2 ^ (k - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk11
    · norm_num
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      have ihm := ih m (by omega) (by omega)
      have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := hsq
        _ ≤ 2 * 2 ^ (m - 2) := Nat.mul_le_mul_left 2 ihm
        _ = 2 ^ (m + 1 - 2) := by rw [← pow_succ', show m - 2 + 1 = m + 1 - 2 by omega]

/-- **Lemma 2.2**: for $k \ge 30$ and $1 \le n < \varphi^{k / 2}$,
$g_k(\alpha(k)) \alpha(k)^n = \frac{\varphi^{2n}}{\varphi + 2} (1 + \xi)$ with
$|\xi| < 4 / \varphi^{k / 2}$. -/
theorem lemma_2_2 {k n : ℕ} (hk : 30 ≤ k) (hn1 : 1 ≤ n)
    (hnk : (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2)) :
    ∃ ξ : ℝ, Int.kPellBinetCoeff k (Int.kPellRoot k) * Int.kPellRoot k ^ n =
        (Real.goldenRatio ^ (2 * n) / (Real.goldenRatio + 2)) * (1 + ξ) ∧
      |ξ| < 4 / Real.goldenRatio ^ ((k : ℝ) / 2) := by
  have hk2 : 2 ≤ k := by omega
  set φ : ℝ := Real.goldenRatio
  set γ : ℝ := Int.kPellRoot k
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ_lt2 : φ < 2 := goldenRatio_lt_two
  have hφ2_eq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hγ_pos : 0 < γ := Int.kPellRoot_pos hk2
  have hγ_gt2 : 2 < γ := Int.two_lt_kPellRoot hk2
  have hγ_lt : γ < φ ^ 2 := Int.kPellRoot_lt_goldenRatio_sq hk2
  have hγ_gt : φ ^ 2 * (1 - φ ^ (-(k : ℤ))) < γ := goldenRatio_sq_mul_one_sub_lt_kPellRoot hk2
  set ε : ℝ := φ ^ (-((k : ℝ) / 2))
  have hε_eq_inv : ε = (φ ^ ((k : ℝ) / 2))⁻¹ := Real.rpow_neg hφ_pos.le _
  have hε_lt_half : ε < 1 / 2 := by
    have hkR : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle := Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith : (2 : ℝ) ≤ (k : ℝ) / 2)
    rw [Real.rpow_two] at hle
    rw [hε_eq_inv]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hratio_lt1 : γ / φ ^ 2 < 1 := (div_lt_one (pow_pos hφ_pos 2)).mpr hγ_lt
  have hratio_gt : 1 - φ ^ (-(k : ℤ)) < γ / φ ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hφ_pos 2), mul_comm]; exact hγ_gt
  have hratio_pos : 0 < γ / φ ^ 2 := div_pos hγ_pos (pow_pos hφ_pos 2)
  have hrpow_lt1 : (γ / φ ^ 2) ^ n < 1 := pow_lt_one₀ hratio_pos.le hratio_lt1 (by omega)
  have hrpow_gt : 1 - ε < (γ / φ ^ 2) ^ n := by
    have h1_pos : 0 < 1 - φ ^ (-(k : ℤ)) := sub_pos.mpr (zpow_lt_one_of_neg₀ hφ1 (by omega))
    have hpow1 := pow_lt_pow_left₀ hratio_gt h1_pos.le (by omega : n ≠ 0)
    have hbern : 1 - (n : ℝ) * φ ^ (-(k : ℤ)) ≤ (1 - φ ^ (-(k : ℤ))) ^ n := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -φ ^ (-(k : ℤ)) by linarith) n
      rw [← sub_eq_add_neg] at h; linarith
    have hnε : (n : ℝ) * φ ^ (-(k : ℤ)) < ε := by
      rw [← Real.rpow_intCast φ (-(k : ℤ)), Int.cast_neg, Int.cast_natCast]
      have hmul := mul_lt_mul_of_pos_right hnk (Real.rpow_pos_of_pos hφ_pos (-(k : ℝ)))
      rwa [← Real.rpow_add hφ_pos, show (k : ℝ) / 2 + -(k : ℝ) = -((k : ℝ) / 2) by ring] at hmul
    linarith
  have hγ1_pos : 0 < γ - 1 := by linarith
  have hden_id : ((k : ℝ) + 1) * γ ^ 2 - 3 * (k : ℝ) * γ + ((k : ℝ) - 1) =
      (γ - 1) * (γ + 1 - (k : ℝ) / (γ ^ (k - 1) * (γ - 1))) := by
    field_simp [hγ1_pos.ne', pow_ne_zero (k - 1) hγ_pos.ne']
    linear_combination (k : ℝ) * Int.kPellRoot_pow_sub_one_mul_quad hk2
  set δ : ℝ := (k : ℝ) / (γ ^ (k - 1) * (γ - 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_ε : δ < ε := by
    rw [hε_eq_inv, ← one_div, div_lt_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hφ_pos _),
      one_mul]
    have hk_sq : (k : ℝ) ^ 2 ≤ 2 ^ (k - 2) := by
      exact_mod_cast nat_sq_le_two_pow_sub_two (by omega : 10 ≤ k)
    have hrpow_sq : (φ ^ ((k : ℝ) / 2)) ^ 2 = φ ^ k := by
      rw [← Real.rpow_two, ← Real.rpow_mul hφ_pos.le, div_mul_cancel₀ _ (by norm_num),
        Real.rpow_natCast]
    have hsq_lt : ((k : ℝ) * φ ^ ((k : ℝ) / 2)) ^ 2 < (γ ^ (k - 1) * (γ - 1)) ^ 2 := by
      calc ((k : ℝ) * φ ^ ((k : ℝ) / 2)) ^ 2
          = (k : ℝ) ^ 2 * φ ^ k := by rw [mul_pow, hrpow_sq]
        _ ≤ (2 : ℝ) ^ (k - 2) * φ ^ k := mul_le_mul_of_nonneg_right hk_sq (by positivity)
        _ < (2 : ℝ) ^ (k - 2) * (2 : ℝ) ^ k :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hφ_lt2 hφ_pos.le (by omega)) (by positivity)
        _ = (2 : ℝ) ^ (2 * k - 2) := by rw [← pow_add, show k - 2 + k = 2 * k - 2 by omega]
        _ < γ ^ (2 * k - 2) := pow_lt_pow_left₀ hγ_gt2 (by norm_num) (by omega)
        _ = (γ ^ (k - 1)) ^ 2 * 1 := by
            rw [← pow_mul, show (k - 1) * 2 = 2 * k - 2 by omega, mul_one]
        _ < (γ ^ (k - 1)) ^ 2 * (γ - 1) ^ 2 :=
            mul_lt_mul_of_pos_left (by nlinarith : (1 : ℝ) < (γ - 1) ^ 2) (by positivity)
        _ = (γ ^ (k - 1) * (γ - 1)) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  set D : ℝ := γ + 1 - δ
  have hD_lt : D < φ + 2 := by linarith
  have hD_gt : (φ + 2) - 2 * ε < D := by
    have hkR : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hφ2k_le :=
      Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith : 2 - (k : ℝ) ≤ -((k : ℝ) / 2))
    have hpow : φ ^ 2 * φ ^ (-(k : ℤ)) = φ ^ (2 - (k : ℝ)) := by
      rw [← Real.rpow_natCast φ 2, ← Real.rpow_intCast φ (-(k : ℤ)), ← Real.rpow_add hφ_pos]
      congr 1; push_cast; ring
    linarith [show φ ^ 2 * (1 - φ ^ (-(k : ℤ))) = φ ^ 2 - φ ^ (2 - (k : ℝ)) by
      rw [mul_sub, mul_one, hpow]]
  have hg_eq : Int.kPellBinetCoeff k γ = 1 / D := by
    rw [Int.kPellBinetCoeff_def, hden_id]
    exact (div_mul_cancel_left₀ hγ1_pos.ne' D).trans (one_div D).symm
  set c : ℝ := (φ + 2) * Int.kPellBinetCoeff k γ
  have hc_gt1 : 1 < c := by
    dsimp [c]; rw [hg_eq, mul_one_div, one_lt_div (by linarith)]; exact hD_lt
  have hc_lt : c < 1 + ε := by
    dsimp [c]; rw [hg_eq, mul_one_div, div_lt_iff₀ (by linarith : 0 < D)]; nlinarith
  refine ⟨c * (γ / φ ^ 2) ^ n - 1, ?_, ?_⟩
  · symm
    have hrpow_div : (γ / φ ^ 2) ^ n = γ ^ n / φ ^ (2 * n) := by rw [div_pow, ← pow_mul φ 2 n]
    dsimp [c]
    rw [add_sub_cancel, hrpow_div, mul_div_assoc', div_mul_div_comm,
      mul_comm (φ ^ (2 * n)), mul_div_mul_right _ _ (pow_ne_zero (2 * n) hφ_pos.ne'),
      mul_comm (φ + 2) (Int.kPellBinetCoeff k γ),
      mul_comm (Int.kPellBinetCoeff k γ * (φ + 2)) (γ ^ n), ← mul_assoc,
      mul_div_cancel_right₀ _ (by linarith : φ + 2 ≠ 0), mul_comm]
  · set ξ : ℝ := c * (γ / φ ^ 2) ^ n - 1
    have hξ_upper : ξ < ε := by
      linarith [mul_lt_mul_of_pos_right hc_lt (pow_pos hratio_pos n),
        mul_lt_mul_of_pos_left hrpow_lt1 (by linarith : 0 < 1 + ε)]
    have hξ_lower : -ε < ξ := by
      linarith [mul_lt_mul_of_pos_right hc_gt1 (by linarith : 0 < 1 - ε),
        mul_lt_mul_of_pos_left hrpow_gt (zero_lt_one.trans hc_gt1)]
    have habs_lt : |ξ| < (φ ^ ((k : ℝ) / 2))⁻¹ := by
      rw [← hε_eq_inv]; exact abs_lt.mpr ⟨hξ_lower, hξ_upper⟩
    rw [← one_div] at habs_lt
    exact habs_lt.trans (div_lt_div_of_pos_right (by norm_num) (Real.rpow_pos_of_pos hφ_pos _))

end Papers.arxiv_2307_03919
