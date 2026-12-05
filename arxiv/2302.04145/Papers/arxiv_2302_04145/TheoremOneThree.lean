module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, Azizul
   Hoque, "Diophantine $D(n)$-quadruples in $\mathbb{Z}[\sqrt{4k + 2}]$", arXiv:2302.04145,
   https://arxiv.org/abs/2302.04145. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04145.Defs
public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.NumberTheory.Zsqrtd.Basic

import PaperLib.NumberTheory.Diophantine.DiophantineTuple.QuadraticQuadruple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinitude of $D((4m + 2) + 4k\sqrt{d})$-Quadruples for `arXiv:2302.04145`

This module formalizes the existence of infinitely many $D((4m + 2) + 4k\sqrt{d})$-quadruples in
$\mathbb{Z}[\sqrt{d}]$ whenever $d \equiv 2 \pmod{4}$, both $x^2 - d y^2 = -1$ and
$x^2 - d y^2 = 6$ are solvable in integers, and $(m, k) \not\equiv (9, 3), (0, 0) \pmod{(12, 6)}$,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2302_04145.theorem1_3_case1`: the case where $m$ and $k$ are both even and
  $(m, k) \not\equiv (0, 0) \pmod{(12, 6)}$.
- `Papers.arxiv_2302_04145.theorem1_3_case2`: the case where $m$ is even and $k$ is odd.
- `Papers.arxiv_2302_04145.erratum_sec4_case3_printed_not_quadruple`: concrete counterexample
  showing that the printed $r$ and $b$ formulas in the odd-$m$, even-$k$ case fail to satisfy
  $a + 2r = (\alpha_1 + \alpha_2)/2$ and fail to yield a $D(n)$-quadruple.
- `Papers.arxiv_2302_04145.theorem1_3_case3`: repaired proof for $m$ odd and $k$ even.
- `Papers.arxiv_2302_04145.erratum_sec4_case4_printed_not_quadruple`: concrete counterexample
  showing that the printed $r$ and $b$ formulas for $m \equiv 1 \pmod{4}$ and $k$ odd fail to
  satisfy $a + 2r = (\alpha_1 + \alpha_2)/2$ and fail to yield a $D(n)$-quadruple.
- `Papers.arxiv_2302_04145.theorem1_3_case4`: repaired proof for $m$ and $k$ both odd with
  $(m, k) \not\equiv (9, 3) \pmod{(12, 6)}$.
- `Papers.arxiv_2302_04145.theorem1_3`: combined existence theorem for all non-excluded
  pairs $(m, k)$.

## Source correspondence

* `main.tex` (`arXiv:2302.04145`):
  * `\label{1.3}` (L123--125): `theorem1_3`.
  * Section 4, Case I (L343--466): `theorem1_3_case1`.
  * Section 4, Case II (L467--482): `theorem1_3_case2`.
  * Section 4, Case III (L484--496): `theorem1_3_case3`,
    `erratum_sec4_case3_printed_not_quadruple`.
  * Section 4, Case IV (L498--574): `theorem1_3_case4`,
    `erratum_sec4_case4_printed_not_quadruple`.

## Formalization notes

* Line 491 (and the derived $b$ at lines 494--496) prints
  $r = (12 M m + 2 m + d(6 N k + k), 12 M k + 2 k + 6 N m + m + 6 N + 1)$ instead of
  $(c - a)/2 = (6 M m + m + (d/2)(6 N k + k) - 6 a_1 - 1,
    6 M k + k + 3 N m + (m + 1)/2 + 3 N - 6 b_1)$. At $d = 10$, $n = (6, 0)$ ($m = 1$, $k = 0$),
  $M = N = a_1 = b_1 = 0$, this produces $r = (2, 2)$ and $b = (19, 4)$ satisfying
  $a b + n = r^2$, while $a + 2 r = (6, 4) \ne (2, 2) = (\alpha_1 + \alpha_2)/2$ and
  $\{a, b, a + b + 2 r, a + 4 b + 4 r\}$ is not a $D(n)$-quadruple because
  $a(a + 4 b + 4 r) + n = (178, 48)$ has norm $8644 \in (92^2, 93^2)$.
  `theorem1_3_case3` uses the sharp $(c - a)/2$.
* Line 529 (and lines 533--534) prints $-3 a_1$ instead of $-3 b_1$ in the $\sqrt{d}$-coefficient
  of $r$. At $d = 10$, $n = (6, 4)$ ($m_1 = k_1 = 0$), $M = N = 0$, $a = (98, 31)$
  ($a_1 = 8$, $b_1 = 5$, $\mathrm{Nm}(a) = -6$), this gives $r = (-40, -22)$ and
  $b = (-14362, 4561)$ with $a b + n = r^2$, while
  $a + 2 r = (18, -13) \ne (18, 5) = (\alpha_1 + \alpha_2)/2$ and
  $\{a, b, a + b + 2 r, a + 4 b + 4 r\}$ is not a $D(n)$-quadruple because
  $a(a + 4 b + 4 r) + n = (1996, -480)$ has norm $1680016 \in (1296^2, 1297^2)$.
  `theorem1_3_case4` uses the repaired $-3 b_1$, which additionally covers
  $(m_1, k_1) \equiv (1, 2) \pmod{(3, 3)}$ (omitted from the list at line 537).
-/

public section

namespace Papers.arxiv_2302_04145

open PaperLib

/-! ### Shared arithmetic and Euler-family helpers -/

private lemma mul_star_eq_of_norm {d K : ℤ} {u : ℤ√d} (hu : u.norm = K) :
    u * star u = (K : ℤ√d) := by
  apply Zsqrtd.ext
  · rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast]
    rw [Zsqrtd.norm_def] at hu
    linear_combination hu
  · rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_intCast]
    ring

private lemma mul_neg_star_eq_of_norm {d K : ℤ} {u : ℤ√d} (hu : u.norm = -K) :
    u * (-star u) = (K : ℤ√d) := by
  rw [mul_neg, mul_star_eq_of_norm hu]
  ext <;> simp

private lemma three_mul_eq_six_mul {d : ℤ} (m k : ℤ) :
    3 * (⟨4 * m + 2, 4 * k⟩ : ℤ√d) = 6 * ⟨2 * m + 1, 2 * k⟩ := by
  ext <;> simp <;> ring

private lemma infinite_scaled_unit {d w : ℤ} (hw : w ≠ 0) (hd4 : d % 4 = 2)
    (hneg1 : PellNegOneSolvable d) (h6 : PellSixSolvable d) :
    ((fun a₀ : ℤ√d ↦ (w : ℤ√d) * a₀) ''
      {a₀ : ℤ√d | a₀.norm = 1 ∧ a₀.re % 6 = 1 ∧ a₀.im % 6 = 0}).Infinite := by
  refine (Zsqrtd.infinite_norm_eq_one_mod_six hd4 hneg1 h6).image ?_
  intro a₀ _ b₀ _ hab
  apply Zsqrtd.ext
  · have hre := congrArg Zsqrtd.re hab
    simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, mul_zero,
      add_zero] at hre
    exact mul_left_cancel₀ hw hre
  · have him := congrArg Zsqrtd.im hab
    simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero] at him
    exact mul_left_cancel₀ hw him

private lemma infinite_quadruple_of_scaled_unit_family {d w : ℤ} (hw : w ≠ 0)
    (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d) (h6 : PellSixSolvable d)
    {n q : ℤ√d} (h3n : 3 * n = 6 * q) {U : Set (ℤ√d)} (hU : U.Infinite)
    (hU_rel : ∀ u ∈ U, ∃ v : ℤ√d, u * v = 6 ∧
      (u + v * q).re % 2 = 0 ∧ (u + v * q).im % 2 = 0 ∧
      ∀ a₀ : ℤ√d, a₀.norm = 1 ∧ a₀.re % 6 = 1 ∧ a₀.im % 6 = 0 →
        let c : ℤ√d := ⟨(u + v * q).re / 2, (u + v * q).im / 2⟩
        let a : ℤ√d := (w : ℤ√d) * a₀
        (c.re - a.re) % 2 = 0 ∧ (c.im - a.im) % 2 = 0 ∧
        let r : ℤ√d := ⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩
        (r ^ 2 - n).re % w = 0 ∧ (r ^ 2 - n).im % w = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple n 4}.Infinite := by
  refine infinite_isRingDiophantineTuple_four_of_factor_family hd4 h3n hU fun u hu ↦ ?_
  obtain ⟨v, huv, hre, him, ha₀_rel⟩ := hU_rel u hu
  refine ⟨v, huv, hre, him, (fun a₀ : ℤ√d ↦ (w : ℤ√d) * a₀) ''
    {a₀ : ℤ√d | a₀.norm = 1 ∧ a₀.re % 6 = 1 ∧ a₀.im % 6 = 0},
    infinite_scaled_unit hw hd4 hneg1 h6, ?_⟩
  rintro a ⟨a₀, ha₀, rfl⟩
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hnorm : ((w : ℤ√d) * a₀).norm = w ^ 2 := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast, ha₀.1, mul_one, sq]
  obtain ⟨hcre, hcim, hrre, hrim⟩ := ha₀_rel a₀ ha₀
  refine exists_r_b_of_dvd_norm hw2 hnorm hcre hcim ?_ ?_
  · set r : ℤ√d := ⟨((u + v * q).re / 2 - ((w : ℤ√d) * a₀).re) / 2,
      ((u + v * q).im / 2 - ((w : ℤ√d) * a₀).im) / 2⟩
    have hstar : star ((w : ℤ√d) * a₀) = (w : ℤ√d) * star a₀ := by
      ext <;> simp
    have hmul : (r ^ 2 - n) * star ((w : ℤ√d) * a₀) =
        (w : ℤ√d) * ((r ^ 2 - n) * star a₀) := by
      rw [hstar]; ring
    rw [hmul, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
    obtain ⟨qx, hqx⟩ := Int.dvd_of_emod_eq_zero hrre
    obtain ⟨qy, hqy⟩ := Int.dvd_of_emod_eq_zero hrim
    have hid : w * ((r ^ 2 - n) * star a₀).re + d * 0 * ((r ^ 2 - n) * star a₀).im =
        w ^ 2 * (qx * (star a₀).re + d * qy * (star a₀).im) := by
      rw [Zsqrtd.re_mul, hqx, hqy]
      ring
    rw [hid, Int.mul_emod_right]
  · set r : ℤ√d := ⟨((u + v * q).re / 2 - ((w : ℤ√d) * a₀).re) / 2,
      ((u + v * q).im / 2 - ((w : ℤ√d) * a₀).im) / 2⟩
    have hstar : star ((w : ℤ√d) * a₀) = (w : ℤ√d) * star a₀ := by
      ext <;> simp
    have hmul : (r ^ 2 - n) * star ((w : ℤ√d) * a₀) =
        (w : ℤ√d) * ((r ^ 2 - n) * star a₀) := by
      rw [hstar]; ring
    rw [hmul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
    obtain ⟨qx, hqx⟩ := Int.dvd_of_emod_eq_zero hrre
    obtain ⟨qy, hqy⟩ := Int.dvd_of_emod_eq_zero hrim
    have hid : w * ((r ^ 2 - n) * star a₀).im + 0 * ((r ^ 2 - n) * star a₀).re =
        w ^ 2 * (qx * (star a₀).im + qy * (star a₀).re) := by
      rw [Zsqrtd.im_mul, hqx, hqy]
      ring
    rw [hid, Int.mul_emod_right]

private lemma r_sq_sub_n_emod_two {d : ℤ} (hd2 : d % 2 = 0) {r n : ℤ√d}
    (hrre : r.re % 2 = 0) (hnre : n.re % 2 = 0) (hnim : n.im % 2 = 0) :
    (r ^ 2 - n).re % 2 = 0 ∧ (r ^ 2 - n).im % 2 = 0 := by
  obtain ⟨qr, hqr⟩ := Int.dvd_of_emod_eq_zero hrre
  obtain ⟨qd, hqd⟩ := Int.dvd_of_emod_eq_zero hd2
  obtain ⟨qnr, hqnr⟩ := Int.dvd_of_emod_eq_zero hnre
  obtain ⟨qni, hqni⟩ := Int.dvd_of_emod_eq_zero hnim
  have hre : (r ^ 2 - n).re = 2 * (2 * qr ^ 2 + qd * r.im ^ 2 - qnr) := by
    rw [Zsqrtd.re_sub, sq, Zsqrtd.re_mul, hqr, hqnr]
    linear_combination r.im ^ 2 * hqd
  have him : (r ^ 2 - n).im = 2 * (2 * qr * r.im - qni) := by
    rw [Zsqrtd.im_sub, sq, Zsqrtd.im_mul, hqr, hqni]
    ring
  exact ⟨by omega, by omega⟩

private lemma r_sq_sub_n_emod_four {d : ℤ} (hd4 : d % 4 = 2) {r : ℤ√d} {m k : ℤ}
    (hrre : r.re % 2 = 0) (hrim : r.im % 2 = 1) :
    (r ^ 2 - (⟨4 * m + 2, 4 * k⟩ : ℤ√d)).re % 4 = 0 ∧
      (r ^ 2 - (⟨4 * m + 2, 4 * k⟩ : ℤ√d)).im % 4 = 0 := by
  obtain ⟨qr, hqr⟩ := Int.dvd_of_emod_eq_zero hrre
  obtain ⟨qi, hqi⟩ : ∃ qi, r.im = 2 * qi + 1 := ⟨r.im / 2, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ qd, d = 4 * qd + 2 := ⟨d / 4, by omega⟩
  have hre : (r ^ 2 - (⟨4 * m + 2, 4 * k⟩ : ℤ√d)).re =
      4 * (qr ^ 2 + qd * (2 * qi + 1) ^ 2 + 2 * (qi ^ 2 + qi) - m) := by
    rw [Zsqrtd.re_sub, sq, Zsqrtd.re_mul, hqr]
    dsimp
    linear_combination (d * (r.im + 2 * qi + 1)) * hqi + (2 * qi + 1) ^ 2 * hqd
  have him : (r ^ 2 - (⟨4 * m + 2, 4 * k⟩ : ℤ√d)).im = 4 * (qr * r.im - k) := by
    rw [Zsqrtd.im_sub, sq, Zsqrtd.im_mul, hqr]
    dsimp
    ring
  exact ⟨by omega, by omega⟩

private lemma infinite_quadruple_w_two_or_four {d w : ℤ} (hw : w = 2 ∨ w = 4) (hd4 : d % 4 = 2)
    (hneg1 : PellNegOneSolvable d) (h6 : PellSixSolvable d) {m k : ℤ} {q : ℤ√d}
    (h3n : 3 * (⟨4 * m + 2, 4 * k⟩ : ℤ√d) = 6 * q) {U : Set (ℤ√d)} (hU : U.Infinite)
    (hU_c : ∀ u ∈ U, ∃ v : ℤ√d, u * v = 6 ∧
      (u + v * q).re % 2 = 0 ∧ (u + v * q).im % 2 = 0 ∧
      ((w = 2 ∧ ((u + v * q).re / 2) % 4 = 2 ∧ ((u + v * q).im / 2) % 2 = 0) ∨
        (w = 4 ∧ ((u + v * q).re / 2) % 4 = 0 ∧ ((u + v * q).im / 2) % 4 = 2))) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k⟩ 4}.Infinite := by
  have hw_ne : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  refine infinite_quadruple_of_scaled_unit_family hw_ne hd4 hneg1 h6 h3n hU fun u hu ↦ ?_
  obtain ⟨v, huv, hre2, him2, hc_cond⟩ := hU_c u hu
  refine ⟨v, huv, hre2, him2, fun a₀ ha₀ ↦ ?_⟩
  set sx := (u + v * q).re
  set sy := (u + v * q).im
  have ha_re : ((w : ℤ√d) * a₀).re = w * a₀.re := by simp
  have ha_im : ((w : ℤ√d) * a₀).im = w * a₀.im := by simp
  change (sx / 2 - (↑w * a₀).re) % 2 = 0 ∧ (sy / 2 - (↑w * a₀).im) % 2 = 0 ∧
    ((⟨(sx / 2 - (↑w * a₀).re) / 2, (sy / 2 - (↑w * a₀).im) / 2⟩ : ℤ√d) ^ 2 -
      (⟨4 * m + 2, 4 * k⟩ : ℤ√d)).re % w = 0 ∧
    ((⟨(sx / 2 - (↑w * a₀).re) / 2, (sy / 2 - (↑w * a₀).im) / 2⟩ : ℤ√d) ^ 2 -
      (⟨4 * m + 2, 4 * k⟩ : ℤ√d)).im % w = 0
  rw [ha_re, ha_im]
  rcases hc_cond with ⟨rfl, hcre4, hcim2⟩ | ⟨rfl, hcre4, hcim4⟩
  · have ha₀_odd : a₀.re % 2 = 1 := by omega
    have hrre : (⟨(sx / 2 - 2 * a₀.re) / 2, (sy / 2 - 2 * a₀.im) / 2⟩ : ℤ√d).re % 2 = 0 := by
      dsimp; omega
    obtain ⟨hr1, hr2⟩ := r_sq_sub_n_emod_two (d := d) (n := ⟨4 * m + 2, 4 * k⟩) (by omega) hrre
      (by dsimp; omega) (by dsimp; omega)
    exact ⟨by omega, by omega, hr1, hr2⟩
  · have hrre : (⟨(sx / 2 - 4 * a₀.re) / 2, (sy / 2 - 4 * a₀.im) / 2⟩ : ℤ√d).re % 2 = 0 := by
      dsimp; omega
    have hrim : (⟨(sx / 2 - 4 * a₀.re) / 2, (sy / 2 - 4 * a₀.im) / 2⟩ : ℤ√d).im % 2 = 1 := by
      dsimp; omega
    obtain ⟨hr1, hr2⟩ := r_sq_sub_n_emod_four hd4 (m := m) (k := k) hrre hrim
    exact ⟨by omega, by omega, hr1, hr2⟩

private lemma infinite_quadruple_of_six_family {d K : ℤ} (hK : K = 6 ∨ K = -6) (hd4 : d % 4 = 2)
    {n q : ℤ√d} (h3n : 3 * n = 6 * q) (hnre : n.re % 2 = 0) (hnim : n.im % 2 = 0)
    {U A : Set (ℤ√d)} (hU : U.Infinite) (hA : A.Infinite)
    (hA_norm : ∀ a ∈ A, a.norm = K)
    (hU_rel : ∀ u ∈ U, ∃ v : ℤ√d, u * v = 6 ∧
      (u + v * q).re % 2 = 0 ∧ (u + v * q).im % 2 = 0 ∧
      ∀ a ∈ A,
        let c : ℤ√d := ⟨(u + v * q).re / 2, (u + v * q).im / 2⟩
        (c.re - a.re) % 4 = 0 ∧ (c.im - a.im) % 2 = 0 ∧
        let r : ℤ√d := ⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩
        ((r ^ 2 - n) * star a).re % 3 = 0 ∧ ((r ^ 2 - n) * star a).im % 3 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple n 4}.Infinite := by
  have hKne : K ≠ 0 := by rcases hK with rfl | rfl <;> norm_num
  refine infinite_isRingDiophantineTuple_four_of_factor_family hd4 h3n hU fun u hu ↦ ?_
  obtain ⟨v, huv, hre2, him2, ha_rel⟩ := hU_rel u hu
  refine ⟨v, huv, hre2, him2, A, hA, fun a ha ↦ ?_⟩
  obtain ⟨hcre4, hcim2, h3re, h3im⟩ := ha_rel a ha
  dsimp only at hcre4 hcim2 h3re h3im
  let r : ℤ√d := ⟨((u + v * q).re / 2 - a.re) / 2, ((u + v * q).im / 2 - a.im) / 2⟩
  have hrre : r.re % 2 = 0 := by
    change (((u + v * q).re / 2 - a.re) / 2) % 2 = 0
    omega
  obtain ⟨h2re, h2im⟩ := r_sq_sub_n_emod_two (d := d) (by omega) hrre hnre hnim
  obtain ⟨qx, hqx⟩ := Int.dvd_of_emod_eq_zero h2re
  obtain ⟨qy, hqy⟩ := Int.dvd_of_emod_eq_zero h2im
  have hmul_even_re : ((r ^ 2 - n) * star a).re % 2 = 0 := by
    rw [Zsqrtd.re_mul, hqx, hqy]
    have : 2 * qx * (star a).re + d * (2 * qy) * (star a).im =
        2 * (qx * (star a).re + d * qy * (star a).im) := by ring
    omega
  have hmul_even_im : ((r ^ 2 - n) * star a).im % 2 = 0 := by
    rw [Zsqrtd.im_mul, hqx, hqy]
    have : 2 * qx * (star a).im + 2 * qy * (star a).re =
        2 * (qx * (star a).im + qy * (star a).re) := by ring
    omega
  have h3re' : ((r ^ 2 - n) * star a).re % 3 = 0 := h3re
  have h3im' : ((r ^ 2 - n) * star a).im % 3 = 0 := h3im
  have h6re : ((r ^ 2 - n) * star a).re % 6 = 0 := by omega
  have h6im : ((r ^ 2 - n) * star a).im % 6 = 0 := by omega
  have hcre2 : ((u + v * q).re / 2 - a.re) % 2 = 0 := by omega
  refine exists_r_b_of_dvd_norm hKne (hA_norm a ha) hcre2 hcim2 ?_ ?_
  · change ((r ^ 2 - n) * star a).re % K = 0
    rcases hK with rfl | rfl
    · exact h6re
    · exact Int.emod_eq_zero_of_dvd (neg_dvd.mpr (Int.dvd_of_emod_eq_zero h6re))
  · change ((r ^ 2 - n) * star a).im % K = 0
    rcases hK with rfl | rfl
    · exact h6im
    · exact Int.emod_eq_zero_of_dvd (neg_dvd.mpr (Int.dvd_of_emod_eq_zero h6im))

private lemma zsqrtd_mul_star_emod_three {d : ℤ} (hd3 : d % 3 = 1) (r n a : ℤ√d) :
    ((r ^ 2 - n) * star a).re % 3 =
      ((r.re ^ 2 + r.im ^ 2 - n.re) * a.re - (2 * r.re * r.im - n.im) * a.im) % 3 ∧
    ((r ^ 2 - n) * star a).im % 3 =
      (-(r.re ^ 2 + r.im ^ 2 - n.re) * a.im + (2 * r.re * r.im - n.im) * a.re) % 3 := by
  obtain ⟨qd, hqd⟩ : ∃ qd, d = 3 * qd + 1 := ⟨d / 3, by omega⟩
  have hid1 : ((r ^ 2 - n) * star a).re =
      ((r.re ^ 2 + r.im ^ 2 - n.re) * a.re - (2 * r.re * r.im - n.im) * a.im) +
        3 * (qd * r.im ^ 2 * a.re - qd * (2 * r.re * r.im - n.im) * a.im) := by
    rw [Zsqrtd.re_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, sq, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_star, Zsqrtd.im_star]
    linear_combination (r.im ^ 2 * a.re - (2 * r.re * r.im - n.im) * a.im) * hqd
  have hid2 : ((r ^ 2 - n) * star a).im =
      (-(r.re ^ 2 + r.im ^ 2 - n.re) * a.im + (2 * r.re * r.im - n.im) * a.re) +
        3 * (-(qd * r.im ^ 2 * a.im)) := by
    rw [Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, sq, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_star, Zsqrtd.im_star]
    linear_combination (-r.im ^ 2 * a.im) * hqd
  exact ⟨by omega, by omega⟩

private lemma mod_three_mul_congr {a b c d : ℤ} (h1 : (a - c) % 3 = 0)
    (h2 : (b - d) % 3 = 0) : (a * b - c * d) % 3 = 0 := by
  obtain ⟨x, hx⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨y, hy⟩ := Int.dvd_of_emod_eq_zero h2
  have hid : a * b - c * d = 3 * (x * b + c * y) := by
    linear_combination b * hx + c * hy
  omega

private lemma mod_three_sq_zero_check {r_re r_im n_re n_im a_re a_im rx ry nx ny ax ay : ℤ}
    (hrr : (r_re - rx) % 3 = 0) (hri : (r_im - ry) % 3 = 0)
    (hnr : (n_re - nx) % 3 = 0) (hni : (n_im - ny) % 3 = 0)
    (har : (a_re - ax) % 3 = 0) (hai : (a_im - ay) % 3 = 0)
    (hc1 : ((rx ^ 2 + ry ^ 2 - nx) * ax - (2 * rx * ry - ny) * ay) % 3 = 0)
    (hc2 : (-(rx ^ 2 + ry ^ 2 - nx) * ay + (2 * rx * ry - ny) * ax) % 3 = 0) :
    ((r_re ^ 2 + r_im ^ 2 - n_re) * a_re - (2 * r_re * r_im - n_im) * a_im) % 3 = 0 ∧
      (-(r_re ^ 2 + r_im ^ 2 - n_re) * a_im + (2 * r_re * r_im - n_im) * a_re) % 3 = 0 := by
  have hrr2 : (r_re ^ 2 - rx ^ 2) % 3 = 0 := by
    simpa only [sq] using mod_three_mul_congr hrr hrr
  have hri2 : (r_im ^ 2 - ry ^ 2) % 3 = 0 := by
    simpa only [sq] using mod_three_mul_congr hri hri
  have h2r : (2 * r_re * r_im - 2 * rx * ry) % 3 = 0 := by
    have := mod_three_mul_congr hrr hri
    have hid : 2 * r_re * r_im - 2 * rx * ry = 2 * (r_re * r_im - rx * ry) := by ring
    omega
  have hA : ((r_re ^ 2 + r_im ^ 2 - n_re) - (rx ^ 2 + ry ^ 2 - nx)) % 3 = 0 := by omega
  have hB : ((2 * r_re * r_im - n_im) - (2 * rx * ry - ny)) % 3 = 0 := by omega
  have hAa := mod_three_mul_congr hA har
  have hBa := mod_three_mul_congr hB hai
  have hAb := mod_three_mul_congr hA hai
  have hBb := mod_three_mul_congr hB har
  have hc2' : (-((rx ^ 2 + ry ^ 2 - nx) * ay) + (2 * rx * ry - ny) * ax) % 3 = 0 := by
    rwa [← neg_mul]
  refine ⟨by omega, ?_⟩
  rw [neg_mul]
  omega

private lemma check_six_div_of_mod {d : ℤ} (hd3 : d % 3 = 1) {u v q n a : ℤ√d}
    (sre sim : ℤ) (hsre : (u + v * q).re = sre) (hsim : (u + v * q).im = sim)
    (hcre4 : (sre / 2 - a.re) % 4 = 0) (hcim2 : (sim / 2 - a.im) % 2 = 0)
    (ax ay : ℤ) (har : (a.re - ax) % 3 = 0) (hai : (a.im - ay) % 3 = 0)
    (rx ry nx ny : ℤ)
    (hrr : ((sre / 2 - a.re) / 2 - rx) % 3 = 0)
    (hri : ((sim / 2 - a.im) / 2 - ry) % 3 = 0)
    (hnr : (n.re - nx) % 3 = 0) (hni : (n.im - ny) % 3 = 0)
    (hc1 : ((rx ^ 2 + ry ^ 2 - nx) * ax - (2 * rx * ry - ny) * ay) % 3 = 0)
    (hc2 : (-(rx ^ 2 + ry ^ 2 - nx) * ay + (2 * rx * ry - ny) * ax) % 3 = 0) :
    let c : ℤ√d := ⟨(u + v * q).re / 2, (u + v * q).im / 2⟩
    (c.re - a.re) % 4 = 0 ∧ (c.im - a.im) % 2 = 0 ∧
      let r : ℤ√d := ⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩
      ((r ^ 2 - n) * star a).re % 3 = 0 ∧ ((r ^ 2 - n) * star a).im % 3 = 0 := by
  dsimp only
  rw [hsre, hsim]
  refine ⟨hcre4, hcim2, ?_⟩
  set r : ℤ√d := ⟨(sre / 2 - a.re) / 2, (sim / 2 - a.im) / 2⟩
  have hz := zsqrtd_mul_star_emod_three hd3 r n a
  rw [hz.1, hz.2]
  exact mod_three_sq_zero_check hrr hri hnr hni har hai hc1 hc2

private lemma not_isSquare_of_norm_between_sq {d : ℤ} {z : ℤ√d} {k : ℤ} (hk0 : 0 ≤ k)
    (h1 : k ^ 2 < z.norm) (h2 : z.norm < (k + 1) ^ 2) : ¬ IsSquare z := by
  rintro ⟨w, rfl⟩
  rw [Zsqrtd.norm_mul, ← sq] at h1 h2
  rcases le_or_gt 0 w.norm with hw | hw
  · have hlt1 : k < w.norm := by nlinarith
    have hlt2 : w.norm < k + 1 := by nlinarith
    omega
  · have hlt1 : k < -w.norm := by nlinarith
    have hlt2 : -w.norm < k + 1 := by nlinarith
    omega

/-! ### Case I: both $m$ and $k$ even, $(m, k) \not\equiv (0, 0) \pmod{(12, 6)}$ -/

private lemma theorem1_3_case1_mod4_two {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 4 = 2) (hk : k % 2 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k⟩ 4}.Infinite := by
  refine infinite_quadruple_w_two_or_four (Or.inr rfl) hd4 hneg1 h6 (three_mul_eq_six_mul m k)
    (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
    fun u ⟨hu_n, hu_re, hu_im⟩ ↦ ?_
  refine ⟨star u, mul_star_eq_of_norm hu_n, ?_⟩
  obtain ⟨qu, hqu⟩ : ∃ q, u.re = 4 * q := ⟨u.re / 4, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q, u.im = 2 * q + 1 := ⟨u.im / 2, by omega⟩
  obtain ⟨qm, hqm⟩ : ∃ q, m = 4 * q + 2 := ⟨m / 4, by omega⟩
  obtain ⟨qk, hqk⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 2 * q := ⟨d / 2, by omega⟩
  have hre : (u + star u * ⟨2 * m + 1, 2 * k⟩).re =
      8 * (qu * (4 * qm + 3) + qd * (-2 * qv - 1) * qk) := by
    rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    dsimp
    rw [hqu, hqv, hqm, hqk, hqd]
    ring
  have him : (u + star u * ⟨2 * m + 1, 2 * k⟩).im =
      8 * (2 * qu * qk - (2 * qv + 1) * qm) - 4 * (2 * qv + 1) := by
    rw [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    dsimp
    rw [hqu, hqv, hqm, hqk]
    ring
  refine ⟨by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩⟩

private lemma case1_u_ten_one_sum {d : ℤ} (hd48 : d % 48 = 10) {u : ℤ√d}
    (hu_re : u.re % 12 = 10) (hu_im : u.im % 6 = 1) (m₁ k₁ : ℤ) :
    let sre := (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).re
    let sim := (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).im
    sre % 8 = 0 ∧ sim % 4 = 2 ∧
      (sre / 2 - (2 * m₁ + 2 * k₁)) % 3 = 0 ∧ (sim / 2 - (m₁ + k₁ + 1)) % 3 = 0 := by
  obtain ⟨qu, hqu⟩ : ∃ q, u.re = 12 * q + 10 := ⟨u.re / 12, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q, u.im = 6 * q + 1 := ⟨u.im / 6, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 12 * q + 10 := ⟨d / 12, by omega⟩
  have hsre_8 : (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).re =
      8 * (-12 * qu * m₁ - 10 * m₁ + (6 * qd + 5) * (6 * qv + 1) * k₁) := by
    rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star,
      Zsqrtd.im_star]
    dsimp; rw [hqu, hqv, hqd]; ring
  have hsre_6 : (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).re =
      6 * (-16 * qu * m₁ - 14 * m₁ + 48 * qd * qv * k₁ + 8 * qd * k₁ + 40 * qv * k₁ + 6 * k₁) +
        2 * (2 * m₁ + 2 * k₁) := by
    rw [hsre_8]; ring
  have hsim_6 : (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).im =
      6 * (2 * qv - 8 * qu * k₁ - 7 * k₁ + 8 * qv * m₁ + m₁) + 2 * (m₁ + k₁ + 1) := by
    rw [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star,
      Zsqrtd.im_star]
    dsimp; rw [hqu, hqv]; ring
  have hsim_4 : (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).im =
      4 * (3 * qv - (12 * qu + 10) * k₁ + 2 * (6 * qv + 1) * m₁) + 2 := by
    rw [hsim_6]; ring
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma case1_sub_of_u_ten_one {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m₁ k₁ sa₁ sa₂ : ℤ} (hsa₁ : sa₁ = 4 ∨ sa₁ = 8)
    (hsa₂ : sa₂ = 1 ∨ sa₂ = 5)
    (hcheck : ∀ u a : ℤ√d,
      (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).re % 8 = 0 →
      (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).im % 4 = 2 →
      ((u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).re / 2 - (2 * m₁ + 2 * k₁)) % 3 = 0 →
      ((u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).im / 2 - (m₁ + k₁ + 1)) % 3 = 0 →
      a.re % 12 = sa₁ → a.im % 6 = sa₂ →
      let c : ℤ√d := ⟨(u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).re / 2,
        (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).im / 2⟩
      (c.re - a.re) % 4 = 0 ∧ (c.im - a.im) % 2 = 0 ∧
        let r : ℤ√d := ⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩
        ((r ^ 2 - (⟨16 * m₁ + 2, 8 * k₁⟩ : ℤ√d)) * star a).re % 3 = 0 ∧
        ((r ^ 2 - (⟨16 * m₁ + 2, 8 * k₁⟩ : ℤ√d)) * star a).im % 3 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨16 * m₁ + 2, 8 * k₁⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  have h3n : 3 * (⟨16 * m₁ + 2, 8 * k₁⟩ : ℤ√d) = 6 * ⟨8 * m₁ + 1, 4 * k₁⟩ := by
    ext <;> simp <;> ring
  refine infinite_quadruple_of_six_family (Or.inl rfl) hd4 h3n (by dsimp; omega)
    (by dsimp; omega)
    (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inr rfl) (Or.inl rfl))
    (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 hsa₁ hsa₂)
    (fun _ ha ↦ ha.1) fun u ⟨hu_n, hu_re, hu_im⟩ ↦ ?_
  obtain ⟨hs8, hi4, hs3, hi3⟩ := case1_u_ten_one_sum hd48 hu_re hu_im m₁ k₁
  refine ⟨-star u, mul_neg_star_eq_of_norm hu_n, by omega, by omega, fun a ⟨_, ha_re, ha_im⟩ ↦
    hcheck u a hs8 hi4 hs3 hi3 ha_re ha_im⟩

private lemma case1_sub_choice1 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m₁ k₁ : ℤ} (hm1 : (m₁ + k₁) % 3 = 1 ∨ (m₁ + k₁) % 3 = 2) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨16 * m₁ + 2, 8 * k₁⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  refine case1_sub_of_u_ten_one hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl)
    fun u a hs8 hi4 hs3 hi3 ha_re ha_im ↦ ?_
  have hdvd : ((m₁ + k₁ - 1) * (m₁ + k₁ + 1)) % 3 = 0 := by
    rcases hm1 with h | h
    · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (show (m₁ + k₁ - 1) % 3 = 0 by omega)
      rw [ht, mul_assoc, Int.mul_emod_right]
    · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (show (m₁ + k₁ + 1) % 3 = 0 by omega)
      rw [ht, mul_comm _ (3 * t), mul_assoc, Int.mul_emod_right]
  have hpoly1 : ((m₁ + k₁ + 1) ^ 2 + (2 * m₁ + 2 * k₁) ^ 2 - (m₁ + 2)) * 1 -
      (2 * (m₁ + k₁ + 1) * (2 * m₁ + 2 * k₁) - 2 * k₁) * 1 =
      (m₁ + k₁ - 1) * (m₁ + k₁ + 1) - 3 * m₁ := by ring
  have hpoly2 : -((m₁ + k₁ + 1) ^ 2 + (2 * m₁ + 2 * k₁) ^ 2 - (m₁ + 2)) * 1 +
      (2 * (m₁ + k₁ + 1) * (2 * m₁ + 2 * k₁) - 2 * k₁) * 1 =
      -((m₁ + k₁ - 1) * (m₁ + k₁ + 1)) + 3 * m₁ := by ring
  exact check_six_div_of_mod (by omega) _ _ rfl rfl (by omega) (by omega)
    1 1 (by omega) (by omega) (m₁ + k₁ + 1) (2 * m₁ + 2 * k₁) (m₁ + 2) (2 * k₁)
    (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
    (by rw [hpoly1]; omega) (by rw [hpoly2]; omega)

private lemma case1_sub_choice2 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m₁ k₁ : ℤ} (hm1 : m₁ % 3 = 1) (hk1 : k₁ % 3 = 2) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨16 * m₁ + 2, 8 * k₁⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  refine case1_sub_of_u_ten_one hd4 hneg1 h6 (Or.inr rfl) (Or.inl rfl)
    fun u a hs8 hi4 hs3 hi3 ha_re ha_im ↦ ?_
  exact check_six_div_of_mod (by omega) _ _ rfl rfl (by omega) (by omega)
    2 1 (by omega) (by omega) 2 0 0 1
    (by omega) (by omega) (by dsimp; omega) (by dsimp; omega) (by decide) (by decide)

private lemma case1_sub_choice3 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m₁ k₁ : ℤ} (hm1 : m₁ % 3 = 2) (hk1 : k₁ % 3 = 1) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨16 * m₁ + 2, 8 * k₁⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  have h3n : 3 * (⟨16 * m₁ + 2, 8 * k₁⟩ : ℤ√d) = 6 * ⟨8 * m₁ + 1, 4 * k₁⟩ := by
    ext <;> simp <;> ring
  refine infinite_quadruple_of_six_family (Or.inl rfl) hd4 h3n (by dsimp; omega)
    (by dsimp; omega)
    (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
    (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
    (fun _ ha ↦ ha.1) fun u ⟨hu_n, hu_re, hu_im⟩ ↦ ?_
  refine ⟨-star u, mul_neg_star_eq_of_norm hu_n, ?_⟩
  obtain ⟨qu, hqu⟩ : ∃ q, u.re = 12 * q + 2 := ⟨u.re / 12, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q, u.im = 6 * q + 1 := ⟨u.im / 6, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 12 * q + 10 := ⟨d / 12, by omega⟩
  set sre := (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).re
  set sim := (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).im
  have hsre_8 : sre = 8 * (-12 * qu * m₁ - 2 * m₁ + (6 * qd + 5) * (6 * qv + 1) * k₁) := by
    change (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).re = _
    rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star,
      Zsqrtd.im_star]
    dsimp; rw [hqu, hqv, hqd]; ring
  have hsre_6 : sre = 6 * (-16 * qu * m₁ - 3 * m₁ + 48 * qd * qv * k₁ + 8 * qd * k₁ +
      40 * qv * k₁ + 6 * k₁) + 2 * (m₁ + 2 * k₁) := by
    rw [hsre_8]; ring
  have hsim_6 : sim = 6 * (2 * qv - 8 * qu * k₁ - k₁ + 8 * qv * m₁ + m₁) +
      2 * (m₁ - k₁ + 1) := by
    change (u + (-star u) * ⟨8 * m₁ + 1, 4 * k₁⟩).im = _
    rw [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star,
      Zsqrtd.im_star]
    dsimp; rw [hqu, hqv]; ring
  have hsim_4 : sim = 4 * (3 * qv - (12 * qu + 2) * k₁ + 2 * (6 * qv + 1) * m₁) + 2 := by
    rw [hsim_6]; ring
  refine ⟨by omega, by omega, fun a ⟨_, ha_re, ha_im⟩ ↦ ?_⟩
  exact check_six_div_of_mod (by omega) sre sim rfl rfl (by omega) (by omega)
    1 2 (by omega) (by omega) 0 0 1 2
    (by omega) (by omega) (by dsimp; omega) (by dsimp; omega) (by decide) (by decide)

/-- Infinitely many $D((4m + 2) + 4k\sqrt{d})$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$ when
$m$ and $k$ are both even and $(m, k) \not\equiv (0, 0) \pmod{(12, 6)}$. -/
theorem theorem1_3_case1 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 2 = 0) (hk : k % 2 = 0)
    (hmk : ¬ (m % 12 = 0 ∧ k % 6 = 0)) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k⟩ 4}.Infinite := by
  rcases (by omega : m % 4 = 2 ∨ m % 4 = 0) with hm4 | hm4
  · exact theorem1_3_case1_mod4_two hd4 hneg1 h6 hm4 hk
  · obtain ⟨m₁, rfl⟩ : ∃ m₁, m = 4 * m₁ := ⟨m / 4, by omega⟩
    obtain ⟨k₁, rfl⟩ : ∃ k₁, k = 2 * k₁ := ⟨k / 2, by omega⟩
    have hn_eq : (⟨4 * (4 * m₁) + 2, 4 * (2 * k₁)⟩ : ℤ√d) = ⟨16 * m₁ + 2, 8 * k₁⟩ := by
      ext <;> simp <;> ring
    rw [hn_eq]
    have hs : (m₁ + k₁) % 3 = 1 ∨ (m₁ + k₁) % 3 = 2 ∨
        (m₁ % 3 = 1 ∧ k₁ % 3 = 2) ∨ (m₁ % 3 = 2 ∧ k₁ % 3 = 1) := by omega
    rcases hs with h1 | h2 | ⟨hm1, hk1⟩ | ⟨hm1, hk1⟩
    · exact case1_sub_choice1 hd4 hneg1 h6 (Or.inl h1)
    · exact case1_sub_choice1 hd4 hneg1 h6 (Or.inr h2)
    · exact case1_sub_choice2 hd4 hneg1 h6 hm1 hk1
    · exact case1_sub_choice3 hd4 hneg1 h6 hm1 hk1

/-! ### Case II: $m$ even and $k$ odd -/

/-- Infinitely many $D((4m + 2) + 4k\sqrt{d})$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$ when
$m$ is even and $k$ is odd. -/
theorem theorem1_3_case2 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 2 = 0) (hk : k % 2 = 1) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k⟩ 4}.Infinite := by
  refine infinite_quadruple_w_two_or_four (Or.inl rfl) hd4 hneg1 h6 (three_mul_eq_six_mul m k)
    (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
    fun u ⟨hu_n, hu_re, hu_im⟩ ↦ ?_
  refine ⟨star u, mul_star_eq_of_norm hu_n, ?_⟩
  obtain ⟨qu, hqu⟩ : ∃ q, u.re = 4 * q := ⟨u.re / 4, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q, u.im = 2 * q + 1 := ⟨u.im / 2, by omega⟩
  obtain ⟨qm, hqm⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
  obtain ⟨qk, hqk⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 4 * q + 2 := ⟨d / 4, by omega⟩
  have hre : (u + star u * ⟨2 * m + 1, 2 * k⟩).re =
      8 * (qu * (2 * qm + 1) - (2 * qd + 1) * (2 * qv + 1) * qk -
        2 * qd * qv - qd - qv) - 4 := by
    rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    dsimp
    rw [hqu, hqv, hqm, hqk, hqd]
    ring
  have him : (u + star u * ⟨2 * m + 1, 2 * k⟩).im =
      4 * (2 * qu * (2 * qk + 1) - (2 * qv + 1) * qm) := by
    rw [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    dsimp
    rw [hqu, hqv, hqm, hqk]
    ring
  refine ⟨by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩

/-! ### Case III: $m$ odd and $k$ even, with counterexample to printed formulas -/

/-- Counterexample in $\mathbb{Z}[\sqrt{10}]$ at $n = 6$ ($m = 1$, $k = 0$) showing that the
printed $r$ and $b$ formulas in the odd-$m$, even-$k$ case produce values satisfying
$a b + n = r^2$, while $a + 2 r \ne (\alpha_1 + \alpha_2)/2$ and
$\{a, b, a + b + 2 r, a + 4 b + 4 r\}$ fails to be a $D(n)$-quadruple. -/
theorem erratum_sec4_case3_printed_not_quadruple :
    let n : ℤ√10 := ⟨6, 0⟩
    let a : ℤ√10 := ⟨2, 0⟩
    let r_bad : ℤ√10 := ⟨2, 2⟩
    let b_bad : ℤ√10 := ⟨19, 4⟩
    let α₁ : ℤ√10 := ⟨-2, 1⟩
    let α₂ : ℤ√10 := ⟨6, 3⟩
    3 * n = α₁ * α₂ ∧
      r_bad =
        ⟨12 * 0 * 1 + 2 * 1 + 10 * (6 * 0 * 0 + 0),
          12 * 0 * 0 + 2 * 0 + 6 * 0 * 1 + 1 + 6 * 0 + 1⟩ ∧
      b_bad =
        ⟨((⟨r_bad.re ^ 2 + 10 * r_bad.im ^ 2 - 4 * 1 - 2,
              2 * r_bad.re * r_bad.im - 4 * 0⟩ : ℤ√10) * ⟨6 * 0 + 1, -6 * 0⟩).re / 2,
          ((⟨r_bad.re ^ 2 + 10 * r_bad.im ^ 2 - 4 * 1 - 2,
              2 * r_bad.re * r_bad.im - 4 * 0⟩ : ℤ√10) * ⟨6 * 0 + 1, -6 * 0⟩).im / 2⟩ ∧
      a * b_bad + n = r_bad ^ 2 ∧
      a + 2 * r_bad ≠ ⟨(α₁ + α₂).re / 2, (α₁ + α₂).im / 2⟩ ∧
      ¬ ({a, b_bad, a + b_bad + 2 * r_bad, a + 4 * b_bad + 4 * r_bad} :
        Finset (ℤ√10)).IsRingDiophantineTuple n 4 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro hquad
  have had : (⟨2, 0⟩ : ℤ√10) ≠ (⟨2, 0⟩ : ℤ√10) + 4 * ⟨19, 4⟩ + 4 * ⟨2, 2⟩ := by decide
  have hsq := hquad.isSquare_of_ne (a := (⟨2, 0⟩ : ℤ√10))
    (b := (⟨2, 0⟩ : ℤ√10) + 4 * ⟨19, 4⟩ + 4 * ⟨2, 2⟩) (by simp) (by simp) had
  have hprod : (⟨2, 0⟩ : ℤ√10) * ((⟨2, 0⟩ : ℤ√10) + 4 * ⟨19, 4⟩ + 4 * ⟨2, 2⟩) + ⟨6, 0⟩ =
      ⟨178, 48⟩ := by decide
  rw [hprod] at hsq
  exact not_isSquare_of_norm_between_sq (k := 92) (by decide)
    (by rw [Zsqrtd.norm_def]; decide) (by rw [Zsqrtd.norm_def]; decide) hsq

/-- Infinitely many $D((4m + 2) + 4k\sqrt{d})$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$ when
$m$ is odd and $k$ is even. -/
theorem theorem1_3_case3 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 2 = 1) (hk : k % 2 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k⟩ 4}.Infinite := by
  refine infinite_quadruple_w_two_or_four (Or.inl rfl) hd4 hneg1 h6 (three_mul_eq_six_mul m k)
    (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inr rfl) (Or.inl rfl))
    fun u ⟨hu_n, hu_re, hu_im⟩ ↦ ?_
  refine ⟨-star u, mul_neg_star_eq_of_norm hu_n, ?_⟩
  obtain ⟨qu, hqu⟩ : ∃ q, u.re = 4 * q + 2 := ⟨u.re / 4, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q, u.im = 2 * q + 1 := ⟨u.im / 2, by omega⟩
  obtain ⟨qm, hqm⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
  obtain ⟨qk, hqk⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 2 * q := ⟨d / 2, by omega⟩
  have hre : (u + (-star u) * ⟨2 * m + 1, 2 * k⟩).re =
      8 * (-2 * qu * qm - qu - qm + qd * (2 * qv + 1) * qk) - 4 := by
    rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star,
      Zsqrtd.im_star]
    dsimp
    rw [hqu, hqv, hqm, hqk, hqd]
    ring
  have him : (u + (-star u) * ⟨2 * m + 1, 2 * k⟩).im =
      4 * (-4 * qu * qk - 2 * qk + (2 * qv + 1) * (qm + 1)) := by
    rw [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star,
      Zsqrtd.im_star]
    dsimp
    rw [hqu, hqv, hqm, hqk]
    ring
  refine ⟨by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩

/-! ### Case IV: both $m$ and $k$ odd, with counterexample and repair -/

/-- Counterexample in $\mathbb{Z}[\sqrt{10}]$ at $n = 6 + 4\sqrt{10}$ ($m_1 = k_1 = 0$) showing
that the printed $r$ and $b$ formulas in the $m \equiv 1 \pmod{4}$, odd-$k$ case produce values
satisfying $a b + n = r^2$, while $a + 2 r \ne (\alpha_1 + \alpha_2)/2$ and
$\{a, b, a + b + 2 r, a + 4 b + 4 r\}$ fails to be a $D(n)$-quadruple. -/
theorem erratum_sec4_case4_printed_not_quadruple :
    let n : ℤ√10 := ⟨6, 4⟩
    let a : ℤ√10 := ⟨98, 31⟩
    let r_bad : ℤ√10 := ⟨-40, -22⟩
    let b_bad : ℤ√10 := ⟨-14362, 4561⟩
    let α₁ : ℤ√10 := ⟨4, -1⟩
    let α₂ : ℤ√10 := ⟨32, 11⟩
    3 * n = α₁ * α₂ ∧
      a = ⟨12 * 8 + 2, 6 * 5 + 1⟩ ∧
      a.norm = -6 ∧
      r_bad =
        ⟨24 * 0 * 0 + 12 * 0 + 8 * 0 + 4 + (10 / 2) * (12 * 0 * 0 + 6 * 0 + 2 * 0 + 1) -
            6 * 8 - 1,
          12 * 0 * 0 + 6 * 0 + 4 * 0 - 3 * 8 + 2 + 12 * 0 * 0 + 3 * 0 + 2 * 0⟩ ∧
      b_bad =
        ⟨((⟨r_bad.re ^ 2 + 10 * r_bad.im ^ 2 - 16 * 0 - 6,
              2 * r_bad.re * r_bad.im - 8 * 0 - 4⟩ : ℤ√10) *
            ⟨12 * 8 + 2, -6 * 5 - 1⟩).re / (-6),
          ((⟨r_bad.re ^ 2 + 10 * r_bad.im ^ 2 - 16 * 0 - 6,
              2 * r_bad.re * r_bad.im - 8 * 0 - 4⟩ : ℤ√10) *
            ⟨12 * 8 + 2, -6 * 5 - 1⟩).im / (-6)⟩ ∧
      a * b_bad + n = r_bad ^ 2 ∧
      a + 2 * r_bad ≠ ⟨(α₁ + α₂).re / 2, (α₁ + α₂).im / 2⟩ ∧
      ¬ ({a, b_bad, a + b_bad + 2 * r_bad, a + 4 * b_bad + 4 * r_bad} :
        Finset (ℤ√10)).IsRingDiophantineTuple n 4 := by
  dsimp only
  refine ⟨by decide, by decide, by rw [Zsqrtd.norm_def]; decide, by decide, by decide,
    by decide, by decide, ?_⟩
  intro hquad
  have had : (⟨98, 31⟩ : ℤ√10) ≠ (⟨98, 31⟩ : ℤ√10) + 4 * ⟨-14362, 4561⟩ + 4 * ⟨-40, -22⟩ := by
    decide
  have hsq := hquad.isSquare_of_ne (a := (⟨98, 31⟩ : ℤ√10))
    (b := (⟨98, 31⟩ : ℤ√10) + 4 * ⟨-14362, 4561⟩ + 4 * ⟨-40, -22⟩) (by simp) (by simp) had
  have hprod : (⟨98, 31⟩ : ℤ√10) * ((⟨98, 31⟩ : ℤ√10) + 4 * ⟨-14362, 4561⟩ + 4 * ⟨-40, -22⟩) +
      ⟨6, 4⟩ = ⟨1996, -480⟩ := by decide
  rw [hprod] at hsq
  exact not_isSquare_of_norm_between_sq (k := 1296) (by decide)
    (by rw [Zsqrtd.norm_def]; decide) (by rw [Zsqrtd.norm_def]; decide) hsq

private lemma theorem1_3_case4_mod4_three {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 4 = 3) (hk : k % 2 = 1) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k⟩ 4}.Infinite := by
  refine infinite_quadruple_w_two_or_four (Or.inr rfl) hd4 hneg1 h6 (three_mul_eq_six_mul m k)
    (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inr rfl) (Or.inl rfl))
    fun u ⟨hu_n, hu_re, hu_im⟩ ↦ ?_
  refine ⟨-star u, mul_neg_star_eq_of_norm hu_n, ?_⟩
  obtain ⟨qu, hqu⟩ : ∃ q, u.re = 4 * q + 2 := ⟨u.re / 4, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q, u.im = 2 * q + 1 := ⟨u.im / 2, by omega⟩
  obtain ⟨qm, hqm⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  obtain ⟨qk, hqk⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 4 * q + 2 := ⟨d / 4, by omega⟩
  have hre : (u + (-star u) * ⟨2 * m + 1, 2 * k⟩).re =
      8 * (-4 * qu * qm - 3 * qu - 2 * qm + (2 * qd + 1) * (2 * qv + 1) * qk +
        2 * qd * qv + qd + qv - 1) := by
    rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star,
      Zsqrtd.im_star]
    dsimp
    rw [hqu, hqv, hqm, hqk, hqd]
    ring
  have him : (u + (-star u) * ⟨2 * m + 1, 2 * k⟩).im =
      8 * (-2 * qu * qk - qu - qk + (2 * qv + 1) * (qm + 1)) - 4 := by
    rw [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_star,
      Zsqrtd.im_star]
    dsimp
    rw [hqu, hqv, hqm, hqk]
    ring
  refine ⟨by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩⟩

private lemma case4_u_four_five_sum {d : ℤ} (hd48 : d % 48 = 10) {u : ℤ√d}
    (hu_re : u.re % 12 = 4) (hu_im : u.im % 6 = 5) (m₁ k₁ : ℤ) :
    let sre := (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).re
    let sim := (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).im
    sre % 8 = 4 ∧ sim % 4 = 2 ∧
      (sre / 2 - (m₁ + 2 * k₁)) % 3 = 0 ∧ (sim / 2 - (m₁ + 2 * k₁ + 2)) % 3 = 0 := by
  obtain ⟨qu, hqu⟩ : ∃ q, u.re = 12 * q + 4 := ⟨u.re / 12, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q, u.im = 6 * q + 5 := ⟨u.im / 6, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 12 * q + 10 := ⟨d / 12, by omega⟩
  have hsre_8 : (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).re =
      8 * (12 * qu * m₁ + 6 * qu + 4 * m₁ + 2 -
        (36 * qd * qv + 30 * qd + 30 * qv + 25) * k₁ - 18 * qd * qv - 15 * qd - 15 * qv - 13) +
        4 := by
    rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    dsimp; rw [hqu, hqv, hqd]; ring
  have hsre_6 : (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).re =
      6 * (16 * qu * m₁ + 8 * qu + 5 * m₁ - 48 * qd * qv * k₁ - 24 * qd * qv -
        40 * qd * k₁ - 20 * qd - 40 * qv * k₁ - 20 * qv - 34 * k₁ - 14) + 2 * (m₁ + 2 * k₁) := by
    rw [hsre_8]; ring
  have hsim_6 : (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).im =
      6 * (8 * qu * k₁ + 4 * qu + 2 * k₁ - 8 * qv * m₁ - 7 * m₁ - 2 * qv - 1) +
        2 * (m₁ + 2 * k₁ + 2) := by
    rw [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    dsimp; rw [hqu, hqv]; ring
  have hsim_4 : (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).im =
      4 * (-3 * qv + (3 * qu + 1) * (4 * k₁ + 2) - 2 * (6 * qv + 5) * m₁ - 3) + 2 := by
    rw [hsim_6]; ring
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma case4_sub_of_u_four_five {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m₁ k₁ sa₁ sa₂ : ℤ} (hsa₁ : sa₁ = 2 ∨ sa₁ = 10)
    (hsa₂ : sa₂ = 1 ∨ sa₂ = 5)
    (hcheck : ∀ u a : ℤ√d,
      (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).re % 8 = 4 →
      (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).im % 4 = 2 →
      ((u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).re / 2 - (m₁ + 2 * k₁)) % 3 = 0 →
      ((u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).im / 2 - (m₁ + 2 * k₁ + 2)) % 3 = 0 →
      a.re % 12 = sa₁ → a.im % 6 = sa₂ →
      let c : ℤ√d := ⟨(u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).re / 2,
        (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).im / 2⟩
      (c.re - a.re) % 4 = 0 ∧ (c.im - a.im) % 2 = 0 ∧
        let r : ℤ√d := ⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩
        ((r ^ 2 - (⟨16 * m₁ + 6, 8 * k₁ + 4⟩ : ℤ√d)) * star a).re % 3 = 0 ∧
        ((r ^ 2 - (⟨16 * m₁ + 6, 8 * k₁ + 4⟩ : ℤ√d)) * star a).im % 3 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨16 * m₁ + 6, 8 * k₁ + 4⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  have h3n : 3 * (⟨16 * m₁ + 6, 8 * k₁ + 4⟩ : ℤ√d) = 6 * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩ := by
    ext <;> simp <;> ring
  refine infinite_quadruple_of_six_family (Or.inr rfl) hd4 h3n (by dsimp; omega)
    (by dsimp; omega)
    (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
    (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 hsa₁ hsa₂)
    (fun _ ha ↦ ha.1) fun u ⟨hu_n, hu_re, hu_im⟩ ↦ ?_
  obtain ⟨hs8, hi4, hs3, hi3⟩ := case4_u_four_five_sum hd48 hu_re hu_im m₁ k₁
  refine ⟨star u, mul_star_eq_of_norm hu_n, by omega, by omega, fun a ⟨_, ha_re, ha_im⟩ ↦
    hcheck u a hs8 hi4 hs3 hi3 ha_re ha_im⟩

private lemma case4_sub_choice1 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m₁ k₁ : ℤ} (ht : (k₁ - m₁) % 3 = 0 ∨ (k₁ - m₁) % 3 = 1) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨16 * m₁ + 6, 8 * k₁ + 4⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  refine case4_sub_of_u_four_five hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl)
    fun u a hs8 hi4 hs3 hi3 ha_re ha_im ↦ ?_
  have hdvd : ((k₁ - m₁) * (k₁ - m₁ - 1)) % 3 = 0 := by
    rcases ht with h | h
    · obtain ⟨t, ht0⟩ := Int.dvd_of_emod_eq_zero h
      rw [ht0, mul_assoc, Int.mul_emod_right]
    · obtain ⟨t, ht1⟩ := Int.dvd_of_emod_eq_zero (show (k₁ - m₁ - 1) % 3 = 0 by omega)
      rw [ht1, mul_comm _ (3 * t), mul_assoc, Int.mul_emod_right]
  have hpoly1 : ((k₁ - m₁ + 2) ^ 2 + (k₁ - m₁ + 2) ^ 2 - m₁) * 2 -
      (2 * (k₁ - m₁ + 2) * (k₁ - m₁ + 2) - (2 * k₁ + 1)) * 1 =
      2 * ((k₁ - m₁) * (k₁ - m₁ - 1)) + 3 * (4 * (k₁ - m₁) + 3) := by ring
  have hpoly2 : -((k₁ - m₁ + 2) ^ 2 + (k₁ - m₁ + 2) ^ 2 - m₁) * 1 +
      (2 * (k₁ - m₁ + 2) * (k₁ - m₁ + 2) - (2 * k₁ + 1)) * 2 =
      2 * ((k₁ - m₁) * (k₁ - m₁ - 1)) + 3 * (3 * (k₁ - m₁) - k₁ + 2) := by ring
  exact check_six_div_of_mod (by omega) _ _ rfl rfl (by omega) (by omega)
    2 1 (by omega) (by omega) (k₁ - m₁ + 2) (k₁ - m₁ + 2) m₁ (2 * k₁ + 1)
    (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
    (by rw [hpoly1]; omega) (by rw [hpoly2]; omega)

private lemma case4_sub_choice2 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m₁ k₁ : ℤ} (hm1 : m₁ % 3 = 0) (hk1 : k₁ % 3 = 2) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨16 * m₁ + 6, 8 * k₁ + 4⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  refine case4_sub_of_u_four_five hd4 hneg1 h6 (Or.inr rfl) (Or.inl rfl)
    fun u a hs8 hi4 hs3 hi3 ha_re ha_im ↦ ?_
  exact check_six_div_of_mod (by omega) _ _ rfl rfl (by omega) (by omega)
    1 1 (by omega) (by omega) 0 1 0 2
    (by omega) (by omega) (by dsimp; omega) (by dsimp; omega) (by decide) (by decide)

private lemma case4_sub_choice3 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m₁ k₁ : ℤ} (hm1 : m₁ % 3 = 1) (hk1 : k₁ % 3 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨16 * m₁ + 6, 8 * k₁ + 4⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  have h3n : 3 * (⟨16 * m₁ + 6, 8 * k₁ + 4⟩ : ℤ√d) = 6 * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩ := by
    ext <;> simp <;> ring
  refine infinite_quadruple_of_six_family (Or.inr rfl) hd4 h3n (by dsimp; omega)
    (by dsimp; omega)
    (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
    (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
    (fun _ ha ↦ ha.1) fun u ⟨hu_n, hu_re, hu_im⟩ ↦ ?_
  refine ⟨star u, mul_star_eq_of_norm hu_n, ?_⟩
  obtain ⟨qu, hqu⟩ : ∃ q, u.re = 12 * q + 4 := ⟨u.re / 12, by omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q, u.im = 6 * q + 1 := ⟨u.im / 6, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ q, d = 12 * q + 10 := ⟨d / 12, by omega⟩
  set sre := (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).re
  set sim := (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).im
  have hsre_8 : sre = 8 * (12 * qu * m₁ + 6 * qu + 4 * m₁ + 2 -
      (36 * qd * qv + 6 * qd + 30 * qv + 5) * k₁ - 18 * qd * qv - 3 * qd - 15 * qv - 3) +
      4 := by
    change (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).re = _
    rw [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    dsimp; rw [hqu, hqv, hqd]; ring
  have hsre_6 : sre = 6 * (16 * qu * m₁ + 8 * qu + 5 * m₁ - 48 * qd * qv * k₁ -
      24 * qd * qv - 8 * qd * k₁ - 4 * qd - 40 * qv * k₁ - 20 * qv - 7 * k₁ - 1) +
      2 * (m₁ + k₁ + 1) := by
    rw [hsre_8]; ring
  have hsim_6 : sim = 6 * (8 * qu * k₁ + 4 * qu + 2 * k₁ - 8 * qv * m₁ - m₁ -
      2 * qv + 1) + 2 * (2 * k₁ - m₁) := by
    change (u + star u * ⟨8 * m₁ + 3, 4 * k₁ + 2⟩).im = _
    rw [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
    dsimp; rw [hqu, hqv]; ring
  have hsim_4 : sim = 4 * (-3 * qv + (3 * qu + 1) * (4 * k₁ + 2) - 2 * (6 * qv + 1) * m₁ - 1) +
      2 := by
    rw [hsim_6]; ring
  refine ⟨by omega, by omega, fun a ⟨_, ha_re, ha_im⟩ ↦ ?_⟩
  exact check_six_div_of_mod (by omega) sre sim rfl rfl (by omega) (by omega)
    2 2 (by omega) (by omega) 0 0 1 1
    (by omega) (by omega) (by dsimp; omega) (by dsimp; omega) (by decide) (by decide)

/-- Infinitely many $D((4m + 2) + 4k\sqrt{d})$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$ when
$m$ and $k$ are both odd and $(m, k) \not\equiv (9, 3) \pmod{(12, 6)}$. -/
theorem theorem1_3_case4 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 2 = 1) (hk : k % 2 = 1)
    (hmk : ¬ (m % 12 = 9 ∧ k % 6 = 3)) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k⟩ 4}.Infinite := by
  rcases (by omega : m % 4 = 3 ∨ m % 4 = 1) with hm4 | hm4
  · exact theorem1_3_case4_mod4_three hd4 hneg1 h6 hm4 hk
  · obtain ⟨m₁, rfl⟩ : ∃ m₁, m = 4 * m₁ + 1 := ⟨m / 4, by omega⟩
    obtain ⟨k₁, rfl⟩ : ∃ k₁, k = 2 * k₁ + 1 := ⟨k / 2, by omega⟩
    have hn_eq : (⟨4 * (4 * m₁ + 1) + 2, 4 * (2 * k₁ + 1)⟩ : ℤ√d) =
        ⟨16 * m₁ + 6, 8 * k₁ + 4⟩ := by
      ext <;> simp <;> ring
    rw [hn_eq]
    have hs : (k₁ - m₁) % 3 = 0 ∨ (k₁ - m₁) % 3 = 1 ∨
        (m₁ % 3 = 0 ∧ k₁ % 3 = 2) ∨ (m₁ % 3 = 1 ∧ k₁ % 3 = 0) := by omega
    rcases hs with h0 | h1 | ⟨hm1, hk1⟩ | ⟨hm1, hk1⟩
    · exact case4_sub_choice1 hd4 hneg1 h6 (Or.inl h0)
    · exact case4_sub_choice1 hd4 hneg1 h6 (Or.inr h1)
    · exact case4_sub_choice2 hd4 hneg1 h6 hm1 hk1
    · exact case4_sub_choice3 hd4 hneg1 h6 hm1 hk1

/-! ### Main theorem -/

/-- For $d \equiv 2 \pmod{4}$ with $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ solvable in integers,
and any integers $m, k$ with $(m, k) \not\equiv (9, 3), (0, 0) \pmod{(12, 6)}$, there exist
infinitely many $D((4m + 2) + 4k\sqrt{d})$-quadruples in $\mathbb{Z}[\sqrt{d}]$. -/
theorem theorem1_3 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ}
    (hmk : ¬ (m % 12 = 9 ∧ k % 6 = 3) ∧ ¬ (m % 12 = 0 ∧ k % 6 = 0)) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m + 2, 4 * k⟩ 4}.Infinite := by
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm | hm <;>
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
  · exact theorem1_3_case1 hd4 hneg1 h6 hm hk hmk.2
  · exact theorem1_3_case2 hd4 hneg1 h6 hm hk
  · exact theorem1_3_case3 hd4 hneg1 h6 hm hk
  · exact theorem1_3_case4 hd4 hneg1 h6 hm hk hmk.1

end Papers.arxiv_2302_04145
