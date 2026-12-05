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
# Infinitely Many $D(4m, 4k)$-Quadruples in $\mathbb{Z}[\sqrt{4k + 2}]$

This module formalizes Section 3 of Chakraborty, Gupta, and Hoque, *Diophantine
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{4k + 2}]$* (`arXiv:2302.04145`), establishing the existence
of infinitely many $D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$ for $n = 4m + 4k\sqrt{d}$
whenever $(m, k) \not\equiv (5, 3) \pmod{(6, 6)}$, together with the Section 3
counterexamples and sharp repairs.

## Main declarations

- `Papers.arxiv_2302_04145.theorem1_2_case1`: the case $m$ even, $k$ even.
- `Papers.arxiv_2302_04145.theorem1_2_neg12_repaired`: the repaired exceptional case $n = -12$.
- `Papers.arxiv_2302_04145.erratum_sec3_m1_k1_zero_eq_four`,
  `Papers.arxiv_2302_04145.erratum_sec3_neg12_printed_collapses`: explicit counterexamples to
  the two Section 3 printed-statement discrepancies.
- `Papers.arxiv_2302_04145.theorem1_2_case2`: the case $m$ odd, $k$ even.
- `Papers.arxiv_2302_04145.theorem1_2_case3`: the case $m$ even, $k$ odd.
- `Papers.arxiv_2302_04145.theorem1_2_case4`: the case $m$ odd, $k$ odd with
  $(m, k) \not\equiv (5, 3) \pmod{(6, 6)}$.
- `Papers.arxiv_2302_04145.theorem1_2`: the full $(4m, 4k)$ existence theorem.

## Source correspondence

* `main.tex` (`arXiv:2302.04145`):
  * `\label{1.2}` (L119--121): `theorem1_2`.
  * Section 3, Case I (L180--189): `theorem1_2_case1`.
  * Section 3, Case II (L191--228): `theorem1_2_case2`, `theorem1_2_neg12_repaired`.
  * Section 3, Case III (L229--240): `theorem1_2_case3`.
  * Section 3, Case IV (L241--315): `theorem1_2_case4`.

## Formalization notes

* At L213 in `arXiv:2302.04145`, Case II asserts that $(m_1, k_1) = (0, 0)$ yields $n = 1$;
  in fact $n = (4(2 m_1 + 1), 4(2 k_1)) = (4, 0) = 4 \ne 1$ (`erratum_sec3_m1_k1_zero_eq_four`).
  The conclusion remains valid because infinitely many $D(4)$-quadruples exist in
  $\mathbb{Z}[\sqrt{d}]$ (`infinite_quadruple_four_of_not_isSquare`).
* At L220--223 in `arXiv:2302.04145`, for $n = -12$ with $\alpha_1 = -18$, $\alpha_2 = 2$, and
  $a = 4(6 a_1 + 1, 6 b_1)$, the paper prints $r = (-2 - 12 a_1, -12 b_1)$ and
  $b = ((1 + 6 a_1, 6 b_1)^2 + 3)(6 a_1 + 1, -6 b_1)$. This satisfies $a + 2r = 0$ rather than
  $a + 2r = -8$, collapsing $a + b + 2r = b$ so the quadruple has at most three distinct elements
  (`erratum_sec3_neg12_printed_collapses`). Replacing $r$ with $r = (-6 - 12 a_1, -12 b_1)$ and
  $b$ with $((3 + 6 a_1, 6 b_1)^2 + 3)(6 a_1 + 1, -6 b_1)$ yields $a + 2r = -8$ and
  $ab - 12 = r^2$, repairing the construction (`theorem1_2_neg12_repaired`).
-/

public section

namespace Papers.arxiv_2302_04145

open PaperLib

/-! ### Shared helpers for Euler families and divisibility in $\mathbb{Z}[\sqrt{d}]$ -/

private lemma zsqrtd_isDomain_of_emod_four_eq_two {d : ℤ} (hd4 : d % 4 = 2) :
    IsDomain (ℤ√d) := by
  have hd : ¬ IsSquare d := Zsqrtd.not_isSquare_of_emod_four_eq_two hd4
  have : NoZeroDivisors (ℤ√d) := ⟨fun {a b} hab ↦ by
    rcases mul_eq_zero.mp (by rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero] :
        a.norm * b.norm = 0) with ha | hb
    · exact Or.inl ((Zsqrtd.norm_eq_zero (fun r hr ↦ hd ⟨r, hr⟩) a).mp ha)
    · exact Or.inr ((Zsqrtd.norm_eq_zero (fun r hr ↦ hd ⟨r, hr⟩) b).mp hb)⟩
  exact NoZeroDivisors.to_isDomain (ℤ√d)

private lemma zsqrtd_charZero (d : ℤ) : CharZero (ℤ√d) := by
  refine ⟨fun m n h ↦ ?_⟩
  have hre : ((m : ℤ√d).re) = ((n : ℤ√d).re) := congrArg Zsqrtd.re h
  simp only [Zsqrtd.re_natCast] at hre
  exact Int.ofNat.inj hre

private lemma euler_four_mk {d : ℤ} (hd4 : d % 4 = 2) {m k : ℤ}
    (hc : (⟨m + 3, k⟩ : ℤ√d) ≠ 0)
    (hc2 : (⟨m + 3, k⟩ : ℤ√d) ^ 2 ≠ 4 * ⟨4 * m, 4 * k⟩)
    {A : Set (ℤ√d)} (hA : A.Infinite)
    (hrel : ∀ a ∈ A, ∃ r b : ℤ√d, a + 2 * r = ⟨m + 3, k⟩ ∧ a * b + ⟨4 * m, 4 * k⟩ = r ^ 2) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m, 4 * k⟩ 4}.Infinite := by
  have := zsqrtd_isDomain_of_emod_four_eq_two hd4
  have := zsqrtd_charZero d
  have h3n : 3 * (⟨4 * m, 4 * k⟩ : ℤ√d) =
      (⟨m + 3, k⟩ + ⟨3 - m, -k⟩) * (⟨m + 3, k⟩ - ⟨3 - m, -k⟩) := by
    apply Zsqrtd.ext <;> simp <;> ring
  exact Finset.infinite_isRingDiophantineTuple_four_of_euler h3n hc hc2 hA hrel

private lemma c_ne_and_sq_ne_of_even_m {d m k : ℤ} (hd4 : d % 4 = 2) (hm : m % 2 = 0) :
    (⟨m + 3, k⟩ : ℤ√d) ≠ 0 ∧ (⟨m + 3, k⟩ : ℤ√d) ^ 2 ≠ 4 * ⟨4 * m, 4 * k⟩ := by
  refine ⟨fun h0 ↦ ?_, fun hsq ↦ ?_⟩
  · have hre := congrArg Zsqrtd.re h0
    simp at hre
    omega
  · have hre := congrArg Zsqrtd.re hsq
    simp only [sq, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero] at hre
    norm_num at hre
    have h1 : ((m + 3) * (m + 3)) % 2 = 1 := by
      have hm3 : (m + 3) % 2 = 1 := by omega
      rw [Int.mul_emod, hm3]; decide
    have h2 : (d * k * k) % 2 = 0 := by
      rw [mul_assoc, Int.mul_emod, show d % 2 = 0 by omega]; simp
    omega

private lemma exists_r_b_of_norm_pm_one {d K : ℤ} (hK : K = 1 ∨ K = -1) {a c n : ℤ√d}
    (hnorm : a.norm = K) (hre : (c.re - a.re) % 2 = 0) (him : (c.im - a.im) % 2 = 0) :
    ∃ r b : ℤ√d, a + 2 * r = c ∧ a * b + n = r ^ 2 := by
  have hK0 : K ≠ 0 := by rcases hK with rfl | rfl <;> decide
  refine exists_r_b_of_dvd_norm hK0 hnorm hre him ?_ ?_ <;>
    rcases hK with rfl | rfl <;> simp

private lemma infinite_image_mul_intCast {d c : ℤ} (hc : c ≠ 0) {P : ℤ√d → Prop}
    (hinf : {z : ℤ√d | P z}.Infinite) :
    {a : ℤ√d | ∃ z : ℤ√d, P z ∧ a = (c : ℤ√d) * z}.Infinite := by
  have hinj : Function.Injective (fun z : ℤ√d ↦ (c : ℤ√d) * z) := by
    intro x y hxy
    have hre : c * x.re = c * y.re := by
      simpa [Zsqrtd.re_mul] using congrArg Zsqrtd.re hxy
    have him : c * x.im = c * y.im := by
      simpa [Zsqrtd.im_mul] using congrArg Zsqrtd.im hxy
    exact Zsqrtd.ext (mul_left_cancel₀ hc hre) (mul_left_cancel₀ hc him)
  refine (hinf.image hinj.injOn).mono ?_
  rintro a ⟨z, hz, rfl⟩
  exact ⟨z, hz, rfl⟩

/-! ### Section 3 Case I: $m$ even and $k$ even -/

/-- Whenever $d \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, infinitely many $D(4m, 4k)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$
for all even integers $m, k \in \mathbb{Z}$. -/
theorem theorem1_2_case1 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 2 = 0) (hk : k % 2 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m, 4 * k⟩ 4}.Infinite := by
  obtain ⟨hc, hc2⟩ := c_ne_and_sq_ne_of_even_m (d := d) (k := k) hd4 hm
  refine euler_four_mk hd4 hc hc2
    (Zsqrtd.infinite_norm_eq_one_mod_six hd4 hneg1 h6) fun a ⟨ha_n, ha_r, ha_i⟩ ↦ ?_
  exact exists_r_b_of_norm_pm_one (Or.inl rfl) ha_n (by dsimp; omega) (by dsimp; omega)

/-! ### Section 3 Discrepancies and the repaired case $n = -12$ -/

/-- For $(m_1, k_1) = (0, 0)$ in the representation $n = (4(2 m_1 + 1), 4(2 k_1))$, the parameter
is $n = 4$ rather than $1$. -/
theorem erratum_sec3_m1_k1_zero_eq_four (d : ℤ) :
    (⟨4 * (2 * 0 + 1), 4 * (2 * 0)⟩ : ℤ√d) = 4 ∧ (4 : ℤ√d) ≠ 1 := by
  refine ⟨by ext <;> simp, fun h ↦ ?_⟩
  have hre := congrArg Zsqrtd.re h
  simp at hre

/-- For $n = -12$ and $a = 4(6 a_1 + 1, 6 b_1)$, the printed values $r_{\mathrm{bad}} = (-2 -
12 a_1, -12 b_1)$ and $b_{\mathrm{bad}} = ((1 + 6 a_1, 6 b_1)^2 + 3)(6 a_1 + 1, -6 b_1)$
satisfy $a + 2 r_{\mathrm{bad}} = 0$ and $a + b_{\mathrm{bad}} + 2 r_{\mathrm{bad}} =
b_{\mathrm{bad}}$, collapsing the candidate quadruple to at most three distinct elements. -/
theorem erratum_sec3_neg12_printed_collapses {d : ℤ} (a₁ b₁ : ℤ) :
    let a : ℤ√d := 4 * ⟨6 * a₁ + 1, 6 * b₁⟩
    let r_bad : ℤ√d := ⟨-2 - 12 * a₁, -12 * b₁⟩
    let b_bad : ℤ√d := (⟨1 + 6 * a₁, 6 * b₁⟩ ^ 2 + 3) * ⟨6 * a₁ + 1, -6 * b₁⟩
    a + 2 * r_bad = 0 ∧
      a + b_bad + 2 * r_bad = b_bad ∧
      ({a, b_bad, a + b_bad + 2 * r_bad, a + 4 * b_bad + 4 * r_bad} : Finset (ℤ√d)).card ≤ 3 := by
  intro a r_bad b_bad
  have h0 : a + 2 * r_bad = 0 := by
    apply Zsqrtd.ext <;> simp only [a, r_bad, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul,
      Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_zero, Zsqrtd.im_zero] <;> ring
  have hcol : a + b_bad + 2 * r_bad = b_bad := by
    calc a + b_bad + 2 * r_bad = (a + 2 * r_bad) + b_bad := by ring
      _ = 0 + b_bad := by rw [h0]
      _ = b_bad := zero_add b_bad
  refine ⟨h0, hcol, ?_⟩
  rw [hcol, Finset.insert_idem]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

/-- Whenever $d \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, infinitely many $D(-12)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$. -/
theorem theorem1_2_neg12_repaired {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple (-12 : ℤ√d) 4}.Infinite := by
  have := zsqrtd_isDomain_of_emod_four_eq_two hd4
  have := zsqrtd_charZero d
  have h3n : 3 * (-12 : ℤ√d) = ((-8 : ℤ√d) + (-10)) * ((-8 : ℤ√d) - (-10)) := by
    apply Zsqrtd.ext <;> norm_num
  have hc : (-8 : ℤ√d) ≠ 0 := by
    intro h
    have hre := congrArg Zsqrtd.re h
    simp at hre
  have hc2 : (-8 : ℤ√d) ^ 2 ≠ 4 * (-12 : ℤ√d) := by
    intro h
    have hre := congrArg Zsqrtd.re h
    norm_num at hre
  refine Finset.infinite_isRingDiophantineTuple_four_of_euler h3n hc hc2
    (infinite_image_mul_intCast (c := 4) (by decide)
      (Zsqrtd.infinite_norm_eq_one_mod_six hd4 hneg1 h6)) ?_
  rintro a ⟨z, ⟨hz_n, hz_r, hz_i⟩, rfl⟩
  let a₁ : ℤ := z.re / 6
  let b₁ : ℤ := z.im / 6
  have hz_eq : z = ⟨6 * a₁ + 1, 6 * b₁⟩ := by
    apply Zsqrtd.ext <;> dsimp [a₁, b₁] <;> omega
  let r : ℤ√d := ⟨-6 - 12 * a₁, -12 * b₁⟩
  let b : ℤ√d := (⟨3 + 6 * a₁, 6 * b₁⟩ ^ 2 + 3) * ⟨6 * a₁ + 1, -6 * b₁⟩
  have hmul_z : (⟨6 * a₁ + 1, 6 * b₁⟩ : ℤ√d) * ⟨6 * a₁ + 1, -6 * b₁⟩ = 1 := by
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_one]
      have hnd : z.re * z.re - d * z.im * z.im = 1 := by rwa [Zsqrtd.norm_def] at hz_n
      have hz_re : z.re = 6 * a₁ + 1 := congrArg Zsqrtd.re hz_eq
      have hz_im : z.im = 6 * b₁ := congrArg Zsqrtd.im hz_eq
      rw [hz_re, hz_im] at hnd
      linear_combination hnd
    · rw [Zsqrtd.im_mul, Zsqrtd.im_one]
      ring
  have hr_eq : r = -2 * ⟨3 + 6 * a₁, 6 * b₁⟩ := by
    apply Zsqrtd.ext <;> simp only [r, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg,
      Zsqrtd.im_neg, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] <;> ring
  refine ⟨r, b, ?_, ?_⟩
  · rw [hz_eq]
    apply Zsqrtd.ext <;> simp only [r, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul,
      Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] <;> ring
  · rw [hz_eq]
    calc (4 : ℤ√d) * ⟨6 * a₁ + 1, 6 * b₁⟩ * b + (-12 : ℤ√d)
      _ = 4 * ((⟨6 * a₁ + 1, 6 * b₁⟩ * ⟨6 * a₁ + 1, -6 * b₁⟩) *
            (⟨3 + 6 * a₁, 6 * b₁⟩ ^ 2 + 3)) - 12 := by
          dsimp [b]; ring
      _ = 4 * (1 * (⟨3 + 6 * a₁, 6 * b₁⟩ ^ 2 + 3)) - 12 := by rw [hmul_z]
      _ = (-2 * ⟨3 + 6 * a₁, 6 * b₁⟩) ^ 2 := by ring
      _ = r ^ 2 := by rw [← hr_eq]

/-! ### Section 3 Case II: $m$ odd and $k$ even -/

private lemma case2_m1_odd_dvd_four {d m₁ k₁ : ℤ} (hd4 : d % 4 = 2) (hm₁ : m₁ % 2 = 1)
    {z : ℤ√d} (hz_r : z.re % 6 = 1) :
    let r : ℤ√d := ⟨((2 * m₁ + 1 + 3) - ((2 : ℤ√d) * z).re) / 2,
      (2 * k₁ - ((2 : ℤ√d) * z).im) / 2⟩
    let p : ℤ√d := (r ^ 2 - ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁)⟩) * star ((2 : ℤ√d) * z)
    p.re % 4 = 0 ∧ p.im % 4 = 0 := by
  intro r p
  have hr_re : r.re = m₁ + 2 - z.re := by
    simp only [r, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; omega
  obtain ⟨rx, hrx⟩ : ∃ rx, r.re = 2 * rx := ⟨r.re / 2, by omega⟩
  obtain ⟨qd, hqd⟩ : ∃ qd, d = 2 * qd := ⟨d / 2, by omega⟩
  have hpoly : ∀ dVal rr : ℤ, dVal = 2 * qd → rr = 2 * rx →
      ((rr * rr + dVal * r.im * r.im - 4 * (2 * m₁ + 1)) * (2 * z.re) +
        dVal * (rr * r.im + r.im * rr - 4 * (2 * k₁)) * -(2 * z.im)) % 4 = 0 ∧
      ((rr * rr + dVal * r.im * r.im - 4 * (2 * m₁ + 1)) * -(2 * z.im) +
        (rr * r.im + r.im * rr - 4 * (2 * k₁)) * (2 * z.re)) % 4 = 0 := by
    rintro dVal rr rfl rfl
    have h1 : (2 * rx * (2 * rx) + 2 * qd * r.im * r.im - 4 * (2 * m₁ + 1)) * (2 * z.re) +
        2 * qd * (2 * rx * r.im + r.im * (2 * rx) - 4 * (2 * k₁)) * -(2 * z.im) =
        4 * ((2 * rx ^ 2 + qd * r.im ^ 2 - 2 * (2 * m₁ + 1)) * z.re -
          2 * qd * (2 * rx * r.im - 2 * (2 * k₁)) * z.im) := by ring
    have h2 : (2 * rx * (2 * rx) + 2 * qd * r.im * r.im - 4 * (2 * m₁ + 1)) * -(2 * z.im) +
        (2 * rx * r.im + r.im * (2 * rx) - 4 * (2 * k₁)) * (2 * z.re) =
        4 * ((2 * rx * r.im - 2 * (2 * k₁)) * z.re -
          (2 * rx ^ 2 + qd * r.im ^ 2 - 2 * (2 * m₁ + 1)) * z.im) := by ring
    exact ⟨by omega, by omega⟩
  have hre_eq : p.re = (r.re * r.re + d * r.im * r.im - 4 * (2 * m₁ + 1)) * (2 * z.re) +
      d * (r.re * r.im + r.im * r.re - 4 * (2 * k₁)) * -(2 * z.im) := by
    simp only [p, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star,
      Zsqrtd.im_star, sq, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero, zero_mul, add_zero]
    norm_num
  have him_eq : p.im = (r.re * r.re + d * r.im * r.im - 4 * (2 * m₁ + 1)) * -(2 * z.im) +
      (r.re * r.im + r.im * r.re - 4 * (2 * k₁)) * (2 * z.re) := by
    simp only [p, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star,
      Zsqrtd.im_star, sq, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero, zero_mul, add_zero]
    norm_num
  rw [hre_eq, him_eq]
  exact hpoly d r.re hqd hrx

private lemma case2_m1_odd {d m₁ k₁ : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) (hm₁ : m₁ % 2 = 1) :
    {S : Finset (ℤ√d) |
      S.IsRingDiophantineTuple ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁)⟩ 4}.Infinite := by
  have hc : (⟨2 * m₁ + 1 + 3, 2 * k₁⟩ : ℤ√d) ≠ 0 := fun h ↦ by
    have hre := congrArg Zsqrtd.re h
    simp at hre
    omega
  have hc2 : (⟨2 * m₁ + 1 + 3, 2 * k₁⟩ : ℤ√d) ^ 2 ≠
      4 * ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁)⟩ := fun h ↦ by
    have hre := congrArg Zsqrtd.re h
    simp only [sq, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero] at hre
    norm_num at hre
    obtain ⟨t, ht⟩ : ∃ t, m₁ = 2 * t + 1 := ⟨m₁ / 2, by omega⟩
    obtain ⟨qd, hqd⟩ : ∃ qd, d = 4 * qd + 2 := ⟨d / 4, by omega⟩
    have h8 : (2 * m₁ + 1 + 3) * (2 * m₁ + 1 + 3) + d * (2 * k₁) * (2 * k₁) =
        8 * (2 * t ^ 2 + 6 * t + 4 + (2 * qd + 1) * k₁ ^ 2) + 4 := by
      rw [ht, hqd]; ring
    omega
  refine euler_four_mk hd4 hc hc2
    (infinite_image_mul_intCast (c := 2) (by decide)
      (Zsqrtd.infinite_norm_eq_one_mod_six hd4 hneg1 h6)) ?_
  rintro a ⟨z, ⟨hz_n, hz_r, _⟩, rfl⟩
  have hnorm : (((2 : ℤ) : ℤ√d) * z).norm = 4 := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast, hz_n]; norm_num
  have hre : ((2 * m₁ + 1 + 3) - ((2 : ℤ√d) * z).re) % 2 = 0 := by
    simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; omega
  have him : (2 * k₁ - ((2 : ℤ√d) * z).im) % 2 = 0 := by
    simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; omega
  obtain ⟨hdiv_re, hdiv_im⟩ := case2_m1_odd_dvd_four (k₁ := k₁) hd4 hm₁ hz_r
  exact exists_r_b_of_dvd_norm (K := 4) (by decide) hnorm hre him hdiv_re hdiv_im

private lemma case2_m1_even_dvd_sixteen {d m₁ k₁ : ℤ} (hm₁ : m₁ % 2 = 0) (hk₁ : k₁ % 2 = 0)
    (z : ℤ√d) :
    let r : ℤ√d := ⟨((2 * m₁ + 1 + 3) - ((4 : ℤ√d) * z).re) / 2,
      (2 * k₁ - ((4 : ℤ√d) * z).im) / 2⟩
    let p : ℤ√d := (r ^ 2 - ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁)⟩) * star ((4 : ℤ√d) * z)
    p.re % 16 = 0 ∧ p.im % 16 = 0 := by
  intro r p
  have hr_re : r.re = m₁ + 2 - 2 * z.re := by
    simp only [r, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; omega
  have hr_im : r.im = k₁ - 2 * z.im := by
    simp only [r, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; omega
  obtain ⟨rx, hrx⟩ : ∃ rx, r.re = 2 * rx := ⟨r.re / 2, by omega⟩
  obtain ⟨ry, hry⟩ : ∃ ry, r.im = 2 * ry := ⟨r.im / 2, by omega⟩
  have hid_re : p.re = 16 * ((rx ^ 2 + d * ry ^ 2 - (2 * m₁ + 1)) * z.re -
      d * (2 * rx * ry - 2 * k₁) * z.im) := by
    simp only [p, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star,
      Zsqrtd.im_star, sq, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero, zero_mul, add_zero]
    rw [hrx, hry]; ring
  have hid_im : p.im = 16 * ((2 * rx * ry - 2 * k₁) * z.re -
      (rx ^ 2 + d * ry ^ 2 - (2 * m₁ + 1)) * z.im) := by
    simp only [p, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star,
      Zsqrtd.im_star, sq, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero, zero_mul, add_zero]
    rw [hrx, hry]; ring
  exact ⟨by omega, by omega⟩

private lemma case2_m1_even_k1_even_general {d m₁ k₁ : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : PellNegOneSolvable d) (h6 : PellSixSolvable d) (hm₁ : m₁ % 2 = 0) (hk₁ : k₁ % 2 = 0)
    (hne1 : ¬ (m₁ = -2 ∧ k₁ = 0)) (hne2 : ¬ (m₁ = 0 ∧ k₁ = 0)) (hne3 : ¬ (m₁ = 4 ∧ k₁ = 0)) :
    {S : Finset (ℤ√d) |
      S.IsRingDiophantineTuple ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁)⟩ 4}.Infinite := by
  have hc : (⟨2 * m₁ + 1 + 3, 2 * k₁⟩ : ℤ√d) ≠ 0 := fun h ↦ by
    have hre := congrArg Zsqrtd.re h
    have him := congrArg Zsqrtd.im h
    simp at hre him
    exact hne1 ⟨by omega, by omega⟩
  have hc2 : (⟨2 * m₁ + 1 + 3, 2 * k₁⟩ : ℤ√d) ^ 2 ≠
      4 * ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁)⟩ := fun h ↦ by
    have hre := congrArg Zsqrtd.re h
    have him := congrArg Zsqrtd.im h
    simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      mul_zero] at hre him
    norm_num at hre him
    have him_fac : 8 * (m₁ - 2) * k₁ = 0 := by
      calc 8 * (m₁ - 2) * k₁
        _ = ((2 * m₁ + 1 + 3) * (2 * k₁) + 2 * k₁ * (2 * m₁ + 1 + 3)) - 4 * (4 * (2 * k₁)) := by
            ring
        _ = 0 := sub_eq_zero.mpr him
    rcases mul_eq_zero.mp ((mul_eq_zero.mp (show 8 * ((m₁ - 2) * k₁) = 0 by
        linear_combination him_fac)).resolve_left (by decide)) with hm2 | hk0
    · have hm2' : m₁ = 2 := by omega
      rw [hm2'] at hre
      have h16 : d * (2 * k₁) * (2 * k₁) = 16 := by linear_combination hre
      obtain ⟨qk, hqk⟩ : ∃ qk, k₁ = 2 * qk := ⟨k₁ / 2, by omega⟩
      obtain ⟨qd, hqd⟩ : ∃ qd, d = 2 * qd := ⟨d / 2, by omega⟩
      rw [hqk, hqd] at h16
      have h32 : 32 * (qd * qk ^ 2) = 16 := by linear_combination h16
      omega
    · rw [hk0] at hre
      have hm_fac : 4 * (m₁ * (m₁ - 4)) = 0 := by
        calc 4 * (m₁ * (m₁ - 4))
          _ = ((2 * m₁ + 1 + 3) * (2 * m₁ + 1 + 3) + d * (2 * 0) * (2 * 0)) -
              4 * (4 * (2 * m₁ + 1)) := by ring
          _ = 0 := sub_eq_zero.mpr hre
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hm_fac).resolve_left (by decide)) with hm0 | hm4
      · exact hne2 ⟨hm0, hk0⟩
      · exact hne3 ⟨by omega, hk0⟩
  refine euler_four_mk hd4 hc hc2
    (infinite_image_mul_intCast (c := 4) (by decide)
      (Zsqrtd.infinite_norm_eq_one_mod_six hd4 hneg1 h6)) ?_
  rintro a ⟨z, ⟨hz_n, _, _⟩, rfl⟩
  have hnorm : (((4 : ℤ) : ℤ√d) * z).norm = 16 := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast, hz_n]; norm_num
  have hre : ((2 * m₁ + 1 + 3) - ((4 : ℤ√d) * z).re) % 2 = 0 := by
    simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; omega
  have him : (2 * k₁ - ((4 : ℤ√d) * z).im) % 2 = 0 := by
    simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; omega
  obtain ⟨hdiv_re, hdiv_im⟩ := case2_m1_even_dvd_sixteen hm₁ hk₁ z
  exact exists_r_b_of_dvd_norm (K := 16) (by decide) hnorm hre him hdiv_re hdiv_im

/-- Whenever $d \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, infinitely many $D(4m, 4k)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$
for all odd $m \in \mathbb{Z}$ and even $k \in \mathbb{Z}$. -/
theorem theorem1_2_case2 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 2 = 1) (hk : k % 2 = 0) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m, 4 * k⟩ 4}.Infinite := by
  obtain ⟨m₁, rfl⟩ : ∃ m₁, m = 2 * m₁ + 1 := ⟨(m - 1) / 2, by omega⟩
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k = 2 * k₁ := ⟨k / 2, by omega⟩
  rcases (by omega : m₁ % 2 = 1 ∨ m₁ % 2 = 0) with hm₁ | hm₁
  · exact case2_m1_odd hd4 hneg1 h6 hm₁
  · rcases (by omega : k₁ % 2 = 1 ∨ k₁ % 2 = 0) with hk₁ | hk₁
    · have := zsqrtd_isDomain_of_emod_four_eq_two hd4
      let m₂ : ℤ := m₁ / 2
      let k₂ : ℤ := (k₁ - 1) / 2
      have hmul : (⟨4 * (2 * m₁ + 1), 4 * (2 * k₁)⟩ : ℤ√d) =
          (2 : ℤ√d) ^ 2 * ⟨4 * m₂ + 1, 4 * k₂ + 2⟩ := by
        apply Zsqrtd.ext <;> simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat,
          Zsqrtd.im_ofNat, mul_zero, add_zero, m₂, k₂] <;> omega
      rw [hmul]
      refine Finset.infinite_isRingDiophantineTuple_four_of_mul_sq ?_ (fun h0 ↦ by
        have hre := congrArg Zsqrtd.re h0; simp at hre)
      exact theoremA hd4 hneg1 h6 ⟨m₂, k₂, Or.inr (Or.inl rfl)⟩
    · by_cases h1 : m₁ = -2 ∧ k₁ = 0
      · rcases h1 with ⟨rfl, rfl⟩
        rw [show (⟨4 * (2 * (-2) + 1), 4 * (2 * 0)⟩ : ℤ√d) = -12 by ext <;> norm_num]
        exact theorem1_2_neg12_repaired hd4 hneg1 h6
      · by_cases h2 : m₁ = 0 ∧ k₁ = 0
        · rcases h2 with ⟨rfl, rfl⟩
          rw [show (⟨4 * (2 * 0 + 1), 4 * (2 * 0)⟩ : ℤ√d) = 4 by ext <;> norm_num]
          exact infinite_quadruple_four_of_not_isSquare
            (Zsqrtd.not_isSquare_of_emod_four_eq_two hd4)
        · by_cases h3 : m₁ = 4 ∧ k₁ = 0
          · rcases h3 with ⟨rfl, rfl⟩
            rw [show (⟨4 * (2 * 4 + 1), 4 * (2 * 0)⟩ : ℤ√d) = 36 by ext <;> norm_num]
            exact infinite_quadruple_thirtySix_of_not_isSquare
              (Zsqrtd.not_isSquare_of_emod_four_eq_two hd4)
          · exact case2_m1_even_k1_even_general hd4 hneg1 h6 hm₁ hk₁ h1 h2 h3

/-! ### Section 3 Case III: $m$ even and $k$ odd -/

/-- Whenever $d \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, infinitely many $D(4m, 4k)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$
for all even $m \in \mathbb{Z}$ and odd $k \in \mathbb{Z}$. -/
theorem theorem1_2_case3 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 2 = 0) (hk : k % 2 = 1) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m, 4 * k⟩ 4}.Infinite := by
  obtain ⟨hc, hc2⟩ := c_ne_and_sq_ne_of_even_m (d := d) (k := k) hd4 hm
  refine euler_four_mk hd4 hc hc2
    (Zsqrtd.infinite_norm_eq_neg_one_mod_six hd4 hneg1 h6) fun a ⟨ha_n, ha_r, ha_i⟩ ↦ ?_
  exact exists_r_b_of_norm_pm_one (Or.inr rfl) ha_n (by dsimp; omega) (by dsimp; omega)

/-! ### Section 3 Case IV: $m$ odd, $k$ odd, and $(m, k) \not\equiv (5, 3) \pmod{(6, 6)}$ -/

private lemma case4_r_sq_sub_mul_star_mod_six {d m₁ k₁ s₁ s₂ : ℤ} (hd48 : d % 48 = 10)
    (hs₁ : s₁ = 2 ∨ s₁ = 4) (hs₂ : s₂ = 1 ∨ s₂ = 5)
    {a : ℤ√d} (ha_r : a.re % 12 = s₁) (ha_i : a.im % 6 = s₂)
    (hdiv :
      let rm := m₁ % 6
      let rk := k₁ % 3
      let rx₀ := rm + 2 - s₁ / 2
      let ry₀ := (2 * rk + 1 - s₂) / 2
      let X₀ := rx₀ ^ 2 + 4 * ry₀ ^ 2 - (8 * rm + 4)
      let Y₀ := 2 * rx₀ * ry₀ - (8 * rk + 4)
      (X₀ * s₁ - 4 * Y₀ * s₂) % 6 = 0 ∧ (Y₀ * s₁ - X₀ * s₂) % 6 = 0) :
    let r : ℤ√d := ⟨((2 * m₁ + 1 + 3) - a.re) / 2, ((2 * k₁ + 1) - a.im) / 2⟩
    let p : ℤ√d := (r ^ 2 - ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁ + 1)⟩) * star a
    p.re % 6 = 0 ∧ p.im % 6 = 0 := by
  intro r p
  let qd := d / 6
  let qm := m₁ / 6
  let rm := m₁ % 6
  let qk := k₁ / 3
  let rk := k₁ % 3
  let qa := a.re / 12
  let qb := a.im / 6
  let rx₀ := rm + 2 - s₁ / 2
  let ry₀ := (2 * rk + 1 - s₂) / 2
  let X₀ := rx₀ ^ 2 + 4 * ry₀ ^ 2 - (8 * rm + 4)
  let Y₀ := 2 * rx₀ * ry₀ - (8 * rk + 4)
  have hqd : d = 6 * qd + 4 := by dsimp [qd]; omega
  have hqm : m₁ = 6 * qm + rm := by dsimp [qm, rm]; omega
  have hqk : k₁ = 3 * qk + rk := by dsimp [qk, rk]; omega
  have hqa : a.re = 12 * qa + s₁ := by dsimp [qa]; omega
  have hqb : a.im = 6 * qb + s₂ := by dsimp [qb]; omega
  have hrx : r.re = 6 * (qm - qa) + rx₀ := by
    dsimp [r, rx₀]; rcases hs₁ with rfl | rfl <;> omega
  have hry : r.im = 3 * (qk - qb) + ry₀ := by
    dsimp [r, ry₀]; rcases hs₂ with rfl | rfl <;> omega
  have hpoly : ∀ dVal mVal kVal ar ai rr ri : ℤ,
      dVal = 6 * qd + 4 → mVal = 6 * qm + rm → kVal = 3 * qk + rk →
      ar = 12 * qa + s₁ → ai = 6 * qb + s₂ →
      rr = 6 * (qm - qa) + rx₀ → ri = 3 * (qk - qb) + ry₀ →
      ((rr * rr + dVal * ri * ri - 4 * (2 * mVal + 1)) * ar +
        dVal * (rr * ri + ri * rr - 4 * (2 * kVal + 1)) * -ai) % 6 =
        (X₀ * s₁ - 4 * Y₀ * s₂) % 6 ∧
      ((rr * rr + dVal * ri * ri - 4 * (2 * mVal + 1)) * -ai +
        (rr * ri + ri * rr - 4 * (2 * kVal + 1)) * ar) % 6 =
        (Y₀ * s₁ - X₀ * s₂) % 6 := by
    rintro dVal mVal kVal ar ai rr ri rfl rfl rfl rfl rfl rfl rfl
    have hre_id : ((6 * (qm - qa) + rx₀) * (6 * (qm - qa) + rx₀) +
        (6 * qd + 4) * (3 * (qk - qb) + ry₀) * (3 * (qk - qb) + ry₀) -
        4 * (2 * (6 * qm + rm) + 1)) * (12 * qa + s₁) +
        (6 * qd + 4) * ((6 * (qm - qa) + rx₀) * (3 * (qk - qb) + ry₀) +
        (3 * (qk - qb) + ry₀) * (6 * (qm - qa) + rx₀) - 4 * (2 * (3 * qk + rk) + 1)) *
        -(6 * qb + s₂) - (X₀ * s₁ - 4 * Y₀ * s₂) = 6 * (
        (((6 * (qm - qa) + rx₀) ^ 2 + (6 * qd + 4) * (3 * (qk - qb) + ry₀) ^ 2 -
          (8 * (6 * qm + rm) + 4)) * (2 * qa)) +
        (6 * (qm - qa) ^ 2 + 2 * (qm - qa) * rx₀ + qd * (3 * (qk - qb) + ry₀) ^ 2 +
          6 * (qk - qb) ^ 2 + 4 * (qk - qb) * ry₀ - 8 * qm) * s₁ -
        (qd * (2 * (6 * (qm - qa) + rx₀) * (3 * (qk - qb) + ry₀) - (8 * (3 * qk + rk) + 4)) *
          (6 * qb + s₂) +
          4 * (2 * (6 * (qm - qa) + rx₀) * (3 * (qk - qb) + ry₀) - (8 * (3 * qk + rk) + 4)) *
            qb +
          4 * (6 * (qm - qa) * (qk - qb) + 2 * (qm - qa) * ry₀ + rx₀ * (qk - qb) -
            4 * qk) * s₂)) := by
      dsimp [X₀, Y₀]; ring
    have him_id : ((6 * (qm - qa) + rx₀) * (6 * (qm - qa) + rx₀) +
        (6 * qd + 4) * (3 * (qk - qb) + ry₀) * (3 * (qk - qb) + ry₀) -
        4 * (2 * (6 * qm + rm) + 1)) * -(6 * qb + s₂) +
        ((6 * (qm - qa) + rx₀) * (3 * (qk - qb) + ry₀) +
        (3 * (qk - qb) + ry₀) * (6 * (qm - qa) + rx₀) - 4 * (2 * (3 * qk + rk) + 1)) *
        (12 * qa + s₁) - (Y₀ * s₁ - X₀ * s₂) = 6 * (
        (2 * (6 * (qm - qa) + rx₀) * (3 * (qk - qb) + ry₀) - (8 * (3 * qk + rk) + 4)) *
          (2 * qa) +
        (6 * (qm - qa) * (qk - qb) + 2 * (qm - qa) * ry₀ + rx₀ * (qk - qb) - 4 * qk) * s₁ -
        (((6 * (qm - qa) + rx₀) ^ 2 + (6 * qd + 4) * (3 * (qk - qb) + ry₀) ^ 2 -
          (8 * (6 * qm + rm) + 4)) * qb +
          (6 * (qm - qa) ^ 2 + 2 * (qm - qa) * rx₀ + qd * (3 * (qk - qb) + ry₀) ^ 2 +
            6 * (qk - qb) ^ 2 + 4 * (qk - qb) * ry₀ - 8 * qm) * s₂)) := by
      dsimp [X₀, Y₀]; ring
    exact ⟨by omega, by omega⟩
  have hmod := hpoly d m₁ k₁ a.re a.im r.re r.im hqd hqm hqk hqa hqb hrx hry
  simp only [p, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star,
    Zsqrtd.im_star, sq]
  have h1 : (X₀ * s₁ - 4 * Y₀ * s₂) % 6 = 0 := hdiv.1
  have h2 : (Y₀ * s₁ - X₀ * s₂) % 6 = 0 := hdiv.2
  rw [hmod.1, hmod.2]
  exact ⟨h1, h2⟩

private lemma case4_of_signs {d m₁ k₁ K s₁ s₂ : ℤ} (hd4 : d % 4 = 2)
    (hneg1 : PellNegOneSolvable d) (h6 : PellSixSolvable d) (hK : K = 6 ∨ K = -6)
    (hA_inf : {a : ℤ√d | a.norm = K ∧ a.re % 12 = s₁ ∧ a.im % 6 = s₂}.Infinite)
    (hs₁ : s₁ = 2 ∨ s₁ = 4) (hs₂ : s₂ = 1 ∨ s₂ = 5)
    (hdiv :
      let rm := m₁ % 6
      let rk := k₁ % 3
      let rx₀ := rm + 2 - s₁ / 2
      let ry₀ := (2 * rk + 1 - s₂) / 2
      let X₀ := rx₀ ^ 2 + 4 * ry₀ ^ 2 - (8 * rm + 4)
      let Y₀ := 2 * rx₀ * ry₀ - (8 * rk + 4)
      (X₀ * s₁ - 4 * Y₀ * s₂) % 6 = 0 ∧ (Y₀ * s₁ - X₀ * s₂) % 6 = 0) :
    {S : Finset (ℤ√d) |
      S.IsRingDiophantineTuple ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁ + 1)⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  have hc : (⟨2 * m₁ + 1 + 3, 2 * k₁ + 1⟩ : ℤ√d) ≠ 0 := fun h ↦ by
    have him := congrArg Zsqrtd.im h
    simp at him
    omega
  have hc2 : (⟨2 * m₁ + 1 + 3, 2 * k₁ + 1⟩ : ℤ√d) ^ 2 ≠
      4 * ⟨4 * (2 * m₁ + 1), 4 * (2 * k₁ + 1)⟩ := fun h ↦ by
    have hre := congrArg Zsqrtd.re h
    have him := congrArg Zsqrtd.im h
    simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      mul_zero] at hre him
    norm_num at hre him
    have him_fac : 4 * ((m₁ - 2) * (2 * k₁ + 1)) = 0 := by
      calc 4 * ((m₁ - 2) * (2 * k₁ + 1))
        _ = ((2 * m₁ + 1 + 3) * (2 * k₁ + 1) + (2 * k₁ + 1) * (2 * m₁ + 1 + 3)) -
            4 * (4 * (2 * k₁ + 1)) := by ring
        _ = 0 := sub_eq_zero.mpr him
    have hk_ne : 2 * k₁ + 1 ≠ 0 := by omega
    have hm2 : m₁ = 2 := by
      have := ((mul_eq_zero.mp him_fac).resolve_left (by decide))
      have := (mul_eq_zero.mp this).resolve_right hk_ne
      omega
    rw [hm2] at hre
    have hd_sq : d * (2 * k₁ + 1) ^ 2 = 16 := by linear_combination hre
    have hmod_sq : (2 * k₁ + 1) ^ 2 % 4 = 1 := by
      have hk4 : (2 * k₁ + 1) % 4 = 1 ∨ (2 * k₁ + 1) % 4 = 3 := by omega
      have hsq : (2 * k₁ + 1) ^ 2 % 4 =
          ((2 * k₁ + 1) % 4 * ((2 * k₁ + 1) % 4)) % 4 := by
        rw [sq]; exact Int.mul_emod _ _ 4
      rcases hk4 with h | h <;> rw [h] at hsq <;> omega
    have hd_mod : (d * (2 * k₁ + 1) ^ 2) % 4 = 2 := by
      rw [Int.mul_emod, hd4, hmod_sq]; decide
    omega
  refine euler_four_mk hd4 hc hc2 hA_inf fun a ⟨ha_n, ha_r, ha_i⟩ ↦ ?_
  have hK0 : K ≠ 0 := by rcases hK with rfl | rfl <;> decide
  have hre : ((2 * m₁ + 1 + 3) - a.re) % 2 = 0 := by rcases hs₁ with rfl | rfl <;> omega
  have him : ((2 * k₁ + 1) - a.im) % 2 = 0 := by rcases hs₂ with rfl | rfl <;> omega
  obtain ⟨hmod6_re, hmod6_im⟩ := case4_r_sq_sub_mul_star_mod_six hd48 hs₁ hs₂ ha_r ha_i hdiv
  refine exists_r_b_of_dvd_norm hK0 ha_n hre him ?_ ?_
  · rcases hK with rfl | rfl
    · exact hmod6_re
    · rw [Int.emod_neg]; exact hmod6_re
  · rcases hK with rfl | rfl
    · exact hmod6_im
    · rw [Int.emod_neg]; exact hmod6_im

/-- Whenever $d \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, infinitely many $D(4m, 4k)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$
for all odd $m, k \in \mathbb{Z}$ satisfying $(m, k) \not\equiv (5, 3) \pmod{(6, 6)}$. -/
theorem theorem1_2_case4 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hm : m % 2 = 1) (hk : k % 2 = 1)
    (hmk : ¬ (m % 6 = 5 ∧ k % 6 = 3)) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m, 4 * k⟩ 4}.Infinite := by
  obtain ⟨m₁, rfl⟩ : ∃ m₁, m = 2 * m₁ + 1 := ⟨(m - 1) / 2, by omega⟩
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k = 2 * k₁ + 1 := ⟨(k - 1) / 2, by omega⟩
  have hmk₁ : ¬ ((m₁ % 6 = 2 ∨ m₁ % 6 = 5) ∧ k₁ % 3 = 1) := by omega
  have hm6 : m₁ % 6 = 0 ∨ m₁ % 6 = 1 ∨ m₁ % 6 = 2 ∨
      m₁ % 6 = 3 ∨ m₁ % 6 = 4 ∨ m₁ % 6 = 5 := by omega
  have hk3 : k₁ % 3 = 0 ∨ k₁ % 3 = 1 ∨ k₁ % 3 = 2 := by omega
  rcases hm6 with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 <;>
    rcases hk3 with hk0 | hk1 | hk2
  · exact case4_of_signs hd4 hneg1 h6 (Or.inl rfl)
      (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inr rfl) (Or.inl rfl) (by rw [hm0, hk0]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inl rfl)
      (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inr rfl) (Or.inl rfl) (by rw [hm0, hk1]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inl rfl)
      (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
      (Or.inr rfl) (Or.inr rfl) (by rw [hm0, hk2]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inr rfl)
      (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inl rfl) (Or.inl rfl) (by rw [hm1, hk0]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inr rfl)
      (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inl rfl) (Or.inl rfl) (by rw [hm1, hk1]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inr rfl)
      (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
      (Or.inl rfl) (Or.inr rfl) (by rw [hm1, hk2]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inl rfl)
      (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inr rfl) (Or.inl rfl) (by rw [hm2, hk0]; norm_num)
  · exact absurd ⟨Or.inl hm2, hk1⟩ hmk₁
  · exact case4_of_signs hd4 hneg1 h6 (Or.inl rfl)
      (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inr rfl) (Or.inl rfl) (by rw [hm2, hk2]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inr rfl)
      (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
      (Or.inl rfl) (Or.inr rfl) (by rw [hm3, hk0]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inr rfl)
      (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
      (Or.inl rfl) (Or.inr rfl) (by rw [hm3, hk1]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inr rfl)
      (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inl rfl) (Or.inl rfl) (by rw [hm3, hk2]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inl rfl)
      (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inr rfl))
      (Or.inr rfl) (Or.inr rfl) (by rw [hm4, hk0]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inl rfl)
      (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inr rfl) (Or.inl rfl) (by rw [hm4, hk1]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inl rfl)
      (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inr rfl) (Or.inl rfl) (by rw [hm4, hk2]; norm_num)
  · exact case4_of_signs hd4 hneg1 h6 (Or.inr rfl)
      (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inl rfl) (Or.inl rfl) (by rw [hm5, hk0]; norm_num)
  · exact absurd ⟨Or.inr hm5, hk1⟩ hmk₁
  · exact case4_of_signs hd4 hneg1 h6 (Or.inr rfl)
      (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl))
      (Or.inl rfl) (Or.inl rfl) (by rw [hm5, hk2]; norm_num)

/-! ### Main $(4m, 4k)$ existence theorem -/

/-- Whenever $d \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, infinitely many $D(4m, 4k)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$
for all $m, k \in \mathbb{Z}$ satisfying $(m, k) \not\equiv (5, 3) \pmod{(6, 6)}$. -/
theorem theorem1_2 {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {m k : ℤ} (hmk : ¬ (m % 6 = 5 ∧ k % 6 = 3)) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple ⟨4 * m, 4 * k⟩ 4}.Infinite := by
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm | hm <;>
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
  · exact theorem1_2_case1 hd4 hneg1 h6 hm hk
  · exact theorem1_2_case3 hd4 hneg1 h6 hm hk
  · exact theorem1_2_case2 hd4 hneg1 h6 hm hk
  · exact theorem1_2_case4 hd4 hneg1 h6 hm hk hmk

end Papers.arxiv_2302_04145
