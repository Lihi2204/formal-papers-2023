module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kızıldere Mutlu, Maohua Le, Gökhan
   Soydan, "An elementary approach to the generalized Ramanujan-Nagell equation",
   arXiv:2301.05431, https://arxiv.org/abs/2301.05431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_05431/README.md.
-/

public import PaperLib.NumberTheory.QuadraticOrder.PellUnits.NarrowPicard
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Papers.arxiv_2301_05431.Defs

import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import Mathlib.Tactic.NormNum.RealSqrt
import Papers.arxiv_2301_05431.ExponentialPell
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Section 4 Application ($k = 736$) for `arXiv:2301.05431`

This module formalizes Section 4 of the paper (`main.tex`, lines 415–484), treating the
generalized Ramanujan–Nagell equations $x^2 + 1471^3 = 736^z$ (`eq.4.1`) and
$x^2 + 1471^5 = 736^z$ (`eq.4.2`) for $k = 736$:

- Fundamental Pell solutions for $D = 46$ and $D = 736 = 4^2 \cdot 46$: `(24335, 3588)` and
  `(24335, 897)`.
- Class number $1$ of $\mathbb{Q}(\sqrt{46}) \simeq \mathbb{Q}(\sqrt{4 \times 736})$, absence of
  norm-$-1$ units in $\mathbb{Z}[\sqrt{736}]$, and the exact class-number evaluations
  `wideClassNumber 736 = 4` (`h_wide(4 × 736) = 4`) and `properClassNumber 736 = 8`
  (`h^+(4 × 736) = 8`).
- Uniqueness of the reduced solution `(2577, 95)` to $X_1^2 - 736 Y_1^2 = -1471$
  (`eq.4.6`–`eq.4.8`).
- Nonexistence of positive integer solutions with odd $z$ to `eq.4.1` and `eq.4.2`.

## Main declarations

- `Papers.arxiv_2301_05431.not_isSquare_46`, `Papers.arxiv_2301_05431.not_isSquare_736`
- `Papers.arxiv_2301_05431.fundOne_46`, `Papers.arxiv_2301_05431.fundOne_736`
- `Papers.arxiv_2301_05431.isPrincipalIdealRing_K46`,
  `Papers.arxiv_2301_05431.classNumber_K46_eq_one`,
  `Papers.arxiv_2301_05431.isPrincipalIdealRing_K736`,
  `Papers.arxiv_2301_05431.classNumber_K736_eq_one`
- `Papers.arxiv_2301_05431.wideClassNumber_736`,
  `Papers.arxiv_2301_05431.not_hasNegOneNormUnit_order_736`,
  `Papers.arxiv_2301_05431.properClassNumber_736`
- `Papers.arxiv_2301_05431.eq4_6_reduced_unique`
- `Papers.arxiv_2301_05431.eq4_1_no_sol_of_odd`, `Papers.arxiv_2301_05431.eq4_2_no_sol_of_odd`

## Source correspondence

- `main.tex`, Section 4 (–,
  `arXiv:2301.05431`).
-/

public section

namespace Papers.arxiv_2301_05431

section Pell736

/-- `46` is not an integer square. -/
theorem not_isSquare_46 : ¬ IsSquare (46 : ℤ) := by
  rintro ⟨r, hr⟩
  have hz : ∀ a : ZMod 4, a * a ≠ 46 := by decide
  exact hz (r : ZMod 4) (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) hr.symm)

/-- `736` is not an integer square. -/
theorem not_isSquare_736 : ¬ IsSquare (736 : ℤ) := by
  rw [show (736 : ℤ) = 4 * (4 * 46) by norm_num, isSquare_four_mul_iff, isSquare_four_mul_iff]
  exact not_isSquare_46

private def allRange (f : ℕ → Bool) (base : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => f (base + k) && allRange f base k

private lemma allRange_eq_true {f : ℕ → Bool} {base : ℕ} :
    ∀ {n m : ℕ}, allRange f base n = true → base ≤ m → m < base + n → f m = true
  | 0, _, _, _, hhi => by omega
  | k + 1, m, h, hlo, hhi => by
    simp only [allRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hhi) with hm | hlt
    · rw [hm]; exact h.1
    · exact allRange_eq_true h.2 hlo hlt

private def anyRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => f k || anyRange f k

private lemma anyRange_eq_true_of_lt {f : ℕ → Bool} {n x : ℕ} (hx : x < n) (hfx : f x = true) :
    anyRange f n = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [anyRange, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | hlt
    · exact Or.inl hfx
    · exact Or.inr (ih hlt)

private def hasQR (p a : ℕ) : Bool :=
  anyRange (fun x ↦ (x * x) % p == a % p) p

private lemma hasQR_of_sq_eq {p x m : ℕ} (hp : 0 < p) (h : x ^ 2 = 1656 * m ^ 2 + 1) :
    hasQR p (1656 * (m % p) ^ 2 + 1) = true := by
  have hmod : (1656 * m ^ 2 + 1) % p = (1656 * (m % p) ^ 2 + 1) % p := by
    rw [Nat.add_mod, Nat.mul_mod 1656 (m ^ 2), Nat.pow_mod m 2 p,
      ← Nat.mul_mod 1656 ((m % p) ^ 2), ← Nat.add_mod]
  refine anyRange_eq_true_of_lt (Nat.mod_lt x hp) ?_
  simp only [beq_iff_eq]
  rw [← Nat.mul_mod x x p, ← sq, h, hmod]

private def sieve46Pred (m : ℕ) : Bool :=
  m == 0 || !([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all fun p ↦
    hasQR p (1656 * (m % p) ^ 2 + 1))

private lemma qr_sieve_46_0 : allRange sieve46Pred 0 100 = true := by decide
private lemma qr_sieve_46_1 : allRange sieve46Pred 100 100 = true := by decide
private lemma qr_sieve_46_2 : allRange sieve46Pred 200 100 = true := by decide
private lemma qr_sieve_46_3 : allRange sieve46Pred 300 100 = true := by decide
private lemma qr_sieve_46_4 : allRange sieve46Pred 400 100 = true := by decide
private lemma qr_sieve_46_5 : allRange sieve46Pred 500 98 = true := by decide

private lemma qr_sieve_46 {m : ℕ} (hm : m < 598) : sieve46Pred m = true := by
  rcases lt_or_ge m 100 with h0 | h0
  · exact allRange_eq_true qr_sieve_46_0 (Nat.zero_le m) h0
  rcases lt_or_ge m 200 with h1 | h1
  · exact allRange_eq_true qr_sieve_46_1 h0 h1
  rcases lt_or_ge m 300 with h2 | h2
  · exact allRange_eq_true qr_sieve_46_2 h1 h2
  rcases lt_or_ge m 400 with h3 | h3
  · exact allRange_eq_true qr_sieve_46_3 h2 h3
  rcases lt_or_ge m 500 with h4 | h4
  · exact allRange_eq_true qr_sieve_46_4 h3 h4
  exact allRange_eq_true qr_sieve_46_5 h4 hm

private lemma isFundamental_of_forall_y_lt {d : ℤ} {a : Pell.Solution₁ d}
    (hd : 2 ≤ d) (hx : 1 < a.x) (hy : 0 < a.y)
    (hmin : ∀ y : ℤ, 1 ≤ y → y < a.y → ¬ ∃ x : ℤ, x ^ 2 - d * y ^ 2 = 1) :
    Pell.IsFundamental a := by
  refine ⟨hx, hy, fun {b} hbx ↦ ?_⟩
  by_contra hlt
  have hlt' : b.x < a.x := lt_of_not_ge hlt
  have hby_ne : b.y ≠ 0 := Pell.Solution₁.y_ne_zero_of_one_lt_x hbx
  have habs_pos : 1 ≤ |b.y| := Int.one_le_abs hby_ne
  have hsq_lt : b.y ^ 2 < a.y ^ 2 := by
    have ha := a.prop
    have hb := b.prop
    nlinarith
  have habs_lt : |b.y| < a.y := by
    have : |b.y| ^ 2 < a.y ^ 2 := by simpa [sq_abs] using hsq_lt
    nlinarith [abs_nonneg b.y]
  exact hmin |b.y| habs_pos habs_lt ⟨b.x, by simpa [sq_abs] using b.prop⟩

private lemma isFundamental_of_sq_mul {k c k' : ℤ} {a' : Pell.Solution₁ k'} {m : ℕ}
    (hk : k = c ^ 2 * k') (hc : 0 < c) (ha' : Pell.IsFundamental a') (hm : 1 ≤ m)
    (hdvd : c ∣ (a' ^ m).y) (hmin : ∀ m' : ℕ, 1 ≤ m' → c ∣ (a' ^ m').y → m ≤ m') :
    ∃ hprop : (a' ^ m).x ^ 2 - k * ((a' ^ m).y / c) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk (d := k) (a' ^ m).x ((a' ^ m).y / c) hprop) := by
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : (a' ^ m).y / c = q := by
    rw [hq, Int.mul_ediv_cancel_left _ hc.ne']
  have hprop : (a' ^ m).x ^ 2 - k * ((a' ^ m).y / c) ^ 2 = 1 := by
    rw [hdiv, hk]
    have hp := (a' ^ m).prop
    rw [hq] at hp
    linarith
  have hy_pos : 0 < (a' ^ m).y := by
    simpa [zpow_natCast] using
      Pell.Solution₁.y_zpow_pos ha'.x_pos ha'.2.1 (by omega : (0 : ℤ) < (m : ℤ))
  refine ⟨hprop, ?_, ?_, fun {b} hbx ↦ ?_⟩
  · rw [Pell.Solution₁.x_mk]
    have hp := (a' ^ m).prop
    have hxpos := Pell.Solution₁.x_pow_pos ha'.x_pos m
    nlinarith [ha'.d_pos]
  · rw [Pell.Solution₁.y_mk, hdiv]
    nlinarith
  · rw [Pell.Solution₁.x_mk]
    have hb_prop : b.x ^ 2 - k' * (c * |b.y|) ^ 2 = 1 := by
      have hb := b.prop
      have hsq : |b.y| ^ 2 = b.y ^ 2 := sq_abs b.y
      calc b.x ^ 2 - k' * (c * |b.y|) ^ 2
          = b.x ^ 2 - (c ^ 2 * k') * |b.y| ^ 2 := by ring
        _ = b.x ^ 2 - k * b.y ^ 2 := by rw [← hk, hsq]
        _ = 1 := hb
    let b' : Pell.Solution₁ k' := Pell.Solution₁.mk b.x (c * |b.y|) hb_prop
    obtain ⟨m', hm'⟩ := ha'.eq_pow_of_nonneg (a := b')
      (by simpa [b'] using zero_lt_one.trans hbx)
      (by simpa [b'] using mul_nonneg hc.le (abs_nonneg b.y))
    have hm'_pos : 1 ≤ m' := by
      by_contra h0
      have hm0 : m' = 0 := by omega
      subst hm0
      have : b.x = 1 := by simpa [b'] using congrArg Pell.Solution₁.x hm'
      omega
    have hc_dvd : c ∣ (a' ^ m').y := by
      refine ⟨|b.y|, ?_⟩
      simpa [b'] using (congrArg Pell.Solution₁.y hm').symm
    have hle : m ≤ m' := hmin m' hm'_pos hc_dvd
    have hy_le : (a' ^ m).y ≤ (a' ^ m').y := by
      have hmono := ha'.y_strictMono.monotone (by exact_mod_cast hle : (m : ℤ) ≤ (m' : ℤ))
      simpa [zpow_natCast] using hmono
    have hxm_pos := Pell.Solution₁.x_pow_pos ha'.x_pos m
    have hbx_eq : (a' ^ m').x = b.x := by simpa [b'] using (congrArg Pell.Solution₁.x hm').symm
    have h1 := (a' ^ m).prop
    have h2 := (a' ^ m').prop
    rw [hbx_eq] at h2
    have hysq : (a' ^ m).y ^ 2 ≤ (a' ^ m').y ^ 2 := by nlinarith
    have hxsq : (a' ^ m).x ^ 2 ≤ b.x ^ 2 := by nlinarith [ha'.d_pos]
    nlinarith

private lemma isFundamental_46_sol :
    Pell.IsFundamental (Pell.Solution₁.mk (d := 46) 24335 3588 (by norm_num)) := by
  refine isFundamental_of_forall_y_lt (by decide : (2 : ℤ) ≤ 46)
    (by norm_num) (by norm_num) fun y hy1 hy_lt ⟨x, hx⟩ ↦ ?_
  obtain ⟨yₙ, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ y)
  set xₙ : ℕ := x.natAbs
  have hnat : xₙ ^ 2 = 46 * yₙ ^ 2 + 1 := by
    have hz : (xₙ : ℤ) ^ 2 = 46 * (yₙ : ℤ) ^ 2 + 1 := by
      dsimp only [xₙ]; rw [Int.natAbs_sq]; linarith
    exact_mod_cast hz
  have hy2 : 2 ∣ yₙ := by
    have h8 : (xₙ % 8) ^ 2 % 8 = (46 * (yₙ % 8) ^ 2 + 1) % 8 := by
      have h := congrArg (· % 8) hnat
      rwa [Nat.pow_mod xₙ 2 8, Nat.add_mod, Nat.mul_mod 46, Nat.pow_mod yₙ 2 8,
        ← Nat.mul_mod 46, ← Nat.add_mod] at h
    have hx8 : xₙ % 8 < 8 := Nat.mod_lt _ (by decide)
    have hy8 : yₙ % 8 < 8 := Nat.mod_lt _ (by decide)
    have hfin : ∀ a b : Fin 8, b.val % 2 = 1 → (a.val ^ 2) % 8 ≠ (46 * b.val ^ 2 + 1) % 8 := by
      decide
    by_contra hodd
    have hrem : (yₙ % 8) % 2 = 1 := by omega
    exact hfin ⟨xₙ % 8, hx8⟩ ⟨yₙ % 8, hy8⟩ hrem h8
  have hy3 : 3 ∣ yₙ := by
    have h3 : (xₙ % 3) ^ 2 % 3 = (46 * (yₙ % 3) ^ 2 + 1) % 3 := by
      have h := congrArg (· % 3) hnat
      rwa [Nat.pow_mod xₙ 2 3, Nat.add_mod, Nat.mul_mod 46, Nat.pow_mod yₙ 2 3,
        ← Nat.mul_mod 46, ← Nat.add_mod] at h
    have hx3 : xₙ % 3 < 3 := Nat.mod_lt _ (by decide)
    have hy3' : yₙ % 3 < 3 := Nat.mod_lt _ (by decide)
    have hfin : ∀ a b : Fin 3, b.val ≠ 0 → (a.val ^ 2) % 3 ≠ (46 * b.val ^ 2 + 1) % 3 := by
      decide
    by_contra hnd
    have hrem : yₙ % 3 ≠ 0 := by omega
    exact hfin ⟨xₙ % 3, hx3⟩ ⟨yₙ % 3, hy3'⟩ hrem h3
  have hy6 : 6 ∣ yₙ := by omega
  obtain ⟨m, rfl⟩ := hy6
  have hm_pos : 1 ≤ m := by omega
  simp only [Pell.Solution₁.y_mk] at hy_lt
  have hm_lt : m < 598 := by omega
  have hsq_m : xₙ ^ 2 = 1656 * m ^ 2 + 1 := by nlinarith
  have hmem := qr_sieve_46 hm_lt
  dsimp only [sieve46Pred] at hmem
  have hm_ne : (m == 0) = false := beq_false_of_ne (by omega)
  rw [hm_ne, Bool.false_or, Bool.not_eq_true', List.all_eq_false] at hmem
  obtain ⟨p, hp_mem, hp_false⟩ := hmem
  have hp_pos : 0 < p := by fin_cases hp_mem <;> decide
  have htrue : hasQR p (1656 * (m % p) ^ 2 + 1) = true := hasQR_of_sq_eq hp_pos hsq_m
  rw [htrue] at hp_false
  exact hp_false rfl

/-- Fundamental Pell solution for `D = 46`: `(24335, 3588)`. -/
theorem fundOne_46 : Pell.fundOneX 46 = 24335 ∧ Pell.fundOneY 46 = 3588 := by
  have heq := Pell.eq_fundOneSol_of_isFundamental isFundamental_46_sol
  refine ⟨?_, ?_⟩
  · rw [Pell.fundOneX_def, ← heq]; rfl
  · rw [Pell.fundOneY_def, ← heq]; rfl

/-- Fundamental Pell solution for `D = 736 = 4^2 * 46`: `(24335, 897)`. -/
theorem fundOne_736 : Pell.fundOneX 736 = 24335 ∧ Pell.fundOneY 736 = 897 := by
  have ha' : Pell.IsFundamental (Pell.fundOneSol 46) :=
    Pell.isFundamental_fundOneSol (by decide : (2 : ℤ) ≤ 46) not_isSquare_46
  have hdvd : (4 : ℤ) ∣ (Pell.fundOneSol 46 ^ 1).y := by
    rw [pow_one, ← Pell.fundOneY_def, fundOne_46.2]
    exact ⟨897, by norm_num⟩
  obtain ⟨hprop, hfund⟩ := isFundamental_of_sq_mul (k := 736) (c := 4) (k' := 46)
    (by norm_num) (by decide) ha' le_rfl hdvd (fun _ hm' _ ↦ hm')
  have heq := Pell.eq_fundOneSol_of_isFundamental hfund
  refine ⟨?_, ?_⟩
  · rw [Pell.fundOneX_def, ← heq]
    simp only [Pell.Solution₁.x_mk, pow_one, ← Pell.fundOneX_def, fundOne_46.1]
  · rw [Pell.fundOneY_def, ← heq]
    simp only [Pell.Solution₁.y_mk, pow_one, ← Pell.fundOneY_def, fundOne_46.2]
    norm_num

end Pell736

section ClassNumber736

open NumberField TauCeti.GlobalNumberFields

local instance instFactNotIsSquare46 : Fact (¬ IsSquare (46 : ℤ)) := ⟨not_isSquare_46⟩

local instance instFactNotIsSquare2944 : Fact (¬ IsSquare (4 * (736 : ℤ))) :=
  ⟨fun h ↦ not_isSquare_736 (isSquare_four_mul_iff.mp h)⟩

private lemma squarefree_46 : Squarefree (46 : ℤ) := by
  intro x ⟨y, hy⟩
  have hx7 : x.natAbs < 7 := by
    by_contra h
    have h1 : (7 : ℤ) ≤ (x.natAbs : ℤ) := by exact_mod_cast (by omega : 7 ≤ x.natAbs)
    have h2 : (49 : ℤ) ≤ x * x := by nlinarith [Int.natAbs_sq x]
    rcases le_or_gt y 0 with hy0 | hy0 <;> nlinarith [mul_self_nonneg x]
  have hx_range : -6 ≤ x ∧ x ≤ 6 := by omega
  rcases hx_range with ⟨h1, h2⟩
  interval_cases x <;> first | exact isUnit_one | exact isUnit_one.neg | omega

private def e46 :
    QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0 ≃ₐ[ℚ]
      QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0 where
  toFun z := ⟨z.re, 8 * z.im⟩
  invFun w := ⟨w.re, w.im / 8⟩
  left_inv z := by ext <;> simp
  right_inv w := by
    ext
    · simp
    · simp; ring
  map_mul' z w := by
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  map_add' z w := by
    ext
    · simp
    · simp; ring
  commutes' q := by ext <;> simp

private lemma ideal_eq_span_of_le_of_absNorm_eq {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} {α : 𝓞 K} {p : ℕ} (hp : 0 < p) (hle : Ideal.span {α} ≤ P)
    (hα : Ideal.absNorm (Ideal.span {α}) = p) (hP : Ideal.absNorm P = p) :
    P = Ideal.span {α} := by
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hle
  have hmul : p = p * Ideal.absNorm Q := by
    calc p = Ideal.absNorm (Ideal.span {α}) := hα.symm
      _ = Ideal.absNorm (P * Q) := by rw [hQ]
      _ = Ideal.absNorm P * Ideal.absNorm Q := map_mul Ideal.absNorm P Q
      _ = p * Ideal.absNorm Q := by rw [hP]
  have hQ1 : Ideal.absNorm Q = 1 :=
    Nat.eq_of_mul_eq_mul_left hp (hmul.symm.trans (mul_one p).symm)
  rw [Ideal.absNorm_eq_one_iff] at hQ1
  rw [hQ, hQ1, Ideal.mul_top]

private lemma mem_span_pair_of_dvd {p r a b : ℤ} (hdvd : p ∣ a + b * r) :
    (QuadraticAlgebra.ringOfIntegersEquiv (d := 46) squarefree_46
      (by decide : (46 : ℤ) % 4 ≠ 1)).symm ⟨a, b⟩ ∈
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)),
        integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 46)) - r} := by
  set e := QuadraticAlgebra.ringOfIntegersEquiv (d := 46) squarefree_46
    (by decide : (46 : ℤ) % 4 ≠ 1)
  set θ := integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 46))
  have hz : (⟨a, b⟩ : QuadraticAlgebra ℤ 46 0) =
      (a : QuadraticAlgebra ℤ 46 0) +
        (b : QuadraticAlgebra ℤ 46 0) * QuadraticAlgebra.omega := by
    ext <;> simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
  have he : e.symm ⟨a, b⟩ = (a : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)) + (b : _) * θ := by
    rw [hz, map_add, map_mul, map_intCast, map_intCast,
      QuadraticAlgebra.ringOfIntegersEquiv_symm_omega]
  obtain ⟨k, hk⟩ := hdvd
  have hrep : (a : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)) + (b : _) * θ =
      (k : _) * (p : _) + (b : _) * (θ - (r : _)) := by
    have hk' : ((a + b * r : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)) =
        ((p * k : ℤ) : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)) := by
      exact_mod_cast hk
    push_cast at hk'
    linear_combination hk'
  rw [he, hrep]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))

private lemma isPrincipal_prime_small_46 {p : ℕ} (hp : p.Prime) (hp_mem : p = 2 ∨ p = 3 ∨ p = 5)
    {P : Ideal (𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0))}
    (hP_prime : P.IsPrime) (hp_in : (p : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)) ∈ P) :
    Submodule.IsPrincipal P := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  rcases (QuadraticAlgebra.isPrime_and_natCast_mem_iff_of_mod_four_ne_one squarefree_46
    (by decide : (46 : ℤ) % 4 ≠ 1)).mp ⟨hP_prime, hp_in⟩ with ⟨rfl, _⟩ | ⟨r, hr_dvd, rfl⟩
  · exact ⟨⟨(p : 𝓞 _), rfl⟩⟩
  · set e := QuadraticAlgebra.ringOfIntegersEquiv (d := 46) squarefree_46
      (by decide : (46 : ℤ) % 4 ≠ 1)
    have hP_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)),
        integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 46)) - r}) = p :=
      QuadraticAlgebra.absNorm_span_natCast_integralSqrt_sub squarefree_46 (by decide) hr_dvd
    have solve_gen : ∀ a b : ℤ, (p : ℤ) ∣ a + b * r →
        (a ^ 2 - 46 * b ^ 2).natAbs = p →
        Submodule.IsPrincipal (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)),
          integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 46)) - r}) := by
      intro a b hdvd hnorm
      set α := e.symm ⟨a, b⟩
      have hα_mem : α ∈ Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)),
          integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 46)) - r} :=
        mem_span_pair_of_dvd hdvd
      have hα_norm : Ideal.absNorm (Ideal.span {α}) = p := by
        rw [Ideal.absNorm_span_singleton,
          QuadraticAlgebra.norm_ringOfIntegersEquiv_symm squarefree_46 (by decide)]
        exact hnorm
      have heq := ideal_eq_span_of_le_of_absNorm_eq hp.pos
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem)) hα_norm hP_norm
      rw [heq]
      exact ⟨⟨α, rfl⟩⟩
    rcases hp_mem with rfl | rfl | rfl
    · have hr2 : (2 : ℤ) ∣ r := by
        obtain ⟨k, hk⟩ := hr_dvd
        have hrem : r % 2 = 0 ∨ r % 2 = 1 := by omega
        rcases hrem with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · set q := r / 2
          have hr1 : r = 2 * q + 1 := by omega
          have hsq : r ^ 2 = 2 * (2 * q ^ 2 + 2 * q) + 1 := by rw [hr1]; ring
          omega
      obtain ⟨k, rfl⟩ := hr2
      exact solve_gen 156 23 ⟨78 + 23 * k, by ring⟩ (by decide)
    · have hr3 : r % 3 = 1 ∨ r % 3 = 2 := by
        obtain ⟨k, hk⟩ := hr_dvd
        have hrem : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · set q := r / 3
          have hr0 : r = 3 * q := by omega
          have hsq : r ^ 2 = 3 * (3 * q ^ 2) := by rw [hr0]; ring
          omega
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hr3 with h | h
      · exact solve_gen 7 (-1) (Int.dvd_of_emod_eq_zero (by omega)) (by decide)
      · exact solve_gen 7 1 (Int.dvd_of_emod_eq_zero (by omega)) (by decide)
    · have hr5 : r % 5 = 1 ∨ r % 5 = 4 := by
        obtain ⟨k, hk⟩ := hr_dvd
        have hrem : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
        rcases hrem with h0 | h1 | h2 | h3 | h4
        · set q := r / 5
          have hr0 : r = 5 * q := by omega
          have hsq : r ^ 2 = 5 * (5 * q ^ 2) := by rw [hr0]; ring
          omega
        · exact Or.inl h1
        · set q := r / 5
          have hr2 : r = 5 * q + 2 := by omega
          have hsq : r ^ 2 = 5 * (5 * q ^ 2 + 4 * q) + 4 := by rw [hr2]; ring
          omega
        · set q := r / 5
          have hr3 : r = 5 * q + 3 := by omega
          have hsq : r ^ 2 = 5 * (5 * q ^ 2 + 6 * q + 1) + 4 := by rw [hr3]; ring
          omega
        · exact Or.inr h4
      rcases hr5 with h | h
      · exact solve_gen 61 9 (Int.dvd_of_emod_eq_zero (by omega)) (by decide)
      · exact solve_gen 61 (-9) (Int.dvd_of_emod_eq_zero (by omega)) (by decide)

open NumberField.RingOfIntegers in
/-- The ring of integers of `ℚ(√46)` is a principal ideal domain. -/
theorem isPrincipalIdealRing_K46 :
    IsPrincipalIdealRing (NumberField.RingOfIntegers (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0)) := by
  let K46 := QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0
  have hfin : Module.finrank ℚ K46 = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : NumberField.discr K46 = 184 := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one squarefree_46 (by decide)]
    norm_num
  have hcpx : InfinitePlace.nrComplexPlaces K46 = 0 :=
    InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr
      (by rw [hdisc]; norm_num) (by rw [hfin]; norm_num)
  have hM_lt : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K46 *
      ((Nat.factorial (Module.finrank ℚ K46) : ℝ) /
        (Module.finrank ℚ K46 : ℝ) ^ (Module.finrank ℚ K46) *
        Real.sqrt |(NumberField.discr K46 : ℝ)|) < 7 := by
    rw [hcpx, hfin, hdisc]
    norm_num
    have hsqrt : Real.sqrt 184 < 14 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hfloor : Nat.floor ((4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K46 *
      ((Nat.factorial (Module.finrank ℚ K46) : ℝ) /
        (Module.finrank ℚ K46 : ℝ) ^ (Module.finrank ℚ K46) *
        Real.sqrt |(NumberField.discr K46 : ℝ)|)) ≤ 6 := by
    have hlt7 : Nat.floor ((4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K46 *
        ((Nat.factorial (Module.finrank ℚ K46) : ℝ) /
          (Module.finrank ℚ K46 : ℝ) ^ (Module.finrank ℚ K46) *
          Real.sqrt |(NumberField.discr K46 : ℝ)|)) < 7 :=
      Nat.floor_lt (by positivity) |>.mpr hM_lt
    omega
  refine isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
    fun p hp_icc hp P hP _ ↦ ?_
  rw [Finset.mem_Icc] at hp_icc
  have hp2 : 2 ≤ p := hp.two_le
  have hp6 : p ≤ 6 := hp_icc.2.trans hfloor
  have hp_mem : p = 2 ∨ p = 3 ∨ p = 5 := by
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp (by decide)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hp (by decide)
  have hP_prime : P.IsPrime := hP.1
  have hP_lies : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hp_under : (p : ℤ) ∈ P.under ℤ := by
    rw [← hP_lies.over]
    exact Ideal.subset_span rfl
  have hp_in : (p : 𝓞 K46) ∈ P := by
    simpa using Ideal.mem_comap.mp hp_under
  exact isPrincipal_prime_small_46 hp hp_mem hP_prime hp_in

/-- The class number of `ℚ(√46)` equals `1`. -/
theorem classNumber_K46_eq_one :
    NumberField.classNumber (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0) = 1 :=
  NumberField.classNumber_eq_one_iff.mpr isPrincipalIdealRing_K46

/-- The class number of `ℚ(√(4 × 736))` equals `1`. -/
theorem classNumber_K736_eq_one :
    NumberField.classNumber (QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0) = 1 := by
  let eO : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0) ≃+*
      𝓞 (QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0) :=
    RingOfIntegers.mapRingEquiv e46.symm.toRingEquiv
  exact (RingEquiv.classNumber_eq_one_iff_isPrincipalIdealRing eO).mpr isPrincipalIdealRing_K46

/-- The ring of integers of `ℚ(√(4 × 736))` is a principal ideal domain. -/
theorem isPrincipalIdealRing_K736 :
    IsPrincipalIdealRing
      (NumberField.RingOfIntegers (QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0)) :=
  NumberField.classNumber_eq_one_iff.mp classNumber_K736_eq_one

/-- The quadratic order `ℤ[√736]` contains no unit of norm `-1`. -/
theorem not_hasNegOneNormUnit_order_736 :
    ¬ (TauCeti.QuadraticOrder.numberFieldOrder (4 * (736 : ℤ))
      (Or.inl (Int.mul_emod_right 4 736))).HasNegOneNormUnit := by
  let O736 := TauCeti.QuadraticOrder.numberFieldOrder (4 * (736 : ℤ))
    (Or.inl (Int.mul_emod_right 4 736))
  change ¬ O736.HasNegOneNormUnit
  rintro ⟨ε, hε⟩
  have hint : IsIntegral ℤ (e46 ((ε : O736.toSubalgebra) :
      QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0)) :=
    (O736.isIntegral ε.1).map (e46.toAlgHom.restrictScalars ℤ)
  let z : 𝓞 (QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0) := ⟨_, hint⟩
  have hnorm : Algebra.norm ℚ (z : QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0) = -1 := by
    change Algebra.norm ℚ (e46 ((ε : O736.toSubalgebra) : _)) = -1
    rw [Algebra.norm_eq_of_algEquiv e46]
    exact hε
  exact TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := 46))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := 46))
    squarefree_46 (p := 23) (by decide) (by decide) z hnorm

private lemma conductorPart_2944 :
    (4 * (736 : ℤ) : ℤ).fundamentalDiscrPart = 184 ∧
      (4 * (736 : ℤ) : ℤ).conductorPart = 4 := by
  have hfund : (184 : ℤ).IsFundamentalDiscr := by
    rw [show (184 : ℤ) = 4 * 46 by rfl, Int.isFundamentalDiscr_four_mul]
    exact ⟨squarefree_46, Or.inl (by decide)⟩
  obtain ⟨h1, h2⟩ := Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq hfund
    (by decide : 0 < 4) (by decide : (4 * (736 : ℤ) : ℤ) = (4 : ℤ) ^ 2 * 184)
  exact ⟨h1.symm, h2.symm⟩

private lemma unitIndex_order_736_eq_one :
    (Units.map ((intAddMulOrder (QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0)
      4).toRingOfIntegers.val :
      (intAddMulOrder (QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0) 4).toRingOfIntegers →*
        𝓞 (QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0))).range.index = 1 := by
  let K736 := QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0
  let K46 := QuadraticAlgebra ℚ ((46 : ℤ) : ℚ) 0
  let O736 := TauCeti.QuadraticOrder.numberFieldOrder (4 * (736 : ℤ))
    (Or.inl (Int.mul_emod_right 4 736))
  have hfin : Module.finrank ℚ K736 = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hord : intAddMulOrder K736 4 = O736 := by
    refine ((NumberFieldOrder.eq_intAddMulOrder_iff hfin).mpr ?_).symm
    rw [TauCeti.QuadraticOrder.index_numberFieldOrder]
    exact conductorPart_2944.2
  have hmem : ∀ u : (𝓞 K736)ˣ, ((u : 𝓞 K736) : K736) ∈ (intAddMulOrder K736 4).toSubalgebra := by
    intro u
    rw [hord, TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]
    let eR : 𝓞 K736 ≃+* 𝓞 K46 := RingOfIntegers.mapRingEquiv e46.toRingEquiv
    let u46 : (𝓞 K46)ˣ := Units.map eR.toMonoidHom u
    have hu46_coe : ((u46 : 𝓞 K46) : K46) = e46 ((u : 𝓞 K736) : K736) :=
      RingOfIntegers.mapRingEquiv_apply e46.toRingEquiv (u : 𝓞 K736)
    have hnorm_unit : IsUnit (Algebra.norm ℤ (u46 : 𝓞 K46)) :=
      u46.isUnit.map (Algebra.norm ℤ : 𝓞 K46 →* ℤ)
    have hnorm_ne : Algebra.norm ℤ (u46 : 𝓞 K46) ≠ -1 := by
      intro hneg
      have hq : Algebra.norm ℚ ((u46 : 𝓞 K46) : K46) = -1 := by
        rw [← Algebra.coe_norm_int (u46 : 𝓞 K46), hneg]
        norm_num
      exact TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd
        (QuadraticAlgebra.minpoly_integralSqrt_omega (d := 46))
        (QuadraticAlgebra.adjoin_integralSqrt_omega (d := 46))
        squarefree_46 (p := 23) (by decide) (by decide) (u46 : 𝓞 K46) hq
    have hnorm1 : Algebra.norm ℤ (u46 : 𝓞 K46) = 1 :=
      (Int.isUnit_iff.mp hnorm_unit).resolve_right hnorm_ne
    let eqv := QuadraticAlgebra.ringOfIntegersEquiv (d := 46) squarefree_46
      (by decide : (46 : ℤ) % 4 ≠ 1)
    let z46 : QuadraticAlgebra ℤ 46 0 := eqv (u46 : 𝓞 K46)
    have hz46_coe : ((u46 : 𝓞 K46) : K46) = ⟨(z46.re : ℚ), (z46.im : ℚ)⟩ := by
      conv_lhs => rw [← eqv.symm_apply_apply (u46 : 𝓞 K46)]
      exact QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe squarefree_46 _ z46
    have hz46_norm : z46.re ^ 2 - 46 * z46.im ^ 2 = 1 := by
      have h := QuadraticAlgebra.norm_ringOfIntegersEquiv_symm squarefree_46
        (by decide : (46 : ℤ) % 4 ≠ 1) z46
      rw [eqv.symm_apply_apply, hnorm1] at h
      exact h.symm
    have hdvd : (3588 : ℤ) ∣ z46.im := by
      rw [← fundOne_46.2]
      exact pell_y_dvd_of_sol (by decide : (0 : ℤ) < 46) not_isSquare_46 hz46_norm
    have hdvd4 : (4 : ℤ) ∣ z46.im := dvd_trans (by decide : (4 : ℤ) ∣ 3588) hdvd
    obtain ⟨k, hk⟩ := hdvd4
    have hu_coe : ((u : 𝓞 K736) : K736) =
        ((zsqrtdEquivOrder 736 ⟨z46.re, k⟩ :
          TauCeti.QuadraticOrder.toSubalgebra (4 * (736 : ℤ))
            (Or.inl (Int.mul_emod_right 4 736))) : K736) := by
      rw [coe_zsqrtdEquivOrder]
      apply e46.injective
      rw [← hu46_coe, hz46_coe, hk]
      ext
      · rfl
      · change ((4 * k : ℤ) : ℚ) = 8 * ((k : ℚ) / 2)
        push_cast
        ring
    rw [hu_coe]
    exact (zsqrtdEquivOrder 736 ⟨z46.re, k⟩).property
  rw [Subgroup.index_eq_one, MonoidHom.range_eq_top]
  intro u
  have h1 : (u : 𝓞 K736) ∈ (intAddMulOrder K736 4).toRingOfIntegers :=
    (NumberFieldOrder.mem_toRingOfIntegers _).mpr (hmem u)
  have h2 : ((u⁻¹ : (𝓞 K736)ˣ) : 𝓞 K736) ∈ (intAddMulOrder K736 4).toRingOfIntegers :=
    (NumberFieldOrder.mem_toRingOfIntegers _).mpr (hmem u⁻¹)
  exact ⟨⟨⟨(u : 𝓞 K736), h1⟩, ⟨((u⁻¹ : (𝓞 K736)ˣ) : 𝓞 K736), h2⟩,
    Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, Units.ext rfl⟩

/-- The wide Picard class number of `ℤ[√736]` equals `4` (`main.tex:439`: `h(4 × 736) = 4`). -/
theorem wideClassNumber_736 : wideClassNumber 736 = 4 := by
  rw [wideClassNumber_of_not_isSquare 736]
  let K736 := QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0
  have hfin : Module.finrank ℚ K736 = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hord : TauCeti.QuadraticOrder.numberFieldOrder (4 * (736 : ℤ))
      (Or.inl (Int.mul_emod_right 4 736)) = intAddMulOrder K736 4 := by
    refine (NumberFieldOrder.eq_intAddMulOrder_iff hfin).mpr ?_
    rw [TauCeti.QuadraticOrder.index_numberFieldOrder]
    exact conductorPart_2944.2
  rw [hord]
  have hform := NumberFieldOrder.card_pic_intAddMulOrder_mul_index_eq hfin 4
  rw [unitIndex_order_736_eq_one, Nat.cast_one, mul_one] at hform
  have hcl : Nat.card (ClassGroup (𝓞 K736)) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact classNumber_K736_eq_one
  have hpf4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.primeFactors_pow 2 (by decide),
      Nat.Prime.primeFactors Nat.prime_two]
  have hfac2 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have hdisc : NumberField.discr K736 = 184 := by
    rw [TauCeti.QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart
      (4 * (736 : ℤ)) (Or.inl (Int.mul_emod_right 4 736))]
    exact conductorPart_2944.1
  have hchi : TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K736)
      (TauCeti.Multiquadratic.isFundamentalDiscr_discr hfin) 2 = 0 := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantChar_two, hdisc]
    decide
  rw [hcl, Nat.cast_one, one_mul, hpf4, Finset.prod_singleton, hfac2] at hform
  simp only [Nat.cast_ofNat] at hform
  rw [hchi] at hform
  norm_num at hform
  omega

/-- The proper $\mathrm{SL}_2(\mathbb{Z})$ class number `properClassNumber 736` equals `8`. -/
theorem properClassNumber_736 : properClassNumber 736 = 8 := by
  let K736 := QuadraticAlgebra ℚ ((4 * (736 : ℤ) : ℤ) : ℚ) 0
  let O736 := TauCeti.QuadraticOrder.numberFieldOrder (4 * (736 : ℤ))
    (Or.inl (Int.mul_emod_right 4 736))
  have hfin : Module.finrank ℚ K736 = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : 0 < NumberField.discr K736 := by
    rw [TauCeti.QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart
      (4 * (736 : ℤ)) (Or.inl (Int.mul_emod_right 4 736)), conductorPart_2944.1]
    norm_num
  rw [properClassNumber_eq_card_narrowPic (by decide : (0 : ℤ) < 736)]
  rw [NumberFieldOrder.card_narrowPic_eq_two_mul_card_pic hfin hdisc O736
    not_hasNegOneNormUnit_order_736]
  rw [← wideClassNumber_of_not_isSquare 736, wideClassNumber_736]

end ClassNumber736

section Section4Applications

private def cands736 : List (ℕ × ℕ) :=
  [(321, 11), (369, 13), (735, 27), (783, 28), (1425, 52), (1473, 54), (1839, 67), (1887, 69),
   (2529, 93), (2577, 95), (2943, 108), (2991, 110), (3633, 133), (3681, 135),
   (4047, 149), (4095, 150)]

private lemma reduced_736_crt_1 :
    ∀ k : Fin 48,
      (23 * k.val + 1) % 16 = 1 ∨ (23 * k.val + 1) % 16 = 15 →
      (23 * k.val + 1) % 3 = 0 →
      23 * k.val + 1 = 321 ∨ 23 * k.val + 1 = 369 ∨
        23 * k.val + 1 = 735 ∨ 23 * k.val + 1 = 783 := by
  decide

private lemma reduced_736_crt_22 :
    ∀ k : Fin 48,
      (23 * k.val + 22) % 16 = 1 ∨ (23 * k.val + 22) % 16 = 15 →
      (23 * k.val + 22) % 3 = 0 →
      23 * k.val + 22 = 321 ∨ 23 * k.val + 22 = 369 ∨
        23 * k.val + 22 = 735 ∨ 23 * k.val + 22 = 783 := by
  decide

private lemma mem_cands736_of_lt :
    ∀ q : Fin 4, ∀ r : ℕ,
      (r = 321 ∨ r = 369 ∨ r = 735 ∨ r = 783) →
      1104 * q.val + r ∈ cands736.map Prod.fst := by
  intro q r hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases q <;> decide

private lemma reduced_736_cands_check :
    cands736.all (fun p ↦ p.1 == 2577 ||
      (736 * p.2 ^ 2 < p.1 ^ 2 + 1471 && p.1 ^ 2 + 1471 < 736 * (p.2 + 1) ^ 2)) = true := by
  decide

/-- Uniqueness of the reduced solution `(2577, 95)` to $X_1^2 - 736 Y_1^2 = -1471$
(`eq.4.6`–`eq.4.8`). -/
theorem eq4_6_reduced_unique {X₁ Y₁ : ℕ} (hX₁ : 0 < X₁) (hY₁ : 0 < Y₁)
    (hcop : IsCoprime (X₁ : ℤ) (Y₁ : ℤ))
    (hsol : (X₁ : ℤ) ^ 2 - 736 * (Y₁ : ℤ) ^ 2 = -1471)
    (hgt : 1 < |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) /
      ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt 736)|)
    (hlt : |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) /
      ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt 736)| < 24335 + 897 * Real.sqrt 736) :
    X₁ = 2577 ∧ Y₁ = 95 := by
  have hsqrt_pos : 0 < Real.sqrt 736 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 736 ^ 2 = 736 := Real.sq_sqrt (by norm_num)
  have hsum_pos : 0 < (X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736 := by
    have hx : (0 : ℝ) < X₁ := by exact_mod_cast hX₁
    have hy : (0 : ℝ) < Y₁ := by exact_mod_cast hY₁
    positivity
  have hprod : ((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) *
      ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt 736) = -1471 := by
    have hr : (X₁ : ℝ) ^ 2 - 736 * (Y₁ : ℝ) ^ 2 = -1471 := by exact_mod_cast hsol
    nlinarith [hsqrt_sq]
  have hdiff_ne : (X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt 736 ≠ 0 := by
    intro h0
    rw [h0, div_zero, abs_zero] at hgt
    norm_num at hgt
  have hdiff_neg : (X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt 736 < 0 := by
    nlinarith
  have hratio : |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) /
      ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt 736)| =
      ((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) ^ 2 / 1471 := by
    have hmul : ((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) /
        ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt 736) =
        -((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) ^ 2 / 1471 := by
      field_simp [hdiff_ne]
      nlinarith [hprod]
    rw [hmul, neg_div, abs_neg, abs_of_pos (by positivity)]
  have hbound_897 : 897 * Real.sqrt 736 < 24336 := by
    have hsq : (897 * Real.sqrt 736) ^ 2 < (24336 : ℝ) ^ 2 := by
      nlinarith [hsqrt_sq]
    nlinarith [show (0 : ℝ) ≤ 897 * Real.sqrt 736 by positivity]
  have hsum_sq : ((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) ^ 2 < 8462 ^ 2 := by
    rw [hratio] at hlt
    have h1 : ((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736) ^ 2 <
        1471 * (24335 + 897 * Real.sqrt 736) := by
      linarith
    nlinarith
  have hsum_lt : (X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt 736 < 8462 := by nlinarith
  have hX₁_lt : (X₁ : ℝ) < 4231 := by linarith
  have hX₁_le : X₁ ≤ 4230 := by
    have hlt_nat : X₁ < 4231 := by exact_mod_cast hX₁_lt
    omega
  have hnat : X₁ ^ 2 + 1471 = 736 * Y₁ ^ 2 := by
    have hz : ((X₁ ^ 2 + 1471 : ℕ) : ℤ) = ((736 * Y₁ ^ 2 : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hz
  have h16 : X₁ % 16 = 1 ∨ X₁ % 16 = 15 := by
    have h32 : (X₁ ^ 2 + 1471) % 32 = 0 := by
      rw [hnat, show 736 * Y₁ ^ 2 = 32 * (23 * Y₁ ^ 2) by ring, Nat.mul_mod_right]
    have hdiv : X₁ = 16 * (X₁ / 16) + X₁ % 16 := (Nat.div_add_mod X₁ 16).symm
    have hmod : ((X₁ % 16) ^ 2 + 1471) % 32 = 0 := by
      have hsq : X₁ ^ 2 + 1471 =
          32 * (8 * (X₁ / 16) ^ 2 + (X₁ / 16) * (X₁ % 16)) + ((X₁ % 16) ^ 2 + 1471) := by
        conv_lhs => rw [hdiv]
        ring
      omega
    have hfin : ∀ a : Fin 16, (a.val ^ 2 + 1471) % 32 = 0 → a.val = 1 ∨ a.val = 15 := by decide
    exact hfin ⟨X₁ % 16, Nat.mod_lt _ (by decide)⟩ hmod
  have h3 : X₁ % 3 = 0 := by
    have hmod : ((X₁ % 3) ^ 2 + 1471) % 3 = (736 * (Y₁ % 3) ^ 2) % 3 := by
      have h := congrArg (· % 3) hnat
      rwa [Nat.add_mod, Nat.pow_mod X₁ 2 3, ← Nat.add_mod,
        Nat.mul_mod 736 (Y₁ ^ 2) 3, Nat.pow_mod Y₁ 2 3, ← Nat.mul_mod 736 _ 3] at h
    have hfin : ∀ a b : Fin 3, (a.val ^ 2 + 1471) % 3 = (736 * b.val ^ 2) % 3 → a.val = 0 := by
      decide
    exact hfin ⟨X₁ % 3, Nat.mod_lt _ (by decide)⟩ ⟨Y₁ % 3, Nat.mod_lt _ (by decide)⟩ hmod
  have h23 : X₁ % 23 = 1 ∨ X₁ % 23 = 22 := by
    have hmod0 : (X₁ ^ 2 + 1471) % 23 = 0 := by
      rw [hnat, show 736 * Y₁ ^ 2 = 23 * (32 * Y₁ ^ 2) by ring, Nat.mul_mod_right]
    have hmod : ((X₁ % 23) ^ 2 + 1471) % 23 = 0 := by
      rwa [Nat.add_mod, Nat.pow_mod X₁ 2 23, ← Nat.add_mod] at hmod0
    have hfin : ∀ a : Fin 23, (a.val ^ 2 + 1471) % 23 = 0 → a.val = 1 ∨ a.val = 22 := by decide
    exact hfin ⟨X₁ % 23, Nat.mod_lt _ (by decide)⟩ hmod
  set r : ℕ := X₁ % 1104
  have hr_lt : r < 1104 := Nat.mod_lt _ (by decide)
  have hr16 : r % 16 = 1 ∨ r % 16 = 15 := by
    rwa [Nat.mod_mod_of_dvd X₁ (by decide : 16 ∣ 1104)]
  have hr3 : r % 3 = 0 := by
    rwa [Nat.mod_mod_of_dvd X₁ (by decide : 3 ∣ 1104)]
  have hr23 : r % 23 = 1 ∨ r % 23 = 22 := by
    rwa [Nat.mod_mod_of_dvd X₁ (by decide : 23 ∣ 1104)]
  have hmem_r : r = 321 ∨ r = 369 ∨ r = 735 ∨ r = 783 := by
    set k : ℕ := r / 23
    have hk_lt : k < 48 := Nat.div_lt_of_lt_mul hr_lt
    have hdiv23 : r = 23 * k + r % 23 := (Nat.div_add_mod r 23).symm
    rcases hr23 with h23_1 | h23_22
    · rw [h23_1] at hdiv23
      rw [hdiv23] at hr16 hr3 ⊢
      exact reduced_736_crt_1 ⟨k, hk_lt⟩ hr16 hr3
    · rw [h23_22] at hdiv23
      rw [hdiv23] at hr16 hr3 ⊢
      exact reduced_736_crt_22 ⟨k, hk_lt⟩ hr16 hr3
  have hX₁_mem : X₁ ∈ cands736.map Prod.fst := by
    have hdiv : X₁ = 1104 * (X₁ / 1104) + r := (Nat.div_add_mod X₁ 1104).symm
    have hq_lt : X₁ / 1104 < 4 := Nat.div_lt_of_lt_mul (by omega)
    rw [hdiv]
    exact mem_cands736_of_lt ⟨X₁ / 1104, hq_lt⟩ r hmem_r
  obtain ⟨⟨X, s⟩, hmem, hX_eq⟩ := List.mem_map.mp hX₁_mem
  dsimp only at hX_eq
  subst hX_eq
  have hX_eq : X = 2577 := by
    have hall := (List.all_eq_true.mp reduced_736_cands_check) (X, s) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    rcases hall with rfl | ⟨hlo, hhi⟩
    · rfl
    · exfalso
      have hlt1 : s ^ 2 < Y₁ ^ 2 := by linarith only [hlo, hnat]
      have hlt2 : Y₁ ^ 2 < (s + 1) ^ 2 := by linarith only [hhi, hnat]
      by_cases hle : Y₁ ≤ s
      · nlinarith only [hlt1, hle]
      · have hle2 : s + 1 ≤ Y₁ := by omega
        nlinarith only [hlt2, hle2]
  have hY₁_eq : Y₁ = 95 := by
    subst hX_eq
    have hYsq : Y₁ ^ 2 = 95 ^ 2 := by linarith only [hnat]
    nlinarith only [hYsq, hY₁]
  exact ⟨hX_eq, hY₁_eq⟩

private lemma not_dvd_736_of_sol {x y z : ℕ} (hz : 0 < z)
    (hsol : (x : ℤ) ^ 2 + 1471 ^ y = 736 ^ z) :
    IsCoprime (x : ℤ) 736 := by
  have hx2 : ¬ (2 : ℤ) ∣ (x : ℤ) := by
    intro ⟨k, hk⟩
    have h1471_even : (2 : ℤ) ∣ (1471 : ℤ) ^ y := by
      have h736 : (2 : ℤ) ∣ (736 : ℤ) ^ z :=
        dvd_trans (by decide : (2 : ℤ) ∣ 736) (dvd_pow_self 736 hz.ne')
      have heq : (1471 : ℤ) ^ y = (736 : ℤ) ^ z - (x : ℤ) ^ 2 := by linarith
      rw [heq]
      refine dvd_sub h736 ?_
      rw [hk, mul_pow]
      exact dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 2 ^ 2) (k ^ 2)
    have h2_1471 : (2 : ℤ) ∣ (1471 : ℤ) :=
      Int.Prime.dvd_pow' (by decide : Nat.Prime 2) h1471_even
    norm_num at h2_1471
  have hx23 : ¬ (23 : ℤ) ∣ (x : ℤ) := by
    intro ⟨k, hk⟩
    have h1471_23 : (23 : ℤ) ∣ (1471 : ℤ) ^ y := by
      have h736 : (23 : ℤ) ∣ (736 : ℤ) ^ z :=
        dvd_trans (by decide : (23 : ℤ) ∣ 736) (dvd_pow_self 736 hz.ne')
      have heq : (1471 : ℤ) ^ y = (736 : ℤ) ^ z - (x : ℤ) ^ 2 := by linarith
      rw [heq]
      refine dvd_sub h736 ?_
      rw [hk, mul_pow]
      exact dvd_mul_of_dvd_left (by decide : (23 : ℤ) ∣ 23 ^ 2) (k ^ 2)
    have h23_1471 : (23 : ℤ) ∣ (1471 : ℤ) :=
      Int.Prime.dvd_pow' (by decide : Nat.Prime 23) h1471_23
    norm_num at h23_1471
  have hcop2 : IsCoprime (x : ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
      show (2 : ℤ).natAbs = 2 from rfl,
      Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact fun h ↦ hx2 (Int.natCast_dvd_natCast.mpr h)
  have hcop23 : IsCoprime (x : ℤ) 23 := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
      show (23 : ℤ).natAbs = 23 from rfl,
      Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 23)]
    exact fun h ↦ hx23 (Int.natCast_dvd_natCast.mpr h)
  rw [show (736 : ℤ) = 2 ^ 5 * 23 by norm_num]
  exact hcop2.pow_right.mul_right hcop23

private lemma no_sol_736_of_odd_core {x y z : ℕ} (hx : 0 < x) (hz : 0 < z) (hz_odd : Odd z)
    (hy : y = 3 ∨ y = 5) (hsol : (x : ℤ) ^ 2 + 1471 ^ y = 736 ^ z) : False := by
  have hy_pos : 0 < y := by rcases hy with rfl | rfl <;> decide
  have hz_ne1 : z ≠ 1 := by
    rintro rfl
    have hge : (1471 : ℤ) ^ 3 ≤ (1471 : ℤ) ^ y := by rcases hy with rfl | rfl <;> norm_num
    have hx2 : (0 : ℤ) < (x : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hx)
    norm_num at hsol
    omega
  obtain ⟨m, hm⟩ := hz_odd
  have hm_pos : 0 < m := by omega
  have hXY : IsCoprime (x : ℤ) ((736 : ℤ) ^ m) :=
    (not_dvd_736_of_sol hz hsol).pow_right
  have hsol_pell : (x : ℤ) ^ 2 - 736 * ((736 : ℤ) ^ m) ^ 2 = (-1471) ^ y := by
    have hpow : (736 : ℤ) ^ z = 736 * ((736 : ℤ) ^ m) ^ 2 := by
      rw [hm, pow_add, pow_one, mul_comm 2 m, pow_mul, mul_comm]
    have hneg : ((-1471 : ℤ)) ^ y = -((1471 : ℤ) ^ y) := by
      rcases hy with rfl | rfl <;> ring
    linarith
  obtain ⟨X₁, Y₁, Z₁, t, lam, U, V, hX₁, hY₁, hZ₁, ht, hlam, hy_eq, hsol₁, hcop₁, hdvd_h,
      hgt, hlt, huv, hrep_z, _⟩ :=
    lemma2_5 (by decide : (0 : ℤ) < 736) not_isSquare_736 ⟨-736, by norm_num⟩
      (by decide : 1 < (-1471 : ℤ).natAbs) ⟨2, 1, by norm_num⟩ hXY hy_pos hsol_pell
  rw [properClassNumber_736] at hdvd_h
  have hZ₁_eq : Z₁ = 1 := by
    have hZ₁_dvd_y : Z₁ ∣ y := ⟨t, hy_eq⟩
    have hle8 : Z₁ ≤ 8 := Nat.le_of_dvd (by decide) hdvd_h
    have hy_dvd : Z₁ ∣ 3 ∨ Z₁ ∣ 5 := by
      rcases hy with rfl | rfl
      · exact Or.inl hZ₁_dvd_y
      · exact Or.inr hZ₁_dvd_y
    interval_cases Z₁ <;>
      first | rfl | exact absurd hdvd_h (by decide) | exact absurd hy_dvd (by decide)
  subst Z₁
  have ht_eq : t = y := by omega
  subst t
  rw [pow_one] at hsol₁
  rw [fundOne_736.1, fundOne_736.2] at hlt
  obtain ⟨hX₁_eq, hY₁_eq⟩ := eq4_6_reduced_unique hX₁ hY₁ hcop₁ hsol₁ hgt hlt
  subst X₁; subst Y₁
  have him : (736 : ℤ) ^ m =
      ((⟨(2577 : ℤ), lam * (95 : ℤ)⟩ : ℤ√736) ^ y).re * V +
        ((⟨(2577 : ℤ), lam * (95 : ℤ)⟩ : ℤ√736) ^ y).im * U := by
    have h := congrArg Zsqrtd.im hrep_z
    simpa [Zsqrtd.im_mul] using h
  have h23_m : (23 : ℤ) ∣ (736 : ℤ) ^ m :=
    dvd_trans (by decide : (23 : ℤ) ∣ 736) (dvd_pow_self 736 hm_pos.ne')
  have h23_V : (23 : ℤ) ∣ V := by
    have h897 : (897 : ℤ) ∣ V := by
      rw [← fundOne_736.2]
      exact pell_y_dvd_of_sol (by decide : (0 : ℤ) < 736) not_isSquare_736 huv
    exact dvd_trans (by decide : (23 : ℤ) ∣ 897) h897
  have h23_U : ¬ (23 : ℤ) ∣ U := by
    intro hU
    have h1 : (23 : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_sub (dvd_pow hU two_ne_zero) (dvd_mul_of_dvd_left (by decide) _)
    norm_num at h1
  have h23_g : (23 : ℤ) ∣ ((⟨(2577 : ℤ), lam * (95 : ℤ)⟩ : ℤ√736) ^ y).im := by
    have h23_gU : (23 : ℤ) ∣ ((⟨(2577 : ℤ), lam * (95 : ℤ)⟩ : ℤ√736) ^ y).im * U := by
      have heq : ((⟨(2577 : ℤ), lam * (95 : ℤ)⟩ : ℤ√736) ^ y).im * U =
          (736 : ℤ) ^ m - ((⟨(2577 : ℤ), lam * (95 : ℤ)⟩ : ℤ√736) ^ y).re * V := by linarith
      rw [heq]
      exact dvd_sub h23_m (dvd_mul_of_dvd_right h23_V _)
    exact (Int.Prime.dvd_mul' (by decide : Nat.Prime 23) h23_gU).resolve_right h23_U
  rcases hy with rfl | rfl
  · rcases hlam with rfl | rfl
    · have hg : ((⟨(2577 : ℤ), 1 * (95 : ℤ)⟩ : ℤ√736) ^ 3).im = 2523692765 := by
        rw [pow_succ, pow_succ, pow_one]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        norm_num
      rw [hg] at h23_g
      norm_num at h23_g
    · have hg : ((⟨(2577 : ℤ), (-1) * (95 : ℤ)⟩ : ℤ√736) ^ 3).im = -2523692765 := by
        rw [pow_succ, pow_succ, pow_one]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        norm_num
      rw [hg] at h23_g
      norm_num at h23_g
  · rcases hlam with rfl | rfl
    · have hg : ((⟨(2577 : ℤ), 1 * (95 : ℤ)⟩ : ℤ√736) ^ 5).im = 67046082379264475 := by
        rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        norm_num
      rw [hg] at h23_g
      norm_num at h23_g
    · have hg : ((⟨(2577 : ℤ), (-1) * (95 : ℤ)⟩ : ℤ√736) ^ 5).im = -67046082379264475 := by
        rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        norm_num
      rw [hg] at h23_g
      norm_num at h23_g

/-- Equation `eq.4.1`: $x^2 + 1471^3 = 736^z$ has no positive integer solution with odd $z$. -/
theorem eq4_1_no_sol_of_odd {x z : ℕ} (hx : 0 < x) (hz : 0 < z) (hz_odd : Odd z)
    (hsol : (x : ℤ) ^ 2 + 1471 ^ 3 = 736 ^ z) : False :=
  no_sol_736_of_odd_core hx hz hz_odd (Or.inl rfl) hsol

/-- Equation `eq.4.2`: $x^2 + 1471^5 = 736^z$ has no positive integer solution with odd $z$. -/
theorem eq4_2_no_sol_of_odd {x z : ℕ} (hx : 0 < x) (hz : 0 < z) (hz_odd : Odd z)
    (hsol : (x : ℤ) ^ 2 + 1471 ^ 5 = 736 ^ z) : False :=
  no_sol_736_of_odd_core hx hz hz_odd (Or.inr rfl) hsol

/-- Solution-predicate form of `eq.4.1`: no positive solution with `y = 3` and odd `z`. -/
theorem not_isSol_736_three_of_odd {x z : ℕ} (hz_odd : Odd z) : ¬ IsSol 736 x 3 z := by
  rw [isSol_iff]
  rintro ⟨hx, _, hz, hsol⟩
  have h1471 : (2 * ((736 : ℕ) : ℤ) - 1) = 1471 := by norm_num
  have h736z : ((736 : ℕ) : ℤ) = 736 := by norm_num
  rw [h1471, h736z] at hsol
  exact eq4_1_no_sol_of_odd hx hz hz_odd hsol

/-- Solution-predicate form of `eq.4.2`: no positive solution with `y = 5` and odd `z`. -/
theorem not_isSol_736_five_of_odd {x z : ℕ} (hz_odd : Odd z) : ¬ IsSol 736 x 5 z := by
  rw [isSol_iff]
  rintro ⟨hx, _, hz, hsol⟩
  have h1471 : (2 * ((736 : ℕ) : ℤ) - 1) = 1471 := by norm_num
  have h736z : ((736 : ℕ) : ℤ) = 736 := by norm_num
  rw [h1471, h736z] at hsol
  exact eq4_2_no_sol_of_odd hx hz hz_odd hsol

end Section4Applications

end Papers.arxiv_2301_05431
