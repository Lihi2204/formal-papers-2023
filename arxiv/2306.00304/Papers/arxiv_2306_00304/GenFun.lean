module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinsuke Iwao, "On flagged $K$-theoretic
   symmetric polynomials", arXiv:2306.00304 (v1), https://arxiv.org/abs/2306.00304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
# Generating Functions and Matsumura Determinants

This module formalizes Section 1 and the formal residue apparatus of
`arXiv:2306.00304v1` (Shinsuke Iwao, "On flagged $K$-theoretic symmetric polynomials"),
under standard Lean axioms.

## Main declarations

* `intervalProdUnit`: extended interval product `\prod_{k=q}^p X_k` in a commutative group.
* `Laurentβ`, `betaVar`, `zPow`, `betaSeriesToLaurentβ`, `extractZCoeff`: formal power series in
  `β` over Laurent series in `z` (`R((z))[[β]]`), together with `[z^n]` coefficient extraction.
* `oneAddBetaZInvUnit`, `oneAddBetaScalarUnit`, `oneSubScalarZUnit`, `grothFactorUnit`: the
  fundamental units `(1 + β z^{-1})`, `(1 + β x_k)`, `(1 - x_k z)`, and `(1 + β x_k)/(1 - x_k z)`.
* `genSeriesBracket`, `genSeriesDoubleBracket`, `GBracket`, `GDoubleBracket`: generating series
  and coefficients `G_n^{[p/q]}(x)` and `G_n^{[[p/q]]}(x)`.
* `binomialSeriesZInv`, `betaBinomSum`, `flaggedSkewGrothendieck`,
  `flaggedSkewGrothendieckDouble`, `flaggedSkewGrothendieckYD`, `flaggedSkewGrothendieckDoubleYD`:
  binomial `β`-expansions and Matsumura's determinantal formulas for flagged skew Grothendieck
  polynomials.
* `GDoubleBracket_eq_GBracket_of_lt_pred`, `flaggedSkewGrothendieck_eq_double`,
  `flaggedSkewGrothendieck_eq_double_of_g_eq_one`: the coincidence theorem between
  `G_{\lambda/\mu, f/g}(x)` and `G_{\lambda/\mu, [[f/g]]}(x)`, together with a concrete separation
  witness when the hypothesis fails.
* `DoubleLaurentβ`, `laurentβToDouble`, `tLaurentβToDouble`, `invTSubZ`, `extractTNegOne`,
  `extractTNegOne_tSeries_mul_invTSubZ`: formal series residue extraction in `R((t))((z))[[β]]`.

## Source correspondence

* Equation `(1)` (`G_n^{[p/q]}(x)`) and `\eqref{eq:gen1}` (`G_n^{[[p/q]]}(x)`):
  `genSeriesBracket`, `genSeriesDoubleBracket`, `GBracket`, `GDoubleBracket`.
  In the two Section 1 generating-series displays of `arXiv:2306.00304v1`, `u` is a notational
  variant for `z` (written `z` from Section 3.1 onward).
* Extended product convention in Section 3.1: `intervalProdUnit` and its splitting laws.
* Equation `(2)` and `\eqref{eq:def_det}`: `flaggedSkewGrothendieck`,
  `flaggedSkewGrothendieckDouble`.
* Section 1 coincidence criterion: `GDoubleBracket_eq_GBracket_of_lt_pred`,
  `flaggedSkewGrothendieck_eq_double`, `flaggedSkewGrothendieck_eq_double_of_g_eq_one`.
* Residue computation in Section 3.2 (`\eqref{eq:contour}`–`\eqref{eq:entry}`):
  `extractTNegOne_tSeries_mul_invTSubZ`.

## Formalization Notes

* Section 1 (`main.tex:93-97, 111-118`, logged in `README.md#formalization-notes` §2): the
  right-hand sides of `(1)`
  and `\eqref{eq:gen1}` print `u` in place of `z`; following Section 3.1 onward, `genSeriesBracket`
  and `genSeriesDoubleBracket` use the single indeterminate `z` in `R((z))[[β]]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_00304

/-! ### Extended interval products -/

section IntervalProd

variable {G : Type*} [CommGroup G]

/-- Extended interval product `\prod_{k=q}^p X_k` in a commutative group, returning
`\prod_{k=q}^p X_k` when `q ≤ p`, `1` when `p = q - 1`, and
`(\prod_{k=p+1}^{q-1} X_k)⁻¹` when `p < q - 1`. -/
def intervalProdUnit (X : ℤ → G) (q p : ℤ) : G :=
  if q ≤ p then ∏ k ∈ Finset.Icc q p, X k
  else if p = q - 1 then 1
  else (∏ k ∈ Finset.Icc (p + 1) (q - 1), X k)⁻¹

/-- Definitional equation for `intervalProdUnit`. -/
theorem intervalProdUnit_def (X : ℤ → G) (q p : ℤ) :
    intervalProdUnit X q p =
      if q ≤ p then ∏ k ∈ Finset.Icc q p, X k
      else if p = q - 1 then 1
      else (∏ k ∈ Finset.Icc (p + 1) (q - 1), X k)⁻¹ := rfl

@[simp]
theorem intervalProdUnit_of_le (X : ℤ → G) {q p : ℤ} (h : q ≤ p) :
    intervalProdUnit X q p = ∏ k ∈ Finset.Icc q p, X k := by
  rw [intervalProdUnit, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

@[simp]
theorem intervalProdUnit_pred (X : ℤ → G) (q : ℤ) : intervalProdUnit X q (q - 1) = 1 := by
  rw [intervalProdUnit, ite_eq_right_iff.mpr (by lia), ite_eq_left_iff.mpr (by lia)]

/-- Branch `p = q - 1` of `intervalProdUnit`. -/
theorem intervalProdUnit_of_eq_pred (X : ℤ → G) {q p : ℤ} (h : p = q - 1) :
    intervalProdUnit X q p = 1 := by subst h; exact intervalProdUnit_pred X q

@[simp]
theorem intervalProdUnit_of_lt_pred (X : ℤ → G) {q p : ℤ} (h : p < q - 1) :
    intervalProdUnit X q p = (∏ k ∈ Finset.Icc (p + 1) (q - 1), X k)⁻¹ := by
  rw [intervalProdUnit, ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]

private lemma prod_Icc_split (X : ℤ → G) {a b c : ℤ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    (∏ k ∈ Finset.Icc a b, X k) * (∏ k ∈ Finset.Icc (b + 1) c, X k) =
      ∏ k ∈ Finset.Icc a c, X k := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; lia
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; lia
  rw [← Finset.prod_union hdisj, hunion]

private lemma intervalProdUnit_eq_div_of_le (X : ℤ → G) {M q p : ℤ}
    (hq : M ≤ q) (hp : M ≤ p + 1) :
    intervalProdUnit X q p =
      (∏ k ∈ Finset.Icc M p, X k) * (∏ k ∈ Finset.Icc M (q - 1), X k)⁻¹ := by
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · rw [intervalProdUnit_of_lt_pred X hlt, ← prod_Icc_split X hp (by lia : p ≤ q - 1),
      mul_inv_rev, mul_comm (∏ k ∈ Finset.Icc (p + 1) (q - 1), X k)⁻¹, ← mul_assoc,
      mul_inv_cancel, one_mul]
  · rw [intervalProdUnit_of_eq_pred X heq, heq, mul_inv_cancel]
  · rw [intervalProdUnit_of_le X (by lia : q ≤ p),
      ← prod_Icc_split X (by lia : M ≤ (q - 1) + 1) (by lia : q - 1 ≤ p)]
    simp only [sub_add_cancel]
    rw [mul_comm (∏ k ∈ Finset.Icc M (q - 1), X k), mul_assoc, mul_inv_cancel, mul_one]

/-- Splitting identity for the extended interval product. -/
theorem intervalProdUnit_split (X : ℤ → G) (q m p : ℤ) :
    intervalProdUnit X q m * intervalProdUnit X (m + 1) p = intervalProdUnit X q p := by
  let M := min q (min (m + 1) (p + 1))
  rw [intervalProdUnit_eq_div_of_le X (M := M) (by lia) (by lia),
    intervalProdUnit_eq_div_of_le X (M := M) (by lia) (by lia),
    intervalProdUnit_eq_div_of_le X (M := M) (by lia) (by lia)]
  simp only [add_sub_cancel_right]
  rw [mul_assoc, mul_comm (∏ k ∈ Finset.Icc M (q - 1), X k)⁻¹, ← mul_assoc, ← mul_assoc,
    mul_comm (∏ k ∈ Finset.Icc M m, X k) (∏ k ∈ Finset.Icc M p, X k),
    mul_assoc (∏ k ∈ Finset.Icc M p, X k), mul_inv_cancel, mul_one]

/-- Expressing an extended interval product as a ratio of prefixes starting at `1`. -/
theorem intervalProdUnit_eq_div (X : ℤ → G) (q p : ℤ) :
    intervalProdUnit X q p = intervalProdUnit X 1 p * (intervalProdUnit X 1 (q - 1))⁻¹ := by
  have h := intervalProdUnit_split X 1 (q - 1) p; rw [sub_add_cancel] at h
  rw [← h, mul_comm (intervalProdUnit X 1 (q - 1)), mul_assoc, mul_inv_cancel, mul_one]

/-- Inversion of the factors commutes with the extended interval product. -/
theorem intervalProdUnit_inv (X : ℤ → G) (q p : ℤ) :
    intervalProdUnit (fun k ↦ (X k)⁻¹) q p = (intervalProdUnit X q p)⁻¹ := by
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · simp [hlt, Finset.prod_inv_distrib]
  · simp [heq]
  · simp [show q ≤ p by lia, Finset.prod_inv_distrib]

/-- Inverting an extended interval product reverses its bounds. -/
theorem inv_intervalProdUnit (X : ℤ → G) (q p : ℤ) :
    (intervalProdUnit X q p)⁻¹ = intervalProdUnit X (p + 1) (q - 1) := by
  let M := min q (p + 1)
  rw [intervalProdUnit_eq_div_of_le X (M := M) (by lia) (by lia),
    intervalProdUnit_eq_div_of_le X (M := M) (by lia) (by lia)]
  simp only [add_sub_cancel_right, mul_inv_rev, inv_inv]

/-- Pointwise multiplication distributes over the extended interval product. -/
theorem intervalProdUnit_mul (X Y : ℤ → G) (q p : ℤ) :
    intervalProdUnit (fun k ↦ X k * Y k) q p =
      intervalProdUnit X q p * intervalProdUnit Y q p := by
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · simp only [intervalProdUnit_of_lt_pred _ hlt, Finset.prod_mul_distrib, mul_inv]
  · simp [heq]
  · simp [show q ≤ p by lia, Finset.prod_mul_distrib]

@[simp]
theorem intervalProdUnit_one (q p : ℤ) :
    intervalProdUnit (fun _ ↦ (1 : G)) q p = 1 := by
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · simp [hlt]
  · simp [heq]
  · simp [show q ≤ p by lia]

/-- Single-element interval product `intervalProdUnit X q q = X q`. -/
theorem intervalProdUnit_self (X : ℤ → G) (q : ℤ) : intervalProdUnit X q q = X q := by
  rw [intervalProdUnit_of_le X (le_refl q), Finset.Icc_self, Finset.prod_singleton]

end IntervalProd

/-! ### The formal ring `R((z))[[β]]` -/

section LaurentBeta

/-- Formal power series in `β` over formal Laurent series in `z`, modeling `R((z))[[β]]`. -/
abbrev Laurentβ (R : Type*) [CommRing R] := PowerSeries (LaurentSeries R)

variable {R : Type*} [CommRing R]

/-- The indeterminate `β` in `R((z))[[β]]`. -/
def betaVar : Laurentβ R := PowerSeries.X

/-- Definitional equation for `betaVar`. -/
theorem betaVar_def : (betaVar : Laurentβ R) = PowerSeries.X := rfl

@[simp]
theorem coeff_betaVar (d : ℕ) :
    PowerSeries.coeff d (betaVar : Laurentβ R) = if d = 1 then 1 else 0 := by
  rw [betaVar, PowerSeries.coeff_X]

@[simp]
theorem constantCoeff_betaVar : PowerSeries.constantCoeff (betaVar : Laurentβ R) = 0 :=
  PowerSeries.constantCoeff_X

/-- The monomial `z^n` in `R((z))[[β]]`. -/
def zPow (n : ℤ) : Laurentβ R := PowerSeries.C (HahnSeries.single n (1 : R))

/-- Definitional equation for `zPow`. -/
theorem zPow_def (n : ℤ) : zPow (R := R) n = PowerSeries.C (HahnSeries.single n (1 : R)) := rfl

@[simp]
theorem zPow_zero : zPow (R := R) 0 = 1 := by rw [zPow, HahnSeries.single_zero_one, map_one]

/-- Exponent addition law `z^{m + n} = z^m z^n` in `Laurentβ R`. -/
theorem zPow_add (m n : ℤ) : zPow (R := R) (m + n) = zPow m * zPow n := by
  rw [zPow, zPow, zPow, ← map_mul, HahnSeries.single_mul_single, mul_one]

@[simp]
theorem zPow_mul_zPow (m n : ℤ) : zPow (R := R) m * zPow n = zPow (m + n) :=
  (zPow_add m n).symm

/-- Left inverse law `z^{-n} z^n = 1` in `Laurentβ R`. -/
theorem zPow_neg_mul_zPow (n : ℤ) : zPow (R := R) (-n) * zPow n = 1 := by
  rw [zPow_mul_zPow, neg_add_cancel, zPow_zero]

/-- Right inverse law `z^n z^{-n} = 1` in `Laurentβ R`. -/
theorem zPow_mul_zPow_neg (n : ℤ) : zPow (R := R) n * zPow (-n) = 1 := by
  rw [zPow_mul_zPow, add_neg_cancel, zPow_zero]

@[simp]
theorem coeff_zPow (n : ℤ) (d : ℕ) :
    PowerSeries.coeff d (zPow (R := R) n) = if d = 0 then HahnSeries.single n (1 : R) else 0 := by
  rw [zPow, PowerSeries.coeff_C]

@[simp]
theorem constantCoeff_zPow (n : ℤ) :
    PowerSeries.constantCoeff (zPow (R := R) n) = HahnSeries.single n (1 : R) :=
  PowerSeries.constantCoeff_C _

/-- Nonnegative powers `zPow (k : ℤ) = (zPow 1) ^ k` in `Laurentβ R`. -/
theorem zPow_natCast (k : ℕ) : zPow (R := R) (k : ℤ) = (zPow 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, zPow_add, ih, pow_succ]

/-- Canonical ring embedding `R[[β]] →+* R((z))[[β]]`. -/
def betaSeriesToLaurentβ : PowerSeries R →+* Laurentβ R := PowerSeries.map HahnSeries.C

@[simp]
theorem betaSeriesToLaurentβ_C (a : R) :
    betaSeriesToLaurentβ (PowerSeries.C a) = PowerSeries.C (HahnSeries.C a) :=
  PowerSeries.map_C _ _

@[simp]
theorem betaSeriesToLaurentβ_X : betaSeriesToLaurentβ (PowerSeries.X : PowerSeries R) = betaVar :=
  PowerSeries.map_X _

@[simp]
theorem coeff_betaSeriesToLaurentβ (f : PowerSeries R) (d : ℕ) :
    PowerSeries.coeff d (betaSeriesToLaurentβ f) = HahnSeries.C (PowerSeries.coeff d f) :=
  PowerSeries.coeff_map _ _ _

/-- `betaSeriesToLaurentβ` agrees with `algebraMap (PowerSeries R) (Laurentβ R)`. -/
theorem betaSeriesToLaurentβ_eq_algebraMap (f : PowerSeries R) :
    betaSeriesToLaurentβ f = algebraMap (PowerSeries R) (Laurentβ R) f := by
  rw [PowerSeries.algebraMap_apply'']
  ext d n; simp only [coeff_betaSeriesToLaurentβ, PowerSeries.coeff_map]
  change (HahnSeries.C (PowerSeries.coeff d f)).coeff n =
    (HahnSeries.ofPowerSeries ℤ R (PowerSeries.C (PowerSeries.coeff d f))).coeff n
  rw [HahnSeries.ofPowerSeries_C]

variable (R) in
/-- The unit `1 + β z⁻¹` in `R((z))[[β]]ˣ`. -/
def oneAddBetaZInvUnit : (Laurentβ R)ˣ where
  val := 1 + betaVar * zPow (-1)
  inv := PowerSeries.invOfUnit (1 + betaVar * zPow (-1)) 1
  val_inv := PowerSeries.mul_invOfUnit _ 1 (by simp [betaVar])
  inv_val := PowerSeries.invOfUnit_mul _ 1 (by simp [betaVar])

@[simp]
theorem val_oneAddBetaZInvUnit :
    (oneAddBetaZInvUnit R : Laurentβ R) = 1 + betaVar * zPow (-1) := rfl

@[simp]
theorem constantCoeff_oneAddBetaZInvUnit_inv :
    PowerSeries.constantCoeff ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val = 1 :=
  PowerSeries.constantCoeff_invOfUnit _ 1

/-- The unit `1 + β a` in `R((z))[[β]]ˣ`. -/
def oneAddBetaScalarUnit (a : R) : (Laurentβ R)ˣ :=
  Units.map betaSeriesToLaurentβ.toMonoidHom
    { val := 1 + PowerSeries.X * PowerSeries.C a
      inv := PowerSeries.mk fun n ↦ (-a) ^ n
      val_inv := by
        ext n; cases n with
        | zero => simp
        | succ n =>
          rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
            PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
            pow_succ', ← add_mul, neg_add_cancel, zero_mul]
      inv_val := by
        rw [mul_comm]; ext n; cases n with
        | zero => simp
        | succ n =>
          rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
            PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
            pow_succ', ← add_mul, neg_add_cancel, zero_mul] }

@[simp]
theorem val_oneAddBetaScalarUnit (a : R) :
    (oneAddBetaScalarUnit a : Laurentβ R) =
      1 + betaVar * betaSeriesToLaurentβ (PowerSeries.C a) := by
  simp [oneAddBetaScalarUnit, betaSeriesToLaurentβ, betaVar]

@[simp]
theorem inv_oneAddBetaScalarUnit (a : R) :
    ((oneAddBetaScalarUnit a)⁻¹ : (Laurentβ R)ˣ).val =
      betaSeriesToLaurentβ (PowerSeries.mk fun n ↦ (-a) ^ n) := rfl

/-- The unit `1 - a z` in `R((z))[[β]]ˣ`, lifted from `1 - a X` in `R[[X]]`. -/
def oneSubScalarZUnit (a : R) : (Laurentβ R)ˣ :=
  Units.map (PowerSeries.C.comp (HahnSeries.ofPowerSeries ℤ R)).toMonoidHom
    { val := 1 - PowerSeries.C a * PowerSeries.X
      inv := PowerSeries.mk fun n ↦ a ^ n
      val_inv := by
        ext n; cases n with
        | zero => simp
        | succ n =>
          rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
            PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
            pow_succ', sub_self]
      inv_val := by
        rw [mul_comm]; ext n; cases n with
        | zero => simp
        | succ n =>
          rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
            PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
            pow_succ', sub_self] }

@[simp]
theorem val_oneSubScalarZUnit (a : R) :
    (oneSubScalarZUnit a : Laurentβ R) = 1 - betaSeriesToLaurentβ (PowerSeries.C a) * zPow 1 := by
  have hof :
      HahnSeries.ofPowerSeries ℤ R (1 - PowerSeries.C a * PowerSeries.X) =
        1 - HahnSeries.C a * HahnSeries.single 1 1 := by
    ext n
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_mul_single, mul_one,
      HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hn1 : n = 1
    · subst hn1
      change (HahnSeries.ofPowerSeries ℤ R (1 - PowerSeries.C a * PowerSeries.X)).coeff
        ((1 : ℕ) : ℤ) = _
      rw [HahnSeries.ofPowerSeries_apply_coeff, map_sub, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]; simp
    · by_cases hn0 : 0 ≤ n
      · lift n to ℕ using hn0; have hn1' : n ≠ 1 := by omega
        rw [HahnSeries.ofPowerSeries_apply_coeff, map_sub, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn1'), mul_zero, sub_zero]
        split_ifs <;> first | omega | rw [sub_zero]
      · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        · split_ifs <;> first | omega | rw [sub_zero]
        · rintro ⟨k, hk⟩; exact hn0 (by rw [← hk]; exact Int.natCast_nonneg k)
  rw [betaSeriesToLaurentβ_C, zPow]
  change PowerSeries.C (HahnSeries.ofPowerSeries ℤ R (1 - PowerSeries.C a * PowerSeries.X)) =
    1 - PowerSeries.C (HahnSeries.C a) * PowerSeries.C (HahnSeries.single 1 1)
  rw [hof, map_sub, map_one, map_mul]

@[simp]
theorem inv_oneSubScalarZUnit (a : R) :
    ((oneSubScalarZUnit a)⁻¹ : (Laurentβ R)ˣ).val =
      PowerSeries.C (HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n ↦ a ^ n)) := rfl

/-- The Grothendieck generating factor `(1 + β a) / (1 - a z)` in `R((z))[[β]]ˣ`. -/
def grothFactorUnit (a : R) : (Laurentβ R)ˣ :=
  oneAddBetaScalarUnit a * (oneSubScalarZUnit a)⁻¹

theorem grothFactorUnit_def (a : R) :
    grothFactorUnit a = oneAddBetaScalarUnit a * (oneSubScalarZUnit a)⁻¹ :=
  rfl

/-- Underlying series `(1 + β a) / (1 - a z)` of `grothFactorUnit a`. -/
theorem val_grothFactorUnit (a : R) :
    (grothFactorUnit a : Laurentβ R) =
      (oneAddBetaScalarUnit a : Laurentβ R) * ((oneSubScalarZUnit a)⁻¹ : (Laurentβ R)ˣ).val :=
  rfl

/-- Multiplicative inverse `(1 - a z) / (1 + β a)` of `grothFactorUnit a`. -/
theorem inv_grothFactorUnit (a : R) :
    ((grothFactorUnit a)⁻¹ : (Laurentβ R)ˣ) =
      oneSubScalarZUnit a * (oneAddBetaScalarUnit a)⁻¹ := by
  rw [grothFactorUnit, mul_inv_rev, inv_inv, mul_comm]

/-- Extraction of the `[z^n]` coefficient of a series in `R((z))[[β]]`, valued in `R[[β]]`. -/
def extractZCoeff (n : ℤ) : Laurentβ R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun d ↦ (PowerSeries.coeff d f).coeff n
  map_add' f g := by ext d; simp [HahnSeries.coeff_add]
  map_smul' r f := by
    ext d
    simp [PowerSeries.coeff_smul, HahnSeries.coeff_smul]

@[simp]
theorem coeff_extractZCoeff (n : ℤ) (f : Laurentβ R) (d : ℕ) :
    PowerSeries.coeff d (extractZCoeff n f) = (PowerSeries.coeff d f).coeff n := by
  simp [extractZCoeff]

@[simp]
theorem extractZCoeff_betaSeriesToLaurentβ (n : ℤ) (c : PowerSeries R) :
    extractZCoeff n (betaSeriesToLaurentβ c) = if n = 0 then c else 0 := by
  ext d
  simp only [coeff_extractZCoeff, coeff_betaSeriesToLaurentβ, HahnSeries.C_apply,
    HahnSeries.coeff_single]
  split_ifs with h <;> simp

@[simp]
theorem extractZCoeff_betaSeriesToLaurentβ_mul (n : ℤ) (c : PowerSeries R) (f : Laurentβ R) :
    extractZCoeff n (betaSeriesToLaurentβ c * f) = c * extractZCoeff n f := by
  ext d
  rw [coeff_extractZCoeff, PowerSeries.coeff_mul, HahnSeries.coeff_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_betaSeriesToLaurentβ, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_extractZCoeff]

@[simp]
theorem extractZCoeff_mul_betaSeriesToLaurentβ (n : ℤ) (f : Laurentβ R) (c : PowerSeries R) :
    extractZCoeff n (f * betaSeriesToLaurentβ c) = extractZCoeff n f * c := by
  rw [mul_comm f _, extractZCoeff_betaSeriesToLaurentβ_mul, mul_comm]

@[simp]
theorem extractZCoeff_zPow_mul (m n : ℤ) (f : Laurentβ R) :
    extractZCoeff n (zPow m * f) = extractZCoeff (n - m) f := by
  ext d
  simp only [coeff_extractZCoeff, zPow, PowerSeries.coeff_C_mul, HahnSeries.coeff_single_mul,
    one_mul]

@[simp]
theorem extractZCoeff_mul_zPow (m n : ℤ) (f : Laurentβ R) :
    extractZCoeff n (f * zPow m) = extractZCoeff (n - m) f := by
  rw [mul_comm, extractZCoeff_zPow_mul]

@[simp]
theorem extractZCoeff_zPow_self (n : ℤ) :
    extractZCoeff n (zPow (R := R) n) = 1 := by
  ext d
  simp only [coeff_extractZCoeff, coeff_zPow, PowerSeries.coeff_one]
  split_ifs with hd <;> simp

@[simp]
theorem extractZCoeff_zPow (m n : ℤ) :
    extractZCoeff n (zPow (R := R) m) = if n = m then 1 else 0 := by
  ext d
  simp only [coeff_extractZCoeff, coeff_zPow]
  split_ifs <;> simp_all

/-- Extensionality for `Laurentβ R` via all `[z^n]` coefficient extractions. -/
theorem laurentβ_ext_extractZCoeff {f g : Laurentβ R}
    (h : ∀ n : ℤ, extractZCoeff n f = extractZCoeff n g) : f = g := by
  ext d n
  simpa using congr_arg (PowerSeries.coeff d) (h n)

end LaurentBeta

/-! ### Generating series and `G_n^{[p/q]}(x)`, `G_n^{[[p/q]]}(x)` -/

section GeneratingSeries

variable {R : Type*} [CommRing R]

/-- Generating series `\sum_{n\in\ZZ} G_n^{[p/q]}(x) z^n` in `R((z))[[β]]`. -/
def genSeriesBracket (x : ℤ → R) (p q : ℤ) : Laurentβ R :=
  ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
    if q ≤ p then ∏ k ∈ Finset.Icc q p, (grothFactorUnit (x k) : Laurentβ R) else 1

/-- Extended generating series `\sum_{n\in\ZZ} G_n^{[[p/q]]}(x) z^n` in `R((z))[[β]]`. -/
def genSeriesDoubleBracket (x : ℤ → R) (p q : ℤ) : Laurentβ R :=
  ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
    ((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p : (Laurentβ R)ˣ) : Laurentβ R)

/-- Multiplicative inverse `(\sum_{n\in\ZZ} G_n^{[[p/q]]}(x) z^n)^{-1}` in `R((z))[[β]]`. -/
def invGenSeriesDoubleBracket (x : ℤ → R) (p q : ℤ) : Laurentβ R :=
  (oneAddBetaZInvUnit R : Laurentβ R) *
    (((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p)⁻¹ : (Laurentβ R)ˣ) : Laurentβ R)

/-- Coefficient `G_n^{[p/q]}(x) ∈ R[[β]]` of `z^n` in `genSeriesBracket x p q`. -/
def GBracket (x : ℤ → R) (p q n : ℤ) : PowerSeries R :=
  extractZCoeff n (genSeriesBracket x p q)

/-- Coefficient `G_n^{[[p/q]]}(x) ∈ R[[β]]` of `z^n` in `genSeriesDoubleBracket x p q`. -/
def GDoubleBracket (x : ℤ → R) (p q n : ℤ) : PowerSeries R :=
  extractZCoeff n (genSeriesDoubleBracket x p q)

theorem genSeriesBracket_def (x : ℤ → R) (p q : ℤ) :
    genSeriesBracket x p q =
      ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
        if q ≤ p then ∏ k ∈ Finset.Icc q p, (grothFactorUnit (x k) : Laurentβ R) else 1 :=
  rfl

theorem genSeriesDoubleBracket_def (x : ℤ → R) (p q : ℤ) :
    genSeriesDoubleBracket x p q =
      ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
        ((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p : (Laurentβ R)ˣ) : Laurentβ R) :=
  rfl

theorem invGenSeriesDoubleBracket_def (x : ℤ → R) (p q : ℤ) :
    invGenSeriesDoubleBracket x p q =
      (oneAddBetaZInvUnit R : Laurentβ R) *
        (((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p)⁻¹ : (Laurentβ R)ˣ) :
          Laurentβ R) :=
  rfl

theorem GBracket_def (x : ℤ → R) (p q n : ℤ) :
    GBracket x p q n = extractZCoeff n (genSeriesBracket x p q) :=
  rfl

theorem GDoubleBracket_def (x : ℤ → R) (p q n : ℤ) :
    GDoubleBracket x p q n = extractZCoeff n (genSeriesDoubleBracket x p q) :=
  rfl

/-- `[β^d]` coefficient of `GBracket x p q n` matches `[β^d z^n]` of `genSeriesBracket x p q`. -/
theorem GBracket_eq_coeff (x : ℤ → R) (p q n : ℤ) (d : ℕ) :
    PowerSeries.coeff d (GBracket x p q n) =
      (PowerSeries.coeff d (genSeriesBracket x p q)).coeff n :=
  coeff_extractZCoeff n _ d

/-- `[β^d]` coefficient of `GDoubleBracket x p q n` matches `[β^d z^n]` of
`genSeriesDoubleBracket x p q`. -/
theorem GDoubleBracket_eq_coeff (x : ℤ → R) (p q n : ℤ) (d : ℕ) :
    PowerSeries.coeff d (GDoubleBracket x p q n) =
      (PowerSeries.coeff d (genSeriesDoubleBracket x p q)).coeff n :=
  coeff_extractZCoeff n _ d

/-- `invGenSeriesDoubleBracket x p q` is the right inverse of `genSeriesDoubleBracket x p q`. -/
theorem genSeriesDoubleBracket_mul_invGenSeriesDoubleBracket (x : ℤ → R) (p q : ℤ) :
    genSeriesDoubleBracket x p q * invGenSeriesDoubleBracket x p q = 1 := by
  rw [genSeriesDoubleBracket_def, invGenSeriesDoubleBracket_def]
  calc
    ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
        ((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p : (Laurentβ R)ˣ) : Laurentβ R) *
        ((oneAddBetaZInvUnit R : Laurentβ R) *
          (((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p)⁻¹ : (Laurentβ R)ˣ) :
            Laurentβ R))
      = (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val * (oneAddBetaZInvUnit R : Laurentβ R)) *
          (((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p : (Laurentβ R)ˣ) : Laurentβ R) *
            (((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p)⁻¹ : (Laurentβ R)ˣ) :
              Laurentβ R)) := by ring
    _ = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- `invGenSeriesDoubleBracket x p q` is the left inverse of `genSeriesDoubleBracket x p q`. -/
theorem invGenSeriesDoubleBracket_mul_genSeriesDoubleBracket (x : ℤ → R) (p q : ℤ) :
    invGenSeriesDoubleBracket x p q * genSeriesDoubleBracket x p q = 1 := by
  rw [mul_comm, genSeriesDoubleBracket_mul_invGenSeriesDoubleBracket]

/-- Branch `q ≤ p` of `genSeriesDoubleBracket`. -/
theorem genSeriesDoubleBracket_of_le (x : ℤ → R) {p q : ℤ} (h : q ≤ p) :
    genSeriesDoubleBracket x p q =
      ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
        ∏ k ∈ Finset.Icc q p, (grothFactorUnit (x k) : Laurentβ R) := by
  rw [genSeriesDoubleBracket, intervalProdUnit_of_le _ h]
  exact congrArg (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val * ·)
    (map_prod (Units.coeHom (Laurentβ R)) _ _)

/-- Branch `p = q - 1` of `genSeriesDoubleBracket`. -/
theorem genSeriesDoubleBracket_pred (x : ℤ → R) (q : ℤ) :
    genSeriesDoubleBracket x (q - 1) q = ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val := by
  simp [genSeriesDoubleBracket]

/-- Branch `p < q - 1` of `genSeriesDoubleBracket`. -/
theorem genSeriesDoubleBracket_of_lt_pred (x : ℤ → R) {p q : ℤ} (h : p < q - 1) :
    genSeriesDoubleBracket x p q =
      ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
        ∏ k ∈ Finset.Icc (p + 1) (q - 1), ((grothFactorUnit (x k))⁻¹ : (Laurentβ R)ˣ).val := by
  rw [genSeriesDoubleBracket, intervalProdUnit_of_lt_pred _ h, ← Finset.prod_inv_distrib]
  exact congrArg (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val * ·)
    (map_prod (Units.coeHom (Laurentβ R)) _ _)

/-- Branch `p < q` of `genSeriesBracket`. -/
theorem genSeriesBracket_of_lt (x : ℤ → R) {p q : ℤ} (h : p < q) :
    genSeriesBracket x p q = ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val := by
  rw [genSeriesBracket, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h)), mul_one]

/-- Coincidence of `genSeriesBracket` and `genSeriesDoubleBracket` when `q ≤ p`. -/
theorem genSeriesBracket_eq_double_of_le (x : ℤ → R) {p q : ℤ} (h : q ≤ p) :
    genSeriesBracket x p q = genSeriesDoubleBracket x p q := by
  rw [genSeriesBracket, ite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot),
    genSeriesDoubleBracket_of_le x h]

/-- Coincidence of `genSeriesBracket` and `genSeriesDoubleBracket` when `p = q - 1`. -/
theorem genSeriesBracket_eq_double_of_pred (x : ℤ → R) {p q : ℤ} (h : p = q - 1) :
    genSeriesBracket x p q = genSeriesDoubleBracket x p q := by
  subst h
  rw [genSeriesBracket_of_lt x (by lia), genSeriesDoubleBracket_pred]

/-- Coincidence `G_n^{[p/q]}(x) = G_n^{[[p/q]]}(x)` when `q ≤ p`. -/
theorem GBracket_eq_double_of_le (x : ℤ → R) {p q : ℤ} (h : q ≤ p) (n : ℤ) :
    GBracket x p q n = GDoubleBracket x p q n := by
  rw [GBracket, GDoubleBracket, genSeriesBracket_eq_double_of_le x h]

/-- Coincidence `G_n^{[p/q]}(x) = G_n^{[[p/q]]}(x)` when `p = q - 1`. -/
theorem GBracket_eq_double_of_pred (x : ℤ → R) {p q : ℤ} (h : p = q - 1) (n : ℤ) :
    GBracket x p q n = GDoubleBracket x p q n := by
  rw [GBracket, GDoubleBracket, genSeriesBracket_eq_double_of_pred x h]

end GeneratingSeries

/-! ### Binomial `β`-expansions and Matsumura determinants -/

section MatsumuraDet

variable {R : Type*} [CommRing R]

/-- The binomial series `(1 + β z^{-1})^m = \sum_{s \ge 0} \binom{m}{s} β^s z^{-s}` in
`R((z))[[β]]`. -/
def binomialSeriesZInv (m : ℤ) : Laurentβ R :=
  PowerSeries.mk fun s ↦ (Ring.choose m s : ℤ) • HahnSeries.single (-(s : ℤ)) (1 : R)

@[simp]
theorem coeff_binomialSeriesZInv (m : ℤ) (s : ℕ) :
    PowerSeries.coeff s (binomialSeriesZInv (R := R) m) =
      (Ring.choose m s : ℤ) • HahnSeries.single (-(s : ℤ)) (1 : R) :=
  PowerSeries.coeff_mk s _

/-- Multiplicative addition law `(1 + β z⁻¹)^{m + n} = (1 + β z⁻¹)^m (1 + β z⁻¹)^n`. -/
theorem binomialSeriesZInv_add (m n : ℤ) :
    binomialSeriesZInv (R := R) (m + n) = binomialSeriesZInv m * binomialSeriesZInv n := by
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_binomialSeriesZInv, PowerSeries.coeff_mul, Ring.add_choose_eq d (Commute.all m n),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [coeff_binomialSeriesZInv, coeff_binomialSeriesZInv, smul_mul_assoc, mul_smul_comm,
    ← mul_smul, HahnSeries.single_mul_single, mul_one]
  have hdeg : -(ab.1 : ℤ) + -(ab.2 : ℤ) = -(d : ℤ) := by
    have hsum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    lia
  rw [hdeg]

@[simp]
theorem binomialSeriesZInv_zero : binomialSeriesZInv (R := R) 0 = 1 := by
  ext d
  rw [coeff_binomialSeriesZInv, Ring.choose_zero_ite]
  cases d <;> simp

@[simp]
theorem binomialSeriesZInv_one :
    binomialSeriesZInv (R := R) 1 = (oneAddBetaZInvUnit R : Laurentβ R) := by
  ext d
  rw [coeff_binomialSeriesZInv, val_oneAddBetaZInvUnit, map_add, PowerSeries.coeff_one]
  have hc : Ring.choose (1 : ℤ) d = (Nat.choose 1 d : ℤ) := by
    simpa using Ring.choose_natCast (R := ℤ) 1 d
  rw [hc]
  cases d with
  | zero => simp
  | succ d =>
    cases d with
    | zero => simp [betaVar, zPow]
    | succ d =>
      rw [ite_eq_right_iff.mpr (by lia), zero_add, betaVar, zPow, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C, ite_eq_right_iff.mpr (by lia)]
      have hch : Nat.choose 1 (d + 2) = 0 := Nat.choose_eq_zero_of_lt (by lia)
      simp [hch]

@[simp]
theorem binomialSeriesZInv_neg_one :
    binomialSeriesZInv (R := R) (-1) = ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val := by
  have h := binomialSeriesZInv_add (R := R) 1 (-1)
  rw [add_neg_cancel, binomialSeriesZInv_zero, binomialSeriesZInv_one] at h
  have hmul := congrArg (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val * ·) h
  rw [mul_one, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hmul
  exact hmul.symm

@[simp]
theorem coeff_oneAddBetaZInvUnit_inv (d : ℕ) :
    PowerSeries.coeff d ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val =
      (Ring.choose (-1 : ℤ) d : ℤ) • HahnSeries.single (-(d : ℤ)) (1 : R) := by
  rw [← binomialSeriesZInv_neg_one, coeff_binomialSeriesZInv]

/-- Natural-number power formula `binomialSeriesZInv (k : ℤ) = (1 + β z⁻¹)^k`. -/
theorem binomialSeriesZInv_nat (k : ℕ) :
    binomialSeriesZInv (R := R) (k : ℤ) = (oneAddBetaZInvUnit R : Laurentβ R) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, binomialSeriesZInv_add, ih, binomialSeriesZInv_one, pow_succ]

/-- Integer power formula `binomialSeriesZInv m = (1 + β z⁻¹)^m` in `R((z))[[β]]`. -/
theorem binomialSeriesZInv_int (m : ℤ) :
    binomialSeriesZInv (R := R) m = ((oneAddBetaZInvUnit R ^ m : (Laurentβ R)ˣ) : Laurentβ R) := by
  cases m with
  | ofNat k => simp [binomialSeriesZInv_nat]
  | negSucc k =>
    have h := binomialSeriesZInv_add (R := R) (Int.negSucc k) ((k + 1 : ℕ) : ℤ)
    have hzero : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by lia
    rw [hzero, binomialSeriesZInv_zero, binomialSeriesZInv_nat,
      ← Units.val_pow_eq_pow_val] at h
    have hmul := congrArg (· * (((oneAddBetaZInvUnit R) ^ (k + 1) : (Laurentβ R)ˣ)⁻¹).val) h
    simp only [one_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
    rw [← hmul, Int.negSucc_eq, zpow_neg,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

private def HasNonnegZSupport (f : Laurentβ R) : Prop :=
  ∀ (d : ℕ) (n : ℤ), n < 0 → (PowerSeries.coeff d f).coeff n = 0

private lemma hasNonnegZSupport_one : HasNonnegZSupport (1 : Laurentβ R) := by
  intro d n hn
  rw [PowerSeries.coeff_one]
  split_ifs with hd
  · rw [HahnSeries.coeff_one]
    split_ifs with hn0 <;> [omega; rfl]
  · simp

private lemma hasNonnegZSupport_mul {f g : Laurentβ R}
    (hf : HasNonnegZSupport f) (hg : HasNonnegZSupport g) :
    HasNonnegZSupport (f * g) := by
  intro d n hn
  rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ab _ ↦ ?_
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rcases Finset.mem_antidiagonal.mp hij with ⟨_, _, hsum⟩
  by_cases hi : ij.1 < 0
  · rw [hf ab.1 ij.1 hi, zero_mul]
  · rw [hg ab.2 ij.2 (by lia), mul_zero]

private lemma hasNonnegZSupport_prod {ι : Type*} (s : Finset ι) (F : ι → Laurentβ R)
    (hF : ∀ i ∈ s, HasNonnegZSupport (F i)) :
    HasNonnegZSupport (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasNonnegZSupport_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasNonnegZSupport_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma hasNonnegZSupport_betaSeriesToLaurentβ (c : PowerSeries R) :
    HasNonnegZSupport (betaSeriesToLaurentβ c) := by
  intro d n hn
  rw [coeff_betaSeriesToLaurentβ, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with hn0 <;> [omega; rfl]

private lemma hasNonnegZSupport_oneSubScalarZUnit (a : R) :
    HasNonnegZSupport (oneSubScalarZUnit a : Laurentβ R) := by
  intro d n hn
  rw [val_oneSubScalarZUnit, map_sub, HahnSeries.coeff_sub,
    hasNonnegZSupport_one d n hn, zero_sub, neg_eq_zero]
  have hz : zPow (R := R) 1 = PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : R)) := rfl
  rw [hz, PowerSeries.coeff_mul_C, HahnSeries.coeff_mul_single, mul_one,
    coeff_betaSeriesToLaurentβ, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with hn1 <;> [omega; rfl]

private lemma hasNonnegZSupport_inv_oneSubScalarZUnit (a : R) :
    HasNonnegZSupport ((oneSubScalarZUnit a)⁻¹ : (Laurentβ R)ˣ).val := by
  intro d n hn
  rw [inv_oneSubScalarZUnit, PowerSeries.coeff_C]
  split_ifs with hd
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩
    exact (not_le_of_gt hn) (by rw [← hk]; exact Int.natCast_nonneg k)
  · simp

private lemma hasNonnegZSupport_grothFactorUnit (a : R) :
    HasNonnegZSupport (grothFactorUnit a : Laurentβ R) :=
  hasNonnegZSupport_mul (hasNonnegZSupport_betaSeriesToLaurentβ _)
    (hasNonnegZSupport_inv_oneSubScalarZUnit a)

private lemma hasNonnegZSupport_inv_grothFactorUnit (a : R) :
    HasNonnegZSupport ((grothFactorUnit a)⁻¹ : (Laurentβ R)ˣ).val := by
  rw [inv_grothFactorUnit, Units.val_mul]
  exact hasNonnegZSupport_mul (hasNonnegZSupport_oneSubScalarZUnit a)
    (hasNonnegZSupport_betaSeriesToLaurentβ _)

private lemma hasNonnegZSupport_intervalProd_grothFactorUnit (x : ℤ → R) (q p : ℤ) :
    HasNonnegZSupport
      ((intervalProdUnit (fun k ↦ grothFactorUnit (x k)) q p : (Laurentβ R)ˣ) : Laurentβ R) := by
  rcases lt_trichotomy p (q - 1) with hlt | heq | hgt
  · rw [intervalProdUnit_of_lt_pred _ hlt, ← Finset.prod_inv_distrib]
    have hprod :
        ((∏ k ∈ Finset.Icc (p + 1) (q - 1), (grothFactorUnit (x k))⁻¹ : (Laurentβ R)ˣ) :
          Laurentβ R) =
          ∏ k ∈ Finset.Icc (p + 1) (q - 1), ((grothFactorUnit (x k))⁻¹ : (Laurentβ R)ˣ).val :=
      map_prod (Units.coeHom (Laurentβ R)) _ _
    rw [hprod]
    exact hasNonnegZSupport_prod _ _ fun k _ ↦ hasNonnegZSupport_inv_grothFactorUnit (x k)
  · rw [intervalProdUnit_of_eq_pred _ heq, Units.val_one]
    exact hasNonnegZSupport_one
  · rw [intervalProdUnit_of_le _ (by lia)]
    have hprod :
        ((∏ k ∈ Finset.Icc q p, grothFactorUnit (x k) : (Laurentβ R)ˣ) : Laurentβ R) =
          ∏ k ∈ Finset.Icc q p, (grothFactorUnit (x k) : Laurentβ R) :=
      map_prod (Units.coeHom (Laurentβ R)) _ _
    rw [hprod]
    exact hasNonnegZSupport_prod _ _ fun k _ ↦ hasNonnegZSupport_grothFactorUnit (x k)

/-- Vanishing of `[β^d z^n] \sum_m G_m^{[[p/q]]}(x) z^m` for `n < -d`. -/
theorem coeff_genSeriesDoubleBracket_eq_zero_of_lt (x : ℤ → R) (p q : ℤ) (d : ℕ) {n : ℤ}
    (hn : n < -(d : ℤ)) :
    (PowerSeries.coeff d (genSeriesDoubleBracket x p q)).coeff n = 0 := by
  rw [genSeriesDoubleBracket_def, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [coeff_oneAddBetaZInvUnit_inv, smul_mul_assoc, HahnSeries.coeff_smul,
    HahnSeries.coeff_single_mul, one_mul,
    hasNonnegZSupport_intervalProd_grothFactorUnit x q p ab.2 (n - -(ab.1 : ℤ)) (by lia),
    smul_zero]

/-- Vanishing of `[β^d] G_n^{[[p/q]]}(x)` for `n < -d`. -/
theorem coeff_GDoubleBracket_eq_zero_of_lt (x : ℤ → R) (p q : ℤ) (d : ℕ) {n : ℤ}
    (hn : n < -(d : ℤ)) :
    PowerSeries.coeff d (GDoubleBracket x p q n) = 0 := by
  rw [GDoubleBracket_eq_coeff]
  exact coeff_genSeriesDoubleBracket_eq_zero_of_lt x p q d hn

/-- Vanishing of `[β^d z^n] (\sum_m G_m^{[[p/q]]}(x) z^m)^{-1}` for `n < -1`. -/
theorem coeff_invGenSeriesDoubleBracket_eq_zero_of_lt (x : ℤ → R) (p q : ℤ) (d : ℕ) {n : ℤ}
    (hn : n < -1) :
    (PowerSeries.coeff d (invGenSeriesDoubleBracket x p q)).coeff n = 0 := by
  rw [invGenSeriesDoubleBracket_def, inv_intervalProdUnit, val_oneAddBetaZInvUnit, add_mul,
    one_mul, map_add, HahnSeries.coeff_add,
    hasNonnegZSupport_intervalProd_grothFactorUnit x (p + 1) (q - 1) d n (by lia), zero_add]
  cases d with
  | zero => rw [mul_assoc, betaVar, PowerSeries.coeff_zero_X_mul, HahnSeries.coeff_zero]
  | succ d =>
    rw [mul_assoc, betaVar, PowerSeries.coeff_succ_X_mul, zPow, PowerSeries.coeff_C_mul,
      HahnSeries.coeff_single_mul, one_mul,
      hasNonnegZSupport_intervalProd_grothFactorUnit x (p + 1) (q - 1) d (n - -1) (by lia)]

/-- Binomial `β`-sum `\sum_{s \ge 0} \binom{m}{s} β^s F(a + s)` in `R[[β]]`. -/
def betaBinomSum (m a : ℤ) (F : ℤ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun d ↦
    ∑ s ∈ Finset.range (d + 1), (Ring.choose m s : ℤ) • PowerSeries.coeff (d - s) (F (a + s))

@[simp]
theorem coeff_betaBinomSum (m a : ℤ) (F : ℤ → PowerSeries R) (d : ℕ) :
    PowerSeries.coeff d (betaBinomSum m a F) =
      ∑ s ∈ Finset.range (d + 1), (Ring.choose m s : ℤ) • PowerSeries.coeff (d - s) (F (a + s)) :=
  PowerSeries.coeff_mk d _

/-- Congruence for `betaBinomSum` under pointwise agreement on `a + s` (`s : ℕ`). -/
theorem betaBinomSum_congr {m a : ℤ} {F G : ℤ → PowerSeries R}
    (h : ∀ s : ℕ, F (a + s) = G (a + s)) :
    betaBinomSum m a F = betaBinomSum m a G := by
  ext d
  simp only [coeff_betaBinomSum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [h s]

@[simp]
theorem betaBinomSum_zero (a : ℤ) (F : ℤ → PowerSeries R) :
    betaBinomSum 0 a F = F a := by
  ext d
  rw [coeff_betaBinomSum, Finset.sum_eq_single 0]
  · simp
  · intro s _ hs
    rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hs), zero_zsmul]
  · simp

/-- Coefficient extraction identity for multiplication by `(1 + β z^{-1})^m`. -/
theorem extractZCoeff_mul_binomialSeriesZInv (S : Laurentβ R) (m a : ℤ) :
    extractZCoeff a (S * binomialSeriesZInv m) = betaBinomSum m a (fun n ↦ extractZCoeff n S) := by
  ext d
  rw [mul_comm S (binomialSeriesZInv m), coeff_extractZCoeff, PowerSeries.coeff_mul,
    HahnSeries.coeff_sum, coeff_betaBinomSum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coeff_binomialSeriesZInv, smul_mul_assoc, HahnSeries.coeff_smul,
    HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, coeff_extractZCoeff]

/-- Matsumura's determinantal formula for the flagged skew Grothendieck polynomial
`G_{\lambda/\mu, f/g}(x) ∈ R[[β]]`. -/
def flaggedSkewGrothendieck (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) : PowerSeries R :=
  Matrix.det (Matrix.of fun i j : Fin r ↦
    betaBinomSum ((i : ℤ) - (j : ℤ))
      ((lam i : ℤ) - (mu j : ℤ) - (i : ℤ) + (j : ℤ)) (GBracket x (f i) (g j)))

/-- Extended Matsumura determinantal formula `G_{\lambda/\mu, [[f/g]]}(x) ∈ R[[β]]`. -/
def flaggedSkewGrothendieckDouble (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) : PowerSeries R :=
  Matrix.det (Matrix.of fun i j : Fin r ↦
    betaBinomSum ((i : ℤ) - (j : ℤ))
      ((lam i : ℤ) - (mu j : ℤ) - (i : ℤ) + (j : ℤ)) (GDoubleBracket x (f i) (g j)))

/-- `YoungDiagram` specialization of `flaggedSkewGrothendieck`. -/
def flaggedSkewGrothendieckYD (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f g : Fin r → ℤ) : PowerSeries R :=
  flaggedSkewGrothendieck x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g

/-- `YoungDiagram` specialization of `flaggedSkewGrothendieckDouble`. -/
def flaggedSkewGrothendieckDoubleYD (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f g : Fin r → ℤ) : PowerSeries R :=
  flaggedSkewGrothendieckDouble x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g

theorem flaggedSkewGrothendieck_def (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) :
    flaggedSkewGrothendieck x r lam mu f g =
      Matrix.det (Matrix.of fun i j : Fin r ↦
        betaBinomSum ((i : ℤ) - (j : ℤ))
          ((lam i : ℤ) - (mu j : ℤ) - (i : ℤ) + (j : ℤ)) (GBracket x (f i) (g j))) :=
  rfl

theorem flaggedSkewGrothendieckDouble_def (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f g : Fin r → ℤ) :
    flaggedSkewGrothendieckDouble x r lam mu f g =
      Matrix.det (Matrix.of fun i j : Fin r ↦
        betaBinomSum ((i : ℤ) - (j : ℤ))
          ((lam i : ℤ) - (mu j : ℤ) - (i : ℤ) + (j : ℤ)) (GDoubleBracket x (f i) (g j))) :=
  rfl

theorem flaggedSkewGrothendieckYD_def (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f g : Fin r → ℤ) :
    flaggedSkewGrothendieckYD x r lam mu f g =
      flaggedSkewGrothendieck x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g :=
  rfl

theorem flaggedSkewGrothendieckDoubleYD_def (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f g : Fin r → ℤ) :
    flaggedSkewGrothendieckDoubleYD x r lam mu f g =
      flaggedSkewGrothendieckDouble x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g :=
  rfl

end MatsumuraDet

/-! ### Coincidence theorem and separation witness -/

section Coincidence

variable {R : Type*} [CommRing R]

/-- Outside the window `0 < n < q - p`, the coefficients `G_n^{[[p/q]]}(x)` and
`G_n^{[p/q]}(x)` agree when `p < q - 1`. -/
theorem GDoubleBracket_eq_GBracket_of_lt_pred (x : ℤ → R) {p q n : ℤ}
    (hpq : p < q - 1) (hn : n ≤ 0 ∨ q - p ≤ n) :
    GDoubleBracket x p q n = GBracket x p q n := by
  let I : Finset ℤ := Finset.Icc (p + 1) (q - 1)
  let m : ℕ := I.card
  have hm_cast : (m : ℤ) = q - p - 1 := by
    dsimp [m, I]
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ q - 1 + 1 - (p + 1) := by lia
    rw [Int.toNat_of_nonneg hnonneg]
    lia
  have hm_pos : 0 < m := by lia
  let P : Polynomial (PowerSeries R) :=
    ∏ k ∈ I, (1 - Polynomial.C (PowerSeries.C (x k)) * Polynomial.X)
  let K : PowerSeries R := ∏ k ∈ I, (1 + PowerSeries.C (x k) * PowerSeries.X)
  let Q : Polynomial (PowerSeries R) := P - Polynomial.C K
  have hroot : Q.IsRoot (-PowerSeries.X) := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_prod]
    have heval : (∏ k ∈ I, Polynomial.eval (-PowerSeries.X)
        (1 - Polynomial.C (PowerSeries.C (x k)) * Polynomial.X)) = K := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [mul_neg]
    rw [heval, sub_self]
  let D : Polynomial (PowerSeries R) := Polynomial.X + Polynomial.C PowerSeries.X
  let H : Polynomial (PowerSeries R) := Q /ₘ D
  have hD_eq : D = Polynomial.X - Polynomial.C (-PowerSeries.X) := by simp [D, sub_neg_eq_add]
  have hdiv : D * H = Q := by
    dsimp [H]
    rw [hD_eq]
    exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hP_deg : P.natDegree ≤ m := by
    refine (Polynomial.natDegree_prod_le I _).trans ?_
    calc
      ∑ k ∈ I, (1 - Polynomial.C (PowerSeries.C (x k)) * Polynomial.X).natDegree
          ≤ ∑ _k ∈ I, 1 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      _ = m := by simp [m]
  have hQ_deg : Q.natDegree ≤ m := by
    refine (Polynomial.natDegree_sub_le P (Polynomial.C K)).trans ?_
    simp [hP_deg]
  have hH_deg : H.natDegree < m := by
    by_cases hH : H = 0
    · simpa [hH] using hm_pos
    · have _ : Nontrivial (PowerSeries R) :=
        ⟨⟨H.coeff H.natDegree, 0, Polynomial.leadingCoeff_ne_zero.mpr hH⟩⟩
      have hD_monic : D.Monic := Polynomial.monic_X_add_C PowerSeries.X
      have hdeg := Polynomial.natDegree_divByMonic Q hD_monic
      change H.natDegree = Q.natDegree - D.natDegree at hdeg
      rw [Polynomial.natDegree_X_add_C] at hdeg
      lia
  let evalZ : Polynomial (PowerSeries R) →+* Laurentβ R :=
    Polynomial.eval₂RingHom betaSeriesToLaurentβ (zPow 1)
  have heval_eq : evalZ Q = evalZ D * evalZ H := by rw [← hdiv, map_mul]
  have heval_P : evalZ P = ∏ k ∈ I, (oneSubScalarZUnit (x k) : Laurentβ R) := by
    dsimp [P]
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [evalZ]
  have heval_K :
      betaSeriesToLaurentβ K = ∏ k ∈ I, (oneAddBetaScalarUnit (x k) : Laurentβ R) := by
    dsimp [K]
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have heval_D : evalZ D = zPow 1 * (oneAddBetaZInvUnit R : Laurentβ R) := by
    dsimp [D, evalZ]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C,
      betaSeriesToLaurentβ_X, mul_add, mul_one,
      mul_left_comm, zPow_mul_zPow, add_neg_cancel, zPow_zero, mul_one]
  have heval_H :
      evalZ H = ∑ d ∈ Finset.range m, betaSeriesToLaurentβ (H.coeff d) * (zPow 1) ^ d :=
    Polynomial.eval₂_eq_sum_range' betaSeriesToLaurentβ hH_deg (zPow 1)
  let KinvPS : PowerSeries R := ∏ k ∈ I, (PowerSeries.mk fun j ↦ (-x k) ^ j)
  have hKinv_eq :
      betaSeriesToLaurentβ KinvPS =
        ∏ k ∈ I, ((oneAddBetaScalarUnit (x k))⁻¹ : (Laurentβ R)ˣ).val := by
    dsimp [KinvPS]
    rw [map_prod]
  have hK_mul_inv :
      betaSeriesToLaurentβ KinvPS * ∏ k ∈ I, (oneAddBetaScalarUnit (x k) : Laurentβ R) = 1 := by
    rw [hKinv_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hP_mul_inv :
      betaSeriesToLaurentβ KinvPS * ∏ k ∈ I, (oneSubScalarZUnit (x k) : Laurentβ R) =
        ∏ k ∈ I, ((grothFactorUnit (x k))⁻¹ : (Laurentβ R)ˣ).val := by
    rw [hKinv_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [inv_grothFactorUnit, Units.val_mul, mul_comm]
  have hdiff :
      genSeriesDoubleBracket x p q - genSeriesBracket x p q =
        betaSeriesToLaurentβ KinvPS * (zPow 1 * evalZ H) := by
    rw [genSeriesDoubleBracket_of_lt_pred x hpq, genSeriesBracket_of_lt x (by lia)]
    have hL :
        ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
            ∏ k ∈ I, ((grothFactorUnit (x k))⁻¹ : (Laurentβ R)ˣ).val -
          ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val =
          ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
            (betaSeriesToLaurentβ KinvPS * evalZ Q) := by
      rw [show Q = P - Polynomial.C K from rfl, map_sub, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, ← Polynomial.coe_eval₂RingHom, heval_P, mul_sub, hP_mul_inv,
        heval_K, hK_mul_inv, mul_sub, mul_one]
    rw [hL, heval_eq, heval_D]
    have hcancel :
        ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
          (oneAddBetaZInvUnit R : Laurentβ R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      ((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
          (betaSeriesToLaurentβ KinvPS *
            (zPow 1 * (oneAddBetaZInvUnit R : Laurentβ R) * evalZ H))
          = betaSeriesToLaurentβ KinvPS *
              (((oneAddBetaZInvUnit R)⁻¹ : (Laurentβ R)ˣ).val *
                (oneAddBetaZInvUnit R : Laurentβ R)) *
              (zPow 1 * evalZ H) := by ring
      _ = betaSeriesToLaurentβ KinvPS * (zPow 1 * evalZ H) := by rw [hcancel, mul_one]
  suffices hzero : extractZCoeff n (genSeriesDoubleBracket x p q - genSeriesBracket x p q) = 0 by
    rwa [map_sub, sub_eq_zero] at hzero
  rw [hdiff, heval_H, extractZCoeff_betaSeriesToLaurentβ_mul, Finset.mul_sum, map_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd ↦ ?_)
  rw [Finset.mem_range] at hd
  rw [mul_left_comm, extractZCoeff_betaSeriesToLaurentβ_mul, ← zPow_natCast, zPow_mul_zPow,
    extractZCoeff_zPow, ite_eq_right_iff.mpr (by lia), mul_zero]

/-- Section 1 coincidence theorem: `G_{\lambda/\mu, f/g}(x)` and `G_{\lambda/\mu, [[f/g]]}(x)`
coincide whenever `f_i + \lambda_i - i \ge g_j + \mu_j - j` for all `i, j` with `f_i < g_j - 1`. -/
theorem flaggedSkewGrothendieck_eq_double (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f g : Fin r → ℤ)
    (h : ∀ i j : Fin r, f i < g j - 1 →
      f i + (lam i : ℤ) - (i : ℤ) ≥ g j + (mu j : ℤ) - (j : ℤ)) :
    flaggedSkewGrothendieck x r lam mu f g = flaggedSkewGrothendieckDouble x r lam mu f g := by
  rw [flaggedSkewGrothendieck_def, flaggedSkewGrothendieckDouble_def]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply]
  refine betaBinomSum_congr fun s ↦ ?_
  by_cases hfg : f i < g j - 1
  · have hbound := h i j hfg
    have hn : g j - f i ≤ (lam i : ℤ) - (mu j : ℤ) - (i : ℤ) + (j : ℤ) + (s : ℤ) := by lia
    exact (GDoubleBracket_eq_GBracket_of_lt_pred x hfg (Or.inr hn)).symm
  · rcases eq_or_lt_of_le (not_lt.mp hfg) with heq | hlt
    · exact GBracket_eq_double_of_pred x heq.symm _
    · exact GBracket_eq_double_of_le x (by lia) _

/-- When `g_j = 1` for all `j` and `0 ≤ f_i` for all `i`, the two Matsumura determinants
coincide for every skew shape `(lam, mu)`. -/
theorem flaggedSkewGrothendieck_eq_double_of_g_eq_one (x : ℤ → R) (r : ℕ)
    (lam mu : Fin r → ℕ) (f g : Fin r → ℤ)
    (hf : ∀ i : Fin r, 0 ≤ f i) (hg : ∀ j : Fin r, g j = 1) :
    flaggedSkewGrothendieck x r lam mu f g = flaggedSkewGrothendieckDouble x r lam mu f g :=
  flaggedSkewGrothendieck_eq_double x r lam mu f g fun i j hlt ↦ by
    have := hf i; have := hg j; lia

/-- `YoungDiagram` form of `flaggedSkewGrothendieck_eq_double`. -/
theorem flaggedSkewGrothendieckYD_eq_double (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f g : Fin r → ℤ)
    (h : ∀ i j : Fin r, f i < g j - 1 →
      f i + (lam.rowLen i : ℤ) - (i : ℤ) ≥ g j + (mu.rowLen j : ℤ) - (j : ℤ)) :
    flaggedSkewGrothendieckYD x r lam mu f g = flaggedSkewGrothendieckDoubleYD x r lam mu f g :=
  flaggedSkewGrothendieck_eq_double x r (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g h

/-- `YoungDiagram` form of `flaggedSkewGrothendieck_eq_double_of_g_eq_one`. -/
theorem flaggedSkewGrothendieckYD_eq_double_of_g_eq_one (x : ℤ → R) (r : ℕ)
    (lam mu : YoungDiagram) (f g : Fin r → ℤ)
    (hf : ∀ i : Fin r, 0 ≤ f i) (hg : ∀ j : Fin r, g j = 1) :
    flaggedSkewGrothendieckYD x r lam mu f g = flaggedSkewGrothendieckDoubleYD x r lam mu f g :=
  flaggedSkewGrothendieck_eq_double_of_g_eq_one x r
    (fun i ↦ lam.rowLen i) (fun j ↦ mu.rowLen j) f g hf hg

/-- Concrete witness showing `GBracket` and `GDoubleBracket` differ when `p = 0, q = 2, n = 1`
and `x 1 = 1`: `[β^0] G_1^{[[0/2]]}(x) = -1` while `[β^0] G_1^{[0/2]}(x) = 0`. -/
theorem GDoubleBracket_zero_two_one_coeff_zero (x : ℤ → R) (hx1 : x 1 = 1) :
    PowerSeries.coeff 0 (GDoubleBracket x 0 2 1) = -1 ∧
      PowerSeries.coeff 0 (GBracket x 0 2 1) = 0 := by
  constructor
  · have hgen := genSeriesDoubleBracket_of_lt_pred x (p := 0) (q := 2) (by decide)
    rw [show Finset.Icc (0 + 1 : ℤ) (2 - 1) = {1} from by decide, Finset.prod_singleton,
      hx1, inv_grothFactorUnit, Units.val_mul] at hgen
    have hc0 : PowerSeries.coeff 0 (genSeriesDoubleBracket x 0 2) =
        1 - HahnSeries.single (1 : ℤ) (1 : R) := by
      rw [hgen, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
        constantCoeff_oneAddBetaZInvUnit_inv, one_mul, val_oneSubScalarZUnit, map_sub,
        map_one, map_mul, betaSeriesToLaurentβ_C, PowerSeries.constantCoeff_C,
        constantCoeff_zPow, HahnSeries.C_one, one_mul]
      have hinv1 : PowerSeries.constantCoeff
          ((oneAddBetaScalarUnit (1 : R))⁻¹ : (Laurentβ R)ˣ).val = 1 := by
        rw [inv_oneAddBetaScalarUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          coeff_betaSeriesToLaurentβ, PowerSeries.coeff_mk, pow_zero, HahnSeries.C_one]
      rw [hinv1, mul_one]
    rw [GDoubleBracket, coeff_extractZCoeff, hc0, HahnSeries.coeff_sub, HahnSeries.coeff_one,
      HahnSeries.coeff_single_same]
    simp
  · rw [GBracket, genSeriesBracket_of_lt x (by decide), coeff_extractZCoeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_oneAddBetaZInvUnit_inv,
      HahnSeries.coeff_one]
    simp

/-- Concrete separation witness at the Matsumura determinant level (`r = 1`, `λ = (1)`, `μ = (0)`,
`f = (0)`, `g = (2)`, `x_1 = 1`) over any nontrivial commutative ring `R`. -/
theorem flaggedSkewGrothendieck_ne_double_witness [Nontrivial R] (x : ℤ → R) (hx1 : x 1 = 1) :
    flaggedSkewGrothendieck x 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) ≠
      flaggedSkewGrothendieckDouble x 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) := by
  intro heq
  have h1 : flaggedSkewGrothendieck x 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) =
      GBracket x 0 2 1 := by simp [flaggedSkewGrothendieck]
  have h2 : flaggedSkewGrothendieckDouble x 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2) =
      GDoubleBracket x 0 2 1 := by simp [flaggedSkewGrothendieckDouble]
  rw [h1, h2] at heq
  have hcoeff := congrArg (PowerSeries.coeff 0) heq
  obtain ⟨hD, hB⟩ := GDoubleBracket_zero_two_one_coeff_zero x hx1
  rw [hB, hD] at hcoeff
  have h10 : (1 : R) = 0 := by rw [← neg_inj, neg_zero]; exact hcoeff.symm
  exact one_ne_zero h10

end Coincidence

/-! ### Formal series residue lemma in `R((t))((z))[[β]]` -/

section Residue

/-- Iterated formal series ring `R((t))((z))[[β]]`. -/
abbrev DoubleLaurentβ (R : Type*) [CommRing R] :=
  PowerSeries (LaurentSeries (LaurentSeries R))

variable {R : Type*} [CommRing R]

/-- Canonical embedding `R((z))[[β]] →+* R((t))((z))[[β]]` mapping `z` to the middle variable
`z` and `β` to the outer variable `β`. -/
def laurentβToDouble : Laurentβ R →+* DoubleLaurentβ R :=
  PowerSeries.map
    { toFun := fun x ↦ x.map (HahnSeries.C : R →+* LaurentSeries R)
      map_zero' := HahnSeries.map_zero (HahnSeries.C : R →+* LaurentSeries R).toZeroHom
      map_one' := HahnSeries.map_one (HahnSeries.C : R →+* LaurentSeries R).toMonoidWithZeroHom
      map_add' := fun _ _ ↦ HahnSeries.map_add (HahnSeries.C : R →+* LaurentSeries R).toAddMonoidHom
      map_mul' := fun _ _ ↦
        HahnSeries.map_mul (HahnSeries.C : R →+* LaurentSeries R).toNonUnitalRingHom }

/-- Canonical embedding `R((z))[[β]] →+* R((t))((z))[[β]]` mapping `z` to the inner variable
`t` and `β` to the outer variable `β`. -/
def tLaurentβToDouble : Laurentβ R →+* DoubleLaurentβ R :=
  PowerSeries.map HahnSeries.C

@[simp]
theorem coeff_laurentβToDouble (f : Laurentβ R) (d : ℕ) (n : ℤ) :
    (PowerSeries.coeff d (laurentβToDouble f)).coeff n =
      HahnSeries.C ((PowerSeries.coeff d f).coeff n) :=
  rfl

@[simp]
theorem coeff_tLaurentβToDouble (f : Laurentβ R) (d : ℕ) (n : ℤ) :
    (PowerSeries.coeff d (tLaurentβToDouble f)).coeff n =
      if n = 0 then PowerSeries.coeff d f else 0 := by
  simp [tLaurentβToDouble, PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single]

@[simp]
theorem laurentβToDouble_betaVar :
    laurentβToDouble (betaVar (R := R)) = PowerSeries.X :=
  PowerSeries.map_X _

@[simp]
theorem tLaurentβToDouble_betaVar :
    tLaurentβToDouble (betaVar (R := R)) = PowerSeries.X :=
  PowerSeries.map_X _

@[simp]
theorem laurentβToDouble_zPow (n : ℤ) :
    laurentβToDouble (zPow (R := R) n) = PowerSeries.C (HahnSeries.single n 1) := by
  ext d k m
  rw [coeff_laurentβToDouble, coeff_zPow, PowerSeries.coeff_C]
  split_ifs with hd
  · rw [HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      rw [HahnSeries.coeff_single_same, HahnSeries.C_one, HahnSeries.coeff_one]
    · simp [hk]
  · simp [HahnSeries.coeff_zero]

@[simp]
theorem tLaurentβToDouble_zPow (n : ℤ) :
    tLaurentβToDouble (zPow (R := R) n) =
      PowerSeries.C (HahnSeries.single 0 (HahnSeries.single n 1)) := by
  simp [zPow, tLaurentβToDouble]

/-- Embedding `R[[β]] → R((z))[[β]] → R((t))((z))[[β]]` maps `c` to the double constant
embedding. -/
theorem laurentβToDouble_betaSeriesToLaurentβ (c : PowerSeries R) :
    laurentβToDouble (betaSeriesToLaurentβ c) =
      PowerSeries.map (HahnSeries.C.comp HahnSeries.C) c := by
  ext d n; by_cases hn : n = 0 <;> simp [hn]

/-- Embedding `R[[β]] → R((z))[[β]] → R((t))((z))[[β]]` via `t` maps `c` to the double constant
embedding. -/
theorem tLaurentβToDouble_betaSeriesToLaurentβ (c : PowerSeries R) :
    tLaurentβToDouble (betaSeriesToLaurentβ c) =
      PowerSeries.map (HahnSeries.C.comp HahnSeries.C) c := by
  ext d n; by_cases hn : n = 0 <;> simp [hn]

/-- The inner indeterminate `t` in `R((t))((z))[[β]]`. -/
def tVar : DoubleLaurentβ R := tLaurentβToDouble (zPow 1)

theorem tVar_def : (tVar : DoubleLaurentβ R) = tLaurentβToDouble (zPow 1) := rfl

/-- The middle indeterminate `z` in `R((t))((z))[[β]]`. -/
def zVar : DoubleLaurentβ R := laurentβToDouble (zPow 1)

theorem zVar_def : (zVar : DoubleLaurentβ R) = laurentβToDouble (zPow 1) := rfl

/-- Formal expansion of `(t - z)⁻¹ = \sum_{m \ge 0} t^{-m-1} z^m` in `R((t))((z))[[β]]`. -/
def invTSubZ : DoubleLaurentβ R :=
  PowerSeries.C (HahnSeries.ofPowerSeries ℤ (LaurentSeries R)
    (PowerSeries.mk fun m : ℕ ↦ HahnSeries.single (-(m : ℤ) - 1) (1 : R)))

theorem invTSubZ_def :
    (invTSubZ : DoubleLaurentβ R) =
      PowerSeries.C (HahnSeries.ofPowerSeries ℤ (LaurentSeries R)
        (PowerSeries.mk fun m : ℕ ↦ HahnSeries.single (-(m : ℤ) - 1) (1 : R))) :=
  rfl

@[simp]
theorem coeff_invTSubZ_beta (d : ℕ) :
    PowerSeries.coeff d (invTSubZ (R := R)) =
      if d = 0 then
        HahnSeries.ofPowerSeries ℤ (LaurentSeries R)
          (PowerSeries.mk fun m : ℕ ↦ HahnSeries.single (-(m : ℤ) - 1) (1 : R))
      else 0 :=
  PowerSeries.coeff_C _ _

/-- Coefficient `[β^0 z^n]` of `invTSubZ` is `t^{-n-1}` for `n ≥ 0` and `0` otherwise. -/
theorem coeff_zero_invTSubZ_z (n : ℤ) :
    (PowerSeries.coeff 0 (invTSubZ (R := R))).coeff n =
      if 0 ≤ n then HahnSeries.single (-n - 1) (1 : R) else 0 := by
  rw [invTSubZ, PowerSeries.coeff_zero_C]
  split_ifs with hn
  · lift n to ℕ using hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩
    exact hn (by rw [← hk]; exact Int.natCast_nonneg k)

/-- `(t - z) * \sum_{m \ge 0} t^{-m-1} z^m = 1` in `R((t))((z))[[β]]`. -/
theorem tVar_sub_zVar_mul_invTSubZ : (tVar (R := R) - zVar) * invTSubZ = 1 := by
  let invPS : PowerSeries (LaurentSeries R) :=
    PowerSeries.mk fun m : ℕ ↦ HahnSeries.single (-(m : ℤ) - 1) (1 : R)
  have hps :
      (PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : R)) -
          (PowerSeries.X : PowerSeries (LaurentSeries R))) * invPS = 1 := by
    ext m
    cases m with
    | zero => simp [invPS]
    | succ m =>
      rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [invPS, PowerSeries.coeff_mk, HahnSeries.single_mul_single, mul_one,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      have hexp : (1 : ℤ) + (-((m + 1 : ℕ) : ℤ) - 1) = -(m : ℤ) - 1 := by lia
      rw [hexp, sub_self]
  have hmap := congrArg (PowerSeries.C.comp (HahnSeries.ofPowerSeries ℤ (LaurentSeries R))) hps
  simpa [tVar, zVar, invTSubZ, invPS] using hmap

/-- Extraction of the `[t^{-1}]` residue of every `β^d z^n` term in `R((t))((z))[[β]]`, valued
in `R((z))[[β]]`. -/
def extractTNegOne : DoubleLaurentβ R →ₗ[R] Laurentβ R where
  toFun f := PowerSeries.mk fun d ↦
    (PowerSeries.coeff d f).map (⟨fun h ↦ h.coeff (-1), HahnSeries.coeff_zero⟩ :
      ZeroHom (LaurentSeries R) R)
  map_add' f g := by ext d n; simp [HahnSeries.coeff_add]
  map_smul' r f := by
    ext d n
    simp [PowerSeries.coeff_smul, HahnSeries.coeff_smul]

@[simp]
theorem coeff_extractTNegOne (f : DoubleLaurentβ R) (d : ℕ) (n : ℤ) :
    (PowerSeries.coeff d (extractTNegOne f)).coeff n =
      ((PowerSeries.coeff d f).coeff n).coeff (-1) := by
  simp [extractTNegOne]

/-- `[t^{-1}]` extraction commutes with left multiplication by elements of `R((z))[[β]]`. -/
theorem extractTNegOne_laurentβToDouble_mul (A : Laurentβ R) (g : DoubleLaurentβ R) :
    extractTNegOne (laurentβToDouble A * g) = A * extractTNegOne g := by
  ext d n
  simp only [coeff_extractTNegOne, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let u : LaurentSeries R := PowerSeries.coeff p.1 A
  let v : LaurentSeries (LaurentSeries R) := PowerSeries.coeff p.2 g
  have h1 : (PowerSeries.coeff p.1 (laurentβToDouble A) * v).coeff n =
      ∑ ij ∈ Finset.antidiagonal u.isPWO_support v.isPWO_support n,
        HahnSeries.C (u.coeff ij.1) * v.coeff ij.2 := by
    change ((u.map (HahnSeries.C : R →+* LaurentSeries R)) * v).coeff n = _
    refine HahnSeries.coeff_mul_left' u.isPWO_support fun k hk ↦ ?_
    simpa [u] using hk
  rw [h1, HahnSeries.coeff_sum]
  have h2 : (u * (PowerSeries.coeff p.2 (extractTNegOne g))).coeff n =
      ∑ ij ∈ Finset.antidiagonal u.isPWO_support v.isPWO_support n,
        u.coeff ij.1 * (v.coeff ij.2).coeff (-1) := by
    let z0 : ZeroHom (LaurentSeries R) R := ⟨fun h ↦ h.coeff (-1), HahnSeries.coeff_zero⟩
    have hextr : PowerSeries.coeff p.2 (extractTNegOne g) = v.map z0 := by
      simp [extractTNegOne, v, z0]
    rw [hextr]
    refine HahnSeries.coeff_mul_right' v.isPWO_support fun k hk ↦ ?_
    exact HahnSeries.support_map_subset v z0 hk
  rw [h2]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- `[t^{-1}]` extraction commutes with right multiplication by elements of `R((z))[[β]]`. -/
theorem extractTNegOne_mul_laurentβToDouble (g : DoubleLaurentβ R) (A : Laurentβ R) :
    extractTNegOne (g * laurentβToDouble A) = extractTNegOne g * A := by
  rw [mul_comm g _, extractTNegOne_laurentβToDouble_mul, mul_comm A _]

@[simp]
theorem extractTNegOne_laurentβToDouble (A : Laurentβ R) :
    extractTNegOne (laurentβToDouble A) = 0 := by
  have h := extractTNegOne_laurentβToDouble_mul A (1 : DoubleLaurentβ R)
  rw [mul_one] at h
  have h1 : extractTNegOne (1 : DoubleLaurentβ R) = 0 := by
    ext d n; rw [coeff_extractTNegOne, PowerSeries.coeff_one]
    split_ifs with hd
    · rw [HahnSeries.coeff_one]; split_ifs with hn <;> simp
    · simp
  rw [h, h1, mul_zero]

/-- Ring homomorphism viewing `B ∈ R[[β]][[t]]` as a series in `z` (`R((z))[[β]]`) by `t ↦ z`. -/
def powerSeriesBetaToZ : PowerSeries (PowerSeries R) →+* Laurentβ R :=
  (PowerSeries.map (HahnSeries.ofPowerSeries ℤ R)).comp
    { toFun := fun B ↦
        PowerSeries.mk fun d ↦ PowerSeries.mk fun m ↦ PowerSeries.coeff d (PowerSeries.coeff m B)
      map_zero' := by ext d m; simp
      map_one' := by
        ext d m; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]; split_ifs <;> simp_all
      map_add' := fun A B ↦ by ext d m; simp
      map_mul' := fun A B ↦ by
        ext d m
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
        rw [Finset.sum_comm] }

/-- Ring homomorphism viewing `B ∈ R[[β]][[t]]` inside `R((t))((z))[[β]]`. -/
def powerSeriesBetaToT : PowerSeries (PowerSeries R) →+* DoubleLaurentβ R :=
  tLaurentβToDouble.comp powerSeriesBetaToZ

/-- Coefficient `[β^d z^n]` of `powerSeriesBetaToZ B` equals `[β^d t^n] B` for `n ≥ 0` (`0` for
`n < 0`). -/
theorem coeff_powerSeriesBetaToZ (B : PowerSeries (PowerSeries R)) (d : ℕ) (n : ℤ) :
    (PowerSeries.coeff d (powerSeriesBetaToZ B)).coeff n =
      if 0 ≤ n then PowerSeries.coeff d (PowerSeries.coeff n.toNat B) else 0 := by
  simp only [powerSeriesBetaToZ, RingHom.comp_apply, PowerSeries.coeff_map, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  split_ifs with hn
  · lift n to ℕ using hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, Int.toNat_natCast]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩; exact hn (by rw [← hk]; exact Int.natCast_nonneg k)

/-- Coefficient `[β^d z^n]` of `powerSeriesBetaToT B` in `R((t))((z))[[β]]` vanishes for `n ≠ 0`
and equals `[β^d] (powerSeriesBetaToZ B)` when `n = 0`. -/
theorem coeff_powerSeriesBetaToT (B : PowerSeries (PowerSeries R)) (d : ℕ) (n : ℤ) :
    (PowerSeries.coeff d (powerSeriesBetaToT B)).coeff n =
      if n = 0 then PowerSeries.coeff d (powerSeriesBetaToZ B) else 0 := by
  rw [powerSeriesBetaToT, RingHom.comp_apply, coeff_tLaurentβToDouble]

@[simp]
theorem powerSeriesBetaToZ_X :
    powerSeriesBetaToZ (PowerSeries.X : PowerSeries (PowerSeries R)) = zPow 1 := by
  ext d n
  rw [coeff_powerSeriesBetaToZ, coeff_zPow]
  by_cases hn : n = 1
  · subst hn
    simp only [show (0 : ℤ) ≤ 1 by decide, ite_true, Int.toNat_one, PowerSeries.coeff_one_X]
    by_cases hd : d = 0 <;> simp [hd]
  · by_cases hnn : 0 ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnn h)]
      have hnt : n.toNat ≠ 1 := by omega
      rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hnt), map_zero]
      by_cases hd : d = 0 <;> simp [hd, hn]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnn)]
      by_cases hd : d = 0 <;> simp [hd, hn]

@[simp]
theorem powerSeriesBetaToT_X :
    powerSeriesBetaToT (PowerSeries.X : PowerSeries (PowerSeries R)) = tVar := by
  rw [powerSeriesBetaToT, RingHom.comp_apply, powerSeriesBetaToZ_X, tVar]

@[simp]
theorem powerSeriesBetaToZ_C (c : PowerSeries R) :
    powerSeriesBetaToZ (PowerSeries.C c) = betaSeriesToLaurentβ c := by
  ext d n
  rw [coeff_betaSeriesToLaurentβ, HahnSeries.C_apply, HahnSeries.coeff_single,
    coeff_powerSeriesBetaToZ]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ite_false]
    split_ifs with hnn
    · have hnt : n.toNat ≠ 0 := by omega
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hnt), map_zero]
    · rfl

@[simp]
theorem powerSeriesBetaToT_C (c : PowerSeries R) :
    powerSeriesBetaToT (PowerSeries.C c) = tLaurentβToDouble (betaSeriesToLaurentβ c) := by
  rw [powerSeriesBetaToT, RingHom.comp_apply, powerSeriesBetaToZ_C]

/-- Formal series residue identity `[t^{-1}] (B(t) / (t - z)) = B(z)` for any `B ∈ R[[β]][[t]]`. -/
theorem extractTNegOne_powerSeriesBetaToT_mul_invTSubZ (B : PowerSeries (PowerSeries R)) :
    extractTNegOne (powerSeriesBetaToT B * invTSubZ) = powerSeriesBetaToZ B := by
  ext d n
  rw [coeff_extractTNegOne, PowerSeries.coeff_mul, Finset.sum_eq_single (d, 0)]
  · have hcoeff0 :
        PowerSeries.coeff d (powerSeriesBetaToT B) =
          HahnSeries.single 0 (PowerSeries.coeff d (powerSeriesBetaToZ B)) := by
      ext m k; rw [powerSeriesBetaToT, RingHom.comp_apply, tLaurentβToDouble,
        PowerSeries.coeff_map, HahnSeries.C_apply]
    rw [hcoeff0, HahnSeries.coeff_single_zero_mul, coeff_zero_invTSubZ_z]
    split_ifs with hn
    · rw [HahnSeries.coeff_mul_single, mul_one, show (-1 : ℤ) - (-n - 1) = n by lia]
    · rw [mul_zero, HahnSeries.coeff_zero, coeff_powerSeriesBetaToZ,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb0 : b ≠ 0 := fun hb ↦ hne (Prod.ext (by lia) hb)
    rw [coeff_invTSubZ_beta, ite_eq_right_iff.mpr (fun h ↦ absurd h hb0), mul_zero]
  · intro hmem; exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d))).elim

/-- General formal series residue lemma in `R((t))((z))[[β]]`:
`[t^{-1}] (A(z) B(t) / (t - z)) = A(z) B(z)` for `A ∈ R((z))[[β]]` and `B ∈ R[[β]][[t]]`. -/
theorem extractTNegOne_tSeries_mul_invTSubZ (A : Laurentβ R) (B : PowerSeries (PowerSeries R)) :
    extractTNegOne (laurentβToDouble A * powerSeriesBetaToT B * invTSubZ) =
      A * powerSeriesBetaToZ B := by
  rw [mul_assoc, extractTNegOne_laurentβToDouble_mul,
    extractTNegOne_powerSeriesBetaToT_mul_invTSubZ]

end Residue

end Papers.arxiv_2306_00304
