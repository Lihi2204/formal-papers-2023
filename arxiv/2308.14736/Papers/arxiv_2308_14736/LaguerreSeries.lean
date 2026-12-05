module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Avitabile, Sandro Mattarei, "The
   Artin-Hasse series and Laguerre polynomials modulo a prime", arXiv:2308.14736,
   https://arxiv.org/abs/2308.14736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14736.LaguerrePoly
public import Papers.arxiv_2308_14736.WeakFunctionalEq
public import TauCeti.RingTheory.PowerSeries.Cartier

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Multiplicity
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Laguerre Power Series `S(X)` and Factorization `S(X) = E_p(X) G(X^p)`

Formalization (under standard Lean axioms) of the Frobenius tail series `frobeniusTail p R`
(`T(X) = ∑_{i=1}^∞ X^{p^i}`), `laguerreSeries p` (`S(X) = L_{p-1}^{(-T(X))}(X)`), its Cartier
components, `S(X) S(-X) = 1 - T(X)^{p-1}`, the ODE `X S'(X) = (X + T(X)) S(X)`, the weak
exponential property (`[AviMat:gradings, Prop 6]`), and `\eqref{eq:S=EG}`, `\eqref{eq:SF=E}` for
Marina Avitabile and Sandro Mattarei, *The Artin-Hasse series and Laguerre polynomials modulo a
prime*, `arXiv:2308.14736`.

## Main declarations

* **Frobenius tail series `T(X)`**: `frobeniusTail`, `frobeniusTail_def`, `coeff_frobeniusTail`,
  `constantCoeff_frobeniusTail`, `coeff_frobeniusTail_pow`, `coeff_frobeniusTail_of_lt`,
  `X_pow_dvd_frobeniusTail`, `map_frobeniusTail`, `frobeniusTail_eq_X_pow_add_expand`,
  `frobeniusTail_sub_pow_eq_X_pow`, `neg_frobeniusTail_pow_sub_neg_frobeniusTail`,
  `X_sub_neg_frobeniusTail_pow_sub_ne_zero`, `rescale_neg_one_frobeniusTail_of_odd`,
  `rescale_neg_one_frobeniusTail`, `derivative_frobeniusTail`.
* **Laguerre series `S(X)` & Cartier components**: `laguerreSeries`, `laguerreSeries_def`,
  `laguerreSeries_eq_sum`, `expand_cartier_laguerreSeries`,
  `expand_cartier_zero_laguerreSeries`, `cartier_zero_laguerreSeries_eq_cartier_zero`,
  `coeff_mul_laguerreSeries`, `coeff_mul_rescale_neg_one_laguerreSeries`,
  `expand_cartier_zero_rescale_neg_one_laguerreSeries`, `constantCoeff_laguerreSeries`,
  `isUnit_laguerreSeries`, `laguerreSeries_two`, `coeff_laguerreSeries_of_lt_eq_truncExpMod`,
  `coeff_laguerreSeries_of_lt_eq_artinHasseMod`, `X_pow_dvd_laguerreSeries_sub_artinHasseMod`.
* **Product identity**: `laguerreSeries_mul_rescale_neg_one`,
  `frobeniusTail_mul_laguerreSeries_mul_rescale_neg_one`.
* **ODE & weak exponential property**: `X_mul_derivative_laguerreSeries`,
  `frobeniusTail_subst_add`, `isMulDegreeSupport_weakExpQuotient_laguerreSeries`.
* **Factorization `\eqref{eq:S=EG}` and `\eqref{eq:SF=E}`**: `laguerreFactorG`,
  `laguerreFactorF`, `constantCoeff_laguerreFactorG`, `constantCoeff_laguerreFactorF`,
  `laguerreFactorG_mul_laguerreFactorF`, `laguerreSeries_eq_artinHasseMod_mul_expand`,
  `laguerreSeries_mul_expand_eq_artinHasseMod`,
  `exists_laguerreSeries_eq_artinHasseMod_mul_expand`,
  `exists_laguerreSeries_mul_expand_eq_artinHasseMod`,
  `eq_laguerreFactorG_of_laguerreSeries_eq`, `eq_laguerreFactorF_of_mul_expand_eq`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Section 2 (lines 335–352): definition of `S(X)`, `[AviMat:gradings, Prop 6]`, Theorem 5, and
    Equations (9) and (10).
  - Section 3 (lines 376–410, Remark 7 line 441): `T(X) - T(X)^p = X^p`,
    `S(X) S(-X) = 1 - T(X)^{p-1}`, `T(X) S(X) S(-X) = X^p`, and residue-zero Cartier components.

## Formalization notes

In the proof of Theorem 1 (Section 3, `G_x_.tex`, lines 391–393), the text refers to
`X - (α^p - α)` under `α ↦ -T(X)` instead of the intended modulus `X^p - (α^p - α)` from
Lemma 6 (witnessed in `X_sub_neg_frobeniusTail_pow_sub_ne_zero`; see
`README.md#formalization-notes`).
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2308_14736

/-! ### Frobenius Tail Series `T(X)` -/

/-- The Frobenius tail power series $T(X) = \sum_{i=1}^\infty X^{p^i} \in R⟦X⟧$. -/
noncomputable def frobeniusTail (p : ℕ) (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ @ite _ (∃ i : ℕ, 1 ≤ i ∧ n = p ^ i) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `frobeniusTail`. -/
theorem frobeniusTail_def (p : ℕ) (R : Type*) [Semiring R] :
    frobeniusTail p R =
      PowerSeries.mk fun n ↦
        @ite _ (∃ i : ℕ, 1 ≤ i ∧ n = p ^ i) (Classical.propDecidable _) 1 0 := by rfl

/-- Coefficient formula for `frobeniusTail`. -/
@[simp, grind =]
theorem coeff_frobeniusTail (p : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (frobeniusTail p R).coeff n =
      @ite _ (∃ i : ℕ, 1 ≤ i ∧ n = p ^ i) (Classical.propDecidable _) 1 0 := by
  rw [frobeniusTail_def, PowerSeries.coeff_mk]

/-- Constant term of `frobeniusTail p R` is `0` whenever `p ≠ 0`. -/
@[simp]
theorem constantCoeff_frobeniusTail (p : ℕ) [NeZero p] (R : Type*) [Semiring R] :
    (frobeniusTail p R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_frobeniusTail]
  split_ifs with h
  · rcases h with ⟨i, -, hi⟩
    exact absurd hi.symm (pow_ne_zero i (NeZero.ne p))
  · rfl

/-- For `1 ≤ i`, `(frobeniusTail p R).coeff (p ^ i) = 1`. -/
theorem coeff_frobeniusTail_pow (p : ℕ) (R : Type*) [Semiring R] {i : ℕ} (hi : 1 ≤ i) :
    (frobeniusTail p R).coeff (p ^ i) = 1 := by
  rw [coeff_frobeniusTail]
  split_ifs with h
  · rfl
  · exact absurd ⟨i, hi, rfl⟩ h

/-- Coefficients of `frobeniusTail p R` vanish below degree `p`. -/
theorem coeff_frobeniusTail_of_lt {p : ℕ} (R : Type*) [Semiring R] {k : ℕ} (hk : k < p) :
    (frobeniusTail p R).coeff k = 0 := by
  rw [coeff_frobeniusTail]
  split_ifs with h
  · rcases h with ⟨i, hi, rfl⟩
    rcases eq_or_lt_of_le (Nat.one_le_of_lt hk) with rfl | hp1
    · simp at hk
    · have hle := Nat.pow_le_pow_right (by omega : 0 < p) hi
      simp only [pow_one] at hle; omega
  · rfl

/-- `X ^ p` divides `frobeniusTail p R` for every `p : ℕ` and semiring `R`. -/
theorem X_pow_dvd_frobeniusTail (p : ℕ) (R : Type*) [Semiring R] :
    PowerSeries.X ^ p ∣ frobeniusTail p R :=
  PowerSeries.X_pow_dvd_iff.mpr fun _ hk ↦ coeff_frobeniusTail_of_lt R hk

/-- `PowerSeries.map` commutes with `frobeniusTail`. -/
@[simp]
theorem map_frobeniusTail {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : ℕ) :
    PowerSeries.map f (frobeniusTail p R) = frobeniusTail p S := by
  ext n; rw [PowerSeries.coeff_map, coeff_frobeniusTail, coeff_frobeniusTail]
  split_ifs <;> simp

private noncomputable def primePowSeries (p : ℕ) (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ @ite _ (∃ j : ℕ, n = p ^ j) (Classical.propDecidable _) 1 0

private lemma expand_primePowSeries {p : ℕ} (hp : 1 < p) (R : Type*) [CommRing R] :
    PowerSeries.expand p (by omega) (primePowSeries p R) = frobeniusTail p R := by
  ext n; rw [PowerSeries.coeff_expand, coeff_frobeniusTail]
  simp only [primePowSeries, PowerSeries.coeff_mk]
  by_cases hdvd : p ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    simp only [dvd_mul_right, ↓reduceIte]
    rw [Nat.mul_div_cancel_left m (by omega)]
    split_ifs with h1 h2 h3
    · rfl
    · rcases h1 with ⟨j, hj⟩
      exact absurd ⟨j + 1, by omega, hj ▸ (pow_succ' p j).symm⟩ h2
    · rcases h3 with ⟨i, hi, hpow⟩
      refine absurd ⟨i - 1, Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) ?_⟩ h1
      rwa [← pow_succ', Nat.sub_add_cancel hi]
    · rfl
  · simp only [hdvd, ↓reduceIte]
    split_ifs with h2
    · rcases h2 with ⟨i, hi, rfl⟩; exact absurd (dvd_pow_self p (by omega)) hdvd
    · rfl

private lemma primePowSeries_eq_X_add_frobeniusTail {p : ℕ} (hp : 1 < p) (R : Type*)
    [Semiring R] : primePowSeries p R = PowerSeries.X + frobeniusTail p R := by
  ext n; rw [map_add, PowerSeries.coeff_X, coeff_frobeniusTail]
  simp only [primePowSeries, PowerSeries.coeff_mk]
  by_cases hn1 : n = 1
  · subst hn1; simp only [↓reduceIte]
    split_ifs with h1 h2
    · rcases h2 with ⟨i, hi, hpow⟩
      have hgt := Nat.pow_lt_pow_right hp hi; rw [pow_zero] at hgt; omega
    · simp
    · exact absurd ⟨0, rfl⟩ h1
    · exact absurd ⟨0, rfl⟩ h1
  · simp only [hn1, ↓reduceIte, zero_add]
    split_ifs with h1 h2 h3
    · rfl
    · rcases h1 with ⟨j, hj⟩; rcases j with _ | j
      · exact absurd hj hn1
      · exact absurd ⟨j + 1, by omega, hj⟩ h2
    · rcases h3 with ⟨i, _, hi⟩; exact absurd ⟨i, hi⟩ h1
    · rfl

/-- Expansion recurrence `T(X) = X ^ p + T(X ^ p)` for `1 < p`. -/
theorem frobeniusTail_eq_X_pow_add_expand {p : ℕ} (hp : 1 < p) (R : Type*) [CommRing R] :
    frobeniusTail p R =
      PowerSeries.X ^ p + PowerSeries.expand p (by omega) (frobeniusTail p R) := by
  conv_lhs => rw [← expand_primePowSeries hp R, primePowSeries_eq_X_add_frobeniusTail hp R]
  rw [map_add, PowerSeries.expand_X]

/-- **Artin–Schreier equation for `frobeniusTail`**: in characteristic `p`,
`T(X) - T(X) ^ p = X ^ p`. -/
@[simp]
theorem frobeniusTail_sub_pow_eq_X_pow (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R]
    [CharP R p] :
    frobeniusTail p R - (frobeniusTail p R) ^ p = PowerSeries.X ^ p := by
  have hfrob :
      (frobeniusTail p R) ^ p = PowerSeries.expand p hp.out.ne_zero (frobeniusTail p R) := by
    rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero, PowerSeries.map_expand,
      map_frobeniusTail]
  conv_lhs => enter [1]; rw [frobeniusTail_eq_X_pow_add_expand hp.out.one_lt R]
  rw [hfrob, add_sub_cancel_right]

/-- Signed Artin–Schreier equation `(-T(X)) ^ p - (-T(X)) = X ^ p` in characteristic `p`. -/
theorem neg_frobeniusTail_pow_sub_neg_frobeniusTail (p : ℕ) [hp : Fact p.Prime] (R : Type*)
    [CommRing R] [CharP R p] :
    (-frobeniusTail p R) ^ p - (-frobeniusTail p R) = PowerSeries.X ^ p := by
  rcases hp.out.eq_two_or_odd' with rfl | hodd
  · have h2 : ∀ a : PowerSeries R, -a = a := fun a ↦ by
      ext n; rw [map_neg]
      have hchar : (2 : R) = 0 := CharP.cast_eq_zero R 2
      linear_combination -(a.coeff n) * hchar
    calc
      (-frobeniusTail 2 R) ^ 2 - (-frobeniusTail 2 R)
          = (frobeniusTail 2 R) ^ 2 - frobeniusTail 2 R := by rw [h2]
      _ = -(frobeniusTail 2 R - (frobeniusTail 2 R) ^ 2) := by ring
      _ = -(PowerSeries.X ^ 2) := by rw [frobeniusTail_sub_pow_eq_X_pow]
      _ = PowerSeries.X ^ 2 := h2 (PowerSeries.X ^ 2)
  · rw [hodd.neg_pow, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
      frobeniusTail_sub_pow_eq_X_pow]

/-- Disproof of the literal proof-step modulus typo in `G_x_.tex` (`arXiv:2308.14736`,
Section 3, lines 391–393): substituting `α = -T(X)` into `X - (α^p - α)` gives `X - X^p ≠ 0`
in `(ZMod p)⟦X⟧`, whereas the intended modulus from Lemma `\label{le:S(x)S(-X)}` is
`X^p - (α^p - α)` (`neg_frobeniusTail_pow_sub_neg_frobeniusTail`). -/
theorem X_sub_neg_frobeniusTail_pow_sub_ne_zero (p : ℕ) [hp : Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) -
        ((-frobeniusTail p (ZMod p)) ^ p - (-frobeniusTail p (ZMod p))) ≠ 0 := by
  rw [neg_frobeniusTail_pow_sub_neg_frobeniusTail p (ZMod p)]
  intro h0
  have hc := congrArg (PowerSeries.coeff 1) h0
  rw [map_sub, PowerSeries.coeff_X, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hp.out.one_lt.ne'),
    sub_zero, map_zero] at hc
  exact one_ne_zero hc

/-- For odd `p`, `T(-X) = -T(X)` over any commutative ring `R`. -/
theorem rescale_neg_one_frobeniusTail_of_odd {p : ℕ} (hp : Odd p) (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (frobeniusTail p R) = -frobeniusTail p R := by
  ext n; rw [PowerSeries.coeff_rescale, map_neg, coeff_frobeniusTail]
  split_ifs with hex
  · rcases hex with ⟨i, -, rfl⟩; rw [(hp.pow (n := i)).neg_one_pow, mul_one]
  · simp

/-- For any odd prime `p` (`p ≠ 2`), `T(-X) = -T(X)` over any commutative ring `R`. -/
theorem rescale_neg_one_frobeniusTail {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (R : Type*)
    [CommRing R] :
    PowerSeries.rescale (-1 : R) (frobeniusTail p R) = -frobeniusTail p R :=
  rescale_neg_one_frobeniusTail_of_odd (hp.out.odd_of_ne_two hp2) R

/-- In characteristic `p`, the formal derivative of `frobeniusTail p R` vanishes identically. -/
theorem derivative_frobeniusTail (p : ℕ) (R : Type*) [CommSemiring R] [CharP R p] :
    PowerSeries.derivative (frobeniusTail p R) = 0 := by
  ext n; rw [PowerSeries.coeff_derivative, coeff_frobeniusTail, map_zero]
  split_ifs with h
  · rcases h with ⟨i, hi, hpow⟩
    have hdvd : p ∣ n + 1 := hpow ▸ dvd_pow_self p (by omega)
    rw [one_mul, ← Nat.cast_add_one, (CharP.cast_eq_zero_iff R p (n + 1)).mpr hdvd]
  · rw [zero_mul]

/-! ### The Laguerre Power Series `S(X)` and its Cartier Components -/

/-- The Laguerre power series $S(X) = L_{p-1}^{(-T(X))}(X) \in (ZMod p)⟦X⟧$. -/
noncomputable def laguerreSeries (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  (laguerreModPoly p (-frobeniusTail p (ZMod p))).eval PowerSeries.X

/-- Definitional unfolding of `laguerreSeries`. -/
theorem laguerreSeries_def (p : ℕ) [Fact p.Prime] :
    laguerreSeries p = (laguerreModPoly p (-frobeniusTail p (ZMod p))).eval PowerSeries.X := by
  rfl

/-- Expansion of `laguerreSeries p` as a sum over `k ∈ Finset.range p`. -/
theorem laguerreSeries_eq_sum (p : ℕ) [Fact p.Prime] :
    laguerreSeries p =
      ∑ k ∈ Finset.range p,
        (laguerreModPoly p (-frobeniusTail p (ZMod p))).coeff k * PowerSeries.X ^ k := by
  conv_lhs => rw [laguerreSeries_def, laguerreModPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    coeff_laguerreModPoly, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h]

/-- **Cartier component formula for `laguerreSeries`**: for every residue `r < p`, expanding the
`r`-th Cartier component of `laguerreSeries p` yields `[Y^r] L_{p-1}^{(-T(X))}(Y)`. -/
theorem expand_cartier_laguerreSeries {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : r < p) :
    PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.cartier (ZMod p) p r (laguerreSeries p)) =
      (laguerreModPoly p (-frobeniusTail p (ZMod p))).coeff r := by
  have hexp : -frobeniusTail p (ZMod p) =
      (PowerSeries.expand p hp.out.ne_zero) (-primePowSeries p (ZMod p)) := by
    rw [map_neg, expand_primePowSeries hp.out.one_lt]
  have hcoeff_exp : ∀ k : ℕ,
      (laguerreModPoly p (-frobeniusTail p (ZMod p))).coeff k =
        PowerSeries.expand p hp.out.ne_zero
          ((laguerreModPoly p (-primePowSeries p (ZMod p))).coeff k) := fun k ↦ by
    rw [hexp, ← map_laguerreModPoly p (PowerSeries.expand p hp.out.ne_zero),
      Polynomial.coeff_map, RingHom.coe_coe]
  suffices hcart : PowerSeries.cartier (ZMod p) p r (laguerreSeries p) =
      (laguerreModPoly p (-primePowSeries p (ZMod p))).coeff r by
    rw [hcart, ← hcoeff_exp r]
  ext n; rw [PowerSeries.coeff_cartier, laguerreSeries_eq_sum, map_sum, Finset.sum_eq_single r]
  · rw [hcoeff_exp r, mul_comm _ (PowerSeries.X ^ r), PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left r (p * n)) h,
      Nat.add_sub_cancel, PowerSeries.coeff_expand_mul]
  · intro k hk hkr
    have hkp : k < p := Finset.mem_range.mp hk
    rw [hcoeff_exp k, mul_comm _ (PowerSeries.X ^ k), PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · refine PowerSeries.coeff_expand_of_not_dvd p hp.out.ne_zero _ fun ⟨m, hm⟩ ↦ hkr ?_
      have hmod := congrArg (· % p) (show p * m + k = p * n + r by omega)
      rwa [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hkp,
        Nat.mod_eq_of_lt hr] at hmod
    · rfl
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr hr) hnot

/-- The expanded residue-zero Cartier component of `S(X)` equals `1 - T(X) ^ (p - 1)`. -/
theorem expand_cartier_zero_laguerreSeries (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.cartier (ZMod p) p 0 (laguerreSeries p)) =
      1 - (frobeniusTail p (ZMod p)) ^ (p - 1) := by
  rw [expand_cartier_laguerreSeries hp.out.pos, Polynomial.coeff_zero_eq_eval_zero,
    eval_zero_laguerreModPoly_neg]

/-- The residue-zero Cartier component of `S(X)` agrees with that of `1 - T(X) ^ (p - 1)`. -/
theorem cartier_zero_laguerreSeries_eq_cartier_zero (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.cartier (ZMod p) p 0 (laguerreSeries p) =
      PowerSeries.cartier (ZMod p) p 0 (1 - (frobeniusTail p (ZMod p)) ^ (p - 1)) := by
  have heq :
      PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.cartier (ZMod p) p 0 (laguerreSeries p)) =
        PowerSeries.expand p hp.out.ne_zero
          (PowerSeries.cartier (ZMod p) p 0 (1 - (frobeniusTail p (ZMod p)) ^ (p - 1))) := by
    rw [expand_cartier_zero_laguerreSeries, PowerSeries.expand_cartier_zero_of_coeff_eq_zero]
    intro n hn
    have h1 : (1 - (frobeniusTail p (ZMod p)) ^ (p - 1)) =
        PowerSeries.expand p hp.out.ne_zero (1 - (primePowSeries p (ZMod p)) ^ (p - 1)) := by
      rw [map_sub, map_one, map_pow, expand_primePowSeries hp.out.one_lt]
    rw [h1, PowerSeries.coeff_expand_of_not_dvd p hp.out.ne_zero _ hn]
  ext n; simpa using congrArg (PowerSeries.coeff (p * n)) heq

/-- **Degree-`p * n` coefficients of `S(X)`**:
`[X^{pn}] S(X) = [X^{pn}] (1 - T(X) ^ (p - 1))`. -/
theorem coeff_mul_laguerreSeries (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (laguerreSeries p).coeff (p * n) =
      (1 - (frobeniusTail p (ZMod p)) ^ (p - 1)).coeff (p * n) := by
  simpa using congrArg (PowerSeries.coeff n) (cartier_zero_laguerreSeries_eq_cartier_zero p)

/-- **Degree-`p * n` coefficients of `S(-X)`**:
`[X^{pn}] S(-X) = [X^{pn}] (1 - T(X) ^ (p - 1))`. -/
theorem coeff_mul_rescale_neg_one_laguerreSeries (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p)).coeff (p * n) =
      (1 - (frobeniusTail p (ZMod p)) ^ (p - 1)).coeff (p * n) := by
  rw [PowerSeries.coeff_rescale, coeff_mul_laguerreSeries]
  have heven_series :
      PowerSeries.rescale (-1 : ZMod p) (1 - (frobeniusTail p (ZMod p)) ^ (p - 1)) =
        1 - (frobeniusTail p (ZMod p)) ^ (p - 1) := by
    rcases hp.out.eq_two_or_odd' with rfl | hodd
    · rw [CharTwo.neg_eq (1 : ZMod 2), PowerSeries.rescale_one]; rfl
    · rw [map_sub, map_one, map_pow, rescale_neg_one_frobeniusTail_of_odd hodd]
      obtain ⟨m, hm⟩ := hodd; have hev : Even (p - 1) := ⟨m, by omega⟩; rw [hev.neg_pow]
  have hc := congrArg (PowerSeries.coeff (p * n)) heven_series
  rwa [PowerSeries.coeff_rescale] at hc

/-- The expanded residue-zero Cartier component of `S(-X)` equals `1 - T(X) ^ (p - 1)`. -/
theorem expand_cartier_zero_rescale_neg_one_laguerreSeries (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.cartier (ZMod p) p 0
          (PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p))) =
      1 - (frobeniusTail p (ZMod p)) ^ (p - 1) := by
  rw [← expand_cartier_zero_laguerreSeries]; congr 1; ext n
  rw [PowerSeries.coeff_cartier, PowerSeries.coeff_cartier, add_zero,
    coeff_mul_rescale_neg_one_laguerreSeries, coeff_mul_laguerreSeries]

/-- Constant term of `laguerreSeries p` is `1`. -/
@[simp]
theorem constantCoeff_laguerreSeries (p : ℕ) [hp : Fact p.Prime] :
    (laguerreSeries p).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← mul_zero p, coeff_mul_laguerreSeries,
    mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_pow,
    constantCoeff_frobeniusTail, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), sub_zero]

/-- `laguerreSeries p` is a unit in `(ZMod p)⟦X⟧`. -/
theorem isUnit_laguerreSeries (p : ℕ) [Fact p.Prime] : IsUnit (laguerreSeries p) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_laguerreSeries]; exact isUnit_one

/-- For `p = 2`, `S(X) = 1 + X + T(X)` in `(ZMod 2)⟦X⟧`. -/
theorem laguerreSeries_two : laguerreSeries 2 = 1 + PowerSeries.X + frobeniusTail 2 (ZMod 2) := by
  rw [laguerreSeries_def, laguerreModPoly_two, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, show -frobeniusTail 2 (ZMod 2) = frobeniusTail 2 (ZMod 2) by
      ext n; exact CharTwo.neg_eq _]
  ring

/-- Below degree `p`, `(laguerreSeries p).coeff k = (truncExpMod p).coeff k`. -/
theorem coeff_laguerreSeries_of_lt_eq_truncExpMod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (laguerreSeries p).coeff k = (truncExpMod p).coeff k := by
  have hc := congrArg PowerSeries.constantCoeff (expand_cartier_laguerreSeries (p := p) hk)
  rw [PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_cartier] at hc
  let ccAlg : PowerSeries (ZMod p) →ₐ[ZMod p] ZMod p :=
    { PowerSeries.constantCoeff with commutes' := fun _ ↦ PowerSeries.constantCoeff_C _ }
  have hmap := congrArg (fun P : Polynomial (ZMod p) ↦ P.coeff k)
    (map_laguerreModPoly p ccAlg (-frobeniusTail p (ZMod p)))
  have hcc0 : ccAlg (-frobeniusTail p (ZMod p)) = 0 := by
    change PowerSeries.constantCoeff (-frobeniusTail p (ZMod p)) = 0
    rw [map_neg, constantCoeff_frobeniusTail, neg_zero]
  rw [Polynomial.coeff_map, hcc0, laguerreModPoly_zero] at hmap
  exact hc.trans hmap

/-- Below degree `p`, `(laguerreSeries p).coeff k = (artinHasseMod p).coeff k`. -/
theorem coeff_laguerreSeries_of_lt_eq_artinHasseMod {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : k < p) :
    (laguerreSeries p).coeff k = (artinHasseMod p).coeff k := by
  rw [coeff_laguerreSeries_of_lt_eq_truncExpMod hk, coeff_truncExpMod_eq_artinHasseModCoeff hk,
    artinHasseModCoeff_def]

/-- `S(X)` is congruent to `E_p(X)` modulo `X ^ p` in `(ZMod p)⟦X⟧`. -/
theorem X_pow_dvd_laguerreSeries_sub_artinHasseMod (p : ℕ) [Fact p.Prime] :
    PowerSeries.X ^ p ∣ laguerreSeries p - artinHasseMod p := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, coeff_laguerreSeries_of_lt_eq_artinHasseMod hk, sub_self]

/-! ### Product Identity `S(X) * S(-X) = 1 - T(X) ^ (p - 1)` -/

private lemma rescale_neg_one_neg_frobeniusTail (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.rescale (-1 : ZMod p) (-frobeniusTail p (ZMod p)) = frobeniusTail p (ZMod p) := by
  rcases hp.out.eq_two_or_odd' with rfl | hodd
  · rw [CharTwo.neg_eq (1 : ZMod 2), PowerSeries.rescale_one]
    ext n; exact CharTwo.neg_eq _
  · rw [map_neg, rescale_neg_one_frobeniusTail_of_odd hodd, neg_neg]

private lemma rescale_neg_one_X (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (PowerSeries.X : PowerSeries R) = -PowerSeries.X := by
  ext n; rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_X]
  split_ifs with hn
  · subst hn; simp
  · simp

private lemma rescale_neg_one_laguerreSeries_eq_eval_neg (p : ℕ) [Fact p.Prime] :
    PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p) =
      ((laguerreModPoly p (frobeniusTail p (ZMod p))).comp (-Polynomial.X)).eval
        PowerSeries.X := by
  rw [laguerreSeries_eq_sum, map_sum, Polynomial.eval_comp, Polynomial.eval_neg,
    Polynomial.eval_X]
  conv_rhs => rw [laguerreModPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hcoeff :
      PowerSeries.rescale (-1 : ZMod p)
          ((laguerreModPoly p (-frobeniusTail p (ZMod p))).coeff k) =
        (laguerreModPoly p (frobeniusTail p (ZMod p))).coeff k := by
    have hmap := congrArg (fun P : Polynomial (PowerSeries (ZMod p)) ↦ P.coeff k)
      (map_laguerreModPoly p (PowerSeries.rescaleAlgHom (-1 : ZMod p))
        (-frobeniusTail p (ZMod p)))
    rwa [Polynomial.coeff_map, ← AlgHom.coe_toRingHom, PowerSeries.coe_rescaleAlgHom,
      rescale_neg_one_neg_frobeniusTail] at hmap
  rw [map_mul, map_pow, hcoeff, rescale_neg_one_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, coeff_laguerreModPoly,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h]

/-- **Product identity (`G_x_.tex`, Section 3)**:
`S(X) * S(-X) = 1 - T(X) ^ (p - 1)` in `(ZMod p)⟦X⟧` for all primes `p`. -/
theorem laguerreSeries_mul_rescale_neg_one (p : ℕ) [hp : Fact p.Prime] :
    laguerreSeries p * PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p) =
      1 - frobeniusTail p (ZMod p) ^ (p - 1) := by
  rcases X_pow_sub_dvd_laguerreModPoly_mul_comp_neg p (-frobeniusTail p (ZMod p)) with ⟨Q, hQ⟩
  have hev := congrArg (Polynomial.eval PowerSeries.X) hQ
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hev
  rw [neg_frobeniusTail_pow_sub_neg_frobeniusTail, sub_self, zero_mul, neg_neg,
    ← laguerreSeries_def, ← rescale_neg_one_laguerreSeries_eq_eval_neg] at hev
  have hpow : (-frobeniusTail p (ZMod p)) ^ (p - 1) = frobeniusTail p (ZMod p) ^ (p - 1) := by
    rcases hp.out.eq_two_or_odd' with rfl | ⟨m, hm⟩
    · simp only [Nat.add_one_sub_one, pow_one]; ext n; exact CharTwo.neg_eq _
    · have hev_p : Even (p - 1) := ⟨m, by omega⟩; exact hev_p.neg_pow _
  rw [hpow, sub_eq_zero] at hev; exact hev

/-- **Product identity multiplied by `T(X)`**:
`T(X) * S(X) * S(-X) = X ^ p` in `(ZMod p)⟦X⟧` for all primes `p`. -/
theorem frobeniusTail_mul_laguerreSeries_mul_rescale_neg_one (p : ℕ) [hp : Fact p.Prime] :
    frobeniusTail p (ZMod p) * laguerreSeries p *
        PowerSeries.rescale (-1 : ZMod p) (laguerreSeries p) =
      PowerSeries.X ^ p := by
  rw [mul_assoc, laguerreSeries_mul_rescale_neg_one]
  calc
    frobeniusTail p (ZMod p) * (1 - frobeniusTail p (ZMod p) ^ (p - 1))
        = frobeniusTail p (ZMod p) - frobeniusTail p (ZMod p) ^ (p - 1 + 1) := by
          rw [mul_sub, mul_one, ← pow_succ']
    _ = frobeniusTail p (ZMod p) - frobeniusTail p (ZMod p) ^ p := by
          rw [Nat.sub_add_cancel hp.out.pos]
    _ = PowerSeries.X ^ p := frobeniusTail_sub_pow_eq_X_pow p (ZMod p)

/-! ### First-Order ODE and Weak Exponential Property (`[AviMat:gradings, Prop 6]`) -/

private lemma derivative_coeff_laguerreModPoly_neg_frobeniusTail (p : ℕ) [Fact p.Prime] (k : ℕ) :
    PowerSeries.derivative ((laguerreModPoly p (-frobeniusTail p (ZMod p))).coeff k) = 0 := by
  by_cases hk : k < p
  · rw [coeff_laguerreModPoly_eq_neg_prod p (-frobeniusTail p (ZMod p)) hk, map_neg, neg_eq_zero]
    suffices hprod : ∀ s : Finset ℕ,
        (∀ m ∈ s,
          PowerSeries.derivative (-frobeniusTail p (ZMod p) + (m : PowerSeries (ZMod p))) = 0) →
        PowerSeries.derivative
          (∏ m ∈ s, (-frobeniusTail p (ZMod p) + (m : PowerSeries (ZMod p)))) = 0 from
      hprod (Finset.Ico (k + 1) p) fun m _ ↦ by
        rw [map_add, map_neg, derivative_frobeniusTail, neg_zero, zero_add,
          ← map_natCast PowerSeries.C m, PowerSeries.derivative_C]
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        hs a (Finset.mem_insert_self a s),
        ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm), mul_zero, mul_zero, add_zero]
  · rw [coeff_laguerreModPoly_of_le p (-frobeniusTail p (ZMod p)) (not_lt.mp hk), map_zero]

private lemma derivative_laguerreSeries_eq_eval (p : ℕ) [Fact p.Prime] :
    PowerSeries.derivative (laguerreSeries p) =
      (Polynomial.derivative (laguerreModPoly p (-frobeniusTail p (ZMod p)))).eval
        PowerSeries.X := by
  rw [laguerreSeries_eq_sum, map_sum]
  conv_rhs => rw [laguerreModPoly_def, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_coeff_laguerreModPoly_neg_frobeniusTail p k, mul_zero, add_zero,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, coeff_laguerreModPoly,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h]
  ring

/-- **First-order ODE for `laguerreSeries`**:
`X * S'(X) = (X + T(X)) * S(X)` in `(ZMod p)⟦X⟧`. -/
theorem X_mul_derivative_laguerreSeries (p : ℕ) [Fact p.Prime] :
    PowerSeries.X * PowerSeries.derivative (laguerreSeries p) =
      (PowerSeries.X + frobeniusTail p (ZMod p)) * laguerreSeries p := by
  have hde := congrArg (Polynomial.eval PowerSeries.X)
    (X_mul_derivative_laguerreModPoly_add_mul p (-frobeniusTail p (ZMod p)))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_pow] at hde
  rw [← derivative_laguerreSeries_eq_eval, ← laguerreSeries_def,
    neg_frobeniusTail_pow_sub_neg_frobeniusTail, sub_self] at hde
  linear_combination hde

/-- Additivity of `frobeniusTail` under `X ↦ X₀ + X₁` in `(ZMod p)⟦X₀, X₁⟧`:
`T(X₀ + X₁) = T(X₀) + T(X₁)`. -/
theorem frobeniusTail_subst_add (p : ℕ) [hp : Fact p.Prime] :
    (frobeniusTail p (ZMod p)).subst
        (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) (ZMod p)) =
      (frobeniusTail p (ZMod p)).subst (MvPowerSeries.X (0 : Fin 2)) +
        (frobeniusTail p (ZMod p)).subst (MvPowerSeries.X (1 : Fin 2)) := by
  ext d
  rw [PowerSeries.coeff_subst_X_zero_add_X_one, map_add, PowerSeries.coeff_subst_single,
    PowerSeries.coeff_subst_single]
  have hsingle0 : d = Finsupp.single (0 : Fin 2) (d 0) ↔ d 1 = 0 :=
    ⟨fun h ↦ by rw [h]; simp, fun h ↦ Finsupp.ext fun i ↦ by fin_cases i <;> simp [h]⟩
  have hsingle1 : d = Finsupp.single (1 : Fin 2) (d 1) ↔ d 0 = 0 :=
    ⟨fun h ↦ by rw [h]; simp, fun h ↦ Finsupp.ext fun i ↦ by fin_cases i <;> simp [h]⟩
  simp only [hsingle0, hsingle1]
  by_cases hd0 : d 0 = 0
  · by_cases hd1 : d 1 = 0
    · simp only [hd0, hd1, ↓reduceIte, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul,
        coeff_frobeniusTail]
      split_ifs with hpow
      · rcases hpow with ⟨i, -, hi⟩; exact absurd hi.symm (pow_ne_zero i hp.out.ne_zero)
      · simp
    · simp only [hd0, hd1, ↓reduceIte, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul]
  · by_cases hd1 : d 1 = 0
    · simp only [hd0, hd1, ↓reduceIte, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
    · simp only [hd0, hd1, ↓reduceIte, add_zero, coeff_frobeniusTail]
      split_ifs with hpow
      · rcases hpow with ⟨i, -, hpi⟩
        have hlt : d 0 < p ^ i := by omega
        have hdvd : p ∣ (d 0 + d 1).choose (d 0) := by
          rw [hpi]; exact hp.out.dvd_choose_pow hd0 hlt.ne
        rw [(ZMod.natCast_eq_zero_iff _ p).mpr hdvd, zero_mul]
      · simp

private lemma coeff_X_mul_pderiv (p : ℕ) (i : Fin 2) (f : MvPowerSeries (Fin 2) (ZMod p))
    (d : Fin 2 →₀ ℕ) :
    (MvPowerSeries.X i * MvPowerSeries.pderiv i f).coeff d =
      ((d i : ℕ) : ZMod p) * f.coeff d := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle, mul_comm]
    have hdi : 1 ≤ d i := by simpa using hle i
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hdi, Nat.cast_one,
      sub_add_cancel]
  · have h0 : d i = 0 := by
      by_contra hne
      refine hle fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hji]
    rw [h0, Nat.cast_zero, zero_mul]

/-- **Proposition 6 of `[AviMat:gradings]`**: the weak exponential quotient
`S(X + Y)⁻¹ S(X) S(Y)` is supported on monomials of total degree divisible by `p`. -/
theorem isMulDegreeSupport_weakExpQuotient_laguerreSeries (p : ℕ) [hp : Fact p.Prime] :
    IsMulDegreeSupport p (weakExpQuotient (laguerreSeries p)) := by
  let S := laguerreSeries p
  let T := frobeniusTail p (ZMod p)
  let X₀ : MvPowerSeries (Fin 2) (ZMod p) := MvPowerSeries.X (0 : Fin 2)
  let X₁ : MvPowerSeries (Fin 2) (ZMod p) := MvPowerSeries.X (1 : Fin 2)
  let S_X := S.subst X₀; let S_Y := S.subst X₁; let S_XY := S.subst (X₀ + X₁)
  let W := weakExpQuotient S
  let D : MvPowerSeries (Fin 2) (ZMod p) → MvPowerSeries (Fin 2) (ZMod p) :=
    fun f ↦ X₀ * MvPowerSeries.pderiv 0 f + X₁ * MvPowerSeries.pderiv 1 f
  have hD_mul : ∀ f g, D (f * g) = f * D g + g * D f := fun f g ↦ by
    dsimp only [D]; rw [Derivation.leibniz, Derivation.leibniz]; simp only [smul_eq_mul]; ring
  have hsubst0 : PowerSeries.HasSubst X₀ := PowerSeries.HasSubst.X 0
  have hsubst1 : PowerSeries.HasSubst X₁ := PowerSeries.HasSubst.X 1
  have hsubst01 : PowerSeries.HasSubst (X₀ + X₁) := hsubst0.add hsubst1
  have hD_subst : ∀ {g : MvPowerSeries (Fin 2) (ZMod p)}, PowerSeries.HasSubst g →
      ∀ f : PowerSeries (ZMod p), D (f.subst g) = (PowerSeries.derivative f).subst g * D g :=
    fun {_} hg f ↦ by
      dsimp only [D]; rw [PowerSeries.pderiv_subst hg f 0, PowerSeries.pderiv_subst hg f 1]; ring
  have hDX0 : D X₀ = X₀ := by
    dsimp only [D, X₀]
    rw [MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_one, mul_zero, add_zero]
  have hDX1 : D X₁ = X₁ := by
    dsimp only [D, X₁]
    rw [MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), MvPowerSeries.pderiv_X_self,
      mul_zero, mul_one, zero_add]
  have hDX01 : D (X₀ + X₁) = X₀ + X₁ := by
    dsimp only [D, X₀, X₁]
    rw [map_add, map_add, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      MvPowerSeries.pderiv_X_self, add_zero, zero_add, mul_one, mul_one]
  have hode_subst : ∀ {g : MvPowerSeries (Fin 2) (ZMod p)}, PowerSeries.HasSubst g →
      (PowerSeries.derivative S).subst g * g = (g + T.subst g) * S.subst g := fun {g} hg ↦ by
    have h := congrArg (PowerSeries.subst g) (X_mul_derivative_laguerreSeries p)
    rw [PowerSeries.subst_mul hg, PowerSeries.subst_X hg, PowerSeries.subst_mul hg,
      PowerSeries.subst_add hg, PowerSeries.subst_X hg] at h
    simpa [mul_comm g] using h
  have hDSX : D S_X = (X₀ + T.subst X₀) * S_X := by
    rw [hD_subst hsubst0 S, hDX0, hode_subst hsubst0]
  have hDSY : D S_Y = (X₁ + T.subst X₁) * S_Y := by
    rw [hD_subst hsubst1 S, hDX1, hode_subst hsubst1]
  have hDSXY : D S_XY = (X₀ + X₁ + T.subst X₀ + T.subst X₁) * S_XY := by
    rw [hD_subst hsubst01 S, hDX01, hode_subst hsubst01, frobeniusTail_subst_add p]; ring
  have hSXY_c : S_XY.constantCoeff = 1 := by
    dsimp only [S_XY]
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp [X₀, X₁]),
      constantCoeff_laguerreSeries, map_one]
  have hW_eq : S_XY * W = S_X * S_Y := by
    dsimp only [W, S_XY, S_X, S_Y]; rw [weakExpQuotient_def]; dsimp only [X₀, X₁, S]
    rw [← mul_assoc, ← mul_assoc,
      MvPowerSeries.mul_inv_cancel _ (by rw [hSXY_c]; exact one_ne_zero), one_mul]
  have hDW_mul := congrArg D hW_eq
  rw [hD_mul, hD_mul, hDSXY, hDSX, hDSY] at hDW_mul
  have hSXY_DW : S_XY * D W = 0 := by
    linear_combination hDW_mul - (X₀ + X₁ + T.subst X₀ + T.subst X₁) * hW_eq
  have hDW : D W = 0 := by
    have hunit : IsUnit S_XY := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hSXY_c]; exact isUnit_one
    exact hunit.mul_right_eq_zero.mp hSXY_DW
  rw [isMulDegreeSupport_iff]; intro d hd
  have hcoeff := congrArg (MvPowerSeries.coeff d) hDW
  have hd0 : ((d 0 + d 1 : ℕ) : ZMod p) * W.coeff d = 0 := by
    dsimp only [D, X₀, X₁] at hcoeff
    rw [map_add, coeff_X_mul_pderiv p 0 W d, coeff_X_mul_pderiv p 1 W d,
      MvPowerSeries.coeff_zero] at hcoeff
    push_cast; linear_combination hcoeff
  have hne : ((d 0 + d 1 : ℕ) : ZMod p) ≠ 0 := fun h0 ↦
    hd ((ZMod.natCast_eq_zero_iff (d 0 + d 1) p).mp h0)
  exact mul_left_cancel₀ hne (hd0.trans (mul_zero _).symm)

/-! ### Factorization `S(X) = E_p(X) * G(X^p)` and `S(X) * F(X^p) = E_p(X)` -/

/-- The unique power series `G(X) ∈ 1 + X (ZMod p)⟦X⟧` satisfying `S(X) = E_p(X) * G(X^p)`
(`\eqref{eq:S=EG}`). -/
noncomputable def laguerreFactorG (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  PowerSeries.cartier (ZMod p) p 0 (laguerreSeries p * (artinHasseMod p)⁻¹)

/-- Definitional unfolding of `laguerreFactorG`. -/
theorem laguerreFactorG_def (p : ℕ) [Fact p.Prime] :
    laguerreFactorG p =
      PowerSeries.cartier (ZMod p) p 0 (laguerreSeries p * (artinHasseMod p)⁻¹) := by rfl

/-- The unique power series `F(X) = G(X)⁻¹ ∈ 1 + X (ZMod p)⟦X⟧` satisfying
`S(X) * F(X^p) = E_p(X)` (`\eqref{eq:SF=E}`). -/
noncomputable def laguerreFactorF (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  (laguerreFactorG p)⁻¹

/-- Definitional unfolding of `laguerreFactorF`. -/
theorem laguerreFactorF_def (p : ℕ) [Fact p.Prime] :
    laguerreFactorF p = (laguerreFactorG p)⁻¹ := by rfl

/-- Constant term of `laguerreFactorG p` is `1`. -/
@[simp]
theorem constantCoeff_laguerreFactorG (p : ℕ) [Fact p.Prime] :
    (laguerreFactorG p).constantCoeff = 1 := by
  rw [laguerreFactorG_def, PowerSeries.constantCoeff_cartier,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    constantCoeff_laguerreSeries, constantCoeff_artinHasseMod, inv_one, mul_one]

/-- Constant term of `laguerreFactorF p` is `1`. -/
@[simp]
theorem constantCoeff_laguerreFactorF (p : ℕ) [Fact p.Prime] :
    (laguerreFactorF p).constantCoeff = 1 := by
  rw [laguerreFactorF_def, PowerSeries.constantCoeff_inv, constantCoeff_laguerreFactorG, inv_one]

/-- `laguerreFactorG p * laguerreFactorF p = 1`. -/
theorem laguerreFactorG_mul_laguerreFactorF (p : ℕ) [Fact p.Prime] :
    laguerreFactorG p * laguerreFactorF p = 1 := by
  rw [laguerreFactorF_def]
  exact PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_laguerreFactorG]; exact one_ne_zero)

/-- `laguerreFactorF p * laguerreFactorG p = 1`. -/
theorem laguerreFactorF_mul_laguerreFactorG (p : ℕ) [Fact p.Prime] :
    laguerreFactorF p * laguerreFactorG p = 1 := by
  rw [mul_comm, laguerreFactorG_mul_laguerreFactorF]

private lemma cartier_zero_expand {p : ℕ} [hp : Fact p.Prime] (f : PowerSeries (ZMod p)) :
    PowerSeries.cartier (ZMod p) p 0 (PowerSeries.expand p hp.out.ne_zero f) = f := by
  ext n; rw [PowerSeries.coeff_cartier, add_zero, PowerSeries.coeff_expand_mul]

/-- Uniqueness of the factor `G` in `S(X) = E_p(X) * G(X^p)`. -/
theorem eq_laguerreFactorG_of_laguerreSeries_eq {p : ℕ} [hp : Fact p.Prime]
    {G : PowerSeries (ZMod p)}
    (hG : laguerreSeries p = artinHasseMod p * PowerSeries.expand p hp.out.ne_zero G) :
    G = laguerreFactorG p := by
  have hmul : laguerreSeries p * (artinHasseMod p)⁻¹ = PowerSeries.expand p hp.out.ne_zero G := by
    rw [hG, mul_comm (artinHasseMod p), mul_assoc,
      PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_artinHasseMod]; exact one_ne_zero),
      mul_one]
  have hcart := congrArg (PowerSeries.cartier (ZMod p) p 0) hmul
  rw [← laguerreFactorG_def, cartier_zero_expand] at hcart
  exact hcart.symm

/-- **Factorization `\eqref{eq:S=EG}`**:
`S(X) = E_p(X) * G(X^p)` in `(ZMod p)⟦X⟧`, where `G = laguerreFactorG p`. -/
theorem laguerreSeries_eq_artinHasseMod_mul_expand (p : ℕ) [hp : Fact p.Prime] :
    laguerreSeries p =
      artinHasseMod p * PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p) := by
  obtain ⟨c, G₀, hG₀, hS_eq⟩ :=
    (mat_exponential_iff p (constantCoeff_laguerreSeries p)).mp
      (isMulDegreeSupport_weakExpQuotient_laguerreSeries p)
  have hc : c = 1 := by
    have h1 := congrArg (PowerSeries.coeff 1) hS_eq
    have hexp0 : (PowerSeries.expand p hp.out.ne_zero G₀).coeff 0 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_expand, hG₀]
    have hexp1 : (PowerSeries.expand p hp.out.ne_zero G₀).coeff 1 = 0 :=
      PowerSeries.coeff_expand_of_not_dvd p hp.out.ne_zero G₀ (Nat.Prime.not_dvd_one hp.out)
    have hmul1 : (PowerSeries.rescale c (artinHasseMod p) *
          PowerSeries.expand p hp.out.ne_zero G₀).coeff 1 = c := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          (PowerSeries.rescale c (artinHasseMod p)).coeff i *
            (PowerSeries.expand p hp.out.ne_zero G₀).coeff j),
        Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, hexp1, mul_zero,
        zero_add, hexp0, mul_one, PowerSeries.coeff_rescale, pow_one, coeff_one_artinHasseMod,
        mul_one]
    have hS1 : (laguerreSeries p).coeff 1 = 1 := by
      rw [coeff_laguerreSeries_of_lt_eq_artinHasseMod hp.out.one_lt, coeff_one_artinHasseMod]
    rw [hS1, hmul1] at h1; exact h1.symm
  subst hc; rw [PowerSeries.rescale_one, RingHom.id_apply] at hS_eq
  rwa [← eq_laguerreFactorG_of_laguerreSeries_eq hS_eq]

/-- **Factorization `\eqref{eq:SF=E}`**:
`S(X) * F(X^p) = E_p(X)` in `(ZMod p)⟦X⟧`, where `F = laguerreFactorF p`. -/
theorem laguerreSeries_mul_expand_eq_artinHasseMod (p : ℕ) [hp : Fact p.Prime] :
    laguerreSeries p * PowerSeries.expand p hp.out.ne_zero (laguerreFactorF p) =
      artinHasseMod p := by
  conv_lhs => enter [1]; rw [laguerreSeries_eq_artinHasseMod_mul_expand p]
  rw [mul_assoc, ← map_mul, laguerreFactorG_mul_laguerreFactorF, map_one, mul_one]

/-- Existential form of `\eqref{eq:S=EG}` (`G_x_.tex`, Section 2). -/
theorem exists_laguerreSeries_eq_artinHasseMod_mul_expand (p : ℕ) [hp : Fact p.Prime] :
    ∃ G : PowerSeries (ZMod p),
      G.constantCoeff = 1 ∧
        laguerreSeries p = artinHasseMod p * PowerSeries.expand p hp.out.ne_zero G :=
  ⟨laguerreFactorG p, constantCoeff_laguerreFactorG p,
    laguerreSeries_eq_artinHasseMod_mul_expand p⟩

/-- Existential form of `\eqref{eq:SF=E}` (`G_x_.tex`, Section 2). -/
theorem exists_laguerreSeries_mul_expand_eq_artinHasseMod (p : ℕ) [hp : Fact p.Prime] :
    ∃ F : PowerSeries (ZMod p),
      F.constantCoeff = 1 ∧
        laguerreSeries p * PowerSeries.expand p hp.out.ne_zero F = artinHasseMod p :=
  ⟨laguerreFactorF p, constantCoeff_laguerreFactorF p,
    laguerreSeries_mul_expand_eq_artinHasseMod p⟩

/-- Uniqueness of the factor `F` in `S(X) * F(X^p) = E_p(X)`. -/
theorem eq_laguerreFactorF_of_mul_expand_eq {p : ℕ} [hp : Fact p.Prime]
    {F : PowerSeries (ZMod p)}
    (hF : laguerreSeries p * PowerSeries.expand p hp.out.ne_zero F = artinHasseMod p) :
    F = laguerreFactorF p := by
  have hEG : artinHasseMod p * PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p * F) =
      artinHasseMod p := by
    rw [map_mul, ← mul_assoc, ← laguerreSeries_eq_artinHasseMod_mul_expand p, hF]
  have hGF : PowerSeries.expand p hp.out.ne_zero (laguerreFactorG p * F) = 1 := by
    have h := congrArg ((artinHasseMod p)⁻¹ * ·) hEG
    rwa [← mul_assoc,
      PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_artinHasseMod]; exact one_ne_zero),
      one_mul] at h
  have hGF1 : laguerreFactorG p * F = 1 := by
    have hcart := congrArg (PowerSeries.cartier (ZMod p) p 0) hGF
    rw [cartier_zero_expand, PowerSeries.cartier_one p 0 hp.out.ne_zero] at hcart
    simpa only [↓reduceIte] using hcart
  calc
    F = (laguerreFactorF p * laguerreFactorG p) * F := by
        rw [laguerreFactorF_mul_laguerreFactorG, one_mul]
    _ = laguerreFactorF p * (laguerreFactorG p * F) := mul_assoc _ _ _
    _ = laguerreFactorF p := by rw [hGF1, mul_one]

end Papers.arxiv_2308_14736
