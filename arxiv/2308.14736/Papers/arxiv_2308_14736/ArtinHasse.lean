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

public import Papers.arxiv_2308_14736.ArtinHasseQ
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The Artin–Hasse Series over `ℤ_[p]` and `ZMod p`

Formalization (under standard Lean axioms) of the $p$-adic integer Artin–Hasse series
`padicArtinHasseSeries p ∈ ℤ_[p]⟦X⟧`, its mod-$p$ reduction `artinHasseMod p ∈ (ZMod p)⟦X⟧`, the
Kanesaka–Sekiguchi recurrences in `ℤ_[p]` and `ZMod p`, odd-prime inversion `E_p(X) E_p(-X) = 1`,
the mod-$2$ even-index recurrence, and the mod-$p$ differential equation for Marina Avitabile and
Sandro Mattarei, *The Artin-Hasse series and Laguerre polynomials modulo a prime*,
`arXiv:2308.14736`.

## Main declarations

* **$p$-adic & mod-$p$ utility lemmas**: `toZMod_lift_ratCast`, `map_rescale_powerSeries`,
  `factorial_ne_zero_zmod`, `not_dvd_factorial_of_lt`.
* **$p$-adic integer Artin–Hasse series**: `padicArtinHasseCoeff`, `padicArtinHasseSeries`,
  `isUnit_padicArtinHasseSeries`, `map_algebraMap_padicArtinHasseSeries`,
  `mul_padicArtinHasseCoeff_eq_sum`, `padicArtinHasseIntCoeff`,
  `coe_padicArtinHasseCoeff_eq_one_div_mul_tsum`, `padicArtinHasseSeries_mul_rescale_neg_one`.
* **Mod-$p$ Artin–Hasse series & ODE**: `artinHasseMod`, `artinHasseModCoeff`,
  `artinHasseModCoeff_eq_toZMod`, `artinHasseModCoeff_eq_ratMod`, `artinHasseModCoeff_of_lt`,
  `isUnit_artinHasseMod`, `artinHasseMod_mul_rescale_neg_one`, `mul_artinHasseModCoeff_eq_sum`,
  `artinHasseModCoeff_eq_inv_mul_sum_of_not_dvd`, `artinHasseModCoeff_two_mul_two`,
  `primePowIndicatorMod`, `X_mul_derivative_artinHasseMod`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Section 1 and Section 2 (Equations (5) and (6), lines 171–175, 271–287): $p$-adic integer
    lift, Kanesaka–Sekiguchi recurrence, and reduction modulo $p$.
  - Section 3 (line 374) and Remark 7 (lines 430–444): odd-prime inversion `E_p(X) E_p(-X) = 1`
    and mod-$2$ even-index recurrence.
  - Concluding Remark (Remark 8, lines 536–543): mod-$p$ recurrence for `¬ p ∣ n`.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2308_14736

/-! ### Reusable $p$-Adic and Mod-$p$ Utility Lemmas -/

/-- Mod-$p$ reduction of a $p$-integral rational number equals `q.num * q.den⁻¹` in `ZMod p`. -/
theorem toZMod_lift_ratCast {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ‖(q : ℚ_[p])‖ ≤ 1) :
    PadicInt.toZMod (Padic.lift (q : ℚ_[p]) hq) = (q.num : ZMod p) * ((q.den : ZMod p))⁻¹ := by
  have hden_ne : (q.den : ZMod p) ≠ 0 := fun h0 ↦
    not_dvd_den_of_padicNorm_le_one hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hmul_zp : Padic.lift (q : ℚ_[p]) hq * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_lift, PadicInt.coe_natCast, PadicInt.coe_intCast]
    exact_mod_cast Rat.mul_den_eq_num q
  have hmod := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hmul_zp
  rw [map_mul, map_natCast, map_intCast] at hmod
  exact (eq_mul_inv_iff_mul_eq₀ hden_ne).mpr hmod

/-- `PowerSeries.map` commutes with `PowerSeries.rescale`. -/
theorem map_rescale_powerSeries {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (c : R) (g : PowerSeries R) :
    PowerSeries.map f (PowerSeries.rescale c g) =
      PowerSeries.rescale (f c) (PowerSeries.map f g) := by
  ext n; simp [PowerSeries.coeff_rescale]

/-- For prime `p` and `k < p`, `(k ! : ZMod p) ≠ 0`. -/
theorem factorial_ne_zero_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (k ! : ZMod p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (Nat.lt_of_succ_lt hk))
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk

/-- For prime `p` and `k < p`, `¬ p ∣ k !`. -/
theorem not_dvd_factorial_of_lt {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) : ¬ p ∣ k ! :=
  fun hd ↦ factorial_ne_zero_zmod hk ((ZMod.natCast_eq_zero_iff (k !) p).mpr hd)

/-! ### $p$-Adic Integer Artin–Hasse Series (`ℤ_[p]⟦X⟧`) -/

/-- The `n`-th $p$-adic Artin–Hasse coefficient $u_n \in \mathbb{Z}_p$ (`\eqref{eq:AH_def}`). -/
noncomputable def padicArtinHasseCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  Padic.lift (Dwork.artinHasseCoeff p n : ℚ_[p]) (norm_artinHasseCoeff_padic_le_one p n)

/-- Definitional unfolding of `padicArtinHasseCoeff`. -/
theorem padicArtinHasseCoeff_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicArtinHasseCoeff p n =
      Padic.lift (Dwork.artinHasseCoeff p n : ℚ_[p]) (norm_artinHasseCoeff_padic_le_one p n) := by
  rfl

/-- Coercion of `padicArtinHasseCoeff` to `ℚ_[p]`. -/
@[simp, grind =]
theorem coe_padicArtinHasseCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((padicArtinHasseCoeff p n : ℤ_[p]) : ℚ_[p]) = (Dwork.artinHasseCoeff p n : ℚ_[p]) := by
  rw [padicArtinHasseCoeff_def, PadicInt.coe_lift]

/-- Degree-`0` coefficient `padicArtinHasseCoeff p 0 = 1`. -/
@[simp, grind =]
theorem padicArtinHasseCoeff_zero (p : ℕ) [Fact p.Prime] : padicArtinHasseCoeff p 0 = 1 := by
  ext; simp

/-- Degree-`1` coefficient `padicArtinHasseCoeff p 1 = 1`. -/
@[simp, grind =]
theorem padicArtinHasseCoeff_one (p : ℕ) [hp : Fact p.Prime] : padicArtinHasseCoeff p 1 = 1 := by
  ext; simp [artinHasseCoeff_one hp.out.one_lt]

/-- The $p$-adic Artin–Hasse series $\mathrm{AH}(X) = \sum_{n=0}^\infty u_n X^n \in \mathbb{Z}_p⟦X⟧$
(`\eqref{eq:AH_def}`). -/
noncomputable def padicArtinHasseSeries (p : ℕ) [Fact p.Prime] : PowerSeries ℤ_[p] :=
  PowerSeries.mk (padicArtinHasseCoeff p)

/-- Definitional unfolding of `padicArtinHasseSeries`. -/
theorem padicArtinHasseSeries_def (p : ℕ) [Fact p.Prime] :
    padicArtinHasseSeries p = PowerSeries.mk (padicArtinHasseCoeff p) := by
  rfl

/-- Coefficient formula for `padicArtinHasseSeries`. -/
@[simp, grind =]
theorem coeff_padicArtinHasseSeries (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicArtinHasseSeries p).coeff n = padicArtinHasseCoeff p n := by
  simp [padicArtinHasseSeries]

/-- Constant term of `padicArtinHasseSeries` is `1`. -/
@[simp]
theorem constantCoeff_padicArtinHasseSeries (p : ℕ) [Fact p.Prime] :
    (padicArtinHasseSeries p).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_padicArtinHasseSeries,
    padicArtinHasseCoeff_zero]

/-- `padicArtinHasseSeries p` is a unit in `ℤ_[p]⟦X⟧`. -/
theorem isUnit_padicArtinHasseSeries (p : ℕ) [Fact p.Prime] :
    IsUnit (padicArtinHasseSeries p) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_padicArtinHasseSeries]; exact isUnit_one

/-- Mapping `padicArtinHasseSeries p` to `ℚ_[p]⟦X⟧` agrees with `Dwork.artinHasseSeries p`. -/
theorem map_algebraMap_padicArtinHasseSeries (p : ℕ) [Fact p.Prime] :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (padicArtinHasseSeries p) =
      PowerSeries.map (algebraMap ℚ ℚ_[p]) (Dwork.artinHasseSeries p) := by
  ext n; simp

/-- Cleared-denominator **Kanesaka–Sekiguchi recurrence** in `ℤ_[p]`:
`(n : ℤ_[p]) * padicArtinHasseCoeff p n = ∑_{i=0}^n [p^i ≤ n] padicArtinHasseCoeff p (n - p^i)`. -/
theorem mul_padicArtinHasseCoeff_eq_sum (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (n : ℤ_[p]) * padicArtinHasseCoeff p n =
      ∑ i ∈ Finset.range (n + 1),
        if p ^ i ≤ n then padicArtinHasseCoeff p (n - p ^ i) else 0 := by
  cases n with
  | zero => rw [Nat.cast_zero, zero_mul, Finset.range_one, Finset.sum_singleton]; simp
  | succ k =>
    apply PadicInt.ext
    have hq := artinHasseCoeff_eq_one_div_mul_sum hp.out.one_lt (Nat.succ_pos k)
    have hmul : ((k + 1 : ℕ) : ℚ) * Dwork.artinHasseCoeff p (k + 1) =
        ∑ i ∈ Finset.range (k + 2),
          if p ^ i ≤ k + 1 then Dwork.artinHasseCoeff p (k + 1 - p ^ i) else 0 := by
      rw [hq, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    have hcast := congrArg ((↑) : ℚ → ℚ_[p]) hmul
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum] at hcast
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, coe_padicArtinHasseCoeff, hcast, PadicInt.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

/-- Integer-indexed extension of `padicArtinHasseCoeff p`, vanishing on negative indices. -/
noncomputable def padicArtinHasseIntCoeff (p : ℕ) [Fact p.Prime] (m : ℤ) : ℤ_[p] :=
  if 0 ≤ m then padicArtinHasseCoeff p m.toNat else 0

/-- Definitional unfolding of `padicArtinHasseIntCoeff`. -/
theorem padicArtinHasseIntCoeff_def (p : ℕ) [Fact p.Prime] (m : ℤ) :
    padicArtinHasseIntCoeff p m = if 0 ≤ m then padicArtinHasseCoeff p m.toNat else 0 := by
  rfl

/-- Evaluation of `padicArtinHasseIntCoeff` on nonnegative integers. -/
@[simp, grind =]
theorem padicArtinHasseIntCoeff_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicArtinHasseIntCoeff p (n : ℤ) = padicArtinHasseCoeff p n := by
  simp [padicArtinHasseIntCoeff]

/-- Vanishing of `padicArtinHasseIntCoeff` on negative integers. -/
@[simp, grind =]
theorem padicArtinHasseIntCoeff_of_neg (p : ℕ) [Fact p.Prime] {m : ℤ} (hm : m < 0) :
    padicArtinHasseIntCoeff p m = 0 := by
  rw [padicArtinHasseIntCoeff_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hm h).elim]

/-- Coercion of `padicArtinHasseIntCoeff` to `ℚ_[p]`. -/
@[simp, grind =]
theorem coe_padicArtinHasseIntCoeff (p : ℕ) [Fact p.Prime] (m : ℤ) :
    ((padicArtinHasseIntCoeff p m : ℤ_[p]) : ℚ_[p]) = (artinHasseIntCoeff p m : ℚ_[p]) := by
  rw [padicArtinHasseIntCoeff_def, artinHasseIntCoeff_def]; split_ifs <;> simp

/-- Infinite-series **Kanesaka–Sekiguchi recurrence** in `ℚ_[p]` (`\eqref{eq:FR}`). -/
theorem coe_padicArtinHasseCoeff_eq_one_div_mul_tsum (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) :
    ((padicArtinHasseCoeff p n : ℤ_[p]) : ℚ_[p]) =
      (1 / (n : ℚ_[p])) *
        ∑' i : ℕ, ((padicArtinHasseIntCoeff p ((n : ℤ) - (p : ℤ) ^ i) : ℤ_[p]) : ℚ_[p]) := by
  have hcast := congrArg ((↑) : ℚ → ℚ_[p])
    (artinHasseCoeff_eq_one_div_mul_tsum hp.out.one_lt hn)
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hcast
  rw [coe_padicArtinHasseCoeff, hcast]; congr 1
  have hfin : ∀ i ∉ Finset.range (n + 1),
      artinHasseIntCoeff p ((n : ℤ) - (p : ℤ) ^ i) = 0 := fun i hi ↦ by
    rw [Finset.mem_range, not_lt] at hi
    have hlt := Nat.lt_pow_self hp.out.one_lt (n := i)
    have : (n : ℤ) < (p : ℤ) ^ i := by exact_mod_cast (show n < p ^ i by omega)
    exact artinHasseIntCoeff_of_neg (by linarith)
  rw [tsum_eq_sum hfin, Rat.cast_sum, tsum_eq_sum (s := Finset.range (n + 1)) fun i hi ↦ by
    rw [coe_padicArtinHasseIntCoeff, hfin i hi, Rat.cast_zero]]
  exact Finset.sum_congr rfl fun i _ ↦ (coe_padicArtinHasseIntCoeff p _).symm

/-- For every odd prime `p` (`p ≠ 2`), `AH(X) * AH(-X) = 1` in `ℤ_[p]⟦X⟧`. -/
theorem padicArtinHasseSeries_mul_rescale_neg_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    padicArtinHasseSeries p * PowerSeries.rescale (-1 : ℤ_[p]) (padicArtinHasseSeries p) = 1 := by
  have hq := congrArg (PowerSeries.map (algebraMap ℚ ℚ_[p]))
    (artinHasseSeries_mul_rescale_neg_one (hp.out.odd_of_ne_two hp2) hp.out.one_lt)
  have h1 : PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
      (padicArtinHasseSeries p * PowerSeries.rescale (-1 : ℤ_[p]) (padicArtinHasseSeries p)) =
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) 1 := by
    rw [map_mul, map_rescale_powerSeries, map_algebraMap_padicArtinHasseSeries, map_neg, map_one]
    have hq' : PowerSeries.map (algebraMap ℚ ℚ_[p]) (Dwork.artinHasseSeries p) *
        PowerSeries.rescale (-1 : ℚ_[p])
          (PowerSeries.map (algebraMap ℚ ℚ_[p]) (Dwork.artinHasseSeries p)) = 1 := by
      simpa [map_mul, map_rescale_powerSeries] using hq
    rw [hq', map_one]
  ext n; have hn := congrArg (PowerSeries.coeff n) h1
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map, PadicInt.algebraMap_apply,
    PadicInt.algebraMap_apply] at hn

/-! ### Mod-$p$ Artin–Hasse Series (`(ZMod p)⟦X⟧`) and Mod-$p$ ODE -/

/-- The mod-$p$ reduction of the Artin–Hasse series, `E_p(X) = ∑ a_n X^n ∈ (ZMod p)⟦X⟧`. -/
noncomputable def artinHasseMod (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (padicArtinHasseSeries p)

/-- Definitional unfolding of `artinHasseMod`. -/
theorem artinHasseMod_def (p : ℕ) [Fact p.Prime] :
    artinHasseMod p =
      PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (padicArtinHasseSeries p) := by
  rfl

/-- The `n`-th coefficient `a_n ∈ ZMod p` of `artinHasseMod p`. -/
noncomputable def artinHasseModCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p :=
  (artinHasseMod p).coeff n

/-- Definitional unfolding of `artinHasseModCoeff`. -/
theorem artinHasseModCoeff_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    artinHasseModCoeff p n = (artinHasseMod p).coeff n := by
  rfl

/-- `artinHasseModCoeff p n` equals `PadicInt.toZMod (padicArtinHasseCoeff p n)`. -/
theorem artinHasseModCoeff_eq_toZMod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    artinHasseModCoeff p n = PadicInt.toZMod (padicArtinHasseCoeff p n) := by
  simp [artinHasseModCoeff, artinHasseMod]

/-- Equivalence with rational mod-$p$ evaluation `num * den⁻¹` in `ZMod p`. -/
theorem artinHasseModCoeff_eq_ratMod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    artinHasseModCoeff p n =
      ((Dwork.artinHasseCoeff p n).num : ZMod p) *
        ((Dwork.artinHasseCoeff p n).den : ZMod p)⁻¹ := by
  rw [artinHasseModCoeff_eq_toZMod, padicArtinHasseCoeff_def]
  exact toZMod_lift_ratCast (norm_artinHasseCoeff_padic_le_one p n)

/-- Degree-`0` coefficient `artinHasseModCoeff p 0 = 1`. -/
@[simp, grind =]
theorem artinHasseModCoeff_zero (p : ℕ) [Fact p.Prime] : artinHasseModCoeff p 0 = 1 := by
  rw [artinHasseModCoeff_eq_toZMod, padicArtinHasseCoeff_zero, map_one]

/-- Degree-`1` coefficient `artinHasseModCoeff p 1 = 1`. -/
@[simp, grind =]
theorem artinHasseModCoeff_one (p : ℕ) [Fact p.Prime] : artinHasseModCoeff p 1 = 1 := by
  rw [artinHasseModCoeff_eq_toZMod, padicArtinHasseCoeff_one, map_one]

/-- For `k < p`, `artinHasseModCoeff p k = (k ! : ZMod p)⁻¹`. -/
theorem artinHasseModCoeff_of_lt {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : k < p) :
    artinHasseModCoeff p k = (k ! : ZMod p)⁻¹ := by
  have hkne : (k ! : ZMod p) ≠ 0 := factorial_ne_zero_zmod hk
  have hzp : padicArtinHasseCoeff p k * (k ! : ℤ_[p]) = 1 := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, coe_padicArtinHasseCoeff,
      artinHasseCoeff_of_lt hp.out.one_lt hk, PadicInt.coe_natCast, PadicInt.coe_one,
      Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hmod := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hzp
  rw [map_mul, map_natCast, map_one, ← artinHasseModCoeff_eq_toZMod] at hmod
  exact mul_right_cancel₀ hkne (hmod.trans (inv_mul_cancel₀ hkne).symm)

/-- Constant term of `artinHasseMod p` is `1`. -/
@[simp]
theorem constantCoeff_artinHasseMod (p : ℕ) [Fact p.Prime] :
    (artinHasseMod p).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← artinHasseModCoeff_def,
    artinHasseModCoeff_zero]

/-- The degree-`0` coefficient of `artinHasseMod p` is `1`. -/
theorem coeff_zero_artinHasseMod (p : ℕ) [Fact p.Prime] : (artinHasseMod p).coeff 0 = 1 :=
  artinHasseModCoeff_zero p

/-- The degree-`1` coefficient of `artinHasseMod p` is `1`. -/
theorem coeff_one_artinHasseMod (p : ℕ) [Fact p.Prime] : (artinHasseMod p).coeff 1 = 1 :=
  artinHasseModCoeff_one p

/-- `artinHasseMod p` is a unit in `(ZMod p)⟦X⟧`. -/
theorem isUnit_artinHasseMod (p : ℕ) [Fact p.Prime] : IsUnit (artinHasseMod p) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_artinHasseMod]; exact isUnit_one

/-- **Odd-prime inversion identity `E_p(X) * E_p(-X) = 1`**: for `p ≠ 2`,
`artinHasseMod p * rescale (-1 : ZMod p) (artinHasseMod p) = 1`. -/
theorem artinHasseMod_mul_rescale_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    artinHasseMod p * PowerSeries.rescale (-1 : ZMod p) (artinHasseMod p) = 1 := by
  have h := congrArg (PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
    (padicArtinHasseSeries_mul_rescale_neg_one hp2)
  rwa [map_mul, map_one, map_rescale_powerSeries, map_neg, map_one, ← artinHasseMod_def] at h

/-- Cleared-denominator mod-$p$ recurrence for `artinHasseModCoeff` valid for all `n : ℕ`. -/
theorem mul_artinHasseModCoeff_eq_sum (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (n : ZMod p) * artinHasseModCoeff p n =
      ∑ i ∈ Finset.range (n + 1),
        if p ^ i ≤ n then artinHasseModCoeff p (n - p ^ i) else 0 := by
  have h := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (mul_padicArtinHasseCoeff_eq_sum p n)
  rw [map_mul, map_natCast, ← artinHasseModCoeff_eq_toZMod, map_sum] at h; rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [artinHasseModCoeff_eq_toZMod]

/-- **Mod-$p$ recurrence away from multiples of $p$**: whenever `¬ p ∣ n`,
`a_n = (n : ZMod p)⁻¹ * ∑_{i=0}^n [p^i ≤ n] a_{n - p^i}`. -/
theorem artinHasseModCoeff_eq_inv_mul_sum_of_not_dvd {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : ¬ p ∣ n) :
    artinHasseModCoeff p n =
      (n : ZMod p)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          if p ^ i ≤ n then artinHasseModCoeff p (n - p ^ i) else 0 := by
  have hne : (n : ZMod p) ≠ 0 := fun h0 ↦ hn ((ZMod.natCast_eq_zero_iff n p).mp h0)
  rw [← mul_artinHasseModCoeff_eq_sum p n, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Mod-$2$ even-index recurrence**: for every `n : ℕ`,
`a_{2n} = a_{2n+1} + ∑_{i=1}^{2n+1} [2^i ≤ 2n+1] a_{2n+1 - 2^i}` in `ZMod 2`. -/
theorem artinHasseModCoeff_two_mul_two (n : ℕ) :
    artinHasseModCoeff 2 (2 * n) =
      artinHasseModCoeff 2 (2 * n + 1) +
        ∑ i ∈ Finset.Icc 1 (2 * n + 1),
          if 2 ^ i ≤ 2 * n + 1 then artinHasseModCoeff 2 (2 * n + 1 - 2 ^ i) else 0 := by
  have h := mul_artinHasseModCoeff_eq_sum 2 (2 * n + 1)
  have hcast : ((2 * n + 1 : ℕ) : ZMod 2) = 1 := by
    push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  have hrange : Finset.range (2 * n + 2) = insert 0 (Finset.Icc 1 (2 * n + 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hcast, one_mul, hrange, Finset.sum_insert (by simp)] at h
  simp only [pow_zero, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at h
  set S := ∑ i ∈ Finset.Icc 1 (2 * n + 1),
    if 2 ^ i ≤ 2 * n + 1 then artinHasseModCoeff 2 (2 * n + 1 - 2 ^ i) else 0
  calc
    artinHasseModCoeff 2 (2 * n)
        = artinHasseModCoeff 2 (2 * n) + (S + S) := by rw [CharTwo.add_self_eq_zero S, add_zero]
    _ = (artinHasseModCoeff 2 (2 * n) + S) + S := by ring
    _ = artinHasseModCoeff 2 (2 * n + 1) + S := by rw [← h]

/-- The prime-power indicator series $\sum_{i=0}^\infty X^{p^i} \in (\mathbb{Z}/p\mathbb{Z})⟦X⟧$. -/
noncomputable def primePowIndicatorMod (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n ↦ if n ≠ 0 ∧ p ^ Nat.log p n = n then 1 else 0

/-- Definitional unfolding of `primePowIndicatorMod`. -/
theorem primePowIndicatorMod_def (p : ℕ) :
    primePowIndicatorMod p =
      PowerSeries.mk fun n ↦ if n ≠ 0 ∧ p ^ Nat.log p n = n then 1 else 0 := by
  rfl

/-- Coefficient formula for `primePowIndicatorMod`. -/
@[simp, grind =]
theorem coeff_primePowIndicatorMod (p n : ℕ) :
    (primePowIndicatorMod p).coeff n = if n ≠ 0 ∧ p ^ Nat.log p n = n then 1 else 0 := by
  simp [primePowIndicatorMod]

/-- **Mod-$p$ Artin–Hasse differential equation**:
`X * derivative (artinHasseMod p) = primePowIndicatorMod p * artinHasseMod p`. -/
theorem X_mul_derivative_artinHasseMod (p : ℕ) [hp : Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) * PowerSeries.derivative (artinHasseMod p) =
      primePowIndicatorMod p * artinHasseMod p := by
  ext k
  have hzp : (k : ℤ_[p]) * padicArtinHasseCoeff p k =
      ∑ x ∈ Finset.antidiagonal k,
        (if x.1 ≠ 0 ∧ p ^ Nat.log p x.1 = x.1 then (1 : ℤ_[p]) else 0) *
          padicArtinHasseCoeff p x.2 := by
    apply PadicInt.ext
    have hq := Dwork.mul_coeff_artinHasse_eq hp.out.one_lt k
    rw [PowerSeries.coeff_mul] at hq
    have hcast := congrArg ((↑) : ℚ → ℚ_[p]) hq
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum] at hcast
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, coe_padicArtinHasseCoeff, hcast, PadicInt.coe_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Dwork.coeff_primePowIndicator, Dwork.coeff_artinHasseSeries, Rat.cast_mul, PadicInt.coe_mul,
      coe_padicArtinHasseCoeff]
    split_ifs <;> simp
  have hmod := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hzp
  rw [map_mul, map_natCast, ← artinHasseModCoeff_eq_toZMod, map_sum] at hmod
  have hrhs : (primePowIndicatorMod p * artinHasseMod p).coeff k =
      (k : ZMod p) * artinHasseModCoeff p k := by
    rw [hmod, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, coeff_primePowIndicatorMod, ← artinHasseModCoeff_def, artinHasseModCoeff_eq_toZMod]
    split_ifs <;> simp
  cases k with
  | zero => rw [hrhs, PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ k =>
    rw [hrhs, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ← artinHasseModCoeff_def]
    push_cast; ring

end Papers.arxiv_2308_14736
