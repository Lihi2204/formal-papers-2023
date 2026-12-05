module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Multiplicative Structure of `ZMod (2 ^ r)` and Canonical Unit Decomposition

This module formalizes the dyadic unit-group decomposition in `ZMod (2 ^ r)` from Igor S.
Sergeev's Construction section (`main.tex`, `arXiv:2304.03988`).

For `3 ≤ r`, `(ZMod (2 ^ r))ˣ` splits as the direct product of the sign subgroup `{±1}` of
order `2` and the cyclic subgroup `⟨5⟩` of order `2 ^ (r - 2)`, whose unique order-`2` element
is `5 ^ (2 ^ (r - 3)) = 2 ^ (r - 1) + 1`.

## Main declarations

* Order-`2` subgroup generator identity: `coprime_two_pow_pred_add_one`,
  `two_pow_pred_add_one_ne_one`, `two_pow_pred_add_one_sq`, `orderOf_two_pow_pred_add_one`,
  `five_pow_two_pow_sub_three`, `unitFive_pow_two_pow_sub_three`, `unitFive_pow_eq_iff`.
* Canonical unit decomposition via `TauCeti.ZMod.unitsTwoPowEquiv (r - 2)`:
  `twoPowUnitSign`, `twoPowUnitLog5`, `twoPowUnitLog5_lt`,
  `eq_neg_one_pow_mul_unitFive_twoPowUnitLog5`, `existsUnique_sign_pow_five_of_three_le`,
  `isUnit_zmod_two_pow_iff_odd`, `existsUnique_sign_pow_five_of_odd`,
  `twoPowUnitLog5_neg`, `twoPowUnitLog5_mul_mod`, `twoPowUnitLog5_inv_mod`,
  `twoPowUnitLog5_pow_mod`, `twoPowUnitLog5_unitFive_pow`, `twoPowUnitLog5_neg_unitFive_pow`,
  `twoPowUnitLog5_eq_iff`.

## Source correspondence

* `main.tex`, `Construction` section:
  * Odd residues as the unit group `\mathbb{Z}^*_{2^r}`:
    `isUnit_zmod_two_pow_iff_odd`.
  * Direct-product decomposition
    `\mathbb{Z}^*_{2^r} \cong \langle -1 \rangle_2 \langle 5 \rangle_{2^{r-2}}`
    and unique representation `x \equiv (-1)^j \cdot 5^h \pmod{2^r}` (`0 \le j \le 1`,
    `0 \le h < 2^{r-2}`): `twoPowUnitSign`, `twoPowUnitLog5`, `twoPowUnitLog5_lt`,
    `eq_neg_one_pow_mul_unitFive_twoPowUnitLog5`, `existsUnique_sign_pow_five_of_three_le`,
    `existsUnique_sign_pow_five_of_odd`.
  * Order-`2` subgroup generator `5^{2^{r-3}} \equiv 2^{r-1} + 1 \pmod{2^r}`:
    `five_pow_two_pow_sub_three`, `unitFive_pow_two_pow_sub_three`,
    `two_pow_pred_add_one_ne_one`, `two_pow_pred_add_one_sq`.
-/

public section

namespace Papers.arxiv_2304_03988

section OrderTwoGenerator

private lemma exists_five_pow_two_pow_eq (k : ℕ) :
    ∃ c : ℕ, 5 ^ 2 ^ k = 1 + 2 ^ (k + 2) * (2 * c + 1) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 2 ^ k * (2 * c + 1) ^ 2, ?_⟩
    rw [pow_succ, pow_mul, hc]
    ring

/-- For `2 ≤ r`, the integer `2 ^ (r - 1) + 1` is odd and therefore coprime to `2 ^ r`. -/
theorem coprime_two_pow_pred_add_one {r : ℕ} (hr : 2 ≤ r) :
    Nat.Coprime (2 ^ (r - 1) + 1) (2 ^ r) := by
  have hdvd : 2 ∣ 2 ^ (r - 1) := dvd_pow_self 2 (by omega)
  have hnot : ¬ 2 ∣ 2 ^ (r - 1) + 1 := by
    intro h
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hdvd).mp h
    omega
  exact ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot).symm.pow_right r

/-- For `1 ≤ r`, the residue `2 ^ (r - 1) + 1` in `ZMod (2 ^ r)` is distinct from `1`. -/
theorem two_pow_pred_add_one_ne_one {r : ℕ} (hr : 1 ≤ r) :
    (2 ^ (r - 1) + 1 : ZMod (2 ^ r)) ≠ 1 := by
  intro h
  have h0 : ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) = 0 := by
    push_cast
    exact add_eq_right.mp h
  have hdvd : 2 ^ r ∣ 2 ^ (r - 1) := (ZMod.natCast_eq_zero_iff (2 ^ (r - 1)) (2 ^ r)).mp h0
  have hle : 2 ^ r ≤ 2 ^ (r - 1) := Nat.le_of_dvd (by positivity) hdvd
  have hlt : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- For `2 ≤ r`, the residue `2 ^ (r - 1) + 1` in `ZMod (2 ^ r)` squares to `1`. -/
theorem two_pow_pred_add_one_sq {r : ℕ} (hr : 2 ≤ r) :
    (2 ^ (r - 1) + 1 : ZMod (2 ^ r)) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hzero : (2 : ZMod (2 ^ (k + 2))) ^ (k + 2) = 0 := by
    have hz : ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 2))) = 0 := ZMod.natCast_self _
    push_cast at hz
    exact hz
  have hsub : k + 2 - 1 = k + 1 := by omega
  have h1 : ((2 : ZMod (2 ^ (k + 2))) ^ (k + 1)) ^ 2 = 0 := by
    have hexp : (k + 1) * 2 = (k + 2) + k := by omega
    rw [← pow_mul, hexp, pow_add (2 : ZMod (2 ^ (k + 2))) (k + 2) k, hzero, zero_mul]
  have h2 : (2 : ZMod (2 ^ (k + 2))) * (2 : ZMod (2 ^ (k + 2))) ^ (k + 1) = 0 := by
    rw [← pow_succ', hzero]
  rw [hsub, add_sq, h1, mul_assoc, mul_one, h2]
  ring

/-- For `2 ≤ r`, the element `2 ^ (r - 1) + 1` in `ZMod (2 ^ r)` has multiplicative order `2`. -/
theorem orderOf_two_pow_pred_add_one {r : ℕ} (hr : 2 ≤ r) :
    orderOf (2 ^ (r - 1) + 1 : ZMod (2 ^ r)) = 2 :=
  orderOf_eq_prime (two_pow_pred_add_one_sq hr) (two_pow_pred_add_one_ne_one (by omega))

/-- For `3 ≤ r`, raising `5` to `2 ^ (r - 3)` in `ZMod (2 ^ r)` yields `2 ^ (r - 1) + 1`. -/
theorem five_pow_two_pow_sub_three {r : ℕ} (hr : 3 ≤ r) :
    (5 : ZMod (2 ^ r)) ^ (2 ^ (r - 3)) = 2 ^ (r - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  obtain ⟨c, hc⟩ := exists_five_pow_two_pow_eq k
  have hnat : 5 ^ 2 ^ k = 2 ^ (k + 2) + 1 + 2 ^ (k + 3) * c := by
    rw [hc, show k + 3 = (k + 2) + 1 by omega, pow_succ]
    ring
  have hcast : ((5 ^ 2 ^ k : ℕ) : ZMod (2 ^ (k + 3))) =
      ((2 ^ (k + 2) + 1 + 2 ^ (k + 3) * c : ℕ) : ZMod (2 ^ (k + 3))) :=
    congrArg Nat.cast hnat
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
  push_cast at hcast
  have h3 : k + 3 - 3 = k := by omega
  have h1 : k + 3 - 1 = k + 2 := by omega
  rwa [h3, h1]

/-- For `3 ≤ r`, raising `ZMod.unitFive` to `2 ^ (r - 3)` in `(ZMod (2 ^ r))ˣ` gives the
order-`2` unit `2 ^ (r - 1) + 1`. -/
theorem unitFive_pow_two_pow_sub_three {r : ℕ} (hr : 3 ≤ r) :
    (ZMod.unitFive (n := r)) ^ 2 ^ (r - 3) =
      ZMod.unitOfCoprime (2 ^ (r - 1) + 1) (coprime_two_pow_pred_add_one (by omega)) := by
  ext
  push_cast
  rw [ZMod.coe_unitFive, ZMod.coe_unitOfCoprime]
  push_cast
  exact five_pow_two_pow_sub_three hr

/-- Powers of `ZMod.unitFive` in `(ZMod (2 ^ r))ˣ` agree if and only if their exponents are
congruent modulo `2 ^ (r - 2)`. -/
theorem unitFive_pow_eq_iff {r a b : ℕ} :
    (ZMod.unitFive (n := r)) ^ a = ZMod.unitFive ^ b ↔ (a : ZMod (2 ^ (r - 2))) = b := by
  rcases r with _ | _ | e
  · refine iff_of_true (by simp [ZMod.unitFive_eq_one]) ?_
    change (a : ZMod 1) = b
    exact (ZMod.natCast_eq_natCast_iff a b 1).mpr Nat.modEq_one
  · refine iff_of_true (by simp [ZMod.unitFive_eq_one]) ?_
    change (a : ZMod 1) = b
    exact (ZMod.natCast_eq_natCast_iff a b 1).mpr Nat.modEq_one
  · rw [pow_eq_pow_iff_modEq, ZMod.orderOf_unitFive, show e + 1 + 1 - 2 = e from rfl,
      ← ZMod.natCast_eq_natCast_iff]

end OrderTwoGenerator

section CanonicalRepresentation

/-- The canonical `±1` sign bit in `ZMod 2` of a unit `x : (ZMod (2 ^ r))ˣ`, extracted via
`TauCeti.ZMod.unitsTwoPowEquiv (r - 2)` for `2 ≤ r` and defaulting to `0` for `r < 2`. -/
noncomputable def twoPowUnitSign : (r : ℕ) → (ZMod (2 ^ r))ˣ → ZMod 2
  | 0, _ => 0
  | 1, _ => 0
  | e + 2, x => (Multiplicative.toAdd (TauCeti.ZMod.unitsTwoPowEquiv e x)).1

/-- The canonical base-`5` discrete logarithm in `{0, ..., 2 ^ (r - 2) - 1}` of a unit
`x : (ZMod (2 ^ r))ˣ`, extracted via `TauCeti.ZMod.unitsTwoPowEquiv (r - 2)` for `2 ≤ r` and
defaulting to `0` for `r < 2`. -/
noncomputable def twoPowUnitLog5 : (r : ℕ) → (ZMod (2 ^ r))ˣ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | e + 2, x => (Multiplicative.toAdd (TauCeti.ZMod.unitsTwoPowEquiv e x)).2.val

/-- At exponent `r = 0`, `twoPowUnitSign` is `0`. -/
@[simp]
theorem twoPowUnitSign_zero (x : (ZMod (2 ^ 0))ˣ) : twoPowUnitSign 0 x = 0 := by
  unfold twoPowUnitSign
  rfl

/-- At exponent `r = 1`, `twoPowUnitSign` is `0`. -/
@[simp]
theorem twoPowUnitSign_one (x : (ZMod (2 ^ 1))ˣ) : twoPowUnitSign 1 x = 0 := by
  unfold twoPowUnitSign
  rfl

/-- Defining formula for `twoPowUnitSign` at `r = e + 2`. -/
theorem twoPowUnitSign_add_two (e : ℕ) (x : (ZMod (2 ^ (e + 2)))ˣ) :
    twoPowUnitSign (e + 2) x =
      (Multiplicative.toAdd (TauCeti.ZMod.unitsTwoPowEquiv e x)).1 := by
  unfold twoPowUnitSign
  rfl

/-- At exponent `r = 0`, `twoPowUnitLog5` is `0`. -/
@[simp]
theorem twoPowUnitLog5_zero (x : (ZMod (2 ^ 0))ˣ) : twoPowUnitLog5 0 x = 0 := by
  unfold twoPowUnitLog5
  rfl

/-- At exponent `r = 1`, `twoPowUnitLog5` is `0`. -/
@[simp]
theorem twoPowUnitLog5_one (x : (ZMod (2 ^ 1))ˣ) : twoPowUnitLog5 1 x = 0 := by
  unfold twoPowUnitLog5
  rfl

/-- Defining formula for `twoPowUnitLog5` at `r = e + 2`. -/
theorem twoPowUnitLog5_add_two (e : ℕ) (x : (ZMod (2 ^ (e + 2)))ˣ) :
    twoPowUnitLog5 (e + 2) x =
      (Multiplicative.toAdd (TauCeti.ZMod.unitsTwoPowEquiv e x)).2.val := by
  unfold twoPowUnitLog5
  rfl

/-- Every unit `x : (ZMod (2 ^ r))ˣ` has `twoPowUnitLog5 r x < 2 ^ (r - 2)`. -/
theorem twoPowUnitLog5_lt {r : ℕ} (x : (ZMod (2 ^ r))ˣ) :
    twoPowUnitLog5 r x < 2 ^ (r - 2) := by
  rcases r with _ | _ | e
  · simp
  · simp
  · exact ZMod.val_lt _

/-- Canonical reconstruction `x = (-1) ^ s * unitFive ^ h` for every unit
`x : (ZMod (2 ^ r))ˣ`. -/
theorem eq_neg_one_pow_mul_unitFive_twoPowUnitLog5 {r : ℕ} (x : (ZMod (2 ^ r))ˣ) :
    x = (-1) ^ (twoPowUnitSign r x).val * ZMod.unitFive ^ twoPowUnitLog5 r x := by
  rcases r with _ | _ | e
  · have : Subsingleton (ZMod (2 ^ 0))ˣ := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  · have : Subsingleton (ZMod (2 ^ 1))ˣ := by rw [pow_one]; infer_instance
    exact Subsingleton.elim _ _
  · rw [twoPowUnitSign_add_two, twoPowUnitLog5_add_two]
    have h := (TauCeti.ZMod.unitsTwoPowEquiv e).symm_apply_apply x
    rw [← ofAdd_toAdd (TauCeti.ZMod.unitsTwoPowEquiv e x),
      TauCeti.ZMod.unitsTwoPowEquiv_symm_apply] at h
    exact h.symm

/-- For `3 ≤ r`, every unit `x : (ZMod (2 ^ r))ˣ` has a unique representation
`(-1) ^ j * unitFive ^ h` with `j : Fin 2` and `h < 2 ^ (r - 2)`. -/
theorem existsUnique_sign_pow_five_of_three_le {r : ℕ} (hr : 3 ≤ r) (x : (ZMod (2 ^ r))ˣ) :
    ∃! (p : Fin 2 × ℕ), p.2 < 2 ^ (r - 2) ∧ x = (-1) ^ p.1.val * ZMod.unitFive ^ p.2 := by
  refine ⟨(⟨(twoPowUnitSign r x).val, ZMod.val_lt _⟩, twoPowUnitLog5 r x),
    ⟨twoPowUnitLog5_lt x, eq_neg_one_pow_mul_unitFive_twoPowUnitLog5 x⟩, ?_⟩
  rintro ⟨j, h⟩ ⟨hh, hx⟩
  obtain ⟨e, rfl⟩ : ∃ e, r = e + 2 := ⟨r - 2, by omega⟩
  have hsub : e + 2 - 2 = e := by omega
  rw [hsub] at hh
  have h1 : (TauCeti.ZMod.unitsTwoPowEquiv e).symm
      (Multiplicative.ofAdd ((j.val : ZMod 2), (h : ZMod (2 ^ e)))) = x := by
    rw [TauCeti.ZMod.unitsTwoPowEquiv_symm_ofAdd_natCast, ← hx]
  have h2 := (MulEquiv.eq_symm_apply (TauCeti.ZMod.unitsTwoPowEquiv e)).mp h1.symm
  have h3 := congrArg Multiplicative.toAdd h2
  rw [toAdd_ofAdd] at h3
  ext
  · change j.val = (twoPowUnitSign (e + 2) x).val
    rw [twoPowUnitSign_add_two, h3, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  · change h = twoPowUnitLog5 (e + 2) x
    rw [twoPowUnitLog5_add_two, h3, ZMod.val_natCast, Nat.mod_eq_of_lt hh]

/-- For `1 ≤ r`, a natural number `x` represents a unit in `ZMod (2 ^ r)` if and only if `x` is
odd. -/
theorem isUnit_zmod_two_pow_iff_odd {r : ℕ} (hr : 1 ≤ r) (x : ℕ) :
    IsUnit (x : ZMod (2 ^ r)) ↔ Odd x := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
    Nat.prime_two.coprime_iff_not_dvd, Nat.two_dvd_ne_zero, Nat.odd_iff]

/-- For `3 ≤ r`, every odd natural number `x` has a unique representation
`(x : ZMod (2 ^ r)) = (-1) ^ j.val * 5 ^ h` with `j : Fin 2` and `h < 2 ^ (r - 2)`. -/
theorem existsUnique_sign_pow_five_of_odd {r : ℕ} (hr : 3 ≤ r) {x : ℕ} (hx : Odd x) :
    ∃! (p : Fin 2 × ℕ), p.2 < 2 ^ (r - 2) ∧ (x : ZMod (2 ^ r)) = (-1) ^ p.1.val * 5 ^ p.2 := by
  have hcop : Nat.Coprime x (2 ^ r) :=
    (ZMod.isUnit_iff_coprime x (2 ^ r)).mp ((isUnit_zmod_two_pow_iff_odd (by omega) x).mpr hx)
  set u : (ZMod (2 ^ r))ˣ := ZMod.unitOfCoprime x hcop
  have heq (p : Fin 2 × ℕ) :
      u = (-1) ^ p.1.val * ZMod.unitFive ^ p.2 ↔
        (x : ZMod (2 ^ r)) = (-1) ^ p.1.val * 5 ^ p.2 := by
    rw [Units.ext_iff, ZMod.coe_unitOfCoprime]
    push_cast
    rw [ZMod.coe_unitFive]
  obtain ⟨p, ⟨hp1, hp2⟩, huniq⟩ := existsUnique_sign_pow_five_of_three_le hr u
  exact ⟨p, ⟨hp1, (heq p).mp hp2⟩, fun q ⟨hq1, hq2⟩ ↦ huniq q ⟨hq1, (heq q).mpr hq2⟩⟩

/-- Negating a unit preserves `twoPowUnitLog5`. -/
@[simp]
theorem twoPowUnitLog5_neg {r : ℕ} (x : (ZMod (2 ^ r))ˣ) :
    twoPowUnitLog5 r (-x) = twoPowUnitLog5 r x := by
  rcases r with _ | _ | e
  · rfl
  · rfl
  · rw [twoPowUnitLog5_add_two, twoPowUnitLog5_add_two, neg_eq_neg_one_mul, map_mul,
      TauCeti.ZMod.unitsTwoPowEquiv_neg_one, toAdd_mul, toAdd_ofAdd,
      Prod.snd_add, zero_add]

/-- `twoPowUnitLog5` is additive modulo `2 ^ (r - 2)` under unit multiplication. -/
theorem twoPowUnitLog5_mul_mod {r : ℕ} (x y : (ZMod (2 ^ r))ˣ) :
    (twoPowUnitLog5 r (x * y) : ZMod (2 ^ (r - 2))) =
      twoPowUnitLog5 r x + twoPowUnitLog5 r y := by
  rcases r with _ | _ | e
  · simp only [twoPowUnitLog5_zero, Nat.cast_zero, add_zero]
  · change (0 : ZMod (2 ^ (0 + 1 - 2))) = 0 + 0
    rw [add_zero]
  · change (twoPowUnitLog5 (e + 2) (x * y) : ZMod (2 ^ e)) =
      twoPowUnitLog5 (e + 2) x + twoPowUnitLog5 (e + 2) y
    rw [twoPowUnitLog5_add_two, twoPowUnitLog5_add_two, twoPowUnitLog5_add_two, map_mul,
      toAdd_mul, Prod.snd_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]

/-- On `ZMod.unitFive ^ h` with `h < 2 ^ (r - 2)`, `twoPowUnitLog5` recovers `h`. -/
theorem twoPowUnitLog5_unitFive_pow {r h : ℕ} (hh : h < 2 ^ (r - 2)) :
    twoPowUnitLog5 r (ZMod.unitFive ^ h) = h := by
  rcases r with _ | _ | e
  · have hsub : 2 ^ (0 - 2) = 1 := rfl
    rw [hsub] at hh
    have : h = 0 := by omega
    subst this
    rfl
  · have hsub : 2 ^ (0 + 1 - 2) = 1 := rfl
    rw [hsub] at hh
    have : h = 0 := by omega
    subst this
    rfl
  · have hlt : h < 2 ^ e := by simpa using hh
    rw [twoPowUnitLog5_add_two, map_pow, TauCeti.ZMod.unitsTwoPowEquiv_five, toAdd_pow]
    change (h • ((0 : ZMod 2), (1 : ZMod (2 ^ e)))).2.val = h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- On `-ZMod.unitFive ^ h` with `h < 2 ^ (r - 2)`, `twoPowUnitLog5` recovers `h`. -/
theorem twoPowUnitLog5_neg_unitFive_pow {r h : ℕ} (hh : h < 2 ^ (r - 2)) :
    twoPowUnitLog5 r (-ZMod.unitFive ^ h) = h := by
  rw [twoPowUnitLog5_neg, twoPowUnitLog5_unitFive_pow hh]

/-- The unit `1` has `twoPowUnitSign = 0`. -/
@[simp]
theorem twoPowUnitSign_one_unit {r : ℕ} : twoPowUnitSign r 1 = 0 := by
  rcases r with _ | _ | e
  · rfl
  · rfl
  · rw [twoPowUnitSign_add_two, map_one, toAdd_one, Prod.fst_zero]

/-- The unit `1` has `twoPowUnitLog5 = 0`. -/
@[simp]
theorem twoPowUnitLog5_one_unit {r : ℕ} : twoPowUnitLog5 r 1 = 0 := by
  rcases r with _ | _ | e
  · rfl
  · rfl
  · rw [twoPowUnitLog5_add_two, map_one, toAdd_one, Prod.snd_zero, ZMod.val_zero]

/-- The unit `-1` has `twoPowUnitLog5 = 0`. -/
theorem twoPowUnitLog5_neg_one_unit {r : ℕ} : twoPowUnitLog5 r (-1) = 0 := by
  rw [twoPowUnitLog5_neg, twoPowUnitLog5_one_unit]

/-- `twoPowUnitSign` is additive under unit multiplication. -/
theorem twoPowUnitSign_mul {r : ℕ} (x y : (ZMod (2 ^ r))ˣ) :
    twoPowUnitSign r (x * y) = twoPowUnitSign r x + twoPowUnitSign r y := by
  rcases r with _ | _ | e
  · simp
  · simp
  · rw [twoPowUnitSign_add_two, twoPowUnitSign_add_two, twoPowUnitSign_add_two, map_mul,
      toAdd_mul, Prod.fst_add]

/-- For `2 ≤ r`, the unit `-1` has `twoPowUnitSign = 1`. -/
theorem twoPowUnitSign_neg_one_unit {r : ℕ} (hr : 2 ≤ r) :
    twoPowUnitSign r (-1) = 1 := by
  obtain ⟨e, rfl⟩ : ∃ e, r = e + 2 := ⟨r - 2, by omega⟩
  rw [twoPowUnitSign_add_two, TauCeti.ZMod.unitsTwoPowEquiv_neg_one, toAdd_ofAdd]

/-- For `2 ≤ r`, negating a unit flips its `twoPowUnitSign`. -/
theorem twoPowUnitSign_neg {r : ℕ} (hr : 2 ≤ r) (x : (ZMod (2 ^ r))ˣ) :
    twoPowUnitSign r (-x) = 1 + twoPowUnitSign r x := by
  rw [neg_eq_neg_one_mul, twoPowUnitSign_mul, twoPowUnitSign_neg_one_unit hr]

/-- Every power of `ZMod.unitFive` has `twoPowUnitSign = 0`. -/
@[simp]
theorem twoPowUnitSign_unitFive_pow {r : ℕ} (h : ℕ) :
    twoPowUnitSign r (ZMod.unitFive ^ h) = 0 := by
  rcases r with _ | _ | e
  · rfl
  · rfl
  · rw [twoPowUnitSign_add_two, map_pow, TauCeti.ZMod.unitsTwoPowEquiv_five, toAdd_pow]
    change (h • ((0 : ZMod 2), (1 : ZMod (2 ^ e)))).1 = 0
    simp

/-- For `3 ≤ r`, `twoPowUnitLog5 r ZMod.unitFive = 1`. -/
@[simp]
theorem twoPowUnitLog5_unitFive {r : ℕ} (hr : 3 ≤ r) :
    twoPowUnitLog5 r ZMod.unitFive = 1 := by
  have h1 : 1 < 2 ^ (r - 2) := Nat.one_lt_two_pow (by omega)
  simpa using twoPowUnitLog5_unitFive_pow (r := r) (h := 1) h1

/-- `twoPowUnitLog5` sends inverses to negatives modulo `2 ^ (r - 2)`. -/
theorem twoPowUnitLog5_inv_mod {r : ℕ} (x : (ZMod (2 ^ r))ˣ) :
    (twoPowUnitLog5 r x⁻¹ : ZMod (2 ^ (r - 2))) = -(twoPowUnitLog5 r x : ZMod (2 ^ (r - 2))) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← twoPowUnitLog5_mul_mod, inv_mul_cancel, twoPowUnitLog5_one_unit, Nat.cast_zero]

/-- `twoPowUnitLog5` is linear in natural-number exponents modulo `2 ^ (r - 2)`. -/
theorem twoPowUnitLog5_pow_mod {r : ℕ} (x : (ZMod (2 ^ r))ˣ) (k : ℕ) :
    (twoPowUnitLog5 r (x ^ k) : ZMod (2 ^ (r - 2))) = k * twoPowUnitLog5 r x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, twoPowUnitLog5_mul_mod, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Two units in `(ZMod (2 ^ r))ˣ` have the same `twoPowUnitLog5` if and only if they agree
up to sign. -/
theorem twoPowUnitLog5_eq_iff {r : ℕ} (x y : (ZMod (2 ^ r))ˣ) :
    twoPowUnitLog5 r x = twoPowUnitLog5 r y ↔ x = y ∨ x = -y := by
  constructor
  · intro hlog
    have hx := eq_neg_one_pow_mul_unitFive_twoPowUnitLog5 x
    have hy := eq_neg_one_pow_mul_unitFive_twoPowUnitLog5 y
    rw [hlog] at hx
    set h := twoPowUnitLog5 r y
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (twoPowUnitSign r x) with hsx | hsx <;>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (twoPowUnitSign r y) with hsy | hsy
    · left
      rw [hx, hy, hsx, hsy]
    · right
      rw [hx, hy, hsx, hsy, ZMod.val_zero, ZMod.val_one'' (by decide)]
      simp
    · right
      rw [hx, hy, hsx, hsy, ZMod.val_zero, ZMod.val_one'' (by decide)]
      simp
    · left
      rw [hx, hy, hsx, hsy]
  · rintro (rfl | rfl)
    · rfl
    · exact twoPowUnitLog5_neg y

end CanonicalRepresentation

end Papers.arxiv_2304_03988
