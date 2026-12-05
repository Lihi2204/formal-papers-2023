module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Parekh, Paavan Parekh, Sourav Deb,
   Manish K Gupta, "On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$",
   arXiv:2310.11768 (v2), https://arxiv.org/abs/2310.11768v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11768.PrimeResidues
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Power Residue Classes and Multiplicative Counting Modulo Prime Powers

Extends `PrimeResidues.lean` to $\mathbb{Z}_{p^m}$ and $\mathbb{Z}_n$ via CRT: $k$-th power
residue fibers/classes, quadratic/cubic/sixth counts, zero fibers, and $\mathbb{Z}_{25}$,
$\mathbb{Z}_{3125}$ examples.

## Source correspondence (`main-25July.tex`, `arXiv:2310.11768v2`)

- Example  & Tables – (`357-428`):
  `powerResidueSet_two_25_zero`, `zmod25_qr_table`, `forall_mem_natCard_powerResidueSet_two_25`,
  `card_filter_ne_zero_and_isSquare_25`, `natCard_powerResidueClass_two_5_2_one`,
  `natCard_powerResidueClass_two_5_5_one`..`three`,
  `natCard_powerResidueSet_two_3125_class_one`..`three`, `card_filter_isSquare_3125`.
- Lemma  (`509-524`): `natCard_powerResidueSet_zero_prime_pow`, `_two_`,
  `_three_`, `natCard_powerResidueSet_zmod_prod`,
  `natCard_powerResidueSet_zmod_eq_prod_primeFactors`.
- Theorem  QR/CR corollaries (`549-554`):
  `natCard_powerResidueSet_two_of_mem_class`, `card_filter_sq_prime_pow_class`,
  `natCard_powerResidueSet_three_of_mod_three_eq_two`, `_one`.
- Lemma  QR/CR/6th-residue specializations (`557-575`):
  `card_filter_isSquare_prime_pow`, `_div`,
  `card_filter_isPowerResidue_three_prime_pow_of_mod_three_eq_two`, `_one`,
  `isSquare_and_isPowerResidue_three_iff_six_prime_pow`,
  `card_filter_isSquare_and_cube_prime_pow_of_mod_three_eq_two`, `_one`,
  `natCard_powerResidueSet_six_of_mod_three_eq_two`, `_one`.
-/

public section

namespace Papers.arxiv_2310_11768

open Finset

section PrimePowerValuationAndUnit

private lemma pow_multiplicity_dvd (p n : ℕ) : p ^ padicValNat p n ∣ n :=
  ⟨n.divMaxPow p, (Nat.divMaxPow_mul_pow_padicValNat p n).symm.trans (mul_comm _ _)⟩
private lemma isUnit_of_pow_eq_isUnit {R : Type*} [CommMonoid R] {k : ℕ} (hk : 0 < k)
    {x u : R} (hx : x ^ k = u) (hu : IsUnit u) : IsUnit x := by
  rw [← Nat.sub_add_cancel hk, pow_succ'] at hx; exact isUnit_of_mul_isUnit_left (hx ▸ hu)
private lemma padicValNat_lt_of_ne_zero {p m : ℕ} (hp : p.Prime) {u : ZMod (p ^ m)}
    (hu : u ≠ 0) : padicValNat p u.val < m := by
  have : Fact p.Prime := ⟨hp⟩
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt (Nat.le_of_dvd
    (Nat.pos_of_ne_zero ((ZMod.val_eq_zero u).not.mpr hu)) (pow_multiplicity_dvd p u.val))
    (ZMod.val_lt u))
private lemma mul_modEq_mul_iff {c a b d : ℕ} (hc : c ≠ 0) :
    c * a ≡ c * b [MOD c * d] ↔ a ≡ b [MOD d] := by
  simp [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hc)]
private lemma mul_pow_val_div_of_lt {p m v q : ℕ} (hp : p.Prime) (hvm : v ≤ m)
    (hq : q < p ^ (m - v)) : ((p ^ v * q : ℕ) : ZMod (p ^ m)).val = p ^ v * q ∧
      ((p ^ v * q : ℕ) : ZMod (p ^ m)).val / p ^ v = q := by
  have hval := ZMod.val_natCast_of_lt (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hq
    (pow_pos hp.pos v)) (by rw [← pow_add, Nat.add_sub_of_le hvm]))
  exact ⟨hval, by rw [hval, Nat.mul_div_right _ (pow_pos hp.pos v)]⟩

private lemma padicValNat_pow_eq_of_pow_eq {p m k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {u x : ZMod (p ^ m)} (hu : u ≠ 0) (hx : x ^ k = u) :
    x ≠ 0 ∧ k * padicValNat p x.val = padicValNat p u.val := by
  have : Fact p.Prime := ⟨hp⟩
  have hx0 : x ≠ 0 := fun h => hu (by simpa [h, zero_pow hk.ne'] using hx.symm)
  have hmod : x.val ^ k ≡ u.val [MOD p ^ (padicValNat p u.val + 1)] := by
    refine Nat.ModEq.of_dvd (Nat.pow_dvd_pow p (padicValNat_lt_of_ne_zero hp hu)) ?_
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; simp [hx]
  have h1 := ((hmod.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _))).dvd_iff (dvd_refl _)).mpr
    (pow_multiplicity_dvd p u.val)
  have h2 : ¬ p ^ (padicValNat p u.val + 1) ∣ x.val ^ k := by
    rw [hmod.dvd_iff (dvd_refl _), Nat.padicValNat_def]
    exact pow_succ_multiplicity_not_dvd ((ZMod.val_eq_zero u).not.mpr hu)
  rw [multiplicity_dvd_iff_le (pow_ne_zero k ((ZMod.val_eq_zero x).not.mpr hx0)),
    Nat.multiplicity_pow, ← Nat.padicValNat_def] at h1 h2
  exact ⟨hx0, by omega⟩
/-- If `u ≠ 0` is a $k$-th power residue (`0 < k`) in `ZMod (p ^ m)`, `k ∣ padicValNat p u.val`. -/
theorem dvd_padicValNat_of_isPowerResidue_prime_pow {p m k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {u : ZMod (p ^ m)} (hu : u ≠ 0) (hres : isPowerResidue k (p ^ m) u) :
    k ∣ padicValNat p u.val := by
  obtain ⟨x, hx⟩ := isPowerResidue_iff.mp hres
  exact ⟨padicValNat p x.val, (padicValNat_pow_eq_of_pow_eq hp hk hu hx).2.symm⟩
private lemma isUnit_div_pow_padicValNat {p m v : ℕ} (hp : p.Prime) {u : ZMod (p ^ m)}
    (hu : u ≠ 0) (hv : padicValNat p u.val = v) :
    IsUnit ((u.val / p ^ v : ℕ) : ZMod (p ^ (m - v))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ u.val / p ^ v := fun hd => pow_succ_multiplicity_not_dvd
    ((ZMod.val_eq_zero u).not.mpr hu) (Nat.padicValNat_def (p := p) (n := u.val) ▸ hv ▸
      ((pow_succ p v).symm ▸ (mul_dvd_mul_left _ hd).trans
        (by rw [Nat.mul_div_cancel' (hv ▸ pow_multiplicity_dvd p u.val)])))
  exact (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _)
private lemma unit_lift_props {p m v : ℕ} (hp : p.Prime) (hvm : v < m)
    (y : (ZMod (p ^ (m - v)))ˣ) :
    let u : ZMod (p ^ m) := ((p ^ v * (y : ZMod (p ^ (m - v))).val : ℕ) : ZMod (p ^ m))
    u ≠ 0 ∧ u.val = p ^ v * (y : ZMod (p ^ (m - v))).val ∧ padicValNat p u.val = v ∧
      u.val / p ^ v = (y : ZMod (p ^ (m - v))).val := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime (y : ZMod (p ^ (m - v))).val (p ^ (m - v)) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  have hndvd : ¬ p ∣ (y : ZMod (p ^ (m - v))).val := fun h =>
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h (dvd_pow_self p (by omega)))
  have hpos : 0 < (y : ZMod (p ^ (m - v))).val := Nat.pos_of_ne_zero fun h => hndvd (h ▸ dvd_zero p)
  obtain ⟨hval, hdiv⟩ := mul_pow_val_div_of_lt hp hvm.le (ZMod.val_lt _)
  refine ⟨fun h0 => Nat.mul_ne_zero (pow_ne_zero v hp.ne_zero) hpos.ne'
    (by rw [← hval, h0, ZMod.val_zero]), hval, ?_, hdiv⟩
  rw [hval, Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hpos.ne' v,
    multiplicity_eq_zero_of_not_dvd hndvd, zero_add]

private noncomputable def powerResidueUnitEquiv {p m k r : ℕ} (hp : p.Prime) (hk : 0 < k)
    {u : ZMod (p ^ m)} (hu : u ≠ 0) (hr : padicValNat p u.val = k * r) :
    powerResidueSet k (p ^ m) u ≃
      { y : (ZMod (p ^ (m - k * r)))ˣ // (y : ZMod (p ^ (m - k * r))) ^ k =
        ((u.val / p ^ (k * r) : ℕ) : ZMod (p ^ (m - k * r))) } × Fin (p ^ ((k - 1) * r)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hv_lt : k * r < m := hr ▸ padicValNat_lt_of_ne_zero hp hu
  have hrm : r ≤ m := le_trans (Nat.le_mul_of_pos_left r hk) hv_lt.le
  let t := m - k * r; let u₀ := u.val / p ^ (k * r)
  have hu_eq : p ^ (k * r) * u₀ = u.val := Nat.mul_div_cancel' (hr ▸ pow_multiplicity_dvd p u.val)
  have hm_split : p ^ m = p ^ (k * r) * p ^ t := by rw [← pow_add, Nat.add_sub_of_le hv_lt.le]
  have hmr_split : p ^ (m - r) = p ^ t * p ^ ((k - 1) * r) := by
    rw [← pow_add]; congr 1
    have hkr : r + (k - 1) * r = k * r := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, Nat.succ_mul, add_comm]
    omega
  have hm_r_split : p ^ m = p ^ r * p ^ (m - r) := by rw [← pow_add, Nat.add_sub_of_le hrm]
  have x_dvd : ∀ x : powerResidueSet k (p ^ m) u, p ^ r ∣ x.1.val := fun x =>
    (Nat.eq_of_mul_eq_mul_left hk ((padicValNat_pow_eq_of_pow_eq hp hk hu
      (mem_powerResidueSet.mp x.2)).2.trans hr)) ▸ pow_multiplicity_dvd p x.1.val
  have lt_mr : ∀ {a b}, a < p ^ t → b < p ^ ((k - 1) * r) → a + p ^ t * b < p ^ (m - r) :=
    fun ha hb => hmr_split ▸ lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left _ hb)
  refine {
    toFun := fun x => by
      let x₀ := x.1.val / p ^ r
      have hx_eq : p ^ r * x₀ = x.1.val := Nat.mul_div_cancel' (x_dvd x)
      have hx₀_lt : x₀ < p ^ (m - r) :=
        Nat.lt_of_mul_lt_mul_left (by rw [hx_eq, ← hm_r_split]; exact ZMod.val_lt x.1)
      have hx₀_pow : (x₀ : ZMod (p ^ t)) ^ k = (u₀ : ZMod (p ^ t)) := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
        refine (mul_modEq_mul_iff (pow_ne_zero (k * r) hp.ne_zero)).mp ?_
        rw [hu_eq, ← hm_split, show p ^ (k * r) * x₀ ^ k = x.1.val ^ k by
          rw [← hx_eq, mul_pow, ← pow_mul, mul_comm r k], ← ZMod.natCast_eq_natCast_iff]
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact mem_powerResidueSet.mp x.2
      exact (⟨(isUnit_of_pow_eq_isUnit hk hx₀_pow (isUnit_div_pow_padicValNat hp hu hr)).unit,
        by simpa using hx₀_pow⟩, ⟨x₀ / p ^ t, Nat.div_lt_of_lt_mul (hx₀_lt.trans_eq hmr_split)⟩)
    invFun := fun ⟨y, q⟩ => by
      let x₀ := (y.1 : ZMod (p ^ t)).val + p ^ t * q.1
      have hx₀_mod : x₀ ^ k ≡ u₀ [MOD p ^ t] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]; simpa [x₀] using y.2
      refine ⟨((p ^ r * x₀ : ℕ) : ZMod (p ^ m)), ?_⟩
      rw [mem_powerResidueSet, ← Nat.cast_pow, ← ZMod.natCast_zmod_val u,
        ZMod.natCast_eq_natCast_iff, mul_pow, ← pow_mul, mul_comm r k, ← hu_eq, hm_split]
      exact (mul_modEq_mul_iff (pow_ne_zero (k * r) hp.ne_zero)).mpr hx₀_mod
    left_inv := fun x => Subtype.ext <| by
      dsimp only; rw [IsUnit.unit_spec, ZMod.val_natCast (n := p ^ t) _, Nat.mod_add_div,
        Nat.mul_div_cancel' (x_dvd x), ZMod.natCast_zmod_val]
    right_inv := fun ⟨y, q⟩ => by
      dsimp only; let x₀ := (y.1 : ZMod (p ^ t)).val + p ^ t * q.1
      have hdiv : ((p ^ r * x₀ : ℕ) : ZMod (p ^ m)).val / p ^ r = x₀ := by
        have hlt := Nat.mul_lt_mul_of_pos_left
          (lt_mr (ZMod.val_lt (y.1 : ZMod (p ^ t))) q.2) (pow_pos hp.pos r)
        rw [ZMod.val_natCast_of_lt (hlt.trans_eq hm_r_split.symm),
          Nat.mul_div_right _ (pow_pos hp.pos r)]
      refine Prod.ext (Subtype.ext (Units.ext ?_)) (Fin.ext ?_)
      · rw [IsUnit.unit_spec]
        change (((((p ^ r * x₀ : ℕ) : ZMod (p ^ m)).val / p ^ r : ℕ) : ZMod (p ^ t))) = _
        rw [hdiv]; simp [x₀]
      · change (((p ^ r * x₀ : ℕ) : ZMod (p ^ m)).val / p ^ r) / p ^ t = q.1
        rw [hdiv, Nat.add_mul_div_left _ _ (pow_pos hp.pos t),
          Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] }

/-- Characterization of nonzero $k$-th power residues in `ZMod (p ^ m)`. -/
theorem isPowerResidue_prime_pow_iff {p m k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {u : ZMod (p ^ m)} (hu : u ≠ 0) :
    isPowerResidue k (p ^ m) u ↔ k ∣ padicValNat p u.val ∧
      isPowerResidue k (p ^ (m - padicValNat p u.val))
        ((u.val / p ^ padicValNat p u.val : ℕ) : ZMod (p ^ (m - padicValNat p u.val))) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hres => ?_, fun ⟨⟨r, hr⟩, hx_res⟩ => ?_⟩
  · obtain ⟨r, hr⟩ := dvd_padicValNat_of_isPowerResidue_prime_pow hp hk hu hres
    obtain ⟨x, hx⟩ := isPowerResidue_iff.mp hres; rw [hr]
    let y := (powerResidueUnitEquiv hp hk hu hr ⟨x, mem_powerResidueSet.mpr hx⟩).1
    exact ⟨⟨r, rfl⟩, isPowerResidue_iff.mpr ⟨(y.1 : ZMod (p ^ (m - k * r))), y.2⟩⟩
  · rw [hr] at hx_res; obtain ⟨x, hx⟩ := isPowerResidue_iff.mp hx_res
    let z := (powerResidueUnitEquiv hp hk hu hr).symm (⟨(isUnit_of_pow_eq_isUnit hk hx
      (isUnit_div_pow_padicValNat hp hu hr)).unit, by simpa using hx⟩, ⟨0, pow_pos hp.pos _⟩)
    exact isPowerResidue_iff.mpr ⟨z.1, mem_powerResidueSet.mp z.2⟩

/-- Over any prime power `ZMod (p ^ m)`, `u` is a square and a cube iff it is a sixth power. -/
theorem isSquare_and_isPowerResidue_three_iff_six_prime_pow {p m : ℕ} (hp : p.Prime)
    (u : ZMod (p ^ m)) :
    (IsSquare u ∧ isPowerResidue 3 (p ^ m) u) ↔ isPowerResidue 6 (p ^ m) u := by
  refine ⟨fun ⟨hsq, h3⟩ => ?_, fun h6 => ?_⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · exact isPowerResidue_zero_of_pos (by decide) (p ^ m)
    · have h2 := isPowerResidue_two_iff_isSquare.mpr hsq
      rw [isPowerResidue_prime_pow_iff hp (by decide) hu] at h2 h3 ⊢
      obtain ⟨x2, hx2⟩ := isPowerResidue_iff.mp h2.2
      obtain ⟨x3, hx3⟩ := isPowerResidue_iff.mp h3.2
      have hu₀ := isUnit_div_pow_padicValNat hp hu rfl
      let y2 := (isUnit_of_pow_eq_isUnit (by decide) hx2 hu₀).unit
      let y3 := (isUnit_of_pow_eq_isUnit (by decide) hx3 hu₀).unit
      have hy6 : (y2 * y3⁻¹) ^ 6 = hu₀.unit := by
        rw [mul_pow, inv_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul,
          show y2 ^ 2 = hu₀.unit from Units.ext (by simpa [y2] using hx2),
          show (2 * 3 : ℕ) = 3 * 2 from rfl, pow_mul,
          show y3 ^ 3 = hu₀.unit from Units.ext (by simpa [y3] using hx3)]
        group
      exact ⟨by omega, isPowerResidue_iff.mpr ⟨((y2 * y3⁻¹ : _) : ZMod (p ^ _)),
        by simpa using congrArg Units.val hy6⟩⟩
  · obtain ⟨x, rfl⟩ := isPowerResidue_iff.mp h6
    exact ⟨⟨x ^ 3, by ring⟩, isPowerResidue_iff.mpr ⟨x ^ 2, by ring⟩⟩

end PrimePowerValuationAndUnit

section GeneralPrimePowerFibersAndCounts

/-- Class `[i]` ($1 \le i$) of nonzero $k$-th power residues in `ZMod (p ^ m)`. -/
def powerResidueClass (k p m i : ℕ) : Set (ZMod (p ^ m)) :=
  {u : ZMod (p ^ m) |
    1 ≤ i ∧ u ≠ 0 ∧ isPowerResidue k (p ^ m) u ∧ padicValNat p u.val = k * (i - 1)}
/-- Unfolding formula for `powerResidueClass`. -/
theorem powerResidueClass_def (k p m i : ℕ) : powerResidueClass k p m i = {u : ZMod (p ^ m) |
    1 ≤ i ∧ u ≠ 0 ∧ isPowerResidue k (p ^ m) u ∧ padicValNat p u.val = k * (i - 1)} := by rfl
/-- Membership characterization for `powerResidueClass`. -/
@[simp, grind =]
theorem mem_powerResidueClass {k p m i : ℕ} {u : ZMod (p ^ m)} : u ∈ powerResidueClass k p m i ↔
    1 ≤ i ∧ u ≠ 0 ∧ isPowerResidue k (p ^ m) u ∧ padicValNat p u.val = k * (i - 1) := by rfl

private lemma mul_lt_of_le_sub_div {m k r : ℕ} (hm : 1 ≤ m) (hr : r ≤ (m - 1) / k) :
    k * r < m := by have := Nat.mul_le_mul_left k hr; have := Nat.mul_div_le (m - 1) k; omega
private lemma card_units_prime_pow {p t : ℕ} (hp : p.Prime) :
    Nat.card (ZMod (p ^ t))ˣ = Nat.totient (p ^ t) := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
private lemma card_powMonoidHom_ker_units_prime_pow {p t k : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hpk : ¬ p ∣ k) :
    Nat.card (powMonoidHom k : (ZMod (p ^ t))ˣ →* (ZMod (p ^ t))ˣ).ker = Nat.gcd k (p - 1) := by
  have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk
  by_cases hp2 : p = 2
  · subst hp2
    have hcop_c : Nat.Coprime k (Nat.card (ZMod (2 ^ t))ˣ) := by
      rw [card_units_prime_pow hp, Nat.totient_prime_pow hp ht]; simpa using hcop.symm.pow_right _
    simp [((Subgroup.eq_bot_iff_forall _).mpr fun g hg => orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one (hcop_c ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one
        (by simpa using hg)) (orderOf_dvd_natCard g))) :
      (powMonoidHom k : (ZMod (2 ^ t))ˣ →* (ZMod (2 ^ t))ˣ).ker = ⊥)]
  · have : IsCyclic (ZMod (p ^ t))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 t
    rw [IsCyclic.card_powMonoidHom_ker, card_units_prime_pow hp, Nat.totient_prime_pow hp ht,
      Nat.gcd_comm, (hcop.pow_left _).gcd_mul_left_cancel_right]
private lemma card_ker_mul_range_units_prime_pow {p t k : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hpk : ¬ p ∣ k) :
    Nat.gcd k (p - 1) * Nat.card (powMonoidHom k : (ZMod (p ^ t))ˣ →* (ZMod (p ^ t))ˣ).range =
      Nat.totient (p ^ t) := by
  let f : (ZMod (p ^ t))ˣ →* (ZMod (p ^ t))ˣ := powMonoidHom k
  have hmul : Nat.card f.ker * Nat.card f.range = Nat.card (ZMod (p ^ t))ˣ := by
    rw [← Subgroup.index_ker f]; exact Subgroup.card_mul_index f.ker
  rwa [card_powMonoidHom_ker_units_prime_pow hp ht hpk, card_units_prime_pow hp] at hmul
private lemma sum_div_of_forall_dvd {ι : Type*} (s : Finset ι) (f : ι → ℕ) {d : ℕ}
    (hd : 0 < d) (hdvd : ∀ i ∈ s, d ∣ f i) : ∑ i ∈ s, f i / d = (∑ i ∈ s, f i) / d :=
  (Nat.div_eq_of_eq_mul_right hd (by rw [Finset.mul_sum]; exact
    (Finset.sum_congr rfl fun i hi => Nat.mul_div_cancel' (hdvd i hi)).symm)).symm

/-- Exact fiber size of a nonzero $k$-th power residue `u : ZMod (p ^ m)` (`p ∤ k`). -/
theorem natCard_powerResidueSet_prime_pow {p m k r : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hpk : ¬ p ∣ k) {u : ZMod (p ^ m)} (hu : u ≠ 0) (hres : isPowerResidue k (p ^ m) u)
    (hr : padicValNat p u.val = k * r) :
    Nat.card (powerResidueSet k (p ^ m) u) = Nat.gcd k (p - 1) * p ^ ((k - 1) * r) := by
  have hv_lt : k * r < m := hr ▸ padicValNat_lt_of_ne_zero hp hu
  let e := powerResidueUnitEquiv hp hk hu hr; obtain ⟨x₀, hx₀⟩ := isPowerResidue_iff.mp hres
  let y₀ := (e ⟨x₀, mem_powerResidueSet.mpr hx₀⟩).1.1
  have hy₀ := (e ⟨x₀, mem_powerResidueSet.mpr hx₀⟩).1.2
  let eker : { y : (ZMod (p ^ (m - k * r)))ˣ // (y : ZMod (p ^ (m - k * r))) ^ k =
        ((u.val / p ^ (k * r) : ℕ) : ZMod (p ^ (m - k * r))) } ≃
      (powMonoidHom k : (ZMod (p ^ (m - k * r)))ˣ →* (ZMod (p ^ (m - k * r)))ˣ).ker :=
    { toFun := fun y => ⟨y.1 * y₀⁻¹, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow,
          show y.1 ^ k = y₀ ^ k from Units.ext (by simpa using y.2.trans hy₀.symm), mul_inv_cancel]⟩
      invFun := fun z => ⟨z.1 * y₀, by
        have hz : (z.1 ^ k : (ZMod (p ^ (m - k * r)))ˣ) = 1 := MonoidHom.mem_ker.mp z.2
        simpa [Units.val_mul, mul_pow, ← Units.val_pow_eq_pow_val, hz] using hy₀⟩
      left_inv := fun _ => Subtype.ext (by simp)
      right_inv := fun _ => Subtype.ext (by simp) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_congr eker,
    card_powMonoidHom_ker_units_prime_pow hp (by omega) hpk]
/-- `Finset` cardinality form of `natCard_powerResidueSet_prime_pow`. -/
theorem card_filter_pow_prime_pow {p m k r : ℕ} [Fact p.Prime] (hk : 0 < k) (hpk : ¬ p ∣ k)
    {u : ZMod (p ^ m)} (hu : u ≠ 0) (hres : isPowerResidue k (p ^ m) u)
    (hr : padicValNat p u.val = k * r) :
    #{x : ZMod (p ^ m) | x ^ k = u} = Nat.gcd k (p - 1) * p ^ ((k - 1) * r) := by
  rw [← natCard_powerResidueSet_eq_card_filter,
    natCard_powerResidueSet_prime_pow Fact.out hk hpk hu hres hr]

/-- Exact size of the valuation stratum for `r ≤ (m - 1) / k` when `p ∤ k`. -/
theorem card_filter_powerResidueClass_val {p m k r : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hk : 0 < k)
    (hpk : ¬ p ∣ k) (hr : r ≤ (m - 1) / k) :
    #{u : ZMod (p ^ m) | u ≠ 0 ∧ isPowerResidue k (p ^ m) u ∧ padicValNat p u.val = k * r} =
      Nat.totient (p ^ (m - k * r)) / Nat.gcd k (p - 1) := by
  have hp : p.Prime := Fact.out; have hkr := mul_lt_of_le_sub_div hm hr
  let t := m - k * r; let f : (ZMod (p ^ t))ˣ →* (ZMod (p ^ t))ˣ := powMonoidHom k
  let e : {u : ZMod (p ^ m) //
      u ≠ 0 ∧ isPowerResidue k (p ^ m) u ∧ padicValNat p u.val = k * r} ≃ f.range :=
    { toFun := fun u => ⟨(isUnit_div_pow_padicValNat hp u.2.1 u.2.2.2).unit, by
        have hpr := u.2.2.1; rw [isPowerResidue_prime_pow_iff hp hk u.2.1, u.2.2.2] at hpr
        obtain ⟨y, hy⟩ := isPowerResidue_iff.mp hpr.2
        exact ⟨(isUnit_of_pow_eq_isUnit hk hy
          (isUnit_div_pow_padicValNat hp u.2.1 u.2.2.2)).unit, Units.ext (by simpa [f] using hy)⟩⟩
      invFun := fun v => by
        obtain ⟨hu_ne, _, hpadic, hdiv⟩ := unit_lift_props hp hkr v.1
        refine ⟨_, hu_ne, (isPowerResidue_prime_pow_iff hp hk hu_ne).mpr ?_, hpadic⟩
        rw [hpadic, hdiv]; obtain ⟨y, hy⟩ := v.2
        exact ⟨⟨r, rfl⟩, isPowerResidue_iff.mpr
          ⟨(y : ZMod (p ^ t)), by simpa [f] using congrArg Units.val hy⟩⟩
      left_inv := fun u => Subtype.ext <| by
        have hdvd : p ^ (k * r) ∣ u.1.val := by
          have h := pow_multiplicity_dvd p u.1.val; rwa [u.2.2.2] at h
        have hlt : u.1.val / p ^ (k * r) < p ^ t := Nat.lt_of_mul_lt_mul_left <| by
          rw [Nat.mul_div_cancel' hdvd, ← pow_add, Nat.add_sub_of_le hkr.le]; exact ZMod.val_lt u.1
        simp [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hdvd]
      right_inv := fun v => Subtype.ext (Units.ext <| by
        dsimp only; rw [IsUnit.unit_spec, (unit_lift_props hp hkr v.1).2.2.2]; simp) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact (Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_left _ hk)
    (card_ker_mul_range_units_prime_pow hp (by omega) hpk).symm).symm

/-- Exact size of class `[i]` (`1 ≤ i ≤ (m - 1) / k + 1`) of nonzero $k$-th power residues. -/
theorem natCard_powerResidueClass {p m k i : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hk : 0 < k)
    (hpk : ¬ p ∣ k) (hi1 : 1 ≤ i) (hi2 : i ≤ (m - 1) / k + 1) :
    Nat.card (powerResidueClass k p m i) =
      Nat.totient (p ^ (m - k * (i - 1))) / Nat.gcd k (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let hsub : {u : ZMod (p ^ m) // u ∈ powerResidueClass k p m i} ≃ {u : ZMod (p ^ m) //
      u ≠ 0 ∧ isPowerResidue k (p ^ m) u ∧ padicValNat p u.val = k * (i - 1)} :=
    Equiv.subtypeEquivRight fun _ => by simp [mem_powerResidueClass, hi1]
  rw [Nat.card_congr hsub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_powerResidueClass_val hm hk hpk (by omega)
/-- Expanded totient form for the size of class `[i]` of nonzero $k$-th power residues. -/
theorem natCard_powerResidueClass_eq_mul {p m k i : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hk : 0 < k)
    (hpk : ¬ p ∣ k) (hi1 : 1 ≤ i) (hi2 : i ≤ (m - 1) / k + 1) :
    Nat.card (powerResidueClass k p m i) =
      (p - 1) * p ^ (m - k * (i - 1) - 1) / Nat.gcd k (p - 1) := by
  have hlt := mul_lt_of_le_sub_div hm (show i - 1 ≤ (m - 1) / k by omega)
  rw [natCard_powerResidueClass hp hm hk hpk hi1 hi2, Nat.totient_prime_pow hp (by omega), mul_comm]
/-- Nonemptiness of class `[i]` for `1 ≤ i ≤ (m - 1) / k + 1` when `p ∤ k`. -/
theorem nonempty_powerResidueClass {p m k i : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hk : 0 < k)
    (hpk : ¬ p ∣ k) (hi1 : 1 ≤ i) (hi2 : i ≤ (m - 1) / k + 1) :
    (powerResidueClass k p m i).Nonempty := by
  have hlt := mul_lt_of_le_sub_div hm (show i - 1 ≤ (m - 1) / k by omega)
  refine Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp ?_).1
  rw [natCard_powerResidueClass hp hm hk hpk hi1 hi2]
  exact Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp.pos _))
    ⟨_, (card_ker_mul_range_units_prime_pow hp (by omega) hpk).symm⟩) (Nat.gcd_pos_of_pos_left _ hk)

/-- Total number of $k$-th power residues in `ZMod (p ^ m)` (`1 ≤ m`, `0 < k`, `p ∤ k`). -/
theorem card_filter_isPowerResidue_prime_pow {p m k : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hk : 0 < k)
    (hpk : ¬ p ∣ k) :
    #{u : ZMod (p ^ m) | isPowerResidue k (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / k),
        Nat.totient (p ^ (m - k * i)) / Nat.gcd k (p - 1)) + 1 := by
  have hp : p.Prime := Fact.out
  let S : Finset (ZMod (p ^ m)) := {u : ZMod (p ^ m) | u ≠ 0 ∧ isPowerResidue k (p ^ m) u}
  have hins : ({u : ZMod (p ^ m) | isPowerResidue k (p ^ m) u} : Finset (ZMod (p ^ m))) =
      insert 0 S := by
    ext u; rcases eq_or_ne u 0 with rfl | hu <;> simp [S, isPowerResidue_zero_of_pos hk, *]
  have hmaps : (S : Set (ZMod (p ^ m))).MapsTo (fun u => padicValNat p u.val / k)
      (Finset.Icc 0 ((m - 1) / k)) := fun u hu => by
    simp only [mem_coe, mem_filter, mem_univ, true_and, S] at hu
    have := padicValNat_lt_of_ne_zero hp hu.1
    exact mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩)
  have hfib : ∀ r ∈ Finset.Icc 0 ((m - 1) / k), #{u ∈ S | padicValNat p u.val / k = r} =
      Nat.totient (p ^ (m - k * r)) / Nat.gcd k (p - 1) := fun r hr => by
    rw [← card_filter_powerResidueClass_val hm hk hpk (Finset.mem_Icc.mp hr).2]
    congr 1; ext u; simp only [mem_filter, mem_univ, true_and, S]
    exact ⟨fun ⟨⟨hu, hres⟩, hd⟩ => let ⟨s, hs⟩ :=
        dvd_padicValNat_of_isPowerResidue_prime_pow hp hk hu hres
      ⟨hu, hres, by rw [hs, Nat.mul_div_right _ hk] at hd; rw [hs, hd]⟩,
      fun ⟨hu, hres, hv⟩ => ⟨⟨hu, hres⟩, by rw [hv, Nat.mul_div_right _ hk]⟩⟩
  rw [hins, Finset.card_insert_of_notMem (by simp [S]),
    Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib]
/-- Outside-division form of `card_filter_isPowerResidue_prime_pow`. -/
theorem card_filter_isPowerResidue_prime_pow_div {p m k : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hk : 0 < k) (hpk : ¬ p ∣ k) :
    #{u : ZMod (p ^ m) | isPowerResidue k (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / k), Nat.totient (p ^ (m - k * i))) / Nat.gcd k (p - 1) +
        1 := by
  rw [card_filter_isPowerResidue_prime_pow hm hk hpk]; congr 1
  refine sum_div_of_forall_dvd _ _ (Nat.gcd_pos_of_pos_left _ hk) fun i hi => ?_
  have hlt := mul_lt_of_le_sub_div hm (Finset.mem_Icc.mp hi).2
  exact ⟨_, (card_ker_mul_range_units_prime_pow Fact.out (by omega) hpk).symm⟩
/-- `Nat.card` form of `card_filter_isPowerResidue_prime_pow`. -/
theorem natCard_isPowerResidue_prime_pow {p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hk : 0 < k)
    (hpk : ¬ p ∣ k) :
    Nat.card {u : ZMod (p ^ m) // isPowerResidue k (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / k),
        Nat.totient (p ^ (m - k * i)) / Nat.gcd k (p - 1)) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter_isPowerResidue_prime_pow hm hk hpk]

end GeneralPrimePowerFibersAndCounts

section QuadraticCubicSixthPrimePower

private lemma not_dvd_two_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
private lemma gcd_two_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Nat.gcd 2 (p - 1) = 2 :=
  Nat.gcd_eq_left (by have := hp.eq_two_or_odd.resolve_left hp2; omega)
private lemma not_dvd_three_of_ne_zero {p : ℕ} (hp : p.Prime) (hp3 : p % 3 ≠ 0) : ¬ p ∣ 3 :=
  fun h => hp3 (by rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h])
private lemma not_dvd_six_of_ne_two_mod_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 ≠ 0) : ¬ p ∣ 6 := fun h =>
  (hp.dvd_mul.mp h).elim (not_dvd_two_of_ne_two hp hp2) (not_dvd_three_of_ne_zero hp hp3)
private lemma gcd_six_sub_one_of_eq_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) : Nat.gcd 6 (p - 1) = 2 := by
  have := hp.eq_two_or_odd.resolve_left hp2; rw [Nat.gcd_rec, show (p - 1) % 6 = 4 by omega]; decide
private lemma gcd_six_eq_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ¬ p ∣ 6 ∧ Nat.gcd 6 (p - 1) = 6 := by
  have hp2 : p ≠ 2 := by rintro rfl; simp at hp3
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  exact ⟨not_dvd_six_of_ne_two_mod_three hp hp2 (by omega), Nat.gcd_eq_left (by omega)⟩
private lemma card_filter_eq_of_iff {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) : #{x : α | P x} = #{x : α | Q x} :=
  Finset.card_bij (fun x _ => x) (fun x hx => by simpa [h] using hx) (fun _ _ _ _ => id)
    (fun x hx => ⟨x, by simpa [h] using hx, rfl⟩)

/-- Number of quadratic residues in `ZMod (p ^ m)` for an odd prime `p` and `1 ≤ m`. -/
theorem card_filter_isSquare_prime_pow {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m) :
    #{u : ZMod (p ^ m) | IsSquare u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / 2), Nat.totient (p ^ (m - 2 * i)) / 2) + 1 := by
  rw [card_filter_eq_of_iff fun _ => isPowerResidue_two_iff_isSquare.symm,
    card_filter_isPowerResidue_prime_pow hm (by decide) (not_dvd_two_of_ne_two Fact.out hp2),
    gcd_two_sub_one Fact.out hp2]
/-- Outside-division form for the number of quadratic residues in `ZMod (p ^ m)`. -/
theorem card_filter_isSquare_prime_pow_div {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m) :
    #{u : ZMod (p ^ m) | IsSquare u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / 2), Nat.totient (p ^ (m - 2 * i))) / 2 + 1 := by
  rw [card_filter_eq_of_iff fun _ => isPowerResidue_two_iff_isSquare.symm,
    card_filter_isPowerResidue_prime_pow_div hm (by decide) (not_dvd_two_of_ne_two Fact.out hp2),
    gcd_two_sub_one Fact.out hp2]
/-- Occurrence of a quadratic residue `u` in class `[i]` of `ZMod (p ^ m)` for odd prime `p`. -/
theorem natCard_powerResidueSet_two_of_mem_class {p m i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {u : ZMod (p ^ m)} (hu : u ∈ powerResidueClass 2 p m i) :
    Nat.card (powerResidueSet 2 (p ^ m) u) = 2 * p ^ (i - 1) := by
  simpa [gcd_two_sub_one hp hp2] using natCard_powerResidueSet_prime_pow hp (by decide)
    (not_dvd_two_of_ne_two hp hp2) hu.2.1 hu.2.2.1 hu.2.2.2
/-- `Finset` form for the occurrence of a quadratic residue in class `[i]` of `ZMod (p ^ m)`. -/
theorem card_filter_sq_prime_pow_class {p m i : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u : ZMod (p ^ m)} (hu : u ≠ 0) (hsq : IsSquare u) (hv : padicValNat p u.val = 2 * (i - 1)) :
    #{x : ZMod (p ^ m) | x ^ 2 = u} = 2 * p ^ (i - 1) := by
  rw [← natCard_powerResidueSet_eq_card_filter]
  simpa [gcd_two_sub_one Fact.out hp2] using natCard_powerResidueSet_prime_pow Fact.out (by decide)
    (not_dvd_two_of_ne_two Fact.out hp2) hu (isPowerResidue_two_iff_isSquare.mpr hsq) hv
/-- Number of cubic residues in `ZMod (p ^ m)` when `p % 3 = 2` (including `p = 2`). -/
theorem card_filter_isPowerResidue_three_prime_pow_of_mod_three_eq_two {p m : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 2) (hm : 1 ≤ m) :
    #{u : ZMod (p ^ m) | isPowerResidue 3 (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / 3), Nat.totient (p ^ (m - 3 * i))) + 1 := by
  rw [card_filter_isPowerResidue_prime_pow hm (by decide) (not_dvd_three_of_ne_zero Fact.out
    (by omega)), (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one]; simp
/-- Number of cubic residues in `ZMod (p ^ m)` when `p % 3 = 1`. -/
theorem card_filter_isPowerResidue_three_prime_pow_of_mod_three_eq_one {p m : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) (hm : 1 ≤ m) :
    #{u : ZMod (p ^ m) | isPowerResidue 3 (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / 3), Nat.totient (p ^ (m - 3 * i))) / 3 + 1 := by
  rw [card_filter_isPowerResidue_prime_pow_div hm (by decide)
    (not_dvd_three_of_ne_zero Fact.out (by omega)), Nat.gcd_eq_left (by omega)]
/-- Occurrence of a cubic residue `u` in class `[i]` of `ZMod (p ^ m)` when `p % 3 = 2`. -/
theorem natCard_powerResidueSet_three_of_mod_three_eq_two {p m i : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 2) {u : ZMod (p ^ m)} (hu : u ∈ powerResidueClass 3 p m i) :
    Nat.card (powerResidueSet 3 (p ^ m) u) = p ^ (2 * (i - 1)) := by
  rw [natCard_powerResidueSet_prime_pow hp (by decide) (not_dvd_three_of_ne_zero hp (by omega))
    hu.2.1 hu.2.2.1 hu.2.2.2, (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).gcd_eq_one,
    one_mul]
/-- Occurrence of a cubic residue `u` in class `[i]` of `ZMod (p ^ m)` when `p % 3 = 1`. -/
theorem natCard_powerResidueSet_three_of_mod_three_eq_one {p m i : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) {u : ZMod (p ^ m)} (hu : u ∈ powerResidueClass 3 p m i) :
    Nat.card (powerResidueSet 3 (p ^ m) u) = 3 * p ^ (2 * (i - 1)) := by
  rw [natCard_powerResidueSet_prime_pow hp (by decide) (not_dvd_three_of_ne_zero hp (by omega))
    hu.2.1 hu.2.2.1 hu.2.2.2, Nat.gcd_eq_left (by omega)]
/-- Number of simultaneous quadratic and cubic residues in `ZMod (p ^ m)` (`p ≠ 2`, `p % 3 = 2`). -/
theorem card_filter_isSquare_and_cube_prime_pow_of_mod_three_eq_two {p m : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hm : 1 ≤ m) :
    #{u : ZMod (p ^ m) | IsSquare u ∧ isPowerResidue 3 (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / 6), Nat.totient (p ^ (m - 6 * i)) / 2) + 1 := by
  classical
  rw [card_filter_eq_of_iff (isSquare_and_isPowerResidue_three_iff_six_prime_pow Fact.out),
    card_filter_isPowerResidue_prime_pow hm (by decide) (not_dvd_six_of_ne_two_mod_three Fact.out
      hp2 (by omega)), gcd_six_sub_one_of_eq_two Fact.out hp2 hp3]
/-- Number of simultaneous quadratic and cubic residues in `ZMod (p ^ m)` when `p % 3 = 1`. -/
theorem card_filter_isSquare_and_cube_prime_pow_of_mod_three_eq_one {p m : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) (hm : 1 ≤ m) :
    #{u : ZMod (p ^ m) | IsSquare u ∧ isPowerResidue 3 (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / 6), Nat.totient (p ^ (m - 6 * i)) / 6) + 1 := by
  classical
  obtain ⟨hnd, hgcd⟩ := gcd_six_eq_of_mod_three_eq_one Fact.out hp3
  rw [card_filter_eq_of_iff (isSquare_and_isPowerResidue_three_iff_six_prime_pow Fact.out),
    card_filter_isPowerResidue_prime_pow hm (by decide) hnd, hgcd]
/-- Occurrence of a sixth-power residue in class `[i]` (`p ≠ 2`, `p % 3 = 2`). -/
theorem natCard_powerResidueSet_six_of_mod_three_eq_two {p m i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) {u : ZMod (p ^ m)} (hu : u ∈ powerResidueClass 6 p m i) :
    Nat.card (powerResidueSet 6 (p ^ m) u) = 2 * p ^ (5 * (i - 1)) := by
  rw [natCard_powerResidueSet_prime_pow hp (by decide) (not_dvd_six_of_ne_two_mod_three hp hp2
    (by omega)) hu.2.1 hu.2.2.1 hu.2.2.2, gcd_six_sub_one_of_eq_two hp hp2 hp3]
/-- Occurrence of a sixth-power residue `u` in class `[i]` of `ZMod (p ^ m)` when `p % 3 = 1`. -/
theorem natCard_powerResidueSet_six_of_mod_three_eq_one {p m i : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) {u : ZMod (p ^ m)} (hu : u ∈ powerResidueClass 6 p m i) :
    Nat.card (powerResidueSet 6 (p ^ m) u) = 6 * p ^ (5 * (i - 1)) := by
  obtain ⟨hnd, hgcd⟩ := gcd_six_eq_of_mod_three_eq_one hp hp3
  simpa [hgcd] using natCard_powerResidueSet_prime_pow hp (by decide) hnd hu.2.1 hu.2.2.1 hu.2.2.2

end QuadraticCubicSixthPrimePower

section ZeroFibersAndCRT

open scoped Function

private lemma ceil_div_le_self (m k : ℕ) (hk : 1 ≤ k) : (m + k - 1) / k ≤ m := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
  have := Nat.le_mul_of_pos_right m hk; omega
private lemma sub_ceil_div_eq_mul_div (m k : ℕ) (hk : 1 ≤ k) :
    m - (m + k - 1) / k = (k - 1) * m / k := by
  set t := (m + k - 1) / k; have ht := ceil_div_le_self m k hk
  have h1 : t * k ≤ m + k - 1 := Nat.div_mul_le_self _ k
  have h2 : m + k - 1 < (t + 1) * k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul, one_mul] at h2
  refine le_antisymm ((Nat.le_div_iff_mul_le hk).mpr ?_)
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr ?_)) <;>
    [rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_comm k m];
     rw [Nat.succ_mul, Nat.sub_mul, Nat.sub_mul, one_mul, mul_comm k m]] <;> omega
private lemma pow_dvd_pow_iff_ceil_dvd {p m k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ m ∣ n ^ k ↔ p ^ ((m + k - 1) / k) ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow (by omega : k ≠ 0)]
  · rw [multiplicity_dvd_iff_le (pow_ne_zero k hn), multiplicity_dvd_iff_le hn,
      Nat.multiplicity_pow]; nth_rw 2 [← Nat.lt_succ_iff]
    rw [Nat.div_lt_iff_lt_mul hk, Nat.succ_mul, mul_comm (multiplicity p n) k]; omega

/-- Number of solutions to `x ^ k = 0` in `ZMod (p ^ m)` for a prime `p` and `1 ≤ k`. -/
theorem natCard_powerResidueSet_zero_prime_pow {p m k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (powerResidueSet k (p ^ m) 0) = p ^ ((k - 1) * m / k) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let t := (m + k - 1) / k; have ht_le : t ≤ m := ceil_div_le_self m k hk
  have hm_split : p ^ m = p ^ t * p ^ (m - t) := by rw [← pow_add, Nat.add_sub_of_le ht_le]
  let e : powerResidueSet k (p ^ m) 0 ≃ Fin (p ^ (m - t)) :=
    { toFun := fun x => ⟨x.1.val / p ^ t,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x.1) hm_split)⟩
      invFun := fun q => ⟨((p ^ t * q.1 : ℕ) : ZMod (p ^ m)), by
        rw [mem_powerResidueSet, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff,
          pow_dvd_pow_iff_ceil_dvd hp hk]; exact dvd_mul_right _ _⟩
      left_inv := fun x => Subtype.ext <| by
        have hx0 : p ^ t ∣ x.1.val := (pow_dvd_pow_iff_ceil_dvd hp hk).mp <|
          (ZMod.natCast_eq_zero_iff (x.1.val ^ k) (p ^ m)).mp (by
            push_cast; rw [ZMod.natCast_zmod_val]; exact mem_powerResidueSet.mp x.2)
        dsimp only; rw [Nat.mul_div_cancel' hx0, ZMod.natCast_zmod_val]
      right_inv := fun q => Fin.ext (mul_pow_val_div_of_lt hp ht_le q.2).2 }
  rw [Nat.card_congr e, Nat.card_fin, sub_ceil_div_eq_mul_div m k hk]
/-- `Finset` cardinality form for solutions to `x ^ k = 0` in `ZMod (p ^ m)`. -/
theorem card_filter_pow_eq_zero_prime_pow {p m k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    #{x : ZMod (p ^ m) | x ^ k = 0} = p ^ ((k - 1) * m / k) := by
  rw [← natCard_powerResidueSet_eq_card_filter]
  exact natCard_powerResidueSet_zero_prime_pow Fact.out hk
/-- Number of solutions to `x ^ 2 = 0` in `ZMod (p ^ m)` is `p ^ (m / 2)`. -/
theorem natCard_powerResidueSet_two_zero_prime_pow {p m : ℕ} (hp : p.Prime) :
    Nat.card (powerResidueSet 2 (p ^ m) 0) = p ^ (m / 2) := by
  simpa using natCard_powerResidueSet_zero_prime_pow (m := m) (k := 2) hp (by decide)
/-- `Finset` form: `#{x : ZMod (p ^ m) | x ^ 2 = 0} = p ^ (m / 2)`. -/
theorem card_filter_sq_eq_zero_prime_pow {p m : ℕ} [Fact p.Prime] :
    #{x : ZMod (p ^ m) | x ^ 2 = 0} = p ^ (m / 2) := by
  rw [← natCard_powerResidueSet_eq_card_filter]
  exact natCard_powerResidueSet_two_zero_prime_pow Fact.out
/-- Number of solutions to `x ^ 3 = 0` in `ZMod (p ^ m)` is `p ^ (2 * m / 3)`. -/
theorem natCard_powerResidueSet_three_zero_prime_pow {p m : ℕ} (hp : p.Prime) :
    Nat.card (powerResidueSet 3 (p ^ m) 0) = p ^ (2 * m / 3) := by
  simpa using natCard_powerResidueSet_zero_prime_pow (m := m) (k := 3) hp (by decide)
/-- `Finset` form: `#{x : ZMod (p ^ m) | x ^ 3 = 0} = p ^ (2 * m / 3)`. -/
theorem card_filter_cube_eq_zero_prime_pow {p m : ℕ} [Fact p.Prime] :
    #{x : ZMod (p ^ m) | x ^ 3 = 0} = p ^ (2 * m / 3) := by
  rw [← natCard_powerResidueSet_eq_card_filter]
  exact natCard_powerResidueSet_three_zero_prime_pow Fact.out

private lemma natCard_powerResidueSet_congr_pi {ι : Type*} [Fintype ι] {n : ℕ} {a : ι → ℕ}
    (k : ℕ) (u : ZMod n) (eRing : ZMod n ≃+* Π i, ZMod (a i)) :
    Nat.card (powerResidueSet k n u) = ∏ i, Nat.card (powerResidueSet k (a i) (eRing u i)) := by
  let e : powerResidueSet k n u ≃ Π i, powerResidueSet k (a i) (eRing u i) :=
    { toFun := fun x i => ⟨eRing x.1 i, by
        simpa [mem_powerResidueSet, map_pow] using
          congrFun (congrArg eRing (mem_powerResidueSet.mp x.2)) i⟩
      invFun := fun f => ⟨eRing.symm fun i => (f i).1, by
        rw [mem_powerResidueSet]; apply eRing.injective; funext i
        simpa [map_pow] using mem_powerResidueSet.mp (f i).2⟩
      left_inv := fun x => Subtype.ext (eRing.symm_apply_apply x.1)
      right_inv := fun f => funext fun i => Subtype.ext (congrFun (eRing.apply_symm_apply _) i) }
  rw [Nat.card_congr e, Nat.card_pi]

/-- CRT multiplicativity of `Nat.card (powerResidueSet k n u)` over pairwise coprime moduli. -/
theorem natCard_powerResidueSet_zmod_prod {ι : Type*} [Fintype ι] (k : ℕ) (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) (u : ZMod (∏ i, a i)) :
    Nat.card (powerResidueSet k (∏ i, a i) u) = ∏ i, Nat.card (powerResidueSet k (a i)
      (ZMod.castHom (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (ZMod (a i)) u)) := by
  rw [natCard_powerResidueSet_congr_pi k u (ZMod.prodEquivPi a hcop)]
  exact Finset.prod_congr rfl fun i _ => by rw [ZMod.prodEquivPi_apply]
/-- CRT multiplicativity of `Nat.card (powerResidueSet k n 0)` over pairwise coprime moduli. -/
theorem natCard_powerResidueSet_zero_zmod_prod {ι : Type*} [Fintype ι] (k : ℕ) (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) :
    Nat.card (powerResidueSet k (∏ i, a i) 0) = ∏ i, Nat.card (powerResidueSet k (a i) 0) := by
  simpa using natCard_powerResidueSet_zmod_prod k a hcop 0

/-- Prime-power CRT decomposition of `Nat.card (powerResidueSet k n u)` over `n.primeFactors`. -/
theorem natCard_powerResidueSet_zmod_eq_prod_primeFactors (k : ℕ) {n : ℕ} (hn : n ≠ 0)
    (u : ZMod n) :
    Nat.card (powerResidueSet k n u) = ∏ p ∈ n.primeFactors,
      Nat.card (powerResidueSet k (p ^ n.factorization p)
        (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) u)) := by
  let eRing := ZMod.equivPi n hn
  have hcomp : ∀ p : n.primeFactors, eRing u p = ZMod.castHom (Nat.ordProj_dvd n p)
      (ZMod (p ^ n.factorization p)) u := fun p => RingHom.congr_fun (Subsingleton.elim
    ((Pi.evalRingHom (fun q : n.primeFactors => ZMod (q ^ n.factorization q)) p).comp
      eRing.toRingHom) _) u
  rw [natCard_powerResidueSet_congr_pi k u eRing]; simp_rw [hcomp]
  exact Finset.prod_coe_sort n.primeFactors fun p => Nat.card (powerResidueSet k
    (p ^ n.factorization p) (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) u))
/-- Prime-power CRT decomposition of `Nat.card (powerResidueSet k n 0)` over `n.primeFactors`. -/
theorem natCard_powerResidueSet_zero_zmod_eq_prod_primeFactors (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Nat.card (powerResidueSet k n 0) =
      ∏ p ∈ n.primeFactors, Nat.card (powerResidueSet k (p ^ n.factorization p) 0) := by
  simpa using natCard_powerResidueSet_zmod_eq_prod_primeFactors k hn 0
/-- Closed prime-factorization formula for `Nat.card (powerResidueSet k n 0)`. -/
theorem natCard_powerResidueSet_zero_zmod_eq_prod_primeFactors_pow {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ≠ 0) :
    Nat.card (powerResidueSet k n 0) =
      ∏ p ∈ n.primeFactors, p ^ ((k - 1) * n.factorization p / k) := by
  rw [natCard_powerResidueSet_zero_zmod_eq_prod_primeFactors k hn]
  exact Finset.prod_congr rfl fun p hp =>
    natCard_powerResidueSet_zero_prime_pow (Nat.prime_of_mem_primeFactors hp) hk

end ZeroFibersAndCRT

section Examples

/-- Over `ZMod 25`, the square roots of `0` are `{0, 5, 10, 15, 20}`. -/
theorem powerResidueSet_two_25_zero :
    powerResidueSet 2 25 0 = ({0, 5, 10, 15, 20} : Set (ZMod 25)) := by
  have h : ∀ x : ZMod 25, x ^ 2 = 0 ↔ x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15 ∨ x = 20 := by decide
  ext x; simp only [mem_powerResidueSet, Set.mem_insert_iff, Set.mem_singleton_iff]; exact h x
/-- Over `ZMod 25`, `Nat.card (powerResidueSet 2 25 0) = 5`. -/
theorem natCard_powerResidueSet_two_25_zero : Nat.card (powerResidueSet 2 25 0) = 5 := by
  rw [natCard_powerResidueSet_eq_card_filter]; decide

/-- Over `ZMod 25`, each nonzero quadratic residue `u` has its exact pair of square roots. -/
theorem zmod25_qr_table :
    ∀ row ∈ ([(1, 1, 24), (4, 2, 23), (6, 9, 16), (9, 3, 22), (11, 6, 19), (14, 8, 17),
        (16, 4, 21), (19, 12, 13), (21, 11, 14), (24, 7, 18)] :
        List (ZMod 25 × ZMod 25 × ZMod 25)),
      powerResidueSet 2 25 row.1 = ({row.2.1, row.2.2} : Set (ZMod 25)) ∧
        Nat.card (powerResidueSet 2 25 row.1) = 2 := by
  have hpset : ∀ (a b c : ZMod 25), (∀ x : ZMod 25, x ^ 2 = a ↔ x = b ∨ x = c) → b ≠ c →
      powerResidueSet 2 25 a = ({b, c} : Set (ZMod 25)) ∧
        Nat.card (powerResidueSet 2 25 a) = 2 := fun a b c h hne => by
    have hs : powerResidueSet 2 25 a = ({b, c} : Set (ZMod 25)) := by
      ext x; simp only [mem_powerResidueSet, Set.mem_insert_iff, Set.mem_singleton_iff]; exact h x
    exact ⟨hs, by rw [hs, Nat.card_coe_set_eq, Set.ncard_pair hne]⟩
  intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hpset _ _ _ (by decide) (by decide)
/-- Over `ZMod 25`, every `u ∈ [1, 4, 6, 9, 11, 14, 16, 19, 21, 24]` has fiber size `2`. -/
theorem forall_mem_natCard_powerResidueSet_two_25 :
    ∀ u ∈ ([1, 4, 6, 9, 11, 14, 16, 19, 21, 24] : List (ZMod 25)),
      Nat.card (powerResidueSet 2 25 u) = 2 := by
  simp_rw [natCard_powerResidueSet_eq_card_filter]; decide
/-- Over `ZMod 25`, there are exactly `10` nonzero quadratic residues. -/
theorem card_filter_ne_zero_and_isSquare_25 :
    #{u : ZMod 25 | u ≠ 0 ∧ IsSquare u} = 10 := by decide
/-- Class `[1]` of nonzero quadratic residues over `ZMod 25` (`5 ^ 2`) has size `10`. -/
theorem natCard_powerResidueClass_two_5_2_one : Nat.card (powerResidueClass 2 5 2 1) = 10 := by
  rw [natCard_powerResidueClass (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), gcd_two_sub_one (by decide) (by decide), Nat.totient_prime_pow (by decide)
    (by decide)]; norm_num
private lemma natCard_powerResidueClass_two_5_5 {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 3) :
    Nat.card (powerResidueClass 2 5 5 i) = 5 ^ (5 - 2 * (i - 1) - 1) * 4 / 2 := by
  rw [natCard_powerResidueClass (by decide) (by decide) (by decide) (by decide) hi1 (by omega),
    gcd_two_sub_one (by decide) (by decide), Nat.totient_prime_pow (by decide) (by omega)]
/-- Class `[1]` of nonzero quadratic residues over `ZMod 3125` (`5 ^ 5`) has size `1250`. -/
theorem natCard_powerResidueClass_two_5_5_one : Nat.card (powerResidueClass 2 5 5 1) = 1250 := by
  rw [natCard_powerResidueClass_two_5_5 (by decide) (by decide)]; norm_num
/-- Class `[2]` of nonzero quadratic residues over `ZMod 3125` (`5 ^ 5`) has size `50`. -/
theorem natCard_powerResidueClass_two_5_5_two : Nat.card (powerResidueClass 2 5 5 2) = 50 := by
  rw [natCard_powerResidueClass_two_5_5 (by decide) (by decide)]; norm_num
/-- Class `[3]` of nonzero quadratic residues over `ZMod 3125` (`5 ^ 5`) has size `2`. -/
theorem natCard_powerResidueClass_two_5_5_three : Nat.card (powerResidueClass 2 5 5 3) = 2 := by
  rw [natCard_powerResidueClass_two_5_5 (by decide) (by decide)]; norm_num
/-- Over `ZMod 3125`, every quadratic residue in class `[1]` has occurrence `2`. -/
theorem natCard_powerResidueSet_two_3125_class_one {u : ZMod 3125}
    (hu : u ∈ powerResidueClass 2 5 5 1) : Nat.card (powerResidueSet 2 3125 u) = 2 := by
  simpa using natCard_powerResidueSet_two_of_mem_class (p := 5) (m := 5) (by decide) (by decide) hu
/-- Over `ZMod 3125`, every quadratic residue in class `[2]` has occurrence `10`. -/
theorem natCard_powerResidueSet_two_3125_class_two {u : ZMod 3125}
    (hu : u ∈ powerResidueClass 2 5 5 2) : Nat.card (powerResidueSet 2 3125 u) = 10 := by
  simpa using natCard_powerResidueSet_two_of_mem_class (p := 5) (m := 5) (by decide) (by decide) hu
/-- Over `ZMod 3125`, every quadratic residue in class `[3]` has occurrence `50`. -/
theorem natCard_powerResidueSet_two_3125_class_three {u : ZMod 3125}
    (hu : u ∈ powerResidueClass 2 5 5 3) : Nat.card (powerResidueSet 2 3125 u) = 50 := by
  simpa using natCard_powerResidueSet_two_of_mem_class (p := 5) (m := 5) (by decide) (by decide) hu
/-- Over `ZMod 3125` (`5 ^ 5`), there are `1303` quadratic residues in total. -/
theorem card_filter_isSquare_3125 : #{u : ZMod 3125 | IsSquare u} = 1303 := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e := ZMod.ringEquivCongr (by norm_num : (3125 : ℕ) = 5 ^ 5)
  have h1 : #{u : ZMod 3125 | IsSquare u} = #{u : ZMod (5 ^ 5) | IsSquare u} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr ⟨fun u => ⟨e u.1, u.2.map e.toRingHom⟩,
      fun u => ⟨e.symm u.1, u.2.map e.symm.toRingHom⟩,
      fun u => Subtype.ext (e.symm_apply_apply u.1), fun u => Subtype.ext (e.apply_symm_apply u.1)⟩
  rw [h1, card_filter_isSquare_prime_pow (by decide) (by decide),
    show Finset.Icc 0 ((5 - 1) / 2) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, show 5 - 2 * 0 = 5 by decide,
    show 5 - 2 * 1 = 3 by decide, show 5 - 2 * 2 = 1 by decide,
    Nat.totient_prime_pow (by decide) (by decide), Nat.totient_prime_pow (by decide) (by decide),
    Nat.totient_prime_pow (by decide) (by decide)]
  norm_num

end Examples

end Papers.arxiv_2310_11768
