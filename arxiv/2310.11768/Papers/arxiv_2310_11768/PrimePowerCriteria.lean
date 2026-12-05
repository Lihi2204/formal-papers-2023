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

public import Papers.arxiv_2310_11768.PrimePowerResidues
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Prime-Power Lifting, Multiplicity, and Extended Euler Criteria

This module formalizes the new and updated Section 4 prime-power theorems of
`main-25July.tex` (`arXiv:2310.11768v2`) modulo `p ^ m` for odd
primes `p`, proven under standard Lean axioms.

## Main declarations and Case-1 repairs

- `isPowerResidue_mul_pow_prime_pow`, `isUnit_of_isPowerResidue_of_le`: lifting of $k$-th power
  residues from `ZMod (p ^ (m - k))` to `ZMod (p ^ m)` (, line 468) and the
  unit criterion when `m ≤ k` (line 478).
- `natCard_powerResidueSet_mul_pow_prime_pow`, `card_filter_pow_mul_pow_prime_pow`: exact
  multiplicity recursion `p ^ (k - 1) * |A^k_b(p ^ (m - k))|` for `1 ≤ k < m` and all
  `b : ZMod (p ^ (m - k))`, including `b = 0` and `p ∣ k` (, lines 480-507).
- `occkth_counterexample_zmod_81`, `natCard_powerResidueSet_prime_pow_general`,
  `natCard_powerResidueSet_prime_pow_of_not_dvd`: Case-1 boundary repair for Theorem
   (lines 525-548), which omits `p ∤ k` in the paper. At `p = 3, m = 4, k = 3,
  i = 2, a = 27`, the true multiplicity is `9` while `gcd(3, φ(81)) * 3^2 = 27`; the general
  formula replaces `φ(p ^ m)` with `φ(p ^ (m - k * (i - 1)))`, matching the paper when `p ∤ k`.
- `card_filter_isPowerResidue_prime_pow_general`, `natCard_isPowerResidue_prime_pow_general`:
  unconditional $k$-th power residue count in `ZMod (p ^ m)` without requiring `p ∤ k`
  (, lines 557-563).
- `egec_counterexample_zero_zmod_five`, `egec_counterexample_zero_zmod_125`,
  `gcd_val_prime_pow_eq`, `isPowerResidue_prime_pow_iff_egec`,
  `isPowerResidue_prime_pow_iff_egec_all`: Case-1 boundary repair for Lemma
  (lines 577-590), which states `k ∣ s` for all `a` including `a = 0` (where `s = m` and `a = 0`
  is a $k$-th power residue even when `k ∤ m`, e.g. `p = 5, m ∈ {1, 3}, k = 2`); the repaired
  equivalences separate `a ≠ 0` and `a = 0`.
-/

public section

namespace Papers.arxiv_2310_11768

open Finset

section Helpers

private lemma pow_padicValNat_dvd' (p n : ℕ) : p ^ padicValNat p n ∣ n :=
  ⟨n.divMaxPow p, (Nat.divMaxPow_mul_pow_padicValNat p n).symm.trans (mul_comm _ _)⟩

private lemma padicValNat_lt_of_ne_zero' {p m : ℕ} (hp : p.Prime) {u : ZMod (p ^ m)}
    (hu : u ≠ 0) : padicValNat p u.val < m := by
  have : Fact p.Prime := ⟨hp⟩
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_eq_zero u).not.mpr hu))
      (pow_padicValNat_dvd' p u.val))
    (ZMod.val_lt u))

private lemma mul_modEq_mul_iff' {c a b d : ℕ} (hc : c ≠ 0) :
    c * a ≡ c * b [MOD c * d] ↔ a ≡ b [MOD d] := by
  simp [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hc)]

private lemma isUnit_of_padicValNat_eq_zero {p m : ℕ} (hp : p.Prime) {u : ZMod (p ^ m)}
    (hu : u ≠ 0) (hv : padicValNat p u.val = 0) : IsUnit u := by
  have : Fact p.Prime := ⟨hp⟩
  have huval : u.val ≠ 0 := (ZMod.val_eq_zero u).not.mpr hu
  have hndvd : ¬ p ∣ u.val := fun h => by
    have h1 : 1 ≤ padicValNat p u.val := by
      rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le huval, pow_one]
      exact h
    omega
  simpa using (ZMod.isUnit_iff_coprime u.val (p ^ m)).mpr
    ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right m)

private lemma not_dvd_div_pow_padicValNat {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ¬ p ∣ n / p ^ padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  apply pow_succ_multiplicity_not_dvd (p := p) hn
  rw [← Nat.padicValNat_def]
  have hmul := mul_dvd_mul_left (p ^ padicValNat p n) hd
  rw [Nat.mul_div_cancel' (pow_padicValNat_dvd' p n), ← pow_succ] at hmul
  exact hmul

private lemma isUnit_div_pow_padicValNat' {p m : ℕ} (hp : p.Prime) {u : ZMod (p ^ m)}
    (hu : u ≠ 0) :
    IsUnit ((u.val / p ^ padicValNat p u.val : ℕ) :
      ZMod (p ^ (m - padicValNat p u.val))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd := not_dvd_div_pow_padicValNat hp ((ZMod.val_eq_zero u).not.mpr hu)
  exact (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _)

end Helpers

section LiftingAndMultiplicity

/-- Lifting a $k$-th power residue from `ZMod (p ^ (m - k))` to `ZMod (p ^ m)` (`k ≤ m`). -/
theorem isPowerResidue_mul_pow_prime_pow {p m k : ℕ} (hp : p.Prime) (hkm : k ≤ m)
    {b : ZMod (p ^ (m - k))} (hb : isPowerResidue k (p ^ (m - k)) b) :
    isPowerResidue k (p ^ m) ((p ^ k * b.val : ℕ) : ZMod (p ^ m)) := by
  have : NeZero (p ^ (m - k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨x, hx⟩ := isPowerResidue_iff.mp hb
  refine isPowerResidue_iff.mpr ⟨((p * x.val : ℕ) : ZMod (p ^ m)), ?_⟩
  rw [← Nat.cast_pow, mul_pow, ZMod.natCast_eq_natCast_iff]
  have hm_split : p ^ m = p ^ k * p ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [hm_split]
  refine (mul_modEq_mul_iff' (pow_ne_zero k hp.ne_zero)).mpr ?_
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, hx]

/-- When `1 ≤ m ≤ k`, every nonzero $k$-th power residue in `ZMod (p ^ m)` is a unit. -/
theorem isUnit_of_isPowerResidue_of_le {p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hmk : m ≤ k)
    {u : ZMod (p ^ m)} (hu : u ≠ 0) (hres : isPowerResidue k (p ^ m) u) : IsUnit u := by
  have hk : 0 < k := by omega
  have hdvd : k ∣ padicValNat p u.val :=
    dvd_padicValNat_of_isPowerResidue_prime_pow hp hk hu hres
  have hlt : padicValNat p u.val < m := padicValNat_lt_of_ne_zero' hp hu
  have hv0 : padicValNat p u.val = 0 := by
    by_contra hne
    have hle : k ≤ padicValNat p u.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    omega
  exact isUnit_of_padicValNat_eq_zero hp hu hv0

/-- Fiber multiplicity recursion over `ZMod (p ^ m)`: for `1 ≤ k < m` and every
`b : ZMod (p ^ (m - k))` (including `b = 0` and `p ∣ k`), the fiber above
`p ^ k * b.val` in `ZMod (p ^ m)` has size `p ^ (k - 1)` times the fiber above `b`. -/
theorem natCard_powerResidueSet_mul_pow_prime_pow {p m k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hkm : k < m) (b : ZMod (p ^ (m - k))) :
    Nat.card (powerResidueSet k (p ^ m) ((p ^ k * b.val : ℕ) : ZMod (p ^ m))) =
      p ^ (k - 1) * Nat.card (powerResidueSet k (p ^ (m - k)) b) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (m - k)) := ⟨pow_ne_zero (m - k) hp.ne_zero⟩
  have hm_split : p ^ m = p ^ k * p ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm.le]
  have hm1_split : p ^ m = p * p ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hmk_split : p ^ (m - 1) = p ^ (m - k) * p ^ (k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hx_dvd : ∀ x : powerResidueSet k (p ^ m) ((p ^ k * b.val : ℕ) : ZMod (p ^ m)),
      p ∣ x.1.val := by
    intro x
    have hmod : x.1.val ^ k ≡ p ^ k * b.val [MOD p ^ m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      simpa using mem_powerResidueSet.mp x.2
    have hmodk : x.1.val ^ k ≡ p ^ k * b.val [MOD p ^ k] :=
      hmod.of_dvd (Nat.pow_dvd_pow p hkm.le)
    have hpk_dvd : p ^ k ∣ x.1.val ^ k :=
      (hmodk.dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)
    exact hp.dvd_of_dvd_pow ((dvd_pow_self p (by omega)).trans hpk_dvd)
  have hlt_mr : ∀ {a q : ℕ}, a < p ^ (m - k) → q < p ^ (k - 1) →
      a + p ^ (m - k) * q < p ^ (m - 1) := fun ha hq =>
    hmk_split ▸ lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left _ hq)
  let e : powerResidueSet k (p ^ m) ((p ^ k * b.val : ℕ) : ZMod (p ^ m)) ≃
      powerResidueSet k (p ^ (m - k)) b × Fin (p ^ (k - 1)) :=
    { toFun := fun x =>
        let y := x.1.val / p
        have hxy : p * y = x.1.val := Nat.mul_div_cancel' (hx_dvd x)
        have hy_lt : y < p ^ (m - 1) := Nat.lt_of_mul_lt_mul_left
          (by rw [hxy, ← hm1_split]; exact ZMod.val_lt x.1)
        have hpow_y : (y : ZMod (p ^ (m - k))) ^ k = b := by
          rw [← Nat.cast_pow, ← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff]
          refine (mul_modEq_mul_iff' (pow_ne_zero k hp.ne_zero)).mp ?_
          rw [← hm_split, show p ^ k * y ^ k = x.1.val ^ k by rw [← hxy, mul_pow]]
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast
          simpa using mem_powerResidueSet.mp x.2
        (⟨(y : ZMod (p ^ (m - k))), mem_powerResidueSet.mpr hpow_y⟩,
          ⟨y / p ^ (m - k), Nat.div_lt_of_lt_mul (hy_lt.trans_eq hmk_split)⟩)
      invFun := fun ⟨x₀, q⟩ =>
        let y := x₀.1.val + p ^ (m - k) * q.1
        ⟨((p * y : ℕ) : ZMod (p ^ m)), by
          rw [mem_powerResidueSet, ← Nat.cast_pow, mul_pow, ZMod.natCast_eq_natCast_iff,
            hm_split]
          refine (mul_modEq_mul_iff' (pow_ne_zero k hp.ne_zero)).mpr ?_
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
          have hy_cast : (y : ZMod (p ^ (m - k))) = x₀.1 := by simp [y]
          rw [hy_cast]
          simpa using mem_powerResidueSet.mp x₀.2⟩
      left_inv := fun x => Subtype.ext <| by
        dsimp only
        rw [ZMod.val_natCast (n := p ^ (m - k)) (x.1.val / p), Nat.mod_add_div,
          Nat.mul_div_cancel' (hx_dvd x), ZMod.natCast_zmod_val]
      right_inv := fun ⟨x₀, q⟩ => by
        dsimp only
        let y := x₀.1.val + p ^ (m - k) * q.1
        have hy_lt : y < p ^ (m - 1) := hlt_mr (ZMod.val_lt x₀.1) q.2
        have hpy_lt : p * y < p ^ m :=
          hm1_split ▸ Nat.mul_lt_mul_of_pos_left hy_lt hp.pos
        have hdiv : ((p * y : ℕ) : ZMod (p ^ m)).val / p = y := by
          rw [ZMod.val_natCast_of_lt hpy_lt, Nat.mul_div_right _ hp.pos]
        refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
        · change (((((p * y : ℕ) : ZMod (p ^ m)).val / p : ℕ) : ZMod (p ^ (m - k)))) = x₀.1
          rw [hdiv]
          simp [y]
        · change (((p * y : ℕ) : ZMod (p ^ m)).val / p) / p ^ (m - k) = q.1
          rw [hdiv, Nat.add_mul_div_left _ _ (pow_pos hp.pos (m - k)),
            Nat.div_eq_of_lt (ZMod.val_lt x₀.1), zero_add] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, mul_comm]

/-- `Finset` cardinality form of `natCard_powerResidueSet_mul_pow_prime_pow`. -/
theorem card_filter_pow_mul_pow_prime_pow {p m k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkm : k < m)
    (b : ZMod (p ^ (m - k))) :
    #{x : ZMod (p ^ m) | x ^ k = ((p ^ k * b.val : ℕ) : ZMod (p ^ m))} =
      p ^ (k - 1) * #{x : ZMod (p ^ (m - k)) | x ^ k = b} := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ (m - k)) := ⟨pow_ne_zero (m - k) (Fact.out : p.Prime).ne_zero⟩
  rw [← natCard_powerResidueSet_eq_card_filter, ← natCard_powerResidueSet_eq_card_filter]
  exact natCard_powerResidueSet_mul_pow_prime_pow Fact.out hk hkm b

end LiftingAndMultiplicity

section OcckthRepair

/-- Case-1 counterexample when `p ∣ k` and `i ≥ 2`: over `ZMod (3 ^ 4)`, `27` lies in class
`[2]` for `k = 3`, with actual fiber size `9 ≠ 27`. -/
theorem occkth_counterexample_zmod_81 :
    Nat.Prime 3 ∧ Odd 3 ∧ 1 ≤ 4 ∧ 2 ≤ 3 ∧ 1 ≤ 2 ∧ 2 ≤ (4 - 1) / 3 + 1 ∧
      (27 : ZMod (3 ^ 4)) ∈ powerResidueClass 3 3 4 2 ∧
      Nat.gcd (27 : ZMod (3 ^ 4)).val (3 ^ 4) = 3 ^ (3 * (2 - 1)) ∧
      Nat.card (powerResidueSet 3 (3 ^ 4) 27) = 9 ∧
      Nat.gcd 3 (Nat.totient (3 ^ 4)) * 3 ^ ((2 - 1) * (3 - 1)) = 27 ∧
      Nat.card (powerResidueSet 3 (3 ^ 4) 27) ≠
        Nat.gcd 3 (Nat.totient (3 ^ 4)) * 3 ^ ((2 - 1) * (3 - 1)) := by
  have hval27 : (27 : ZMod (3 ^ 4)).val = 27 := by
    rw [show (27 : ZMod (3 ^ 4)) = ((27 : ℕ) : ZMod (3 ^ 4)) from rfl,
      ZMod.val_natCast_of_lt (by norm_num)]
  have hmem : (27 : ZMod (3 ^ 4)) ∈ powerResidueClass 3 3 4 2 := by
    rw [mem_powerResidueClass]
    refine ⟨by decide, by decide, isPowerResidue_iff.mpr ⟨3, by norm_num⟩, ?_⟩
    have hval : (27 : ZMod (3 ^ 4)).val = 3 ^ 3 * 1 := by rw [hval27]; norm_num
    rw [hval, Nat.padicValNat_def, multiplicity_base_pow_mul (by decide) one_ne_zero 3,
      multiplicity_eq_zero_of_not_dvd (by decide)]
  have hgcd : Nat.gcd (27 : ZMod (3 ^ 4)).val (3 ^ 4) = 3 ^ (3 * (2 - 1)) := by
    rw [hval27]; decide
  have hcard : Nat.card (powerResidueSet 3 (3 ^ 4) 27) = 9 := by
    have hrec := natCard_powerResidueSet_mul_pow_prime_pow (p := 3) (m := 4) (k := 3)
      (by decide) (by decide) (by decide) (1 : ZMod (3 ^ (4 - 3)))
    have hb1 : (1 : ZMod (3 ^ (4 - 3))).val = 1 := by decide
    have h27 : ((3 ^ 3 * (1 : ZMod (3 ^ (4 - 3))).val : ℕ) : ZMod (3 ^ 4)) = 27 := by
      rw [hb1]; norm_num
    have h1 : Nat.card (powerResidueSet 3 (3 ^ (4 - 3)) 1) = 1 := by
      rw [natCard_powerResidueSet_eq_card_filter]; decide
    rw [h27] at hrec; rw [hrec, h1]; norm_num
  have htot : Nat.gcd 3 (Nat.totient (3 ^ 4)) * 3 ^ ((2 - 1) * (3 - 1)) = 27 := by
    rw [Nat.totient_prime_pow (by decide) (by decide)]; norm_num
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    hmem, hgcd, hcard, htot, ?_⟩
  omega

private theorem natCard_powerResidueSet_prime_pow_strat {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) : ∀ r m : ℕ, 1 ≤ m → r ≤ (m - 1) / k → ∀ u : ZMod (p ^ m),
      u ≠ 0 → isPowerResidue k (p ^ m) u → padicValNat p u.val = k * r →
        Nat.card (powerResidueSet k (p ^ m) u) =
          Nat.gcd k (Nat.totient (p ^ (m - k * r))) * p ^ (r * (k - 1)) := by
  intro r
  induction r with
  | zero =>
      intro m hm _ u hu hres hv
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      have : IsCyclic (ZMod (p ^ m))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 m
      have hu_unit : IsUnit u := isUnit_of_padicValNat_eq_zero hp hu (by simpa using hv)
      simpa using natCard_powerResidueSet_of_isCyclic hk hu_unit hres
  | succ r ih =>
      intro m hm hr u hu hres hv
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      have hkm : k < m := by
        have h1 := (Nat.mul_le_mul_left k hr).trans (Nat.mul_div_le (m - 1) k)
        have h2 : k * 1 ≤ k * (r + 1) := Nat.mul_le_mul_left k (Nat.succ_pos r)
        rw [mul_one] at h2; omega
      have hmr : 1 ≤ m - k := by omega
      have : NeZero (p ^ (m - k)) := ⟨pow_ne_zero (m - k) hp.ne_zero⟩
      have hr' : r ≤ (m - k - 1) / k := by
        rw [Nat.le_div_iff_mul_le hk]
        have hle := (Nat.mul_le_mul_left k hr).trans (Nat.mul_div_le (m - 1) k)
        rw [Nat.mul_succ] at hle; rw [mul_comm]; omega
      have hdvd_k : p ^ k ∣ u.val := by
        have hpow := pow_padicValNat_dvd' p u.val
        rw [hv, Nat.mul_succ, add_comm, pow_add] at hpow
        exact dvd_trans (dvd_mul_right _ _) hpow
      let b : ZMod (p ^ (m - k)) := ((u.val / p ^ k : ℕ) : ZMod (p ^ (m - k)))
      have hb_lt : u.val / p ^ k < p ^ (m - k) := Nat.div_lt_of_lt_mul <| by
        rw [← pow_add, Nat.add_sub_of_le hkm.le]; exact ZMod.val_lt u
      have hb_val : b.val = u.val / p ^ k := ZMod.val_natCast_of_lt hb_lt
      have hu_eq : ((p ^ k * b.val : ℕ) : ZMod (p ^ m)) = u := by
        rw [hb_val, Nat.mul_div_cancel' hdvd_k, ZMod.natCast_zmod_val]
      have hu_val_pos : 0 < u.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero u).not.mpr hu)
      have hb_val_pos : 0 < b.val := by
        rw [hb_val]; exact Nat.div_pos (Nat.le_of_dvd hu_val_pos hdvd_k) (pow_pos hp.pos k)
      have hb_ne : b ≠ 0 := fun h => hb_val_pos.ne' (by rw [h, ZMod.val_zero])
      have hv_b : padicValNat p b.val = k * r := by
        have hmul_eq : p ^ k * b.val = u.val := by rw [hb_val, Nat.mul_div_cancel' hdvd_k]
        have hpad : padicValNat p u.val = padicValNat p b.val + k := by
          rw [← hmul_eq, Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hb_val_pos.ne' k,
            ← Nat.padicValNat_def]
        rw [hv, Nat.mul_succ] at hpad; omega
      have hrec := natCard_powerResidueSet_mul_pow_prime_pow hp hk hkm b
      rw [hu_eq] at hrec
      have hb_res : isPowerResidue k (p ^ (m - k)) b := by
        have hpos_u : 0 < Nat.card (powerResidueSet k (p ^ m) u) := by
          obtain ⟨x, hx⟩ := isPowerResidue_iff.mp hres
          exact Nat.card_pos_iff.mpr ⟨⟨x, mem_powerResidueSet.mpr hx⟩, inferInstance⟩
        have hpos_b : 0 < Nat.card (powerResidueSet k (p ^ (m - k)) b) := by
          by_contra h0
          have hz : Nat.card (powerResidueSet k (p ^ (m - k)) b) = 0 := by omega
          rw [hz, mul_zero] at hrec; omega
        obtain ⟨y⟩ := (Nat.card_pos_iff.mp hpos_b).1
        exact isPowerResidue_iff.mpr ⟨y.1, mem_powerResidueSet.mp y.2⟩
      have h_ih := ih (m - k) hmr hr' b hb_ne hb_res hv_b
      rw [hrec, h_ih, show m - k - k * r = m - k * (r + 1) by rw [Nat.mul_succ]; omega,
        ← mul_assoc, mul_comm (p ^ (k - 1)), mul_assoc, ← pow_add, add_comm (k - 1), Nat.succ_mul]

/-- Sharp unconditional prime-power multiplicity formula: for any odd prime `p`, `1 ≤ m`,
`1 ≤ k`, and `u` in class `[i]` (`1 ≤ i ≤ (m - 1) / k + 1`), the multiplicity of `u` in
`ZMod (p ^ m)` is `Nat.gcd k (Nat.totient (p ^ (m - k * (i - 1)))) * p ^ ((i - 1) * (k - 1))`. -/
theorem natCard_powerResidueSet_prime_pow_general {p m k i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ (m - 1) / k + 1) {u : ZMod (p ^ m)}
    (hu : u ∈ powerResidueClass k p m i) :
    Nat.card (powerResidueSet k (p ^ m) u) =
      Nat.gcd k (Nat.totient (p ^ (m - k * (i - 1)))) * p ^ ((i - 1) * (k - 1)) := by
  rw [mem_powerResidueClass] at hu
  exact natCard_powerResidueSet_prime_pow_strat hp hp2 hk (i - 1) m hm (by omega) u
    hu.2.1 hu.2.2.1 hu.2.2.2

/-- When `¬ p ∣ k`, `natCard_powerResidueSet_prime_pow_general` simplifies to
`Nat.gcd k (Nat.totient (p ^ m)) * p ^ ((i - 1) * (k - 1))`. -/
theorem natCard_powerResidueSet_prime_pow_of_not_dvd {p m k i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hpk : ¬ p ∣ k) (hi1 : 1 ≤ i) (hi2 : i ≤ (m - 1) / k + 1)
    {u : ZMod (p ^ m)} (hu : u ∈ powerResidueClass k p m i) :
    Nat.card (powerResidueSet k (p ^ m) u) =
      Nat.gcd k (Nat.totient (p ^ m)) * p ^ ((i - 1) * (k - 1)) := by
  rw [natCard_powerResidueSet_prime_pow_general hp hp2 hm hk hi1 hi2 hu]
  have hr : i - 1 ≤ (m - 1) / k := by omega
  have hlt : k * (i - 1) < m := by
    have := Nat.mul_le_mul_left k hr
    have := Nat.mul_div_le (m - 1) k
    omega
  have hcop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr hpk).symm
  rw [Nat.totient_prime_pow hp (by omega : 0 < m - k * (i - 1)),
    Nat.totient_prime_pow hp (by omega : 0 < m),
    Nat.gcd_comm k (p ^ (m - k * (i - 1) - 1) * (p - 1)),
    Nat.gcd_comm k (p ^ (m - 1) * (p - 1)),
    (hcop.symm.pow_left _).gcd_mul_left_cancel,
    (hcop.symm.pow_left _).gcd_mul_left_cancel]

end OcckthRepair

section Conj3General

private theorem card_filter_powerResidueClass_general {p m k r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : r ≤ (m - 1) / k) :
    #{u : ZMod (p ^ m) | u ≠ 0 ∧ isPowerResidue k (p ^ m) u ∧ padicValNat p u.val = k * r} =
      Nat.totient (p ^ (m - k * r)) / Nat.gcd k (Nat.totient (p ^ (m - k * r))) := by
  classical
  have hp : p.Prime := Fact.out
  have hkr : k * r < m := by
    have := Nat.mul_le_mul_left k hr
    have := Nat.mul_div_le (m - 1) k
    omega
  let t := m - k * r
  have ht : 1 ≤ t := by omega
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ t))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 t
  let e : {u : ZMod (p ^ m) // u ≠ 0 ∧ isPowerResidue k (p ^ m) u ∧
      padicValNat p u.val = k * r} ≃ {a : ZMod (p ^ t) // IsUnit a ∧ isPowerResidue k (p ^ t) a} :=
    { toFun := fun u =>
        ⟨((u.1.val / p ^ (k * r) : ℕ) : ZMod (p ^ t)), by
          have hunit := isUnit_div_pow_padicValNat' hp u.2.1
          have hpr := u.2.2.1
          rw [isPowerResidue_prime_pow_iff hp hk u.2.1, u.2.2.2] at hpr
          rw [u.2.2.2] at hunit
          exact ⟨hunit, hpr.2⟩⟩
      invFun := fun a => by
        have ha_cop : Nat.Coprime a.1.val (p ^ t) :=
          (ZMod.isUnit_iff_coprime a.1.val (p ^ t)).mp (by simpa using a.2.1)
        have hpt_gt : 1 < p ^ t := Nat.one_lt_pow (by omega) hp.one_lt
        have ha_pos : 0 < a.1.val := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, Nat.coprime_zero_left] at ha_cop
          omega
        have ha_ndvd : ¬ p ∣ a.1.val := fun hd =>
          hp.not_dvd_one <| ha_cop ▸ Nat.dvd_gcd hd (dvd_pow_self p (by omega))
        have hlt : p ^ (k * r) * a.1.val < p ^ m := by
          calc p ^ (k * r) * a.1.val < p ^ (k * r) * p ^ t :=
                Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a.1) (pow_pos hp.pos _)
            _ = p ^ m := by rw [← pow_add, Nat.add_sub_of_le hkr.le]
        let u : ZMod (p ^ m) := ((p ^ (k * r) * a.1.val : ℕ) : ZMod (p ^ m))
        have hu_val : u.val = p ^ (k * r) * a.1.val := ZMod.val_natCast_of_lt hlt
        have hu_ne : u ≠ 0 := fun h0 =>
          Nat.mul_ne_zero (pow_ne_zero (k * r) hp.ne_zero) ha_pos.ne'
            (by rw [← hu_val, h0, ZMod.val_zero])
        have hv : padicValNat p u.val = k * r := by
          rw [hu_val, Nat.padicValNat_def,
            multiplicity_base_pow_mul hp.one_lt ha_pos.ne' (k * r),
            multiplicity_eq_zero_of_not_dvd ha_ndvd, zero_add]
        have hres : isPowerResidue k (p ^ m) u := by
          rw [isPowerResidue_prime_pow_iff hp hk hu_ne, hv, hu_val,
            Nat.mul_div_right _ (pow_pos hp.pos _), ZMod.natCast_zmod_val]
          exact ⟨⟨r, rfl⟩, a.2.2⟩
        exact ⟨u, hu_ne, hres, hv⟩
      left_inv := fun u => Subtype.ext <| by
        have hdvd : p ^ (k * r) ∣ u.1.val := by
          have h := pow_padicValNat_dvd' p u.1.val
          rwa [u.2.2.2] at h
        have hlt : u.1.val / p ^ (k * r) < p ^ t := Nat.lt_of_mul_lt_mul_left <| by
          rw [Nat.mul_div_cancel' hdvd, ← pow_add, Nat.add_sub_of_le hkr.le]
          exact ZMod.val_lt u.1
        simp [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hdvd]
      right_inv := fun a => Subtype.ext <| by
        have hlt : p ^ (k * r) * a.1.val < p ^ m := by
          calc p ^ (k * r) * a.1.val < p ^ (k * r) * p ^ t :=
                Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a.1) (pow_pos hp.pos _)
            _ = p ^ m := by rw [← pow_add, Nat.add_sub_of_le hkr.le]
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ (pow_pos hp.pos _),
          ZMod.natCast_zmod_val] }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_isUnit_and_isPowerResidue_of_isCyclic hk

/-- General formula for the total number of $k$-th power residues in `ZMod (p ^ m)` (`p ≠ 2`,
`1 ≤ m`, `1 ≤ k`), without assuming `¬ p ∣ k`. -/
theorem card_filter_isPowerResidue_prime_pow_general {p m k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    #{u : ZMod (p ^ m) | isPowerResidue k (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / k),
        Nat.totient (p ^ (m - k * i)) / Nat.gcd k (Nat.totient (p ^ (m - k * i)))) + 1 := by
  have hp : p.Prime := Fact.out
  let S : Finset (ZMod (p ^ m)) := {u : ZMod (p ^ m) | u ≠ 0 ∧ isPowerResidue k (p ^ m) u}
  have hins : ({u : ZMod (p ^ m) | isPowerResidue k (p ^ m) u} : Finset (ZMod (p ^ m))) =
      insert 0 S := by
    ext u
    rcases eq_or_ne u 0 with rfl | hu <;> simp [S, isPowerResidue_zero_of_pos hk, *]
  have hmaps : (S : Set (ZMod (p ^ m))).MapsTo (fun u => padicValNat p u.val / k)
      (Finset.Icc 0 ((m - 1) / k)) := fun u hu => by
    simp only [mem_coe, mem_filter, mem_univ, true_and, S] at hu
    have := padicValNat_lt_of_ne_zero' hp hu.1
    exact mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩)
  have hfib : ∀ r ∈ Finset.Icc 0 ((m - 1) / k), #{u ∈ S | padicValNat p u.val / k = r} =
      Nat.totient (p ^ (m - k * r)) / Nat.gcd k (Nat.totient (p ^ (m - k * r))) := by
    intro r hr
    rw [← card_filter_powerResidueClass_general hp2 hm hk (Finset.mem_Icc.mp hr).2]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, S]
    exact ⟨fun ⟨⟨hu, hres⟩, hd⟩ => let ⟨s, hs⟩ :=
        dvd_padicValNat_of_isPowerResidue_prime_pow hp hk hu hres
      ⟨hu, hres, by rw [hs, Nat.mul_div_right _ hk] at hd; rw [hs, hd]⟩,
      fun ⟨hu, hres, hv⟩ => ⟨⟨hu, hres⟩, by rw [hv, Nat.mul_div_right _ hk]⟩⟩
  rw [hins, Finset.card_insert_of_notMem (by simp [S]),
    Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib]

/-- `Nat.card` form of `card_filter_isPowerResidue_prime_pow_general`. -/
theorem natCard_isPowerResidue_prime_pow_general {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Nat.card {u : ZMod (p ^ m) // isPowerResidue k (p ^ m) u} =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / k),
        Nat.totient (p ^ (m - k * i)) / Nat.gcd k (Nat.totient (p ^ (m - k * i)))) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter_isPowerResidue_prime_pow_general hp2 hm hk]

end Conj3General

section EgcRepair

/-- Case-1 counterexample at `a = 0`: in `ZMod (5 ^ 1)`, `0` is a square even though
`gcd(0, 5) = 5 ^ 1` and `2 ∤ 1`. -/
theorem egec_counterexample_zero_zmod_five :
    Nat.Prime 5 ∧ Odd 5 ∧ 1 ≤ 1 ∧ 2 ≤ 2 ∧ isPowerResidue 2 (5 ^ 1) 0 ∧
      Nat.gcd (0 : ZMod (5 ^ 1)).val (5 ^ 1) = 5 ^ 1 ∧ ¬ (2 ∣ 1) :=
  ⟨by decide, by decide, by decide, by decide, isPowerResidue_zero_of_pos (by decide) (5 ^ 1),
    by simp, by decide⟩

/-- Case-1 counterexample at `a = 0`: in `ZMod (5 ^ 3)`, `0` is a square even though
`gcd(0, 125) = 5 ^ 3` and `2 ∤ 3`. -/
theorem egec_counterexample_zero_zmod_125 :
    Nat.Prime 5 ∧ Odd 5 ∧ 1 ≤ 3 ∧ 2 ≤ 2 ∧ isPowerResidue 2 (5 ^ 3) 0 ∧
      Nat.gcd (0 : ZMod (5 ^ 3)).val (5 ^ 3) = 5 ^ 3 ∧ ¬ (2 ∣ 3) :=
  ⟨by decide, by decide, by decide, by decide, isPowerResidue_zero_of_pos (by decide) (5 ^ 3),
    by simp, by decide⟩

/-- Exact prime-power gcd formula: for `a ≠ 0` in `ZMod (p ^ m)`,
`Nat.gcd a.val (p ^ m) = p ^ padicValNat p a.val`. -/
theorem gcd_val_prime_pow_eq {p m : ℕ} (hp : p.Prime) {a : ZMod (p ^ m)} (ha : a ≠ 0) :
    Nat.gcd a.val (p ^ m) = p ^ padicValNat p a.val := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt : padicValNat p a.val < m := padicValNat_lt_of_ne_zero' hp ha
  have hcop : Nat.Coprime (a.val / p ^ padicValNat p a.val) (p ^ (m - padicValNat p a.val)) :=
    (hp.coprime_iff_not_dvd.mpr
      (not_dvd_div_pow_padicValNat hp ((ZMod.val_eq_zero a).not.mpr ha))).symm.pow_right _
  have ha_eq : a.val = p ^ padicValNat p a.val * (a.val / p ^ padicValNat p a.val) :=
    (Nat.mul_div_cancel' (pow_padicValNat_dvd' p a.val)).symm
  have hm_eq : p ^ m = p ^ padicValNat p a.val * p ^ (m - padicValNat p a.val) := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
  rw [congrArg₂ Nat.gcd ha_eq hm_eq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

/-- Sharp repair of the extended Euler criterion for nonzero `a : ZMod (p ^ m)` (`p` odd prime,
`1 ≤ k`): `a` is a $k$-th power residue iff `k ∣ v` and `a.val / p ^ v` satisfies Euler's criterion
modulo `p ^ (m - v)`, where `v = padicValNat p a.val`. -/
theorem isPowerResidue_prime_pow_iff_egec {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) {a : ZMod (p ^ m)} (ha : a ≠ 0) :
    isPowerResidue k (p ^ m) a ↔ k ∣ padicValNat p a.val ∧
      ((a.val / p ^ padicValNat p a.val : ℕ) : ZMod (p ^ (m - padicValNat p a.val))) ^
        (Nat.totient (p ^ (m - padicValNat p a.val)) /
          Nat.gcd k (Nat.totient (p ^ (m - padicValNat p a.val)))) = 1 := by
  have : NeZero (p ^ (m - padicValNat p a.val)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ (m - padicValNat p a.val)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp hp2 (m - padicValNat p a.val)
  rw [isPowerResidue_prime_pow_iff hp hk ha,
    isPowerResidue_iff_pow_div_gcd_eq_one_of_isCyclic hk (isUnit_div_pow_padicValNat' hp ha)]

/-- Complete extended Euler's criterion over `ZMod (p ^ m)` for all `a : ZMod (p ^ m)`,
including `a = 0`. -/
theorem isPowerResidue_prime_pow_iff_egec_all {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (a : ZMod (p ^ m)) :
    isPowerResidue k (p ^ m) a ↔ a = 0 ∨ (k ∣ padicValNat p a.val ∧
      ((a.val / p ^ padicValNat p a.val : ℕ) : ZMod (p ^ (m - padicValNat p a.val))) ^
        (Nat.totient (p ^ (m - padicValNat p a.val)) /
          Nat.gcd k (Nat.totient (p ^ (m - padicValNat p a.val)))) = 1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [isPowerResidue_zero_of_pos hk (p ^ m)]
  · rw [or_iff_right ha]
    exact isPowerResidue_prime_pow_iff_egec hp hp2 hk ha

end EgcRepair

end Papers.arxiv_2310_11768
