module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Athaide, Emma Cardwell, Christina
   Thompson, "Class Number Formulas for Certain Biquadratic Fields", arXiv:2309.04066,
   https://arxiv.org/abs/2309.04066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Prime Density Remark (Section 1)

Formalization of the Remark in Section 1 of Elizabeth Athaide, Emma Cardwell, and Christina
Thompson, *Class Number Formulas for Certain Biquadratic Fields* (arXiv:2309.04066v1, lines
104–105): for any squarefree integer `d > 1`, the set of rational primes `p ≥ 7` satisfying
`p ≡ 3 (mod 4)` and `legendreSym p d = -1` has natural density `1 / 4` (and hence Dirichlet
density `1 / 4`).

## Main declarations

- `inertThreeModFourPrimes`: the set of height-one primes `𝔭 : HeightOneSpectrum (𝓞 ℚ)` with
  `7 ≤ Ideal.absNorm 𝔭.asIdeal`, `Ideal.absNorm 𝔭.asIdeal % 4 = 3`, and
  `legendreSym (Ideal.absNorm 𝔭.asIdeal) d = -1`.
- `hasNaturalDensity_inertThreeModFourPrimes`: natural density of `inertThreeModFourPrimes d`
  equals `1 / 4`.
- `hasDirichletDensity_inertThreeModFourPrimes`: Dirichlet density of
  `inertThreeModFourPrimes d` equals `1 / 4`.
- `hasNaturalDensity_allInertThreeModFourPrimes`: natural density `1 / 4` without the `7 ≤ p`
  lower bound.

## Source correspondence

- Section 1, Remark (lines 104–105) of
  `ATHAIDE_CARDWELL_THOMPSON.tex`.
-/

public section

namespace Papers.arxiv_2309_04066

open IsDedekindDomain NumberField

/-- The set of height-one primes `𝔭` of `𝓞 ℚ` whose rational prime `p = Ideal.absNorm 𝔭.asIdeal`
satisfies `7 ≤ p`, `p % 4 = 3`, and `legendreSym p d = -1`. -/
def inertThreeModFourPrimes (d : ℤ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
    let p := Ideal.absNorm 𝔭.asIdeal
    7 ≤ p ∧ p % 4 = 3 ∧ ∃ hp : p.Prime, @legendreSym p ⟨hp⟩ d = -1}

/-- Definitional unfolding of `inertThreeModFourPrimes`. -/
theorem mem_inertThreeModFourPrimes_iff {d : ℤ} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ inertThreeModFourPrimes d ↔
      let p := Ideal.absNorm 𝔭.asIdeal
      7 ≤ p ∧ p % 4 = 3 ∧ ∃ hp : p.Prime, @legendreSym p ⟨hp⟩ d = -1 := Iff.rfl

private def signUnit (z : ℤ) (hz : z = 1 ∨ z = -1) : ℤˣ :=
  ⟨z, z, by rcases hz with rfl | rfl <;> norm_num, by rcases hz with rfl | rfl <;> norm_num⟩

private lemma odd_val_of_unit_four_mul {k : ℕ} (u : (ZMod (4 * k))ˣ) : Odd u.1.val := by
  have hcop : Nat.Coprime u.1.val (4 * k) := ZMod.val_coe_unit_coprime u
  have h2 : Nat.Coprime u.1.val 2 := hcop.coprime_dvd_right (⟨2 * k, by ring⟩ : 2 ∣ 4 * k)
  exact Nat.odd_iff.mpr (by
    by_contra h
    have heven : u.1.val % 2 = 0 := by omega
    have : 2 ∣ Nat.gcd u.1.val 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero heven) dvd_rfl
    rw [h2.gcd_eq_one] at this; norm_num at this)

private lemma coprime_val_of_unit_four_mul {k : ℕ} (u : (ZMod (4 * k))ˣ) :
    Nat.Coprime u.1.val k :=
  (ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_mul_left k 4)

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) :
    a.Coprime m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h]
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at hb
  exact hb

private noncomputable def mod4Hom {k : ℕ} (hk : 1 < 4 * k) : ((ZMod (4 * k))ˣ) →* ℤˣ where
  toFun u := if u.1.val % 4 = 3 then -1 else 1
  map_one' := by
    have _ : Fact (1 < 4 * k) := ⟨hk⟩
    have h1 : ((1 : (ZMod (4 * k))ˣ).1 : ZMod (4 * k)).val = 1 := by
      rw [Units.val_one, ZMod.val_one]
    change (if ((1 : (ZMod (4 * k))ˣ).1 : ZMod (4 * k)).val % 4 = 3 then (-1 : ℤˣ) else 1) = 1
    rw [h1]; decide
  map_mul' u v := by
    have huv_mod : (u * v).1.val % 4 = (u.1.val * v.1.val) % 4 := by
      rw [Units.val_mul, ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_mul_right 4 k)]
    rw [huv_mod]
    have hu := odd_val_of_unit_four_mul u
    have hv := odd_val_of_unit_four_mul v
    rcases Nat.odd_iff.mp hu with h1; rcases Nat.odd_iff.mp hv with h2
    have hu4 : u.1.val % 4 = 1 ∨ u.1.val % 4 = 3 := by omega
    have hv4 : v.1.val % 4 = 1 ∨ v.1.val % 4 = 3 := by omega
    rw [Nat.mul_mod]
    rcases hu4 with ha | ha <;> rcases hv4 with hb | hb <;> simp [ha, hb]

private noncomputable def jacobiHom (d : ℤ) (hd : 1 < d) :
    ((ZMod (4 * d.natAbs))ˣ) →* ℤˣ :=
  let m := 4 * d.natAbs
  have _ : NeZero m := ⟨by omega⟩
  have _ : Fact (1 < m) := ⟨by omega⟩
  { toFun := fun u ↦ signUnit (jacobiSym d u.1.val) (jacobiSym.eq_one_or_neg_one <| by
      rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
      exact (coprime_val_of_unit_four_mul u).gcd_eq_one)
    map_one' := by
      apply Units.ext
      change jacobiSym d ((1 : (ZMod m)ˣ).1.val) = (1 : ℤ)
      rw [Units.val_one, ZMod.val_one, jacobiSym.one_right]
    map_mul' := fun u v ↦ by
      apply Units.ext
      change jacobiSym d ((u * v).1.val) = jacobiSym d u.1.val * jacobiSym d v.1.val
      have hu := odd_val_of_unit_four_mul u
      have hv := odd_val_of_unit_four_mul v
      have huv := odd_val_of_unit_four_mul (u * v)
      have _ : NeZero u.1.val := ⟨Nat.ne_of_gt (Odd.pos hu)⟩
      have _ : NeZero v.1.val := ⟨Nat.ne_of_gt (Odd.pos hv)⟩
      have hmod : (u * v).1.val % (4 * d.natAbs) = (u.1.val * v.1.val) % (4 * d.natAbs) := by
        rw [Units.val_mul, ZMod.val_mul, Nat.mod_mod]
      rw [jacobiSym.mod_right d huv, hmod, ← jacobiSym.mod_right d (hu.mul hv),
        jacobiSym.mul_right d u.1.val v.1.val] }

private lemma squarefree_natAbs_of_squarefree {d : ℤ} (hdsf : Squarefree d) :
    Squarefree d.natAbs := by
  intro k hk
  have hkZ : (k : ℤ) * (k : ℤ) ∣ d := by
    obtain ⟨r, hr⟩ := hk
    have h1 : (d.natAbs : ℤ) = (k : ℤ) * (k : ℤ) * (r : ℤ) := by exact_mod_cast hr
    rcases Int.natAbs_eq d with hd | hd
    · exact ⟨r, by rw [hd, h1]⟩
    · exact ⟨-r, by rw [hd, h1]; ring⟩
  have hu : IsUnit (k : ℤ) := hdsf _ hkZ
  have hk1 : k = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  rw [hk1]; exact isUnit_one

private lemma sign_pair_surjective {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) :
    Function.Surjective (MonoidHom.prod (mod4Hom (k := d.natAbs) (by omega))
      (jacobiHom d hd1)) := by
  let m := 4 * d.natAbs
  let ψ := MonoidHom.prod (mod4Hom (k := d.natAbs) (by omega)) (jacobiHom d hd1)
  have _ : NeZero m := ⟨by omega⟩
  have hsfN : Squarefree d.natAbs := squarefree_natAbs_of_squarefree hdsf
  have hd_eq : d = (d.natAbs : ℤ) := by omega
  have hex_one_neg : ∃ u₁ : (ZMod m)ˣ, ψ u₁ = (1, -1) := by
    by_cases hodd : Odd d.natAbs
    · let q := d.natAbs.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega : d.natAbs ≠ 1)
      have _ : Fact q.Prime := ⟨hq_prime⟩
      have hq_dvd : q ∣ d.natAbs := Nat.minFac_dvd d.natAbs
      have hq_ne2 : q ≠ 2 := fun h2 ↦ by
        rw [h2] at hq_dvd; exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hq_dvd)
      have hq_char : ringChar (ZMod q) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hq_ne2
      obtain ⟨α, hα⟩ := FiniteField.exists_nonsquare hq_char
      have hα0 : α ≠ 0 := fun h0 ↦ hα (h0 ▸ IsSquare.zero)
      have hα_pos : 0 < α.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero α).mpr hα0)
      have hα_lt : α.val < q := ZMod.val_lt α
      have hα_cop : Nat.Coprime α.val q :=
        (hq_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hα_pos hα_lt)).symm
      let r := d.natAbs / q
      have hr_mul : q * r = d.natAbs := Nat.mul_div_cancel' hq_dvd
      have hr_pos : 0 < r :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
      have hq_cop_r : q.Coprime r := by
        refine Nat.coprime_of_dvd fun t ht htq htr ↦ ?_
        have hteq : t = q := (hq_prime.eq_one_or_self_of_dvd t htq).resolve_left ht.ne_one
        subst hteq
        have hsq : q * q ∣ d.natAbs := by rw [← hr_mul]; exact mul_dvd_mul_left q htr
        exact hq_prime.not_isUnit (hsfN q hsq)
      have h4_cop_d : Nat.Coprime 4 d.natAbs :=
        Nat.Coprime.pow_left 2 (Nat.prime_two.coprime_iff_not_dvd.mpr
          (even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hodd)))
      obtain ⟨nD, hnDq, hnDr⟩ := Nat.chineseRemainder hq_cop_r α.val 1
      have hnD_cop_q : nD.Coprime q := coprime_of_modEq hnDq hα_cop
      have hnD_cop_r : nD.Coprime r := coprime_of_modEq hnDr (Nat.coprime_one_left r)
      have hnD_cop_d : nD.Coprime d.natAbs := by
        rw [← hr_mul]; exact Nat.Coprime.mul_right hnD_cop_q hnD_cop_r
      obtain ⟨n₁, hn1_4, hn1_d⟩ := Nat.chineseRemainder h4_cop_d 1 nD
      have hn1_cop_4 : n₁.Coprime 4 := coprime_of_modEq hn1_4 (Nat.coprime_one_left 4)
      have hn1_cop_d : n₁.Coprime d.natAbs := coprime_of_modEq hn1_d hnD_cop_d
      have hn1_cop_m : n₁.Coprime m := Nat.Coprime.mul_right hn1_cop_4 hn1_cop_d
      let u₁ : (ZMod m)ˣ := ZMod.unitOfCoprime n₁ hn1_cop_m
      have hu1_val : u₁.1.val = n₁ % m := by
        change (n₁ : ZMod m).val = n₁ % m; rw [ZMod.val_natCast]
      have hu1_4 : u₁.1.val % 4 = 1 := by
        rw [hu1_val, Nat.mod_mod_of_dvd n₁ (dvd_mul_right 4 d.natAbs)]
        exact hn1_4
      have hr_dvd : r ∣ d.natAbs := ⟨q, by rw [← hr_mul]; ring⟩
      have hu1_q : u₁.1.val % q = α.val := by
        rw [hu1_val, Nat.mod_mod_of_dvd n₁ (dvd_mul_of_dvd_right hq_dvd 4),
          (hn1_d.of_dvd hq_dvd).trans hnDq, Nat.mod_eq_of_lt hα_lt]
      have hu1_r : u₁.1.val % r = 1 % r := by
        rw [hu1_val, Nat.mod_mod_of_dvd n₁ (dvd_mul_of_dvd_right hr_dvd 4)]
        exact (hn1_d.of_dvd hr_dvd).trans hnDr
      have hJq : jacobiSym (u₁.1.val : ℤ) q = -1 := by
        rw [jacobiSym.mod_left, show (u₁.1.val : ℤ) % q = (α.val : ℤ) by exact_mod_cast hu1_q]
        rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
        simpa [ZMod.natCast_zmod_val] using hα
      have _ : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
      have hJr : jacobiSym (u₁.1.val : ℤ) r = 1 := by
        rw [jacobiSym.mod_left, show (u₁.1.val : ℤ) % r = ((1 % r : ℕ) : ℤ) by
          exact_mod_cast hu1_r]
        by_cases hr1 : r = 1
        · rw [hr1]; exact jacobiSym.one_right _
        · rw [Nat.mod_eq_of_lt (by omega : 1 < r), Nat.cast_one, jacobiSym.one_left]
      refine ⟨u₁, Prod.ext ?_ ?_⟩
      · simp [ψ, mod4Hom, hu1_4]
      · apply Units.ext
        change jacobiSym d u₁.1.val = -1
        rw [hd_eq, jacobiSym.quadratic_reciprocity_one_mod_four' hodd hu1_4, ← hr_mul,
          jacobiSym.mul_right, hJq, hJr]; ring
    · have heven : 2 ∣ d.natAbs := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      let k := d.natAbs / 2
      have hk_mul : 2 * k = d.natAbs := Nat.mul_div_cancel' heven
      have hk_odd : Odd k := by
        refine Nat.odd_iff.mpr (by
          by_contra h
          have hk2 : 2 ∣ k := by omega
          have hsq : 2 * 2 ∣ d.natAbs := by rw [← hk_mul]; exact mul_dvd_mul_left 2 hk2
          exact Nat.prime_two.not_isUnit (hsfN 2 hsq))
      have _ : NeZero k := ⟨Nat.ne_of_gt (Odd.pos hk_odd)⟩
      have h8_cop_k : Nat.Coprime 8 k :=
        Nat.Coprime.pow_left 3 (Nat.prime_two.coprime_iff_not_dvd.mpr
          (even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hk_odd)))
      have hm_eq : 8 * k = m := by dsimp [m]; rw [← hk_mul]; ring
      obtain ⟨n₁, hn1_8, hn1_k⟩ := Nat.chineseRemainder h8_cop_k 5 1
      have hn1_cop_8 : n₁.Coprime 8 :=
        coprime_of_modEq hn1_8 (by decide : Nat.Coprime 5 8)
      have hn1_cop_k : n₁.Coprime k := coprime_of_modEq hn1_k (Nat.coprime_one_left k)
      have hn1_cop_m : n₁.Coprime m := by
        rw [← hm_eq]; exact Nat.Coprime.mul_right hn1_cop_8 hn1_cop_k
      let u₁ : (ZMod m)ˣ := ZMod.unitOfCoprime n₁ hn1_cop_m
      have hu1_val : u₁.1.val = n₁ % m := by
        change (n₁ : ZMod m).val = n₁ % m; rw [ZMod.val_natCast]
      have h8m : 8 ∣ m := ⟨k, hm_eq.symm⟩
      have hkm : k ∣ m := ⟨8, by rw [← hm_eq]; ring⟩
      have hu1_8 : u₁.1.val % 8 = 5 := by
        rw [hu1_val, Nat.mod_mod_of_dvd n₁ h8m]; exact hn1_8
      have hu1_k : u₁.1.val % k = 1 % k := by
        rw [hu1_val, Nat.mod_mod_of_dvd n₁ hkm]; exact hn1_k
      have hu1_4 : u₁.1.val % 4 = 1 := by omega
      have hu1_odd : Odd u₁.1.val := odd_val_of_unit_four_mul u₁
      refine ⟨u₁, Prod.ext ?_ ?_⟩
      · simp [ψ, mod4Hom, hu1_4]
      · apply Units.ext
        change jacobiSym d u₁.1.val = -1
        rw [hd_eq, ← hk_mul, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
          jacobiSym.at_two hu1_odd, jacobiSym.quadratic_reciprocity_one_mod_four' hk_odd hu1_4]
        have hu1_2 : u₁.1.val % 2 = 1 := by omega
        have h2 : ZMod.χ₈ u₁.1.val = -1 := by
          rw [ZMod.χ₈_nat_eq_if_mod_eight]; simp [hu1_2, hu1_8]
        have hkJ : jacobiSym (u₁.1.val : ℤ) k = 1 := by
          rw [jacobiSym.mod_left, show (u₁.1.val : ℤ) % k = ((1 % k : ℕ) : ℤ) by
            exact_mod_cast hu1_k]
          by_cases hk1 : k = 1
          · rw [hk1]; exact jacobiSym.one_right _
          · rw [Nat.mod_eq_of_lt (by have := Odd.pos hk_odd; omega : 1 < k),
              Nat.cast_one, jacobiSym.one_left]
        rw [h2, hkJ]; ring
  have hex_fst_neg : ∃ u₂ : (ZMod m)ˣ, (ψ u₂).1 = -1 := by
    by_cases hodd : Odd d.natAbs
    · have h4_cop_d : Nat.Coprime 4 d.natAbs :=
        Nat.Coprime.pow_left 2 (Nat.prime_two.coprime_iff_not_dvd.mpr
          (even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hodd)))
      obtain ⟨n₂, hn2_4, hn2_d⟩ := Nat.chineseRemainder h4_cop_d 3 1
      have hn2_cop_m : n₂.Coprime m := Nat.Coprime.mul_right
        (coprime_of_modEq hn2_4 (by decide : Nat.Coprime 3 4))
        (coprime_of_modEq hn2_d (Nat.coprime_one_left d.natAbs))
      let u₂ : (ZMod m)ˣ := ZMod.unitOfCoprime n₂ hn2_cop_m
      have hu2_4 : u₂.1.val % 4 = 3 := by
        change (n₂ : ZMod m).val % 4 = 3
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd n₂ (dvd_mul_right 4 d.natAbs)]
        exact hn2_4
      exact ⟨u₂, by simp [ψ, mod4Hom, hu2_4]⟩
    · have heven : 2 ∣ d.natAbs := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      let k := d.natAbs / 2
      have hk_mul : 2 * k = d.natAbs := Nat.mul_div_cancel' heven
      have hk_odd : Odd k := by
        refine Nat.odd_iff.mpr (by
          by_contra h
          have hk2 : 2 ∣ k := by omega
          have hsq : 2 * 2 ∣ d.natAbs := by rw [← hk_mul]; exact mul_dvd_mul_left 2 hk2
          exact Nat.prime_two.not_isUnit (hsfN 2 hsq))
      have h8_cop_k : Nat.Coprime 8 k :=
        Nat.Coprime.pow_left 3 (Nat.prime_two.coprime_iff_not_dvd.mpr
          (even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hk_odd)))
      have hm_eq : 8 * k = m := by dsimp [m]; rw [← hk_mul]; ring
      obtain ⟨n₂, hn2_8, hn2_k⟩ := Nat.chineseRemainder h8_cop_k 3 1
      have hn2_cop_m : n₂.Coprime m := by
        rw [← hm_eq]
        exact Nat.Coprime.mul_right
          (coprime_of_modEq hn2_8 (by decide : Nat.Coprime 3 8))
          (coprime_of_modEq hn2_k (Nat.coprime_one_left k))
      let u₂ : (ZMod m)ˣ := ZMod.unitOfCoprime n₂ hn2_cop_m
      have hu2_8 : u₂.1.val % 8 = 3 := by
        change (n₂ : ZMod m).val % 8 = 3
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd n₂ ⟨k, hm_eq.symm⟩]
        exact hn2_8
      have hu2_4 : u₂.1.val % 4 = 3 := by omega
      exact ⟨u₂, by simp [ψ, mod4Hom, hu2_4]⟩
  obtain ⟨u₁, hu₁⟩ := hex_one_neg
  obtain ⟨u₂, hu₂⟩ := hex_fst_neg
  have hu₁' : (ψ u₁).1 = 1 ∧ (ψ u₁).2 = -1 := Prod.ext_iff.mp hu₁
  rintro ⟨a, b⟩
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · exact ⟨1, map_one ψ⟩
  · exact ⟨u₁, hu₁⟩
  · rcases Int.units_eq_one_or (ψ u₂).2 with h2 | h2
    · exact ⟨u₂, Prod.ext hu₂ h2⟩
    · refine ⟨u₁ * u₂, Prod.ext ?_ ?_⟩
      · change (ψ (u₁ * u₂)).1 = -1; rw [map_mul]; simp [hu₁'.1, hu₂]
      · change (ψ (u₁ * u₂)).2 = 1; rw [map_mul]; simp [hu₁'.2, h2]
  · rcases Int.units_eq_one_or (ψ u₂).2 with h2 | h2
    · refine ⟨u₁ * u₂, Prod.ext ?_ ?_⟩
      · change (ψ (u₁ * u₂)).1 = -1; rw [map_mul]; simp [hu₁'.1, hu₂]
      · change (ψ (u₁ * u₂)).2 = -1; rw [map_mul]; simp [hu₁'.2, h2]
    · exact ⟨u₂, Prod.ext hu₂ h2⟩

/-- **Section 1, Remark (natural density `1 / 4`)**: for any squarefree integer `d > 1`, the set of
rational primes `p ≥ 7` with `p ≡ 3 (mod 4)` and `legendreSym p d = -1` has natural density
`1 / 4`. -/
theorem hasNaturalDensity_inertThreeModFourPrimes {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) :
    NumberField.Set.HasNaturalDensity (inertThreeModFourPrimes d) (1 / 4) := by
  classical
  let m : ℕ := 4 * d.natAbs
  have _ : NeZero m := ⟨by omega⟩
  let ψ : (ZMod m)ˣ →* ℤˣ × ℤˣ :=
    MonoidHom.prod (mod4Hom (k := d.natAbs) (by omega)) (jacobiHom d hd1)
  have hsurj : Function.Surjective ψ := sign_pair_surjective hd1 hdsf
  let fiber : (ℤˣ × ℤˣ) → Finset (ZMod m)ˣ := fun y ↦ Finset.univ.filter (fun u ↦ ψ u = y)
  have hfiber_card : ∀ y : ℤˣ × ℤˣ, (fiber y).card = (fiber (1, 1)).card := fun y ↦ by
    obtain ⟨u₀, rfl⟩ := hsurj y
    refine Finset.card_bij (fun u _ ↦ u₀⁻¹ * u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, map_inv, (Finset.mem_filter.mp hu).2, inv_mul_cancel]; rfl⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun v hv ↦ ⟨u₀ * v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, (Finset.mem_filter.mp hv).2]; ext <;> simp⟩, by simp⟩)
  have hpart : ∑ y : ℤˣ × ℤˣ, (fiber y).card = Fintype.card (ZMod m)ˣ := by
    rw [← Finset.card_biUnion (fun y _ z _ hyz ↦ Finset.disjoint_filter.mpr
      fun u _ h1 h2 ↦ hyz (h1.symm.trans h2))]
    congr 1; ext u; simp
  have hcard4 : 4 * (fiber (-1, -1)).card = Nat.totient m := by
    have h4 : ∑ y : ℤˣ × ℤˣ, (fiber y).card = 4 * (fiber (-1, -1)).card := by
      simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard_prod : Fintype.card (ℤˣ × ℤˣ) = 4 := by decide
      rw [hcard_prod]
    rw [← h4, hpart, ZMod.card_units_eq_totient]
  let S_cong : (ZMod m)ˣ → Set (HeightOneSpectrum (𝓞 ℚ)) := fun u ↦
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % m = u.1.val % m}
  have hdens_each : ∀ u ∈ fiber (-1, -1),
      NumberField.Set.HasNaturalDensity (S_cong u) (1 / (Nat.totient m : ℝ)) := fun u _ ↦
    NumberField.Chebotarev.hasNaturalDensity_primesCongruent m u.1.val (by simp)
  have hdisj : (fiber (-1, -1) : Set (ZMod m)ˣ).PairwiseDisjoint S_cong := by
    intro u _ v _ huv
    rw [Function.onFun, Set.disjoint_left]
    intro 𝔭 h1 h2
    apply huv; apply Units.ext; apply ZMod.val_injective
    have hm_lt : ∀ x : (ZMod m)ˣ, x.1.val < m := fun x ↦ ZMod.val_lt x.1
    rw [← Nat.mod_eq_of_lt (hm_lt u), ← Nat.mod_eq_of_lt (hm_lt v)]
    exact (h1 : Ideal.absNorm 𝔭.asIdeal % m = u.1.val % m).symm.trans h2
  have hunion := NumberField.Set.hasNaturalDensity_biUnion_finset hdens_each hdisj
  have hsum_dens : (∑ _ ∈ fiber (-1, -1), (1 / (Nat.totient m : ℝ))) = (1 / 4 : ℝ) := by
    have htot_pos : (0 : ℝ) < Nat.totient m := by
      exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
    rw [Finset.sum_const, nsmul_eq_mul]
    have h4R : (4 : ℝ) * ((fiber (-1, -1)).card : ℝ) = (Nat.totient m : ℝ) := by
      exact_mod_cast hcard4
    field_simp; linarith
  rw [hsum_dens] at hunion
  refine hunion.of_finite_symmDiff ?_
  have hsub : symmDiff (inertThreeModFourPrimes d) (⋃ u ∈ fiber (-1, -1), S_cong u) ⊆
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Ideal.absNorm 𝔭.asIdeal ≤ 6 ∨ Ideal.absNorm 𝔭.asIdeal ∣ m} := by
    intro 𝔭 h𝔭
    by_contra hnot
    change ¬(Ideal.absNorm 𝔭.asIdeal ≤ 6 ∨ Ideal.absNorm 𝔭.asIdeal ∣ m) at hnot
    push Not at hnot
    obtain ⟨hp7, hndvd⟩ := hnot
    set p := Ideal.absNorm 𝔭.asIdeal
    have hp_prime : p.Prime := by
      dsimp only [p]
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭
    have _ : Fact p.Prime := ⟨hp_prime⟩
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    have hcop_m : p.Coprime m :=
      hp_prime.coprime_iff_not_dvd.mpr hndvd
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime p hcop_m
    have hu_val : u.1.val = p % m := by
      change (p : ZMod m).val = p % m; rw [ZMod.val_natCast]
    have hu_S : 𝔭 ∈ S_cong u := by
      change p % m = u.1.val % m; rw [hu_val, Nat.mod_mod]
    have hm_four : 4 ∣ m := dvd_mul_right 4 d.natAbs
    have hu4 : u.1.val % 4 = 3 ↔ p % 4 = 3 := by
      rw [hu_val, Nat.mod_mod_of_dvd p hm_four]
    have huJ : jacobiSym d u.1.val = -1 ↔ legendreSym p d = -1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right d hp_odd, hu_val]
    have heqv : 𝔭 ∈ inertThreeModFourPrimes d ↔ 𝔭 ∈ ⋃ u' ∈ fiber (-1, -1), S_cong u' := by
      constructor
      · intro hI
        obtain ⟨_, hp4, hp', hleg⟩ := hI
        refine Set.mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu_S⟩
        apply Prod.ext
        · simp [ψ, mod4Hom, hu4.mpr hp4]
        · apply Units.ext; change jacobiSym d u.1.val = -1
          rw [huJ]; exact hleg
      · intro hU
        obtain ⟨u', hu'f, hu'S⟩ := Set.mem_iUnion₂.mp hU
        have hEq_u : u' = u := by
          apply Units.ext; apply ZMod.val_injective
          have hlt : u'.1.val < m := ZMod.val_lt u'.1
          have hu'S' : p % m = u'.1.val % m := hu'S
          rw [← Nat.mod_eq_of_lt hlt, ← hu'S', ← hu_val]
        subst hEq_u
        have hψ := (Finset.mem_filter.mp hu'f).2
        have h1 : (if u.1.val % 4 = 3 then (-1 : ℤˣ) else 1) = -1 := congrArg Prod.fst hψ
        have h2 : jacobiSym d u.1.val = -1 :=
          congrArg (fun x : ℤˣ × ℤˣ ↦ (x.2 : ℤ)) hψ
        have hp4 : p % 4 = 3 := hu4.mp (by by_contra h; simp [h] at h1)
        exact ⟨by omega, hp4, hp_prime, huJ.mp h2⟩
    rcases h𝔭 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (heqv.mp h1)
    · exact h2 (heqv.mpr h1)
  have hfin_bound : {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      Ideal.absNorm 𝔭.asIdeal ≤ 6 ∨ Ideal.absNorm 𝔭.asIdeal ∣ m}.Finite := by
    have hinj :
        Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) := by
      intro a b hab
      dsimp only at hab
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at hab
      exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext hab)
    have hset : {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Ideal.absNorm 𝔭.asIdeal ≤ 6 ∨ Ideal.absNorm 𝔭.asIdeal ∣ m} ⊆
        (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) ⁻¹'
          ((Finset.Icc 0 (max 6 m) : Finset ℕ) : Set ℕ) := fun 𝔭 h𝔭 ↦ by
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_Icc, zero_le, true_and]
      rcases h𝔭 with h6 | hdvd
      · exact le_trans h6 (le_max_left _ _)
      · exact le_trans (Nat.le_of_dvd (NeZero.pos m) hdvd) (le_max_right _ _)
    exact ((Finset.Icc 0 (max 6 m) : Finset ℕ).finite_toSet.preimage
      (hinj.injOn)).subset hset
  exact hfin_bound.subset hsub

/-- **Section 1, Remark (Dirichlet density `1 / 4`)**: consequence of
`hasNaturalDensity_inertThreeModFourPrimes`. -/
theorem hasDirichletDensity_inertThreeModFourPrimes {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) :
    NumberField.Set.HasDirichletDensity (inertThreeModFourPrimes d) (1 / 4) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_inertThreeModFourPrimes hd1 hdsf)

/-- **Section 1, Remark (unrestricted lower-bound variant)**: all primes `p ≡ 3 (mod 4)` with
`legendreSym p d = -1` (without the `7 ≤ p` bound) also have natural density `1 / 4`. -/
theorem hasNaturalDensity_allInertThreeModFourPrimes {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        let p := Ideal.absNorm 𝔭.asIdeal
        p % 4 = 3 ∧ ∃ hp : p.Prime, @legendreSym p ⟨hp⟩ d = -1}
      (1 / 4) := by
  refine (hasNaturalDensity_inertThreeModFourPrimes hd1 hdsf).of_finite_symmDiff ?_
  have hsub : symmDiff
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        let p := Ideal.absNorm 𝔭.asIdeal
        p % 4 = 3 ∧ ∃ hp : p.Prime, @legendreSym p ⟨hp⟩ d = -1}
      (inertThreeModFourPrimes d) ⊆
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ≤ 6} := by
    intro 𝔭 h𝔭
    by_contra hnot
    change ¬(Ideal.absNorm 𝔭.asIdeal ≤ 6) at hnot
    have hp7 : 7 ≤ Ideal.absNorm 𝔭.asIdeal := by omega
    rcases h𝔭 with ⟨⟨h4, hleg⟩, h2⟩ | ⟨⟨_, h4, hleg⟩, h2⟩
    · exact h2 ⟨hp7, h4, hleg⟩
    · exact h2 ⟨h4, hleg⟩
  have hfin : {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ≤ 6}.Finite := by
    have hinj :
        Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) := by
      intro a b hab
      dsimp only at hab
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at hab
      exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext hab)
    have hset : {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ≤ 6} ⊆
        (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) ⁻¹'
          ((Finset.Icc 0 6 : Finset ℕ) : Set ℕ) := fun 𝔭 h ↦ by simpa using h
    exact ((Finset.Icc 0 6 : Finset ℕ).finite_toSet.preimage hinj.injOn).subset hset
  exact hfin.subset hsub

end Papers.arxiv_2309_04066
