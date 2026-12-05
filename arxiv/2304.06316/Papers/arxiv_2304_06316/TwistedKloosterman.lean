module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2304_06316.Defs
public import TauCeti.Data.ZMod.Count

import PaperLib.NumberTheory.GaussSum.DedekindReciprocity
import PaperLib.NumberTheory.GaussSum.HigherDedekindSum
import PaperLib.NumberTheory.GaussSum.JacobiGaussSum
import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import PaperLib.NumberTheory.Kloosterman.DiscriminantSum
import PaperLib.NumberTheory.Kloosterman.PrimePowerBound
import PaperLib.NumberTheory.Kloosterman.StationaryPhase
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Jacobi-Twisted Kloosterman and Salié Sum Bounds Modulo $24 p$

This module establishes prime-power stationary-phase, Weil, dyadic, odd-composite, and Chinese
Remainder Theorem bounds for Jacobi-twisted Kloosterman / Salié sums modulo $24 p$, culminating in
`Papers.«arxiv-2304.06316».norm_twentyFourMul_jacobi_le` for the proof of `\label{bound}` in
`main.tex` (`arXiv:2304.06316v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».unitTwistedKloosterman`,
  `Papers.«arxiv-2304.06316».unitTwistedKloosterman_def`
- `Papers.«arxiv-2304.06316».norm_twentyFourMul_jacobi_le`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Proof of `\label{bound}` (`L487–497`): `Papers.«arxiv-2304.06316».norm_twentyFourMul_jacobi_le`.

-/

public section

namespace Papers.arxiv_2304_06316

open Complex Finset
open scoped BigOperators Real

/-! ### 2. Prime-Power and Composite Salié / Jacobi-Twisted Kloosterman Bounds -/

/-- Multiplicative-character-twisted Kloosterman / Salié sum over `(ZMod c)ˣ` (zero for `c = 0`). -/
noncomputable def unitTwistedKloosterman (c : ℕ) (χ : (ZMod c)ˣ → ℂ) (a b : ℤ) : ℂ :=
  if hc : c = 0 then 0
  else
    have : NeZero c := ⟨hc⟩
    ∑ u : (ZMod c)ˣ,
      χ u * ZMod.stdExpChar c
        ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- Unfolding of `unitTwistedKloosterman` for `NeZero c`. -/
theorem unitTwistedKloosterman_def (c : ℕ) [NeZero c] (χ : (ZMod c)ˣ → ℂ) (a b : ℤ) :
    unitTwistedKloosterman c χ a b =
      ∑ u : (ZMod c)ˣ,
        χ u * ZMod.stdExpChar c
          ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
  simp [unitTwistedKloosterman, NeZero.ne c]

private lemma card_fiber_surjective_hom {G H : Type*} [Group G] [Fintype G] [Group H]
    [DecidableEq H] {φ : G →* H} (hφ : Function.Surjective φ) (h : H) :
    #{g : G | φ g = h} = Nat.card φ.ker := by
  classical
  rw [Nat.card_eq_fintype_card]; obtain ⟨g₀, rfl⟩ := hφ h
  refine Finset.card_bij (fun g hg ↦ ⟨g₀⁻¹ * g, ?_⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ heq ↦ mul_left_cancel (Subtype.mk.inj heq)) ?_
  · rw [MonoidHom.mem_ker, map_mul, map_inv, (mem_filter.mp hg).2, inv_mul_cancel]
  · rintro ⟨k, hk⟩ _
    exact ⟨g₀ * k, mem_filter.mpr ⟨mem_univ _, by rw [MonoidHom.mem_ker] at hk; simp [hk]⟩,
      by simp⟩

private lemma sum_comp_surjective_hom {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    {φ : G →* H} (hφ : Function.Surjective φ) (f : H → ℂ) :
    (∑ g : G, f (φ g)) = (Nat.card φ.ker : ℂ) * ∑ h : H, f h := by
  classical
  rw [Finset.sum_comp, Finset.image_univ_of_surjective hφ, mul_sum]
  exact sum_congr rfl fun h _ ↦ by rw [card_fiber_surjective_hom hφ h, nsmul_eq_mul]

private def linShiftUnit {d q c : ℕ} (hd2 : c ∣ d ^ 2) (t : ZMod q) : (ZMod c)ˣ :=
  have hd0 : ((d ^ 2 : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff (d ^ 2) c).mpr hd2
  have hmul :
      (1 + (d : ZMod c) * (t.val : ZMod c)) * (1 - (d : ZMod c) * (t.val : ZMod c)) = 1 := by
    calc _ = 1 - ((d ^ 2 : ℕ) : ZMod c) * (t.val : ZMod c) ^ 2 := by push_cast; ring
      _ = 1 := by rw [hd0, zero_mul, sub_zero]
  ⟨1 + (d : ZMod c) * (t.val : ZMod c), 1 - (d : ZMod c) * (t.val : ZMod c),
    hmul, mul_comm (1 + (d : ZMod c) * (t.val : ZMod c)) _ ▸ hmul⟩

private lemma unitTwistedKloosterman_eq_sum_stationary {d q c : ℕ} [NeZero d] [NeZero q]
    [NeZero c] (hdq : d * q = c) (hd2 : c ∣ d ^ 2) {χ : (ZMod c)ˣ → ℂ}
    (hχ : ∀ (u : (ZMod c)ˣ) (t : ZMod q), χ (u * linShiftUnit hd2 t) = χ u) (a b : ℤ) :
    unitTwistedKloosterman c χ a b =
      ∑ u : (ZMod c)ˣ,
        if (((a : ZMod c) * (u : ZMod c) -
            (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)).cast : ZMod q) = 0 then
          χ u * ZMod.stdExpChar c
            ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
        else 0 := by
  classical
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0) ?_
  let f : (ZMod c)ˣ → ℂ := fun u ↦
    χ u * ZMod.stdExpChar c
      ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
  have hshift (t : ZMod q) :
      (∑ u : (ZMod c)ˣ, f (u * linShiftUnit hd2 t)) = unitTwistedKloosterman c χ a b := by
    rw [unitTwistedKloosterman_def]
    exact Fintype.sum_equiv (Equiv.mulRight (linShiftUnit hd2 t)) _ f fun _ ↦ rfl
  have hlhs : (q : ℂ) * unitTwistedKloosterman c χ a b =
      ∑ u : (ZMod c)ˣ, ∑ t : ZMod q, f (u * linShiftUnit hd2 t) := by
    rw [← sum_comm]; simp_rw [hshift]; rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [hlhs, mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
  have hdvd : q ∣ c := ⟨d, by rw [← hdq, mul_comm]⟩
  have hexp (t : ZMod q) :
      f (u * linShiftUnit hd2 t) =
        f u * ZMod.stdExpChar q
          ((((a : ZMod c) * (u : ZMod c) -
            (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)).cast : ZMod q) * t) := by
    dsimp only [f]
    have hval : ((u * linShiftUnit hd2 t : (ZMod c)ˣ) : ZMod c) =
        (u : ZMod c) * (1 + (d : ZMod c) * (t.val : ZMod c)) := rfl
    have hinv : (((u * linShiftUnit hd2 t)⁻¹ : (ZMod c)ˣ) : ZMod c) =
        ((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (1 - (d : ZMod c) * (t.val : ZMod c)) := by
      rw [mul_inv_rev, Units.val_mul, mul_comm]; rfl
    rw [hχ u t, hval, hinv, mul_assoc (χ u)]
    congr 1
    rw [show (a : ZMod c) * ((u : ZMod c) * (1 + (d : ZMod c) * (t.val : ZMod c))) +
          (b : ZMod c) * (((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (1 - (d : ZMod c) * (t.val : ZMod c))) =
        ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) +
          (d : ZMod c) *
            (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) *
              (t.val : ZMod c)) by ring,
      ZMod.stdExpChar_add, ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := hdvd),
      map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.castHom_apply]
  simp_rw [hexp, ← mul_sum, ZMod.sum_stdExpChar_mul q]
  split_ifs <;> ring

private lemma unitTwistedKloosterman_prime_mul_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (χ₀ : (ZMod (p ^ (m - 1)))ˣ → ℂ) (a b : ℤ) :
    unitTwistedKloosterman (p ^ m)
        (fun u ↦ χ₀ (ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le m 1)) u))
        ((p : ℤ) * a) ((p : ℤ) * b) =
      (p : ℂ) * unitTwistedKloosterman (p ^ (m - 1)) χ₀ a b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hle : m - 1 ≤ m := Nat.sub_le m 1
  have hdvd : p ^ (m - 1) ∣ p ^ m := pow_dvd_pow p hle
  have hdq : p * p ^ (m - 1) = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  let f : (ZMod (p ^ (m - 1)))ˣ → ℂ := fun α ↦
    χ₀ α * ZMod.stdExpChar (p ^ (m - 1))
      ((a : ZMod (p ^ (m - 1))) * (α : ZMod (p ^ (m - 1))) +
        (b : ZMod (p ^ (m - 1))) * ((α⁻¹ : (ZMod (p ^ (m - 1)))ˣ) : ZMod (p ^ (m - 1))))
  have hterm (u : (ZMod (p ^ m))ˣ) :
      χ₀ (ZMod.unitsMap hdvd u) * ZMod.stdExpChar (p ^ m)
          ((((p : ℤ) * a : ℤ) : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
            (((p : ℤ) * b : ℤ) : ZMod (p ^ m)) *
              ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) = f (ZMod.unitsMap hdvd u) := by
    dsimp only [f]; congr 1
    have hinv : ZMod.castHom hdvd (ZMod (p ^ (m - 1))) ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
        (((ZMod.unitsMap hdvd u)⁻¹ : (ZMod (p ^ (m - 1)))ˣ) : ZMod (p ^ (m - 1))) := by
      rw [← map_inv]; rfl
    rw [show (((p : ℤ) * a : ℤ) : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
          (((p : ℤ) * b : ℤ) : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
        (p : ZMod (p ^ m)) * ((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
          (b : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) by push_cast; ring,
      ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := hdvd),
      map_add, map_mul, map_mul, map_intCast, map_intCast, hinv]
    rfl
  rw [unitTwistedKloosterman_def, unitTwistedKloosterman_def]
  simp_rw [hterm]
  rw [sum_comp_surjective_hom (ZMod.unitsMap_surjective hdvd) f,
    ZMod.card_ker_unitsMap_prime_pow_sub hp (by omega) hle,
    show m - (m - 1) = 1 by omega, pow_one]

private lemma unitTwistedKloosterman_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂) {qbar₂ qbar₁ : ℤ}
    (h₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)])
    (h₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)])
    {χ : (ZMod (q₁ * q₂))ˣ → ℂ} {χ₁ : (ZMod q₁)ˣ → ℂ} {χ₂ : (ZMod q₂)ˣ → ℂ}
    (hχ : ∀ u : (ZMod (q₁ * q₂))ˣ,
      χ u = χ₁ (ZMod.unitsMap (dvd_mul_right q₁ q₂) u) *
        χ₂ (ZMod.unitsMap (dvd_mul_left q₂ q₁) u))
    (a b : ℤ) :
    unitTwistedKloosterman (q₁ * q₂) χ a b =
      unitTwistedKloosterman q₁ χ₁ (a * qbar₂) (b * qbar₂) *
        unitTwistedKloosterman q₂ χ₂ (a * qbar₁) (b * qbar₁) := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let eu : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁ × ZMod q₂)ˣ := Units.mapEquiv e.toMulEquiv
  have hchar (x : ZMod (q₁ * q₂)) :
      ZMod.stdExpChar (q₁ * q₂) x =
        ZMod.stdExpChar q₁ ((qbar₂ : ZMod q₁) * (e x).1) *
          ZMod.stdExpChar q₂ ((qbar₁ : ZMod q₂) * (e x).2) := by
    simpa [e, ZMod.chineseRemainder] using ZMod.stdExpChar_crt_split hcop h₁ h₂ 1 x
  have hprod := AddChar.twistedKloostermanSum_prod (ZMod.stdExpChar q₁) (ZMod.stdExpChar q₂)
    χ₁ χ₂
    (((a * qbar₂ : ℤ) : ZMod q₁), ((a * qbar₁ : ℤ) : ZMod q₂))
    (((b * qbar₂ : ℤ) : ZMod q₁), ((b * qbar₁ : ℤ) : ZMod q₂))
  rw [unitTwistedKloosterman_def, unitTwistedKloosterman_def, unitTwistedKloosterman_def,
    ← AddChar.twistedKloostermanSum_def (ZMod.stdExpChar q₁),
    ← AddChar.twistedKloostermanSum_def (ZMod.stdExpChar q₂), ← hprod,
    AddChar.twistedKloostermanSum_def]
  refine Fintype.sum_equiv eu.toEquiv _ _ fun u ↦ ?_
  have he1 : (MulEquiv.prodUnits (eu.toEquiv u)).1 = ZMod.unitsMap (dvd_mul_right q₁ q₂) u := by
    ext
    change (e (u : ZMod (q₁ * q₂))).1 = (ZMod.unitsMap (dvd_mul_right q₁ q₂) u : ZMod q₁)
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := dvd_mul_right q₁ q₂),
      ← ZMod.natCast_zmod_val (u : ZMod (q₁ * q₂)), map_natCast, map_natCast, Prod.fst_natCast]
  have he2 : (MulEquiv.prodUnits (eu.toEquiv u)).2 = ZMod.unitsMap (dvd_mul_left q₂ q₁) u := by
    ext
    change (e (u : ZMod (q₁ * q₂))).2 = (ZMod.unitsMap (dvd_mul_left q₂ q₁) u : ZMod q₂)
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := dvd_mul_left q₂ q₁),
      ← ZMod.natCast_zmod_val (u : ZMod (q₁ * q₂)), map_natCast, map_natCast, Prod.snd_natCast]
  rw [hχ u, ← he1, ← he2, hchar]
  simp only [AddChar.prodPhase_apply, map_add, map_mul, map_intCast, Prod.fst_add, Prod.fst_mul,
    Prod.snd_add, Prod.snd_mul, Prod.fst_intCast, Prod.snd_intCast, Int.cast_mul]
  have hu1 : ((eu.toEquiv u : ZMod q₁ × ZMod q₂).1) = (e (u : ZMod (q₁ * q₂))).1 := rfl
  have hu2 : ((((eu.toEquiv u)⁻¹ : (ZMod q₁ × ZMod q₂)ˣ) : ZMod q₁ × ZMod q₂).1) =
      (e (((u⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)))).1 := rfl
  have hv1 : ((eu.toEquiv u : ZMod q₁ × ZMod q₂).2) = (e (u : ZMod (q₁ * q₂))).2 := rfl
  have hv2 : ((((eu.toEquiv u)⁻¹ : (ZMod q₁ × ZMod q₂)ˣ) : ZMod q₁ × ZMod q₂).2) =
      (e (((u⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)))).2 := rfl
  rw [hu1, hu2, hv1, hv2]
  have hmul1 : (qbar₂ : ZMod q₁) *
        ((a : ZMod q₁) * (e (u : ZMod (q₁ * q₂))).1 +
          (b : ZMod q₁) * (e (((u⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)))).1) =
      (a : ZMod q₁) * (qbar₂ : ZMod q₁) * (e (u : ZMod (q₁ * q₂))).1 +
        (b : ZMod q₁) * (qbar₂ : ZMod q₁) *
          (e (((u⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)))).1 := by ring
  have hmul2 : (qbar₁ : ZMod q₂) *
        ((a : ZMod q₂) * (e (u : ZMod (q₁ * q₂))).2 +
          (b : ZMod q₂) * (e (((u⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)))).2) =
      (a : ZMod q₂) * (qbar₁ : ZMod q₂) * (e (u : ZMod (q₁ * q₂))).2 +
        (b : ZMod q₂) * (qbar₁ : ZMod q₂) *
          (e (((u⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)))).2 := by ring
  rw [hmul1, hmul2]

private lemma card_unit_sq_eq_one_two_pow_le_four {k : ℕ} (hk : 2 ≤ k) :
    #{u : (ZMod (2 ^ k))ˣ | (u : ZMod (2 ^ k)) ^ 2 = 1} ≤ 4 := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  let S : Finset ℕ := {1, 1 + 2 ^ (k - 1), 2 ^ (k - 1) - 1, 2 ^ k - 1}
  have hS_card : S.card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  refine le_trans ?_ hS_card
  refine Finset.card_le_card_of_injOn (fun u ↦ (u : ZMod (2 ^ k)).val) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ h ↦ Units.ext (ZMod.val_injective _ h))
  rw [mem_coe, mem_filter] at hu
  let x := (u : ZMod (2 ^ k)).val
  have hxlt : x < 2 ^ k := ZMod.val_lt _
  have hxodd : Odd x := Nat.odd_iff.mpr (by
    have := (ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))
    rwa [Nat.coprime_two_right, Nat.odd_iff] at this)
  have hdvd : 2 ^ k ∣ (x - 1) * (x + 1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, Nat.cast_sub hxodd.pos, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    linear_combination hu.2)
  obtain ⟨m, hm⟩ : 2 ∣ x - 1 := by obtain ⟨r, hr⟩ := hxodd; exact ⟨r, by omega⟩
  have hx_pos : 1 ≤ x := hxodd.pos
  have hm1 : x + 1 = 2 * (m + 1) := by omega
  have hdvd' : 2 ^ (k - 2) ∣ m * (m + 1) := by
    rw [show 2 ^ k = 4 * 2 ^ (k - 2) by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega],
      show (x - 1) * (x + 1) = 4 * (m * (m + 1)) by rw [hm, hm1]; ring] at hdvd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp hdvd
  have hpow2 : 2 ^ k = 2 * 2 ^ (k - 2) * 2 := by
    rw [show 2 * 2 ^ (k - 2) * 2 = 2 ^ 2 * 2 ^ (k - 2) by ring, ← pow_add,
      show 2 + (k - 2) = k by omega]
  have hpow1 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hpos : 0 < 2 ^ (k - 2) := pow_pos (by norm_num) _
  have hsplit : 2 ^ (k - 2) ∣ m ∨ 2 ^ (k - 2) ∣ m + 1 := by
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · exact Or.inl (((Nat.coprime_two_left.mpr (hm_ev.add_odd odd_one)).pow_left _
        ).dvd_of_dvd_mul_right hdvd')
    · exact Or.inr (((Nat.coprime_two_left.mpr hm_odd).pow_left _).dvd_of_dvd_mul_left hdvd')
  dsimp only [S]; rw [mem_coe]; simp only [mem_insert, mem_singleton]
  rcases hsplit with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hlt : t < 2 := by
      have : 2 * (2 ^ (k - 2) * t) < 2 ^ k := by omega
      rw [hpow2] at this; nlinarith
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> omega
  · have htpos : 1 ≤ t := by rcases eq_or_ne t 0 with rfl | _ <;> [simp at ht; omega]
    have hlt : t ≤ 2 := by
      have : 2 * (2 ^ (k - 2) * t) ≤ 2 ^ k := by omega
      rw [hpow2] at this; nlinarith
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> omega

private lemma norm_dyadicTwisted_le_of_not_dvd {m : ℕ} (hm : 3 ≤ m)
    {χ₈ : (ZMod 8)ˣ → ℂ} (hχ_norm : ∀ x, ‖χ₈ x‖ ≤ 1) {a b : ℤ}
    (hab : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b)) :
    ‖unitTwistedKloosterman (2 ^ m)
        (fun u ↦ χ₈ (ZMod.unitsMap
          (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hm) u))
        a b‖ ≤ 8 * Real.sqrt ((2 ^ m : ℕ)) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  have hd8 : 8 ∣ 2 ^ m := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hm
  by_cases hm7 : m ≤ 7
  · rw [unitTwistedKloosterman_def]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ u : (ZMod (2 ^ m))ˣ,
        ‖χ₈ (ZMod.unitsMap hd8 u) *
          ZMod.stdExpChar (2 ^ m)
            ((a : ZMod (2 ^ m)) * (u : ZMod (2 ^ m)) +
              (b : ZMod (2 ^ m)) * ((u⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)))‖ ≤ 1 := by
      intro u; rw [norm_mul, ZMod.norm_stdExpChar, mul_one]; exact hχ_norm _
    have hsum_le : ∑ u ∈ (Finset.univ : Finset (ZMod (2 ^ m))ˣ),
        ‖χ₈ (ZMod.unitsMap hd8 u) *
          ZMod.stdExpChar (2 ^ m)
            ((a : ZMod (2 ^ m)) * (u : ZMod (2 ^ m)) +
              (b : ZMod (2 ^ m)) * ((u⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)))‖ ≤
        ∑ _u ∈ (Finset.univ : Finset (ZMod (2 ^ m))ˣ), (1 : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ h1 u
    rw [Finset.sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one,
      Nat.totient_prime_pow Nat.prime_two (by omega)] at hsum_le
    refine hsum_le.trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    interval_cases m <;> norm_num
  · push Not at hm7
    let k := m / 2; let l := m - k
    have hk2 : 2 ≤ k := by omega
    have hl3 : 3 ≤ l := by omega
    have : NeZero (2 ^ l) := ⟨pow_ne_zero _ two_ne_zero⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hdq : 2 ^ l * 2 ^ k = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hd2 : 2 ^ m ∣ (2 ^ l) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow 2 (by omega)
    have hq : 2 ^ k ∣ 2 ^ m := pow_dvd_pow 2 (Nat.div_le_self m 2)
    have hχ_inv (u : (ZMod (2 ^ m))ˣ) (t : ZMod (2 ^ k)) :
        χ₈ (ZMod.unitsMap hd8 (u * linShiftUnit hd2 t)) = χ₈ (ZMod.unitsMap hd8 u) := by
      congr 1; rw [map_mul]
      suffices h1 : ZMod.unitsMap hd8 (linShiftUnit hd2 t) = 1 by rw [h1, mul_one]
      ext
      rw [ZMod.unitsMap_val, Units.val_one, ← ZMod.castHom_apply (h := hd8)]
      change ZMod.castHom hd8 (ZMod 8)
        (1 + ((2 ^ l : ℕ) : ZMod (2 ^ m)) * (t.val : ZMod (2 ^ m))) = 1
      have h8l : ((2 ^ l : ℕ) : ZMod 8) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr
          (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hl3)
      simp only [map_add, map_one, map_mul, map_natCast, h8l, zero_mul, add_zero]
    rw [unitTwistedKloosterman_eq_sum_stationary hdq hd2 hχ_inv a b, ← sum_filter]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ u ∈ univ.filter (fun u : (ZMod (2 ^ m))ˣ ↦
        (((a : ZMod (2 ^ m)) * (u : ZMod (2 ^ m)) -
          (b : ZMod (2 ^ m)) * ((u⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))).cast :
          ZMod (2 ^ k)) = 0),
        ‖χ₈ (ZMod.unitsMap hd8 u) *
          ZMod.stdExpChar (2 ^ m)
            ((a : ZMod (2 ^ m)) * (u : ZMod (2 ^ m)) +
              (b : ZMod (2 ^ m)) * ((u⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)))‖ ≤ 1 := by
      intro u _; rw [norm_mul, ZMod.norm_stdExpChar, mul_one]; exact hχ_norm _
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    let S_k := univ.filter fun w : (ZMod (2 ^ k))ˣ ↦
      (a : ZMod (2 ^ k)) * (w : ZMod (2 ^ k)) ^ 2 = (b : ZMod (2 ^ k))
    have hcard_eq : #(univ.filter fun u : (ZMod (2 ^ m))ˣ ↦
        (((a : ZMod (2 ^ m)) * (u : ZMod (2 ^ m)) -
          (b : ZMod (2 ^ m)) * ((u⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))).cast :
          ZMod (2 ^ k)) = 0) = S_k.card * 2 ^ l := by
      have hflt : (univ.filter fun u : (ZMod (2 ^ m))ˣ ↦
          (((a : ZMod (2 ^ m)) * (u : ZMod (2 ^ m)) -
            (b : ZMod (2 ^ m)) * ((u⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))).cast :
            ZMod (2 ^ k)) = 0) =
          S_k.biUnion (fun w ↦ univ.filter fun u ↦ ZMod.unitsMap hq u = w) := by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_biUnion, S_k,
          Int.cast_stationary_iff_unitsMap_sq hq]
        exact ⟨fun h ↦ ⟨ZMod.unitsMap hq u, h, rfl⟩, fun ⟨w, hw, huw⟩ ↦ huw ▸ hw⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [hflt, card_biUnion (fun w₁ _ w₂ _ hne ↦ disjoint_left.mpr fun u hu1 hu2 ↦
          hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)),
        sum_congr rfl fun w _ ↦ ZMod.card_fiber_unitsMap_prime_pow_sub (by omega : 1 ≤ k)
          (Nat.div_le_self m 2) w,
        sum_const, smul_eq_mul]
    have hSk_le : S_k.card ≤ 4 := by
      by_cases hemp : S_k.Nonempty
      · obtain ⟨w₀, hw₀⟩ := hemp
        rw [mem_filter] at hw₀
        by_cases ha2 : (2 : ℤ) ∣ a
        · have hb2 : (2 : ℤ) ∣ b := by
            have h2k : (2 : ℕ) ∣ 2 ^ k := dvd_pow_self 2 (by omega)
            have hc := congrArg (ZMod.castHom h2k (ZMod 2)) hw₀.2
            simp only [map_mul, map_pow, map_intCast,
              (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr ha2, zero_mul] at hc
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hc.symm
          exact (hab ⟨ha2, hb2⟩).elim
        · have ha_unit : IsUnit (a : ZMod (2 ^ k)) :=
            ZMod.isUnit_intCast_prime_pow_of_not_dvd Nat.prime_two k ha2
          refine le_trans ?_ (card_unit_sq_eq_one_two_pow_le_four hk2)
          refine Finset.card_le_card_of_injOn (fun w ↦ w * w₀⁻¹) (fun w hw ↦ ?_)
            (fun w₁ _ w₂ _ h ↦ mul_right_cancel h)
          rw [mem_coe, mem_filter] at hw ⊢
          refine ⟨mem_univ _, ?_⟩
          have h_eq : (w : ZMod (2 ^ k)) ^ 2 = (w₀ : ZMod (2 ^ k)) ^ 2 :=
            ha_unit.mul_left_cancel (hw.2.trans hw₀.2.symm)
          rw [Units.val_mul, mul_pow, h_eq, ← mul_pow, Units.mul_inv, one_pow]
      · rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]; omega
    rw [hcard_eq]
    have hcard_bound : (S_k.card * 2 ^ l : ℕ) ≤ 4 * 2 ^ l :=
      Nat.mul_le_mul_right _ hSk_le
    have hl_sq : ((4 * 2 ^ l : ℕ) : ℝ) ^ 2 ≤ (8 * Real.sqrt ((2 ^ m : ℕ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hlhs : ((4 * 2 ^ l : ℕ) : ℝ) ^ 2 = 16 * (2 : ℝ) ^ (2 * l) := by
        push_cast; rw [show (4 * (2 : ℝ) ^ l) ^ 2 = 16 * ((2 : ℝ) ^ l) ^ 2 by ring,
          ← pow_mul, mul_comm l 2]
      have hrhs : (8 : ℝ) ^ 2 * ((2 ^ m : ℕ) : ℝ) = 64 * (2 : ℝ) ^ m := by
        push_cast; ring
      have hpow_le : (2 : ℝ) ^ (2 * l) ≤ 2 * (2 : ℝ) ^ m := by
        have hexp : 2 * l ≤ m + 1 := by omega
        calc (2 : ℝ) ^ (2 * l) ≤ (2 : ℝ) ^ (m + 1) :=
              pow_le_pow_right₀ (by norm_num) hexp
          _ = 2 * (2 : ℝ) ^ m := by ring
      linarith
    exact (Nat.cast_le.mpr hcard_bound).trans
      (le_of_sq_le_sq hl_sq (by positivity))

private lemma norm_dyadicTwisted_le : ∀ {m : ℕ} (hm : 3 ≤ m)
    {χ₈ : (ZMod 8)ˣ → ℂ} (_hχ_norm : ∀ x, ‖χ₈ x‖ ≤ 1) (a b : ℤ),
    ‖unitTwistedKloosterman (2 ^ m)
        (fun u ↦ χ₈ (ZMod.unitsMap
          (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hm) u))
        a b‖ ≤
      8 * Real.sqrt (Nat.gcd (Int.gcd a b) (2 ^ m)) * Real.sqrt ((2 ^ m : ℕ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm χ₈ hχ_norm a b
    have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
    by_cases hab : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b
    · rcases eq_or_lt_of_le hm with rfl | hm4
      · rw [unitTwistedKloosterman_def]
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ u : (ZMod (2 ^ 3))ˣ,
            ‖χ₈ (ZMod.unitsMap dvd_rfl u) *
              ZMod.stdExpChar (2 ^ 3)
                ((a : ZMod (2 ^ 3)) * (u : ZMod (2 ^ 3)) +
                  (b : ZMod (2 ^ 3)) * ((u⁻¹ : (ZMod (2 ^ 3))ˣ) : ZMod (2 ^ 3)))‖ ≤ 1 := by
          intro u; rw [norm_mul, ZMod.norm_stdExpChar, mul_one]; exact hχ_norm _
        have hsum_le : ∑ u ∈ (Finset.univ : Finset (ZMod (2 ^ 3))ˣ),
            ‖χ₈ (ZMod.unitsMap dvd_rfl u) *
              ZMod.stdExpChar (2 ^ 3)
                ((a : ZMod (2 ^ 3)) * (u : ZMod (2 ^ 3)) +
                  (b : ZMod (2 ^ 3)) * ((u⁻¹ : (ZMod (2 ^ 3))ˣ) : ZMod (2 ^ 3)))‖ ≤
            ∑ _u ∈ (Finset.univ : Finset (ZMod (2 ^ 3))ˣ), (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ h1 u
        rw [Finset.sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one,
          show (2 ^ 3 : ℕ).totient = 4 by decide] at hsum_le
        push_cast at hsum_le
        have hgcd1 : 1 ≤ Nat.gcd (Int.gcd a b) (2 ^ 3) :=
          Nat.gcd_pos_of_pos_right _ (by decide)
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Nat.gcd (Int.gcd a b) (2 ^ 3)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hgcd1)
        have hsqrt8 : (2 : ℝ) ≤ Real.sqrt ((2 ^ 3 : ℕ) : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        refine hsum_le.trans ?_
        nlinarith
      · obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hab
        have hm1 : 3 ≤ m - 1 := by omega
        have hd8_m : 8 ∣ 2 ^ m := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hm
        have hd8_m1 : 8 ∣ 2 ^ (m - 1) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hm1
        have hcomp : (fun u : (ZMod (2 ^ m))ˣ ↦ χ₈ (ZMod.unitsMap hd8_m u)) =
            (fun u ↦ (fun w ↦ χ₈ (ZMod.unitsMap hd8_m1 w))
              (ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_le m 1)) u)) := by
          ext u; congr 1
          exact (DFunLike.congr_fun
            (ZMod.unitsMap_comp hd8_m1 (pow_dvd_pow 2 (Nat.sub_le m 1))) u).symm
        have h2p : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
        rw [hcomp, h2p,
          unitTwistedKloosterman_prime_mul_prime_pow Nat.prime_two (by omega : 2 ≤ m)
            (fun w ↦ χ₈ (ZMod.unitsMap hd8_m1 w)) a' b',
          norm_mul, show ‖((2 : ℕ) : ℂ)‖ = 2 by simp]
        have hih := ih (m - 1) (by omega) hm1 hχ_norm a' b'
        have hgcd_eq : Nat.gcd (Int.gcd (((2 : ℕ) : ℤ) * a') (((2 : ℕ) : ℤ) * b')) (2 ^ m) =
            2 * Nat.gcd (Int.gcd a' b') (2 ^ (m - 1)) := by
          have hg1 : Int.gcd (((2 : ℕ) : ℤ) * a') (((2 : ℕ) : ℤ) * b') = 2 * Int.gcd a' b' := by
            simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_left]
          rw [hg1, show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
            Nat.gcd_mul_left]
        have hpow_eq : ((2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ m = 2 * 2 ^ (m - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)])
        rw [hgcd_eq, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity),
          hpow_eq, Real.sqrt_mul (by positivity)]
        have hsq2 : Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) = 2 :=
          Real.mul_self_sqrt (by norm_num)
        calc (2 : ℝ) * ‖unitTwistedKloosterman (2 ^ (m - 1))
              (fun w ↦ χ₈ (ZMod.unitsMap hd8_m1 w)) a' b'‖
            ≤ 2 * (8 * Real.sqrt (Nat.gcd (Int.gcd a' b') (2 ^ (m - 1))) *
                Real.sqrt ((2 ^ (m - 1) : ℕ))) :=
              mul_le_mul_of_nonneg_left hih (by norm_num)
          _ = 8 * (Real.sqrt 2 * Real.sqrt (Nat.gcd (Int.gcd a' b') (2 ^ (m - 1)))) *
                (Real.sqrt 2 * Real.sqrt ((2 ^ (m - 1) : ℕ))) := by
              conv_lhs => rw [← hsq2]
              ring
    · have hcop2 : Nat.Coprime 2 (Int.gcd a b) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun hd2 ↦
          hab ⟨Int.ofNat_dvd_left.mpr (hd2.trans (Nat.gcd_dvd_left _ _)),
            Int.ofNat_dvd_left.mpr (hd2.trans (Nat.gcd_dvd_right _ _))⟩
      have hgcd1 : Nat.gcd (Int.gcd a b) (2 ^ m) = 1 :=
        Nat.coprime_iff_gcd_eq_one.mp (hcop2.symm.pow_right m)
      rw [hgcd1, Nat.cast_one, Real.sqrt_one, mul_one]
      exact norm_dyadicTwisted_le_of_not_dvd hm hχ_norm hab

private lemma card_unit_sq_eq_one_odd_prime_pow_le_two {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    #{u : (ZMod (p ^ k))ˣ | (u : ZMod (p ^ k)) ^ 2 = 1} ≤ 2 := by
  let S : Finset ℕ := {1, p ^ k - 1}
  have hS_card : S.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  refine (Finset.card_le_card_of_injOn (fun (u : (ZMod (p ^ k))ˣ) ↦ (u : ZMod (p ^ k)).val)
    (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ h ↦ Units.ext (ZMod.val_injective _ h))).trans hS_card
  rw [mem_coe, mem_filter] at hu
  let x := (u : ZMod (p ^ k)).val
  have hxlt : x < p ^ k := ZMod.val_lt _
  have hcop : Nat.Coprime x p :=
    (ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_pow_self p (by omega))
  have hxpos : 1 ≤ x := Nat.pos_of_ne_zero fun hx0 ↦ by
    rw [hx0, Nat.coprime_zero_left] at hcop; exact hp.ne_one hcop
  have hdvd : p ^ k ∣ (x - 1) * (x + 1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, Nat.cast_sub hxpos, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    linear_combination hu.2)
  have hnot_both : ¬ (p ∣ x - 1 ∧ p ∣ x + 1) := fun ⟨h1, h2⟩ ↦ by
    have hd2 : p ∣ 2 := by
      have := Nat.dvd_sub h2 h1
      rwa [show x + 1 - (x - 1) = 2 by omega] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  dsimp only [S]; rw [mem_coe]; simp only [mem_insert, mem_singleton]
  by_cases hp1 : p ∣ x - 1
  · have hcop2 : Nat.Coprime (p ^ k) (x + 1) :=
      (hp.coprime_iff_not_dvd.mpr fun h2 ↦ hnot_both ⟨hp1, h2⟩).pow_left k
    have hd1 : p ^ k ∣ x - 1 := hcop2.dvd_of_dvd_mul_right hdvd
    rcases eq_or_ne (x - 1) 0 with h0 | hne
    · left; omega
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd1) (by omega)
  · have hcop1 : Nat.Coprime (p ^ k) (x - 1) :=
      (hp.coprime_iff_not_dvd.mpr hp1).pow_left k
    have hd2 : p ^ k ∣ x + 1 := hcop1.dvd_of_dvd_mul_left hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < x + 1) hd2
    right; omega

private lemma norm_odd_prime_pow_odd_fiber_le {p k : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) {v : (ZMod (p ^ (2 * k + 1)))ˣ}
    (hv : (a : ZMod (p ^ (2 * k + 1))) * (v : ZMod (p ^ (2 * k + 1))) ^ 2 = b) :
    ‖∑ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ (2 * k + 1)))ˣ ↦
        ZMod.unitsMap (pow_dvd_pow p (by omega : k ≤ 2 * k + 1)) u =
          ZMod.unitsMap (pow_dvd_pow p (by omega : k ≤ 2 * k + 1)) v),
      ZMod.stdExpChar (p ^ (2 * k + 1))
        ((a : ZMod (p ^ (2 * k + 1))) * (u : ZMod (p ^ (2 * k + 1))) +
          (b : ZMod (p ^ (2 * k + 1))) *
            ((u⁻¹ : (ZMod (p ^ (2 * k + 1)))ˣ) : ZMod (p ^ (2 * k + 1))))‖ ≤
      Real.sqrt ((p ^ (2 * k + 1) : ℕ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let c := p ^ (2 * k + 1); let q := p ^ k; let d := p ^ (k + 1)
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero d := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero c := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hq : q ∣ c := pow_dvd_pow p (by omega)
  have hp_c : p ∣ c := dvd_pow_self p (by omega)
  have hqd : q * d = c := by dsimp only [q, d, c]; rw [← pow_add]; congr 1; omega
  let uMap : ZMod d → (ZMod c)ˣ := fun y ↦ v * Int.quadUnit hk y
  have huMap_inj : Function.Injective uMap := fun y₁ y₂ heq ↦ by
    have hval := congrArg Units.val (mul_left_cancel heq)
    rw [Int.val_quadUnit, Int.val_quadUnit] at hval
    have hmul : ((q * y₁.val : ℕ) : ZMod c) = ((q * y₂.val : ℕ) : ZMod c) := by
      push_cast; linear_combination hval
    have hpos_q : 0 < q := pow_pos hp.pos k
    have hnat := congrArg ZMod.val hmul
    rw [ZMod.val_natCast_of_lt (hqd ▸ Nat.mul_lt_mul_of_pos_left y₁.val_lt hpos_q),
      ZMod.val_natCast_of_lt (hqd ▸ Nat.mul_lt_mul_of_pos_left y₂.val_lt hpos_q)] at hnat
    exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_left hpos_q hnat)
  let S := Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = ZMod.unitsMap hq v)
  have himg : Finset.univ.image uMap = S := by
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · rcases mem_image.mp hu with ⟨y, _, rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hq1 : ZMod.unitsMap hq (Int.quadUnit hk y) = 1 := Units.ext <| by
        rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hq), Int.val_quadUnit]
        change ZMod.castHom hq (ZMod q) (1 + (q : ZMod c) * (y.val : ZMod c)) = 1
        simp only [map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
      dsimp only [uMap]; rw [map_mul, hq1, mul_one]
    · rw [Finset.card_image_of_injective _ huMap_inj, card_univ, ZMod.card,
        ZMod.card_fiber_unitsMap_prime_pow_sub hk (by omega : k ≤ 2 * k + 1),
        show 2 * k + 1 - k = k + 1 by omega]
  change ‖∑ u ∈ S, ZMod.stdExpChar c
    ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))‖ ≤ _
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ huMap_inj h)]
  have hbv : (b : ZMod c) * ((v⁻¹ : (ZMod c)ˣ) : ZMod c) = (a : ZMod c) * (v : ZMod c) := by
    rw [← hv]; linear_combination (a : ZMod c) * (v : ZMod c) * v.val_inv
  have hdq_p : p ^ (2 * k) * p = c := by dsimp only [c]; rw [← pow_succ]
  let r_p : ZMod p := (a : ZMod p) * (ZMod.unitsMap hp_c v : ZMod p)
  have hterm (y : ZMod d) :
      ZMod.stdExpChar c
          ((a : ZMod c) * (uMap y : ZMod c) +
            (b : ZMod c) * (((uMap y)⁻¹ : (ZMod c)ˣ) : ZMod c)) =
        ZMod.stdExpChar c (2 * (a : ZMod c) * (v : ZMod c)) *
          ZMod.stdAddChar (r_p * (y.val : ZMod p) ^ 2) := by
    have hq2 : (q : ZMod c) ^ 2 = ((p ^ (2 * k) : ℕ) : ZMod c) := by
      dsimp only [q]; push_cast; rw [← pow_mul, mul_comm k 2]
    have hval : (uMap y : ZMod c) = (v : ZMod c) * (1 + (q : ZMod c) * (y.val : ZMod c)) := by
      dsimp only [uMap]; rw [Units.val_mul, Int.val_quadUnit]
    have hinv : (((uMap y)⁻¹ : (ZMod c)ˣ) : ZMod c) = ((v⁻¹ : (ZMod c)ˣ) : ZMod c) *
        (1 - (q : ZMod c) * (y.val : ZMod c) +
          ((p ^ (2 * k) : ℕ) : ZMod c) * (y.val : ZMod c) ^ 2) := by
      dsimp only [uMap]; rw [mul_inv_rev, Units.val_mul, mul_comm, Int.val_inv_quadUnit]
      dsimp only [q] at hq2 ⊢
      rw [mul_pow, hq2]
    have hphase : (a : ZMod c) * (uMap y : ZMod c) +
          (b : ZMod c) * (((uMap y)⁻¹ : (ZMod c)ˣ) : ZMod c) =
        2 * (a : ZMod c) * (v : ZMod c) +
          ((p ^ (2 * k) : ℕ) : ZMod c) *
            ((a : ZMod c) * (v : ZMod c) * (y.val : ZMod c) ^ 2) := by
      rw [hval, hinv]
      linear_combination
        (1 - (q : ZMod c) * (y.val : ZMod c) +
          ((p ^ (2 * k) : ℕ) : ZMod c) * (y.val : ZMod c) ^ 2) * hbv
    rw [hphase, ZMod.stdExpChar_add, ZMod.stdExpChar_mul_of_mul_eq hdq_p]
    congr 1
    rw [ZMod.stdExpChar_eq_stdAddChar]
    congr 1
    dsimp only [r_p]
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hp_c), ← ZMod.castHom_apply (h := hp_c)]
    simp only [map_mul, map_pow, map_intCast, map_natCast]
  simp_rw [hterm, ← mul_sum]
  have hr_ne : r_p ≠ 0 :=
    mul_ne_zero (fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0))
      (ZMod.unitsMap hp_c v).ne_zero
  have hr_cop : (r_p.val : ℤ).gcd (p : ℤ) = 1 := by
    have hr_pos : 0 < r_p.val := Nat.pos_of_ne_zero fun h0 ↦
      hr_ne (ZMod.val_injective p (by simpa using h0))
    exact hp.coprime_iff_not_dvd.mpr
      (fun hdv ↦ absurd (Nat.le_of_dvd hr_pos hdv) (by linarith [r_p.val_lt])) |>.symm
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  have hquad_norm : ‖ZMod.quadGaussSum (r_p.val : ℤ) p‖ = Real.sqrt p := by
    have hconj := ZMod.conj_mul_quadGaussSum_of_odd hodd_p hr_cop
    have hnsq : (‖ZMod.quadGaussSum (r_p.val : ℤ) p‖ : ℝ) ^ 2 = (p : ℝ) := by
      have := congrArg Complex.re hconj
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at this
      simpa using this
    exact (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hnsq.symm |>.symm
  have hsum_d : (∑ y : ZMod d, ZMod.stdAddChar (r_p * (y.val : ZMod p) ^ 2)) =
      (q : ℂ) * ZMod.quadGaussSum (r_p.val : ℤ) p := by
    rw [ZMod.sum_comp_natCast_val (dvd_pow_self p (by omega) : p ∣ d)
        (fun z : ZMod p ↦ ZMod.stdAddChar (r_p * z ^ 2)),
      show d / p = q by dsimp only [d, q]; rw [pow_succ, Nat.mul_div_cancel _ hp.pos],
      nsmul_eq_mul, ZMod.quadGaussSum_eq_sum_stdAddChar]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hsum_d, norm_mul, ZMod.norm_stdExpChar, one_mul, norm_mul, hquad_norm]
  have hq_norm : ‖(q : ℂ)‖ = (p : ℝ) ^ k := by dsimp only [q]; simp
  have hsqrt_c : Real.sqrt ((p ^ (2 * k + 1) : ℕ) : ℝ) = (p : ℝ) ^ k * Real.sqrt p := by
    rw [pow_succ, pow_mul', Nat.cast_mul, Real.sqrt_mul (by positivity),
      Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_pow]
  rw [hq_norm, hsqrt_c]

private lemma val_unitsMap_eq_mod {d c : ℕ} [NeZero c] (hd : d ∣ c) (u : (ZMod c)ˣ) :
    ((ZMod.unitsMap hd u : (ZMod d)ˣ) : ZMod d).val = (u : ZMod c).val % d := by
  rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hd)]
  conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod c)]
  rw [map_natCast, ZMod.val_natCast]

private lemma jacobiSym_val_unitsMap {d c b : ℕ} [NeZero c] (hd : d ∣ c) (hb : b ∣ d)
    (u : (ZMod c)ˣ) :
    jacobiSym (((ZMod.unitsMap hd u : (ZMod d)ˣ) : ZMod d).val : ℤ) b =
      jacobiSym ((u : ZMod c).val : ℤ) b := by
  rw [val_unitsMap_eq_mod hd u]
  have hmod : ((u : ZMod c).val % d : ℕ) ≡ (u : ZMod c).val [MOD b] :=
    (Nat.mod_modEq _ d).of_dvd hb
  have hmodZ : (((u : ZMod c).val % d : ℕ) : ℤ) ≡ ((u : ZMod c).val : ℤ) [ZMOD (b : ℤ)] :=
    Int.natCast_modEq_iff.mpr hmod
  rw [jacobiSym.mod_left, hmodZ.eq, ← jacobiSym.mod_left]

private lemma norm_oddPrimePowTwisted_le_of_not_dvd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 2 ≤ m) {χ_p : (ZMod p)ˣ → ℂ} (hχ_norm : ∀ x, ‖χ_p x‖ ≤ 1) {a b : ℤ}
    (hab : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ‖unitTwistedKloosterman (p ^ m)
        (fun u ↦ χ_p (ZMod.unitsMap (dvd_pow_self p (by omega)) u))
        a b‖ ≤ 2 * Real.sqrt ((p ^ m : ℕ)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨k, hk_def⟩ : ∃ k, m / 2 = k := ⟨m / 2, rfl⟩
  obtain ⟨l, hl_def⟩ : ∃ l, m - k = l := ⟨m - k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hl1 : 1 ≤ l := by omega
  have : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdq : p ^ l * p ^ k = p ^ m := by rw [← pow_add, show l + k = m by omega]
  have hd2 : p ^ m ∣ (p ^ l) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  have hq : p ^ k ∣ p ^ m := pow_dvd_pow p (by omega)
  have hp_m : p ∣ p ^ m := dvd_pow_self p (by omega)
  have hp_k : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hχ_inv (u : (ZMod (p ^ m))ˣ) (t : ZMod (p ^ k)) :
      χ_p (ZMod.unitsMap hp_m (u * linShiftUnit hd2 t)) = χ_p (ZMod.unitsMap hp_m u) := by
    congr 1; rw [map_mul]
    suffices h1 : ZMod.unitsMap hp_m (linShiftUnit hd2 t) = 1 by rw [h1, mul_one]
    ext
    rw [ZMod.unitsMap_val, Units.val_one, ← ZMod.castHom_apply (h := hp_m)]
    change ZMod.castHom hp_m (ZMod p)
      (1 + ((p ^ l : ℕ) : ZMod (p ^ m)) * (t.val : ZMod (p ^ m))) = 1
    have hpl : ((p ^ l : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p (by omega))
    simp only [map_add, map_one, map_mul, map_natCast, hpl, zero_mul, add_zero]
  rw [unitTwistedKloosterman_eq_sum_stationary hdq hd2 hχ_inv a b, ← sum_filter]
  let S_k := univ.filter fun w : (ZMod (p ^ k))ˣ ↦
    (a : ZMod (p ^ k)) * (w : ZMod (p ^ k)) ^ 2 = (b : ZMod (p ^ k))
  have hflt : (univ.filter fun u : (ZMod (p ^ m))ˣ ↦
      (((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) -
        (b : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))).cast :
        ZMod (p ^ k)) = 0) =
      S_k.biUnion (fun w ↦ univ.filter fun u ↦ ZMod.unitsMap hq u = w) := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_biUnion, S_k,
      Int.cast_stationary_iff_unitsMap_sq hq]
    exact ⟨fun h ↦ ⟨ZMod.unitsMap hq u, h, rfl⟩, fun ⟨w, hw, huw⟩ ↦ huw ▸ hw⟩
  rw [hflt, sum_biUnion (fun w₁ _ w₂ _ hne ↦ disjoint_left.mpr fun u hu1 hu2 ↦
      hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2))]
  by_cases hemp : S_k.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hemp
    rw [mem_filter] at hw₀
    have ha : ¬ (p : ℤ) ∣ a := fun ha_dvd ↦ by
      have hc := congrArg (ZMod.castHom hp_k (ZMod p)) hw₀.2
      simp only [map_mul, map_pow, map_intCast,
        (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha_dvd, zero_mul] at hc
      exact hab ⟨ha_dvd, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hc.symm⟩
    have ha_unit : IsUnit (a : ZMod (p ^ k)) :=
      ZMod.isUnit_intCast_prime_pow_of_not_dvd hp k ha
    have hSk_le : S_k.card ≤ 2 := by
      refine le_trans ?_ (card_unit_sq_eq_one_odd_prime_pow_le_two hp hp2 hk1)
      refine Finset.card_le_card_of_injOn (fun w ↦ w * w₀⁻¹) (fun w hw ↦ ?_)
        (fun w₁ _ w₂ _ h ↦ mul_right_cancel h)
      rw [mem_coe, mem_filter] at hw ⊢
      refine ⟨mem_univ _, ?_⟩
      have h_eq : (w : ZMod (p ^ k)) ^ 2 = (w₀ : ZMod (p ^ k)) ^ 2 :=
        ha_unit.mul_left_cancel (hw.2.trans hw₀.2.symm)
      rw [Units.val_mul, mul_pow, h_eq, ← mul_pow, Units.mul_inv, one_pow]
    refine (norm_sum_le _ _).trans ?_
    have hfiber_le : ∀ w ∈ S_k,
        ‖∑ u ∈ univ.filter (fun u : (ZMod (p ^ m))ˣ ↦ ZMod.unitsMap hq u = w),
          χ_p (ZMod.unitsMap hp_m u) * ZMod.stdExpChar (p ^ m)
            ((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
              (b : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)))‖ ≤
          Real.sqrt ((p ^ m : ℕ)) := by
      intro w hw
      have hconst : ∀ u ∈ univ.filter (fun u : (ZMod (p ^ m))ˣ ↦ ZMod.unitsMap hq u = w),
          χ_p (ZMod.unitsMap hp_m u) * ZMod.stdExpChar (p ^ m)
            ((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
              (b : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) =
          χ_p (ZMod.unitsMap hp_k w) * ZMod.stdExpChar (p ^ m)
            ((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
              (b : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) := by
        intro u hu
        congr 2
        rw [← (mem_filter.mp hu).2]
        exact (DFunLike.congr_fun (ZMod.unitsMap_comp hp_k hq) u).symm
      rw [sum_congr rfl hconst, ← mul_sum, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχ_norm _)).trans ?_
      rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
      · subst hr
        have hkr : k = r := by omega
        have : Fact p.Prime := ⟨hp⟩
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ u ∈ univ.filter (fun u : (ZMod (p ^ (2 * r)))ˣ ↦ ZMod.unitsMap hq u = w),
            ‖ZMod.stdExpChar (p ^ (2 * r))
              ((a : ZMod (p ^ (2 * r))) * (u : ZMod (p ^ (2 * r))) +
                (b : ZMod (p ^ (2 * r))) *
                  ((u⁻¹ : (ZMod (p ^ (2 * r)))ˣ) : ZMod (p ^ (2 * r))))‖ ≤
              1 := fun u _ ↦ by rw [ZMod.norm_stdExpChar]
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          ZMod.card_fiber_unitsMap_prime_pow_sub hk1 (by omega : k ≤ 2 * r) w,
          show 2 * r - k = r by omega, pow_mul', Nat.cast_pow, Nat.cast_pow,
          Real.sqrt_sq (by positivity), Nat.cast_pow]
      · subst hr
        have hkr : k = r := by omega
        subst hkr
        rw [mem_filter] at hw
        obtain ⟨v, hv_eq, hv_sq⟩ := ZMod.exists_unit_mul_sq_eq_of_prime_pow hp hp2 hk1
          (by omega : k ≤ 2 * k + 1) ha hw.2
        have hset_eq : (univ.filter fun u : (ZMod (p ^ (2 * k + 1)))ˣ ↦
            ZMod.unitsMap hq u = w) =
          (univ.filter fun u : (ZMod (p ^ (2 * k + 1)))ˣ ↦
            ZMod.unitsMap (pow_dvd_pow p (by omega : k ≤ 2 * k + 1)) u =
              ZMod.unitsMap (pow_dvd_pow p (by omega : k ≤ 2 * k + 1)) v) := by
          simp_rw [hv_eq]
        exact hset_eq ▸ norm_odd_prime_pow_odd_fiber_le hp hp2 hk1 ha hv_sq
    refine (Finset.sum_le_sum hfiber_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSk_le) (Real.sqrt_nonneg _)
  · rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty, norm_zero]; positivity

private lemma norm_oddPrimePow_jacobi_le : ∀ {p m : ℕ} (_hp : p.Prime) (_hp2 : p ≠ 2)
    (_hm : 1 ≤ m) (e : ℕ) (a b : ℤ),
    ‖unitTwistedKloosterman (p ^ m)
        (fun u ↦ (jacobiSym ((u : ZMod (p ^ m)).val : ℤ) p : ℂ) ^ e)
        a b‖ ≤
      2 * Real.sqrt (Nat.gcd (Int.gcd a b) (p ^ m)) * Real.sqrt ((p ^ m : ℕ)) := by
  intro p m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hp hp2 hm e a b
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    have hp_m : p ∣ p ^ m := dvd_pow_self p (by omega)
    let χ_p : (ZMod p)ˣ → ℂ := fun w ↦ (jacobiSym ((w : ZMod p).val : ℤ) p : ℂ) ^ e
    have hχ_eq : (fun u : (ZMod (p ^ m))ˣ ↦
          (jacobiSym ((u : ZMod (p ^ m)).val : ℤ) p : ℂ) ^ e) =
        (fun u ↦ χ_p (ZMod.unitsMap hp_m u)) := by
      ext u; dsimp only [χ_p]; congr 2
      exact (jacobiSym_val_unitsMap hp_m dvd_rfl u).symm
    have hgcd_unit (x : (ZMod p)ˣ) : (((x : ZMod p).val : ℤ)).gcd p = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (ZMod.val_coe_unit_coprime x).gcd_eq_one
    have hχ_norm : ∀ x : (ZMod p)ˣ, ‖χ_p x‖ ≤ 1 := fun x ↦ by
      dsimp only [χ_p]; rw [norm_pow]
      have hsq := jacobiSym.sq_one (hgcd_unit x)
      have hn : ‖(jacobiSym ((x : ZMod p).val : ℤ) p : ℂ)‖ = 1 := by
        rcases sq_eq_one_iff.mp hsq with h1 | hn1 <;> [rw [h1]; rw [hn1]] <;> simp
      rw [hn, one_pow]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [pow_one]
      rcases Nat.even_or_odd e with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h1 : ∀ u : (ZMod p)ˣ,
            (jacobiSym ((u : ZMod p).val : ℤ) p : ℂ) ^ (r + r) = 1 := fun u ↦ by
          rw [← two_mul, pow_mul, ← Int.cast_pow, jacobiSym.sq_one (hgcd_unit u),
            Int.cast_one, one_pow]
        have heq_kloos : unitTwistedKloosterman p
            (fun u ↦ (jacobiSym ((u : ZMod p).val : ℤ) p : ℂ) ^ (r + r)) a b =
            Int.kloostermanSum a b p := by
          rw [unitTwistedKloosterman_def]; simp_rw [h1, one_mul]
          exact (Int.kloostermanSum_eq_sum a b p).symm
        rw [heq_kloos]
        exact Int.norm_kloostermanSum_prime_le_two_mul_sqrt_gcd hp a b
      · have h1 : ∀ u : (ZMod p)ˣ,
            (jacobiSym ((u : ZMod p).val : ℤ) p : ℂ) ^ (2 * r + 1) =
              (quadraticChar (ZMod p) (u : ZMod p) : ℂ) := fun u ↦ by
          rw [pow_succ, pow_mul, ← Int.cast_pow, jacobiSym.sq_one (hgcd_unit u),
            Int.cast_one, one_pow, one_mul, ← jacobiSym.legendreSym.to_jacobiSym,
            legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
        have heq_salie : unitTwistedKloosterman p
            (fun u ↦ (jacobiSym ((u : ZMod p).val : ℤ) p : ℂ) ^ (2 * r + 1)) a b =
            AddChar.salieSum (ZMod.stdAddChar (N := p)) (a : ZMod p) (b : ZMod p) := by
          rw [unitTwistedKloosterman_def]
          simp_rw [h1, ZMod.stdExpChar_eq_stdAddChar]
          exact (AddChar.salieSum_eq_sum (ZMod.stdAddChar (N := p)) (a : ZMod p) (b : ZMod p)).symm
        have hψ_ne : (ZMod.stdAddChar (N := p)) ≠ 1 := fun h1_char ↦ by
          have := DFunLike.congr_fun h1_char (1 : ZMod p)
          rw [one_apply, ← ZMod.stdExpChar_eq_stdAddChar, ZMod.stdExpChar_def,
            ZMod.val_one p, Nat.cast_one, CircleMethod.stdExp_def] at this
          have hnorm := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one (1 / (p : ℝ))
          rw [CircleMethod.stdExp_def,
            show (2 : ℂ) * Real.pi * Complex.I * ((1 / (p : ℝ) : ℝ) : ℂ) =
              2 * Real.pi * Complex.I * (1 / (p : ℂ)) by push_cast; rfl] at hnorm
          simp only [one_div] at this hnorm
          push_cast at this
          rw [this, sub_self, norm_zero] at hnorm
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le.lt_of_ne' hp2
          have hp_inv_lt : (p : ℝ)⁻¹ < 1 / 2 := by
            rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
          have hdist : Real.distInt (p : ℝ)⁻¹ = (p : ℝ)⁻¹ := by
            rw [Real.distInt_def, round_eq_zero_iff.mpr
              ⟨by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < p)], hp_inv_lt⟩,
              Int.cast_zero, sub_zero, abs_of_pos (by positivity)]
          rw [hdist] at hnorm
          linarith [inv_pos.mpr (by linarith : (0 : ℝ) < p)]
        have hchar_ne2 : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
        have hb_salie := AddChar.norm_salieSum_le_two_mul_sqrt_card hchar_ne2 hψ_ne
          (a : ZMod p) (b : ZMod p)
        rw [ZMod.card p] at hb_salie
        have hgcd1 : (1 : ℝ) ≤ Real.sqrt (Nat.gcd (Int.gcd a b) p) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.gcd_pos_of_pos_right _ hp.pos)
        rw [heq_salie]
        nlinarith [hb_salie, Real.sqrt_nonneg p]
    · by_cases hab : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
      · obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hab
        have hm1 : 1 ≤ m - 1 := by omega
        have hp_m1 : p ∣ p ^ (m - 1) := dvd_pow_self p (by omega)
        have : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hcomp : (fun u : (ZMod (p ^ m))ˣ ↦ χ_p (ZMod.unitsMap hp_m u)) =
            (fun u ↦ (fun w : (ZMod (p ^ (m - 1)))ˣ ↦
              (jacobiSym ((w : ZMod (p ^ (m - 1))).val : ℤ) p : ℂ) ^ e)
                (ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le m 1)) u)) := by
          ext u; dsimp only [χ_p]; congr 2
          rw [jacobiSym_val_unitsMap hp_m dvd_rfl u,
            jacobiSym_val_unitsMap (pow_dvd_pow p (Nat.sub_le m 1)) hp_m1 u]
        rw [hχ_eq, hcomp,
          unitTwistedKloosterman_prime_mul_prime_pow hp (by omega : 2 ≤ m)
            (fun w : (ZMod (p ^ (m - 1)))ˣ ↦
              (jacobiSym ((w : ZMod (p ^ (m - 1))).val : ℤ) p : ℂ) ^ e) a' b',
          norm_mul, show ‖(p : ℂ)‖ = (p : ℝ) by simp]
        have hih := ih (m - 1) (by omega) hp hp2 hm1 e a' b'
        have hgcd_eq : Nat.gcd (Int.gcd ((p : ℤ) * a') ((p : ℤ) * b')) (p ^ m) =
            p * Nat.gcd (Int.gcd a' b') (p ^ (m - 1)) := by
          have hg1 : Int.gcd ((p : ℤ) * a') ((p : ℤ) * b') = p * Int.gcd a' b' := by
            simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_left]
          rw [hg1, show p ^ m = p * p ^ (m - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)], Nat.gcd_mul_left]
        have hpow_eq : ((p ^ m : ℕ) : ℝ) = (p : ℝ) * ((p ^ (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast (show p ^ m = p * p ^ (m - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)])
        rw [hgcd_eq, Nat.cast_mul, Real.sqrt_mul (by positivity),
          hpow_eq, Real.sqrt_mul (by positivity)]
        have hsqp : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc (p : ℝ) * ‖unitTwistedKloosterman (p ^ (m - 1))
              (fun w ↦ (jacobiSym ((w : ZMod (p ^ (m - 1))).val : ℤ) p : ℂ) ^ e) a' b'‖
            ≤ (p : ℝ) * (2 * Real.sqrt (Nat.gcd (Int.gcd a' b') (p ^ (m - 1))) *
                Real.sqrt ((p ^ (m - 1) : ℕ))) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = 2 * (Real.sqrt p * Real.sqrt (Nat.gcd (Int.gcd a' b') (p ^ (m - 1)))) *
                (Real.sqrt p * Real.sqrt ((p ^ (m - 1) : ℕ))) := by
              conv_lhs => rw [← hsqp]
              ring
      · have hcop_p : Nat.Coprime p (Int.gcd a b) :=
          hp.coprime_iff_not_dvd.mpr fun hdp ↦
            hab ⟨Int.ofNat_dvd_left.mpr (hdp.trans (Nat.gcd_dvd_left _ _)),
              Int.ofNat_dvd_left.mpr (hdp.trans (Nat.gcd_dvd_right _ _))⟩
        have hgcd1 : Nat.gcd (Int.gcd a b) (p ^ m) = 1 :=
          Nat.coprime_iff_gcd_eq_one.mp (hcop_p.symm.pow_right m)
        rw [hχ_eq, hgcd1, Nat.cast_one, Real.sqrt_one, mul_one]
        exact norm_oddPrimePowTwisted_le_of_not_dvd hp hp2 (by omega) hχ_norm hab

private lemma norm_oddComposite_jacobi_le {c : ℕ} (hc_odd : Odd c) {d : ℕ} (hd : d ∣ c)
    (k : ℕ) (a b : ℤ) :
    ‖unitTwistedKloosterman c
        (fun u ↦ (jacobiSym ((u : ZMod c).val : ℤ) d : ℂ) ^ k)
        a b‖ ≤
      (2 : ℝ) ^ c.primeFactors.card *
        Real.sqrt (Nat.gcd (Int.gcd a b) c) * Real.sqrt c := by
  classical
  induction c using Nat.recOnPrimeCoprime generalizing d a b with
  | zero => exact absurd hc_odd (by decide)
  | prime_pow q m hq =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [pow_zero] at hd ⊢
      obtain rfl := Nat.eq_one_of_dvd_one hd
      rw [unitTwistedKloosterman_def]
      simp only [Nat.primeFactors_one, card_empty, pow_zero, one_mul, Nat.gcd_one_right,
        Nat.cast_one, Real.sqrt_one, mul_one, jacobiSym.one_right, Int.cast_one, one_pow]
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ u ∈ (Finset.univ : Finset (ZMod 1)ˣ),
          ‖ZMod.stdExpChar 1 ((a : ZMod 1) * (u : ZMod 1) +
            (b : ZMod 1) * ((u⁻¹ : (ZMod 1)ˣ) : ZMod 1))‖ ≤ 1 :=
        fun u _ ↦ by rw [ZMod.norm_stdExpChar]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
      norm_num
    · have hq2 : q ≠ 2 := fun h2 ↦ by
        subst h2
        exact Nat.not_even_iff_odd.mpr hc_odd (even_iff_two_dvd.mpr (dvd_pow_self 2 hm0))
      rw [Nat.primeFactors_prime_pow hm0 hq, card_singleton, pow_one]
      obtain ⟨r, -, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd
      have hpow_jac : (fun u : (ZMod (q ^ m))ˣ ↦
            (jacobiSym ((u : ZMod (q ^ m)).val : ℤ) (q ^ r) : ℂ) ^ k) =
          (fun (u : (ZMod (q ^ m))ˣ) ↦
            (jacobiSym ((u : ZMod (q ^ m)).val : ℤ) q : ℂ) ^ (r * k)) := by
        ext u; rw [jacobiSym.pow_right, Int.cast_pow, ← pow_mul]
      rw [hpow_jac]
      exact norm_oddPrimePow_jacobi_le hq hq2 (Nat.pos_of_ne_zero hm0) (r * k) a b
  | coprime q₁ q₂ hq₁ hq₂ hcop ih₁ ih₂ =>
    have hq₁_odd : Odd q₁ := hc_odd.of_dvd_nat (dvd_mul_right q₁ q₂)
    have hq₂_odd : Odd q₂ := hc_odd.of_dvd_nat (dvd_mul_left q₂ q₁)
    have : NeZero q₁ := ⟨hq₁_odd.pos.ne'⟩
    have : NeZero q₂ := ⟨hq₂_odd.pos.ne'⟩
    have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
    let d₁ := Nat.gcd d q₁
    let d₂ := Nat.gcd d q₂
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hc_odd.pos
    have hd₁_pos : NeZero d₁ := ⟨(Nat.gcd_pos_of_pos_left _ hd_pos).ne'⟩
    have hd₂_pos : NeZero d₂ := ⟨(Nat.gcd_pos_of_pos_left _ hd_pos).ne'⟩
    have hd_eq : d = d₁ * d₂ := by
      have hd_gcd : Nat.gcd d (q₁ * q₂) = d := Nat.gcd_eq_left hd
      have hprod : Nat.gcd d (q₁ * q₂) = d₁ * d₂ := by
        rw [← Nat.Coprime.gcd_mul d hcop]
      exact hd_gcd.symm.trans hprod
    obtain ⟨qbar₁, qbar₂, hbez⟩ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) := hcop.isCoprime
    have hmod₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨qbar₁, by linarith⟩
    have hmod₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨qbar₂, by linarith⟩
    let χ₁ : (ZMod q₁)ˣ → ℂ := fun w ↦ (jacobiSym ((w : ZMod q₁).val : ℤ) d₁ : ℂ) ^ k
    let χ₂ : (ZMod q₂)ˣ → ℂ := fun w ↦ (jacobiSym ((w : ZMod q₂).val : ℤ) d₂ : ℂ) ^ k
    have hχ_split : ∀ u : (ZMod (q₁ * q₂))ˣ,
        (jacobiSym ((u : ZMod (q₁ * q₂)).val : ℤ) d : ℂ) ^ k =
          χ₁ (ZMod.unitsMap (dvd_mul_right q₁ q₂) u) *
            χ₂ (ZMod.unitsMap (dvd_mul_left q₂ q₁) u) := by
      intro u
      dsimp only [χ₁, χ₂]
      rw [hd_eq, jacobiSym.mul_right, Int.cast_mul, mul_pow,
        jacobiSym_val_unitsMap (dvd_mul_right q₁ q₂) (Nat.gcd_dvd_right d q₁) u,
        jacobiSym_val_unitsMap (dvd_mul_left q₂ q₁) (Nat.gcd_dvd_right d q₂) u]
    rw [unitTwistedKloosterman_mul_of_coprime hcop hmod₁ hmod₂ hχ_split a b, norm_mul]
    have hb₁ := ih₁ hq₁_odd (Nat.gcd_dvd_right d q₁) (a * qbar₂) (b * qbar₂)
    have hb₂ := ih₂ hq₂_odd (Nat.gcd_dvd_right d q₂) (a * qbar₁) (b * qbar₁)
    rw [(Nat.gcd_intGcd_mul_of_modEq a b hmod₁).1] at hb₁
    rw [(Nat.gcd_intGcd_mul_of_modEq a b hmod₂).1] at hb₂
    have hmul := mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
    rw [hcop.primeFactors_mul, card_union_of_disjoint hcop.disjoint_primeFactors, pow_add,
      Nat.gcd_intGcd_mul_of_coprime a b hcop, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    exact hmul.trans_eq (by ring)

/-- Complete Salié / Jacobi-twisted Kloosterman bound modulo $24 p$: for $p \ge 1$,
$k \in \mathbb{N}$, and $a, b \in \mathbb{Z}$, the twisted sum is bounded by
$8 \sigma_0(24 p) \sqrt{\gcd(\gcd(a, b), 24 p)} \sqrt{24 p}$. -/
theorem norm_twentyFourMul_jacobi_le {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (a b : ℤ) :
    ‖unitTwistedKloosterman (24 * p)
        (fun u ↦ (jacobiSym (p : ℤ) ((u : ZMod (24 * p)).val) : ℂ) ^ k)
        a b‖ ≤
      8 * ((24 * p).divisors.card : ℝ) *
        Real.sqrt (Nat.gcd (Int.gcd a b) (24 * p)) * Real.sqrt (24 * p) := by
  obtain ⟨v₂, p_odd, hp_odd, hp_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p ≠ 0)
  let q₁ := 2 ^ (v₂ + 3)
  let q₂ := 3 * p_odd
  have h24p : 24 * p = q₁ * q₂ := by
    dsimp only [q₁, q₂]; rw [hp_eq, pow_add]; ring
  have hq₂_odd : Odd q₂ := Odd.mul (by decide) hp_odd
  have hcop : Nat.Coprime q₁ q₂ :=
    (Nat.coprime_two_left.mpr hq₂_odd).pow_left (v₂ + 3)
  have : NeZero q₁ := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero q₂ := ⟨hq₂_odd.pos.ne'⟩
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hm3 : 3 ≤ v₂ + 3 := by omega
  have hd8 : 8 ∣ q₁ := by
    dsimp only [q₁]; rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hm3
  let χ₈ : (ZMod 8)ˣ → ℂ := fun w ↦
    (((ZMod.χ₈ (w : ZMod 8) : ℤ) ^ v₂ *
      (-1 : ℤ) ^ (p_odd / 2 * ((w : ZMod 8).val / 2)) : ℤ) : ℂ) ^ k
  have hχ₈_norm : ∀ x : (ZMod 8)ˣ, ‖χ₈ x‖ ≤ 1 := fun x ↦ by
    dsimp only [χ₈]; rw [norm_pow]
    have h1 : ‖(((ZMod.χ₈ (x : ZMod 8) : ℤ) ^ v₂ *
        (-1 : ℤ) ^ (p_odd / 2 * ((x : ZMod 8).val / 2)) : ℤ) : ℂ)‖ ≤ 1 := by
      push_cast; rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one]
      have hχ : ZMod.χ₈ (x : ZMod 8) = 1 ∨ ZMod.χ₈ (x : ZMod 8) = -1 := by
        revert x; decide
      rcases hχ with h | h <;> [rw [h]; rw [h]] <;> simp
    exact pow_le_one₀ (norm_nonneg _) h1
  let χ₁ : (ZMod q₁)ˣ → ℂ := fun w ↦ χ₈ (ZMod.unitsMap hd8 w)
  let χ₂ : (ZMod q₂)ˣ → ℂ := fun w ↦ (jacobiSym ((w : ZMod q₂).val : ℤ) p_odd : ℂ) ^ k
  have hχ_split : ∀ u : (ZMod (q₁ * q₂))ˣ,
      (jacobiSym (p : ℤ) ((u : ZMod (q₁ * q₂)).val) : ℂ) ^ k =
        χ₁ (ZMod.unitsMap (dvd_mul_right q₁ q₂) u) *
          χ₂ (ZMod.unitsMap (dvd_mul_left q₂ q₁) u) := by
    intro u
    let x := (u : ZMod (q₁ * q₂)).val
    have hx_odd : Odd x := Nat.odd_iff.mpr (by
      have := (ZMod.val_coe_unit_coprime u).coprime_dvd_right
        ((dvd_pow_self 2 (by omega : v₂ + 3 ≠ 0)).trans (dvd_mul_right q₁ q₂))
      rwa [Nat.coprime_two_right, Nat.odd_iff] at this)
    have hp_jac : jacobiSym (p : ℤ) x =
        (ZMod.χ₈ (x : ZMod 8)) ^ v₂ * (-1 : ℤ) ^ (p_odd / 2 * (x / 2)) *
          jacobiSym (x : ℤ) p_odd := by
      have hpZ : (p : ℤ) = (2 : ℤ) ^ v₂ * (p_odd : ℤ) := by exact_mod_cast hp_eq
      rw [hpZ, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hx_odd,
        jacobiSym.quadratic_reciprocity hp_odd hx_odd]
      ring
    have hx8 :
        ((ZMod.unitsMap hd8 (ZMod.unitsMap (dvd_mul_right q₁ q₂) u) : (ZMod 8)ˣ) : ZMod 8) =
          (x : ZMod 8) := by
      have hc := (DFunLike.congr_fun
        (ZMod.unitsMap_comp hd8 (dvd_mul_right q₁ q₂)) u)
      rw [MonoidHom.comp_apply] at hc
      rw [hc, ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hd8.trans (dvd_mul_right q₁ q₂))]
      conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (q₁ * q₂))]
      rw [map_natCast]
    have hdiv2 : (-1 : ℤ) ^ (p_odd / 2 * (x / 2)) =
        (-1 : ℤ) ^ (p_odd / 2 * (((x : ZMod 8).val) / 2)) := by
      have hm8 : (x : ZMod 8).val = x % 8 := ZMod.val_natCast (n := 8) x
      rw [hm8]
      have hpar : (p_odd / 2 * (x / 2)) % 2 = (p_odd / 2 * ((x % 8) / 2)) % 2 := by
        have : (x / 2) % 2 = ((x % 8) / 2) % 2 := by omega
        rw [Nat.mul_mod, this, ← Nat.mul_mod]
      rw [← Nat.mod_add_div (p_odd / 2 * (x / 2)) 2,
        ← Nat.mod_add_div (p_odd / 2 * ((x % 8) / 2)) 2, hpar]
      simp [pow_add, pow_mul]
    have hx_q₂ : jacobiSym (x : ℤ) p_odd =
        jacobiSym (((ZMod.unitsMap (dvd_mul_left q₂ q₁) u : (ZMod q₂)ˣ) : ZMod q₂).val : ℤ)
          p_odd :=
      (jacobiSym_val_unitsMap (dvd_mul_left q₂ q₁) (dvd_mul_left p_odd 3) u).symm
    dsimp only [χ₁, χ₂, χ₈]
    rw [hp_jac, hx8, hdiv2, hx_q₂, Int.cast_mul, mul_pow]
  obtain ⟨qbar₁, qbar₂, hbez⟩ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) := hcop.isCoprime
  have hmod₁ : (q₂ : ℤ) * qbar₂ ≡ 1 [ZMOD (q₁ : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨qbar₁, by linarith⟩
  have hmod₂ : (q₁ : ℤ) * qbar₁ ≡ 1 [ZMOD (q₂ : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨qbar₂, by linarith⟩
  rw [h24p, unitTwistedKloosterman_mul_of_coprime hcop hmod₁ hmod₂ hχ_split a b, norm_mul]
  have hb₁ := norm_dyadicTwisted_le hm3 hχ₈_norm (a * qbar₂) (b * qbar₂)
  have hb₂ := norm_oddComposite_jacobi_le hq₂_odd (dvd_mul_left p_odd 3) k (a * qbar₁) (b * qbar₁)
  rw [(Nat.gcd_intGcd_mul_of_modEq a b hmod₁).1] at hb₁
  rw [(Nat.gcd_intGcd_mul_of_modEq a b hmod₂).1] at hb₂
  have hdiv_le : (2 : ℝ) ^ q₂.primeFactors.card ≤ ((q₁ * q₂).divisors.card : ℝ) := by
    have h1 := Nat.two_pow_card_primeFactors_le_card_divisors hq₂_odd.pos.ne'
    have h2 : q₂.divisors.card ≤ (q₁ * q₂).divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd
        (mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)) (dvd_mul_left q₂ q₁))
    exact_mod_cast h1.trans h2
  have hmul := mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
  have hsqrt24p : Real.sqrt (24 * (p : ℝ)) = Real.sqrt q₁ * Real.sqrt q₂ := by
    rw [show 24 * (p : ℝ) = ((24 * p : ℕ) : ℝ) by push_cast; rfl, h24p, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [Nat.gcd_intGcd_mul_of_coprime a b hcop, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    hsqrt24p]
  refine hmul.trans ?_
  have hprod_nn : (0 : ℝ) ≤ Real.sqrt (Nat.gcd (Int.gcd a b) q₁) * Real.sqrt q₁ *
      (Real.sqrt (Nat.gcd (Int.gcd a b) q₂) * Real.sqrt q₂) := by positivity
  calc 8 * Real.sqrt (Nat.gcd (Int.gcd a b) q₁) * Real.sqrt q₁ *
        ((2 : ℝ) ^ q₂.primeFactors.card * Real.sqrt (Nat.gcd (Int.gcd a b) q₂) * Real.sqrt q₂)
      = 8 * (2 : ℝ) ^ q₂.primeFactors.card *
          (Real.sqrt (Nat.gcd (Int.gcd a b) q₁) * Real.sqrt q₁ *
            (Real.sqrt (Nat.gcd (Int.gcd a b) q₂) * Real.sqrt q₂)) := by ring
    _ ≤ 8 * ((q₁ * q₂).divisors.card : ℝ) *
          (Real.sqrt (Nat.gcd (Int.gcd a b) q₁) * Real.sqrt q₁ *
            (Real.sqrt (Nat.gcd (Int.gcd a b) q₂) * Real.sqrt q₂)) := by
        gcongr
    _ = 8 * ((q₁ * q₂).divisors.card : ℝ) *
          (Real.sqrt (Nat.gcd (Int.gcd a b) q₁) * Real.sqrt (Nat.gcd (Int.gcd a b) q₂)) *
          (Real.sqrt q₁ * Real.sqrt q₂) := by ring

end Papers.arxiv_2304_06316
