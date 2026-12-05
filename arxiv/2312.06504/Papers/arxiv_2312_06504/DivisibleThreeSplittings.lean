module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.Splittings
public import TauCeti.Data.ZMod.OrderOf

/-!
# Splittings of Root-Index Sets `Ω_a` for Lengths Divisible by `3`

This module formalizes Sections 3.1 and 3.2 of `arXiv:2312.06504v1`:

* **Multiplicative order of `2` modulo `3^k`** (`orderOf_two_zmod_three_pow`,
  `three_pow_succ_dvd_two_pow_three_pow_add_one`).
* **Proposition `\ref{P:3}` & Corollary `\ref{C:1}`** (`prop_P3`,
  `cor_C1_exists_omega_splitting`): structure of `4`-cyclotomic cosets and existence of
  splittings of `Ω_ω` when `n = 3^i n_1` (`i ≥ 1`).
* **Proposition `\ref{P:4}` & Corollary `\ref{C:2}`** (`prop_P4`,
  `cor_C2_exists_cyclic_splitting`): structure of `4`-cyclotomic cosets and existence of
  splittings of `Ω_1 = ZMod n` when `n = 3^i n_1` (`i ≥ 1`).

## Source correspondence

* Section 3.1: `Proposition \ref{P:3}`, `Corollary \ref{C:1}`.
* Section 3.2: `Proposition \ref{P:4}`, `Corollary \ref{C:2}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Order of `2` modulo `3^k`, Proposition `\ref{P:3}` & Corollary `\ref{C:1}` -/

/-- `2` is a primitive root modulo `3 ^ k` for every `k ≥ 1`, so
`orderOf (2 : ZMod (3 ^ k)) = 2 * 3 ^ (k - 1)`. -/
theorem orderOf_two_zmod_three_pow {k : ℕ} (hk : 1 ≤ k) :
    orderOf (2 : ZMod (3 ^ k)) = 2 * 3 ^ (k - 1) := by
  have hg9 : orderOf ((2 : ℕ) : ZMod (3 ^ 2)) = (3 ^ 2).totient := by
    have ht9 : (3 ^ 2).totient = 6 := by decide
    rw [ht9]
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hpdvd ↦ ?_
    have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hpdvd
    interval_cases p <;> first | exact absurd hp (by decide) | decide
  have h := ZMod.orderOf_natCast_prime_pow_eq_totient (by decide : Nat.Prime 3) (by decide) hg9 k
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) hk] at h
  simpa [mul_comm] using h

private lemma orderOf_four_zmod_three_pow {k : ℕ} (hk : 1 ≤ k) :
    orderOf (4 : ZMod (3 ^ k)) = 3 ^ (k - 1) := by
  have h2 := orderOf_two_zmod_three_pow hk
  have hu2 : IsUnit (2 : ZMod (3 ^ k)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr (Nat.Coprime.pow_right _ (by decide))
  obtain ⟨u, hu⟩ := hu2
  have h2u : orderOf u = 2 * 3 ^ (k - 1) := by
    rw [← orderOf_units, hu]; exact h2
  have h4u : (4 : ZMod (3 ^ k)) = ((u ^ 2 : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) := by
    push_cast; rw [hu]; norm_num
  rw [h4u, orderOf_units, orderOf_pow, h2u]; simp

private lemma three_pow_dvd_sub_or_add_of_dvd_mul {k : ℕ} {a b : ℤ}
    (hdvd : (3 : ℤ) ^ k ∣ a * b) (hnot_both : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b)) :
    (3 : ℤ) ^ k ∣ a ∨ (3 : ℤ) ^ k ∣ b := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    cases k with
    | zero =>
      rcases hp3.dvd_or_dvd (by simpa using hdvd) with ha | hb
      · exact Or.inl (by simpa using ha)
      · exact Or.inr (by simpa using hb)
    | succ k =>
      have hdvd_k : (3 : ℤ) ^ (k + 1) ∣ a * b :=
        dvd_trans (pow_dvd_pow 3 (Nat.le_succ (k + 1))) hdvd
      rcases ih hdvd_k with ha | hb
      · obtain ⟨q, rfl⟩ := ha
        rw [pow_succ, mul_assoc] at hdvd
        have hdvd3 : (3 : ℤ) ∣ q * b :=
          (mul_dvd_mul_iff_left (pow_ne_zero (k + 1) (by decide))).mp hdvd
        rcases hp3.dvd_or_dvd hdvd3 with hq | hb3
        · obtain ⟨r, rfl⟩ := hq
          left; exact ⟨r, by ring⟩
        · exfalso
          exact hnot_both ⟨dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero k)) q, hb3⟩
      · obtain ⟨q, rfl⟩ := hb
        rw [pow_succ, mul_left_comm] at hdvd
        have hdvd3 : (3 : ℤ) ∣ a * q :=
          (mul_dvd_mul_iff_left (pow_ne_zero (k + 1) (by decide))).mp hdvd
        rcases hp3.dvd_or_dvd hdvd3 with ha3 | hq
        · exfalso
          exact hnot_both ⟨ha3, dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero k)) q⟩
        · obtain ⟨r, rfl⟩ := hq
          right; exact ⟨r, by ring⟩

/-- **Proposition `\ref{P:3}` Part (2)**: `3 ^ (i + 1) ∣ 2 ^ (3 ^ i) + 1` for every `i : ℕ`. -/
theorem three_pow_succ_dvd_two_pow_three_pow_add_one (i : ℕ) :
    3 ^ (i + 1) ∣ 2 ^ (3 ^ i) + 1 := by
  have hord := orderOf_two_zmod_three_pow (by omega : 1 ≤ i + 1)
  simp only [Nat.add_sub_cancel] at hord
  set x : ZMod (3 ^ (i + 1)) := (2 : ZMod (3 ^ (i + 1))) ^ (3 ^ i)
  have hx_sq : x ^ 2 = 1 := by
    dsimp only [x]
    rw [← pow_mul, mul_comm (3 ^ i) 2, ← hord, pow_orderOf_eq_one]
  have hx_ne1 : x ≠ 1 := by
    intro heq1
    have hdvd := orderOf_dvd_of_pow_eq_one heq1
    rw [hord] at hdvd
    have hpos := pow_pos (by decide : 0 < 3) i
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have : NeZero (3 ^ (i + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hprod0 : (((x.val : ℤ) - 1) * ((x.val : ℤ) + 1) : ZMod (3 ^ (i + 1))) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc
      (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hx_sq, sub_self]
  have hdvd_prod : (3 : ℤ) ^ (i + 1) ∣ ((x.val : ℤ) - 1) * ((x.val : ℤ) + 1) := by
    have h :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd
        (((x.val : ℤ) - 1) * ((x.val : ℤ) + 1)) (3 ^ (i + 1))).mp
        (by simpa using hprod0)
    simpa using h
  have hnot_both : ¬ ((3 : ℤ) ∣ (x.val : ℤ) - 1 ∧ (3 : ℤ) ∣ (x.val : ℤ) + 1) := by
    rintro ⟨h1, h2⟩
    have hsub := dvd_sub h2 h1
    have htwo : ((x.val : ℤ) + 1) - ((x.val : ℤ) - 1) = 2 := by ring
    rw [htwo] at hsub
    omega
  have hnot_sub : ¬ ((3 : ℤ) ^ (i + 1) ∣ (x.val : ℤ) - 1) := by
    intro hdvd_sub
    apply hx_ne1
    have hcast0 : (((x.val : ℤ) - 1 : ℤ) : ZMod (3 ^ (i + 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (i + 1))).mpr (by simpa using hdvd_sub)
    push_cast at hcast0
    rw [ZMod.natCast_zmod_val] at hcast0
    exact sub_eq_zero.mp hcast0
  have hdvd_add : (3 : ℤ) ^ (i + 1) ∣ (x.val : ℤ) + 1 :=
    (three_pow_dvd_sub_or_add_of_dvd_mul hdvd_prod hnot_both).resolve_left hnot_sub
  have hadd0 : (((x.val : ℤ) + 1 : ℤ) : ZMod (3 ^ (i + 1))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (i + 1))).mpr (by simpa using hdvd_add)
  push_cast at hadd0
  rw [ZMod.natCast_zmod_val] at hadd0
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact hadd0

private lemma exists_four_pow_eq_of_mod_three_eq_one {k m : ℕ} (hk : 1 ≤ k) (hm : m % 3 = 1) :
    ∃ l : ℕ, ((4 : ZMod (3 ^ k)) ^ l) = (m : ZMod (3 ^ k)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
  have hord4 : orderOf (4 : ZMod (3 ^ k)) = 3 ^ (k - 1) := orderOf_four_zmod_three_pow hk
  have h4_unit : IsUnit (4 : ZMod (3 ^ k)) :=
    (ZMod.isUnit_iff_coprime 4 (3 ^ k)).mpr (Nat.Coprime.pow_right _ (by decide))
  let S : Finset (ZMod (3 ^ k)) :=
    (Finset.range (3 ^ (k - 1))).image (fun l ↦ (4 : ZMod (3 ^ k)) ^ l)
  let T : Finset (ZMod (3 ^ k)) :=
    (Finset.range (3 ^ (k - 1))).image (fun q ↦ ((3 * q + 1 : ℕ) : ZMod (3 ^ k)))
  have hS_card : S.card = 3 ^ (k - 1) := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    have key : ∀ j₁ j₂ : ℕ, j₁ < 3 ^ (k - 1) → j₂ < 3 ^ (k - 1) → j₁ ≤ j₂ →
        (4 : ZMod (3 ^ k)) ^ j₁ = (4 : ZMod (3 ^ k)) ^ j₂ → j₁ = j₂ := by
      intro j₁ j₂ hj₁' hj₂' hle heq
      have hmul : (4 : ZMod (3 ^ k)) ^ j₁ * (4 : ZMod (3 ^ k)) ^ (j₂ - j₁) =
          (4 : ZMod (3 ^ k)) ^ j₁ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact heq.symm
      have hdvd := orderOf_dvd_of_pow_eq_one ((h4_unit.pow j₁).mul_left_cancel hmul)
      rw [hord4] at hdvd
      by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    intro j₁ hj₁ j₂ hj₂ heq
    rcases le_total j₁ j₂ with hle | hle
    · exact key j₁ j₂ (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hle heq
    · exact (key j₂ j₁ (Finset.mem_range.mp hj₂) (Finset.mem_range.mp hj₁) hle heq.symm).symm
  have hT_card : T.card = 3 ^ (k - 1) := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁' := Finset.mem_range.mp hq₁
    have hq₂' := Finset.mem_range.mp hq₂
    have hlt1 : 3 * q₁ + 1 < 3 ^ k := by
      have hk_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      omega
    have hlt2 : 3 * q₂ + 1 < 3 ^ k := by
      have hk_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    omega
  have hST : S ⊆ T := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_image]
    have hdvd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    have hmod3 : ((4 : ZMod (3 ^ k)) ^ l).val % 3 = 1 := by
      have hcast : ((4 : ZMod 3) ^ l) = ((4 : ZMod (3 ^ k)) ^ l).val := by
        have hmap := congrArg (ZMod.castHom hdvd3 (ZMod 3))
          (ZMod.natCast_zmod_val ((4 : ZMod (3 ^ k)) ^ l)).symm
        simp only [map_pow, map_ofNat, map_natCast] at hmap
        exact hmap
      have h41 : (4 : ZMod 3) ^ l = 1 := by
        have : (4 : ZMod 3) = 1 := by decide
        rw [this, one_pow]
      rw [h41] at hcast
      have hv := congrArg ZMod.val hcast
      simp only [ZMod.val_one, ZMod.val_natCast] at hv
      exact hv.symm
    have hlt := ZMod.val_lt ((4 : ZMod (3 ^ k)) ^ l)
    have hk_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    refine ⟨((4 : ZMod (3 ^ k)) ^ l).val / 3, Finset.mem_range.mpr (by omega), ?_⟩
    have hnat : 3 * (((4 : ZMod (3 ^ k)) ^ l).val / 3) + 1 = ((4 : ZMod (3 ^ k)) ^ l).val := by
      omega
    rw [hnat, ZMod.natCast_zmod_val]
  have hST_eq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
  have hm_in_T : (m : ZMod (3 ^ k)) ∈ T := by
    rw [Finset.mem_image]
    have hk_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    refine ⟨(m % (3 ^ k)) / 3, Finset.mem_range.mpr ?_, ?_⟩
    · have := Nat.mod_lt m (pow_pos (by decide : 0 < 3) k)
      omega
    · have hdvd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have hmod_m : (m % (3 ^ k)) % 3 = 1 := by
        rw [Nat.mod_mod_of_dvd m hdvd3, hm]
      have hnat : 3 * ((m % (3 ^ k)) / 3) + 1 = m % (3 ^ k) := by omega
      rw [hnat, ← ZMod.val_natCast (n := 3 ^ k) m, ZMod.natCast_zmod_val]
  rw [← hST_eq, Finset.mem_image] at hm_in_T
  obtain ⟨l, _, hl⟩ := hm_in_T
  exact ⟨l, hl⟩

private lemma card_cyclotomicCoset4_three_pow_mul {m c k : ℕ} (hm : m = 3 ^ k * c)
    (hc_pos : 0 < c) (hk : 1 ≤ k) :
    (cyclotomicCoset4 m (c : ZMod m)).card = 3 ^ (k - 1) := by
  have hm_ne : NeZero m := ⟨by rw [hm]; exact mul_ne_zero (pow_ne_zero _ (by decide)) hc_pos.ne'⟩
  have hord4 : orderOf (4 : ZMod (3 ^ k)) = 3 ^ (k - 1) := orderOf_four_zmod_three_pow hk
  have hsub : cyclotomicCoset4 m (c : ZMod m) =
      (Finset.range (3 ^ (k - 1))).image (fun j ↦ (4 : ZMod m) ^ j * (c : ZMod m)) := by
    ext y
    rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset, Finset.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j % 3 ^ (k - 1),
        Finset.mem_range.mpr (Nat.mod_lt j (pow_pos (by decide) _)), ?_⟩
      have h4_le : 4 ^ (j % 3 ^ (k - 1)) ≤ 4 ^ j :=
        Nat.pow_le_pow_right (by decide) (Nat.mod_le j _)
      have hcong : ((4 : ZMod (3 ^ k)) ^ j) = (4 : ZMod (3 ^ k)) ^ (j % 3 ^ (k - 1)) := by
        rw [← hord4, pow_mod_orderOf]
      have hdvd_3 : 3 ^ k ∣ 4 ^ j - 4 ^ (j % 3 ^ (k - 1)) := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub h4_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hcong, sub_self]
      have hdvd_m : m ∣ 4 ^ j * c - 4 ^ (j % 3 ^ (k - 1)) * c := by
        rw [hm, ← Nat.sub_mul]
        exact Nat.mul_dvd_mul_right hdvd_3 c
      have hcast : (((4 ^ j * c - 4 ^ (j % 3 ^ (k - 1)) * c : ℕ) : ZMod m)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_m
      rw [Nat.cast_sub (Nat.mul_le_mul_right c h4_le)] at hcast
      push_cast at hcast
      rw [mul_comm (4 ^ j : ZMod m)] at hcast
      exact (sub_eq_zero.mp hcast).symm
    · rintro ⟨j, _, rfl⟩
      exact ⟨j, mul_comm _ _⟩
  rw [hsub, Finset.card_image_of_injOn, Finset.card_range]
  have key : ∀ j₁ j₂ : ℕ, j₁ < 3 ^ (k - 1) → j₂ < 3 ^ (k - 1) → j₁ ≤ j₂ →
      (4 : ZMod m) ^ j₁ * (c : ZMod m) = (4 : ZMod m) ^ j₂ * (c : ZMod m) → j₁ = j₂ := by
    intro j₁ j₂ hj₁' hj₂' hle heq
    have hcast : (((4 ^ j₂ - 4 ^ j₁ : ℕ) * c : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_right (by decide) hle),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      linear_combination -heq
    have hdvd_m : m ∣ (4 ^ j₂ - 4 ^ j₁) * c := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    rw [hm] at hdvd_m
    have hdvd_3 : 3 ^ k ∣ 4 ^ j₂ - 4 ^ j₁ := Nat.dvd_of_mul_dvd_mul_right hc_pos hdvd_m
    have hsub0 : ((4 ^ j₂ - 4 ^ j₁ : ℕ) : ZMod (3 ^ k)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_3
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) hle),
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hsub0
    have h4_unit : IsUnit (4 : ZMod (3 ^ k)) :=
      (ZMod.isUnit_iff_coprime 4 (3 ^ k)).mpr (Nat.Coprime.pow_right _ (by decide))
    have hmul_eq : (4 : ZMod (3 ^ k)) ^ j₁ * (4 : ZMod (3 ^ k)) ^ (j₂ - j₁) =
        (4 : ZMod (3 ^ k)) ^ j₁ * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one]
      exact sub_eq_zero.mp hsub0
    have hdvd_ord := orderOf_dvd_of_pow_eq_one ((h4_unit.pow j₁).mul_left_cancel hmul_eq)
    rw [hord4] at hdvd_ord
    have hdiff0 : j₂ - j₁ = 0 := by
      by_contra hne0
      have hle_ord := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd_ord
      omega
    omega
  intro j₁ hj₁ j₂ hj₂ heq
  rcases le_total j₁ j₂ with hle | hle
  · exact key j₁ j₂ (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hle heq
  · exact (key j₂ j₁ (Finset.mem_range.mp hj₂) (Finset.mem_range.mp hj₁) hle heq.symm).symm

private lemma three_pow_sub_one_le_orderOf_four {k m : ℕ} (hk : 1 ≤ k) (hdvd_m : 3 ^ k ∣ m)
    (hcop4 : Nat.Coprime 4 m) : 3 ^ (k - 1) ≤ orderOf (4 : ZMod m) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
  have hord4_3 : orderOf (4 : ZMod (3 ^ k)) = 3 ^ (k - 1) := orderOf_four_zmod_three_pow hk
  have hdiv_ord : orderOf ((4 : ℕ) : ZMod (3 ^ k)) ∣ orderOf ((4 : ℕ) : ZMod m) :=
    ZMod.orderOf_natCast_dvd_orderOf_natCast hdvd_m 4
  have hdiv_ord_raw : orderOf (4 : ZMod (3 ^ k)) ∣ orderOf (4 : ZMod m) := by
    simpa using hdiv_ord
  rw [hord4_3] at hdiv_ord_raw
  have hr_pos : 0 < orderOf (4 : ZMod m) :=
    orderOf_pos_iff.mpr ((ZMod.isUnit_iff_coprime 4 m).mpr hcop4).isOfFinOrder
  exact Nat.le_of_dvd hr_pos hdiv_ord_raw

/-- **Proposition `\ref{P:3}` (`n₁ ≡ 1 mod 3` and `n₁ ≡ 2 mod 3`)**: For `n = 3 ^ i * n₁` odd
(`i ≥ 1`, `¬ 3 ∣ n₁`) and `3 * n ∤ 2 ^ (2 * j - 1) + 1` for `1 ≤ j ≤ orderOf (4 : ZMod (3 * n))`,
setting `s₀ = n₁` if `n₁ ≡ 1 mod 3` and `s₀ = 2 * n₁` if `n₁ ≡ 2 mod 3`, we have
`μ_{-2}(Z(1)) ≠ Z(1)`, `3 ^ (i + 1) ∣ 2 ^ (3 ^ i) + 1`, `μ_{-2}(Z(s₀)) = Z(s₀)`,
`|Z(s₀)| = 3 ^ i`, and `Z(k * s₀) = Z(s₀)` for `1 ≤ k ≤ 3 ^ (i + 1) - 1` with `k ≡ 1 mod 3`. -/
theorem prop_P3 {i n₁ : ℕ} (hi : 1 ≤ i) (hn : Odd (3 ^ i * n₁)) (hn₁_ndvd : ¬ 3 ∣ n₁)
    (hndvd : ∀ j : ℕ, 1 ≤ j → j ≤ orderOf (4 : ZMod (orderOf omegaUnit * (3 ^ i * n₁))) →
      ¬ ((orderOf omegaUnit * (3 ^ i * n₁)) ∣ 2 ^ (2 * j - 1) + 1)) :
    let n := 3 ^ i * n₁
    let m := orderOf omegaUnit * n
    let s₀ := if n₁ % 3 = 1 then n₁ else 2 * n₁
    ((cyclotomicCoset4 m 1).image (multiplier m (-2)) ≠ cyclotomicCoset4 m 1) ∧
    (3 ^ (i + 1) ∣ 2 ^ (3 ^ i) + 1) ∧
    ((cyclotomicCoset4 m (s₀ : ZMod m)).image (multiplier m (-2)) =
        cyclotomicCoset4 m (s₀ : ZMod m) ∧
      (cyclotomicCoset4 m (s₀ : ZMod m)).card = 3 ^ i) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 ^ (i + 1) - 1 → k % 3 = 1 →
      cyclotomicCoset4 m ((k * s₀ : ℕ) : ZMod m) = cyclotomicCoset4 m (s₀ : ZMod m)) := by
  intro n m s₀
  have hn_pos : 0 < n := hn.pos
  have hn₁_pos : 0 < n₁ := pos_of_mul_pos_right hn_pos (Nat.zero_le _)
  have ht3 : orderOf omegaUnit = 3 := orderOf_omegaUnit
  have hm_eq : m = 3 ^ (i + 1) * n₁ := by
    dsimp only [m, n]
    rw [ht3, pow_succ', mul_assoc]
  have hm_ne : NeZero m := neZero_orderOf_mul hn_pos omegaUnit
  have hcop4 : Nat.Coprime 4 m := coprime_four_orderOf_mul hn omegaUnit
  have hs₀_mod : s₀ % 3 = 1 := by
    dsimp only [s₀]
    split_ifs with h1 <;> omega
  have hs₀_pos : 0 < s₀ := by
    dsimp only [s₀]
    split_ifs <;> omega
  have hs₀_lt : s₀ < m := by
    rw [hm_eq]
    have h3 : 9 ≤ 3 ^ (i + 1) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [s₀]
    split_ifs <;> nlinarith
  have hs₀_mem : (s₀ : ZMod m) ∈ omegaSet n (orderOf omegaUnit) := by
    rw [omegaSet_def, Finset.mem_image]
    refine ⟨s₀ / 3, Finset.mem_range.mpr ?_, ?_⟩
    · have : s₀ / 3 < n := by
        have hlt3 : s₀ < 3 * n := by
          have : m = 3 * n := by dsimp only [m]; rw [ht3]
          omega
        omega
      exact this
    · have hcast : (((s₀ / 3) * orderOf omegaUnit + 1 : ℕ) : ZMod m) = (s₀ : ZMod m) := by
        rw [ht3]; congr 1; omega
      simpa using hcast
  have hgcd_s₀ : Nat.gcd n (s₀ : ZMod m).val = n₁ := by
    rw [ZMod.val_natCast_of_lt hs₀_lt]
    dsimp only [s₀, n]
    split_ifs with h1
    · exact Nat.gcd_eq_right (dvd_mul_left n₁ (3 ^ i))
    · have hcop_32 : Nat.Coprime (3 ^ i) 2 := Nat.Coprime.pow_left _ (by decide)
      calc
        Nat.gcd (3 ^ i * n₁) (2 * n₁) = Nat.gcd (3 ^ i) 2 * n₁ := Nat.gcd_mul_right _ _ _
        _ = 1 * n₁ := by rw [hcop_32]
        _ = n₁ := one_mul _
  have h1_mem : (1 : ZMod m) ∈ omegaSet n (orderOf omegaUnit) := by
    rw [omegaSet_def, Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr hn_pos, by simp⟩
  refine ⟨?_, three_pow_succ_dvd_two_pow_three_pow_add_one i, ⟨?_, ?_⟩, ?_⟩
  · intro hfix
    obtain ⟨j, hj1, hjr, hdvd⟩ :=
      (fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn omegaUnit h1_mem).mp hfix
    have hgt : 1 < m := lt_of_le_of_lt hs₀_pos hs₀_lt
    have : Fact (1 < m) := ⟨hgt⟩
    rw [ZMod.val_one, Nat.gcd_one_right, Nat.div_one] at hdvd
    exact hndvd j hj1 hjr hdvd
  · rw [fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn omegaUnit hs₀_mem]
    obtain ⟨k₀, hk₀⟩ := Odd.pow (by decide : Odd 3) (n := i)
    refine ⟨k₀ + 1, by omega, ?_, ?_⟩
    · have hle := three_pow_sub_one_le_orderOf_four (by omega : 1 ≤ i + 1)
        (hm_eq ▸ dvd_mul_right _ _) hcop4
      simp only [Nat.add_sub_cancel] at hle
      omega
    · have hdiv_n : n / Nat.gcd n (s₀ : ZMod m).val = 3 ^ i := by
        rw [hgcd_s₀]
        exact Nat.mul_div_cancel _ hn₁_pos
      rw [hdiv_n, ht3, ← pow_succ', show 2 * (k₀ + 1) - 1 = 3 ^ i by omega]
      exact three_pow_succ_dvd_two_pow_three_pow_add_one i
  · have hm_s₀ : m = 3 ^ (i + 1) * n₁ := hm_eq
    have hcard_n₁ := card_cyclotomicCoset4_three_pow_mul hm_s₀ hn₁_pos (by omega : 1 ≤ i + 1)
    simp only [Nat.add_sub_cancel] at hcard_n₁
    dsimp only [s₀]
    split_ifs with h1
    · exact hcard_n₁
    · have hcast2 : ((2 * n₁ : ℕ) : ZMod m) = 2 * (n₁ : ZMod m) := by push_cast; ring
      rw [hcast2, ← image_two_cyclotomicCoset4 hn omegaUnit (n₁ : ZMod m),
        Finset.card_image_of_injective, hcard_n₁]
      have hcop2 : Nat.Coprime 2 m := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
        exact hcop4
      have hu2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop2
      intro x y hxy
      rw [multiplier_apply, multiplier_apply] at hxy
      push_cast at hxy
      exact hu2.mul_left_cancel hxy
  · intro k hk1 _ hk_mod
    obtain ⟨l, hl⟩ := exists_four_pow_eq_of_mod_three_eq_one (by omega : 1 ≤ i + 1) hk_mod
    have hmul_eq : ((4 : ZMod m) ^ l) * (s₀ : ZMod m) = ((k * s₀ : ℕ) : ZMod m) := by
      rw [← sub_eq_zero]
      have hdvd_3 : ((3 ^ (i + 1) : ℕ) : ℤ) ∣ (4 ^ l : ℤ) - k := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hl
      have hdvd_m : (m : ℤ) ∣ ((4 ^ l : ℤ) - k) * s₀ := by
        rw [hm_eq]
        push_cast
        have hn₁_dvd_s₀ : (n₁ : ℤ) ∣ (s₀ : ℤ) := by
          dsimp only [s₀]
          split_ifs <;> simp
        exact mul_dvd_mul hdvd_3 hn₁_dvd_s₀
      have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd_m
      push_cast at hcast ⊢
      linear_combination hcast
    rw [cyclotomicCoset4_def, cyclotomicCoset4_def]
    apply ZMod.cyclotomicCoset_eq_of_mem hcop4
    rw [ZMod.mem_cyclotomicCoset]
    refine ⟨l, ?_⟩
    simpa [mul_comm] using hmul_eq.symm

/-- **Corollary `\ref{C:1}`**: Let `n = 3 ^ i * n₁` be odd with `n₁ > 1` and `i ≥ 1`. If
`gcd(n₁, 2 ^ (2 * j - 1) + 1) = 1` for all `1 ≤ j ≤ orderOf (4 : ZMod (3 * n))`, then there
exists a splitting `(X, S₁, S₂)` of `Ω_ω` given by `μ_{-2}` with `X = Z(n₁)` if `n₁ ≡ 1 mod 3`
and `X = Z(2 * n₁)` if `n₁ ≡ 2 mod 3`, `|X| = 3 ^ i`, and `|S₁| = |S₂| = 3 ^ i * (n₁ - 1) / 2`. -/
theorem cor_C1_exists_omega_splitting {i n₁ : ℕ} (hi : 1 ≤ i) (hn₁_gt : 1 < n₁)
    (hn : Odd (3 ^ i * n₁))
    (hcop_odd : ∀ j : ℕ, 1 ≤ j →
      j ≤ orderOf (4 : ZMod (orderOf omegaUnit * (3 ^ i * n₁))) →
      Nat.Coprime n₁ (2 ^ (2 * j - 1) + 1)) :
    let n := 3 ^ i * n₁
    let m := orderOf omegaUnit * n
    let s₀ := if n₁ % 3 = 1 then n₁ else 2 * n₁
    ∃ X S₁ S₂ : Finset (ZMod m),
      IsSplitting n omegaUnit X S₁ S₂ (-2) ∧
      X = cyclotomicCoset4 m (s₀ : ZMod m) ∧
      X.card = 3 ^ i ∧
      S₁.card = 3 ^ i * (n₁ - 1) / 2 ∧
      S₂.card = 3 ^ i * (n₁ - 1) / 2 := by
  intro n m s₀
  have hn_pos : 0 < n := hn.pos
  have ht3 : orderOf omegaUnit = 3 := orderOf_omegaUnit
  have hm_eq : m = 3 ^ (i + 1) * n₁ := by
    dsimp only [m, n]; rw [ht3, pow_succ', mul_assoc]
  have hm_ne : NeZero m := neZero_orderOf_mul hn_pos omegaUnit
  have hcop4 : Nat.Coprime 4 m := coprime_four_orderOf_mul hn omegaUnit
  have hn₁_ndvd : ¬ 3 ∣ n₁ := by
    intro hdvd3
    have hcop_1 := hcop_odd 1 le_rfl (orderOf_pos_iff.mpr
      ((ZMod.isUnit_iff_coprime 4 m).mpr hcop4).isOfFinOrder)
    have hd3 : 3 ∣ 2 ^ (2 * 1 - 1) + 1 := by norm_num
    have := Nat.dvd_gcd hdvd3 hd3
    rw [hcop_1] at this
    omega
  have hndvd : ∀ j : ℕ, 1 ≤ j → j ≤ orderOf (4 : ZMod m) → ¬ (m ∣ 2 ^ (2 * j - 1) + 1) := by
    intro j hj1 hjr hdvd
    have hn₁_dvd : n₁ ∣ 2 ^ (2 * j - 1) + 1 :=
      dvd_trans (hm_eq ▸ dvd_mul_left n₁ _) hdvd
    have hg := Nat.dvd_gcd dvd_rfl hn₁_dvd
    rw [hcop_odd j hj1 hjr] at hg
    exact absurd (Nat.le_of_dvd Nat.one_pos hg) (by omega)
  obtain ⟨h1_not_fix, _, ⟨hs₀_fix, hs₀_card⟩, hP3_4⟩ := prop_P3 hi hn hn₁_ndvd hndvd
  have h1_mem : (1 : ZMod m) ∈ omegaSet n (orderOf omegaUnit) := by
    rw [omegaSet_def, Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr hn_pos, by simp⟩
  obtain ⟨X, S₁, S₂, hsp, hX_filter⟩ :=
    exists_splitting_of_exists_not_fix_coset hn omegaUnit ⟨1, h1_mem, h1_not_fix⟩
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; split_ifs <;> omega
  have hs₀_lt : s₀ < m := by
    rw [hm_eq]
    have h3 : 9 ≤ 3 ^ (i + 1) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [s₀]
    split_ifs <;> nlinarith
  have hs₀_mem : (s₀ : ZMod m) ∈ omegaSet n (orderOf omegaUnit) := by
    rw [omegaSet_def, Finset.mem_image]
    refine ⟨s₀ / 3, Finset.mem_range.mpr ?_, ?_⟩
    · have hlt3 : s₀ < 3 * n := by
        calc
          s₀ < m := hs₀_lt
          _ = 3 ^ (i + 1) * n₁ := hm_eq
          _ = 3 * (3 ^ i * n₁) := by rw [pow_succ', mul_assoc]
      exact Nat.div_lt_of_lt_mul hlt3
    · have hcast : (((s₀ / 3) * orderOf omegaUnit + 1 : ℕ) : ZMod m) = (s₀ : ZMod m) := by
        rw [ht3]; congr 1; dsimp only [s₀]; split_ifs <;> omega
      simpa using hcast
  have hX_eq : X = cyclotomicCoset4 m (s₀ : ZMod m) := by
    rw [hX_filter]
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxO, hx_fix⟩
      obtain ⟨j, hj1, hjr, hdvd⟩ :=
        (fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn omegaUnit hxO).mp hx_fix
      have hcop_3x : Nat.Coprime (3 ^ i) x.val := by
        rw [omegaSet_def, Finset.mem_image] at hxO
        obtain ⟨q, _, hxq⟩ := hxO
        have hval : x.val = (q * 3 + 1) % m := by
          rw [← hxq, ZMod.val_natCast]; congr 2; rw [ht3]
        rw [hval]
        have hcop3 : Nat.Coprime 3 (q * 3 + 1) := by
          rw [Nat.coprime_comm]; simp
        rw [Nat.coprime_iff_gcd_eq_one] at hcop3
        refine Nat.Coprime.pow_left _ ?_
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd 3 ((q * 3 + 1) % m)
        have hg1 : g ∣ 3 := Nat.gcd_dvd_left _ _
        have hg2 : g ∣ (q * 3 + 1) % m := Nat.gcd_dvd_right _ _
        have hdvd3 : 3 ∣ m := hm_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        have hg3 : g ∣ q * 3 + 1 := by
          rw [← Nat.mod_add_div (q * 3 + 1) m]
          exact dvd_add hg2 (dvd_mul_of_dvd_left (dvd_trans hg1 hdvd3) _)
        exact Nat.dvd_antisymm (hcop3 ▸ Nat.dvd_gcd hg1 hg3) (Nat.one_dvd _)
      have hgcd_eq : Nat.gcd n x.val = Nat.gcd n₁ x.val := by
        dsimp only [n]
        apply Nat.dvd_antisymm
        · have hcop_g : Nat.Coprime (Nat.gcd (3 ^ i * n₁) x.val) (3 ^ i) :=
            hcop_3x.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
          exact Nat.dvd_gcd (hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _))
            (Nat.gcd_dvd_right _ _)
        · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
            (Nat.gcd_dvd_right _ _)
      rw [hgcd_eq] at hdvd
      have hdvd_n₁ : n₁ / Nat.gcd n₁ x.val ∣ 2 ^ (2 * j - 1) + 1 := by
        have hdvd_quot : (3 ^ i * n₁) / Nat.gcd n₁ x.val ∣ 2 ^ (2 * j - 1) + 1 :=
          dvd_trans (dvd_mul_left _ _) hdvd
        rw [Nat.mul_div_assoc (3 ^ i) (Nat.gcd_dvd_left n₁ x.val)] at hdvd_quot
        exact dvd_trans (dvd_mul_left _ _) hdvd_quot
      have hdiv_eq1 : n₁ / Nat.gcd n₁ x.val = 1 := by
        have hcop_j := hcop_odd j hj1 hjr
        have hdiv_dvd' : n₁ / Nat.gcd n₁ x.val ∣ n₁ :=
          Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n₁ x.val)
        have hg2 := Nat.dvd_gcd hdiv_dvd' hdvd_n₁
        rw [hcop_j] at hg2
        exact Nat.dvd_one.mp hg2
      have hn₁_dvd_gcd : n₁ ∣ Nat.gcd n x.val := by
        rw [hgcd_eq]
        have hdiv_r := Nat.div_mul_cancel (Nat.gcd_dvd_left n₁ x.val)
        rw [hdiv_eq1, one_mul] at hdiv_r
        exact ⟨1, by rw [hdiv_r, mul_one]⟩
      have hn₁_dvd_x : n₁ ∣ x.val := dvd_trans hn₁_dvd_gcd (Nat.gcd_dvd_right n x.val)
      obtain ⟨q, hqx⟩ := hn₁_dvd_x
      have hx_lt_m : x.val < m := ZMod.val_lt x
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have hq_zero : q = 0 := by omega
        have : x.val = 0 := by rw [hqx, hq_zero, mul_zero]
        have hx0 : x = 0 := (ZMod.val_eq_zero x).mp this
        rw [omegaSet_def, Finset.mem_image] at hxO
        obtain ⟨r, _, hr⟩ := hxO
        rw [hx0, ZMod.natCast_eq_zero_iff] at hr
        have hdvd3_m : 3 ∣ m := hm_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        have hdvd3 : 3 ∣ r * orderOf omegaUnit + 1 := dvd_trans hdvd3_m hr
        rw [ht3] at hdvd3
        omega
      have hq_lt : q ≤ 3 ^ (i + 1) - 1 := by
        rw [hqx, hm_eq, mul_comm n₁ q] at hx_lt_m
        have := Nat.lt_of_mul_lt_mul_right hx_lt_m
        omega
      have hx_mod3 : x.val % 3 = 1 := by
        rw [omegaSet_def, Finset.mem_image] at hxO
        obtain ⟨r, _, hr⟩ := hxO
        have hval : x.val = (r * 3 + 1) % m := by
          rw [← hr, ZMod.val_natCast]; congr 2; rw [ht3]
        have hdvd3 : 3 ∣ m := hm_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        rw [hval, Nat.mod_mod_of_dvd _ hdvd3]
        omega
      have hx_eq_cast : x = ((q * n₁ : ℕ) : ZMod m) :=
        ((congrArg Nat.cast ((mul_comm q n₁).trans hqx.symm)).trans
          (ZMod.natCast_zmod_val x)).symm
      rw [hx_eq_cast]
      dsimp only [s₀] at hP3_4 ⊢
      split_ifs at hP3_4 ⊢ with h1
      · have hq_mod : q % 3 = 1 := by
          rw [hqx, mul_comm] at hx_mod3
          rw [Nat.mul_mod, h1, mul_one, Nat.mod_mod] at hx_mod3
          exact hx_mod3
        rw [← hP3_4 q hq_pos hq_lt hq_mod, cyclotomicCoset4_def]
        exact ZMod.self_mem_cyclotomicCoset _ _ _
      · have hn₁_mod2 : n₁ % 3 = 2 := by omega
        have hq_mod2 : q % 3 = 2 := by
          have hmul3 : (q * n₁) % 3 = 1 := by rwa [hqx, mul_comm] at hx_mod3
          rw [Nat.mul_mod, hn₁_mod2] at hmul3
          omega
        rcases Nat.even_or_odd q with ⟨k', rfl⟩ | ⟨r, rfl⟩
        · have hk'_pos : 1 ≤ k' := by omega
          have hk'_lt : k' ≤ 3 ^ (i + 1) - 1 := by omega
          have hk'_mod : k' % 3 = 1 := by omega
          have hcast_eq : (((k' + k') * n₁ : ℕ) : ZMod m) = ((k' * (2 * n₁) : ℕ) : ZMod m) := by
            ring_nf
          rw [hcast_eq, ← hP3_4 k' hk'_pos hk'_lt hk'_mod, cyclotomicCoset4_def]
          exact ZMod.self_mem_cyclotomicCoset _ _ _
        · set k' := r + (3 ^ (i + 1) + 1) / 2
          have hodd3 : Odd (3 ^ (i + 1)) := Odd.pow (by decide : Odd 3)
          obtain ⟨u3, hu3⟩ := hodd3
          have h2k' : 2 * k' = (2 * r + 1) + 3 ^ (i + 1) := by
            dsimp only [k']; omega
          have hk'_pos : 1 ≤ k' := by omega
          have hk'_lt : k' ≤ 3 ^ (i + 1) - 1 := by omega
          have hk'_mod : k' % 3 = 1 := by
            have h3_dvd : 3 ∣ 3 ^ (i + 1) := dvd_pow_self 3 (by omega)
            omega
          have hcast_eq : (((2 * r + 1) * n₁ : ℕ) : ZMod m) = ((k' * (2 * n₁) : ℕ) : ZMod m) := by
            have hnat : k' * (2 * n₁) = (2 * r + 1) * n₁ + m := by
              rw [hm_eq]; calc
                k' * (2 * n₁) = (2 * k') * n₁ := by ring
                _ = ((2 * r + 1) + 3 ^ (i + 1)) * n₁ := by rw [h2k']
                _ = (2 * r + 1) * n₁ + 3 ^ (i + 1) * n₁ := by ring
            rw [hnat, Nat.cast_add, ZMod.natCast_self, add_zero]
          rw [hcast_eq, ← hP3_4 k' hk'_pos hk'_lt hk'_mod, cyclotomicCoset4_def]
          exact ZMod.self_mem_cyclotomicCoset _ _ _
    · intro hx_cos
      have hsub := cyclotomicCoset4_subset_omegaSet hn_pos omegaUnit hs₀_mem
      refine ⟨hsub hx_cos, ?_⟩
      have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hx_cos
      have hcos_eq : cyclotomicCoset4 m x = cyclotomicCoset4 m (s₀ : ZMod m) := by
        rw [cyclotomicCoset4_def, cyclotomicCoset4_def, heq]
      rw [hcos_eq]
      exact hs₀_fix
  have hinj2 := multiplier_negTwo_injective hn omegaUnit
  have hS₂_card : S₂.card = S₁.card := by
    rw [← hsp.map_S₁, Finset.card_image_of_injective S₁ hinj2]
  have hsum_card : X.card + S₁.card + S₂.card = n := by
    rw [← Finset.card_union_of_disjoint hsp.disjoint_XS₁,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hsp.disjoint_XS₂, hsp.disjoint_S₁S₂⟩),
      hsp.union_eq, card_omegaSet hn_pos omegaUnit]
  refine ⟨X, S₁, S₂, hsp, hX_eq, by rw [hX_eq]; exact hs₀_card, ?_, ?_⟩
  · rw [hX_eq, hs₀_card, hS₂_card] at hsum_card
    dsimp only [n] at hsum_card
    have hn_eq : 3 ^ i * n₁ = 3 ^ i + 3 ^ i * (n₁ - 1) := by
      cases n₁ with
      | zero => omega
      | succ d => simp [Nat.mul_succ, add_comm]
    omega
  · rw [hX_eq, hs₀_card, hS₂_card] at hsum_card
    dsimp only [n] at hsum_card
    have hn_eq : 3 ^ i * n₁ = 3 ^ i + 3 ^ i * (n₁ - 1) := by
      cases n₁ with
      | zero => omega
      | succ d => simp [Nat.mul_succ, add_comm]
    omega

/-! ### Proposition `\ref{P:4}` & Corollary `\ref{C:2}`: Splittings for cyclic codes (`3 ∣ n`) -/

/-- **Proposition `\ref{P:4}`**: For `n = 3 ^ i * n₁` odd (`i ≥ 1`, `¬ 3 ∣ n₁`) and
`n ∤ 2 ^ (2 * j - 1) + 1` for `1 ≤ j ≤ orderOf (4 : ZMod n)`, the `4`-cyclotomic cosets modulo
`n = orderOf (1 : GF4ˣ) * n` satisfy Parts (1)–(4). -/
theorem prop_P4 {i n₁ : ℕ} (hi : 1 ≤ i) (hn : Odd (3 ^ i * n₁))
    (hndvd : ∀ j : ℕ, 1 ≤ j → j ≤ orderOf (4 : ZMod (orderOf (1 : GF4ˣ) * (3 ^ i * n₁))) →
      ¬ ((3 ^ i * n₁) ∣ 2 ^ (2 * j - 1) + 1)) :
    let n := 3 ^ i * n₁
    let m := orderOf (1 : GF4ˣ) * n
    ((cyclotomicCoset4 m 1).image (multiplier m (-2)) ≠ cyclotomicCoset4 m 1) ∧
    (∀ (s s' b : ℕ), 1 ≤ s → s ≤ 3 → 1 ≤ s' → s' ≤ 3 → s ≠ s' → Nat.Coprime 3 b →
      cyclotomicCoset4 m ((s * b : ℕ) : ZMod m) ≠
        cyclotomicCoset4 m ((s' * b : ℕ) : ZMod m)) ∧
    (∀ b : ZMod m, cyclotomicCoset4 m (2 * b) = (cyclotomicCoset4 m b).image (multiplier m 2)) ∧
    (∀ (s l : ℕ), 1 ≤ s → s ≤ 2 → l ≤ i - 1 →
      (cyclotomicCoset4 m ((3 ^ l * s * n₁ : ℕ) : ZMod m)).image (multiplier m (-2)) =
        cyclotomicCoset4 m ((3 ^ l * s * n₁ : ℕ) : ZMod m) ∧
      (cyclotomicCoset4 m ((3 ^ l * s * n₁ : ℕ) : ZMod m)).card = 3 ^ (i - l - 1)) ∧
    (∀ (k l : ℕ), ¬ 3 ∣ k → l ≤ i - 1 →
      cyclotomicCoset4 m ((k * 3 ^ l * n₁ : ℕ) : ZMod m) =
        if k % 3 = 1 then
          cyclotomicCoset4 m ((3 ^ l * n₁ : ℕ) : ZMod m)
        else
          cyclotomicCoset4 m ((2 * 3 ^ l * n₁ : ℕ) : ZMod m)) := by
  intro n m
  have hn_pos : 0 < n := hn.pos
  have hn₁_pos : 0 < n₁ := pos_of_mul_pos_right hn_pos (Nat.zero_le _)
  have ht1 : orderOf (1 : GF4ˣ) = 1 := orderOf_one
  have hm_eq : m = n := by dsimp only [m]; rw [ht1, one_mul]
  have hm_ne : NeZero m := neZero_orderOf_mul hn_pos 1
  have hcop4 : Nat.Coprime 4 m := coprime_four_orderOf_mul hn 1
  have h1_mem : (1 : ZMod m) ∈ omegaSet n (orderOf (1 : GF4ˣ)) := by
    rw [omegaSet_def, Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr hn_pos, by simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hfix
    obtain ⟨j, hj1, hjr, hdvd⟩ :=
      (fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn 1 h1_mem).mp hfix
    have hgt : 1 < m := by
      rw [hm_eq]; dsimp only [n]
      have h3 : 3 ≤ 3 ^ i := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) hi
      nlinarith
    have : Fact (1 < m) := ⟨hgt⟩
    rw [ZMod.val_one, Nat.gcd_one_right, Nat.div_one, ht1, one_mul] at hdvd
    exact hndvd j hj1 hjr hdvd
  · intro s s' b hs1 hs3 hs'1 hs'3 hne hcop3b heq
    have hs_mem : ((s * b : ℕ) : ZMod m) ∈ cyclotomicCoset4 m ((s' * b : ℕ) : ZMod m) := by
      rw [← heq, cyclotomicCoset4_def]
      exact ZMod.self_mem_cyclotomicCoset _ _ _
    obtain ⟨j, hj⟩ := (ZMod.mem_cyclotomicCoset).mp hs_mem
    have hdvd3 : 3 ∣ m := hm_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have hmap := congrArg (ZMod.castHom hdvd3 (ZMod 3)) hj
    simp only [map_mul, map_pow, map_natCast] at hmap
    have h4_3 : ((4 : ℕ) : ZMod 3) = 1 := by decide
    rw [h4_3, one_pow, mul_one] at hmap
    push_cast at hmap
    have hb_unit : IsUnit (b : ZMod 3) := (ZMod.isUnit_iff_coprime b 3).mpr hcop3b.symm
    have hs_eq3 : (s : ZMod 3) = (s' : ZMod 3) := hb_unit.mul_right_cancel hmap
    have hv := congrArg ZMod.val hs_eq3
    simp only [ZMod.val_natCast] at hv
    omega
  · intro b
    exact (image_two_cyclotomicCoset4 hn 1 b).symm
  · intro s l hs1 hs2 hl
    have h3l_dvd : 3 ^ l ∣ 3 ^ i := Nat.pow_dvd_pow 3 (by omega)
    have hlt_m : 3 ^ l * s * n₁ < m := by
      rw [hm_eq]; dsimp only [n]
      have h3_lt : 3 ^ l * s < 3 ^ i := by
        have h3_succ : 3 ^ (l + 1) ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at h3_succ
        nlinarith [pow_pos (by decide : 0 < 3) l]
      exact Nat.mul_lt_mul_of_pos_right h3_lt hn₁_pos
    have hmem_O : ((3 ^ l * s * n₁ : ℕ) : ZMod m) ∈ omegaSet n (orderOf (1 : GF4ˣ)) := by
      rw [omegaSet_def, Finset.mem_image]
      refine ⟨3 ^ l * s * n₁ - 1, Finset.mem_range.mpr ?_, ?_⟩
      · rw [hm_eq] at hlt_m; omega
      · conv_lhs => arg 1; rw [ht1]
        have hpos_term : 0 < 3 ^ l * s * n₁ :=
          Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) l) (by omega)) hn₁_pos
        rw [mul_one, Nat.sub_add_cancel hpos_term]
    have hgcd_eq : Nat.gcd n (((3 ^ l * s * n₁ : ℕ) : ZMod m)).val = 3 ^ l * n₁ := by
      rw [ZMod.val_natCast_of_lt hlt_m]
      dsimp only [n]
      have hi_split : 3 ^ i * n₁ = 3 ^ (i - l) * (3 ^ l * n₁) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have harg : 3 ^ l * s * n₁ = s * (3 ^ l * n₁) := by ring
      rw [hi_split, harg, Nat.gcd_mul_right]
      have hcop_s : Nat.Coprime (3 ^ (i - l)) s := by
        refine Nat.Coprime.pow_left _ ?_
        interval_cases s <;> decide
      rw [hcop_s, one_mul]
    have hdiv_n : n / Nat.gcd n (((3 ^ l * s * n₁ : ℕ) : ZMod m)).val = 3 ^ (i - l) := by
      rw [hgcd_eq]
      dsimp only [n]
      have hi_split : 3 ^ i * n₁ = 3 ^ (i - l) * (3 ^ l * n₁) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hi_split]
      exact Nat.mul_div_cancel _ (by positivity)
    refine ⟨?_, ?_⟩
    · rw [fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn 1 hmem_O]
      obtain ⟨k₀, hk₀⟩ := Odd.pow (by decide : Odd 3) (n := i - 1)
      refine ⟨k₀ + 1, by omega, ?_, ?_⟩
      · have hle := three_pow_sub_one_le_orderOf_four hi (hm_eq ▸ dvd_mul_right _ _) hcop4
        omega
      · conv_lhs => arg 1; rw [ht1]
        rw [one_mul, hdiv_n, show 2 * (k₀ + 1) - 1 = 3 ^ (i - 1) by omega]
        have hdvd_pow : 3 ^ (i - l) ∣ 3 ^ ((i - 1) + 1) :=
          Nat.pow_dvd_pow 3 (by omega)
        exact dvd_trans hdvd_pow (three_pow_succ_dvd_two_pow_three_pow_add_one (i - 1))
    · have hm_c : m = 3 ^ (i - l) * (3 ^ l * n₁) := by
        rw [hm_eq]; dsimp only [n]
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hcard_base := card_cyclotomicCoset4_three_pow_mul hm_c (by positivity)
        (by omega : 1 ≤ i - l)
      interval_cases s
      · simpa using hcard_base
      · have hcast2 : ((3 ^ l * 2 * n₁ : ℕ) : ZMod m) = 2 * ((3 ^ l * n₁ : ℕ) : ZMod m) := by
          push_cast; ring
        rw [hcast2, ← image_two_cyclotomicCoset4 hn 1 _, Finset.card_image_of_injective, hcard_base]
        have hcop2 : Nat.Coprime 2 m := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
          exact hcop4
        have hu2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop2
        intro x y hxy
        rw [multiplier_apply, multiplier_apply] at hxy; push_cast at hxy
        exact hu2.mul_left_cancel hxy
  · intro k l hk_ndvd hl
    have hk_mod_cases : k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hm_c : m = 3 ^ (i - l) * (3 ^ l * n₁) := by
      rw [hm_eq]; dsimp only [n]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hlift : ∀ (r t : ℕ), r % 3 = 1 →
        cyclotomicCoset4 m ((r * (t * (3 ^ l * n₁)) : ℕ) : ZMod m) =
          cyclotomicCoset4 m ((t * (3 ^ l * n₁) : ℕ) : ZMod m) := by
      intro r t hr_mod
      obtain ⟨u, hu⟩ := exists_four_pow_eq_of_mod_three_eq_one (by omega : 1 ≤ i - l) hr_mod
      have hmul_eq : ((4 : ZMod m) ^ u) * ((t * (3 ^ l * n₁) : ℕ) : ZMod m) =
          ((r * (t * (3 ^ l * n₁)) : ℕ) : ZMod m) := by
        rw [← sub_eq_zero]
        have hdvd_3 : ((3 ^ (i - l) : ℕ) : ℤ) ∣ (4 ^ u : ℤ) - r := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr hu
        have hdvd_m : (m : ℤ) ∣ ((4 ^ u : ℤ) - r) * (t * (3 ^ l * n₁)) := by
          rw [hm_c]; push_cast
          exact mul_dvd_mul hdvd_3 (dvd_mul_left _ _)
        have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd_m
        push_cast at hcast ⊢
        linear_combination hcast
      rw [cyclotomicCoset4_def, cyclotomicCoset4_def]
      apply ZMod.cyclotomicCoset_eq_of_mem hcop4
      rw [ZMod.mem_cyclotomicCoset]
      refine ⟨u, ?_⟩
      simpa [mul_comm] using hmul_eq.symm
    have h_mod1 : ∀ k : ℕ, k % 3 = 1 →
        cyclotomicCoset4 m ((k * 3 ^ l * n₁ : ℕ) : ZMod m) =
          cyclotomicCoset4 m ((3 ^ l * n₁ : ℕ) : ZMod m) := by
      intro k hk1
      have heq1 : k * 3 ^ l * n₁ = k * (1 * (3 ^ l * n₁)) := by ring
      have heq2 : 3 ^ l * n₁ = 1 * (3 ^ l * n₁) := by ring
      conv_lhs => rw [heq1]
      conv_rhs => rw [heq2]
      exact hlift k 1 hk1
    have h_mod2 : ∀ k : ℕ, k % 3 = 2 →
        cyclotomicCoset4 m ((k * 3 ^ l * n₁ : ℕ) : ZMod m) =
          cyclotomicCoset4 m ((2 * 3 ^ l * n₁ : ℕ) : ZMod m) := by
      intro k hk2
      have h2k : (2 * k) % 3 = 1 := by omega
      have hstep := h_mod1 (2 * k) h2k
      have himg := congrArg (fun S ↦ S.image (multiplier m 2)) hstep
      have hc1 : ((2 * k * 3 ^ l * n₁ : ℕ) : ZMod m) = 2 * ((k * 3 ^ l * n₁ : ℕ) : ZMod m) := by
        push_cast; ring
      rw [hc1, image_two_cyclotomicCoset4 hn 1, image_two_cyclotomicCoset4 hn 1] at himg
      have h4_eq : 2 * (2 * ((k * 3 ^ l * n₁ : ℕ) : ZMod m)) =
          ((k * 3 ^ l * n₁ : ℕ) : ZMod m) * ((4 : ℕ) : ZMod m) ^ 1 := by ring
      have h2_eq : 2 * ((3 ^ l * n₁ : ℕ) : ZMod m) = ((2 * 3 ^ l * n₁ : ℕ) : ZMod m) := by
        push_cast; ring
      rw [h4_eq, h2_eq, cyclotomicCoset4_def, cyclotomicCoset4_def] at himg
      change ZMod.cyclotomicCoset m 4 ((k * 3 ^ l * n₁ : ℕ) : ZMod m) =
        ZMod.cyclotomicCoset m 4 ((2 * 3 ^ l * n₁ : ℕ) : ZMod m)
      rw [← himg]
      exact (ZMod.cyclotomicCoset_eq_of_mem hcop4 ((ZMod.mem_cyclotomicCoset).mpr ⟨1, rfl⟩)).symm
    rcases hk_mod_cases with hk1 | hk2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
      exact h_mod1 k hk1
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      exact h_mod2 k hk2

/-- **Corollary `\ref{C:2}`**: Let `n = 3 ^ i * n₁` be odd with `n₁ > 1` and `i ≥ 1`. If
`gcd(n₁, 2 ^ (2 * j - 1) + 1) = 1` for all `1 ≤ j ≤ orderOf (4 : ZMod n)`, then there exists a
splitting `(X, S₁, S₂)` of `Ω_1 = ZMod n` given by `μ_{-2}` with
`X = {s ∈ Ω_1 : n₁ ∣ s.val}`, `|X| = 3 ^ i`, and `|S₁| = |S₂| = 3 ^ i * (n₁ - 1) / 2`. -/
theorem cor_C2_exists_cyclic_splitting {i n₁ : ℕ} (hi : 1 ≤ i) (hn₁_gt : 1 < n₁)
    (hn : Odd (3 ^ i * n₁))
    (hcop_odd : ∀ j : ℕ, 1 ≤ j →
      j ≤ orderOf (4 : ZMod (orderOf (1 : GF4ˣ) * (3 ^ i * n₁))) →
      Nat.Coprime n₁ (2 ^ (2 * j - 1) + 1)) :
    let n := 3 ^ i * n₁
    let m := orderOf (1 : GF4ˣ) * n
    ∃ X S₁ S₂ : Finset (ZMod m),
      IsSplitting n 1 X S₁ S₂ (-2) ∧
      X = (omegaSet n (orderOf (1 : GF4ˣ))).filter (fun s ↦ n₁ ∣ s.val) ∧
      X.card = 3 ^ i ∧
      S₁.card = 3 ^ i * (n₁ - 1) / 2 ∧
      S₂.card = 3 ^ i * (n₁ - 1) / 2 := by
  intro n m
  have hn_pos : 0 < n := hn.pos
  have ht1 : orderOf (1 : GF4ˣ) = 1 := orderOf_one
  have hm_eq : m = n := by dsimp only [m]; rw [ht1, one_mul]
  have hm_ne : NeZero m := neZero_orderOf_mul hn_pos 1
  have hcop4 : Nat.Coprime 4 m := coprime_four_orderOf_mul hn 1
  have hn₁_ndvd : ¬ 3 ∣ n₁ := by
    intro hdvd3
    have hcop_1 := hcop_odd 1 le_rfl (orderOf_pos_iff.mpr
      ((ZMod.isUnit_iff_coprime 4 m).mpr hcop4).isOfFinOrder)
    have hd3 : 3 ∣ 2 ^ (2 * 1 - 1) + 1 := by norm_num
    have := Nat.dvd_gcd hdvd3 hd3
    rw [hcop_1] at this
    omega
  have hndvd : ∀ j : ℕ, 1 ≤ j → j ≤ orderOf (4 : ZMod m) → ¬ (n ∣ 2 ^ (2 * j - 1) + 1) := by
    intro j hj1 hjr hdvd
    have hn₁_dvd : n₁ ∣ 2 ^ (2 * j - 1) + 1 :=
      dvd_trans (dvd_mul_left n₁ _) hdvd
    have hg := Nat.dvd_gcd dvd_rfl hn₁_dvd
    rw [hcop_odd j hj1 hjr] at hg
    exact absurd (Nat.le_of_dvd Nat.one_pos hg) (by omega)
  obtain ⟨h1_not_fix, _, _, _, _⟩ := prop_P4 hi hn hndvd
  have h1_mem : (1 : ZMod m) ∈ omegaSet n (orderOf (1 : GF4ˣ)) := by
    rw [omegaSet_def, Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr hn_pos, by simp⟩
  obtain ⟨X, S₁, S₂, hsp, hX_filter⟩ :=
    exists_splitting_of_exists_not_fix_coset hn 1 ⟨1, h1_mem, h1_not_fix⟩
  have hX_eq : X = (omegaSet n (orderOf (1 : GF4ˣ))).filter (fun s ↦ n₁ ∣ s.val) := by
    rw [hX_filter]
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun hxO ↦ ?_
    rw [fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn 1 hxO]
    constructor
    · rintro ⟨j, hj1, hjr, hdvd⟩
      conv_lhs at hdvd => arg 1; rw [ht1]
      rw [one_mul] at hdvd
      set g := Nat.gcd n x.val
      have hg_dvd_n : g ∣ 3 ^ i * n₁ := Nat.gcd_dvd_left n x.val
      have hcop_3n₁ : Nat.Coprime (3 ^ i) n₁ :=
        Nat.Coprime.pow_left _ (Nat.prime_three.coprime_iff_not_dvd.mpr hn₁_ndvd)
      set m₃ := Nat.gcd (3 ^ i) g
      set m₁ := Nat.gcd n₁ g
      have hg_eq : g = m₃ * m₁ := by
        calc
          g = Nat.gcd g (3 ^ i * n₁) := (Nat.gcd_eq_left hg_dvd_n).symm
          _ = Nat.gcd g (3 ^ i) * Nat.gcd g n₁ := hcop_3n₁.gcd_mul g
          _ = m₃ * m₁ := by rw [Nat.gcd_comm g (3 ^ i), Nat.gcd_comm g n₁]
      have hm₃_dvd : m₃ ∣ 3 ^ i := Nat.gcd_dvd_left _ _
      have hm₁_dvd : m₁ ∣ n₁ := Nat.gcd_dvd_left _ _
      have hn₁_pos : 0 < n₁ := pos_of_mul_pos_right hn_pos (Nat.zero_le _)
      have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁_dvd hn₁_pos
      have hm₃_pos : 0 < m₃ := Nat.pos_of_dvd_of_pos hm₃_dvd (pow_pos (by decide) i)
      have hdiv_prod : n / g = (3 ^ i / m₃) * (n₁ / m₁) := by
        dsimp only [n]
        rw [hg_eq]
        obtain ⟨q₃, hq₃⟩ := hm₃_dvd
        obtain ⟨q₁, hq₁⟩ := hm₁_dvd
        rw [hq₃, hq₁]
        have h1 : m₃ * q₃ * (m₁ * q₁) = (m₃ * m₁) * (q₃ * q₁) := by ring
        rw [h1, Nat.mul_div_cancel_left _ (Nat.mul_pos hm₃_pos hm₁_pos),
          Nat.mul_div_cancel_left _ hm₃_pos, Nat.mul_div_cancel_left _ hm₁_pos]
      have hdvd_n₁ : n₁ / m₁ ∣ 2 ^ (2 * j - 1) + 1 :=
        dvd_trans (hdiv_prod ▸ dvd_mul_left _ _) hdvd
      have hg1 := Nat.dvd_gcd (Nat.div_dvd_of_dvd hm₁_dvd) hdvd_n₁
      rw [hcop_odd j hj1 hjr] at hg1
      have hdiv1 : n₁ / m₁ = 1 := Nat.dvd_one.mp hg1
      have hm₁_eq : m₁ = n₁ := by
        obtain ⟨q₁, hq₁⟩ := hm₁_dvd
        rw [hq₁, Nat.mul_div_cancel_left _ hm₁_pos] at hdiv1
        rw [hq₁, hdiv1, mul_one]
      have hn₁_dvd_g : n₁ ∣ g := hm₁_eq ▸ Nat.gcd_dvd_right n₁ g
      exact dvd_trans hn₁_dvd_g (Nat.gcd_dvd_right n x.val)
    · intro hn₁_dvd
      have hn₁_dvd_gcd : n₁ ∣ Nat.gcd n x.val :=
        Nat.dvd_gcd (dvd_mul_left n₁ (3 ^ i)) hn₁_dvd
      have hdiv_dvd : n / Nat.gcd n x.val ∣ 3 ^ i := by
        obtain ⟨c, hc⟩ := hn₁_dvd_gcd
        dsimp only [n]
        have hpos_g : 0 < Nat.gcd n x.val := Nat.gcd_pos_of_pos_left _ hn_pos
        rw [hc]
        have hdvd_3i : c ∣ 3 ^ i := by
          have hd := Nat.gcd_dvd_left n x.val
          dsimp only [n] at hd
          rw [hc, mul_comm] at hd
          exact (Nat.mul_dvd_mul_iff_right (pos_of_mul_pos_right hn_pos (Nat.zero_le _))).mp hd
        obtain ⟨d, hd⟩ := hdvd_3i
        have hpos_cn₁ : 0 < c * n₁ := by
          rw [hc, mul_comm] at hpos_g
          exact hpos_g
        have hmul_eq : (3 ^ i * n₁) / (n₁ * c) = d := by
          rw [hd, mul_comm n₁ c, mul_right_comm c d n₁]
          exact Nat.mul_div_cancel_left d hpos_cn₁
        rw [hmul_eq]
        exact ⟨c, hd.trans (mul_comm c d)⟩
      obtain ⟨k₀, hk₀⟩ := Odd.pow (by decide : Odd 3) (n := i - 1)
      refine ⟨k₀ + 1, by omega, ?_, ?_⟩
      · have hle := three_pow_sub_one_le_orderOf_four hi (hm_eq ▸ dvd_mul_right _ _) hcop4
        omega
      · conv_lhs => arg 1; rw [ht1]
        rw [one_mul, show 2 * (k₀ + 1) - 1 = 3 ^ (i - 1) by omega]
        have hdvd_pow : 3 ^ i ∣ 3 ^ ((i - 1) + 1) := Nat.pow_dvd_pow 3 (by omega)
        exact dvd_trans (dvd_trans hdiv_dvd hdvd_pow)
          (three_pow_succ_dvd_two_pow_three_pow_add_one (i - 1))
  have hX_card : X.card = 3 ^ i := by
    have hbij : X = (Finset.range (3 ^ i)).image (fun k ↦ ((k * n₁ : ℕ) : ZMod m)) := by
      rw [hX_eq]
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, ⟨k, hk⟩⟩
        have hx_lt : x.val < m := ZMod.val_lt x
        rw [hm_eq] at hx_lt
        have hn₁_pos : 0 < n₁ := pos_of_mul_pos_right hn_pos (Nat.zero_le _)
        have hk_mul : k * n₁ < 3 ^ i * n₁ := by
          dsimp only [n] at hx_lt
          nlinarith
        refine ⟨k, Nat.lt_of_mul_lt_mul_right hk_mul, ?_⟩
        exact (congrArg Nat.cast ((mul_comm k n₁).trans hk.symm)).trans (ZMod.natCast_zmod_val x)
      · rintro ⟨k, hk, rfl⟩
        have hlt : k * n₁ < m := by
          rw [hm_eq]; dsimp only [n]
          exact Nat.mul_lt_mul_of_pos_right hk (pos_of_mul_pos_right hn_pos (Nat.zero_le _))
        refine ⟨?_, ⟨k, by rw [ZMod.val_natCast_of_lt hlt, mul_comm]⟩⟩
        rw [omegaSet_def, Finset.mem_image]
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have hcast : (((n - 1) * orderOf (1 : GF4ˣ) + 1 : ℕ) : ZMod m) = (m : ZMod m) := by
            rw [ht1, mul_one, Nat.sub_add_cancel hn_pos, hm_eq]
          simpa [zero_mul] using hcast.trans (ZMod.natCast_self m)
        · refine ⟨k * n₁ - 1, Finset.mem_range.mpr (by rw [hm_eq] at hlt; omega), ?_⟩
          have hn₁_pos : 0 < n₁ := pos_of_mul_pos_right hn_pos (Nat.zero_le _)
          have hcast :
              (((k * n₁ - 1) * orderOf (1 : GF4ˣ) + 1 : ℕ) : ZMod m) =
                ((k * n₁ : ℕ) : ZMod m) := by
            rw [ht1, mul_one, Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hk0) hn₁_pos)]
          simpa using hcast
    rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' := Finset.mem_range.mp hk₁
    have hk₂' := Finset.mem_range.mp hk₂
    have hn₁_pos : 0 < n₁ := pos_of_mul_pos_right hn_pos (Nat.zero_le _)
    have hlt1 : k₁ * n₁ < m := hm_eq ▸ Nat.mul_lt_mul_of_pos_right hk₁' hn₁_pos
    have hlt2 : k₂ * n₁ < m := hm_eq ▸ Nat.mul_lt_mul_of_pos_right hk₂' hn₁_pos
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact Nat.eq_of_mul_eq_mul_right hn₁_pos hv
  have hinj2 := multiplier_negTwo_injective hn 1
  have hS₂_card : S₂.card = S₁.card := by
    rw [← hsp.map_S₁, Finset.card_image_of_injective S₁ hinj2]
  have hsum_card : X.card + S₁.card + S₂.card = n := by
    rw [← Finset.card_union_of_disjoint hsp.disjoint_XS₁,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hsp.disjoint_XS₂, hsp.disjoint_S₁S₂⟩),
      hsp.union_eq, card_omegaSet hn_pos 1]
  refine ⟨X, S₁, S₂, hsp, hX_eq, hX_card, ?_, ?_⟩
  · rw [hX_card, hS₂_card] at hsum_card
    dsimp only [n] at hsum_card
    have hn_eq : 3 ^ i * n₁ = 3 ^ i + 3 ^ i * (n₁ - 1) := by
      cases n₁ with
      | zero => omega
      | succ d => simp [Nat.mul_succ, add_comm]
    omega
  · rw [hX_card, hS₂_card] at hsum_card
    dsimp only [n] at hsum_card
    have hn_eq : 3 ^ i * n₁ = 3 ^ i + 3 ^ i * (n₁ - 1) := by
      cases n₁ with
      | zero => omega
      | succ d => simp [Nat.mul_succ, add_comm]
    omega

end Papers.arxiv_2312_06504

