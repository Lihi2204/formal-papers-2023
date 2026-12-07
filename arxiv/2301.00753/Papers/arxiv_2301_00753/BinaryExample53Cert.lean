module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.BinaryPolyCert

import Mathlib.Algebra.CharP.Two
import Papers.arxiv_2301_00753.BinaryExample53Data
import Papers.arxiv_2301_00753.BinaryTableCert

/-!
# Meet-in-the-Middle Minimum-Distance Certificates for Example 5.3

Cyclic-gap meet-in-the-middle syndrome separator certificates proving `d(C^{⊥_s}) ≥ 6` and
`d(C^{⊥_s} ⊔ C) ≥ 5` unconditionally for Example 5.3 (`n = 35`, `[[37, 17, d]]_2`, `6 ≤ d`).
-/

public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

section Example53MinDistCert

private def polyModXn (n p : ℕ) : ℕ :=
  if n == 0 then 0 else (polyDivModNat p (expsToNat [0, n])).2

private def synColPair (H : List (ℕ × ℕ)) (p : ℕ) : ℕ × ℕ :=
  (H.zipIdx).foldl (fun (accLo, accHi) ((hLo, hHi), idx) ↦
    (if hHi.testBit p then accLo ^^^ (1 <<< idx) else accLo,
     if hLo.testBit p then accHi ^^^ (1 <<< idx) else accHi)) (0, 0)

private def mkPosSyns (H : List (ℕ × ℕ)) (M : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (M - 1)).map fun j ↦
    let p := synColPair H (j + 1)
    (p.1, p.2, p.1 ^^^ p.2)

private def checkWtLe1 (P : ℕ → Bool) (pos : List (ℕ × ℕ × ℕ)) : Bool :=
  P 0 && pos.all fun (a, b, c) ↦ P a && P b && P c

private def checkPairs (P : ℕ → Bool) (a b c : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (a2, b2, c2) :: rest =>
    P (a ^^^ a2) && P (a ^^^ b2) && P (a ^^^ c2) &&
    P (b ^^^ a2) && P (b ^^^ b2) && P (b ^^^ c2) &&
    P (c ^^^ a2) && P (c ^^^ b2) && P (c ^^^ c2) &&
    checkPairs P a b c rest

private def checkWtLe2 (P : ℕ → Bool) : List (ℕ × ℕ × ℕ) → Bool
  | [] => P 0
  | (a, b, c) :: rest =>
    P a && P b && P c && checkPairs P a b c rest && checkWtLe2 P rest

private noncomputable def vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F] (ω : F)
    (n : ℕ) (lh : ℕ × ℕ) : Fin n → F :=
  fun i ↦
    algebraMap (ZMod 2) F (boolToZMod2 (lh.1.testBit i.1)) +
      algebraMap (ZMod 2) F (boolToZMod2 (lh.2.testBit i.1)) * ω

private theorem coord_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (lh : ℕ × ℕ) (i : Fin n) :
    coordZero 2 F ω (vecOfPair ω n lh i) = boolToZMod2 (lh.1.testBit i.1) ∧
      coordOne 2 F ω (vecOfPair ω n lh i) = boolToZMod2 (lh.2.testBit i.1) := by
  have h1 := eq_coordZero_add_coordOne_mul (p := 2) (ω := ω) (vecOfPair ω n lh i)
  have hdiff : algebraMap (ZMod 2) F
        (coordZero 2 F ω (vecOfPair ω n lh i) - boolToZMod2 (lh.1.testBit i.1)) +
      algebraMap (ZMod 2) F
        (coordOne 2 F ω (vecOfPair ω n lh i) - boolToZMod2 (lh.2.testBit i.1)) * ω = 0 := by
    simp only [map_sub, vecOfPair] at h1 ⊢
    linear_combination -h1
  have h01 := Fintype.linearIndependent_iff.mp
    (QuadraticBasis.linearIndependent_one_ω (p := 2) (F := F) (ω := ω))
    ![coordZero 2 F ω (vecOfPair ω n lh i) - boolToZMod2 (lh.1.testBit i.1),
      coordOne 2 F ω (vecOfPair ω n lh i) - boolToZMod2 (lh.2.testBit i.1)]
    (by
      rw [Fin.sum_univ_two]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] using
        hdiff)
  exact ⟨sub_eq_zero.mp (h01 0), sub_eq_zero.mp (h01 1)⟩

private theorem coordZero_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (lh : ℕ × ℕ) (i : Fin n) :
    coordZero 2 F ω (vecOfPair ω n lh i) = boolToZMod2 (lh.1.testBit i.1) :=
  (coord_vecOfPair lh i).1

private theorem coordOne_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (lh : ℕ × ℕ) (i : Fin n) :
    coordOne 2 F ω (vecOfPair ω n lh i) = boolToZMod2 (lh.2.testBit i.1) :=
  (coord_vecOfPair lh i).2

private theorem cyclicQuot_vecOfPair {F : Type*} [Field F] [Algebra (ZMod 2) F] (ω : F)
    {n : ℕ} [NeZero n] {lo hi : ℕ} (hlo : lo < 2 ^ n) (hhi : hi < 2 ^ n) :
    TauCeti.cyclicQuotLinearEquiv F n (vecOfPair ω n (lo, hi)) =
      liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly lo)) +
        mkPolyQuot n (Polynomial.C ω) * liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly hi)) := by
  rw [TauCeti.cyclicQuotLinearEquiv_apply]
  have hcw : TauCeti.codewordToPoly (vecOfPair ω n (lo, hi)) =
      (ofNatPoly lo).map (algebraMap (ZMod 2) F) +
        Polynomial.C ω * (ofNatPoly hi).map (algebraMap (ZMod 2) F) := by
    ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
      coeff_ofNatPoly, coeff_ofNatPoly]
    by_cases hm : m < n
    · rw [TauCeti.coeff_codewordToPoly _ ⟨m, hm⟩]
      dsimp only [vecOfPair]
      cases lo.testBit m <;> cases hi.testBit m <;> simp [boolToZMod2_false, boolToZMod2_true]
    · rw [TauCeti.coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hm)]
      have hge : n ≤ m := Nat.not_lt.mp hm
      have hpow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hge
      have hbl : lo.testBit m = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo hpow)
      have hbh : hi.testBit m = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi hpow)
      simp [hbl, hbh]
  rw [hcw]
  simp only [liftPolyQuot2_mk, ← mkPolyQuot_apply, map_add, map_mul]

private theorem cyclicShift_map_cyclicQuot {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {n : ℕ} [NeZero n] (M : Submodule (ZMod 2)[X] (PolyQuot F n)) :
    ∀ x ∈ (submoduleToZModSubmodule M).map
      ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap,
      TauCeti.cyclicShift F n x ∈ (submoduleToZModSubmodule M).map
        ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap := by
  intro x hx
  rcases Submodule.mem_map.mp hx with ⟨y, hyM, rfl⟩
  refine Submodule.mem_map.mpr ⟨(X : (ZMod 2)[X]) • y, M.smul_mem X hyM, ?_⟩
  apply (TauCeti.cyclicQuotLinearEquiv F n).injective
  simp only [LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
    TauCeti.cyclicQuotLinearEquiv_cyclicShift, LinearEquiv.apply_symm_apply]
  rw [zmodPoly_smul_def, Polynomial.map_X, mkPolyQuot_apply]

private theorem cyclicShift_iterate_n_eq_self {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (w : Fin n → F) :
    (TauCeti.cyclicShift F n)^[n] w = w := by
  have hiter : ∀ k : ℕ, TauCeti.cyclicQuotLinearEquiv F n ((TauCeti.cyclicShift F n)^[k] w) =
      mkPolyQuot n (X ^ k) * TauCeti.cyclicQuotLinearEquiv F n w := by
    intro k
    induction k with
    | zero => simp [mkPolyQuot_apply]
    | succ k ih =>
      rw [Function.iterate_succ_apply', TauCeti.cyclicQuotLinearEquiv_cyclicShift, ih,
        pow_succ', mkPolyQuot_apply, map_mul, mul_assoc]
      rfl
  apply (TauCeti.cyclicQuotLinearEquiv F n).injective
  rw [hiter n]
  have hx1 : mkPolyQuot n (X ^ n : F[X]) = 1 :=
    ((mkPolyQuot_eq_iff (R := F) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)
  rw [hx1, one_mul]

private theorem symplecticDual_cyclic {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} [NeZero n]
    {C : Submodule (ZMod 2) (Fin n → F)}
    (hC : ∀ w ∈ C, TauCeti.cyclicShift F n w ∈ C) :
    ∀ x ∈ symplecticDual 2 F ω n C,
      TauCeti.cyclicShift F n x ∈ symplecticDual 2 F ω n C := by
  intro x hx
  rw [mem_symplecticDual_iff_left] at hx ⊢
  intro w hw
  have hsh : ∀ k : ℕ, (TauCeti.cyclicShift F n)^[k] w ∈ C := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [Function.iterate_succ_apply']; exact hC _ ih
  let u := (TauCeti.cyclicShift F n)^[n - 1] w
  have hu : u ∈ C := hsh (n - 1)
  have hu_sh : TauCeti.cyclicShift F n u = w := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have heq : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
    calc
      TauCeti.cyclicShift F n u = (TauCeti.cyclicShift F n)^[(n - 1) + 1] w :=
        (Function.iterate_succ_apply' (TauCeti.cyclicShift F n) (n - 1) w).symm
      _ = (TauCeti.cyclicShift F n)^[n] w := by rw [heq]
      _ = w := cyclicShift_iterate_n_eq_self w
  calc
    symplecticForm 2 F ω n (TauCeti.cyclicShift F n x) w =
      symplecticForm 2 F ω n (TauCeti.cyclicShift F n x) (TauCeti.cyclicShift F n u) := by
        rw [hu_sh]
    _ = symplecticForm 2 F ω n x u := symplecticForm_cyclicShift 2 F ω n x u
    _ = 0 := hx u hu

private theorem hammingNorm_cyclicShift {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) :
    by classical exact hammingNorm (TauCeti.cyclicShift F n x) = hammingNorm x := by
  classical
  have hcard : ∀ v : Fin n → F, hammingNorm v = ∑ i : Fin n, if v i ≠ 0 then 1 else 0 := by
    intro v
    have hc : hammingNorm v = (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card := rfl
    rw [hc, Finset.card_filter]
  rw [hcard, hcard]
  simp_rw [TauCeti.cyclicShift_apply]
  exact Fintype.sum_equiv (TauCeti.cyclicShiftPerm n).symm _
    (fun q ↦ if x q ≠ 0 then 1 else 0) (fun _ ↦ rfl)

private theorem cyclicShiftPerm_symm_eq_sub_one (n : ℕ) [NeZero n] (j : Fin n) :
    (TauCeti.cyclicShiftPerm n).symm j = j - 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    cases m with
    | zero => exact Fin.ext (by simp)
    | succ m' =>
      ext
      by_cases hj : j.1 = 0
      · have hj0 : j = 0 := Fin.ext hj
        rw [hj0]
        change (0 + (m' + 1)) % (m' + 2) = (0 - 1 : Fin (m' + 2)).1
        have h1 : (0 - 1 : Fin (m' + 2)).1 = m' + 1 := by rw [Fin.val_sub]; simp
        rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · change (j.1 + (m' + 1)) % (m' + 2) = (j - 1 : Fin (m' + 2)).1
        have hle : (1 : Fin (m' + 2)) ≤ j := by change (1 : ℕ) ≤ j.1; omega
        rw [Fin.coe_sub_iff_le.mpr hle]
        have h1 : (1 : Fin (m' + 2)).1 = 1 := rfl
        rw [h1]
        have heq : j.1 + (m' + 1) = (m' + 2) + (j.1 - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem cyclicShift_perm_iter_eq_sub {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (x : Fin n → F) (k : ℕ) (i : Fin n) :
    (TauCeti.cyclicShift F n)^[k] x i =
      x (i - ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩) := by
  induction k generalizing i with
  | zero =>
    have h0 : (⟨0 % n, Nat.mod_lt 0 (NeZero.pos n)⟩ : Fin n) = 0 := Fin.ext (Nat.zero_mod n)
    rw [Function.iterate_zero_apply, h0, sub_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', TauCeti.cyclicShift_apply, ih,
      cyclicShiftPerm_symm_eq_sub_one]
    congr 1
    rw [sub_sub]
    congr 1
    apply Fin.ext
    rw [Fin.val_add]
    change ((1 : Fin n).1 + k % n) % n = (k + 1) % n
    rw [Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_comm]

private def toFin (n : ℕ) [NeZero n] (m : ℕ) : Fin n :=
  ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩

private theorem toFin_sub {n a b : ℕ} [NeZero n] (hb : b ≤ a) (ha : a ≤ n) :
    toFin n (a - b) = toFin n a - toFin n b := by
  apply Fin.ext
  dsimp only [toFin]
  rw [Fin.val_sub]
  dsimp only
  by_cases ha_eq : a = n
  · rw [ha_eq]
    by_cases hb_eq : b = n
    · rw [hb_eq]; simp
    · have hbn : b < n := lt_of_le_of_ne (by omega) hb_eq
      rw [Nat.mod_eq_of_lt hbn, Nat.mod_self, Nat.add_zero]
  · have han : a < n := lt_of_le_of_ne ha ha_eq
    have hbn : b < n := lt_of_le_of_lt hb han
    rw [Nat.mod_eq_of_lt hbn, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt (by omega)]
    have h1 : n - b + a = n + (a - b) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem cyclic_gap_exists {F : Type*} [Field F] {n w d : ℕ} [NeZero n]
    (_hw : 1 ≤ w) (_hd : 1 ≤ d) (hgap : w * d < n)
    {x : Fin n → F} (hx0 : x ≠ 0) (hxwt : by classical exact hammingNorm x ≤ w) :
    ∃ s : Fin n, x s ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ d →
      x (s - toFin n j) = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hx0
    ext i
    by_contra hxi
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
    rw [hne] at hi
    exact Finset.notMem_empty i hi
  have hS_card : S.card ≤ w := by simpa [S, hammingNorm] using hxwt
  let U : Finset (Fin n) :=
    S.biUnion (fun t : Fin n ↦ (Finset.range d).image (fun i : ℕ ↦ t + toFin n i))
  have hU_card : U.card < n := by
    have h1 :
        U.card ≤ ∑ _t ∈ S, ((Finset.range d).image (fun i : ℕ ↦ _t + toFin n i)).card :=
      Finset.card_biUnion_le
    have h2 : ∀ t : Fin n,
        ((Finset.range d).image (fun i : ℕ ↦ t + toFin n i)).card ≤ d := fun t ↦
      Finset.card_image_le.trans (by simp)
    have h3 : U.card ≤ S.card * d := by
      calc
        U.card ≤ ∑ _t ∈ S, d := h1.trans (Finset.sum_le_sum fun t _ ↦ h2 t)
        _ = S.card * d := by simp
    exact lt_of_le_of_lt (h3.trans (Nat.mul_le_mul_right d hS_card)) hgap
  have hp_exists : ∃ p : Fin n, p ∉ U := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ U := fun p _ ↦ hall p
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨p, hp⟩ := hp_exists
  have hhit : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ p + toFin n k ∈ S := by
    obtain ⟨s₀, hs₀⟩ := hS_ne
    by_cases hsp : s₀ = p
    · refine ⟨n, NeZero.pos n, le_rfl, ?_⟩
      have h0 : toFin n n = 0 := Fin.ext (Nat.mod_self n)
      simpa [h0, hsp] using hs₀
    · let dval := (s₀ - p).1
      have hdpos : 1 ≤ dval := by
        by_contra h0
        have hz : (s₀ - p).1 = 0 := by omega
        exact hsp (sub_eq_zero.mp (Fin.ext hz))
      refine ⟨dval, hdpos, le_of_lt (s₀ - p).2, ?_⟩
      have hd_cast : toFin n dval = s₀ - p := by
        ext
        exact Nat.mod_eq_of_lt (s₀ - p).2
      simpa [hd_cast, add_sub_cancel] using hs₀
  let k := Nat.find hhit
  have hk_spec : 1 ≤ k ∧ k ≤ n ∧ p + toFin n k ∈ S := Nat.find_spec hhit
  refine ⟨p + toFin n k, (Finset.mem_filter.mp hk_spec.2.2).2, fun j hj1 hjd ↦ ?_⟩
  by_contra hne0
  have hmem : p + toFin n k - toFin n j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩
  by_cases hjk : j < k
  · have hlt : k - j < k := by omega
    have hspec := Nat.find_min hhit hlt
    apply hspec
    refine ⟨by omega, by omega, ?_⟩
    have hcast : toFin n (k - j) = toFin n k - toFin n j :=
      toFin_sub (le_of_lt hjk) hk_spec.2.1
    rw [hcast, ← add_sub_assoc]
    exact hmem
  · have hkj : k ≤ j := Nat.not_lt.mp hjk
    have hjn : j ≤ n := by
      have hdn : d < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left d _hw) hgap
      omega
    apply hp
    refine Finset.mem_biUnion.mpr ⟨p + toFin n k - toFin n j, hmem, ?_⟩
    refine Finset.mem_image.mpr ⟨j - k, Finset.mem_range.mpr (by omega), ?_⟩
    have hcast : toFin n (j - k) = toFin n j - toFin n k :=
      toFin_sub hkj hjn
    rw [hcast]
    abel

private theorem testBit_one_eq (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  cases k with
  | zero => decide
  | succ m =>
    rw [Nat.testBit_succ]
    simp

private def bitsToNat (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if f m then bitsToNat f m ||| (1 <<< m) else bitsToNat f m

private theorem testBit_bitsToNat (f : ℕ → Bool) (m k : ℕ) :
    (bitsToNat f m).testBit k = (decide (k < m) && f k) := by
  induction m with
  | zero => simp [bitsToNat]
  | succ m ih =>
    dsimp only [bitsToNat]
    by_cases hfm : f m = true
    · simp only [hfm, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq, ih]
      by_cases hk : k = m
      · subst hk; simp [hfm]
      · by_cases hlt : k < m
        · have hne : ¬ (m ≤ k) := by omega
          simp [hlt, hne, show k < m + 1 by omega]
        · have h1 : ¬ (k < m + 1) := by omega
          have hsub0 : k - m ≠ 0 := by omega
          simp [hlt, h1, hsub0]
    · have hff : f m = false := Bool.eq_false_iff.mpr hfm
      simp only [hff, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hk : k = m
      · subst hk; simp [hff]
      · have heq : decide (k < m) = decide (k < m + 1) := by
          apply decide_eq_decide.mpr; constructor <;> intro h <;> omega
        rw [heq]

private noncomputable def synNat {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) (x : Fin n → F) : ℕ :=
  bitsToNat (fun k ↦
    if hk : k < H.length then
      decide (symplecticForm 2 F ω n (vecOfPair ω n H[k]) x = 1)
    else false) H.length

private theorem testBit_synNat {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) (x : Fin n → F) (k : ℕ) :
    (synNat (ω := ω) H x).testBit k =
      if hk : k < H.length then
        decide (symplecticForm 2 F ω n (vecOfPair ω n H[k]) x = 1)
      else false := by
  rw [synNat, testBit_bitsToNat]
  by_cases hk : k < H.length <;> simp [hk]

private theorem synNat_zero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) :
    synNat (ω := ω) H (0 : Fin n → F) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_synNat, Nat.zero_testBit]
  split_ifs with hk
  · simp
  · rfl

private theorem synNat_add {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) (x y : Fin n → F) :
    synNat (ω := ω) H (x + y) = synNat (ω := ω) H x ^^^ synNat (ω := ω) H y := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_synNat, testBit_synNat, testBit_synNat]
  split_ifs with hk
  · rw [map_add]
    generalize symplecticForm 2 F ω n (vecOfPair ω n H[k]) x = a
    generalize symplecticForm 2 F ω n (vecOfPair ω n H[k]) y = b
    fin_cases a <;> fin_cases b <;> decide
  · rfl

private theorem synNat_eq_zero_of_orth {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) (x : Fin n → F)
    (horth : ∀ h ∈ H, symplecticForm 2 F ω n (vecOfPair ω n h) x = 0) :
    synNat (ω := ω) H x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_synNat, Nat.zero_testBit]
  split_ifs with hk
  · rw [horth H[k] (List.getElem_mem hk)]; decide
  · rfl

private noncomputable def basisVec (F : Type*) [Field F] [Algebra (ZMod 2) F] (ω : F)
    {n : ℕ} (p : Fin n) (c0 c1 : ZMod 2) : Fin n → F :=
  fun i ↦ if i = p then algebraMap (ZMod 2) F c0 + algebraMap (ZMod 2) F c1 * ω else 0

private theorem basisVec_eq_add {F : Type*} [Field F] [Algebra (ZMod 2) F] (ω : F)
    {n : ℕ} (p : Fin n) :
    basisVec F ω p 1 1 = basisVec F ω p 1 0 + basisVec F ω p 0 1 := by
  ext i
  dsimp only [basisVec, Pi.add_apply]
  split_ifs <;> simp

private theorem coord_basisVec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (p : Fin n) (c0 c1 : ZMod 2) (i : Fin n) :
    coordZero 2 F ω (basisVec F ω p c0 c1 i) = (if i = p then c0 else 0) ∧
      coordOne 2 F ω (basisVec F ω p c0 c1 i) = (if i = p then c1 else 0) := by
  by_cases hi : i = p
  · subst hi
    have h1 := eq_coordZero_add_coordOne_mul (p := 2) (ω := ω) (basisVec F ω i c0 c1 i)
    have hdiff : algebraMap (ZMod 2) F (coordZero 2 F ω (basisVec F ω i c0 c1 i) - c0) +
        algebraMap (ZMod 2) F (coordOne 2 F ω (basisVec F ω i c0 c1 i) - c1) * ω = 0 := by
      simp only [map_sub, basisVec, ↓reduceIte] at h1 ⊢
      linear_combination -h1
    have h01 := Fintype.linearIndependent_iff.mp
      (QuadraticBasis.linearIndependent_one_ω (p := 2) (F := F) (ω := ω))
      ![coordZero 2 F ω (basisVec F ω i c0 c1 i) - c0,
        coordOne 2 F ω (basisVec F ω i c0 c1 i) - c1]
      (by
        rw [Fin.sum_univ_two]
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] using
          hdiff)
    simp [sub_eq_zero.mp (h01 0), sub_eq_zero.mp (h01 1)]
  · simp [basisVec, hi]

private theorem testBit_synColPair (H : List (ℕ × ℕ)) (p k : ℕ) :
    (synColPair H p).1.testBit k =
        (if hk : k < H.length then H[k].2.testBit p else false) ∧
      (synColPair H p).2.testBit k =
        (if hk : k < H.length then H[k].1.testBit p else false) := by
  have hfold : ∀ (L : List (ℕ × ℕ)) (off : ℕ) (a0 b0 : ℕ),
      let res := (L.zipIdx off).foldl (fun (accLo, accHi) ((hLo, hHi), idx) ↦
        (if hHi.testBit p then accLo ^^^ (1 <<< idx) else accLo,
         if hLo.testBit p then accHi ^^^ (1 <<< idx) else accHi)) (a0, b0)
      res.1.testBit k = (a0.testBit k !=
        (if hk : off ≤ k ∧ k < off + L.length then L[k - off].2.testBit p else false)) ∧
      res.2.testBit k = (b0.testBit k !=
        (if hk : off ≤ k ∧ k < off + L.length then L[k - off].1.testBit p else false)) := by
    intro L
    induction L with
    | nil =>
      intro off a0 b0
      simp only [List.zipIdx_nil, List.foldl_nil, List.length_nil, add_zero]
      have hno : ¬ (off ≤ k ∧ k < off) := by omega
      simp [hno]
    | cons hd tl ih =>
      intro off a0 b0
      rcases hd with ⟨hLo, hHi⟩
      dsimp only [List.zipIdx_cons, List.foldl_cons]
      have hstep := ih (off + 1)
        (if hHi.testBit p then a0 ^^^ (1 <<< off) else a0)
        (if hLo.testBit p then b0 ^^^ (1 <<< off) else b0)
      dsimp only at hstep
      rcases hstep with ⟨h1, h2⟩
      constructor
      · rw [h1]
        by_cases hko : k = off
        · subst hko
          have hno : ¬ (k + 1 ≤ k ∧ k < k + 1 + tl.length) := by omega
          have hyes : k ≤ k ∧ k < k + (tl.length + 1) := by omega
          simp only [hno, ↓reduceDIte, Bool.bne_false, List.length_cons, hyes, Nat.sub_self,
            List.getElem_cons_zero]
          by_cases hb : hHi.testBit p = true <;> simp [hb]
        · have heq : (if h : off + 1 ≤ k ∧ k < off + 1 + tl.length then
              tl[k - (off + 1)].2.testBit p else false) =
            (if h : off ≤ k ∧ k < off + (tl.length + 1) then
              ((hLo, hHi) :: tl)[k - off]'(by rw [List.length_cons]; omega) |>.2.testBit p
            else false) := by
            split_ifs with ha hb
            · have hm : k - off = (k - (off + 1)) + 1 := by omega
              simp only [hm, List.getElem_cons_succ]
            · omega
            · omega
            · rfl
          rw [heq]
          by_cases hb : hHi.testBit p = true
          · simp only [hb, ↓reduceIte, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_one_eq]
            by_cases hlt : off ≤ k
            · have hne0 : k - off ≠ 0 := by omega
              by_cases hlt2 : k < off + (tl.length + 1) <;> simp [hlt, hne0, hlt2]
            · simp [hlt]
          · have hbf : hHi.testBit p = false := Bool.eq_false_iff.mpr hb
            by_cases h1 : off ≤ k <;> by_cases h2 : k < off + (tl.length + 1) <;>
              simp [hbf, h1, h2]
      · rw [h2]
        by_cases hko : k = off
        · subst hko
          have hno : ¬ (k + 1 ≤ k ∧ k < k + 1 + tl.length) := by omega
          have hyes : k ≤ k ∧ k < k + (tl.length + 1) := by omega
          simp only [hno, ↓reduceDIte, Bool.bne_false, List.length_cons, hyes, Nat.sub_self,
            List.getElem_cons_zero]
          by_cases hb : hLo.testBit p = true <;> simp [hb]
        · have heq : (if h : off + 1 ≤ k ∧ k < off + 1 + tl.length then
              tl[k - (off + 1)].1.testBit p else false) =
            (if h : off ≤ k ∧ k < off + (tl.length + 1) then
              ((hLo, hHi) :: tl)[k - off]'(by rw [List.length_cons]; omega) |>.1.testBit p
            else false) := by
            split_ifs with ha hb
            · have hm : k - off = (k - (off + 1)) + 1 := by omega
              simp only [hm, List.getElem_cons_succ]
            · omega
            · omega
            · rfl
          rw [heq]
          by_cases hb : hLo.testBit p = true
          · simp only [hb, ↓reduceIte, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_one_eq]
            by_cases hlt : off ≤ k
            · have hne0 : k - off ≠ 0 := by omega
              by_cases hlt2 : k < off + (tl.length + 1) <;> simp [hlt, hne0, hlt2]
            · simp [hlt]
          · have hbf : hLo.testBit p = false := Bool.eq_false_iff.mpr hb
            by_cases h1 : off ≤ k <;> by_cases h2 : k < off + (tl.length + 1) <;>
              simp [hbf, h1, h2]
  have h0 := hfold H 0 0 0
  dsimp only [synColPair]
  simpa using h0

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [left; right] <;> rfl

private theorem synNat_basisVec_10 {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) (p : Fin n) :
    synNat (ω := ω) H (basisVec F ω p 1 0) = (synColPair H p.1).1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_synNat, (testBit_synColPair H p.1 k).1]
  split_ifs with hk
  · rw [symplecticForm_apply]
    have hterm : ∀ i : Fin n,
        (coordZero 2 F ω (basisVec F ω p 1 0 i) * coordOne 2 F ω (vecOfPair ω n H[k] i) -
          coordZero 2 F ω (vecOfPair ω n H[k] i) * coordOne 2 F ω (basisVec F ω p 1 0 i)) =
        if i = p then boolToZMod2 (H[k].2.testBit p.1) else 0 := fun i ↦ by
      rw [(coord_basisVec p 1 0 i).1, (coord_basisVec p 1 0 i).2, coordZero_vecOfPair,
        coordOne_vecOfPair]
      by_cases hi : i = p
      · subst hi; simp
      · simp [hi]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    cases H[k].2.testBit p.1 <;> decide
  · rfl

private theorem synNat_basisVec_01 {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) (p : Fin n) :
    synNat (ω := ω) H (basisVec F ω p 0 1) = (synColPair H p.1).2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_synNat, (testBit_synColPair H p.1 k).2]
  split_ifs with hk
  · rw [symplecticForm_apply]
    have hterm : ∀ i : Fin n,
        (coordZero 2 F ω (basisVec F ω p 0 1 i) * coordOne 2 F ω (vecOfPair ω n H[k] i) -
          coordZero 2 F ω (vecOfPair ω n H[k] i) * coordOne 2 F ω (basisVec F ω p 0 1 i)) =
        if i = p then -boolToZMod2 (H[k].1.testBit p.1) else 0 := fun i ↦ by
      rw [(coord_basisVec p 0 1 i).1, (coord_basisVec p 0 1 i).2, coordZero_vecOfPair,
        coordOne_vecOfPair]
      by_cases hi : i = p
      · subst hi; simp
      · simp [hi]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    cases H[k].1.testBit p.1 <;> decide
  · rfl

private theorem synNat_basisVec_11 {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) (p : Fin n) :
    synNat (ω := ω) H (basisVec F ω p 1 1) =
      (synColPair H p.1).1 ^^^ (synColPair H p.1).2 := by
  rw [basisVec_eq_add, synNat_add, synNat_basisVec_10, synNat_basisVec_01]

private theorem basisVec_decompose {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (p : Fin n) (a : F) :
    (fun i : Fin n ↦ if i = p then a else 0) =
      basisVec F ω p (coordZero 2 F ω a) (coordOne 2 F ω a) := by
  ext i
  dsimp only [basisVec]
  split_ifs
  · exact eq_coordZero_add_coordOne_mul (p := 2) (ω := ω) a
  · rfl

private theorem synNat_singleton_mem {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} (H : List (ℕ × ℕ)) (P : ℕ → Bool)
    (p : Fin n) (a : F)
    (h0 : P 0 = true)
    (h10 : P (synColPair H p.1).1 = true)
    (h01 : P (synColPair H p.1).2 = true)
    (h11 : P ((synColPair H p.1).1 ^^^ (synColPair H p.1).2) = true) :
    P (synNat (ω := ω) H (fun i : Fin n ↦ if i = p then a else 0)) = true := by
  rw [basisVec_decompose (ω := ω)]
  rcases zmod2_cases (coordZero 2 F ω a) with hc0 | hc0 <;>
    rcases zmod2_cases (coordOne 2 F ω a) with hc1 | hc1 <;> rw [hc0, hc1]
  · have hz : basisVec F ω p 0 0 = 0 := by ext i; simp [basisVec]
    rw [hz, synNat_zero]; exact h0
  · rw [synNat_basisVec_01]; exact h01
  · rw [synNat_basisVec_10]; exact h10
  · rw [synNat_basisVec_11]; exact h11

private theorem checkWtLe1_spec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n M : ℕ} (H : List (ℕ × ℕ)) (P : ℕ → Bool)
    (hchk : checkWtLe1 P (mkPosSyns H M) = true)
    {u : Fin n → F} {S : Finset (Fin n)} (_hS_card : S.card ≤ 1)
    (hsupp : ∀ i : Fin n, u i ≠ 0 → i ∈ S)
    (hbound : ∀ i ∈ S, 1 ≤ i.1 ∧ i.1 < M) :
    P (synNat (ω := ω) H u) = true := by
  dsimp only [checkWtLe1] at hchk
  rw [Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨h0, hall⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · have hu0 : u = 0 := by
      ext i; by_contra hne; exact Finset.notMem_empty i (hsupp i hne)
    rw [hu0, synNat_zero]; exact h0
  · have hSp : S = {p} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq ↦ ?_⟩
      by_contra hne
      have h2 := Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hp⟩)
      rw [Finset.card_pair hne] at h2
      omega
    have hu_eq : u = fun i : Fin n ↦ if i = p then u p else 0 := by
      ext i
      by_cases hi : i = p
      · subst hi; simp
      · simp only [hi, ↓reduceIte]
        by_contra hne
        have him := hsupp i hne
        rw [hSp, Finset.mem_singleton] at him
        exact hi him
    obtain ⟨hp1, hpM⟩ := hbound p hp
    have hmem_pos : (let q := synColPair H p.1; (q.1, q.2, q.1 ^^^ q.2)) ∈ mkPosSyns H M := by
      rw [mkPosSyns, List.mem_map]
      refine ⟨p.1 - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hp1]
    have hps := hall _ hmem_pos
    simp only [Bool.and_eq_true] at hps
    rw [hu_eq]
    exact synNat_singleton_mem H P p (u p) h0 hps.1.1 hps.1.2 hps.2

private theorem checkPairs_spec {P : ℕ → Bool} {a b c : ℕ}
    {L : List (ℕ × ℕ × ℕ)} (hchk : checkPairs P a b c L = true) :
    ∀ t ∈ L,
      P (a ^^^ t.1) = true ∧ P (a ^^^ t.2.1) = true ∧ P (a ^^^ t.2.2) = true ∧
      P (b ^^^ t.1) = true ∧ P (b ^^^ t.2.1) = true ∧ P (b ^^^ t.2.2) = true ∧
      P (c ^^^ t.1) = true ∧ P (c ^^^ t.2.1) = true ∧ P (c ^^^ t.2.2) = true := by
  induction L with
  | nil => intro _ ht; exact False.elim (List.not_mem_nil ht)
  | cons hd tl ih =>
    rcases hd with ⟨a2, b2, c2⟩
    dsimp only [checkPairs] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
       hrest⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | htl
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · exact ih hrest t htl

private theorem checkWtLe2_list_spec {P : ℕ → Bool} {L : List (ℕ × ℕ × ℕ)}
    (hchk : checkWtLe2 P L = true) :
    P 0 = true ∧
      (∀ t ∈ L, P t.1 = true ∧ P t.2.1 = true ∧ P t.2.2 = true) ∧
      (∀ i j : Fin L.length, i.1 < j.1 →
        let ti := L[i.1]; let tj := L[j.1]
        P (ti.1 ^^^ tj.1) = true ∧ P (ti.1 ^^^ tj.2.1) = true ∧ P (ti.1 ^^^ tj.2.2) = true ∧
        P (ti.2.1 ^^^ tj.1) = true ∧ P (ti.2.1 ^^^ tj.2.1) = true ∧
          P (ti.2.1 ^^^ tj.2.2) = true ∧
        P (ti.2.2 ^^^ tj.1) = true ∧ P (ti.2.2 ^^^ tj.2.1) = true ∧
          P (ti.2.2 ^^^ tj.2.2) = true) := by
  induction L with
  | nil =>
    dsimp only [checkWtLe2] at hchk
    exact ⟨hchk, fun _ h ↦ False.elim (List.not_mem_nil h), fun i ↦ Fin.elim0 i⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    dsimp only [checkWtLe2] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hpairs⟩, hrest⟩
    have ih' := ih hrest
    refine ⟨ih'.1, fun t ht ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases List.mem_cons.mp ht with rfl | htl
      · exact ⟨ha, hb, hc⟩
      · exact ih'.2.1 t htl
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          exact checkPairs_spec hpairs tl[j'.1] (List.getElem_mem j'.2)
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          exact ih'.2.2 i' j' (Nat.succ_lt_succ_iff.mp hij)

private theorem checkWtLe2_spec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n M : ℕ} (H : List (ℕ × ℕ)) (P : ℕ → Bool)
    (hchk : checkWtLe2 P (mkPosSyns H M) = true)
    {u : Fin n → F} {S : Finset (Fin n)} (hS_card : S.card ≤ 2)
    (hsupp : ∀ i : Fin n, u i ≠ 0 → i ∈ S)
    (hbound : ∀ i ∈ S, 1 ≤ i.1 ∧ i.1 < M) :
    P (synNat (ω := ω) H u) = true := by
  have hspec := checkWtLe2_list_spec hchk
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · have hu0 : u = 0 := by
      ext i; by_contra hne; exact Finset.notMem_empty i (hsupp i hne)
    rw [hu0, synNat_zero]; exact hspec.1
  · let S' := S.erase p
    have hS'_card : S'.card ≤ 1 := by rw [Finset.card_erase_of_mem hp]; omega
    rcases S'.eq_empty_or_nonempty with hS'e | ⟨q, hq⟩
    · have hSp : S = {p} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun r hr ↦ ?_⟩
        by_contra hne
        have hr' : r ∈ S' := Finset.mem_erase.mpr ⟨hne, hr⟩
        rw [hS'e] at hr'; exact Finset.notMem_empty r hr'
      have hu_eq : u = fun i : Fin n ↦ if i = p then u p else 0 := by
        ext i
        by_cases hi : i = p
        · subst hi; simp
        · simp only [hi, ↓reduceIte]
          by_contra hne
          have him := hsupp i hne
          rw [hSp, Finset.mem_singleton] at him
          exact hi him
      obtain ⟨hp1, hpM⟩ := hbound p hp
      have hmem_pos :
          (let r := synColPair H p.1; (r.1, r.2, r.1 ^^^ r.2)) ∈ mkPosSyns H M := by
        rw [mkPosSyns, List.mem_map]
        refine ⟨p.1 - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hp1]
      have hps := hspec.2.1 _ hmem_pos
      rw [hu_eq]
      exact synNat_singleton_mem H P p (u p) hspec.1 hps.1 hps.2.1 hps.2.2
    · have hpq_ne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
      have hSpq : S = {p, q} := by
        ext r; constructor
        · intro hr
          by_cases hrp : r = p
          · simp [hrp]
          · have hr' : r ∈ S' := Finset.mem_erase.mpr ⟨hrp, hr⟩
            by_cases hrq : r = q
            · simp [hrq]
            · exfalso
              have h2 := Finset.card_le_card
                (Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr'⟩)
              rw [Finset.card_pair (Ne.symm hrq)] at h2
              omega
        · intro hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact hp
          · rw [Finset.mem_singleton.mp hr']; exact hqS
      let p₁ := if p.1 < q.1 then p else q
      let p₂ := if p.1 < q.1 then q else p
      have hp₁₂ : p₁.1 < p₂.1 := by
        have hval_ne : p.1 ≠ q.1 := fun h ↦ hpq_ne (Fin.ext h)
        dsimp only [p₁, p₂]; split_ifs <;> omega
      have hp₁₂_ne : p₁ ≠ p₂ := Fin.ne_of_val_ne (ne_of_lt hp₁₂)
      have hp₁S : p₁ ∈ S := by dsimp only [p₁]; split_ifs <;> assumption
      have hp₂S : p₂ ∈ S := by dsimp only [p₂]; split_ifs <;> assumption
      have hu_eq : u = (fun i : Fin n ↦ if i = p₁ then u p₁ else 0) +
          (fun i : Fin n ↦ if i = p₂ then u p₂ else 0) := by
        ext i; dsimp only [Pi.add_apply]
        by_cases h1 : i = p₁
        · subst h1; simp [hp₁₂_ne]
        · by_cases h2 : i = p₂
          · subst h2; simp [h1]
          · simp only [h1, ↓reduceIte, h2, add_zero]
            by_contra hne
            have him := hsupp i hne
            rw [hSpq] at him
            rcases Finset.mem_insert.mp him with rfl | him'
            · dsimp only [p₁, p₂] at h1 h2
              split_ifs at h1 h2
              · exact h1 rfl
              · exact h2 rfl
            · rw [Finset.mem_singleton.mp him'] at h1 h2
              dsimp only [p₁, p₂] at h1 h2
              split_ifs at h1 h2
              · exact h2 rfl
              · exact h1 rfl
      rw [hu_eq, synNat_add]
      obtain ⟨h1a, h1M⟩ := hbound p₁ hp₁S
      obtain ⟨h2a, h2M⟩ := hbound p₂ hp₂S
      let L := mkPosSyns H M
      have hlenL : L.length = M - 1 := by simp [L, mkPosSyns]
      let i₁ : Fin L.length := ⟨p₁.1 - 1, by rw [hlenL]; omega⟩
      let i₂ : Fin L.length := ⟨p₂.1 - 1, by rw [hlenL]; omega⟩
      have hi₁₂ : i₁.1 < i₂.1 := by dsimp only [i₁, i₂]; omega
      have hL1 : L[i₁.1] = (let r := synColPair H p₁.1; (r.1, r.2, r.1 ^^^ r.2)) := by
        simp [L, mkPosSyns, i₁, Nat.sub_add_cancel h1a]
      have hL2 : L[i₂.1] = (let r := synColPair H p₂.1; (r.1, r.2, r.1 ^^^ r.2)) := by
        simp [L, mkPosSyns, i₂, Nat.sub_add_cancel h2a]
      have hpair := hspec.2.2 i₁ i₂ hi₁₂
      dsimp only at hpair
      rw [hL1, hL2] at hpair
      dsimp only at hpair
      rcases hpair with ⟨hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22⟩
      have h1s := hspec.2.1 L[i₁.1] (List.getElem_mem i₁.2)
      have h2s := hspec.2.1 L[i₂.1] (List.getElem_mem i₂.2)
      rw [hL1] at h1s; rw [hL2] at h2s
      dsimp only at h1s h2s
      have hs1_eq : synNat (ω := ω) H (fun i : Fin n ↦ if i = p₁ then u p₁ else 0) =
          synNat (ω := ω) H
            (basisVec F ω p₁ (coordZero 2 F ω (u p₁)) (coordOne 2 F ω (u p₁))) := by
        rw [basisVec_decompose (ω := ω)]
      have hs2_eq : synNat (ω := ω) H (fun i : Fin n ↦ if i = p₂ then u p₂ else 0) =
          synNat (ω := ω) H
            (basisVec F ω p₂ (coordZero 2 F ω (u p₂)) (coordOne 2 F ω (u p₂))) := by
        rw [basisVec_decompose (ω := ω)]
      rw [hs1_eq, hs2_eq]
      have hz0 : ∀ q0 : Fin n, basisVec F ω q0 0 0 = 0 := fun q0 ↦ by ext i; simp [basisVec]
      rcases zmod2_cases (coordZero 2 F ω (u p₁)) with hc10 | hc10 <;>
        rcases zmod2_cases (coordOne 2 F ω (u p₁)) with hc11 | hc11 <;>
        rcases zmod2_cases (coordZero 2 F ω (u p₂)) with hc20 | hc20 <;>
        rcases zmod2_cases (coordOne 2 F ω (u p₂)) with hc21 | hc21 <;>
        rw [hc10, hc11, hc20, hc21]
      · simp [hz0, synNat_zero, hspec.1]
      · simp [hz0, synNat_zero, synNat_basisVec_01, Nat.zero_xor, h2s.2.1]
      · simp [hz0, synNat_zero, synNat_basisVec_10, Nat.zero_xor, h2s.1]
      · simp [hz0, synNat_zero, synNat_basisVec_11, Nat.zero_xor, h2s.2.2]
      · simp [hz0, synNat_zero, synNat_basisVec_01, Nat.xor_zero, h1s.2.1]
      · simp [synNat_basisVec_01, hp11]
      · simp [synNat_basisVec_01, synNat_basisVec_10, hp10]
      · simp [synNat_basisVec_01, synNat_basisVec_11, hp12]
      · simp [hz0, synNat_zero, synNat_basisVec_10, Nat.xor_zero, h1s.1]
      · simp [synNat_basisVec_10, synNat_basisVec_01, hp01]
      · simp [synNat_basisVec_10, hp00]
      · simp [synNat_basisVec_10, synNat_basisVec_11, hp02]
      · simp [hz0, synNat_zero, synNat_basisVec_11, Nat.xor_zero, h1s.2.2]
      · simp [synNat_basisVec_11, synNat_basisVec_01, hp21]
      · simp [synNat_basisVec_11, synNat_basisVec_10, hp20]
      · simp [synNat_basisVec_11, hp22]

private theorem split_support_le {n w₁ w₂ : ℕ} {S : Finset (Fin n)}
    (hcard : S.card ≤ w₁ + w₂) :
    ∃ S₁ S₂ : Finset (Fin n),
      S₁ ⊆ S ∧ S₂ ⊆ S ∧ S₁.card ≤ w₁ ∧ S₂.card ≤ w₂ ∧
        S = S₁ ∪ S₂ ∧ Disjoint S₁ S₂ := by
  by_cases h1 : S.card ≤ w₁
  · exact ⟨S, ∅, le_rfl, Finset.empty_subset _, h1, Nat.zero_le _, by simp, by simp⟩
  · have hle : w₁ ≤ S.card := le_of_not_ge h1
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hle
    refine ⟨S₁, S \ S₁, hS₁_sub, Finset.sdiff_subset, le_of_eq hS₁_card, ?_, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hS₁_sub, hS₁_card]; omega
    · exact (Finset.union_sdiff_of_subset hS₁_sub).symm
    · exact Finset.disjoint_left.mpr fun _ h h' ↦ (Finset.mem_sdiff.mp h').2 h

private theorem extendedMinDist_ge_of_mitm_cert {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n D d w₁ w₂ : ℕ} [NeZero n]
    (_hD : 1 < D) (hd : 1 ≤ d) (hgap : (D - 1) * d < n) (hw : D - 2 ≤ w₁ + w₂)
    (hw₁ : w₁ = 1 ∨ w₁ = 2) (hw₂ : w₂ = 2)
    {V : Submodule (ZMod 2) (Fin n → F)}
    (hcyc : ∀ x ∈ V, TauCeti.cyclicShift F n x ∈ V)
    (H : List (ℕ × ℕ))
    (horth : ∀ h ∈ H, ∀ y ∈ V, symplecticForm 2 F ω n (vecOfPair ω n h) y = 0)
    (P : ℕ → Bool)
    (hleft : if w₁ = 1 then checkWtLe1 P (mkPosSyns H (n - d)) = true
             else checkWtLe2 P (mkPosSyns H (n - d)) = true)
    (hright :
      let p0 := synColPair H 0
      checkWtLe2 (fun s ↦ !(P (s ^^^ p0.1)) && !(P (s ^^^ p0.2)) &&
        !(P (s ^^^ (p0.1 ^^^ p0.2)))) (mkPosSyns H (n - d)) = true) :
    (D : WithTop ℕ) ≤ extendedMinDist (V : Set (Fin n → F)) := by
  classical
  rw [le_extendedMinDist_iff]
  intro x hxV hx0
  by_contra hlt
  have hlt_nat : hammingNorm x ≤ D - 1 := by
    by_contra hge
    have hD : D ≤ hammingNorm x := by omega
    exact hlt (WithTop.coe_le_coe.mpr hD)
  obtain ⟨s, hs0, hs_gap⟩ := cyclic_gap_exists (by omega : 1 ≤ D - 1) hd hgap hx0 hlt_nat
  let kshift := (n - s.1) % n
  let y : Fin n → F := (TauCeti.cyclicShift F n)^[kshift] x
  have hy_mem : y ∈ V := by
    have hit : ∀ m : ℕ, (TauCeti.cyclicShift F n)^[m] x ∈ V := fun m ↦ by
      induction m with
      | zero => simpa using hxV
      | succ m ihm => rw [Function.iterate_succ_apply']; exact hcyc _ ihm
    exact hit kshift
  have hy_eq : ∀ i : Fin n, y i = x (i + s) := fun i ↦ by
    dsimp only [y]
    rw [cyclicShift_perm_iter_eq_sub]
    congr 1
    apply Fin.ext
    have hks : kshift % n = (n - s.1) % n := Nat.mod_mod_of_dvd _ (dvd_refl n)
    rw [Fin.val_sub, Fin.val_add]
    simp only [hks]
    by_cases hs0' : s.1 = 0
    · simp [hs0']
    · have hlt_s : s.1 < n := s.2
      have hmod_ns : (n - s.1) % n = n - s.1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod_ns]
      change (n - (n - s.1) + i.1) % n = (i.1 + s.1) % n
      rw [Nat.sub_sub_self (le_of_lt hlt_s), Nat.add_comm]
  have hy0 : y 0 ≠ 0 := by rw [hy_eq 0, zero_add]; exact hs0
  have hy_tail : ∀ i : Fin n, n - d ≤ i.1 → y i = 0 := fun i hi ↦ by
    rw [hy_eq i]
    have hd_lt : d < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left d (by omega : 0 < D - 1)) hgap
    have hi0 : 1 ≤ i.1 := by omega
    have hji1 : 1 ≤ n - i.1 := by omega
    have hjid : n - i.1 ≤ d := by omega
    have hcast : s - toFin n (n - i.1) = i + s := by
      apply Fin.ext
      rw [Fin.val_sub, Fin.val_add]
      have hmod : (toFin n (n - i.1)).1 = n - i.1 := by
        dsimp only [toFin]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hle : i.1 < n := i.2
      have h1 : (n - (n - i.1) + s.1) % n = (i.1 + s.1) % n := by
        rw [Nat.sub_sub_self (le_of_lt hle)]
      exact h1
    rw [← hcast]
    exact hs_gap (n - i.1) hji1 hjid
  have hy_wt : hammingNorm y ≤ D - 1 := by
    have hsh_wt : ∀ m : ℕ, hammingNorm ((TauCeti.cyclicShift F n)^[m] x) = hammingNorm x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', hammingNorm_cyclicShift, ihm]
    exact (hsh_wt kshift).trans_le hlt_nat
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ y i ≠ 0)
  let S' := S.erase 0
  have h0S : (0 : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩
  have hS'_card : S'.card ≤ D - 2 := by
    have hc : S.card = hammingNorm y := rfl
    rw [Finset.card_erase_of_mem h0S, hc]
    omega
  obtain ⟨S₁, S₂, hS₁_sub, hS₂_sub, hS₁_card, hS₂_card, hSunion, hSdisj⟩ :=
    split_support_le (hS'_card.trans hw)
  let u : Fin n → F := fun i ↦ if i ∈ S₁ then y i else 0
  let v : Fin n → F := fun i ↦ if i ∈ S₂ then y i else 0
  let y0vec : Fin n → F := fun i ↦ if i = 0 then y 0 else 0
  have hy_split : y = y0vec + u + v := by
    ext i
    dsimp only [y0vec, u, v, Pi.add_apply]
    by_cases hi0 : i = 0
    · subst hi0
      have h0n : (0 : Fin n) ∉ S' := Finset.notMem_erase _ _
      have h01 : (0 : Fin n) ∉ S₁ := fun h ↦ h0n (hS₁_sub h)
      have h02 : (0 : Fin n) ∉ S₂ := fun h ↦ h0n (hS₂_sub h)
      simp [h01, h02]
    · simp only [hi0, ↓reduceIte, zero_add]
      by_cases hyi : y i = 0
      · simp [hyi]
      · have hiS' : i ∈ S' :=
          Finset.mem_erase.mpr ⟨hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩⟩
        rw [hSunion, Finset.mem_union] at hiS'
        rcases hiS' with h1 | h2
        · have hn2 : i ∉ S₂ := Finset.disjoint_left.mp hSdisj h1
          simp [h1, hn2]
        · have hn1 : i ∉ S₁ := Finset.disjoint_right.mp hSdisj h2
          simp [h2, hn1]
  have hS'_bound : ∀ i ∈ S', 1 ≤ i.1 ∧ i.1 < n - d := fun i hi ↦ by
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hyi : y i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    refine ⟨?_, ?_⟩
    · by_contra hle0
      exact hi0 (Fin.ext (by simp only [Fin.val_zero]; omega))
    · by_contra hge
      exact hyi (hy_tail i (Nat.not_lt.mp hge))
  have hPu : P (synNat (ω := ω) H u) = true := by
    have hu_supp : ∀ i : Fin n, u i ≠ 0 → i ∈ S₁ := fun i hi ↦ by
      dsimp only [u] at hi
      split_ifs at hi with h
      · exact h
      · exact absurd rfl hi
    have h1b : ∀ i ∈ S₁, 1 ≤ i.1 ∧ i.1 < n - d := fun i hi ↦ hS'_bound i (hS₁_sub hi)
    rcases hw₁ with rfl | rfl
    · simp only [↓reduceIte] at hleft
      exact checkWtLe1_spec H P hleft hS₁_card hu_supp h1b
    · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hleft
      exact checkWtLe2_spec H P hleft hS₁_card hu_supp h1b
  have hPv : ∀ c : Fin 3,
      let p0 := synColPair H 0
      let sc := match c.1 with | 0 => p0.1 | 1 => p0.2 | _ => p0.1 ^^^ p0.2
      P (synNat (ω := ω) H v ^^^ sc) = false := by
    let p0 := synColPair H 0
    let Q : ℕ → Bool := fun s ↦
      !(P (s ^^^ p0.1)) && !(P (s ^^^ p0.2)) && !(P (s ^^^ (p0.1 ^^^ p0.2)))
    have hQv : Q (synNat (ω := ω) H v) = true := by
      have hv_supp : ∀ i : Fin n, v i ≠ 0 → i ∈ S₂ := fun i hi ↦ by
        dsimp only [v] at hi
        split_ifs at hi with h
        · exact h
        · exact absurd rfl hi
      have h2b : ∀ i ∈ S₂, 1 ≤ i.1 ∧ i.1 < n - d :=
        fun i hi ↦ hS'_bound i (hS₂_sub hi)
      rw [hw₂] at hS₂_card
      exact checkWtLe2_spec H Q hright hS₂_card hv_supp h2b
    dsimp only [Q] at hQv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hQv
    intro c
    fin_cases c
    · exact hQv.1.1
    · exact hQv.1.2
    · exact hQv.2
  have hsyn_y0 : synNat (ω := ω) H y0vec = (synColPair H 0).1 ∨
      synNat (ω := ω) H y0vec = (synColPair H 0).2 ∨
      synNat (ω := ω) H y0vec = (synColPair H 0).1 ^^^ (synColPair H 0).2 := by
    have hy0_eq : y0vec = basisVec F ω 0 (coordZero 2 F ω (y 0)) (coordOne 2 F ω (y 0)) :=
      basisVec_decompose (ω := ω) 0 (y 0)
    rw [hy0_eq]
    rcases zmod2_cases (coordZero 2 F ω (y 0)) with hc0 | hc0 <;>
      rcases zmod2_cases (coordOne 2 F ω (y 0)) with hc1 | hc1 <;> rw [hc0, hc1]
    · exfalso
      apply hy0
      rw [eq_coordZero_add_coordOne_mul (p := 2) (ω := ω) (y 0), hc0, hc1]
      simp
    · right; left; exact synNat_basisVec_01 H 0
    · left; exact synNat_basisVec_10 H 0
    · right; right; exact synNat_basisVec_11 H 0
  have hsyn0 : synNat (ω := ω) H y = 0 :=
    synNat_eq_zero_of_orth H y fun h hh ↦ horth h hh y hy_mem
  have hsyn_eq : synNat (ω := ω) H u =
      synNat (ω := ω) H v ^^^ synNat (ω := ω) H y0vec := by
    have hadd : (0 : ℕ) =
        synNat (ω := ω) H y0vec ^^^ synNat (ω := ω) H u ^^^ synNat (ω := ω) H v := by
      rw [← hsyn0, hy_split, synNat_add, synNat_add]
    apply Nat.eq_of_testBit_eq
    intro k
    have hk := congrArg (fun z ↦ z.testBit k) hadd
    simp only [Nat.zero_testBit, Nat.testBit_xor] at hk ⊢
    cases h1 : (synNat (ω := ω) H y0vec).testBit k <;>
      cases h2 : (synNat (ω := ω) H u).testBit k <;>
      cases h3 : (synNat (ω := ω) H v).testBit k <;>
      simp [h1, h2, h3] at hk ⊢
  rw [hsyn_eq] at hPu
  rcases hsyn_y0 with heq | heq | heq
  · have h := hPv 0
    simp only [Fin.val_zero] at h
    rw [heq] at hPu
    rw [hPu] at h
    exact Bool.noConfusion h
  · have h := hPv 1
    simp only [Fin.val_one] at h
    rw [heq] at hPu
    rw [hPu] at h
    exact Bool.noConfusion h
  · have h := hPv 2
    change P (synNat (ω := ω) H v ^^^
      ((synColPair H 0).1 ^^^ (synColPair H 0).2)) = false at h
    rw [heq] at hPu
    rw [hPu] at h
    exact Bool.noConfusion h

/-- Support exponents of `g(x)` for Table 1–2 Row 2 (`i = 1`, Example 5.3, `n = 35`). -/
@[expose] def row1GExps : List ℕ := [33, 29, 28, 24, 19, 18, 15, 13, 12, 11, 6, 4, 1, 0]
/-- Support exponents of `k(x)` for Table 1–2 Row 2 (`i = 1`, Example 5.3, `n = 35`). -/
@[expose] def row1KExps : List ℕ :=
  [34, 33, 31, 30, 29, 27, 25, 23, 22, 20, 19, 18, 15, 12, 8, 3, 1]

private def row1DualH : List (ℕ × ℕ) :=
  let g := expsToNat row1GExps
  let k := expsToNat row1KExps
  (List.range 20).map fun s ↦
    (polyModXn 35 (polyMulNat (1 <<< s) g), polyModXn 35 (polyMulNat (1 <<< s) k))

private def row1SumMasks : List ℕ :=
  [31, 33, 66, 132, 264, 527, 1025, 2050, 4100, 8200, 16399, 32769, 65538, 131076,
   262152, 524303]

private def row1SumH : List (ℕ × ℕ) :=
  let g := expsToNat row1GExps
  let k := expsToNat row1KExps
  row1SumMasks.map fun m ↦
    (polyModXn 35 (polyMulNat m g), polyModXn 35 (polyMulNat m k))

private def row1SumBitset : ℕ :=
  let pos := mkPosSyns row1SumH 27
  pos.foldl (fun acc (a, b, c) ↦ acc ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)) 1

private theorem row1_dual_mod_cert :
    let xn := expsToNat [0, 35]
    let g := expsToNat row1GExps
    let k := expsToNat row1KExps
    ((List.range 20).zip row1DualH).all (fun (s, (lo, hi)) ↦
      checkModEq xn (polyMulNat (1 <<< s) g) lo &&
      checkModEq xn (polyMulNat (1 <<< s) k) hi &&
      (lo < 1 <<< 35) && (hi < 1 <<< 35)) = true := by decide

private theorem row1_dual_left_cert :
    checkWtLe2 row1DualSep (mkPosSyns row1DualH 29) = true := by decide

private theorem row1_dual_right_cert :
    let p0 := synColPair row1DualH 0
    checkWtLe2 (fun s ↦ !(row1DualSep (s ^^^ p0.1)) && !(row1DualSep (s ^^^ p0.2)) &&
      !(row1DualSep (s ^^^ (p0.1 ^^^ p0.2)))) (mkPosSyns row1DualH 29) = true := by decide

private theorem row1_sum_mod_cert :
    let xn := expsToNat [0, 35]
    let g := expsToNat row1GExps
    let k := expsToNat row1KExps
    (row1SumMasks.zip row1SumH).all (fun (m, (lo, hi)) ↦
      checkModEq xn (polyMulNat m g) lo &&
      checkModEq xn (polyMulNat m k) hi &&
      (lo < 1 <<< 35) && (hi < 1 <<< 35)) = true := by decide

private theorem row1_sum_orth_cert :
    let xn := expsToNat [0, 35]
    let gi := polyInvNat 35 (expsToNat row1GExps)
    let ki := polyInvNat 35 (expsToNat row1KExps)
    row1SumH.all (fun (lo, hi) ↦
      checkZeroMod xn (polyMulNat hi gi ^^^ polyMulNat lo ki)) = true := by decide

private theorem row1_sum_left_cert :
    checkWtLe1 (fun s ↦ row1SumBitset.testBit s) (mkPosSyns row1SumH 27) = true := by decide

private theorem row1_sum_right_cert :
    let p0 := synColPair row1SumH 0
    checkWtLe2 (fun s ↦ !(row1SumBitset.testBit (s ^^^ p0.1)) &&
      !(row1SumBitset.testBit (s ^^^ p0.2)) &&
      !(row1SumBitset.testBit (s ^^^ (p0.1 ^^^ p0.2)))) (mkPosSyns row1SumH 27) = true := by
  decide

private theorem mem_polyTripleCode_of_mod_cert {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} {n : ℕ} [NeZero n] (m lo hi : ℕ)
    (gExps kExps : List ℕ)
    (hmod1 : checkModEq (expsToNat [0, n]) (polyMulNat m (expsToNat gExps)) lo = true)
    (hmod2 : checkModEq (expsToNat [0, n]) (polyMulNat m (expsToNat kExps)) hi = true)
    (hlt1 : lo < 2 ^ n) (hlt2 : hi < 2 ^ n) :
    vecOfPair ω n (lo, hi) ∈
      ((submoduleToZModSubmodule (polyTripleCode F ω n
        { g := polyOfExponents gExps, k := polyOfExponents kExps,
          h := polyOfExponents [] })).map
        ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap) := by
  let C_poly := polyTripleCode F ω n
    { g := polyOfExponents gExps, k := polyOfExponents kExps, h := polyOfExponents [] }
  let gen : PolyQuot F n :=
    mkPolyQuot n ((polyOfExponents gExps).map (algebraMap (ZMod 2) F) +
      Polynomial.C ω * (polyOfExponents kExps).map (algebraMap (ZMod 2) F))
  have hgen_mem : gen ∈ C_poly := by
    rw [show C_poly = fpSpan (p := 2) gen ⊔ fpSpan (p := 2) (0 : PolyQuot F n) by
      simp [C_poly, polyTripleCode_def, polyOfExponents_nil, gen]]
    exact Submodule.mem_sup_left (Submodule.subset_span rfl)
  refine Submodule.mem_map.mpr ⟨(ofNatPoly m : (ZMod 2)[X]) • gen,
    C_poly.smul_mem _ hgen_mem, ?_⟩
  apply (TauCeti.cyclicQuotLinearEquiv F n).injective
  simp only [LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
    LinearEquiv.apply_symm_apply]
  rw [cyclicQuot_vecOfPair ω hlt1 hlt2]
  have h1 : mkPolyQuot n (ofNatPoly lo) =
      mkPolyQuot n (ofNatPoly (polyMulNat m (expsToNat gExps))) :=
    (mkPolyQuot_ofNatPoly_eq_of_checkModEq hmod1).symm
  have h2 : mkPolyQuot n (ofNatPoly hi) =
      mkPolyQuot n (ofNatPoly (polyMulNat m (expsToNat kExps))) :=
    (mkPolyQuot_ofNatPoly_eq_of_checkModEq hmod2).symm
  rw [h1, h2]
  dsimp only [gen]
  rw [zmodPoly_smul_def, map_add, map_mul, mul_add, ← mul_assoc]
  simp only [liftPolyQuot2_mk, ofNatPoly_polyMulNat, ofNatPoly_expsToNat, map_mul]
  ring

private theorem neg_eq_self_zmod2_polyQuot (n : ℕ) (a : PolyQuot (ZMod 2) n) : -a = a := by
  have h2 : (2 : PolyQuot (ZMod 2) n) = 0 := by
    rw [← map_ofNat (mkPolyQuot n) 2,
      ← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2,
      show (2 : ZMod 2) = 0 from rfl, map_zero, map_zero]
  calc
    -a = -a + 2 * a := by rw [h2, zero_mul, add_zero]
    _ = a := by ring

private theorem mem_sympDual_of_orth_cert {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} [NeZero n] (lo hi : ℕ)
    (gExps kExps : List ℕ)
    (horth : checkZeroMod (expsToNat [0, n])
      (polyMulNat hi (polyInvNat n (expsToNat gExps)) ^^^
        polyMulNat lo (polyInvNat n (expsToNat kExps))) = true)
    (hlt1 : lo < 2 ^ n) (hlt2 : hi < 2 ^ n) :
    vecOfPair ω n (lo, hi) ∈ symplecticDual 2 F ω n
      ((submoduleToZModSubmodule (polyTripleCode F ω n
        { g := polyOfExponents gExps, k := polyOfExponents kExps,
          h := polyOfExponents [] })).map
        ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod 2)).toLinearMap) := by
  let C_poly := polyTripleCode F ω n
    { g := polyOfExponents gExps, k := polyOfExponents kExps, h := polyOfExponents [] }
  have hz := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) horth
  rw [ofNatPoly_xor, ofNatPoly_polyMulNat, ofNatPoly_polyMulNat, map_add, map_mul, map_mul,
    mkPolyQuot_ofNatPoly_polyInvNat, mkPolyQuot_ofNatPoly_polyInvNat] at hz
  have heq0 : mkPolyQuot n (ofNatPoly hi) *
        polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) -
      mkPolyQuot n (ofNatPoly lo) *
        polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps))) = 0 := by
    rw [sub_eq_add_neg, neg_eq_self_zmod2_polyQuot]
    exact hz
  have hfp := polySympForm_fpSpan_of_eq (F := F) (ω := ω) (n := n)
    lo hi (expsToNat gExps) (expsToNat kExps) heq0
  let v_poly := liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly lo)) +
    mkPolyQuot n (Polynomial.C ω) * liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly hi))
  have hv_eq : TauCeti.cyclicQuotLinearEquiv F n (vecOfPair ω n (lo, hi)) = v_poly :=
    cyclicQuot_vecOfPair ω hlt1 hlt2
  rw [mem_symplecticDual_iff_left]
  intro w hwC
  rcases Submodule.mem_map.mp hwC with ⟨w_poly, hw_poly, rfl⟩
  have hw_gen : w_poly ∈ fpSpan (p := 2)
      (liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) +
        mkPolyQuot n (Polynomial.C ω) *
          liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat kExps)))) := by
    change w_poly ∈ C_poly at hw_poly
    dsimp only [C_poly] at hw_poly
    rw [polyTripleCode_def, polyOfExponents_nil, Polynomial.map_zero, mul_zero,
      map_zero] at hw_poly
    have hbot : fpSpan (p := 2) (0 : PolyQuot F n) = ⊥ := by ext z; simp [fpSpan_def]
    rw [hbot, sup_bot_eq] at hw_poly
    simpa only [liftPolyQuot2_mk, ofNatPoly_expsToNat, ← map_mul, ← map_add] using hw_poly
  have h0 := hfp v_poly (Submodule.subset_span rfl) w_poly hw_gen
  rw [← hv_eq, polySympForm_apply, LinearEquiv.symm_apply_apply] at h0
  exact h0

/-- Unconditional minimum-distance lower bound `6 ≤ d(C^{⊥_s})` for Example 5.3 (`n = 35`). -/
theorem extendedMinDist_row1_dual_ge_6 {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] :
    (6 : WithTop ℕ) ≤ extendedMinDist
      (symplecticDual 2 F ω 35 ((submoduleToZModSubmodule
          (polyTripleCode F ω 35
            { g := polyOfExponents row1GExps, k := polyOfExponents row1KExps,
              h := polyOfExponents [] })).map
          ((TauCeti.cyclicQuotLinearEquiv F 35).symm.restrictScalars (ZMod 2)).toLinearMap) :
        Set (Fin 35 → F)) := by
  let C_poly := polyTripleCode F ω 35
    { g := polyOfExponents row1GExps, k := polyOfExponents row1KExps, h := polyOfExponents [] }
  let C : Submodule (ZMod 2) (Fin 35 → F) := (submoduleToZModSubmodule C_poly).map
    ((TauCeti.cyclicQuotLinearEquiv F 35).symm.restrictScalars (ZMod 2)).toLinearMap
  have hdual_cyc : ∀ x ∈ symplecticDual 2 F ω 35 C,
      TauCeti.cyclicShift F 35 x ∈ symplecticDual 2 F ω 35 C :=
    symplecticDual_cyclic (cyclicShift_map_cyclicQuot C_poly)
  have horth : ∀ h ∈ row1DualH, ∀ y ∈ symplecticDual 2 F ω 35 C,
      symplecticForm 2 F ω 35 (vecOfPair ω 35 h) y = 0 := by
    intro h hh y hy
    have hmod_all := row1_dual_mod_cert
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmod_all
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hh
    have hidx20 : idx < 20 := by simpa [row1DualH] using hidx_lt
    have hzip_mem : ((List.range 20)[idx]'(by simp [hidx20]),
        row1DualH[idx]) ∈ (List.range 20).zip row1DualH := by
      rw [List.mem_iff_getElem]
      refine ⟨idx, by simp [row1DualH, hidx20], ?_⟩
      simp
      rfl
    have hcert := hmod_all _ hzip_mem
    rcases hcert with ⟨⟨⟨hm1, hm2⟩, hlt1⟩, hlt2⟩
    rw [Nat.shiftLeft_eq, one_mul] at hlt1 hlt2
    have hm_mem : vecOfPair ω 35 row1DualH[idx] ∈ C :=
      mem_polyTripleCode_of_mod_cert _ _ _ row1GExps row1KExps hm1 hm2 hlt1 hlt2
    have hm_h : vecOfPair ω 35 h ∈ C := by
      convert hm_mem using 2
      exact hidx_eq.symm
    rw [mem_symplecticDual] at hy
    exact hy (vecOfPair ω 35 h) hm_h
  exact extendedMinDist_ge_of_mitm_cert (n := 35) (D := 6) (d := 6) (w₁ := 2) (w₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) rfl
    hdual_cyc row1DualH horth row1DualSep row1_dual_left_cert row1_dual_right_cert

/-- Unconditional minimum-distance lower bound `5 ≤ d(C^{⊥_s} ⊔ C)` for Example 5.3
(`n = 35`). -/
theorem extendedMinDist_row1_sum_ge_5 {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] :
    (5 : WithTop ℕ) ≤ extendedMinDist
      (((symplecticDual 2 F ω 35 ((submoduleToZModSubmodule
          (polyTripleCode F ω 35
            { g := polyOfExponents row1GExps, k := polyOfExponents row1KExps,
              h := polyOfExponents [] })).map
          ((TauCeti.cyclicQuotLinearEquiv F 35).symm.restrictScalars (ZMod 2)).toLinearMap) ⊔
        ((submoduleToZModSubmodule
          (polyTripleCode F ω 35
            { g := polyOfExponents row1GExps, k := polyOfExponents row1KExps,
              h := polyOfExponents [] })).map
          ((TauCeti.cyclicQuotLinearEquiv F 35).symm.restrictScalars (ZMod 2)).toLinearMap) :
          Submodule (ZMod 2) (Fin 35 → F)) : Set (Fin 35 → F))) := by
  let C_poly := polyTripleCode F ω 35
    { g := polyOfExponents row1GExps, k := polyOfExponents row1KExps, h := polyOfExponents [] }
  let C : Submodule (ZMod 2) (Fin 35 → F) := (submoduleToZModSubmodule C_poly).map
    ((TauCeti.cyclicQuotLinearEquiv F 35).symm.restrictScalars (ZMod 2)).toLinearMap
  have hC_cyc : ∀ w ∈ C, TauCeti.cyclicShift F 35 w ∈ C := cyclicShift_map_cyclicQuot C_poly
  have hdual_cyc : ∀ x ∈ symplecticDual 2 F ω 35 C,
      TauCeti.cyclicShift F 35 x ∈ symplecticDual 2 F ω 35 C :=
    symplecticDual_cyclic hC_cyc
  have hsum_cyc : ∀ x ∈ symplecticDual 2 F ω 35 C ⊔ C,
      TauCeti.cyclicShift F 35 x ∈ symplecticDual 2 F ω 35 C ⊔ C := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨d, hd, c, hc, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hdual_cyc d hd) (hC_cyc c hc)
  have horth : ∀ h ∈ row1SumH, ∀ y ∈ symplecticDual 2 F ω 35 C ⊔ C,
      symplecticForm 2 F ω 35 (vecOfPair ω 35 h) y = 0 := by
    intro h hh y hy
    have hmod_all := row1_sum_mod_cert
    have horth_all := row1_sum_orth_cert
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmod_all horth_all
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hh
    have hidx16 : idx < 16 := by simpa [row1SumH, row1SumMasks] using hidx_lt
    have hzip_mem : (row1SumMasks[idx]'(by simpa [row1SumMasks] using hidx16),
        row1SumH[idx]) ∈ row1SumMasks.zip row1SumH := by
      rw [List.mem_iff_getElem]
      refine ⟨idx, by simp [row1SumH, row1SumMasks, hidx16], ?_⟩
      simp
      rfl
    have hcert := hmod_all _ hzip_mem
    rcases hcert with ⟨⟨⟨hm1, hm2⟩, hlt1⟩, hlt2⟩
    rw [Nat.shiftLeft_eq, one_mul] at hlt1 hlt2
    have hm_C : vecOfPair ω 35 h ∈ C := by
      have hm_idx := mem_polyTripleCode_of_mod_cert (F := F) (ω := ω) (n := 35)
        _ _ _ row1GExps row1KExps hm1 hm2 hlt1 hlt2
      convert hm_idx using 2
      exact hidx_eq.symm
    have hm_dual : vecOfPair ω 35 h ∈ symplecticDual 2 F ω 35 C := by
      have horth_idx := horth_all row1SumH[idx] (List.getElem_mem hidx_lt)
      have hd_idx := mem_sympDual_of_orth_cert (F := F) (ω := ω) (n := 35)
        _ _ row1GExps row1KExps horth_idx hlt1 hlt2
      convert hd_idx using 2
      exact hidx_eq.symm
    rcases Submodule.mem_sup.mp hy with ⟨d, hd, c, hc, rfl⟩
    rw [map_add]
    have hd0 : symplecticForm 2 F ω 35 (vecOfPair ω 35 h) d = 0 := by
      rw [mem_symplecticDual] at hd
      exact hd (vecOfPair ω 35 h) hm_C
    have hc0 : symplecticForm 2 F ω 35 (vecOfPair ω 35 h) c = 0 := by
      rw [mem_symplecticDual_iff_left] at hm_dual
      exact hm_dual c hc
    rw [hd0, hc0, add_zero]
  exact extendedMinDist_ge_of_mitm_cert (n := 35) (D := 5) (d := 8) (w₁ := 1) (w₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) rfl
    hsum_cyc row1SumH horth (fun s ↦ row1SumBitset.testBit s)
    row1_sum_left_cert row1_sum_right_cert

end Example53MinDistCert

end Papers.arxiv_2301_00753
