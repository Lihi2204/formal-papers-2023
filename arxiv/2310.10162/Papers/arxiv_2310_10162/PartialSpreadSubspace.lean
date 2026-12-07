module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.DirectionalDerivative
public import Papers.arxiv_2310_10162.PartialSpreadPrep

import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Bitvector, Spectral, and Subspace Bridges for $\mathcal{PS}^{\#}$

Provides bitvector/Nat conversion bridges (including `and_one_lt_two` and `and_seven_lt_eight`),
`split35` decompositions, FWHT verification for `ex45ANF`, `NatTree` membership extraction for
`sub3Tree`, and $\mathbb{F}_2$-subspace dimension/hyperplane/basis bridges used in proving
`ex45ANF ∉ psCompletedClass 4`.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

/-! ### 1. Bitvector, `split35`, and FWHT Spectral Bridges -/

section BitBridges

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := a.val_lt
  by_cases h0 : a.val = 0
  · left; rw [← ZMod.natCast_zmod_val a, h0]; rfl
  · have h1 : a.val = 1 := by omega
    right; rw [← ZMod.natCast_zmod_val a, h1]; rfl

lemma zmod2_val_lt (a : ZMod 2) : a.val < 2 := a.val_lt

lemma zmod2_vec_add_self {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (v i)

/-- Encodes a binary vector `Fin k → ZMod 2` as its little-endian natural number. -/
@[expose]
def vecToNat {k : ℕ} (v : Fin k → ZMod 2) : ℕ :=
  ∑ i : Fin k, (v i).val * 2 ^ i.1

/-- Decodes a natural number `n` into a binary vector `Fin k → ZMod 2`. -/
@[expose]
def natToVec (k : ℕ) (n : ℕ) : Fin k → ZMod 2 :=
  fun i ↦ (((n >>> i.1) &&& 1 : ℕ) : ZMod 2)

lemma natToVec_eight (n : ℕ) : natToVec 8 n = natToVec8 n := rfl

lemma vecToNat_lt {k : ℕ} (v : Fin k → ZMod 2) : vecToNat v < 2 ^ k := by
  induction k with
  | zero => simp [vecToNat]
  | succ k ih =>
    have h0 : (v 0).val ≤ 1 := Nat.lt_succ_iff.mp (zmod2_val_lt (v 0))
    have h1 : vecToNat (Fin.tail v) < 2 ^ k := ih (Fin.tail v)
    calc vecToNat v
        = (v 0).val * 2 ^ 0 + ∑ i : Fin k, (Fin.tail v i).val * 2 ^ (i.1 + 1) := by
          unfold vecToNat; rw [Fin.sum_univ_succ]; rfl
      _ = (v 0).val + 2 * vecToNat (Fin.tail v) := by
          rw [pow_zero, mul_one]; congr 1
          dsimp only [vecToNat]; simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ]; ring
      _ < 2 ^ (k + 1) := by rw [pow_succ']; omega

private lemma testBit_add_two_mul {b m : ℕ} (_ : b < 2) (i : ℕ) :
    (b + 2 * m).testBit (i + 1) = m.testBit i := by
  rw [Nat.testBit_succ]
  have : (b + 2 * m) / 2 = m := by omega
  rw [this]

private lemma testBit_zero_add_two_mul {b m : ℕ} (_ : b < 2) :
    (b + 2 * m).testBit 0 = decide (b = 1) := by
  rw [Nat.testBit_zero]
  have : (b + 2 * m) % 2 = b := by omega
  rw [this]

lemma testBit_vecToNat {k : ℕ} (v : Fin k → ZMod 2) (i : ℕ) :
    (vecToNat v).testBit i = if h : i < k then decide (v ⟨i, h⟩ = 1) else false := by
  induction k generalizing i with
  | zero => simp [vecToNat]
  | succ k ih =>
    have hv : vecToNat v = (v 0).val + 2 * vecToNat (Fin.tail v) := by
      unfold vecToNat; rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail]
      congr 1; simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ]; ring
    have hb : (v 0).val < 2 := zmod2_val_lt (v 0)
    cases i with
    | zero =>
      rw [hv, testBit_zero_add_two_mul hb]
      simp only [Nat.zero_lt_succ, ↓reduceDIte]
      rcases zmod2_cases (v 0) with h0 | h0
      · have h0' : v ⟨0, Nat.zero_lt_succ k⟩ = 0 := h0
        simp only [h0, h0', ZMod.val_zero]; decide
      · have h0' : v ⟨0, Nat.zero_lt_succ k⟩ = 1 := h0
        simp only [h0, h0', ZMod.val_one]
    | succ i =>
      rw [hv, testBit_add_two_mul hb i, ih (Fin.tail v) i]
      by_cases hi : i < k
      · have his : i + 1 < k + 1 := Nat.succ_lt_succ hi
        simp only [hi, his, ↓reduceDIte]; rfl
      · have his : ¬(i + 1 < k + 1) := fun h ↦ hi (Nat.succ_lt_succ_iff.mp h)
        simp only [hi, his, ↓reduceDIte]

lemma vecToNat_injective {k : ℕ} : Function.Injective (vecToNat (k := k)) := by
  intro u v huv
  ext i
  have ht := congrArg (fun n ↦ n.testBit i.1) huv
  rw [testBit_vecToNat, testBit_vecToNat] at ht
  simp only [i.2, ↓reduceDIte] at ht
  rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (v i) with hv | hv <;> simp_all

lemma vecToNat_zero {k : ℕ} : vecToNat (0 : Fin k → ZMod 2) = 0 := by
  simp [vecToNat]

lemma vecToNat_eq_zero_iff {k : ℕ} (v : Fin k → ZMod 2) : vecToNat v = 0 ↔ v = 0 := by
  constructor
  · intro h; exact vecToNat_injective (h.trans vecToNat_zero.symm)
  · rintro rfl; exact vecToNat_zero

lemma vecToNat_add {k : ℕ} (u v : Fin k → ZMod 2) :
    vecToNat (u + v) = vecToNat u ^^^ vecToNat v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_vecToNat, testBit_vecToNat, testBit_vecToNat]
  by_cases hi : i < k
  · simp only [hi, ↓reduceDIte, Pi.add_apply]
    rcases zmod2_cases (u ⟨i, hi⟩) with h1 | h1 <;>
      rcases zmod2_cases (v ⟨i, hi⟩) with h2 | h2 <;> simp [h1, h2]
  · simp only [hi, ↓reduceDIte, Bool.xor_false]

private lemma shiftRight_mod_two_eq (n i : ℕ) :
    (n >>> i) % 2 = if n.testBit i then 1 else 0 := by
  have htb : (n >>> i).testBit 0 = n.testBit i := by
    rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [← htb, Nat.testBit_zero]
  have hmod : (n >>> i) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases ((n >>> i) % 2) <;> decide

lemma natToVec_vecToNat {k : ℕ} (v : Fin k → ZMod 2) : natToVec k (vecToNat v) = v := by
  ext i
  simp only [natToVec, Nat.and_one_is_mod, shiftRight_mod_two_eq]
  have hbit := testBit_vecToNat v i.1
  simp only [i.2, ↓reduceDIte] at hbit
  rw [hbit]
  rcases zmod2_cases (v i) with hv | hv <;> simp [hv]

lemma vecToNat_natToVec {k n : ℕ} (hn : n < 2 ^ k) : vecToNat (natToVec k n) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_vecToNat]
  by_cases hi : i < k
  · simp only [hi, ↓reduceDIte, natToVec, Nat.and_one_is_mod, shiftRight_mod_two_eq]
    cases n.testBit i <;> decide
  · simp only [hi, ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega)
      (Nat.le_of_not_lt hi)))).symm

lemma natToVec_zero {k : ℕ} : natToVec k 0 = 0 := by
  rw [← vecToNat_zero (k := k), natToVec_vecToNat]

lemma natToVec_xor {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    natToVec k (a ^^^ b) = natToVec k a + natToVec k b := by
  apply vecToNat_injective
  rw [vecToNat_add, vecToNat_natToVec ha, vecToNat_natToVec hb,
    vecToNat_natToVec (Nat.xor_lt_two_pow ha hb)]

lemma natToVec_eq_zero_iff {k n : ℕ} (hn : n < 2 ^ k) : natToVec k n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have h1 := congrArg vecToNat h
    rw [vecToNat_natToVec hn, vecToNat_zero] at h1
    exact h1
  · rintro rfl; exact natToVec_zero

/-- Linear equivalence splitting `Fin 8 → ZMod 2` into `(Fin 3 → ZMod 2) × (Fin 5 → ZMod 2)`. -/
@[expose]
def split35 :
    (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) × (Fin 5 → ZMod 2) where
  toFun z := (fun i ↦ z (Fin.castAdd 5 i), fun j ↦ z (Fin.natAdd 3 j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.addCases (m := 3) (n := 5) p.1 p.2
  left_inv z := by
    ext i
    refine Fin.addCases (m := 3) (n := 5) (fun j ↦ by simp) (fun j ↦ by simp) i
  right_inv p := by
    rcases p with ⟨x, w⟩
    exact Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)

lemma dotProduct_split35_symm (x₁ x₂ : Fin 3 → ZMod 2) (w₁ w₂ : Fin 5 → ZMod 2) :
    dotProduct (split35.symm (x₁, w₁)) (split35.symm (x₂, w₂)) =
      dotProduct x₁ x₂ + dotProduct w₁ w₂ := by
  change (∑ i : Fin (3 + 5),
      Fin.addCases (m := 3) (n := 5) x₁ w₁ i * Fin.addCases (m := 3) (n := 5) x₂ w₂ i) =
    (∑ i : Fin 3, x₁ i * x₂ i) + ∑ i : Fin 5, w₁ i * w₂ i
  rw [@Fin.sum_univ_add (ZMod 2) _ 3 5 (fun i ↦
    Fin.addCases (m := 3) (n := 5) x₁ w₁ i * Fin.addCases (m := 3) (n := 5) x₂ w₂ i)]
  simp [Fin.addCases_left, Fin.addCases_right]

lemma split35_symm_left (x : Fin 3 → ZMod 2) (w : Fin 5 → ZMod 2) (i : Fin 3) :
    split35.symm (x, w) (Fin.castAdd 5 i) = x i :=
  congrFun (congrArg Prod.fst (split35.right_inv (x, w))) i

lemma split35_symm_right (x : Fin 3 → ZMod 2) (w : Fin 5 → ZMod 2) (j : Fin 5) :
    split35.symm (x, w) (Fin.natAdd 3 j) = w j :=
  congrFun (congrArg Prod.snd (split35.right_inv (x, w))) j

lemma split35_symm_add (x₁ x₂ : Fin 3 → ZMod 2) (w₁ w₂ : Fin 5 → ZMod 2) :
    split35.symm (x₁, w₁) + split35.symm (x₂, w₂) = split35.symm (x₁ + x₂, w₁ + w₂) := by
  rw [← map_add]; rfl

lemma split35_symm_eq_zero_iff (x : Fin 3 → ZMod 2) (w : Fin 5 → ZMod 2) :
    split35.symm (x, w) = 0 ↔ x = 0 ∧ w = 0 := by
  constructor
  · intro h
    have h2 := congrArg split35 h
    rw [split35.apply_symm_apply, map_zero] at h2
    exact Prod.mk_eq_zero.mp h2
  · rintro ⟨rfl, rfl⟩; exact map_zero _

lemma vecToNat_split35_symm (x : Fin 3 → ZMod 2) (w : Fin 5 → ZMod 2) :
    vecToNat (split35.symm (x, w)) = vecToNat x ||| (vecToNat w <<< 3) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft, testBit_vecToNat, testBit_vecToNat,
    testBit_vecToNat]
  by_cases hi8 : i < 8
  · simp only [hi8, ↓reduceDIte]
    by_cases hi3 : i < 3
    · have hge : ¬(i ≥ 3) := by omega
      simp only [hi3, ↓reduceDIte, hge, decide_false, Bool.false_and, Bool.or_false]
      have hfin : (⟨i, hi8⟩ : Fin 8) = Fin.castAdd 5 ⟨i, hi3⟩ := rfl
      have hsub : split35.symm (x, w) ⟨i, hi8⟩ = x ⟨i, hi3⟩ := by
        rw [hfin]; exact split35_symm_left x w ⟨i, hi3⟩
      exact congrArg (fun t ↦ decide (t = 1)) hsub
    · have hge : i ≥ 3 := by omega
      have hj : i - 3 < 5 := by omega
      simp only [hi3, ↓reduceDIte, hge, decide_true, Bool.true_and, Bool.false_or, hj]
      have hfin : (⟨i, hi8⟩ : Fin 8) = Fin.natAdd 3 ⟨i - 3, hj⟩ := by ext; dsimp; omega
      have hsub : split35.symm (x, w) ⟨i, hi8⟩ = w ⟨i - 3, hj⟩ := by
        rw [hfin]; exact split35_symm_right x w ⟨i - 3, hj⟩
      exact congrArg (fun t ↦ decide (t = 1)) hsub
  · have hi3 : ¬(i < 3) := by omega
    have hj : ¬(i - 3 < 5) := by omega
    simp only [hi8, ↓reduceDIte, hi3, hj, Bool.and_false, Bool.or_false]

private lemma parity8_spec_nat :
    ∀ n : Fin 256,
      (parity8 n.1 : ZMod 2) = ∑ i : Fin 8, if n.1.testBit i.1 then (1 : ZMod 2) else 0 := by
  decide +kernel

private lemma parity5_spec_nat :
    ∀ n : Fin 32,
      (parity5 n.1 : ZMod 2) = ∑ i : Fin 5, if n.1.testBit i.1 then (1 : ZMod 2) else 0 := by
  decide +kernel

private lemma dot3_spec_nat :
    ∀ n : Fin 8,
      ((let x := n.1; (x ^^^ (x >>> 1) ^^^ (x >>> 2)) &&& 1 : ℕ) : ZMod 2) =
        ∑ i : Fin 3, if n.1.testBit i.1 then (1 : ZMod 2) else 0 := by
  decide +kernel

lemma and_one_lt_two (a : ℕ) : a &&& 1 < 2 := by
  rw [Nat.and_one_is_mod]; exact Nat.mod_lt a (by omega)

lemma and_seven_lt_eight (a : ℕ) : a &&& 7 < 8 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

lemma zmod2_nat_xor (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    ((a ^^^ b : ℕ) : ZMod 2) = (a : ZMod 2) + (b : ZMod 2) := by
  interval_cases a <;> interval_cases b <;> decide

lemma nat_xor_lt_two {a b : ℕ} (ha : a < 2) (hb : b < 2) : a ^^^ b < 2 := by
  interval_cases a <;> interval_cases b <;> decide

private lemma dotProduct_eq_of_testBit_spec {k : ℕ} (a b : Fin k → ZMod 2) {s : ℕ}
    (hs : (s : ZMod 2) =
      ∑ i : Fin k, if (vecToNat a &&& vecToNat b).testBit i.1 then (1 : ZMod 2) else 0) :
    dotProduct a b = (s : ZMod 2) := by
  rw [hs]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.testBit_and, testBit_vecToNat, testBit_vecToNat]
  simp only [i.2, ↓reduceDIte]
  rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (b i) with hb | hb <;>
    simp [ha, hb]

lemma dotProduct_eq_parity8 (a b : Fin 8 → ZMod 2) :
    dotProduct a b = (parity8 (vecToNat a &&& vecToNat b) : ZMod 2) :=
  dotProduct_eq_of_testBit_spec a b
    (parity8_spec_nat ⟨vecToNat a &&& vecToNat b,
      lt_of_le_of_lt Nat.and_le_right (vecToNat_lt b)⟩)

lemma dotProduct_eq_parity5 (a b : Fin 5 → ZMod 2) :
    dotProduct a b = (parity5 (vecToNat a &&& vecToNat b) : ZMod 2) :=
  dotProduct_eq_of_testBit_spec a b
    (parity5_spec_nat ⟨vecToNat a &&& vecToNat b,
      lt_of_le_of_lt Nat.and_le_right (vecToNat_lt b)⟩)

lemma dotProduct_eq_dot3 (a b : Fin 3 → ZMod 2) :
    dotProduct a b = (dot3 (vecToNat a) (vecToNat b) : ZMod 2) := by
  rw [dot3_def]
  exact dotProduct_eq_of_testBit_spec a b
    (dot3_spec_nat ⟨vecToNat a &&& vecToNat b,
      lt_of_le_of_lt Nat.and_le_right (vecToNat_lt b)⟩)

lemma ex45ANF_eq_fMask (z : Fin 8 → ZMod 2) :
    ex45ANF z = (((fMaskVal >>> vecToNat z) &&& 1 : ℕ) : ZMod 2) := by
  have h1 := subspace_and_dim12_plus_ok.2.2.2.2.2.2.2.2.2.2 ⟨vecToNat z, vecToNat_lt z⟩
  change ex45ANF (natToVec8 (vecToNat z)) = (((fMaskVal >>> vecToNat z) &&& 1 : ℕ) : ZMod 2) at h1
  rwa [← natToVec_eight, natToVec_vecToNat] at h1

lemma ex45ANF_eq_fFast (x : Fin 3 → ZMod 2) (w : Fin 5 → ZMod 2) :
    ex45ANF (split35.symm (x, w)) = (fFast (vecToNat x) (vecToNat w) : ZMod 2) := by
  rw [ex45ANF_eq_fMask, vecToNat_split35_symm]
  have h1 := allNat_iff.mp bit_tables_ok.2.2.2.1 (vecToNat x) (vecToNat_lt x)
  have h2 := allNat_iff.mp h1 (vecToNat w) (vecToNat_lt w)
  rw [beq_iff_eq] at h2
  rw [h2]

lemma ex45ANF_split35 (x : Fin 3 → ZMod 2) (w : Fin 5 → ZMod 2) :
    ex45ANF (split35.symm (x, w)) =
      dotProduct x (natToVec 3 (getPi (vecToNat w))) + ((getH (vecToNat w) : ℕ) : ZMod 2) := by
  rw [ex45ANF_eq_fFast, fFast_def]
  have hdot : dot3 (vecToNat x) (getPi (vecToNat w)) < 2 := by
    rw [dot3_def]; exact and_one_lt_two _
  have hh : getH (vecToNat w) < 2 := by
    rw [getH_def]; exact and_one_lt_two _
  have hpi : getPi (vecToNat w) < 8 := by
    rw [getPi_def]; exact and_seven_lt_eight _
  rw [zmod2_nat_xor _ _ hdot hh, dotProduct_eq_dot3, vecToNat_natToVec hpi]

lemma zmod2SignInt_add (a b : ZMod 2) :
    zmod2SignInt (a + b) = zmod2SignInt a * zmod2SignInt b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> rfl

private lemma fwhtList_spec (k : ℕ) (xs : List ℤ) (hlen : xs.length = 2 ^ k) :
    (fwhtList k xs).length = 2 ^ k ∧
      ∀ c, c < 2 ^ k →
        (fwhtList k xs)[c]! =
          ∑ x ∈ Finset.range (2 ^ k),
            xs[x]! * zmod2SignInt (dotProduct (natToVec k c) (natToVec k x)) := by
  induction k generalizing xs with
  | zero =>
    have hxs : xs.length = 1 := by simpa using hlen
    refine ⟨hxs, fun c hc ↦ ?_⟩
    have hc0 : c = 0 := Nat.lt_one_iff.mp hc
    subst hc0
    rw [fwhtList_zero]; simp [dotProduct]
  | succ k ih =>
    have hn : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    have htake_len : (xs.take (1 <<< k)).length = 2 ^ k := by
      rw [List.length_take, hlen, hn]
      exact Nat.min_eq_left (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
    have hdrop_len : (xs.drop (1 <<< k)).length = 2 ^ k := by
      rw [List.length_drop, hlen, hn, pow_succ']; omega
    obtain ⟨hl0_len, hl0⟩ := ih (xs.take (1 <<< k)) htake_len
    obtain ⟨hl1_len, hl1⟩ := ih (xs.drop (1 <<< k)) hdrop_len
    set l0 := fwhtList k (xs.take (1 <<< k))
    set l1 := fwhtList k (xs.drop (1 <<< k))
    have hfwht_def :
        fwhtList (k + 1) xs = List.zipWith (· + ·) l0 l1 ++ List.zipWith (· - ·) l0 l1 := rfl
    have hz1_len : (List.zipWith (· + ·) l0 l1).length = 2 ^ k := by
      rw [List.length_zipWith, hl0_len, hl1_len, min_self]
    have hz2_len : (List.zipWith (· - ·) l0 l1).length = 2 ^ k := by
      rw [List.length_zipWith, hl0_len, hl1_len, min_self]
    refine ⟨?_, fun c hc ↦ ?_⟩
    · rw [hfwht_def, List.length_append, hz1_len, hz2_len, pow_succ']; ring
    · have hsum_split : ∀ g : ℕ → ℤ,
          (∑ x ∈ Finset.range (2 ^ (k + 1)), g x) =
            (∑ x ∈ Finset.range (2 ^ k), g x) +
              ∑ x ∈ Finset.range (2 ^ k), g (x + 2 ^ k) := by
        intro g
        rw [pow_succ', two_mul, Finset.sum_range_add]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring_nf
      have htake_get : ∀ x < 2 ^ k, (xs.take (1 <<< k))[x]! = xs[x]! := fun x hx ↦ by
        have hx1 : x < xs.length := by
          rw [hlen]; exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
        have hx2 : x < (xs.take (1 <<< k)).length := by rw [htake_len]; exact hx
        rw [getElem!_pos _ x hx2, List.getElem_take, getElem!_pos xs x hx1]
      have hdrop_get : ∀ x < 2 ^ k, (xs.drop (1 <<< k))[x]! = xs[x + 2 ^ k]! := fun x hx ↦ by
        have hx1 : (1 <<< k) + x < xs.length := by rw [hn, hlen, pow_succ']; omega
        have hx1' : x + 2 ^ k < xs.length := by rw [← hn]; omega
        have hx2 : x < (xs.drop (1 <<< k)).length := by rw [hdrop_len]; exact hx
        rw [getElem!_pos _ x hx2, List.getElem_drop, getElem!_pos xs (x + 2 ^ k) hx1']
        congr 1; rw [hn, Nat.add_comm]
      have hbit_lo : ∀ b : ℕ, ∀ i : Fin k, ((b + 2 ^ k) >>> i.1) % 2 = (b >>> i.1) % 2 := by
        intro b i
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hk : 2 ^ k = 2 ^ i.1 * 2 ^ (k - i.1) := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt i.2)]
        have hk1 : 2 ^ (k - i.1) = 2 * 2 ^ (k - i.1 - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hk, Nat.add_mul_div_left _ _ (by positivity), hk1, Nat.add_mul_mod_self_left]
      have hvec_lo : ∀ a : ℕ, Fin.init (natToVec (k + 1) a) = natToVec k a := fun _ ↦ rfl
      have hvec_hi : ∀ a : ℕ, Fin.init (natToVec (k + 1) (a + 2 ^ k)) = natToVec k a := by
        intro a; ext i
        simp only [Fin.init, natToVec, Fin.val_castSucc, Nat.and_one_is_mod, hbit_lo a i]
      have hlast_lt : ∀ a : ℕ, a < 2 ^ k → natToVec (k + 1) a (Fin.last k) = 0 := by
        intro a ha
        simp only [natToVec, Fin.val_last, Nat.and_one_is_mod]
        have : a >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt ha
        simp [this]
      have hlast_ge : ∀ a : ℕ, a < 2 ^ k → natToVec (k + 1) (a + 2 ^ k) (Fin.last k) = 1 := by
        intro a ha
        simp only [natToVec, Fin.val_last, Nat.and_one_is_mod]
        have : (a + 2 ^ k) >>> k = 1 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity),
            Nat.div_eq_of_lt ha, zero_add]
        simp [this]
      have hdot_pair : ∀ a b : ℕ,
          dotProduct (natToVec (k + 1) a) (natToVec (k + 1) b) =
            dotProduct (Fin.init (natToVec (k + 1) a)) (Fin.init (natToVec (k + 1) b)) +
              natToVec (k + 1) a (Fin.last k) * natToVec (k + 1) b (Fin.last k) := by
        intro a b; rw [dotProduct, Fin.sum_univ_castSucc]; rfl
      by_cases hc_lt : c < 2 ^ k
      · have hcl : c < (List.zipWith (· + ·) l0 l1).length := by rw [hz1_len]; exact hc_lt
        have hc0 : c < l0.length := by rw [hl0_len]; exact hc_lt
        have hc1 : c < l1.length := by rw [hl1_len]; exact hc_lt
        have hlen_tot : c < (List.zipWith (· + ·) l0 l1 ++ List.zipWith (· - ·) l0 l1).length := by
          rw [List.length_append, hz1_len, hz2_len]; omega
        rw [hfwht_def, getElem!_pos _ c hlen_tot, List.getElem_append_left hcl,
          List.getElem_zipWith]
        change l0[c] + l1[c] = _
        have hl0c : l0[c] = l0[c]! := (getElem!_pos l0 c hc0).symm
        have hl1c : l1[c] = l1[c]! := (getElem!_pos l1 c hc1).symm
        rw [hl0c, hl1c, hl0 c hc_lt, hl1 c hc_lt, hsum_split]
        congr 1
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx_lt := Finset.mem_range.mp hx
          rw [htake_get x hx_lt, hdot_pair c x, hvec_lo c, hvec_lo x, hlast_lt c hc_lt,
            zero_mul, add_zero]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx_lt := Finset.mem_range.mp hx
          rw [hdrop_get x hx_lt, hdot_pair c (x + 2 ^ k), hvec_lo c, hvec_hi x,
            hlast_lt c hc_lt, zero_mul, add_zero]
      · have hc_ge : 2 ^ k ≤ c := Nat.le_of_not_lt hc_lt
        set c' := c - 2 ^ k
        have hc' : c' < 2 ^ k := by rw [pow_succ'] at hc; omega
        have hc_eq : c = c' + 2 ^ k := by omega
        have hc0 : c' < l0.length := by rw [hl0_len]; exact hc'
        have hc1 : c' < l1.length := by rw [hl1_len]; exact hc'
        have hlen_tot : c < (List.zipWith (· + ·) l0 l1 ++ List.zipWith (· - ·) l0 l1).length := by
          rw [List.length_append, hz1_len, hz2_len]; omega
        rw [hfwht_def, getElem!_pos _ c hlen_tot,
          List.getElem_append_right (by rw [hz1_len]; exact hc_ge)]
        have hidx : c - (List.zipWith (· + ·) l0 l1).length = c' := by rw [hz1_len]
        simp_rw [hidx, List.getElem_zipWith]
        change l0[c'] - l1[c'] = _
        have hl0c : l0[c'] = l0[c']! := (getElem!_pos l0 c' hc0).symm
        have hl1c : l1[c'] = l1[c']! := (getElem!_pos l1 c' hc1).symm
        rw [hl0c, hl1c, hl0 c' hc', hl1 c' hc', hsum_split, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx_lt := Finset.mem_range.mp hx
          rw [htake_get x hx_lt, hc_eq, hdot_pair (c' + 2 ^ k) x, hvec_hi c', hvec_lo x,
            hlast_lt x hx_lt, mul_zero, add_zero]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx_lt := Finset.mem_range.mp hx
          rw [hdrop_get x hx_lt, hc_eq, hdot_pair (c' + 2 ^ k) (x + 2 ^ k), hvec_hi c', hvec_hi x,
            hlast_ge c' hc', hlast_ge x hx_lt, one_mul, zmod2SignInt_add]
          change -(xs[x + 2 ^ k]! * zmod2SignInt (dotProduct (natToVec k c') (natToVec k x))) =
            xs[x + 2 ^ k]! * (zmod2SignInt (dotProduct (natToVec k c') (natToVec k x)) * (-1))
          ring

private lemma list_all_zip_range_get (ws : List ℤ) (P : ℤ → ℕ → Bool)
    (hlen : ws.length = 256)
    (hall : (List.zip ws (List.range 256)).all (fun (w, c) ↦ P w c) = true)
    (c : ℕ) (hc : c < 256) : P (ws[c]!) c = true := by
  have hidx : c < (List.zip ws (List.range 256)).length := by
    rw [List.length_zip, hlen, List.length_range, min_self]; exact hc
  have hmem : (ws[c], c) ∈ List.zip ws (List.range 256) := by
    have hzip := List.getElem_mem (l := List.zip ws (List.range 256)) (n := c) hidx
    rw [List.getElem_zip, List.getElem_range] at hzip
    exact hzip
  have hp := (List.all_eq_true.mp hall) _ hmem
  rwa [← getElem!_pos ws c (by omega)] at hp

lemma walshHadamardInt_ex45ANF (ω : Fin 8 → ZMod 2) :
    walshHadamardInt ex45ANF ω =
      if ((whNegMaskVal >>> vecToNat ω) &&& 1) == 1 then (-16 : ℤ) else 16 := by
  let init : List ℤ := (List.range 256).map fun z ↦
    if ((fMaskVal >>> z) &&& 1) == 0 then (1 : ℤ) else -1
  let ws := fwhtList 8 init
  have hinit_len : init.length = 2 ^ 8 := by simp [init]
  obtain ⟨hfw_len, hfw⟩ := fwhtList_spec 8 init hinit_len
  have hall := list_all_zip_range_get ws
    (fun w c ↦ if ((whNegMaskVal >>> c) &&& 1) == 1 then w == -16 else w == 16)
    (by rw [hfw_len]; norm_num) bit_tables_ok.2.2.2.2 (vecToNat ω) (vecToNat_lt ω)
  have hspec : walshHadamardInt ex45ANF ω = ws[vecToNat ω]! := by
    rw [hfw (vecToNat ω) (vecToNat_lt ω), walshHadamardInt_def]
    have hsum_bij :
        (∑ z : Fin 8 → ZMod 2, zmod2SignInt (ex45ANF z + dotProduct ω z)) =
          ∑ x ∈ Finset.range 256,
            zmod2SignInt (ex45ANF (natToVec 8 x) + dotProduct ω (natToVec 8 x)) := by
      refine Finset.sum_bij (fun z _ ↦ vecToNat z)
        (fun z _ ↦ Finset.mem_range.mpr (vecToNat_lt z))
        (fun z₁ _ z₂ _ h ↦ vecToNat_injective h)
        (fun x hx ↦ ⟨natToVec 8 x, Finset.mem_univ _, vecToNat_natToVec (Finset.mem_range.mp hx)⟩)
        (fun z _ ↦ by rw [natToVec_vecToNat])
    rw [hsum_bij]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_lt : x < 256 := Finset.mem_range.mp hx
    have hix : x < init.length := by rw [hinit_len]; exact hx_lt
    have hbit : (((fMaskVal >>> x) &&& 1 : ℕ) : ZMod 2) = ex45ANF (natToVec 8 x) := by
      rw [ex45ANF_eq_fMask, vecToNat_natToVec hx_lt]
    have hinit_x : init[x]! = zmod2SignInt (ex45ANF (natToVec 8 x)) := by
      rw [getElem!_pos init x hix]
      simp only [init, List.getElem_map, List.getElem_range]
      rw [← hbit]
      have he : (fMaskVal >>> x) &&& 1 = 0 ∨ (fMaskVal >>> x) &&& 1 = 1 := by
        have := and_one_lt_two (fMaskVal >>> x); omega
      rcases he with h0 | h1
      · simp [h0, zmod2SignInt]
      · simp [h1, zmod2SignInt]
    rw [hinit_x, natToVec_vecToNat ω, zmod2SignInt_add]
  rw [hspec]
  split_ifs at hall with hcond
  · simp only [beq_iff_eq] at hall hcond
    simp only [hcond, beq_self_eq_true, ↓reduceIte, hall]
  · simp only [beq_iff_eq] at hall hcond
    simp only [hcond, beq_iff_eq, ↓reduceIte, hall]

end BitBridges

/-! ### 2. `NatTree` and $\mathbb{F}_2$-Subspace Bridges -/

section SubspaceBridges

/-- Projection of `Fin 8 → ZMod 2` onto its first 3 coordinates. -/
@[expose]
def projX : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun z := (split35 z).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection of `Fin 8 → ZMod 2` onto its last 5 coordinates. -/
@[expose]
def projW : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) where
  toFun z := (split35 z).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Kernel of `projW`, i.e. the 3-dimensional subspace `Fin 3 → ZMod 2` in `Fin 8 → ZMod 2`. -/
@[expose]
def subU0 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  LinearMap.ker projW

lemma mem_subU0_iff (z : Fin 8 → ZMod 2) :
    z ∈ subU0 ↔ ∃ x : Fin 3 → ZMod 2, z = split35.symm (x, 0) := by
  constructor
  · intro hz
    refine ⟨(split35 z).1, ?_⟩
    have h0 : (split35 z).2 = 0 := hz
    conv_lhs => rw [← split35.symm_apply_apply z]
    change split35.symm ((split35 z).1, (split35 z).2) = _
    rw [h0]
  · rintro ⟨x, rfl⟩
    change (split35 (split35.symm (x, 0))).2 = 0
    rw [split35.apply_symm_apply]

lemma subU0_finrank : Module.finrank (ZMod 2) subU0 = 3 := by
  have hsurj : Function.Surjective projW := fun w ↦
    ⟨split35.symm (0, w), congrArg Prod.snd (split35.apply_symm_apply (0, w))⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker projW
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fin_fun (ZMod 2), Module.finrank_fin_fun (ZMod 2)] at hrk
  change 5 + Module.finrank (ZMod 2) subU0 = 8 at hrk
  omega

lemma finrank_map_projW_add_finrank_inf_subU0
    (W : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hW : Module.finrank (ZMod 2) W = 4) :
    Module.finrank (ZMod 2) (W.map projW) + Module.finrank (ZMod 2) ↥(W ⊓ subU0) = 4 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (projW.domRestrict W)
  have hW' : Module.finrank (ZMod 2) W = 4 := hW
  rw [hW'] at hrk
  have hrng : LinearMap.range (projW.domRestrict W) = W.map projW := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker (projW.domRestrict W)) =
      Module.finrank (ZMod 2) ↥(W ⊓ subU0) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun v ↦ ⟨v.1.1, v.1.2, v.2⟩
        invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hrng, hker_eq] at hrk
  exact hrk

lemma finrank_inf_subU0_le_three (W : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    Module.finrank (ZMod 2) ↥(W ⊓ subU0) ≤ 3 := by
  have h := Submodule.finrank_mono (inf_le_right : W ⊓ subU0 ≤ subU0)
  rwa [subU0_finrank] at h

lemma finrank_zmod2_subspace_card {k : ℕ} (S : Submodule (ZMod 2) (Fin k → ZMod 2)) :
    let _inst : DecidablePred (· ∈ S) := Classical.decPred _
    (Finset.univ.filter (· ∈ S)).card = 2 ^ Module.finrank (ZMod 2) S := by
  classical
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := S)
  rw [ZMod.card, Fintype.card_subtype] at h1
  exact h1

private lemma one_testBit_eq_true (m : ℕ) : (1 : ℕ).testBit m = true ↔ m = 0 := by
  cases m with
  | zero => decide
  | succ m => simp [Nat.testBit_succ]

private lemma xor_ne_zero_of_ne {x y : ℕ} (h : x ≠ y) : (x ^^^ y) ≠ 0 := fun hz ↦ h (by
  have h1 := congrArg (· ^^^ y) hz
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
  exact h1)

private lemma xor_ne_left {x y : ℕ} (hy : y ≠ 0) : (x ^^^ y) ≠ x := fun hz ↦ hy (by
  have h1 := congrArg (x ^^^ ·) hz
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
  exact h1)

private lemma xor_ne_right {x y : ℕ} (hx : x ≠ 0) : (x ^^^ y) ≠ y := fun hz ↦ hx (by
  have h1 := congrArg (· ^^^ y) hz
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
  exact h1)

lemma eq_ker_dotProduct_of_finrank_sub_one {k : ℕ} (hk : 1 ≤ k)
    (S : Submodule (ZMod 2) (Fin k → ZMod 2))
    (hS : Module.finrank (ZMod 2) S = k - 1) :
    ∃ α : Fin k → ZMod 2, α ≠ 0 ∧ ∀ v, v ∈ S ↔ dotProduct α v = 0 := by
  let B := Module.finBasis (ZMod 2) S
  let Φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) S) → ZMod 2) :=
    { toFun := fun α j ↦ dotProduct α (B j).1
      map_add' := fun α₁ α₂ ↦ funext fun j ↦ add_dotProduct α₁ α₂ (B j).1
      map_smul' := fun c α ↦ funext fun j ↦ smul_dotProduct c α (B j).1 }
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_fin_fun (ZMod 2)] at hrk
  have hrng_le : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ Module.finrank (ZMod 2) S := by
    have h1 := Submodule.finrank_le (LinearMap.range Φ)
    rwa [Module.finrank_fin_fun (ZMod 2)] at h1
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Φ) := by omega
  have hnt : Nontrivial (LinearMap.ker Φ) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨α, hα_ker⟩, hα_ne⟩ := exists_ne (0 : LinearMap.ker Φ)
  have hα0 : α ≠ 0 := fun h ↦ hα_ne (Subtype.ext h)
  let dotL : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ dotProduct α v
      map_add' := fun u v ↦ dotProduct_add α u v
      map_smul' := fun c v ↦ dotProduct_smul c α v }
  have hS_le : S ≤ LinearMap.ker dotL := by
    intro v hv
    have hrep : (⟨v, hv⟩ : S) = ∑ j, B.repr ⟨v, hv⟩ j • B j := (B.sum_repr ⟨v, hv⟩).symm
    have hval : v = ∑ j, B.repr ⟨v, hv⟩ j • (B j).1 := by
      have h1 := congrArg S.subtype hrep
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using h1
    change dotProduct α v = 0
    rw [hval, dotProduct_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [dotProduct_smul]
    have hj : dotProduct α (B j).1 = 0 := congrFun hα_ker j
    rw [hj, smul_zero]
  have hdotL_surj : Function.Surjective dotL := by
    have hex : ∃ i : Fin k, α i ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hα0 (funext hnone)
    obtain ⟨i, hi⟩ := hex
    have hi1 : α i = 1 := by
      rcases zmod2_cases (α i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    refine fun y ↦ ⟨(Pi.single i y : Fin k → ZMod 2), ?_⟩
    change (∑ j : Fin k, α j * (Pi.single i y : Fin k → ZMod 2) j) = y
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same, hi1]
    · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  have hker_fr : Module.finrank (ZMod 2) (LinearMap.ker dotL) = k - 1 := by
    have h2 := LinearMap.finrank_range_add_finrank_ker dotL
    rw [LinearMap.range_eq_top.mpr hdotL_surj, finrank_top,
      Module.finrank_self (ZMod 2), Module.finrank_fin_fun (ZMod 2)] at h2
    omega
  have hEq : S = LinearMap.ker dotL :=
    Submodule.eq_of_le_of_finrank_eq hS_le (by rw [hS, hker_fr])
  refine ⟨α, hα0, fun v ↦ ?_⟩
  rw [hEq]
  rfl

lemma exists_alpha_of_finrank_four (S : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hS : Module.finrank (ZMod 2) S = 4) :
    ∃ α : ℕ, 0 < α ∧ α < 32 ∧
      ∀ w : Fin 5 → ZMod 2, w ∈ S ↔ parity5 (α &&& vecToNat w) = 0 := by
  obtain ⟨αv, hα_ne, hiff⟩ := eq_ker_dotProduct_of_finrank_sub_one (by omega) S hS
  refine ⟨vecToNat αv, ?_, vecToNat_lt αv, fun w ↦ ?_⟩
  · by_contra h0
    have hz : vecToNat αv = 0 := by omega
    exact hα_ne ((vecToNat_eq_zero_iff αv).mp hz)
  · rw [hiff w, dotProduct_eq_parity5]
    have hlt : parity5 (vecToNat αv &&& vecToNat w) < 2 := by
      rw [parity5_def]; exact and_one_lt_two _
    interval_cases (parity5 (vecToNat αv &&& vecToNat w)) <;> simp

lemma exists_two_basis_of_finrank_two (S : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hS : Module.finrank (ZMod 2) S = 2) :
    ∃ w1 w2 sm : ℕ, (w1, w2, sm) ∈ sub2List ∧
      natToVec 5 w1 ∈ S ∧ natToVec 5 w2 ∈ S ∧
      ∀ w, w < 32 → (sm.testBit w = true ↔ w ≠ 0 ∧ natToVec 5 w ∈ S) := by
  let B := Module.finBasisOfFinrankEq (ZMod 2) S hS
  let v0 : Fin 5 → ZMod 2 := (B 0).1
  let v1 : Fin 5 → ZMod 2 := (B 1).1
  have hv0_ne : v0 ≠ 0 := fun h ↦ B.ne_zero 0 (Subtype.ext h)
  have hv1_ne : v1 ≠ 0 := fun h ↦ B.ne_zero 1 (Subtype.ext h)
  have hv01_ne : v0 ≠ v1 := fun h ↦ Fin.zero_ne_one (B.injective (Subtype.ext h))
  set n0 := vecToNat v0
  set n1 := vecToNat v1
  have hn0_lt : n0 < 32 := vecToNat_lt v0
  have hn1_lt : n1 < 32 := vecToNat_lt v1
  have hn0_pos : 0 < n0 := Nat.pos_of_ne_zero fun h ↦ hv0_ne ((vecToNat_eq_zero_iff v0).mp h)
  have hn1_pos : 0 < n1 := Nat.pos_of_ne_zero fun h ↦ hv1_ne ((vecToNat_eq_zero_iff v1).mp h)
  have hn01_ne : n0 ≠ n1 := fun h ↦ hv01_ne (vecToNat_injective h)
  let a := min n0 n1
  let b := max n0 n1
  have hab : a < b ∧ 0 < a ∧ b < 32 := by omega
  have hmem_span : (sub2List.map (·.2.2)).contains (spanMask2 a b) = true := by
    have h1 := allNat_iff.mp subspace_and_dim12_plus_ok.1 (b - 1) (by omega)
    have h2 := allNat_iff.mp h1 (a - 1) (by omega)
    simpa [show b - 1 + 1 = b by omega, show a - 1 + 1 = a by omega] using h2
  rw [List.contains_iff_exists_mem_beq] at hmem_span
  rcases hmem_span with ⟨_, hmap, hbeq⟩
  rw [List.mem_map] at hmap
  rcases hmap with ⟨⟨w1, w2, sm⟩, hmem, rfl⟩
  rw [beq_iff_eq] at hbeq
  have hok := (List.all_eq_true.mp subspace_and_dim12_plus_ok.2.2.2.2.2.2.2.1) (w1, w2, sm) hmem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨⟨⟨⟨hw1_pos, hw1_lt⟩, hw2_pos⟩, hw2_lt⟩, hw12⟩, hsm_eq⟩ := hok
  have hspan_mem : ∀ z : ℕ, z < 32 →
      ((spanMask2 a b).testBit z = true ↔ z = a ∨ z = b ∨ z = a ^^^ b) := fun z _ ↦ by
    rw [spanMask2_def]
    simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, one_testBit_eq_true]
    constructor
    · rintro ((h | h) | h)
      · rcases h with ⟨hle, heq⟩; left; omega
      · rcases h with ⟨hle, heq⟩; right; left; omega
      · rcases h with ⟨hle, heq⟩; right; right; omega
    · rintro (rfl | rfl | rfl)
      · left; left; exact ⟨le_refl _, by omega⟩
      · left; right; exact ⟨le_refl _, by omega⟩
      · right; exact ⟨le_refl _, by omega⟩
  have hspan2_mem : ∀ z : ℕ, z < 32 →
      (sm.testBit z = true ↔ z = w1 ∨ z = w2 ∨ z = w1 ^^^ w2) := fun z _ ↦ by
    rw [hsm_eq, spanMask2_def]
    simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, one_testBit_eq_true]
    constructor
    · rintro ((h | h) | h)
      · rcases h with ⟨hle, heq⟩; left; omega
      · rcases h with ⟨hle, heq⟩; right; left; omega
      · rcases h with ⟨hle, heq⟩; right; right; omega
    · rintro (rfl | rfl | rfl)
      · left; left; exact ⟨le_refl _, by omega⟩
      · left; right; exact ⟨le_refl _, by omega⟩
      · right; exact ⟨le_refl _, by omega⟩
  have ha_S : natToVec 5 a ∈ S := by
    by_cases hle : n0 ≤ n1
    · have : a = n0 := Nat.min_eq_left hle
      rw [this, natToVec_vecToNat]; exact (B 0).2
    · have : a = n1 := Nat.min_eq_right (Nat.le_of_not_le hle)
      rw [this, natToVec_vecToNat]; exact (B 1).2
  have hb_S : natToVec 5 b ∈ S := by
    by_cases hle : n0 ≤ n1
    · have : b = n1 := Nat.max_eq_right hle
      rw [this, natToVec_vecToNat]; exact (B 1).2
    · have : b = n0 := Nat.max_eq_left (Nat.le_of_not_le hle)
      rw [this, natToVec_vecToNat]; exact (B 0).2
  have hcardS : ∀ z : ℕ, z < 32 →
      ((spanMask2 a b).testBit z = true ↔ z ≠ 0 ∧ natToVec 5 z ∈ S) := by
    classical
    let T1 : Finset ℕ := (Finset.range 32).filter (fun z ↦ (spanMask2 a b).testBit z = true)
    let T2 : Finset ℕ := (Finset.range 32).filter (fun z ↦ z ≠ 0 ∧ natToVec 5 z ∈ S)
    have hT1_sub : T1 ⊆ T2 := fun z hz ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [hspan_mem z hz.1] at hz
      rcases hz.2 with rfl | rfl | rfl
      · exact ⟨by omega, ha_S⟩
      · exact ⟨by omega, hb_S⟩
      · exact ⟨xor_ne_zero_of_ne (by omega), by
          rw [natToVec_xor (by omega) (by omega)]
          exact S.add_mem ha_S hb_S⟩
    have hT1_card : T1.card = 3 := by
      have hT1_eq : T1 = {a, b, a ^^^ b} := by
        ext z
        simp only [T1, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hz32, hzbit⟩; exact (hspan_mem z hz32).mp hzbit
        · rintro (rfl | rfl | rfl)
          · exact ⟨by omega, (hspan_mem a (by omega)).mpr (Or.inl rfl)⟩
          · exact ⟨by omega, (hspan_mem b (by omega)).mpr (Or.inr (Or.inl rfl))⟩
          · have hx32 : a ^^^ b < 32 := Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)
            exact ⟨hx32, (hspan_mem (a ^^^ b) hx32).mpr (Or.inr (Or.inr rfl))⟩
      have hne_ab : a ≠ b := by omega
      have hne_ax : a ≠ a ^^^ b := (xor_ne_left (by omega)).symm
      have hne_bx : b ≠ a ^^^ b := (xor_ne_right (by omega)).symm
      have hna1 : a ∉ ({b, a ^^^ b} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h ↦ h.elim hne_ab hne_ax
      have hna2 : b ∉ ({a ^^^ b} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        exact hne_bx
      rw [hT1_eq, Finset.card_insert_of_notMem hna1, Finset.card_insert_of_notMem hna2,
        Finset.card_singleton]
    have hT2_card : T2.card = 3 := by
      have hbij : (insert (0 : ℕ) T2).card = (Finset.univ.filter (· ∈ S)).card := by
        refine Finset.card_bij (fun z _ ↦ natToVec 5 z) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_insert, T2, Finset.mem_filter, Finset.mem_range,
            Finset.mem_univ, true_and] at hz ⊢
          rcases hz with rfl | ⟨_, _, hzS⟩
          · rw [natToVec_zero]; exact S.zero_mem
          · exact hzS
        · intro z₁ hz₁ z₂ hz₂ heq
          have hz1' : z₁ < 32 := by
            simp only [Finset.mem_insert, T2, Finset.mem_filter, Finset.mem_range] at hz₁
            rcases hz₁ with rfl | ⟨h, _⟩ <;> omega
          have hz2' : z₂ < 32 := by
            simp only [Finset.mem_insert, T2, Finset.mem_filter, Finset.mem_range] at hz₂
            rcases hz₂ with rfl | ⟨h, _⟩ <;> omega
          have h2 := congrArg vecToNat heq
          rwa [vecToNat_natToVec hz1', vecToNat_natToVec hz2'] at h2
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨vecToNat v, ?_, natToVec_vecToNat v⟩
          simp only [Finset.mem_insert, T2, Finset.mem_filter, Finset.mem_range]
          by_cases hv0 : vecToNat v = 0
          · left; exact hv0
          · right; exact ⟨vecToNat_lt v, hv0, by rwa [natToVec_vecToNat]⟩
      have hnot0 : (0 : ℕ) ∉ T2 := by simp [T2]
      rw [Finset.card_insert_of_notMem hnot0, finrank_zmod2_subspace_card S, hS] at hbij
      omega
    have hEq := Finset.eq_of_subset_of_card_le hT1_sub (by rw [hT1_card, hT2_card])
    intro z hz
    have hmem := Finset.ext_iff.mp hEq z
    simp only [T1, T2, Finset.mem_filter, Finset.mem_range, hz, true_and] at hmem
    exact hmem
  have hsm_all : ∀ z : ℕ, z < 32 → (sm.testBit z = true ↔ z ≠ 0 ∧ natToVec 5 z ∈ S) := by
    intro z hz
    have hsb : spanMask2 a b = sm := hbeq
    rw [← hsb]
    exact hcardS z hz
  have hw1_S : natToVec 5 w1 ∈ S :=
    ((hsm_all w1 hw1_lt).mp ((hspan2_mem w1 hw1_lt).mpr (Or.inl rfl))).2
  have hw2_S : natToVec 5 w2 ∈ S :=
    ((hsm_all w2 hw2_lt).mp ((hspan2_mem w2 hw2_lt).mpr (Or.inr (Or.inl rfl)))).2
  exact ⟨w1, w2, sm, hmem, hw1_S, hw2_S, hsm_all⟩

lemma exists_three_basis_of_finrank_three (S : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hS : Module.finrank (ZMod 2) S = 3) :
    ∃ p0 p1 p2 q0 q1 w1 w2 w3 sm : ℕ,
      (p0, p1, p2, q0, q1, w1, w2, w3, sm) ∈ sub3List ∧
      natToVec 5 w1 ∈ S ∧ natToVec 5 w2 ∈ S ∧ natToVec 5 w3 ∈ S ∧
      ∀ w, w < 32 → (sm.testBit w = true ↔ w ≠ 0 ∧ natToVec 5 w ∈ S) := by
  let B := Module.finBasisOfFinrankEq (ZMod 2) S hS
  let v0 : Fin 5 → ZMod 2 := (B 0).1
  let v1 : Fin 5 → ZMod 2 := (B 1).1
  let v2 : Fin 5 → ZMod 2 := (B 2).1
  have hv_ne0 : ∀ i : Fin 3, (B i).1 ≠ 0 := fun i h ↦ B.ne_zero i (Subtype.ext h)
  have hv_inj : ∀ i j : Fin 3, i ≠ j → (B i).1 ≠ (B j).1 := fun i j hij h ↦
    hij (B.injective (Subtype.ext h))
  have hv_lin : v0 + v1 + v2 ≠ 0 := by
    intro h
    have hsum : (∑ i : Fin 3, (1 : ZMod 2) • B i) = 0 := by
      rw [Fin.sum_univ_three]
      ext j
      simp only [one_smul, Submodule.coe_add, Submodule.coe_zero]
      exact congrFun h j
    have hcoeff := (Fintype.linearIndependent_iff.mp B.linearIndependent) (fun _ ↦ 1) hsum 0
    exact absurd hcoeff (by decide)
  set n0 := vecToNat v0
  set n1 := vecToNat v1
  set n2 := vecToNat v2
  have hn_lt : n0 < 32 ∧ n1 < 32 ∧ n2 < 32 := ⟨vecToNat_lt v0, vecToNat_lt v1, vecToNat_lt v2⟩
  have hn_pos : 0 < n0 ∧ 0 < n1 ∧ 0 < n2 :=
    ⟨Nat.pos_of_ne_zero fun h ↦ hv_ne0 0 ((vecToNat_eq_zero_iff v0).mp h),
     Nat.pos_of_ne_zero fun h ↦ hv_ne0 1 ((vecToNat_eq_zero_iff v1).mp h),
     Nat.pos_of_ne_zero fun h ↦ hv_ne0 2 ((vecToNat_eq_zero_iff v2).mp h)⟩
  have hn_ne : n0 ≠ n1 ∧ n0 ≠ n2 ∧ n1 ≠ n2 :=
    ⟨fun h ↦ hv_inj 0 1 (by decide) (vecToNat_injective h),
     fun h ↦ hv_inj 0 2 (by decide) (vecToNat_injective h),
     fun h ↦ hv_inj 1 2 (by decide) (vecToNat_injective h)⟩
  have hnxor : (n0 ^^^ n1 ^^^ n2) ≠ 0 := fun h ↦ by
    apply hv_lin
    apply vecToNat_injective
    rw [vecToNat_add, vecToNat_add, vecToNat_zero]; exact h
  have hsorted3 : ∃ a b c : ℕ, a < b ∧ b < c ∧
      (a = n0 ∨ a = n1 ∨ a = n2) ∧ (b = n0 ∨ b = n1 ∨ b = n2) ∧
      (c = n0 ∨ c = n1 ∨ c = n2) ∧ a ^^^ b ^^^ c = n0 ^^^ n1 ^^^ n2 := by
    by_cases h01 : n0 < n1
    · by_cases h12 : n1 < n2
      · exact ⟨n0, n1, n2, h01, h12, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), rfl⟩
      · have h21 : n2 < n1 := by omega
        by_cases h02 : n0 < n2
        · exact ⟨n0, n2, n1, h02, h21, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
            by ac_rfl⟩
        · exact ⟨n2, n0, n1, by omega, h01, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl),
            by ac_rfl⟩
    · have h10 : n1 < n0 := by omega
      by_cases h02 : n0 < n2
      · exact ⟨n1, n0, n2, h10, h02, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl),
          by ac_rfl⟩
      · have h20 : n2 < n0 := by omega
        by_cases h12 : n1 < n2
        · exact ⟨n1, n2, n0, h12, h20, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl,
            by ac_rfl⟩
        · exact ⟨n2, n1, n0, by omega, h10, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl,
            by ac_rfl⟩
  obtain ⟨a, b, c, hab_lt, hbc_lt, ha_mem, hb_mem, hc_mem, habc_xor3⟩ := hsorted3
  have ha_lt : a < 32 := by rcases ha_mem with rfl | rfl | rfl <;> omega
  have hb_lt : b < 32 := by rcases hb_mem with rfl | rfl | rfl <;> omega
  have hc_lt : c < 32 := by rcases hc_mem with rfl | rfl | rfl <;> omega
  have habc_lt : a < 32 ∧ b < 32 ∧ c < 32 := ⟨ha_lt, hb_lt, hc_lt⟩
  have ha_pos : 0 < a := by rcases ha_mem with rfl | rfl | rfl <;> omega
  have habc_pos : 0 < a ∧ c < 32 := ⟨ha_pos, hc_lt⟩
  have habc_xor : a ^^^ b ≠ c := by
    intro h
    apply hnxor
    rw [← habc_xor3, h, Nat.xor_self]
  have htree : sub3Tree.mem (spanMask3 a b c) = true := by
    have h1 := allNat_iff.mp subspace_and_dim12_plus_ok.2.1 (c - 1) (by omega)
    have h2 := allNat_iff.mp h1 (b - 1) (by omega)
    have h3 := allNat_iff.mp h2 (a - 1) (by omega)
    simpa [show c - 1 + 1 = c by omega, show b - 1 + 1 = b by omega,
      show a - 1 + 1 = a by omega, beq_false_of_ne habc_xor] using h3
  obtain ⟨⟨p0, p1, p2, q0, q1, w1, w2, w3, sm⟩, hmem, hsm_eq⟩ :=
    (sub3Tree_mem_iff (spanMask3 a b c)).mp htree
  dsimp only at hsm_eq
  have hok := (List.all_eq_true.mp subspace_and_dim12_plus_ok.2.2.2.2.2.2.1)
    (p0, p1, p2, q0, q1, w1, w2, w3, sm) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hsm_w : sm = spanMask3 w1 w2 w3 := hok.1.1.2
  have hw3_lt : w3 < 32 := decide_eq_true_eq.mp hok.1.1.1.2
  have hw2_lt : w2 < 32 := decide_eq_true_eq.mp hok.1.1.1.1.2
  have hw1_lt : w1 < 32 := decide_eq_true_eq.mp hok.1.1.1.1.1.2
  have hspan_mem : ∀ z : ℕ, ((spanMask3 a b c).testBit z = true ↔
      z = a ∨ z = b ∨ z = c ∨ z = a ^^^ b ∨ z = a ^^^ c ∨ z = b ^^^ c ∨
        z = a ^^^ b ^^^ c) := fun z ↦ by
    rw [spanMask3_def]
    simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, one_testBit_eq_true]
    constructor
    · rintro ((((((h | h) | h) | h) | h) | h) | h)
      · rcases h with ⟨hle, heq⟩; exact Or.inl (by omega)
      · rcases h with ⟨hle, heq⟩; exact Or.inr (Or.inl (by omega))
      · rcases h with ⟨hle, heq⟩; exact Or.inr (Or.inr (Or.inl (by omega)))
      · rcases h with ⟨hle, heq⟩; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · rcases h with ⟨hle, heq⟩; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · rcases h with ⟨hle, heq⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      · rcases h with ⟨hle, heq⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [le_refl, tsub_self, and_self, true_or, or_true]
  have hspanW_mem : ∀ z : ℕ, (sm.testBit z = true ↔
      z = w1 ∨ z = w2 ∨ z = w3 ∨ z = w1 ^^^ w2 ∨ z = w1 ^^^ w3 ∨ z = w2 ^^^ w3 ∨
        z = w1 ^^^ w2 ^^^ w3) := fun z ↦ by
    rw [hsm_w, spanMask3_def]
    simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, one_testBit_eq_true]
    constructor
    · rintro ((((((h | h) | h) | h) | h) | h) | h)
      · rcases h with ⟨hle, heq⟩; exact Or.inl (by omega)
      · rcases h with ⟨hle, heq⟩; exact Or.inr (Or.inl (by omega))
      · rcases h with ⟨hle, heq⟩; exact Or.inr (Or.inr (Or.inl (by omega)))
      · rcases h with ⟨hle, heq⟩; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · rcases h with ⟨hle, heq⟩; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · rcases h with ⟨hle, heq⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      · rcases h with ⟨hle, heq⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [le_refl, tsub_self, and_self, true_or, or_true]
  have ha_S : natToVec 5 a ∈ S := by
    rcases ha_mem with rfl | rfl | rfl <;> rw [natToVec_vecToNat]
    exacts [(B 0).2, (B 1).2, (B 2).2]
  have hb_S : natToVec 5 b ∈ S := by
    rcases hb_mem with rfl | rfl | rfl <;> rw [natToVec_vecToNat]
    exacts [(B 0).2, (B 1).2, (B 2).2]
  have hc_S : natToVec 5 c ∈ S := by
    rcases hc_mem with rfl | rfl | rfl <;> rw [natToVec_vecToNat]
    exacts [(B 0).2, (B 1).2, (B 2).2]
  have hsm_all : ∀ w, w < 32 → (sm.testBit w = true ↔ w ≠ 0 ∧ natToVec 5 w ∈ S) := by
    classical
    let T1 : Finset ℕ := (Finset.range 32).filter (fun z ↦ (spanMask3 a b c).testBit z = true)
    let T2 : Finset ℕ := (Finset.range 32).filter (fun z ↦ z ≠ 0 ∧ natToVec 5 z ∈ S)
    have hT1_sub : T1 ⊆ T2 := fun z hz ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [hspan_mem z] at hz
      have habc_ne0 : (a ^^^ b ^^^ c) ≠ 0 := by rw [habc_xor3]; exact hnxor
      have hxor_ne : ∀ x y : ℕ, x < 32 → y < 32 → 0 < x → 0 < y → x ≠ y → (x ^^^ y) ≠ 0 :=
        fun x y _ _ _ _ hxy h0 ↦ hxy (by
          have := congrArg (· ^^^ y) h0
          simpa [Nat.xor_assoc, Nat.xor_self] using this)
      rcases hz.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, ha_S⟩
      · exact ⟨by omega, hb_S⟩
      · exact ⟨by omega, hc_S⟩
      · exact ⟨hxor_ne a b habc_lt.1 habc_lt.2.1 (by omega) (by omega) (by omega), by
          rw [natToVec_xor habc_lt.1 habc_lt.2.1]; exact S.add_mem ha_S hb_S⟩
      · exact ⟨hxor_ne a c habc_lt.1 habc_lt.2.2 (by omega) (by omega) (by omega), by
          rw [natToVec_xor habc_lt.1 habc_lt.2.2]; exact S.add_mem ha_S hc_S⟩
      · exact ⟨hxor_ne b c habc_lt.2.1 habc_lt.2.2 (by omega) (by omega) (by omega), by
          rw [natToVec_xor habc_lt.2.1 habc_lt.2.2]; exact S.add_mem hb_S hc_S⟩
      · exact ⟨habc_ne0, by
          rw [natToVec_xor (Nat.xor_lt_two_pow habc_lt.1 habc_lt.2.1) habc_lt.2.2,
            natToVec_xor habc_lt.1 habc_lt.2.1]
          exact S.add_mem (S.add_mem ha_S hb_S) hc_S⟩
    have hbij_7 :
        let comb (m : ℕ) : ℕ :=
          (if (m &&& 1) != 0 then a else 0) ^^^
          (if (m &&& 2) != 0 then b else 0) ^^^
          (if (m &&& 4) != 0 then c else 0)
        (Finset.Ico 1 8).card ≤ T1.card := by
      intro comb
      have hinj : ∀ m₁ ∈ Finset.Ico 1 8, ∀ m₂ ∈ Finset.Ico 1 8,
          comb m₁ = comb m₂ → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hxor0 : comb m₁ ^^^ comb m₂ = 0 := by rw [heq, Nat.xor_self]
        rw [Finset.mem_Ico] at hm₁ hm₂
        have : ∀ m, 1 ≤ m → m < 8 → comb m ≠ 0 := by
          intro m hm1 hm2
          interval_cases m <;> dsimp only [comb]
          · simp; omega
          · simp; omega
          · simp only [Nat.and_one_is_mod, Nat.reduceMod, Nat.reduceBNe, ↓reduceIte,
              Nat.reduceAnd, bne_self_eq_false, Bool.false_eq_true, Nat.xor_zero, ne_eq]
            exact xor_ne_zero_of_ne (by omega)
          · simp; omega
          · simp only [Nat.and_one_is_mod, Nat.reduceMod, Nat.reduceBNe, ↓reduceIte,
              Nat.reduceAnd, bne_self_eq_false, Bool.false_eq_true, Nat.xor_zero, ne_eq]
            exact xor_ne_zero_of_ne (by omega)
          · simp only [Nat.and_one_is_mod, Nat.reduceMod, bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte, Nat.reduceAnd, Nat.reduceBNe, Nat.zero_xor, ne_eq]
            exact xor_ne_zero_of_ne (by omega)
          · simp only [Nat.and_one_is_mod, Nat.reduceMod, Nat.reduceBNe, ↓reduceIte,
              Nat.reduceAnd, ne_eq]
            rw [habc_xor3]; exact hnxor
        by_contra hne
        have hmx_lt : (m₁ ^^^ m₂) < 8 := Nat.xor_lt_two_pow (n := 3) hm₁.2 hm₂.2
        have hmx_ne : (m₁ ^^^ m₂) ≠ 0 := fun h ↦ hne (by
          have := congrArg (· ^^^ m₂) h; simpa [Nat.xor_assoc] using this)
        apply this (m₁ ^^^ m₂) (Nat.pos_of_ne_zero hmx_ne) hmx_lt
        have hbit_ite : ∀ (b1 b2 : Bool) (x : ℕ),
            (if (b1 != b2) then x else 0) =
              (if b1 then x else 0) ^^^ (if b2 then x else 0) := fun b1 b2 x ↦ by
          cases b1 <;> cases b2 <;> simp
        have hx1 : ((m₁ ^^^ m₂) &&& 1 != 0) = ((m₁ &&& 1 != 0) != (m₂ &&& 1 != 0)) := by
          have : ∀ x y : Fin 8,
              ((x.1 ^^^ y.1) &&& 1 != 0) = ((x.1 &&& 1 != 0) != (y.1 &&& 1 != 0)) := by decide
          exact this ⟨m₁, hm₁.2⟩ ⟨m₂, hm₂.2⟩
        have hx2 : ((m₁ ^^^ m₂) &&& 2 != 0) = ((m₁ &&& 2 != 0) != (m₂ &&& 2 != 0)) := by
          have : ∀ x y : Fin 8,
              ((x.1 ^^^ y.1) &&& 2 != 0) = ((x.1 &&& 2 != 0) != (y.1 &&& 2 != 0)) := by decide
          exact this ⟨m₁, hm₁.2⟩ ⟨m₂, hm₂.2⟩
        have hx4 : ((m₁ ^^^ m₂) &&& 4 != 0) = ((m₁ &&& 4 != 0) != (m₂ &&& 4 != 0)) := by
          have : ∀ x y : Fin 8,
              ((x.1 ^^^ y.1) &&& 4 != 0) = ((x.1 &&& 4 != 0) != (y.1 &&& 4 != 0)) := by decide
          exact this ⟨m₁, hm₁.2⟩ ⟨m₂, hm₂.2⟩
        have hcomb_eq : comb (m₁ ^^^ m₂) = comb m₁ ^^^ comb m₂ := by
          dsimp only [comb]
          rw [hx1, hx2, hx4, hbit_ite, hbit_ite, hbit_ite]
          ac_rfl
        rw [hcomb_eq, hxor0]
      refine Finset.card_le_card_of_injOn comb ?_ hinj
      intro m hm
      rw [Finset.mem_coe, Finset.mem_Ico] at hm
      rcases hm with ⟨hmge, hmlt⟩
      have hcomb_lt : comb m < 32 := by
        dsimp only [comb]
        exact Nat.xor_lt_two_pow (n := 5)
          (Nat.xor_lt_two_pow (n := 5) (by split_ifs <;> omega) (by split_ifs <;> omega))
          (by split_ifs <;> omega)
      have hcomb_bit : (spanMask3 a b c).testBit (comb m) = true := by
        rw [hspan_mem]; interval_cases m <;> dsimp only [comb] <;> simp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcomb_lt, hcomb_bit⟩)
    have hT2_card : T2.card = 7 := by
      have hbij : (insert (0 : ℕ) T2).card = (Finset.univ.filter (· ∈ S)).card := by
        refine Finset.card_bij (fun z _ ↦ natToVec 5 z) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_insert, T2, Finset.mem_filter, Finset.mem_range,
            Finset.mem_univ, true_and] at hz ⊢
          rcases hz with rfl | ⟨_, _, hzS⟩
          · rw [natToVec_zero]; exact S.zero_mem
          · exact hzS
        · intro z₁ hz₁ z₂ hz₂ heq
          have hz1' : z₁ < 32 := by
            simp only [Finset.mem_insert, T2, Finset.mem_filter, Finset.mem_range] at hz₁
            rcases hz₁ with rfl | ⟨h, _⟩ <;> omega
          have hz2' : z₂ < 32 := by
            simp only [Finset.mem_insert, T2, Finset.mem_filter, Finset.mem_range] at hz₂
            rcases hz₂ with rfl | ⟨h, _⟩ <;> omega
          have h2 := congrArg vecToNat heq
          rwa [vecToNat_natToVec hz1', vecToNat_natToVec hz2'] at h2
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨vecToNat v, ?_, natToVec_vecToNat v⟩
          simp only [Finset.mem_insert, T2, Finset.mem_filter, Finset.mem_range]
          by_cases hv0 : vecToNat v = 0
          · left; exact hv0
          · right; exact ⟨vecToNat_lt v, hv0, by rwa [natToVec_vecToNat]⟩
      have hnot0 : (0 : ℕ) ∉ T2 := by simp [T2]
      rw [Finset.card_insert_of_notMem hnot0, finrank_zmod2_subspace_card S, hS] at hbij
      omega
    have hEq := Finset.eq_of_subset_of_card_le hT1_sub (by
      have hic : (Finset.Ico 1 8).card = 7 := by simp
      omega)
    intro w hw
    have hmem := Finset.ext_iff.mp hEq w
    simpa [T1, T2, hw, ← hsm_eq] using hmem
  have hw1_S : natToVec 5 w1 ∈ S :=
    ((hsm_all w1 hw1_lt).mp ((hspanW_mem w1).mpr (Or.inl rfl))).2
  have hw2_S : natToVec 5 w2 ∈ S :=
    ((hsm_all w2 hw2_lt).mp ((hspanW_mem w2).mpr (Or.inr (Or.inl rfl)))).2
  have hw3_S : natToVec 5 w3 ∈ S :=
    ((hsm_all w3 hw3_lt).mp ((hspanW_mem w3).mpr (Or.inr (Or.inr (Or.inl rfl))))).2
  exact ⟨p0, p1, p2, q0, q1, w1, w2, w3, sm, hmem, hw1_S, hw2_S, hw3_S, hsm_all⟩

lemma exists_perp_of_dim2 (W : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hdim : Module.finrank (ZMod 2) ↥(W ⊓ subU0) = 2) :
    ∃ perp : Fin 3 → ZMod 2, perp ≠ 0 ∧
      ∀ x : Fin 3 → ZMod 2, split35.symm (x, 0) ∈ W ↔ dotProduct perp x = 0 := by
  let Sx : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (W ⊓ subU0).map projX
  have hinj : Function.Injective (projX.domRestrict (W ⊓ subU0)) := by
    intro ⟨u, huW, huU⟩ ⟨v, hvW, hvU⟩ huv
    ext i
    have hx : (split35 u).1 = (split35 v).1 := huv
    have hw : (split35 u).2 = (split35 v).2 := by
      change projW u = projW v
      rw [LinearMap.mem_ker.mp huU, LinearMap.mem_ker.mp hvU]
    have hsp : split35 u = split35 v := Prod.ext hx hw
    exact congrFun (split35.injective hsp) i
  have hfr_Sx : Module.finrank (ZMod 2) Sx = 2 := by
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 : LinearMap.range (projX.domRestrict (W ⊓ subU0)) = Sx := by
      ext x
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Sx, Submodule.mem_map,
        Subtype.exists]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
    rw [h2] at h1
    rw [h1, hdim]
  obtain ⟨perp, hperp0, hiff⟩ := eq_ker_dotProduct_of_finrank_sub_one (by omega) Sx hfr_Sx
  refine ⟨perp, hperp0, fun x ↦ ?_⟩
  rw [← hiff x]
  simp only [Sx, Submodule.mem_map, Submodule.mem_inf]
  constructor
  · intro hx
    refine ⟨split35.symm (x, 0), ⟨hx, (mem_subU0_iff _).mpr ⟨x, rfl⟩⟩, ?_⟩
    exact congrArg Prod.fst (split35.apply_symm_apply (x, 0))
  · rintro ⟨z, ⟨hzW, hzU⟩, hz_eq⟩
    obtain ⟨x', rfl⟩ := (mem_subU0_iff z).mp hzU
    have hfst : projX (split35.symm (x', 0)) = x' :=
      congrArg Prod.fst (split35.apply_symm_apply (x', 0))
    rw [hfst] at hz_eq
    subst hz_eq
    exact hzW

lemma subU0_le_and_w0_of_dim3 (W : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = 4)
    (hdim : Module.finrank (ZMod 2) ↥(W ⊓ subU0) = 3) :
    subU0 ≤ W ∧
      ∃ w0 : Fin 5 → ZMod 2, w0 ≠ 0 ∧ split35.symm (0, w0) ∈ W := by
  have hEq : W ⊓ subU0 = subU0 :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hdim, subU0_finrank])
  have hsubU0_le : subU0 ≤ W := by rw [← hEq]; exact inf_le_left
  have hfr_proj : Module.finrank (ZMod 2) (W.map projW) = 1 := by
    have h := finrank_map_projW_add_finrank_inf_subU0 W hW
    omega
  have hnt : Nontrivial ↥(W.map projW) :=
    (Module.finrank_pos_iff (R := ZMod 2) (M := ↥(W.map projW))).mp (by omega)
  obtain ⟨⟨w0, hw0_mem⟩, hw0_ne⟩ := exists_ne (0 : W.map projW)
  have hw0_ne0 : w0 ≠ 0 := fun h ↦ hw0_ne (Subtype.ext h)
  obtain ⟨v, hvW, hv_eq⟩ := Submodule.mem_map.mp hw0_mem
  have hv_sp : v = split35.symm ((split35 v).1, w0) := by
    conv_lhs => rw [← split35.symm_apply_apply v]
    change split35.symm ((split35 v).1, projW v) = _
    rw [hv_eq]
  have hx_mem : split35.symm ((split35 v).1, 0) ∈ W :=
    hsubU0_le ((mem_subU0_iff _).mpr ⟨_, rfl⟩)
  have hdiff : v - split35.symm ((split35 v).1, 0) = split35.symm (0, w0) := by
    conv_lhs => rw [hv_sp, ← map_sub]
    simp
  refine ⟨hsubU0_le, w0, hw0_ne0, ?_⟩
  rw [← hdiff]
  exact W.sub_mem hvW hx_mem

lemma dim3_unique_in_ps {N : ℕ}
    (E : Fin N → Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hdisj : ∀ i j, i ≠ j → E i ⊓ E j = ⊥)
    (A : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2))
    {i j : Fin N}
    (hi : Module.finrank (ZMod 2) ↥((E i).comap A.toLinearMap ⊓ subU0) = 3)
    (hj : Module.finrank (ZMod 2) ↥((E j).comap A.toLinearMap ⊓ subU0) = 3) :
    i = j := by
  by_contra hij
  have hiEq : (E i).comap A.toLinearMap ⊓ subU0 = subU0 :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hi, subU0_finrank])
  have hjEq : (E j).comap A.toLinearMap ⊓ subU0 = subU0 :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hj, subU0_finrank])
  have hU_le_i : subU0 ≤ (E i).comap A.toLinearMap := by rw [← hiEq]; exact inf_le_left
  have hU_le_j : subU0 ≤ (E j).comap A.toLinearMap := by rw [← hjEq]; exact inf_le_left
  have hnt : Nontrivial subU0 := Module.finrank_pos_iff.mp (by rw [subU0_finrank]; omega)
  obtain ⟨⟨v, hvU⟩, hv_ne⟩ := exists_ne (0 : subU0)
  have hvi : A v ∈ E i := hU_le_i hvU
  have hvj : A v ∈ E j := hU_le_j hvU
  have hbot : A v ∈ E i ⊓ E j := ⟨hvi, hvj⟩
  rw [hdisj i j hij, Submodule.mem_bot] at hbot
  exact hv_ne (Subtype.ext (A.injective (by simpa using hbot)))

end SubspaceBridges

end Papers.arxiv_2310_10162
