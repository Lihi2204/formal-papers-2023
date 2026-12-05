module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirpa Garg, Sartaj Ul Hasan, Pantelimon
   Stanica, "The differential properties of certain permutation polynomials over finite fields",
   arXiv:2310.20205 (v1), https://arxiv.org/abs/2310.20205, DOI:
   https://doi.org/10.1142/S012905412550008X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20205.HalfSubfieldPowerOneGeneral

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Example 3.2 over $\mathbb{F}_{2^6}$ for Family 1 (`permPolyT1`)

Formalizes the concrete Example 3.2 computation from Garg, Hasan, and Stănică
(`arXiv:2310.20205`), under standard Lean axioms:

* `Papers.arxiv_2310_20205.irred_charTwo_six`: irreducibility of
  $X^6 + X^4 + X^3 + X + 1 \in \mathbb{F}_2[X]$.
* `Papers.arxiv_2310_20205.example_3_2_galoisField_two_six`: Example 3.2 over
  `GaloisField 2 6` (primitive root $g$ of order $63$, Part 1 at $\delta = g^{54}$, Part 2 at
  $\delta = g^{43}$ including ${}_{g^{20}}\Delta_F = 4$).

## Source correspondence
* Example 3.2 (lines 603–607) in `main.tex`.
-/

public section

namespace Papers.arxiv_2310_20205

open Finset Polynomial FiniteField

private lemma gf64_charP_two (K : Type*) [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2).mp (ZMod.charP 2)

private lemma gf64_finrank_zmod_two {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k : ℕ} (hcard : Nat.card K = 2 ^ k) : Module.finrank (ZMod 2) K = k :=
  Nat.pow_right_injective (by norm_num : 1 < 2) <| by
    have h := (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)).symm.trans hcard
    rwa [Nat.card_zmod] at h

private lemma gf64_natCard_frob_two_mul {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) :
    Nat.card (IntermediateField.frobeniusPow (ZMod 2) K m) = 2 ^ m := by
  rw [IntermediateField.natCard_frobeniusPow_of_dvd
    ⟨2, by rw [gf64_finrank_zmod_two hcard, mul_comm]⟩, Nat.card_zmod]

private lemma gf64_pow_two_pow_card {K : Type*} [Field K] [Finite K] {k : ℕ}
    (hcard : Nat.card K = 2 ^ k) (y : K) : y ^ (2 ^ k) = y := by
  let _ := Fintype.ofFinite K; rw [← hcard, Nat.card_eq_fintype_card]; exact pow_card y

/-! ### 1. Irreducibility of $X^6 + X^4 + X^3 + X + 1$ over $\mathbb{F}_2$ -/

private noncomputable def bitsToPoly : ℕ → (ZMod 2)[X]
  | 0 => 0
  | n + 1 => C (((n + 1) % 2 : ℕ) : ZMod 2) + X * bitsToPoly ((n + 1) / 2)
termination_by n => n
decreasing_by omega

private theorem coeff_bitsToPoly (n k : ℕ) :
    (bitsToPoly n).coeff k = if n.testBit k then 1 else 0 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero => rw [bitsToPoly, coeff_zero, Nat.zero_testBit]; rfl
    | succ m =>
      cases k with
      | zero =>
        rw [bitsToPoly, coeff_add, coeff_C_zero, mul_comm X, coeff_mul_X_zero, add_zero,
          Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h <;> simp [h]
      | succ j =>
        rw [bitsToPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, Nat.testBit_succ]
        exact ih ((m + 1) / 2) (by omega) j

private theorem bitsToPoly_inj {a b : ℕ} (h : bitsToPoly a = bitsToPoly b) : a = b := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  have hk := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff k) h
  rw [coeff_bitsToPoly, coeff_bitsToPoly] at hk
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all

private theorem bitsToPoly_ne_zero {n : ℕ} (hn : n ≠ 0) : bitsToPoly n ≠ 0 :=
  fun h0 ↦ hn (bitsToPoly_inj (h0.trans (by rw [bitsToPoly])))

private theorem bitsToPoly_xor (a b : ℕ) :
    bitsToPoly (a ^^^ b) = bitsToPoly a + bitsToPoly b := by
  ext k
  rw [coeff_add, coeff_bitsToPoly, coeff_bitsToPoly, coeff_bitsToPoly, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

private theorem bitsToPoly_shiftLeft (a k : ℕ) :
    bitsToPoly (a <<< k) = bitsToPoly a * X ^ k := by
  ext j
  rw [coeff_bitsToPoly, Nat.testBit_shiftLeft, coeff_mul_X_pow']
  by_cases hk : k ≤ j <;> simp [hk, coeff_bitsToPoly]

private theorem natDegree_bitsToPoly {n : ℕ} (hn : n ≠ 0) :
    (bitsToPoly n).natDegree = n.log2 := by
  have hle : (bitsToPoly n).natDegree ≤ n.log2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    have hk2 : n < 2 ^ k :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hk)
    simp [coeff_bitsToPoly, Nat.testBit_lt_two_pow hk2]
  have hcoeff : (bitsToPoly n).coeff n.log2 = 1 := by
    rw [coeff_bitsToPoly, Nat.testBit_log2 hn]; rfl
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))

private theorem monic_bitsToPoly {n : ℕ} (hn : n ≠ 0) : (bitsToPoly n).Monic := by
  rw [Monic, leadingCoeff, natDegree_bitsToPoly hn, coeff_bitsToPoly, Nat.testBit_log2 hn]; rfl

private def polyModStep (a b : ℕ) : ℕ :=
  if a = 0 ∨ a.log2 < b.log2 then a else a ^^^ (b <<< (a.log2 - b.log2))

private def polyModBitsLoop : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => polyModBitsLoop k (polyModStep a b) b

private def polyModBits (a b : ℕ) : ℕ :=
  polyModBitsLoop (a.log2 + 1) a b

private theorem polyModStep_mod {a b : ℕ} (hb : 2 ≤ b) :
    bitsToPoly (polyModStep a b) %ₘ bitsToPoly b = bitsToPoly a %ₘ bitsToPoly b := by
  by_cases hdone : a = 0 ∨ a.log2 < b.log2
  · rw [polyModStep, ite_eq_left_iff.mpr fun h ↦ absurd hdone h]
  · rw [polyModStep, ite_eq_right_iff.mpr fun h ↦ absurd h hdone]
    set s := a.log2 - b.log2
    have hb_monic : (bitsToPoly b).Monic := monic_bitsToPoly (by omega)
    have ha_eq : a = (a ^^^ (b <<< s)) ^^^ (b <<< s) := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    calc
      bitsToPoly (a ^^^ (b <<< s)) %ₘ bitsToPoly b
        = (bitsToPoly (a ^^^ (b <<< s)) + bitsToPoly b * X ^ s) %ₘ bitsToPoly b := by
          rw [Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_zero_iff_dvd hb_monic).mpr (dvd_mul_right _ _), add_zero]
      _ = bitsToPoly a %ₘ bitsToPoly b := by
          conv_rhs => rw [ha_eq, bitsToPoly_xor, bitsToPoly_shiftLeft]

private theorem polyModBitsLoop_mod (k a b : ℕ) (hb : 2 ≤ b) :
    bitsToPoly (polyModBitsLoop k a b) %ₘ bitsToPoly b = bitsToPoly a %ₘ bitsToPoly b := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [polyModBitsLoop, ih, polyModStep_mod hb]

private theorem polyModStep_lt {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hle : b.log2 ≤ a.log2) :
    a ^^^ (b <<< (a.log2 - b.log2)) < 2 ^ a.log2 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  set s := a.log2 - b.log2; rw [Nat.testBit_xor]
  rcases eq_or_lt_of_le hi with rfl | hgt
  · have hta : a.testBit a.log2 = true := Nat.testBit_log2 ha
    have htb : (b <<< s).testBit a.log2 = true := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
        show a.log2 - s = b.log2 by omega]
      exact Nat.testBit_log2 hb
    rw [hta, htb]; rfl
  · have ha_i : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) hgt))
    have hb_i : (b <<< s).testBit i = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases hsi : s ≤ i
      · have hb_gt : b < 2 ^ (i - s) :=
          Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
        simp [hsi, Nat.testBit_lt_two_pow hb_gt]
      · simp [hsi]
    rw [ha_i, hb_i]; rfl

private theorem polyModBitsLoop_bound (k a b : ℕ) (hb : 2 ≤ b)
    (ha : a = 0 ∨ a.log2 < b.log2 ∨ a < 2 ^ k) :
    polyModBitsLoop k a b = 0 ∨ (polyModBitsLoop k a b).log2 < b.log2 := by
  induction k generalizing a with
  | zero =>
    rw [polyModBitsLoop]
    rcases ha with rfl | hlt | hlt1
    · exact Or.inl rfl
    · exact Or.inr hlt
    · rw [pow_zero] at hlt1; exact Or.inl (by omega)
  | succ k ih =>
    rw [polyModBitsLoop]
    by_cases hdone : a = 0 ∨ a.log2 < b.log2
    · have hstep : polyModStep a b = a := by simp [polyModStep, hdone]
      rw [hstep]; exact ih a (hdone.imp_right Or.inl)
    · have ha0 : a ≠ 0 := fun h ↦ hdone (Or.inl h)
      have hle : b.log2 ≤ a.log2 := by
        rcases Nat.lt_or_ge a.log2 b.log2 with h | h
        · exact False.elim (hdone (Or.inr h))
        · exact h
      have hlt : a < 2 ^ (k + 1) := by
        rcases ha with h0 | hlog | hlt
        · exact False.elim (ha0 h0)
        · exact False.elim (hdone (Or.inr hlog))
        · exact hlt
      have halog_le : a.log2 ≤ k := Nat.lt_succ_iff.mp ((Nat.log2_lt ha0).mpr hlt)
      have hstep_eq : polyModStep a b = a ^^^ (b <<< (a.log2 - b.log2)) := by
        simp [polyModStep, hdone]
      have hstep_lt : polyModStep a b < 2 ^ k := by
        rw [hstep_eq]
        exact Nat.lt_of_lt_of_le (polyModStep_lt ha0 (by omega) hle)
          (Nat.pow_le_pow_right (by decide) halog_le)
      exact ih (polyModStep a b) (Or.inr (Or.inr hstep_lt))

private theorem bitsToPoly_polyModBits (a b : ℕ) (hb : 2 ≤ b) :
    bitsToPoly (polyModBits a b) = bitsToPoly a %ₘ bitsToPoly b := by
  have hb0 : b ≠ 0 := by omega
  have hb_monic : (bitsToPoly b).Monic := monic_bitsToPoly hb0
  have hmod := polyModBitsLoop_mod (a.log2 + 1) a b hb
  have hbound := polyModBitsLoop_bound (a.log2 + 1) a b hb (Or.inr (Or.inr Nat.lt_log2_self))
  change bitsToPoly (polyModBits a b) %ₘ bitsToPoly b = bitsToPoly a %ₘ bitsToPoly b at hmod
  change polyModBits a b = 0 ∨ (polyModBits a b).log2 < b.log2 at hbound
  rw [← hmod, (Polynomial.modByMonic_eq_self_iff hb_monic).mpr]
  rcases eq_or_ne (polyModBits a b) 0 with hr0 | hr_ne
  · rw [hr0, bitsToPoly, degree_zero, Polynomial.degree_eq_natDegree hb_monic.ne_zero]
    exact WithBot.bot_lt_coe _
  · have hrlog : (polyModBits a b).log2 < b.log2 := hbound.resolve_left hr_ne
    have hr_poly_ne : bitsToPoly (polyModBits a b) ≠ 0 := bitsToPoly_ne_zero hr_ne
    rw [Polynomial.degree_eq_natDegree hr_poly_ne,
      Polynomial.degree_eq_natDegree hb_monic.ne_zero, natDegree_bitsToPoly hr_ne,
      natDegree_bitsToPoly hb0]
    exact Nat.cast_lt.mpr hrlog

private theorem sum_pow_two_lt_and_testBit (c : ℕ → ℕ) (hc : ∀ i, c i < 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, c i * 2 ^ i) < 2 ^ n ∧
      ∀ k, (∑ i ∈ Finset.range n, c i * 2 ^ i).testBit k =
        (decide (k < n) && decide (c k = 1)) := by
  induction n with
  | zero => exact ⟨by simp, fun k ↦ by simp⟩
  | succ n ih =>
    rcases ih with ⟨hlt, htb⟩; rw [Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range n, c i * 2 ^ i
    rcases (show c n = 0 ∨ c n = 1 by have := hc n; omega) with h0 | h1
    · refine ⟨?_, fun k ↦ ?_⟩
      · rw [h0, zero_mul, add_zero]
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
      · rw [h0, zero_mul, add_zero, htb k]
        by_cases hk : k < n
        · simp [hk, Nat.lt_succ_of_lt hk]
        · by_cases hkn : k = n
          · subst hkn; simp [h0]
          · have hk1 : ¬ k < n + 1 := by omega
            simp [hk, hk1]
    · refine ⟨by rw [h1, one_mul, pow_succ', two_mul]; omega, fun k ↦ ?_⟩
      rw [h1, one_mul, ← Nat.or_two_pow_eq_add_of_lt hlt, Nat.testBit_or, Nat.testBit_two_pow,
        htb k]
      by_cases hkn : k = n
      · subst hkn; simp [h1]
      · have hk1 : k < n + 1 ↔ k < n := by omega
        simp [hk1, Ne.symm hkn]

/-- The primitive polynomial $X^6 + X^4 + X^3 + X + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irred_charTwo_six : Irreducible (X ^ 6 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  let f : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 3 + X + 1
  have hf_bits : bitsToPoly 91 = f := by
    have hbits : (91 : ℕ) = ((((1 <<< 6) ^^^ (1 <<< 4)) ^^^ (1 <<< 3)) ^^^ (1 <<< 1)) ^^^ 1 := by
      decide
    have h1 : bitsToPoly 1 = 1 := by simp [bitsToPoly]
    rw [hbits, bitsToPoly_xor, bitsToPoly_xor, bitsToPoly_xor, bitsToPoly_xor,
      bitsToPoly_shiftLeft, bitsToPoly_shiftLeft, bitsToPoly_shiftLeft, bitsToPoly_shiftLeft, h1,
      one_mul, one_mul, one_mul, one_mul, pow_one]
  have hf_monic : f.Monic := monic_bitsToPoly (by decide : 91 ≠ 0) |> fun h ↦ hf_bits ▸ h
  have hf_deg : f.natDegree = 6 := by
    rw [← hf_bits, natDegree_bitsToPoly (by decide : 91 ≠ 0)]; decide
  have hf1 : f ≠ 1 := fun h1 ↦ by
    have hdeg1 := congrArg Polynomial.natDegree h1; rw [hf_deg, natDegree_one] at hdeg1; omega
  rw [hf_monic.irreducible_iff_lt_natDegree_lt hf1, hf_deg]
  have hcheck : ∀ d : Fin 16, 2 ≤ d.1 → polyModBits 91 d.1 ≠ 0 := by decide
  intro q hq_monic hq_deg hdvd; rw [Finset.mem_Ioc] at hq_deg
  have hq_deg_le : q.natDegree ≤ 3 := by omega
  let c : ℕ → ℕ := fun i ↦ (q.coeff i).val
  have hc_lt : ∀ i, c i < 2 := fun i ↦ ZMod.val_lt (q.coeff i)
  let d : ℕ := ∑ i ∈ Finset.range 4, c i * 2 ^ i
  obtain ⟨hd_lt16, hd_test⟩ := sum_pow_two_lt_and_testBit c hc_lt 4
  have hd_lt : d < 16 := by simpa [d] using hd_lt16
  have hd_ge : 2 ≤ d := by
    have hmem : q.natDegree ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
    have hterm : c q.natDegree * 2 ^ q.natDegree ≤ d :=
      Finset.single_le_sum (f := fun i ↦ c i * 2 ^ i) (fun i _ ↦ Nat.zero_le _) hmem
    have hlead : q.coeff q.natDegree = 1 := hq_monic.leadingCoeff
    have hc_lead : c q.natDegree = 1 := by dsimp only [c]; rw [hlead]; decide
    have h2pow : 2 ≤ 2 ^ q.natDegree := Nat.le_self_pow (by omega : q.natDegree ≠ 0) 2
    rw [hc_lead, one_mul] at hterm; exact h2pow.trans hterm
  have hd_poly : bitsToPoly d = q := by
    ext k; rw [coeff_bitsToPoly]
    by_cases hk : k < 4
    · have htest : d.testBit k = decide (c k = 1) := by simpa [d, hk] using hd_test k
      rw [htest]
      have hqk_cast : ((c k : ℕ) : ZMod 2) = q.coeff k := by simp [c]
      rcases (show c k = 0 ∨ c k = 1 by have := hc_lt k; omega) with h0 | h1
      · have hq0 : q.coeff k = 0 := by rw [← hqk_cast, h0]; simp
        simp [h0, hq0]
      · have hq1 : q.coeff k = 1 := by rw [← hqk_cast, h1]; simp
        simp [h1, hq1]
    · have hk4 : 4 ≤ k := by omega
      have hdk : d < 2 ^ k :=
        lt_of_lt_of_le (show d < 2 ^ 4 from hd_lt) (Nat.pow_le_pow_right (by decide) hk4)
      rw [Nat.testBit_lt_two_pow hdk]
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k)]
  have hmod0 : f %ₘ q = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hq_monic).mpr hdvd
  rw [← hf_bits, ← hd_poly, ← bitsToPoly_polyModBits 91 d hd_ge] at hmod0
  exact hcheck ⟨d, hd_lt⟩ hd_ge (bitsToPoly_inj (hmod0.trans (by rw [bitsToPoly])))

/-! ### 2. Example 3.2 over $\mathbb{F}_{2^6}$ -/

private lemma gf64_gen_exists :
    ∃ g : GaloisField 2 6, g ^ 6 + g ^ 4 + g ^ 3 + g + 1 = 0 ∧
      ∀ q : (ZMod 2)[X], q ≠ 0 → q.natDegree < 6 → aeval g q ≠ 0 := by
  let f : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 3 + X + 1
  have hf_deg : f.natDegree = 6 := by dsimp only [f]; compute_degree!
  let _ : Fact (Irreducible f) := ⟨irred_charTwo_six⟩
  let L := AdjoinRoot f
  have hfin_L : Module.finrank (ZMod 2) L = 6 :=
    (AdjoinRoot.powerBasis irred_charTwo_six.ne_zero).finrank.trans hf_deg
  have hfin_K : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by decide)
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := L)
    (L := GaloisField 2 6) (by rw [hfin_L, hfin_K])
  let g : GaloisField 2 6 := ι (AdjoinRoot.root f)
  have hg_root : g ^ 6 + g ^ 4 + g ^ 3 + g + 1 = 0 := by
    simpa [f, g, map_add, map_pow, map_one] using congrArg ι (AdjoinRoot.eval₂_root f)
  refine ⟨g, hg_root, fun q hq0 hqdeg hqev ↦ ?_⟩
  have hmk : ι (AdjoinRoot.mk f q) = 0 := by
    have hcomp := Polynomial.aeval_algHom_apply ι (AdjoinRoot.root f) q
    rw [← AdjoinRoot.aeval_eq]
    change ι ((aeval (AdjoinRoot.root f)) q) = 0
    rw [← hcomp]; exact hqev
  have hdvd : f ∣ q := AdjoinRoot.mk_eq_zero.mp <| ι.injective (hmk.trans (map_zero ι).symm)
  have := Polynomial.natDegree_le_of_dvd hdvd hq0; omega

private lemma gf64_poly_table {g : GaloisField 2 6}
    (hg_root : g ^ 6 + g ^ 4 + g ^ 3 + g + 1 = 0) :
    g ^ 8 = g ^ 5 + g ^ 4 + g ^ 2 + g + 1 ∧
      g ^ 9 = g ^ 5 + g ^ 4 + g ^ 2 + 1 ∧
      g ^ 10 = g ^ 5 + g ^ 4 + 1 ∧
      g ^ 12 = g ^ 5 + g ^ 3 + 1 ∧
      g ^ 13 = g ^ 3 + 1 ∧
      g ^ 15 = g ^ 5 + g ^ 2 ∧
      g ^ 16 = g ^ 4 + g + 1 ∧
      g ^ 17 = g ^ 5 + g ^ 2 + g ∧
      g ^ 20 = g ^ 2 + g + 1 ∧
      g ^ 21 = g ^ 3 + g ^ 2 + g ∧
      g ^ 23 = g ^ 5 + g ^ 4 + g ^ 3 ∧
      g ^ 24 = g ^ 5 + g ^ 3 + g + 1 ∧
      g ^ 29 = g ^ 5 + g ^ 4 + g ^ 3 + g ^ 2 + 1 ∧
      g ^ 32 = g ^ 5 + g ^ 4 + g ∧
      g ^ 37 = g ^ 4 + g ^ 3 + g ^ 2 + g + 1 ∧
      g ^ 40 = g ^ 4 + g ^ 2 + 1 ∧
      g ^ 41 = g ^ 5 + g ^ 3 + g ∧
      g ^ 42 = g ^ 3 + g ^ 2 + g + 1 ∧
      g ^ 43 = g ^ 4 + g ^ 3 + g ^ 2 + g ∧
      g ^ 44 = g ^ 5 + g ^ 4 + g ^ 3 + g ^ 2 ∧
      g ^ 47 = g ^ 5 + g ^ 4 + g ^ 3 + g ∧
      g ^ 54 = g ^ 4 + g ^ 2 + g ∧
      g ^ 57 = g ^ 2 + g ∧
      g ^ 58 = g ^ 3 + g ^ 2 ∧
      g ^ 61 = g ^ 5 + g ^ 4 + g ^ 3 + g + 1 := by
  let _ : CharP (GaloisField 2 6) 2 := gf64_charP_two (GaloisField 2 6)
  have h2 : (2 : GaloisField 2 6) = 0 := CharTwo.two_eq_zero
  have hg6 : g ^ 6 = g ^ 4 + g ^ 3 + g + 1 := by
    linear_combination hg_root - (g ^ 4 + g ^ 3 + g + 1) * h2
  have hg8 : g ^ 8 = g ^ 5 + g ^ 4 + g ^ 2 + g + 1 := by
    linear_combination (g ^ 2 - 1) * hg_root - (g ^ 5 + g ^ 2) * h2
  have hg9 : g ^ 9 = g ^ 5 + g ^ 4 + g ^ 2 + 1 := by
    linear_combination (g ^ 3 - g - 1) * hg_root + g * h2
  have hg10 : g ^ 10 = g ^ 5 + g ^ 4 + 1 := by
    linear_combination (g ^ 4 - g ^ 2 - g + 1) * hg_root + (-g ^ 4 + g ^ 2 - 1) * h2
  have hg12 : g ^ 12 = g ^ 5 + g ^ 3 + 1 := by
    rw [show g ^ 12 = (g ^ 6) ^ 2 by ring, hg6]
    linear_combination (g ^ 2 + 2 * g) * hg_root + (-g ^ 5 + g ^ 4 - g ^ 2) * h2
  have hg13 : g ^ 13 = g ^ 3 + 1 := by
    rw [show g ^ 13 = g ^ 12 * g by ring, hg12]; linear_combination hg_root - (g ^ 3 + 1) * h2
  have hg15 : g ^ 15 = g ^ 5 + g ^ 2 := by
    rw [show g ^ 15 = g ^ 12 * g ^ 3 by ring, hg12]
    linear_combination g ^ 2 * hg_root - (g ^ 5 + g ^ 2) * h2
  have hg16 : g ^ 16 = g ^ 4 + g + 1 := by
    rw [show g ^ 16 = (g ^ 8) ^ 2 by ring, hg8]
    linear_combination (g ^ 4 + 2 * g ^ 3 - g + 2) * hg_root +
      (2 * g ^ 5 - g ^ 4 - g ^ 3 + 2 * g ^ 2 - 1) * h2
  have hg17 : g ^ 17 = g ^ 5 + g ^ 2 + g := by
    rw [show g ^ 17 = g ^ 15 * g ^ 2 by ring, hg15]
    linear_combination g * hg_root - (g ^ 5 + g ^ 2 + g) * h2
  have hg20 : g ^ 20 = g ^ 2 + g + 1 := by
    rw [show g ^ 20 = (g ^ 10) ^ 2 by ring, hg10]
    linear_combination (g ^ 4 + 2 * g ^ 3 - 3 * g - 2) * hg_root +
      (2 * g ^ 5 + 2 * g ^ 4 + g ^ 2 + 2 * g + 1) * h2
  have hg21 : g ^ 21 = g ^ 3 + g ^ 2 + g := by rw [show g ^ 21 = g ^ 20 * g by ring, hg20]; ring
  have hg23 : g ^ 23 = g ^ 5 + g ^ 4 + g ^ 3 := by
    rw [show g ^ 23 = g ^ 20 * g ^ 3 by ring, hg20]; ring
  have hg24 : g ^ 24 = g ^ 5 + g ^ 3 + g + 1 := by
    rw [show g ^ 24 = (g ^ 12) ^ 2 by ring, hg12]
    linear_combination (g ^ 4 + g ^ 2 - g) * hg_root
  have hg29 : g ^ 29 = g ^ 5 + g ^ 4 + g ^ 3 + g ^ 2 + 1 := by
    rw [show g ^ 29 = g ^ 24 * g ^ 5 by ring, hg24]
    linear_combination (g ^ 4 - g + 1) * hg_root - (g ^ 4 + g ^ 3 + 1) * h2
  have hg32 : g ^ 32 = g ^ 5 + g ^ 4 + g := by
    rw [show g ^ 32 = (g ^ 16) ^ 2 by ring, hg16]
    linear_combination (g ^ 2 - 1) * hg_root + (g ^ 4 + g + 1) * h2
  have hg37 : g ^ 37 = g ^ 4 + g ^ 3 + g ^ 2 + g + 1 := by
    rw [show g ^ 37 = g ^ 24 * g ^ 13 by ring, hg24, hg13]
    linear_combination g ^ 2 * hg_root - g ^ 2 * h2
  have hg40 : g ^ 40 = g ^ 4 + g ^ 2 + 1 := by
    rw [show g ^ 40 = g ^ 32 * g ^ 8 by ring, hg32, hg8]
    linear_combination (g ^ 4 + 2 * g ^ 3 - 2 * g + 1) * hg_root +
      (2 * g ^ 5 - g ^ 4 - g ^ 3 + g ^ 2 + g - 1) * h2
  have hg41 : g ^ 41 = g ^ 5 + g ^ 3 + g := by rw [show g ^ 41 = g ^ 40 * g by ring, hg40]; ring
  have hg42 : g ^ 42 = g ^ 3 + g ^ 2 + g + 1 := by
    rw [show g ^ 42 = (g ^ 21) ^ 2 by ring, hg21]
    linear_combination hg_root + (g ^ 5 + g ^ 4 - g - 1) * h2
  have hg43 : g ^ 43 = g ^ 4 + g ^ 3 + g ^ 2 + g := by
    rw [show g ^ 43 = g ^ 42 * g by ring, hg42]; ring
  have hg44 : g ^ 44 = g ^ 5 + g ^ 4 + g ^ 3 + g ^ 2 := by
    rw [show g ^ 44 = g ^ 43 * g by ring, hg43]; ring
  have hg47 : g ^ 47 = g ^ 5 + g ^ 4 + g ^ 3 + g := by
    rw [show g ^ 47 = g ^ 44 * g ^ 3 by ring, hg44]
    linear_combination (g ^ 2 + g) * hg_root - (g ^ 5 + g ^ 4 + g ^ 3 + g ^ 2 + g) * h2
  have hg54 : g ^ 54 = g ^ 4 + g ^ 2 + g := by
    rw [show g ^ 54 = g ^ 42 * g ^ 12 by ring, hg42, hg12]
    linear_combination (g ^ 2 + g + 1) * hg_root - (g ^ 4 + g ^ 2 + g) * h2
  have hg57 : g ^ 57 = g ^ 2 + g := by
    rw [show g ^ 57 = g ^ 42 * g ^ 15 by ring, hg42, hg15]
    linear_combination (g ^ 2 + g) * hg_root - (g ^ 2 + g) * h2
  have hg58 : g ^ 58 = g ^ 3 + g ^ 2 := by rw [show g ^ 58 = g ^ 57 * g by ring, hg57]; ring
  have hg61 : g ^ 61 = g ^ 5 + g ^ 4 + g ^ 3 + g + 1 := by
    rw [show g ^ 61 = g ^ 58 * g ^ 3 by ring, hg58]
    linear_combination hg_root - (g ^ 4 + g ^ 3 + g + 1) * h2
  exact ⟨hg8, hg9, hg10, hg12, hg13, hg15, hg16, hg17, hg20, hg21, hg23, hg24, hg29, hg32, hg37,
    hg40, hg41, hg42, hg43, hg44, hg47, hg54, hg57, hg58, hg61⟩

private lemma gf64_cdu20_eq_four {g : GaloisField 2 6}
    (hg_root : g ^ 6 + g ^ 4 + g ^ 3 + g + 1 = 0) (h63 : g ^ 63 = 1)
    (hne_lt6 : ∀ q : (ZMod 2)[X], q ≠ 0 → q.natDegree < 6 → aeval g q ≠ 0)
    (h43_not : g ^ 43 ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3)
    (htr_43 : Algebra.trace (ZMod 2) (GaloisField 2 6) (g ^ 43) =
      Algebra.trace (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3) 1)
    (hwill_43 : (williamsPoly 3).eval (g ^ 43 + quadConj 2 3 (g ^ 43))⁻¹ ≠ 0)
    (h20_not : g ^ 20 ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3) :
    cDifferentialUniformity
      (fun x : GaloisField 2 6 ↦ (permPolyT1 3 (g ^ 43)).eval x) (g ^ 20) = 4 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ : CharP (GaloisField 2 6) 2 := gf64_charP_two (GaloisField 2 6)
  let _ : ExpChar (GaloisField 2 6) 2 := ExpChar.prime Nat.prime_two
  have h2 : (2 : GaloisField 2 6) = 0 := CharTwo.two_eq_zero
  have hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3) := GaloisField.card 2 6 (by decide)
  obtain ⟨hg8, _, hg10, _, hg13, hg15, _, hg17, hg20, _, hg23, hg24, hg29, hg32, hg37, hg40, hg41,
    _, hg43, hg44, hg47, _, hg57, hg58, hg61⟩ := gf64_poly_table hg_root
  let F : GaloisField 2 6 → GaloisField 2 6 := fun x ↦ (permPolyT1 3 (g ^ 43)).eval x
  have hle4 :=
    cDifferentialUniformity_le_four_permPolyT1_not_mem (by decide : 1 ≤ 3) hcard h43_not
      htr_43 hwill_43 h20_not
  have hpow19 : ∀ (k q r : ℕ), 19 * k = 63 * q + r → (g ^ k) ^ 19 = g ^ r := fun k q r hkr ↦ by
    rw [← pow_mul, mul_comm k 19, hkr, pow_add, pow_mul, h63, one_pow, one_mul]
  have hF_eval : ∀ x : GaloisField 2 6, F x = (x ^ 8 + x + g ^ 43) ^ 19 + x := fun x ↦ by
    dsimp only [F]; rw [eval_permPolyT1]; norm_num
  have hF0 : F 0 = g ^ 5 + g ^ 4 + g ^ 3 + g + 1 := by
    rw [hF_eval, zero_pow (by decide), zero_add, zero_add, hpow19 43 12 61 (by norm_num),
      hg61, add_zero]
  have hFg : F g = g ^ 5 + g ^ 2 + g := by
    have hy : g ^ 8 + g + g ^ 43 = g ^ 24 := by
      rw [hg8, hg43, hg24]; linear_combination (g ^ 4 + g ^ 2 + g) * h2
    rw [hF_eval, hy, hpow19 24 7 15 (by norm_num), hg15]
  let x₁ := g ^ 4 + g + 1; let x₂ := g ^ 5 + g ^ 3 + 1; let x₃ := g ^ 5 + g ^ 4 + g ^ 3 + g
  have hfrob8 : ∀ a b : GaloisField 2 6, (a + b) ^ 8 = a ^ 8 + b ^ 8 :=
    fun a b ↦ add_pow_expChar_pow a b 2 3
  have hFx1 : F x₁ = g ^ 4 + g ^ 3 + g ^ 2 + g + 1 := by
    have hy : x₁ ^ 8 + x₁ + g ^ 43 = g ^ 13 := by
      dsimp only [x₁]; rw [hfrob8, hfrob8, one_pow, show (g ^ 4) ^ 8 = g ^ 32 by ring, hg32, hg8,
        hg43, hg13]; linear_combination (g ^ 5 + 2 * g ^ 4 + g ^ 2 + 2 * g + 1) * h2
    rw [hF_eval, hy, hpow19 13 3 58 (by norm_num), hg58]; dsimp only [x₁]; ring
  have hFx1g : F (x₁ + g) = g ^ 5 + g ^ 4 + g ^ 2 + g + 1 := by
    have hy : (x₁ + g) ^ 8 + (x₁ + g) + g ^ 43 = g ^ 44 := by
      dsimp only [x₁]; rw [hfrob8, hfrob8, hfrob8, one_pow, show (g ^ 4) ^ 8 = g ^ 32 by ring,
        hg32, hg8, hg43, hg44]; linear_combination (g ^ 5 + 2 * g ^ 4 + g ^ 2 + 3 * g + 2) * h2
    rw [hF_eval, hy, hpow19 44 13 17 (by norm_num), hg17]; dsimp only [x₁]
    linear_combination g * h2
  have hFx2 : F x₂ = g ^ 5 + g ^ 3 + g ^ 2 + g + 1 := by
    have hy : x₂ ^ 8 + x₂ + g ^ 43 = g ^ 3 := by
      dsimp only [x₂]; rw [hfrob8, hfrob8, one_pow, show (g ^ 5) ^ 8 = g ^ 40 by ring,
        show (g ^ 3) ^ 8 = g ^ 24 by ring, hg40, hg24, hg43]
      linear_combination (g ^ 5 + g ^ 4 + g ^ 3 + g ^ 2 + g + 2) * h2
    rw [hF_eval, hy, hpow19 3 0 57 (by norm_num), hg57]; dsimp only [x₂]; ring
  have hFx2g : F (x₂ + g) = g ^ 4 + 1 := by
    have hy : (x₂ + g) ^ 8 + (x₂ + g) + g ^ 43 = g ^ 29 := by
      dsimp only [x₂]; rw [hfrob8, hfrob8, hfrob8, one_pow, show (g ^ 5) ^ 8 = g ^ 40 by ring,
        show (g ^ 3) ^ 8 = g ^ 24 by ring, hg40, hg24, hg8, hg43, hg29]
      linear_combination (g ^ 5 + g ^ 4 + g ^ 3 + g ^ 2 + 2 * g + 2) * h2
    rw [hF_eval, hy, hpow19 29 8 47 (by norm_num), hg47]; dsimp only [x₂]
    linear_combination (g ^ 5 + g ^ 3 + g) * h2
  have hFx3 : F x₃ = g ^ 3 + g + 1 := by
    have hy : x₃ ^ 8 + x₃ + g ^ 43 = g ^ 37 := by
      dsimp only [x₃]; rw [hfrob8, hfrob8, hfrob8, show (g ^ 5) ^ 8 = g ^ 40 by ring,
        show (g ^ 4) ^ 8 = g ^ 32 by ring, show (g ^ 3) ^ 8 = g ^ 24 by ring,
        hg40, hg32, hg24, hg8, hg43, hg37]
      linear_combination (2 * g ^ 5 + 2 * g ^ 4 + g ^ 3 + g ^ 2 + 2 * g + 1) * h2
    rw [hF_eval, hy, hpow19 37 11 10 (by norm_num), hg10]; dsimp only [x₃]
    linear_combination (g ^ 5 + g ^ 4) * h2
  have hFx3g : F (x₃ + g) = 0 := by
    have hy : (x₃ + g) ^ 8 + (x₃ + g) + g ^ 43 = g ^ 41 := by
      dsimp only [x₃]; rw [hfrob8, hfrob8, hfrob8, hfrob8, show (g ^ 5) ^ 8 = g ^ 40 by ring,
        show (g ^ 4) ^ 8 = g ^ 32 by ring, show (g ^ 3) ^ 8 = g ^ 24 by ring,
        hg40, hg32, hg24, hg8, hg43, hg41]
      linear_combination (2 * g ^ 5 + 3 * g ^ 4 + g ^ 3 + 2 * g ^ 2 + 3 * g + 2) * h2
    rw [hF_eval, hy, hpow19 41 12 23 (by norm_num), hg23]; dsimp only [x₃]
    linear_combination (g ^ 5 + g ^ 4 + g ^ 3 + g) * h2
  let b := g ^ 5 + g ^ 4 + 1
  have hd0 : cDerivative F (g ^ 20) g 0 = b := by
    rw [cDerivative_charTwo, zero_add, hFg, hF0, hg20]
    dsimp only [b]; linear_combination (g + 2) * hg_root + (g ^ 5 - g ^ 4 + g ^ 2 - 1) * h2
  have hd1 : cDerivative F (g ^ 20) g x₁ = b := by
    rw [cDerivative_charTwo, hFx1g, hFx1, hg20]
    dsimp only [b]; linear_combination hg_root + (g ^ 5 + g ^ 4 + g ^ 3 + 2 * g ^ 2 + g) * h2
  have hd2 : cDerivative F (g ^ 20) g x₂ = b := by
    rw [cDerivative_charTwo, hFx2g, hFx2, hg20]
    dsimp only [b]; linear_combination (g + 1) * hg_root + (g ^ 3 + g ^ 2) * h2
  have hd3 : cDerivative F (g ^ 20) g x₃ = b := by
    rw [cDerivative_charTwo, hFx3g, hFx3, hg20, zero_add]
    dsimp only [b]; linear_combination (g ^ 3 + g ^ 2 + g) * h2
  have h01 : (0 : GaloisField 2 6) ≠ x₁ := fun h ↦ hne_lt6 (X ^ 4 + X + 1) (fun h0 ↦ by
    have := congrArg (eval 0) h0; norm_num at this) (by compute_degree!) (by
    simpa [x₁, map_add, map_pow, aeval_X, map_one] using h.symm)
  have h02 : (0 : GaloisField 2 6) ≠ x₂ := fun h ↦ hne_lt6 (X ^ 5 + X ^ 3 + 1) (fun h0 ↦ by
    have := congrArg (eval 0) h0; norm_num at this) (by compute_degree!) (by
    simpa [x₂, map_add, map_pow, aeval_X, map_one] using h.symm)
  have h03 : (0 : GaloisField 2 6) ≠ x₃ := fun h ↦ hne_lt6 (X ^ 5 + X ^ 4 + X ^ 3 + X)
    (fun h0 ↦ by have := congrArg (·.coeff 5) h0; simp [coeff_X_pow, coeff_X] at this)
    (by compute_degree!) (by simpa [x₃, map_add, map_pow, aeval_X] using h.symm)
  have h12 : x₁ ≠ x₂ := fun h ↦ hne_lt6 (X ^ 5 + X ^ 4 + X ^ 3 + X) (fun h0 ↦ by
    have := congrArg (·.coeff 5) h0; simp [coeff_X_pow, coeff_X] at this) (by compute_degree!) (by
    simp only [map_add, map_pow, aeval_X]; dsimp only [x₁, x₂] at h
    linear_combination h + (g ^ 5 + g ^ 3) * h2)
  have h13 : x₁ ≠ x₃ := fun h ↦ hne_lt6 (X ^ 5 + X ^ 3 + 1) (fun h0 ↦ by
    have := congrArg (eval 0) h0; norm_num at this) (by compute_degree!) (by
    simp only [map_add, map_pow, aeval_X, map_one]; dsimp only [x₁, x₃] at h
    linear_combination -h + h2)
  have h23 : x₂ ≠ x₃ := fun h ↦ hne_lt6 (X ^ 4 + X + 1) (fun h0 ↦ by
    have := congrArg (eval 0) h0; norm_num at this) (by compute_degree!) (by
    simp only [map_add, map_pow, aeval_X, map_one]; dsimp only [x₂, x₃] at h
    linear_combination -h + h2)
  let W : Finset (GaloisField 2 6) := {0, x₁, x₂, x₃}
  have hW_card : W.card = 4 := by
    simp [W, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
  have hge4 : 4 ≤ cDDTEntry F (g ^ 20) g b := by
    rw [cDDTEntry_eq_card_filter, ← hW_card]
    refine Finset.card_le_card fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  exact le_antisymm hle4 (hge4.trans (cDDTEntry_le_cDifferentialUniformity F
    (fun h1 ↦ absurd (h1 ▸ one_mem _) h20_not)))

private lemma gf64_h43_not {g : GaloisField 2 6}
    (hg_root : g ^ 6 + g ^ 4 + g ^ 3 + g + 1 = 0)
    (hne_lt6 : ∀ q : (ZMod 2)[X], q ≠ 0 → q.natDegree < 6 → aeval g q ≠ 0) :
    g ^ 43 ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 6) (g ^ 43) =
        Algebra.trace (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3) 1 ∧
      (williamsPoly 3).eval (g ^ 43 + quadConj 2 3 (g ^ 43))⁻¹ ≠ 0 ∧
      g ^ 20 ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ : CharP (GaloisField 2 6) 2 := gf64_charP_two (GaloisField 2 6)
  let _ : ExpChar (GaloisField 2 6) 2 := ExpChar.prime Nat.prime_two
  have h2 : (2 : GaloisField 2 6) = 0 := CharTwo.two_eq_zero
  obtain ⟨hg8, _, hg10, _, _, _, hg16, _, hg20, _, _, hg24, _, hg32, _, _, _, _, hg43,
    _, _, _, _, _, _⟩ := gf64_poly_table hg_root
  have hfin_K : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by decide)
  have hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3) := GaloisField.card 2 6 (by decide)
  have hfrob8 : ∀ a b : GaloisField 2 6, (a + b) ^ 8 = a ^ 8 + b ^ 8 :=
    fun a b ↦ add_pow_expChar_pow a b 2 3
  have h43_8 : (g ^ 43) ^ 8 = g ^ 5 + g ^ 4 + g ^ 3 + g ^ 2 + 1 := by
    rw [hg43, hfrob8, hfrob8, hfrob8, show (g ^ 4) ^ 8 = g ^ 32 by ring,
      show (g ^ 3) ^ 8 = g ^ 24 by ring, show (g ^ 2) ^ 8 = g ^ 16 by ring, hg32, hg24, hg16, hg8]
    linear_combination (g ^ 5 + g ^ 4 + 2 * g + 1) * h2
  have h43_not : g ^ 43 ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 := fun hm ↦ by
    have h8 : (g ^ 43) ^ 8 = g ^ 43 := (mem_frobeniusPow_zmod_iff (p := 2)).mp hm
    rw [h43_8, hg43] at h8
    exact hne_lt6 (X ^ 5 + X + 1) (fun h0 ↦ by
      have := congrArg (eval 0) h0; norm_num at this) (by compute_degree!) (by
      simp only [map_add, map_pow, aeval_X, map_one]
      linear_combination h8 + g * h2)
  have htr_43 : Algebra.trace (ZMod 2) (GaloisField 2 6) (g ^ 43) =
      Algebra.trace (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3) 1 := by
    let E := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3
    have hfin_E : Module.finrank (ZMod 2) E = 3 :=
      gf64_finrank_zmod_two (gf64_natCard_frob_two_mul hcard)
    have ht : g ^ 43 + (g ^ 43) ^ 2 ^ 3 = g ^ 5 + g + 1 := by
      rw [show (2 ^ 3 : ℕ) = 8 by norm_num, h43_8, hg43]
      linear_combination (g ^ 4 + g ^ 3 + g ^ 2) * h2
    have htrK : relTrace 2 1 6 (g ^ 43) = 1 := by
      change relTrace 2 1 (2 * 3) (g ^ 43) = 1
      rw [← relTrace_relTrace 2 one_pos (by decide : 0 < 3) (one_dvd 3) ⟨2, rfl⟩,
        relTrace_two_mul 2 (by decide : 0 < 3), ht, relTrace_def, Nat.div_one,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [mul_zero, one_mul, pow_zero, pow_one, add_pow_expChar, add_pow_expChar_pow,
        one_pow]
      rw [show (g ^ 5) ^ (2 ^ (1 * 2)) = g ^ 20 by ring,
        show g ^ (2 ^ (1 * 2)) = g ^ 4 by norm_num, show (g ^ 5) ^ 2 = g ^ 10 by ring, hg10, hg20]
      linear_combination (g ^ 5 + g ^ 4 + g ^ 2 + g + 2) * h2
    apply FaithfulSMul.algebraMap_injective (ZMod 2) (GaloisField 2 6)
    rw [← relTrace_one_eq_algebraMap_trace 2 hfin_K, htrK,
      IsScalarTower.algebraMap_apply (ZMod 2) E (GaloisField 2 6),
      ← relTrace_one_eq_algebraMap_trace 2 hfin_E, relTrace_def, Nat.div_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [CharTwo.add_self_eq_zero]
  have hwill_43 : (williamsPoly 3).eval (g ^ 43 + quadConj 2 3 (g ^ 43))⁻¹ ≠ 0 := by
    set t := g ^ 43 + quadConj 2 3 (g ^ 43)
    have ht_eq : t = g ^ 5 + g + 1 := by
      dsimp only [t]; rw [quadConj_apply, show (g ^ 43) ^ (2 ^ 3) = (g ^ 43) ^ 8 by norm_num,
        h43_8, hg43]; linear_combination (g ^ 4 + g ^ 3 + g ^ 2) * h2
    have ht_ne : t ≠ 0 := fun h0 ↦ hne_lt6 (X ^ 5 + X + 1) (fun h ↦ by
      have := congrArg (eval 0) h; norm_num at this) (by compute_degree!) (by
      simpa [map_add, map_pow, aeval_X, map_one, ht_eq] using h0)
    have ht_ne1 : t ≠ 1 := fun h1 ↦ hne_lt6 (X ^ 5 + X) (fun h ↦ by
      have := congrArg (·.coeff 5) h; simp [coeff_X_pow, coeff_X] at this)
      (by compute_degree!) (by
      simp only [map_add, map_pow, aeval_X]; rw [ht_eq] at h1; linear_combination h1)
    rw [williamsPoly_three, eval_add, eval_X, eval_pow, eval_X]
    intro h0; have hmul : t ^ 2 * (t⁻¹ + (t⁻¹) ^ 2) = 0 := by rw [h0, mul_zero]
    rw [show t ^ 2 * (t⁻¹ + (t⁻¹) ^ 2) = t + 1 by field_simp [ht_ne]] at hmul
    exact ht_ne1 (CharTwo.add_eq_zero.mp hmul)
  have h20_not : g ^ 20 ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 := fun hm ↦ by
    have h8 : (g ^ 20) ^ 8 = g ^ 20 := (mem_frobeniusPow_zmod_iff (p := 2)).mp hm
    rw [hg20, hfrob8, hfrob8, one_pow, show (g ^ 2) ^ 8 = g ^ 16 by ring, hg16, hg8] at h8
    exact hne_lt6 (X ^ 5 + X) (fun h0 ↦ by
      have := congrArg (·.coeff 5) h0; simp [coeff_X_pow, coeff_X] at this) (by compute_degree!)
      (by simp only [map_add, map_pow, aeval_X]; linear_combination h8 - (g ^ 4 + 1) * h2)
  exact ⟨h43_not, htr_43, hwill_43, h20_not⟩

/-- **Example 3.2** (`main.tex`, lines 603–607): over
`GaloisField 2 6` ($\mathbb{F}_{2^6}$), a root $g$ of $X^6 + X^4 + X^3 + X + 1$ has order $63$
and generates $\mathbb{F}_{2^6}^\times$:
1. For $\delta = g^{54} \in \mathbb{F}_8$, $F(X) = (X^8 + X + g^{54})^{19} + X$ permutes
   $\mathbb{F}_{2^6}$, is P$c$N for $c \in S = \{0, g^9, g^{18}, g^{27}, g^{36}, g^{45}, g^{54}\}$,
   and is AP$c$N for all $c \in \mathbb{F}_{2^6} \setminus (\{1\} \cup S)$.
2. For $\delta = g^{43} \notin \mathbb{F}_8$, $\mathrm{Tr}_1^6(g^{43}) = \mathrm{Tr}_1^3(1) = 1$
   and $p_3((g^{43} + (g^{43})^8)^{-1}) \neq 0$, so $F(X) = (X^8 + X + g^{43})^{19} + X$ permutes
   $\mathbb{F}_{2^6}$, is P$c$N for $c \in S$, has ${}_c\Delta_F \le 4$ for all
   $c \in \mathbb{F}_{2^6} \setminus (\{1\} \cup S)$, and satisfies ${}_{g^{20}}\Delta_F = 4$. -/
theorem example_3_2_galoisField_two_six :
    ∃ (g : GaloisField 2 6) (hg : g ≠ 0),
      g ^ 6 + g ^ 4 + g ^ 3 + g + 1 = 0 ∧
      orderOf (Units.mk0 g hg) = 63 ∧
      Subgroup.zpowers (Units.mk0 g hg) = ⊤ ∧
      permPolyT1 3 (g ^ 54) = (X ^ 8 + X + C (g ^ 54)) ^ 19 + X ∧
      permPolyT1 3 (g ^ 43) = (X ^ 8 + X + C (g ^ 43)) ^ 19 + X ∧
      g ^ 54 ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 ∧
      (permPolyT1 3 (g ^ 54)).IsPermutation ∧
      (∀ c ∈ ({0, g ^ 9, g ^ 18, g ^ 27, g ^ 36, g ^ 45, g ^ 54} :
          Set (GaloisField 2 6)),
        IsPcN (fun x : GaloisField 2 6 ↦ (permPolyT1 3 (g ^ 54)).eval x) c) ∧
      (∀ c : GaloisField 2 6, c ≠ 1 →
        c ∉ ({0, g ^ 9, g ^ 18, g ^ 27, g ^ 36, g ^ 45, g ^ 54} : Set (GaloisField 2 6)) →
        IsAPcN (fun x : GaloisField 2 6 ↦ (permPolyT1 3 (g ^ 54)).eval x) c) ∧
      g ^ 43 ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 6) (g ^ 43) = 1 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 6) (g ^ 43) =
        Algebra.trace (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3) 1 ∧
      (williamsPoly 3).eval (g ^ 43 + quadConj 2 3 (g ^ 43))⁻¹ ≠ 0 ∧
      (permPolyT1 3 (g ^ 43)).IsPermutation ∧
      (∀ c ∈ ({0, g ^ 9, g ^ 18, g ^ 27, g ^ 36, g ^ 45, g ^ 54} :
          Set (GaloisField 2 6)),
        IsPcN (fun x : GaloisField 2 6 ↦ (permPolyT1 3 (g ^ 43)).eval x) c) ∧
      (∀ c : GaloisField 2 6, c ≠ 1 →
        c ∉ ({0, g ^ 9, g ^ 18, g ^ 27, g ^ 36, g ^ 45, g ^ 54} : Set (GaloisField 2 6)) →
        cDifferentialUniformity (fun x : GaloisField 2 6 ↦ (permPolyT1 3 (g ^ 43)).eval x) c ≤ 4) ∧
      cDifferentialUniformity
        (fun x : GaloisField 2 6 ↦ (permPolyT1 3 (g ^ 43)).eval x) (g ^ 20) = 4 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ : CharP (GaloisField 2 6) 2 := gf64_charP_two (GaloisField 2 6)
  let _ : ExpChar (GaloisField 2 6) 2 := ExpChar.prime Nat.prime_two
  obtain ⟨g, hg_root, hne_lt6⟩ := gf64_gen_exists
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0] at hg_root; norm_num at hg_root
  obtain ⟨_, hg9, _, _, _, _, _, _, _, hg21, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    gf64_poly_table hg_root
  have hcard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3) := GaloisField.card 2 6 (by decide)
  have h63 : g ^ 63 = 1 := by
    have h64 : g ^ 64 = g := by simpa using gf64_pow_two_pow_card hcard g
    exact mul_right_cancel₀ hg_ne (by rw [← pow_succ, h64, one_mul])
  have h21_ne : g ^ 21 ≠ 1 := fun h ↦ hne_lt6 (X ^ 3 + X ^ 2 + X - 1) (fun h0 ↦ by
    have := congrArg (eval 0) h0; norm_num at this) (by compute_degree!) (by
    simp only [map_sub, map_add, map_pow, aeval_X, map_one]; rw [← hg21, h, sub_self])
  have h9_ne : g ^ 9 ≠ 1 := fun h ↦ hne_lt6 (X ^ 5 + X ^ 4 + X ^ 2 + 1 - 1) (fun h0 ↦ by
    have := congrArg (·.coeff 5) h0; simp [coeff_X_pow] at this) (by compute_degree!) (by
    simp only [map_sub, map_add, map_pow, aeval_X, map_one]; rw [← hg9, h, sub_self])
  let u : (GaloisField 2 6)ˣ := Units.mk0 g hg_ne
  have hord : orderOf u = 63 := by
    have hu63 : u ^ 63 = 1 := Units.ext (by simpa [u] using h63)
    have hdvd := orderOf_dvd_of_pow_eq_one hu63
    have hlt : orderOf u < 64 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)
    have h63c : ∀ d : Fin 64, d.1 ∣ 63 → ¬ d.1 ∣ 21 → ¬ d.1 ∣ 9 → d.1 = 63 := by decide
    exact h63c ⟨orderOf u, hlt⟩ hdvd
      (fun h ↦ h21_ne (by simpa [u] using congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp h)))
      (fun h ↦ h9_ne (by simpa [u] using congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp h)))
  have hzpowers : Subgroup.zpowers u = ⊤ := by
    have hcu : Nat.card (GaloisField 2 6)ˣ = 63 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]; decide
    exact (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hord, hcu])
  have hpow9_mem : ∀ k : ℕ,
      g ^ (9 * k) ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 := fun k ↦ by
    rw [mem_frobeniusPow_zmod_iff (p := 2)]
    calc (g ^ (9 * k)) ^ (2 ^ 3) = (g ^ 63) ^ k * g ^ (9 * k) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ = g ^ (9 * k) := by rw [h63, one_pow, one_mul]
  have hpow9_ne : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → g ^ (9 * k) ≠ 1 := fun k hk1 hk6 heq ↦ by
    rcases (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa [u] using heq)))
      with ⟨q, hq⟩; omega
  let S : Set (GaloisField 2 6) := {0, g ^ 9, g ^ 18, g ^ 27, g ^ 36, g ^ 45, g ^ 54}
  have hS_spec : ∀ c ∈ S,
      c ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 ∧ c ≠ 1 := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨zero_mem _, zero_ne_one⟩
    · exact ⟨by simpa using hpow9_mem 1, by simpa using hpow9_ne 1 (by decide) (by decide)⟩
    · exact ⟨by simpa using hpow9_mem 2, by simpa using hpow9_ne 2 (by decide) (by decide)⟩
    · exact ⟨by simpa using hpow9_mem 3, by simpa using hpow9_ne 3 (by decide) (by decide)⟩
    · exact ⟨by simpa using hpow9_mem 4, by simpa using hpow9_ne 4 (by decide) (by decide)⟩
    · exact ⟨by simpa using hpow9_mem 5, by simpa using hpow9_ne 5 (by decide) (by decide)⟩
    · exact ⟨by simpa using hpow9_mem 6, by simpa using hpow9_ne 6 (by decide) (by decide)⟩
  have hnotS_notMem : ∀ c : GaloisField 2 6, c ≠ 1 → c ∉ S →
      c ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 := fun c hc1 hcS hmem ↦ by
    have hc0 : c ≠ 0 := fun h0 ↦ hcS (by simp [S, h0])
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hzpowers ▸ Subgroup.mem_top (Units.mk0 c hc0))
    rw [← zpow_mod_orderOf u n, hord, ← Int.toNat_of_nonneg (Int.emod_nonneg n (by decide)),
      zpow_natCast] at hn
    have hc_eq : c = g ^ (n % 63).toNat := by simpa [u] using congrArg Units.val hn.symm
    have h8 : c ^ 8 = c := (mem_frobeniusPow_zmod_iff (p := 2)).mp hmem
    have hu_7 : u ^ (7 * (n % 63).toNat) = 1 := Units.ext <| by
      simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      apply mul_right_cancel₀ (pow_ne_zero (n % 63).toNat hg_ne)
      rw [← pow_add, show 7 * (n % 63).toNat + (n % 63).toNat = (n % 63).toNat * 8 by omega,
        pow_mul, ← hc_eq, h8, one_mul]
    rcases (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hu_7) with ⟨q, hq⟩
    have hq_lt : q < 7 := by omega
    interval_cases q
    · exact hc1 (by rw [hc_eq, show (n % 63).toNat = 0 by omega, pow_zero])
    · exact hcS (by simp [S, hc_eq, show (n % 63).toNat = 9 by omega])
    · exact hcS (by simp [S, hc_eq, show (n % 63).toNat = 18 by omega])
    · exact hcS (by simp [S, hc_eq, show (n % 63).toNat = 27 by omega])
    · exact hcS (by simp [S, hc_eq, show (n % 63).toNat = 36 by omega])
    · exact hcS (by simp [S, hc_eq, show (n % 63).toNat = 45 by omega])
    · exact hcS (by simp [S, hc_eq, show (n % 63).toNat = 54 by omega])
  have h54_mem : g ^ 54 ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3 :=
    (hS_spec (g ^ 54) (by simp [S])).1
  obtain ⟨h43_not, htr_43, hwill_43, h20_not⟩ := gf64_h43_not hg_root hne_lt6
  have htr_43_one : Algebra.trace (ZMod 2) (GaloisField 2 6) (g ^ 43) = 1 := by
    have hfin_E : Module.finrank (ZMod 2)
        (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3) = 3 :=
      gf64_finrank_zmod_two (gf64_natCard_frob_two_mul hcard)
    rw [htr_43]
    apply FaithfulSMul.algebraMap_injective (ZMod 2) (GaloisField 2 6)
    rw [IsScalarTower.algebraMap_apply (ZMod 2)
        (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3) (GaloisField 2 6),
      ← relTrace_one_eq_algebraMap_trace 2 hfin_E, relTrace_def, Nat.div_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [CharTwo.add_self_eq_zero]
  exact ⟨g, hg_ne, hg_root, hord, hzpowers, by rw [permPolyT1_def]; norm_num,
    by rw [permPolyT1_def]; norm_num, h54_mem,
    isPermutation_permPolyT1_of_mem (by decide : 1 ≤ 3) hcard h54_mem,
    fun c hc ↦ isPcN_permPolyT1_of_mem (by decide : 1 ≤ 3) hcard h54_mem
      (hS_spec c hc).1 (hS_spec c hc).2,
    fun c hc1 hcS ↦ isAPcN_permPolyT1_of_not_mem (by decide : 2 ≤ 3) hcard h54_mem
      (hnotS_notMem c hc1 hcS),
    h43_not, htr_43_one, htr_43, hwill_43,
    isPermutation_permPolyT1 (by decide : 1 ≤ 3) hcard (Or.inr ⟨h43_not, htr_43, hwill_43⟩),
    fun c hc ↦ isPcN_permPolyT1_not_mem (by decide : 1 ≤ 3) hcard h43_not htr_43 hwill_43
      (hS_spec c hc).1 (hS_spec c hc).2,
    fun c hc1 hcS ↦ cDifferentialUniformity_le_four_permPolyT1_not_mem (by decide : 1 ≤ 3) hcard
      h43_not htr_43 hwill_43 (hnotS_notMem c hc1 hcS),
    gf64_cdu20_eq_four hg_root h63 hne_lt6 h43_not htr_43 hwill_43 h20_not⟩

end Papers.arxiv_2310_20205
