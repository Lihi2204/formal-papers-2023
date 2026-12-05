module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessValidBits

import Mathlib.Tactic.Linarith

/-!
# Canonical Binary Parser and Soundness/Completeness for `isValidRatNetworkBits`

Establishes bit-level decoding soundness and completeness lemmas relating `ratTokens`,
`withBotRatTokens`, `withTopRatTokens`, `ratBoundLe`, and `underlyingSimpleGraph.Connected` to
the bit-level predicates of `HardnessValidBits`, and defines the partial canonical parser
`parseRatNetworkBits` for Section 4.2 (`thm:rep_prop_hard`) of Brandenberg and Stursberg,
*Extremal solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
Trees* (`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.ratTokens_decodeRatBits`,
  `Papers.arxiv_2308_07396.ratTokens_isValidPosRatBits`: round-trip and validity for rational
  bit-triples.
- `Papers.arxiv_2308_07396.withBotRatTokens_decodeWithBotRatBits`,
  `Papers.arxiv_2308_07396.withTopRatTokens_decodeWithTopRatBits`,
  `Papers.arxiv_2308_07396.isValidExtRatBits_withBot`,
  `Papers.arxiv_2308_07396.isValidExtRatBits_withTop`: round-trip and validity for extended
  rational bit-quadruples.
- `Papers.arxiv_2308_07396.checkRatBoundLeBits_of_ratBoundLe`,
  `Papers.arxiv_2308_07396.isWeaklyConnectedBits_iff`,
  `Papers.arxiv_2308_07396.evalBits_tok_eq_of_canon`: bound, BFS weak-connectivity, and bounded
  token evaluation equivalences.
- `Papers.arxiv_2308_07396.parseRatNetworkBits`,
  `Papers.arxiv_2308_07396.parseRatNetworkBits_isSome_iff`,
  `Papers.arxiv_2308_07396.parseRatNetworkBits_eq_none_iff`: partial canonical parser from
  `List Bool` to `RatNetworkInput`.

## Source correspondence

Decoding and parser infrastructure supporting Section 4.2 (`thm:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Computability

/-! ### 1. Rational and Extended-Rational Decoding Soundness and Completeness -/

section Parser

lemma ratTokens_decodeRatBits {sgn num den : List Bool}
    (h : isValidRatBits sgn num den = true) :
    ratTokens (decodeRatBits sgn num den) = [evalBits sgn, evalBits num, evalBits den] := by
  rw [isValidRatBits_def] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', cmpBits_eq_decide,
    eqBits_eq_decide, coprimeBits_eq_decide] at h
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h
  simp only [evalBits_cons, evalBits_nil, mul_zero, add_zero, Bool.toNat_true] at h
  rcases h with ⟨⟨⟨hs, hd⟩, hnz⟩, hcop⟩
  set s := evalBits sgn; set n := evalBits num; set d := evalBits den
  set z : ℤ := if s = 1 then -(n : ℤ) else (n : ℤ)
  set q : ℚ := (z : ℚ) / (d : ℚ)
  have hq_def : decodeRatBits sgn num den = q := by
    rw [decodeRatBits_def]
    dsimp only [q, z, s, n, d]
    split_ifs <;> simp
  have hden_pos : 0 < d := by omega
  by_cases hn0 : n = 0
  · have hd1 : d = 1 := by
      have hc : (0 : ℕ).Coprime d := hn0 ▸ hcop
      simpa using hc
    have hs0 : s = 0 := by
      have : s ≠ 1 := fun hs1 ↦ by
        rcases hnz with h1 | h1 <;> omega
      omega
    have hz0 : z = 0 := by simp [z, hn0]
    have hq0 : q = 0 := by simp [q, hz0]
    rw [hq_def, ratTokens_def, hq0, hn0, hd1, hs0]
    simp
  · have hn_pos : 1 ≤ n := by omega
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (d : ℚ) := Rat.num_div_den q
    have hcross_q : (q.num : ℚ) * (d : ℚ) = (z : ℚ) * (q.den : ℚ) := by
      have h1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      have h2 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      field_simp [h1, h2] at hq_eq
      linarith
    have hcross_z : q.num * (d : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hcross_q
    have hz_abs : z.natAbs = n := by dsimp only [z]; split_ifs <;> simp
    have hcross_n : q.num.natAbs * d = n * q.den := by
      have := congrArg Int.natAbs hcross_z
      simpa [Int.natAbs_mul, hz_abs] using this
    have hd_dvd : q.den ∣ d :=
      q.reduced.symm.dvd_of_dvd_mul_left ⟨n, by rw [hcross_n, mul_comm]⟩
    have hdvd_d : d ∣ q.den :=
      hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← hcross_n, mul_comm]⟩
    have hden_eq : q.den = d := Nat.dvd_antisymm hd_dvd hdvd_d
    have hnum_eq : q.num = z := by
      rw [hden_eq] at hcross_z
      exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hden_pos.ne') hcross_z
    have hlt_iff : q < 0 ↔ s = 1 := by
      have hd_q : (0 : ℚ) < d := Nat.cast_pos.mpr hden_pos
      by_cases hs1 : s = 1
      · have hz_neg : (z : ℚ) < 0 := by
          dsimp only [z]; rw [ite_eq_left hs1]
          exact_mod_cast (by omega : -(n : ℤ) < 0)
        simp [hs1, q, div_neg_of_neg_of_pos hz_neg hd_q]
      · have hz_nn : (0 : ℚ) ≤ z := by
          dsimp only [z]; rw [ite_eq_right hs1]
          exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ))
        have hq_nn : 0 ≤ q := div_nonneg hz_nn hd_q.le
        simp [hs1, not_lt.mpr hq_nn]
    rw [hq_def, ratTokens_def, hnum_eq, hz_abs, hden_eq]
    by_cases hs1 : s = 1
    · simp [hlt_iff.mpr hs1, hs1]
    · have hs0 : s = 0 := by omega
      simp [mt hlt_iff.mp hs1, hs0]

private lemma ratTokens_isValidRatBits (q : ℚ) :
    isValidRatBits (encodeBinaryNat (if q < 0 then 1 else 0))
      (encodeBinaryNat q.num.natAbs) (encodeBinaryNat q.den) = true := by
  rw [isValidRatBits_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', cmpBits_eq_decide,
    eqBits_eq_decide, coprimeBits_eq_decide, decide_eq_true_eq, evalBits_encodeBinaryNat,
    evalBits_cons, evalBits_nil, mul_zero, add_zero, Bool.toNat_true]
  refine ⟨⟨⟨by split_ifs <;> decide, q.den_pos⟩, ?_⟩, q.reduced⟩
  by_cases hneg : q < 0
  · right
    have hne : q ≠ 0 := hneg.ne
    have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hne
    exact Int.natAbs_pos.mpr hnum_ne
  · left; simp [hneg]

lemma ratTokens_isValidPosRatBits {q : ℚ} (hq : 0 < q) :
    isValidPosRatBits (encodeBinaryNat (if q < 0 then 1 else 0))
      (encodeBinaryNat q.num.natAbs) (encodeBinaryNat q.den) = true := by
  rw [isValidPosRatBits_def]
  simp only [Bool.and_eq_true, cmpBits_eq_decide, eqBits_eq_decide, coprimeBits_eq_decide,
    decide_eq_true_eq, evalBits_encodeBinaryNat, evalBits_cons, evalBits_nil, mul_zero, add_zero,
    Bool.toNat_true]
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq.ne'
  exact ⟨⟨⟨by simp [not_lt.mpr hq.le], Int.natAbs_pos.mpr hnum_ne⟩, q.den_pos⟩, q.reduced⟩

lemma withBotRatTokens_decodeWithBotRatBits {tag sgn num den : List Bool}
    (h : isValidExtRatBits tag sgn num den = true) :
    withBotRatTokens (decodeWithBotRatBits tag sgn num den) =
      [evalBits tag, evalBits sgn, evalBits num, evalBits den] := by
  rw [isValidExtRatBits_def] at h
  rcases Bool.or_eq_true_iff.mp h with hbot | hfin
  · simp only [Bool.and_eq_true, eqBits_eq_decide] at hbot
    simp only [decide_eq_true_eq] at hbot
    simp only [evalBits_nil, evalBits_cons, mul_zero, add_zero, Bool.toNat_true] at hbot
    rcases hbot with ⟨⟨⟨ht, hs⟩, hn⟩, hd⟩
    rw [decodeWithBotRatBits_def, ite_eq_right (by omega), withBotRatTokens_bot, ht, hs, hn, hd]
  · simp only [Bool.and_eq_true, eqBits_eq_decide] at hfin
    simp only [decide_eq_true_eq] at hfin
    simp only [evalBits_cons, evalBits_nil, mul_zero, add_zero, Bool.toNat_true] at hfin
    rw [decodeWithBotRatBits_def, ite_eq_left hfin.1, withBotRatTokens_coe,
      ratTokens_decodeRatBits hfin.2, hfin.1]

lemma withTopRatTokens_decodeWithTopRatBits {tag sgn num den : List Bool}
    (h : isValidExtRatBits tag sgn num den = true) :
    withTopRatTokens (decodeWithTopRatBits tag sgn num den) =
      [evalBits tag, evalBits sgn, evalBits num, evalBits den] := by
  rw [isValidExtRatBits_def] at h
  rcases Bool.or_eq_true_iff.mp h with htop | hfin
  · simp only [Bool.and_eq_true, eqBits_eq_decide] at htop
    simp only [decide_eq_true_eq] at htop
    simp only [evalBits_nil, evalBits_cons, mul_zero, add_zero, Bool.toNat_true] at htop
    rcases htop with ⟨⟨⟨ht, hs⟩, hn⟩, hd⟩
    rw [decodeWithTopRatBits_def, ite_eq_right (by omega), withTopRatTokens_top, ht, hs, hn, hd]
  · simp only [Bool.and_eq_true, eqBits_eq_decide] at hfin
    simp only [decide_eq_true_eq] at hfin
    simp only [evalBits_cons, evalBits_nil, mul_zero, add_zero, Bool.toNat_true] at hfin
    rw [decodeWithTopRatBits_def, ite_eq_left hfin.1, withTopRatTokens_coe,
      ratTokens_decodeRatBits hfin.2, hfin.1]

lemma isValidExtRatBits_withBot (x : WithBot ℚ) :
    isValidExtRatBits
      (encodeBinaryNat ((withBotRatTokens x).getD 0 0))
      (encodeBinaryNat ((withBotRatTokens x).getD 1 0))
      (encodeBinaryNat ((withBotRatTokens x).getD 2 0))
      (encodeBinaryNat ((withBotRatTokens x).getD 3 0)) = true := by
  cases x with
  | bot =>
    simp [withBotRatTokens_bot, isValidExtRatBits_def, eqBits_eq_decide]
  | coe q =>
    simp only [withBotRatTokens_coe, ratTokens_def, List.getD_cons_zero, List.getD_cons_succ]
    rw [isValidExtRatBits_def]
    exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
      ⟨by simp [eqBits_eq_decide], ratTokens_isValidRatBits q⟩))

lemma isValidExtRatBits_withTop (x : WithTop ℚ) :
    isValidExtRatBits
      (encodeBinaryNat ((withTopRatTokens x).getD 0 0))
      (encodeBinaryNat ((withTopRatTokens x).getD 1 0))
      (encodeBinaryNat ((withTopRatTokens x).getD 2 0))
      (encodeBinaryNat ((withTopRatTokens x).getD 3 0)) = true := by
  cases x with
  | top =>
    simp [withTopRatTokens_top, isValidExtRatBits_def, eqBits_eq_decide]
  | coe q =>
    simp only [withTopRatTokens_coe, ratTokens_def, List.getD_cons_zero, List.getD_cons_succ]
    rw [isValidExtRatBits_def]
    exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
      ⟨by simp [eqBits_eq_decide], ratTokens_isValidRatBits q⟩))

lemma ratBoundLe_of_checkRatBoundLeBits {lt ls ln ld ut us un ud : List Bool}
    (hl : isValidExtRatBits lt ls ln ld = true) (hu : isValidExtRatBits ut us un ud = true)
    (hchk : checkRatBoundLeBits lt ls ln ld ut us un ud = true) :
    ratBoundLe (decodeWithBotRatBits lt ls ln ld) (decodeWithTopRatBits ut us un ud) := by
  rw [decodeWithBotRatBits_def, decodeWithTopRatBits_def]
  by_cases hlt1 : evalBits lt = 1
  · by_cases hut1 : evalBits ut = 1
    · rw [ite_eq_left hlt1, ite_eq_left hut1, ratBoundLe_coe_coe]
      have hl_rat : isValidRatBits ls ln ld = true := by
        rw [isValidExtRatBits_def] at hl
        rcases Bool.or_eq_true_iff.mp hl with h0 | h1
        · simp only [Bool.and_eq_true, eqBits_eq_decide] at h0
          simp only [decide_eq_true_eq] at h0
          simp only [evalBits_nil] at h0
          have hlt0 : evalBits lt = 0 := h0.1.1.1
          omega
        · exact (Bool.and_eq_true_iff.mp h1).2
      have hu_rat : isValidRatBits us un ud = true := by
        rw [isValidExtRatBits_def] at hu
        rcases Bool.or_eq_true_iff.mp hu with h0 | h1
        · simp only [Bool.and_eq_true, eqBits_eq_decide] at h0
          simp only [decide_eq_true_eq] at h0
          simp only [evalBits_nil] at h0
          have hut0 : evalBits ut = 0 := h0.1.1.1
          omega
        · exact (Bool.and_eq_true_iff.mp h1).2
      have hld_pos : 0 < evalBits ld := by
        rw [isValidRatBits_def] at hl_rat
        have hcmp := (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl_rat).1).1).2
        rw [cmpBits_eq_decide, evalBits_cons, evalBits_nil, mul_zero, add_zero,
          Bool.toNat_true, decide_eq_true_eq] at hcmp
        omega
      have hud_pos : 0 < evalBits ud := by
        rw [isValidRatBits_def] at hu_rat
        have hcmp := (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu_rat).1).1).2
        rw [cmpBits_eq_decide, evalBits_cons, evalBits_nil, mul_zero, add_zero,
          Bool.toNat_true, decide_eq_true_eq] at hcmp
        omega
      rw [checkRatBoundLeBits_def] at hchk
      simp only [Bool.or_eq_true, Bool.not_eq_true', eqBits_eq_decide, decide_eq_false_iff_not,
        evalBits_cons, evalBits_nil, mul_zero, add_zero, Bool.toNat_true, hlt1, not_true_eq_false,
        hut1, false_or] at hchk
      rw [sLe_eq_decide, evalSigned_sMul, evalSigned_sMul, evalSigned_sFromBit,
        evalSigned_sFromBit, evalSigned_def, evalSigned_def] at hchk
      simp only [evalBits_nil, Nat.cast_zero, sub_zero, decide_eq_true_eq] at hchk
      have hle_z : (if evalBits ls = 1 then -(evalBits ln : ℤ) else (evalBits ln : ℤ)) *
          (evalBits ud : ℤ) ≤
          (if evalBits us = 1 then -(evalBits un : ℤ) else (evalBits un : ℤ)) *
          (evalBits ld : ℤ) := by
        simpa [decide_eq_true_eq] using hchk
      have hle_q : ((if evalBits ls = 1 then -(evalBits ln : ℤ) else (evalBits ln : ℤ)) : ℚ) *
          (evalBits ud : ℚ) ≤
          ((if evalBits us = 1 then -(evalBits un : ℤ) else (evalBits un : ℤ)) : ℚ) *
          (evalBits ld : ℚ) := by exact_mod_cast hle_z
      have hld_q : (0 : ℚ) < evalBits ld := Nat.cast_pos.mpr hld_pos
      have hud_q : (0 : ℚ) < evalBits ud := Nat.cast_pos.mpr hud_pos
      rw [decodeRatBits_def, decodeRatBits_def, div_le_div_iff₀ hld_q hud_q]
      exact hle_q
    · rw [ite_eq_right hut1]; exact ratBoundLe_top _
  · rw [ite_eq_right hlt1]; exact ratBoundLe_bot _

lemma checkRatBoundLeBits_of_ratBoundLe {l : WithBot ℚ} {u : WithTop ℚ}
    (h : ratBoundLe l u) :
    checkRatBoundLeBits
      (encodeBinaryNat ((withBotRatTokens l).getD 0 0))
      (encodeBinaryNat ((withBotRatTokens l).getD 1 0))
      (encodeBinaryNat ((withBotRatTokens l).getD 2 0))
      (encodeBinaryNat ((withBotRatTokens l).getD 3 0))
      (encodeBinaryNat ((withTopRatTokens u).getD 0 0))
      (encodeBinaryNat ((withTopRatTokens u).getD 1 0))
      (encodeBinaryNat ((withTopRatTokens u).getD 2 0))
      (encodeBinaryNat ((withTopRatTokens u).getD 3 0)) = true := by
  rw [checkRatBoundLeBits_def]
  cases l with
  | bot => simp [withBotRatTokens_bot, eqBits_eq_decide]
  | coe a =>
    cases u with
    | top => simp [withTopRatTokens_top, eqBits_eq_decide]
    | coe b =>
      rw [ratBoundLe_coe_coe] at h
      simp only [withBotRatTokens_coe, withTopRatTokens_coe, ratTokens_def,
        List.getD_cons_zero, List.getD_cons_succ, Bool.or_eq_true, Bool.not_eq_true',
        eqBits_eq_decide, evalBits_encodeBinaryNat, evalBits_cons, evalBits_nil, mul_zero,
        add_zero, Bool.toNat_true]
      rw [sLe_eq_decide, evalSigned_sMul, evalSigned_sMul, evalSigned_sFromBit,
        evalSigned_sFromBit, evalSigned_def, evalSigned_def]
      simp only [evalBits_encodeBinaryNat, evalBits_nil, Nat.cast_zero, sub_zero,
        decide_eq_true_eq]
      have ha_eq : (if (if a < 0 then 1 else 0) = 1 then -(a.num.natAbs : ℤ)
          else (a.num.natAbs : ℤ)) = a.num := by
        by_cases ha : a < 0
        · have han : a.num < 0 := by
            by_contra hge
            have hq_nn : (0 : ℚ) ≤ (a.num : ℤ) := by exact_mod_cast Int.not_lt.mp hge
            have ha_nn : 0 ≤ a := by
              rw [← Rat.num_div_den a]; exact div_nonneg hq_nn (Nat.cast_nonneg _)
            exact ha.not_ge ha_nn
          simp [ha, Int.ofNat_natAbs_of_nonpos han.le]
        · have hap : 0 ≤ a.num := Rat.num_nonneg.mpr (not_lt.mp ha)
          simp [ha, Int.natAbs_of_nonneg hap]
      have hb_eq : (if (if b < 0 then 1 else 0) = 1 then -(b.num.natAbs : ℤ)
          else (b.num.natAbs : ℤ)) = b.num := by
        by_cases hb : b < 0
        · have hbn : b.num < 0 := by
            by_contra hge
            have hq_nn : (0 : ℚ) ≤ (b.num : ℤ) := by exact_mod_cast Int.not_lt.mp hge
            have hb_nn : 0 ≤ b := by
              rw [← Rat.num_div_den b]; exact div_nonneg hq_nn (Nat.cast_nonneg _)
            exact hb.not_ge hb_nn
          simp [hb, Int.ofNat_natAbs_of_nonpos hbn.le]
        · have hbp : 0 ≤ b.num := Rat.num_nonneg.mpr (not_lt.mp hb)
          simp [hb, Int.natAbs_of_nonneg hbp]
      have hdiv : (a.num : ℚ) / (a.den : ℚ) ≤ (b.num : ℚ) / (b.den : ℚ) := by
        simpa [Rat.num_div_den] using h
      have hmul_q : (a.num : ℚ) * (b.den : ℚ) ≤ (b.num : ℚ) * (a.den : ℚ) :=
        (div_le_div_iff₀ (Nat.cast_pos.mpr a.den_pos) (Nat.cast_pos.mpr b.den_pos)).mp hdiv
      have hmul_z : a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) := by exact_mod_cast hmul_q
      rw [ha_eq, hb_eq]
      exact Or.inr hmul_z

/-! ### 2. Weak Connectivity Equivalence and Partial Canonical Parser -/

lemma isWeaklyConnectedBits_iff {L : List Bool} {nV nE : ℕ}
    (hnV : evalBitsBounded L.length (nthBinTokenBits L 0) = nV)
    (hnE : evalBitsBounded L.length (nthBinTokenBits L 1) = nE)
    (hnV_pos : 0 < nV)
    (src dst : Fin nE → Fin nV)
    (hsrc : ∀ e : Fin nE, evalBits (nthBinTokenBits L (2 + 13 * e.1)) = (src e).1)
    (hdst : ∀ e : Fin nE, evalBits (nthBinTokenBits L (2 + 13 * e.1 + 1)) = (dst e).1)
    (hnl : ∀ e : Fin nE, src e ≠ dst e) :
    isWeaklyConnectedBits L = true ↔ (underlyingSimpleGraph src dst).Connected := by
  let init0 : List Bool → List Bool := fun L' ↦
    (List.range (evalBitsBounded L'.length (nthBinTokenBits L' 0))).map fun v ↦ decide (v = 0)
  let Rk (k : ℕ) : List Bool := iterUnary bfsStep init0 L k
  let Reach (k : ℕ) (v : Fin nV) : Prop := (Rk k).getD v.1 false = true
  have hlen : ∀ k, (Rk k).length = nV := fun k ↦ by
    induction k with
    | zero => simp [Rk, init0, hnV]
    | succ k _ =>
      dsimp only [Rk]
      rw [iterUnary_succ]
      simp [bfsStep_def, hnV]
  have hR0 : ∀ v : Fin nV, Reach 0 v ↔ v = ⟨0, hnV_pos⟩ := fun v ↦ by
    simp only [Reach, Rk, iterUnary_zero, init0, hnV, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_range]; exact v.isLt),
      List.getElem_range, Option.map_some, Option.getD_some, decide_eq_true_eq, Fin.ext_iff]
  have hstep : ∀ k (v : Fin nV), Reach (k + 1) v ↔
      Reach k v ∨ ∃ u : Fin nV, Reach k u ∧ (underlyingSimpleGraph src dst).Adj u v := fun k v ↦ by
    change ((iterUnary bfsStep init0 L (k + 1)).getD v.1 false = true) ↔ _
    rw [iterUnary_succ, bfsStep_def]
    dsimp only
    rw [hnV, hnE, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact v.isLt), List.getElem_range,
      Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (hr | ⟨e, he, hru⟩)
      · exact Or.inl hr
      · rw [List.any_eq_true] at hru
        rcases hru with ⟨u, hu, hcond⟩
        simp only [List.mem_range] at he hu
        simp only [Bool.and_eq_true, Bool.or_eq_true, eqBits_eq_decide, evalBits_encodeBinaryNat,
          decide_eq_true_eq] at hcond
        let ef : Fin nE := ⟨e, he⟩
        let uf : Fin nV := ⟨u, hu⟩
        have hsd : (src ef = uf ∧ dst ef = v) ∨ (src ef = v ∧ dst ef = uf) := by
          rcases hcond.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · left; exact ⟨Fin.ext ((hsrc ef).symm.trans hs), Fin.ext ((hdst ef).symm.trans hd)⟩
          · right; exact ⟨Fin.ext ((hsrc ef).symm.trans hs), Fin.ext ((hdst ef).symm.trans hd)⟩
        have huv : uf ≠ v := by
          rcases hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hnl ef
          · rw [← h1, ← h2]; exact (hnl ef).symm
        exact Or.inr ⟨uf, hcond.1, huv, ef, hsd⟩
    · rintro (hr | ⟨u, hu, _, e, hsd⟩)
      · exact Or.inl hr
      · right
        refine ⟨e.1, List.mem_range.mpr e.isLt, List.any_eq_true.mpr ⟨u.1,
          List.mem_range.mpr u.isLt, Bool.and_eq_true_iff.mpr ⟨hu, ?_⟩⟩⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, eqBits_eq_decide, evalBits_encodeBinaryNat,
          decide_eq_true_eq]
        rcases hsd with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · left; exact ⟨by rw [hsrc, hs], by rw [hdst, hd]⟩
        · right; exact ⟨by rw [hsrc, hs], by rw [hdst, hd]⟩
  have hmono : ∀ {k₁ k₂} (h : k₁ ≤ k₂) (v : Fin nV), Reach k₁ v → Reach k₂ v := by
    intro k₁ k₂ h
    induction h with
    | refl => exact fun _ hv ↦ hv
    | step _ ih => exact fun v hv ↦ (hstep _ v).mpr (Or.inl (ih v hv))
  have hsound : ∀ k (v : Fin nV), Reach k v →
      (underlyingSimpleGraph src dst).Reachable ⟨0, hnV_pos⟩ v := by
    intro k
    induction k with
    | zero => intro v hv; rw [(hR0 v).mp hv]
    | succ k ih =>
      intro v hv
      rcases (hstep k v).mp hv with hprev | ⟨u, hu, hadj⟩
      · exact ih v hprev
      · exact (ih u hu).trans hadj.reachable
  rw [isWeaklyConnectedBits_def, hnV]
  change ((List.range nV).all fun v ↦ (Rk nV).getD v false) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro hall
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨0, hnV_pos⟩, fun v ↦ hsound nV v (hall v.1 (List.mem_range.mpr v.isLt))⟩
  · intro hconn v hv
    let vf : Fin nV := ⟨v, List.mem_range.mp hv⟩
    change Reach nV vf
    classical
    let S (k : ℕ) : Finset (Fin nV) := Finset.univ.filter fun u ↦ Reach k u
    have hS0 : 1 ≤ (S 0).card :=
      Finset.card_pos.mpr ⟨⟨0, hnV_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hR0 _).mpr rfl⟩⟩
    have hS_mono : ∀ k, S k ⊆ S (k + 1) := fun k u hu ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hstep k u).mpr (Or.inl (Finset.mem_filter.mp hu).2)⟩
    by_cases hex : ∃ k < nV, S (k + 1) = S k
    · rcases hex with ⟨k, hk, hfix⟩
      have hadj_closed : ∀ {u w : Fin nV}, Reach k u → (underlyingSimpleGraph src dst).Adj u w →
          Reach k w := fun {u w} hu hadj ↦ by
        have hw : w ∈ S (k + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hstep k w).mpr (Or.inr ⟨u, hu, hadj⟩)⟩
        rw [hfix] at hw
        exact (Finset.mem_filter.mp hw).2
      have hwalk : ∀ {a b : Fin nV}, (underlyingSimpleGraph src dst).Walk a b →
          Reach k a → Reach k b := fun {a b} p ha ↦ by
        induction p with
        | nil => exact ha
        | cons h _ ih => exact ih (hadj_closed ha h)
      obtain ⟨p⟩ := hconn ⟨0, hnV_pos⟩ vf
      exact hmono (by omega : k ≤ nV) vf (hwalk p (hmono (Nat.zero_le k) _ ((hR0 _).mpr rfl)))
    · push Not at hex
      have hcard : ∀ k ≤ nV, (S 0).card + k ≤ (S k).card := fun k hk ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have hss : S k ⊂ S (k + 1) := ssubset_iff_subset_ne.mpr
            ⟨hS_mono k, fun h ↦ hex k (by omega) h.symm⟩
          have hlt := Finset.card_lt_card hss
          have := ih (by omega)
          omega
      have hle_univ : (S nV).card ≤ nV :=
        (Finset.card_le_univ _).trans (by simp)
      have hge := hcard nV le_rfl
      omega

lemma evalBits_tok_eq_of_canon {L : List Bool} {nTok nV nE : ℕ}
    (hcount : nTok = 2 + 13 * nE + 8 * nV) (hntok : nTok = binTokenCount L)
    (hnV : nV = evalBitsBounded L.length (nthBinTokenBits L 0))
    (hnE : nE = evalBitsBounded L.length (nthBinTokenBits L 1)) :
    evalBits (nthBinTokenBits L 0) = nV ∧ evalBits (nthBinTokenBits L 1) = nE := by
  have hle_len : binTokenCount L ≤ L.length := by
    change ((List.range (L.length / 2)).filter _).length ≤ L.length
    exact (List.length_filter_le _ _).trans (by simp; omega)
  have hnV_le : nV ≤ L.length := by omega
  have hnE_le : nE ≤ L.length := by omega
  have h0 : evalBits (nthBinTokenBits L 0) = nV := by
    rw [hnV, evalBitsBounded_eq] at hnV_le ⊢
    omega
  have h1 : evalBits (nthBinTokenBits L 1) = nE := by
    rw [hnE, evalBitsBounded_eq] at hnE_le ⊢
    omega
  exact ⟨h0, h1⟩

/-- Partial canonical decoder from valid binary bitstrings `L` (`isValidRatNetworkBits L = true`)
to `RatNetworkInput`. -/
def parseRatNetworkBits (L : List Bool) : Option RatNetworkInput :=
  if h : isValidRatNetworkBits L = true then
    let tok := nthBinTokenBits L
    let nV := evalBits (tok 0)
    let nE := evalBits (tok 1)
    have hV : isValidRatNetworkBits L = true := h
    have hn : nV = evalBitsBounded L.length (tok 0) ∧ nE = evalBitsBounded L.length (tok 1) ∧
        1 ≤ nV ∧ binTokenCount L = 2 + 13 * nE + 8 * nV := by
      rw [isValidRatNetworkBits_def] at hV
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
      obtain ⟨⟨⟨⟨⟨_, hv⟩, hc⟩, _⟩, _⟩, _⟩ := hV
      have hev := evalBits_tok_eq_of_canon hc rfl rfl rfl
      exact ⟨hev.1, hev.2, hv.trans_eq hev.1.symm, hc.trans (by rw [← hev.1, ← hev.2])⟩
    have hGraph : (∀ e : Fin nE, evalBits (tok (2 + 13 * e.1)) < nV ∧
        evalBits (tok (2 + 13 * e.1 + 1)) < nV ∧
        evalBits (tok (2 + 13 * e.1)) ≠ evalBits (tok (2 + 13 * e.1 + 1))) ∧
        (∀ e₁ e₂ : Fin nE, e₁ = e₂ ∨ ¬((evalBits (tok (2 + 13 * e₁.1)) =
          evalBits (tok (2 + 13 * e₂.1)) ∧ evalBits (tok (2 + 13 * e₁.1 + 1)) =
          evalBits (tok (2 + 13 * e₂.1 + 1))) ∨ (evalBits (tok (2 + 13 * e₁.1)) =
          evalBits (tok (2 + 13 * e₂.1 + 1)) ∧ evalBits (tok (2 + 13 * e₁.1 + 1)) =
          evalBits (tok (2 + 13 * e₂.1))))) ∧
        isWeaklyConnectedBits L = true := by
      rw [isValidRatNetworkBits_def] at hV
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
        Bool.or_eq_true, decide_eq_true_eq, cmpBits_eq_decide, eqBits_eq_decide,
        evalBits_encodeBinaryNat] at hV
      obtain ⟨⟨⟨_, ⟨⟨hb, ha⟩, hwc⟩⟩, _⟩, _⟩ := hV
      refine ⟨fun e ↦ ?_, fun e₁ e₂ ↦ ?_, hwc⟩
      · have hbe := hb e.1 (hn.2.1 ▸ e.isLt)
        simp only [decide_eq_false_iff_not] at hbe
        rw [show evalBitsBounded L.length (nthBinTokenBits L 0) = nV from hn.1.symm] at hbe
        dsimp only [tok]
        exact ⟨by omega, by omega, hbe.2⟩
      · have hae := ha e₁.1 (hn.2.1 ▸ e₁.isLt) e₂.1 (hn.2.1 ▸ e₂.isLt)
        rcases hae with h12 | h12
        · exact Or.inl (Fin.ext h12)
        · refine Or.inr fun hpair ↦ ?_
          dsimp only [tok] at hpair
          rcases hpair with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd] at h12
    have hEdge : ∀ e : Fin nE,
        let base := 2 + 13 * e.1
        isValidPosRatBits (tok (base + 2)) (tok (base + 3)) (tok (base + 4)) = true ∧
        isValidExtRatBits (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) (tok (base + 8)) =
          true ∧
        isValidExtRatBits (tok (base + 9)) (tok (base + 10)) (tok (base + 11)) (tok (base + 12)) =
          true ∧
        checkRatBoundLeBits (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) (tok (base + 8))
          (tok (base + 9)) (tok (base + 10)) (tok (base + 11)) (tok (base + 12)) = true := by
      intro e
      rw [isValidRatNetworkBits_def] at hV
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hV
      have he := hV.1.2 e.1 (hn.2.1 ▸ e.isLt)
      exact ⟨he.1.1.1, he.1.1.2, he.1.2, he.2⟩
    have hVert : ∀ v : Fin nV,
        let base := 2 + 13 * nE + 8 * v.1
        isValidExtRatBits (tok base) (tok (base + 1)) (tok (base + 2)) (tok (base + 3)) = true ∧
        isValidExtRatBits (tok (base + 4)) (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) =
          true ∧
        checkRatBoundLeBits (tok base) (tok (base + 1)) (tok (base + 2)) (tok (base + 3))
          (tok (base + 4)) (tok (base + 5)) (tok (base + 6)) (tok (base + 7)) = true := by
      intro v
      rw [isValidRatNetworkBits_def] at hV
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hV
      have hv := hV.2 v.1 (hn.1 ▸ v.isLt)
      rw [← hn.2.1] at hv
      exact ⟨hv.1.1, hv.1.2, hv.2⟩
    let src : Fin nE → Fin nV := fun e ↦ ⟨evalBits (tok (2 + 13 * e.1)), (hGraph.1 e).1⟩
    let dst : Fin nE → Fin nV := fun e ↦ ⟨evalBits (tok (2 + 13 * e.1 + 1)), (hGraph.1 e).2.1⟩
    have hnl : ∀ e : Fin nE, src e ≠ dst e := fun e heq ↦
      (hGraph.1 e).2.2 (congrArg Fin.val heq)
    some
      { numV := nV
        numE := nE
        src := src
        dst := dst
        noLoop := hnl
        antiSymm := fun e₁ e₂ hpair ↦ by
          rcases hGraph.2.1 e₁ e₂ with rfl | hnot
          · rfl
          · exfalso; apply hnot
            rcases hpair with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · left; exact ⟨congrArg Fin.val hs, congrArg Fin.val hd⟩
            · right; exact ⟨congrArg Fin.val hs, congrArg Fin.val hd⟩
        weaklyConnected :=
          (isWeaklyConnectedBits_iff hn.1.symm hn.2.1.symm hn.2.2.1 src dst (fun _ ↦ rfl)
            (fun _ ↦ rfl) hnl).mp hGraph.2.2
        b := fun e ↦ decodeRatBits (tok (2 + 13 * e.1 + 2)) (tok (2 + 13 * e.1 + 3))
          (tok (2 + 13 * e.1 + 4))
        hb := fun e ↦ by
          have hp := (hEdge e).1
          rw [isValidPosRatBits_def] at hp
          simp only [Bool.and_eq_true, eqBits_eq_decide, cmpBits_eq_decide,
            coprimeBits_eq_decide] at hp
          simp only [decide_eq_true_eq] at hp
          simp only [evalBits_nil, evalBits_cons, mul_zero, add_zero, Bool.toNat_true] at hp
          rw [decodeRatBits_def, ite_eq_right (by rw [hp.1.1.1]; decide), Int.cast_natCast]
          exact div_pos (Nat.cast_pos.mpr hp.1.1.2) (Nat.cast_pos.mpr hp.1.2)
        pLower := fun v ↦
          let base := 2 + 13 * nE + 8 * v.1
          decodeWithBotRatBits (tok base) (tok (base + 1)) (tok (base + 2)) (tok (base + 3))
        pUpper := fun v ↦
          let base := 2 + 13 * nE + 8 * v.1
          decodeWithTopRatBits (tok (base + 4)) (tok (base + 5)) (tok (base + 6)) (tok (base + 7))
        hp := fun v ↦ ratBoundLe_of_checkRatBoundLeBits (hVert v).1 (hVert v).2.1 (hVert v).2.2
        fLower := fun e ↦
          let base := 2 + 13 * e.1
          decodeWithBotRatBits (tok (base + 5)) (tok (base + 6)) (tok (base + 7))
            (tok (base + 8))
        fUpper := fun e ↦
          let base := 2 + 13 * e.1
          decodeWithTopRatBits (tok (base + 9)) (tok (base + 10)) (tok (base + 11))
            (tok (base + 12))
        hf := fun e ↦ ratBoundLe_of_checkRatBoundLeBits (hEdge e).2.1 (hEdge e).2.2.1
          (hEdge e).2.2.2 }
  else
    none

lemma parseRatNetworkBits_isSome_iff (L : List Bool) :
    (parseRatNetworkBits L).isSome ↔ isValidRatNetworkBits L = true := by
  by_cases h : isValidRatNetworkBits L = true
  · simp [parseRatNetworkBits, h]
  · simp [parseRatNetworkBits, h]

lemma parseRatNetworkBits_eq_none_iff (L : List Bool) :
    parseRatNetworkBits L = none ↔ isValidRatNetworkBits L = false := by
  by_cases h : isValidRatNetworkBits L = true
  · simp [parseRatNetworkBits, h]
  · have hf : isValidRatNetworkBits L = false := Bool.eq_false_iff.mpr h
    simp [parseRatNetworkBits, hf]

lemma parseRatNetworkBits_spec {L : List Bool} {G : RatNetworkInput}
    (hp : parseRatNetworkBits L = some G) :
    isValidRatNetworkBits L = true ∧
    G.numV = evalBits (nthBinTokenBits L 0) ∧
    G.numE = evalBits (nthBinTokenBits L 1) ∧
    (∀ e : Fin G.numE,
      (G.src e).1 = evalBits (nthBinTokenBits L (2 + 13 * e.1)) ∧
      (G.dst e).1 = evalBits (nthBinTokenBits L (2 + 13 * e.1 + 1)) ∧
      G.b e = decodeRatBits (nthBinTokenBits L (2 + 13 * e.1 + 2))
        (nthBinTokenBits L (2 + 13 * e.1 + 3)) (nthBinTokenBits L (2 + 13 * e.1 + 4)) ∧
      G.fLower e = decodeWithBotRatBits (nthBinTokenBits L (2 + 13 * e.1 + 5))
        (nthBinTokenBits L (2 + 13 * e.1 + 6)) (nthBinTokenBits L (2 + 13 * e.1 + 7))
        (nthBinTokenBits L (2 + 13 * e.1 + 8)) ∧
      G.fUpper e = decodeWithTopRatBits (nthBinTokenBits L (2 + 13 * e.1 + 9))
        (nthBinTokenBits L (2 + 13 * e.1 + 10)) (nthBinTokenBits L (2 + 13 * e.1 + 11))
        (nthBinTokenBits L (2 + 13 * e.1 + 12))) ∧
    (∀ v : Fin G.numV,
      G.pLower v = decodeWithBotRatBits (nthBinTokenBits L (2 + 13 * G.numE + 8 * v.1))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v.1 + 1))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v.1 + 2))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v.1 + 3)) ∧
      G.pUpper v = decodeWithTopRatBits (nthBinTokenBits L (2 + 13 * G.numE + 8 * v.1 + 4))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v.1 + 5))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v.1 + 6))
        (nthBinTokenBits L (2 + 13 * G.numE + 8 * v.1 + 7))) := by
  by_cases h : isValidRatNetworkBits L = true
  · simp only [parseRatNetworkBits, h, ↓reduceDIte, Option.some.injEq] at hp
    subst hp
    refine ⟨h, rfl, rfl, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  · simp [parseRatNetworkBits, h] at hp

end Parser

end Papers.arxiv_2308_07396
