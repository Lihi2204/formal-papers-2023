module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06873.ExtendedChecksHist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fused Last-Prime Projection and Histogram-to-Coefficient Bridge

Proofs of the fused final-prime tree projection (`applyLastPrimeTree_spec`), the SIMD popcount
histogram-to-coefficient transform (`histProjection_spec`, `histProjection_eq`), and the
`dpEvenGapCoeff` bridge theorems (`dpEvenGapCoeff_of_nil`, `dpEvenGapCoeff_of_cons`).

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

private theorem ite_t {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_f {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private theorem ldiff_zero_right (x : ℕ) : Nat.ldiff x 0 = x :=
  Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide), Nat.zero_testBit]; simp

private theorem getD_eq_zero_of_le {l : List ℕ} {q : ℕ} (hq : l.length ≤ q) :
    l.getD q 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hq]

/-! ### 1. Fused final-prime tree projection (`applyLastPrimeTree_spec`) -/

private theorem applyLastPrimeTree_leaf_spec {L W fuel K s hiMask hiOnes : ℕ}
    (hW : 0 < W) (hs : s < 2 ^ (W * 2 ^ L)) (hK : K ≤ 4 * fuel)
    (hhi : hiMask < 2 ^ K) (hones : hiOnes = popcountNat hiMask)
    (splits : List (ℕ × ℕ)) (hsplits : ∀ p ∈ splits, p.1 < 2 ^ K ∧ p.2 < 2 ^ L)
    (hmass : splits.length * (∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) < 2 ^ W) :
    let specs := getBitSpecs L W
    let lp := buildLastPrimePlan specs splits
    let res := applyLastPrimeTree fuel lp hiMask (2 ^ K) hiOnes (.leaf s)
    let splits0 := splits.filter fun p ↦ p.1 == 0 && p.2 == 0
    let splitsHi := splits.filter fun p ↦ p.1 != 0 && p.2 == 0
    let splitsBoth := splits.filter fun p ↦ p.1 != 0 && p.2 != 0
    let ms := ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo
    res.length ≤ K + 1 ∧
    TotalMassBound L W ((splits0.length + splitsHi.length + splitsBoth.length) * ms) res ∧
    ∀ q lo, lo < 2 ^ L →
      slotGet W (res.getD q 0) lo =
        (splits0.map fun cm ↦
          ∑ lo' ∈ Finset.range (2 ^ L),
            if popcountNat (Nat.ldiff hiMask cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
              slotGet W s lo' else 0).sum +
        (splitsHi.map fun cm ↦
          ∑ lo' ∈ Finset.range (2 ^ L),
            if popcountNat (Nat.ldiff hiMask cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
              slotGet W s lo' else 0).sum +
        (splitsBoth.map fun cm ↦
          ∑ lo' ∈ Finset.range (2 ^ L),
            if popcountNat (Nat.ldiff hiMask cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
              slotGet W s lo' else 0).sum := by
  intro specs lp res splits0 splitsHi splitsBoth ms
  change splits.length * ms < 2 ^ W at hmass
  have hones_le : hiOnes ≤ K := hones ▸ popcountNat_lt_le hhi
  have hlen_part : splits0.length + splitsHi.length + splitsBoth.length ≤ splits.length := by
    have h4 := filter_four_way splits (fun _ ↦ 1)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h4
    change splits0.length + splitsHi.length +
      (splits.filter fun p ↦ p.1 == 0 && p.2 != 0).length + splitsBoth.length = splits.length at h4
    omega
  dsimp only [res]
  rw [applyLastPrimeTree_leaf]
  have hlp_zero : lp.zeroCnt = splits0.length := buildLastPrimePlan_zeroCnt specs splits
  have hlp_hi : lp.hiOnly = splitsHi.map Prod.fst := buildLastPrimePlan_hiOnly specs splits
  have hlp_both : lp.both = splitsBoth.map fun p ↦ (p.1, extractBitSpecsAux specs p.2) :=
    buildLastPrimePlan_both specs splits
  let cnts0 := if lp.zeroCnt == 0 then [] else addAtIdx hiOnes lp.zeroCnt []
  have hcnts0_len : cnts0.length ≤ hiOnes + 1 := by
    by_cases h0 : (lp.zeroCnt == 0) = true
    · simp [cnts0, h0]
    · rw [show cnts0 = addAtIdx hiOnes lp.zeroCnt [] from ite_f h0]
      simpa using addAtIdx_length_le hiOnes lp.zeroCnt []
  have hcnts0_get : ∀ q, cnts0.getD q 0 = if q == hiOnes then lp.zeroCnt else 0 := by
    intro q
    by_cases h0 : (lp.zeroCnt == 0) = true
    · simp [cnts0, beq_iff_eq.mp h0]
    · rw [show cnts0 = addAtIdx hiOnes lp.zeroCnt [] from ite_f h0, addAtIdx_getD]
      simp
  have hcnts0_sum : ∑ q ∈ Finset.range cnts0.length, cnts0.getD q 0 = lp.zeroCnt := by
    by_cases h0 : (lp.zeroCnt == 0) = true
    · simp [cnts0, beq_iff_eq.mp h0]
    · let N := max cnts0.length (hiOnes + 1)
      rw [← sum_range_eq_of_getD_zero (le_max_left cnts0.length (hiOnes + 1)) (fun x ↦ x) rfl]
      simp_rw [hcnts0_get]
      rw [Finset.sum_eq_single hiOnes]
      · simp
      · intro q _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega : hiOnes < N)) hn
  let cnts1 := countHiTargets fuel hiMask hiOnes lp.hiOnly cnts0
  rcases countHiTargets_spec hK hhi hones lp.hiOnly cnts0 with ⟨hcnts1_len, hcnts1_get, hcnts1_sum⟩
  change cnts1.length ≤ max cnts0.length (hiOnes + 1) at hcnts1_len
  have hcnts1_len' : cnts1.length ≤ K + 1 := by omega
  have hcnts1_sum' : ∑ q ∈ Finset.range cnts1.length, cnts1.getD q 0 =
      splits0.length + splitsHi.length := by
    change ∑ q ∈ Finset.range cnts1.length, cnts1.getD q 0 = _ at hcnts1_sum
    rw [hcnts1_sum, hcnts0_sum, hlp_zero, hlp_hi, List.length_map]
  let scaled := scaleListNat s cnts1
  have hmul_spec (q : ℕ) : cnts1.getD q 0 * s < 2 ^ (W * 2 ^ L) ∧
      ∀ lo, slotGet W (cnts1.getD q 0 * s) lo = cnts1.getD q 0 * slotGet W s lo := by
    refine slotGet_mul hs fun lo hlo ↦ ?_
    have hq_le : cnts1.getD q 0 ≤ splits0.length + splitsHi.length := by
      rw [← hcnts1_sum']
      by_cases hq : q < cnts1.length
      · exact Finset.single_le_sum (f := fun i ↦ cnts1.getD i 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hq)
      · rw [getD_eq_zero_of_le (Nat.le_of_not_lt hq)]; exact Nat.zero_le _
    have hlo_le : slotGet W s lo ≤ ms :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
    have hprod : cnts1.getD q 0 * slotGet W s lo ≤ splits.length * ms :=
      Nat.mul_le_mul (le_trans hq_le (by omega)) hlo_le
    omega
  have hscaled_mb : TotalMassBound L W ((splits0.length + splitsHi.length) * ms) scaled := by
    refine ⟨fun q ↦ ?_, ?_⟩
    · dsimp only [scaled]; rw [scaleListNat_getD]; exact (hmul_spec q).1
    · dsimp only [scaled]; rw [scaleListNat_length]
      refine le_of_eq ?_
      calc ∑ q ∈ Finset.range cnts1.length, ∑ lo ∈ Finset.range (2 ^ L),
            slotGet W ((scaleListNat s cnts1).getD q 0) lo
        _ = ∑ q ∈ Finset.range cnts1.length, ∑ lo ∈ Finset.range (2 ^ L),
            cnts1.getD q 0 * slotGet W s lo :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun lo _ ↦ by
            rw [scaleListNat_getD, (hmul_spec q).2]
        _ = ∑ q ∈ Finset.range cnts1.length, cnts1.getD q 0 * ms :=
          Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.mul_sum]
        _ = (splits0.length + splitsHi.length) * ms := by
          rw [← Finset.sum_mul, hcnts1_sum']
  have hboth_cm : ∀ p ∈ lp.both, ∃ cm < 2 ^ L, p.2 = extractBitSpecsAux specs cm := by
    intro p hp
    rw [hlp_both, List.mem_map] at hp
    obtain ⟨cm, hcm, rfl⟩ := hp
    exact ⟨cm.2, (hsplits cm (List.mem_filter.mp hcm).1).2, rfl⟩
  have hboth_mass : (splits0.length + splitsHi.length) * ms + lp.both.length * ms < 2 ^ W := by
    rw [hlp_both, List.length_map, ← Nat.add_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right ms hlen_part) hmass
  rcases addBothLeaves_spec hW hs hK hhi hones lp.both hboth_cm scaled hscaled_mb hboth_mass with
    ⟨hres_len, hres_mb, hres_get⟩
  rw [hlp_both, List.length_map, ← Nat.add_mul] at hres_mb
  refine ⟨le_trans hres_len (max_le (by dsimp only [scaled]; rw [scaleListNat_length]; omega)
    (by omega)), hres_mb, fun q lo hlo ↦ ?_⟩
  rw [hres_get q lo hlo]
  dsimp only [scaled]
  rw [scaleListNat_getD, (hmul_spec q).2]
  dsimp only [cnts1]
  rw [hcnts1_get q, hcnts0_get q, hlp_zero, hlp_hi, hlp_both, Nat.add_mul]
  have hsum0 : (splits0.map fun cm ↦ ∑ lo' ∈ Finset.range (2 ^ L),
      if popcountNat (Nat.ldiff hiMask cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
        slotGet W s lo' else 0).sum =
      (if q == hiOnes then splits0.length else 0) * slotGet W s lo := by
    have hmap : splits0.map (fun cm ↦ ∑ lo' ∈ Finset.range (2 ^ L),
        if popcountNat (Nat.ldiff hiMask cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
          slotGet W s lo' else 0) =
        splits0.map (fun _ ↦ if q == hiOnes then slotGet W s lo else 0) := by
      refine List.map_congr_left fun cm hcm ↦ ?_
      have hpred := (List.mem_filter.mp hcm).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rw [hpred.1, hpred.2, ldiff_zero_right, ← hones]
      by_cases hq : q = hiOnes
      · simp only [hq, beq_self_eq_true, ↓reduceIte, true_and]
        rw [Finset.sum_eq_single lo]
        · simp [ldiff_zero_right]
        · intro lo' _ hne; simp [ldiff_zero_right, hne]
        · intro hn; exact absurd (Finset.mem_range.mpr hlo) hn
      · simp [hq, Ne.symm hq]
    rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul]
    split_ifs <;> simp
  have hsumHi : (splitsHi.map fun cm ↦ ∑ lo' ∈ Finset.range (2 ^ L),
      if popcountNat (Nat.ldiff hiMask cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
        slotGet W s lo' else 0).sum =
      ((splitsHi.map Prod.fst).map fun hiCm ↦
        if popcountNat (Nat.ldiff hiMask hiCm) == q then 1 else 0).sum * slotGet W s lo := by
    rw [List.map_map, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun cm hcm ↦ ?_)
    have hpred := (List.mem_filter.mp hcm).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rw [hpred.2]
    by_cases hq : popcountNat (Nat.ldiff hiMask cm.1) = q
    · simp only [hq, beq_self_eq_true, ↓reduceIte, true_and, Function.comp_def, Nat.one_mul]
      rw [Finset.sum_eq_single lo]
      · simp [ldiff_zero_right]
      · intro lo' _ hne; simp [ldiff_zero_right, hne]
      · intro hn; exact absurd (Finset.mem_range.mpr hlo) hn
    · simp [hq]
  have hsumBoth : (splitsBoth.map fun cm ↦ ∑ lo' ∈ Finset.range (2 ^ L),
      if popcountNat (Nat.ldiff hiMask cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
        slotGet W s lo' else 0).sum =
      ((splitsBoth.map fun p ↦ (p.1, extractBitSpecsAux specs p.2)).map fun p ↦
        if popcountNat (Nat.ldiff hiMask p.1) == q then
          slotGet W (clearSimdBits s p.2) lo else 0).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun cm hcm ↦ ?_)
    have hcm_lt := (hsplits cm (List.mem_filter.mp hcm).1).2
    have hpos : 0 < splits.length := List.length_pos_of_mem (List.mem_filter.mp hcm).1
    have hms_le : ms ≤ splits.length * ms := Nat.le_mul_of_pos_left ms hpos
    have hclr := (clearSimdBits_extractBitSpecsAux hW hs (lt_of_le_of_lt hms_le hmass) hcm_lt).2.2
      lo hlo
    dsimp only [Function.comp_def]
    split_ifs with hq
    · simpa [hq] using hclr.symm
    · simp [hq]
  rw [hsum0, hsumHi, hsumBoth]

private theorem applyLastPrimeTree_aux {L W fuel K : ℕ}
    (hW : 0 < W) (hK : K ≤ 4 * fuel)
    (splits : List (ℕ × ℕ)) (hsplits : ∀ p ∈ splits, p.1 < 2 ^ K ∧ p.2 < 2 ^ L) :
    ∀ d b hiMask hiOnes : ℕ, b + d = K → hiMask < 2 ^ b → hiOnes = popcountNat hiMask →
    ∀ t : HTrie, TrieWF L W d t → splits.length * trieMass L W d t < 2 ^ W →
      let specs := getBitSpecs L W
      let lp := buildLastPrimePlan specs splits
      let res := applyLastPrimeTree fuel lp hiMask (2 ^ b) hiOnes t
      let splits0 := splits.filter fun p ↦ p.1 == 0 && p.2 == 0
      let splitsHi := splits.filter fun p ↦ p.1 != 0 && p.2 == 0
      let splitsBoth := splits.filter fun p ↦ p.1 != 0 && p.2 != 0
      res.length ≤ K + 1 ∧
      TotalMassBound L W
        ((splits0.length + splitsHi.length + splitsBoth.length) * trieMass L W d t) res ∧
      ∀ q lo, lo < 2 ^ L →
        slotGet W (res.getD q 0) lo =
          (splits0.map fun cm ↦
            ∑ hi'' ∈ Finset.range (2 ^ d), ∑ lo' ∈ Finset.range (2 ^ L),
              if popcountNat (Nat.ldiff (2 ^ b * hi'' + hiMask) cm.1) == q ∧
                  Nat.ldiff lo' cm.2 == lo then
                trieGet W d t hi'' lo' else 0).sum +
          (splitsHi.map fun cm ↦
            ∑ hi'' ∈ Finset.range (2 ^ d), ∑ lo' ∈ Finset.range (2 ^ L),
              if popcountNat (Nat.ldiff (2 ^ b * hi'' + hiMask) cm.1) == q ∧
                  Nat.ldiff lo' cm.2 == lo then
                trieGet W d t hi'' lo' else 0).sum +
          (splitsBoth.map fun cm ↦
            ∑ hi'' ∈ Finset.range (2 ^ d), ∑ lo' ∈ Finset.range (2 ^ L),
              if popcountNat (Nat.ldiff (2 ^ b * hi'' + hiMask) cm.1) == q ∧
                  Nat.ldiff lo' cm.2 == lo then
                trieGet W d t hi'' lo' else 0).sum := by
  intro d
  induction d with
  | zero =>
    intro b hiMask hiOnes hbd hhi hones t ht hmass
    obtain rfl : b = K := by omega
    cases t with
    | empty =>
      refine ⟨by simp [applyLastPrimeTree_empty], ?_, fun q lo _ ↦ ?_⟩
      · simpa [applyLastPrimeTree_empty, trieMass_zero_empty] using totalMassBound_nil L W 0
      · simp [applyLastPrimeTree_empty, slotGet_zero, trieGet_empty]
    | leaf s =>
      rw [TrieWF_zero_leaf] at ht
      rw [trieMass_zero_leaf] at hmass ⊢
      have hl := applyLastPrimeTree_leaf_spec hW ht hK hhi hones splits hsplits hmass
      refine ⟨hl.1, hl.2.1, fun q lo hlo ↦ ?_⟩
      simpa only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.zero_add,
        trieGet_zero_leaf] using hl.2.2 q lo hlo
    | node z o => simp [TrieWF_zero_node] at ht
  | succ d ih =>
    intro b hiMask hiOnes hbd hhi hones t ht hmass
    cases t with
    | empty =>
      refine ⟨by simp [applyLastPrimeTree_empty], ?_, fun q lo _ ↦ ?_⟩
      · simpa [applyLastPrimeTree_empty, trieMass_succ_empty] using totalMassBound_nil L W 0
      · simp [applyLastPrimeTree_empty, slotGet_zero, trieGet_empty]
    | leaf s => simp [TrieWF_succ_leaf] at ht
    | node z o =>
      rw [TrieWF_succ_node] at ht
      rw [trieMass_succ_node] at hmass ⊢
      have hmz_le : splits.length * trieMass L W d z ≤
          splits.length * (trieMass L W d z + trieMass L W d o) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmo_le : splits.length * trieMass L W d o ≤
          splits.length * (trieMass L W d z + trieMass L W d o) :=
        Nat.mul_le_mul_left _ (by omega)
      have hhi_z : hiMask < 2 ^ (b + 1) :=
        lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
      have hhi_o : hiMask + 2 ^ b < 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
      have hones_o : hiOnes + 1 = popcountNat (hiMask + 2 ^ b) := by
        rw [Nat.add_comm hiMask (2 ^ b), ← Nat.mul_one (2 ^ b),
          popcountNat_two_pow_mul_add b 1 hiMask hhi, hones,
          show popcountNat 1 = 1 by rw [popcountNat_eq 1]; simp, Nat.add_comm]
      have hrec_z := ih (b + 1) hiMask hiOnes (by omega) hhi_z hones z ht.1 (by omega)
      have hrec_o := ih (b + 1) (hiMask + 2 ^ b) (hiOnes + 1) (by omega) hhi_o hones_o o ht.2
        (by omega)
      dsimp only
      rw [applyLastPrimeTree_node]
      have hpow_eq : 2 ^ b * 2 = 2 ^ (b + 1) := by rw [Nat.pow_succ]
      rw [hpow_eq]
      rcases hrec_z with ⟨hlenz, hmbz, hgetz⟩
      rcases hrec_o with ⟨hleno, hmbo, hgeto⟩
      let k1 := (splits.filter fun p ↦ p.1 == 0 && p.2 == 0).length +
        (splits.filter fun p ↦ p.1 != 0 && p.2 == 0).length +
        (splits.filter fun p ↦ p.1 != 0 && p.2 != 0).length
      have hk1_le : k1 ≤ splits.length := by
        have h4 := filter_four_way splits (fun _ ↦ 1)
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h4
        dsimp only [k1]
        omega
      have hsum_lt : k1 * trieMass L W d z + k1 * trieMass L W d o < 2 ^ W := by
        have : k1 * (trieMass L W d z + trieMass L W d o) ≤
            splits.length * (trieMass L W d z + trieMass L W d o) :=
          Nat.mul_le_mul_right _ hk1_le
        linarith
      rcases totalMassBound_zipAddLists hmbz hmbo hsum_lt with ⟨hmb_zip, hslot_zip⟩
      rw [← Nat.mul_add] at hmb_zip
      refine ⟨?_, hmb_zip, fun q lo hlo ↦ ?_⟩
      · rw [zipAddLists_length]; exact max_le hlenz hleno
      · rw [hslot_zip q lo, hgetz q lo hlo, hgeto q lo hlo]
        have hcombine (sub : List (ℕ × ℕ)) :
            (sub.map fun cm ↦
              ∑ hi'' ∈ Finset.range (2 ^ d), ∑ lo' ∈ Finset.range (2 ^ L),
                if popcountNat (Nat.ldiff (2 ^ (b + 1) * hi'' + hiMask) cm.1) == q ∧
                    Nat.ldiff lo' cm.2 == lo then
                  trieGet W d z hi'' lo' else 0).sum +
            (sub.map fun cm ↦
              ∑ hi'' ∈ Finset.range (2 ^ d), ∑ lo' ∈ Finset.range (2 ^ L),
                if popcountNat (Nat.ldiff (2 ^ (b + 1) * hi'' + (hiMask + 2 ^ b)) cm.1) == q ∧
                    Nat.ldiff lo' cm.2 == lo then
                  trieGet W d o hi'' lo' else 0).sum =
            (sub.map fun cm ↦
              ∑ hi'' ∈ Finset.range (2 ^ (d + 1)), ∑ lo' ∈ Finset.range (2 ^ L),
                if popcountNat (Nat.ldiff (2 ^ b * hi'' + hiMask) cm.1) == q ∧
                    Nat.ldiff lo' cm.2 == lo then
                  trieGet W (d + 1) (.node z o) hi'' lo' else 0).sum := by
          rw [← List.sum_map_add]
          refine congrArg List.sum (List.map_congr_left fun cm _ ↦ ?_)
          rw [Nat.pow_succ (2 : ℕ) d, Nat.mul_comm (2 ^ d) 2, sum_range_two_mul (2 ^ d)]
          congr 1
          · refine Finset.sum_congr rfl fun hi''' _ ↦ Finset.sum_congr rfl fun lo' _ ↦ ?_
            have heq : 2 ^ (b + 1) * hi''' + hiMask = 2 ^ b * (2 * hi''') + hiMask := by
              rw [Nat.pow_succ]; ring
            rw [heq, trieGet_succ_node]; simp
          · refine Finset.sum_congr rfl fun hi''' _ ↦ Finset.sum_congr rfl fun lo' _ ↦ ?_
            have heq : 2 ^ (b + 1) * hi''' + (hiMask + 2 ^ b) =
                2 ^ b * (2 * hi''' + 1) + hiMask := by
              rw [Nat.pow_succ]; ring
            rw [heq, trieGet_succ_node]
            simp [show (2 * hi''' + 1) / 2 = hi''' by omega]
        have h1 := hcombine (splits.filter fun p ↦ p.1 == 0 && p.2 == 0)
        have h2 := hcombine (splits.filter fun p ↦ p.1 != 0 && p.2 == 0)
        have h3 := hcombine (splits.filter fun p ↦ p.1 != 0 && p.2 != 0)
        omega

/-- Fusing the final prime transition with high-bit popcount projection produces a list of at most
`K + 1` overflow-free SIMD words whose slots count `(hi', lo')` pairs landing in `(q, lo)`. -/
theorem applyLastPrimeTree_spec {L W K : ℕ} (hW : 0 < W) {t : HTrie}
    (ht : TrieWF L W K t) {splits : List (ℕ × ℕ)}
    (hsplits : ∀ p ∈ splits, p.1 < 2 ^ K ∧ p.2 < 2 ^ L)
    (hmass : splits.length * trieMass L W K t < 2 ^ W) :
    let specs := getBitSpecs L W
    let lp := buildLastPrimePlan specs splits
    let fuel := (K + 3) / 4
    let hiPart := applyLastPrimeTree fuel lp 0 1 0 t
    let byHi := if lp.loOnly.isEmpty then hiPart else
      zipAddLists hiPart ((collectByHiOnes t).map
        fun acc ↦ if acc == 0 then 0 else evalLeafGroups acc lp.loOnly 0)
    byHi.length ≤ K + 1 ∧
    (∀ c ∈ byHi, c < 2 ^ (W * 2 ^ L)) ∧
    (∀ q, ∑ lo ∈ Finset.range (2 ^ L), slotGet W (byHi.getD q 0) lo ≤
      splits.length * trieMass L W K t) ∧
    ∀ q lo, lo < 2 ^ L →
      slotGet W (byHi.getD q 0) lo =
        (splits.map fun cm ↦
          ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
            if popcountNat (Nat.ldiff hi' cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
              trieGet W K t hi' lo'
            else 0).sum := by
  intro specs lp fuel hiPart byHi
  have hK : K ≤ 4 * fuel := by omega
  rcases applyLastPrimeTree_aux hW hK splits hsplits K 0 0 0 (by omega) (Nat.two_pow_pos 0)
    popcountNat_zero.symm t ht hmass with ⟨hhi_len, hhi_mb, hhi_get⟩
  simp only [pow_zero, Nat.one_mul, Nat.add_zero] at hhi_len hhi_mb hhi_get
  let splits0 := splits.filter fun p ↦ p.1 == 0 && p.2 == 0
  let splitsHi := splits.filter fun p ↦ p.1 != 0 && p.2 == 0
  let splitsLo := splits.filter fun p ↦ p.1 == 0 && p.2 != 0
  let splitsBoth := splits.filter fun p ↦ p.1 != 0 && p.2 != 0
  have hlp_lo : lp.loOnly =
      groupLoCmsAux (splitsLo.map fun p ↦ (p.2, extractBitSpecsAux specs p.2)) [] :=
    buildLastPrimePlan_loOnly specs splits
  have hlen_sum : splits0.length + splitsHi.length + splitsLo.length + splitsBoth.length =
      splits.length := by
    have h4 := filter_four_way splits (fun _ ↦ 1)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h4
    exact h4
  by_cases hempty : lp.loOnly.isEmpty = true
  · have hbyHi : byHi = hiPart := ite_t hempty
    have hlo_nil : splitsLo = [] := by
      rw [hlp_lo] at hempty
      cases hraw : splitsLo.map (fun p ↦ (p.2, extractBitSpecsAux specs p.2)) with
      | nil => exact List.map_eq_nil_iff.mp hraw
      | cons hd tl =>
        rw [hraw, List.isEmpty_iff] at hempty
        exact absurd hempty (groupLoCmsAux_ne_nil_of_cons hd tl [])
    have hk_eq : splits0.length + splitsHi.length + splitsBoth.length = splits.length := by
      rw [hlo_nil, List.length_nil] at hlen_sum; omega
    rw [hk_eq] at hhi_mb
    rw [hbyHi]
    refine ⟨hhi_len, fun c hc ↦ ?_, fun q ↦ totalMassBound_slot_sum hhi_mb q, fun q lo hlo ↦ ?_⟩
    · obtain ⟨q, _, rfl⟩ := getD_of_mem hc
      exact hhi_mb.1 q
    · rw [hhi_get q lo hlo]
      have h4 := filter_four_way splits fun cm ↦
        ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          if popcountNat (Nat.ldiff hi' cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
            trieGet W K t hi' lo' else 0
      change _ + _ + _ = (splits.map _).sum
      rw [← h4]
      simp [splitsLo, hlo_nil]
  · have hlo_nonempty : splitsLo ≠ [] := by
      intro hnil
      rw [hlp_lo, hnil, List.map_nil, groupLoCmsAux_nil, List.map_nil] at hempty
      simp at hempty
    have hsplits_pos : 0 < splits.length := by
      have : 0 < splitsLo.length := List.length_pos_iff.mpr hlo_nonempty
      omega
    have htmass : trieMass L W K t < 2 ^ W := by
      have : trieMass L W K t ≤ splits.length * trieMass L W K t :=
        Nat.le_mul_of_pos_left _ hsplits_pos
      omega
    rcases collectByHiOnes_aux L W K t ht htmass with ⟨hpre_len, hpre_mb, hpre_get⟩
    let preByHi := collectByHiOnes t
    let loPart := preByHi.map fun acc ↦ if acc == 0 then 0 else evalLeafGroups acc lp.loOnly 0
    have hbyHi : byHi = zipAddLists hiPart loPart := ite_f hempty
    have hlo_getD (q : ℕ) : loPart.getD q 0 =
        (splitsLo.map fun cm ↦
          clearSimdBits (preByHi.getD q 0) (extractBitSpecsAux specs cm.2)).sum := by
      have heval (acc : ℕ) :
          (if acc == 0 then 0 else evalLeafGroups acc lp.loOnly 0) =
            (splitsLo.map fun cm ↦ clearSimdBits acc (extractBitSpecsAux specs cm.2)).sum := by
        have hg : evalLeafGroups acc lp.loOnly 0 =
            (splitsLo.map fun cm ↦ clearSimdBits acc (extractBitSpecsAux specs cm.2)).sum := by
          rw [evalLeafGroups_eq, Nat.zero_add, hlp_lo]
          have hraw : (splitsLo.map fun p ↦ (p.2, extractBitSpecsAux specs p.2)) =
              (splitsLo.map Prod.snd).map fun cm ↦ (cm, extractBitSpecsAux specs cm) := by
            simp [List.map_map, Function.comp_def]
          rw [hraw, groupLoCmsAux_sum acc (extractBitSpecsAux specs) (splitsLo.map Prod.snd) []
            (fun _ hx ↦ by simp at hx)]
          simp [List.map_map, Function.comp_def]
        by_cases h0 : (acc == 0) = true
        · rw [ite_t h0, beq_iff_eq.mp h0]
          symm
          exact List.sum_eq_zero fun x hx ↦ by
            obtain ⟨cm, _, rfl⟩ := List.mem_map.mp hx
            exact clearSimdBits_zero _
        · rw [ite_f h0, hg]
      by_cases hq : q < preByHi.length
      · simp only [loPart, List.getD_eq_getElem?_getD, List.getElem?_map, hq,
          getElem?_pos, Option.map_some, Option.getD_some]
        exact heval _
      · have hge : preByHi.length ≤ q := Nat.le_of_not_lt hq
        rw [getD_eq_zero_of_le (by simp [loPart, hge]), getD_eq_zero_of_le hge]
        simpa using heval 0
    have hlo_q (q : ℕ) : loPart.getD q 0 < 2 ^ (W * 2 ^ L) ∧
        (∑ lo ∈ Finset.range (2 ^ L), slotGet W (loPart.getD q 0) lo =
          splitsLo.length * (∑ lo' ∈ Finset.range (2 ^ L), slotGet W (preByHi.getD q 0) lo')) ∧
        ∀ lo < 2 ^ L, slotGet W (loPart.getD q 0) lo =
          (splitsLo.map fun cm ↦
            ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
              if popcountNat (Nat.ldiff hi' cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W K t hi' lo' else 0).sum := by
      let acc := preByHi.getD q 0
      let macc := ∑ lo' ∈ Finset.range (2 ^ L), slotGet W acc lo'
      have hmacc_le : macc ≤ trieMass L W K t := totalMassBound_slot_sum hpre_mb q
      have hmacc_lt : macc < 2 ^ W := lt_of_le_of_lt hmacc_le htmass
      let ws := splitsLo.map fun cm ↦ clearSimdBits acc (extractBitSpecsAux specs cm.2)
      have hws_lt : ∀ w ∈ ws, w < 2 ^ (W * 2 ^ L) := by
        intro w hw
        obtain ⟨cm, hcm, rfl⟩ := List.mem_map.mp hw
        have hcm_lt := (hsplits cm (List.mem_filter.mp hcm).1).2
        exact (clearSimdBits_extractBitSpecsAux hW (hpre_mb.1 q) hmacc_lt hcm_lt).1
      have hws_sum : (ws.map fun w ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo).sum < 2 ^ W := by
        have hmap : (ws.map fun w ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo) =
            splitsLo.map fun _ ↦ macc := by
          simp only [ws, List.map_map]
          refine List.map_congr_left fun cm hcm ↦ ?_
          have hcm_lt := (hsplits cm (List.mem_filter.mp hcm).1).2
          exact (clearSimdBits_extractBitSpecsAux hW (hpre_mb.1 q) hmacc_lt hcm_lt).2.1
        rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul]
        have : splitsLo.length * macc ≤ splits.length * trieMass L W K t :=
          Nat.mul_le_mul (by omega) hmacc_le
        linarith
      rcases slotGet_list_sum ws hws_lt hws_sum with ⟨hsum_lt, hsum_slot⟩
      rw [hlo_getD q]
      refine ⟨hsum_lt, ?_, fun lo hlo ↦ ?_⟩
      · change ∑ lo ∈ Finset.range (2 ^ L), slotGet W ws.sum lo = _
        simp_rw [hsum_slot]
        have hswap : ∀ l : List ℕ,
            ∑ lo ∈ Finset.range (2 ^ L), (l.map fun w ↦ slotGet W w lo).sum =
              (l.map fun w ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo).sum := by
          intro l
          induction l with
          | nil => simp
          | cons w rest ih => simp [Finset.sum_add_distrib, ih]
        rw [hswap ws]
        have hmap : (ws.map fun w ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W w lo) =
            splitsLo.map fun _ ↦ macc := by
          simp only [ws, List.map_map]
          refine List.map_congr_left fun cm hcm ↦ ?_
          have hcm_lt := (hsplits cm (List.mem_filter.mp hcm).1).2
          exact (clearSimdBits_extractBitSpecsAux hW (hpre_mb.1 q) hmacc_lt hcm_lt).2.1
        rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul]
      · rw [hsum_slot lo]
        simp only [ws, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun cm hcm ↦ ?_)
        have hpred := (List.mem_filter.mp hcm).2
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        have hcm_lt := (hsplits cm (List.mem_filter.mp hcm).1).2
        have hclr := (clearSimdBits_extractBitSpecsAux hW (hpre_mb.1 q) hmacc_lt hcm_lt).2.2 lo hlo
        change slotGet W (clearSimdBits acc (extractBitSpecsAux specs cm.2)) lo = _
        rw [hclr, hpred.1]
        simp_rw [ldiff_zero_right]
        calc ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff lo' cm.2 == lo then slotGet W acc lo' else 0
          _ = ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff lo' cm.2 == lo then
                (∑ hi' ∈ Finset.range (2 ^ K),
                  if popcountNat hi' == q then trieGet W K t hi' lo' else 0)
              else 0 := by
            refine Finset.sum_congr rfl fun lo' hlo' ↦ ?_
            by_cases hcond : (Nat.ldiff lo' cm.2 == lo) = true
            · rw [ite_t hcond, ite_t hcond, hpre_get q lo' (Finset.mem_range.mp hlo')]
            · rw [ite_f hcond, ite_f hcond]
          _ = ∑ lo' ∈ Finset.range (2 ^ L), ∑ hi' ∈ Finset.range (2 ^ K),
              if popcountNat hi' == q ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W K t hi' lo' else 0 := by
            refine Finset.sum_congr rfl fun lo' _ ↦ ?_
            by_cases h2 : (Nat.ldiff lo' cm.2 == lo) = true
            · rw [ite_t h2]
              refine Finset.sum_congr rfl fun hi' _ ↦ by simp [h2]
            · rw [ite_f h2]
              symm
              exact Finset.sum_eq_zero fun hi' _ ↦ by simp [h2]
          _ = ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
              if popcountNat hi' == q ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W K t hi' lo' else 0 := Finset.sum_comm
    have hlo_mb : TotalMassBound L W (splitsLo.length * trieMass L W K t) loPart := by
      refine ⟨fun q ↦ (hlo_q q).1, ?_⟩
      have hlen_lo : loPart.length = preByHi.length := List.length_map _
      rw [hlen_lo]
      calc ∑ q ∈ Finset.range preByHi.length, ∑ lo ∈ Finset.range (2 ^ L),
            slotGet W (loPart.getD q 0) lo
        _ = ∑ q ∈ Finset.range preByHi.length,
            splitsLo.length * (∑ lo' ∈ Finset.range (2 ^ L), slotGet W (preByHi.getD q 0) lo') :=
          Finset.sum_congr rfl fun q _ ↦ (hlo_q q).2.1
        _ = splitsLo.length * ∑ q ∈ Finset.range preByHi.length,
            ∑ lo' ∈ Finset.range (2 ^ L), slotGet W (preByHi.getD q 0) lo' := by
          rw [← Finset.mul_sum]
        _ ≤ splitsLo.length * trieMass L W K t := Nat.mul_le_mul_left _ hpre_mb.2
    have htot_eq : (splits0.length + splitsHi.length + splitsBoth.length) * trieMass L W K t +
        splitsLo.length * trieMass L W K t = splits.length * trieMass L W K t := by
      rw [← Nat.add_mul, show splits0.length + splitsHi.length + splitsBoth.length +
        splitsLo.length = splits.length by omega]
    rcases totalMassBound_zipAddLists hhi_mb hlo_mb (htot_eq ▸ hmass) with ⟨hzip_mb, hzip_slot⟩
    rw [htot_eq] at hzip_mb
    rw [hbyHi]
    refine ⟨?_, fun c hc ↦ ?_, fun q ↦ totalMassBound_slot_sum hzip_mb q, fun q lo hlo ↦ ?_⟩
    · rw [zipAddLists_length]
      exact max_le hhi_len (by simpa [loPart, preByHi] using hpre_len)
    · obtain ⟨q, _, rfl⟩ := getD_of_mem hc
      exact hzip_mb.1 q
    · rw [hzip_slot q lo, hhi_get q lo hlo, (hlo_q q).2.2 lo hlo]
      have h4 := filter_four_way splits fun cm ↦
        ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          if popcountNat (Nat.ldiff hi' cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
            trieGet W K t hi' lo' else 0
      dsimp only [splits0, splitsHi, splitsLo, splitsBoth]
      rw [← h4]
      ring

/-! ### 2. Histogram projection and alternating binomial transform (`histProjection_spec`) -/

/-- Collapsing SIMD slots by popcount, merging across high-bit popcount offsets, and applying
the alternating Pascal transform evaluates the alternating binomial sum over `(q, lo)` buckets. -/
theorem histProjection_spec {L K W a : ℕ} (hW : 0 < W) (ha : K + L + 1 = a)
    {byHi : List ℕ} (hlen : byHi.length ≤ K + 1)
    (hc : ∀ c ∈ byHi, c < 2 ^ (W * 2 ^ L))
    (hsum : ∀ c ∈ byHi, ∑ lo ∈ Finset.range (2 ^ L), slotGet W c lo < 2 ^ W) (j : ℕ) :
    let collapsed := byHi.map (collapseSimdHist W (getBitSpecs L W))
    let hist := mergeCollapsedAtOffset W ((1 <<< W) - 1) L 0 collapsed (List.replicate a 0)
    let coeffs := coeffsFromHistAux [1] (List.replicate a 0) hist
    coeffs.getD j 0 =
      if j < a then
        ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
          (slotGet W (byHi.getD q 0) lo : ℤ) * (-1 : ℤ) ^ j *
            ((q + popcountNat lo).choose j : ℤ)
      else 0 := by
  intro collapsed hist coeffs
  have hcol_len : collapsed.length ≤ K + 1 := by simp [collapsed, hlen]
  have hcol_slot (q p : ℕ) :
      slotGet W (collapsed.getD q 0) p =
        if p ≤ L then
          ∑ lo ∈ Finset.range (2 ^ L),
            if popcountNat lo == p then slotGet W (byHi.getD q 0) lo else 0
        else 0 := by
    by_cases hq : q < byHi.length
    · have hmem : byHi[q] ∈ byHi := List.getElem_mem hq
      have hget_by : byHi.getD q 0 = byHi[q] := by simp [List.getD_eq_getElem?_getD, hq]
      have hget_col : collapsed.getD q 0 = collapseSimdHist W (getBitSpecs L W) byHi[q] := by
        simp [collapsed, List.getD_eq_getElem?_getD, hq]
      rw [hget_col, hget_by]
      exact (collapseSimdHist_spec hW (hc _ hmem) (hsum _ hmem)).2 p
    · have hge : byHi.length ≤ q := Nat.le_of_not_lt hq
      rw [getD_eq_zero_of_le (by simp [collapsed, hge]), getD_eq_zero_of_le hge]
      simp [slotGet_zero]
  rcases mergeCollapsedAtOffset_spec ha hcol_len with ⟨hhist_len, hhist_get⟩
  have hhist_eq (p : ℕ) (hp : p < a) :
      hist.getD p 0 =
        ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
          if q + popcountNat lo == p then slotGet W (byHi.getD q 0) lo else 0 := by
    rw [hhist_get p hp]
    have hext : ∑ q ∈ Finset.range collapsed.length,
          (if q ≤ p ∧ p ≤ q + L then slotGet W (collapsed.getD q 0) (p - q) else 0) =
        ∑ q ∈ Finset.range (K + 1),
          (if q ≤ p ∧ p ≤ q + L then slotGet W (collapsed.getD q 0) (p - q) else 0) := by
      refine Finset.sum_subset (Finset.range_mono hcol_len) fun q _ hq ↦ ?_
      simp only [Finset.mem_range, not_lt] at hq
      rw [getD_eq_zero_of_le hq]
      simp [slotGet_zero]
    rw [hext]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hqp : q ≤ p ∧ p ≤ q + L
    · rw [ite_t hqp, hcol_slot q (p - q), ite_t (by omega)]
      refine Finset.sum_congr rfl fun lo _ ↦ ?_
      have hiff : (popcountNat lo == p - q) = (q + popcountNat lo == p) := by
        by_cases hpc : popcountNat lo = p - q
        · simp [hpc]; omega
        · simp [hpc, show q + popcountNat lo ≠ p by omega]
      rw [hiff]
    · rw [ite_f hqp]
      symm
      refine Finset.sum_eq_zero fun lo hlo ↦ ?_
      have hpc : popcountNat lo ≤ L := popcountNat_lt_le (Finset.mem_range.mp hlo)
      simp [show q + popcountNat lo ≠ p by omega]
  rw [coeffsFromHistAux_spec hhist_len j]
  split_ifs with hj
  · calc ∑ p ∈ Finset.range a, (hist.getD p 0 : ℤ) * (-1 : ℤ) ^ j * (p.choose j : ℤ)
      _ = ∑ p ∈ Finset.range a,
          (∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
            if q + popcountNat lo == p then
              (slotGet W (byHi.getD q 0) lo : ℤ) * (-1 : ℤ) ^ j * (p.choose j : ℤ)
            else 0) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hhist_eq p (Finset.mem_range.mp hp)]
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun lo _ ↦ ?_
        split_ifs <;> simp
      _ = ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
          ∑ p ∈ Finset.range a,
            if q + popcountNat lo == p then
              (slotGet W (byHi.getD q 0) lo : ℤ) * (-1 : ℤ) ^ j * (p.choose j : ℤ)
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
      _ = ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
          (slotGet W (byHi.getD q 0) lo : ℤ) * (-1 : ℤ) ^ j *
            ((q + popcountNat lo).choose j : ℤ) := by
        refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun lo hlo ↦ ?_
        have hq_le : q ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hlo_le : popcountNat lo ≤ L := popcountNat_lt_le (Finset.mem_range.mp hlo)
        have hp0 : q + popcountNat lo < a := by omega
        rw [Finset.sum_eq_single (q + popcountNat lo)]
        · simp
        · intro p _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd (Finset.mem_range.mpr hp0) hn
  · rfl

/-- Unconditional form of `histProjection_spec`, using that `(q + popcountNat lo).choose j = 0`
whenever `a ≤ j`. -/
theorem histProjection_eq {L K W a : ℕ} (hW : 0 < W) (ha : K + L + 1 = a)
    {byHi : List ℕ} (hlen : byHi.length ≤ K + 1)
    (hc : ∀ c ∈ byHi, c < 2 ^ (W * 2 ^ L))
    (hsum : ∀ c ∈ byHi, ∑ lo ∈ Finset.range (2 ^ L), slotGet W c lo < 2 ^ W) (j : ℕ) :
    let collapsed := byHi.map (collapseSimdHist W (getBitSpecs L W))
    let hist := mergeCollapsedAtOffset W ((1 <<< W) - 1) L 0 collapsed (List.replicate a 0)
    let coeffs := coeffsFromHistAux [1] (List.replicate a 0) hist
    coeffs.getD j 0 =
      ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
        (slotGet W (byHi.getD q 0) lo : ℤ) * (-1 : ℤ) ^ j *
          ((q + popcountNat lo).choose j : ℤ) := by
  dsimp only
  rw [histProjection_spec hW ha hlen hc hsum j]
  split_ifs with hj
  · rfl
  · symm
    refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun lo hlo ↦ ?_
    have hq_le : q ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hlo_le : popcountNat lo ≤ L := popcountNat_lt_le (Finset.mem_range.mp hlo)
    have hlt : q + popcountNat lo < j := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private theorem bucketWidth_pos (a : ℕ) : 0 < bucketWidth a := by
  rw [bucketWidth_def]
  split_ifs <;> omega

private theorem sum_byHi_single_cm (K L j cm1 cm2 : ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
      ((∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
        if popcountNat (Nat.ldiff hi' cm1) == q ∧ Nat.ldiff lo' cm2 == lo then
          g hi' lo' else 0 : ℕ) : ℤ) * (-1 : ℤ) ^ j *
        ((q + popcountNat lo).choose j : ℤ) =
    ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
      (g hi' lo' : ℤ) * (-1 : ℤ) ^ j *
        ((popcountNat (2 ^ L * Nat.ldiff hi' cm1 +
          Nat.ldiff lo' cm2)).choose j : ℤ) := by
  have h1 : ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
      ((∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
        if popcountNat (Nat.ldiff hi' cm1) == q ∧ Nat.ldiff lo' cm2 == lo then
          g hi' lo' else 0 : ℕ) : ℤ) * (-1 : ℤ) ^ j *
        ((q + popcountNat lo).choose j : ℤ) =
      ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
        ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          if popcountNat (Nat.ldiff hi' cm1) == q ∧ Nat.ldiff lo' cm2 == lo then
            (g hi' lo' : ℤ) * (-1 : ℤ) ^ j * ((q + popcountNat lo).choose j : ℤ)
          else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun lo _ ↦ ?_
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun hi' _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lo' _ ↦ ?_
    split_ifs <;> simp
  rw [h1]
  conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun hi' hhi' ↦ ?_
  conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lo' hlo' ↦ ?_
  have hhi_lt : Nat.ldiff hi' cm1 < 2 ^ K := ldiff_lt_two_pow (Finset.mem_range.mp hhi')
  have hlo_lt : Nat.ldiff lo' cm2 < 2 ^ L := ldiff_lt_two_pow (Finset.mem_range.mp hlo')
  have hq0 : popcountNat (Nat.ldiff hi' cm1) < K + 1 :=
    Nat.lt_succ_of_le (popcountNat_lt_le hhi_lt)
  rw [Finset.sum_eq_single (popcountNat (Nat.ldiff hi' cm1))]
  · rw [Finset.sum_eq_single (Nat.ldiff lo' cm2)]
    · simp [popcountNat_two_pow_mul_add L _ _ hlo_lt]
    · intro lo _ hne; simp [Ne.symm hne]
    · intro hn; exact absurd (Finset.mem_range.mpr hlo_lt) hn
  · intro q _ hne
    exact Finset.sum_eq_zero fun lo _ ↦ by simp [Ne.symm hne]
  · intro hn; exact absurd (Finset.mem_range.mpr hq0) hn

/-- Bridge from `initHTrie` to `dpEvenGapCoeff a j` when `oddPrimesLE a` is empty (`a ≤ 2`). -/
theorem dpEvenGapCoeff_of_nil {a : ℕ} {initT : HTrie} (ha : 1 ≤ a)
    (hrev : (oddPrimesLE a).reverse = [])
    (hinit : initT = initHTrie ((a - 1) - min (a - 1) 14)
      (1 <<< (bucketWidth a * (2 ^ min (a - 1) 14 - 1))))
    (ht : TrieWF (min (a - 1) 14) (bucketWidth a) ((a - 1) - min (a - 1) 14) initT)
    (hmass : trieMass (min (a - 1) 14) (bucketWidth a) ((a - 1) - min (a - 1) 14) initT <
      2 ^ bucketWidth a)
    (j : ℕ) :
    let L := min (a - 1) 14
    let K := (a - 1) - L
    let W := bucketWidth a
    dpEvenGapCoeff a j =
      ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
        (trieGet W K initT hi lo : ℤ) * (-1 : ℤ) ^ j *
          ((popcountNat (2 ^ L * hi + lo)).choose j : ℤ) := by
  let L := min (a - 1) 14
  let K := (a - 1) - L
  let W := bucketWidth a
  have hW : 0 < W := bucketWidth_pos a
  have hKLa : K + L + 1 = a := by omega
  rcases collectByHiOnes_spec ht hmass with ⟨hlen, hc, htot_sum, hget⟩
  let byHi := collectByHiOnes initT
  have hsum : ∀ c ∈ byHi, ∑ lo ∈ Finset.range (2 ^ L), slotGet W c lo < 2 ^ W := by
    intro c hc_mem
    obtain ⟨q, hq, rfl⟩ := getD_of_mem hc_mem
    have hle : ∑ lo ∈ Finset.range (2 ^ L), slotGet W (byHi.getD q 0) lo ≤
        ∑ q' ∈ Finset.range byHi.length, ∑ lo ∈ Finset.range (2 ^ L),
          slotGet W (byHi.getD q' 0) lo :=
      Finset.single_le_sum
        (f := fun q' ↦ ∑ lo ∈ Finset.range (2 ^ L), slotGet W (byHi.getD q' 0) lo)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hq)
    exact lt_of_le_of_lt hle (htot_sum.symm ▸ hmass)
  have hdp : dpEvenGapCoeff a j =
      (coeffsFromHistAux [1] (List.replicate a 0)
        (mergeCollapsedAtOffset W ((1 <<< W) - 1) L 0
          (byHi.map (collapseSimdHist W (getBitSpecs L W))) (List.replicate a 0))).getD j 0 := by
    rw [dpEvenGapCoeff_def, dpEvenGapCoeffs_def, dpEvenGapHist_def]
    dsimp only
    rw [← hinit, hrev]
  rw [hdp, histProjection_eq hW hKLa hlen hc hsum j]
  have hrew : ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
        (slotGet W (byHi.getD q 0) lo : ℤ) * (-1 : ℤ) ^ j * ((q + popcountNat lo).choose j : ℤ) =
      ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
        ((∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          if popcountNat (Nat.ldiff hi' 0) == q ∧ Nat.ldiff lo' 0 == lo then
            trieGet W K initT hi' lo' else 0 : ℕ) : ℤ) * (-1 : ℤ) ^ j *
          ((q + popcountNat lo).choose j : ℤ) := by
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun lo hlo ↦ ?_
    have hget' : slotGet W (byHi.getD q 0) lo =
        ∑ hi ∈ Finset.range (2 ^ K),
          if popcountNat hi == q then trieGet W K initT hi lo else 0 :=
      hget q lo (Finset.mem_range.mp hlo)
    rw [hget']
    congr 3
    refine Finset.sum_congr rfl fun hi' _ ↦ ?_
    rw [ldiff_zero_right]
    by_cases hpc : popcountNat hi' = q
    · simp only [hpc, beq_self_eq_true, ↓reduceIte, true_and]
      rw [Finset.sum_eq_single lo]
      · simp [ldiff_zero_right]
      · intro lo' _ hne; simp [ldiff_zero_right, hne]
      · intro hn; exact absurd hlo hn
    · simp [hpc]
  rw [hrew, sum_byHi_single_cm K L j 0 0 (trieGet W K initT)]
  simp only [ldiff_zero_right]
  rfl

/-- Bridge from `midT` to `dpEvenGapCoeff a j` when `oddPrimesLE a` is nonempty (`3 ≤ a`). -/
theorem dpEvenGapCoeff_of_cons {a qLast : ℕ} {revInit : List ℕ} {midT : HTrie}
    (ha : 1 ≤ a) (hrev : (oddPrimesLE a).reverse = qLast :: revInit)
    (hmid : midT = revInit.reverse.foldl
      (fun st q ↦ HTrie.step (buildHPlanTree
        (getBitSpecs (min (a - 1) 14) (bucketWidth a))
        ((a - 1) - min (a - 1) 14)
        (validSplitMasks a (2 ^ ((a - 1) - min (a - 1) 14)) q)) 0 st)
      (initHTrie ((a - 1) - min (a - 1) 14)
        (1 <<< (bucketWidth a * (2 ^ min (a - 1) 14 - 1)))))
    (ht : TrieWF (min (a - 1) 14) (bucketWidth a) ((a - 1) - min (a - 1) 14) midT)
    (hsplits : ∀ p ∈ validSplitMasks a (2 ^ ((a - 1) - min (a - 1) 14)) qLast,
      p.1 < 2 ^ ((a - 1) - min (a - 1) 14) ∧ p.2 < 2 ^ min (a - 1) 14)
    (hmass : (validSplitMasks a (2 ^ ((a - 1) - min (a - 1) 14)) qLast).length *
      trieMass (min (a - 1) 14) (bucketWidth a) ((a - 1) - min (a - 1) 14) midT <
        2 ^ bucketWidth a)
    (j : ℕ) :
    let L := min (a - 1) 14
    let K := (a - 1) - L
    let W := bucketWidth a
    let splits := validSplitMasks a (2 ^ K) qLast
    dpEvenGapCoeff a j =
      (splits.map fun cm ↦
        ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          (trieGet W K midT hi' lo' : ℤ) * (-1 : ℤ) ^ j *
            ((popcountNat (2 ^ L * Nat.ldiff hi' cm.1 +
              Nat.ldiff lo' cm.2)).choose j : ℤ)).sum := by
  let L := min (a - 1) 14
  let K := (a - 1) - L
  let W := bucketWidth a
  let specs := getBitSpecs L W
  let splits := validSplitMasks a (2 ^ K) qLast
  have hW : 0 < W := bucketWidth_pos a
  have hKLa : K + L + 1 = a := by omega
  rcases applyLastPrimeTree_spec hW ht hsplits hmass with ⟨hlen, hc, hslot_sum, hget⟩
  let lp := buildLastPrimePlan specs splits
  let fuel := (K + 3) / 4
  let hiPart := applyLastPrimeTree fuel lp 0 1 0 midT
  let byHi := if lp.loOnly.isEmpty then hiPart else
    zipAddLists hiPart ((collectByHiOnes midT).map
      fun acc ↦ if acc == 0 then 0 else evalLeafGroups acc lp.loOnly 0)
  have hsum : ∀ c ∈ byHi, ∑ lo ∈ Finset.range (2 ^ L), slotGet W c lo < 2 ^ W := by
    intro c hc_mem
    obtain ⟨q, _, rfl⟩ := getD_of_mem hc_mem
    exact lt_of_le_of_lt (hslot_sum q) hmass
  have hdp : dpEvenGapCoeff a j =
      (coeffsFromHistAux [1] (List.replicate a 0)
        (mergeCollapsedAtOffset W ((1 <<< W) - 1) L 0
          (byHi.map (collapseSimdHist W specs)) (List.replicate a 0))).getD j 0 := by
    rw [dpEvenGapCoeff_def, dpEvenGapCoeffs_def, dpEvenGapHist_def]
    dsimp only
    rw [hrev]
    dsimp only
    rw [← hmid]
  rw [hdp, histProjection_eq hW hKLa hlen hc hsum j]
  have hcast_sum : ∀ l : List ℕ, ((l.sum : ℕ) : ℤ) = (l.map Nat.cast).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]
  calc ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
        (slotGet W (byHi.getD q 0) lo : ℤ) * (-1 : ℤ) ^ j * ((q + popcountNat lo).choose j : ℤ)
    _ = ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
        (splits.map fun cm ↦
          ((∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
            if popcountNat (Nat.ldiff hi' cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
              trieGet W K midT hi' lo' else 0 : ℕ) : ℤ) * (-1 : ℤ) ^ j *
            ((q + popcountNat lo).choose j : ℤ)).sum := by
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun lo hlo ↦ ?_
      have hget' : slotGet W (byHi.getD q 0) lo =
          (splits.map fun cm ↦
            ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
              if popcountNat (Nat.ldiff hi' cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W K midT hi' lo' else 0).sum :=
        hget q lo (Finset.mem_range.mp hlo)
      rw [hget', hcast_sum, List.map_map,
        List.sum_map_mul_right, List.sum_map_mul_right]
      rfl
    _ = (splits.map fun cm ↦
        ∑ q ∈ Finset.range (K + 1), ∑ lo ∈ Finset.range (2 ^ L),
          ((∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
            if popcountNat (Nat.ldiff hi' cm.1) == q ∧ Nat.ldiff lo' cm.2 == lo then
              trieGet W K midT hi' lo' else 0 : ℕ) : ℤ) * (-1 : ℤ) ^ j *
            ((q + popcountNat lo).choose j : ℤ)).sum := by
      induction splits with
      | nil => simp
      | cons cm rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih]
    _ = (splits.map fun cm ↦
        ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          (trieGet W K midT hi' lo' : ℤ) * (-1 : ℤ) ^ j *
            ((popcountNat (2 ^ L * Nat.ldiff hi' cm.1 +
              Nat.ldiff lo' cm.2)).choose j : ℤ)).sum :=
      congrArg List.sum (List.map_congr_left fun cm _ ↦
        sum_byHi_single_cm K L j cm.1 cm.2 (trieGet W K midT))

end

end Papers.arxiv_2311_06873
