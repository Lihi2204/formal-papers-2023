module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Chrisnata, Han Mao Kiah, Van Long
   Phuoc Pham, "Deletion Correcting Codes for Efficient DNA Synthesis", arXiv:2305.07274 (v1),
   https://arxiv.org/abs/2305.07274. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_07274.Defs
public import «Papers».arxiv_2305_07274.BinaryCoding
public import «Papers».arxiv_2305_07274.GeneratingFunction
public import «Papers».arxiv_2305_07274.SystematicEncoder
public import «Papers».arxiv_2305_07274.SpecialPrefix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Special Synthesis-Constrained Single-Indel Encoder ${\rm ENC}^\vB$ Correctness ($T \ge 2.5 n$)

This module proves single-indel decoding correctness and Theorem `\ref{thm:constrainedencoder2.5}`
for the special encoder `encB` and decoder `decB` defined in
`Papers/arxiv-2305.07274/SpecialPrefix.lean` (Section 3.2 of Chrisnata, Kiah, and Pham,
`arXiv:2305.07274v1`) under standard Lean axioms:
1. Single-indel decoder correctness `decB_correct` proving `decB m r hm w = x` for every
   `w ∈ indelBall (encB m r hm x)` whenever `1 ≤ m` and `m + 1 < 4 ^ r`.
2. Theorem `\ref{thm:constrainedencoder2.5}`: `encB_isSingleIndelSynthEncoder`,
   `encB_isIndelSynthesisCode`, `encB_redundancy` ($2(r + 5)$ bits), `encB_range_redundancy`,
   `encB_redundancy_le_clog` ($\le \lceil \log_2 n \rceil + 11$ bits in general, and
   $\lceil \log_2 n \rceil + 10$ bits when $2 \mid \lceil \log_2 n \rceil$), `clog_four_add_six_le`,
   `encB_of_output_length` (parametrizing directly by output length `n ≥ 8` and `5 * n ≤ 2 * T`),
   and the concrete witness `encB_witness_n_sixteen`.

## Main declarations

* `decB_correct`: single-indel decoding correctness for Algorithm `\ref{alg:constraineddecoder}`.
* `encB_isSingleIndelSynthEncoder`, `encB_isIndelSynthesisCode`, `encB_redundancy`,
  `encB_range_redundancy`, `encB_redundancy_le_clog`, `encB_redundancy_odd_clog`,
  `clog_four_add_six_le`, `encB_of_output_length`, `encB_witness_n_sixteen`: Theorem
  `\ref{thm:constrainedencoder2.5}`.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex` (`\label{subsec:special}`):
  * Theorem `\ref{thm:constrainedencoder2.5}` (lines 740–750): `decB_correct`,
    `encB_isSingleIndelSynthEncoder`, `encB_isIndelSynthesisCode`, `encB_redundancy`,
    `encB_range_redundancy`, `encB_redundancy_le_clog`, `encB_redundancy_odd_clog`,
    `clog_four_add_six_le`, `encB_of_output_length`, `encB_witness_n_sixteen`.

## Formalization notes

Two boundary/marker discrepancies in Algorithm `\ref{alg:constraineddecoder}` (lines 724–737) are
resolved so that decoding succeeds for all single indels:
1. Line 730 (Step 2, `ℓ = n + 1`) tests `c_{m+2} ≠ c_{m+3}` to detect a prefix insertion, tests
   `c'_{n+1} = 4` to detect suffix complementation, complements only from `m + 5`, and swaps `a`
   and `b`. However, when Step 6 of Algorithm `\ref{alg:constrainedencoder}` complements the suffix,
   the uncorrupted codeword already has differential markers `(3, 1)`, so `c_{m+2} ≠ c_{m+3}`
   already holds upon insertion at `n + 1`, while appending at `n + 1` alters `c'_{n+1}` and
   complementing from `m + 5` omits the marker symbols. Inspecting the shifted marker pair
   `(d[m + 2], d[m + 3])` (values `(2, 4)` vs `(3, 1)`) identifies both the insertion locus and
   whether the suffix was complemented.
2. Line 732 (Step 4, `ℓ = n - 1`) tests `c_{m+1} = c_{m+2}` (which fails when the suffix is
   complemented, since the shifted markers are `(3, 1)`), tests `c'_{n-1} = 4`, omits the boundary
   differential override at `m + 1`, and swaps `a` and `b`. Inspecting `(d[m], d[m + 1])` resolves
   both the deletion locus and suffix complementation, feeding directly into `decH (m + 1) r`.
-/

@[expose] public section

namespace Papers.arxiv_2305_07274

private lemma decB_correct_delete {m r : ℕ} (hm : 1 ≤ m) (hr : m + 1 < 4 ^ r)
    (x : Fin (2 * m) → ZMod 2) {p : ℕ} (hp : p < m + r + 5) :
    decB m r hm ((List.ofFn (encB m r hm x)).take p ++
      (List.ofFn (encB m r hm x)).drop (p + 1)) = x := by
  set c := encB m r hm x
  set L := List.ofFn c
  set w := L.take p ++ L.drop (p + 1)
  have hL_len : L.length = m + r + 5 := List.length_ofFn
  have hw_len : w.length = m + r + 4 := by
    simp only [w, List.length_append, List.length_take, List.length_drop, hL_len]
    omega
  have hw_elem : ∀ (i : ℕ) (hi : i < w.length),
      w[i]'hi = if i < p then c ⟨i, by omega⟩ else c ⟨i + 1, by omega⟩ := by
    intro i hi
    simp only [w]
    split_ifs with hlt
    · have h1 : i < (L.take p).length := by simp [hL_len]; omega
      rw [List.getElem_append_left h1, List.getElem_take]
      simp only [L, List.getElem_ofFn]
    · have h1 : ¬ (i < (L.take p).length) := by simp [hL_len]; omega
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      simp only [L, List.length_take, hL_len, List.getElem_ofFn]
      congr 1
      ext
      dsimp
      omega
  have hdiff_c : diffWord c = encBDiffWord m r hm x := by
    dsimp only [c, encB]
    exact diffWord_invDiffWord _
  let wVec : Fin (m + r + 4) → Fin 4 := fun i ↦ w[i.val]'(by omega)
  have hwVec_eq : ∀ i : Fin (m + r + 4),
      wVec i = if i.val < p then c ⟨i.val, by omega⟩ else c ⟨i.val + 1, by omega⟩ :=
    fun i ↦ hw_elem i.val (by omega)
  let d := diffWord wVec
  dsimp only [decB]
  split_ifs <;> try omega
  · next hcond =>
    change (d ⟨m, by omega⟩, d ⟨m + 1, by omega⟩) ∈ {(1, 3), (2, 3), (2, 0), (3, 0)} at hcond
    have hp_lt : p < m + 1 := by
      by_contra hge
      have hd_m : d ⟨m, by omega⟩ = encBDiffWord m r hm x ⟨m, by omega⟩ := by
        dsimp only [d]
        rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m, by omega⟩]
        have hlt : m < p := by omega
        simp [hlt, hdiff_c]
      have hz_m : encBDiffWord m r hm x ⟨m, by omega⟩ = encBPrefixWord m x (Fin.last m) :=
        encBDiffWord_lt m r hm x (Fin.last m)
      rw [encBPrefixWord_last] at hz_m
      have hd_m_cases : d ⟨m, by omega⟩ = 0 ∨ d ⟨m, by omega⟩ = 3 := by
        rw [hd_m, hz_m]
        split_ifs <;> simp
      rcases hd_m_cases with hm0 | hm3
      · rw [hm0] at hcond
        simp at hcond
      · rcases eq_or_lt_of_le (show m + 1 ≤ p by omega) with rfl | hgt
        · have hd_m1 : d ⟨m + 1, by omega⟩ =
              shiftMod4 ((symVal (encBDiffWord m r hm x ⟨m + 1, by omega⟩) : ℤ) +
                (symVal (encBDiffWord m r hm x ⟨m + 2, by omega⟩) : ℤ)) := by
            dsimp only [d]
            rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m + 1, by omega⟩]
            simp [hdiff_c]
          have hmarkers := encBDiffWord_markers m r hm x
          split_ifs at hmarkers with hcomp
          · rw [Prod.mk.injEq] at hmarkers
            rw [hmarkers.1, hmarkers.2] at hd_m1
            have hval : d ⟨m + 1, by omega⟩ = 3 := by
              rw [hd_m1]; ext; rw [shiftMod4_val, symVal_def, symVal_def]; norm_num
            rw [hm3, hval] at hcond
            simp at hcond
          · rw [Prod.mk.injEq] at hmarkers
            rw [hmarkers.1, hmarkers.2] at hd_m1
            have hval : d ⟨m + 1, by omega⟩ = 1 := by
              rw [hd_m1]; ext; rw [shiftMod4_val, symVal_def, symVal_def]; norm_num
            rw [hm3, hval] at hcond
            simp at hcond
        · have hd_m1 : d ⟨m + 1, by omega⟩ = encBDiffWord m r hm x ⟨m + 1, by omega⟩ := by
            dsimp only [d]
            rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m + 1, by omega⟩]
            have hlt : m + 1 < p := by omega
            simp [hlt, hdiff_c]
          have hm1 : encBDiffWord m r hm x ⟨m + 1, by omega⟩ =
              if 5 * (r + 4) < 2 * encBSuffixNorm m r hm x then 2 else 1 := by
            have h := congrArg Prod.fst (encBDiffWord_markers m r hm x)
            split_ifs at h ⊢ <;> exact h
          rw [hm1] at hd_m1
          split_ifs at hd_m1 with hcomp
          · rw [hm3, hd_m1] at hcond; simp at hcond
          · rw [hm3, hd_m1] at hcond; simp at hcond
    let d' : Fin (m + r + 4) → Fin 4 := fun j ↦
      if j.val = m ∧ d ⟨m, by omega⟩ = 3 ∧ d ⟨m + 1, by omega⟩ = 0 then
        2
      else if m ≤ j.val ∧ d ⟨m + 1, by omega⟩ = 0 then
        compSym (d j)
      else
        d j
    have hd_m1 : d ⟨m + 1, by omega⟩ = encBDiffWord m r hm x ⟨m + 2, by omega⟩ := by
      dsimp only [d]
      rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m + 1, by omega⟩]
      have hnot_lt : ¬ (m + 1 < p) := by omega
      have hnot_eq : ¬ (m + 1 = p) := by omega
      simp [hnot_lt, hnot_eq, hdiff_c]
    have hcomp_iff : (d ⟨m + 1, by omega⟩ = 0) ↔
        encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 2 := by
      rw [hd_m1]
      have hmarkers := encBDiffWord_markers m r hm x
      split_ifs at hmarkers with hcomp <;> rw [Prod.mk.injEq] at hmarkers <;>
        rw [hmarkers.1, hmarkers.2] <;> decide
    let z : Fin (m + r + 4) → Fin 4 := encHStep1 m r hm (invDiffWord (encBPrefixWord m x))
    have hinv_eq : ∀ (k : ℕ) (hk : k < m + r + 3),
        invDiffWord (Fin.init d') ⟨k, hk⟩ =
          if k < p then z ⟨k, by omega⟩ else z ⟨k + 1, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : (⟨0, hk⟩ : Fin (m + r + 3)) = 0 := rfl
        rw [h0, invDiffWord_zero]
        have hinit0 : (Fin.init d') 0 = d' ⟨0, by omega⟩ := rfl
        rw [hinit0]
        dsimp only [d', d]
        have hnot_m : ¬ (0 = m) := by omega
        have hnot_le : ¬ (m ≤ 0) := by omega
        simp only [hnot_m, false_and, ↓reduceIte, hnot_le]
        rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨0, by omega⟩]
        by_cases hp0 : p = 0
        · subst hp0
          simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
          exact encB_eq_encHStep1_prefix m r hm x ⟨1, by omega⟩
        · have h0_lt : (0 : ℕ) < p := by omega
          simp only [h0_lt, ↓reduceDIte]
          exact encB_eq_encHStep1_prefix m r hm x ⟨0, by omega⟩
      | succ k ih =>
        intro hk
        have hsucc : (⟨k + 1, hk⟩ : Fin (m + r + 3)) = (⟨k, by omega⟩ : Fin (m + r + 2)).succ := rfl
        rw [hsucc, invDiffWord_succ]
        have hcast : (⟨k, by omega⟩ : Fin (m + r + 2)).castSucc = ⟨k, by omega⟩ := rfl
        rw [hcast, ih (by omega)]
        have hinit_k1 : (Fin.init d') (⟨k, by omega⟩ : Fin (m + r + 2)).succ =
            d' ⟨k + 1, by omega⟩ := rfl
        rw [hinit_k1]
        have hd'_k1 : d' ⟨k + 1, by omega⟩ =
            if hlt : k + 1 < p then
              diffWord c ⟨k + 1, by omega⟩
            else if heq : k + 1 = p then
              shiftMod4 ((symVal (diffWord z ⟨p, by omega⟩) : ℤ) +
                (symVal (diffWord z ⟨p + 1, by omega⟩) : ℤ))
            else
              diffWord z ⟨k + 2, by omega⟩ := by
          by_cases hm_eq : k + 1 = m
          · have hnot_lt : ¬ (k + 1 < p) := by omega
            simp only [hnot_lt, ↓reduceDIte]
            rcases lt_or_eq_of_le (show p ≤ m by omega) with hp_lt_m | hp_eq_m
            · have hnot_eq : ¬ (k + 1 = p) := by omega
              simp only [hnot_eq, ↓reduceDIte]
              have hd_m_val : d ⟨m, by omega⟩ = encBDiffWord m r hm x ⟨m + 1, by omega⟩ := by
                dsimp only [d]
                rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m, by omega⟩]
                have h1 : ¬ (m < p) := by omega
                have h2 : ¬ (m = p) := by omega
                simp [h1, h2, hdiff_c]
              have hd_m_ne3 : d ⟨m, by omega⟩ ≠ 3 := by
                rw [hd_m_val]
                have hm1 : encBDiffWord m r hm x ⟨m + 1, by omega⟩ =
                    if 5 * (r + 4) < 2 * encBSuffixNorm m r hm x then 2 else 1 := by
                  dsimp only [encBDiffWord]
                  simp only [le_rfl, true_and, encBSuffixRaw_pos_m1]
                  split_ifs <;> simp [compSym_values]
                rw [hm1]
                split_ifs <;> decide
              dsimp only [d']
              have hcond1 : ¬ ((⟨k + 1, by omega⟩ : Fin (m + r + 4)).val = m ∧
                  d ⟨m, by omega⟩ = 3 ∧ d ⟨m + 1, by omega⟩ = 0) := by
                intro h; exact hd_m_ne3 h.2.1
              have hm_le : m ≤ (⟨k + 1, by omega⟩ : Fin (m + r + 4)).val := by dsimp; omega
              rw [ite_eq_right (fun h ↦ absurd h hcond1)]
              dsimp only [d]
              rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨k + 1, by omega⟩]
              have h1 : ¬ (k + 1 < p) := by omega
              have h2 : ¬ (k + 1 = p) := by omega
              simp only [hm_le, true_and, h1, h2, ↓reduceDIte, hdiff_c]
              have hk2_lt : k + 2 < m + r + 5 := by omega
              have hraw := encBDiffWord_uncomp_suffix m r hm x ⟨k + 2, hk2_lt⟩ (by dsimp; omega)
              by_cases hcomp : diffWord wVec ⟨m + 1, by omega⟩ = 0
              · have hc2 : encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 2 :=
                  hcomp_iff.mp hcomp
                simp only [hcomp, ↓reduceIte, hc2] at hraw ⊢
                rw [hraw]
                dsimp only [encBSuffixRaw, z]
                have hidx : (⟨k + 2, hk2_lt⟩ : Fin (m + r + 5)) =
                    (⟨k + 2, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
                rw [hidx, Fin.snoc_castSucc]
              · have hc_ne2 : encBDiffWord m r hm x (⟨m + 1, by omega⟩ : Fin (m + r + 5)) ≠ 2 :=
                  fun h ↦ hcomp (hcomp_iff.mpr h)
                simp only [hcomp, ↓reduceIte, hc_ne2] at hraw ⊢
                rw [hraw]
                dsimp only [encBSuffixRaw, z]
                have hidx : (⟨k + 2, hk2_lt⟩ : Fin (m + r + 5)) =
                    (⟨k + 2, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
                rw [hidx, Fin.snoc_castSucc]
            · have heq_p : k + 1 = p := by omega
              simp only [heq_p, ↓reduceDIte]
              have hp_pos : p ≠ 0 := by omega
              have hd_m_val : d ⟨m, by omega⟩ =
                  shiftMod4 ((symVal (diffWord z ⟨m, by omega⟩) : ℤ) +
                    (symVal (encBDiffWord m r hm x ⟨m + 1, by omega⟩) : ℤ)) := by
                dsimp only [d]
                rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m, by omega⟩]
                have h2 : m = p := hp_eq_m.symm
                simp only [h2, lt_self_iff_false, hp_pos, ↓reduceDIte, hdiff_c]
                have hpm : (⟨p, hp⟩ : Fin (m + r + 5)) = ⟨m, by omega⟩ := by ext; dsimp; omega
                have hpm1 : (⟨p + 1, by omega⟩ : Fin (m + r + 5)) = ⟨m + 1, by omega⟩ := by
                  ext; dsimp; omega
                rw [hpm, hpm1, encBDiffWord_lt m r hm x ⟨m, by omega⟩]
                congr 3
                have hp_m' : (⟨p, by omega⟩ : Fin (m + r + 4)) = ⟨m, by omega⟩ := by
                  ext; dsimp; omega
                rw [hp_m']
                dsimp only [z]
                rw [diffWord_encHStep1_prefix m r hm _ ⟨m, by omega⟩, diffWord_invDiffWord]
              have hdz_m : diffWord z ⟨m, by omega⟩ = encBPrefixWord m x (Fin.last m) := by
                dsimp only [z]
                rw [diffWord_encHStep1_prefix m r hm _ ⟨m, by omega⟩, diffWord_invDiffWord]
                rfl
              have hdz_m_cases : diffWord z ⟨m, by omega⟩ = 0 ∨ diffWord z ⟨m, by omega⟩ = 3 := by
                rw [hdz_m, encBPrefixWord_last]
                split_ifs <;> simp
              have hdz_m1 : diffWord z ⟨m + 1, by omega⟩ = 1 := by
                have hraw := encBSuffixRaw_pos_m1 m r hm x
                dsimp only [encBSuffixRaw] at hraw
                have hidx : (⟨m + 1, by omega⟩ : Fin (m + r + 5)) =
                    (⟨m + 1, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
                rw [hidx, Fin.snoc_castSucc] at hraw
                exact hraw
              dsimp only [d']
              have hm_le : m ≤ p := by omega
              by_cases hcomp : d ⟨m + 1, by omega⟩ = 0
              · have hc2 := hcomp_iff.mp hcomp
                rw [hc2] at hd_m_val
                rcases hdz_m_cases with h0 | h3
                · have hdm3 : d ⟨m, by omega⟩ = 3 := by
                    rw [hd_m_val, h0]
                    ext; rw [shiftMod4_val, symVal_def, symVal_def]; norm_num
                  split_ifs with ha hb
                  · have hp_m : (⟨p, by omega⟩ : Fin (m + r + 4)) = ⟨m, by omega⟩ := by
                      ext; dsimp; omega
                    have hp1_m : (⟨p + 1, by omega⟩ : Fin (m + r + 4)) = ⟨m + 1, by omega⟩ := by
                      ext; dsimp; omega
                    rw [hp_m, hp1_m, h0, hdz_m1]
                    ext; rw [shiftMod4_val, symVal_def, symVal_def]; norm_num
                  · exfalso
                    exact ha ⟨hp_eq_m, hdm3, hcomp⟩
                  · exfalso
                    exact ha ⟨hp_eq_m, hdm3, hcomp⟩
                · have hdm2 : d ⟨m, by omega⟩ = 2 := by
                    rw [hd_m_val, h3]
                    ext; rw [shiftMod4_val, symVal_def, symVal_def]; norm_num
                  split_ifs with ha hb
                  · exfalso
                    rw [hdm2] at ha
                    exact absurd ha.2.1 (by decide)
                  · have hp_m : (⟨p, by omega⟩ : Fin (m + r + 4)) = ⟨m, by omega⟩ := by
                      ext; dsimp; omega
                    have hp1_m : (⟨p + 1, by omega⟩ : Fin (m + r + 4)) = ⟨m + 1, by omega⟩ := by
                      ext; dsimp; omega
                    rw [hp_m, hp1_m, hdm2, h3, hdz_m1, compSym_values.2.2.1]
                    ext; rw [shiftMod4_val, symVal_def, symVal_def]; norm_num
                  · exfalso
                    exact hb ⟨hm_le, hcomp⟩
              · have hc1 : encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 1 := by
                  have hmarkers := encBDiffWord_markers m r hm x
                  have hne2 : encBDiffWord m r hm x (⟨m + 1, by omega⟩ : Fin (m + r + 5)) ≠ 2 :=
                    fun h ↦ hcomp (hcomp_iff.mpr h)
                  split_ifs at hmarkers with hc <;> rw [Prod.mk.injEq] at hmarkers <;>
                    rw [hmarkers.1] at hne2 ⊢
                  exact absurd rfl hne2
                split_ifs with ha hb
                · exfalso; exact hcomp ha.2.2
                · exfalso; exact hcomp hb.2
                · have hp_m : (⟨p, by omega⟩ : Fin (m + r + 4)) = ⟨m, by omega⟩ := by
                    ext; dsimp; omega
                  have hp1_m : (⟨p + 1, by omega⟩ : Fin (m + r + 4)) = ⟨m + 1, by omega⟩ := by
                    ext; dsimp; omega
                  rw [hp_m, hp1_m, hd_m_val, hc1, hdz_m1]
          · by_cases hm_gt : m < k + 1
            · have hnot_lt : ¬ (k + 1 < p) := by omega
              have hnot_eq : ¬ (k + 1 = p) := by omega
              simp only [hnot_lt, hnot_eq, ↓reduceDIte]
              dsimp only [d']
              have hcond1 : ¬ ((⟨k + 1, by omega⟩ : Fin (m + r + 4)).val = m ∧
                  d ⟨m, by omega⟩ = 3 ∧ d ⟨m + 1, by omega⟩ = 0) := by
                intro h; dsimp at h; omega
              have hm_le : m ≤ (⟨k + 1, by omega⟩ : Fin (m + r + 4)).val := by dsimp; omega
              split_ifs with hc1 hc2
              · exact absurd hc1 hcond1
              · have hc2' := hcomp_iff.mp hc2.2
                dsimp only [d]
                rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨k + 1, by omega⟩]
                simp only [hnot_lt, hnot_eq, ↓reduceDIte, hdiff_c]
                have hk2_lt : k + 2 < m + r + 5 := by omega
                have hraw := encBDiffWord_uncomp_suffix m r hm x ⟨k + 2, hk2_lt⟩ (by dsimp; omega)
                simp only [hc2', ↓reduceIte] at hraw
                rw [hraw]
                dsimp only [encBSuffixRaw, z]
                have hidx : (⟨k + 2, hk2_lt⟩ : Fin (m + r + 5)) =
                    (⟨k + 2, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
                rw [hidx, Fin.snoc_castSucc]
              · have hc_ne2 : encBDiffWord m r hm x (⟨m + 1, by omega⟩ : Fin (m + r + 5)) ≠ 2 :=
                  fun h ↦ hc2 ⟨hm_le, hcomp_iff.mpr h⟩
                dsimp only [d]
                rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨k + 1, by omega⟩]
                simp only [hnot_lt, hnot_eq, ↓reduceDIte, hdiff_c]
                have hk2_lt : k + 2 < m + r + 5 := by omega
                have hraw := encBDiffWord_uncomp_suffix m r hm x ⟨k + 2, hk2_lt⟩ (by dsimp; omega)
                simp only [hc_ne2, ↓reduceIte] at hraw
                rw [hraw]
                dsimp only [encBSuffixRaw, z]
                have hidx : (⟨k + 2, hk2_lt⟩ : Fin (m + r + 5)) =
                    (⟨k + 2, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
                rw [hidx, Fin.snoc_castSucc]
            · dsimp only [d']
              have hcond1 : ¬ ((⟨k + 1, by omega⟩ : Fin (m + r + 4)).val = m ∧
                  d ⟨m, by omega⟩ = 3 ∧ d ⟨m + 1, by omega⟩ = 0) := by
                intro h; exact hm_eq h.1
              have hm_not_le : ¬ (m ≤ (⟨k + 1, by omega⟩ : Fin (m + r + 4)).val ∧
                  d ⟨m + 1, by omega⟩ = 0) := by
                intro h; dsimp at h; omega
              rw [ite_eq_right (fun h ↦ absurd h hcond1),
                ite_eq_right (fun h ↦ absurd h hm_not_le)]
              dsimp only [d]
              rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨k + 1, by omega⟩]
              split_ifs with hlt1 heq1 hp0
              · rfl
              · dsimp at heq1; omega
              · dsimp at heq1
                have hpm : (⟨p, hp⟩ : Fin (m + r + 5)) = ⟨p, by omega⟩ := rfl
                have hpm1 : (⟨p + 1, by omega⟩ : Fin (m + r + 5)) = ⟨p + 1, by omega⟩ := rfl
                rw [hdiff_c, hpm, hpm1,
                  encBDiffWord_lt m r hm x (⟨p, by omega⟩ : Fin (m + 1)),
                  encBDiffWord_lt m r hm x (⟨p + 1, by omega⟩ : Fin (m + 1))]
                dsimp only [z]
                rw [diffWord_encHStep1_prefix m r hm _ ⟨p, by omega⟩,
                  diffWord_encHStep1_prefix m r hm _ ⟨p + 1, by omega⟩, diffWord_invDiffWord]
              · dsimp at hlt1 heq1
                have hgt_p : p < k + 1 := by omega
                have hkm : k + 1 < m := by omega
                have hk2_lt : k + 2 < m + 1 := by omega
                rw [hdiff_c, encBDiffWord_lt m r hm x ⟨k + 2, hk2_lt⟩]
                dsimp only [z]
                rw [diffWord_encHStep1_prefix m r hm _ ⟨k + 2, hk2_lt⟩, diffWord_invDiffWord]
        rw [hd'_k1]
        split_ifs with hlt1 hlt2 heq1 hlt3 heq2
        · have hck : c ⟨k, by omega⟩ = z ⟨k, by omega⟩ :=
            encB_eq_encHStep1_prefix m r hm x ⟨k, by omega⟩
          rw [← hck]
          have hs : (⟨k + 1, by omega⟩ : Fin (m + r + 5)) =
              (⟨k, by omega⟩ : Fin (m + r + 4)).succ := rfl
          rw [hs, diffWord_succ, shiftMod4_symVal_add_shiftMod4]
          change shiftMod4 ((symVal (c ⟨k, by omega⟩) : ℤ) +
            ((symVal (c ⟨k + 1, by omega⟩) : ℤ) - (symVal (c ⟨k, by omega⟩) : ℤ))) =
            z ⟨k + 1, by omega⟩
          have hring : (symVal (c ⟨k, by omega⟩) : ℤ) +
              ((symVal (c ⟨k + 1, by omega⟩) : ℤ) - (symVal (c ⟨k, by omega⟩) : ℤ)) =
              (symVal (c ⟨k + 1, by omega⟩) : ℤ) := by ring
          rw [hring, shiftMod4_symVal]
          exact encB_eq_encHStep1_prefix m r hm x ⟨k + 1, by omega⟩
        · have hs1 : (⟨p, by omega⟩ : Fin (m + r + 4)) = (⟨k, by omega⟩ : Fin (m + r + 3)).succ :=
          by
            ext; dsimp; omega
          have hs2 : (⟨p + 1, by omega⟩ : Fin (m + r + 4)) =
              (⟨k + 1, by omega⟩ : Fin (m + r + 3)).succ := by
            ext; dsimp; omega
          rw [hs1, hs2, diffWord_succ, diffWord_succ, shiftMod4_symVal_add_shiftMod4]
          have hadd2 : ∀ (u : Fin 4) (v1 v2 : ℤ),
              shiftMod4 ((symVal u : ℤ) +
                ((symVal (shiftMod4 v1) : ℤ) + (symVal (shiftMod4 v2) : ℤ))) =
              shiftMod4 ((symVal u : ℤ) + v1 + v2) := by
            intro u v1 v2
            rw [← add_assoc (symVal u : ℤ)]
            exact shiftMod4_congr
              (Int.ModEq.add
                (Int.ModEq.add_left (symVal u : ℤ) (symVal_shiftMod4_modEq v1))
                (symVal_shiftMod4_modEq v2))
          rw [hadd2]
          change shiftMod4 ((symVal (z ⟨k, by omega⟩) : ℤ) +
            ((symVal (z ⟨k + 1, by omega⟩) : ℤ) - (symVal (z ⟨k, by omega⟩) : ℤ)) +
            ((symVal (z ⟨k + 2, by omega⟩) : ℤ) - (symVal (z ⟨k + 1, by omega⟩) : ℤ))) =
            z ⟨k + 2, by omega⟩
          have hring : (symVal (z ⟨k, by omega⟩) : ℤ) +
            ((symVal (z ⟨k + 1, by omega⟩) : ℤ) - (symVal (z ⟨k, by omega⟩) : ℤ)) +
            ((symVal (z ⟨k + 2, by omega⟩) : ℤ) - (symVal (z ⟨k + 1, by omega⟩) : ℤ)) =
            (symVal (z ⟨k + 2, by omega⟩) : ℤ) := by ring
          rw [hring, shiftMod4_symVal]
        · omega
        · omega
        · omega
        · have hs : (⟨k + 2, by omega⟩ : Fin (m + r + 4)) =
              (⟨k + 1, by omega⟩ : Fin (m + r + 3)).succ := rfl
          rw [hs, diffWord_succ, shiftMod4_symVal_add_shiftMod4]
          change shiftMod4 ((symVal (z ⟨k + 1, by omega⟩) : ℤ) +
            ((symVal (z ⟨k + 2, by omega⟩) : ℤ) - (symVal (z ⟨k + 1, by omega⟩) : ℤ))) =
            z ⟨k + 2, by omega⟩
          have hring : (symVal (z ⟨k + 1, by omega⟩) : ℤ) +
              ((symVal (z ⟨k + 2, by omega⟩) : ℤ) - (symVal (z ⟨k + 1, by omega⟩) : ℤ)) =
              (symVal (z ⟨k + 2, by omega⟩) : ℤ) := by ring
          rw [hring, shiftMod4_symVal]
    have hball :
        List.ofFn (invDiffWord (Fin.init d')) ∈
          indelBall (encH (m + 1) r (by omega) (invDiffWord (encBPrefixWord m x))) := by
      have heq_list : List.ofFn (invDiffWord (Fin.init d')) =
          (List.ofFn z).take p ++ (List.ofFn z).drop (p + 1) := by
        apply List.ext_getElem
        · simp [List.length_ofFn, z]
          omega
        · intro i hi1 hi2
          rw [List.getElem_ofFn, hinv_eq i (by simp at hi1; omega)]
          split_ifs with hlt
          · have h1 : i < ((List.ofFn z).take p).length := by simp [List.length_ofFn, z]; omega
            rw [List.getElem_append_left h1, List.getElem_take, List.getElem_ofFn]
          · have h1 : ¬ (i < ((List.ofFn z).take p).length) := by simp [List.length_ofFn, z]; omega
            rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
            congr 1
            ext
            dsimp
            simp only [List.length_take, List.length_ofFn, z]
            omega
      unfold indelBall
      rw [← list_ofFn_encHStep1 hm, heq_list]
      have hpz : p < (List.ofFn z).length := by simp [List.length_ofFn, z]; omega
      exact ⟨1, le_rfl, .step (singleInsdelStep_delete_list _ hpz) (.refl _)⟩
    rw [decH_correct (by omega) hr _ hball, decodeBPrefix_invDiffWord_encBPrefixWord]
  · next hcond =>
    have hr_pos : 1 ≤ r := by
      by_cases hr0 : r = 0
      · subst hr0; simp at hr
      · omega
    have hm_lt : m < m + r + 4 := by omega
    have hm1_lt : m + 1 < m + r + 4 := by omega
    have hm1_lt5 : m + 1 < m + r + 5 := by omega
    have hm2_lt5 : m + 2 < m + r + 5 := by omega
    have hp_ge : m + 1 ≤ p := by
      by_contra hlt
      change (d ⟨m, hm_lt⟩, d ⟨m + 1, hm1_lt⟩) ∉ {(1, 3), (2, 3), (2, 0), (3, 0)} at hcond
      rcases eq_or_lt_of_le (show p ≤ m by omega) with hp_eq_m | hlt_m
      · have hd1 : d ⟨m + 1, hm1_lt⟩ = encBDiffWord m r hm x ⟨m + 2, hm2_lt5⟩ := by
          dsimp only [d]
          rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m + 1, hm1_lt⟩]
          have h1 : ¬ (m + 1 < p) := by omega
          have h2 : ¬ (m + 1 = p) := by omega
          simp [h1, h2, hdiff_c]
        have hd0 : d ⟨m, hm_lt⟩ =
            shiftMod4 ((symVal (encBDiffWord m r hm x ⟨m, by omega⟩) : ℤ) +
              (symVal (encBDiffWord m r hm x ⟨m + 1, hm1_lt5⟩) : ℤ)) := by
          dsimp only [d]
          rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m, hm_lt⟩]
          have h1 : ¬ (m < p) := by omega
          have h2 : m = p := hp_eq_m.symm
          have hp0 : p ≠ 0 := by omega
          have hlt_pp : ¬ (p < p) := Nat.lt_irrefl p
          simp only [h2, hp0, hlt_pp, ↓reduceDIte, hdiff_c]
        have hz_m : encBDiffWord m r hm x ⟨m, by omega⟩ = encBPrefixWord m x (Fin.last m) :=
          encBDiffWord_lt m r hm x (Fin.last m)
        rw [encBPrefixWord_last] at hz_m
        have hmarkers := encBDiffWord_markers m r hm x
        rw [hd0, hd1, hz_m] at hcond
        split_ifs at hmarkers with hcomp <;> rw [Prod.mk.injEq] at hmarkers <;>
          rw [hmarkers.1, hmarkers.2] at hcond <;>
          split_ifs at hcond with hc_pref <;> revert hcond <;> decide
      · have hd_pair :
            (d ⟨m, hm_lt⟩, d ⟨m + 1, hm1_lt⟩) =
            (encBDiffWord m r hm x ⟨m + 1, hm1_lt5⟩, encBDiffWord m r hm x ⟨m + 2, hm2_lt5⟩) := by
          ext
          · dsimp only [d]
            rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m, hm_lt⟩]
            have hnot_lt : ¬ (m < p) := by omega
            have hnot_eq : ¬ (m = p) := by omega
            simp [hnot_lt, hnot_eq, hdiff_c]
          · dsimp only [d]
            rw [diffWord_delete_elem c hp wVec hwVec_eq ⟨m + 1, hm1_lt⟩]
            have hnot_lt : ¬ (m + 1 < p) := by omega
            have hnot_eq : ¬ (m + 1 = p) := by omega
            simp [hnot_lt, hnot_eq, hdiff_c]
        rw [hd_pair] at hcond
        have hmarkers := encBDiffWord_markers m r hm x
        split_ifs at hmarkers with hcomp <;> rw [Prod.mk.injEq] at hmarkers <;>
          rw [hmarkers.1, hmarkers.2] at hcond <;> revert hcond <;> decide
    have hpref : (fun i : Fin (m + 1) ↦ w[i.val]'(by omega)) = invDiffWord (encBPrefixWord m x) :=
      by
      ext i
      rw [hw_elem i.val (by omega)]
      have hlt : i.val < p := by omega
      simp [hlt, c, encB_prefix]
    rw [hpref, decodeBPrefix_invDiffWord_encBPrefixWord]

private lemma decB_correct_insert {m r : ℕ} (hm : 1 ≤ m) (hr : m + 1 < 4 ^ r)
    (x : Fin (2 * m) → ZMod 2) {p : ℕ} (hp : p ≤ m + r + 5) (a : Fin 4) :
    decB m r hm ((List.ofFn (encB m r hm x)).take p ++ [a] ++
      (List.ofFn (encB m r hm x)).drop p) = x := by
  set c := encB m r hm x
  set L := List.ofFn c
  set w := L.take p ++ [a] ++ L.drop p
  have hL_len : L.length = m + r + 5 := List.length_ofFn
  have hw_len : w.length = m + r + 6 := by
    simp only [w, List.length_append, List.length_take, List.length_drop, List.length_singleton,
      hL_len]
    omega
  have hw_elem : ∀ (i : ℕ) (hi : i < w.length),
      w[i]'hi =
        if hlt : i < p then c ⟨i, by omega⟩
        else if heq : i = p then a
        else c ⟨i - 1, by have := hi; omega⟩ := by
    intro i hi
    rw [hw_len] at hi
    simp only [w]
    split_ifs with hlt heq
    · have h1 : i < (L.take p ++ [a]).length := by simp [hL_len]; omega
      have h2 : i < (L.take p).length := by simp [hL_len]; omega
      rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_take]
      simp only [L, List.getElem_ofFn]
    · subst heq
      have h1 : i < (L.take i ++ [a]).length := by
        simp only [List.length_append, List.length_take, List.length_singleton, hL_len]; omega
      have hle : (L.take i).length ≤ i := by simp only [List.length_take, hL_len]; omega
      rw [List.getElem_append_left h1, List.getElem_append_right hle]
      simp [hL_len, hp]
    · have h1 : ¬ (i < (L.take p ++ [a]).length) := by simp [hL_len]; omega
      have h1' : (L.take p ++ [a]).length ≤ i := Nat.not_lt.mp h1
      rw [List.getElem_append_right h1', List.getElem_drop]
      simp only [L, List.length_append, List.length_take, List.length_singleton, hL_len,
        List.getElem_ofFn]
      congr 1
      ext
      dsimp
      omega
  have hdiff_c : diffWord c = encBDiffWord m r hm x := by
    dsimp only [c, encB]
    exact diffWord_invDiffWord _
  dsimp only [decB]
  split_ifs <;> try omega
  · next hcond =>
    rcases hcond with ⟨hne_wm, hd_pair⟩
    let wVec : Fin (m + r + 6) → Fin 4 := fun i ↦ w[i.val]'(by omega)
    let d := diffWord wVec
    change (d ⟨m + 2, by omega⟩, d ⟨m + 3, by omega⟩) ∈ {(1, 3), (2, 0)} at hd_pair
    have hp_cases :
        (p ≤ m ∨ (p = m + 1 ∧ a = c ⟨m, by omega⟩) ∨
          (p = m + 2 ∧ a = shiftMod4 ((symVal (c ⟨m + 1, by omega⟩) : ℤ) + 3) ∧
            encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 1)) ∨ m + 3 ≤ p := by
      by_cases hp_le : p ≤ m
      · exact Or.inl (Or.inl hp_le)
      · rcases eq_or_lt_of_le (show m + 1 ≤ p by omega) with rfl | hgt1
        · refine Or.inl (Or.inr (Or.inl ⟨rfl, ?_⟩))
          have hd_m2 : d ⟨m + 2, by omega⟩ =
              shiftMod4 ((symVal (c ⟨m + 1, by omega⟩) : ℤ) - (symVal a : ℤ)) := by
            dsimp only [d]
            rw [diffWord_insert_elem c hp a wVec (fun i ↦ hw_elem i.val (by omega)) ⟨m + 2, by
              omega⟩]
            have h1 : ¬ (m + 2 < m + 1) := by omega
            have h3 : m + 2 = m + 1 + 1 := rfl
            simp [h1, h3]
          have hd_m3 : d ⟨m + 3, by omega⟩ = encBDiffWord m r hm x ⟨m + 2, by omega⟩ := by
            dsimp only [d]
            rw [diffWord_insert_elem c hp a wVec (fun i ↦ hw_elem i.val (by omega)) ⟨m + 3, by
              omega⟩]
            have h1 : ¬ (m + 3 < m + 1) := by omega
            have h3 : ¬ (m + 3 = m + 1 + 1) := by omega
            simp [h1, h3, hdiff_c]
          have hc_m1 : c ⟨m + 1, by omega⟩ =
              shiftMod4 ((symVal (c ⟨m, by omega⟩) : ℤ) +
                (symVal (encBDiffWord m r hm x ⟨m + 1, by omega⟩) : ℤ)) := by
            have hs : (⟨m + 1, by omega⟩ : Fin (m + r + 5)) =
                (⟨m, by omega⟩ : Fin (m + r + 4)).succ := rfl
            dsimp only [c, encB]
            rw [hs, invDiffWord_succ]
            rfl
          have hmarkers := encBDiffWord_markers m r hm x
          rw [hd_m2, hd_m3] at hd_pair
          split_ifs at hmarkers with hcomp
          · rw [Prod.mk.injEq] at hmarkers
            rw [hmarkers.1] at hc_m1
            rw [hmarkers.2] at hd_pair
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd_pair
            rcases hd_pair with ⟨h2, h0⟩ | ⟨h2, h0⟩
            · contradiction
            · rw [hc_m1] at h2
              generalize c ⟨m, by omega⟩ = u at h2 ⊢
              fin_cases a <;> fin_cases u <;> (revert h2; decide)
          · rw [Prod.mk.injEq] at hmarkers
            rw [hmarkers.1] at hc_m1
            rw [hmarkers.2] at hd_pair
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd_pair
            rcases hd_pair with ⟨h1, h3⟩ | ⟨h1, h3⟩
            · rw [hc_m1] at h1
              generalize c ⟨m, by omega⟩ = u at h1 ⊢
              fin_cases a <;> fin_cases u <;> (revert h1; decide)
            · contradiction
        · rcases eq_or_lt_of_le (show m + 2 ≤ p by omega) with rfl | hgt2
          · refine Or.inl (Or.inr (Or.inr ⟨rfl, ?_⟩))
            have hd_m2 : d ⟨m + 2, by omega⟩ =
                shiftMod4 ((symVal a : ℤ) - (symVal (c ⟨m + 1, by omega⟩) : ℤ)) := by
              dsimp only [d]
              rw [diffWord_insert_elem c hp a wVec (fun i ↦ hw_elem i.val (by omega))
                ⟨m + 2, by omega⟩]
              simp
            have hd_m3 : d ⟨m + 3, by omega⟩ =
                shiftMod4 ((symVal (c ⟨m + 2, by omega⟩) : ℤ) - (symVal a : ℤ)) := by
              dsimp only [d]
              rw [diffWord_insert_elem c hp a wVec (fun i ↦ hw_elem i.val (by omega))
                ⟨m + 3, by omega⟩]
              have h1 : ¬ (m + 3 < m + 2) := by omega
              have h3 : m + 3 = m + 2 + 1 := rfl
              simp [h1, h3]
            have hc_m2 : c ⟨m + 2, by omega⟩ =
                shiftMod4 ((symVal (c ⟨m + 1, by omega⟩) : ℤ) +
                  (symVal (encBDiffWord m r hm x ⟨m + 2, by omega⟩) : ℤ)) := by
              have hs : (⟨m + 2, by omega⟩ : Fin (m + r + 5)) =
                  (⟨m + 1, by omega⟩ : Fin (m + r + 4)).succ := rfl
              dsimp only [c, encB]
              rw [hs, invDiffWord_succ]
              simp only [Fin.castSucc_mk, Fin.succ_mk]
            have hmarkers := encBDiffWord_markers m r hm x
            rw [hd_m2, hd_m3] at hd_pair
            split_ifs at hmarkers with hcomp
            · rw [Prod.mk.injEq] at hmarkers
              rw [hmarkers.2] at hc_m2
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd_pair
              rcases hd_pair with ⟨h1, h3⟩ | ⟨h2, h0⟩
              · exfalso
                rw [hc_m2] at h3
                generalize c ⟨m + 1, by omega⟩ = u at h1 h3
                fin_cases a <;> fin_cases u <;> (revert h1 h3; decide)
              · exfalso
                rw [hc_m2] at h0
                generalize c ⟨m + 1, by omega⟩ = u at h2 h0
                fin_cases a <;> fin_cases u <;> (revert h2 h0; decide)
            · rw [Prod.mk.injEq] at hmarkers
              rw [hmarkers.2] at hc_m2
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd_pair
              rcases hd_pair with ⟨h1, h3⟩ | ⟨h2, h0⟩
              · exfalso
                rw [hc_m2] at h3
                generalize c ⟨m + 1, by omega⟩ = u at h1 h3
                fin_cases a <;> fin_cases u <;> (revert h1 h3; decide)
              · refine ⟨?_, hmarkers.1⟩
                rw [hc_m2] at h0
                generalize c ⟨m + 1, by omega⟩ = u at h2 h0 ⊢
                fin_cases a <;> fin_cases u <;> (revert h2 h0; decide)
          · exact Or.inr hgt2
    let d' : Fin (m + r + 6) → Fin 4 := fun j ↦
      if m + 2 ≤ j.val ∧ d (Fin.last (m + r + 5)) = 3 then compSym (d j) else d j
    let z : Fin (m + r + 4) → Fin 4 := encHStep1 m r hm (invDiffWord (encBPrefixWord m x))
    rcases hp_cases with hp_pref | hp_suf
    · let p' : ℕ := if p ≤ m then p else if p = m + 1 then m else m + 2
      have hp'_le : p' ≤ m + 2 := by dsimp only [p']; split_ifs <;> omega
      have hp' : p' ≤ m + r + 5 := by omega
      have hw_eq_p' : w = L.take p' ++ [a] ++ L.drop p' := by
        rcases hp_pref with hp_le | ⟨rfl, ha_eq⟩ | ⟨rfl, _, _⟩
        · simp [p', hp_le, w]
        · have hnot : ¬ (m + 1 ≤ m) := by omega
          simp only [p', hnot, ↓reduceIte, w, ha_eq]
          have htake : L.take (m + 1) = L.take m ++ [L[m]'(by simp [hL_len]; omega)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hL_len]; omega)]
            rfl
          have hdrop : L.drop m = L[m]'(by simp [hL_len]; omega) :: L.drop (m + 1) :=
            List.drop_eq_getElem_cons (by simp [hL_len]; omega)
          have hLm : L[m]'(by simp [hL_len]; omega) = c ⟨m, by omega⟩ := by
            simp only [L, List.getElem_ofFn]
          rw [htake, hdrop, hLm]
          simp [List.append_assoc]
        · have hnot1 : ¬ (m + 2 ≤ m) := by omega
          simp [p', hnot1, w]
      have hw_elem' : ∀ (i : ℕ) (hi : i < m + r + 6),
          w[i]'(by rw [hw_len]; exact hi) =
            if hlt : i < p' then c ⟨i, by omega⟩
            else if i = p' then a else c ⟨i - 1, by omega⟩ := by
        intro i hi
        simp only [hw_eq_p']
        split_ifs with hlt heq
        · have h1 : i < (L.take p' ++ [a]).length := by simp [hL_len]; omega
          have h2 : i < (L.take p').length := by simp [hL_len]; omega
          rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_take]
          simp only [L, List.getElem_ofFn]
        · subst heq
          have h1 : p' < (L.take p' ++ [a]).length := by simp [hL_len]; omega
          rw [List.getElem_append_left h1, List.getElem_append_right (List.length_take_le p' L)]
          simp [hL_len, hp']
        · have h1 : ¬ (i < (L.take p' ++ [a]).length) := by simp [hL_len]; omega
          have h1' : (L.take p' ++ [a]).length ≤ i := Nat.not_lt.mp h1
          rw [List.getElem_append_right h1', List.getElem_drop]
          simp only [L, List.length_append, List.length_take, List.length_singleton, hL_len,
            List.getElem_ofFn]
          congr 1
          ext
          dsimp
          omega
      have hr_pos : 1 ≤ r := by
        by_cases hr0 : r = 0
        · subst hr0; simp at hr
        · omega
      have hd_last_iff : d (Fin.last (m + r + 5)) = 3 ↔
          encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 2 := by
        have hd_last : d (Fin.last (m + r + 5)) =
            encBDiffWord m r hm x (Fin.last (m + r + 4)) := by
          dsimp only [d]
          rw [diffWord_insert_elem c hp' a wVec (fun i ↦ hw_elem' i.val (by omega))
            (Fin.last (m + r + 5))]
          have h1 : ¬ ((Fin.last (m + r + 5)).val < p') := by dsimp; omega
          have h2 : ¬ ((Fin.last (m + r + 5)).val = p') := by dsimp; omega
          have h3 : ¬ ((Fin.last (m + r + 5)).val = p' + 1) := by dsimp; omega
          simp only [h1, h2, h3, ↓reduceDIte, hdiff_c]
          rfl
        rw [hd_last]
        have hlast_val : encBDiffWord m r hm x (Fin.last (m + r + 4)) =
            if 5 * (r + 4) < 2 * encBSuffixNorm m r hm x then 3 else 0 := by
          dsimp only [encBDiffWord, encBSuffixRaw]
          have hge : m + 1 ≤ (Fin.last (m + r + 4)).val := by dsimp; omega
          simp only [hge, true_and, Fin.snoc_last]
          split_ifs <;> simp [compSym_values]
        have hmarkers := encBDiffWord_markers m r hm x
        rw [hlast_val]
        split_ifs at hmarkers ⊢ <;> rw [Prod.mk.injEq] at hmarkers <;>
          simp [hmarkers.1]
      have hinv_eq : ∀ (k : ℕ) (hk : k < m + r + 5),
          invDiffWord (Fin.init d') ⟨k, hk⟩ =
            if hlt : k < p' then z ⟨k, by omega⟩
            else if heq : k = p' then a
            else z ⟨k - 1, by omega⟩ := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h0 : (⟨0, hk⟩ : Fin (m + r + 5)) = 0 := rfl
          rw [h0, invDiffWord_zero]
          have hinit0 : (Fin.init d') 0 = d' ⟨0, by omega⟩ := rfl
          rw [hinit0]
          dsimp only [d', d]
          have hnot_m2 : ¬ (m + 2 ≤ 0) := by omega
          simp only [hnot_m2, false_and, ↓reduceIte]
          rw [diffWord_insert_elem c hp' a wVec (fun i ↦ hw_elem' i.val (by omega)) ⟨0, by omega⟩]
          dsimp only
          by_cases hp0 : p' = 0
          · simp only [hp0, lt_irrefl, ↓reduceDIte]
          · have hlt0 : 0 < p' := by omega
            simp only [hlt0, ↓reduceDIte]
            exact encB_eq_encHStep1_prefix m r hm x ⟨0, by omega⟩
        | succ k ih =>
          intro hk
          have hsucc : (⟨k + 1, hk⟩ : Fin (m + r + 5)) =
              (⟨k, by omega⟩ : Fin (m + r + 4)).succ := rfl
          rw [hsucc, invDiffWord_succ]
          have hcast : (⟨k, by omega⟩ : Fin (m + r + 4)).castSucc = ⟨k, by omega⟩ := rfl
          rw [hcast, ih (by omega)]
          have hinit_k1 : (Fin.init d') (⟨k, by omega⟩ : Fin (m + r + 4)).succ =
              d' ⟨k + 1, by omega⟩ := rfl
          rw [hinit_k1]
          have hd'_k1 : d' ⟨k + 1, by omega⟩ =
              if hlt : k + 1 < p' then
                diffWord c ⟨k + 1, by omega⟩
              else if heq : k + 1 = p' then
                shiftMod4 ((symVal a : ℤ) - (symVal (c ⟨p' - 1, by omega⟩) : ℤ))
              else if heq1 : k + 1 = p' + 1 then
                shiftMod4 ((symVal (c ⟨p', by omega⟩) : ℤ) - (symVal a : ℤ))
              else
                diffWord z ⟨k, by omega⟩ := by
            by_cases hlt : k + 1 < p'
            · simp only [hlt, ↓reduceDIte]
              dsimp only [d', d]
              have hnot_m2 : ¬ (m + 2 ≤ k + 1) := by omega
              simp only [hnot_m2, false_and, ↓reduceIte]
              rw [diffWord_insert_elem c hp' a wVec (fun i ↦ hw_elem' i.val (by omega))
                ⟨k + 1, by omega⟩]
              simp [hlt]
            · by_cases heq : k + 1 = p'
              · have hp0 : p' ≠ 0 := by omega
                rw [dite_eq_right hlt, dite_eq_left heq]
                dsimp only [d']
                by_cases hm2_eq : m + 2 ≤ k + 1 ∧ d (Fin.last (m + r + 5)) = 3
                · exfalso
                  have hd_val : d (Fin.last (m + r + 5)) = 3 := hm2_eq.2
                  rw [hd_last_iff] at hd_val
                  rcases hp_pref with hp_le | ⟨rfl, _⟩ | ⟨_, _, hmark1⟩
                  · have hp'_le_m : p' ≤ m := by dsimp only [p']; split_ifs; omega
                    omega
                  · have hp'_eq_m : p' = m := by dsimp only [p']; split_ifs <;> omega
                    omega
                  · rw [hmark1] at hd_val; exact absurd hd_val (by decide)
                · rw [ite_eq_right (fun h ↦ absurd ⟨by omega, h.2⟩ hm2_eq)]
                  dsimp only [d]
                  rw [diffWord_insert_elem c hp' a wVec (fun i ↦ hw_elem' i.val (by omega))
                    ⟨k + 1, by omega⟩]
                  simp [heq, hp0]
              · by_cases heq1 : k + 1 = p' + 1
                · rw [dite_eq_right hlt, dite_eq_right heq, dite_eq_left heq1]
                  dsimp only [d']
                  by_cases hm2_eq : m + 2 ≤ k + 1 ∧ d (Fin.last (m + r + 5)) = 3
                  · exfalso
                    have hd_val : d (Fin.last (m + r + 5)) = 3 := hm2_eq.2
                    rw [hd_last_iff] at hd_val
                    rcases hp_pref with hp_le | ⟨rfl, _⟩ | ⟨_, _, hmark1⟩
                    · have hp'_le_m : p' ≤ m := by dsimp only [p']; split_ifs; omega
                      omega
                    · have hp'_eq_m : p' = m := by dsimp only [p']; split_ifs <;> omega
                      omega
                    · rw [hmark1] at hd_val; exact absurd hd_val (by decide)
                  · rw [ite_eq_right (fun h ↦ absurd ⟨by omega, h.2⟩ hm2_eq)]
                    dsimp only [d]
                    rw [diffWord_insert_elem c hp' a wVec (fun i ↦ hw_elem' i.val (by omega))
                      ⟨k + 1, by omega⟩]
                    simp [heq1]
                · rw [dite_eq_right hlt, dite_eq_right heq, dite_eq_right heq1]
                  change (if m + 2 ≤ (⟨k + 1, by omega⟩ : Fin (m + r + 6)).val ∧
                        d (Fin.last (m + r + 5)) = 3 then
                      compSym (diffWord wVec ⟨k + 1, by omega⟩)
                    else diffWord wVec ⟨k + 1, by omega⟩) = diffWord z ⟨k, by omega⟩
                  rw [diffWord_insert_elem c hp' a wVec (fun i ↦ hw_elem' i.val (by omega))
                    ⟨k + 1, by omega⟩]
                  simp only [hlt, heq, heq1, ↓reduceDIte, hdiff_c]
                  have hk_sub : (⟨k + 1 - 1, by omega⟩ : Fin (m + r + 5)) = ⟨k, by omega⟩ := rfl
                  simp only [hk_sub, hd_last_iff]
                  by_cases hkm : k < m + 1
                  · have hnot_m2 : ¬ (m + 2 ≤ (⟨k + 1, by omega⟩ : Fin (m + r + 6)).val ∧
                        encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 2) := by
                      intro h; dsimp at h; omega
                    simp only [hnot_m2, ↓reduceIte]
                    rw [encBDiffWord_lt m r hm x ⟨k, hkm⟩]
                    dsimp only [z]
                    rw [diffWord_encHStep1_prefix m r hm _ ⟨k, hkm⟩, diffWord_invDiffWord]
                  · have hkm_ge : m + 1 ≤ k := Nat.not_lt.mp hkm
                    have hm2_le :
                        m + 2 ≤ (⟨k + 1, by omega⟩ : Fin (m + r + 6)).val := by
                      dsimp; omega
                    simp only [hm2_le, true_and]
                    rw [encBDiffWord_uncomp_suffix m r hm x ⟨k, by omega⟩ hkm_ge]
                    dsimp only [encBSuffixRaw, z]
                    have hidx : (⟨k, by omega⟩ : Fin (m + r + 5)) =
                        (⟨k, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
                    rw [hidx, Fin.snoc_castSucc]
          have hcz_lt : ∀ (j : ℕ) (hj : j < p'), c ⟨j, by omega⟩ = z ⟨j, by omega⟩ := by
            intro j hj
            by_cases hjm : j < m + 1
            · exact encB_eq_encHStep1_prefix m r hm x ⟨j, hjm⟩
            · have hp'_eq_m2 : p' = m + 2 := by
                rcases hp_pref with hp_le | ⟨rfl, _⟩ | ⟨rfl, _, _⟩
                · have : p' ≤ m := by dsimp only [p']; split_ifs; omega
                  omega
                · have hnot : ¬ (m + 1 ≤ m) := by omega
                  have : p' = m := by simp [p', hnot]
                  omega
                · have hnot1 : ¬ (m + 2 ≤ m) := by omega
                  simp [p', hnot1]
              have hjm1 : j = m + 1 := by omega
              subst hjm1
              have hmark1 : encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 1 := by
                rcases hp_pref with hp_le | ⟨rfl, _⟩ | ⟨_, _, hmark1⟩
                · have : p' ≤ m := by dsimp only [p']; split_ifs; omega
                  omega
                · have hnot : ¬ (m + 1 ≤ m) := by omega
                  have : p' = m := by simp [p', hnot]
                  omega
                · exact hmark1
              have hs_c : (⟨m + 1, by omega⟩ : Fin (m + r + 5)) =
                  (⟨m, by omega⟩ : Fin (m + r + 4)).succ := rfl
              have hcm : c ⟨m, by omega⟩ = z ⟨m, by omega⟩ :=
                encB_eq_encHStep1_prefix m r hm x ⟨m, by omega⟩
              have hz_eq : z ⟨m + 1, by omega⟩ =
                  z (⟨m, by omega⟩ : Fin (m + r + 3)).succ := rfl
              rw [hz_eq]
              have hdz : diffWord (encHStep1 m r hm (invDiffWord (encBPrefixWord m x)))
                  (⟨m, by omega⟩ : Fin (m + r + 3)).succ = 1 := by
                rw [diffWord_succ]
                simp only [Fin.succ_mk, Fin.castSucc_mk, encHStep1, encH]
                have hnot1 : ¬ (m + 1 < m + 1) := by omega
                have hlt0 : m < m + 1 := by omega
                have hle2 : m + 1 ≤ m + 1 + 1 := by omega
                simp only [hnot1, hlt0, hle2, ↓reduceDIte]
                have hu_eq : ∀ (h : m + 1 - 1 < m + 1),
                    invDiffWord (encBPrefixWord m x) ⟨m + 1 - 1, h⟩ =
                      invDiffWord (encBPrefixWord m x) (Fin.last m) := fun _ ↦ rfl
                have hu_eq2 : ∀ (h : m < m + 1),
                    invDiffWord (encBPrefixWord m x) ⟨m, h⟩ =
                      invDiffWord (encBPrefixWord m x) (Fin.last m) := fun _ ↦ rfl
                rw [hu_eq, hu_eq2]
                generalize invDiffWord (encBPrefixWord m x) (Fin.last m) = u
                fin_cases u <;> decide
              have hz_step : encHStep1 m r hm (invDiffWord (encBPrefixWord m x))
                  (⟨m, by omega⟩ : Fin (m + r + 3)).succ =
                  shiftMod4 ((symVal (z ⟨m, by omega⟩) : ℤ) +
                    (symVal (diffWord (encHStep1 m r hm (invDiffWord (encBPrefixWord m x)))
                      (⟨m, by omega⟩ : Fin (m + r + 3)).succ) : ℤ)) := by
                rw [diffWord_succ, shiftMod4_symVal_add_shiftMod4]
                simp only [Fin.succ_mk, Fin.castSucc_mk]
                have hring : (symVal (z ⟨m, by omega⟩) : ℤ) +
                    ((symVal (z ⟨m + 1, by omega⟩) : ℤ) - (symVal (z ⟨m, by omega⟩) : ℤ)) =
                    (symVal (z ⟨m + 1, by omega⟩) : ℤ) := by ring
                rw [hring, shiftMod4_symVal]
              have hmark1' :
                  encBDiffWord m r hm x (⟨m, by omega⟩ : Fin (m + r + 4)).succ = 1 := hmark1
              dsimp only [z] at hz_step hcm ⊢
              rw [hz_step, hdz, ← hcm]
              conv_lhs => dsimp only [c, encB]; rw [hs_c, invDiffWord_succ, hmark1']
              rfl
          rw [hd'_k1]
          by_cases hlt1 : k + 1 < p'
          · have hlt0 : k < p' := by omega
            rw [dite_eq_left hlt1, dite_eq_left hlt0, dite_eq_left hlt1]
            rw [← hcz_lt k hlt0]
            have hs : (⟨k + 1, by omega⟩ : Fin (m + r + 5)) =
                (⟨k, by omega⟩ : Fin (m + r + 4)).succ := rfl
            rw [hs, diffWord_succ, shiftMod4_symVal_add_shiftMod4]
            simp only [Fin.succ_mk, Fin.castSucc_mk]
            have hring : (symVal (c ⟨k, by omega⟩) : ℤ) +
                ((symVal (c ⟨k + 1, by omega⟩) : ℤ) - (symVal (c ⟨k, by omega⟩) : ℤ)) =
                (symVal (c ⟨k + 1, by omega⟩) : ℤ) := by ring
            rw [hring, shiftMod4_symVal]
            exact hcz_lt (k + 1) hlt1
          · by_cases heq1 : k + 1 = p'
            · have hlt0 : k < p' := by omega
              rw [dite_eq_right hlt1, dite_eq_left heq1, dite_eq_left hlt0,
                dite_eq_right hlt1, dite_eq_left heq1]
              have hp_eq : (⟨p' - 1, by omega⟩ : Fin (m + r + 5)) = ⟨k, by omega⟩ := by
                ext; dsimp; omega
              rw [← hcz_lt k hlt0, hp_eq, shiftMod4_symVal_add_shiftMod4]
              have hring : (symVal (c ⟨k, by omega⟩) : ℤ) +
                  ((symVal a : ℤ) - (symVal (c ⟨k, by omega⟩) : ℤ)) = (symVal a : ℤ) := by ring
              rw [hring, shiftMod4_symVal]
            · by_cases heq2 : k + 1 = p' + 1
              · have heq0 : k = p' := by omega
                have hnot0 : ¬ (k < p') := by omega
                rw [dite_eq_right hlt1, dite_eq_right heq1, dite_eq_left heq2,
                  dite_eq_right hnot0, dite_eq_left heq0,
                  dite_eq_right hlt1, dite_eq_right heq1]
                rw [shiftMod4_symVal_add_shiftMod4]
                have hring : (symVal a : ℤ) + ((symVal (c ⟨p', by omega⟩) : ℤ) - (symVal a : ℤ)) =
                    (symVal (c ⟨p', by omega⟩) : ℤ) := by ring
                rw [hring, shiftMod4_symVal]
                have hcp : c ⟨p', by omega⟩ = z ⟨p', by omega⟩ := by
                  by_cases hpm : p' < m + 1
                  · exact encB_eq_encHStep1_prefix m r hm x ⟨p', hpm⟩
                  · have hp'_eq_m2 : p' = m + 2 := by
                      rcases hp_pref with hp_le | ⟨hp1, _⟩ | ⟨hp2, _, _⟩
                      · have : p' ≤ m := by dsimp only [p']; split_ifs; omega
                        omega
                      · have hnot : ¬ (m + 1 ≤ m) := by omega
                        have : p' = m := by simp only [p', hp1, hnot, ↓reduceIte]
                        omega
                      · have hnot1 : ¬ (m + 2 ≤ m) := by omega
                        have hnot2 : ¬ (m + 2 = m + 1) := by omega
                        simp only [p', hp2, hnot1, hnot2, ↓reduceIte]
                    have hmark1 : encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 1 := by
                      rcases hp_pref with hp_le | ⟨hp1, _⟩ | ⟨_, _, hmark1⟩
                      · have : p' ≤ m := by dsimp only [p']; split_ifs; omega
                        omega
                      · have hnot : ¬ (m + 1 ≤ m) := by omega
                        have : p' = m := by simp only [p', hp1, hnot, ↓reduceIte]
                        omega
                      · exact hmark1
                    have hcm1_z : c ⟨m + 1, by omega⟩ = z ⟨m + 1, by omega⟩ :=
                      hcz_lt (m + 1) (by omega)
                    have hp_fin : (⟨p', by omega⟩ : Fin (m + r + 5)) = ⟨m + 2, by omega⟩ := by
                      ext; dsimp; omega
                    have hp_finz : (⟨p', by omega⟩ : Fin (m + r + 4)) = ⟨m + 2, by omega⟩ := by
                      ext; dsimp; omega
                    rw [hp_fin, hp_finz]
                    have hs_c : (⟨m + 2, by omega⟩ : Fin (m + r + 5)) =
                        (⟨m + 1, by omega⟩ : Fin (m + r + 4)).succ := rfl
                    have hz_eq : z ⟨m + 2, by omega⟩ =
                        z (⟨m + 1, by omega⟩ : Fin (m + r + 3)).succ := rfl
                    have hmark2 : encBDiffWord m r hm x ⟨m + 2, by omega⟩ = 3 := by
                      have hmarkers := encBDiffWord_markers m r hm x
                      split_ifs at hmarkers with hcomp
                      · rw [Prod.mk.injEq] at hmarkers
                        rw [hmarkers.1] at hmark1
                        exact absurd hmark1 (by decide)
                      · rw [Prod.mk.injEq] at hmarkers
                        exact hmarkers.2
                    rw [hz_eq]
                    have hdz : diffWord (encHStep1 m r hm (invDiffWord (encBPrefixWord m x)))
                        (⟨m + 1, by omega⟩ : Fin (m + r + 3)).succ = 3 := by
                      rw [diffWord_succ]
                      have heq_val :
                          encHStep1 m r hm (invDiffWord (encBPrefixWord m x))
                            (⟨m + 1, by omega⟩ : Fin (m + r + 3)).succ =
                          encHStep1 m r hm (invDiffWord (encBPrefixWord m x))
                            (⟨m + 1, by omega⟩ : Fin (m + r + 3)).castSucc := by
                        simp only [Fin.succ_mk, Fin.castSucc_mk, encHStep1, encH]
                        have hnot1 : ¬ (m + 1 + 1 < m + 1) := by omega
                        have hnot2 : ¬ (m + 1 < m + 1) := by omega
                        have hle1 : m + 1 + 1 ≤ m + 1 + 1 := le_rfl
                        have hle2 : m + 1 ≤ m + 1 + 1 := by omega
                        simp only [hnot1, hnot2, hle1, hle2, ↓reduceDIte]
                      rw [heq_val]
                      generalize encHStep1 m r hm (invDiffWord (encBPrefixWord m x))
                        (⟨m + 1, by omega⟩ : Fin (m + r + 3)).castSucc = u
                      fin_cases u <;>
                        (simp only [Fin.ext_iff, shiftMod4_val, symVal_def]; norm_num)
                    have hz_step : encHStep1 m r hm (invDiffWord (encBPrefixWord m x))
                        (⟨m + 1, by omega⟩ : Fin (m + r + 3)).succ =
                        shiftMod4 ((symVal (z ⟨m + 1, by omega⟩) : ℤ) +
                          (symVal (diffWord (encHStep1 m r hm (invDiffWord (encBPrefixWord m x)))
                            (⟨m + 1, by omega⟩ : Fin (m + r + 3)).succ) : ℤ)) := by
                      rw [diffWord_succ, shiftMod4_symVal_add_shiftMod4]
                      simp only [Fin.succ_mk, Fin.castSucc_mk]
                      have hring : (symVal (z ⟨m + 1, by omega⟩) : ℤ) +
                          ((symVal (z ⟨m + 2, by omega⟩) : ℤ) - (symVal (z ⟨m + 1, by omega⟩) : ℤ))
                            =
                          (symVal (z ⟨m + 2, by omega⟩) : ℤ) := by ring
                      rw [hring, shiftMod4_symVal]
                    have hmark2' :
                        encBDiffWord m r hm x (⟨m + 1, by omega⟩ : Fin (m + r + 4)).succ = 3 :=
                      hmark2
                    dsimp only [z] at hz_step hcm1_z ⊢
                    rw [hz_step, hdz, ← hcm1_z]
                    conv_lhs => dsimp only [c, encB]; rw [hs_c, invDiffWord_succ, hmark2']
                    rfl
                rw [hcp]
                congr 1
                have hk_eq_p' : k + 1 - 1 = p' := by rw [Nat.add_sub_cancel, heq0]
                exact Fin.ext hk_eq_p'.symm
              · have hnot0 : ¬ (k < p') := by omega
                have hneq0 : ¬ (k = p') := by omega
                have hk1 : 1 ≤ k := by omega
                rw [dite_eq_right hlt1, dite_eq_right heq1, dite_eq_right heq2,
                  dite_eq_right hnot0, dite_eq_right hneq0,
                  dite_eq_right hlt1, dite_eq_right heq1]
                have hs : (⟨k, by omega⟩ : Fin (m + r + 4)) =
                    (⟨k - 1, by omega⟩ : Fin (m + r + 3)).succ := by
                  ext; dsimp; omega
                rw [hs, diffWord_succ, shiftMod4_symVal_add_shiftMod4]
                simp only [Fin.succ_mk, Fin.castSucc_mk]
                have hring : (symVal (z ⟨k - 1, by omega⟩) : ℤ) +
                    ((symVal (z ⟨k - 1 + 1, by omega⟩) : ℤ) - (symVal (z ⟨k - 1, by omega⟩) : ℤ)) =
                    (symVal (z ⟨k - 1 + 1, by omega⟩) : ℤ) := by ring
                have hk_sub : (⟨k + 1 - 1, by omega⟩ : Fin (m + r + 4)) =
                    ⟨k - 1 + 1, by omega⟩ := by ext; dsimp; omega
                rw [hring, shiftMod4_symVal, hk_sub]
      have hball :
          List.ofFn (invDiffWord (Fin.init d')) ∈
            indelBall (encH (m + 1) r (by omega) (invDiffWord (encBPrefixWord m x))) := by
        have heq_list : List.ofFn (invDiffWord (Fin.init d')) =
            (List.ofFn (encH (m + 1) r (by omega) (invDiffWord (encBPrefixWord m x)))).take p' ++
              [a] ++
              (List.ofFn (encH (m + 1) r (by omega)
                (invDiffWord (encBPrefixWord m x)))).drop p' := by
          rw [← list_ofFn_encHStep1 hm]
          have hlen_z : (List.ofFn z).length = m + r + 4 := List.length_ofFn
          have hlen_tk : ((List.ofFn z).take p').length = p' := by
            rw [List.length_take, hlen_z]; omega
          apply List.ext_getElem
          · simp only [List.length_append, List.length_take, List.length_drop,
              List.length_singleton, List.length_ofFn]
            omega
          · intro i hi1 hi2
            rw [List.length_ofFn] at hi1
            rw [List.getElem_ofFn, hinv_eq i (by omega)]
            split_ifs with hlt heq
            · have h1 : i < ((List.ofFn z).take p' ++ [a]).length := by
                rw [List.length_append, hlen_tk, List.length_singleton]; omega
              have h2 : i < ((List.ofFn z).take p').length := by rw [hlen_tk]; exact hlt
              rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_take,
                List.getElem_ofFn]
            · subst heq
              have h1 : p' < ((List.ofFn z).take p' ++ [a]).length := by
                rw [List.length_append, hlen_tk, List.length_singleton]; omega
              have hle : ((List.ofFn z).take p').length ≤ p' := by rw [hlen_tk]
              rw [List.getElem_append_left h1, List.getElem_append_right hle]
              simp only [hlen_tk, Nat.sub_self, List.getElem_singleton]
            · have hlen_prefix : ((List.ofFn z).take p' ++ [a]).length = p' + 1 := by
                rw [List.length_append, hlen_tk, List.length_singleton]
              have h1 : ¬ (i < ((List.ofFn z).take p' ++ [a]).length) := by
                rw [hlen_prefix]; omega
              have h1' : ((List.ofFn z).take p' ++ [a]).length ≤ i := Nat.not_lt.mp h1
              rw [List.getElem_append_right h1', List.getElem_drop, List.getElem_ofFn]
              simp only [hlen_prefix]
              congr 1
              ext
              dsimp
              rw [Nat.add_comm p' 1, Nat.sub_add_eq]
              have hp'_le_i1 : p' ≤ i - 1 :=
                Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq))
              exact (Nat.add_sub_of_le hp'_le_i1).symm
        rw [heq_list]
        have hpz : p' ≤
            (List.ofFn (encH (m + 1) r (by omega) (invDiffWord (encBPrefixWord m x)))).length := by
          rw [List.length_ofFn]; omega
        exact ⟨1, le_rfl, .step (singleInsdelStep_insert_list _ hpz a) (.refl _)⟩
      rw [decH_correct (by omega) hr _ hball, decodeBPrefix_invDiffWord_encBPrefixWord]
    · exfalso
      have hd_m2 : d ⟨m + 2, by omega⟩ = encBDiffWord m r hm x ⟨m + 2, by omega⟩ := by
        dsimp only [d]
        rw [diffWord_insert_elem c hp a wVec (fun i ↦ hw_elem i.val (by omega)) ⟨m + 2, by omega⟩]
        have hlt : m + 2 < p := by omega
        simp [hlt, hdiff_c]
      rw [hd_m2] at hd_pair
      have hmarkers := encBDiffWord_markers m r hm x
      split_ifs at hmarkers with hcomp
      · rw [Prod.mk.injEq] at hmarkers
        rw [hmarkers.2] at hd_pair
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd_pair
        rcases hd_pair with ⟨h01, _⟩ | ⟨h02, _⟩
        · exact absurd h01 (by decide)
        · exact absurd h02 (by decide)
      · rw [Prod.mk.injEq] at hmarkers
        rw [hmarkers.2] at hd_pair
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd_pair
        rcases hd_pair with ⟨h31, _⟩ | ⟨h32, _⟩
        · exact absurd h31 (by decide)
        · exact absurd h32 (by decide)
  · next hcond =>
    have hpref : (fun i : Fin (m + 1) ↦ w[i.val]'(by omega)) = invDiffWord (encBPrefixWord m x) :=
      by
      ext i
      rw [hw_elem i.val (by omega)]
      have hgt : m < p := by
        by_contra hle
        apply hcond
        refine ⟨?_, ?_⟩
        · rw [hw_elem (m + 1) (by omega), hw_elem (m + 2) (by omega)]
          have h1 : ¬ (m + 1 < p) := by omega
          have h2 : ¬ (m + 1 = p) := by omega
          have h3 : ¬ (m + 2 < p) := by omega
          have h4 : ¬ (m + 2 = p) := by omega
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          exact (encB_m1_ne_m2 m r hm x).symm
        · have hd2 :
              diffWord (fun i : Fin (m + r + 6) ↦ w[i.val]'(by omega)) ⟨m + 2, by omega⟩ =
                encBDiffWord m r hm x ⟨m + 1, by omega⟩ := by
            rw [diffWord_insert_elem c hp a (fun i ↦ w[i.val]'(by omega))
              (fun i ↦ hw_elem i.val (by omega)) ⟨m + 2, by omega⟩]
            have h1 : ¬ (m + 2 < p) := by omega
            have h2 : ¬ (m + 2 = p) := by omega
            have h3 : ¬ (m + 2 = p + 1) := by omega
            simp only [h1, h2, h3, ↓reduceDIte, hdiff_c]
            rfl
          have hd3 :
              diffWord (fun i : Fin (m + r + 6) ↦ w[i.val]'(by omega)) ⟨m + 3, by omega⟩ =
                encBDiffWord m r hm x ⟨m + 2, by omega⟩ := by
            rw [diffWord_insert_elem c hp a (fun i ↦ w[i.val]'(by omega))
              (fun i ↦ hw_elem i.val (by omega)) ⟨m + 3, by omega⟩]
            have h1 : ¬ (m + 3 < p) := by omega
            have h2 : ¬ (m + 3 = p) := by omega
            have h3 : ¬ (m + 3 = p + 1) := by omega
            simp only [h1, h2, h3, ↓reduceDIte, hdiff_c]
            rfl
          rw [hd2, hd3]
          exact encBDiffWord_markers_mem m r hm x
      have hilt : i.val < p := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hgt
      simp only [hilt, ↓reduceDIte]
      exact congrArg Fin.val (encB_prefix m r hm x i)
    rw [hpref, decodeBPrefix_invDiffWord_encBPrefixWord]

/-! ### Correctness and Theorem `\ref{thm:constrainedencoder2.5}` -/

/-- Correctness of Algorithm `\ref{alg:constraineddecoder}`: for every `1 ≤ m`, `m + 1 < 4 ^ r`,
`x : Fin (2 * m) → ZMod 2`, and `w ∈ indelBall (encB m r hm x)`, `decB m r hm w = x`. -/
theorem decB_correct {m r : ℕ} (hm : 1 ≤ m) (hr : m + 1 < 4 ^ r)
    (x : Fin (2 * m) → ZMod 2) {w : List (Fin 4)} (hw : w ∈ indelBall (encB m r hm x)) :
    decB m r hm w = x := by
  rcases hw with ⟨k, hk, hseq⟩
  interval_cases k
  · rw [hasInsdelSeq_zero_iff] at hseq
    subst hseq
    have hlen : (List.ofFn (encB m r hm x)).length = m + r + 5 := List.length_ofFn
    simp only [decB, hlen, ↓reduceDIte]
    have hpref :
        (fun i : Fin (m + 1) ↦ (List.ofFn (encB m r hm x))[i.val]'(by omega)) =
          invDiffWord (encBPrefixWord m x) := by
      funext i
      simp only [List.getElem_ofFn]
      exact encB_prefix m r hm x i
    rw [hpref, decodeBPrefix_invDiffWord_encBPrefixWord]
  · rw [hasInsdelSeq_succ_iff] at hseq
    rcases hseq with ⟨v, hstep, hrest⟩
    rw [hasInsdelSeq_zero_iff] at hrest
    subst hrest
    rcases singleInsdelStep_cases hstep with ⟨p, hp, a, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' : p ≤ m + r + 5 := by
        rw [List.length_ofFn] at hp
        exact hp
      exact decB_correct_insert hm hr x hp' a
    · have hp' : p < m + r + 5 := by
        rw [List.length_ofFn] at hp
        exact hp
      exact decB_correct_delete hm hr x hp'

/-- Theorem `\ref{thm:constrainedencoder2.5}` (constrained encoder correctness): whenever
`1 ≤ m`, `m + 1 < 4 ^ r`, and `5 * (m + r + 5) ≤ 2 * T` (i.e. $T \ge 2.5 n$), ${\rm ENC}^\vB$ is
a single-indel correcting synthesis-constrained encoder mapping `2 * m`-bit binary words to
quaternary words of length `n = m + r + 5` with synthesis time at most `T`. -/
theorem encB_isSingleIndelSynthEncoder {m r T : ℕ} (hm : 1 ≤ m) (hr : m + 1 < 4 ^ r)
    (hT : 5 * (m + r + 5) ≤ 2 * T) :
    IsSingleIndelSynthEncoder (2 * m) (m + r + 5) T (encB m r hm) :=
  ⟨⟨decB m r hm, fun x _ hw ↦ decB_correct hm hr x hw⟩,
    fun x ↦ synthesisTime_encB_le_of_mul hm hT x⟩

/-- Theorem `\ref{thm:constrainedencoder2.5}` ($(n, T, \mathcal{B})$-synthesis code): the image of
${\rm ENC}^\vB$ is an `(m + r + 5, T, \mathcal{B})`-synthesis code whenever `1 ≤ m`,
`m + 1 < 4 ^ r`, and `5 * (m + r + 5) ≤ 2 * T`. -/
theorem encB_isIndelSynthesisCode {m r T : ℕ} (hm : 1 ≤ m) (hr : m + 1 < 4 ^ r)
    (hT : 5 * (m + r + 5) ≤ 2 * T) :
    IsIndelSynthesisCode (m + r + 5) T (Set.range (encB m r hm)) :=
  (encB_isSingleIndelSynthEncoder hm hr hT).isIndelSynthesisCode

/-- Redundancy formula for ${\rm ENC}^\vB$: a quaternary code of length `m + r + 5` and size
`2 ^ (2 * m)` has redundancy `2 * (r + 5)` bits. -/
theorem encB_redundancy (m r : ℕ) :
    codeRedundancy (m + r + 5) (2 ^ (2 * m)) = 2 * (r + 5 : ℝ) := by
  rw [codeRedundancy]
  have hpow : ((2 ^ (2 * m) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by norm_cast
  rw [hpow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  push_cast
  ring

/-- Theorem `\ref{thm:constrainedencoder2.5}` (codebook redundancy): the range of ${\rm ENC}^\vB$
has redundancy `2 * (r + 5)` bits. -/
theorem encB_range_redundancy {m r : ℕ} (hm : 1 ≤ m) (hr : m + 1 < 4 ^ r) :
    codeRedundancy (m + r + 5) (Set.range (encB m r hm)).ncard = 2 * (r + 5 : ℝ) := by
  have hinj : Function.Injective (encB m r hm) :=
    (encB_isSingleIndelSynthEncoder (T := 5 * (m + r + 5)) hm hr (by omega)).injective
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, encB_redundancy]

/-- Theorem `\ref{thm:constrainedencoder2.5}` (bit-redundancy bound for `r = Nat.clog 4 n`):
`2 * (Nat.clog 4 n + 5) ≤ Nat.clog 2 n + 11` for every `n`, with equality
`2 * (Nat.clog 4 n + 5) = Nat.clog 2 n + 10` whenever `2 ∣ Nat.clog 2 n` (e.g. when `n` is a
power of `2`). -/
theorem encB_redundancy_le_clog (n : ℕ) :
    2 * (Nat.clog 4 n + 5 : ℝ) ≤ (Nat.clog 2 n : ℝ) + 11 ∧
      (2 ∣ Nat.clog 2 n → 2 * (Nat.clog 4 n + 5 : ℝ) = (Nat.clog 2 n : ℝ) + 10) := by
  have h := encH_redundancy_le_clog n
  refine ⟨?_, ?_⟩
  · linarith [h.1]
  · intro hdiv
    linarith [h.2 hdiv]

/-- When `Nat.clog 2 n` is odd, `2 * (Nat.clog 4 n + 5) = Nat.clog 2 n + 11` (for example at
`n = 8`, where `Nat.clog 2 8 = 3` and `2 * (Nat.clog 4 8 + 5) = 14`). -/
theorem encB_redundancy_odd_clog {n : ℕ} (hodd : ¬ 2 ∣ Nat.clog 2 n) :
    2 * (Nat.clog 4 n + 5 : ℝ) = (Nat.clog 2 n : ℝ) + 11 := by
  have h := encH_redundancy_odd_clog hodd
  linarith

/-- For every output length `n ≥ 8`, `Nat.clog 4 n + 6 ≤ n`. -/
theorem clog_four_add_six_le {n : ℕ} (hn : 8 ≤ n) : Nat.clog 4 n + 6 ≤ n := by
  have hpow : n ≤ 4 ^ (n - 6) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hsub : k + 1 - 6 = (k - 6) + 1 := by omega
      rw [hsub, pow_succ']
      omega
  have hclog : Nat.clog 4 n ≤ n - 6 := (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
  omega

/-- Theorem `\ref{thm:constrainedencoder2.5}` parametrized by output length `n ≥ 8` and
synthesis budget `5 * n ≤ 2 * T` ($T \ge 2.5 n$): setting `r = Nat.clog 4 n` and
`m = n - r - 5`, we have `1 ≤ m`, output length `m + r + 5 = n`, input length
`2 * m = 2 * n - 2 * Nat.clog 4 n - 10`, `m + 1 < 4 ^ r`, and `encB m r hm` is a
single-indel correcting synthesis-constrained encoder whose range is an
`(m + r + 5, T, \mathcal{B})`-synthesis code with redundancy `2 * (Nat.clog 4 n + 5)` bits
(at most `Nat.clog 2 n + 11` bits in general, `Nat.clog 2 n + 10` bits when `2 ∣ Nat.clog 2 n`,
and `Nat.clog 2 n + 11` bits when `¬ 2 ∣ Nat.clog 2 n`). -/
theorem encB_of_output_length {n T : ℕ} (hn : 8 ≤ n) (hT : 5 * n ≤ 2 * T) :
    let r := Nat.clog 4 n
    let m := n - r - 5
    ∃ (hm : 1 ≤ m),
      m + r + 5 = n ∧
      2 * m = 2 * n - 2 * Nat.clog 4 n - 10 ∧
      m + 1 < 4 ^ r ∧
      IsSingleIndelSynthEncoder (2 * m) (m + r + 5) T (encB m r hm) ∧
      IsIndelSynthesisCode (m + r + 5) T (Set.range (encB m r hm)) ∧
      codeRedundancy (m + r + 5) (Set.range (encB m r hm)).ncard =
        2 * (Nat.clog 4 n + 5 : ℝ) ∧
      codeRedundancy (m + r + 5) (Set.range (encB m r hm)).ncard ≤ (Nat.clog 2 n : ℝ) + 11 ∧
      (2 ∣ Nat.clog 2 n →
        codeRedundancy (m + r + 5) (Set.range (encB m r hm)).ncard =
          (Nat.clog 2 n : ℝ) + 10) ∧
      (¬ 2 ∣ Nat.clog 2 n →
        codeRedundancy (m + r + 5) (Set.range (encB m r hm)).ncard =
          (Nat.clog 2 n : ℝ) + 11) := by
  intro r m
  have h6 : r + 6 ≤ n := clog_four_add_six_le hn
  have hm : 1 ≤ m := by omega
  have hlen : m + r + 5 = n := by omega
  have h2m : 2 * m = 2 * n - 2 * Nat.clog 4 n - 10 := by omega
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r ≤ 1 := by omega
    have hpow : n ≤ 4 ^ 1 := le_trans (Nat.le_pow_clog (by decide) n)
      (Nat.pow_le_pow_right (by decide) hr1)
    omega
  have hr : m + 1 < 4 ^ r := by
    have hlt : m + 1 < n := by omega
    exact lt_of_lt_of_le hlt (Nat.le_pow_clog (by decide) n)
  have hT' : 5 * (m + r + 5) ≤ 2 * T := by
    rw [hlen]
    exact hT
  have henc := encB_isSingleIndelSynthEncoder hm hr hT'
  have hcode := encB_isIndelSynthesisCode hm hr hT'
  have hred := encB_range_redundancy hm hr
  have hclog := encB_redundancy_le_clog n
  refine ⟨hm, hlen, h2m, hr, henc, hcode, hred, ?_, ?_, ?_⟩
  · rw [hred]
    exact hclog.1
  · intro hdiv
    rw [hred]
    exact hclog.2 hdiv
  · intro hodd
    rw [hred]
    exact encB_redundancy_odd_clog hodd

/-- Concrete non-degenerate witness for Theorem `\ref{thm:constrainedencoder2.5}` at
`n = 16, T = 40` (`r = Nat.clog 4 16 = 2`, `m = 9`, input length `2 * m = 18`,
`5 * 16 ≤ 2 * 40`, and `2 ∣ Nat.clog 2 16`): `encB 9 2` is a single-indel correcting
synthesis-constrained encoder whose range is a `(16, 40, \mathcal{B})`-synthesis code of
cardinality `2 ^ 18` and redundancy `Nat.clog 2 16 + 10 = 14` bits. -/
theorem encB_witness_n_sixteen :
    let hm : 1 ≤ 9 := by omega
    IsSingleIndelSynthEncoder 18 16 40 (encB 9 2 hm) ∧
    IsIndelSynthesisCode 16 40 (Set.range (encB 9 2 hm)) ∧
    (Set.range (encB 9 2 hm)).ncard = 2 ^ 18 ∧
    codeRedundancy 16 (Set.range (encB 9 2 hm)).ncard = (Nat.clog 2 16 : ℝ) + 10 := by
  intro hm
  have hr : 9 + 1 < 4 ^ 2 := by decide
  have hT : 5 * (9 + 2 + 5) ≤ 2 * 40 := by decide
  have henc : IsSingleIndelSynthEncoder 18 16 40 (encB 9 2 hm) :=
    encB_isSingleIndelSynthEncoder hm hr hT
  have hcode : IsIndelSynthesisCode 16 40 (Set.range (encB 9 2 hm)) :=
    encB_isIndelSynthesisCode hm hr hT
  have hncard : (Set.range (encB 9 2 hm)).ncard = 2 ^ 18 := by
    rw [Set.ncard_range_of_injective henc.injective]
    simp
  have hred : codeRedundancy 16 (Set.range (encB 9 2 hm)).ncard = (Nat.clog 2 16 : ℝ) + 10 := by
    have h1 := encB_range_redundancy hm hr
    have h2 := (encB_redundancy_le_clog 16).2 (by decide : 2 ∣ Nat.clog 2 16)
    have hclog4 : Nat.clog 4 16 = 2 := by decide
    rw [hclog4] at h2
    change codeRedundancy (9 + 2 + 5) (Set.range (encB 9 2 hm)).ncard = _
    rw [h1]
    push_cast at h2 ⊢
    exact h2
  exact ⟨henc, hcode, hncard, hred⟩

end Papers.arxiv_2305_07274
