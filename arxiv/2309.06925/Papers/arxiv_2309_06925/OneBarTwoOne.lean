module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, Jianqiang Zhao, "On Some Unramified
   Families of Motivic Euler Sums", arXiv:2309.06925, https://arxiv.org/abs/2309.06925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06925.BarTwoOne
public import Papers.arxiv_2309_06925.ThreeOneThree
public import Papers.arxiv_2309_06925.TwoBarThree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 6: Proof of `(1.7)`, Theorem 1.6, Conjecture 1.4, and Errata (`arXiv:2309.06925v1`)

This module completes the formalization of Ce Xu and Jianqiang Zhao, *On some unramified families
of motivic Euler sums* (`arXiv:2309.06925v1`), proving `(1.7)` (`equ:12bar1Motivic`), assembling
the four-part Theorem 1.6 (`thm:bar21bar2Motivic`), verifying the constant-tuple cases of
Conjecture 1.4, and recording the Subsubsection 6.2.3 and Proposition 2.3 errata witnesses.

## Main declarations

- `Papers.arxiv_2309_06925.deriv_mod_three_idxOneBar2One`,
  `Papers.arxiv_2309_06925.deriv_mod_five_idxOneBar2One`,
  `Papers.arxiv_2309_06925.deriv_mod_one_idxOneBar2One`: exact $D_r$ formulas on
  $\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_k, 1)$.
- `Papers.arxiv_2309_06925.oneBar2One_motivic`,
  `Papers.arxiv_2309_06925.bar21bar2_motivic`,
  `Papers.arxiv_2309_06925.bar21_motivic`,
  `Papers.arxiv_2309_06925.thm_bar21bar2Motivic`: conditional motivic identities `(1.5)`--`(1.7)`
  and the four-part Theorem 1.6 under `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`.
- `Papers.arxiv_2309_06925.hiroseSatoUnramified_const_negTwo_three`,
  `Papers.arxiv_2309_06925.hiroseSatoUnramified_const_three_negTwo`,
  `Papers.arxiv_2309_06925.hiroseSatoUnramified_const_negTwo_one`,
  `Papers.arxiv_2309_06925.hiroseSatoUnramified_const_one_negTwo`,
  `Papers.arxiv_2309_06925.hiroseSatoUnramified_const_hypotheses`: unconditional constant-tuple
  specializations of Conjecture 1.4 (`PaperLib.MultipleZeta.HiroseSatoUnramifiedConjectureFor`).
- `Papers.arxiv_2309_06925.sec623_cut_endpoints_ne`,
  `Papers.arxiv_2309_06925.sec623_deriv_seven_oneBar2One_three`,
  `Papers.arxiv_2309_06925.sec623_rhs_deriv_seven_three`,
  `Papers.arxiv_2309_06925.prop23LiteralParenthesized`,
  `Papers.arxiv_2309_06925.prop23_literalParenthesized_two_one_not_rat`: errata counterexamples.

## Source correspondence

Corresponds to Section 1 and Section 6 of `main.tex`
(`arXiv:2309.06925v1`):
- Conjecture 1.4 (`main.tex:368–379`): `hiroseSatoUnramified_const_negTwo_three`,
  `hiroseSatoUnramified_const_three_negTwo`, `hiroseSatoUnramified_const_negTwo_one`,
  `hiroseSatoUnramified_const_one_negTwo`, `hiroseSatoUnramified_const_hypotheses`
- Theorem 1.6 (`\label{thm:bar21bar2Motivic}`), `(1.4)`--`(1.7)` (`\label{equ:1bar2Motivic}`,
  `\label{equ:bar21bar2Motivic}`, `\label{equ:bar21Motivic}`, `\label{equ:12bar1Motivic}`):
  `thm_bar21bar2Motivic`, `bar21bar2_motivic`, `bar21_motivic`, `oneBar2One_motivic`
- Subsection 6.2 (`\label{equ:D_r1bar2k1}`): `oneBar2One_motivic_step`,
  `deriv_mod_three_idxOneBar2One`, `deriv_mod_five_idxOneBar2One`, `deriv_mod_one_idxOneBar2One`

## Formalization notes

- Subsubsection 6.2.3 (`\label{sec:D_6n+7-1bar2k1}`, `main.tex:2218–2279`) states that
  $D_{6n+7} \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_k, 1) = 0$ and that both sides of `(6.3)`
  vanish for $r = 6n + 7$. At $n = 0, r = 7, k = 3$, the right-endpoint $p = 3$ cut has distinct
  endpoints $a_3 = 0 \ne 1 = a_{11}$ (`sec623_cut_endpoints_ne`, proved under standard Lean
  axioms); both sides equal matching boundary pure tensors (`sec623_deriv_seven_oneBar2One_three`,
  `sec623_rhs_deriv_seven_three`) with unconditionally nonzero right factor
  (`sec522_idxOneBar2_one_ne_zero`), and are nonzero whenever the left Lie factor is nonzero
  (`sec623_deriv_seven_oneBar2One_three_ne_zero`).
- In Proposition 2.3 (`\label{equ:2sd}`, `main.tex:535–538`), literal parenthesization of the
  exponential factor inside $\prod_{j=1}^s$ yields $(-13 + 15i)/8 \notin \mathbb{Q}$ at
  $(s, d) = (2, 1)$ (`prop23_literalParenthesized_two_one_not_rat`, proved under standard Lean
  axioms).
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct
open scoped Nat

/-! ### Left-Hand Side Derivations on $\{1, \overline{2}\}_k, 1$ -/

section OneBarTwoOneDerivations

private lemma isValidEnd6_oneBar2One (k : ℕ) :
    IsValidEnd6 ((if Even k then 0 else 3) + (3 * k + 1)) := by
  rw [isValidEnd6_iff]
  right
  by_cases hk : Even k
  · obtain ⟨m, rfl⟩ := hk
    simp only [Even.add_self, ↓reduceIte]
    omega
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hk
    simp only [hk, ↓reduceIte]
    rw [hm]
    omega

private lemma even_sub_of_odd' {k q : ℕ} (hq : Odd q) (h : q ≤ k) :
    Even (k - q) ↔ ¬ Even k := by
  obtain ⟨t, rfl⟩ := hq
  rw [Nat.even_iff, Nat.even_iff]
  omega

private lemma even_sub_of_even' {k q : ℕ} (hq : Even q) (h : q ≤ k) :
    Even (k - q) ↔ Even k := by
  obtain ⟨t, rfl⟩ := hq
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- Exact coaction derivation $D_{3q}$ for odd $q \le k$ on
$\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_k, 1)$. -/
theorem deriv_mod_three_idxOneBar2One {k q : ℕ} (hq : Odd q) (hqk : q ≤ k) :
    motivicDeriv (3 * q) (motivicEulerSum 0 (idxOneBar2One k)) =
      motivicProjLie (3 * q) (motivicEulerSum 0 (idxOneBar2 q)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxOneBar2One (k - q)) := by
  have hodd : Odd (3 * q) := (by decide : Odd 3).mul hq
  have hr3 : (3 * q) % 6 = 3 := by obtain ⟨t, rfl⟩ := hq; omega
  have hs₀ : IsValidStart6 (if Even k then 0 else 3) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxOneBar2One, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_three (a := 0) hs₀ (isValidEnd6_oneBar2One k) hodd
    (by omega : 3 * q ≤ 3 * k + 1) hr3
  simp only [zero_add] at hsum
  rw [hsum]
  have hq_not_ev : ¬ Even q := Nat.not_even_iff_odd.mpr hq
  have hL : pWord6 0 (if (if Even k then 0 else 3) = 0 ∨ (if Even k then 0 else 3) = 3
      then 3 else 4) (3 * q) = eulerWord 0 (idxOneBar2 q) := by
    rw [eulerWord_idxOneBar2]
    by_cases hk : Even k <;> simp [hk, hq_not_ev]
  have hR : pWord6 0 (((if Even k then 0 else 3) + 3) % 6) (3 * k + 1 - 3 * q) =
      eulerWord 0 (idxOneBar2One (k - q)) := by
    rw [eulerWord_idxOneBar2One, show 3 * k + 1 - 3 * q = 3 * (k - q) + 1 by omega]
    by_cases hk : Even k
    · have hodd' : ¬ Even (k - q) := by rw [even_sub_of_odd' hq hqk]; exact not_not.mpr hk
      simp [hk, hodd']
    · have hev' : Even (k - q) := (even_sub_of_odd' hq hqk).mpr hk
      simp [hk, hev']
  rw [hL, hR, ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt]

/-- Vanishing of the odd derivation $D_r$ ($r \equiv 5 \pmod 6$, $r \le 3k + 1$) on
$\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_k, 1)$. -/
theorem deriv_mod_five_idxOneBar2One {k r : ℕ} (hodd : Odd r) (hr : r ≤ 3 * k + 1)
    (hr5 : r % 6 = 5) :
    motivicDeriv r (motivicEulerSum 0 (idxOneBar2One k)) = 0 := by
  have hs₀ : IsValidStart6 (if Even k then 0 else 3) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxOneBar2One, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_five (a := 0) hs₀ (isValidEnd6_oneBar2One k) hodd hr hr5
  simp only [zero_add] at hsum
  rw [hsum]
  by_cases hk : Even k <;> simp [hk]

/-- Exact coaction derivation $D_{3q+1}$ for even $q \le k$ on
$\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_k, 1)$. -/
theorem deriv_mod_one_idxOneBar2One {k q : ℕ} (hq : Even q) (hqk : q ≤ k) :
    motivicDeriv (3 * q + 1) (motivicEulerSum 0 (idxOneBar2One k)) =
      motivicProjLie (3 * q + 1) (motivicEulerSum 0 (idxOneBar2One q)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxOneBar2 (k - q)) := by
  have hodd : Odd (3 * q + 1) := by obtain ⟨t, rfl⟩ := hq; exact ⟨3 * t, by omega⟩
  have hr1 : (3 * q + 1) % 6 = 1 := by obtain ⟨t, rfl⟩ := hq; omega
  have hs₀ : IsValidStart6 (if Even k then 0 else 3) := by
    by_cases hk : Even k <;> simp [hk, isValidStart6_iff]
  rw [motivicEulerSum_eq_iterInt, eulerWord_idxOneBar2One, motivicDeriv_iterInt_eq_sum hodd,
    length_pWord6, zero_add]
  have hsum := pWord6_cutSum_mod_one (a := 0) hs₀ (isValidEnd6_oneBar2One k) hodd
    (by omega : 3 * q + 1 ≤ 3 * k + 1) hr1
  simp only [zero_add] at hsum
  rw [hsum]
  have h1 : ((if Even k then 0 else 3) + (3 * k + 1)) % 6 = 1 := by
    have := isValidEnd6_oneBar2One k
    rw [isValidEnd6_iff] at this
    by_cases hk : Even k <;> simp only [hk, ↓reduceIte] at this ⊢ <;> omega
  simp only [h1, ↓reduceIte]
  have hL : pWord6 0 0 (3 * q + 1) = eulerWord 0 (idxOneBar2One q) := by
    rw [eulerWord_idxOneBar2One]; simp [hq]
  have hsub : 3 * k + 1 - (3 * q + 1) = 3 * (k - q) := by omega
  have hR : pWord6 0 (if Even k then 0 else 3) (3 * k + 1 - (3 * q + 1)) =
      eulerWord 0 (idxOneBar2 (k - q)) := by
    rw [hsub, eulerWord_idxOneBar2]
    by_cases hk : Even k
    · have hev' : Even (k - q) := (even_sub_of_even' hq hqk).mpr hk
      simp [hk, hev']
    · have hodd' : ¬ Even (k - q) := by rw [even_sub_of_even' hq hqk]; exact hk
      simp [hk, hodd']
  rw [hL, hR, ← motivicEulerSum_eq_iterInt, ← motivicEulerSum_eq_iterInt]

end OneBarTwoOneDerivations

/-! ### Proof of `(1.7)` (`equ:12bar1Motivic`) and Theorem 1.6 (`thm:bar21bar2Motivic`) -/

section MainTheoremOnePointSix

private lemma isAdmissible_threeOneThree_of_not_dvd {m a : ℕ} (hnd : ¬ 2 ∣ (m - a)) :
    IsAdmissibleEuler (SignedIndex.ofPosList (threeOneThreeList m a)
      (pos_threeOneThreeList m a)) := by
  have hpos_sub : 1 ≤ m - a := by
    by_contra h0
    have hz : m - a = 0 := by omega
    rw [hz] at hnd
    exact hnd ⟨0, rfl⟩
  have hlast : ∀ hne : threeOneThreeList m a ≠ [], 2 ≤ (threeOneThreeList m a).getLast hne := by
    intro hne
    have heq : threeOneThreeList m a =
        (List.replicate a 3 ++ [1] ++ List.replicate (m - a - 1) 3) ++ [3] := by
      conv_lhs =>
        rw [threeOneThreeList_def, ← Nat.sub_add_cancel hpos_sub, List.replicate_succ',
          ← List.append_assoc]
    have hget : (threeOneThreeList m a).getLast hne = 3 := by simp [heq]
    omega
  rw [isAdmissibleEuler_iff]
  intro hlast_one
  have heq : threeOneThreeList m a =
      (List.replicate a 3 ++ [1] ++ List.replicate (m - a - 1) 3) ++ [3] := by
    conv_lhs =>
      rw [threeOneThreeList_def, ← Nat.sub_add_cancel hpos_sub, List.replicate_succ',
        ← List.append_assoc]
  have hpre : ∀ c ∈ List.replicate a 3 ++ [1] ++ List.replicate (m - a - 1) 3, 1 ≤ c :=
    fun c hc ↦ pos_threeOneThreeList m a c (by rw [heq]; exact List.mem_append_left _ hc)
  have h3 : ∀ c ∈ ([3] : List ℕ), 1 ≤ c := by decide
  have hof : SignedIndex.ofPosList (threeOneThreeList m a) (pos_threeOneThreeList m a) =
      SignedIndex.ofPosList (List.replicate a 3 ++ [1] ++ List.replicate (m - a - 1) 3) hpre ++
        [.pos 3] := by
    change SignedIndex.ofPosList (threeOneThreeList m a) _ =
      SignedIndex.ofPosList (List.replicate a 3 ++ [1] ++ List.replicate (m - a - 1) 3) hpre ++
        SignedIndex.ofPosList [3] h3
    rw [← ofPosList_append]
    congr 1
  rw [hof, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton] at hlast_one
  cases hlast_one

private lemma motivicPeriod_sumMotivicThreeOneThree (m : ℕ) :
    motivicPeriod (sumMotivicThreeOneThree m) =
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
        mzv (List.replicate a 3 ++ [1] ++ List.replicate (m - a) 3) := by
  rw [sumMotivicThreeOneThree_def, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hnd : ¬ 2 ∣ (m - a) := (Finset.mem_filter.mp ha).2
  have hpos_sub : 1 ≤ m - a := by
    by_contra h0
    have hz : m - a = 0 := by omega
    rw [hz] at hnd
    exact hnd ⟨0, rfl⟩
  have hlast : ∀ hne : threeOneThreeList m a ≠ [], 2 ≤ (threeOneThreeList m a).getLast hne := by
    intro hne
    have heq : threeOneThreeList m a =
        (List.replicate a 3 ++ [1] ++ List.replicate (m - a - 1) 3) ++ [3] := by
      conv_lhs =>
        rw [threeOneThreeList_def, ← Nat.sub_add_cancel hpos_sub, List.replicate_succ',
          ← List.append_assoc]
    have hget : (threeOneThreeList m a).getLast hne = 3 := by simp [heq]
    omega
  rw [motivicMZV_eq_eulerSum, motivicPeriod_eulerSum,
    ascEulerSumReg_zero_of_admissible (isAdmissible_threeOneThree_of_not_dvd hnd),
    ascEulerSum_ofPosList (pos_threeOneThreeList m a) hlast, threeOneThreeList_def]

private lemma sumMotivicThreeOneThree_zero : sumMotivicThreeOneThree 0 = 0 := by
  rw [sumMotivicThreeOneThree_def]
  have hfilt : (Finset.range (0 + 1)).filter (fun a ↦ ¬ 2 ∣ (0 - a)) = ∅ := by decide
  rw [hfilt, Finset.sum_empty]

private lemma idxOneBar2One_motivic_zero_eq : motivicEulerSum 0 (idxOneBar2One 0) = 0 := by
  have h0 : idxOneBar2One 0 = [.pos 1] := by simp [idxOneBar2One_def, idxOneBar2_zero]
  rw [h0, motivicEulerSum_eq_iterInt, eulerWord_zero_cons, eulerWord_zero_nil]
  have h1 : zetaWord 1 = [.pos] := by rw [zetaWord_of_pos le_rfl, List.replicate_zero]
  change motivicIterInt .zero [.pos] .pos = 0
  rw [← h1, ← motivicZeta_eq_iterInt, motivicZeta_one]

/-- Inductive step for the $\{1, \overline{2}\}_k, 1$ motivic evaluation under the alternating
$(1, \overline{2})$ evaluation conjecture: assuming the identity holds for all $1 \le l < k$,
proves it at $k \ge 1$. -/
theorem oneBar2One_motivic_step (hconj : HiroseSatoAlternatingTwoOneConjecture) {k : ℕ}
    (hk : 1 ≤ k)
    (ih : ∀ l, 1 ≤ l → l < k →
      (2 : ℚ) ^ (3 * l - 1) • motivicEulerSum 0 (idxOneBar2One l) =
        (-3 : ℚ) • sumMotivicThreeOneThree l) :
    (2 : ℚ) ^ (3 * k - 1) • motivicEulerSum 0 (idxOneBar2One k) =
      (-3 : ℚ) • sumMotivicThreeOneThree k := by
  have hwtL : (2 : ℚ) ^ (3 * k - 1) • motivicEulerSum 0 (idxOneBar2One k) ∈
      motivicWeightPiece (3 * k + 1) := by
    refine Submodule.smul_mem _ _ ?_
    have h := motivicEulerSum_mem_weightPiece 0 (idxOneBar2One k)
    rwa [zero_add, weight_idxOneBar2One] at h
  have hwtR : (-3 : ℚ) • sumMotivicThreeOneThree k ∈ motivicWeightPiece (3 * k + 1) :=
    Submodule.smul_mem _ _ (sumMotivicThreeOneThree_mem_weightPiece k)
  refine eq_of_motivicDeriv_eq_of_period_eq (by omega) hwtL hwtR ?_ ?_
  · intro r hodd hlt
    have hr2 : r % 2 = 1 := Nat.odd_iff.mp hodd
    rcases (by omega : r % 6 = 1 ∨ r % 6 = 3 ∨ r % 6 = 5) with hr1 | hr3 | hr5
    · rcases eq_or_ne r 1 with rfl | hr_ne1
      · rw [map_smul, map_smul, lem_D1 (idxOneBar2One_not_mem_neg_one k), smul_zero,
          sumMotivicThreeOneThree_def, map_sum,
          Finset.sum_eq_zero (fun a _ ↦ by
            rw [motivicMZV_eq_eulerSum, lem_D1 (not_mem_neg_one_ofPosList _ _)]),
          smul_zero]
      · obtain ⟨q, rfl⟩ : ∃ q, r = 3 * q + 1 := ⟨r / 3, by omega⟩
        have hq : Even q := ⟨q / 2, by omega⟩
        have hq_pos : 1 ≤ q := by omega
        have hqk : q < k := by omega
        have hdiv : (3 * q + 1) / 3 = q := by omega
        rw [map_smul, map_smul, deriv_mod_one_idxOneBar2One hq hqk.le,
          deriv_mod_seven_sumMotivicThreeOneThree hodd hlt hr1 (by omega), hdiv]
        have hpow : (2 : ℚ) ^ (3 * k - 1) = (2 : ℚ) ^ (3 * q - 1) * (2 : ℚ) ^ (3 * (k - q)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, mul_smul, ← tmul_smul, smul_tmul', ← map_smul, ih q hq_pos hqk, map_smul,
          smul_tmul', idxOneBar2_def, zhao_one_neg_two_motivic (k - q)]
    · obtain ⟨q, rfl⟩ : ∃ q, r = 3 * q := ⟨r / 3, by omega⟩
      have hq : Odd q := ⟨q / 2, by omega⟩
      have hqk : q ≤ k := by omega
      have hdiv : (3 * q) / 3 = q := by omega
      rw [map_smul, map_smul, deriv_mod_three_idxOneBar2One hq hqk,
        deriv_mod_three_sumMotivicThreeOneThree hodd hlt hr3, hdiv]
      rcases eq_or_lt_of_le hqk with rfl | hlt_qk
      · rw [Nat.sub_self, idxOneBar2One_motivic_zero_eq, sumMotivicThreeOneThree_zero,
          tmul_zero, tmul_zero, smul_zero, smul_zero]
      · have hkq_pos : 1 ≤ k - q := by omega
        have hpow : (2 : ℚ) ^ (3 * k - 1) = (2 : ℚ) ^ (3 * q) * (2 : ℚ) ^ (3 * (k - q) - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, mul_smul, ← tmul_smul, ih (k - q) hkq_pos (by have := hq.pos; omega),
          tmul_smul, smul_comm, smul_tmul', ← map_smul, idxOneBar2_def,
          zhao_one_neg_two_motivic q]
    · rw [map_smul, map_smul, deriv_mod_five_idxOneBar2One hodd hlt.le hr5,
        deriv_mod_five_sumMotivicThreeOneThree hodd hlt hr5, smul_zero, smul_zero]
  · have hreal := (hconj k hk).2.1
    rw [map_smul, map_smul, Rat.smul_def, Rat.smul_def, motivicPeriod_eulerSum,
      motivicPeriod_sumMotivicThreeOneThree, idxOneBar2One_def, idxOneBar2_def]
    simpa only [Rat.cast_pow, Rat.cast_ofNat, Rat.cast_neg] using hreal

/-- Motivic evaluation of $\zeta^{\mathfrak{m}}(\{1, \overline{2}\}_l, 1)$ for all $l \ge 1$
under `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`. -/
theorem oneBar2One_motivic (hconj : HiroseSatoAlternatingTwoOneConjecture) (l : ℕ) (hl : 1 ≤ l) :
    (2 : ℚ) ^ (3 * l - 1) • motivicEulerSum 0 (idxOneBar2One l) =
      (-3 : ℚ) • sumMotivicThreeOneThree l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    exact oneBar2One_motivic_step hconj hl (fun m hm hml ↦ ih m hml hm)

/-- Shifted motivic evaluation $2^{3l+1} \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_l, 1) =
\zeta_1^{\mathfrak{m}}(3_l)$ for all $l \in \mathbb{N}$ under
`MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`. -/
theorem oneBar2One_motivic_shifted (hconj : HiroseSatoAlternatingTwoOneConjecture) (l : ℕ) :
    (2 : ℚ) ^ (3 * l + 1) • motivicEulerSum 0 (idxOneBar2One l) =
      motivicMZV 1 (List.replicate l 3) (pos_replicate_three l) := by
  cases l with
  | zero => exact oneBar2One_motivic_zero
  | succ m =>
    have hpow : (2 : ℚ) ^ (3 * (m + 1) + 1) = (4 : ℚ) * (2 : ℚ) ^ (3 * (m + 1) - 1) := by
      have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
      rw [h4, ← pow_add]
      congr 1
      omega
    rw [hpow, mul_smul, oneBar2One_motivic hconj (m + 1) (by omega), smul_smul,
      show (4 : ℚ) * (-3 : ℚ) = -12 by norm_num, motivicMZV_one_three_rep (m + 1)]

private theorem bar21bar2_and_bar21_motivic (hconj : HiroseSatoAlternatingTwoOneConjecture)
    (l : ℕ) :
    ((2 : ℚ) ^ (3 * l + 1) • motivicEulerSum 0 (idxBar21Bar2 l) =
        -sumAltMotivicThreeTwoThree l) ∧
      ((2 : ℚ) ^ (3 * l) • motivicEulerSum 0 (idxBar21 l) =
        motivicMZV 0 (List.replicate l 3) (pos_replicate_three l) -
          (2 : ℚ) • sumAltMotivicOneThreeTwoThree l) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero => exact ⟨bar21bar2_motivic_zero, bar21_motivic_zero⟩
    | succ m =>
      have h15 : (2 : ℚ) ^ (3 * (m + 1)) • motivicEulerSum 0 (idxBar21 (m + 1)) =
          motivicMZV 0 (List.replicate (m + 1) 3) (pos_replicate_three (m + 1)) -
            (2 : ℚ) • sumAltMotivicOneThreeTwoThree (m + 1) :=
        bar21_motivic_step hconj (by omega)
          (fun j hj ↦ (ih j hj).1) (fun j hj ↦ (ih j hj).2)
          (fun j _ ↦ oneBar2One_motivic_shifted hconj j)
      have h14 : (2 : ℚ) ^ (3 * (m + 1) + 1) • motivicEulerSum 0 (idxBar21Bar2 (m + 1)) =
          -sumAltMotivicThreeTwoThree (m + 1) :=
        bar21bar2_motivic_step hconj (by omega) (fun j hj ↦ (ih j hj).1) fun j hj ↦ by
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact h15
          · exact (ih j hlt).2
      exact ⟨h14, h15⟩

/-- Motivic evaluation of $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_l, \overline{2})$ for all
$l \in \mathbb{N}$ under `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`. -/
theorem bar21bar2_motivic (hconj : HiroseSatoAlternatingTwoOneConjecture) (l : ℕ) :
    (2 : ℚ) ^ (3 * l + 1) • motivicEulerSum 0 (idxBar21Bar2 l) =
      -sumAltMotivicThreeTwoThree l :=
  (bar21bar2_and_bar21_motivic hconj l).1

/-- Motivic evaluation of $\zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_l)$ for all
$l \in \mathbb{N}$ under `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`. -/
theorem bar21_motivic (hconj : HiroseSatoAlternatingTwoOneConjecture) (l : ℕ) :
    (2 : ℚ) ^ (3 * l) • motivicEulerSum 0 (idxBar21 l) =
      motivicMZV 0 (List.replicate l 3) (pos_replicate_three l) -
        (2 : ℚ) • sumAltMotivicOneThreeTwoThree l :=
  (bar21bar2_and_bar21_motivic hconj l).2

/-- Motivic evaluation of the four alternating $(1, \overline{2})$-families for all $l \ge 1$,
assuming `MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`. -/
theorem thm_bar21bar2Motivic (hconj : HiroseSatoAlternatingTwoOneConjecture) {l : ℕ} (hl : 1 ≤ l) :
    ((2 : ℚ) ^ (3 * l) • motivicEulerSum 0 (List.flatten (List.replicate l [.pos 1, .neg 2])) =
      motivicMZV 0 (List.replicate l 3) (pos_replicate_three l)) ∧
    ((2 : ℚ) ^ (3 * l + 1) •
        motivicEulerSum 0 (List.flatten (List.replicate l [.neg 2, .pos 1]) ++ [.neg 2]) =
      -∑ a ∈ Finset.range (l + 1),
        ((-1 : ℚ) ^ a) •
          motivicMZV 0 (List.replicate a 3 ++ [2] ++ List.replicate (l - a) 3)
            (pos_threeTwoThreeList l a)) ∧
    ((2 : ℚ) ^ (3 * l) • motivicEulerSum 0 (List.flatten (List.replicate l [.neg 2, .pos 1])) =
      motivicMZV 0 (List.replicate l 3) (pos_replicate_three l) -
        (2 : ℚ) • ∑ a ∈ Finset.range l,
          ((-1 : ℚ) ^ a) •
            motivicMZV 1 (List.replicate a 3 ++ [2] ++ List.replicate (l - 1 - a) 3)
              (pos_threeTwoThreeList (l - 1) a)) ∧
    ((2 : ℚ) ^ (3 * l - 1) •
        motivicEulerSum 0 (List.flatten (List.replicate l [.pos 1, .neg 2]) ++ [.pos 1]) =
      (-3 : ℚ) • ∑ a ∈ (Finset.range (l + 1)).filter (fun a ↦ ¬ 2 ∣ (l - a)),
        motivicMZV 0 (List.replicate a 3 ++ [1] ++ List.replicate (l - a) 3)
          (pos_threeOneThreeList l a)) :=
  ⟨zhao_one_neg_two_motivic l,
    by simpa only [idxBar21Bar2_def, idxBar21_def, sumAltMotivicThreeTwoThree_def,
      threeTwoThreeList_def] using bar21bar2_motivic hconj l,
    by simpa only [idxBar21_def, sumAltMotivicOneThreeTwoThree_def,
      threeTwoThreeList_def] using bar21_motivic hconj l,
    by simpa only [idxOneBar2One_def, idxOneBar2_def, sumMotivicThreeOneThree_def,
      threeOneThreeList_def] using oneBar2One_motivic hconj l hl⟩

end MainTheoremOnePointSix

/-! ### Constant-Tuple Cases of Conjecture 1.4 (`HiroseSatoUnramifiedConjectureFor`) -/

section ConstantTupleUnramified

private lemma list_ofFn_const {α : Type*} (n : ℕ) (c : α) :
    (List.ofFn fun _ : Fin n ↦ c) = List.replicate n c := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private lemma sum_perm_const {M : Type*} [AddCommGroup M] [Module ℚ M] (n : ℕ) (z : M) :
    (∑ _ : Equiv.Perm (Fin n), z) = (Nat.factorial n : ℚ) • z := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℚ]

private lemma hiroseSatoUnramified_const {a l : ℕ} (hl : 1 ≤ l) (x y : SignedIndex)
    (heven : IsUnramified (a + l * (x.abs + y.abs))
      (motivicEulerSum a (List.flatten (List.replicate l [x, y]))))
    (hodd : IsUnramified (a + (l - 1) * (x.abs + y.abs) + x.abs)
      (motivicEulerSum a (List.flatten (List.replicate (l - 1) [x, y]) ++ [x]))) :
    HiroseSatoUnramifiedConjectureFor a l hl (fun _ ↦ x) (fun _ ↦ y) := by
  rw [hiroseSatoUnramifiedConjectureFor_def]
  simp only [list_ofFn_const, sum_perm_const]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have hw : a + l * (x.abs : ℕ) + l * (y.abs : ℕ) = a + l * ((x.abs : ℕ) + (y.abs : ℕ)) := by
      ring
    rw [hw]
    exact isUnramified_smul _ (isUnramified_smul _ heven)
  · have hw : a + l * (x.abs : ℕ) + (l - 1) * (y.abs : ℕ) =
        a + (l - 1) * ((x.abs : ℕ) + (y.abs : ℕ)) + (x.abs : ℕ) := by
      cases l with
      | zero => omega
      | succ m => simp only [Nat.succ_sub_one]; ring
    rw [hw]
    exact isUnramified_smul _ (isUnramified_smul _ hodd)

/-- Unconditional constant-tuple instance $(x, y) = (\overline{2}, 3)$ of the Hirose--Sato
unramified permutation-sum conjecture. -/
theorem hiroseSatoUnramified_const_negTwo_three (a l : ℕ) (hl : 1 ≤ l) :
    HiroseSatoUnramifiedConjectureFor a l hl (fun _ ↦ .neg 2) (fun _ ↦ .pos 3) := by
  have h1 : ((SignedIndex.neg 2).abs : ℕ) = 2 := rfl
  have h2 : ((SignedIndex.pos 3).abs : ℕ) = 3 := rfl
  refine hiroseSatoUnramified_const hl (.neg 2) (.pos 3) ?_ ?_
  · rw [show a + l * (((SignedIndex.neg 2).abs : ℕ) + ((SignedIndex.pos 3).abs : ℕ)) =
      a + 5 * l by rw [h1, h2]; ring, ← idx23_def]
    exact (thm_2bar3Motivic a l).1
  · rw [show a + (l - 1) * (((SignedIndex.neg 2).abs : ℕ) + ((SignedIndex.pos 3).abs : ℕ)) +
      ((SignedIndex.neg 2).abs : ℕ) = a + 5 * (l - 1) + 2 by rw [h1, h2]; ring,
      ← idx23_def, ← idx232_def]
    exact (thm_2bar3Motivic a (l - 1)).2.1

/-- Unconditional constant-tuple instance $(x, y) = (3, \overline{2})$ of the Hirose--Sato
unramified permutation-sum conjecture. -/
theorem hiroseSatoUnramified_const_three_negTwo (a l : ℕ) (hl : 1 ≤ l) :
    HiroseSatoUnramifiedConjectureFor a l hl (fun _ ↦ .pos 3) (fun _ ↦ .neg 2) := by
  have h1 : ((SignedIndex.pos 3).abs : ℕ) = 3 := rfl
  have h2 : ((SignedIndex.neg 2).abs : ℕ) = 2 := rfl
  refine hiroseSatoUnramified_const hl (.pos 3) (.neg 2) ?_ ?_
  · rw [show a + l * (((SignedIndex.pos 3).abs : ℕ) + ((SignedIndex.neg 2).abs : ℕ)) =
      a + 5 * l by rw [h1, h2]; ring, ← idx32_def]
    exact (thm_2bar3Motivic a l).2.2.1
  · rw [show a + (l - 1) * (((SignedIndex.pos 3).abs : ℕ) + ((SignedIndex.neg 2).abs : ℕ)) +
      ((SignedIndex.pos 3).abs : ℕ) = a + 5 * (l - 1) + 3 by rw [h1, h2]; ring,
      ← idx32_def, ← idx323_def]
    exact (thm_2bar3Motivic a (l - 1)).2.2.2

/-- Unconditional constant-tuple instance $(x, y) = (\overline{2}, 1)$ of the Hirose--Sato
unramified permutation-sum conjecture. -/
theorem hiroseSatoUnramified_const_negTwo_one (a l : ℕ) (hl : 1 ≤ l) :
    HiroseSatoUnramifiedConjectureFor a l hl (fun _ ↦ .neg 2) (fun _ ↦ .pos 1) := by
  have h1 : ((SignedIndex.neg 2).abs : ℕ) = 2 := rfl
  have h2 : ((SignedIndex.pos 1).abs : ℕ) = 1 := rfl
  refine hiroseSatoUnramified_const hl (.neg 2) (.pos 1) ?_ ?_
  · rw [show a + l * (((SignedIndex.neg 2).abs : ℕ) + ((SignedIndex.pos 1).abs : ℕ)) =
      a + 3 * l by rw [h1, h2]; ring, ← idxBar21_def]
    exact (thm_bar21Motivic a l).1
  · rw [show a + (l - 1) * (((SignedIndex.neg 2).abs : ℕ) + ((SignedIndex.pos 1).abs : ℕ)) +
      ((SignedIndex.neg 2).abs : ℕ) = a + 3 * (l - 1) + 2 by rw [h1, h2]; ring,
      ← idxBar21_def, ← idxBar21Bar2_def]
    exact (thm_bar21Motivic a (l - 1)).2.1

/-- Unconditional constant-tuple instance $(x, y) = (1, \overline{2})$ of the Hirose--Sato
unramified permutation-sum conjecture. -/
theorem hiroseSatoUnramified_const_one_negTwo (a l : ℕ) (hl : 1 ≤ l) :
    HiroseSatoUnramifiedConjectureFor a l hl (fun _ ↦ .pos 1) (fun _ ↦ .neg 2) := by
  have h1 : ((SignedIndex.pos 1).abs : ℕ) = 1 := rfl
  have h2 : ((SignedIndex.neg 2).abs : ℕ) = 2 := rfl
  refine hiroseSatoUnramified_const hl (.pos 1) (.neg 2) ?_ ?_
  · rw [show a + l * (((SignedIndex.pos 1).abs : ℕ) + ((SignedIndex.neg 2).abs : ℕ)) =
      a + 3 * l by rw [h1, h2]; ring, ← idxOneBar2_def]
    exact (thm_bar21Motivic a l).2.2.1
  · rw [show a + (l - 1) * (((SignedIndex.pos 1).abs : ℕ) + ((SignedIndex.neg 2).abs : ℕ)) +
      ((SignedIndex.pos 1).abs : ℕ) = a + 3 * (l - 1) + 1 by rw [h1, h2]; ring,
      ← idxOneBar2_def, ← idxOneBar2One_def]
    exact (thm_bar21Motivic a (l - 1)).2.2.2

/-- Verification that all four constant-tuple pairs $(\overline{2}, 3)$, $(3, \overline{2})$,
$(\overline{2}, 1)$, and $(1, \overline{2})$ satisfy the alternating-parity and disjoint-$1$
hypotheses of the Hirose--Sato permutation-sum conjecture for every $l \ge 1$. -/
theorem hiroseSatoUnramified_const_hypotheses (l : ℕ) :
    (∀ x y : SignedIndex,
      ((x = .neg 2 ∧ y = .pos 3) ∨ (x = .pos 3 ∧ y = .neg 2) ∨
        (x = .neg 2 ∧ y = .pos 1) ∨ (x = .pos 1 ∧ y = .neg 2)) →
      (∀ _ : Fin l, SignedIndex.isAlternatingParity x = true) ∧
        (∀ _ : Fin l, SignedIndex.isAlternatingParity y = true) ∧
        ¬ (SignedIndex.pos 1 ∈ Set.range (fun _ : Fin l ↦ x) ∧
          SignedIndex.pos 1 ∈ Set.range (fun _ : Fin l ↦ y))) := by
  rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨fun _ ↦ by decide, fun _ ↦ by decide, by rintro ⟨⟨_, h⟩, _⟩; cases h⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ by decide, by rintro ⟨⟨_, h⟩, _⟩; cases h⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ by decide, by rintro ⟨⟨_, h⟩, _⟩; cases h⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ by decide, by rintro ⟨_, ⟨_, h⟩⟩; cases h⟩

end ConstantTupleUnramified

/-! ### Section 6.2.3 ($r = 7, k = 3$) and Proposition 2.3 (`equ:2sd`) Errata Witnesses -/

section ErrataWitnesses

/-- Endpoint discrepancy at $k = 3, r = 7, p = 3$ in $\rho(\{1, \overline{2}\}_3, 1)$:
$a_3 = 0 \ne 1 = a_{11}$. -/
theorem sec623_cut_endpoints_ne :
    cutLeft .zero (eulerWord 0 (idxOneBar2One 3)) .pos 3 ≠
      cutRight .zero (eulerWord 0 (idxOneBar2One 3)) .pos 7 3 := by
  rw [eulerWord_idxOneBar2One]
  simp only [show ¬ Even 3 by decide, ↓reduceIte]
  rw [cutLeft_pWord6_add_of_pos (a := 0) (s₀ := 3) (N := 10) (m := 3) (by omega) (by omega),
    cutRight_pWord6_add (a := 0) (s₀ := 3) (N := 10) (r := 7) (m := 3)
      (by rw [isValidEnd6_iff]; right; decide) (by omega)]
  decide

/-- Exact $D_7$-derivation at $k = 3$:
$D_7 \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_3, 1) =
\zeta^{\mathfrak{l}}(\{1, \overline{2}\}_2, 1) \otimes \zeta^{\mathfrak{m}}(1, \overline{2})$. -/
theorem sec623_deriv_seven_oneBar2One_three :
    motivicDeriv 7 (motivicEulerSum 0 (idxOneBar2One 3)) =
      motivicProjLie 7 (motivicEulerSum 0 (idxOneBar2One 2)) ⊗ₜ[ℚ]
        motivicEulerSum 0 (idxOneBar2 1) := by
  simpa using deriv_mod_one_idxOneBar2One (k := 3) (q := 2) (by decide) (by omega)

/-- Non-vanishing of $D_7 \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_3, 1)$ whenever
$\zeta^{\mathfrak{l}}(\{1, \overline{2}\}_2, 1) \ne 0$ in $\mathcal{L}^2_7$. -/
theorem sec623_deriv_seven_oneBar2One_three_ne_zero
    (hlie : motivicProjLie 7 (motivicEulerSum 0 (idxOneBar2One 2)) ≠ 0) :
    motivicDeriv 7 (motivicEulerSum 0 (idxOneBar2One 3)) ≠ 0 := by
  rw [sec623_deriv_seven_oneBar2One_three]
  exact tmul_ne_zero_of_ne_zero hlie sec522_idxOneBar2_one_ne_zero

/-- Exact $D_7$-derivation on the alternating-313 sum at $k = 3$:
$D_7\bigl(-3\sum_{a+b=3,\,2\nmid b} \zeta^{\mathfrak{m}}(3_a, 1, 3_b)\bigr) =
-3\bigl(\sum_{a+b=2,\,2\nmid b} \zeta^{\mathfrak{l}}(3_a, 1, 3_b)\bigr) \otimes
\zeta^{\mathfrak{m}}(3)$, matching the left-hand side. -/
theorem sec623_rhs_deriv_seven_three :
    motivicDeriv 7 ((-3 : ℚ) • sumMotivicThreeOneThree 3) =
      (-3 : ℚ) •
        (motivicProjLie 7 (sumMotivicThreeOneThree 2) ⊗ₜ[ℚ]
          motivicMZV 0 (List.replicate 1 3) (pos_replicate_three 1)) := by
  rw [map_smul]
  simpa using congrArg ((-3 : ℚ) • ·)
    (deriv_mod_seven_sumMotivicThreeOneThree (m := 3) (r := 7) (by decide) (by omega)
      (by decide) (by omega))

/-- Literal parenthesization of the Shen--He coefficient formula with the exponential factor placed
inside the product $\prod_{j=1}^s (\cdots)$. -/
noncomputable def prop23LiteralParenthesized (s d : ℕ) : ℂ :=
  let α : ℂ := Complex.exp (Real.pi * Complex.I / (2 * (s : ℂ)))
  (-2 * ((2 * s * d)! : ℂ)) / ((16 : ℂ) ^ (s * d) * (bernoulli (2 * s * d) : ℂ)) *
    ∑ n ∈ compFinset s (s * d),
      ∏ j : Fin s,
        (((1 + α) ^ (2 * n j + 1) + (1 - α) ^ (2 * n j + 1)) /
          (2 * ((2 * n j + 1)! : ℂ)) *
          Complex.exp ((Real.pi * Complex.I / (s : ℂ)) *
            ∑ k : Fin s, ((2 * k.1 + 1 : ℕ) : ℂ) * n k))

private lemma compFinset_two_two :
    compFinset 2 2 = ({![2, 0], ![1, 1], ![0, 2]} : Finset (Fin 2 → ℕ)) := by
  ext n
  simp only [mem_compFinset, Fin.sum_univ_two, Fin.isValue, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> norm_num⟩
  rcases (by omega : (n 0 = 2 ∧ n 1 = 0) ∨ (n 0 = 1 ∧ n 1 = 1) ∨ (n 0 = 0 ∧ n 1 = 2)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; funext i; fin_cases i <;> simp [h0, h1]
  · right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; funext i; fin_cases i <;> simp [h0, h1]

private lemma exp_pi_div_four_sq :
    Complex.exp (Real.pi * Complex.I / 4) ^ 2 = Complex.I := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

private lemma exp_pi_div_four_pow_four :
    Complex.exp (Real.pi * Complex.I / 4) ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, exp_pi_div_four_sq, Complex.I_sq]

private lemma exp_pi_mul_I_mul_nat (m : ℕ) :
    Complex.exp ((Real.pi * Complex.I) * (m : ℂ)) = (-1 : ℂ) ^ m := by
  rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma shenHe_term_zero (α : ℂ) :
    ((1 + α) ^ (2 * 0 + 1) + (1 - α) ^ (2 * 0 + 1)) / (2 * ((2 * 0 + 1)! : ℂ)) = 1 := by
  rw [show (2 * 0 + 1)! = 1 by rfl]; push_cast; ring

private lemma shenHe_term_one :
    let α : ℂ := Complex.exp (Real.pi * Complex.I / 4)
    ((1 + α) ^ (2 * 1 + 1) + (1 - α) ^ (2 * 1 + 1)) / (2 * ((2 * 1 + 1)! : ℂ)) =
      (1 + 3 * Complex.I) / 6 := by
  intro α
  rw [show 2 * 1 + 1 = 3 by rfl, show (1 + α) ^ 3 + (1 - α) ^ 3 = 2 + 6 * α ^ 2 by ring,
    exp_pi_div_four_sq]
  norm_num [Nat.factorial]; ring

private lemma shenHe_term_two :
    let α : ℂ := Complex.exp (Real.pi * Complex.I / 4)
    ((1 + α) ^ (2 * 2 + 1) + (1 - α) ^ (2 * 2 + 1)) / (2 * ((2 * 2 + 1)! : ℂ)) =
      (-2 + 5 * Complex.I) / 60 := by
  intro α
  rw [show 2 * 2 + 1 = 5 by rfl,
    show (1 + α) ^ 5 + (1 - α) ^ 5 = 2 + 20 * α ^ 2 + 10 * α ^ 4 by ring,
    exp_pi_div_four_sq, exp_pi_div_four_pow_four]
  norm_num [Nat.factorial]; ring

private lemma exp_comp_two {a b : ℕ} (hab : a + b = 2) :
    Complex.exp ((Real.pi * Complex.I / ((2 : ℕ) : ℂ)) *
        ∑ k : Fin 2, ((2 * k.1 + 1 : ℕ) : ℂ) * ((![a, b] : Fin 2 → ℕ) k : ℂ)) =
      (-1 : ℂ) ^ (1 + b) := by
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmul : (Real.pi * Complex.I / ((2 : ℕ) : ℂ)) *
      (((2 * 0 + 1 : ℕ) : ℂ) * (a : ℂ) + ((2 * 1 + 1 : ℕ) : ℂ) * (b : ℂ)) =
      (Real.pi * Complex.I) * ((1 + b : ℕ) : ℂ) := by
    have hc : (a : ℂ) + (b : ℂ) = 2 := by exact_mod_cast hab
    push_cast; linear_combination (Real.pi * Complex.I / 2) * hc
  rw [hmul, exp_pi_mul_I_mul_nat (1 + b)]

/-- At $(s, d) = (2, 1)$, moving the exponential factor inside the product yields the non-rational
complex value $(-13 + 15i) / 8$, which has nonzero imaginary part and differs from the true
Shen--He coefficient $c(2, 1) = -7 / 8$. -/
theorem prop23_literalParenthesized_two_one_not_rat :
    (prop23LiteralParenthesized 2 1).im ≠ 0 ∧
      (∀ q : ℚ, (q : ℂ) ≠ prop23LiteralParenthesized 2 1) ∧
      prop23LiteralParenthesized 2 1 ≠ shenHeCoeff 2 1 := by
  set α : ℂ := Complex.exp (Real.pi * Complex.I / 4)
  set P : ℂ := (-2 * ((2 * 2 * 1)! : ℂ)) / ((16 : ℂ) ^ (2 * 1) * (bernoulli (2 * 2 * 1) : ℂ))
  have hα : Complex.exp (Real.pi * Complex.I / (2 * ((2 : ℕ) : ℂ))) = α := by
    dsimp only [α]; congr 1; push_cast; ring
  have hne20_11 : (![2, 0] : Fin 2 → ℕ) ≠ ![1, 1] := fun h ↦ by have := congrFun h 0; simp at this
  have hne20_02 : (![2, 0] : Fin 2 → ℕ) ≠ ![0, 2] := fun h ↦ by have := congrFun h 0; simp at this
  have hne11_02 : (![1, 1] : Fin 2 → ℕ) ≠ ![0, 2] := fun h ↦ by have := congrFun h 0; simp at this
  have hnot1 : (![2, 0] : Fin 2 → ℕ) ∉ ({![1, 1], ![0, 2]} : Finset (Fin 2 → ℕ)) := by
    simp [hne20_11, hne20_02]
  have hnot2 : (![1, 1] : Fin 2 → ℕ) ∉ ({![0, 2]} : Finset (Fin 2 → ℕ)) := by simp [hne11_02]
  have hshen : shenHeCoeff 2 1 = P * (-7 / 45 : ℂ) := by
    rw [shenHeCoeff_def]; dsimp only
    rw [hα, show (2 : ℕ) * 1 = 2 by rfl, compFinset_two_two,
      Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      exp_comp_two (by decide : 2 + 0 = 2), exp_comp_two (by decide : 1 + 1 = 2),
      exp_comp_two (by decide : 0 + 2 = 2)]
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [shenHe_term_zero, shenHe_term_one, shenHe_term_two]
    change P * _ = _; congr 1; linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have hP : P = (45 / 8 : ℂ) := by
    apply mul_right_cancel₀ (by norm_num : (-7 / 45 : ℂ) ≠ 0)
    rw [hshen.symm.trans shenHeCoeff_two_one]; norm_num
  have hval : prop23LiteralParenthesized 2 1 = (-13 + 15 * Complex.I) / 8 := by
    rw [prop23LiteralParenthesized, hα, show (2 : ℕ) * 1 = 2 by rfl, compFinset_two_two,
      Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      exp_comp_two (by decide : 2 + 0 = 2), exp_comp_two (by decide : 1 + 1 = 2),
      exp_comp_two (by decide : 0 + 2 = 2)]
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [shenHe_term_zero, shenHe_term_one, shenHe_term_two]
    change P * _ = _; rw [hP]; linear_combination (45 / 32 : ℂ) * Complex.I_sq
  have him : (prop23LiteralParenthesized 2 1).im ≠ 0 := by
    rw [hval, show (-13 + 15 * Complex.I) / 8 =
        ((-13 / 8 : ℝ) : ℂ) + ((15 / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  refine ⟨him, fun q hq ↦ him ?_, fun hsh ↦ him ?_⟩
  · simpa using (congrArg Complex.im hq).symm
  · rw [congrArg Complex.im hsh, shenHeCoeff_two_one,
      show -(7 / 8 : ℂ) = ((-7 / 8 : ℝ) : ℂ) by push_cast; ring]
    simp

end ErrataWitnesses

end Papers.arxiv_2309_06925
