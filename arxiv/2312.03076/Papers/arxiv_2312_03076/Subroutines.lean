module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability and Communication Subroutines

This module provides reusable probabilistic and communication-theoretic tools used across the
formalization of Iyer and Rao, *XOR Lemmas for Communication via Marginal Information*
(arXiv:2312.03076):

* `exists_thresholdPMF`: finite exact threshold-sampling PMF replacing continuous `Unif([0, 1])`
  random variables on any finite set of thresholds in `[0, 1]`.
* Yao's minimax principle (`main.tex:194-200`): `yao_suc`, `yao_adv`, `yao_sucRounds`,
  `yao_advRounds` via `Cslib.Probability.PMF.exists_maxCost_le_and_forall_errorProb_le`.
* Majority amplification for worst-case advantage via `Cslib.Communication.PublicCoin.amplify`
  (`main.tex:213`).
* Random-subset XOR identity (`main.tex:224-228`): `tuple_indicator_eq_avg_xor`, expressing the
  success probability of computing $f^n$ as the average over $S \subseteq [n]$ of the advantage
  for computing $\bigoplus_{j \in S} f(x_j, y_j)$.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Exact finite threshold sampling (finite `Unif([0, 1])` substitute) -/

section ThresholdPMF

/-- Given any finite set `S` of real numbers in `[0, 1]`, there exists a finite `PMF` on `Fin N`
and a threshold function `val : Fin N → ℝ` such that `Pr[val k ≤ t] = t` holds *exactly* for every
`t ∈ S` (as well as `0` and `1`). -/
theorem exists_thresholdPMF (S : Finset ℝ) (hS : ∀ t ∈ S, 0 ≤ t ∧ t ≤ 1) :
    ∃ (N : ℕ) (μ : PMF (Fin N)) (val : Fin N → ℝ),
      (∀ k, 0 < val k ∧ val k ≤ 1) ∧
      ∀ t ∈ S, (μ.toOuterMeasure { k | val k ≤ t }).toReal = t := by
  classical
  let T : Finset ℝ := insert 0 (insert 1 S)
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self 0 _
  have h1T : (1 : ℝ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hT_bounds : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hS t ht
  let L : List ℝ := T.sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    ((T.pairwise_sort (· ≤ ·)).and (T.sort_nodup (· ≤ ·))).imp fun ⟨hle, hne⟩ =>
      lt_of_le_of_ne hle hne
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ T := fun x => Finset.mem_sort (· ≤ ·)
  have hL_len_ge : 2 ≤ L.length := by
    have hcard : 2 ≤ T.card := by
      have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
      have hsub : ({0, 1} : Finset ℝ) ⊆ T := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h0T
        · rw [Finset.mem_singleton.mp hx]; exact h1T
      calc
        2 = ({0, 1} : Finset ℝ).card := by simp
        _ ≤ T.card := Finset.card_le_card hsub
    simpa [L, Finset.length_sort] using hcard
  let N : ℕ := L.length - 1
  have hN_pos : 0 < N := by omega
  have hN_eq : N + 1 = L.length := by omega
  have hL_mono : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    fun hi hj hij => List.pairwise_iff_getElem.mp hL_sorted _ _ hi hj hij
  have hL0 : L[0]'(by omega) = 0 := by
    have hmem0 : L[0]'(by omega) ∈ T := (hL_mem _).mp (List.getElem_mem _)
    have hge0 : (0 : ℝ) ≤ L[0]'(by omega) := (hT_bounds _ hmem0).1
    obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp ((hL_mem 0).mpr h0T)
    by_cases hk0 : k = 0
    · subst hk0; exact hLk
    · have := hL_mono (by omega) hk (Nat.pos_of_ne_zero hk0)
      linarith
  have hLN : L[N]'(by omega) = 1 := by
    have hmemN : L[N]'(by omega) ∈ T := (hL_mem _).mp (List.getElem_mem _)
    have hle1 : L[N]'(by omega) ≤ 1 := (hT_bounds _ hmemN).2
    obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp ((hL_mem 1).mpr h1T)
    by_cases hkN : k = N
    · subst hkN; exact hLk
    · have hlt : k < N := by omega
      have := hL_mono hk (by omega) hlt
      linarith
  let g : ℕ → ℝ := fun k => if h : k < L.length then L[k]'h else 0
  have hg_eq : ∀ k (hk : k < L.length), g k = L[k]'hk := fun k hk => dite_eq_left hk
  have htele_g : ∀ m, ∑ k ∈ Finset.range m, (g (k + 1) - g k) = g m - g 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  let w : Fin N → ℝ≥0∞ := fun k => ENNReal.ofReal (L[k.val + 1]'(by omega) - L[k.val]'(by omega))
  have hw_sum : ∑ k : Fin N, w k = 1 := by
    have hpos_diff : ∀ k : Fin N, 0 ≤ L[k.val + 1]'(by omega) - L[k.val]'(by omega) := fun k =>
      sub_nonneg.mpr (le_of_lt (hL_mono (by omega) (by omega) (Nat.lt_succ_self _)))
    have htele : (∑ k : Fin N, (L[k.val + 1]'(by omega) - L[k.val]'(by omega))) =
        L[N]'(by omega) - L[0]'(by omega) := by
      have h1 : (∑ k : Fin N, (L[k.val + 1]'(by omega) - L[k.val]'(by omega))) =
          ∑ k : Fin N, (g (k.val + 1) - g k.val) :=
        Finset.sum_congr rfl fun k _ => by rw [hg_eq _ (by omega), hg_eq _ (by omega)]
      rw [h1, Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k), htele_g,
        hg_eq N (by omega), hg_eq 0 (by omega)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hpos_diff k), htele, hLN, hL0, sub_zero,
      ENNReal.ofReal_one]
  let μ : PMF (Fin N) := PMF.ofFintype w hw_sum
  let val : Fin N → ℝ := fun k => L[k.val + 1]'(by omega)
  refine ⟨N, μ, val, ?_, ?_⟩
  · intro k
    have hlt0 : L[0]'(by omega) < L[k.val + 1]'(by omega) :=
      hL_mono (by omega) (by omega) (Nat.succ_pos _)
    have hle1 : L[k.val + 1]'(by omega) ≤ L[N]'(by omega) := by
      by_cases hk : k.val + 1 = N
      · simp [hk]
      · exact le_of_lt (hL_mono (by omega) (by omega) (by omega))
    exact ⟨by linarith [hL0], by linarith [hLN]⟩
  · intro t ht
    have htT : t ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp ((hL_mem t).mpr htT)
    rw [PMF.toOuterMeasure_apply_toReal]
    have hterm : ∀ k : Fin N, (if val k ≤ t then (μ k).toReal else 0) =
        if k.val < j then L[k.val + 1]'(by omega) - L[k.val]'(by omega) else 0 := by
      intro k
      have hiff : val k ≤ t ↔ k.val < j := by
        rw [← hLj]
        constructor
        · intro hle
          by_contra hge
          push Not at hge
          have : L[j]'hj < L[k.val + 1]'(by omega) := hL_mono hj (by omega) (by omega)
          linarith
        · intro hlt
          by_cases heq : k.val + 1 = j
          · simp [val, heq]
          · exact le_of_lt (hL_mono (by omega) hj (by omega))
      rw [if_congr hiff rfl rfl]
      split_ifs
      · simp only [μ, PMF.ofFintype_apply, w]
        exact ENNReal.toReal_ofReal (sub_nonneg.mpr
          (le_of_lt (hL_mono (by omega) (by omega) (Nat.lt_succ_self _))))
      · rfl
    have hsum_eq : (∑ k : Fin N, (if val k ≤ t then (μ k).toReal else 0)) =
        ∑ k : Fin N, (if k.val < j then g (k.val + 1) - g k.val else 0) :=
      Finset.sum_congr rfl fun k _ => by
        rw [hterm k]
        split_ifs
        · rw [hg_eq _ (by omega), hg_eq _ (by omega)]
        · rfl
    simp only [Set.mem_ofPred_eq]
    rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun k => if k < j then g (k + 1) - g k else 0)]
    have hjN : j ≤ N := by omega
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (· < j) = Finset.range j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, htele_g, hg_eq j hj, hg_eq 0 (by omega), hLj, hL0, sub_zero]

end ThresholdPMF

/-! ### Yao's minimax principle (`main.tex:194-200`) -/

section YaoMinimax

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] in
/-- Averaging direction: for any input distribution `μ`, worst-case success is at most
average-case success under `μ`. -/
theorem suc_le_sucDist (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Z) :
    suc C f ≤ sucDist μ C f := by
  by_cases hne : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧
      ∀ x y, v ≤ protoSuccessAt π f x y }.Nonempty
  · refine csSup_le hne ?_
    rintro v ⟨π, hπ, hv⟩
    have havg : v ≤ protoSuccessDist π μ f := by
      simp_rw [protoSuccessDist_eq_sum]
      have h1 : v = ∑ xy : X × Y, (μ xy).toReal * v := by
        rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun xy _ =>
        mul_le_mul_of_nonneg_left (hv xy.1 xy.2) ENNReal.toReal_nonneg
    refine havg.trans (le_csSup ⟨1, ?_⟩ ⟨π, hπ, rfl⟩)
    rintro w ⟨π', _, rfl⟩
    exact protoSuccessDist_le_one π' μ f
  · simp_rw [suc_eq_sSup]
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases hne2 : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧
        v = protoSuccessDist π μ f }.Nonempty
    · obtain ⟨v, π, hπ, rfl⟩ := hne2
      have h0 : 0 ≤ protoSuccessDist π μ f :=
        Finset.sum_nonneg fun xy _ =>
          mul_nonneg ENNReal.toReal_nonneg (protoSuccessAt_nonneg π f xy.1 xy.2)
      exact h0.trans (le_csSup ⟨1, by rintro w ⟨π', _, rfl⟩; exact protoSuccessDist_le_one π' μ f⟩
        ⟨π, hπ, rfl⟩)
    · simp_rw [sucDist_eq_sSup]
      rw [Set.not_nonempty_iff_eq_empty.mp hne2, Real.sSup_empty]

omit [Nonempty X] [Nonempty Y] in
/-- Averaging direction for bounded-round protocols. -/
theorem sucRounds_le_sucDistRounds (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Z) :
    sucRounds r C f ≤ sucDistRounds r μ C f := by
  by_cases hne : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCostRounds π C r ∧
      ∀ x y, v ≤ protoSuccessAt π f x y }.Nonempty
  · refine csSup_le hne ?_
    rintro v ⟨π, hπ, hv⟩
    have havg : v ≤ protoSuccessDist π μ f := by
      simp_rw [protoSuccessDist_eq_sum]
      have h1 : v = ∑ xy : X × Y, (μ xy).toReal * v := by
        rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun xy _ =>
        mul_le_mul_of_nonneg_left (hv xy.1 xy.2) ENNReal.toReal_nonneg
    refine havg.trans (le_csSup ⟨1, ?_⟩ ⟨π, hπ, rfl⟩)
    rintro w ⟨π', _, rfl⟩
    exact protoSuccessDist_le_one π' μ f
  · simp_rw [sucRounds_eq_sSup]
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases hne2 : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCostRounds π C r ∧
        v = protoSuccessDist π μ f }.Nonempty
    · obtain ⟨v, π, hπ, rfl⟩ := hne2
      have h0 : 0 ≤ protoSuccessDist π μ f :=
        Finset.sum_nonneg fun xy _ =>
          mul_nonneg ENNReal.toReal_nonneg (protoSuccessAt_nonneg π f xy.1 xy.2)
      exact h0.trans (le_csSup ⟨1, by rintro w ⟨π', _, rfl⟩; exact protoSuccessDist_le_one π' μ f⟩
        ⟨π, hπ, rfl⟩)
    · simp_rw [sucDistRounds_eq_sSup]
      rw [Set.not_nonempty_iff_eq_empty.mp hne2, Real.sSup_empty]

omit [Nonempty X] [Nonempty Y] in
/-- Averaging direction for advantage: `adv(C, f) ≤ adv_μ(C, f)`. -/
theorem adv_le_advDist (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) :
    adv C f ≤ advDist μ C f := by
  by_cases hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
      ∀ x y, v ≤ protoAdvAt π f x y }.Nonempty
  · refine csSup_le hne ?_
    rintro v ⟨π, hπ, hv⟩
    have havg : v ≤ protoAdvDist π μ f := by
      simp_rw [protoAdvDist_eq_sum]
      have h1 : v = ∑ xy : X × Y, (μ xy).toReal * v := by
        rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun xy _ =>
        mul_le_mul_of_nonneg_left (hv xy.1 xy.2) ENNReal.toReal_nonneg
    exact havg.trans (protoAdvDist_le_advDist hπ)
  · simp_rw [adv_eq_sSup]
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases hC : 0 ≤ C
    · have h0 : PublicCoinHasCost (PMF.pure (Protocol.output false : Protocol X Y Bool)) C := by
        intro p hp
        rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
      -- Wait: advDist could be ≥ 0; take random coin protocol (output true / false w.p. 1/2)
      let coin : PublicCoin X Y Bool :=
        (PMF.uniformOfFintype Bool).map Protocol.output
      have hcoin_cost : PublicCoinHasCost coin C := by
        intro p hp
        obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
        simpa using hC
      have hcoin_adv : protoAdvDist coin μ f = 0 := by
        simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
        have hpt : ∀ x y, coin.errorProb (fun a b z => f a b = z) x y = 1 / 2 := by
          intro x y
          rw [PublicCoin.errorProb, PMF.errorProb_map, PMF.errorProb,
            PMF.toOuterMeasure_apply_toReal]
          cases f x y <;> simp [PMF.uniformOfFintype_apply]
        simp_rw [hpt]
        norm_num
      exact hcoin_adv.symm.le.trans (protoAdvDist_le_advDist hcoin_cost)
    · have hne2 : ¬{ v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
          v = protoAdvDist π μ f }.Nonempty := by
        rintro ⟨_, π, hπ, rfl⟩
        obtain ⟨p, hp⟩ := π.support_nonempty
        have := hπ p hp
        have : (0 : ℝ) ≤ (p.depth : ℝ) := Nat.cast_nonneg _
        linarith
      simp_rw [advDist_eq_sSup]
      rw [Set.not_nonempty_iff_eq_empty.mp hne2, Real.sSup_empty]

omit [Nonempty X] [Nonempty Y] in
/-- Averaging direction for bounded-round advantage: `adv^r(C, f) ≤ adv^r_μ(C, f)`. -/
theorem advRounds_le_advDistRounds (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) :
    advRounds r C f ≤ advDistRounds r μ C f := by
  by_cases hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
      ∀ x y, v ≤ protoAdvAt π f x y }.Nonempty
  · refine csSup_le hne ?_
    rintro v ⟨π, hπ, hv⟩
    have havg : v ≤ protoAdvDist π μ f := by
      simp_rw [protoAdvDist_eq_sum]
      have h1 : v = ∑ xy : X × Y, (μ xy).toReal * v := by
        rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun xy _ =>
        mul_le_mul_of_nonneg_left (hv xy.1 xy.2) ENNReal.toReal_nonneg
    exact havg.trans (protoAdvDist_le_advDistRounds hπ)
  · simp_rw [advRounds_eq_sSup]
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases hC : 0 ≤ C
    · let coin : PublicCoin X Y Bool :=
        (PMF.uniformOfFintype Bool).map Protocol.output
      have hcoin_cost : PublicCoinHasCostRounds coin C r := by
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
          simpa using hC
        · intro p hp
          obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
          simp
      have hcoin_adv : protoAdvDist coin μ f = 0 := by
        simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub]
        have hpt : ∀ x y, coin.errorProb (fun a b z => f a b = z) x y = 1 / 2 := by
          intro x y
          rw [PublicCoin.errorProb, PMF.errorProb_map, PMF.errorProb,
            PMF.toOuterMeasure_apply_toReal]
          cases f x y <;> simp [PMF.uniformOfFintype_apply]
        simp_rw [hpt]
        norm_num
      exact hcoin_adv.symm.le.trans (protoAdvDist_le_advDistRounds hcoin_cost)
    · have hne2 : ¬{ v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
          v = protoAdvDist π μ f }.Nonempty := by
        rintro ⟨_, π, hπ, rfl⟩
        obtain ⟨p, hp⟩ := π.support_nonempty
        have := hπ.1 p hp
        have : (0 : ℝ) ≤ (p.depth : ℝ) := Nat.cast_nonneg _
        linarith
      simp_rw [advDistRounds_eq_sSup]
      rw [Set.not_nonempty_iff_eq_empty.mp hne2, Real.sSup_empty]

/-- **Yao's minimax theorem** for worst-case advantage (`main.tex:195`):
if `adv(C, f) < b` (with `0 ≤ C`), then there exists an input distribution `μ` with
`adv_μ(C, f) < b` (in fact `≤ b'`, for any `b' > adv(C, f)`). -/
theorem exists_dist_advDist_le_of_adv_lt {C : ℝ} (hC : 0 ≤ C) (f : X → Y → Bool)
    {b : ℝ} (hb : adv C f < b) :
    ∃ μ : PMF (X × Y), advDist μ C f < b := by
  classical
  -- Contrapositive via `PMF.exists_maxCost_le_and_forall_errorProb_le`
  by_contra hall
  push Not at hall
  set b' := (adv C f + b) / 2
  have hlt_b' : adv C f < b' := by dsimp [b']; linarith
  have hb'_lt : b' < b := by dsimp [b']; linarith
  -- For every μ, advDist μ C f ≥ b > b', so there exists deterministic p with depth ≤ ⌊C⌋₊
  -- and distributional error ≤ (1 - b') / 2
  let d : ℕ := Nat.floor C
  have hd_le : (d : ℝ) ≤ C := Nat.floor_le hC
  have hdet : ∀ μ : PMF (X × Y), ∃ p : Protocol X Y Bool, p.depth ≤ d ∧
      PMF.errorProb (fun (xy : X × Y) (p : Protocol X Y Bool) => f xy.1 xy.2 = p.run xy.1 xy.2)
        μ p ≤ (1 - b') / 2 := by
    intro μ
    have hμ : b' < advDist μ C f := lt_of_lt_of_le hb'_lt (hall μ)
    -- Since advDist μ C f > b', there exists π with cost ≤ C and protoAdvDist π μ f > b'
    have hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
        v = protoAdvDist π μ f }.Nonempty := by
      refine ⟨protoAdvDist (PMF.pure (Protocol.output false)) μ f,
        PMF.pure (Protocol.output false), ?_, rfl⟩
      intro p hp; rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
    obtain ⟨v, ⟨π, hπ, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hμ
    -- Average error of π on μ is (1 - protoAdvDist π μ f) / 2 ≤ (1 - b') / 2
    -- Apply averaging to pick p ∈ π.support
    have havg_err : ∑ xy : X × Y, (μ xy).toReal *
        π.errorProb (fun a b z => f a b = z) xy.1 xy.2 ≤ (1 - b') / 2 := by
      simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub] at hv
      have : (∑ xy : X × Y, (μ xy).toReal *
          (1 - 2 * π.errorProb (fun a b z => f a b = z) xy.1 xy.2)) =
          1 - 2 * ∑ xy : X × Y, (μ xy).toReal *
            π.errorProb (fun a b z => f a b = z) xy.1 xy.2 := by
        simp_rw [mul_sub, mul_one, mul_left_comm]
        rw [Finset.sum_sub_distrib, PMF.sum_toReal, ← Finset.mul_sum]
      linarith
    -- Pick p ∈ π.support with distributional error ≤ average error
    -- Use `PMF.exists_errorProb_le` via Fubini
    have hsum_swap :
        (∑' p : Protocol X Y Bool, π p *
          μ.toOuterMeasure { xy | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) }) =
        ∑' xy : X × Y, μ xy *
          π.toOuterMeasure { p | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) } := by
      simp only [PMF.toOuterMeasure_eq_tsum_mul_indicator]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun xy => tsum_congr fun p => ?_
      by_cases h : f xy.1 xy.2 = p.run xy.1 xy.2 <;> simp [h, mul_comm]
    have hbound_enn : (∑' p : Protocol X Y Bool, π p *
        μ.toOuterMeasure { xy | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) }) ≤
        ENNReal.ofReal ((1 - b') / 2) := by
      rw [hsum_swap, tsum_fintype]
      have htoReal : (∑ xy : X × Y, μ xy *
          π.toOuterMeasure { p | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) }).toReal ≤ (1 - b') / 2 := by
        rw [ENNReal.toReal_sum (fun xy _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.toOuterMeasure_ne_top _ _))]
        simpa only [ENNReal.toReal_mul, PublicCoin.errorProb, PMF.errorProb] using havg_err
      have hntop : (∑ xy : X × Y, μ xy *
          π.toOuterMeasure { p | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) }) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun xy _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
      rw [← ENNReal.ofReal_toReal hntop]
      exact ENNReal.ofReal_le_ofReal htoReal
    obtain ⟨p, hp, hple⟩ :=
      PMF.exists_mem_support_le_tsum_mul π
        (fun p => μ.toOuterMeasure { xy | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) })
    refine ⟨p, ?_, ?_⟩
    · exact Nat.le_floor (hπ p hp)
    · have hle' := hple.trans hbound_enn
      have hnn : 0 ≤ (1 - b') / 2 := by
        have : b' ≤ 1 := by
          have := protoAdvDist_le_one π μ f
          linarith
        linarith
      rw [PMF.errorProb]
      exact (ENNReal.toReal_le_of_le_ofReal hnn hle')
  -- Apply Yao's minimax principle
  have hne_strat : Nonempty { p : Protocol X Y Bool // p.depth ≤ d } :=
    ⟨⟨Protocol.output false, Nat.zero_le _⟩⟩
  obtain ⟨π, hπ_err, hπ_cost⟩ := PMF.exists_maxCost_le_and_forall_errorProb_le
    (cost := Protocol.depth)
    (Acc := fun (p : Protocol X Y Bool) (xy : X × Y) => f xy.1 xy.2 = p.run xy.1 xy.2)
    (D := Set.univ) (c := d) (ε := (1 - b') / 2)
    (fun μ _ => hdet μ)
  have hπ_hasCost : PublicCoinHasCost π C := by
    intro p hp
    have h1 : (p.depth : ℕ∞) ≤ (d : ℕ∞) := (PMF.maxCost_le_iff.mp hπ_cost) p hp
    have h2 : p.depth ≤ d := by exact_mod_cast h1
    exact (Nat.cast_le.mpr h2).trans hd_le
  have hπ_adv : ∀ x y, b' ≤ protoAdvAt π f x y := by
    intro x y
    have herr := hπ_err (x, y) (Set.mem_univ _)
    simp_rw [protoAdvAt_eq_sub]; unfold PublicCoin.errorProb
    linarith
  have hle_adv : b' ≤ adv C f := by
    refine le_csSup ⟨1, ?_⟩ ⟨π, hπ_hasCost, hπ_adv⟩
    rintro v ⟨π', _, hv⟩
    exact (hv (Classical.arbitrary X) (Classical.arbitrary Y)).trans (protoAdvAt_le_one _ _ _ _)
  linarith

/-- **Yao's minimax theorem** for bounded-round advantage (`main.tex:197`):
if `adv^r(C, f) < b` (with `0 ≤ C`), then there exists `μ` with `adv^r_μ(C, f) < b`. -/
theorem exists_dist_advDistRounds_le_of_advRounds_lt {r : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (f : X → Y → Bool) {b : ℝ} (hb : advRounds r C f < b) :
    ∃ μ : PMF (X × Y), advDistRounds r μ C f < b := by
  classical
  by_contra hall
  push Not at hall
  set b' := (advRounds r C f + b) / 2
  have hlt_b' : advRounds r C f < b' := by dsimp [b']; linarith
  have hb'_lt : b' < b := by dsimp [b']; linarith
  let d : ℕ := Nat.floor C
  have hd_le : (d : ℝ) ≤ C := Nat.floor_le hC
  let costR : Protocol X Y Bool → ℕ := fun p => if protocolRounds p ≤ r then p.depth else d + 1
  have hdet : ∀ μ : PMF (X × Y), ∃ p : Protocol X Y Bool, costR p ≤ d ∧
      PMF.errorProb (fun (xy : X × Y) (p : Protocol X Y Bool) => f xy.1 xy.2 = p.run xy.1 xy.2)
        μ p ≤ (1 - b') / 2 := by
    intro μ
    have hμ : b' < advDistRounds r μ C f := lt_of_lt_of_le hb'_lt (hall μ)
    have hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C r ∧
        v = protoAdvDist π μ f }.Nonempty := by
      refine ⟨protoAdvDist (PMF.pure (Protocol.output false)) μ f,
        PMF.pure (Protocol.output false), ⟨?_, ?_⟩, rfl⟩
      · intro p hp; rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
      · intro p hp; rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
    obtain ⟨v, ⟨π, hπ, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hμ
    have havg_err : ∑ xy : X × Y, (μ xy).toReal *
        π.errorProb (fun a b z => f a b = z) xy.1 xy.2 ≤ (1 - b') / 2 := by
      simp_rw [protoAdvDist_eq_sum, protoAdvAt_eq_sub] at hv
      have : (∑ xy : X × Y, (μ xy).toReal *
          (1 - 2 * π.errorProb (fun a b z => f a b = z) xy.1 xy.2)) =
          1 - 2 * ∑ xy : X × Y, (μ xy).toReal *
            π.errorProb (fun a b z => f a b = z) xy.1 xy.2 := by
        simp_rw [mul_sub, mul_one, mul_left_comm]
        rw [Finset.sum_sub_distrib, PMF.sum_toReal, ← Finset.mul_sum]
      linarith
    have hsum_swap :
        (∑' p : Protocol X Y Bool, π p *
          μ.toOuterMeasure { xy | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) }) =
        ∑' xy : X × Y, μ xy *
          π.toOuterMeasure { p | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) } := by
      simp only [PMF.toOuterMeasure_eq_tsum_mul_indicator]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun xy => tsum_congr fun p => ?_
      by_cases h : f xy.1 xy.2 = p.run xy.1 xy.2 <;> simp [h, mul_comm]
    have hbound_enn : (∑' p : Protocol X Y Bool, π p *
        μ.toOuterMeasure { xy | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) }) ≤
        ENNReal.ofReal ((1 - b') / 2) := by
      rw [hsum_swap, tsum_fintype]
      have htoReal : (∑ xy : X × Y, μ xy *
          π.toOuterMeasure { p | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) }).toReal ≤ (1 - b') / 2 := by
        rw [ENNReal.toReal_sum (fun xy _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.toOuterMeasure_ne_top _ _))]
        simpa only [ENNReal.toReal_mul, PublicCoin.errorProb, PMF.errorProb] using havg_err
      have hntop : (∑ xy : X × Y, μ xy *
          π.toOuterMeasure { p | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) }) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun xy _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
      rw [← ENNReal.ofReal_toReal hntop]
      exact ENNReal.ofReal_le_ofReal htoReal
    obtain ⟨p, hp, hple⟩ :=
      PMF.exists_mem_support_le_tsum_mul π
        (fun p => μ.toOuterMeasure { xy | ¬(f xy.1 xy.2 = p.run xy.1 xy.2) })
    refine ⟨p, ?_, ?_⟩
    · simp only [costR, hπ.2 p hp, ↓reduceIte]
      exact Nat.le_floor (hπ.1 p hp)
    · have hle' := hple.trans hbound_enn
      have hnn : 0 ≤ (1 - b') / 2 := by
        have : b' ≤ 1 := by
          have := protoAdvDist_le_one π μ f
          linarith
        linarith
      rw [PMF.errorProb]
      exact ENNReal.toReal_le_of_le_ofReal hnn hle'
  have hne_strat : Nonempty { p : Protocol X Y Bool // costR p ≤ d } :=
    ⟨⟨Protocol.output false, by simp [costR]⟩⟩
  obtain ⟨π, hπ_err, hπ_cost⟩ := PMF.exists_maxCost_le_and_forall_errorProb_le
    (cost := costR)
    (Acc := fun (p : Protocol X Y Bool) (xy : X × Y) => f xy.1 xy.2 = p.run xy.1 xy.2)
    (D := Set.univ) (c := d) (ε := (1 - b') / 2)
    (fun μ _ => hdet μ)
  have hπ_hasCost : PublicCoinHasCostRounds π C r := by
    refine ⟨?_, ?_⟩
    · intro p hp
      have h1 : (costR p : ℕ∞) ≤ (d : ℕ∞) := (PMF.maxCost_le_iff.mp hπ_cost) p hp
      have h2 : costR p ≤ d := by exact_mod_cast h1
      by_cases hr : protocolRounds p ≤ r
      · simp only [costR, hr, ↓reduceIte] at h2
        exact (Nat.cast_le.mpr h2).trans hd_le
      · simp only [costR, hr, ↓reduceIte] at h2
        omega
    · intro p hp
      have h1 : (costR p : ℕ∞) ≤ (d : ℕ∞) := (PMF.maxCost_le_iff.mp hπ_cost) p hp
      have h2 : costR p ≤ d := by exact_mod_cast h1
      by_contra hr
      simp only [costR, hr, ↓reduceIte] at h2
      omega
  have hπ_adv : ∀ x y, b' ≤ protoAdvAt π f x y := by
    intro x y
    have herr := hπ_err (x, y) (Set.mem_univ _)
    simp_rw [protoAdvAt_eq_sub]; unfold PublicCoin.errorProb
    linarith
  have hle_adv : b' ≤ advRounds r C f := by
    refine le_csSup ⟨1, ?_⟩ ⟨π, hπ_hasCost, hπ_adv⟩
    rintro v ⟨π', _, hv⟩
    exact (hv (Classical.arbitrary X) (Classical.arbitrary Y)).trans (protoAdvAt_le_one _ _ _ _)
  linarith

end YaoMinimax

/-! ### Majority amplification and random-subset XOR identity (`main.tex:213, 226`) -/

section AmplificationAndSubsetXOR

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

omit [Fintype X] [Fintype Y] in
/-- Majority amplification for worst-case advantage (`main.tex:213`):
if `adv C₀ f > κ` (with `0 < κ ≤ 1`, `0 ≤ C₀`), then repeating `r` times gives
`adv (2 * r * C₀) f ≥ 1 - 2 * (1 - κ ^ 2) ^ r`. -/
theorem adv_amplify_ge {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ0 : 0 < κ) (_hκ1 : κ ≤ 1)
    (f : X → Y → Bool) (hadv : κ < adv C₀ f) (r : ℕ) :
    1 - 2 * (1 - κ ^ 2) ^ r ≤ adv (2 * (r : ℝ) * C₀) f := by
  classical
  have hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C₀ ∧
      ∀ x y, v ≤ protoAdvAt π f x y }.Nonempty := by
    refine ⟨-1, PMF.pure (Protocol.output false), ?_, fun x y => neg_one_le_protoAdvAt _ _ _ _⟩
    intro p hp; rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC₀
  obtain ⟨v, ⟨π, hπ, hv⟩, hκv⟩ := exists_lt_of_lt_csSup hne hadv
  let ε : ℝ := (1 - κ) / 2
  have hε_le : ε ≤ 1 / 2 := by dsimp [ε]; linarith
  have hsolves : π.Solves ε (fun x y b => f x y = b) Set.univ Set.univ := by
    intro x _ y _
    have h1 : κ ≤ protoAdvAt π f x y := le_of_lt (lt_of_lt_of_le hκv (hv x y))
    simp_rw [protoAdvAt_eq_sub] at h1
    dsimp [ε]; linarith
  have hamp := hsolves.amplify hε_le r
  have h4ε : 4 * ε * (1 - ε) = 1 - κ ^ 2 := by
    simp only [ε]; ring
  rw [h4ε] at hamp
  have hcost_amp : PublicCoinHasCost (π.amplify r) (2 * (r : ℝ) * C₀) := by
    intro p hp
    have hdepth_π : π.depth ≤ (Nat.floor C₀ : ℕ∞) :=
      PublicCoin.depth_le_iff.mpr fun q hq => by
        exact_mod_cast Nat.le_floor (hπ q hq)
    have hdepth_amp := PublicCoin.depth_amplify_le hdepth_π r
    have hp_le : (p.depth : ℕ∞) ≤ ((2 * r * Nat.floor C₀ : ℕ) : ℕ∞) := by
      have := PublicCoin.depth_le_depth hp
      exact this.trans (by simpa using hdepth_amp)
    have hp_nat : p.depth ≤ 2 * r * Nat.floor C₀ := by exact_mod_cast hp_le
    calc
      (p.depth : ℝ) ≤ (2 * r * Nat.floor C₀ : ℕ) := by exact_mod_cast hp_nat
      _ = 2 * (r : ℝ) * (Nat.floor C₀ : ℝ) := by push_cast; ring
      _ ≤ 2 * (r : ℝ) * C₀ := by
        have hfl : (Nat.floor C₀ : ℝ) ≤ C₀ := Nat.floor_le hC₀
        have hnn : 0 ≤ 2 * (r : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hfl hnn
  have hamp_adv : ∀ x y, 1 - 2 * (1 - κ ^ 2) ^ r ≤ protoAdvAt (π.amplify r) f x y := by
    intro x y
    have herr := hamp x (Set.mem_univ _) y (Set.mem_univ _)
    simp_rw [protoAdvAt_eq_sub]
    linarith
  refine le_csSup ⟨1, ?_⟩ ⟨π.amplify r, hcost_amp, hamp_adv⟩
  rintro w ⟨π', _, hw⟩
  exact (hw (Classical.arbitrary X) (Classical.arbitrary Y)).trans (protoAdvAt_le_one _ _ _ _)

/-- Random-subset parity identity (`main.tex:226`):
for any two Boolean vectors `z, w : Fin n → Bool`,
$$\frac{1}{2^n} \sum_{S \subseteq \mathrm{Fin}\, n} \prod_{j \in S} (-1)^{z_j \oplus w_j}
  = \mathbf{1}_{z = w}.$$ -/
theorem tuple_indicator_eq_avg_xor {n : ℕ} (z w : Fin n → Bool) :
    (∑ S : Finset (Fin n), ∏ j ∈ S, boolSign (xor (z j) (w j))) / (2 : ℝ) ^ n =
      if z = w then 1 else 0 := by
  classical
  have hprod : ∑ S : Finset (Fin n), ∏ j ∈ S, boolSign (xor (z j) (w j)) =
      ∏ j : Fin n, (1 + boolSign (xor (z j) (w j))) := by
    have h := Finset.prod_add (fun j : Fin n => boolSign (xor (z j) (w j)))
      (fun _ : Fin n => (1 : ℝ)) Finset.univ
    simp_rw [add_comm (1 : ℝ)]
    rw [h]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.prod_const_one]
  rw [hprod]
  by_cases hzw : z = w
  · subst hzw
    simp only [↓reduceIte, Bool.xor_self, boolSign_false]
    have : (∏ _ : Fin n, (1 + (1 : ℝ))) = (2 : ℝ) ^ n := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [this, div_self (by positivity)]
  · simp only [hzw, ↓reduceIte]
    have hex : ∃ j : Fin n, z j ≠ w j := by
      by_contra hall; push Not at hall; exact hzw (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hfactor : 1 + boolSign (xor (z j₀) (w j₀)) = 0 := by
      cases h1 : z j₀ <;> cases h2 : w j₀ <;> simp_all [boolSign_eq_ite]
    have hzero : ∏ j : Fin n, (1 + boolSign (xor (z j) (w j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hfactor
    rw [hzero, zero_div]

end AmplificationAndSubsetXOR

end Papers.arxiv_2312_03076
