module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.SmallCycles
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incremental Cycle Families `ℱ'_k` and `ℱ''_k` (Theorem 3, Appendix F)

This module formalizes Theorem 3 (`theo:one-every-four`) and its proof in Appendix F
(`app:theo:one-every-four`) of Fraigniaud, Luce, and Todinca (`arXiv:2304.02360`):
* `familyFourMult k = {4 * l | 1 ≤ l ≤ k}` (`ℱ'_k`) is decided in `O(n^{1 - 1 / (2 * k)})`
  CONGEST rounds (in particular `\tilde{O}(n^{1 - 1 / (2 * k)})`);
* `familyFourMultPlusTwo k = {4 * l + 2 | 1 ≤ l ≤ k}` (`ℱ''_k`) is decided in
  `O(n^{1 - 1 / (2 * k + 1)})` CONGEST rounds (in particular `\tilde{O}(n^{1 - 1 / (2 * k + 1)})`).

## Main definitions

* `Papers.arxiv_2304_02360.familyFourMult`, `Papers.arxiv_2304_02360.familyFourMultPlusTwo`:
  the cycle-length families `ℱ'_k` and `ℱ''_k`.
* `Papers.arxiv_2304_02360.fFourMult`, `Papers.arxiv_2304_02360.TFourMult`,
  `Papers.arxiv_2304_02360.fFourMultPlusTwo`, `Papers.arxiv_2304_02360.TFourMultPlusTwo`:
  the alternating odd/even threshold schedules from Appendix F.
* `Papers.arxiv_2304_02360.algoFourMult`, `Papers.arxiv_2304_02360.algoFourMultRounds`,
  `Papers.arxiv_2304_02360.algoFourMultPlusTwo`,
  `Papers.arxiv_2304_02360.algoFourMultPlusTwoRounds`: incremental threshold-based CONGEST
  algorithms and concrete round counts backed by `layeredBFSProtocol`.

## Main results

* `Papers.arxiv_2304_02360.badUnionFourMult_card_le`,
  `Papers.arxiv_2304_02360.badUnionFourMultPlusTwo_card_le`: constant bad-neighbor bounds
  under inductive exclusion of smaller cycles in the family.
* `Papers.arxiv_2304_02360.theo_one_every_four`: **Theorem 3** (`theo:one-every-four`).
-/

namespace Papers.arxiv_2304_02360

public section

/-! ### Generic constant-bad-set heavy-cycle search step -/

section ConstBadStep

variable {V : Type*} [Fintype V]

/-- Degree threshold `((Bmax + 3) * (2 * m + 1)) * n^(1/m)` for a heavy `2m`-cycle phase whose
two-sided bad-neighbor set has size at most `Bmax`. -/
noncomputable def threshConstBad (m Bmax n : ℕ) : ℝ :=
  (((Bmax + 3) * (2 * m + 1) : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (m : ℝ))

/-- One heavy `2m`-cycle detection phase with threshold `threshConstBad m Bmax n` and schedule
`T`. -/
noncomputable def heavyConstBadPhase [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) [NeZero (2 * m)] (Bmax : ℕ) (T : ℕ → ℕ) : PMF (V → Bool) := by
  classical
  exact repeatLocalAlg (heavyC2kReps m (Fintype.card V))
    (heavySearchTrial G m (threshConstBad m Bmax (Fintype.card V)) T
      fun s ↦ singleSourceTrial G m s)

/-- Combined light + heavy step for `C_{2m}` with constant bad-set bound `Bmax`. -/
noncomputable def constBadStepAlg [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) [NeZero (2 * m)] (Bmax : ℕ) (T : ℕ → ℕ) : PMF (V → Bool) :=
  seqLocalAlg (lightCyclePhase G m (threshConstBad m Bmax (Fintype.card V)))
    (heavyConstBadPhase G m Bmax T)

/-- Concrete CONGEST round count of `constBadStepAlg m Bmax T`. -/
noncomputable def constBadStepRounds (m Bmax : ℕ) (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  lightCyclePhaseRounds m n (threshConstBad m Bmax n) +
  heavyC2kReps m n * (2 * m + 2 * roundStart T m)

private lemma constBadStepAlg_allAccept [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) {Bmax : ℕ} {T : ℕ → ℕ}
    (hfree : CycleFree G (2 * m)) :
    ((constBadStepAlg G m Bmax T).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1 := by
  refine seqLocalAlg_allAccept_eq_one (lightCyclePhase_allAccept hm hfree) ?_
  classical
  refine repeatLocalAlg_allAccept_eq_one ?_
  exact heavySearchTrial_allAccept hm hfree fun s ↦ singleSourceTrial_allAccept hm s hfree

private lemma constBadStepAlg_detects [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m) {Bmax : ℕ} {f T : ℕ → ℕ}
    (hT0 : 1 ≤ T 0) (hTstep : ∀ i, 1 ≤ i → i < m → f i * T (i - 1) ≤ T i)
    (hbad_le : ∀ (col : V → Option (Fin (2 * m)))
      (u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * m)) G),
      (∀ j : Fin (2 * m), col (u j) = some j) →
      (badUnionSmallBoth G m col u f).card ≤ Bmax)
    (hcyc : HasCycle G (2 * m)) :
    (2 : ℝ) / 3 ≤
      ((constBadStepAlg G m Bmax T).toOuterMeasure {out | ∃ v, out v = false}).toReal := by
  classical
  obtain ⟨fc⟩ := (hasCycle_iff G (2 * m)).mp hcyc
  by_cases hlight : IsLightCycle G (threshConstBad m Bmax (Fintype.card V)) fc
  · exact (lightCyclePhase_detects_light hm fc hlight).trans (seqLocalAlg_someReject_ge_left _ _)
  · have hheavy : IsHeavyCycle G (threshConstBad m Bmax (Fintype.card V)) fc := by
      rw [isLightCycle_iff] at hlight
      push Not at hlight
      obtain ⟨i, hi⟩ := hlight
      rw [isLight_iff, not_le] at hi
      exact (isHeavyCycle_iff).mpr ⟨i, (isHeavy_iff).mpr hi⟩
    refine (seqLocalAlg_someReject_ge_right _ _).trans' ?_
    obtain ⟨u, hu0_heavy, _⟩ := exists_maxDeg_cycle_copy (by omega) fc hheavy
    let n := Fintype.card V
    have hn1 : 1 ≤ n := Fintype.card_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    have hdeg_gt : threshConstBad m Bmax n < (G.degree (u ⟨0, by omega⟩) : ℝ) :=
      (isHeavy_iff).mp hu0_heavy
    let GoodS : (V → Option (Fin (2 * m))) → Finset V := fun col ↦
      ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) \
        badUnionSmallBoth G m col u f
    have hmean : ((n : ℝ) ^ ((1 : ℝ) / (m : ℝ))) * ((goodColoringsFinset u).card : ℝ) ≤
        ∑ col ∈ goodColoringsFinset u, ((GoodS col).card : ℝ) := by
      have hnone := sum_goodColorings_none_neighbors_ge (k := m) (by omega) u
      have hsub_pt : ∀ col ∈ goodColoringsFinset u,
          (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) -
            (Bmax : ℝ) ≤ ((GoodS col).card : ℝ) := by
        intro col hcol
        have hwc : ∀ j : Fin (2 * m), col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
        have hb : (badUnionSmallBoth G m col u f).card ≤ Bmax := hbad_le col u hwc
        have hnat : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card ≤
            (GoodS col).card + (badUnionSmallBoth G m col u f).card := by
          have h1 : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none) ⊆
              GoodS col ∪ badUnionSmallBoth G m col u f := fun x hx ↦ by
            by_cases h : x ∈ badUnionSmallBoth G m col u f
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
          exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        have hnat' : ((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card ≤
            (GoodS col).card + Bmax := hnat.trans (Nat.add_le_add_left hb _)
        have hr : (((G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦ col s = none).card : ℝ) ≤
            ((GoodS col).card : ℝ) + (Bmax : ℝ) := by exact_mod_cast hnat'
        linarith
      have hsum_sub := Finset.sum_le_sum hsub_pt
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_sub
      have h2m1_pos : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
      have hfrac : (2 * (m : ℝ)) / (2 * m + 1 : ℝ) ≤ 1 := by
        rw [div_le_one h2m1_pos]; linarith
      have hd_div : ((Bmax : ℝ) + 3) * (n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤
          (G.degree (u ⟨0, by omega⟩) : ℝ) / (2 * m + 1 : ℝ) := by
        rw [le_div_iff₀ h2m1_pos]
        unfold threshConstBad at hdeg_gt
        push_cast at hdeg_gt
        linarith
      have hB_le : (Bmax : ℝ) + 1 ≤ ((Bmax : ℝ) + 1) * (n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
        have hnn : (0 : ℝ) ≤ (Bmax : ℝ) + 1 := by positivity
        nlinarith
      have hsplit : ((G.degree (u ⟨0, by omega⟩) : ℝ) - (2 * m : ℝ)) / (2 * m + 1 : ℝ) =
          (G.degree (u ⟨0, by omega⟩) : ℝ) / (2 * m + 1 : ℝ) -
          (2 * m : ℝ) / (2 * m + 1 : ℝ) := sub_div _ _ _
      have hmu : (n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤
          ((G.degree (u ⟨0, by omega⟩) : ℝ) - (2 * m : ℝ)) / (2 * m + 1 : ℝ) - (Bmax : ℝ) := by
        rw [hsplit]; linarith
      have hgc_nn : (0 : ℝ) ≤ ((goodColoringsFinset u).card : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hmu hgc_nn
      linarith
    have hp_le1 : ((2 * m : ℝ)⁻¹) ^ (2 * m) ≤ 1 := by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have htrial := heavySearchTrial_detects_ge (G := G) (k := m)
      (thresh := threshConstBad m Bmax n) (T := T)
      (extraDetect := fun s ↦ singleSourceTrial G m s) u GoodS (by positivity) hp_le1
      (fun col hcol s hs ↦ by
        have hwc : ∀ j : Fin (2 * m), col (u j) = some j := (mem_goodColoringsFinset_iff).mp hcol
        obtain ⟨hsf, hnotbad⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hadjN, hnone⟩ := Finset.mem_filter.mp hsf
        have hadj : G.Adj (u ⟨0, by omega⟩) s := (G.mem_neighborFinset _ _).mp hadjN
        refine ⟨hnone, ?_⟩
        by_cases hcycs : InCycle G (2 * m) s
        · exact Or.inl (singleSourceTrial_detects hm hcycs)
        · exact Or.inr (colorBFSDetects_of_not_mem_badUnionSmallBoth hm hT0 hTstep
            hwc hu0_heavy hnone hadj hcycs hnotbad))
      hmean
    refine repeatLocalAlg_someReject_ge_two_thirds htrial ?_
    have hid := (rpow_sub_inv_identities hn1 hm).2
    have hceil : 2 * ((2 * m : ℝ) ^ (2 * m) * (2 * m + 1 : ℝ) ^ (2 * m)) *
        (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) ≤ (heavyC2kReps m n : ℝ) := by
      rw [heavyC2kReps_eq]; exact Nat.le_ceil _
    have hq_nn : 0 ≤ ((2 * m : ℝ)⁻¹) ^ (2 * m) * ((2 * m + 1 : ℝ)⁻¹) ^ (2 * m) *
        ((n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / (n : ℝ)) := by positivity
    have hmul_eq : (((2 * m : ℝ)⁻¹) ^ (2 * m) * ((2 * m + 1 : ℝ)⁻¹) ^ (2 * m) *
        ((n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / (n : ℝ))) *
        (2 * ((2 * m : ℝ) ^ (2 * m) * (2 * m + 1 : ℝ) ^ (2 * m)) *
          (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ))) = 2 := by
      rw [← hid, inv_pow, inv_pow]
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by linarith
      have h2m1_pos : (0 : ℝ) < (2 * m + 1 : ℝ) := by linarith
      field_simp
    calc (2 : ℝ) = (((2 * m : ℝ)⁻¹) ^ (2 * m) * ((2 * m + 1 : ℝ)⁻¹) ^ (2 * m) *
            ((n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / (n : ℝ))) *
            (2 * ((2 * m : ℝ) ^ (2 * m) * (2 * m + 1 : ℝ) ^ (2 * m)) *
              (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ))) := hmul_eq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hceil hq_nn

omit [Fintype V] in
private lemma constBadStepRounds_le {m : ℕ} (hm : 2 ≤ m) (Bmax : ℕ) (T : ℕ → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (constBadStepRounds m Bmax T n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by
  let coeff : ℝ := (((Bmax + 3) * (2 * m + 1) : ℕ) : ℝ)
  let C1 : ℝ := 8 * (2 * m : ℝ) ^ (2 * m) * coeff ^ (m - 1)
  let C2 : ℝ := (2 * ((2 * m : ℝ) ^ (2 * m) * (2 * m + 1 : ℝ) ^ (2 * m)) + 1) *
    ((2 * m + 2 * roundStart T m : ℕ) : ℝ)
  have hcoeff_ge2 : (2 : ℝ) ≤ coeff := by
    have : 2 ≤ (Bmax + 3) * (2 * m + 1) := by nlinarith
    dsimp only [coeff]
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨C1 + C2, by positivity, fun n hn ↦ ?_⟩
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hr_sub : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by
    refine Real.one_le_rpow (by exact_mod_cast hn) ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (le_of_lt hm_pos)
    linarith
  have hmax_le : ((max 2 (Nat.floor (max 0 (threshConstBad m Bmax n))) : ℕ) : ℝ) ≤
      threshConstBad m Bmax n := by
    have ht_ge2 : (2 : ℝ) ≤ threshConstBad m Bmax n := by
      unfold threshConstBad
      change (2 : ℝ) ≤ coeff * (n : ℝ) ^ ((1 : ℝ) / (m : ℝ))
      nlinarith
    have hfl : (Nat.floor (max 0 (threshConstBad m Bmax n)) : ℝ) ≤ threshConstBad m Bmax n := by
      have h0 : 0 ≤ threshConstBad m Bmax n := by linarith
      rw [max_eq_right h0]
      exact Nat.floor_le h0
    rw [Nat.cast_max]
    exact max_le (by norm_num; exact ht_ge2) hfl
  have hid := (rpow_sub_inv_identities hn hm).1
  have hL : (lightCyclePhaseRounds m n (threshConstBad m Bmax n) : ℝ) ≤
      C1 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by
    have hnat := lightCyclePhaseRounds_le (k := m) (n := n) (by omega) (threshConstBad m Bmax n)
    have hR : (lightCyclePhaseRounds m n (threshConstBad m Bmax n) : ℝ) ≤
        8 * (2 * m : ℝ) ^ (2 * m) *
          ((max 2 (Nat.floor (max 0 (threshConstBad m Bmax n))) : ℕ) : ℝ) ^ (m - 1) := by
      exact_mod_cast hnat
    have hpow : ((max 2 (Nat.floor (max 0 (threshConstBad m Bmax n))) : ℕ) : ℝ) ^ (m - 1) ≤
        coeff ^ (m - 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by
      calc ((max 2 (Nat.floor (max 0 (threshConstBad m Bmax n))) : ℕ) : ℝ) ^ (m - 1)
          ≤ (threshConstBad m Bmax n) ^ (m - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le (m - 1)
        _ = coeff ^ (m - 1) * ((n : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ (m - 1) := by
            unfold threshConstBad; rw [mul_pow]
        _ = coeff ^ (m - 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by rw [hid]
    calc (lightCyclePhaseRounds m n (threshConstBad m Bmax n) : ℝ)
        ≤ 8 * (2 * m : ℝ) ^ (2 * m) *
            (coeff ^ (m - 1) * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ))) :=
          hR.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = C1 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by dsimp only [C1]; ring
  have hH : ((heavyC2kReps m n * (2 * m + 2 * roundStart T m) : ℕ) : ℝ) ≤
      C2 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by
    have hceil : (heavyC2kReps m n : ℝ) ≤
        2 * ((2 * m : ℝ) ^ (2 * m) * (2 * m + 1 : ℝ) ^ (2 * m)) *
          (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) + 1 := by
      rw [heavyC2kReps_eq]
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hceil' : (heavyC2kReps m n : ℝ) ≤
        (2 * ((2 * m : ℝ) ^ (2 * m) * (2 * m + 1 : ℝ) ^ (2 * m)) + 1) *
          (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by nlinarith
    rw [Nat.cast_mul]
    calc (heavyC2kReps m n : ℝ) * ((2 * m + 2 * roundStart T m : ℕ) : ℝ)
        ≤ ((2 * ((2 * m : ℝ) ^ (2 * m) * (2 * m + 1 : ℝ) ^ (2 * m)) + 1) *
            (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ))) *
            ((2 * m + 2 * roundStart T m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hceil' (Nat.cast_nonneg _)
      _ = C2 * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (m : ℝ)) := by dsimp only [C2]; ring
  unfold constBadStepRounds
  rw [Nat.cast_add]
  linarith

end ConstBadStep

/-! ### Family 1: `ℱ'_k = {C_{4ℓ} | 1 ≤ ℓ ≤ k}` -/

section FamilyFourMult

variable {V : Type*} [Fintype V]

/-- The cycle-length family `ℱ'_k = {4 * l | 1 ≤ l ≤ k}`. -/
def familyFourMult (k : ℕ) : Set ℕ :=
  {m | ∃ l, 1 ≤ l ∧ l ≤ k ∧ m = 4 * l}

/-- Alternating threshold factor for `ℱ'_k`: `1` for odd `i`, `i + 1` for even `i` (Appendix F). -/
def fFourMult (i : ℕ) : ℕ :=
  if i % 2 = 1 then 1 else i + 1

/-- Threshold schedule `T_{2k}` for `ℱ'_k`: `T(0) = 1`, `T(i) = T(i - 1)` for odd `i`, and
`T(i) = (i + 1) * T(i - 1)` for even `i`. -/
def TFourMult : ℕ → ℕ
  | 0 => 1
  | i + 1 => fFourMult (i + 1) * TFourMult i

lemma TFourMult_zero : TFourMult 0 = 1 := by rfl
lemma TFourMult_succ (i : ℕ) : TFourMult (i + 1) = fFourMult (i + 1) * TFourMult i := by rfl

/-- Left-half bad-neighbor bound for `C_{4l}` under `ℱ'_{l - 1}`-freeness (Appendix F):
each odd index `i` gives `B(i) = ∅` and each even index `i` gives `|B(i)| ≤ 1`, so
`|badUnionSmallLeft| ≤ 2 * l`. -/
theorem badUnionFourMult_left_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : ℕ} (hl : 1 ≤ l)
    (hprev : ∀ r, 1 ≤ r → r < l → CycleFree G (4 * r))
    {col : V → Option (Fin (2 * (2 * l)))}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * (2 * l))) G}
    (hcol : ∀ j : Fin (2 * (2 * l)), col (u j) = some j) :
    (badUnionSmallLeft G (2 * l) col u fFourMult).card ≤ 2 * l := by
  classical
  have hstep : ∀ i ∈ Finset.Ico 1 (2 * l),
      (if h : i < 2 * (2 * l) then badSetSmall G (2 * l) col u fFourMult i h else ∅).card ≤ 1 := by
    intro i hi
    obtain ⟨hi1, hi2l⟩ := Finset.mem_Ico.mp hi
    have hi4l : i < 2 * (2 * l) := by omega
    simp only [hi4l, ↓reduceDIte]
    by_cases hodd : i % 2 = 1
    · have hemp : badSetSmall G (2 * l) col u fFourMult i hi4l = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        obtain ⟨_, hcs, hno4l, hgt⟩ := (mem_badSetSmall_iff).mp hs
        have hno : ¬ InCycle G (2 * i + 2) s := by
          by_cases hlast : i = 2 * l - 1
          · have heq : 2 * i + 2 = 2 * (2 * l) := by omega
            rwa [heq]
          · intro hcyc
            obtain ⟨f, _⟩ := (inCycle_iff G (2 * i + 2) s).mp hcyc
            have h4 : 2 * i + 2 = 4 * ((i + 1) / 2) := by omega
            rw [h4] at f
            exact not_hasCycle_of_cycleFree (hprev ((i + 1) / 2) (by omega) (by omega))
              ((hasCycle_iff G _).mpr ⟨f⟩)
        have hle := maxDisjointPaths_le_one_of_not_inCycle (G := G)
          (layer := leftLayer (2 * l) col) (i := i) hi1
          (leftLayer_eq_none_of_col_none hcs)
          ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨i, hi4l⟩, hcol _, rfl⟩) hno
        have hf : fFourMult i = 1 := by simp [fFourMult, hodd]
        omega
      simp [hemp]
    · have hf : fFourMult i = i + 1 := by simp [fFourMult, hodd]
      refine two_sources_bound_card_le_one (G := G) (layer := leftLayer (2 * l) col)
        (i := i) hi1 ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨0, by omega⟩, hcol _, rfl⟩)
        ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨i, hi4l⟩, hcol _, rfl⟩) fun s hs ↦ ?_
      obtain ⟨hadj, hcs, hno4l, hgt⟩ := (mem_badSetSmall_iff).mp hs
      have hno : ¬ InCycle G (2 * i + 4) s := by
        by_cases hlast : i = 2 * l - 2
        · have heq : 2 * i + 4 = 2 * (2 * l) := by omega
          rwa [heq]
        · intro hcyc
          obtain ⟨f, _⟩ := (inCycle_iff G (2 * i + 4) s).mp hcyc
          have h4 : 2 * i + 4 = 4 * (i / 2 + 1) := by omega
          rw [h4] at f
          exact not_hasCycle_of_cycleFree (hprev (i / 2 + 1) (by omega) (by omega))
            ((hasCycle_iff G _).mpr ⟨f⟩)
      rw [hf] at hgt
      exact ⟨hadj, leftLayer_eq_none_of_col_none hcs, hno, hgt⟩
  have hsub : badUnionSmallLeft G (2 * l) col u fFourMult ⊆
      (Finset.Ico 1 (2 * l)).biUnion fun i ↦
        if h : i < 2 * (2 * l) then badSetSmall G (2 * l) col u fFourMult i h else ∅ := by
    intro s hs
    obtain ⟨i, hi1, hik, hmem⟩ := (mem_badUnionSmallLeft_iff).mp hs
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi1, hik⟩, ?_⟩
    have hi4l : i < 2 * (2 * l) := by omega
    simp only [hi4l, ↓reduceDIte]
    exact hmem
  calc (badUnionSmallLeft G (2 * l) col u fFourMult).card
      ≤ ((Finset.Ico 1 (2 * l)).biUnion fun i ↦
          if h : i < 2 * (2 * l) then badSetSmall G (2 * l) col u fFourMult i h else ∅).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.Ico 1 (2 * l),
          (if h : i < 2 * (2 * l) then badSetSmall G (2 * l) col u fFourMult i h else ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.Ico 1 (2 * l), 1 := Finset.sum_le_sum hstep
    _ = (Finset.Ico 1 (2 * l)).card := by simp
    _ ≤ 2 * l := by rw [Nat.card_Ico]; omega

/-- Two-sided bad-neighbor bound for `C_{4l}` under `ℱ'_{l - 1}`-freeness: `|B| ≤ 4 * l`. -/
theorem badUnionFourMult_card_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : ℕ} [NeZero (2 * (2 * l))] (hl : 1 ≤ l)
    (hprev : ∀ r, 1 ≤ r → r < l → CycleFree G (4 * r))
    {col : V → Option (Fin (2 * (2 * l)))}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * (2 * l))) G}
    (hcol : ∀ j : Fin (2 * (2 * l)), col (u j) = some j) :
    (badUnionSmallBoth G (2 * l) col u fFourMult).card ≤ 4 * l := by
  classical
  have hL := badUnionFourMult_left_le hl hprev hcol
  have hR := badUnionFourMult_left_le hl hprev (reflectCycleK_wellColored (k := 2 * l) hcol)
  have hsub : badUnionSmallBoth G (2 * l) col u fFourMult ⊆
      badUnionSmallLeft G (2 * l) col u fFourMult ∪
        badUnionSmallLeft G (2 * l) (reflectColor (k := 2 * l) col)
          (reflectCycleK (k := 2 * l) u) fFourMult :=
    fun x hx ↦ Finset.mem_union.mpr ((mem_badUnionSmallBoth_iff).mp hx)
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Recursive CONGEST threshold algorithm deciding `ℱ'_k = {C_{4l} | 1 ≤ l ≤ k}`-freeness. -/
noncomputable def algoFourMult [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → PMF (V → Bool)
  | 0 => PMF.pure (fun _ ↦ true)
  | l + 1 =>
    have : NeZero (2 * (2 * (l + 1))) := ⟨by omega⟩
    seqLocalAlg (algoFourMult G l) (constBadStepAlg G (2 * (l + 1)) (4 * (l + 1)) TFourMult)

/-- Concrete CONGEST round count of `algoFourMult k` backed by `layeredBFSProtocol`. -/
noncomputable def algoFourMultRounds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, n => algoFourMultRounds l n + constBadStepRounds (2 * (l + 1)) (4 * (l + 1)) TFourMult n

/-- Correctness of `algoFourMult k` for all `k ≥ 1`. -/
theorem algoFourMult_correct [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (CycleFamilyFree G (familyFourMult k) →
      ((algoFourMult G k).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) ∧
    ((∃ m ∈ familyFourMult k, HasCycle G m) →
      (2 : ℝ) / 3 ≤ ((algoFourMult G k).toOuterMeasure {out | ∃ v, out v = false}).toReal) := by
  induction k with
  | zero =>
    constructor
    · intro _
      rw [algoFourMult, pmf_allAccept_eq_apply_true, PMF.pure_apply_self, ENNReal.toReal_one]
    · rintro ⟨m, ⟨l, hl1, hl0, _⟩, _⟩; omega
  | succ l ih =>
    have : NeZero (2 * (2 * (l + 1))) := ⟨by omega⟩
    constructor
    · intro hfree
      have hfree_prev : CycleFamilyFree G (familyFourMult l) := by
        rw [cycleFamilyFree_iff]
        rintro m ⟨r, hr1, hrl, rfl⟩
        exact (cycleFamilyFree_iff G _).mp hfree (4 * r) ⟨r, hr1, by omega, rfl⟩
      have hfree_cur : CycleFree G (2 * (2 * (l + 1))) := by
        have h := (cycleFamilyFree_iff G _).mp hfree (4 * (l + 1)) ⟨l + 1, by omega, le_rfl, rfl⟩
        have heq : 4 * (l + 1) = 2 * (2 * (l + 1)) := by omega
        rwa [heq] at h
      exact seqLocalAlg_allAccept_eq_one (ih.1 hfree_prev)
        (constBadStepAlg_allAccept (m := 2 * (l + 1)) (by omega) hfree_cur)
    · intro hex
      by_cases hprev : ∃ m ∈ familyFourMult l, HasCycle G m
      · exact (ih.2 hprev).trans (seqLocalAlg_someReject_ge_left _ _)
      · have hfree_prev : ∀ r, 1 ≤ r → r < l + 1 → CycleFree G (4 * r) := fun r hr1 hrl ↦ by
          rw [cycleFree_iff_not_hasCycle]
          intro hc
          exact hprev ⟨4 * r, ⟨r, hr1, by omega, rfl⟩, hc⟩
        have hcur : HasCycle G (2 * (2 * (l + 1))) := by
          obtain ⟨m, ⟨r, hr1, hrl, rfl⟩, hc⟩ := hex
          by_cases hreq : r = l + 1
          · subst hreq
            have heq : 4 * (l + 1) = 2 * (2 * (l + 1)) := by omega
            rwa [← heq]
          · exact absurd ⟨4 * r, ⟨r, hr1, by omega, rfl⟩, hc⟩ hprev
        refine (constBadStepAlg_detects (m := 2 * (l + 1)) (by omega)
          (Bmax := 4 * (l + 1)) (f := fFourMult) (T := TFourMult)
          (by rw [TFourMult_zero]) (fun i hi _ ↦ by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
            simp [TFourMult_succ])
          (fun col u hwc ↦ badUnionFourMult_card_le (by omega) hfree_prev hwc) hcur).trans
          (seqLocalAlg_someReject_ge_right _ _)

omit [Fintype V] in
/-- Round complexity bound for `algoFourMult k`: `O_k(n^{1 - 1 / (2 * k)})` CONGEST rounds. -/
theorem algoFourMultRounds_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (algoFourMultRounds k n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * k : ℕ) : ℝ)) := by
  induction k with
  | zero => omega
  | succ l ih =>
    obtain ⟨Ccur, hCcur_pos, hCcur⟩ :=
      constBadStepRounds_le (m := 2 * (l + 1)) (by omega) (4 * (l + 1)) TFourMult
    by_cases hl0 : l = 0
    · subst hl0
      refine ⟨Ccur, hCcur_pos, fun n hn ↦ ?_⟩
      simpa [algoFourMultRounds] using hCcur n hn
    · obtain ⟨Cprev, hCprev_pos, hCprev⟩ := ih (by omega)
      refine ⟨Cprev + Ccur, by positivity, fun n hn ↦ ?_⟩
      have hexp_le : (1 : ℝ) - (1 : ℝ) / ((2 * l : ℕ) : ℝ) ≤
          (1 : ℝ) - (1 : ℝ) / ((2 * (l + 1) : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((2 * l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * l)
        have hle : ((2 * l : ℕ) : ℝ) ≤ ((2 * (l + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * l ≤ 2 * (l + 1))
        have hdiv : (1 : ℝ) / ((2 * (l + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((2 * l : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hpos1 hle
        linarith
      have hpow_le : (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * l : ℕ) : ℝ)) ≤
          (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * (l + 1) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp_le
      have h1 : (algoFourMultRounds l n : ℝ) ≤
          Cprev * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * (l + 1) : ℕ) : ℝ)) :=
        (hCprev n hn).trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCprev_pos))
      have h2 := hCcur n hn
      simp only [algoFourMultRounds, Nat.cast_add]
      linarith

end FamilyFourMult

/-! ### Family 2: `ℱ''_k = {C_{4ℓ + 2} | 1 ≤ ℓ ≤ k}` -/

section FamilyFourMultPlusTwo

variable {V : Type*} [Fintype V]

/-- The cycle-length family `ℱ''_k = {4 * l + 2 | 1 ≤ l ≤ k}`. -/
def familyFourMultPlusTwo (k : ℕ) : Set ℕ :=
  {m | ∃ l, 1 ≤ l ∧ l ≤ k ∧ m = 4 * l + 2}

/-- Alternating threshold factor for `ℱ''_k`: `1` for even `i`, `i + 1` for odd `i` (Appendix F). -/
def fFourMultPlusTwo (i : ℕ) : ℕ :=
  if i % 2 = 0 then 1 else i + 1

/-- Threshold schedule `T_{2k+1}` for `ℱ''_k`: `T(0) = 1`, `T(i) = (i + 1) * T(i - 1)` for odd `i`,
and `T(i) = T(i - 1)` for even `i`. -/
def TFourMultPlusTwo : ℕ → ℕ
  | 0 => 1
  | i + 1 => fFourMultPlusTwo (i + 1) * TFourMultPlusTwo i

lemma TFourMultPlusTwo_zero : TFourMultPlusTwo 0 = 1 := by rfl
lemma TFourMultPlusTwo_succ (i : ℕ) :
    TFourMultPlusTwo (i + 1) = fFourMultPlusTwo (i + 1) * TFourMultPlusTwo i := by rfl

/-- Left-half bad-neighbor bound for `C_{4l + 2}` (`l ≥ 2`) under `ℱ''_{l - 1}`-freeness:
each even index `i` gives `B(i) = ∅` and each odd index `i` gives `|B(i)| ≤ 1`, so
`|badUnionSmallLeft| ≤ 2 * l + 1`. -/
theorem badUnionFourMultPlusTwo_left_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : ℕ} (hl : 2 ≤ l)
    (hprev : ∀ r, 1 ≤ r → r < l → CycleFree G (4 * r + 2))
    {col : V → Option (Fin (2 * (2 * l + 1)))}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * (2 * l + 1))) G}
    (hcol : ∀ j : Fin (2 * (2 * l + 1)), col (u j) = some j) :
    (badUnionSmallLeft G (2 * l + 1) col u fFourMultPlusTwo).card ≤ 2 * l + 1 := by
  classical
  have hstep : ∀ i ∈ Finset.Ico 1 (2 * l + 1),
      (if h : i < 2 * (2 * l + 1) then
        badSetSmall G (2 * l + 1) col u fFourMultPlusTwo i h else ∅).card ≤ 1 := by
    intro i hi
    obtain ⟨hi1, hi2l1⟩ := Finset.mem_Ico.mp hi
    have hi4l2 : i < 2 * (2 * l + 1) := by omega
    simp only [hi4l2, ↓reduceDIte]
    by_cases heven : i % 2 = 0
    · have hemp : badSetSmall G (2 * l + 1) col u fFourMultPlusTwo i hi4l2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        obtain ⟨_, hcs, hno4l2, hgt⟩ := (mem_badSetSmall_iff).mp hs
        have hno : ¬ InCycle G (2 * i + 2) s := by
          by_cases hlast : i = 2 * l
          · have heq : 2 * i + 2 = 2 * (2 * l + 1) := by omega
            rwa [heq]
          · intro hcyc
            obtain ⟨f, _⟩ := (inCycle_iff G (2 * i + 2) s).mp hcyc
            have h4 : 2 * i + 2 = 4 * (i / 2) + 2 := by omega
            rw [h4] at f
            exact not_hasCycle_of_cycleFree (hprev (i / 2) (by omega) (by omega))
              ((hasCycle_iff G _).mpr ⟨f⟩)
        have hle := maxDisjointPaths_le_one_of_not_inCycle (G := G)
          (layer := leftLayer (2 * l + 1) col) (i := i) hi1
          (leftLayer_eq_none_of_col_none hcs)
          ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨i, hi4l2⟩, hcol _, rfl⟩) hno
        have hf : fFourMultPlusTwo i = 1 := by simp [fFourMultPlusTwo, heven]
        omega
      simp [hemp]
    · have hf : fFourMultPlusTwo i = i + 1 := by simp [fFourMultPlusTwo, heven]
      refine two_sources_bound_card_le_one (G := G) (layer := leftLayer (2 * l + 1) col)
        (i := i) hi1 ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨0, by omega⟩, hcol _, rfl⟩)
        ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨i, hi4l2⟩, hcol _, rfl⟩) fun s hs ↦ ?_
      obtain ⟨hadj, hcs, hno4l2, hgt⟩ := (mem_badSetSmall_iff).mp hs
      have hno : ¬ InCycle G (2 * i + 4) s := by
        by_cases hlast : i = 2 * l - 1
        · have heq : 2 * i + 4 = 2 * (2 * l + 1) := by omega
          rwa [heq]
        · intro hcyc
          obtain ⟨f, _⟩ := (inCycle_iff G (2 * i + 4) s).mp hcyc
          have h4 : 2 * i + 4 = 4 * (i / 2 + 1) + 2 := by omega
          rw [h4] at f
          exact not_hasCycle_of_cycleFree (hprev (i / 2 + 1) (by omega) (by omega))
            ((hasCycle_iff G _).mpr ⟨f⟩)
      rw [hf] at hgt
      exact ⟨hadj, leftLayer_eq_none_of_col_none hcs, hno, hgt⟩
  have hsub : badUnionSmallLeft G (2 * l + 1) col u fFourMultPlusTwo ⊆
      (Finset.Ico 1 (2 * l + 1)).biUnion fun i ↦
        if h : i < 2 * (2 * l + 1) then
          badSetSmall G (2 * l + 1) col u fFourMultPlusTwo i h else ∅ := by
    intro s hs
    obtain ⟨i, hi1, hik, hmem⟩ := (mem_badUnionSmallLeft_iff).mp hs
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi1, hik⟩, ?_⟩
    have hi4l2 : i < 2 * (2 * l + 1) := by omega
    simp only [hi4l2, ↓reduceDIte]
    exact hmem
  calc (badUnionSmallLeft G (2 * l + 1) col u fFourMultPlusTwo).card
      ≤ ((Finset.Ico 1 (2 * l + 1)).biUnion fun i ↦
          if h : i < 2 * (2 * l + 1) then
            badSetSmall G (2 * l + 1) col u fFourMultPlusTwo i h else ∅).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.Ico 1 (2 * l + 1),
          (if h : i < 2 * (2 * l + 1) then
            badSetSmall G (2 * l + 1) col u fFourMultPlusTwo i h else ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.Ico 1 (2 * l + 1), 1 := Finset.sum_le_sum hstep
    _ = (Finset.Ico 1 (2 * l + 1)).card := by simp
    _ ≤ 2 * l + 1 := by rw [Nat.card_Ico]; omega

/-- Two-sided bad-neighbor bound for `C_{4l + 2}` (`l ≥ 2`) under `ℱ''_{l - 1}`-freeness:
`|B| ≤ 4 * l + 2`. -/
theorem badUnionFourMultPlusTwo_card_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : ℕ} [NeZero (2 * (2 * l + 1))] (hl : 2 ≤ l)
    (hprev : ∀ r, 1 ≤ r → r < l → CycleFree G (4 * r + 2))
    {col : V → Option (Fin (2 * (2 * l + 1)))}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * (2 * l + 1))) G}
    (hcol : ∀ j : Fin (2 * (2 * l + 1)), col (u j) = some j) :
    (badUnionSmallBoth G (2 * l + 1) col u fFourMultPlusTwo).card ≤ 4 * l + 2 := by
  classical
  have hL := badUnionFourMultPlusTwo_left_le hl hprev hcol
  have hR := badUnionFourMultPlusTwo_left_le hl hprev
    (reflectCycleK_wellColored (k := 2 * l + 1) hcol)
  have hsub : badUnionSmallBoth G (2 * l + 1) col u fFourMultPlusTwo ⊆
      badUnionSmallLeft G (2 * l + 1) col u fFourMultPlusTwo ∪
        badUnionSmallLeft G (2 * l + 1) (reflectColor (k := 2 * l + 1) col)
          (reflectCycleK (k := 2 * l + 1) u) fFourMultPlusTwo :=
    fun x hx ↦ Finset.mem_union.mpr ((mem_badUnionSmallBoth_iff).mp hx)
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Recursive CONGEST threshold algorithm deciding `ℱ''_k = {C_{4l + 2} | 1 ≤ l ≤ k}`-freeness:
base case `l = 1` runs `algoC2k G 3` (`C_6`), and each `l ≥ 2` runs `constBadStepAlg`. -/
noncomputable def algoFourMultPlusTwo [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → PMF (V → Bool)
  | 0 => PMF.pure (fun _ ↦ true)
  | 1 => algoC2k G 3
  | l + 2 =>
    have : NeZero (2 * (2 * (l + 2) + 1)) := ⟨by omega⟩
    seqLocalAlg (algoFourMultPlusTwo G (l + 1))
      (constBadStepAlg G (2 * (l + 2) + 1) (4 * (l + 2) + 2) TFourMultPlusTwo)

/-- Concrete CONGEST round count of `algoFourMultPlusTwo k` backed by `layeredBFSProtocol`. -/
noncomputable def algoFourMultPlusTwoRounds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, n => algoC2kRounds 3 n
  | l + 2, n =>
    algoFourMultPlusTwoRounds (l + 1) n +
    constBadStepRounds (2 * (l + 2) + 1) (4 * (l + 2) + 2) TFourMultPlusTwo n

/-- Correctness of `algoFourMultPlusTwo k` for all `k`. -/
theorem algoFourMultPlusTwo_correct [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (CycleFamilyFree G (familyFourMultPlusTwo k) →
      ((algoFourMultPlusTwo G k).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) ∧
    ((∃ m ∈ familyFourMultPlusTwo k, HasCycle G m) →
      (2 : ℝ) / 3 ≤
        ((algoFourMultPlusTwo G k).toOuterMeasure {out | ∃ v, out v = false}).toReal) := by
  induction k with
  | zero =>
    constructor
    · intro _
      rw [algoFourMultPlusTwo, pmf_allAccept_eq_apply_true, PMF.pure_apply_self, ENNReal.toReal_one]
    · rintro ⟨m, ⟨l, hl1, hl0, _⟩, _⟩; omega
  | succ l ih =>
    cases l with
    | zero =>
      have hfam : familyFourMultPlusTwo 1 = {2 * 3} := by
        ext m
        simp only [familyFourMultPlusTwo, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨r, hr1, hr2, rfl⟩; omega
        · intro h; exact ⟨1, le_rfl, le_rfl, by omega⟩
      rw [hfam, algoFourMultPlusTwo]
      exact algoC2k_correct G (k := 3) (by omega) (by omega)
    | succ l' =>
      let m := l' + 2
      have : NeZero (2 * (2 * m + 1)) := ⟨by omega⟩
      constructor
      · intro hfree
        have hfree_prev : CycleFamilyFree G (familyFourMultPlusTwo (l' + 1)) := by
          rw [cycleFamilyFree_iff]
          rintro x ⟨r, hr1, hrl, rfl⟩
          exact (cycleFamilyFree_iff G _).mp hfree (4 * r + 2) ⟨r, hr1, by omega, rfl⟩
        have hfree_cur : CycleFree G (2 * (2 * m + 1)) := by
          have h := (cycleFamilyFree_iff G _).mp hfree (4 * m + 2) ⟨m, by omega, le_rfl, rfl⟩
          have heq : 4 * m + 2 = 2 * (2 * m + 1) := by omega
          rwa [heq] at h
        exact seqLocalAlg_allAccept_eq_one (ih.1 hfree_prev)
          (constBadStepAlg_allAccept (m := 2 * m + 1) (by omega) hfree_cur)
      · intro hex
        by_cases hprev : ∃ x ∈ familyFourMultPlusTwo (l' + 1), HasCycle G x
        · exact (ih.2 hprev).trans (seqLocalAlg_someReject_ge_left _ _)
        · have hfree_prev : ∀ r, 1 ≤ r → r < m → CycleFree G (4 * r + 2) := fun r hr1 hrm ↦ by
            rw [cycleFree_iff_not_hasCycle]
            intro hc
            exact hprev ⟨4 * r + 2, ⟨r, hr1, by omega, rfl⟩, hc⟩
          have hcur : HasCycle G (2 * (2 * m + 1)) := by
            obtain ⟨x, ⟨r, hr1, hrm, rfl⟩, hc⟩ := hex
            by_cases hreq : r = m
            · subst hreq
              have heq : 4 * m + 2 = 2 * (2 * m + 1) := by omega
              rwa [← heq]
            · exact absurd ⟨4 * r + 2, ⟨r, hr1, by omega, rfl⟩, hc⟩ hprev
          refine (constBadStepAlg_detects (m := 2 * m + 1) (by omega)
            (Bmax := 4 * m + 2) (f := fFourMultPlusTwo) (T := TFourMultPlusTwo)
            (by rw [TFourMultPlusTwo_zero]) (fun i hi _ ↦ by
              obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
              simp [TFourMultPlusTwo_succ])
            (fun col u hwc ↦ badUnionFourMultPlusTwo_card_le (by omega) hfree_prev hwc) hcur).trans
            (seqLocalAlg_someReject_ge_right _ _)

omit [Fintype V] in
/-- Round complexity bound for `algoFourMultPlusTwo k`: `O_k(n^{1 - 1 / (2 * k + 1)})` CONGEST
rounds. -/
theorem algoFourMultPlusTwoRounds_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (algoFourMultPlusTwoRounds k n : ℝ) ≤
        C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero =>
      exact algoC2kRounds_le (k := 3) (by omega)
    | succ l' =>
      obtain ⟨Cprev, hCprev_pos, hCprev⟩ := ih (by omega)
      obtain ⟨Ccur, hCcur_pos, hCcur⟩ :=
        constBadStepRounds_le (m := 2 * (l' + 2) + 1) (by omega)
          (4 * (l' + 2) + 2) TFourMultPlusTwo
      refine ⟨Cprev + Ccur, by positivity, fun n hn ↦ ?_⟩
      have hexp_le : (1 : ℝ) - (1 : ℝ) / ((2 * (l' + 1) + 1 : ℕ) : ℝ) ≤
          (1 : ℝ) - (1 : ℝ) / ((2 * (l' + 2) + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((2 * (l' + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * (l' + 1) + 1)
        have hle : ((2 * (l' + 1) + 1 : ℕ) : ℝ) ≤ ((2 * (l' + 2) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (l' + 1) + 1 ≤ 2 * (l' + 2) + 1)
        have hdiv : (1 : ℝ) / ((2 * (l' + 2) + 1 : ℕ) : ℝ) ≤
            (1 : ℝ) / ((2 * (l' + 1) + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hpos1 hle
        linarith
      have hpow_le : (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * (l' + 1) + 1 : ℕ) : ℝ)) ≤
          (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * (l' + 2) + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp_le
      have h1 : (algoFourMultPlusTwoRounds (l' + 1) n : ℝ) ≤
          Cprev * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * (l' + 2) + 1 : ℕ) : ℝ)) :=
        (hCprev n hn).trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCprev_pos))
      have h2 := hCcur n hn
      rw [algoFourMultPlusTwoRounds, Nat.cast_add]
      linarith

end FamilyFourMultPlusTwo

/-! ### Theorem 3 (`theo:one-every-four`) -/

/-- **Theorem 3** (`theo:one-every-four`, Section 1 & Appendix F of `arXiv:2304.02360`):
For every `k ≥ 2`, letting `ℱ'_k = {C_{4ℓ} | 1 ≤ ℓ ≤ k}` and
`ℱ''_k = {C_{4ℓ + 2} | 1 ≤ ℓ ≤ k}`, both `ℱ'_k`-freeness and `ℱ''_k`-freeness are decided by
threshold-based CONGEST algorithms running in `O(n^{1 - 1 / (2k)})` and
`O(n^{1 - 1 / (2k + 1)})` rounds, respectively (and hence in `\tilde{O}(n^{1 - 1 / (2k)})` and
`\tilde{O}(n^{1 - 1 / (2k + 1)})` rounds). -/
theorem theo_one_every_four {k : ℕ} (hk : 2 ≤ k) :
    (DecidesCycleFamily (familyFourMult k) (fun {_} _ _ _ G _ ↦ algoFourMult G k) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (algoFourMultRounds k n : ℝ) ≤
          C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * k : ℕ) : ℝ))) ∧
    (DecidesCycleFamily (familyFourMultPlusTwo k)
        (fun {_} _ _ _ G _ ↦ algoFourMultPlusTwo G k) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (algoFourMultPlusTwoRounds k n : ℝ) ≤
          C * (n : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ))) :=
  ⟨⟨(decidesCycleFamily_iff _ _).mpr fun {_} _ _ _ G _ ↦ algoFourMult_correct G k,
      algoFourMultRounds_le (by omega)⟩,
   ⟨(decidesCycleFamily_iff _ _).mpr fun {_} _ _ _ G _ ↦ algoFourMultPlusTwo_correct G k,
      algoFourMultPlusTwoRounds_le (by omega)⟩⟩

end

end Papers.arxiv_2304_02360
