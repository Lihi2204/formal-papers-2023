module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.LowerBoundsSetCoverDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.1 (Part 3b) & 1.1: Refutation of General Set Cover Lower Bound
(`thm:lb_setcover`, `intro-theorem:set-cover-lower-bound`)

This module proves that Theorem `thm:lb_setcover` (`main.tex:872-876`) and its introduction
statement `intro-theorem:set-cover-lower-bound` (`main.tex:344-351`) of `arXiv:2302.05366` are
**FALSE** under the literal Section 2 randomness-oblivious bit-buffer model with an omniscient
oracle: whereas `main.tex:881` claims that laziness and disjoint sets across phases prevent advice
received in one phase from reducing cost in later phases, the algorithm's own past answers
`pastAns` remain visible in subsequent rounds, allowing the oracle to transmit future optimal set
indices via the **Two-Halves Trick** (`LowerBoundsSetCoverDefs.lean`).

Specifically, at maximum element degree `d = 2 ^ 60000` and infusion parameter `α = 1 / 40000`,
where `min ((1 / 2) * Real.log d) (1 / (2 * α)) = 20000`:

1. `bucketQueue_competitive`: for **every** finite set cover instance `inst` with
   `inst.maxDeg ≤ 2 ^ 60000` and **every** request sequence `σ`, the lazy bit-buffer algorithm
   `bucketQueueAlg inst` with omniscient oracle `bucketQueueOracle inst` achieves
   `expectedCost (setCoverGame inst) ... (1 / 40000) σ ≤ 17650 * optCost σ + 532350`,
   with uniform competitive ratio `17650 < 20000` and uniform finite additive constant `532350`.
2. `not_setCover_lower_bound`: public 0-sorry Case-2 refutation of `thm:lb_setcover` and
   `intro-theorem:set-cover-lower-bound` under standard Lean axioms, paired with the
   standing-hypothesis non-vacuity witness `setCover_lowerBound_refutation_nonvacuous`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

section SetCoverLowerBoundRefutation

/-! ### Elementary `Finset` & sum-update helpers -/

private theorem card_boughtCover_le_additive {U I : Type} [DecidableEq I] :
    ∀ (σ : List U) (ans : List (Finset I)) (p0 : List U) (a0 : List (Finset I)),
      ans.length = σ.length →
      ((boughtCover ans).card : ℝ≥0∞) ≤
        additiveCostFrom (fun (_ : List U) (_ : U) (_ : List (Finset I)) (a : Finset I) =>
          (a.card : ℝ≥0∞)) p0 a0 σ ans
  | [], [], _, _, _ => by simp [boughtCover]
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | r :: rs, a :: as, p0, a0, hlen => by
    have hbc : boughtCover (a :: as) = a ∪ boughtCover as := rfl
    rw [hbc, additiveCostFrom_cons]
    have hcard : ((a ∪ boughtCover as).card : ℝ≥0∞) ≤
        (a.card : ℝ≥0∞) + ((boughtCover as).card : ℝ≥0∞) := by
      exact_mod_cast Finset.card_union_le a (boughtCover as)
    exact hcard.trans (add_le_add le_rfl
      (card_boughtCover_le_additive rs as (p0 ++ [r]) (a0 ++ [a]) (by simpa using hlen)))

private theorem card_sdiff_union_le {α : Type} [DecidableEq α] (A B C : Finset α) :
    (A \ (B ∪ C)).card ≤ (A \ B).card :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left)

private theorem card_sdiff_union_lt {α : Type} [DecidableEq α] {A B C : Finset α} {x : α}
    (hxA : x ∈ A) (hxB : x ∉ B) (hxC : x ∈ C) :
    (A \ (B ∪ C)).card + 1 ≤ (A \ B).card := by
  have hsub : A \ (B ∪ C) ⊆ (A \ B).erase x := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨hy.1, hy.2.1⟩⟩
    rintro rfl; exact hy.2.2 hxC
  have hle := Finset.card_le_card hsub
  have her := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
  omega

private theorem card_sdiff_insert_le {α : Type} [DecidableEq α] (A B : Finset α) (x : α) :
    (A \ insert x B).card ≤ (A \ B).card :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert x B))

private theorem card_sdiff_insert_lt {α : Type} [DecidableEq α] {A B : Finset α} {x : α}
    (hxA : x ∈ A) (hxB : x ∉ B) :
    (A \ insert x B).card + 1 ≤ (A \ B).card := by
  have hsub : A \ insert x B ⊆ (A \ B).erase x := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
    exact Finset.mem_erase.mpr ⟨hy.2.1, Finset.mem_sdiff.mpr ⟨hy.1, hy.2.2⟩⟩
  have hle := Finset.card_le_card hsub
  have her := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
  omega

private theorem card_insert_sdiff_le {α : Type} [DecidableEq α] (C B : Finset α) (x : α) :
    (insert x C \ B).card ≤ (C \ B).card + 1 := by
  have hsub : insert x C \ B ⊆ insert x (C \ B) := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_insert] at hy
    rcases hy.1 with rfl | hyC
    · exact Finset.mem_insert_self y _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hyC, hy.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le x (C \ B))

private theorem card_insert_sdiff_of_mem {α : Type} [DecidableEq α] {C B : Finset α} {x : α}
    (hxB : x ∈ B) : (insert x C \ B).card ≤ (C \ B).card := by
  refine Finset.card_le_card fun y hy => ?_
  rw [Finset.mem_sdiff, Finset.mem_insert] at hy
  rcases hy.1 with rfl | hyC
  · exact absurd hxB hy.2
  · exact Finset.mem_sdiff.mpr ⟨hyC, hy.2⟩

private theorem sum_le_of_update_at {α : Type} [Fintype α]
    (f g : α → ℝ) (a₀ : α) (Δ : ℝ)
    (hother : ∀ a, a ≠ a₀ → g a ≤ f a) (hat : g a₀ ≤ f a₀ + Δ) :
    (∑ a, g a) ≤ (∑ a, f a) + Δ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have hrest : (∑ a ∈ Finset.univ.erase a₀, g a) ≤ ∑ a ∈ Finset.univ.erase a₀, f a :=
    Finset.sum_le_sum fun a ha => hother a (Finset.ne_of_mem_erase ha)
  linarith

/-! ### Potential function `bqPot` and step-by-step drift analysis -/

section PotentialAnalysis

variable {U I : Type} [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Queue `Q_b` for bucket `b` is *good* if `|Q_b| ≤ 38` and it matches the deterministic forward
plan `planBucketBatch` from `(C_b, remReqs)` for its length. -/
private def IsGoodQueue (inst : SetCoverInstance U I) (Astar : Finset I) (b : Fin 13)
    (remReqs : List U) (C_b : Finset I) (Q_b : List ℕ) : Prop :=
  Q_b.length ≤ 38 ∧ Q_b = planBucketBatch inst Astar b C_b remReqs Q_b.length

private theorem isGoodQueue_nil (inst : SetCoverInstance U I) (Astar : Finset I) (b : Fin 13)
    (remReqs : List U) (C_b : Finset I) :
    IsGoodQueue inst Astar b remReqs C_b [] :=
  ⟨by simp, by simp [planBucketBatch_zero]⟩

/-- Per-bucket potential for bucket `b : Fin 13`. -/
private noncomputable def bucketPot (inst : SetCoverInstance U I) (Astar : Finset I)
    (remReqs : List U) (st : BQState I) (b : Fin 13) : ℝ := by
  classical
  exact 1050 * ((Astar \ st.clean b).card : ℝ)
    + ((st.clean b \ st.bought).card : ℝ)
    + if IsGoodQueue inst Astar b remReqs (st.clean b) (st.queues b) then
        40950 - 1049 * ((st.queues b).length : ℝ)
      else
        40950 + ((st.queues b).length : ℝ)

private theorem bucketPot_of_good {inst : SetCoverInstance U I} {Astar : Finset I}
    {remReqs : List U} {st : BQState I} {b : Fin 13}
    (h : IsGoodQueue inst Astar b remReqs (st.clean b) (st.queues b)) :
    bucketPot inst Astar remReqs st b =
      1050 * ((Astar \ st.clean b).card : ℝ) + ((st.clean b \ st.bought).card : ℝ) +
        (40950 - 1049 * ((st.queues b).length : ℝ)) := by
  unfold bucketPot; simp only [h, ↓reduceIte]

private theorem bucketPot_of_bad {inst : SetCoverInstance U I} {Astar : Finset I}
    {remReqs : List U} {st : BQState I} {b : Fin 13}
    (h : ¬ IsGoodQueue inst Astar b remReqs (st.clean b) (st.queues b)) :
    bucketPot inst Astar remReqs st b =
      1050 * ((Astar \ st.clean b).card : ℝ) + ((st.clean b \ st.bought).card : ℝ) +
        (40950 + ((st.queues b).length : ℝ)) := by
  unfold bucketPot; simp only [h, ↓reduceIte]

private theorem bucketPot_le_bad (inst : SetCoverInstance U I) (Astar : Finset I)
    (remReqs : List U) (st : BQState I) (b : Fin 13) :
    bucketPot inst Astar remReqs st b ≤
      1050 * ((Astar \ st.clean b).card : ℝ) + ((st.clean b \ st.bought).card : ℝ) +
        (40950 + ((st.queues b).length : ℝ)) := by
  unfold bucketPot
  have hlen : (0 : ℝ) ≤ ((st.queues b).length : ℝ) := by positivity
  split_ifs <;> linarith

/-- Total potential `Φ` tracking small-degree sets, per-bucket clean covers, deferred buying debt,
and per-bucket queue credit/debt. -/
private noncomputable def bqPot (inst : SetCoverInstance U I) (Astar : Finset I)
    (remReqs : List U) (st : BQState I) : ℝ :=
  4000 * ((Astar \ st.bought).card : ℝ) + ∑ b : Fin 13, bucketPot inst Astar remReqs st b

private theorem bucketPot_nonneg (inst : SetCoverInstance U I) (Astar : Finset I)
    (remReqs : List U) (st : BQState I) (b : Fin 13) (hq : (st.queues b).length ≤ 38) :
    0 ≤ bucketPot inst Astar remReqs st b := by
  unfold bucketPot
  have h1 : (0 : ℝ) ≤ 1050 * ((Astar \ st.clean b).card : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ ((st.clean b \ st.bought).card : ℝ) := by positivity
  have hlen : ((st.queues b).length : ℝ) ≤ 38 := by exact_mod_cast hq
  split_ifs <;> linarith

private theorem bqPot_nonneg (inst : SetCoverInstance U I) (Astar : Finset I)
    (remReqs : List U) (st : BQState I) (hq : ∀ b, (st.queues b).length ≤ 38) :
    0 ≤ bqPot inst Astar remReqs st := by
  unfold bqPot
  have h1 : (0 : ℝ) ≤ 4000 * ((Astar \ st.bought).card : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ ∑ b : Fin 13, bucketPot inst Astar remReqs st b :=
    Finset.sum_nonneg fun b _ => bucketPot_nonneg inst Astar remReqs st b (hq b)
  linarith

private theorem bqPot_init (inst : SetCoverInstance U I) (Astar : Finset I) (remReqs : List U) :
    bqPot inst Astar remReqs (BQState.init I) = 17650 * (Astar.card : ℝ) + 532350 := by
  unfold bqPot
  have hb : ∀ b : Fin 13, bucketPot inst Astar remReqs (BQState.init I) b =
      1050 * (Astar.card : ℝ) + 40950 := fun b => by
    rw [bucketPot_of_good (by
      rw [BQState.init_clean, BQState.init_queues]; exact isGoodQueue_nil inst Astar b remReqs ∅),
      BQState.init_clean, BQState.init_bought, BQState.init_queues]
    simp
  simp_rw [hb]
  rw [BQState.init_bought]
  simp only [Finset.sdiff_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem bucketPot_other_le (inst : SetCoverInstance U I) (Astar : Finset I)
    (e : U) (futReqs : List U) (st st' : BQState I) (b : Fin 13)
    (hskip : ¬ (4000 < (inst.coveringSets e).card ∧
      degBucket (inst.coveringSets e).card = b ∧ ¬ inst.IsCovered (st.clean b) e))
    (hclean : st'.clean b = st.clean b) (hqueue : st'.queues b = st.queues b)
    (hbought : st.bought ⊆ st'.bought) :
    bucketPot inst Astar futReqs st' b ≤ bucketPot inst Astar (e :: futReqs) st b := by
  have hgood_iff : IsGoodQueue inst Astar b futReqs (st'.clean b) (st'.queues b) ↔
      IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b) := by
    rw [hclean, hqueue]
    unfold IsGoodQueue
    rw [planBucketBatch_skip inst Astar b (st.clean b) e futReqs hskip]
  have hcard : ((st.clean b \ st'.bought).card : ℝ) ≤ ((st.clean b \ st.bought).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hbought)
  by_cases hg : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b)
  · rw [bucketPot_of_good (hgood_iff.mpr hg), bucketPot_of_good hg, hclean, hqueue]; linarith
  · rw [bucketPot_of_bad (fun h => hg (hgood_iff.mp h)), bucketPot_of_bad hg, hclean, hqueue]
    linarith

/-- Oracle waiting-round drift bound: `(A_orc.card : ℝ) + Φ' ≤ Φ - 40411`. -/
private theorem bucketQueue_oracle_waiting_delta [Fintype U] (inst : SetCoverInstance U I)
    (hmax : inst.maxDeg ≤ 2 ^ 60000) (pastReqs : List U) (e : U) (futReqs : List U)
    (pastAns : List (Finset I)) (hlen : pastAns.length = pastReqs.length)
    (hlarge : 4000 < (inst.coveringSets e).card)
    (hncovB : ¬ inst.IsCovered (boughtCover pastAns) e)
    (hncovC : ¬ inst.IsCovered
      ((bqFold inst pastReqs pastAns (BQState.init I)).clean
        (degBucket (inst.coveringSets e).card)) e)
    (hqnil : (bqFold inst pastReqs pastAns (BQState.init I)).queues
      (degBucket (inst.coveringSets e).card) = []) :
    let σ := pastReqs ++ e :: futReqs
    let Astar := inst.optCover σ
    let st := bqFold inst pastReqs pastAns (BQState.init I)
    let A_orc := (bucketQueueAlg inst).step pastReqs e pastAns
      ((bucketQueueOracle inst).advice pastReqs e futReqs pastAns)
    (A_orc.card : ℝ) + bqPot inst Astar futReqs (bqStep inst st e A_orc) ≤
      bqPot inst Astar (e :: futReqs) st - 40411 := by
  intro σ Astar st A_orc
  set F := inst.coveringSets e
  set b := degBucket F.card
  have hbt : st.bought = boughtCover pastAns := by
    dsimp only [st]; rw [bqFold_bought_eq inst pastReqs pastAns _ hlen, BQState.init_bought]
    simp
  have hncovBt : ¬ inst.IsCovered st.bought e := by rwa [hbt]
  have hcovA : inst.IsCovered Astar e :=
    (inst.optCover_spec σ).1 e (List.mem_append_right pastReqs List.mem_cons_self)
  set i := hcovA.choose
  have hiA : i ∈ Astar := hcovA.choose_spec.1
  have hie : e ∈ inst.sets i := hcovA.choose_spec.2
  have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩
  have hi_notC : i ∉ st.clean b := fun hiC => hncovC ⟨i, hiC, hie⟩
  set batch := planBucketBatch inst Astar b (insert i (st.clean b)) futReqs 38
  have hbatch_len : batch.length = 38 :=
    length_planBucketBatch inst Astar b futReqs (insert i (st.clean b)) 38
  obtain ⟨hcode_lt, hA_eq⟩ :=
    bucketQueueAlg_step_oracle_waiting inst hmax pastReqs e futReqs pastAns hncovB hlarge hncovC
      hqnil
  have hA_orc : A_orc = encodeHalf F i ⟨packBase (2 ^ bucketWidth b) batch, hcode_lt⟩ := hA_eq
  have hspec := encodeHalf_spec F hiF ⟨packBase (2 ^ bucketWidth b) batch, hcode_lt⟩
  have hA_card : A_orc.card = 501 := by rw [hA_orc]; exact hspec.2.2.1
  have hi_memA : i ∈ A_orc := by rw [hA_orc]; exact hspec.2.1
  have hdecH : decodeHalf F A_orc = packBase (2 ^ bucketWidth b) batch := by
    rw [hA_orc]; exact hspec.2.2.2.1
  have hdecP : decodePivot F A_orc (by omega) = i := by
    rw [hA_orc]; exact hspec.2.2.2.2 (by omega)
  have hunpack : unpackBase (2 ^ bucketWidth b) 38 (decodeHalf F A_orc) = batch := by
    rw [hdecH]
    have hlt_all : ∀ x ∈ batch, x < 2 ^ bucketWidth b :=
      fun x hx => mem_planBucketBatch_lt inst hmax Astar b futReqs (insert i (st.clean b)) 38 x hx
    have hu := unpackBase_packBase (R := 2 ^ bucketWidth b) (Nat.pow_pos (by omega)) batch hlt_all
    rwa [hbatch_len] at hu
  set st' := bqStep inst st e A_orc
  have hst'_eq : st' = ⟨st.bought ∪ A_orc, Function.update st.clean b (insert i (st.clean b)),
      Function.update st.queues b batch⟩ := by
    dsimp only [st']
    rw [bqStep_waiting_501 inst st e A_orc hlarge hncovC hqnil hncovBt hA_card, hdecP, hunpack]
  have hgood_before : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b) := by
    rw [hqnil]; exact isGoodQueue_nil inst Astar b (e :: futReqs) (st.clean b)
  have hgood_after : IsGoodQueue inst Astar b futReqs (st'.clean b) (st'.queues b) := by
    rw [hst'_eq]; simp only [Function.update_self, IsGoodQueue, hbatch_len]
    exact ⟨le_rfl, rfl⟩
  have hother : ∀ b' : Fin 13, b' ≠ b →
      bucketPot inst Astar futReqs st' b' ≤ bucketPot inst Astar (e :: futReqs) st b' := by
    intro b' hb'
    refine bucketPot_other_le inst Astar e futReqs st st' b' (fun h => hb' h.2.1.symm)
      (by rw [hst'_eq]; simp [Function.update, hb'])
      (by rw [hst'_eq]; simp [Function.update, hb'])
      (by rw [hst'_eq]; exact Finset.subset_union_left)
  have hat : bucketPot inst Astar futReqs st' b ≤
      bucketPot inst Astar (e :: futReqs) st b - 40912 := by
    have hq_st : st.queues b = [] := hqnil
    rw [bucketPot_of_good hgood_after, bucketPot_of_good hgood_before, hst'_eq]
    simp only [Function.update_self, hq_st, List.length_nil, hbatch_len]
    have hA_dec : ((Astar \ insert i (st.clean b)).card : ℝ) + 1 ≤
        ((Astar \ st.clean b).card : ℝ) := by
      exact_mod_cast card_sdiff_insert_lt hiA hi_notC
    have hC_le : ((insert i (st.clean b) \ (st.bought ∪ A_orc)).card : ℝ) ≤
        ((st.clean b \ st.bought).card : ℝ) := by
      have h1 := card_insert_sdiff_of_mem (C := st.clean b)
        (Finset.mem_union_right st.bought hi_memA)
      exact_mod_cast h1.trans (card_sdiff_union_le (st.clean b) st.bought A_orc)
    push_cast; linarith
  have hsum := sum_le_of_update_at (bucketPot inst Astar (e :: futReqs) st)
    (bucketPot inst Astar futReqs st') b (-40912) hother (by linarith)
  have hbt_le : ((Astar \ st'.bought).card : ℝ) ≤ ((Astar \ st.bought).card : ℝ) := by
    rw [hst'_eq]; exact_mod_cast card_sdiff_union_le Astar st.bought A_orc
  change (A_orc.card : ℝ) + bqPot inst Astar futReqs st' ≤
    bqPot inst Astar (e :: futReqs) st - 40411
  unfold bqPot
  rw [hA_card]; push_cast; linarith

/-- Core potential bound: running `(bucketQueueAlg inst, bucketQueueOracle inst)` at `α = 1 / 40000`
from prefix `(pastReqs, pastAns)` on remaining requests `remReqs` has expected additive set-purchase
cost at most `ENNReal.ofReal (bqPot inst (inst.optCover (pastReqs ++ remReqs)) remReqs st)`. -/
private theorem bucketQueue_expectedAdditive_le [Fintype U] (inst : SetCoverInstance U I)
    (hmax : inst.maxDeg ≤ 2 ^ 60000) :
    ∀ (remReqs pastReqs : List U) (pastAns : List (Finset I)),
      pastAns.length = pastReqs.length →
      expectedAdditiveFrom
        (fun (_ : List U) (_ : U) (_ : List (Finset I)) (a : Finset I) => (a.card : ℝ≥0∞))
        (bucketQueueAlg inst).toPMF ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst))
        (1 / 40000) (by norm_num) (by norm_num) pastReqs remReqs pastAns ≤
      ENNReal.ofReal (bqPot inst (inst.optCover (pastReqs ++ remReqs)) remReqs
        (bqFold inst pastReqs pastAns (BQState.init I))) := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _
    simp
  | cons e futReqs ih =>
    intro pastReqs pastAns hlen
    set σ := pastReqs ++ e :: futReqs
    set Astar := inst.optCover σ
    set st := bqFold inst pastReqs pastAns (BQState.init I)
    set F := inst.coveringSets e
    have hbt : st.bought = boughtCover pastAns := by
      dsimp only [st]; rw [bqFold_bought_eq inst pastReqs pastAns _ hlen, BQState.init_bought]
      simp
    have hq_le : ∀ b, (st.queues b).length ≤ 38 :=
      bqFold_queue_length_le inst pastReqs pastAns (BQState.init I)
        (fun b => by rw [BQState.init_queues]; simp)
    have hcovA : inst.IsCovered Astar e :=
      (inst.optCover_spec σ).1 e (List.mem_append_right pastReqs List.mem_cons_self)
    have hst_next : ∀ a : Finset I,
        bqFold inst (pastReqs ++ [e]) (pastAns ++ [a]) (BQState.init I) = bqStep inst st e a :=
      fun a => bqFold_append_singleton inst pastReqs pastAns (BQState.init I) hlen e a
    have hq_next : ∀ a b, ((bqStep inst st e a).queues b).length ≤ 38 := fun a b => by
      rw [← hst_next a]
      exact bqFold_queue_length_le inst (pastReqs ++ [e]) (pastAns ++ [a])
        (BQState.init I) (fun b' => by rw [BQState.init_queues]; simp) b
    have hih_a : ∀ a : Finset I,
        (a.card : ℝ≥0∞) +
          expectedAdditiveFrom
            (fun (_ : List U) (_ : U) (_ : List (Finset I)) (a : Finset I) => (a.card : ℝ≥0∞))
            (bucketQueueAlg inst).toPMF ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst))
            (1 / 40000) (by norm_num) (by norm_num)
            (pastReqs ++ [e]) futReqs (pastAns ++ [a]) ≤
        ENNReal.ofReal ((a.card : ℝ) + bqPot inst Astar futReqs (bqStep inst st e a)) := by
      intro a
      have hrec := ih (pastReqs ++ [e]) (pastAns ++ [a]) (by simp [hlen])
      have hσeq : (pastReqs ++ [e]) ++ futReqs = σ := by simp [σ]
      rw [hσeq, hst_next a] at hrec
      calc (a.card : ℝ≥0∞) + _
          ≤ (a.card : ℝ≥0∞) + ENNReal.ofReal (bqPot inst Astar futReqs (bqStep inst st e a)) :=
            add_le_add le_rfl hrec
        _ = ENNReal.ofReal (a.card : ℝ) +
              ENNReal.ofReal (bqPot inst Astar futReqs (bqStep inst st e a)) := by
            rw [ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal ((a.card : ℝ) + bqPot inst Astar futReqs (bqStep inst st e a)) :=
            (ENNReal.ofReal_add (by positivity)
              (bqPot_nonneg inst Astar futReqs (bqStep inst st e a) (hq_next a))).symm
    rw [expectedAdditiveFrom_cons]
    have hclose_det :
        (∀ buf : Fin (bucketQueueAlg inst).bufLen → Bool,
          let a := (bucketQueueAlg inst).step pastReqs e pastAns buf
          (a.card : ℝ) + bqPot inst Astar futReqs (bqStep inst st e a) ≤
            bqPot inst Astar (e :: futReqs) st) →
        (∑' a, mixPMF (1 / 40000) (by norm_num) (by norm_num)
            (((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)).oracleStep
              pastReqs e futReqs pastAns)
            ((bucketQueueAlg inst).toPMF.randStep pastReqs e pastAns) a *
          ((a.card : ℝ≥0∞) + expectedAdditiveFrom
            (fun (_ : List U) (_ : U) (_ : List (Finset I)) (a : Finset I) => (a.card : ℝ≥0∞))
            (bucketQueueAlg inst).toPMF ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst))
            (1 / 40000) (by norm_num) (by norm_num)
            (pastReqs ++ [e]) futReqs (pastAns ++ [a]))) ≤
          ENNReal.ofReal (bqPot inst Astar (e :: futReqs) st) := by
      intro hdet
      refine tsum_pmf_mul_le_of_support _ fun a ha => ?_
      have hbuf : ∃ buf, (bucketQueueAlg inst).step pastReqs e pastAns buf = a := by
        rcases mem_support_mixPMF_subset ha with hO | hR
        · rw [BitBufferOracle.toPMF_oracleStep, PMF.support_pure, Set.mem_singleton_iff] at hO
          exact ⟨_, hO.symm⟩
        · exact (BitBufferRIAAlg.mem_support_toPMF_randStep _ _ _ _ _).mp hR
      rcases hbuf with ⟨buf, rfl⟩
      exact (hih_a _).trans (ENNReal.ofReal_le_ofReal (hdet buf))
    -- Case 1: small degree `|F| ≤ 4000`
    by_cases hlarge : 4000 < F.card
    swap
    · refine hclose_det fun buf => ?_
      set a := (bucketQueueAlg inst).step pastReqs e pastAns buf
      set st' := bqStep inst st e a
      change (a.card : ℝ) + bqPot inst Astar futReqs st' ≤ bqPot inst Astar (e :: futReqs) st
      have hst'_eq : st' = ⟨st.bought ∪ a, st.clean, st.queues⟩ :=
        bqStep_small inst st e a hlarge
      have hsum_le : (∑ b : Fin 13, bucketPot inst Astar futReqs st' b) ≤
          ∑ b : Fin 13, bucketPot inst Astar (e :: futReqs) st b :=
        Finset.sum_le_sum fun b _ =>
          bucketPot_other_le inst Astar e futReqs st st' b (fun h => hlarge h.1)
            (by rw [hst'_eq]) (by rw [hst'_eq]) (by rw [hst'_eq]; exact Finset.subset_union_left)
      by_cases hcovB : inst.IsCovered (boughtCover pastAns) e
      · have ha0 : a = ∅ := bucketQueueAlg_step_covered inst pastReqs e pastAns buf hcovB
        have hbt_le : ((Astar \ st'.bought).card : ℝ) ≤ ((Astar \ st.bought).card : ℝ) := by
          rw [hst'_eq]; exact_mod_cast card_sdiff_union_le Astar st.bought a
        unfold bqPot; rw [ha0]; simp only [Finset.card_empty, Nat.cast_zero]; linarith
      · have haF : a = F := bucketQueueAlg_step_small inst pastReqs e pastAns buf hcovB hlarge
        obtain ⟨i, hiA, hie⟩ := hcovA
        have hi_notB : i ∉ st.bought := fun h => hcovB (hbt ▸ ⟨i, h, hie⟩)
        have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩
        have hbt_dec : ((Astar \ st'.bought).card : ℝ) + 1 ≤ ((Astar \ st.bought).card : ℝ) := by
          rw [hst'_eq, haF]; exact_mod_cast card_sdiff_union_lt hiA hi_notB hiF
        have hF4000 : (F.card : ℝ) ≤ 4000 := by exact_mod_cast le_of_not_gt hlarge
        unfold bqPot; rw [haF]; linarith
    -- Now `4000 < F.card`; let `b := degBucket F.card`
    set b := degBucket F.card
    -- Case 2: already covered by `st.clean b`
    by_cases hcovC : inst.IsCovered (st.clean b) e
    · refine hclose_det fun buf => ?_
      set a := (bucketQueueAlg inst).step pastReqs e pastAns buf
      set st' := bqStep inst st e a
      change (a.card : ℝ) + bqPot inst Astar futReqs st' ≤ bqPot inst Astar (e :: futReqs) st
      have hst'_eq : st' = ⟨st.bought ∪ a, st.clean, st.queues⟩ :=
        bqStep_covered_clean inst st e a hlarge hcovC
      have hother : ∀ b' : Fin 13, b' ≠ b →
          bucketPot inst Astar futReqs st' b' ≤ bucketPot inst Astar (e :: futReqs) st b' :=
        fun b' hb' => bucketPot_other_le inst Astar e futReqs st st' b'
          (fun h => hb' h.2.1.symm) (by rw [hst'_eq]) (by rw [hst'_eq])
          (by rw [hst'_eq]; exact Finset.subset_union_left)
      have hbt_le : ((Astar \ st'.bought).card : ℝ) ≤ ((Astar \ st.bought).card : ℝ) := by
        rw [hst'_eq]; exact_mod_cast card_sdiff_union_le Astar st.bought a
      by_cases hcovB : inst.IsCovered (boughtCover pastAns) e
      · have ha0 : a = ∅ := bucketQueueAlg_step_covered inst pastReqs e pastAns buf hcovB
        have hat := bucketPot_other_le inst Astar e futReqs st st' b (fun h => h.2.2 hcovC)
          (by rw [hst'_eq]) (by rw [hst'_eq]) (by rw [hst'_eq]; exact Finset.subset_union_left)
        have hsum := sum_le_of_update_at (bucketPot inst Astar (e :: futReqs) st)
          (bucketPot inst Astar futReqs st') b 0 hother (by linarith)
        unfold bqPot; rw [ha0]; simp only [Finset.card_empty, Nat.cast_zero]; linarith
      · have ha_eq : a = {hcovC.choose} :=
          bucketQueueAlg_step_covered_clean inst pastReqs e pastAns buf hcovB hlarge hcovC
        have hiC : hcovC.choose ∈ st.clean b := hcovC.choose_spec.1
        have hi_notB : hcovC.choose ∉ st.bought :=
          fun h => hcovB (hbt ▸ ⟨hcovC.choose, h, hcovC.choose_spec.2⟩)
        have hat : bucketPot inst Astar futReqs st' b ≤
            bucketPot inst Astar (e :: futReqs) st b - 1 := by
          have hgood_iff : IsGoodQueue inst Astar b futReqs (st'.clean b) (st'.queues b) ↔
              IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b) := by
            rw [hst'_eq]; dsimp only; unfold IsGoodQueue
            rw [planBucketBatch_skip inst Astar b (st.clean b) e futReqs (fun h => h.2.2 hcovC)]
          have hdec : ((st.clean b \ (st.bought ∪ a)).card : ℝ) + 1 ≤
              ((st.clean b \ st.bought).card : ℝ) := by
            rw [ha_eq]
            exact_mod_cast card_sdiff_union_lt hiC hi_notB (Finset.mem_singleton_self _)
          by_cases hg : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b)
          · rw [bucketPot_of_good (hgood_iff.mpr hg), bucketPot_of_good hg, hst'_eq]; dsimp only
            linarith
          · rw [bucketPot_of_bad (fun h => hg (hgood_iff.mp h)), bucketPot_of_bad hg, hst'_eq]
            dsimp only; linarith
        have hsum := sum_le_of_update_at (bucketPot inst Astar (e :: futReqs) st)
          (bucketPot inst Astar futReqs st') b (-1) hother (by linarith)
        unfold bqPot; rw [ha_eq, Finset.card_singleton, Nat.cast_one]; linarith
    -- Case 3: `st.queues b = head :: rest` (nonempty queue pop)
    cases hq : st.queues b with
    | cons head rest =>
      refine hclose_det fun buf => ?_
      set a := (bucketQueueAlg inst).step pastReqs e pastAns buf
      set st' := bqStep inst st e a
      change (a.card : ℝ) + bqPot inst Astar futReqs st' ≤ bqPot inst Astar (e :: futReqs) st
      set i := (finsetOrd F ⟨head % F.card, Nat.mod_lt _ (by omega)⟩).val
      have hst'_eq : st' = ⟨st.bought ∪ a, Function.update st.clean b (insert i (st.clean b)),
          Function.update st.queues b rest⟩ :=
        bqStep_pop inst st e a hlarge hcovC hq
      have hother : ∀ b' : Fin 13, b' ≠ b →
          bucketPot inst Astar futReqs st' b' ≤ bucketPot inst Astar (e :: futReqs) st b' := by
        intro b' hb'
        refine bucketPot_other_le inst Astar e futReqs st st' b' (fun h => hb' h.2.1.symm)
          (by rw [hst'_eq]; simp [Function.update, hb'])
          (by rw [hst'_eq]; simp [Function.update, hb'])
          (by rw [hst'_eq]; exact Finset.subset_union_left)
      have hbt_le : ((Astar \ st'.bought).card : ℝ) ≤ ((Astar \ st.bought).card : ℝ) := by
        rw [hst'_eq]; exact_mod_cast card_sdiff_union_le Astar st.bought a
      have hcost_debt : (a.card : ℝ) + ((insert i (st.clean b) \ (st.bought ∪ a)).card : ℝ) ≤
          ((st.clean b \ st.bought).card : ℝ) + 1 := by
        by_cases hcovB : inst.IsCovered (boughtCover pastAns) e
        · have ha0 : a = ∅ := bucketQueueAlg_step_covered inst pastReqs e pastAns buf hcovB
          rw [ha0, Finset.card_empty, Nat.cast_zero, zero_add, Finset.union_empty]
          exact_mod_cast card_insert_sdiff_le (st.clean b) st.bought i
        · have ha1 : a = {i} :=
            bucketQueueAlg_step_pop inst pastReqs e pastAns buf hcovB hlarge hcovC hq
          rw [ha1, Finset.card_singleton, Nat.cast_one]
          have h1 := card_insert_sdiff_of_mem (C := st.clean b)
            (Finset.mem_union_right st.bought (Finset.mem_singleton_self i))
          have hle : ((insert i (st.clean b) \ (st.bought ∪ {i})).card : ℝ) ≤
              ((st.clean b \ st.bought).card : ℝ) := by
            exact_mod_cast h1.trans (card_sdiff_union_le (st.clean b) st.bought {i})
          linarith
      have hat : (a.card : ℝ) + bucketPot inst Astar futReqs st' b ≤
          bucketPot inst Astar (e :: futReqs) st b := by
        by_cases hgood : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b)
        · have hgood_cons : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (head :: rest) :=
            hq ▸ hgood
          have hplan := planBucketBatch_hit inst Astar b (st.clean b) e futReqs rest.length
            ⟨hlarge, rfl, hcovC⟩ hcovA
          have hEq := hgood_cons.2
          rw [List.length_cons, hplan] at hEq
          rcases List.cons.inj hEq with ⟨hhead_eq, hrest_eq⟩
          have hiF : hcovA.choose ∈ F :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcovA.choose_spec.2⟩
          have hi_eq : i = hcovA.choose := by
            dsimp only [i]
            have hpos_lt : ((finsetOrd F).symm ⟨hcovA.choose, hiF⟩).val < F.card :=
              ((finsetOrd F).symm ⟨hcovA.choose, hiF⟩).isLt
            have hmod : head % F.card = ((finsetOrd F).symm ⟨hcovA.choose, hiF⟩).val := by
              rw [hhead_eq, Nat.mod_eq_of_lt hpos_lt]
            have hfin : (⟨head % F.card, Nat.mod_lt _ (by omega)⟩ : Fin F.card) =
                (finsetOrd F).symm ⟨hcovA.choose, hiF⟩ := Fin.ext hmod
            rw [hfin]
            exact congrArg Subtype.val ((finsetOrd F).apply_symm_apply ⟨hcovA.choose, hiF⟩)
          have hgood' : IsGoodQueue inst Astar b futReqs (st'.clean b) (st'.queues b) := by
            rw [hst'_eq]; simp only [Function.update_self, hi_eq]
            exact ⟨Nat.le_of_succ_le (by simpa using hgood_cons.1), hrest_eq⟩
          have hiA : i ∈ Astar := hi_eq ▸ hcovA.choose_spec.1
          have hi_notC : i ∉ st.clean b := fun hiC => hcovC ⟨i, hiC, hi_eq ▸ hcovA.choose_spec.2⟩
          have hA_dec : ((Astar \ insert i (st.clean b)).card : ℝ) + 1 ≤
              ((Astar \ st.clean b).card : ℝ) := by
            exact_mod_cast card_sdiff_insert_lt hiA hi_notC
          rw [bucketPot_of_good hgood', bucketPot_of_good hgood, hst'_eq]
          simp only [Function.update_self, hq, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
        · have hA_le : ((Astar \ insert i (st.clean b)).card : ℝ) ≤
              ((Astar \ st.clean b).card : ℝ) := by
            exact_mod_cast card_sdiff_insert_le Astar (st.clean b) i
          have hle' := bucketPot_le_bad inst Astar futReqs st' b
          conv_rhs at hle' => rw [hst'_eq]; simp only [Function.update_self]
          rw [bucketPot_of_bad hgood, hq, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      have hsum := sum_le_of_update_at (bucketPot inst Astar (e :: futReqs) st)
        (bucketPot inst Astar futReqs st') b (-(a.card : ℝ)) hother (by linarith)
      unfold bqPot; linarith
    | nil =>
      -- Case 4a: `st.queues b = []` AND already covered by `boughtCover pastAns`
      by_cases hcovB : inst.IsCovered (boughtCover pastAns) e
      · refine hclose_det fun buf => ?_
        set a := (bucketQueueAlg inst).step pastReqs e pastAns buf
        have ha0 : a = ∅ := bucketQueueAlg_step_covered inst pastReqs e pastAns buf hcovB
        have hcovBt : inst.IsCovered st.bought e := hbt ▸ hcovB
        set st' := bqStep inst st e a
        change (a.card : ℝ) + bqPot inst Astar futReqs st' ≤ bqPot inst Astar (e :: futReqs) st
        have hst'_eq : st' = st := by
          dsimp only [st']
          rw [bqStep_nil_covered inst st e a hlarge hcovC hq hcovBt, ha0, Finset.union_empty]
        have hother : ∀ b' : Fin 13, b' ≠ b →
            bucketPot inst Astar futReqs st' b' ≤ bucketPot inst Astar (e :: futReqs) st b' :=
          fun b' hb' => bucketPot_other_le inst Astar e futReqs st st' b'
            (fun h => hb' h.2.1.symm) (by rw [hst'_eq]) (by rw [hst'_eq]) (by rw [hst'_eq])
        have hat : bucketPot inst Astar futReqs st' b ≤
            bucketPot inst Astar (e :: futReqs) st b := by
          have hg1 : IsGoodQueue inst Astar b futReqs (st'.clean b) (st'.queues b) := by
            rw [hst'_eq, hq]; exact isGoodQueue_nil inst Astar b futReqs (st.clean b)
          have hg2 : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b) := by
            rw [hq]; exact isGoodQueue_nil inst Astar b (e :: futReqs) (st.clean b)
          rw [bucketPot_of_good hg1, bucketPot_of_good hg2, hst'_eq]
        have hsum := sum_le_of_update_at (bucketPot inst Astar (e :: futReqs) st)
          (bucketPot inst Astar futReqs st') b 0 hother (by linarith)
        have hbt_eq : st'.bought = st.bought := by rw [hst'_eq]
        unfold bqPot; rw [ha0, hbt_eq]; simp only [Finset.card_empty, Nat.cast_zero]; linarith
      · -- Case 4b: WAITING ROUND (`4000 < F.card`, uncovered by `bought` & `clean b`, `Q b = []`)
        have hncovBt : ¬ inst.IsCovered st.bought e := by rwa [hbt]
        set Φ₀ : ℝ := bqPot inst Astar (e :: futReqs) st
        have hΦ₀_ge : 40411 ≤ Φ₀ := by
          have hb_ge : 40950 ≤ bucketPot inst Astar (e :: futReqs) st b := by
            have hg : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b) := by
              rw [hq]; exact isGoodQueue_nil inst Astar b (e :: futReqs) (st.clean b)
            rw [bucketPot_of_good hg, hq, List.length_nil, Nat.cast_zero, mul_zero, sub_zero]
            have h1 : (0 : ℝ) ≤ 1050 * ((Astar \ st.clean b).card : ℝ) := by positivity
            have h2 : (0 : ℝ) ≤ ((st.clean b \ st.bought).card : ℝ) := by positivity
            linarith
          have hrest_ge : (0 : ℝ) ≤ ∑ b' ∈ Finset.univ.erase b,
              bucketPot inst Astar (e :: futReqs) st b' :=
            Finset.sum_nonneg fun b' _ =>
              bucketPot_nonneg inst Astar (e :: futReqs) st b' (hq_le b')
          have hsum_ge : 40950 ≤ ∑ b' : Fin 13, bucketPot inst Astar (e :: futReqs) st b' := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]; linarith
          have hfirst_ge : (0 : ℝ) ≤ 4000 * ((Astar \ st.bought).card : ℝ) := by positivity
          dsimp only [Φ₀, bqPot]; linarith
        simp_rw [mixPMF_apply, add_mul, mul_assoc]
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        have horc_bound :
            (∑' a, (((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)).oracleStep
                pastReqs e futReqs pastAns) a *
              ((a.card : ℝ≥0∞) + expectedAdditiveFrom
                (fun (_ : List U) (_ : U) (_ : List (Finset I)) (a : Finset I) => (a.card : ℝ≥0∞))
                (bucketQueueAlg inst).toPMF ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst))
                (1 / 40000) (by norm_num) (by norm_num)
                (pastReqs ++ [e]) futReqs (pastAns ++ [a]))) ≤
            ENNReal.ofReal (Φ₀ - 40411) := by
          refine tsum_pmf_mul_le_of_support _ fun a ha => ?_
          rw [BitBufferOracle.toPMF_oracleStep, PMF.support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact (hih_a _).trans (ENNReal.ofReal_le_ofReal
            (bucketQueue_oracle_waiting_delta inst hmax pastReqs e futReqs pastAns hlen hlarge
              hcovB hcovC hq))
        have hrand_buf : ∀ buf : Fin (24 + payLen inst) → Bool,
            let a := (bucketQueueAlg inst).step pastReqs e pastAns buf
            (a.card : ℝ) + bqPot inst Astar futReqs (bqStep inst st e a) ≤
              if (splitBuf (payLen inst) buf).1 = fun _ => true then Φ₀ + 539 else Φ₀ + 1 := by
          intro buf
          set a := (bucketQueueAlg inst).step pastReqs e pastAns buf
          set st' := bqStep inst st e a
          change (a.card : ℝ) + bqPot inst Astar futReqs st' ≤ _
          by_cases hmag : (splitBuf (payLen inst) buf).1 = fun _ => true
          · simp only [hmag, ↓reduceIte]
            set v := (tailEquiv (payLen inst) (splitBuf (payLen inst) buf).2).val
            set idx : Fin F.card := ⟨v % F.card, Nat.mod_lt _ (by omega)⟩
            set code : Fin (Nat.choose (F.card / 2) 500) :=
              ⟨(v / F.card) % Nat.choose (F.card / 2) 500,
                Nat.mod_lt _ (Nat.choose_pos (by omega))⟩
            have ha_eq : a = encodeHalf F (finsetOrd F idx).val code :=
              bucketQueueAlg_step_waiting_magic inst pastReqs e pastAns buf hcovB hlarge hcovC
                hq hmag
            have hspec := encodeHalf_spec F (finsetOrd F idx).2 code
            have ha_card : a.card = 501 := by rw [ha_eq]; exact hspec.2.2.1
            have hpiv_memA : (finsetOrd F idx).val ∈ a := by rw [ha_eq]; exact hspec.2.1
            have hdecP : decodePivot F a (by omega) = (finsetOrd F idx).val := by
              rw [ha_eq]; exact hspec.2.2.2.2 (by omega)
            set q' := unpackBase (2 ^ bucketWidth b) 38 (decodeHalf F a)
            have hq'_len : q'.length = 38 := length_unpackBase _ 38 _
            have hst'_eq : st' = ⟨st.bought ∪ a,
                Function.update st.clean b (insert (finsetOrd F idx).val (st.clean b)),
                Function.update st.queues b q'⟩ := by
              dsimp only [st']
              rw [bqStep_waiting_501 inst st e a hlarge hcovC hq hncovBt ha_card, hdecP]
            have hother : ∀ b' : Fin 13, b' ≠ b →
                bucketPot inst Astar futReqs st' b' ≤ bucketPot inst Astar (e :: futReqs) st b' :=
              fun b' hb' => bucketPot_other_le inst Astar e futReqs st st' b'
                (fun h => hb' h.2.1.symm)
                (by rw [hst'_eq]; simp [Function.update, hb'])
                (by rw [hst'_eq]; simp [Function.update, hb'])
                (by rw [hst'_eq]; exact Finset.subset_union_left)
            have hat : bucketPot inst Astar futReqs st' b ≤
                bucketPot inst Astar (e :: futReqs) st b + 38 := by
              have hg0 : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b) := by
                rw [hq]; exact isGoodQueue_nil inst Astar b (e :: futReqs) (st.clean b)
              have hle' := bucketPot_le_bad inst Astar futReqs st' b
              conv_rhs at hle' => rw [hst'_eq]; simp only [Function.update_self, hq'_len]
              rw [bucketPot_of_good hg0, hq, List.length_nil]
              have hA_le : ((Astar \ insert (finsetOrd F idx).val (st.clean b)).card : ℝ) ≤
                  ((Astar \ st.clean b).card : ℝ) := by
                exact_mod_cast card_sdiff_insert_le Astar (st.clean b) _
              have hC_le : ((insert (finsetOrd F idx).val (st.clean b) \
                    (st.bought ∪ a)).card : ℝ) ≤ ((st.clean b \ st.bought).card : ℝ) := by
                have h1 := card_insert_sdiff_of_mem (C := st.clean b)
                  (Finset.mem_union_right st.bought hpiv_memA)
                exact_mod_cast h1.trans (card_sdiff_union_le (st.clean b) st.bought a)
              push_cast at hle' ⊢; linarith
            have hsum := sum_le_of_update_at (bucketPot inst Astar (e :: futReqs) st)
              (bucketPot inst Astar futReqs st') b 38 hother hat
            have hbt_le : ((Astar \ st'.bought).card : ℝ) ≤ ((Astar \ st.bought).card : ℝ) := by
              rw [hst'_eq]; exact_mod_cast card_sdiff_union_le Astar st.bought a
            dsimp only [Φ₀, bqPot]; rw [ha_card]; push_cast; linarith
          · simp only [hmag, ↓reduceIte]
            have ha_eq : a = {(finsetOrd F ⟨0, by omega⟩).val} :=
              bucketQueueAlg_step_waiting_nonmagic inst pastReqs e pastAns buf hcovB hlarge hcovC
                hq hmag
            have ha_card : a.card = 1 := by rw [ha_eq, Finset.card_singleton]
            have hne501 : a.card ≠ 501 := by omega
            have hst'_eq : st' = ⟨st.bought ∪ a, st.clean, st.queues⟩ :=
              bqStep_waiting_ne501 inst st e a hlarge hcovC hq hncovBt hne501
            have hother : ∀ b' : Fin 13, b' ≠ b →
                bucketPot inst Astar futReqs st' b' ≤ bucketPot inst Astar (e :: futReqs) st b' :=
              fun b' hb' => bucketPot_other_le inst Astar e futReqs st st' b'
                (fun h => hb' h.2.1.symm) (by rw [hst'_eq]) (by rw [hst'_eq])
                (by rw [hst'_eq]; exact Finset.subset_union_left)
            have hat : bucketPot inst Astar futReqs st' b ≤
                bucketPot inst Astar (e :: futReqs) st b := by
              have hg0 : IsGoodQueue inst Astar b (e :: futReqs) (st.clean b) (st.queues b) := by
                rw [hq]; exact isGoodQueue_nil inst Astar b (e :: futReqs) (st.clean b)
              have hg1 : IsGoodQueue inst Astar b futReqs (st'.clean b) (st'.queues b) := by
                rw [hst'_eq, hq]; exact isGoodQueue_nil inst Astar b futReqs (st.clean b)
              rw [bucketPot_of_good hg1, bucketPot_of_good hg0, hst'_eq]; dsimp only
              have hC_le : ((st.clean b \ (st.bought ∪ a)).card : ℝ) ≤
                  ((st.clean b \ st.bought).card : ℝ) := by
                exact_mod_cast card_sdiff_union_le (st.clean b) st.bought a
              linarith
            have hsum := sum_le_of_update_at (bucketPot inst Astar (e :: futReqs) st)
              (bucketPot inst Astar futReqs st') b 0 hother (by linarith)
            have hbt_le : ((Astar \ st'.bought).card : ℝ) ≤ ((Astar \ st.bought).card : ℝ) := by
              rw [hst'_eq]; exact_mod_cast card_sdiff_union_le Astar st.bought a
            dsimp only [Φ₀, bqPot]; rw [ha_card, Nat.cast_one]; linarith
        have hrand_bound :
            (∑' a, ((bucketQueueAlg inst).toPMF.randStep pastReqs e pastAns) a *
              ((a.card : ℝ≥0∞) + expectedAdditiveFrom
                (fun (_ : List U) (_ : U) (_ : List (Finset I)) (a : Finset I) => (a.card : ℝ≥0∞))
                (bucketQueueAlg inst).toPMF ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst))
                (1 / 40000) (by norm_num) (by norm_num)
                (pastReqs ++ [e]) futReqs (pastAns ++ [a]))) ≤
            ENNReal.ofReal (Φ₀ + 1 + 538 / (2 ^ 24 : ℝ)) := by
          rw [BitBufferRIAAlg.tsum_toPMF_randStep_mul]
          set p := payLen inst
          have hsum_real : (∑ buf : Fin (24 + p) → Bool,
                if (splitBuf p buf).1 = fun _ => true then Φ₀ + 539 else Φ₀ + 1) =
              ((2 ^ (24 + p) : ℕ) : ℝ) * (Φ₀ + 1 + 538 / (2 ^ 24 : ℝ)) := by
            rw [← Equiv.sum_comp (splitBuf p).symm, Fintype.sum_prod_type]
            simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
            have hhead_sum : (∑ h : Fin 24 → Bool,
                  if h = fun _ => true then Φ₀ + 539 else Φ₀ + 1) =
                (2 ^ 24 : ℝ) * (Φ₀ + 1 + 538 / (2 ^ 24 : ℝ)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin 24 => true))]
              simp only [↓reduceIte]
              have hrest : (∑ h ∈ Finset.univ.erase (fun _ : Fin 24 => true),
                    if h = fun _ => true then Φ₀ + 539 else Φ₀ + 1) =
                  ((2 ^ 24 - 1 : ℕ) : ℝ) * (Φ₀ + 1) := by
                have hcongr : (∑ h ∈ Finset.univ.erase (fun _ : Fin 24 => true),
                      if h = fun _ => true then Φ₀ + 539 else Φ₀ + 1) =
                    ∑ _h ∈ Finset.univ.erase (fun _ : Fin 24 => true), (Φ₀ + 1) :=
                  Finset.sum_congr rfl fun h hh => by simp [Finset.ne_of_mem_erase hh]
                rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
                  nsmul_eq_mul]
              rw [hrest]; norm_num; ring
            rw [hhead_sum, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
            ring
          have hnn_buf : ∀ buf : Fin (24 + p) → Bool,
              0 ≤ if (splitBuf p buf).1 = fun _ => true then Φ₀ + 539 else Φ₀ + 1 := fun buf => by
            split_ifs <;> linarith
          calc ((2 ^ (24 + p) : ℕ) : ℝ≥0∞)⁻¹ *
                ∑ buf : Fin (24 + p) → Bool,
                  ((((bucketQueueAlg inst).step pastReqs e pastAns buf).card : ℝ≥0∞) +
                    expectedAdditiveFrom _ _ _ _ _ _ _ _ _)
              ≤ ((2 ^ (24 + p) : ℕ) : ℝ≥0∞)⁻¹ *
                  ∑ buf : Fin (24 + p) → Bool,
                    ENNReal.ofReal (if (splitBuf p buf).1 = fun _ => true then Φ₀ + 539
                      else Φ₀ + 1) := by
                refine mul_le_mul_right (Finset.sum_le_sum fun buf _ => ?_) _
                exact (hih_a _).trans (ENNReal.ofReal_le_ofReal (hrand_buf buf))
            _ = ((2 ^ (24 + p) : ℕ) : ℝ≥0∞)⁻¹ *
                  ENNReal.ofReal (∑ buf : Fin (24 + p) → Bool,
                    if (splitBuf p buf).1 = fun _ => true then Φ₀ + 539 else Φ₀ + 1) := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun buf _ => hnn_buf buf)]
            _ = ((2 ^ (24 + p) : ℕ) : ℝ≥0∞)⁻¹ *
                  (((2 ^ (24 + p) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Φ₀ + 1 + 538 / (2 ^ 24 : ℝ))) := by
                rw [hsum_real, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
            _ = ENNReal.ofReal (Φ₀ + 1 + 538 / (2 ^ 24 : ℝ)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
                  one_mul]
        calc ENNReal.ofReal (1 / 40000) * _ + ENNReal.ofReal (1 - 1 / 40000) * _
            ≤ ENNReal.ofReal (1 / 40000) * ENNReal.ofReal (Φ₀ - 40411) +
                ENNReal.ofReal (1 - 1 / 40000) * ENNReal.ofReal (Φ₀ + 1 + 538 / (2 ^ 24 : ℝ)) :=
              add_le_add (mul_le_mul_right horc_bound _) (mul_le_mul_right hrand_bound _)
          _ = ENNReal.ofReal ((1 / 40000) * (Φ₀ - 40411) +
                (1 - 1 / 40000) * (Φ₀ + 1 + 538 / (2 ^ 24 : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (by linarith))
                  (mul_nonneg (by norm_num) (by linarith))]
          _ ≤ ENNReal.ofReal Φ₀ := ENNReal.ofReal_le_ofReal (by
              have hconst : (1 / 40000 : ℝ) * (-40411) +
                  (1 - 1 / 40000 : ℝ) * (1 + 538 / (2 ^ 24 : ℝ)) ≤ 0 := by norm_num
              linarith)

/-- **Uniform competitiveness of `bucketQueueAlg` + `bucketQueueOracle`**: for **every** finite set
cover instance `inst` with `inst.maxDeg ≤ 2 ^ 60000` and **every** request sequence `σ`,
`expectedCost (setCoverGame inst) ... (1 / 40000) σ ≤ 17650 * optCost σ + 532350`. -/
theorem bucketQueue_competitive [Fintype U] (inst : SetCoverInstance U I)
    (hmax : inst.maxDeg ≤ 2 ^ 60000) (σ : List U) :
    expectedCost (setCoverGame inst) (bucketQueueAlg inst).toPMF
      ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)) (1 / 40000)
      (by norm_num) (by norm_num) σ ≤
      17650 * (setCoverGame inst).optCost σ + 532350 := by
  rw [expectedCost_eq_tsum, setCoverGame_optCost_eq]
  set stepCost : List U → U → List (Finset I) → Finset I → ℝ≥0∞ := fun _ _ _ a => (a.card : ℝ≥0∞)
  calc (∑' ans, runDist (bucketQueueAlg inst).toPMF
          ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)) (1 / 40000)
          (by norm_num) (by norm_num) σ ans * (setCoverGame inst).cost σ ans)
      ≤ ∑' ans, runDist (bucketQueueAlg inst).toPMF
          ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)) (1 / 40000)
          (by norm_num) (by norm_num) σ ans * additiveCostFrom stepCost [] [] σ ans := by
        refine tsum_pmf_mul_le_tsum_of_support _ fun ans hans => ?_
        have hlen := length_mem_support_runDist (bucketQueueAlg inst).toPMF
          ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)) (1 / 40000)
          (by norm_num) (by norm_num) σ hans
        have hfeas : inst.IsFeasibleCover σ (boughtCover ans) := by
          rw [runDist_eq_runFrom] at hans
          simpa using bucketQueue_runFrom_feasible inst (by norm_num) (by norm_num) σ [] []
            (inst.isFeasibleCover_nil _) ans hans
        rw [setCoverGame_cost_of_feasible inst hlen hfeas]
        exact card_boughtCover_le_additive σ ans [] [] hlen
    _ = expectedAdditiveFrom stepCost (bucketQueueAlg inst).toPMF
          ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)) (1 / 40000)
          (by norm_num) (by norm_num) [] σ [] := by
        rw [runDist_eq_runFrom]
        have h := tsum_runFrom_additiveCost stepCost (bucketQueueAlg inst).toPMF
          ((bucketQueueOracle inst).toPMF (bucketQueueAlg inst)) (1 / 40000)
          (by norm_num) (by norm_num) [] σ [] rfl
        simpa using h
    _ ≤ ENNReal.ofReal (bqPot inst (inst.optCover σ) σ (BQState.init I)) := by
        have h := bucketQueue_expectedAdditive_le inst hmax σ [] [] rfl
        simpa [bqFold_nil] using h
    _ = 17650 * ((inst.optCover σ).card : ℝ≥0∞) + 532350 := by
        rw [bqPot_init, ENNReal.ofReal_add (by positivity) (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

end PotentialAnalysis

/-- **Case-2 Refutation of `thm:lb_setcover` (`main.tex:872-876`) and
`intro-theorem:set-cover-lower-bound` (`main.tex:344-351`)**: under the literal Section 2
randomness-oblivious bit-buffer model with an omniscient oracle, the claimed universal lower bound
`c ≥ min ((1 / 2) * Real.log d) (1 / (2 * α))` for lazy online set cover algorithms with RIA is
**FALSE**.

Specifically, at maximum element degree `d = 2 ^ 60000` and infusion parameter `α = 1 / 40000`,
where `min ((1 / 2) * Real.log d) (1 / (2 * α)) = 20000`, the lazy bit-buffer algorithm
`bucketQueueAlg` with omniscient oracle `bucketQueueOracle` achieves competitive ratio
`c = 17650 < 20000` (with uniform finite additive constant `b = 532350`) across **every** finite
set cover instance of maximum element degree `≤ d`. -/
theorem not_setCover_lower_bound :
    ¬ (∀ (d : ℕ) (_hd : 1 ≤ d) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (c b : ℝ≥0∞),
        b ≠ ⊤ →
        (∀ (U I : Type) [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]
          (inst : SetCoverInstance U I), inst.maxDeg ≤ d →
          ∃ (A : BitBufferRIAAlg U (Finset I)) (O : BitBufferOracle U (Finset I) A.bufLen),
            IsLazySetCoverRIA inst A.toPMF (O.toPMF A) ∧
            ∀ σ, expectedCost (setCoverGame inst) A.toPMF (O.toPMF A) α hα0 hα1 σ ≤
              c * (setCoverGame inst).optCost σ + b) →
        min (ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (d : ℝ)))
          (1 / (2 * ENNReal.ofReal α)) ≤ c) := by
  intro hclaim
  have h1le : 1 ≤ 2 ^ 60000 := one_le_pow₀ (show (1 : ℕ) ≤ 2 by decide)
  have hge := hclaim (2 ^ 60000) h1le
    (1 / 40000) (by norm_num) (by norm_num) 17650 532350 (by norm_num)
    (fun U I _ _ _ _ inst hmax =>
      ⟨bucketQueueAlg inst, bucketQueueOracle inst,
        isLazySetCoverRIA_bucketQueue inst, bucketQueue_competitive inst hmax⟩)
  have hlog_ge : (20000 : ℝ) ≤ (1 / 2 : ℝ) * Real.log ((2 ^ 60000 : ℕ) : ℝ) := by
    have hln2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    linarith
  have h1 : (20000 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((2 ^ 60000 : ℕ) : ℝ)) := by
    calc (20000 : ℝ≥0∞) = ENNReal.ofReal 20000 := by rw [ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hlog_ge
  have h2 : (20000 : ℝ≥0∞) ≤ 1 / (2 * ENNReal.ofReal (1 / 40000 : ℝ)) := by
    have heq : 2 * ENNReal.ofReal (1 / 40000 : ℝ) = (20000 : ℝ≥0∞)⁻¹ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by rw [ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num),
        show (2 : ℝ) * (1 / 40000 : ℝ) = (20000 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [heq, one_div, inv_inv]
  have h20000 : (20000 : ℝ≥0∞) ≤ 17650 := (le_min h1 h2).trans hge
  have hlt : (17650 : ℝ≥0∞) < 20000 := by norm_num
  exact not_lt_of_ge h20000 hlt

/-- Non-vacuity witness for `not_setCover_lower_bound`: on a concrete 2-element, 2-set instance
with `maxDeg ≤ 2 ^ 60000`, `bucketQueueAlg` and `bucketQueueOracle` jointly satisfy laziness and
`(17650, 532350)`-competitiveness at `α = 1 / 40000`. -/
theorem setCover_lowerBound_refutation_nonvacuous :
    ∃ (inst : SetCoverInstance (Fin 2) (Fin 2))
      (A : BitBufferRIAAlg (Fin 2) (Finset (Fin 2)))
      (O : BitBufferOracle (Fin 2) (Finset (Fin 2)) A.bufLen),
      inst.maxDeg ≤ 2 ^ 60000 ∧
      IsLazySetCoverRIA inst A.toPMF (O.toPMF A) ∧
      ∀ σ, expectedCost (setCoverGame inst) A.toPMF (O.toPMF A) (1 / 40000)
        (by norm_num) (by norm_num) σ ≤
        17650 * (setCoverGame inst).optCost σ + 532350 := by
  let inst : SetCoverInstance (Fin 2) (Fin 2) :=
    { sets := fun i => {i}
      covers_all := fun e => ⟨e, Finset.mem_singleton_self e⟩ }
  have hmax : inst.maxDeg ≤ 2 ^ 60000 := by
    have hle : inst.maxDeg ≤ 2 := by
      rw [inst.maxDeg_le_iff]
      intro e
      exact (Finset.card_le_univ _).trans (by simp)
    have hpow : 2 ≤ 2 ^ 60000 :=
      (pow_one 2).symm.trans_le
        (pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by decide) (show 1 ≤ 60000 by decide))
    exact hle.trans hpow
  exact ⟨inst, bucketQueueAlg inst, bucketQueueOracle inst, hmax,
    isLazySetCoverRIA_bucketQueue inst, bucketQueue_competitive inst hmax⟩

end SetCoverLowerBoundRefutation

end Papers.arxiv_2302_05366
