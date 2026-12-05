module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, Tan D. Tran, Dung T. K. Ha,
   My T. Thai, "Linear Query Approximation Algorithms for Non-monotone Submodular Maximization
   under Knapsack Constraint", arXiv:2305.10292, https://arxiv.org/abs/2305.10292. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10292.RLA

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample Infrastructure for the Case-2 Refutation of Theorem 4 (`RLA`)

This module defines the directed-star-cut submodular objective `starCut`, exact binomial `PMF`
moments and Chebyshev concentration bounds, the explicit finite counterexample instance
`(cexF, cexCost, 1, cexList)`, its exact global optimal value `optValue_cex`, and the Phase 1
tail decomposition used in `Papers.arxiv_2305_10292.RLARefutation`.

## Main definitions

* `Papers.arxiv_2305_10292.starCut`: non-monotone directed-star-cut submodular objective.
* `Papers.arxiv_2305_10292.binomSumPMF`: exact binomial sum distribution over `ℕ`.
* `Papers.arxiv_2305_10292.RLACexElem`, `Papers.arxiv_2305_10292.cexList`,
  `Papers.arxiv_2305_10292.cexCost`, `Papers.arxiv_2305_10292.cexF`,
  `Papers.arxiv_2305_10292.cexOptSet`: explicit finite counterexample instance.
* `Papers.arxiv_2305_10292.rlaTailPMF`: Phase 1 tail distribution starting at iteration `start`.

## Main results

* `Papers.arxiv_2305_10292.isSubmodular_starCut`: submodularity of `starCut` for nonnegative `w`.
* `Papers.arxiv_2305_10292.chebyshev_binomSumPMF`: exact Chebyshev inequality for `binomSumPMF`.
* `Papers.arxiv_2305_10292.optValue_cex`: exact optimal value `(187 / 100) * 2000000`.
-/

public section

open Cslib.Algorithms.Lean.Submodular
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2305_10292

/-! ## Directed star-cut submodular objective -/

/-- Non-monotone directed-star-cut objective: `f(S) = w(k₀)` whenever `k₀ ∈ S`, and
`f(S) = ∑ e ∈ S, w(e)` whenever `k₀ ∉ S`. -/
def starCut {α : Type*} [DecidableEq α] (k0 : α) (w : α → ℝ) (S : Finset α) : ℝ :=
  if k0 ∈ S then w k0 else ∑ e ∈ S, w e

theorem starCut_eq {α : Type*} [DecidableEq α] (k0 : α) (w : α → ℝ) (S : Finset α) :
    starCut k0 w S = if k0 ∈ S then w k0 else ∑ e ∈ S, w e := by rfl

theorem starCut_empty {α : Type*} [DecidableEq α] (k0 : α) (w : α → ℝ) :
    starCut k0 w ∅ = 0 := by
  simp [starCut]

theorem starCut_nonneg {α : Type*} [DecidableEq α] (k0 : α) {w : α → ℝ}
    (hw : ∀ e, 0 ≤ w e) (S : Finset α) :
    0 ≤ starCut k0 w S := by
  unfold starCut
  split_ifs
  · exact hw k0
  · exact Finset.sum_nonneg fun e _ => hw e

theorem starCut_singleton {α : Type*} [DecidableEq α] (k0 : α) (w : α → ℝ) (e : α) :
    starCut k0 w {e} = w e := by
  unfold starCut
  by_cases h : k0 = e
  · subst h; simp
  · simp [h]

theorem isSubmodular_starCut {α : Type*} [DecidableEq α] (k0 : α) {w : α → ℝ}
    (hw : ∀ e, 0 ≤ w e) :
    IsSubmodular (starCut k0 w) := by
  intro A B
  unfold starCut
  by_cases hA : k0 ∈ A <;> by_cases hB : k0 ∈ B
  · simp [hA, hB]
  · have hU : k0 ∈ A ∪ B := Finset.mem_union_left B hA
    have hI : k0 ∉ A ∩ B := fun h => hB (Finset.mem_inter.mp h).2
    simp only [hA, hB, hU, hI, ↓reduceIte]
    have hle : ∑ e ∈ A ∩ B, w e ≤ ∑ e ∈ B, w e :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun e _ _ => hw e
    linarith
  · have hU : k0 ∈ A ∪ B := Finset.mem_union_right A hB
    have hI : k0 ∉ A ∩ B := fun h => hA (Finset.mem_inter.mp h).1
    simp only [hA, hB, hU, hI, ↓reduceIte]
    have hle : ∑ e ∈ A ∩ B, w e ≤ ∑ e ∈ A, w e :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun e _ _ => hw e
    linarith
  · have hU : k0 ∉ A ∪ B := fun h => (Finset.mem_union.mp h).elim hA hB
    have hI : k0 ∉ A ∩ B := fun h => hA (Finset.mem_inter.mp h).1
    simp only [hA, hB, hU, hI, ↓reduceIte]
    linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)]

theorem marginalGain_starCut_of_k0_mem {α : Type*} [DecidableEq α] (k0 : α) (w : α → ℝ)
    {S : Finset α} (hk : k0 ∈ S) (e : α) :
    marginalGain (starCut k0 w) S e = 0 := by
  unfold marginalGain starCut
  simp only [Finset.mem_insert, hk, or_true, ↓reduceIte, sub_self]

theorem marginalGain_starCut_of_k0_notMem {α : Type*} [DecidableEq α] (k0 : α) (w : α → ℝ)
    {S : Finset α} (hk : k0 ∉ S) {e : α} (hek : e ≠ k0) (heS : e ∉ S) :
    marginalGain (starCut k0 w) S e = w e := by
  unfold marginalGain starCut
  have hne : k0 ≠ e := Ne.symm hek
  simp only [Finset.mem_insert, hne, hk, or_false, ↓reduceIte]
  rw [Finset.sum_insert heS]; ring

theorem starCut_insert_le {α : Type*} [DecidableEq α] (k0 : α) {w : α → ℝ} {M : ℝ}
    (hw : ∀ e, 0 ≤ w e) (hM : ∀ e, w e ≤ M) (S : Finset α) (e : α) :
    starCut k0 w (insert e S) ≤ starCut k0 w S + M := by
  unfold starCut
  by_cases hkS : k0 ∈ S
  · simp only [Finset.mem_insert, hkS, or_true, ↓reduceIte]
    linarith [hw k0, hM k0]
  · by_cases hek : k0 = e
    · subst hek
      simp only [Finset.mem_insert_self, ↓reduceIte, hkS]
      have hsum : 0 ≤ ∑ x ∈ S, w x := Finset.sum_nonneg fun x _ => hw x
      linarith [hM k0]
    · simp only [Finset.mem_insert, hek, hkS, or_self, ↓reduceIte]
      by_cases heS : e ∈ S
      · rw [Finset.insert_eq_of_mem heS]; linarith [hw e, hM e]
      · rw [Finset.sum_insert heS]; linarith [hM e]

/-! ## Binomial sum `PMF` and exact Chebyshev inequality -/

/-- Sum of `n` independent Bernoulli(`p`) random variables as a `PMF ℕ`. -/
noncomputable def binomSumPMF (p : ℝ≥0) (hp : p ≤ 1) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | n + 1 =>
      (coinPMF p hp).bind fun b =>
        PMF.map (fun k : ℕ => if b then k + 1 else k) (binomSumPMF p hp n)

@[simp] theorem binomSumPMF_zero (p : ℝ≥0) (hp : p ≤ 1) :
    binomSumPMF p hp 0 = PMF.pure 0 := by rfl

theorem binomSumPMF_succ (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    binomSumPMF p hp (n + 1) =
      (coinPMF p hp).bind fun b =>
        PMF.map (fun k : ℕ => if b then k + 1 else k) (binomSumPMF p hp n) := by rfl

theorem binomSumPMF_support_finite (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    (binomSumPMF p hp n).support.Finite := by
  induction n with
  | zero => simp [binomSumPMF]
  | succ n ih =>
      simp only [binomSumPMF, PMF.support_bind]
      exact (Set.toFinite _).biUnion fun b _ => by rw [PMF.support_map]; exact ih.image _

theorem pmfExpect_binomSumPMF (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    pmfExpect (binomSumPMF p hp n) (fun k => (k : ℝ)) = (n : ℝ) * (p : ℝ) := by
  induction n with
  | zero => simp [binomSumPMF, pmfExpect_pure]
  | succ n ih =>
      rw [binomSumPMF_succ, pmfExpect_bind _ _ (Set.toFinite _)
        (fun b _ => by rw [PMF.support_map]; exact (binomSumPMF_support_finite p hp n).image _),
        pmfExpect_coinPMF]
      have htrue : pmfExpect (PMF.map (fun k : ℕ => k + 1) (binomSumPMF p hp n))
          (fun k => (k : ℝ)) = (n : ℝ) * (p : ℝ) + 1 := by
        rw [pmfExpect_map _ (binomSumPMF_support_finite p hp n)]
        have hcongr : pmfExpect (binomSumPMF p hp n) (fun k => ((k + 1 : ℕ) : ℝ)) =
            pmfExpect (binomSumPMF p hp n) (fun k => (k : ℝ) + 1) :=
          pmfExpect_congr_on_support _ (binomSumPMF_support_finite p hp n) fun k _ => by
            push_cast; ring
        rw [hcongr, pmfExpect_add _ (binomSumPMF_support_finite p hp n),
          pmfExpect_const _ (binomSumPMF_support_finite p hp n), ih]
      have hfalse : pmfExpect (PMF.map (fun k : ℕ => k) (binomSumPMF p hp n))
          (fun k => (k : ℝ)) = (n : ℝ) * (p : ℝ) := by
        rw [pmfExpect_map _ (binomSumPMF_support_finite p hp n)]; exact ih
      simp only [↓reduceIte, Bool.false_eq_true, htrue, hfalse]
      push_cast; ring

private theorem pmfExpect_var_binomSumPMF (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    pmfExpect (binomSumPMF p hp n) (fun k => ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2) =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  induction n with
  | zero => simp [binomSumPMF, pmfExpect_pure]
  | succ n ih =>
      rw [binomSumPMF_succ, pmfExpect_bind _ _ (Set.toFinite _)
        (fun b _ => by rw [PMF.support_map]; exact (binomSumPMF_support_finite p hp n).image _),
        pmfExpect_coinPMF]
      have hmean : pmfExpect (binomSumPMF p hp n) (fun k => (k : ℝ) - (n : ℝ) * (p : ℝ)) = 0 := by
        rw [pmfExpect_sub _ (binomSumPMF_support_finite p hp n), pmfExpect_binomSumPMF,
          pmfExpect_const _ (binomSumPMF_support_finite p hp n), sub_self]
      have hshift : ∀ a : ℝ,
          pmfExpect (binomSumPMF p hp n)
            (fun k => ((k : ℝ) - (n : ℝ) * (p : ℝ) + a) ^ 2) =
          (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + a ^ 2 := by
        intro a
        have hcongr : pmfExpect (binomSumPMF p hp n)
            (fun k => ((k : ℝ) - (n : ℝ) * (p : ℝ) + a) ^ 2) =
            pmfExpect (binomSumPMF p hp n)
              (fun k => (((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 +
                (2 * a) * ((k : ℝ) - (n : ℝ) * (p : ℝ))) + a ^ 2) :=
          pmfExpect_congr_on_support _ (binomSumPMF_support_finite p hp n) fun k _ => by ring
        rw [hcongr, pmfExpect_add _ (binomSumPMF_support_finite p hp n),
          pmfExpect_add _ (binomSumPMF_support_finite p hp n),
          pmfExpect_mul_left _ (binomSumPMF_support_finite p hp n),
          pmfExpect_const _ (binomSumPMF_support_finite p hp n), ih, hmean]
        ring
      have htrue : pmfExpect (PMF.map (fun k : ℕ => k + 1) (binomSumPMF p hp n))
          (fun k => ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2) =
          (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + (1 - (p : ℝ)) ^ 2 := by
        rw [pmfExpect_map _ (binomSumPMF_support_finite p hp n)]
        have hcongr : pmfExpect (binomSumPMF p hp n)
            (fun k => (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2) =
            pmfExpect (binomSumPMF p hp n)
              (fun k => ((k : ℝ) - (n : ℝ) * (p : ℝ) + (1 - (p : ℝ))) ^ 2) :=
          pmfExpect_congr_on_support _ (binomSumPMF_support_finite p hp n) fun k _ => by
            push_cast; ring
        rw [hcongr, hshift]
      have hfalse : pmfExpect (PMF.map (fun k : ℕ => k) (binomSumPMF p hp n))
          (fun k => ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2) =
          (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + (-(p : ℝ)) ^ 2 := by
        rw [pmfExpect_map _ (binomSumPMF_support_finite p hp n)]
        have hcongr : pmfExpect (binomSumPMF p hp n)
            (fun k => ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2) =
            pmfExpect (binomSumPMF p hp n)
              (fun k => ((k : ℝ) - (n : ℝ) * (p : ℝ) + (-(p : ℝ))) ^ 2) :=
          pmfExpect_congr_on_support _ (binomSumPMF_support_finite p hp n) fun k _ => by
            push_cast; ring
        rw [hcongr, hshift]
      simp only [↓reduceIte, Bool.false_eq_true, htrue, hfalse]
      push_cast; ring

theorem chebyshev_binomSumPMF (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    pmfExpect (binomSumPMF p hp n)
      (fun k => if δ ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)| then (1 : ℝ) else 0) ≤
    (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / δ ^ 2 := by
  have h1 : pmfExpect (binomSumPMF p hp n)
      (fun k => if δ ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)| then (1 : ℝ) else 0) ≤
      pmfExpect (binomSumPMF p hp n)
        (fun k => (1 / δ ^ 2) * ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2) := by
    refine pmfExpect_mono_on_support _ (binomSumPMF_support_finite p hp n) fun k _ => ?_
    split_ifs with hge
    · have hsq : δ ^ 2 ≤ ((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 := by
        rw [← sq_abs ((k : ℝ) - (n : ℝ) * (p : ℝ))]
        exact pow_le_pow_left₀ (le_of_lt hδ) hge 2
      rw [one_div_mul_eq_div, one_le_div (pow_pos hδ 2)]
      exact hsq
    · positivity
  rw [pmfExpect_mul_left _ (binomSumPMF_support_finite p hp n), pmfExpect_var_binomSumPMF] at h1
  simpa [one_div, inv_mul_eq_div] using h1

/-! ## Explicit counterexample instance for Theorem 4 (`RLA`) -/

/-- Block size `m = 2,000,000` for `O_hit` and `O_miss`. -/
def cexM : ℕ := 2000000

/-- Decoy budget parameter `q = 200,000` (the decoy block `D` has `3 * q = 600,000` items). -/
def cexQ : ℕ := 200000

theorem cexM_coe : (cexM : ℝ) = 2000000 := by simp [cexM]

theorem cexQ_coe : (cexQ : ℝ) = 200000 := by simp [cexQ]

/-- Ground-set elements of the Theorem 4 (`RLA`) counterexample instance. -/
inductive RLACexElem : Type where
  | k0 : RLACexElem
  | decoy : Fin (3 * cexQ) → RLACexElem
  | hit : Fin cexM → RLACexElem
  | miss : Fin cexM → RLACexElem
  deriving DecidableEq

/-- Ordered list of the decoy block `D` (`3 * cexQ` items). -/
def cexDecoyList : List RLACexElem :=
  (List.finRange (3 * cexQ)).map RLACexElem.decoy

/-- Ordered list of the high-density optimal block `O_hit` (`cexM` items). -/
def cexHitList : List RLACexElem :=
  (List.finRange cexM).map RLACexElem.hit

/-- Ordered list of the medium-density optimal block `O_miss` (`cexM` items). -/
def cexMissList : List RLACexElem :=
  (List.finRange cexM).map RLACexElem.miss

/-- Ordered ground set `V = [k₀] ++ D ++ O_hit ++ O_miss` of the counterexample instance. -/
def cexList : List RLACexElem :=
  [RLACexElem.k0] ++ cexDecoyList ++ cexHitList ++ cexMissList

/-- Element weights `w` for the directed-star-cut objective `cexF`. -/
noncomputable def cexWeight : RLACexElem → ℝ
  | .k0 => 1
  | .decoy _ => 100 / (cexQ : ℝ)
  | .hit _ => 1
  | .miss _ => 87 / 100

/-- Element costs `c` for the knapsack constraint `c(S) ≤ 1`. -/
noncomputable def cexCost : RLACexElem → ℝ
  | .k0 => 1 / ((cexM : ℝ) ^ 2)
  | .decoy _ => 1 / (cexQ : ℝ)
  | .hit _ => 1 / (100 * (cexM : ℝ))
  | .miss _ => 99 / (100 * (cexM : ℝ))

/-- Non-monotone submodular objective `f` of the Theorem 4 counterexample. -/
noncomputable def cexF : Finset RLACexElem → ℝ :=
  starCut RLACexElem.k0 cexWeight

/-- Optimal feasible subset `O = O_hit ∪ O_miss` of the counterexample instance. -/
def cexOptSet : Finset RLACexElem :=
  cexHitList.toFinset ∪ cexMissList.toFinset

theorem cexWeight_k0 : cexWeight RLACexElem.k0 = 1 := by rfl

theorem cexWeight_decoy (i : Fin (3 * cexQ)) :
    cexWeight (RLACexElem.decoy i) = 100 / (cexQ : ℝ) := by rfl

theorem cexWeight_hit (i : Fin cexM) : cexWeight (RLACexElem.hit i) = 1 := by rfl

theorem cexWeight_miss (i : Fin cexM) : cexWeight (RLACexElem.miss i) = 87 / 100 := by rfl

theorem cexCost_k0 : cexCost RLACexElem.k0 = 1 / ((cexM : ℝ) ^ 2) := by rfl

theorem cexCost_decoy (i : Fin (3 * cexQ)) :
    cexCost (RLACexElem.decoy i) = 1 / (cexQ : ℝ) := by rfl

theorem cexCost_hit (i : Fin cexM) : cexCost (RLACexElem.hit i) = 1 / (100 * (cexM : ℝ)) := by rfl

theorem cexCost_miss (i : Fin cexM) :
    cexCost (RLACexElem.miss i) = 99 / (100 * (cexM : ℝ)) := by rfl

theorem cexF_eq (S : Finset RLACexElem) : cexF S = starCut RLACexElem.k0 cexWeight S := by rfl

theorem cexOptSet_eq : cexOptSet = cexHitList.toFinset ∪ cexMissList.toFinset := by rfl

theorem cexList_eq_cons_append :
    cexList = RLACexElem.k0 :: (cexDecoyList ++ (cexHitList ++ cexMissList)) := by
  simp [cexList, List.append_assoc]

theorem cexDecoyList_length : cexDecoyList.length = 3 * cexQ := by simp [cexDecoyList]

theorem cexHitList_length : cexHitList.length = cexM := by simp [cexHitList]

theorem cexDecoyList_nodup : cexDecoyList.Nodup :=
  (List.nodup_finRange _).map fun _ _ h => RLACexElem.decoy.inj h

theorem cexHitList_nodup : cexHitList.Nodup :=
  (List.nodup_finRange _).map fun _ _ h => RLACexElem.hit.inj h

theorem cexMissList_nodup : cexMissList.Nodup :=
  (List.nodup_finRange _).map fun _ _ h => RLACexElem.miss.inj h

theorem cexList_nodup : cexList.Nodup := by
  unfold cexList cexDecoyList cexHitList cexMissList
  have h1 : ([RLACexElem.k0] ++ (List.finRange (3 * cexQ)).map RLACexElem.decoy).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_singleton _, cexDecoyList_nodup, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at ha
    simp only [List.mem_map] at hb
    rcases hb with ⟨_, _, rfl⟩
    subst ha; intro h; cases h
  have h2 : ([RLACexElem.k0] ++ (List.finRange (3 * cexQ)).map RLACexElem.decoy ++
      (List.finRange cexM).map RLACexElem.hit).Nodup := by
    rw [List.nodup_append]
    refine ⟨h1, cexHitList_nodup, fun a ha b hb => ?_⟩
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha hb
    rcases hb with ⟨_, _, rfl⟩
    rcases ha with rfl | ⟨_, _, rfl⟩ <;> (intro h; cases h)
  rw [List.nodup_append]
  refine ⟨h2, cexMissList_nodup, fun a ha b hb => ?_⟩
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha hb
  rcases hb with ⟨_, _, rfl⟩
  rcases ha with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> (intro h; cases h)

theorem cexList_eraseDups : cexList.eraseDups = cexList :=
  List.eraseDups_eq_self.mpr cexList_nodup

theorem cexWeight_nonneg (e : RLACexElem) : 0 ≤ cexWeight e := by
  cases e <;> simp only [cexWeight, cexQ] <;> norm_num

theorem cexWeight_le_one (e : RLACexElem) : cexWeight e ≤ 1 := by
  cases e <;> simp only [cexWeight, cexQ] <;> norm_num

theorem cexCost_pos (e : RLACexElem) : 0 < cexCost e := by
  cases e <;> simp only [cexCost, cexM, cexQ] <;> norm_num

theorem cexCost_le_half (e : RLACexElem) : cexCost e ≤ 1 / 2 := by
  cases e <;> simp only [cexCost, cexM, cexQ] <;> norm_num

theorem cexCost_le_one (e : RLACexElem) : cexCost e ≤ 1 :=
  le_trans (cexCost_le_half e) (by norm_num)

theorem smallCostList_cexList : smallCostList cexCost 1 cexList = cexList := by
  rw [smallCostList_eq_eraseDups_of_le_half (fun e _ => cexCost_le_half e), cexList_eraseDups]

theorem cexF_submodular : IsSubmodular cexF :=
  isSubmodular_starCut RLACexElem.k0 cexWeight_nonneg

theorem cexF_nonneg (S : Finset RLACexElem) : 0 ≤ cexF S :=
  starCut_nonneg RLACexElem.k0 cexWeight_nonneg S

theorem cexF_empty : cexF ∅ = 0 :=
  starCut_empty RLACexElem.k0 cexWeight

theorem cexF_k0_singleton : cexF {RLACexElem.k0} = 1 := by
  rw [cexF, starCut_singleton, cexWeight]

theorem marginalGain_cexF_empty_k0 : marginalGain cexF ∅ RLACexElem.k0 = 1 := by
  unfold marginalGain
  change cexF {RLACexElem.k0} - cexF ∅ = 1
  rw [cexF_k0_singleton, cexF_empty]; ring

theorem marginalGain_cexF_of_k0_mem {S : Finset RLACexElem} (hk : RLACexElem.k0 ∈ S)
    (e : RLACexElem) :
    marginalGain cexF S e = 0 :=
  marginalGain_starCut_of_k0_mem RLACexElem.k0 cexWeight hk e

theorem marginalGain_cexF_of_k0_notMem {S : Finset RLACexElem} (hk : RLACexElem.k0 ∉ S)
    {e : RLACexElem} (hek : e ≠ RLACexElem.k0) (heS : e ∉ S) :
    marginalGain cexF S e = cexWeight e :=
  marginalGain_starCut_of_k0_notMem RLACexElem.k0 cexWeight hk hek heS

theorem cexF_not_monotone : ¬ ∀ A B : Finset RLACexElem, A ⊆ B → cexF A ≤ cexF B := by
  intro hmono
  have h0lt : 0 < cexM := by simp [cexM]
  have h1lt : 1 < cexM := by simp [cexM]
  have hab : RLACexElem.hit ⟨0, h0lt⟩ ≠ RLACexElem.hit ⟨1, h1lt⟩ := by
    intro h; cases h
  have hka : RLACexElem.k0 ≠ RLACexElem.hit ⟨0, h0lt⟩ := by intro h; cases h
  have hkb : RLACexElem.k0 ≠ RLACexElem.hit ⟨1, h1lt⟩ := by intro h; cases h
  have hle := hmono ({RLACexElem.hit ⟨0, h0lt⟩, RLACexElem.hit ⟨1, h1lt⟩} : Finset RLACexElem)
    ({RLACexElem.k0, RLACexElem.hit ⟨0, h0lt⟩, RLACexElem.hit ⟨1, h1lt⟩} : Finset RLACexElem)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  have h1 : cexF ({RLACexElem.hit ⟨0, h0lt⟩, RLACexElem.hit ⟨1, h1lt⟩} :
      Finset RLACexElem) = 2 := by
    unfold cexF starCut
    simp only [Finset.mem_insert, Finset.mem_singleton, hka, hkb, or_self, ↓reduceIte,
      Finset.sum_pair hab, cexWeight]
    norm_num
  have h2 : cexF ({RLACexElem.k0, RLACexElem.hit ⟨0, h0lt⟩, RLACexElem.hit ⟨1, h1lt⟩} :
      Finset RLACexElem) = 1 := by
    unfold cexF starCut; simp [cexWeight]
  linarith

theorem cexDecoyList_card : cexDecoyList.toFinset.card = 3 * cexQ := by
  rw [List.toFinset_card_of_nodup cexDecoyList_nodup]; simp [cexDecoyList]

theorem cexHitList_card : cexHitList.toFinset.card = cexM := by
  rw [List.toFinset_card_of_nodup cexHitList_nodup]; simp [cexHitList]

theorem cexMissList_card : cexMissList.toFinset.card = cexM := by
  rw [List.toFinset_card_of_nodup cexMissList_nodup]; simp [cexMissList]

theorem mem_cexDecoyList_iff (e : RLACexElem) :
    e ∈ cexDecoyList ↔ ∃ i, e = RLACexElem.decoy i := by
  simp [cexDecoyList, eq_comm]

theorem mem_cexHitList_iff (e : RLACexElem) :
    e ∈ cexHitList ↔ ∃ i, e = RLACexElem.hit i := by
  simp [cexHitList, eq_comm]

theorem mem_cexMissList_iff (e : RLACexElem) :
    e ∈ cexMissList ↔ ∃ i, e = RLACexElem.miss i := by
  simp [cexMissList, eq_comm]

theorem mem_cexList_all (e : RLACexElem) : e ∈ cexList := by
  simp only [cexList, List.mem_append, List.mem_singleton, mem_cexDecoyList_iff,
    mem_cexHitList_iff, mem_cexMissList_iff]
  cases e with
  | k0 => exact Or.inl (Or.inl (Or.inl rfl))
  | decoy i => exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  | hit i => exact Or.inl (Or.inr ⟨i, rfl⟩)
  | miss i => exact Or.inr ⟨i, rfl⟩

private theorem disjoint_hit_miss : Disjoint cexHitList.toFinset cexMissList.toFinset := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp (List.mem_toFinset.mp he1)
  obtain ⟨_, h⟩ := (mem_cexMissList_iff _).mp (List.mem_toFinset.mp he2)
  cases h

theorem cexHitList_cost_sum : modularSum cexCost cexHitList.toFinset = 1 / 100 := by
  unfold modularSum
  have hcongr : ∑ e ∈ cexHitList.toFinset, cexCost e =
      ∑ _ ∈ cexHitList.toFinset, (1 / (100 * (cexM : ℝ))) :=
    Finset.sum_congr rfl fun e he => by
      obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp (List.mem_toFinset.mp he); rfl
  rw [hcongr, Finset.sum_const, cexHitList_card, nsmul_eq_mul, cexM_coe]
  norm_num

theorem cexOptSet_subset : cexOptSet ⊆ cexList.toFinset := fun e _ =>
  List.mem_toFinset.mpr (mem_cexList_all e)

theorem cexOptSet_cost : modularSum cexCost cexOptSet = 1 := by
  unfold modularSum cexOptSet
  rw [Finset.sum_union disjoint_hit_miss]
  have h1 : ∑ e ∈ cexHitList.toFinset, cexCost e = (1 : ℝ) / 100 := cexHitList_cost_sum
  have h2 : ∑ e ∈ cexMissList.toFinset, cexCost e = (99 : ℝ) / 100 := by
    have hcongr : ∑ e ∈ cexMissList.toFinset, cexCost e =
        ∑ _ ∈ cexMissList.toFinset, (99 / (100 * (cexM : ℝ))) :=
      Finset.sum_congr rfl fun e he => by
        obtain ⟨_, rfl⟩ := (mem_cexMissList_iff e).mp (List.mem_toFinset.mp he); rfl
    rw [hcongr, Finset.sum_const, cexMissList_card, nsmul_eq_mul, cexM_coe]
    norm_num
  linarith

theorem sum_cexWeight_cexOptSet :
    ∑ e ∈ cexOptSet, cexWeight e = (187 / 100 : ℝ) * (cexM : ℝ) := by
  unfold cexOptSet
  rw [Finset.sum_union disjoint_hit_miss]
  have h1 : ∑ e ∈ cexHitList.toFinset, cexWeight e = (cexM : ℝ) := by
    have hcongr : ∑ e ∈ cexHitList.toFinset, cexWeight e = ∑ _ ∈ cexHitList.toFinset, (1 : ℝ) :=
      Finset.sum_congr rfl fun e he => by
        obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp (List.mem_toFinset.mp he); rfl
    rw [hcongr, Finset.sum_const, cexHitList_card, nsmul_eq_mul, mul_one]
  have h2 : ∑ e ∈ cexMissList.toFinset, cexWeight e = (87 / 100 : ℝ) * (cexM : ℝ) := by
    have hcongr : ∑ e ∈ cexMissList.toFinset, cexWeight e =
        ∑ _ ∈ cexMissList.toFinset, ((87 : ℝ) / 100) :=
      Finset.sum_congr rfl fun e he => by
        obtain ⟨_, rfl⟩ := (mem_cexMissList_iff e).mp (List.mem_toFinset.mp he); rfl
    rw [hcongr, Finset.sum_const, cexMissList_card, nsmul_eq_mul]
    ring
  linarith

theorem cexF_cexOptSet : cexF cexOptSet = (187 / 100 : ℝ) * (cexM : ℝ) := by
  have hk : RLACexElem.k0 ∉ cexOptSet := by
    simp only [cexOptSet, Finset.mem_union, List.mem_toFinset, mem_cexHitList_iff,
      mem_cexMissList_iff]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  unfold cexF starCut
  rw [ite_eq_right hk]
  exact sum_cexWeight_cexOptSet

/-- Every feasible subset `S` with `c(S) ≤ 1` satisfies `cexF S ≤ (187 / 100) * cexM`. -/
theorem cexF_le_opt {S : Finset RLACexElem} (hcost : modularSum cexCost S ≤ 1) :
    cexF S ≤ (187 / 100 : ℝ) * (cexM : ℝ) := by
  unfold cexF starCut
  by_cases hk : RLACexElem.k0 ∈ S
  · simp only [hk, ↓reduceIte, cexWeight, cexM]; norm_num
  · simp only [hk, ↓reduceIte]
    set Sh := S ∩ cexHitList.toFinset
    set Srest := S \ cexHitList.toFinset
    have hpart : S = Sh ∪ Srest := by
      ext e
      simp only [Sh, Srest, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases h : e ∈ cexHitList.toFinset <;> simp [h]
    have hdisj : Disjoint Sh Srest :=
      Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hSh_card : (Sh.card : ℝ) ≤ (cexM : ℝ) := by
      have : Sh.card ≤ cexHitList.toFinset.card := Finset.card_le_card Finset.inter_subset_right
      rw [cexHitList_card] at this; exact_mod_cast this
    have hSh_w : ∑ e ∈ Sh, cexWeight e = (Sh.card : ℝ) := by
      have hcongr : ∑ e ∈ Sh, cexWeight e = ∑ _ ∈ Sh, (1 : ℝ) :=
        Finset.sum_congr rfl fun e he => by
          obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp
            (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
          rfl
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSh_c : ∑ e ∈ Sh, cexCost e = (Sh.card : ℝ) / (100 * (cexM : ℝ)) := by
      have hcongr : ∑ e ∈ Sh, cexCost e = ∑ _ ∈ Sh, (1 / (100 * (cexM : ℝ))) :=
        Finset.sum_congr rfl fun e he => by
          obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp
            (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
          rfl
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hSrest_w : ∑ e ∈ Srest, cexWeight e ≤
        ((87 : ℝ) / 99) * (cexM : ℝ) * ∑ e ∈ Srest, cexCost e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
      have he_notH : e ∉ cexHitList.toFinset := (Finset.mem_sdiff.mp he).2
      cases e with
      | k0 => exact False.elim (hk heS)
      | hit i =>
          exact False.elim (he_notH (List.mem_toFinset.mpr ((mem_cexHitList_iff _).mpr ⟨i, rfl⟩)))
      | decoy i => simp only [cexWeight, cexCost, cexM, cexQ]; norm_num
      | miss i => simp only [cexWeight, cexCost, cexM]; norm_num
    have hcost_split : ∑ e ∈ Sh, cexCost e + ∑ e ∈ Srest, cexCost e ≤ 1 := by
      have : modularSum cexCost S = ∑ e ∈ Sh, cexCost e + ∑ e ∈ Srest, cexCost e := by
        unfold modularSum; conv_lhs => rw [hpart, Finset.sum_union hdisj]
      linarith
    have hw_split : ∑ e ∈ S, cexWeight e = ∑ e ∈ Sh, cexWeight e + ∑ e ∈ Srest, cexWeight e := by
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
    rw [hw_split, hSh_w]
    rw [hSh_c, cexM_coe] at hcost_split
    rw [cexM_coe] at hSh_card hSrest_w ⊢
    nlinarith only [hSh_card, hSrest_w, hcost_split]

/-- Exact optimal value of the Theorem 4 counterexample instance: `1.87 * 2,000,000 = 3,740,000`. -/
theorem optValue_cex : optValue cexF cexCost cexList 1 = (187 / 100 : ℝ) * (cexM : ℝ) := by
  apply le_antisymm
  · obtain ⟨O, _, hO_cost, hO_eq⟩ :=
      exists_opt_subset cexF cexCost cexList (by norm_num : (0 : ℝ) ≤ 1)
    rw [← hO_eq]
    exact cexF_le_opt hO_cost
  · rw [← cexF_cexOptSet]
    exact le_optValue cexOptSet_subset (le_of_eq cexOptSet_cost)

theorem cexF_maxSingleton : cexF (maxSingleton cexF cexList).1 = 1 := by
  apply le_antisymm
  · have hcard := maxSingleton_card_le_one cexF cexList
    by_cases hne : (maxSingleton cexF cexList).1.Nonempty
    · obtain ⟨e, he⟩ := hne
      have hsing : (maxSingleton cexF cexList).1 = {e} := by
        ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx => Finset.card_le_one.mp hcard x hx e he, fun hx => hx ▸ he⟩
      rw [hsing]; exact (starCut_singleton RLACexElem.k0 cexWeight e).trans_le (cexWeight_le_one e)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, cexF_empty]; norm_num
  · have hk_mem : RLACexElem.k0 ∈ cexList := mem_cexList_all RLACexElem.k0
    have hle := singleton_le_maxSingleton cexF hk_mem
    rwa [cexF_k0_singleton] at hle

/-! ## Phase 1 tail decomposition and trace bounds -/

/-- Remaining `m` Phase 1 threshold passes starting from iteration index `start` and trace `tr`. -/
noncomputable def rlaTailPMF {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) :
    ℕ → ℕ → List (α × Bool) → PMF (List (α × Bool))
  | _, 0, tr => PMF.pure tr
  | start, m + 1, tr =>
      (rlaPhase1PassPMF f c B (rlaTheta Γ ε' B start) u tr).bind
        (rlaTailPMF f c B Γ ε' u (start + 1) m)

theorem rlaTailPMF_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) (start m : ℕ)
    (tr : List (α × Bool)) :
    (rlaTailPMF f c B Γ ε' u start m tr).support.Finite := by
  induction m generalizing start tr with
  | zero => simp [rlaTailPMF]
  | succ m ih =>
      simp only [rlaTailPMF, PMF.support_bind]
      exact (rlaPhase1PassPMF_support_finite ..).biUnion fun t _ => ih (start + 1) t

private theorem rlaPhase1LoopPMF_add_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) (start m : ℕ) :
    rlaPhase1LoopPMF f c B Γ ε' u (start + m) =
      (rlaPhase1LoopPMF f c B Γ ε' u start).bind (rlaTailPMF f c B Γ ε' u start m) := by
  induction m generalizing start with
  | zero => simp [rlaTailPMF]
  | succ m ih =>
      have hrew : start + (m + 1) = (start + 1) + m := by omega
      rw [hrew, ih (start + 1), rlaPhase1LoopPMF_succ, PMF.bind_bind]
      rfl

theorem rlaPhase1PMF_peel_first {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α)
    (h0 : 0 < ε') (h1 : ε' < 1) :
    rlaPhase1PMF f c B Γ ε' u =
      (rlaPhase1PassPMF f c B (rlaTheta Γ ε' B 0) u []).bind
        (rlaTailPMF f c B Γ ε' u 1 (rlaNumIters ε' - 1)) := by
  have hpos := rlaNumIters_pos h0 h1
  have hadd : 1 + (rlaNumIters ε' - 1) = rlaNumIters ε' := by omega
  conv_lhs =>
    rw [rlaPhase1PMF_eq, ← hadd, rlaPhase1LoopPMF_add_eq, rlaPhase1LoopPMF_succ,
      rlaPhase1LoopPMF_zero, PMF.pure_bind]

theorem rlaTailPMF_marginal_martingale {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) (x : α) (start m : ℕ)
    (tr : List (α × Bool)) :
    pmfExpect (rlaTailPMF f c B Γ ε' u start m tr)
      (fun t => if x ∈ rlaCurSet t then (1 : ℝ) else if x ∈ rlaCandList t then 0 else 1 / 2) =
    if x ∈ rlaCurSet tr then 1 else if x ∈ rlaCandList tr then 0 else 1 / 2 := by
  induction m generalizing start tr with
  | zero => simp [rlaTailPMF, pmfExpect_pure]
  | succ m ih =>
      simp only [rlaTailPMF]
      rw [pmfExpect_bind _ _ (rlaPhase1PassPMF_support_finite ..)
        (fun t _ => rlaTailPMF_support_finite ..)]
      calc pmfExpect _ _
          = pmfExpect (rlaPhase1PassPMF f c B (rlaTheta Γ ε' B start) u tr)
              (fun t => if x ∈ rlaCurSet t then (1 : ℝ) else if x ∈ rlaCandList t then 0
                else 1 / 2) :=
            pmfExpect_congr_on_support _ (rlaPhase1PassPMF_support_finite ..) fun t _ =>
              ih (start + 1) t
        _ = _ := rlaPhase1PassPMF_marginal_martingale f c B (rlaTheta Γ ε' B start) x u tr

theorem rlaPhase1PassPMF_pure_of_k0_mem {θ : ℝ} (hθ : 0 < θ) (rem : List RLACexElem)
    {tr : List (RLACexElem × Bool)} (hk : RLACexElem.k0 ∈ rlaCurSet tr) :
    rlaPhase1PassPMF cexF cexCost 1 θ rem tr = PMF.pure tr := by
  induction rem with
  | nil => rw [rlaPhase1PassPMF_nil]
  | cons e rest ih =>
      rw [rlaPhase1PassPMF_cons, rlaPhase1StepPMF_eq]
      dsimp only
      have hnot : ¬ (e ∉ rlaCandList tr ∧ modularSum cexCost (rlaCurSet tr) + cexCost e ≤ 1 ∧
          θ ≤ marginalGain cexF (rlaCurSet tr) e / cexCost e) := by
        intro h
        rw [marginalGain_cexF_of_k0_mem hk e, zero_div] at h
        linarith [h.2.2]
      rw [ite_eq_right hnot, PMF.pure_bind]
      exact ih

theorem rlaTailPMF_pure_of_k0_mem {Γ ε' : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ε') (h1 : ε' < 1)
    (start m : ℕ) {tr : List (RLACexElem × Bool)} (hk : RLACexElem.k0 ∈ rlaCurSet tr) :
    rlaTailPMF cexF cexCost 1 Γ ε' cexList start m tr = PMF.pure tr := by
  induction m generalizing start with
  | zero => simp [rlaTailPMF]
  | succ m ih =>
      simp only [rlaTailPMF]
      rw [rlaPhase1PassPMF_pure_of_k0_mem (rlaTheta_pos hΓ h0 h1 (by norm_num) start) cexList hk,
        PMF.pure_bind]
      exact ih (start + 1)

theorem rlaPhase1PassPMF_pure_of_cost_ge (θ : ℝ) (rem : List RLACexElem)
    {tr : List (RLACexElem × Bool)} (hcost : 1 ≤ modularSum cexCost (rlaCurSet tr)) :
    rlaPhase1PassPMF cexF cexCost 1 θ rem tr = PMF.pure tr := by
  induction rem with
  | nil => rw [rlaPhase1PassPMF_nil]
  | cons e rest ih =>
      rw [rlaPhase1PassPMF_cons, rlaPhase1StepPMF_eq]
      dsimp only
      have hnot : ¬ (e ∉ rlaCandList tr ∧ modularSum cexCost (rlaCurSet tr) + cexCost e ≤ 1 ∧
          θ ≤ marginalGain cexF (rlaCurSet tr) e / cexCost e) := by
        intro h; linarith [h.2.1, cexCost_pos e]
      rw [ite_eq_right hnot, PMF.pure_bind]
      exact ih

theorem rlaTailPMF_pure_of_cost_ge (Γ ε' : ℝ) (start m : ℕ)
    {tr : List (RLACexElem × Bool)} (hcost : 1 ≤ modularSum cexCost (rlaCurSet tr)) :
    rlaTailPMF cexF cexCost 1 Γ ε' cexList start m tr = PMF.pure tr := by
  induction m generalizing start with
  | zero => simp [rlaTailPMF]
  | succ m ih =>
      simp only [rlaTailPMF]
      rw [rlaPhase1PassPMF_pure_of_cost_ge _ cexList hcost, PMF.pure_bind]
      exact ih (start + 1)

theorem rlaPhase1PassPMF_support_mono (θ : ℝ) (rem : List RLACexElem)
    (tr : List (RLACexElem × Bool))
    (hk_in : RLACexElem.k0 ∈ rlaCandList tr) (hk_out : RLACexElem.k0 ∉ rlaCurSet tr)
    (hcost : modularSum cexCost (rlaCurSet tr) ≤ 1) :
    ∀ t ∈ (rlaPhase1PassPMF cexF cexCost 1 θ rem tr).support,
      RLACexElem.k0 ∈ rlaCandList t ∧ RLACexElem.k0 ∉ rlaCurSet t ∧
      rlaCurSet tr ⊆ rlaCurSet t ∧ modularSum cexCost (rlaCurSet t) ≤ 1 := by
  induction rem generalizing tr with
  | nil =>
      intro t ht
      rw [rlaPhase1PassPMF_nil, PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht; exact ⟨hk_in, hk_out, Finset.Subset.refl _, hcost⟩
  | cons e rest ih =>
      intro t ht
      rw [rlaPhase1PassPMF_cons, PMF.support_bind, Set.mem_iUnion₂] at ht
      obtain ⟨t1, h1, h2⟩ := ht
      rw [rlaPhase1StepPMF_eq] at h1
      dsimp only at h1
      split_ifs at h1 with hcond
      · rw [PMF.support_map, Set.mem_image] at h1
        obtain ⟨b, _, rfl⟩ := h1
        have hek : e ≠ RLACexElem.k0 := fun h => hcond.1 (h ▸ hk_in)
        have h1_in : RLACexElem.k0 ∈ rlaCandList (tr ++ [(e, b)]) := by
          rw [rlaCandList_eq] at hk_in ⊢; simp [hk_in]
        have h1_out : RLACexElem.k0 ∉ rlaCurSet (tr ++ [(e, b)]) := by
          rw [rlaCurSet_append_singleton]
          cases b <;> simp [hk_out, Ne.symm hek]
        have h1_sub : rlaCurSet tr ⊆ rlaCurSet (tr ++ [(e, b)]) := by
          rw [rlaCurSet_append_singleton]; cases b <;> simp [Finset.subset_insert]
        have h1_cost : modularSum cexCost (rlaCurSet (tr ++ [(e, b)])) ≤ 1 := by
          rw [rlaCurSet_append_singleton]
          cases b with
          | false => simpa using hcost
          | true =>
              simp only [↓reduceIte]
              have heS : e ∉ rlaCurSet tr := fun h =>
                hcond.1 (List.mem_toFinset.mp (rlaCurSet_subset_candList tr h))
              unfold modularSum; rw [Finset.sum_insert heS]
              have := hcond.2.1; unfold modularSum at this; linarith
        obtain ⟨a1, a2, a3, a4⟩ := ih (tr ++ [(e, b)]) h1_in h1_out h1_cost t h2
        exact ⟨a1, a2, h1_sub.trans a3, a4⟩
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h1
        subst h1; exact ih t1 hk_in hk_out hcost t h2

theorem rlaTailPMF_support_mono (Γ ε' : ℝ) (start m : ℕ) (tr : List (RLACexElem × Bool))
    (hk_in : RLACexElem.k0 ∈ rlaCandList tr) (hk_out : RLACexElem.k0 ∉ rlaCurSet tr)
    (hcost : modularSum cexCost (rlaCurSet tr) ≤ 1) :
    ∀ t ∈ (rlaTailPMF cexF cexCost 1 Γ ε' cexList start m tr).support,
      RLACexElem.k0 ∈ rlaCandList t ∧ RLACexElem.k0 ∉ rlaCurSet t ∧
      rlaCurSet tr ⊆ rlaCurSet t ∧ modularSum cexCost (rlaCurSet t) ≤ 1 := by
  induction m generalizing start tr with
  | zero =>
      intro t ht
      simp only [rlaTailPMF, PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht; exact ⟨hk_in, hk_out, Finset.Subset.refl _, hcost⟩
  | succ m ih =>
      intro t ht
      simp only [rlaTailPMF, PMF.support_bind, Set.mem_iUnion₂] at ht
      obtain ⟨t1, h1, h2⟩ := ht
      obtain ⟨a1, a2, a3, a4⟩ :=
        rlaPhase1PassPMF_support_mono _ cexList tr hk_in hk_out hcost t1 h1
      obtain ⟨b1, b2, b3, b4⟩ := ih (start + 1) t1 a1 a2 a4 t h2
      exact ⟨b1, b2, a3.trans b3, b4⟩

theorem cexF_rlaPhase2Best_le_of_k0_head {S' : Finset RLACexElem} {ε' M : ℝ}
    (hS' : cexF S' ≤ M) (h1 : 1 ≤ M) :
    cexF (rlaPhase2Best cexF cexCost 1 ε' cexList S' [(RLACexElem.k0, true)]) ≤ M := by
  have hcur : rlaCurSet [(RLACexElem.k0, true)] = {RLACexElem.k0} := by
    rw [rlaCurSet_eq, rlaPrefixSet_eq]; ext x; simp
  refine rlaPhase2Best_le hS' ?_ ?_
  · rw [hcur, cexF_k0_singleton]; exact h1
  · intro n _
    rw [bestAdd_snd]
    set base := rlaPrefixBest cexCost (ε' * 1 * (1 + ε') ^ n) [(RLACexElem.k0, true)]
    have hsub : base ⊆ {RLACexElem.k0} := by
      have h := rlaPrefixBest_subset_curSet cexCost (ε' * 1 * (1 + ε') ^ n) [(RLACexElem.k0, true)]
      rwa [hcur] at h
    rcases Finset.subset_singleton_iff.mp hsub with hbase | hbase
    · rcases bestAdd_eq_base_or_insert cexF cexCost 1 cexList base with h | ⟨e, _, _, h⟩
      · rw [h, hbase, cexF_empty]; linarith
      · rw [h, hbase]
        change starCut RLACexElem.k0 cexWeight {e} ≤ M
        exact le_trans ((starCut_singleton RLACexElem.k0 cexWeight e).trans_le (cexWeight_le_one e))
          h1
    · rcases bestAdd_eq_base_or_insert cexF cexCost 1 cexList base with h | ⟨e, _, _, h⟩
      · rw [h, hbase, cexF_k0_singleton]; exact h1
      · rw [h, hbase]; unfold cexF starCut
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte, cexWeight]
        exact h1

theorem cexF_rlaPhase2Best_le_of_k0_notMem {S' : Finset RLACexElem} {ε' : ℝ}
    {tr : List (RLACexElem × Bool)} (hk : RLACexElem.k0 ∉ rlaCurSet tr) :
    cexF (rlaPhase2Best cexF cexCost 1 ε' cexList S' tr) ≤
      max (cexF S') (cexF (rlaCurSet tr) + 1) := by
  refine rlaPhase2Best_le (le_max_left ..) (le_trans (by linarith) (le_max_right ..)) ?_
  intro n _
  rw [bestAdd_snd]
  set base := rlaPrefixBest cexCost (ε' * 1 * (1 + ε') ^ n) tr
  have hsub : base ⊆ rlaCurSet tr := rlaPrefixBest_subset_curSet ..
  have hk_base : RLACexElem.k0 ∉ base := fun h => hk (hsub h)
  have hbase_le : cexF base ≤ cexF (rlaCurSet tr) := by
    unfold cexF starCut
    simp only [hk, hk_base, ↓reduceIte]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => cexWeight_nonneg e
  rcases bestAdd_eq_base_or_insert cexF cexCost 1 cexList base with h | ⟨e, _, _, h⟩
  · rw [h]; exact le_trans (by linarith) (le_max_right ..)
  · rw [h]
    have hins : cexF (insert e base) ≤ cexF base + 1 :=
      starCut_insert_le RLACexElem.k0 cexWeight_nonneg cexWeight_le_one base e
    exact le_trans (by linarith) (le_max_right ..)

theorem cexF_le_decoy_add_opt {S : Finset RLACexElem}
    (hk : RLACexElem.k0 ∉ S) (hcost : modularSum cexCost S ≤ 1) :
    cexF S ≤ 100 + ∑ e ∈ cexOptSet, (if e ∈ S then cexWeight e else 0) := by
  unfold cexF starCut
  simp only [hk, ↓reduceIte]
  set Sd := S ∩ cexDecoyList.toFinset
  set So := S ∩ cexOptSet
  have hpart : S = Sd ∪ So := by
    ext e
    simp only [Sd, So, Finset.mem_union, Finset.mem_inter, List.mem_toFinset, mem_cexDecoyList_iff,
      cexOptSet, mem_cexHitList_iff, mem_cexMissList_iff]
    constructor
    · intro heS
      cases e with
      | k0 => exact False.elim (hk heS)
      | decoy i => exact Or.inl ⟨heS, ⟨i, rfl⟩⟩
      | hit i => exact Or.inr ⟨heS, Or.inl ⟨i, rfl⟩⟩
      | miss i => exact Or.inr ⟨heS, Or.inr ⟨i, rfl⟩⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Sd So := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp (List.mem_toFinset.mp (Finset.mem_inter.mp h1).2)
    have ho := (Finset.mem_inter.mp h2).2
    simp only [cexOptSet, Finset.mem_union, List.mem_toFinset, mem_cexHitList_iff,
      mem_cexMissList_iff] at ho
    rcases ho with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hSd_le : ∑ e ∈ Sd, cexWeight e ≤ 100 := by
    have h1 : ∑ e ∈ Sd, cexWeight e = 100 * ∑ e ∈ Sd, cexCost e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp
        (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
      simp only [cexWeight, cexCost]; ring
    have h2 : ∑ e ∈ Sd, cexCost e ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun e _ _ => le_of_lt (cexCost_pos e)) hcost
    linarith
  have hSo_eq : ∑ e ∈ So, cexWeight e = ∑ e ∈ cexOptSet, (if e ∈ S then cexWeight e else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e; simp [So, and_comm]
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  linarith

end Papers.arxiv_2305_10292
