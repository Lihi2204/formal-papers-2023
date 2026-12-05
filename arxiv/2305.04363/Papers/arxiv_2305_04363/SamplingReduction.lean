module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_04363.Defs
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_04363.SamplingU1

/-!
# Reduction to `U_1` and Subpolynomial-Weight Slice Lower Bounds

Formalizes Section 3.3 (Lemma 3.3 and Corollary 3.4) of *"Sampling and Certifying Symmetric
Functions"* (`arXiv:2305.04363`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2305_04363.reduction_to_U1_le`,
  `Papers.arxiv_2305_04363.reduction_to_U1_eq`,
  `Papers.arxiv_2305_04363.not_reduction_to_U1_eq_unconditional`: Lemma 3.3
  (`lem:reduction-general`, `random.tex:822`) with exact equality under the off-`S` uniqueness
  condition, unconditional `≤` bound, and counterexample showing strict inequality without it.
* `Papers.arxiv_2305_04363.sampling_Uk_via_U1_reduction`,
  `Papers.arxiv_2305_04363.subpoly_sampling_Uk_lower_bound`,
  `Papers.arxiv_2305_04363.small_weight_sampling_Uk_lower_bound`: Corollary 3.4
  (`cor:Uk-main`, `random.tex:843`).
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Cslib.Probability.PMF Finset
open scoped ENNReal Cslib.Probability.PMF

/-! ### Section 3.3: Reduction to `U_1` (Lemma 3.3) and Subpolynomial Weights (Corollary 3.4) -/

/-- Canonical pushforward map `Φ : BitString n → BitString S.card` induced by a family of
decision trees `T` on a finite set `S` via an equivalence `e : Fin S.card ≃ S`. -/
private def reductionMap {n : ℕ} {S : Finset (BitString n)} (e : Fin S.card ≃ S)
    (T : BitString n → DecisionTree (Fin n) Bool) (y : BitString n) : BitString S.card :=
  fun r => (T (e r).1).eval y

private theorem reductionMap_on_mem {n : ℕ} {S : Finset (BitString n)} (e : Fin S.card ≃ S)
    (T : BitString n → DecisionTree (Fin n) Bool)
    (hT_acc : ∀ s ∈ S, (T s).eval s = true)
    (hT_rej : ∀ s ∈ S, ∀ s' ∈ S, s' ≠ s → (T s).eval s' = false)
    {s : BitString n} (hs : s ∈ S) :
    reductionMap e T s = unitBitString (e.symm ⟨s, hs⟩) := by
  funext r
  dsimp [reductionMap]
  rw [unitBitString_apply]
  by_cases hr : r = e.symm ⟨s, hs⟩
  · subst hr
    simp only [Equiv.apply_symm_apply, decide_true]
    exact hT_acc s hs
  · have hne : s ≠ (e r).1 := fun h => hr (e.injective (by simp [h]))
    simp only [hr, decide_false]
    exact hT_rej (e r).1 (e r).2 s hs hne

private theorem map_uniformOfFinset_reductionMap {n : ℕ} {S : Finset (BitString n)}
    (hS : S.Nonempty) (e : Fin S.card ≃ S)
    (T : BitString n → DecisionTree (Fin n) Bool)
    (hT_acc : ∀ s ∈ S, (T s).eval s = true)
    (hT_rej : ∀ s ∈ S, ∀ s' ∈ S, s' ≠ s → (T s).eval s' = false) :
    (uniformOfFinset S hS).map (reductionMap e T) =
      uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos) := by
  classical
  ext z
  rw [PMF.map_apply, uniformSlice_apply]
  by_cases hw : weight z = 1
  · simp only [hw, ↓reduceIte, Nat.choose_one_right]
    have hcard : (Finset.univ.filter fun r : Fin S.card => z r = true).card = 1 := hw
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.1 hcard
    have hz_eq : z = unitBitString r₀ := by
      funext r
      have hiff : z r = true ↔ r = r₀ := by
        have := Finset.ext_iff.1 hr₀ r
        simpa [Finset.mem_filter, Finset.mem_singleton] using this
      rw [unitBitString_apply]
      cases hzr : z r <;> simp_all
    rw [tsum_eq_single (e r₀).1]
    · have hΦ : reductionMap e T (e r₀).1 = z := by
        rw [reductionMap_on_mem e T hT_acc hT_rej (e r₀).2, Equiv.symm_apply_apply, hz_eq]
      simp [hΦ, uniformOfFinset_apply, (e r₀).2]
    · intro y hy
      by_cases hyS : y ∈ S
      · have hne : z ≠ reductionMap e T y := by
          rw [hz_eq, reductionMap_on_mem e T hT_acc hT_rej hyS]
          intro heq
          have hr : r₀ = e.symm ⟨y, hyS⟩ := unitBitString_injective _ heq
          have : (e r₀).1 = y := by
            have := congrArg (fun r => (e r).1) hr
            simpa using this
          exact hy this.symm
        simp [hne]
      · simp [uniformOfFinset_apply, hyS]
  · simp only [hw, ↓reduceIte]
    rw [tsum_eq_zero_iff]
    intro y
    by_cases hyS : y ∈ S
    · have hne : z ≠ reductionMap e T y := by
        intro h
        rw [h, reductionMap_on_mem e T hT_acc hT_rej hyS, weight_unitBitString] at hw
        exact hw rfl
      simp [hne]
    · simp [uniformOfFinset_apply, hyS]

private theorem hasDecisionDepth_comp_reductionMap {m n d k : ℕ} {S : Finset (BitString n)}
    (e : Fin S.card ≃ S) {f : BitString m → BitString n} (hf : HasDecisionDepth d f)
    (T : BitString n → DecisionTree (Fin n) Bool)
    (hT_depth : ∀ s ∈ S, (T s).depth ≤ k) :
    HasDecisionDepth (k * d) (fun x => reductionMap e T (f x)) := by
  classical
  choose t ht_comp ht_depth using hasDecisionDepth_iff.1 hf
  rw [hasDecisionDepth_iff]
  intro r
  refine ⟨(T (e r).1).substitute t, ?_, ?_⟩
  · intro x
    rw [DecisionTree.eval_substitute]
    change (T (e r).1).eval (fun j => (t j).eval x) = (T (e r).1).eval (f x)
    congr 1
    funext j
    exact ht_comp j x
  · calc ((T (e r).1).substitute t).depth
        ≤ (T (e r).1).weightedDepth (fun j => (t j).depth) :=
          DecisionTree.depth_substitute_le _ _
      _ ≤ (T (e r).1).depth * d :=
          DecisionTree.weightedDepth_le_depth_mul _ ht_depth
      _ ≤ k * d := Nat.mul_le_mul_right d (hT_depth (e r).1 (e r).2)

/-- **Lemma 3.3 (`lem:reduction-general`, `random.tex:822`, unconditional `≤` form)**: If
`S ⊆ {0, 1}^n` is nonempty and each `s ∈ S` has a depth-`k` decision tree `T s` accepting `s` and
rejecting every other `s' ∈ S`, then any decision depth-`d` sampler `f` for `S` yields a decision
depth-`(k * d)` sampler `g` for `U_1^{|S|}` with statistical distance at most
`Δ(f(Y), uniformOfFinset S)`. -/
theorem reduction_to_U1_le {m n d k : ℕ} {S : Finset (BitString n)} (hS : S.Nonempty)
    {f : BitString m → BitString n} (hf : HasDecisionDepth d f)
    (T : BitString n → DecisionTree (Fin n) Bool)
    (hT_depth : ∀ s ∈ S, (T s).depth ≤ k)
    (hT_acc : ∀ s ∈ S, (T s).eval s = true)
    (hT_rej : ∀ s ∈ S, ∀ s' ∈ S, s' ≠ s → (T s).eval s' = false) :
    ∃ g : BitString m → BitString S.card,
      HasDecisionDepth (k * d) g ∧
      dist (sampledDist g) (uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos)) ≤
        dist (sampledDist f) (uniformOfFinset S hS) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun x => reductionMap e T (f x),
    hasDecisionDepth_comp_reductionMap e hf T hT_depth, ?_⟩
  have hg : sampledDist (fun x => reductionMap e T (f x)) =
      (sampledDist f).map (reductionMap e T) := by
    rw [sampledDist_eq_map, sampledDist_eq_map, PMF.map_comp]
    rfl
  rw [hg, ← map_uniformOfFinset_reductionMap hS e T hT_acc hT_rej]
  exact dist_map_le (sampledDist f) (uniformOfFinset S hS) (reductionMap e T)

/-- **Lemma 3.3 (`lem:reduction-general`, `random.tex:822`, exact equality form)**: Under the
additional condition that no `y ∉ S` is accepted by a unique tree `T s` (`s ∈ S`), the reduction
sampler achieves exact equality `Δ(g(Y), U_1^{|S|}) = Δ(f(Y), uniformOfFinset S)`. -/
theorem reduction_to_U1_eq {m n d k : ℕ} {S : Finset (BitString n)} (hS : S.Nonempty)
    {f : BitString m → BitString n} (hf : HasDecisionDepth d f)
    (T : BitString n → DecisionTree (Fin n) Bool)
    (hT_depth : ∀ s ∈ S, (T s).depth ≤ k)
    (hT_acc : ∀ s ∈ S, (T s).eval s = true)
    (hT_rej : ∀ s ∈ S, ∀ s' ∈ S, s' ≠ s → (T s).eval s' = false)
    (hT_off : ∀ y : BitString n, y ∉ S → (S.filter fun s => (T s).eval y = true).card ≠ 1) :
    ∃ g : BitString m → BitString S.card,
      HasDecisionDepth (k * d) g ∧
      dist (sampledDist g) (uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos)) =
        dist (sampledDist f) (uniformOfFinset S hS) := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let Φ : BitString n → BitString S.card := reductionMap e T
  let g : BitString m → BitString S.card := fun x => Φ (f x)
  refine ⟨g, hasDecisionDepth_comp_reductionMap e hf T hT_depth, ?_⟩
  have hg : sampledDist g = (sampledDist f).map Φ := by
    rw [sampledDist_eq_map, sampledDist_eq_map, PMF.map_comp]; rfl
  have hΦ_off : ∀ y : BitString n, y ∉ S → weight (Φ y) ≠ 1 := by
    intro y hy hw
    apply hT_off y hy
    have hbij : (S.filter fun s => (T s).eval y = true).card =
        (Finset.univ.filter fun r : Fin S.card => Φ y r = true).card := by
      refine Finset.card_bij (fun s hs => e.symm ⟨s, (Finset.mem_filter.1 hs).1⟩) ?_ ?_ ?_
      · intro s hs
        have hs' := Finset.mem_filter.1 hs
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        simpa [Φ, reductionMap] using hs'.2
      · intro s₁ hs₁ s₂ hs₂ heq
        have := congrArg (fun r => (e r).1) heq
        simpa using this
      · intro r hr
        refine ⟨(e r).1, Finset.mem_filter.2 ⟨(e r).2, (Finset.mem_filter.1 hr).2⟩, ?_⟩
        simp
    rw [hbij]
    exact hw
  have hΦ_mem : ∀ {s : BitString n} (hs : s ∈ S), Φ s = unitBitString (e.symm ⟨s, hs⟩) :=
    fun hs => reductionMap_on_mem e T hT_acc hT_rej hs
  have hmass_S : ∀ s ∈ S, sampledDist g (Φ s) = sampledDist f s := by
    intro s hs
    rw [hg, PMF.map_apply, tsum_eq_single s]
    · simp
    · intro y hy
      have hne : Φ s ≠ Φ y := by
        intro heq
        by_cases hyS : y ∈ S
        · rw [hΦ_mem hs, hΦ_mem hyS] at heq
          have hsym := unitBitString_injective _ heq
          have := congrArg (fun r => (e r).1) hsym
          exact hy (by simpa using this.symm)
        · have hw1 : weight (Φ y) = 1 := by
            rw [← heq, hΦ_mem hs, weight_unitBitString]
          exact hΦ_off y hyS hw1
      simp [hne]
  rw [dist_eq, dist_eq]
  congr 1
  -- Split LHS over `weightLayer S.card 1` and its complement, and RHS over `S` and `Sᶜ`.
  have hLsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (BitString S.card))
    (fun z => weight z = 1)
    (fun z => |((sampledDist g) z).toReal -
      (uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos) z).toReal|)).symm
  have hRsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (BitString n))
    (fun y => y ∈ S)
    (fun y => |((sampledDist f) y).toReal - (uniformOfFinset S hS y).toReal|)).symm
  rw [hLsplit, hRsplit]
  have hpart1 :
      ∑ z ∈ Finset.univ.filter (fun z : BitString S.card => weight z = 1),
        |((sampledDist g) z).toReal -
          (uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos) z).toReal| =
      ∑ y ∈ Finset.univ.filter (fun y : BitString n => y ∈ S),
        |((sampledDist f) y).toReal - (uniformOfFinset S hS y).toReal| := by
    have hfiltS : Finset.univ.filter (fun y : BitString n => y ∈ S) = S := by ext y; simp
    rw [hfiltS]
    refine (Finset.sum_bij (fun s _ => Φ s) ?_ ?_ ?_ ?_).symm
    · intro s hs
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hΦ_mem hs, weight_unitBitString]⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [hΦ_mem hs₁, hΦ_mem hs₂] at heq
      have := congrArg (fun r => (e r).1) (unitBitString_injective _ heq)
      simpa using this
    · intro z hz
      have hw : weight z = 1 := (Finset.mem_filter.1 hz).2
      obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.1 hw
      refine ⟨(e r₀).1, (e r₀).2, ?_⟩
      rw [hΦ_mem (e r₀).2, Equiv.symm_apply_apply]
      funext r
      have hiff : z r = true ↔ r = r₀ := by
        have := Finset.ext_iff.1 hr₀ r
        simpa [Finset.mem_filter, Finset.mem_singleton] using this
      rw [unitBitString_apply]
      cases hzr : z r <;> simp_all
    · intro s hs
      have hw1 : weight (Φ s) = 1 := by rw [hΦ_mem hs, weight_unitBitString]
      rw [hmass_S s hs, uniformSlice_apply, uniformOfFinset_apply]
      simp [hw1, hs]
  have hpart2 :
      ∑ z ∈ Finset.univ.filter (fun z : BitString S.card => ¬weight z = 1),
        |((sampledDist g) z).toReal -
          (uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos) z).toReal| =
      ∑ y ∈ Finset.univ.filter (fun y : BitString n => y ∉ S),
        |((sampledDist f) y).toReal - (uniformOfFinset S hS y).toReal| := by
    have hL : ∑ z ∈ Finset.univ.filter (fun z : BitString S.card => ¬weight z = 1),
        |((sampledDist g) z).toReal -
          (uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos) z).toReal| =
        ((sampledDist g).toOuterMeasure {z | weight z ≠ 1}).toReal := by
      rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hw : weight z = 1
      · simp [hw]
      · simp [hw, uniformSlice_apply, abs_of_nonneg ENNReal.toReal_nonneg]
    have hR : ∑ y ∈ Finset.univ.filter (fun y : BitString n => y ∉ S),
        |((sampledDist f) y).toReal - (uniformOfFinset S hS y).toReal| =
        ((sampledDist f).toOuterMeasure {y | y ∉ S}).toReal := by
      rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · simp [hy]
      · simp [hy, uniformOfFinset_apply, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [hL, hR, hg, PMF.toOuterMeasure_map_apply]
    congr 2
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hne hyS
      apply hne
      rw [hΦ_mem hyS, weight_unitBitString]
    · exact hΦ_off y
  rw [hpart1, hpart2]

/-- **Counterexample to exact equality in Lemma 3.3 without the off-`S` condition** (see
`README.md` `## Formalization Notes`): on `n = 2` with `S = {00, 11}`, depth-`1` trees
`T(00)(y) = !y 0` and `T(11)(y) = y 0`, and `f(b) = (b, !b)`, we have `Δ(f(Y), U_S) = 1`, yet the
reduction sampler `g = Φ ∘ f` maps `{01, 10}` bijectively onto `{10, 01}` and achieves
`Δ(g(Y), U_1^2) = 0 ≠ 1`. -/
theorem not_reduction_to_U1_eq_unconditional :
    let s₀ : BitString 2 := fun _ => false
    let s₁ : BitString 2 := fun _ => true
    let S : Finset (BitString 2) := {s₀, s₁}
    let T : BitString 2 → DecisionTree (Fin 2) Bool := fun s =>
      if s 0 then DecisionTree.node 0 (DecisionTree.leaf false) (DecisionTree.leaf true)
      else DecisionTree.node 0 (DecisionTree.leaf true) (DecisionTree.leaf false)
    let f : BitString 1 → BitString 2 := fun x j => if j = 0 then x 0 else !x 0
    let g : BitString 1 → BitString 2 := fun x r =>
      if r = 0 then (T s₀).eval (f x) else (T s₁).eval (f x)
    ∃ hS : S.Nonempty,
      HasDecisionDepth 1 f ∧
      (∀ s ∈ S, (T s).depth ≤ 1) ∧
      (∀ s ∈ S, (T s).eval s = true) ∧
      (∀ s ∈ S, ∀ s' ∈ S, s' ≠ s → (T s).eval s' = false) ∧
      dist (sampledDist f) (uniformOfFinset S hS) = 1 ∧
      dist (sampledDist g) (uniformSlice 2 1 (by omega)) = 0 := by
  let s₀ : BitString 2 := fun _ => false
  let s₁ : BitString 2 := fun _ => true
  let S : Finset (BitString 2) := {s₀, s₁}
  let T : BitString 2 → DecisionTree (Fin 2) Bool := fun s =>
    if s 0 then DecisionTree.node 0 (DecisionTree.leaf false) (DecisionTree.leaf true)
    else DecisionTree.node 0 (DecisionTree.leaf true) (DecisionTree.leaf false)
  let f : BitString 1 → BitString 2 := fun x j => if j = 0 then x 0 else !x 0
  let g : BitString 1 → BitString 2 := fun x r =>
    if r = 0 then (T s₀).eval (f x) else (T s₁).eval (f x)
  have hS : S.Nonempty := ⟨s₀, by simp [S]⟩
  refine ⟨hS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasDecisionDepth_iff]
    intro j
    fin_cases j
    · exact ⟨DecisionTree.node 0 (DecisionTree.leaf false) (DecisionTree.leaf true),
        fun x => by cases hx : x 0 <;> simp [hx], by decide⟩
    · exact ⟨DecisionTree.node 0 (DecisionTree.leaf true) (DecisionTree.leaf false),
        fun x => by cases hx : x 0 <;> simp [hx], by decide⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  · intro s hs s' hs' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs hs'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · -- `f` never hits `S`, so `dist (sampledDist f) (uniformOfFinset S hS) = 1`.
    have hdisj : ((sampledDist f).toOuterMeasure (S : Set (BitString 2))).toReal = 0 := by
      rw [sampledDist_eq_map, PMF.toOuterMeasure_map_apply]
      have hemp : f ⁻¹' (S : Set (BitString 2)) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_empty_iff_false, iff_false, not_or]
        constructor <;> intro h
        · have h0 := congrFun h 0
          have h1 := congrFun h 1
          cases hx : x 0 <;> simp [f, s₀, hx] at h0 h1
        · have h0 := congrFun h 0
          have h1 := congrFun h 1
          cases hx : x 0 <;> simp [f, s₁, hx] at h0 h1
      simp [hemp]
    have hge := abs_toOuterMeasure_toReal_sub_le_dist (sampledDist f) (uniformOfFinset S hS)
      (S : Set (BitString 2))
    have hU : ((uniformOfFinset S hS).toOuterMeasure (S : Set (BitString 2))).toReal = 1 := by
      rw [toOuterMeasure_uniformOfFinset_toReal]
      have hf : S.filter (fun x => x ∈ (S : Set (BitString 2))) = S := by ext x; simp
      rw [hf, div_self (Nat.cast_ne_zero.2 hS.card_pos.ne')]
    rw [hdisj, hU] at hge
    have hle : dist (sampledDist f) (uniformOfFinset S hS) ≤ 1 := by
      rw [dist_eq]
      have h1 : ∑ z : BitString 2,
          |(sampledDist f z).toReal - (uniformOfFinset S hS z).toReal| ≤
          ∑ z : BitString 2, ((sampledDist f z).toReal + (uniformOfFinset S hS z).toReal) :=
        Finset.sum_le_sum fun z _ => by
          have := abs_sub ((sampledDist f z).toReal) ((uniformOfFinset S hS z).toReal)
          rwa [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg] at this
      rw [Finset.sum_add_distrib, sum_toReal, sum_toReal] at h1
      linarith
    norm_num at hge
    linarith
  · -- `g` maps `BitString 1` bijectively onto `weightLayer 2 1`, so `sampledDist g = U_1^2`.
    suffices heq : sampledDist g = uniformSlice 2 1 (by omega) by rw [heq, dist_self]
    ext z
    rw [sampledDist_eq_map, PMF.map_apply, uniformSlice_apply]
    have hcard1 : (2 : ℕ).choose 1 = 2 := by decide
    rw [hcard1]
    have hg_eval : ∀ x : BitString 1, g x = fun r : Fin 2 => if r = 0 then !x 0 else x 0 := by
      intro x; funext r
      fin_cases r <;> cases hx : x 0 <;> simp [g, T, f, s₀, s₁, hx]
    by_cases hw : weight z = 1
    · simp only [hw, ↓reduceIte]
      let x₀ : BitString 1 := fun _ => z 1
      have hgx₀ : g x₀ = z := by
        rw [hg_eval]
        have hdiff : z 0 = !z 1 := by
          have hw' : (z 0).toNat + (z 1).toNat = 1 := by
            simpa [weight_eq_sum_toNat, Fin.sum_univ_two] using hw
          cases h0 : z 0 <;> cases h1 : z 1 <;> simp [h0, h1] at hw' ⊢
        funext r; fin_cases r <;> simp [x₀, hdiff]
      rw [tsum_eq_single x₀]
      · simp [hgx₀, uniformOfFintype_apply, Fintype.card_bool]
      · intro x hx
        have hne : z ≠ g x := by
          intro h
          apply hx
          funext i
          fin_cases i
          have h1 := congrFun h 1
          rw [hg_eval] at h1
          simpa [x₀] using h1.symm
        simp [hne]
    · simp only [hw, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      intro x
      have hwg : weight (g x) = 1 := by
        rw [hg_eval, weight_eq_sum_toNat, Fin.sum_univ_two]
        cases x 0 <;> simp
      have hne : z ≠ g x := fun h => hw (h ▸ hwg)
      simp [hne]

/-- Decision tree querying every index in `L` and returning `true` iff all queried bits are `true`.
-/
private def allOnesTree {n : ℕ} : List (Fin n) → DecisionTree (Fin n) Bool
  | [] => DecisionTree.leaf true
  | i :: is => DecisionTree.node i (DecisionTree.leaf false) (allOnesTree is)

private theorem eval_allOnesTree {n : ℕ} (L : List (Fin n)) (y : BitString n) :
    (allOnesTree L).eval y = true ↔ ∀ i ∈ L, y i = true := by
  induction L with
  | nil => simp [allOnesTree]
  | cons i is ih =>
    simp only [allOnesTree, DecisionTree.eval_node, List.mem_cons]
    cases hyi : y i
    · simp only [Bool.cond_false, DecisionTree.eval_leaf, Bool.false_eq_true, false_iff,
        not_forall]
      exact ⟨i, Or.inl rfl, by simp [hyi]⟩
    · simp only [Bool.cond_true, ih]
      constructor
      · rintro h j (rfl | hj)
        · exact hyi
        · exact h j hj
      · intro h j hj
        exact h j (Or.inr hj)

private theorem depth_allOnesTree_le {n : ℕ} (L : List (Fin n)) :
    (allOnesTree L).depth ≤ L.length := by
  induction L with
  | nil => simp [allOnesTree]
  | cons i is ih =>
    simp only [allOnesTree, DecisionTree.depth_node, DecisionTree.depth_leaf, List.length_cons]
    omega

/-- **Slice-to-`U_1` reduction (core of Corollary 3.4)**: Every decision depth-`d` sampler `f` for
`U_k^n` (`1 ≤ k ≤ n`) induces a decision depth-`(k * d)` sampler `g` for `U_1^{C(n, k)}` with the
exact same statistical distance. -/
theorem sampling_Uk_via_U1_reduction {m n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {f : BitString m → BitString n} (hf : HasDecisionDepth d f) :
    ∃ g : BitString m → BitString (n.choose k),
      HasDecisionDepth (k * d) g ∧
      dist (sampledDist g)
          (uniformSlice (n.choose k) 1 (Nat.choose_pos hkn)) =
        dist (sampledDist f) (uniformSlice n k hkn) := by
  classical
  let S : Finset (BitString n) := weightLayer n k
  have hS : S.Nonempty := weightLayer_nonempty hkn
  have hScard : S.card = n.choose k := card_weightLayer n k
  let supp (s : BitString n) : Finset (Fin n) := Finset.univ.filter fun i => s i = true
  let T (s : BitString n) : DecisionTree (Fin n) Bool := allOnesTree (supp s).toList
  have hT_eval : ∀ s y : BitString n, (T s).eval y = true ↔ supp s ⊆ supp y := by
    intro s y
    rw [eval_allOnesTree]
    simp only [Finset.mem_toList, Finset.subset_iff, supp, Finset.mem_filter, Finset.mem_univ,
      true_and]
  have hT_depth : ∀ s ∈ S, (T s).depth ≤ k := by
    intro s hs
    have hw : (supp s).card = k := mem_weightLayer.1 hs
    exact (depth_allOnesTree_le _).trans (by rw [Finset.length_toList, hw])
  have hT_acc : ∀ s ∈ S, (T s).eval s = true := fun s _ => (hT_eval s s).2 (Finset.Subset.refl _)
  have hT_rej : ∀ s ∈ S, ∀ s' ∈ S, s' ≠ s → (T s).eval s' = false := by
    intro s hs s' hs' hne
    rw [Bool.eq_false_iff, ne_eq, hT_eval]
    intro hsub
    have hcard : (supp s).card = (supp s').card := by
      rw [show (supp s).card = weight s from rfl, show (supp s').card = weight s' from rfl,
        mem_weightLayer.1 hs, mem_weightLayer.1 hs']
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    apply hne
    funext i
    have hiff : s i = true ↔ s' i = true := by
      have := Finset.ext_iff.1 heq i
      simpa [supp] using this
    cases hs1 : s i <;> cases hs2 : s' i <;> simp_all
  have hT_off : ∀ y : BitString n, y ∉ S → (S.filter fun s => (T s).eval y = true).card ≠ 1 := by
    intro y hy
    have hwy : weight y ≠ k := fun hw => hy (mem_weightLayer.2 hw)
    have hcard_eq : (S.filter fun s => (T s).eval y = true).card = (weight y).choose k := by
      have hbij : (S.filter fun s => (T s).eval y = true).card =
          ((supp y).powersetCard k).card := by
        refine Finset.card_bij (fun s _ => supp s) ?_ ?_ ?_
        · intro s hs
          have hs' := Finset.mem_filter.1 hs
          exact Finset.mem_powersetCard.2 ⟨(hT_eval s y).1 hs'.2, mem_weightLayer.1 hs'.1⟩
        · intro s₁ _ s₂ _ heq
          funext i
          have hiff : s₁ i = true ↔ s₂ i = true := by
            have := Finset.ext_iff.1 heq i
            simpa [supp] using this
          cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all
        · intro A hA
          obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.1 hA
          let s : BitString n := fun i => decide (i ∈ A)
          have hsup : supp s = A := by ext i; simp [supp, s]
          refine ⟨s, Finset.mem_filter.2 ⟨mem_weightLayer.2 (by rwa [show weight s = (supp s).card
            from rfl, hsup]), (hT_eval s y).2 (hsup ▸ hAsub)⟩, hsup⟩
      rw [hbij, Finset.card_powersetCard]; rfl
    rw [hcard_eq]
    rcases Nat.lt_or_gt_of_ne hwy with hlt | hgt
    · rw [Nat.choose_eq_zero_of_lt hlt]; omega
    · have hge : k + 1 ≤ (weight y).choose k := by
        have h1 : (k + 1).choose k ≤ (weight y).choose k := Nat.choose_le_choose k hgt
        have h2 : (k + 1).choose k = k + 1 := by rw [Nat.choose_succ_self_right]
        omega
      omega
  obtain ⟨g₀, hg₀_dd, hg₀_dist⟩ := reduction_to_U1_eq hS hf T hT_depth hT_acc hT_rej hT_off
  let cast : BitString S.card ≃ BitString (n.choose k) :=
    Equiv.arrowCongr (finCongr hScard) (Equiv.refl Bool)
  refine ⟨fun x => cast (g₀ x), ?_, ?_⟩
  · rw [hasDecisionDepth_iff] at hg₀_dd ⊢
    intro r
    obtain ⟨t, ht, hd⟩ := hg₀_dd ((finCongr hScard).symm r)
    exact ⟨t, fun x => by simpa [cast] using ht x, hd⟩
  · have hmap_g : sampledDist (fun x => cast (g₀ x)) = (sampledDist g₀).map cast := by
      rw [sampledDist_eq_map, sampledDist_eq_map, PMF.map_comp]; rfl
    have hmap_U : (uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos)).map cast =
        uniformSlice (n.choose k) 1 (Nat.choose_pos hkn) := by
      ext z
      rw [PMF.map_apply, uniformSlice_apply, tsum_eq_single (cast.symm z)]
      · have hwt : weight (cast.symm z) = weight z := by
          change weight (z ∘ finCongr hScard) = weight z
          exact weight_comp_equiv z (finCongr hScard)
        simp [uniformSlice_apply, hwt, hScard]
      · intro w hw
        have hne : z ≠ cast w := fun h => hw (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
    have hdist_eq : dist ((sampledDist g₀).map cast)
        ((uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos)).map cast) =
        dist (sampledDist g₀) (uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos)) := by
      apply le_antisymm
      · exact dist_map_le _ _ cast
      · have h1 : ((sampledDist g₀).map cast).map cast.symm = sampledDist g₀ := by
          rw [PMF.map_comp]; simp [PMF.map_id]
        have h2 : ((uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos)).map cast).map
            cast.symm = uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos) := by
          rw [PMF.map_comp]; simp [PMF.map_id]
        simpa [h1, h2] using dist_map_le ((sampledDist g₀).map cast)
          ((uniformSlice S.card 1 (Nat.succ_le_of_lt hS.card_pos)).map cast) cast.symm
    rw [hmap_g, ← hmap_U, hdist_eq, hg₀_dist, uniformSlice_eq_uniformOfFinset]

/-- Standard binomial bounds `(n / k)^k ≤ C(n, k) ≤ n^k` for `1 ≤ k ≤ n`. -/
theorem div_pow_le_choose_and_le_pow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) ∧ (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  constructor
  · have hdesc : (k.factorial : ℝ) * (n.choose k : ℝ) =
        ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      have hnat : k.factorial * n.choose k = n.descFactorial k :=
        (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      have hcast : ((k.factorial * n.choose k : ℕ) : ℝ) = ((n.descFactorial k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul] at hcast
      rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hilt : i < k := Finset.mem_range.1 hi
      rw [Nat.cast_sub (by omega)]
    have hfac : (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((k : ℝ) - (i : ℝ)) := by
      have hnat : k.descFactorial k = k.factorial := Nat.descFactorial_self k
      have hcast : ((k.factorial : ℕ) : ℝ) = ((k.descFactorial k : ℕ) : ℝ) := by
        exact_mod_cast hnat.symm
      rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hilt : i < k := Finset.mem_range.1 hi
      rw [Nat.cast_sub (by omega)]
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    rw [← mul_le_mul_iff_right₀ hfac_pos]
    have hprod_le : (∏ i ∈ Finset.range k, ((n : ℝ) / (k : ℝ)) * ((k : ℝ) - (i : ℝ))) ≤
        ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      have hgen : ∀ S : Finset ℕ, (∀ i ∈ S, i < k) →
          (∏ i ∈ S, ((n : ℝ) / (k : ℝ)) * ((k : ℝ) - (i : ℝ))) ≤
          ∏ i ∈ S, ((n : ℝ) - (i : ℝ)) := by
        intro S
        induction S using Finset.induction with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hlt
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have halt : a < k := hlt a (Finset.mem_insert_self a s)
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
          have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have hka : (0 : ℝ) ≤ (k : ℝ) - (a : ℝ) := by
            have : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast halt.le
            linarith
          have hhead : ((n : ℝ) / (k : ℝ)) * ((k : ℝ) - (a : ℝ)) ≤ (n : ℝ) - (a : ℝ) := by
            rw [mul_sub, div_mul_cancel₀ _ hkpos.ne']
            have h1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hkpos).2 hknR
            nlinarith
          have htail_nn : 0 ≤ ∏ i ∈ s, ((n : ℝ) / (k : ℝ)) * ((k : ℝ) - (i : ℝ)) :=
            Finset.prod_nonneg fun i hi => by
              have hilt : i < k := hlt i (Finset.mem_insert_of_mem hi)
              have hki : (0 : ℝ) ≤ (k : ℝ) - (i : ℝ) := by
                have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hilt.le
                linarith
              positivity
          have hhead_nn : 0 ≤ (n : ℝ) - (a : ℝ) := by
            have : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a ≤ n)
            linarith
          exact mul_le_mul hhead (ih fun i hi => hlt i (Finset.mem_insert_of_mem hi))
            htail_nn hhead_nn
      exact hgen (Finset.range k) (fun i hi => Finset.mem_range.1 hi)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← hfac, ← hdesc] at hprod_le
    linarith
  · have hdesc : (k.factorial : ℝ) * (n.choose k : ℝ) =
        ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      have hnat : k.factorial * n.choose k = n.descFactorial k :=
        (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      have hcast : ((k.factorial * n.choose k : ℕ) : ℝ) = ((n.descFactorial k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul] at hcast
      rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hilt : i < k := Finset.mem_range.1 hi
      rw [Nat.cast_sub (by omega)]
    have hprod : (∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ))) ≤ (n : ℝ) ^ k := by
      have hgen : ∀ S : Finset ℕ, (∀ i ∈ S, i < k) →
          (∏ i ∈ S, ((n : ℝ) - (i : ℝ))) ≤ (n : ℝ) ^ S.card := by
        intro S
        induction S using Finset.induction with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hlt
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          have htail_nn : 0 ≤ ∏ i ∈ s, ((n : ℝ) - (i : ℝ)) :=
            Finset.prod_nonneg fun i hi => by
              have hilt : i < k := hlt i (Finset.mem_insert_of_mem hi)
              have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : i ≤ n)
              linarith
          exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) a])
            (ih fun i hi => hlt i (Finset.mem_insert_of_mem hi)) htail_nn (Nat.cast_nonneg n)
      simpa using hgen (Finset.range k) (fun i hi => Finset.mem_range.1 hi)
    have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hnn : (0 : ℝ) ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Elementary growth bound: for every `δ > 0`, `Real.log x ≤ x ^ δ` for all sufficiently large
real `x ≥ 1`. -/
private theorem exists_log_le_rpow' {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → Real.log x ≤ x ^ δ := by
  let X₀ : ℝ := max 1 (Real.exp (2 / δ ^ 2))
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := by linarith
  have hlog_x : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h2 : 2 / δ ^ 2 ≤ Real.log x := by
    have h1 : Real.exp (2 / δ ^ 2) ≤ x := le_trans (le_max_right _ _) hx
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hlog
  rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
  have hsq : 1 + (δ * Real.log x) + (δ * Real.log x) ^ 2 / 2 ≤ Real.exp (δ * Real.log x) := by
    have h := Real.sum_le_exp_of_nonneg (x := δ * Real.log x) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith
  have hquad : Real.log x ≤ (δ * Real.log x) ^ 2 / 2 := by
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hmul : 2 ≤ δ ^ 2 * Real.log x := by
      have := mul_le_mul_of_nonneg_left h2 hδ2.le
      rwa [mul_div_cancel₀ _ hδ2.ne'] at this
    have hmul2 : 2 * Real.log x ≤ (δ ^ 2 * Real.log x) * Real.log x :=
      mul_le_mul_of_nonneg_right hmul hlog_x
    linarith [show (δ * Real.log x) ^ 2 = (δ ^ 2 * Real.log x) * Real.log x by ring]
  have h1 : 0 ≤ δ * Real.log x := by positivity
  linarith

/-- **Corollary 3.4 (`cor:Uk-main`, `random.tex:843`, subpolynomial regime)**: There exist universal
constants `τ' > 0` and `c > 0` such that for every `ε ∈ (0, 1)` and all sufficiently large `n`,
every decision depth-`d` sampler with `d ≤ τ' * (log n)^ε` produces a distribution at distance at
least `1 - n^(-c * k)` from `U_k^n` for all `k ∈ [log n, 2^((log n)^(1 - ε))]`. -/
theorem subpoly_sampling_Uk_lower_bound :
    ∃ (τ' c : ℝ), 0 < τ' ∧ 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
          ∀ (k : ℕ) (hk : k ≤ n),
            Real.log (n : ℝ) ≤ (k : ℝ) →
            (k : ℝ) ≤ (2 : ℝ) ^ (Real.log (n : ℝ)) ^ (1 - ε) →
            ∀ (m d : ℕ) (f : BitString m → BitString n),
              HasDecisionDepth d f →
              (d : ℝ) ≤ τ' * (Real.log (n : ℝ)) ^ ε →
              1 - (n : ℝ) ^ (-c * (k : ℝ)) ≤ dist (sampledDist f) (uniformSlice n k hk) := by
  obtain ⟨τ₁, c₁, N₁, hτ₁, hc₁, hU1⟩ := decisionDepth_sampling_U1_lower_bound
  refine ⟨τ₁ / 4, c₁ / 2, by positivity, by positivity, fun ε hε0 hε1 => ?_⟩
  obtain ⟨X₁, hX₁, hlog_rpow⟩ := exists_log_le_rpow' (show (0 : ℝ) < 1 - ε by linarith)
  -- Ensure `log n ≥ max X₁ (max 4 ((2 : ℝ) ^ (1 / ε)))` and `n ≥ max N₁ 16`.
  let L₀ : ℝ := max (max X₁ 4) ((2 : ℝ) ^ (1 / ε))
  let N₀ : ℕ := max (max N₁ 16) (Nat.ceil (Real.exp L₀) + 1)
  refine ⟨N₀, fun n hn k hk hk_lo hk_hi m d f hf hd => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlogn_ge : L₀ ≤ Real.log (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp L₀) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : Real.exp L₀ ≤ (n : ℝ) := by
      have h3 : (Nat.ceil (Real.exp L₀) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (Real.exp L₀)]
    have hlog := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at hlog
  have hlogn_4 : (4 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogn_ge)
  have hlogn_X₁ : X₁ ≤ Real.log (n : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogn_ge)
  have hlogn_2ε : (2 : ℝ) ^ (1 / ε) ≤ Real.log (n : ℝ) :=
    le_trans (le_max_right _ _) hlogn_ge
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hkeq : k = 0 := by omega
    subst hkeq; simp at hk_lo; linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  -- Show `(log n)^(1 - ε) ≤ (1 / 2) * log n` (so `k ≤ n^(1 / 2)`).
  have hpow_half : (Real.log (n : ℝ)) ^ (1 - ε) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have h2_le : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ ε := by
      have := Real.rpow_le_rpow (by positivity) hlogn_2ε hε0.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε0.ne',
        Real.rpow_one] at this
      exact this
    have hmul := mul_le_mul_of_nonneg_left h2_le
      (by positivity : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 - ε))
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < Real.log (n : ℝ))] at hmul
    have h1 : (1 - ε) + ε = 1 := by ring
    rw [h1, Real.rpow_one] at hmul
    linarith
  have hlogk_le : Real.log (k : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 - ε) := by
    have h1 := Real.log_le_log hk_pos hk_hi
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hpow_nn : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 - ε) := by positivity
    nlinarith
  have hk_le_sqrt : (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.exp_log hk_pos, Real.rpow_def_of_pos hn_pos, mul_comm]
    exact Real.exp_le_exp.2 (hlogk_le.trans hpow_half)
  -- Apply `sampling_Uk_via_U1_reduction` and `decisionDepth_sampling_U1_lower_bound`.
  obtain ⟨g, hg_dd, hg_dist⟩ := sampling_Uk_via_U1_reduction hk1 hk hf
  let N : ℕ := n.choose k
  have hchoose := div_pow_le_choose_and_le_pow hk1 hk
  have hN_ge_rpow : (n : ℝ) ^ ((k : ℝ) / 2) ≤ (N : ℝ) := by
    have hdiv : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      calc (n : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hk_le_sqrt (by positivity)
        _ = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
    calc (n : ℝ) ^ ((k : ℝ) / 2)
        = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ ((n : ℝ) / (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hdiv k
      _ ≤ (N : ℝ) := hchoose.1
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge_rpow
  have hN_ge_N₁ : N₁ ≤ N := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by linarith
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
        _ ≤ (N : ℝ) := hN_ge_rpow
    have hnat : n ≤ N := by exact_mod_cast hn_le_N
    exact hnN₁.trans hnat
  have hlogN_ge : ((k : ℝ) / 2) * Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hN_ge_rpow
    rwa [Real.log_rpow hn_pos] at h
  have hlogN_le : Real.log (N : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_log hN_pos hchoose.2
    rwa [Real.log_pow] at h
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : 0 < ((k : ℝ) / 2) * Real.log (n : ℝ) := by positivity
    linarith
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    have : 1 < Real.log (N : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by linarith
      nlinarith
    exact Real.log_pos this
  have hloglogN_le : Real.log (Real.log (N : ℝ)) ≤ 2 * (Real.log (n : ℝ)) ^ (1 - ε) := by
    have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log ((k : ℝ) * Real.log (n : ℝ)) :=
      Real.log_le_log hlogN_pos hlogN_le
    rw [Real.log_mul hk_pos.ne' (by linarith : (0 : ℝ) < Real.log (n : ℝ)).ne'] at h1
    have h2 : Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ (1 - ε) :=
      hlog_rpow (Real.log (n : ℝ)) hlogn_X₁
    linarith
  have hkd_le : ((k * d : ℕ) : ℝ) ≤
      τ₁ * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
    rw [Nat.cast_mul]
    have h1 : (k : ℝ) * (d : ℝ) ≤ (k : ℝ) * ((τ₁ / 4) * (Real.log (n : ℝ)) ^ ε) :=
      mul_le_mul_of_nonneg_left hd hk_pos.le
    have h2 : (k : ℝ) * ((τ₁ / 4) * (Real.log (n : ℝ)) ^ ε) =
        (τ₁ * (((k : ℝ) / 2) * Real.log (n : ℝ))) / (2 * (Real.log (n : ℝ)) ^ (1 - ε)) := by
      have hpos : (0 : ℝ) < (Real.log (n : ℝ)) ^ (1 - ε) := by positivity
      rw [eq_div_iff (by positivity)]
      have hadd : (Real.log (n : ℝ)) ^ ε * (Real.log (n : ℝ)) ^ (1 - ε) = Real.log (n : ℝ) := by
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < Real.log (n : ℝ))]
        have : ε + (1 - ε) = 1 := by ring
        rw [this, Real.rpow_one]
      calc (k : ℝ) * (τ₁ / 4 * (Real.log (n : ℝ)) ^ ε) * (2 * (Real.log (n : ℝ)) ^ (1 - ε))
          = (k : ℝ) * (τ₁ / 2) * ((Real.log (n : ℝ)) ^ ε * (Real.log (n : ℝ)) ^ (1 - ε)) := by ring
        _ = (k : ℝ) * (τ₁ / 2) * Real.log (n : ℝ) := by rw [hadd]
        _ = τ₁ * ((k : ℝ) / 2 * Real.log (n : ℝ)) := by ring
    have h3 : (τ₁ * (((k : ℝ) / 2) * Real.log (n : ℝ))) / (2 * (Real.log (n : ℝ)) ^ (1 - ε)) ≤
        τ₁ * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogN_ge hτ₁.le)
        hloglogN_pos hloglogN_le
    linarith
  have hmain := hU1 N (Nat.choose_pos hk) hN_ge_N₁ m (k * d) g hg_dd hkd_le
  have hN_err : (N : ℝ) ^ (-c₁) ≤ (n : ℝ) ^ (-(c₁ / 2) * (k : ℝ)) := by
    calc (N : ℝ) ^ (-c₁)
        ≤ ((n : ℝ) ^ ((k : ℝ) / 2)) ^ (-c₁) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge_rpow (by linarith)
      _ = (n : ℝ) ^ (-(c₁ / 2) * (k : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  rw [← hg_dist]
  linarith

/-- **Corollary 3.4 (`cor:Uk-main`, `random.tex:847`, small-weight regime `1 ≤ k < log₂ n`)**:
There exist universal constants `τ' > 0`, `c > 0`, and `N₀` such that for all `n ≥ N₀` and every
`1 ≤ k` with `(k : ℝ) < Real.log n / Real.log 2`, every decision depth-`d` sampler (hence every
`d`-local sampler) with `d ≤ τ' * log n / log log n` (in particular `d ≤ τ' * (log n)^ε / log log n`
for any `ε ∈ (0, 1)`) outputs a distribution at distance at least `1 - n^(-c * k)` from `U_k^n`. -/
theorem small_weight_sampling_Uk_lower_bound :
    ∃ (τ' c : ℝ) (N₀ : ℕ), 0 < τ' ∧ 0 < c ∧
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n),
          (k : ℝ) < Real.log (n : ℝ) / Real.log 2 →
          ∀ (m d : ℕ) (f : BitString m → BitString n),
            HasDecisionDepth d f →
            (d : ℝ) ≤ τ' * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) →
            1 - (n : ℝ) ^ (-c * (k : ℝ)) ≤ dist (sampledDist f) (uniformSlice n k hkn) := by
  obtain ⟨τ₁, c₁, N₁, hτ₁, hc₁, hU1⟩ := decisionDepth_sampling_U1_lower_bound
  let N₀ : ℕ := max (max N₁ 10000) (Nat.ceil (Real.exp (Real.exp 4)) + 1)
  refine ⟨τ₁ / 6, c₁ / 2, N₀, by positivity, by positivity,
    fun n hn k hk1 hkn hk_lt m d f hf hd => ?_⟩
  have hn10000 : 10000 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      rw [abs_le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) this
  have hloglog_gt : (4 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    have hexp : Real.exp (Real.exp 4) < (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (Real.exp 4)) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (Nat.ceil (Real.exp (Real.exp 4)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (Real.exp (Real.exp 4))]
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at h1
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogn_gt : (50 : ℝ) < Real.log (n : ℝ) := by
    have he4 : (50 : ℝ) < Real.exp 4 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by
        have hb := Real.exp_bound (x := 1) (n := 6) (by norm_num) (by norm_num)
        rw [abs_le] at hb
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
        norm_num at hb; linarith
      have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
    have hexp : Real.exp (Real.exp 4) < (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (Real.exp 4)) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (Nat.ceil (Real.exp (Real.exp 4)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (Real.exp (Real.exp 4))]
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at h1
    linarith
  have hk_lt_2log : (k : ℝ) < 2 * Real.log (n : ℝ) := by
    have h1 : Real.log (n : ℝ) / Real.log 2 < Real.log (n : ℝ) / (1 / 2) :=
      div_lt_div_of_pos_left (by linarith) (by norm_num) hlog2_gt
    linarith
  have hk_le_sqrt : (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    -- `2 * log n ≤ √n` since `√n = exp ((log n)/2) ≥ (log n)^2 / 8 ≥ 2 * log n` for `log n > 50`.
    have hsq : 1 + (Real.log (n : ℝ) / 2) + (Real.log (n : ℝ) / 2) ^ 2 / 2 ≤
        Real.exp (Real.log (n : ℝ) / 2) := by
      have h := Real.sum_le_exp_of_nonneg (x := Real.log (n : ℝ) / 2) (by linarith) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) = Real.exp (Real.log (n : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    rw [hrpow]; nlinarith
  obtain ⟨g, hg_dd, hg_dist⟩ := sampling_Uk_via_U1_reduction hk1 hkn hf
  let N : ℕ := n.choose k
  have hchoose := div_pow_le_choose_and_le_pow hk1 hkn
  have hN_ge_rpow : (n : ℝ) ^ ((k : ℝ) / 2) ≤ (N : ℝ) := by
    have hdiv : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      calc (n : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hk_le_sqrt (by positivity)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    calc (n : ℝ) ^ ((k : ℝ) / 2)
        = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ ((n : ℝ) / (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hdiv k
      _ ≤ (N : ℝ) := hchoose.1
  have hN_ge_N₁ : N₁ ≤ N := by
    have hge : n ≤ N := by
      calc n = n.choose 1 := (Nat.choose_one_right n).symm
        _ ≤ n.choose k := by
          -- Either `k = 1` (`= n`), or `2 ≤ k ≤ n / 2` (`n.choose k ≥ (n/k)^k ≥ n`!).
          rcases eq_or_lt_of_le hk1 with rfl | hk2
          · exact le_rfl
          · have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            have hnR : (n : ℝ) ≤ (N : ℝ) := by
              calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (n : ℝ) ^ ((k : ℝ) / 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
                    (by linarith)
                _ ≤ (N : ℝ) := hN_ge_rpow
            rw [Nat.choose_one_right]
            exact_mod_cast hnR
    exact hnN₁.trans hge
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge_rpow
  have hlogN_ge : ((k : ℝ) / 2) * Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hN_ge_rpow
    rwa [Real.log_rpow hn_pos] at h
  have hlogN_le : Real.log (N : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_log hN_pos hchoose.2
    rwa [Real.log_pow] at h
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : 0 < ((k : ℝ) / 2) * Real.log (n : ℝ) := by positivity
    linarith
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := by
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : 1 < Real.log (N : ℝ) := by nlinarith
    exact Real.log_pos this
  have hloglogN_le : Real.log (Real.log (N : ℝ)) ≤ 3 * Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (2 * (Real.log (n : ℝ)) ^ 2) := by
      refine Real.log_le_log hlogN_pos (hlogN_le.trans ?_)
      nlinarith
    have h2 : Real.log (2 * (Real.log (n : ℝ)) ^ 2) =
        Real.log 2 + 2 * Real.log (Real.log (n : ℝ)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    linarith
  have hkd_le : ((k * d : ℕ) : ℝ) ≤
      τ₁ * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
    rw [Nat.cast_mul]
    have h1 : (k : ℝ) * (d : ℝ) ≤
        (k : ℝ) * ((τ₁ / 6) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hd hk_pos.le
    have h2 : (k : ℝ) * ((τ₁ / 6) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
        (τ₁ * (((k : ℝ) / 2) * Real.log (n : ℝ))) / (3 * Real.log (Real.log (n : ℝ))) := by ring
    have h3 : (τ₁ * (((k : ℝ) / 2) * Real.log (n : ℝ))) / (3 * Real.log (Real.log (n : ℝ))) ≤
        τ₁ * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogN_ge hτ₁.le)
        hloglogN_pos hloglogN_le
    linarith
  have hmain := hU1 N (Nat.choose_pos hkn) hN_ge_N₁ m (k * d) g hg_dd hkd_le
  have hN_err : (N : ℝ) ^ (-c₁) ≤ (n : ℝ) ^ (-(c₁ / 2) * (k : ℝ)) := by
    calc (N : ℝ) ^ (-c₁)
        ≤ ((n : ℝ) ^ ((k : ℝ) / 2)) ^ (-c₁) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge_rpow (by linarith)
      _ = (n : ℝ) ^ (-(c₁ / 2) * (k : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  rw [← hg_dist]
  linarith


end Papers.arxiv_2305_04363
