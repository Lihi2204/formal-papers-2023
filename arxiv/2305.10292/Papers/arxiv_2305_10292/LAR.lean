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

public import Papers.arxiv_2305_10292.LA
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (`LAR`): Randomized Linear-Query `16.034`-Approximation

This module formalizes Algorithm 2 (`alg:laran`, `main.tex:301-325`) and Theorem 2 (`theo:lar`,
`main.tex:328-331`) of Pham, Tran, Ha, and Thai, *Linear Query Approximation Algorithms for
Non-monotone Submodular Maximization under Knapsack Constraint* (`arXiv:2305.10292`).

## Main definitions

* `Papers.arxiv_2305_10292.larP`, `Papers.arxiv_2305_10292.larAlpha`:
  canonical parameters `p = √2 - 1` and `α = √(2 + 2√2)`.
* `Papers.arxiv_2305_10292.larLoopPMF`, `Papers.arxiv_2305_10292.larAlg`:
  exact `PMF` semantics of Algorithm 2 (`LAR`).
* `Papers.arxiv_2305_10292.larLoopProg`, `Papers.arxiv_2305_10292.larProg`:
  randomized value-oracle query program (`RandValProg α (Finset α)`) for Algorithm 2 (`LAR`).

## Main results

* `Papers.arxiv_2305_10292.evalRandProg_larProg`: agreement between `larProg` and `larAlg`.
* `Papers.arxiv_2305_10292.larAlg_feasible`: every outcome in the support of `larAlg` is
  feasible (`S ⊆ V` and `c(S) ≤ B`).
* `Papers.arxiv_2305_10292.lar_parametric_approx`: general expected approximation bound for any
  `p ∈ (0, 1)` and `α > 0`, sharpening the split `O = O₁ ∪ O₂` via `c(O₁) < B / 2` whenever
  `O₂ ≠ ∅`.
* `Papers.arxiv_2305_10292.lar_theorem_2_approx`: Theorem 2 (`theo:lar`),
  `f O ≤ 16.034 * E[f (larAlg ...)]` at `p = √2 - 1`, `α = √(2 + 2√2)`.
* `Papers.arxiv_2305_10292.lar_theorem_2_queries`: Theorem 2 (`theo:lar`), worst-case `O(n)`
  value-oracle query complexity (`≤ 2 * n + 3`).
-/

public section

open Cslib.Algorithms.Lean.Submodular
open Cslib.Query
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2305_10292

/-! ## Canonical parameters `p = √2 - 1` and `α = √(2 + 2√2)` -/

theorem sqrt_two_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Sampling probability `p = √2 - 1` for Algorithm 2 (`LAR`). -/
noncomputable def larP : ℝ≥0 :=
  ⟨Real.sqrt 2 - 1, by linarith [sqrt_two_bounds.1]⟩

theorem larP_coe : (larP : ℝ) = Real.sqrt 2 - 1 := by rfl

theorem larP_le_one : larP ≤ 1 := by
  change (Real.sqrt 2 - 1 : ℝ) ≤ 1
  linarith [sqrt_two_bounds.2]

theorem larP_pos : (0 : ℝ) < (larP : ℝ) := by
  change (0 : ℝ) < Real.sqrt 2 - 1
  linarith [sqrt_two_bounds.1]

theorem larP_lt_one : (larP : ℝ) < 1 := by
  change Real.sqrt 2 - 1 < 1
  linarith [sqrt_two_bounds.2]

/-- Density threshold parameter `α = √(2 + 2√2)` for Algorithm 2 (`LAR`). -/
noncomputable def larAlpha : ℝ :=
  Real.sqrt (2 + 2 * Real.sqrt 2)

theorem larAlpha_bounds : (2.1973 : ℝ) < larAlpha ∧ larAlpha < 2.1975 := by
  unfold larAlpha
  have hs := sqrt_two_bounds
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

theorem larAlpha_pos : 0 < larAlpha := by
  linarith [larAlpha_bounds.1]

/-! ## Algorithm 2 (`LAR`): `PMF` semantics and randomized query program -/

/-- Main randomized loop of Algorithm 2 (`LAR`), scanning elements of `V₁` and independently
sampling each with probability `p`. -/
noncomputable def larLoopPMF {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ) :
    List α → List α → PMF (List α)
  | [], sl => PMF.pure sl
  | e :: rest, sl =>
      (coinPMF p hp).bind fun b =>
        if b then
          if a * (f sl.toFinset / B) ≤ marginalGain f sl.toFinset e / c e then
            larLoopPMF f c B p hp a rest (sl ++ [e])
          else
            larLoopPMF f c B p hp a rest sl
        else
          larLoopPMF f c B p hp a rest sl

/-- Pure `PMF` semantics of Algorithm 2 (`LAR`, `alg:laran`, `main.tex:301-325`). -/
noncomputable def larAlg {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ)
    (xs : List α) : PMF (Finset α) :=
  let emax := (maxSingleton f xs.eraseDups).1
  PMF.map (fun sl =>
    let S' := bestSuffix c B sl
    if f S' < f emax then emax else S')
    (larLoopPMF f c B p hp a (smallCostList c B xs) [])

@[simp] theorem larLoopPMF_nil {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ) (sl : List α) :
    larLoopPMF f c B p hp a [] sl = PMF.pure sl := by rfl

theorem larLoopPMF_cons {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ)
    (e : α) (rest sl : List α) :
    larLoopPMF f c B p hp a (e :: rest) sl =
      (coinPMF p hp).bind fun b =>
        if b then
          if a * (f sl.toFinset / B) ≤ marginalGain f sl.toFinset e / c e then
            larLoopPMF f c B p hp a rest (sl ++ [e])
          else
            larLoopPMF f c B p hp a rest sl
        else
          larLoopPMF f c B p hp a rest sl := by rfl

theorem larLoopPMF_append {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ)
    (l₁ l₂ sl : List α) :
    larLoopPMF f c B p hp a (l₁ ++ l₂) sl =
      (larLoopPMF f c B p hp a l₁ sl).bind (larLoopPMF f c B p hp a l₂) := by
  induction l₁ generalizing sl with
  | nil => simp [larLoopPMF]
  | cons e rest ih =>
      simp only [List.cons_append, larLoopPMF, PMF.bind_bind]
      congr 1; funext b
      cases b with
      | false => simpa using ih sl
      | true =>
          simp only [↓reduceIte]
          split_ifs
          · exact ih (sl ++ [e])
          · exact ih sl

theorem larAlg_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ) (xs : List α) :
    larAlg f c B p hp a xs =
      let emax := (maxSingleton f xs.eraseDups).1
      PMF.map (fun sl =>
        let S' := bestSuffix c B sl
        if f S' < f emax then emax else S')
        (larLoopPMF f c B p hp a (smallCostList c B xs) []) := by rfl

/-- Randomized value-oracle query loop for Algorithm 2 (`LAR`). -/
noncomputable def larLoopProg {α : Type} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ) :
    List α → List α × ℝ → RandValProg α (List α × ℝ)
  | [], st => pure st
  | e :: rest, (sl, vS) => do
      let b ← flipCoin p hp
      if b then
        let vS' ← askVal (insert e sl.toFinset)
        if a * (vS / B) ≤ (vS' - vS) / c e then
          larLoopProg c B p hp a rest (sl ++ [e], vS')
        else
          larLoopProg c B p hp a rest (sl, vS)
      else
        larLoopProg c B p hp a rest (sl, vS)

/-- Randomized value-oracle query program for Algorithm 2 (`LAR`). -/
noncomputable def larProg {α : Type} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ) (xs : List α) :
    RandValProg α (Finset α) := do
  let (emax, vemax) ← maxSingletonM askVal xs.eraseDups
  let v0 ← askVal ∅
  let (sl, _) ← larLoopProg c B p hp a (smallCostList c B xs) ([], v0)
  let S' := bestSuffix c B sl
  let vS' ← askVal S'
  pure (if vS' < vemax then emax else S')

/-! ## Support invariants, feasibility, and query complexity -/

theorem larLoopPMF_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ)
    (rem sl : List α) :
    (larLoopPMF f c B p hp a rem sl).support.Finite := by
  induction rem generalizing sl with
  | nil => simp [larLoopPMF]
  | cons e rest ih =>
    simp only [larLoopPMF, PMF.support_bind]
    exact (Set.toFinite _).biUnion fun b _ => by
      split_ifs <;> exact ih _

theorem larAlg_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ)
    (xs : List α) :
    (larAlg f c B p hp a xs).support.Finite := by
  unfold larAlg
  rw [PMF.support_map]
  exact (larLoopPMF_support_finite f c B p hp a (smallCostList c B xs) []).image _

/-- Structural invariant on every output list `sl_end` in the support of `larLoopPMF`. -/
private theorem larLoopPMF_support_spec {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B a : ℝ} {p : ℝ≥0} {hp : p ≤ 1}
    {V1 : Finset α} (hc_pos : ∀ e ∈ V1, 0 < c e) :
    ∀ (rem sl : List α),
      rem.Nodup →
      sl.Nodup →
      (∀ e ∈ rem, e ∈ V1) →
      sl.toFinset ⊆ V1 →
      (∀ e ∈ rem, e ∉ sl) →
      (∀ k (hk : k < sl.length),
        a * (c (sl[k]'hk) / B) * f (prefixFinset sl k) ≤
          marginalGain f (prefixFinset sl k) (sl[k]'hk)) →
      ∀ sl_end ∈ (larLoopPMF f c B p hp a rem sl).support,
        sl_end.Nodup ∧
        sl_end.toFinset ⊆ V1 ∧
        sl.toFinset ⊆ sl_end.toFinset ∧
        (∀ x ∈ sl_end, x ∈ sl ∨ x ∈ rem) ∧
        (∀ k (hk : k < sl_end.length),
          a * (c (sl_end[k]'hk) / B) * f (prefixFinset sl_end k) ≤
            marginalGain f (prefixFinset sl_end k) (sl_end[k]'hk)) ∧
        (∀ t ≤ sl.length, prefixFinset sl_end t = prefixFinset sl t) := by
  intro rem
  induction rem with
  | nil =>
    intro sl _ hsl_nodup _ hsl_sub _ hstep sl_end hmem
    simp only [larLoopPMF, PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hsl_nodup, hsl_sub, Finset.Subset.refl _, fun x hx => Or.inl hx, hstep, fun _ _ => rfl⟩
  | cons e rest ih =>
    intro sl hrem_nodup hsl_nodup hrem_V1 hsl_sub hfresh hstep sl_end hmem
    obtain ⟨he_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hrem_nodup
    have he_V1 : e ∈ V1 := hrem_V1 e (List.mem_cons_self ..)
    have he_not_sl : e ∉ sl := hfresh e (List.mem_cons_self ..)
    have hrest_V1 : ∀ x ∈ rest, x ∈ V1 := fun x hx => hrem_V1 x (List.mem_cons_of_mem e hx)
    have hrest_fresh : ∀ x ∈ rest, x ∉ sl := fun x hx => hfresh x (List.mem_cons_of_mem e hx)
    simp only [larLoopPMF, PMF.mem_support_bind_iff] at hmem
    obtain ⟨b, _, hmem'⟩ := hmem
    by_cases hb : b = true
    · subst hb
      simp only [↓reduceIte] at hmem'
      by_cases hcond : a * (f sl.toFinset / B) ≤ marginalGain f sl.toFinset e / c e
      · simp only [hcond, ↓reduceIte] at hmem'
        have hnodup' : (sl ++ [e]).Nodup :=
          List.nodup_append.mpr ⟨hsl_nodup, List.nodup_singleton e, fun x hx y hy hxy => by
            subst hxy; rw [List.mem_singleton.mp hy] at hx; exact he_not_sl hx⟩
        have hsub' : (sl ++ [e]).toFinset ⊆ V1 := by
          intro x hx
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
            Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          rcases hx with hx | rfl
          · exact hsl_sub hx
          · exact he_V1
        have hfresh' : ∀ x ∈ rest, x ∉ sl ++ [e] := by
          intro x hx
          have hne : x ≠ e := fun h => he_not_rest (h ▸ hx)
          simp [hrest_fresh x hx, hne]
        have hstep' : ∀ k (hk : k < (sl ++ [e]).length),
            a * (c ((sl ++ [e])[k]'hk) / B) * f (prefixFinset (sl ++ [e]) k) ≤
              marginalGain f (prefixFinset (sl ++ [e]) k) ((sl ++ [e])[k]'hk) := by
          intro k hk
          by_cases hkl : k < sl.length
          · rw [List.getElem_append_left hkl, prefixFinset_append_of_le sl [e] (le_of_lt hkl)]
            exact hstep k hkl
          · have hkeq : k = sl.length := by simp at hk; omega
            subst hkeq
            have hget : (sl ++ [e])[sl.length]'hk = e := by simp
            have hpref : prefixFinset (sl ++ [e]) sl.length = sl.toFinset :=
              prefixFinset_append_length sl [e]
            rw [hget, hpref]
            have h1 := (le_div_iff₀ (hc_pos e he_V1)).mp hcond
            linarith [show a * (c e / B) * f sl.toFinset = a * (f sl.toFinset / B) * c e by ring]
        obtain ⟨hn, hs, hss, hmem_or, hst, hpref⟩ :=
          ih (sl ++ [e]) hrest_nodup hnodup' hrest_V1 hsub' hfresh' hstep' sl_end hmem'
        refine ⟨hn, hs, (by intro x hx; simp [hx] : sl.toFinset ⊆ (sl ++ [e]).toFinset).trans hss,
          ?_, hst, ?_⟩
        · intro x hx
          rcases hmem_or x hx with hx1 | hx2
          · simp only [List.mem_append, List.mem_singleton] at hx1
            rcases hx1 with hx1 | rfl
            · exact Or.inl hx1
            · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem e hx2)
        · intro t ht
          have ht' : t ≤ (sl ++ [e]).length := by simp; omega
          rw [hpref t ht']
          exact prefixFinset_append_of_le sl [e] ht
      · simp only [hcond, ↓reduceIte] at hmem'
        obtain ⟨hn, hs, hss, hmem_or, hst, hpref⟩ :=
          ih sl hrest_nodup hsl_nodup hrest_V1 hsl_sub hrest_fresh hstep sl_end hmem'
        exact ⟨hn, hs, hss, fun x hx => (hmem_or x hx).imp id (List.mem_cons_of_mem e), hst, hpref⟩
    · simp only [hb] at hmem'
      obtain ⟨hn, hs, hss, hmem_or, hst, hpref⟩ :=
        ih sl hrest_nodup hsl_nodup hrest_V1 hsl_sub hrest_fresh hstep sl_end hmem'
      exact ⟨hn, hs, hss, fun x hx => (hmem_or x hx).imp id (List.mem_cons_of_mem e), hst, hpref⟩

/-- Feasibility of Algorithm 2 (`LAR`): every output in the support is a feasible knapsack
solution (`S ⊆ V` and `c(S) ≤ B`). -/
theorem larAlg_feasible {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {c : α → ℝ} {B a : ℝ} {p : ℝ≥0} {hp : p ≤ 1} {xs : List α}
    (hB : 0 ≤ B) (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B)
    {S : Finset α} (hS : S ∈ (larAlg f c B p hp a xs).support) :
    S ⊆ xs.toFinset ∧ modularSum c S ≤ B := by
  have hV1_nodup : (smallCostList c B xs).Nodup := smallCostList_nodup c B xs
  have hV1_sub : (smallCostList c B xs).toFinset ⊆ xs.toFinset :=
    smallCostList_toFinset_subset c B xs
  have hc_V1 : ∀ e ∈ (smallCostList c B xs).toFinset, 0 < c e :=
    fun e he => hc_pos e (List.mem_toFinset.mp (hV1_sub he))
  simp only [larAlg, PMF.support_map, Set.mem_image] at hS
  obtain ⟨sl, hsl_supp, rfl⟩ := hS
  have hspec := larLoopPMF_support_spec (f := f) (c := c) (B := B) (a := a) (p := p) (hp := hp)
    hc_V1 (smallCostList c B xs) [] hV1_nodup List.nodup_nil
    (fun e he => List.mem_toFinset.mpr he) (Finset.empty_subset _)
    (fun _ _ => List.not_mem_nil) (fun _ hk => absurd hk (Nat.not_lt_zero _)) sl hsl_supp
  have hS'_sub : bestSuffix c B sl ⊆ xs.toFinset :=
    (bestSuffix_subset c B sl).trans (hspec.2.1.trans hV1_sub)
  have hS'_cost : modularSum c (bestSuffix c B sl) ≤ B := bestSuffix_cost_le c hB sl
  have hu_eq : xs.eraseDups.toFinset = xs.toFinset := by ext e; simp
  have hemax_sub : (maxSingleton f xs.eraseDups).1 ⊆ xs.toFinset :=
    hu_eq ▸ maxSingleton_subset f xs.eraseDups
  have hemax_cost : modularSum c (maxSingleton f xs.eraseDups).1 ≤ B :=
    maxSingleton_cost_le f hB fun e he => hc_le e (List.mem_eraseDups.mp he)
  split_ifs
  · exact ⟨hemax_sub, hemax_cost⟩
  · exact ⟨hS'_sub, hS'_cost⟩

/-! ## Marginal probability and sampling-lemma bounds for `LAR` -/

/-- Every element `x ∉ sl` appears in the output of `larLoopPMF` with probability at most `p`. -/
private theorem larLoopPMF_marginal_le {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ) :
    ∀ (rem sl : List α), rem.Nodup →
      ∀ x : α, x ∉ sl →
        pmfExpect (larLoopPMF f c B p hp a rem sl)
          (fun sl_end => if x ∈ sl_end.toFinset then (1 : ℝ) else 0) ≤ (p : ℝ) := by
  intro rem
  induction rem with
  | nil =>
    intro sl _ x hx
    simp only [larLoopPMF, pmfExpect_pure, List.mem_toFinset, hx, ↓reduceIte]
    exact NNReal.coe_nonneg p
  | cons e rest ih =>
    intro sl hrem_nodup x hx
    obtain ⟨he_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hrem_nodup
    simp only [larLoopPMF]
    rw [pmfExpect_bind (coinPMF p hp) _ (Set.toFinite _)
      (fun b _ => by split_ifs <;> exact larLoopPMF_support_finite ..), pmfExpect_coinPMF]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := NNReal.coe_nonneg p
    have h1p0 : (0 : ℝ) ≤ 1 - (p : ℝ) := by
      have : (p : ℝ) ≤ 1 := by exact_mod_cast hp
      linarith
    by_cases hxe : x = e
    · subst hxe
      -- True branch: indicator ≤ 1; false branch: x ∉ sl and x ∉ rest, so indicator = 0.
      have htrue_le : pmfExpect
          (if a * (f sl.toFinset / B) ≤ marginalGain f sl.toFinset x / c x then
            larLoopPMF f c B p hp a rest (sl ++ [x])
          else larLoopPMF f c B p hp a rest sl)
          (fun sl_end => if x ∈ sl_end.toFinset then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs
        · have hfin := larLoopPMF_support_finite f c B p hp a rest (sl ++ [x])
          calc pmfExpect _ _ ≤ pmfExpect _ (fun _ => (1 : ℝ)) :=
                pmfExpect_mono_on_support _ hfin fun _ _ => by split_ifs <;> norm_num
            _ = 1 := pmfExpect_const _ hfin 1
        · have hfin := larLoopPMF_support_finite f c B p hp a rest sl
          calc pmfExpect _ _ ≤ pmfExpect _ (fun _ => (1 : ℝ)) :=
                pmfExpect_mono_on_support _ hfin fun _ _ => by split_ifs <;> norm_num
            _ = 1 := pmfExpect_const _ hfin 1
      have hfalse_eq : pmfExpect (larLoopPMF f c B p hp a rest sl)
          (fun sl_end => if x ∈ sl_end.toFinset then (1 : ℝ) else 0) = 0 := by
        have hfin := larLoopPMF_support_finite f c B p hp a rest sl
        have hnotMem : ∀ sl_end ∈ (larLoopPMF f c B p hp a rest sl).support,
            x ∉ sl_end.toFinset := by
          -- Induction on rest: x ∉ sl and x ∉ rest => x never added.
          clear htrue_le hfin ih
          intro sl_end hsupp
          have hgen : ∀ (r s : List α), x ∉ r → x ∉ s →
              ∀ t ∈ (larLoopPMF f c B p hp a r s).support, x ∉ t := by
            intro r
            induction r with
            | nil =>
              intro s _ hxs t ht
              simp only [larLoopPMF, PMF.support_pure, Set.mem_singleton_iff] at ht
              exact ht ▸ hxs
            | cons y ys ihy =>
              intro s hxr hxs t ht
              simp only [larLoopPMF, PMF.mem_support_bind_iff] at ht
              obtain ⟨b, _, ht'⟩ := ht
              have hxy : x ≠ y := fun h => hxr (h ▸ List.mem_cons_self ..)
              have hxys : x ∉ ys := fun h => hxr (List.mem_cons_of_mem y h)
              by_cases hb : b = true
              · subst hb; simp only [↓reduceIte] at ht'
                by_cases hc : a * (f s.toFinset / B) ≤ marginalGain f s.toFinset y / c y
                · simp only [hc, ↓reduceIte] at ht'
                  exact ihy (s ++ [y]) hxys (by simp [hxs, hxy]) t ht'
                · simp only [hc, ↓reduceIte] at ht'
                  exact ihy s hxys hxs t ht'
              · simp only [hb] at ht'
                exact ihy s hxys hxs t ht'
          rw [List.mem_toFinset]
          exact hgen rest sl he_not_rest hx sl_end hsupp
        calc pmfExpect _ _ = pmfExpect _ (fun _ => (0 : ℝ)) :=
              pmfExpect_congr_on_support _ hfin fun sl_end hsl => by
                simp [hnotMem sl_end hsl]
          _ = 0 := pmfExpect_const _ hfin 0
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hfalse_eq]
      nlinarith
    · -- x ≠ e: x ∉ sl ++ [e] and x ∉ sl, so both branches have prob ≤ p by IH.
      have htrue_le : pmfExpect
          (if a * (f sl.toFinset / B) ≤ marginalGain f sl.toFinset e / c e then
            larLoopPMF f c B p hp a rest (sl ++ [e])
          else larLoopPMF f c B p hp a rest sl)
          (fun sl_end => if x ∈ sl_end.toFinset then (1 : ℝ) else 0) ≤ (p : ℝ) := by
        split_ifs
        · exact ih (sl ++ [e]) hrest_nodup x (by simp [hx, hxe])
        · exact ih sl hrest_nodup x hx
      have hfalse_le : pmfExpect (larLoopPMF f c B p hp a rest sl)
          (fun sl_end => if x ∈ sl_end.toFinset then (1 : ℝ) else 0) ≤ (p : ℝ) :=
        ih sl hrest_nodup x hx
      simp only [↓reduceIte, Bool.false_eq_true]
      nlinarith

/-- **Key sampling induction for `LAR`**: for any `O₁ ⊆ rem.toFinset` disjoint from `sl.toFinset`,
`E[∑_{x ∈ O₁ \ S_end} f(x | S_end)] ≤ a*(c(O₁)/B)*E[f(S_end)] + ((1-p)/p)*(E[f(S_end)] - f(sl))`. -/
private theorem larLoopPMF_sampling_bound {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B a : ℝ} {p : ℝ≥0} {hp : p ≤ 1}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S)
    (hB : 0 < B) (ha : 0 < a) (hp_pos : (0 : ℝ) < (p : ℝ))
    {V1 : Finset α} (hc_pos : ∀ e ∈ V1, 0 < c e) :
    ∀ (rem sl : List α),
      rem.Nodup →
      sl.Nodup →
      (∀ e ∈ rem, e ∈ V1) →
      sl.toFinset ⊆ V1 →
      (∀ e ∈ rem, e ∉ sl) →
      (∀ k (hk : k < sl.length),
        a * (c (sl[k]'hk) / B) * f (prefixFinset sl k) ≤
          marginalGain f (prefixFinset sl k) (sl[k]'hk)) →
      ∀ O₁ : Finset α, O₁ ⊆ rem.toFinset →
        pmfExpect (larLoopPMF f c B p hp a rem sl)
          (fun sl_end => ∑ x ∈ O₁ \ sl_end.toFinset, marginalGain f sl_end.toFinset x) ≤
        a * (modularSum c O₁ / B) *
            pmfExpect (larLoopPMF f c B p hp a rem sl) (fun s => f s.toFinset) +
          ((1 - (p : ℝ)) / (p : ℝ)) *
            (pmfExpect (larLoopPMF f c B p hp a rem sl) (fun s => f s.toFinset) -
              f sl.toFinset) := by
  intro rem
  induction rem with
  | nil =>
    intro sl _ _ _ _ _ _ O₁ hO₁
    have hO₁_empty : O₁ = ∅ := Finset.subset_empty.mp (by simpa using hO₁)
    subst hO₁_empty
    simp [larLoopPMF, modularSum]
  | cons e rest ih =>
    intro sl hrem_nodup hsl_nodup hrem_V1 hsl_sub hfresh hstep O₁ hO₁
    obtain ⟨he_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hrem_nodup
    have he_V1 : e ∈ V1 := hrem_V1 e (List.mem_cons_self ..)
    have hce : 0 < c e := hc_pos e he_V1
    have he_not_sl : e ∉ sl := hfresh e (List.mem_cons_self ..)
    have hrest_V1 : ∀ x ∈ rest, x ∈ V1 := fun x hx => hrem_V1 x (List.mem_cons_of_mem e hx)
    have hrest_fresh : ∀ x ∈ rest, x ∉ sl := fun x hx => hfresh x (List.mem_cons_of_mem e hx)
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := le_of_lt hp_pos
    have h1p0 : (0 : ℝ) ≤ 1 - (p : ℝ) := by
      have : (p : ℝ) ≤ 1 := by exact_mod_cast hp
      linarith
    -- Define the two next-state distributions (true-coin and false-coin).
    set cond_e : Prop := a * (f sl.toFinset / B) ≤ marginalGain f sl.toFinset e / c e
    let μ_false := larLoopPMF f c B p hp a rest sl
    let μ_true := if cond_e then larLoopPMF f c B p hp a rest (sl ++ [e]) else μ_false
    have hfin_false : μ_false.support.Finite := larLoopPMF_support_finite ..
    have hfin_true : μ_true.support.Finite := by
      dsimp only [μ_true]; split_ifs <;> exact larLoopPMF_support_finite ..
    have hbind_eq : larLoopPMF f c B p hp a (e :: rest) sl =
        (coinPMF p hp).bind fun b => if b then μ_true else μ_false := rfl
    have hexp_split : ∀ g : List α → ℝ,
        pmfExpect (larLoopPMF f c B p hp a (e :: rest) sl) g =
          (p : ℝ) * pmfExpect μ_true g + (1 - (p : ℝ)) * pmfExpect μ_false g := by
      intro g
      rw [hbind_eq, pmfExpect_bind (coinPMF p hp) _ (Set.toFinite _)
        (fun b _ => by cases b <;> assumption), pmfExpect_coinPMF]
      simp only [↓reduceIte, Bool.false_eq_true]
    -- Helper: if cond_e holds, then (sl ++ [e]) satisfies all loop invariants.
    have h_app_inv : cond_e →
        (sl ++ [e]).Nodup ∧ (sl ++ [e]).toFinset ⊆ V1 ∧ (∀ x ∈ rest, x ∉ sl ++ [e]) ∧
        (∀ k (hk : k < (sl ++ [e]).length),
          a * (c ((sl ++ [e])[k]'hk) / B) * f (prefixFinset (sl ++ [e]) k) ≤
            marginalGain f (prefixFinset (sl ++ [e]) k) ((sl ++ [e])[k]'hk)) ∧
        0 ≤ marginalGain f sl.toFinset e := by
      intro hcond
      refine ⟨List.nodup_append.mpr ⟨hsl_nodup, List.nodup_singleton e, fun x hx y hy hxy => by
          subst hxy; rw [List.mem_singleton.mp hy] at hx; exact he_not_sl hx⟩,
        ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
          Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        rcases hx with hx | rfl
        · exact hsl_sub hx
        · exact he_V1
      · intro x hx
        have hne : x ≠ e := fun h => he_not_rest (h ▸ hx)
        simp [hrest_fresh x hx, hne]
      · intro k hk
        by_cases hkl : k < sl.length
        · rw [List.getElem_append_left hkl, prefixFinset_append_of_le sl [e] (le_of_lt hkl)]
          exact hstep k hkl
        · have hkeq : k = sl.length := by simp at hk; omega
          subst hkeq
          have hget : (sl ++ [e])[sl.length]'hk = e := by simp
          have hpref : prefixFinset (sl ++ [e]) sl.length = sl.toFinset :=
            prefixFinset_append_length sl [e]
          rw [hget, hpref]
          have h1 := (le_div_iff₀ hce).mp hcond
          linarith [show a * (c e / B) * f sl.toFinset = a * (f sl.toFinset / B) * c e by ring]
      · have h1 := (le_div_iff₀ hce).mp hcond
        have hf0 := hf_nonneg sl.toFinset
        have hprod : 0 ≤ a * (f sl.toFinset / B) * c e := by positivity
        linarith
    -- Helper: for s ∈ μ_false.support, f sl ≤ f s, sl ⊆ s, and e ∉ s.
    have hfalse_props : ∀ s ∈ μ_false.support,
        sl.toFinset ⊆ s.toFinset ∧ e ∉ s.toFinset ∧ f sl.toFinset ≤ f s.toFinset := by
      intro s hs
      have hspec := larLoopPMF_support_spec (f := f) (c := c) (B := B) (a := a) (p := p) (hp := hp)
        hc_pos rest sl hrest_nodup hsl_nodup hrest_V1 hsl_sub hrest_fresh hstep s hs
      have henot : e ∉ s.toFinset := by
        rw [List.mem_toFinset]
        intro hmem
        rcases hspec.2.2.2.1 e hmem with h1 | h2
        · exact he_not_sl h1
        · exact he_not_rest h2
      have hgain_nonneg : ∀ k (hk : k < s.length),
          0 ≤ marginalGain f (prefixFinset s k) (s[k]'hk) := by
        intro k hk
        have h1 := hspec.2.2.2.2.1 k hk
        have hc0 : 0 ≤ c (s[k]'hk) :=
          le_of_lt (hc_pos _ (hspec.2.1 (List.mem_toFinset.mpr (List.getElem_mem hk))))
        have hf0 : 0 ≤ f (prefixFinset s k) := hf_nonneg _
        have hprod : 0 ≤ a * (c (s[k]'hk) / B) * f (prefixFinset s k) := by positivity
        linarith
      have hlen_le : sl.length ≤ s.length := by
        have hcard : sl.toFinset.card ≤ s.toFinset.card := Finset.card_le_card hspec.2.2.1
        rwa [List.toFinset_card_of_nodup hsl_nodup, List.toFinset_card_of_nodup hspec.1] at hcard
      have hf_le : f sl.toFinset ≤ f s.toFinset := by
        have hpref := hspec.2.2.2.2.2 sl.length le_rfl
        rw [prefixFinset_length] at hpref
        rw [← hpref, ← prefixFinset_length s]
        exact prefixFinset_mono_of_nonneg_gain hgain_nonneg hlen_le le_rfl
      exact ⟨hspec.2.2.1, henot, hf_le⟩
    -- Let O₁' = O₁.erase e ⊆ rest.toFinset.
    let O₁' : Finset α := O₁.erase e
    have hO₁'_sub : O₁' ⊆ rest.toFinset := by
      intro x hx
      have hne : x ≠ e := (Finset.mem_erase.mp hx).1
      have hxin : x ∈ (e :: rest).toFinset := hO₁ (Finset.mem_erase.mp hx).2
      simpa [hne] using hxin
    -- IH on μ_false for O₁':
    have hIH_false := ih sl hrest_nodup hsl_nodup hrest_V1 hsl_sub hrest_fresh hstep O₁' hO₁'_sub
    -- Now split on whether e ∈ O₁!
    by_cases heO : e ∈ O₁
    · -- e ∈ O₁: modularSum c O₁ = c e + modularSum c O₁'
      have hcost_split : modularSum c O₁ = c e + modularSum c O₁' := by
        have hins : insert e O₁' = O₁ := Finset.insert_erase heO
        rw [← hins, modularSum, Finset.sum_insert (Finset.notMem_erase e O₁)]
        rfl
      -- Split on cond_e!
      by_cases hcond : cond_e
      · -- Subcase: cond_e holds!
        obtain ⟨hn', hsub', hfr', hst', hmg_nonneg⟩ := h_app_inv hcond
        have hμt_eq : μ_true = larLoopPMF f c B p hp a rest (sl ++ [e]) := by
          simp only [μ_true, hcond, ↓reduceIte]
        have hIH_true := ih (sl ++ [e]) hrest_nodup hn' hrest_V1 hsub' hfr' hst' O₁' hO₁'_sub
        rw [← hμt_eq] at hIH_true
        -- On μ_true: e ∈ s.toFinset for every s ∈ μ_true.support, so O₁ \ s = O₁' \ s.
        have htrue_sdiff : pmfExpect μ_true
            (fun s => ∑ x ∈ O₁ \ s.toFinset, marginalGain f s.toFinset x) =
            pmfExpect μ_true
            (fun s => ∑ x ∈ O₁' \ s.toFinset, marginalGain f s.toFinset x) := by
          refine pmfExpect_congr_on_support μ_true hfin_true fun s hs => ?_
          rw [hμt_eq] at hs
          have hspec := larLoopPMF_support_spec (f := f) (c := c) (B := B) (a := a) (p := p)
            (hp := hp) hc_pos rest (sl ++ [e]) hrest_nodup hn' hrest_V1 hsub' hfr' hst' s hs
          have he_in_s : e ∈ s.toFinset := hspec.2.2.1 (by simp)
          have hset_eq : O₁ \ s.toFinset = O₁' \ s.toFinset := by
            ext x
            by_cases hx : x = e
            · subst hx; simp [he_in_s]
            · simp [O₁', Finset.mem_erase, hx]
          rw [hset_eq]
        -- On μ_false: e ∉ s.toFinset, so O₁ \ s = insert e (O₁' \ s) and f(e|s) ≤ f(e|sl).
        have hfalse_sdiff : pmfExpect μ_false
            (fun s => ∑ x ∈ O₁ \ s.toFinset, marginalGain f s.toFinset x) ≤
            marginalGain f sl.toFinset e +
              pmfExpect μ_false (fun s => ∑ x ∈ O₁' \ s.toFinset, marginalGain f s.toFinset x) := by
          have hpt : ∀ s ∈ μ_false.support,
              (∑ x ∈ O₁ \ s.toFinset, marginalGain f s.toFinset x) ≤
                marginalGain f sl.toFinset e +
                  ∑ x ∈ O₁' \ s.toFinset, marginalGain f s.toFinset x := by
            intro s hs
            obtain ⟨hsub_s, henot_s, _⟩ := hfalse_props s hs
            have hset_eq : O₁ \ s.toFinset = insert e (O₁' \ s.toFinset) := by
              ext x
              by_cases hx : x = e
              · subst hx; simp [heO, henot_s]
              · simp [O₁', Finset.mem_erase, hx]
            rw [hset_eq, Finset.sum_insert (by simp [O₁'])]
            have hdim := hf_sub.marginalGain_le e hsub_s henot_s
            linarith
          have hle := pmfExpect_mono_on_support μ_false hfin_false hpt
          rwa [pmfExpect_add μ_false hfin_false, pmfExpect_const μ_false hfin_false] at hle
        -- Notice f (sl ++ [e]).toFinset = f sl.toFinset + marginalGain f sl.toFinset e.
        have hf_app : f (sl ++ [e]).toFinset = f sl.toFinset + marginalGain f sl.toFinset e := by
          have hto : (sl ++ [e]).toFinset = insert e sl.toFinset := by ext x; simp
          rw [hto, marginalGain]
          ring
        rw [hf_app] at hIH_true
        -- Combine with hexp_split!
        rw [hexp_split, hexp_split]
        have hEt_nonneg : 0 ≤ pmfExpect μ_true (fun s => f s.toFinset) :=
          pmfExpect_nonneg μ_true hfin_true fun s _ => hf_nonneg _
        have hEf_nonneg : 0 ≤ pmfExpect μ_false (fun s => f s.toFinset) :=
          pmfExpect_nonneg μ_false hfin_false fun s _ => hf_nonneg _
        have hE_nonneg : 0 ≤ (p : ℝ) * pmfExpect μ_true (fun s => f s.toFinset) +
            (1 - (p : ℝ)) * pmfExpect μ_false (fun s => f s.toFinset) := by positivity
        have hcost_mono : a * (modularSum c O₁' / B) ≤ a * (modularSum c O₁ / B) := by
          rw [hcost_split]
          have : 0 ≤ c e / B := by positivity
          have hdiv : modularSum c O₁' / B ≤ (c e + modularSum c O₁') / B := by
            rw [add_div]; linarith
          exact mul_le_mul_of_nonneg_left hdiv (le_of_lt ha)
        have hcancel : (p : ℝ) * (((1 - (p : ℝ)) / (p : ℝ)) *
            (pmfExpect μ_true (fun s => f s.toFinset) -
              (f sl.toFinset + marginalGain f sl.toFinset e))) +
            (1 - (p : ℝ)) * (marginalGain f sl.toFinset e +
              ((1 - (p : ℝ)) / (p : ℝ)) *
                (pmfExpect μ_false (fun s => f s.toFinset) - f sl.toFinset)) =
            ((1 - (p : ℝ)) / (p : ℝ)) *
              ((p : ℝ) * pmfExpect μ_true (fun s => f s.toFinset) +
                (1 - (p : ℝ)) * pmfExpect μ_false (fun s => f s.toFinset) - f sl.toFinset) := by
          have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
          field_simp
          ring
        have hcomb1 : (p : ℝ) * pmfExpect μ_true
              (fun s => ∑ x ∈ O₁ \ s.toFinset, marginalGain f s.toFinset x) ≤
            (p : ℝ) * (a * (modularSum c O₁' / B) * pmfExpect μ_true (fun s => f s.toFinset) +
              ((1 - (p : ℝ)) / (p : ℝ)) *
                (pmfExpect μ_true (fun s => f s.toFinset) -
                  (f sl.toFinset + marginalGain f sl.toFinset e))) := by
          rw [htrue_sdiff]
          exact mul_le_mul_of_nonneg_left hIH_true hp0
        have hcomb2 : (1 - (p : ℝ)) * pmfExpect μ_false
              (fun s => ∑ x ∈ O₁ \ s.toFinset, marginalGain f s.toFinset x) ≤
            (1 - (p : ℝ)) * (marginalGain f sl.toFinset e +
              (a * (modularSum c O₁' / B) * pmfExpect μ_false (fun s => f s.toFinset) +
                ((1 - (p : ℝ)) / (p : ℝ)) *
                  (pmfExpect μ_false (fun s => f s.toFinset) - f sl.toFinset))) :=
          mul_le_mul_of_nonneg_left (le_trans hfalse_sdiff (by linarith)) h1p0
        have hmul_cost := mul_le_mul_of_nonneg_right hcost_mono hE_nonneg
        linarith
      · -- Subcase: ¬ cond_e! Both branches equal μ_false!
        have hcond_lt : marginalGain f sl.toFinset e / c e < a * (f sl.toFinset / B) :=
          lt_of_not_ge hcond
        have hμt_eq : μ_true = μ_false := by simp only [μ_true, hcond, ↓reduceIte]
        have hdist_eq : larLoopPMF f c B p hp a (e :: rest) sl = μ_false := by
          rw [hbind_eq]
          simp only [hμt_eq, ite_self, PMF.bind_const]
        rw [hdist_eq]
        have hpt : ∀ s ∈ μ_false.support,
            (∑ x ∈ O₁ \ s.toFinset, marginalGain f s.toFinset x) ≤
              a * (c e / B) * f s.toFinset +
                ∑ x ∈ O₁' \ s.toFinset, marginalGain f s.toFinset x := by
          intro s hs
          obtain ⟨hsub_s, henot_s, hf_le⟩ := hfalse_props s hs
          have hset_eq : O₁ \ s.toFinset = insert e (O₁' \ s.toFinset) := by
            ext x
            by_cases hx : x = e
            · subst hx; simp [heO, henot_s]
            · simp [O₁', Finset.mem_erase, hx]
          rw [hset_eq, Finset.sum_insert (by simp [O₁'])]
          have hdim := hf_sub.marginalGain_le e hsub_s henot_s
          have hlt := (div_lt_iff₀ hce).mp hcond_lt
          have hrew : a * (f sl.toFinset / B) * c e = a * (c e / B) * f sl.toFinset := by ring
          have hmono_mul : a * (c e / B) * f sl.toFinset ≤ a * (c e / B) * f s.toFinset :=
            mul_le_mul_of_nonneg_left hf_le (by positivity)
          linarith
        have hle := pmfExpect_mono_on_support μ_false hfin_false hpt
        rw [pmfExpect_add μ_false hfin_false, pmfExpect_mul_left μ_false hfin_false] at hle
        rw [hcost_split, add_div, mul_add, add_mul]
        linarith
    · -- e ∉ O₁: O₁' = O₁!
      have hO₁_eq : O₁' = O₁ := Finset.erase_eq_of_notMem heO
      rw [hO₁_eq] at hIH_false hO₁'_sub
      rw [hexp_split, hexp_split]
      have htrue_le :
          pmfExpect μ_true (fun s => ∑ x ∈ O₁ \ s.toFinset, marginalGain f s.toFinset x) ≤
            a * (modularSum c O₁ / B) * pmfExpect μ_true (fun s => f s.toFinset) +
              ((1 - (p : ℝ)) / (p : ℝ)) *
                (pmfExpect μ_true (fun s => f s.toFinset) - f sl.toFinset) := by
        by_cases hcond : cond_e
        · obtain ⟨hn', hsub', hfr', hst', hmg_nonneg⟩ := h_app_inv hcond
          have hμt_eq : μ_true = larLoopPMF f c B p hp a rest (sl ++ [e]) := by
            simp only [μ_true, hcond, ↓reduceIte]
          have hIH_true := ih (sl ++ [e]) hrest_nodup hn' hrest_V1 hsub' hfr' hst' O₁ hO₁'_sub
          rw [← hμt_eq] at hIH_true
          have hf_app : f (sl ++ [e]).toFinset = f sl.toFinset + marginalGain f sl.toFinset e := by
            have hto : (sl ++ [e]).toFinset = insert e sl.toFinset := by ext x; simp
            rw [hto, marginalGain]; ring
          rw [hf_app] at hIH_true
          have hratio_nonneg : 0 ≤ (1 - (p : ℝ)) / (p : ℝ) := by positivity
          have hsub_mono : ((1 - (p : ℝ)) / (p : ℝ)) *
              (pmfExpect μ_true (fun s => f s.toFinset) -
                (f sl.toFinset + marginalGain f sl.toFinset e)) ≤
              ((1 - (p : ℝ)) / (p : ℝ)) *
                (pmfExpect μ_true (fun s => f s.toFinset) - f sl.toFinset) :=
            mul_le_mul_of_nonneg_left (by linarith) hratio_nonneg
          linarith
        · have hμt_eq : μ_true = μ_false := by simp only [μ_true, hcond, ↓reduceIte]
          rw [hμt_eq]; exact hIH_false
      have h1 := mul_le_mul_of_nonneg_left htrue_le hp0
      have h2 := mul_le_mul_of_nonneg_left hIH_false h1p0
      linarith

/-! ## Parametric bound and Theorem 2 (`theo:lar`) -/

/-- General expected approximation bound for Algorithm 2 (`LAR`) for any `p ∈ (0, 1)` and `a > 0`.
Sharpening the split `O = O₁ ∪ O₂` using `c(O₁) < B / 2` whenever `O₂ ≠ ∅` yields
`f O ≤ max(((a + 1/p)*(1 + 2/a))/(1 - p), 1 + ((a/2 + 1/p)*(1 + 2/a))/(1 - p)) * E[f(S)]`. -/
theorem lar_parametric_approx {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B a : ℝ} {p : ℝ≥0} {hp : p ≤ 1} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (ha : 0 < a) (hp_pos : (0 : ℝ) < (p : ℝ)) (hp_lt : (p : ℝ) < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e)
    {O : Finset α} (hO_sub : O ⊆ xs.toFinset) (hO_cost : modularSum c O ≤ B) :
    f O ≤ max (((a + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ)))
              (1 + ((a / 2 + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ))) *
            pmfExpect (larAlg f c B p hp a xs) f := by
  set V1_list := smallCostList c B xs
  set V1 := V1_list.toFinset
  set O₁ := O ∩ V1
  set O₂ := O \ V1
  set μ_loop := larLoopPMF f c B p hp a V1_list []
  have hfin_loop : μ_loop.support.Finite := larLoopPMF_support_finite ..
  have hV1_nodup : V1_list.Nodup := smallCostList_nodup c B xs
  have hV1_pos : ∀ e ∈ V1, 0 < c e :=
    fun e he => hc_pos e (mem_smallCostList.mp (List.mem_toFinset.mp he)).1
  have hV1_half : ∀ e ∈ V1, c e ≤ B / 2 :=
    fun e he => (mem_smallCostList.mp (List.mem_toFinset.mp he)).2
  have hO_union : O = O₁ ∪ O₂ := by
    ext x; by_cases hx : x ∈ V1 <;> simp [O₁, O₂]
  have hsubadd : f O ≤ f O₁ + f O₂ := by
    rw [hO_union]; exact union_le_add_of_map_empty hf_sub hf_nonneg O₁ O₂
  -- Step 1: Bound E[f (O₁ ∪ S)] ≥ (1 - p) * f O₁ via Lemma 1 (buchbinder_lemma_2_2_union).
  have hlem1 : (1 - (p : ℝ)) * f O₁ ≤ pmfExpect μ_loop (fun sl => f (O₁ ∪ sl.toFinset)) := by
    let μ_set : PMF (Finset α) := PMF.map List.toFinset μ_loop
    have hsupp : ∀ S ∈ μ_set.support, S ⊆ V1 := by
      intro S hS
      rw [PMF.support_map, Set.mem_image] at hS
      obtain ⟨sl, hsl, rfl⟩ := hS
      exact (larLoopPMF_support_spec (f := f) (c := c) (B := B) (a := a) (p := p) (hp := hp)
        hV1_pos V1_list [] hV1_nodup List.nodup_nil (fun e he => List.mem_toFinset.mpr he)
        (Finset.empty_subset _) (fun _ _ => List.not_mem_nil)
        (fun _ hk => absurd hk (Nat.not_lt_zero _)) sl hsl).2.1
    have hmarg : ∀ e ∈ V1, pmfExpect μ_set (fun S => if e ∈ S then (1 : ℝ) else 0) ≤ (p : ℝ) := by
      intro e _
      rw [pmfExpect_map μ_loop hfin_loop]
      exact larLoopPMF_marginal_le f c B p hp a V1_list [] hV1_nodup e List.not_mem_nil
    have h := buchbinder_lemma_2_2_union hf_sub hf_nonneg O₁ V1 μ_set hsupp
      (le_of_lt hp_pos) hmarg
    rwa [pmfExpect_map μ_loop hfin_loop] at h
  -- Step 2: Bound E[f (O₁ ∪ S)] ≤ (a * c(O₁)/B + 1/p) * E[f S] via larLoopPMF_sampling_bound.
  have hsamp := larLoopPMF_sampling_bound (hp := hp) hf_sub hf_nonneg hB ha hp_pos hV1_pos
    V1_list [] hV1_nodup List.nodup_nil (fun e he => List.mem_toFinset.mpr he)
    (Finset.empty_subset _) (fun _ _ => List.not_mem_nil)
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) O₁ Finset.inter_subset_right
  have hO₁_union_le : pmfExpect μ_loop (fun sl => f (O₁ ∪ sl.toFinset)) ≤
      (a * (modularSum c O₁ / B) + 1 / (p : ℝ)) * pmfExpect μ_loop (fun sl => f sl.toFinset) := by
    have hpt : ∀ sl ∈ μ_loop.support,
        f (O₁ ∪ sl.toFinset) ≤
          f sl.toFinset + ∑ x ∈ O₁ \ sl.toFinset, marginalGain f sl.toFinset x := by
      intro sl _
      rw [Finset.union_comm]
      have h := hf_sub.sub_le_sum_marginalGain_sdiff sl.toFinset O₁
      linarith
    have hle := pmfExpect_mono_on_support μ_loop hfin_loop hpt
    rw [pmfExpect_add μ_loop hfin_loop] at hle
    simp only [List.toFinset_nil, hf_empty, sub_zero] at hsamp
    have h1p_eq : 1 + (1 - (p : ℝ)) / (p : ℝ) = 1 / (p : ℝ) := by
      have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
      field_simp; ring
    linarith [show (a * (modularSum c O₁ / B) + 1 / (p : ℝ)) *
        pmfExpect μ_loop (fun sl => f sl.toFinset) =
        pmfExpect μ_loop (fun sl => f sl.toFinset) +
        a * (modularSum c O₁ / B) * pmfExpect μ_loop (fun sl => f sl.toFinset) +
        ((1 - (p : ℝ)) / (p : ℝ)) * pmfExpect μ_loop (fun sl => f sl.toFinset) by
      rw [← h1p_eq]; ring]
  -- Step 3: Relate E[f S] to E[f (larAlg ...)] via prefix_growth_le_mul_bestSuffix.
  have hS_le_out : pmfExpect μ_loop (fun sl => f sl.toFinset) ≤
      (1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f := by
    rw [larAlg, pmfExpect_map μ_loop hfin_loop, ← pmfExpect_mul_left μ_loop hfin_loop]
    refine pmfExpect_mono_on_support μ_loop hfin_loop fun sl hsl => ?_
    have hspec := larLoopPMF_support_spec (f := f) (c := c) (B := B) (a := a) (p := p) (hp := hp)
      hV1_pos V1_list [] hV1_nodup List.nodup_nil (fun e he => List.mem_toFinset.mpr he)
      (Finset.empty_subset _) (fun _ _ => List.not_mem_nil)
      (fun _ hk => absurd hk (Nat.not_lt_zero _)) sl hsl
    have htrunc := prefix_growth_le_mul_bestSuffix hf_sub hf_nonneg hf_empty hB ha hspec.1
      (fun e he => hV1_pos e (hspec.2.1 (List.mem_toFinset.mpr he)))
      (fun e he => hV1_half e (hspec.2.1 (List.mem_toFinset.mpr he)))
      hspec.2.2.2.2.1
    have hS'_le_cand : f (bestSuffix c B sl) ≤
        f (if f (bestSuffix c B sl) < f (maxSingleton f xs.eraseDups).1 then
          (maxSingleton f xs.eraseDups).1 else bestSuffix c B sl) := by
      split_ifs with h <;> linarith
    have hcoef_nonneg : 0 ≤ 1 + 2 / a := by positivity
    exact le_trans htrunc (mul_le_mul_of_nonneg_left hS'_le_cand hcoef_nonneg)
  -- Step 4: Deterministic lower bound f {e_max} ≤ E[f (larAlg ...)].
  have hemax_le_out : f (maxSingleton f xs.eraseDups).1 ≤ pmfExpect (larAlg f c B p hp a xs) f := by
    rw [larAlg, pmfExpect_map μ_loop hfin_loop]
    conv_lhs => rw [← pmfExpect_const μ_loop hfin_loop (f (maxSingleton f xs.eraseDups).1)]
    refine pmfExpect_mono_on_support μ_loop hfin_loop fun sl _ => ?_
    dsimp only
    split_ifs <;> linarith
  have hEout_nonneg : 0 ≤ pmfExpect (larAlg f c B p hp a xs) f :=
    pmfExpect_nonneg _ (larAlg_support_finite ..) fun _ _ => hf_nonneg _
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  -- Step 5: Split on O₂ = ∅ vs O₂ ≠ ∅!
  by_cases hO₂_empty : O₂ = ∅
  · -- Case 1: O₂ = ∅, so f O = f O₁ and c(O₁) ≤ B.
    have hO₁_cost : modularSum c O₁ ≤ B :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub he)))) hO_cost
    have hdiv_le : modularSum c O₁ / B ≤ 1 := (div_le_one hB).mpr hO₁_cost
    have hEloop_nonneg : 0 ≤ pmfExpect μ_loop (fun sl => f sl.toFinset) :=
      pmfExpect_nonneg μ_loop hfin_loop fun _ _ => hf_nonneg _
    have h1 : (1 - (p : ℝ)) * f O₁ ≤
        (a + 1 / (p : ℝ)) * ((1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f) := by
      have ha_le : a * (modularSum c O₁ / B) + 1 / (p : ℝ) ≤ a + 1 / (p : ℝ) := by nlinarith
      have hmul1 : (a * (modularSum c O₁ / B) + 1 / (p : ℝ)) *
          pmfExpect μ_loop (fun sl => f sl.toFinset) ≤
          (a + 1 / (p : ℝ)) * pmfExpect μ_loop (fun sl => f sl.toFinset) :=
        mul_le_mul_of_nonneg_right ha_le hEloop_nonneg
      have hmul2 : (a + 1 / (p : ℝ)) * pmfExpect μ_loop (fun sl => f sl.toFinset) ≤
          (a + 1 / (p : ℝ)) * ((1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f) :=
        mul_le_mul_of_nonneg_left hS_le_out (by positivity)
      linarith
    have hO₁_le : f O₁ ≤ (((a + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ))) *
        pmfExpect (larAlg f c B p hp a xs) f := by
      have hdiv : f O₁ ≤
          (a + 1 / (p : ℝ)) * ((1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f) /
            (1 - (p : ℝ)) :=
        (le_div_iff₀ h1p_pos).mpr (by linarith)
      have hrew : (a + 1 / (p : ℝ)) * ((1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f) /
          (1 - (p : ℝ)) =
          (((a + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ))) *
            pmfExpect (larAlg f c B p hp a xs) f := by ring
      linarith
    rw [hO₂_empty, hf_empty, add_zero] at hsubadd
    have hmax := le_max_left (((a + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ)))
      (1 + ((a / 2 + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ)))
    exact le_trans hsubadd (le_trans hO₁_le (mul_le_mul_of_nonneg_right hmax hEout_nonneg))
  · -- Case 2: O₂ ≠ ∅, so O₂ = {e₂} with c(e₂) > B / 2, hence c(O₁) < B / 2 and f O₂ ≤ f {e_max}!
    have hO₂_gt : ∀ e ∈ O₂, B / 2 < c e := by
      intro e he
      have heO : e ∈ O := (Finset.mem_sdiff.mp he).1
      have heV1 : e ∉ V1 := (Finset.mem_sdiff.mp he).2
      by_contra hle; push Not at hle
      exact heV1 (List.mem_toFinset.mpr
        (mem_smallCostList.mpr ⟨List.mem_toFinset.mp (hO_sub heO), hle⟩))
    have hO₂_card : O₂.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
      have hpair : ({e₁, e₂} : Finset α) ⊆ O := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (Finset.mem_sdiff.mp he₁).1
        · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_sdiff.mp he₂).1
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair
        fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub he)))
      rw [Finset.sum_pair hne] at hsum
      unfold modularSum at hO_cost
      linarith [hO₂_gt e₁ he₁, hO₂_gt e₂ he₂]
    obtain ⟨e₂, hO₂_eq⟩ : ∃ e₂, O₂ = {e₂} := by
      obtain ⟨e₂, he₂⟩ := Finset.nonempty_iff_ne_empty.mpr hO₂_empty
      refine ⟨e₂, ?_⟩
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hO₂_card x hx e₂ he₂, fun hx => hx ▸ he₂⟩
    have he₂_O₂ : e₂ ∈ O₂ := hO₂_eq ▸ Finset.mem_singleton_self e₂
    have he₂_O : e₂ ∈ O := (Finset.mem_sdiff.mp he₂_O₂).1
    have hO₂_le_out : f O₂ ≤ pmfExpect (larAlg f c B p hp a xs) f := by
      rw [hO₂_eq]
      exact le_trans
        (singleton_le_maxSingleton f (List.mem_eraseDups.mpr (List.mem_toFinset.mp (hO_sub he₂_O))))
        hemax_le_out
    have hO₁_half : modularSum c O₁ ≤ B / 2 := by
      have hdisj : Disjoint O₁ O₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hsum_eq : modularSum c O = modularSum c O₁ + modularSum c O₂ := by
        rw [hO_union, modularSum, Finset.sum_union hdisj]; rfl
      have hO₂_cost : B / 2 < modularSum c O₂ := by
        rw [hO₂_eq, modularSum, Finset.sum_singleton]
        exact hO₂_gt e₂ he₂_O₂
      linarith
    have hdiv_half : modularSum c O₁ / B ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hB (by norm_num)]
      linarith
    have hEloop_nonneg : 0 ≤ pmfExpect μ_loop (fun sl => f sl.toFinset) :=
      pmfExpect_nonneg μ_loop hfin_loop fun _ _ => hf_nonneg _
    have h1 : (1 - (p : ℝ)) * f O₁ ≤
        (a / 2 + 1 / (p : ℝ)) * ((1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f) := by
      have ha_le : a * (modularSum c O₁ / B) + 1 / (p : ℝ) ≤ a / 2 + 1 / (p : ℝ) := by nlinarith
      have hmul1 : (a * (modularSum c O₁ / B) + 1 / (p : ℝ)) *
          pmfExpect μ_loop (fun sl => f sl.toFinset) ≤
          (a / 2 + 1 / (p : ℝ)) * pmfExpect μ_loop (fun sl => f sl.toFinset) :=
        mul_le_mul_of_nonneg_right ha_le hEloop_nonneg
      have hmul2 : (a / 2 + 1 / (p : ℝ)) * pmfExpect μ_loop (fun sl => f sl.toFinset) ≤
          (a / 2 + 1 / (p : ℝ)) * ((1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f) :=
        mul_le_mul_of_nonneg_left hS_le_out (by positivity)
      linarith
    have hO₁_le : f O₁ ≤ (((a / 2 + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ))) *
        pmfExpect (larAlg f c B p hp a xs) f := by
      have hdiv : f O₁ ≤
          (a / 2 + 1 / (p : ℝ)) * ((1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f) /
            (1 - (p : ℝ)) :=
        (le_div_iff₀ h1p_pos).mpr (by linarith)
      have hrew : (a / 2 + 1 / (p : ℝ)) * ((1 + 2 / a) * pmfExpect (larAlg f c B p hp a xs) f) /
          (1 - (p : ℝ)) =
          (((a / 2 + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ))) *
            pmfExpect (larAlg f c B p hp a xs) f := by ring
      linarith
    have hmax := le_max_right (((a + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ)))
      (1 + ((a / 2 + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ)))
    have htot : f O ≤ (1 + ((a / 2 + 1 / (p : ℝ)) * (1 + 2 / a)) / (1 - (p : ℝ))) *
        pmfExpect (larAlg f c B p hp a xs) f := by linarith
    exact le_trans htot (mul_le_mul_of_nonneg_right hmax hEout_nonneg)

/-- Numerical bound showing the exact `LAR` constant at `p = √2 - 1, α = √(2 + 2√2)` is
strictly below `16.034` (in fact `< 15.05`). -/
theorem lar_factor_le_16_034 :
    max (((larAlpha + 1 / (larP : ℝ)) * (1 + 2 / larAlpha)) / (1 - (larP : ℝ)))
        (1 + ((larAlpha / 2 + 1 / (larP : ℝ)) * (1 + 2 / larAlpha)) / (1 - (larP : ℝ))) ≤
      (16.034 : ℝ) := by
  have hs := sqrt_two_bounds
  have ha := larAlpha_bounds
  have hp_lo : (0.4142 : ℝ) < (larP : ℝ) := by
    change (0.4142 : ℝ) < Real.sqrt 2 - 1; linarith
  have hp_hi : (larP : ℝ) < (0.4143 : ℝ) := by
    change Real.sqrt 2 - 1 < (0.4143 : ℝ); linarith
  have h1p_lo : (0.5857 : ℝ) < 1 - (larP : ℝ) := by linarith
  have hinv_p : 1 / (larP : ℝ) < 2.4143 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have h2_div_a : 2 / larAlpha < 0.9103 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  refine max_le ?_ ?_
  · rw [div_le_iff₀ (by linarith)]
    have hprod : (larAlpha + 1 / (larP : ℝ)) * (1 + 2 / larAlpha) < 4.6118 * 1.9103 := by
      have h1 : larAlpha + 1 / (larP : ℝ) < 4.6118 := by linarith
      have h2 : 1 + 2 / larAlpha < 1.9103 := by linarith
      have h1p : 0 ≤ larAlpha + 1 / (larP : ℝ) := by
        have := div_pos one_pos larP_pos; linarith
      have h2p : 0 < 1 + 2 / larAlpha := by
        have := div_pos (show (0 : ℝ) < 2 by norm_num) larAlpha_pos; linarith
      nlinarith
    linarith
  · have h2 : ((larAlpha / 2 + 1 / (larP : ℝ)) * (1 + 2 / larAlpha)) / (1 - (larP : ℝ)) ≤
        15.034 := by
      rw [div_le_iff₀ (by linarith)]
      have hprod : (larAlpha / 2 + 1 / (larP : ℝ)) * (1 + 2 / larAlpha) < 3.5131 * 1.9103 := by
        have h1 : larAlpha / 2 + 1 / (larP : ℝ) < 3.5131 := by linarith
        have h2' : 1 + 2 / larAlpha < 1.9103 := by linarith
        have h1p : 0 ≤ larAlpha / 2 + 1 / (larP : ℝ) := by
          have := div_pos one_pos larP_pos; linarith
        nlinarith
      linarith
    linarith

/-- **Theorem 2 (Approximation factor)** (`theo:lar`, `main.tex:328-331`):
Algorithm 2 (`LAR`) with `p = √2 - 1` and `α = √(2 + 2√2)` achieves an expected approximation
factor of `16.034`: for every feasible subset `O ⊆ V` (`c(O) ≤ B`),
`f O ≤ 16.034 * E[f (larAlg ...)]`. -/
theorem lar_theorem_2_approx {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hc_pos : ∀ e ∈ xs, 0 < c e)
    {O : Finset α} (hO_sub : O ⊆ xs.toFinset) (hO_cost : modularSum c O ≤ B) :
    f O ≤ 16.034 * pmfExpect (larAlg f c B larP larP_le_one larAlpha xs) f := by
  have hparam := lar_parametric_approx (hp := larP_le_one) hf_sub hf_nonneg hf_empty hB
    larAlpha_pos larP_pos larP_lt_one hc_pos hO_sub hO_cost
  have hE_nonneg : 0 ≤ pmfExpect (larAlg f c B larP larP_le_one larAlpha xs) f :=
    pmfExpect_nonneg _ (larAlg_support_finite ..) fun _ _ => hf_nonneg _
  exact le_trans hparam (mul_le_mul_of_nonneg_right lar_factor_le_16_034 hE_nonneg)

/-- Corollary of Theorem 2 in terms of `optValue`. -/
theorem lar_theorem_2_optValue {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hc_pos : ∀ e ∈ xs, 0 < c e) :
    optValue f c xs B ≤ 16.034 * pmfExpect (larAlg f c B larP larP_le_one larAlpha xs) f := by
  obtain ⟨O, hO_sub, hO_cost, hO_eq⟩ := exists_opt_subset f c xs (le_of_lt hB)
  rw [← hO_eq]
  exact lar_theorem_2_approx hf_sub hf_nonneg hf_empty hB hc_pos hO_sub hO_cost

/-! ## Agreement of `larProg` with `larAlg` and `O(n)` query complexity (Theorem 2) -/

private theorem evalRandProg_scanMaxSingletonM {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (best : Finset α) (bestVal : ℝ) (rest : List α) :
    evalRandProg f (scanMaxSingletonM askVal best bestVal rest) =
      PMF.pure (scanMaxSingleton f best bestVal rest) := by
  induction rest generalizing best bestVal with
  | nil => simp only [scanMaxSingletonM_nil, scanMaxSingleton_nil, evalRandProg_pure]
  | cons e rest ih =>
    simp only [scanMaxSingletonM_cons, scanMaxSingleton_cons, evalRandProg_bind,
      evalRandProg_askVal, PMF.pure_bind]
    by_cases h : bestVal < f {e}
    · simp only [h, ↓reduceIte]; exact ih {e} (f {e})
    · simp only [h, ↓reduceIte]; exact ih best bestVal

theorem evalRandProg_maxSingletonM {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (u : List α) :
    evalRandProg f (maxSingletonM askVal u) = PMF.pure (maxSingleton f u) := by
  cases u with
  | nil =>
    simp only [maxSingletonM_nil, maxSingleton_nil, evalRandProg_bind, evalRandProg_askVal,
      evalRandProg_pure, PMF.pure_bind]
  | cons e rest =>
    simp only [maxSingletonM_cons, maxSingleton_cons, evalRandProg_bind, evalRandProg_askVal,
      PMF.pure_bind]
    exact evalRandProg_scanMaxSingletonM f {e} (f {e}) rest

private theorem evalRandProg_larLoopProg {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ)
    (rem sl : List α) :
    PMF.map Prod.fst (evalRandProg f (larLoopProg c B p hp a rem (sl, f sl.toFinset))) =
      larLoopPMF f c B p hp a rem sl := by
  induction rem generalizing sl with
  | nil =>
    simp [larLoopProg, larLoopPMF, PMF.map]
  | cons e rest ih =>
    simp only [larLoopProg, larLoopPMF, evalRandProg_bind, evalRandProg_flipCoin, PMF.map_bind]
    congr 1
    funext b
    cases b with
    | true =>
      simp only [↓reduceIte, evalRandProg_bind, evalRandProg_askVal, PMF.pure_bind]
      have hto : (sl ++ [e]).toFinset = insert e sl.toFinset := by ext x; simp
      by_cases hcond : a * (f sl.toFinset / B) ≤ marginalGain f sl.toFinset e / c e
      · have hcond' : a * (f sl.toFinset / B) ≤ (f (insert e sl.toFinset) - f sl.toFinset) / c e :=
          hcond
        simp only [hcond, hcond', ↓reduceIte]
        rw [← hto]
        exact ih (sl ++ [e])
      · have hcond' : ¬ (a * (f sl.toFinset / B) ≤
            (f (insert e sl.toFinset) - f sl.toFinset) / c e) := hcond
        simp only [hcond, hcond', ↓reduceIte]
        exact ih sl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih sl

/-- Evaluating the randomized query program `larProg` against `f` produces the exact `PMF`
`larAlg`. -/
theorem evalRandProg_larProg {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ) (xs : List α) :
    evalRandProg f (larProg c B p hp a xs) = larAlg f c B p hp a xs := by
  simp only [larProg, larAlg, evalRandProg_bind, evalRandProg_maxSingletonM, evalRandProg_askVal,
    evalRandProg_pure, PMF.pure_bind]
  have hloop := evalRandProg_larLoopProg f c B p hp a (smallCostList c B xs) []
  simp only [List.toFinset_nil] at hloop
  rw [← hloop, PMF.map_comp]
  simp only [PMF.map, maxSingleton_snd]
  rfl

private theorem maxValueQueries_scanMaxSingletonM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (best : Finset α) (bestVal : ℝ) (rest : List α) :
    maxValueQueries oracle (scanMaxSingletonM askVal best bestVal rest) ≤ rest.length := by
  induction rest generalizing best bestVal with
  | nil => simp [scanMaxSingletonM_nil]
  | cons e rest ih =>
    simp only [scanMaxSingletonM_cons, List.length_cons]
    refine le_trans (maxValueQueries_bind_le oracle _ _ rest.length fun v => by
      split_ifs <;> exact ih _ _) ?_
    simp [Nat.add_comm]

theorem maxValueQueries_maxSingletonM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (u : List α) :
    maxValueQueries oracle (maxSingletonM askVal u) ≤ u.length + 1 := by
  cases u with
  | nil =>
    rw [maxSingletonM_nil]
    refine le_trans (maxValueQueries_bind_le oracle _ _ 0 fun _ => by simp) ?_
    simp
  | cons e rest =>
    simp only [maxSingletonM_cons, List.length_cons]
    refine le_trans (maxValueQueries_bind_le oracle _ _ rest.length fun v =>
      maxValueQueries_scanMaxSingletonM oracle {e} v rest) ?_
    simp; omega

private theorem maxValueQueries_larLoopProg {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ)
    (rem : List α) (st : List α × ℝ) :
    maxValueQueries oracle (larLoopProg c B p hp a rem st) ≤ rem.length := by
  induction rem generalizing st with
  | nil => simp [larLoopProg]
  | cons e rest ih =>
    rcases st with ⟨sl, vS⟩
    simp only [larLoopProg, List.length_cons]
    refine le_trans (maxValueQueries_bind_le oracle _ _ (1 + rest.length) fun b => ?_) ?_
    · cases b with
      | true =>
        simp only [↓reduceIte]
        refine le_trans (maxValueQueries_bind_le oracle _ _ rest.length fun vS' => by
          split_ifs <;> exact ih _) ?_
        simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_trans (ih (sl, vS)) (by omega)
    · simp; omega

/-- **Theorem 2 (Query complexity)** (`theo:lar`, `main.tex:328-331`):
Algorithm 2 (`LAR`) makes at most `2 * n + 3` value-oracle queries (`O(n)`) in the worst case
across all coin-flip outcomes and any value oracle. -/
theorem lar_theorem_2_queries {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (a : ℝ) (xs : List α) :
    maxValueQueries oracle (larProg c B p hp a xs) ≤ 2 * xs.length + 3 := by
  unfold larProg
  have h1 : xs.eraseDups.length ≤ xs.length := by
    rw [List.length_eraseDups]
    exact List.toFinset_card_le xs
  have h2 : (smallCostList c B xs).length ≤ xs.eraseDups.length := smallCostList_length_le c B xs
  refine le_trans (maxValueQueries_bind_le oracle _ _ (1 + (smallCostList c B xs).length + 1)
    fun _ => ?_) ?_
  · refine le_trans (maxValueQueries_bind_le oracle _ _ ((smallCostList c B xs).length + 1)
      fun v0 => ?_) ?_
    · refine le_trans (maxValueQueries_bind_le oracle _ _ 1 fun _ => ?_) ?_
      · refine le_trans (maxValueQueries_bind_le oracle _ _ 0 fun _ => by simp) ?_
        simp
      · have hloop := maxValueQueries_larLoopProg oracle c B p hp a (smallCostList c B xs)
        have h' := hloop ([], v0)
        omega
    · simp; omega
  · have hmax := maxValueQueries_maxSingletonM oracle xs.eraseDups
    omega

end Papers.arxiv_2305_10292
