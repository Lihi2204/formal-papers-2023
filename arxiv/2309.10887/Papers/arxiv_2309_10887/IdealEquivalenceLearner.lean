module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
public import Papers.arxiv_2309_10887.ImperfectEquivalence
public import Papers.arxiv_2309_10887.RejectionSampling
public import Cslib.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Ideal Equivalence-Query PAC Learner (`BoostEQ`)

This module constructs and proves unconditionally (under standard Lean axioms) an ideal
equivalence-query PAC learner for any concept class `C` of VC dimension at most `d` on a finite
domain `X`. It supplies the classical equivalence-query ingredient cited from
Gluch–Leme–Moshkovitz–Vondrák (2021) in Sections 4–5 of `arXiv:2309.10887`, achieving the
polylogarithmic query bound `O((d + log (1 / δ)) log³ (1 / ε))` (and hence also the
`O((d + log (1 / δ)) log⁹ (1 / ε))` bound used in Theorem 1.1).

## Main definitions

* `Papers.arxiv_2309_10887.boostEqQueryCount`: worst-case ideal equivalence query budget
  `K * (L * M_B + M_A + m₁)` for `BoostEQ`.
* `Papers.arxiv_2309_10887.boostEqTree`: the adaptive `EqQueryTree` implementing `BoostEQ`.

## Main results

* `Papers.arxiv_2309_10887.boostEqTree_pac_guarantee`: for any concept class `C` shattering no
  set of size `> d`, any `c ∈ C`, any `D : PMF X`, and `0 < ε, δ ≤ 1`, `boostEqTree` outputs a
  hypothesis `h` with `classifierDist D h c ≤ ε` with probability at least `1 - δ`.
* `Papers.arxiv_2309_10887.boostEqQueryCount_le_log_cube`: explicit universal constant bound
  `boostEqQueryCount d ε δ ≤ C * (d + log (1 / δ)) * (log (1 / ε))³` for `0 < ε, δ ≤ 1/2`.
* `Papers.arxiv_2309_10887.boostEqQueryCount_le_log_nine`: corollary in the `log⁹ (1 / ε)` form
  of `arXiv:2309.10887`.
-/

public section

namespace Papers.arxiv_2309_10887

open scoped ENNReal
open Finset Cslib.Probability.PMF Cslib.MachineLearning.PACLearning

/-! ### Batch equivalence queries and `BoostEQ` construction -/

section BoostEQ

variable {X : Type*} [Fintype X]

/-- Issue `m` repeated ideal equivalence queries to the same hypothesis `h`. If any query returns
`none` ("YES"), immediately output `h`; otherwise pass the `m` returned counterexamples to `k`. -/
def queryBatch (h : X → Bool) :
    ∀ {n : ℕ} (m : ℕ), ((Fin m → X × Bool) → EqQueryTree X n) → EqQueryTree X (n + m)
  | _, 0, k => k Fin.elim0
  | _, m + 1, k =>
      .query h h fun xb =>
        queryBatch h m fun rest => k (Fin.cons xb rest)

private theorem runIdealEq_queryBatch_of_zero (D : PMF X) (c h : X → Bool)
    (h0 : classifierDist D h c = 0) {n m : ℕ} (hm : 0 < m)
    (k : (Fin m → X × Bool) → EqQueryTree X n) :
    runIdealEq D c (queryBatch h m k) = PMF.pure h := by
  cases m with
  | zero => omega
  | succ m =>
      simp [queryBatch, runIdealEq_query, idealEquivQuery_of_dist_zero D c h h0]

private theorem runIdealEq_queryBatch_of_pos (D : PMF X) (c h : X → Bool)
    (hpos : 0 < classifierDist D h c) :
    ∀ {n : ℕ} (m : ℕ) (k : (Fin m → X × Bool) → EqQueryTree X n),
      runIdealEq D c (queryBatch h m k) =
        (pi fun _ : Fin m =>
            condPMF D {x | h x ≠ c x} (by
              rw [← disagreeMass_eq_toOuterMeasure, ne_eq, disagreeMass_eq_zero_iff]
              exact hpos.ne')).bind
          fun S => runIdealEq D c (k fun i => (S i, c (S i))) := by
  have hE : D.toOuterMeasure {x | h x ≠ c x} ≠ 0 := by
    rw [← disagreeMass_eq_toOuterMeasure, ne_eq, disagreeMass_eq_zero_iff]; exact hpos.ne'
  set ν := condPMF D {x | h x ≠ c x} hE
  intro n m
  induction m with
  | zero =>
      intro k
      have huniq : pi (fun _ : Fin 0 => ν) = PMF.pure Fin.elim0 := by
        apply PMF.ext
        intro s
        have hs : s = Fin.elim0 := funext fun i => i.elim0
        subst hs
        simp [pi_apply]
      rw [queryBatch, huniq, PMF.pure_bind]
      congr 1
      exact congrArg k (funext fun i => i.elim0)
  | succ m ih =>
      intro k
      rw [queryBatch, runIdealEq_query]
      -- Push `idealEquivQuery D c h` to `ν.map (fun x => some (x, c x))`.
      have hieq : idealEquivQuery D c h = ν.map (fun x => some (x, c x)) := by
        apply PMF.ext
        intro o
        cases o with
        | none =>
            rw [idealEquivQuery_none_of_dist_pos D c h hpos, PMF.map_apply]
            simp
        | some xb =>
            rcases xb with ⟨x, b⟩
            rw [idealEquivQuery_some_apply, PMF.map_apply, tsum_fintype]
            rw [sum_eq_single x]
            · by_cases hbc : b = c x
              · subst hbc
                simp only [true_and, ↓reduceIte]
                rw [show ν x = _ from condPMF_apply D _ hE x]
                by_cases hx : h x ≠ c x <;> simp [hx, disagreeMass_eq_toOuterMeasure]
              · have hne : some (x, b) ≠ some (x, c x) := by simp [hbc]
                simp [hbc, hne]
            · intro y _ hy
              have hne : some (x, b) ≠ some (y, c y) := by simp [hy.symm]
              simp [hne]
            · intro hnot; exact absurd (mem_univ x) hnot
      rw [hieq, PMF.bind_map]
      simp_rw [ih]
      -- Combine the first draw `x ∼ ν` with `rest ∼ ν^m` into `S ∼ ν^(m+1)`.
      apply PMF.ext
      intro out
      simp only [PMF.bind_apply, tsum_fintype]
      let e : (Fin (m + 1) → X) ≃ X × (Fin m → X) :=
        { toFun := fun S => (S 0, fun i => S i.succ)
          invFun := fun q => Fin.cons (α := fun _ => X) q.1 q.2
          left_inv := fun S => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun q => by
            ext <;> simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [Function.comp_apply]
      rw [PMF.bind_apply, tsum_fintype, mul_sum]
      refine sum_congr rfl fun rest _ => ?_
      have hpi : pi (fun _ : Fin (m + 1) => ν) (e.symm (x, rest)) =
          ν x * pi (fun _ : Fin m => ν) rest := by
        simp [e, pi_apply, Fin.prod_univ_succ]
      have harg : (fun i : Fin (m + 1) =>
          (e.symm (x, rest) i, c (e.symm (x, rest) i))) =
          Fin.cons (x, c x) (fun i => (rest i, c (rest i))) := by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp [e]
      rw [hpi, harg, mul_assoc]

/-- Return a concept in `C` consistent with a finite list of labelled examples, if one exists. -/
private noncomputable def chooseConsistent (C : ConceptClass X Bool) (S : List (X × Bool)) :
    X → Bool := by
  classical
  exact if h : ∃ f ∈ C, ∀ p ∈ S, f p.1 = p.2 then h.choose else fun _ => false

private theorem chooseConsistent_spec {C : ConceptClass X Bool} {c : X → Bool}
    (hc : c ∈ C) {S : List (X × Bool)} (hS : ∀ p ∈ S, p.2 = c p.1) :
    chooseConsistent C S ∈ C ∧ ∀ p ∈ S, chooseConsistent C S p.1 = c p.1 := by
  classical
  have hex : ∃ f ∈ C, ∀ p ∈ S, f p.1 = p.2 := ⟨c, hc, fun p hp => (hS p hp).symm⟩
  simp only [chooseConsistent, hex, ↓reduceDIte]
  exact ⟨hex.choose_spec.1, fun p hp => (hex.choose_spec.2 p hp).trans (hS p hp)⟩

/-- Number of outer halving rounds `K = max 1 ⌈log₂ (2 / ε)⌉₊`. -/
noncomputable def boostOuterRounds (ε : ℝ) : ℕ :=
  max 1 ⌈Real.logb 2 (2 / ε)⌉₊

/-- Number of inner refinement steps `L = max 1 (⌈log₂ (4 / ε)⌉₊ + 1)`. -/
noncomputable def boostInnerSteps (ε : ℝ) : ℕ :=
  max 1 (⌈Real.logb 2 (4 / ε)⌉₊ + 1)

/-- Per-substep failure probability `δ₁ = δ / (K * (2 * L + 3))`. -/
noncomputable def boostStepDelta (ε δ : ℝ) : ℝ :=
  δ / ((boostOuterRounds ε : ℝ) * (2 * (boostInnerSteps ε : ℝ) + 3))

/-- Step 1 ERM sample size `m₁`. -/
noncomputable def boostM1 (d : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 ⌈vcSampleSize d (1 / 8) (boostStepDelta ε δ)⌉₊

/-- Step 2 target net sample size `m_A` (at accuracy `1 / (8 L)`). -/
noncomputable def boostMA (d : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 ⌈vcSampleSize d (1 / (8 * (boostInnerSteps ε : ℝ))) (boostStepDelta ε δ)⌉₊

/-- Step 2 rejection-sampling batch size `M_A`. -/
noncomputable def boostBatchA (d : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 (4 * boostMA d ε δ + ⌈8 * Real.log (1 / boostStepDelta ε δ)⌉₊)

/-- Step 3 target net sample size `m_B` (at accuracy `1 / 2`). -/
noncomputable def boostMB (d : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 ⌈vcSampleSize d (1 / 2) (boostStepDelta ε δ)⌉₊

/-- Step 3 rejection-sampling batch size `M_B`. -/
noncomputable def boostBatchB (d : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 (4 * boostMB d ε δ + ⌈8 * Real.log (1 / boostStepDelta ε δ)⌉₊)

/-- Queries per outer halving round: `L * M_B + M_A + m₁`. -/
noncomputable def boostRoundQueries (d : ℕ) (ε δ : ℝ) : ℕ :=
  boostInnerSteps ε * boostBatchB d ε δ + boostBatchA d ε δ + boostM1 d ε δ

/-- Total worst-case ideal equivalence queries of `BoostEQ`: `K * (L * M_B + M_A + m₁)`. -/
noncomputable def boostEqQueryCount (d : ℕ) (ε δ : ℝ) : ℕ :=
  boostOuterRounds ε * boostRoundQueries d ε δ

/-- Depth-weakening for `EqQueryTree`: any tree of depth `n ≤ m` embeds as a tree of depth `m`
with the exact same ideal-oracle output distribution. -/
def EqQueryTree.weaken : ∀ {n m : ℕ}, n ≤ m → EqQueryTree X n → EqQueryTree X m
  | _, _, _, .output h => .output h
  | n + 1, 0, hle, _ => absurd hle (Nat.not_succ_le_zero n)
  | _ + 1, _ + 1, hle, .query h onYes onCe =>
      .query h onYes fun xb => (onCe xb).weaken (Nat.le_of_succ_le_succ hle)

theorem runIdealEq_weaken (D : PMF X) (c : X → Bool) :
    ∀ {n m : ℕ} (hle : n ≤ m) (t : EqQueryTree X n),
      runIdealEq D c (t.weaken hle) = runIdealEq D c t
  | _, _, _, .output _ => by rw [EqQueryTree.weaken, runIdealEq_output, runIdealEq_output]
  | n + 1, 0, hle, _ => absurd hle (Nat.not_succ_le_zero n)
  | _ + 1, _ + 1, hle, .query h onYes onCe => by
      simp only [EqQueryTree.weaken, runIdealEq_query]
      congr 1
      funext o
      cases o with
      | none => rfl
      | some xb => exact runIdealEq_weaken D c (Nat.le_of_succ_le_succ hle) (onCe xb)

/-- Update `g` to `f` on points in `S = {h ≠ h₂}` where `g` still equals `h₂`. -/
private def refineHyp (h h₂ g f : X → Bool) : X → Bool :=
  fun x => if h x ≠ h₂ x ∧ g x = h₂ x then f x else g x

/-- Inner loop of `HalveError`: runs up to `rem` refinement steps using `M_B` queries each,
stopping early with `cont g` whenever fewer than `m_B` counterexamples agree with `h`. -/
private noncomputable def boostInnerLoop (C : ConceptClass X Bool)
    (m_B M_B : ℕ) (h h₂ : X → Bool) (S_A : List (X × Bool)) {n : ℕ}
    (cont : (X → Bool) → EqQueryTree X n) :
    ∀ (rem : ℕ), (X → Bool) → EqQueryTree X (n + rem * M_B)
  | 0, g => (cont g).weaken (by omega)
  | rem + 1, g =>
      (queryBatch g M_B fun batch =>
        let hits := univ.filter fun i : Fin M_B => (batch i).2 = h (batch i).1
        if hm : m_B ≤ hits.card then
          let S_B : List (X × Bool) :=
            List.ofFn fun j : Fin m_B => batch (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩)
          let f := chooseConsistent C (S_A ++ S_B)
          boostInnerLoop C m_B M_B h h₂ S_A cont rem (refineHyp h h₂ g f)
        else
          (cont g).weaken (Nat.le_add_right n (rem * M_B))).weaken
        (Nat.le_of_eq (by ring))

/-- One error-halving round of `BoostEQ`, passing the improved hypothesis to `cont`. -/
private noncomputable def halveErrorTree (C : ConceptClass X Bool)
    (d : ℕ) (ε δ : ℝ) (h : X → Bool) {n : ℕ}
    (cont : (X → Bool) → EqQueryTree X n) :
    EqQueryTree X (n + boostRoundQueries d ε δ) :=
  let L := boostInnerSteps ε
  let m₁ := boostM1 d ε δ
  let m_A := boostMA d ε δ
  let M_A := boostBatchA d ε δ
  let m_B := boostMB d ε δ
  let M_B := boostBatchB d ε δ
  (queryBatch h m₁ fun batch1 =>
    let h₂ := chooseConsistent C (List.ofFn batch1)
    queryBatch h M_A fun batchA =>
      let hits := univ.filter fun i : Fin M_A => h (batchA i).1 ≠ h₂ (batchA i).1
      if hm : m_A ≤ hits.card then
        let S_A : List (X × Bool) :=
          List.ofFn fun j : Fin m_A => batchA (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩)
        boostInnerLoop C m_B M_B h h₂ S_A cont L h₂
      else
        (cont h).weaken (Nat.le_add_right n (L * M_B))).weaken
    (Nat.le_of_eq (by simp only [boostRoundQueries, L, m₁, M_A, M_B]; ring))

/-- Outer loop of `BoostEQ` running `rem` halving rounds from hypothesis `h`. -/
private noncomputable def boostOuterLoop (C : ConceptClass X Bool) (d : ℕ) (ε δ : ℝ) :
    ∀ (rem : ℕ), (X → Bool) → EqQueryTree X (rem * boostRoundQueries d ε δ)
  | 0, h => .output h
  | rem + 1, h =>
      (halveErrorTree C d ε δ h fun h' => boostOuterLoop C d ε δ rem h').weaken
        (Nat.le_of_eq (by ring))

/-- The unconditional ideal equivalence-query PAC learner `BoostEQ` (`EqQueryTree`) for any concept
class `C` of VC dimension at most `d`. -/
noncomputable def boostEqTree (C : ConceptClass X Bool) (d : ℕ) (ε δ : ℝ) :
    EqQueryTree X (boostEqQueryCount d ε δ) :=
  boostOuterLoop C d ε δ (boostOuterRounds ε) (fun _ => false)

/-! ### Correctness proof for `BoostEQ` -/

private theorem boostOuterRounds_pos (ε : ℝ) : 0 < boostOuterRounds ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private theorem boostInnerSteps_pos (ε : ℝ) : 0 < boostInnerSteps ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private theorem boostStepDelta_pos {ε δ : ℝ} (hδ : 0 < δ) : 0 < boostStepDelta ε δ := by
  unfold boostStepDelta
  have hK : (0 : ℝ) < boostOuterRounds ε := Nat.cast_pos.mpr (boostOuterRounds_pos ε)
  have hL : (0 : ℝ) < boostInnerSteps ε := Nat.cast_pos.mpr (boostInnerSteps_pos ε)
  positivity

private theorem boostStepDelta_le_one {ε δ : ℝ} (hδ1 : δ ≤ 1) :
    boostStepDelta ε δ ≤ 1 := by
  unfold boostStepDelta
  have hK : (1 : ℝ) ≤ boostOuterRounds ε := by exact_mod_cast boostOuterRounds_pos ε
  have hL : (1 : ℝ) ≤ boostInnerSteps ε := by exact_mod_cast boostInnerSteps_pos ε
  have hden : (1 : ℝ) ≤ (boostOuterRounds ε : ℝ) * (2 * (boostInnerSteps ε : ℝ) + 3) := by
    nlinarith
  exact (div_le_one (by linarith)).mpr (hδ1.trans hden)

private theorem two_pow_neg_boostInnerSteps_le {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ boostInnerSteps ε ≤ ε / 4 := by
  have hle : ⌈Real.logb 2 (4 / ε)⌉₊ ≤ boostInnerSteps ε := by
    unfold boostInnerSteps
    exact (Nat.le_succ _).trans (le_max_right _ _)
  have hlog : Real.logb 2 (4 / ε) ≤ (boostInnerSteps ε : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hpow : 4 / ε ≤ (2 : ℝ) ^ boostInnerSteps ε := by
    calc 4 / ε = (2 : ℝ) ^ Real.logb 2 (4 / ε) :=
          (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (boostInnerSteps ε : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = (2 : ℝ) ^ boostInnerSteps ε := Real.rpow_natCast _ _
  rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
  have hinv : (ε / 4)⁻¹ = 4 / ε := by field_simp
  rwa [hinv]

private theorem two_pow_neg_boostOuterRounds_le {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ boostOuterRounds ε ≤ ε / 2 := by
  have hle : ⌈Real.logb 2 (2 / ε)⌉₊ ≤ boostOuterRounds ε := le_max_right _ _
  have hlog : Real.logb 2 (2 / ε) ≤ (boostOuterRounds ε : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hpow : 2 / ε ≤ (2 : ℝ) ^ boostOuterRounds ε := by
    calc 2 / ε = (2 : ℝ) ^ Real.logb 2 (2 / ε) :=
          (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (boostOuterRounds ε : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = (2 : ℝ) ^ boostOuterRounds ε := Real.rpow_natCast _ _
  rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
  have hinv : (ε / 2)⁻¹ = 2 / ε := by field_simp
  rwa [hinv]

/-- Partition of `classifierDist D g c` when `g` agrees with `h` wherever `h = h₂`. -/
private theorem classifierDist_decomp (D : PMF X) (c h h₂ g : X → Bool)
    (hg : ∀ x, h x = h₂ x → g x = h x) :
    classifierDist D g c =
      (D.toOuterMeasure {x | h x ≠ c x ∧ h x = h₂ x}).toReal +
      (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ g x ≠ c x}).toReal +
      (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal := by
  classical
  rw [← ENNReal.toReal_ofReal (classifierDist_nonneg D g c), classifierDist_eq_toOuterMeasure]
  simp_rw [toOuterMeasure_apply_toReal]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hhc : h x = c x
  · by_cases hgc : g x = c x <;> simp [hhc, hgc]
  · by_cases hhh2 : h x = h₂ x
    · have hgx : g x = h x := hg x hhh2
      simp [hhh2, hgx]
    · by_cases hgc : g x = c x <;> simp [hhc, hhh2, hgc]

omit [Fintype X] in
private theorem refineHyp_agree (h h₂ g f : X → Bool)
    (hg : ∀ x, h x = h₂ x → g x = h x) :
    ∀ x, h x = h₂ x → refineHyp h h₂ g f x = h x := by
  intro x hx
  simp [refineHyp, hx, hg x hx]

omit [Fintype X] in
private theorem refineHyp_B10_sub (c h h₂ g f : X → Bool) :
    {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ refineHyp h h₂ g f x ≠ c x} ⊆
      {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ g x ≠ c x} ∪
      ({x | h x ≠ c x ∧ h x ≠ h₂ x} ∩ {x | f x ≠ c x}) := by
  intro x ⟨h1, h2, h3⟩
  dsimp only [refineHyp] at h3
  by_cases hgh2 : g x = h₂ x
  · rw [ite_eq_left ⟨h2, hgh2⟩] at h3
    exact Or.inr ⟨⟨h1, h2⟩, h3⟩
  · rw [ite_eq_right (fun hc => hgh2 hc.2)] at h3
    exact Or.inl ⟨h1, h2, h3⟩

omit [Fintype X] in
private theorem refineHyp_B01_sub (c h h₂ g f : X → Bool)
    (hg : ∀ x, h x = h₂ x → g x = h x) :
    {x | h x = c x ∧ refineHyp h h₂ g f x ≠ c x} ⊆
      {x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x} := by
  intro x ⟨h1, h2⟩
  dsimp only [refineHyp] at h2
  have hne : h x ≠ h₂ x := by
    intro heq
    rw [ite_eq_right (fun hc => hc.1 heq)] at h2
    exact h2 ((hg x heq).trans h1)
  have hgh2 : g x = h₂ x := by
    by_contra hgne
    rw [ite_eq_right (fun hc => hgne hc.2)] at h2
    have hgh : g x = h x := by
      cases hhx : h x <;> cases hh2x : h₂ x <;> cases hgx : g x <;> simp_all
    exact h2 (hgh.trans h1)
  rw [ite_eq_left ⟨hne, hgh2⟩] at h2
  have hgc : g x ≠ c x := by rw [hgh2, ← h1]; exact Ne.symm hne
  exact ⟨⟨h1, hgc⟩, h2⟩

/-- Core failure bound for `boostInnerLoop`: starting after `ℓ` completed inner steps with `rem`
remaining (`ℓ + rem = L`), under the Step 1–2 invariants (`B₁₁ ≤ p/8`, `S_A` is a `1/(8L)`-net on
`B₁₀`) and Step 3 invariants on `g`, the probability that `boostInnerLoop` fails to output an
`ε`-accurate hypothesis is at most `2 * rem * δ₁ + β`. -/
private theorem boostInnerLoop_failure_le {D : PMF X} {C : ConceptClass X Bool} {c : X → Bool}
    {d : ℕ} (hc : c ∈ C) (hC : ∀ W : Finset X, SetShatters C ↑W → W.card ≤ d)
    {ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β)
    (h h₂ : X → Bool) (S_A : List (X × Bool))
    (hSA_lbl : ∀ q ∈ S_A, q.2 = c q.1)
    (hSA_net : ∀ f ∈ C, (∀ q ∈ S_A, f q.1 = c q.1) →
      (D.toOuterMeasure ({x | h x ≠ c x ∧ h x ≠ h₂ x} ∩ {x | f x ≠ c x})).toReal ≤
        classifierDist D h c / (8 * (boostInnerSteps ε : ℝ)))
    (hB11 : (D.toOuterMeasure {x | h x ≠ c x ∧ h x = h₂ x}).toReal ≤
      classifierDist D h c / 8)
    {n : ℕ} (cont : (X → Bool) → EqQueryTree X n)
    (hcont : ∀ h' : X → Bool, classifierDist D h' c ≤ classifierDist D h c / 2 + ε / 4 →
      ((runIdealEq D c (cont h')).toOuterMeasure {out | ε < classifierDist D out c}).toReal ≤ β) :
    ∀ (rem ℓ : ℕ) (g : X → Bool),
      ℓ + rem = boostInnerSteps ε →
      (∀ x, h x = h₂ x → g x = h x) →
      (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ g x ≠ c x}).toReal ≤
        (ℓ : ℝ) * (classifierDist D h c / (8 * (boostInnerSteps ε : ℝ))) →
      (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal ≤ (1 / 2 : ℝ) ^ ℓ →
      ((runIdealEq D c (boostInnerLoop C (boostMB d ε δ) (boostBatchB d ε δ) h h₂ S_A cont
          rem g)).toOuterMeasure {out | ε < classifierDist D out c}).toReal ≤
        2 * (rem : ℝ) * boostStepDelta ε δ + β := by
  classical
  set L := boostInnerSteps ε
  set δ₁ := boostStepDelta ε δ
  set m_B := boostMB d ε δ
  set M_B := boostBatchB d ε δ
  set BadOut : Set (X → Bool) := {out | ε < classifierDist D out c}
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (boostInnerSteps_pos ε)
  have hδ1_pos : 0 < δ₁ := boostStepDelta_pos hδ0
  have hδ1_le : δ₁ ≤ 1 := boostStepDelta_le_one hδ1
  have hmB_pos : 0 < m_B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMB_pos : 0 < M_B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmB_vc : vcSampleSize d (1 / 2) δ₁ ≤ (m_B : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈vcSampleSize d (1 / 2) δ₁⌉₊)
  have hMB_hoeff : 4 * (m_B : ℝ) + 8 * Real.log (1 / δ₁) ≤ (M_B : ℝ) := by
    have h1 : (4 * m_B + ⌈8 * Real.log (1 / δ₁)⌉₊ : ℕ) ≤ M_B := le_max_right 1 _
    have h2 : 4 * (m_B : ℝ) + 8 * Real.log (1 / δ₁) ≤
        ((4 * m_B + ⌈8 * Real.log (1 / δ₁)⌉₊ : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (8 * Real.log (1 / δ₁))]
    exact h2.trans (by exact_mod_cast h1)
  intro rem
  induction rem with
  | zero =>
      intro ℓ g hℓL hg hB10 hB01
      have hℓeq : ℓ = L := by omega
      subst hℓeq
      rw [boostInnerLoop, runIdealEq_weaken]
      have hB10' : (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ g x ≠ c x}).toReal ≤
          classifierDist D h c / 8 := by
        have hsimp : (L : ℝ) * (classifierDist D h c / (8 * (L : ℝ))) =
            classifierDist D h c / 8 := by field_simp [hLpos.ne']
        linarith
      have hB01' : (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal ≤ ε / 4 :=
        hB01.trans (two_pow_neg_boostInnerSteps_le hε)
      have hdist : classifierDist D g c ≤ classifierDist D h c / 2 + ε / 4 := by
        rw [classifierDist_decomp D c h h₂ g hg]
        linarith [classifierDist_nonneg D h c]
      simpa using hcont g hdist
  | succ rem ih =>
      intro ℓ g hℓL hg hB10 hB01
      rw [boostInnerLoop, runIdealEq_weaken]
      rcases eq_or_lt_of_le (classifierDist_nonneg D g c) with hg0 | hgpos
      · rw [runIdealEq_queryBatch_of_zero D c g hg0.symm hMB_pos]
        have hnot : g ∉ BadOut := by simp [BadOut, ← hg0, hε.le]
        rw [PMF.toOuterMeasure_pure_apply]
        simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
        positivity
      · rw [runIdealEq_queryBatch_of_pos D c g hgpos]
        have hEg : D.toOuterMeasure {x | g x ≠ c x} ≠ 0 := by
          rw [← disagreeMass_eq_toOuterMeasure, ne_eq, disagreeMass_eq_zero_iff]; exact hgpos.ne'
        set ν_g := condPMF D {x | g x ≠ c x} hEg
        set E_B : Set X := {x | h x = c x}
        have hE_B_prob : (ν_g.toOuterMeasure E_B).toReal =
            (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal / classifierDist D g c := by
          rw [condPMF_toOuterMeasure_toReal]
          have hinter : {x | g x ≠ c x} ∩ E_B = {x | h x = c x ∧ g x ≠ c x} := by
            ext x; simp [E_B, and_comm]
          rw [hinter, ← disagreeMass_eq_toOuterMeasure, disagreeMass_toReal]
        -- Helper: for any `S : Fin M_B → X`, relate the batch's `hits` to `hitIndices E_B S`.
        have hhits_eq : ∀ S : Fin M_B → X,
            (univ.filter fun i : Fin M_B => c (S i) = h (S i)) = hitIndices E_B S := by
          intro S; ext i; simp [hitIndices_eq, E_B, eq_comm]
        -- Helper: bound failure when `m_B ≤ (hitIndices E_B S).card` and `firstHits` is a 1/2-net.
        have hstep_good : ∀ (S : Fin M_B → X) (hm : m_B ≤ (hitIndices E_B S).card),
            (∀ f ∈ C,
              (∀ j : Fin m_B, f (firstHits E_B S hm j) = c (firstHits E_B S hm j)) →
              (D.toOuterMeasure ({x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x})).toReal ≤
                (1 / 2 : ℝ) * (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal) →
            ((runIdealEq D c
              (let batch : Fin M_B → X × Bool := fun i => (S i, c (S i))
               let hits := univ.filter fun i : Fin M_B => (batch i).2 = h (batch i).1
               if hm' : m_B ≤ hits.card then
                 let S_B : List (X × Bool) := List.ofFn fun j : Fin m_B =>
                   batch (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm'⟩)
                 let f := chooseConsistent C (S_A ++ S_B)
                 boostInnerLoop C m_B M_B h h₂ S_A cont rem (refineHyp h h₂ g f)
               else
                 (cont g).weaken (Nat.le_add_right n (rem * M_B)))).toOuterMeasure BadOut).toReal ≤
              2 * (rem : ℝ) * δ₁ + β := by
          intro S hm hnet
          have hm' : m_B ≤ (univ.filter fun i : Fin M_B => c (S i) = h (S i)).card := by
            rwa [hhits_eq S]
          simp only [hm', ↓reduceDIte]
          set hits := univ.filter fun i : Fin M_B => c (S i) = h (S i)
          set S_B : List (X × Bool) := List.ofFn fun j : Fin m_B =>
            (S (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm'⟩),
             c (S (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm'⟩)))
          set f := chooseConsistent C (S_A ++ S_B)
          have hlbl : ∀ q ∈ S_A ++ S_B, q.2 = c q.1 := by
            intro q hq
            rcases List.mem_append.mp hq with hqA | hqB
            · exact hSA_lbl q hqA
            · rw [List.mem_ofFn] at hqB
              obtain ⟨j, rfl⟩ := hqB
              rfl
          obtain ⟨hfC, hfagree⟩ := chooseConsistent_spec hc hlbl
          have hfA : ∀ q ∈ S_A, f q.1 = c q.1 := fun q hq =>
            hfagree q (List.mem_append_left S_B hq)
          have hfB : ∀ j : Fin m_B, f (firstHits E_B S hm j) = c (firstHits E_B S hm j) := by
            intro j
            have hmemB : (firstHits E_B S hm j, c (firstHits E_B S hm j)) ∈ S_B := by
              rw [List.mem_ofFn]
              refine ⟨j, ?_⟩
              have heq_idx : hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm'⟩ =
                  (hitIndices E_B S).orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩ :=
                orderEmbOfFin_congr (hhits_eq S) hm' hm j
              simp [firstHits_apply, heq_idx]
            exact hfagree _ (List.mem_append_right S_A hmemB)
          have hB10_next : (D.toOuterMeasure
              {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ refineHyp h h₂ g f x ≠ c x}).toReal ≤
              ((ℓ + 1 : ℕ) : ℝ) * (classifierDist D h c / (8 * (L : ℝ))) := by
            have hsub := refineHyp_B10_sub c h h₂ g f
            have hmeas : D.toOuterMeasure
                {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ refineHyp h h₂ g f x ≠ c x} ≤
                D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ g x ≠ c x} +
                D.toOuterMeasure ({x | h x ≠ c x ∧ h x ≠ h₂ x} ∩ {x | f x ≠ c x}) :=
              (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
            have hreal := ENNReal.toReal_le_add hmeas (toOuterMeasure_ne_top _ _)
              (toOuterMeasure_ne_top _ _)
            have hnew := hSA_net f hfC hfA
            push_cast
            linarith
          have hB01_next : (D.toOuterMeasure
              {x | h x = c x ∧ refineHyp h h₂ g f x ≠ c x}).toReal ≤ (1 / 2 : ℝ) ^ (ℓ + 1) := by
            have hsub := refineHyp_B01_sub c h h₂ g f hg
            have hreal := ENNReal.toReal_mono (toOuterMeasure_ne_top D _)
              (MeasureTheory.measure_mono (μ := D.toOuterMeasure) hsub)
            have hnetf := hnet f hfC hfB
            rw [pow_succ']
            linarith
          exact ih (ℓ + 1) (refineHyp h h₂ g f) (by omega) (refineHyp_agree h h₂ g f hg)
            hB10_next hB01_next
        -- Bound the probability of the bad batch event `BadBatch`.
        set BadBatch : Set (Fin M_B → X) :=
          if (1 / 2 : ℝ) ≤ (ν_g.toOuterMeasure E_B).toReal then
            {S | (hitIndices E_B S).card < m_B} ∪
            {S | ∃ hm : m_B ≤ (hitIndices E_B S).card,
              ∃ f ∈ C,
                (1 / 2 : ℝ) * (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal <
                  (D.toOuterMeasure ({x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x})).toReal ∧
                ∀ j : Fin m_B, f (firstHits E_B S hm j) = c (firstHits E_B S hm j)}
          else
            {S | ∃ hm : m_B ≤ (hitIndices E_B S).card,
              ∃ f ∈ C,
                (1 / 2 : ℝ) * (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal <
                  (D.toOuterMeasure ({x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x})).toReal ∧
                ∀ j : Fin m_B, f (firstHits E_B S hm j) = c (firstHits E_B S hm j)}
        -- Bound the net-failure piece uniformly by `δ₁`.
        have hnet_fail_le : ((pi fun _ : Fin M_B => ν_g).toOuterMeasure
            {S : Fin M_B → X | ∃ hm : m_B ≤ (hitIndices E_B S).card,
              ∃ f ∈ C,
                (1 / 2 : ℝ) * (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal <
                  (D.toOuterMeasure ({x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x})).toReal ∧
                ∀ j : Fin m_B, f (firstHits E_B S hm j) = c (firstHits E_B S hm j)}).toReal ≤
            δ₁ := by
          by_cases hEB0 : ν_g.toOuterMeasure E_B = 0
          · have hzero : ((pi fun _ : Fin M_B => ν_g).toOuterMeasure
                {S : Fin M_B → X | ∃ hm : m_B ≤ (hitIndices E_B S).card,
                  ∃ f ∈ C,
                    (1 / 2 : ℝ) * (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal <
                      (D.toOuterMeasure ({x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x})).toReal ∧
                    ∀ j : Fin m_B, f (firstHits E_B S hm j) = c (firstHits E_B S hm j)}).toReal =
                0 := by
              rw [toOuterMeasure_apply_toReal]
              refine sum_eq_zero fun S _ => ?_
              by_cases hmem : S ∈ {S : Fin M_B → X | ∃ hm : m_B ≤ (hitIndices E_B S).card,
                  ∃ f ∈ C,
                    (1 / 2 : ℝ) * (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal <
                      (D.toOuterMeasure ({x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x})).toReal ∧
                    ∀ j : Fin m_B, f (firstHits E_B S hm j) = c (firstHits E_B S hm j)}
              · obtain ⟨hm, _⟩ := hmem
                have hne : (hitIndices E_B S).Nonempty :=
                  Finset.card_pos.mp (hmB_pos.trans_le hm)
                obtain ⟨i0, hi0⟩ := hne
                rw [hitIndices_eq, mem_filter] at hi0
                have hnu0 : ν_g (S i0) = 0 := by
                  have hle : ν_g (S i0) ≤ ν_g.toOuterMeasure E_B := by
                    rw [PMF.toOuterMeasure_apply_fintype]
                    calc ν_g (S i0) = E_B.indicator ν_g (S i0) := by simp [hi0.2]
                      _ ≤ ∑ x : X, E_B.indicator ν_g x :=
                        single_le_sum (f := fun x => E_B.indicator ν_g x)
                          (fun _ _ => zero_le) (mem_univ _)
                  exact le_antisymm (hle.trans hEB0.le) zero_le
                have hpi0 : pi (fun _ : Fin M_B => ν_g) S = 0 := by
                  rw [pi_apply]; exact prod_eq_zero (mem_univ i0) hnu0
                simp [hpi0]
              · rw [ite_eq_right hmem]
            linarith
          · have hD01_ne : D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x} ≠ 0 := by
              intro hz
              have hto0 : (ν_g.toOuterMeasure E_B).toReal = 0 := by
                rw [hE_B_prob, hz, ENNReal.toReal_zero, zero_div]
              exact (ENNReal.toReal_pos hEB0 (toOuterMeasure_ne_top _ _)).ne' hto0
            have hD01_pos : 0 < (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal :=
              ENNReal.toReal_pos hD01_ne (toOuterMeasure_ne_top _ _)
            have hcond_eq : condPMF ν_g E_B hEB0 =
                condPMF D {x | h x = c x ∧ g x ≠ c x} hD01_ne := by
              have hinter : {x | g x ≠ c x} ∩ E_B = {x | h x = c x ∧ g x ≠ c x} := by
                ext x; simp [E_B, and_comm]
              have h12 : D.toOuterMeasure ({x | g x ≠ c x} ∩ E_B) ≠ 0 := by rwa [hinter]
              calc condPMF ν_g E_B hEB0 = condPMF D ({x | g x ≠ c x} ∩ E_B) h12 :=
                    condPMF_condPMF D {x | g x ≠ c x} E_B hEg hEB0 h12
                _ = condPMF D {x | h x = c x ∧ g x ≠ c x} hD01_ne := by
                    apply PMF.ext; intro x; simp [condPMF_apply, hinter]
            refine (pi_firstHits_bad_le ν_g E_B hEB0 (fun t : Fin m_B → X =>
              ∃ f ∈ C,
                (1 / 2 : ℝ) * (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal <
                  (D.toOuterMeasure ({x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x})).toReal ∧
                ∀ j : Fin m_B, f (t j) = c (t j))).trans ?_
            rw [hcond_eq]
            have hsub : {t : Fin m_B → X | ∃ f ∈ C,
                (1 / 2 : ℝ) * (D.toOuterMeasure {x | h x = c x ∧ g x ≠ c x}).toReal <
                  (D.toOuterMeasure ({x | h x = c x ∧ g x ≠ c x} ∩ {x | f x ≠ c x})).toReal ∧
                ∀ j : Fin m_B, f (t j) = c (t j)} ⊆
                {t : Fin m_B → X | ∃ f ∈ C,
                  (1 / 2 : ℝ) ≤ classifierDist (condPMF D {x | h x = c x ∧ g x ≠ c x} hD01_ne) f c ∧
                  ∀ j : Fin m_B, f (t j) = c (t j)} := by
              intro t ⟨f, hfC, hgt, hfag⟩
              refine ⟨f, hfC, ?_, hfag⟩
              rw [condPMF_classifierDist, le_div_iff₀ hD01_pos]
              linarith
            exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub)).trans
              (pi_not_epsNet_le _ hC (by norm_num) (by norm_num) hδ1_pos hδ1_le hmB_vc)
        have hBadBatch_le : ((pi fun _ : Fin M_B => ν_g).toOuterMeasure BadBatch).toReal ≤
            2 * δ₁ := by
          dsimp only [BadBatch]
          by_cases hr : (1 / 2 : ℝ) ≤ (ν_g.toOuterMeasure E_B).toReal
          · simp only [hr, ↓reduceIte]
            have h1 := pi_card_hitIndices_lt_le ν_g E_B hδ1_pos hδ1_le hr hMB_pos hMB_hoeff
            refine (ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
              (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)).trans ?_
            linarith
          · simp only [hr, ↓reduceIte]
            linarith
        -- Apply `toOuterMeasure_bind_failure_toReal_le` with precondition `BadBatchᶜ`!
        have hgood_step : ∀ S : Fin M_B → X, S ∈ (pi fun _ : Fin M_B => ν_g).support →
            S ∈ BadBatchᶜ →
            ((runIdealEq D c
              (let batch : Fin M_B → X × Bool := fun i => (S i, c (S i))
               let hits := univ.filter fun i : Fin M_B => (batch i).2 = h (batch i).1
               if hm' : m_B ≤ hits.card then
                 let S_B : List (X × Bool) := List.ofFn fun j : Fin m_B =>
                   batch (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm'⟩)
                 let f := chooseConsistent C (S_A ++ S_B)
                 boostInnerLoop C m_B M_B h h₂ S_A cont rem (refineHyp h h₂ g f)
               else
                 (cont g).weaken (Nat.le_add_right n (rem * M_B)))).toOuterMeasure BadOut).toReal ≤
              2 * (rem : ℝ) * δ₁ + β := by
          intro S _ hnotBad
          by_cases hm : m_B ≤ (hitIndices E_B S).card
          · refine hstep_good S hm fun f hfC hfag => ?_
            by_contra hgt
            push Not at hgt
            apply hnotBad
            dsimp only [BadBatch]
            split_ifs
            · exact Or.inr ⟨hm, f, hfC, hgt, hfag⟩
            · exact ⟨hm, f, hfC, hgt, hfag⟩
          · -- `< m_B` hits: since `S ∉ BadBatch`, we must have `ν_g(E_B) < 1/2`!
            have hr_lt : (ν_g.toOuterMeasure E_B).toReal < 1 / 2 := by
              by_contra hr
              push Not at hr
              apply hnotBad
              dsimp only [BadBatch]
              simp only [hr, ↓reduceIte]
              exact Or.inl (not_le.mp hm)
            have hm' : ¬ m_B ≤ (univ.filter fun i : Fin M_B => c (S i) = h (S i)).card := by
              rwa [hhits_eq S]
            simp only [hm', ↓reduceDIte, runIdealEq_weaken]
            have hB10_le : (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ g x ≠ c x}).toReal ≤
                classifierDist D h c / 8 := by
              have hℓ_le : (ℓ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show ℓ ≤ L by omega)
              have hnonneg : 0 ≤ classifierDist D h c / (8 * (L : ℝ)) :=
                div_nonneg (classifierDist_nonneg D h c) (by positivity)
              calc _ ≤ (ℓ : ℝ) * (classifierDist D h c / (8 * (L : ℝ))) := hB10
                _ ≤ (L : ℝ) * (classifierDist D h c / (8 * (L : ℝ))) :=
                    mul_le_mul_of_nonneg_right hℓ_le hnonneg
                _ = classifierDist D h c / 8 := by field_simp [hLpos.ne']
            rw [hE_B_prob, div_lt_iff₀ hgpos] at hr_lt
            have hdecomp := classifierDist_decomp D c h h₂ g hg
            have hdist : classifierDist D g c ≤ classifierDist D h c / 2 + ε / 4 := by linarith
            have hcg := hcont g hdist
            have hnn : 0 ≤ 2 * (rem : ℝ) * δ₁ := by positivity
            linarith
        have hbind := toOuterMeasure_bind_failure_toReal_le (pi fun _ : Fin M_B => ν_g)
          (fun S => runIdealEq D c
            (let batch : Fin M_B → X × Bool := fun i => (S i, c (S i))
             let hits := univ.filter fun i : Fin M_B => (batch i).2 = h (batch i).1
             if hm' : m_B ≤ hits.card then
               let S_B : List (X × Bool) := List.ofFn fun j : Fin m_B =>
                 batch (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm'⟩)
               let f := chooseConsistent C (S_A ++ S_B)
               boostInnerLoop C m_B M_B h h₂ S_A cont rem (refineHyp h h₂ g f)
             else
               (cont g).weaken (Nat.le_add_right n (rem * M_B))))
          BadBatchᶜ BadOut (error := 2 * (rem : ℝ) * δ₁ + β) (by positivity) hgood_step
        rw [compl_compl] at hbind
        push_cast
        linarith

/-- One outer halving round reduces failure by adding at most `(2 * L + 3) * δ₁` on top of the
continuation's failure probability `β`. -/
private theorem halveErrorTree_failure_le {D : PMF X} {C : ConceptClass X Bool} {c : X → Bool}
    {d : ℕ} (hc : c ∈ C) (hC : ∀ W : Finset X, SetShatters C ↑W → W.card ≤ d)
    {ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β)
    (h : X → Bool) {n : ℕ} (cont : (X → Bool) → EqQueryTree X n)
    (hcont : ∀ h' : X → Bool, classifierDist D h' c ≤ classifierDist D h c / 2 + ε / 4 →
      ((runIdealEq D c (cont h')).toOuterMeasure {out | ε < classifierDist D out c}).toReal ≤ β) :
    ((runIdealEq D c (halveErrorTree C d ε δ h cont)).toOuterMeasure
      {out | ε < classifierDist D out c}).toReal ≤
      (2 * (boostInnerSteps ε : ℝ) + 3) * boostStepDelta ε δ + β := by
  classical
  set L := boostInnerSteps ε
  set δ₁ := boostStepDelta ε δ
  set m₁ := boostM1 d ε δ
  set m_A := boostMA d ε δ
  set M_A := boostBatchA d ε δ
  set m_B := boostMB d ε δ
  set M_B := boostBatchB d ε δ
  set BadOut : Set (X → Bool) := {out | ε < classifierDist D out c}
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (boostInnerSteps_pos ε)
  have hδ1_pos : 0 < δ₁ := boostStepDelta_pos hδ0
  have hδ1_le : δ₁ ≤ 1 := boostStepDelta_le_one hδ1
  have hm1_pos : 0 < m₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmA_pos : 0 < m_A := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMA_pos : 0 < M_A := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm1_vc : vcSampleSize d (1 / 8) δ₁ ≤ (m₁ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈vcSampleSize d (1 / 8) δ₁⌉₊)
  have hmA_vc : vcSampleSize d (1 / (8 * (L : ℝ))) δ₁ ≤ (m_A : ℝ) := by
    have hle : ⌈vcSampleSize d (1 / (8 * (L : ℝ))) δ₁⌉₊ ≤ m_A := le_max_right 1 _
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
  have hMA_hoeff : 4 * (m_A : ℝ) + 8 * Real.log (1 / δ₁) ≤ (M_A : ℝ) := by
    have h1 : (4 * m_A + ⌈8 * Real.log (1 / δ₁)⌉₊ : ℕ) ≤ M_A := le_max_right 1 _
    have h2 : 4 * (m_A : ℝ) + 8 * Real.log (1 / δ₁) ≤
        ((4 * m_A + ⌈8 * Real.log (1 / δ₁)⌉₊ : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (8 * Real.log (1 / δ₁))]
    exact h2.trans (by exact_mod_cast h1)
  rw [halveErrorTree, runIdealEq_weaken]
  rcases eq_or_lt_of_le (classifierDist_nonneg D h c) with hh0 | hhpos
  · rw [runIdealEq_queryBatch_of_zero D c h hh0.symm hm1_pos, PMF.toOuterMeasure_pure_apply]
    have hnot : h ∉ BadOut := by simp [BadOut, ← hh0, hε.le]
    simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
    positivity
  · rw [runIdealEq_queryBatch_of_pos D c h hhpos]
    have hEh : D.toOuterMeasure {x | h x ≠ c x} ≠ 0 := by
      rw [← disagreeMass_eq_toOuterMeasure, ne_eq, disagreeMass_eq_zero_iff]; exact hhpos.ne'
    set ν_h := condPMF D {x | h x ≠ c x} hEh
    set Bad1 : Set (Fin m₁ → X) :=
      {S1 | ∃ f ∈ C, (1 / 8 : ℝ) ≤ classifierDist ν_h f c ∧ ∀ i, f (S1 i) = c (S1 i)}
    have hBad1_le : ((pi fun _ : Fin m₁ => ν_h).toOuterMeasure Bad1).toReal ≤ δ₁ :=
      pi_not_epsNet_le ν_h hC (by norm_num) (by norm_num) hδ1_pos hδ1_le hm1_vc
    have hstep1 : ∀ S1 : Fin m₁ → X, S1 ∈ (pi fun _ : Fin m₁ => ν_h).support → S1 ∈ Bad1ᶜ →
        ((runIdealEq D c
          (let h₂ := chooseConsistent C (List.ofFn fun i : Fin m₁ => (S1 i, c (S1 i)))
           queryBatch h M_A fun batchA =>
             let hits := univ.filter fun i : Fin M_A => h (batchA i).1 ≠ h₂ (batchA i).1
             if hm : m_A ≤ hits.card then
               let S_A : List (X × Bool) := List.ofFn fun j : Fin m_A =>
                 batchA (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩)
               boostInnerLoop C m_B M_B h h₂ S_A cont L h₂
             else
               (cont h).weaken (Nat.le_add_right n (L * M_B)))).toOuterMeasure BadOut).toReal ≤
          (2 * (L : ℝ) + 2) * δ₁ + β := by
      intro S1 _ hS1good
      set h₂ := chooseConsistent C (List.ofFn fun i : Fin m₁ => (S1 i, c (S1 i)))
      have hlbl1 : ∀ q ∈ List.ofFn (fun i : Fin m₁ => (S1 i, c (S1 i))), q.2 = c q.1 := by
        intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; rfl
      obtain ⟨hh2C, hh2agree⟩ := chooseConsistent_spec hc hlbl1
      have hh2_lt : classifierDist ν_h h₂ c < 1 / 8 := by
        by_contra hge
        push Not at hge
        exact hS1good ⟨h₂, hh2C, hge, fun i =>
          hh2agree (S1 i, c (S1 i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
      -- Convert `classifierDist ν_h h₂ c < 1/8` into `D(B₁₁) ≤ p/8` and `ν_h(S) ≥ 7/8`.
      have hB11_eq : {x | h x ≠ c x} ∩ {x | h₂ x ≠ c x} = {x | h x ≠ c x ∧ h x = h₂ x} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        cases h x <;> cases h₂ x <;> cases c x <;> simp
      have hB11_le : (D.toOuterMeasure {x | h x ≠ c x ∧ h x = h₂ x}).toReal ≤
          classifierDist D h c / 8 := by
        rw [condPMF_classifierDist, hB11_eq, ← disagreeMass_eq_toOuterMeasure, disagreeMass_toReal,
          div_lt_iff₀ hhpos] at hh2_lt
        linarith
      set E_A : Set X := {x | h x ≠ h₂ x}
      have hB10_inter : {x | h x ≠ c x} ∩ E_A = {x | h x ≠ c x ∧ h x ≠ h₂ x} := by
        ext x; rfl
      have hB10_plus_B11 :
          (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x}).toReal +
          (D.toOuterMeasure {x | h x ≠ c x ∧ h x = h₂ x}).toReal = classifierDist D h c := by
        rw [← ENNReal.toReal_ofReal (classifierDist_nonneg D h c), classifierDist_eq_toOuterMeasure]
        simp_rw [toOuterMeasure_apply_toReal]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        by_cases h1 : h x ≠ c x <;> by_cases h2 : h x = h₂ x <;> simp [h1, h2]
      have hB10_ge : (7 / 8 : ℝ) * classifierDist D h c ≤
          (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x}).toReal := by linarith
      have hEA_ge : (1 / 2 : ℝ) ≤ (ν_h.toOuterMeasure E_A).toReal := by
        rw [condPMF_toOuterMeasure_toReal, hB10_inter, ← disagreeMass_eq_toOuterMeasure,
          disagreeMass_toReal, le_div_iff₀ hhpos]
        linarith
      have hEA_ne : ν_h.toOuterMeasure E_A ≠ 0 := by
        intro hz
        have : (ν_h.toOuterMeasure E_A).toReal = 0 := by simp [hz]
        linarith
      have hB10_ne : D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x} ≠ 0 := by
        intro hz
        have : (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x}).toReal = 0 := by simp [hz]
        linarith
      have hB10_pos : 0 < (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x}).toReal := by linarith
      have hcondA_eq : condPMF ν_h E_A hEA_ne =
          condPMF D {x | h x ≠ c x ∧ h x ≠ h₂ x} hB10_ne := by
        have h12 : D.toOuterMeasure ({x | h x ≠ c x} ∩ E_A) ≠ 0 := by rwa [hB10_inter]
        calc condPMF ν_h E_A hEA_ne = condPMF D ({x | h x ≠ c x} ∩ E_A) h12 :=
              condPMF_condPMF D {x | h x ≠ c x} E_A hEh hEA_ne h12
          _ = condPMF D {x | h x ≠ c x ∧ h x ≠ h₂ x} hB10_ne := by
              apply PMF.ext; intro x; simp [condPMF_apply, hB10_inter]
      rw [runIdealEq_queryBatch_of_pos D c h hhpos]
      set BadA : Set (Fin M_A → X) :=
        {S | (hitIndices E_A S).card < m_A} ∪
        {S | ∃ hm : m_A ≤ (hitIndices E_A S).card,
          ∃ f ∈ C,
            (1 / (8 * (L : ℝ))) ≤
              classifierDist (condPMF D {x | h x ≠ c x ∧ h x ≠ h₂ x} hB10_ne) f c ∧
            ∀ j : Fin m_A, f (firstHits E_A S hm j) = c (firstHits E_A S hm j)}
      have hBadA_le : ((pi fun _ : Fin M_A => ν_h).toOuterMeasure BadA).toReal ≤ 2 * δ₁ := by
        have h1 := pi_card_hitIndices_lt_le ν_h E_A hδ1_pos hδ1_le hEA_ge hMA_pos hMA_hoeff
        have h2 : ((pi fun _ : Fin M_A => ν_h).toOuterMeasure
            {S | ∃ hm : m_A ≤ (hitIndices E_A S).card,
              ∃ f ∈ C,
                (1 / (8 * (L : ℝ))) ≤
                  classifierDist (condPMF D {x | h x ≠ c x ∧ h x ≠ h₂ x} hB10_ne) f c ∧
                ∀ j : Fin m_A,
                  f (firstHits E_A S hm j) = c (firstHits E_A S hm j)}).toReal ≤ δ₁ := by
          refine (pi_firstHits_bad_le ν_h E_A hEA_ne (fun t : Fin m_A → X =>
            ∃ f ∈ C,
              (1 / (8 * (L : ℝ))) ≤
                classifierDist (condPMF D {x | h x ≠ c x ∧ h x ≠ h₂ x} hB10_ne) f c ∧
              ∀ j : Fin m_A, f (t j) = c (t j))).trans ?_
          rw [hcondA_eq]
          exact pi_not_epsNet_le _ hC (by positivity) (by
            have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast boostInnerSteps_pos ε
            rw [div_le_one (by positivity)]; linarith) hδ1_pos hδ1_le hmA_vc
        refine (ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
          (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)).trans ?_
        linarith
      have hstepA : ∀ S : Fin M_A → X, S ∈ (pi fun _ : Fin M_A => ν_h).support → S ∈ BadAᶜ →
          ((runIdealEq D c
            (let hits := univ.filter fun i : Fin M_A => h (S i) ≠ h₂ (S i)
             if hm : m_A ≤ hits.card then
               let S_A : List (X × Bool) := List.ofFn fun j : Fin m_A =>
                 (S (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩),
                  c (S (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩)))
               boostInnerLoop C m_B M_B h h₂ S_A cont L h₂
             else
               (cont h).weaken (Nat.le_add_right n (L * M_B)))).toOuterMeasure BadOut).toReal ≤
            2 * (L : ℝ) * δ₁ + β := by
        intro S _ hSgood
        have hm : m_A ≤ (hitIndices E_A S).card := by
          by_contra hlt; exact hSgood (Or.inl (not_le.mp hlt))
        have hhits_eq : (univ.filter fun i : Fin M_A => h (S i) ≠ h₂ (S i)) =
            hitIndices E_A S := by
          rw [hitIndices_eq]; rfl
        have hm' : m_A ≤ (univ.filter fun i : Fin M_A => h (S i) ≠ h₂ (S i)).card := by
          rwa [hhits_eq]
        simp only [hm', ↓reduceDIte]
        set hitsA := univ.filter fun i : Fin M_A => h (S i) ≠ h₂ (S i)
        set S_A : List (X × Bool) := List.ofFn fun j : Fin m_A =>
          (S (hitsA.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm'⟩),
           c (S (hitsA.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm'⟩)))
        have hSA_lbl : ∀ q ∈ S_A, q.2 = c q.1 := by
          intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨j, rfl⟩ := hq; rfl
        have hSA_net : ∀ f ∈ C, (∀ q ∈ S_A, f q.1 = c q.1) →
            (D.toOuterMeasure ({x | h x ≠ c x ∧ h x ≠ h₂ x} ∩ {x | f x ≠ c x})).toReal ≤
              classifierDist D h c / (8 * (L : ℝ)) := by
          intro f hfC hfag
          have hf_lt : classifierDist (condPMF D {x | h x ≠ c x ∧ h x ≠ h₂ x} hB10_ne) f c <
              1 / (8 * (L : ℝ)) := by
            by_contra hge
            push Not at hge
            refine hSgood (Or.inr ⟨hm, f, hfC, hge, fun j => ?_⟩)
            have hmem : (firstHits E_A S hm j, c (firstHits E_A S hm j)) ∈ S_A := by
              rw [List.mem_ofFn]
              refine ⟨j, ?_⟩
              have heq_idx := orderEmbOfFin_congr hhits_eq hm' hm j
              simp [firstHits_apply, heq_idx]
            exact hfag _ hmem
          rw [condPMF_classifierDist, div_lt_iff₀ hB10_pos] at hf_lt
          have hB10_le_p : (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x}).toReal ≤
              classifierDist D h c := by
            linarith [ENNReal.toReal_nonneg (a := D.toOuterMeasure {x | h x ≠ c x ∧ h x = h₂ x})]
          have hdiv_nn : 0 ≤ 1 / (8 * (L : ℝ)) := by positivity
          calc (D.toOuterMeasure ({x | h x ≠ c x ∧ h x ≠ h₂ x} ∩ {x | f x ≠ c x})).toReal
              ≤ (1 / (8 * (L : ℝ))) *
                  (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x}).toReal := le_of_lt hf_lt
            _ ≤ (1 / (8 * (L : ℝ))) * classifierDist D h c :=
                mul_le_mul_of_nonneg_left hB10_le_p hdiv_nn
            _ = classifierDist D h c / (8 * (L : ℝ)) := by ring
        have hB10_zero : (D.toOuterMeasure {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ h₂ x ≠ c x}).toReal ≤
            (0 : ℕ) * (classifierDist D h c / (8 * (L : ℝ))) := by
          have hempty : {x | h x ≠ c x ∧ h x ≠ h₂ x ∧ h₂ x ≠ c x} = ∅ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            cases h x <;> cases h₂ x <;> cases c x <;> simp
          rw [hempty]; simp
        have hB01_zero : (D.toOuterMeasure {x | h x = c x ∧ h₂ x ≠ c x}).toReal ≤
            (1 / 2 : ℝ) ^ (0 : ℕ) := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one D _)
        exact boostInnerLoop_failure_le hc hC hε hδ0 hδ1 hβ h h₂ S_A hSA_lbl hSA_net hB11_le
          cont hcont L 0 h₂ (zero_add L) (fun x hx => hx.symm) hB10_zero hB01_zero
      have hbindA := toOuterMeasure_bind_failure_toReal_le (pi fun _ : Fin M_A => ν_h)
        (fun S => runIdealEq D c
          (let hits := univ.filter fun i : Fin M_A => h (S i) ≠ h₂ (S i)
           if hm : m_A ≤ hits.card then
             let S_A : List (X × Bool) := List.ofFn fun j : Fin m_A =>
               (S (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩),
                c (S (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩)))
             boostInnerLoop C m_B M_B h h₂ S_A cont L h₂
           else
             (cont h).weaken (Nat.le_add_right n (L * M_B))))
        BadAᶜ BadOut (error := 2 * (L : ℝ) * δ₁ + β) (by positivity) hstepA
      rw [compl_compl] at hbindA
      linarith
    have hbind1 := toOuterMeasure_bind_failure_toReal_le (pi fun _ : Fin m₁ => ν_h)
      (fun S1 => runIdealEq D c
        (let h₂ := chooseConsistent C (List.ofFn fun i : Fin m₁ => (S1 i, c (S1 i)))
         queryBatch h M_A fun batchA =>
           let hits := univ.filter fun i : Fin M_A => h (batchA i).1 ≠ h₂ (batchA i).1
           if hm : m_A ≤ hits.card then
             let S_A : List (X × Bool) := List.ofFn fun j : Fin m_A =>
               batchA (hits.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩)
             boostInnerLoop C m_B M_B h h₂ S_A cont L h₂
           else
             (cont h).weaken (Nat.le_add_right n (L * M_B))))
      Bad1ᶜ BadOut (error := (2 * (L : ℝ) + 2) * δ₁ + β) (by positivity) hstep1
    rw [compl_compl] at hbind1
    linarith

private theorem boostOuterLoop_failure_le {D : PMF X} {C : ConceptClass X Bool} {c : X → Bool}
    {d : ℕ} (hc : c ∈ C) (hC : ∀ W : Finset X, SetShatters C ↑W → W.card ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ (rem k : ℕ) (h : X → Bool),
      k + rem = boostOuterRounds ε →
      classifierDist D h c ≤ (1 / 2 : ℝ) ^ k + ε / 2 →
      ((runIdealEq D c (boostOuterLoop C d ε δ rem h)).toOuterMeasure
        {out | ε < classifierDist D out c}).toReal ≤
        (rem : ℝ) * (δ / (boostOuterRounds ε : ℝ)) := by
  have hKpos : (0 : ℝ) < boostOuterRounds ε := Nat.cast_pos.mpr (boostOuterRounds_pos ε)
  have hLpos : (0 : ℝ) < boostInnerSteps ε := Nat.cast_pos.mpr (boostInnerSteps_pos ε)
  have hstep_eq : (2 * (boostInnerSteps ε : ℝ) + 3) * boostStepDelta ε δ =
      δ / (boostOuterRounds ε : ℝ) := by
    unfold boostStepDelta
    have hne : 2 * (boostInnerSteps ε : ℝ) + 3 ≠ 0 := by linarith
    field_simp [hne, hKpos.ne']
  intro rem
  induction rem with
  | zero =>
      intro k h hkK hdist
      have hkeq : k = boostOuterRounds ε := by omega
      subst hkeq
      rw [boostOuterLoop, runIdealEq_output, PMF.toOuterMeasure_pure_apply]
      have hle : classifierDist D h c ≤ ε := by
        linarith [two_pow_neg_boostOuterRounds_le hε]
      have hnot : h ∉ {out : X → Bool | ε < classifierDist D out c} := by simp [hle]
      simp [hnot]
  | succ rem ih =>
      intro k h hkK hdist
      rw [boostOuterLoop, runIdealEq_weaken]
      have hcont : ∀ h' : X → Bool, classifierDist D h' c ≤ classifierDist D h c / 2 + ε / 4 →
          ((runIdealEq D c (boostOuterLoop C d ε δ rem h')).toOuterMeasure
            {out | ε < classifierDist D out c}).toReal ≤
            (rem : ℝ) * (δ / (boostOuterRounds ε : ℝ)) := by
        intro h' hh'
        have hdist' : classifierDist D h' c ≤ (1 / 2 : ℝ) ^ (k + 1) + ε / 2 := by
          rw [pow_succ']
          linarith
        exact ih (k + 1) h' (by omega) hdist'
      have hround := halveErrorTree_failure_le hc hC hε hδ0 hδ1 (by positivity) h
        (fun h' => boostOuterLoop C d ε δ rem h') hcont
      rw [hstep_eq] at hround
      push_cast
      linarith

/-- **Unconditional Ideal Equivalence-Query PAC Guarantee (`BoostEQ`)**: for any concept class `C`
on a finite domain `X` with every shattered set of size `≤ d`, any `c ∈ C`, any `D : PMF X`, and
`0 < ε, δ ≤ 1`, `boostEqTree C d ε δ` outputs an `ε`-approximately correct hypothesis with
probability at least `1 - δ`. -/
theorem boostEqTree_pac_guarantee {D : PMF X} {C : ConceptClass X Bool} {c : X → Bool}
    {d : ℕ} (hc : c ∈ C) (hC : ∀ W : Finset X, SetShatters C ↑W → W.card ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ ((runIdealEq D c (boostEqTree C d ε δ)).toOuterMeasure
      {h | classifierDist D h c ≤ ε}).toReal := by
  have hKpos : (0 : ℝ) < boostOuterRounds ε := Nat.cast_pos.mpr (boostOuterRounds_pos ε)
  have hinit : classifierDist D (fun _ => false) c ≤ (1 / 2 : ℝ) ^ (0 : ℕ) + ε / 2 := by
    have hle1 := classifierDist_le_one D (fun _ => false) c
    rw [pow_zero]
    linarith
  have hfail := boostOuterLoop_failure_le hc hC hε hδ0 hδ1 (boostOuterRounds ε) 0
    (fun _ => false) (zero_add _) hinit
  rw [mul_div_cancel₀ _ hKpos.ne'] at hfail
  have hcomp := toOuterMeasure_toReal_add_compl (runIdealEq D c (boostEqTree C d ε δ))
    {h | classifierDist D h c ≤ ε}
  have hcompl_eq : {h : X → Bool | classifierDist D h c ≤ ε}ᶜ =
      {h | ε < classifierDist D h c} := by
    ext h; simp
  rw [hcompl_eq] at hcomp
  change ((runIdealEq D c (boostEqTree C d ε δ)).toOuterMeasure
    {h | ε < classifierDist D h c}).toReal ≤ δ at hfail
  linarith

/-! ### Explicit polylogarithmic query-complexity upper bounds -/

private theorem log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- Explicit `O((d + log (1 / δ)) log³ (1 / ε))` upper bound on `boostEqQueryCount d ε δ` for
`0 < ε, δ ≤ 1/2`. -/
theorem boostEqQueryCount_le_log_cube :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
        (boostEqQueryCount d ε δ : ℝ) ≤
          C * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 3 := by
  refine ⟨1100000, by norm_num, fun d ε δ hε0 hε1 hδ0 hδ1 => ?_⟩
  set logE : ℝ := Real.log (1 / ε)
  set logD : ℝ := Real.log (1 / δ)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlogE_ge : (1 / 2 : ℝ) < logE := by
    have h2le : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    exact hlog2.trans_le (Real.log_le_log two_pos h2le)
  have hlogD_ge : (1 / 2 : ℝ) < logD := by
    have h2le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    exact hlog2.trans_le (Real.log_le_log two_pos h2le)
  have h1_le_2logE : (1 : ℝ) ≤ 2 * logE := by linarith
  have h1_le_2logD : (1 : ℝ) ≤ 2 * logD := by linarith
  have hS_ge : (1 / 2 : ℝ) ≤ (d : ℝ) + logD := by linarith [Nat.cast_nonneg (α := ℝ) d]
  -- Bound `K = boostOuterRounds ε ≤ 6 * logE`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_le : (boostOuterRounds ε : ℝ) ≤ 6 * logE := by
    unfold boostOuterRounds
    have hlogb : Real.logb 2 (2 / ε) ≤ 4 * logE := by
      rw [Real.logb, show 2 / ε = 2 * (1 / ε) by ring, Real.log_mul two_ne_zero (by positivity)]
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hceil : (⌈Real.logb 2 (2 / ε)⌉₊ : ℝ) ≤ 4 * logE + 1 :=
      (Nat.ceil_lt_add_one (by
        rw [Real.logb_nonneg_iff one_lt_two (by positivity)]
        rw [le_div_iff₀ hε0]; linarith)).le.trans (by linarith)
    have hmax : ((max 1 ⌈Real.logb 2 (2 / ε)⌉₊ : ℕ) : ℝ) =
        max 1 (⌈Real.logb 2 (2 / ε)⌉₊ : ℝ) := by push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  -- Bound `L = boostInnerSteps ε ≤ 10 * logE`.
  have hL_le : (boostInnerSteps ε : ℝ) ≤ 10 * logE := by
    unfold boostInnerSteps
    have hlogb : Real.logb 2 (4 / ε) ≤ 6 * logE := by
      rw [Real.logb, show 4 / ε = 2 * (2 * (1 / ε)) by ring,
        Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero (by positivity)]
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hceil : (⌈Real.logb 2 (4 / ε)⌉₊ : ℝ) ≤ 6 * logE + 1 :=
      (Nat.ceil_lt_add_one (by
        rw [Real.logb_nonneg_iff one_lt_two (by positivity)]
        rw [le_div_iff₀ hε0]; linarith)).le.trans (by linarith)
    have hmax : ((max 1 (⌈Real.logb 2 (4 / ε)⌉₊ + 1) : ℕ) : ℝ) =
        max 1 ((⌈Real.logb 2 (4 / ε)⌉₊ : ℝ) + 1) := by push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  -- Bound `log (1 / δ₁) ≤ logD + 14 * logE`.
  set δ₁ := boostStepDelta ε δ
  have hδ1_pos : 0 < δ₁ := boostStepDelta_pos hδ0
  have hδ1_le : δ₁ ≤ 1 := boostStepDelta_le_one (by linarith)
  have hKpos : (0 : ℝ) < boostOuterRounds ε := Nat.cast_pos.mpr (boostOuterRounds_pos ε)
  have hLpos : (0 : ℝ) < boostInnerSteps ε := Nat.cast_pos.mpr (boostInnerSteps_pos ε)
  have hlogD1_le : Real.log (1 / δ₁) ≤ logD + 14 * logE := by
    have hinv : 1 / δ₁ =
        (1 / δ) * ((boostOuterRounds ε : ℝ) * (2 * (boostInnerSteps ε : ℝ) + 3)) := by
      unfold δ₁ boostStepDelta
      field_simp [hδ0.ne', hKpos.ne']
    rw [hinv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hKpos.ne' (by positivity)]
    have h1' : Real.log (boostOuterRounds ε : ℝ) ≤ 5 * logE := by
      calc Real.log (boostOuterRounds ε : ℝ)
          ≤ Real.log (6 * logE) := Real.log_le_log hKpos hK_le
        _ = Real.log 6 + Real.log logE := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 + logE := by
            have h6 : Real.log 6 ≤ 2 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have he2 : (2.7 : ℝ) ^ 2 ≤ Real.exp 2 := by
                have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he 2
                rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
              nlinarith
            linarith [log_le_self_of_pos (by linarith : 0 < logE)]
        _ ≤ 5 * logE := by linarith
    have h2' : Real.log (2 * (boostInnerSteps ε : ℝ) + 3) ≤ 9 * logE := by
      have hpos : 0 < 2 * (boostInnerSteps ε : ℝ) + 3 := by positivity
      have hsq : 2 * (boostInnerSteps ε : ℝ) + 3 ≤ 26 * logE := by linarith
      calc Real.log (2 * (boostInnerSteps ε : ℝ) + 3)
          ≤ Real.log (26 * logE) := Real.log_le_log hpos hsq
        _ = Real.log 26 + Real.log logE := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 4 + logE := by
            have h26 : Real.log 26 ≤ 4 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
                have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he 4
                rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
              norm_num at he4; linarith
            linarith [log_le_self_of_pos (by linarith : 0 < logE)]
        _ ≤ 9 * logE := by linarith
    linarith
  have hlog4D1 : Real.log (4 / δ₁) ≤ logD + 18 * logE := by
    rw [show 4 / δ₁ = 4 * (1 / δ₁) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    linarith
  have hlogD1_nn : 0 ≤ Real.log (1 / δ₁) :=
    Real.log_nonneg (by rw [one_le_div hδ1_pos]; exact hδ1_le)
  have hlog4D1_nn : 0 ≤ Real.log (4 / δ₁) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ1_pos]; linarith)
  -- Bound `log(48 * 8 * L) ≤ 20 * logE`.
  have hlog48L : Real.log (48 / (1 / (8 * (boostInnerSteps ε : ℝ)))) ≤ 20 * logE := by
    rw [div_div_eq_mul_div, div_one]
    have hle : 48 * (8 * (boostInnerSteps ε : ℝ)) ≤ 3840 * logE := by linarith
    calc Real.log (48 * (8 * (boostInnerSteps ε : ℝ)))
        ≤ Real.log (3840 * logE) := Real.log_le_log (by positivity) hle
      _ = Real.log 3840 + Real.log logE := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 9 + logE := by
          have h3840 : Real.log 3840 ≤ 9 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have he9 : (2.7 : ℝ) ^ 9 ≤ Real.exp 9 := by
              have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he 9
              rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
            norm_num at he9
            linarith
          linarith [log_le_self_of_pos (by linarith : 0 < logE)]
      _ ≤ 20 * logE := by linarith
  -- Bound `m₁`, `m_A`, `M_A`, `m_B`, `M_B`.
  have hlog384 : Real.log (48 / (1 / 8 : ℝ)) ≤ 7 := by
    rw [show (48 : ℝ) / (1 / 8) = 384 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he7 : (2.7 : ℝ) ^ 7 ≤ Real.exp 7 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he 7
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
    norm_num at he7; linarith
  have hlog96 : Real.log (48 / (1 / 2 : ℝ)) ≤ 5 := by
    rw [show (48 : ℝ) / (1 / 2) = 96 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) he 5
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
    norm_num at he5; linarith
  have hS_prod1 : (1 / 4 : ℝ) ≤ ((d : ℝ) + logD) * logE := by nlinarith only [hS_ge, hlogE_ge]
  have hS_prod2 : (1 / 8 : ℝ) ≤ ((d : ℝ) + logD) * logE ^ 2 := by
    nlinarith only [hS_prod1, hlogE_ge]
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlogD_le_prod1 : logD ≤ 2 * ((d : ℝ) + logD) * logE := by
    nlinarith only [hd_nn, hlogE_ge, hlogD_ge]
  have hlogE_le_prod1 : logE ≤ 2 * ((d : ℝ) + logD) * logE := by
    nlinarith only [hS_ge, hlogE_ge]
  have hd_le_prod1 : (d : ℝ) ≤ 2 * ((d : ℝ) + logD) * logE := by
    nlinarith only [hd_nn, hlogD_ge, hlogE_ge]
  have hm1_le : (boostM1 d ε δ : ℝ) ≤ 4000 * ((d : ℝ) + logD) * logE := by
    unfold boostM1
    have hvc : vcSampleSize d (1 / 8) δ₁ ≤ 64 * (7 * (d : ℝ) + (logD + 18 * logE)) := by
      rw [vcSampleSize]
      have h1 : (d : ℝ) * Real.log (48 / (1 / 8 : ℝ)) ≤ 7 * (d : ℝ) := by
        nlinarith only [hd_nn, hlog384]
      have hdiv : (8 : ℝ) / (1 / 8) = 64 := by norm_num
      rw [hdiv]
      linarith only [h1, hlog4D1]
    have hvc_nn : 0 ≤ vcSampleSize d (1 / 8) δ₁ := by
      rw [vcSampleSize]
      have h1 : 0 ≤ Real.log (48 / (1 / 8 : ℝ)) := Real.log_nonneg (by norm_num)
      positivity
    have hceil : (⌈vcSampleSize d (1 / 8) δ₁⌉₊ : ℝ) ≤ vcSampleSize d (1 / 8) δ₁ + 1 :=
      (Nat.ceil_lt_add_one hvc_nn).le
    have hmax : ((max 1 ⌈vcSampleSize d (1 / 8) δ₁⌉₊ : ℕ) : ℝ) =
        max 1 (⌈vcSampleSize d (1 / 8) δ₁⌉₊ : ℝ) := by push_cast; rfl
    rw [hmax]
    exact max_le (by linarith only [hS_prod1])
      (by linarith only [hceil, hvc, hd_le_prod1, hlogD_le_prod1, hlogE_le_prod1, hS_prod1])
  have hmA_le : (boostMA d ε δ : ℝ) ≤ 25000 * ((d : ℝ) + logD) * logE ^ 2 := by
    unfold boostMA
    have hlog_nn : 0 ≤ Real.log (48 / (1 / (8 * (boostInnerSteps ε : ℝ)))) := by
      apply Real.log_nonneg; rw [div_div_eq_mul_div, div_one]
      have : (1 : ℝ) ≤ boostInnerSteps ε := by exact_mod_cast boostInnerSteps_pos ε
      linarith
    have hinner : (d : ℝ) * Real.log (48 / (1 / (8 * (boostInnerSteps ε : ℝ)))) +
        Real.log (4 / δ₁) ≤ 38 * ((d : ℝ) + logD) * logE := by
      have h1 : (d : ℝ) * Real.log (48 / (1 / (8 * (boostInnerSteps ε : ℝ)))) ≤
          (d : ℝ) * (20 * logE) := mul_le_mul_of_nonneg_left hlog48L hd_nn
      nlinarith only [h1, hlog4D1, hlogD_ge, hlogE_ge, hd_nn]
    have hvc : vcSampleSize d (1 / (8 * (boostInnerSteps ε : ℝ))) δ₁ ≤
        24320 * ((d : ℝ) + logD) * logE ^ 2 := by
      rw [vcSampleSize]
      have hdiv : 8 / (1 / (8 * (boostInnerSteps ε : ℝ))) = 64 * (boostInnerSteps ε : ℝ) := by
        field_simp; ring
      rw [hdiv]
      have hcoeff : 64 * (boostInnerSteps ε : ℝ) ≤ 640 * logE := by linarith only [hL_le]
      have hinner_nn : 0 ≤ (d : ℝ) * Real.log (48 / (1 / (8 * (boostInnerSteps ε : ℝ)))) +
          Real.log (4 / δ₁) := by positivity
      calc 64 * (boostInnerSteps ε : ℝ) *
            ((d : ℝ) * Real.log (48 / (1 / (8 * (boostInnerSteps ε : ℝ)))) + Real.log (4 / δ₁))
          ≤ (640 * logE) * (38 * ((d : ℝ) + logD) * logE) :=
            mul_le_mul hcoeff hinner hinner_nn (by positivity)
        _ = 24320 * ((d : ℝ) + logD) * logE ^ 2 := by ring
    have hvc_nn : 0 ≤ vcSampleSize d (1 / (8 * (boostInnerSteps ε : ℝ))) δ₁ := by
      rw [vcSampleSize]; positivity
    have hceil : (⌈vcSampleSize d (1 / (8 * (boostInnerSteps ε : ℝ))) δ₁⌉₊ : ℝ) ≤
        vcSampleSize d (1 / (8 * (boostInnerSteps ε : ℝ))) δ₁ + 1 :=
      (Nat.ceil_lt_add_one hvc_nn).le
    have hmax : ((max 1 ⌈vcSampleSize d (1 / (8 * (boostInnerSteps ε : ℝ))) δ₁⌉₊ : ℕ) : ℝ) =
        max 1 (⌈vcSampleSize d (1 / (8 * (boostInnerSteps ε : ℝ))) δ₁⌉₊ : ℝ) := by
      push_cast; rfl
    rw [hmax]
    exact max_le (by linarith only [hS_prod2]) (by linarith only [hceil, hvc, hS_prod2])
  have hlogD1_prod1 : Real.log (1 / δ₁) ≤ 30 * ((d : ℝ) + logD) * logE := by
    linarith only [hlogD1_le, hlogD_le_prod1, hlogE_le_prod1]
  have hlogD1_prod2 : Real.log (1 / δ₁) ≤ 60 * ((d : ℝ) + logD) * logE ^ 2 := by
    nlinarith only [hlogD1_prod1, hlogE_ge, hS_prod1]
  have hMA_le : (boostBatchA d ε δ : ℝ) ≤ 105000 * ((d : ℝ) + logD) * logE ^ 2 := by
    unfold boostBatchA
    have hceil : (⌈8 * Real.log (1 / δ₁)⌉₊ : ℝ) ≤ 8 * Real.log (1 / δ₁) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : ((max 1 (4 * boostMA d ε δ + ⌈8 * Real.log (1 / δ₁)⌉₊) : ℕ) : ℝ) =
        max 1 (4 * (boostMA d ε δ : ℝ) + (⌈8 * Real.log (1 / δ₁)⌉₊ : ℝ)) := by
      push_cast; rfl
    rw [hmax]
    exact max_le (by linarith only [hS_prod2])
      (by linarith only [hmA_le, hceil, hlogD1_prod2, hS_prod2])
  have hmB_le : (boostMB d ε δ : ℝ) ≤ 1000 * ((d : ℝ) + logD) * logE := by
    unfold boostMB
    have hvc : vcSampleSize d (1 / 2) δ₁ ≤ 16 * (5 * (d : ℝ) + (logD + 18 * logE)) := by
      rw [vcSampleSize]
      have h1 : (d : ℝ) * Real.log (48 / (1 / 2 : ℝ)) ≤ 5 * (d : ℝ) := by
        nlinarith only [hd_nn, hlog96]
      have hdiv : (8 : ℝ) / (1 / 2) = 16 := by norm_num
      rw [hdiv]
      linarith only [h1, hlog4D1]
    have hvc_nn : 0 ≤ vcSampleSize d (1 / 2) δ₁ := by
      rw [vcSampleSize]
      have h1 : 0 ≤ Real.log (48 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
      positivity
    have hceil : (⌈vcSampleSize d (1 / 2) δ₁⌉₊ : ℝ) ≤ vcSampleSize d (1 / 2) δ₁ + 1 :=
      (Nat.ceil_lt_add_one hvc_nn).le
    have hmax : ((max 1 ⌈vcSampleSize d (1 / 2) δ₁⌉₊ : ℕ) : ℝ) =
        max 1 (⌈vcSampleSize d (1 / 2) δ₁⌉₊ : ℝ) := by push_cast; rfl
    rw [hmax]
    exact max_le (by linarith only [hS_prod1])
      (by linarith only [hceil, hvc, hd_le_prod1, hlogD_le_prod1, hlogE_le_prod1, hS_prod1])
  have hMB_le : (boostBatchB d ε δ : ℝ) ≤ 5000 * ((d : ℝ) + logD) * logE := by
    unfold boostBatchB
    have hceil : (⌈8 * Real.log (1 / δ₁)⌉₊ : ℝ) ≤ 8 * Real.log (1 / δ₁) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : ((max 1 (4 * boostMB d ε δ + ⌈8 * Real.log (1 / δ₁)⌉₊) : ℕ) : ℝ) =
        max 1 (4 * (boostMB d ε δ : ℝ) + (⌈8 * Real.log (1 / δ₁)⌉₊ : ℝ)) := by
      push_cast; rfl
    rw [hmax]
    exact max_le (by linarith only [hS_prod1])
      (by linarith only [hmB_le, hceil, hlogD1_prod1, hS_prod1])
  -- Combine `K * (L * M_B + M_A + m₁)`.
  have hround : (boostRoundQueries d ε δ : ℝ) ≤ 170000 * ((d : ℝ) + logD) * logE ^ 2 := by
    unfold boostRoundQueries
    push_cast
    have hLM : (boostInnerSteps ε : ℝ) * (boostBatchB d ε δ : ℝ) ≤
        50000 * ((d : ℝ) + logD) * logE ^ 2 := by
      have hnn : 0 ≤ (boostBatchB d ε δ : ℝ) := Nat.cast_nonneg _
      calc (boostInnerSteps ε : ℝ) * (boostBatchB d ε δ : ℝ)
          ≤ (10 * logE) * (5000 * ((d : ℝ) + logD) * logE) :=
            mul_le_mul hL_le hMB_le hnn (by positivity)
        _ = 50000 * ((d : ℝ) + logD) * logE ^ 2 := by ring
    have hm1_sq : (boostM1 d ε δ : ℝ) ≤ 8000 * ((d : ℝ) + logD) * logE ^ 2 := by
      nlinarith only [hm1_le, hlogE_ge, hS_prod1]
    linarith only [hLM, hMA_le, hm1_sq]
  unfold boostEqQueryCount
  push_cast
  have hnn : 0 ≤ (boostRoundQueries d ε δ : ℝ) := Nat.cast_nonneg _
  have hprod3_nn : 0 ≤ ((d : ℝ) + logD) * logE ^ 3 := by nlinarith only [hS_prod2, hlogE_ge]
  calc (boostOuterRounds ε : ℝ) * (boostRoundQueries d ε δ : ℝ)
      ≤ (6 * logE) * (170000 * ((d : ℝ) + logD) * logE ^ 2) :=
        mul_le_mul hK_le hround hnn (by positivity)
    _ = 1020000 * ((d : ℝ) + logD) * logE ^ 3 := by ring
    _ ≤ 1100000 * ((d : ℝ) + logD) * logE ^ 3 := by linarith only [hprod3_nn]

/-- Paper-exponent (`log⁹ (1 / ε)`) form matching `[Gluch2021]` as cited in `arXiv:2309.10887`. -/
theorem boostEqQueryCount_le_log_nine :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
        (boostEqQueryCount d ε δ : ℝ) ≤
          C * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 9 := by
  obtain ⟨C, hCpos, hbound⟩ := boostEqQueryCount_le_log_cube
  refine ⟨64 * C, by positivity, fun d ε δ hε0 hε1 hδ0 hδ1 => ?_⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogE : (1 / 2 : ℝ) < Real.log (1 / ε) := by
    have h2le : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    exact hlog2.trans_le (Real.log_le_log two_pos h2le)
  have hpow6 : (1 : ℝ) ≤ 64 * (Real.log (1 / ε)) ^ 6 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log (1 / ε) := by linarith
    have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 6
    linarith [show (2 * Real.log (1 / ε)) ^ 6 = 64 * (Real.log (1 / ε)) ^ 6 by ring]
  have hlogD_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hfac_nn : 0 ≤ C * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 3 := by positivity
  calc (boostEqQueryCount d ε δ : ℝ)
      ≤ C * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 3 :=
        hbound d hε0 hε1 hδ0 hδ1
    _ = C * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 3 * 1 := (mul_one _).symm
    _ ≤ C * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 3 *
          (64 * (Real.log (1 / ε)) ^ 6) := mul_le_mul_of_nonneg_left hpow6 hfac_nn
    _ = (64 * C) * ((d : ℝ) + Real.log (1 / δ)) * (Real.log (1 / ε)) ^ 9 := by ring

end BoostEQ

end Papers.arxiv_2309_10887
