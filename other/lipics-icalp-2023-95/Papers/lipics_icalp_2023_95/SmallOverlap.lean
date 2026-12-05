module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Oshman and Tal Roth, "The Communication
   Complexity of Set Intersection Under Product Distributions", lipics-icalp-2023-95, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_95.LargeKProtocol
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5 (Part 1): Unknown Distributions (Observation 17) and Small Overlap (Proposition 18)

Formalizes Observation 17 and Proposition 18 of Oshman and Roth (ICALP 2023,
DOI `10.4230/LIPIcs.ICALP.2023.95`):

* **Observation 17** (`observation17_unknown_product_eq_worstCase`): solving set intersection under
  an unknown product distribution (without samples) is equivalent to worst-case randomized
  communication complexity, via point-mass product distributions `pointProductDist`.
* **Proposition 18 (Case-1 discrepancy & repair)**:
  - `proposition18_literal_counterexample`: refutes the literal statement (`paper.md:481`) that
    omits the `+ k` term for large `k`, proving an `Ω(k)` lower bound for fixed `n = 10001`,
    `α = 1/2`, `ε = 1/10`, `s ≤ 1 ≤ n^(1 - α)` as `k → ∞`.
  - `proposition18_repaired`: proves the sharp repaired upper bound (matching the proof at
    `paper.md:485`), achieving per-coordinate error `≤ ε` and expected communication cost
    `O(n^((1 - α/2)(1 - 1/k)) (s + 1)^(1/k) (log₂ n)^2 + k)` for all `k ≥ 2` (and without `+ k`
    when `k ≤ log₂ n`).
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability.PMF

/-! ### Observation 17: Unknown product distributions equal worst-case complexity -/

/-- Point-mass product distribution concentrating probability `1` on a single input `X`. -/
noncomputable def pointProductDist {n k : ℕ} (X : Input n k) : ProductDist n k :=
  fun ℓ ↦ PMF.pure (X ℓ)

theorem pointProductDist_toPMF {n k : ℕ} (X : Input n k) :
    (pointProductDist X).toPMF = PMF.pure X := by
  ext Y
  by_cases h : Y = X
  · subst h
    simp [ProductDist.toPMF_eq_pi, pi_apply, pointProductDist]
  · rw [ProductDist.toPMF_eq_pi, pi_apply, PMF.pure_apply, ite_eq_right h]
    obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [pointProductDist, hℓ])

/-- **Observation 17** (`paper.md:474`): A randomized shared-blackboard protocol achieves error at
most `ε` and expected communication cost at most `C` on *every* product distribution `μ` if and
only if it computes `f` with worst-case error at most `ε` and worst-case expected communication
cost at most `C`. -/
theorem observation17_unknown_product_eq_worstCase {n k : ℕ} {Z : Type*}
    (P : RandomizedBlackboardProtocol n k Z) (f : Input n k → Z) (ε C : ℝ) :
    (∀ μ : ProductDist n k,
        1 - ε ≤ P.successProb f μ.toPMF ∧ P.expectedCost μ.toPMF ≤ C) ↔
      (P.ComputesWithWorstCaseError f ε ∧ P.worstCaseExpectedCost ≤ C) := by
  constructor
  · intro hall
    have hpt : ∀ X : Input n k, 1 - ε ≤ P.successProbOn f X ∧ P.expectedCostOn X ≤ C := by
      intro X
      have hX := hall (pointProductDist X)
      rw [pointProductDist_toPMF, RandomizedBlackboardProtocol.successProb_eq,
        RandomizedBlackboardProtocol.expectedCost_eq] at hX
      have hS : ∑ Y : Input n k, (PMF.pure X Y).toReal * P.successProbOn f Y =
          P.successProbOn f X := by
        rw [Finset.sum_eq_single X]
        · simp
        · intro Y _ hYX; simp [PMF.pure_apply, hYX]
        · intro h; exact absurd (Finset.mem_univ X) h
      have hC : ∑ Y : Input n k, (PMF.pure X Y).toReal * P.expectedCostOn Y =
          P.expectedCostOn X := by
        rw [Finset.sum_eq_single X]
        · simp
        · intro Y _ hYX; simp [PMF.pure_apply, hYX]
        · intro h; exact absurd (Finset.mem_univ X) h
      rwa [hS, hC] at hX
    refine ⟨fun X ↦ (hpt X).1, ?_⟩
    rw [RandomizedBlackboardProtocol.worstCaseExpectedCost_eq]
    exact ciSup_le fun X ↦ (hpt X).2
  · rintro ⟨herr, hcost⟩ μ
    rw [RandomizedBlackboardProtocol.successProb_eq, RandomizedBlackboardProtocol.expectedCost_eq]
    rw [RandomizedBlackboardProtocol.worstCaseExpectedCost_eq] at hcost
    have hbdd : BddAbove (Set.range P.expectedCostOn) := (Set.finite_range _).bddAbove
    constructor
    · calc
        1 - ε = ∑ X : Input n k, (μ.toPMF X).toReal * (1 - ε) := by
              rw [← Finset.sum_mul, sum_toReal, one_mul]
        _ ≤ ∑ X : Input n k, (μ.toPMF X).toReal * P.successProbOn f X :=
              Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (herr X) ENNReal.toReal_nonneg
    · calc
        ∑ X : Input n k, (μ.toPMF X).toReal * P.expectedCostOn X
            ≤ ∑ X : Input n k, (μ.toPMF X).toReal * C :=
              Finset.sum_le_sum fun X _ ↦
                mul_le_mul_of_nonneg_left ((le_ciSup hbdd X).trans hcost) ENNReal.toReal_nonneg
        _ = C := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-! ### Proposition 18 (Case-1 counterexample to the literal statement omitting `+ k`) -/

/-- Set of players who speak along the execution path of a blackboard protocol `P` on input `x`. -/
@[expose] def BlackboardProtocol.spokenPlayers {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    BlackboardProtocol X Z → (∀ ℓ, X ℓ) → Finset (Fin k)
  | .output _, _ => ∅
  | .speak p send l r, x =>
      insert p (if send (x p) then r.spokenPlayers x else l.spokenPlayers x)

theorem BlackboardProtocol.card_spokenPlayers_le_commCost {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : BlackboardProtocol X Z) (x : ∀ ℓ, X ℓ) :
    (P.spokenPlayers x).card ≤ P.commCost x := by
  induction P with
  | output _ => simp [BlackboardProtocol.spokenPlayers, BlackboardProtocol.commCost_output]
  | speak p send l r ihl ihr =>
    simp only [BlackboardProtocol.spokenPlayers, BlackboardProtocol.commCost_speak]
    cases send (x p) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Bool.cond_true]
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · exact (Finset.card_insert_le _ _).trans (by omega)

theorem BlackboardProtocol.run_eq_of_agree_spokenPlayers {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : BlackboardProtocol X Z) {x y : ∀ ℓ, X ℓ}
    (h : ∀ ℓ ∈ P.spokenPlayers x, y ℓ = x ℓ) :
    P.run y = P.run x := by
  induction P with
  | output _ => rfl
  | speak p send l r ihl ihr =>
    simp only [BlackboardProtocol.spokenPlayers] at h
    have hp : y p = x p := h p (Finset.mem_insert_self p _)
    simp only [BlackboardProtocol.run_speak, hp]
    cases hb : send (x p) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact ihl fun ℓ hℓ ↦ h ℓ (Finset.mem_insert_of_mem hℓ)
    · exact ihr fun ℓ hℓ ↦ h ℓ (Finset.mem_insert_of_mem hℓ)

/-- Single-active-coordinate product distribution: coordinate `0` is i.i.d. `Bern(1 - 1 / k)` across
the `k` players, and every coordinate `i ≠ 0` is deterministically `false`. -/
noncomputable def singleCoordDist {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) : ProductDist n k :=
  let p : unitInterval := ⟨1 - 1 / (k : ℝ),
    by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hdiv : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk1
      linarith,
    by
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith⟩
  fun _ ↦ (coin p).map fun b (i : Fin n) ↦ if i = ⟨0, hn⟩ then b else false

/-- **Proposition 18 (Case-1 counterexample to literal statement omitting `+ k`, `paper.md:481`)**:
Fix `α = 1 / 2`, `ε = 1 / 10`, and `n = 10001 > (1 / ε) ^ (2 / α) = 10000`. For every `k ≥ 10`, the
product distribution `μ = singleCoordDist` has `s = E_μ[|S|] = (1 - 1/k)^k ≤ 1 ≤ n^(1 - α)`, yet
every deterministic blackboard protocol `P` with per-coordinate error `≤ ε` has expected
communication cost at least `k / 16`. In particular, no `k`-independent bound
`C * n^((1 - α/2)(1 - 1/k)) * (s + 1)^(1/k) * (log₂ n)^2` can hold for all `k ≥ 2`. -/
theorem proposition18_literal_counterexample :
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 10
    let n : ℕ := 10001
    (1 / ε) ^ (2 / α) < (n : ℝ) ∧
    (∀ (k : ℕ) (hk : 10 ≤ k),
      let μ := singleCoordDist (n := n) (k := k) (by omega) (by omega)
      expectedIntersectionSize μ.toPMF ≤ (n : ℝ) ^ (1 - α) ∧
      ∀ P : BlackboardProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool),
        (∀ i : Fin n,
          (μ.toPMF.toOuterMeasure {X | P.run X i ≠ intersection X i}).toReal ≤ ε) →
        (k : ℝ) / 16 ≤ P.expectedCost μ.toPMF) ∧
    (∀ C : ℝ, ∃ (k : ℕ) (_ : 2 ≤ k) (μ : ProductDist n k),
      expectedIntersectionSize μ.toPMF ≤ (n : ℝ) ^ (1 - α) ∧
      ∀ P : BlackboardProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool),
        (∀ i : Fin n,
          (μ.toPMF.toOuterMeasure {X | P.run X i ≠ intersection X i}).toReal ≤ ε) →
        C * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
            (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2 <
          P.expectedCost μ.toPMF) := by
  intro α ε n
  have hn_cond : (1 / ε) ^ (2 / α) < (n : ℝ) := by
    have h4 : (2 : ℝ) / α = (4 : ℕ) := by norm_num [α]
    rw [h4, Real.rpow_natCast]
    norm_num [ε, n]
  have hmain :
      ∀ (k : ℕ) (hk : 10 ≤ k),
        let μ := singleCoordDist (n := n) (k := k) (by omega) (by omega)
        expectedIntersectionSize μ.toPMF ≤ (n : ℝ) ^ (1 - α) ∧
        ∀ P : BlackboardProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool),
          (∀ i : Fin n,
            (μ.toPMF.toOuterMeasure {X | P.run X i ≠ intersection X i}).toReal ≤ ε) →
          (k : ℝ) / 16 ≤ P.expectedCost μ.toPMF := by
    intro k hk μ
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
    set i0 : Fin n := ⟨0, by omega⟩
    let p_val : ℝ := 1 - 1 / (k : ℝ)
    have hp0 : 0 ≤ p_val := by
      simp only [p_val]
      have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; linarith
      linarith
    have hp1 : p_val ≤ 1 := by simp only [p_val]; linarith [show (0 : ℝ) < 1 / k by positivity]
    -- Compute marginals of `μ`.
    have hmarg : ∀ (ℓ : Fin k) (i : Fin n),
        marginal μ ℓ i = if i = i0 then p_val else 0 := by
      intro ℓ i
      rw [marginal_eq]
      simp only [μ, singleCoordDist, PMF.map_comp, Function.comp_def]
      by_cases hi : i = i0
      · subst hi
        simp only [i0, ↓reduceIte, p_val]
        have hid : (fun b : Bool ↦ b) = id := rfl
        rw [hid, PMF.map_id, coin_apply, ite_eq_left rfl, ENNReal.toReal_ofReal hp0]
      · simp only [i0, hi, ↓reduceIte]
        have hconst : ∀ q : unitInterval, (PMF.map (fun _ : Bool ↦ false) (coin q)) true = 0 := by
          intro q
          rw [PMF.map_apply]
          simp
        rw [hconst, ENNReal.toReal_zero]
    have hS_size : expectedIntersectionSize μ.toPMF = p_val ^ k := by
      rw [expectedIntersectionSize_eq_sum]
      rw [Finset.sum_eq_single i0]
      · rw [expectedIntersectionBit_product]
        simp [hmarg]
      · intro i _ hi
        rw [expectedIntersectionBit_product]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) (by simp [hmarg, hi])
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hS_le_one : expectedIntersectionSize μ.toPMF ≤ 1 := by
      rw [hS_size]
      exact pow_le_one₀ hp0 hp1
    have hS_le_n : expectedIntersectionSize μ.toPMF ≤ (n : ℝ) ^ (1 - α) :=
      hS_le_one.trans (Real.one_le_rpow (by norm_num [n]) (by norm_num [α]))
    -- Key exponential bounds for `p_val ^ k = (1 - 1/k)^k` when `k ≥ 10`: `3/10 < p_val^k <
    -- 37/100`.
    have hp_pow_lt : p_val ^ k < 37 / 100 := by
      have h1 : p_val ≤ Real.exp (-(1 / (k : ℝ))) := by
        simpa [p_val, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (k : ℝ)))
      have h2 : p_val ^ k ≤ Real.exp (-1) := by
        calc
          p_val ^ k ≤ (Real.exp (-(1 / (k : ℝ)))) ^ k := pow_le_pow_left₀ hp0 h1 k
          _ = Real.exp ((k : ℝ) * -(1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
          _ = Real.exp (-1) := by congr 1; field_simp [hk_pos.ne']
      have hexp1 : (100 / 37 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hinv : Real.exp (-1) < 37 / 100 := by
        rw [Real.exp_neg]
        have hpos : (0 : ℝ) < 100 / 37 := by norm_num
        calc
          (Real.exp 1)⁻¹ < (100 / 37 : ℝ)⁻¹ := inv_strictAnti₀ hpos hexp1
          _ = 37 / 100 := by norm_num
      exact lt_of_le_of_lt h2 hinv
    have hp_pow_gt : (3 / 10 : ℝ) < p_val ^ k := by
      have hp_pos : 0 < p_val := by
        simp only [p_val]
        have : 1 / (k : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hk10
        linarith
      set y : ℝ := (1 / (k : ℝ)) / p_val
      have h1y : 1 + y = p_val⁻¹ := by
        have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
        have hp_eq : p_val = ((k : ℝ) - 1) / (k : ℝ) := by
          simp only [p_val]
          field_simp [hk_pos.ne']
        rw [show y = (1 / (k : ℝ)) / p_val from rfl, hp_eq]
        field_simp [hk_pos.ne', hk1]
        ring
      have hlow_step : Real.exp (-y) ≤ p_val := by
        have h := Real.add_one_le_exp y
        rw [add_comm, h1y] at h
        have hinv := inv_anti₀ (inv_pos.mpr hp_pos) h
        simpa [Real.exp_neg] using hinv
      have hky : (k : ℝ) * y ≤ 10 / 9 := by
        have hp_ge : (9 / 10 : ℝ) ≤ p_val := by
          simp only [p_val]
          have : 1 / (k : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hk10
          linarith
        have hEq : (k : ℝ) * y = 1 / p_val := by
          simp only [y]
          field_simp [hk_pos.ne', hp_pos.ne']
        rw [hEq]
        calc
          1 / p_val ≤ 1 / (9 / 10 : ℝ) := one_div_le_one_div_of_le (by norm_num) hp_ge
          _ = 10 / 9 := by norm_num
      have hexp_ge : Real.exp (-(10 / 9 : ℝ)) ≤ p_val ^ k := by
        calc
          Real.exp (-(10 / 9 : ℝ)) ≤ Real.exp (-((k : ℝ) * y)) :=
            Real.exp_le_exp.mpr (neg_le_neg hky)
          _ = Real.exp ((k : ℝ) * -y) := by ring_nf
          _ = (Real.exp (-y)) ^ k := Real.exp_nat_mul (-y) k
          _ ≤ p_val ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) hlow_step k
      have hexp_lt : Real.exp (10 / 9 : ℝ) < 10 / 3 := by
        by_contra hge
        push Not at hge
        have h9 : (10 / 3 : ℝ) ^ 9 ≤ (Real.exp (10 / 9 : ℝ)) ^ 9 :=
          pow_le_pow_left₀ (by norm_num) hge 9
        have hpow9 : (Real.exp (10 / 9 : ℝ)) ^ 9 = (Real.exp 1) ^ 10 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          norm_num
        have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h10 : (Real.exp 1) ^ 10 < (272 / 100 : ℝ) ^ 10 :=
          pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by decide)
        have hnum : (272 / 100 : ℝ) ^ 10 < (10 / 3 : ℝ) ^ 9 := by norm_num
        linarith [h9, hpow9, h10, hnum]
      have h310 : (3 / 10 : ℝ) < Real.exp (-(10 / 9 : ℝ)) := by
        rw [Real.exp_neg]
        calc
          (3 / 10 : ℝ) = (10 / 3 : ℝ)⁻¹ := by norm_num
          _ < (Real.exp (10 / 9 : ℝ))⁻¹ := inv_strictAnti₀ (Real.exp_pos _) hexp_lt
      exact lt_of_lt_of_le h310 hexp_ge
    refine ⟨hS_le_n, fun P herr ↦ ?_⟩
    -- Define the all-1s-at-coord-0 input `Xstar` and compute its exact probability under `μ`.
    let vecOf (b : Bool) : Fin n → Bool := fun i ↦ if i = i0 then b else false
    let Xstar : Input n k := fun _ ↦ vecOf true
    have hμ_vec : ∀ (ℓ : Fin k) (b : Bool),
        (μ ℓ (vecOf b)).toReal = if b then p_val else 1 - p_val := by
      intro ℓ b
      have hinj : Function.Injective vecOf := by
        intro b₁ b₂ hEq
        have := congrFun hEq i0
        simpa [vecOf] using this
      simp only [μ, singleCoordDist]
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
      · rw [ite_eq_left rfl, coin_apply_toReal]
      · intro a _ hab
        have hne : vecOf b ≠ (fun i : Fin n ↦ if i = ⟨0, by omega⟩ then a else false) :=
          fun h ↦ hab (hinj h).symm
        exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ b) h
    have hμ_Xstar : (μ.toPMF Xstar).toReal = p_val ^ k := by
      rw [ProductDist.toPMF_eq_pi, pi_apply, ENNReal.toReal_prod]
      simp [Xstar, hμ_vec]
    -- Show `k / 4 < P.commCost Xstar` by contradiction on the coordinate-`0` error `≤ 1/10`.
    have hcost_gt : k / 4 < P.commCost Xstar := by
      by_contra hle
      push Not at hle
      set T : Finset (Fin k) := P.spokenPlayers Xstar
      have hT_le : T.card ≤ k / 4 := (P.card_spokenPlayers_le_commCost Xstar).trans hle
      let E : Set (Input n k) :=
        {X | (∀ ℓ, X ℓ = vecOf (X ℓ i0)) ∧ ∀ ℓ ∈ T, X ℓ i0 = true}
      have hE_run : ∀ X ∈ E, P.run X = P.run Xstar := by
        intro X hX
        refine P.run_eq_of_agree_spokenPlayers fun ℓ hℓ ↦ ?_
        rw [hX.1 ℓ, hX.2 ℓ hℓ]
      have hXstar_E : Xstar ∈ E := ⟨fun _ ↦ by funext i; simp [Xstar, vecOf], fun _ _ ↦ by
        simp [Xstar, vecOf]⟩
      -- Compute `Pr_μ[E] = p_val ^ T.card ≥ 3 / 4`.
      have hE_prob : (μ.toPMF.toOuterMeasure E).toReal = p_val ^ T.card := by
        have hrect : E = {X : Input n k | ∀ ℓ : Fin k,
            X ℓ ∈ if ℓ ∈ T then ({vecOf true} : Set (Fin n → Bool))
              else {vecOf true, vecOf false}} := by
          ext X
          simp only [E, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hvec, hT⟩ ℓ
            by_cases hℓ : ℓ ∈ T
            · rw [ite_eq_left hℓ, Set.mem_singleton_iff, hvec ℓ, hT ℓ hℓ]
            · rw [ite_eq_right hℓ, Set.mem_insert_iff, Set.mem_singleton_iff]
              cases hb : X ℓ i0
              · right; rw [hvec ℓ, hb]
              · left; rw [hvec ℓ, hb]
          · intro hall
            refine ⟨fun ℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
            · have hℓ' := hall ℓ
              by_cases hT : ℓ ∈ T
              · rw [ite_eq_left hT, Set.mem_singleton_iff] at hℓ'
                rw [hℓ']; simp [vecOf]
              · rw [ite_eq_right hT, Set.mem_insert_iff, Set.mem_singleton_iff] at hℓ'
                rcases hℓ' with h | h <;> (rw [h]; simp [vecOf])
            · have hℓ' := hall ℓ
              rw [ite_eq_left hℓ, Set.mem_singleton_iff] at hℓ'
              rw [hℓ']; simp [vecOf]
        classical
        rw [hrect, toOuterMeasure_apply_toReal]
        have hfac : ∀ ℓ : Fin k,
            (∑ x : Fin n → Bool,
              if x ∈ (if ℓ ∈ T then ({vecOf true} : Set (Fin n → Bool))
                else {vecOf true, vecOf false}) then (μ ℓ x).toReal else 0) =
              if ℓ ∈ T then p_val else 1 := by
          intro ℓ
          by_cases hℓ : ℓ ∈ T
          · rw [ite_eq_left hℓ, ite_eq_left hℓ]
            rw [Finset.sum_eq_single (vecOf true)]
            · simp [hμ_vec]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hℓ, ite_eq_right hℓ]
            have hne : vecOf true ≠ vecOf false := fun h ↦ by
              have := congrFun h i0; simp [vecOf] at this
            rw [Finset.sum_eq_add (vecOf true) (vecOf false) hne]
            · simp [hμ_vec]
            · intro x _ ⟨hx1, hx2⟩; simp [hx1, hx2]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro h; exact absurd (Finset.mem_univ _) h
        have hprod_eq :
            (∑ a : Input n k,
                if a ∈ {X : Input n k | ∀ ℓ : Fin k,
                    X ℓ ∈ if ℓ ∈ T then ({vecOf true} : Set (Fin n → Bool))
                      else {vecOf true, vecOf false}} then (μ.toPMF a).toReal else 0) =
              ∏ ℓ : Fin k, ∑ x : Fin n → Bool,
                if x ∈ (if ℓ ∈ T then ({vecOf true} : Set (Fin n → Bool))
                  else {vecOf true, vecOf false}) then (μ ℓ x).toReal else 0 := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          by_cases hX : ∀ ℓ : Fin k, X ℓ ∈ if ℓ ∈ T then ({vecOf true} : Set (Fin n → Bool))
              else {vecOf true, vecOf false}
          · have hm : X ∈ {X : Input n k | ∀ ℓ : Fin k, X ℓ ∈ if ℓ ∈ T then {vecOf true}
                else {vecOf true, vecOf false}} := hX
            rw [ite_eq_left hm, ProductDist.toPMF_eq_pi, pi_apply, ENNReal.toReal_prod]
            symm
            exact Finset.prod_congr rfl fun ℓ _ ↦ ite_eq_left (hX ℓ)
          · have hm : X ∉ {X : Input n k | ∀ ℓ : Fin k, X ℓ ∈ if ℓ ∈ T then {vecOf true}
                else {vecOf true, vecOf false}} := hX
            rw [ite_eq_right hm]
            push Not at hX
            obtain ⟨ℓ₀, hℓ₀⟩ := hX
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (ite_eq_right hℓ₀)
        have hstep :
            (∑ a : Input n k,
                if a ∈ {X : Input n k | ∀ ℓ : Fin k,
                    X ℓ ∈ if ℓ ∈ T then ({vecOf true} : Set (Fin n → Bool))
                      else {vecOf true, vecOf false}} then (μ.toPMF a).toReal else 0) =
              p_val ^ T.card := by
          rw [hprod_eq]
          simp_rw [hfac]
          simp
        convert hstep using 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs <;> rfl
      have hE_ge : (3 / 4 : ℝ) ≤ (μ.toPMF.toOuterMeasure E).toReal := by
        rw [hE_prob]
        have hpow_ge : p_val ^ (k / 4) ≤ p_val ^ T.card := pow_le_pow_of_le_one hp0 hp1 hT_le
        have hbern : 1 - (k / 4 : ℕ) * (1 / (k : ℝ)) ≤ p_val ^ (k / 4) := by
          simpa [p_val, sub_eq_add_neg] using
            one_add_mul_le_pow (by
              have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; linarith
              linarith : (-2 : ℝ) ≤ -(1 / (k : ℝ))) (k / 4)
        have hdiv : ((k / 4 : ℕ) : ℝ) * (1 / (k : ℝ)) ≤ 1 / 4 := by
          have hk4 : ((k / 4 : ℕ) : ℝ) ≤ (k : ℝ) / 4 := by
            have hnat : 4 * (k / 4) ≤ k := Nat.mul_div_le k 4
            have hreal : (4 : ℝ) * ((k / 4 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
            linarith
          have h1 : ((k / 4 : ℕ) : ℝ) * (1 / (k : ℝ)) ≤ ((k : ℝ) / 4) * (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hk4 (by positivity)
          have h2 : ((k : ℝ) / 4) * (1 / (k : ℝ)) = 1 / 4 := by field_simp [hk_pos.ne']
          linarith
        linarith
      have herr0 := herr i0
      have hε_eq : ε = 1 / 10 := rfl
      cases hb : P.run Xstar i0
      · -- `P.run Xstar i0 = false`, so `Xstar` itself is misclassified on coordinate `i0`.
        have hsub : ({Xstar} : Set (Input n k)) ⊆ {X | P.run X i0 ≠ intersection X i0} := by
          intro X hX
          rw [Set.mem_singleton_iff] at hX
          subst hX
          simp only [Set.mem_ofPred_eq, hb]
          have hS1 : intersection Xstar i0 = true := by
            simp [intersection_apply, intersectionBit_eq_decide, Xstar, vecOf]
          rw [hS1]
          decide
        have hmono : (μ.toPMF.toOuterMeasure {Xstar}).toReal ≤
            (μ.toPMF.toOuterMeasure {X | P.run X i0 ≠ intersection X i0}).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toPMF.toOuterMeasure.mono hsub)
        have hsing : (μ.toPMF.toOuterMeasure {Xstar}).toReal = p_val ^ k := by
          rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single Xstar]
          · simp [hμ_Xstar]
          · intro X _ hX; simp [hX]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hle_eps : p_val ^ k ≤ 1 / 10 := by
          calc
            p_val ^ k = (μ.toPMF.toOuterMeasure {Xstar}).toReal := hsing.symm
            _ ≤ (μ.toPMF.toOuterMeasure {X | P.run X i0 ≠ intersection X i0}).toReal := hmono
            _ ≤ ε := herr0
            _ = 1 / 10 := hε_eq
        linarith [hp_pow_gt, hle_eps]
      · -- `P.run Xstar i0 = true`, so every `X ∈ E \ {Xstar}` is misclassified on coordinate `i0`.
        have hsub : E \ {Xstar} ⊆ {X | P.run X i0 ≠ intersection X i0} := by
          intro X ⟨hXE, hXne⟩
          simp only [Set.mem_ofPred_eq]
          rw [hE_run X hXE, hb]
          have hS0 : intersection X i0 = false := by
            rw [show intersection X i0 = intersectionBit X i0 from rfl,
              intersectionBit_eq_false_iff]
            by_contra hall
            push Not at hall
            apply hXne
            rw [Set.mem_singleton_iff]
            funext ℓ i
            rw [hXE.1 ℓ]
            have htrue : X ℓ i0 = true := Bool.eq_true_of_not_eq_false (hall ℓ)
            rw [htrue]
          rw [hS0]
          decide
        have hdiff : (μ.toPMF.toOuterMeasure (E \ {Xstar})).toReal =
            (μ.toPMF.toOuterMeasure E).toReal - p_val ^ k := by
          rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← hμ_Xstar]
          refine eq_sub_of_add_eq ?_
          have hsing : (μ.toPMF Xstar).toReal =
              ∑ a : Input n k, if a = Xstar then (μ.toPMF a).toReal else 0 := by
            rw [Finset.sum_eq_single Xstar]
            · simp
            · intro X _ hX; simp [hX]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsing, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          by_cases hXeq : X = Xstar
          · subst hXeq; simp [hXstar_E]
          · by_cases hXE : X ∈ E <;> simp [hXE, hXeq]
        have hmono : (μ.toPMF.toOuterMeasure (E \ {Xstar})).toReal ≤
            (μ.toPMF.toOuterMeasure {X | P.run X i0 ≠ intersection X i0}).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toPMF.toOuterMeasure.mono hsub)
        have hle_eps : (μ.toPMF.toOuterMeasure E).toReal - p_val ^ k ≤ 1 / 10 := by
          calc
            (μ.toPMF.toOuterMeasure E).toReal - p_val ^ k
                = (μ.toPMF.toOuterMeasure (E \ {Xstar})).toReal := hdiff.symm
            _ ≤ (μ.toPMF.toOuterMeasure {X | P.run X i0 ≠ intersection X i0}).toReal := hmono
            _ ≤ ε := herr0
            _ = 1 / 10 := hε_eq
        linarith [hE_ge, hp_pow_lt, hle_eps]
    -- Conclude `P.expectedCost μ.toPMF ≥ Pr[Xstar] * P.commCost Xstar ≥ (3/10) * (k/4) ≥ k/16`.
    have hcost_real : (k : ℝ) / 4 ≤ (P.commCost Xstar : ℝ) := by
      have h1 : k < 4 * P.commCost Xstar := by omega
      have h2 : (k : ℝ) < 4 * (P.commCost Xstar : ℝ) := by exact_mod_cast h1
      linarith
    rw [BlackboardProtocol.expectedCost_eq]
    have hsingle : (μ.toPMF Xstar).toReal * (P.commCost Xstar : ℝ) ≤
        ∑ X : Input n k, (μ.toPMF X).toReal * (P.commCost X : ℝ) :=
      Finset.single_le_sum (fun X _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (Finset.mem_univ Xstar)
    rw [hμ_Xstar] at hsingle
    nlinarith [hp_pow_gt, hcost_real, hsingle]
  refine ⟨hn_cond, hmain, fun C ↦ ?_⟩
  -- For any constant `C`, pick `k` large enough that `k / 16 > C * n * 2 * (log₂ n)^2`.
  let B : ℝ := max C 0 * (n : ℝ) * 2 * (Real.logb 2 n) ^ 2
  let k : ℕ := max 10 (Nat.ceil (16 * (B + 1)))
  have hk10 : 10 ≤ k := le_max_left _ _
  have hk2 : 2 ≤ k := by omega
  let μ := singleCoordDist (n := n) (k := k) (by omega) hk2
  refine ⟨k, hk2, μ, (hmain k hk10).1, fun P herr ↦ ?_⟩
  have hlb := (hmain k hk10).2 P herr
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have h1 : (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) ≤ (n : ℝ) := by
    have hexp : (1 - α / 2) * (1 - 1 / (k : ℝ)) ≤ 1 := by
      have h1k : 0 ≤ 1 / (k : ℝ) := by positivity
      have hα : (1 - α / 2) ≤ 1 := by norm_num [α]
      nlinarith
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num [n] : (1 : ℝ) ≤ n) hexp
  have hS_le1 : expectedIntersectionSize μ.toPMF ≤ 1 := by
    have hnn : expectedIntersectionSize μ.toPMF ≤ (n : ℝ) ^ (1 - α) := (hmain k hk10).1
    -- Direct upper bound `s ≤ 1`:
    rw [expectedIntersectionSize_eq_sum]
    have hi0 : expectedIntersectionBit μ.toPMF ⟨0, by omega⟩ ≤ 1 :=
      expectedIntersectionBit_le_one _ _
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · exact hi0
    · intro i _ hi
      rw [expectedIntersectionBit_product]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) ?_
      rw [marginal_eq]
      simp only [μ, singleCoordDist, PMF.map_comp, Function.comp_def, hi, ↓reduceIte]
      have hconst : ∀ q : unitInterval, (PMF.map (fun _ : Bool ↦ false) (coin q)) true = 0 := by
        intro q; rw [PMF.map_apply]; simp
      rw [hconst, ENNReal.toReal_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) ≤ 2 := by
    have hS_nn : 0 ≤ expectedIntersectionSize μ.toPMF := by
      rw [expectedIntersectionSize_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ expectedIntersectionBit_nonneg _ i
    calc
      (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ))
          ≤ (2 : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by rw [div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega))
      _ = 2 := Real.rpow_one 2
  have hprod_nn :
      0 ≤ (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
        (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2 := by
    have hS_nn : 0 ≤ expectedIntersectionSize μ.toPMF := by
      rw [expectedIntersectionSize_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ expectedIntersectionBit_nonneg _ i
    positivity
  have hprod_le :
      (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
        (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2 ≤
      (n : ℝ) * 2 * (Real.logb 2 n) ^ 2 := by
    have h12 : (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
        (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) ≤ (n : ℝ) * 2 :=
      mul_le_mul h1 h2 (Real.rpow_nonneg (by
        rw [expectedIntersectionSize_eq_sum]
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          expectedIntersectionBit_nonneg μ.toPMF i
        linarith) _) hn_pos.le
    exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
  have hC_le_B :
      C * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
        (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2 ≤ B := by
    calc
      C * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
          (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2
        = C * ((n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
            (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2) := by
          ring
      _ ≤ max C 0 * ((n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
            (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hprod_nn
      _ ≤ max C 0 * ((n : ℝ) * 2 * (Real.logb 2 n) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le (le_max_right C 0)
      _ = B := by simp only [B]; ring
  have hk_ge : 16 * (B + 1) ≤ (k : ℝ) := by
    have h1 : Nat.ceil (16 * (B + 1)) ≤ k := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  linarith

/-! ### Proposition 18 (Sharp repaired upper bound, matching `paper.md:485`) -/

/-- **Proposition 18 (repaired)** (`paper.md:481-493`): Given `α, ε ∈ (0, 1)`, `n ≥ 2`, `k ≥ 2`,
`(1 / ε) ^ (2 / α) < n`, and a known product distribution `μ` with `s = E_μ[|S|] ≤ n^(1 - α)`,
there exists a deterministic coordinator-model protocol `P` (using at most 2 rounds) that computes
every coordinate `i` with error probability at most `ε` and has expected communication cost at most
`10 * n^((1 - α/2)(1 - 1/k)) * (s + 1)^(1/k) * (log₂ n)^2 + k` (and without `+ k` when
`k ≤ log₂ n`). -/
theorem proposition18_repaired {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {α ε : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hn_large : (1 / ε) ^ (2 / α) < (n : ℝ)) (μ : ProductDist n k)
    (hs : expectedIntersectionSize μ.toPMF ≤ (n : ℝ) ^ (1 - α)) :
    ∃ P : CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool),
      P.HasRoundBound 2 ∧
      (∀ i : Fin n,
        (μ.toPMF.toOuterMeasure {X | P.eval X i ≠ intersection X i}).toReal ≤ ε) ∧
      P.expectedCost μ.toPMF ≤
        10 * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
          (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2 +
          (if (k : ℝ) ≤ Real.logb 2 n then 0 else (k : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos]
    simpa using (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have hS_nn : 0 ≤ expectedIntersectionSize μ.toPMF := by
    rw [expectedIntersectionSize_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ expectedIntersectionBit_nonneg _ i
  have hS1_ge : 1 ≤ (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hS_le : (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) ≤
      (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow hS_nn (by linarith) (by positivity)
  -- Define `I = {i | E[S_i] ≥ ε}` and bound `|I| ≤ n ^ (1 - α / 2)`.
  have hα_pos : 0 < α := hα.1
  have hε_pos : 0 < ε := hε.1
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ ε ≤ expectedIntersectionBit μ.toPMF i
  have hinv_eps_lt : 1 / ε < (n : ℝ) ^ (α / 2) := by
    have h := Real.rpow_lt_rpow (by positivity) hn_large (by positivity : (0 : ℝ) < α / 2)
    rw [← Real.rpow_mul (by positivity)] at h
    have hexp : 2 / α * (α / 2) = 1 := by field_simp [hα.1.ne']
    rwa [hexp, Real.rpow_one] at h
  have hI_card_le : (I.card : ℝ) ≤ (n : ℝ) ^ (1 - α / 2) := by
    have hmarkov : (I.card : ℝ) * ε ≤ expectedIntersectionSize μ.toPMF := by
      calc
        (I.card : ℝ) * ε = ∑ _i ∈ I, ε := by simp
        _ ≤ ∑ i ∈ I, expectedIntersectionBit μ.toPMF i :=
            Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, expectedIntersectionBit μ.toPMF i :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ expectedIntersectionBit_nonneg _ i
        _ = expectedIntersectionSize μ.toPMF := (expectedIntersectionSize_eq_sum μ.toPMF).symm
    have hdiv : (I.card : ℝ) ≤ expectedIntersectionSize μ.toPMF * (1 / ε) := by
      rw [mul_one_div, le_div_iff₀ hε.1]
      exact hmarkov
    calc
      (I.card : ℝ) ≤ (n : ℝ) ^ (1 - α) * (n : ℝ) ^ (α / 2) := by
            have h1 := mul_le_mul hs hinv_eps_lt.le (by positivity)
              (Real.rpow_nonneg hn_pos.le _)
            exact hdiv.trans h1
      _ = (n : ℝ) ^ (1 - α / 2) := by
            rw [← Real.rpow_add hn_pos]
            congr 1; ring
  have hpow_ge1 : 1 ≤ (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) :=
    Real.one_le_rpow hn1 (mul_nonneg (by linarith [hα.2])
      (by rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega)))
  -- Coordinate error helper for any protocol agreeing with `S` on a subset `A ⊆ I`.
  have herr_of_subset :
      ∀ (P : CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool))
        (A : Finset (Fin n)),
        (∀ X i, P.eval X i = if i ∈ A then intersectionBit X i else false) →
        (∀ i ∉ A, expectedIntersectionBit μ.toPMF i ≤ ε) →
        ∀ i : Fin n,
          (μ.toPMF.toOuterMeasure {X | P.eval X i ≠ intersection X i}).toReal ≤ ε := by
    intro P A heval hsmall i
    by_cases hiA : i ∈ A
    · have hempty : {X : Input n k | P.eval X i ≠ intersection X i} = ∅ := by
        ext X
        simp [heval X i, hiA, intersection_apply]
      rw [hempty, toOuterMeasure_apply_toReal]
      simp [hε.1.le]
    · have hmeas : (μ.toPMF.toOuterMeasure {X | P.eval X i ≠ intersection X i}).toReal =
          expectedIntersectionBit μ.toPMF i := by
        rw [toOuterMeasure_apply_toReal, expectedIntersectionBit_eq_sum]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        have hpe := heval X i
        rw [ite_eq_right hiA] at hpe
        cases hS : intersectionBit X i <;> simp [hpe, intersection_apply, hS]
      rw [hmeas]
      exact hsmall i hiA
  by_cases hk_small : (k : ℝ) ≤ Real.logb 2 n
  · -- Small-`k` branch (`k ≤ log₂ n`): run `baseProtocolOn hk I (marginal μ)`.
    refine ⟨baseProtocolOn hk_pos_nat I (marginal μ),
      fun X ↦ (baseProtocolOn_rounds hk_pos_nat I (marginal μ) X).le, ?_, ?_⟩
    · refine herr_of_subset _ I (baseProtocolOn_eval hk_pos_nat I (marginal μ)) ?_
      intro i hiI
      by_contra hgt
      push Not at hgt
      exact hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt.le⟩)
    · rw [ite_eq_left hk_small, add_zero]
      have h12 := claim12_baseProtocolOn_expectedCost hn hk_pos_nat I μ le_rfl zero_lt_one le_rfl
        (isMarginalApprox_self μ)
      simp only [add_zero, sub_zero, div_one, zero_mul, mul_zero] at h12
      have hsum_le :
          ∑ i ∈ I, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
              ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ))) ≤
            (I.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
              (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) := by
        calc
          _ ≤ ∑ i ∈ I, (expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ min_le_left _ _
          _ ≤ (I.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                (∑ i ∈ I, expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)) :=
              sum_rpow_inv_le I hk_pos_nat fun i _ ↦ expectedIntersectionBit_nonneg _ i
          _ ≤ (I.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                (expectedIntersectionSize μ.toPMF) ^ (1 / (k : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
                (Finset.sum_nonneg fun i _ ↦ expectedIntersectionBit_nonneg _ i) ?_
                (by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              rw [expectedIntersectionSize_eq_sum]
              exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ expectedIntersectionBit_nonneg _ i
      have hI_rpow :
          (I.card : ℝ) ^ (1 - 1 / (k : ℝ)) ≤ (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) := by
        have hexp : 0 ≤ 1 - 1 / (k : ℝ) := by
          rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega)
        calc
          (I.card : ℝ) ^ (1 - 1 / (k : ℝ))
              ≤ ((n : ℝ) ^ (1 - α / 2)) ^ (1 - 1 / (k : ℝ)) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hI_card_le hexp
          _ = (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) :=
                (Real.rpow_mul hn_pos.le _ _).symm
      have hmain_term :
          7 * ((k : ℝ) * ∑ i ∈ I, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
              ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) * Real.logb 2 n ≤
            7 * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
              (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2 := by
        have hstep1 :
            ∑ i ∈ I, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
                ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ))) ≤
              (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
                (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) :=
          hsum_le.trans (mul_le_mul hI_rpow hS_le (Real.rpow_nonneg hS_nn _)
            (Real.rpow_nonneg hn_pos.le _))
        have hstep2 :
            (k : ℝ) * (∑ i ∈ I, min ((expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))
                ((1 - expectedIntersectionBit μ.toPMF i) ^ (1 / (k : ℝ)))) ≤
              Real.logb 2 n * ((n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
                (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ))) :=
          mul_le_mul hk_small hstep1
            (Finset.sum_nonneg fun i _ ↦ le_min
              (Real.rpow_nonneg (expectedIntersectionBit_nonneg _ _) _)
              (Real.rpow_nonneg (sub_nonneg.mpr (expectedIntersectionBit_le_one _ _)) _))
            (by linarith)
        have hstep3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 7))
          (by linarith : 0 ≤ Real.logb 2 n)
        linarith
      have h3k :
          3 * (k : ℝ) ≤
            3 * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
              (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2 := by
        have h1 : 1 ≤ (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
            (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) := by
          simpa using mul_le_mul hpow_ge1 hS1_ge zero_le_one (by positivity)
        have h2 : (k : ℝ) ≤ (Real.logb 2 n) ^ 2 := by nlinarith
        have h3 := mul_le_mul h1 h2 hk_pos.le (by positivity)
        linarith
      linarith
  · -- Large-`k` branch (`log₂ n < k`): run `largeKProtocol N` with `N = {i ∈ I | z_i < ln(1/ε)}`.
    push Not at hk_small
    let N : Finset (Fin n) := I.filter fun i ↦ zeroStrategyCost μ i < Real.log (1 / ε)
    refine ⟨largeKProtocol N, fun X ↦ (largeKProtocol_rounds N X).le.trans (by omega), ?_, ?_⟩
    · refine herr_of_subset _ N (largeKProtocol_eval N) ?_
      intro i hiN
      by_cases hiI : i ∈ I
      · have hz_ge : Real.log (1 / ε) ≤ zeroStrategyCost μ i := by
          by_contra hlt
          push Not at hlt
          exact hiN (Finset.mem_filter.mpr ⟨hiI, hlt⟩)
        calc
          expectedIntersectionBit μ.toPMF i
              ≤ Real.exp (-zeroStrategyCost μ i) := expectedIntersectionBit_le_exp_neg_zeroCost μ i
          _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (neg_le_neg hz_ge)
          _ = (1 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = ε := by field_simp [hε.1.ne']
      · by_contra hgt
        push Not at hgt
        exact hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt.le⟩)
    · rw [ite_eq_right (not_le.mpr hk_small), largeKProtocol_expectedCost]
      have hlog_eps : Real.log (1 / ε) ≤ Real.logb 2 n := by
        have h1 : Real.log (1 / ε) ≤ (α / 2) * Real.log n := by
          have := Real.log_lt_log (by positivity) hinv_eps_lt
          rw [Real.log_rpow hn_pos] at this
          exact this.le
        have hln2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
        have hln_le : Real.log n ≤ Real.logb 2 n := by
          rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
          exact mul_le_of_le_one_right (Real.log_nonneg hn1) hln2
        have hα2 : α / 2 ≤ 1 := by linarith [hα.2]
        have h2 : (α / 2) * Real.log n ≤ Real.log n :=
          mul_le_of_le_one_left (Real.log_nonneg hn1) hα2
        linarith
      have hsum_z : ∑ i ∈ N, zeroStrategyCost μ i ≤ (I.card : ℝ) * Real.logb 2 n := by
        calc
          ∑ i ∈ N, zeroStrategyCost μ i
              ≤ ∑ _i ∈ N, Real.log (1 / ε) :=
                Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
          _ = (N.card : ℝ) * Real.log (1 / ε) := by simp
          _ ≤ (I.card : ℝ) * Real.logb 2 n :=
                mul_le_mul (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
                  hlog_eps (Real.log_nonneg (by rw [one_le_div hε.1]; exact hε.2.le))
                  (Nat.cast_nonneg _)
      have hn_root_le2 : (n : ℝ) ^ ((1 - α / 2) / (k : ℝ)) ≤ 2 := by
        have hdiv_le : (1 - α / 2) / (k : ℝ) ≤ 1 / Real.logb 2 n := by
          calc
            (1 - α / 2) / (k : ℝ) ≤ 1 / (k : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [hα.1]) hk_pos.le
            _ ≤ 1 / Real.logb 2 n :=
              one_div_le_one_div_of_le (by linarith) hk_small.le
        calc
          (n : ℝ) ^ ((1 - α / 2) / (k : ℝ))
              ≤ (n : ℝ) ^ (1 / Real.logb 2 n) :=
                Real.rpow_le_rpow_of_exponent_le hn1 hdiv_le
          _ = 2 := by
                calc
                  (n : ℝ) ^ (1 / Real.logb 2 n)
                      = ((2 : ℝ) ^ Real.logb 2 n) ^ (1 / Real.logb 2 n) := by
                        rw [Real.rpow_logb two_pos (by norm_num) hn_pos]
                  _ = (2 : ℝ) ^ (Real.logb 2 n * (1 / Real.logb 2 n)) :=
                        (Real.rpow_mul two_pos.le _ _).symm
                  _ = 2 := by
                        rw [mul_one_div_cancel (by linarith : Real.logb 2 n ≠ 0), Real.rpow_one]
      have hI_split :
          (I.card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) := by
        have hEq : (n : ℝ) ^ (1 - α / 2) =
            (n : ℝ) ^ ((1 - α / 2) / (k : ℝ)) *
              (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
        calc
          (I.card : ℝ) ≤ (n : ℝ) ^ (1 - α / 2) := hI_card_le
          _ = (n : ℝ) ^ ((1 - α / 2) / (k : ℝ)) *
                (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) := hEq
          _ ≤ 2 * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) :=
                mul_le_mul_of_nonneg_right hn_root_le2 (Real.rpow_nonneg hn_pos.le _)
      have hclog := clog_two_add_one_le hn
      have hcost1 :
          ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (∑ i ∈ N, zeroStrategyCost μ i) ≤
            6 * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) * (Real.logb 2 n) ^ 2 := by
        have h1 := mul_le_mul hclog
          (hsum_z.trans (mul_le_mul_of_nonneg_right hI_split (by linarith)))
          (Finset.sum_nonneg fun i _ ↦ zeroStrategyCost_nonneg μ i) (by linarith)
        linarith
      have hupgrade :
          6 * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) * (Real.logb 2 n) ^ 2 ≤
            10 * (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
              (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2 := by
        have hnn : 0 ≤ (n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) * (Real.logb 2 n) ^ 2 := by
          positivity
        have h1 := mul_le_mul_of_nonneg_left hS1_ge
          (show 0 ≤ 6 * ((n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) * (Real.logb 2 n) ^ 2) by
            positivity)
        have h2 : 0 ≤ 4 * ((n : ℝ) ^ ((1 - α / 2) * (1 - 1 / (k : ℝ))) *
            (expectedIntersectionSize μ.toPMF + 1) ^ (1 / (k : ℝ)) * (Real.logb 2 n) ^ 2) := by
          positivity
        linarith
      linarith

end Papers.lipics_icalp_2023_95
