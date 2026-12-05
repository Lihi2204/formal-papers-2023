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


public import Papers.lipics_icalp_2023_95.BasicProtocol
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect

/-!
# Section 4.4: Single-Sample Protocol for Large `k`

Formalizes Section 4.4 of Oshman and Roth (ICALP 2023, DOI `10.4230/LIPIcs.ICALP.2023.95`):

* `largeKProtocol`: one-round coordinator-model protocol on a non-negligible coordinate subset `N`.
* `expectedIntersectionBit_le_exp_neg_zeroCost`: `Pr[S_i = 1] ≤ exp (-z_i)`.
* `section44_singleSample_protocol`: single-sample learning and one-round protocol with overall
  error at most `2 * δ` and conditional expected communication `O(n * log₂ n * ln (n / δ) + k)`.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability.PMF

/-! ### Section 4.4: Single-sample protocol for large `k` -/

/-- One-round coordinator-model protocol for a given non-negligible coordinate set `N ⊆ Fin n`:
each player `ℓ` announces `N ∩ (X^ℓ)ᶜ`, and the coordinator outputs `N \ ⋃_ℓ N^ℓ`
(`paper.md:455-459`). -/
noncomputable def largeKProtocol {n k : ℕ} (N : Finset (Fin n)) :
    CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool) := by
  classical
  let decSet : List Bool → Finset (Fin n) := decodeOfPrefixFree (encodeFinset n)
  exact CoordinatorProtocol.round
    (fun _ x _ ↦ encodeFinset n (N.filter fun i ↦ x i = false))
    (fun _ _ x₁ x₂ hpre ↦
      congrArg (encodeFinset n) (isPrefixFree_encodeFinset n _ _ hpre))
    (fun _ _ ↦ [])
    (fun _ _ _ _ ↦ rfl)
    (fun u ↦
      CoordinatorProtocol.halt fun i ↦
        decide (i ∈ N ∧ ∀ ℓ : Fin k, i ∉ decSet (u ℓ)))

theorem largeKProtocol_rounds {n k : ℕ} (N : Finset (Fin n)) (X : Input n k) :
    (largeKProtocol (k := k) N).totalRounds X = 1 := by
  simp [largeKProtocol, CoordinatorProtocol.totalRounds_eq_roundsOn,
    CoordinatorProtocol.roundsOn_round, CoordinatorProtocol.roundsOn_halt]

theorem largeKProtocol_eval {n k : ℕ} (N : Finset (Fin n)) (X : Input n k) (i : Fin n) :
    (largeKProtocol N).eval X i = if i ∈ N then intersectionBit X i else false := by
  classical
  simp only [largeKProtocol, CoordinatorProtocol.eval_eq_run, CoordinatorProtocol.run_round,
    CoordinatorProtocol.run_halt]
  have hdec : ∀ ℓ : Fin k,
      decodeOfPrefixFree (encodeFinset n) (encodeFinset n (N.filter fun j ↦ X ℓ j = false)) =
        N.filter fun j ↦ X ℓ j = false := fun ℓ ↦
    decodeOfPrefixFree_encode (isPrefixFree_encodeFinset n) _
  simp only [hdec]
  by_cases hiN : i ∈ N
  · rw [ite_eq_left hiN]
    apply Bool.eq_iff_iff.mpr
    simp [hiN, intersectionBit_eq_true_iff]
  · rw [ite_eq_right hiN]
    simp [hiN]

theorem largeKProtocol_expectedCost {n k : ℕ} (N : Finset (Fin n)) (μ : ProductDist n k) :
    (largeKProtocol N).expectedCost μ.toPMF =
      ((Nat.clog 2 n + 1 : ℕ) : ℝ) * (∑ i ∈ N, zeroStrategyCost μ i) + (k : ℝ) := by
  classical
  rw [CoordinatorProtocol.expectedCost_eq]
  have hcost : ∀ X : Input n k,
      ((largeKProtocol N).totalCost X : ℝ) =
        ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
          (∑ ℓ : Fin k, ((N.filter fun i ↦ X ℓ i = false).card : ℝ)) + (k : ℝ) := by
    intro X
    have hnat : (largeKProtocol N).totalCost X =
        (Nat.clog 2 n + 1) * (∑ ℓ : Fin k, (N.filter fun i ↦ X ℓ i = false).card) + k := by
      simp only [largeKProtocol, CoordinatorProtocol.totalCost_eq_commCost,
        CoordinatorProtocol.commCost_round, CoordinatorProtocol.commCost_halt,
        length_encodeFinset, List.length_nil, Finset.sum_const_zero, add_zero,
        Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      ring
    exact_mod_cast hnat
  simp_rw [hcost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  congr 1
  have h1 :
      ∑ X : Input n k, (μ.toPMF X).toReal *
          (((Nat.clog 2 n + 1 : ℕ) : ℝ) *
            ∑ ℓ : Fin k, ((N.filter fun i ↦ X ℓ i = false).card : ℝ)) =
        ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
          ∑ X : Input n k, (μ.toPMF X).toReal *
            ∑ ℓ : Fin k, ((N.filter fun i ↦ X ℓ i = false).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ ↦ by ring
  have hpi := sum_pi_mul_sum μ
    (fun _ (x : Fin n → Bool) ↦ ((N.filter fun i ↦ x i = false).card : ℝ))
  rw [h1, ProductDist.toPMF_eq_pi, hpi]
  congr 1
  have hterm : ∀ ℓ : Fin k,
      ∑ x : Fin n → Bool, (μ ℓ x).toReal * ((N.filter fun i ↦ x i = false).card : ℝ) =
        ∑ i ∈ N, (1 - marginal μ ℓ i) := by
    intro ℓ
    simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_sub_marginal_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases x i <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ (zeroStrategyCost_eq μ i).symm

/-- Sample-derived non-negligible set `N(A) = {i | ∑_ℓ (1 - A_i^ℓ) ≤ 8 * ln (n / δ)}`
(`paper.md:453`, fixing `β = 8`). -/
noncomputable def sampleNonNegligible {n k : ℕ} (δ : ℝ) (A : Input n k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    (∑ ℓ : Fin k, if A ℓ i then (0 : ℝ) else 1) ≤ 8 * Real.log ((n : ℝ) / δ)

/-- Good-sample event `E` (`paper.md:461-464`, `β = 8`): every coordinate with `z_i < ln (n / δ)`
lies in `N(A)`, and every coordinate with `z_i > 64 * ln (n / δ)` lies outside `N(A)`. -/
@[expose] def GoodSingleSample {n k : ℕ} (μ : ProductDist n k) (δ : ℝ) : Set (Input n k) :=
  {A | ∀ i : Fin n,
    (zeroStrategyCost μ i < Real.log ((n : ℝ) / δ) → i ∈ sampleNonNegligible δ A) ∧
    (64 * Real.log ((n : ℝ) / δ) < zeroStrategyCost μ i → i ∉ sampleNonNegligible δ A)}

/-- Product bound (`Lemma 4` of [12], cited at `paper.md:466`):
`Pr[S_i = 1] = ∏_ℓ μ_i^ℓ ≤ exp (-z_i)` where `z_i = ∑_ℓ (1 - μ_i^ℓ)`. -/
theorem expectedIntersectionBit_le_exp_neg_zeroCost {n k : ℕ} (μ : ProductDist n k) (i : Fin n) :
    expectedIntersectionBit μ.toPMF i ≤ Real.exp (-zeroStrategyCost μ i) := by
  rw [expectedIntersectionBit_product, zeroStrategyCost_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun ℓ _ ↦ marginal_nonneg μ ℓ i) (fun ℓ _ ↦ ?_)
  have h := Real.add_one_le_exp (-(1 - marginal μ ℓ i))
  linarith

/-- **Section 4.4 analysis** (`paper.md:453-468`): For any `n ≥ 2`, `k ≥ 1`, `δ ∈ (0, 1)`, and
product distribution `μ`, using a single sample `A ~ μ`:
1. The good-sample event `GoodSingleSample μ δ` occurs with probability at least `1 - δ`.
2. For every good sample `A ∈ GoodSingleSample μ δ`, the one-round coordinator protocol
   `largeKProtocol (sampleNonNegligible δ A)` has error probability at most `δ` on `X ~ μ` and
   expected communication cost at most `192 * n * log₂ n * ln (n / δ) + k`.
3. Consequently, the overall error probability over `(A, X) ~ μ × μ` is at most `2 * δ`. -/
theorem section44_singleSample_protocol {n k : ℕ} (hn : 2 ≤ n) (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (μ : ProductDist n k) :
    1 - δ ≤ (μ.toPMF.toOuterMeasure (GoodSingleSample μ δ)).toReal ∧
    (∀ A ∈ GoodSingleSample μ δ,
      (largeKProtocol (k := k) (sampleNonNegligible δ A)).HasRoundBound 1 ∧
      (μ.toPMF.toOuterMeasure
        {X | (largeKProtocol (sampleNonNegligible δ A)).eval X ≠ intersection X}).toReal ≤ δ ∧
      (largeKProtocol (sampleNonNegligible δ A)).expectedCost μ.toPMF ≤
        192 * (n : ℝ) * Real.logb 2 n * Real.log ((n : ℝ) / δ) + (k : ℝ)) ∧
    (∑ A : Input n k, (μ.toPMF A).toReal *
      (μ.toPMF.toOuterMeasure
        {X | (largeKProtocol (sampleNonNegligible δ A)).eval X ≠ intersection X}).toReal) ≤
      2 * δ := by
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  have hδ0 : 0 < δ := hδ.1
  have hnd_ge2 : (2 : ℝ) ≤ (n : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [hδ.2]
  set L : ℝ := Real.log ((n : ℝ) / δ)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  -- Step 1: bound `Pr[¬ GoodSingleSample μ δ] ≤ δ` via Chernoff + union bound over `i : Fin n`.
  have hgood_prob : 1 - δ ≤ (μ.toPMF.toOuterMeasure (GoodSingleSample μ δ)).toReal := by
    have hcompl := toOuterMeasure_toReal_add_compl μ.toPMF (GoodSingleSample μ δ)
    suffices hfail : (μ.toPMF.toOuterMeasure (GoodSingleSample μ δ)ᶜ).toReal ≤ δ by linarith
    let badAt (i : Fin n) : Set (Input n k) :=
      {A | ¬ ((zeroStrategyCost μ i < L → i ∈ sampleNonNegligible δ A) ∧
        (64 * L < zeroStrategyCost μ i → i ∉ sampleNonNegligible δ A))}
    have hsub : (GoodSingleSample μ δ)ᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), badAt i := by
      intro A hA
      simp only [Set.mem_compl_iff, GoodSingleSample, Set.mem_ofPred_eq, not_forall] at hA
      obtain ⟨i, hi⟩ := hA
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hEach : ∀ i : Fin n, (μ.toPMF.toOuterMeasure (badAt i)).toReal ≤ δ / (n : ℝ) := by
      intro i
      let score : Fin k → (Fin n → Bool) → ℝ := fun _ x ↦ if x i then 0 else 1
      have hscore : ∀ ℓ x, x ∈ (μ ℓ).support → score ℓ x ∈ Set.Icc (0 : ℝ) 1 := by
        intro _ x _; cases hxi : x i <;> simp [score, hxi]
      have hmean : ∑ ℓ : Fin k, ∑ x : Fin n → Bool, (μ ℓ x).toReal * score ℓ x =
          zeroStrategyCost μ i := by
        rw [zeroStrategyCost_eq]
        refine Finset.sum_congr rfl fun ℓ _ ↦ (one_sub_marginal_eq_sum μ ℓ i).symm
      by_cases hlow : zeroStrategyCost μ i < L
      · have hbad_sub : badAt i ⊆ {A | (1 + 7) * L ≤ ∑ ℓ : Fin k, score ℓ (A ℓ)} := by
          intro A hA
          simp only [badAt, Set.mem_ofPred_eq, not_and, not_imp, sampleNonNegligible,
            Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hA
          by_contra hlt
          simp only [Set.mem_ofPred_eq, not_le] at hlt
          have hle : (∑ ℓ : Fin k, if A ℓ i then (0 : ℝ) else 1) ≤ 8 * L := by
            simp only [score] at hlt; linarith
          have h1 := hA (fun _ ↦ hle)
          exact absurd hlow (by linarith [h1.1])
        have hch := pi_sum_ge_one_add_mul μ score hscore (μ := L) (δ := 7)
          (by rw [hmean]; exact hlow.le) (by norm_num)
        have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          (μ.toPMF.toOuterMeasure.mono hbad_sub)
        have hexp : Real.exp (-(7 ^ 2 * L / (2 + 7))) ≤ δ / (n : ℝ) := by
          calc
            Real.exp (-(7 ^ 2 * L / (2 + 7))) ≤ Real.exp (-L) :=
              Real.exp_le_exp.mpr (by nlinarith)
            _ = ((n : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = δ / (n : ℝ) := by field_simp [hδ0.ne', hn_pos.ne']
        exact (hmono.trans hch).trans hexp
      · by_cases hhigh : 64 * L < zeroStrategyCost μ i
        · have hbad_sub : badAt i ⊆ {A | ∑ ℓ : Fin k, score ℓ (A ℓ) ≤ (1 - 7 / 8) * (64 * L)} := by
            intro A hA
            simp only [badAt, Set.mem_ofPred_eq, not_and, not_imp, sampleNonNegligible,
              Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hA
            have hle : (∑ ℓ : Fin k, if A ℓ i then (0 : ℝ) else 1) ≤ 8 * L :=
              (hA (fun hlt ↦ absurd hlt hlow)).2
            simp only [Set.mem_ofPred_eq, score]
            linarith
          have hch := pi_sum_le_one_sub_mul μ score hscore (μ := 64 * L) (δ := 7 / 8)
            (by rw [hmean]; exact hhigh.le) (by norm_num)
          have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (μ.toPMF.toOuterMeasure.mono hbad_sub)
          have hexp : Real.exp (-((7 / 8) ^ 2 * (64 * L) / 2)) ≤ δ / (n : ℝ) := by
            calc
              Real.exp (-((7 / 8) ^ 2 * (64 * L) / 2)) ≤ Real.exp (-L) :=
                Real.exp_le_exp.mpr (by nlinarith)
              _ = ((n : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
              _ = δ / (n : ℝ) := by field_simp [hδ0.ne', hn_pos.ne']
          exact (hmono.trans hch).trans hexp
        · have hempty : badAt i = ∅ := by
            ext A
            simp [badAt, hlow, hhigh]
          rw [hempty, toOuterMeasure_apply_toReal]
          simp only [Set.mem_empty_iff_false, ↓reduceIte, Finset.sum_const_zero]
          positivity
    have hunion :
        (μ.toPMF.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin n)), badAt i)).toReal ≤
          ∑ i : Fin n, (μ.toPMF.toOuterMeasure (badAt i)).toReal := by
      rw [← ENNReal.toReal_sum (fun i _ ↦ toOuterMeasure_ne_top _ _)]
      refine ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top _ _) ?_
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
      simp_rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
      exact MeasureTheory.measure_biUnion_finset_le Finset.univ badAt
    calc
      (μ.toPMF.toOuterMeasure (GoodSingleSample μ δ)ᶜ).toReal
          ≤ (μ.toPMF.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin n)), badAt i)).toReal :=
            ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toPMF.toOuterMeasure.mono hsub)
      _ ≤ ∑ i : Fin n, (μ.toPMF.toOuterMeasure (badAt i)).toReal := hunion
      _ ≤ ∑ _i : Fin n, δ / (n : ℝ) := Finset.sum_le_sum fun i _ ↦ hEach i
      _ = δ := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
  -- Step 2: for every good sample `A`, error ≤ `δ` and expected cost ≤ `192 n log₂ n ln(n/δ) + k`.
  have hgood_props : ∀ A ∈ GoodSingleSample μ δ,
      (largeKProtocol (k := k) (sampleNonNegligible δ A)).HasRoundBound 1 ∧
      (μ.toPMF.toOuterMeasure
        {X | (largeKProtocol (sampleNonNegligible δ A)).eval X ≠ intersection X}).toReal ≤ δ ∧
      (largeKProtocol (sampleNonNegligible δ A)).expectedCost μ.toPMF ≤
        192 * (n : ℝ) * Real.logb 2 n * L + (k : ℝ) := by
    intro A hA
    set N := sampleNonNegligible δ A
    refine ⟨fun X ↦ (largeKProtocol_rounds N X).le, ?_, ?_⟩
    · -- Error occurs only if `∃ i ∉ N, S_i(X) = 1`.
      have hsub_err :
          {X : Input n k | (largeKProtocol N).eval X ≠ intersection X} ⊆
            ⋃ i ∈ (Finset.univ \ N), {X : Input n k | intersectionBit X i = true} := by
        intro X hX
        simp only [Set.mem_ofPred_eq] at hX
        have hex : ∃ i : Fin n, (largeKProtocol N).eval X i ≠ intersection X i := by
          by_contra hall
          push Not at hall
          exact hX (funext hall)
        obtain ⟨i, hi⟩ := hex
        rw [largeKProtocol_eval] at hi
        by_cases hiN : i ∈ N
        · rw [ite_eq_left hiN] at hi; exact absurd rfl hi
        · rw [ite_eq_right hiN] at hi
          have htrue : intersectionBit X i = true :=
            Bool.eq_true_of_not_eq_false (Ne.symm hi)
          exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiN⟩, htrue⟩
      have hunion :
          (μ.toPMF.toOuterMeasure
              (⋃ i ∈ (Finset.univ \ N), {X : Input n k | intersectionBit X i = true})).toReal ≤
            ∑ i ∈ Finset.univ \ N,
              (μ.toPMF.toOuterMeasure {X : Input n k | intersectionBit X i = true}).toReal := by
        rw [← ENNReal.toReal_sum (fun i _ ↦ toOuterMeasure_ne_top _ _)]
        refine ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top _ _) ?_
        rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
        simp_rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
        exact MeasureTheory.measure_biUnion_finset_le (Finset.univ \ N) _
      have hcoord_err : ∀ i ∈ Finset.univ \ N,
          (μ.toPMF.toOuterMeasure {X : Input n k | intersectionBit X i = true}).toReal ≤
            δ / (n : ℝ) := by
        intro i hi
        have hi_notN : i ∉ N := (Finset.mem_sdiff.mp hi).2
        have hz_ge : L ≤ zeroStrategyCost μ i := by
          by_contra hlt
          push Not at hlt
          exact hi_notN ((hA i).1 hlt)
        have hmeas_eq :
            (μ.toPMF.toOuterMeasure {X : Input n k | intersectionBit X i = true}).toReal =
              expectedIntersectionBit μ.toPMF i := by
          rw [toOuterMeasure_apply_toReal, expectedIntersectionBit_eq_sum]
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          by_cases h1 : intersectionBit X i = true
          · simp [h1]
          · simp [h1]
        rw [hmeas_eq]
        calc
          expectedIntersectionBit μ.toPMF i
              ≤ Real.exp (-zeroStrategyCost μ i) := expectedIntersectionBit_le_exp_neg_zeroCost μ i
          _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (neg_le_neg hz_ge)
          _ = ((n : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = δ / (n : ℝ) := by field_simp [hδ0.ne', hn_pos.ne']
      calc
        (μ.toPMF.toOuterMeasure _).toReal
            ≤ (μ.toPMF.toOuterMeasure _).toReal :=
              ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toPMF.toOuterMeasure.mono hsub_err)
        _ ≤ ∑ i ∈ Finset.univ \ N,
              (μ.toPMF.toOuterMeasure {X : Input n k | intersectionBit X i = true}).toReal := hunion
        _ ≤ ∑ _i ∈ Finset.univ \ N, δ / (n : ℝ) := Finset.sum_le_sum hcoord_err
        _ = ((Finset.univ \ N).card : ℝ) * (δ / (n : ℝ)) := by simp
        _ ≤ (n : ℝ) * (δ / (n : ℝ)) := by
              gcongr
              exact_mod_cast (Finset.card_le_univ _).trans (by simp)
        _ = δ := mul_div_cancel₀ _ hn_pos.ne'
    · -- Expected cost bound: every `i ∈ N` has `z_i ≤ 64 * L`.
      rw [largeKProtocol_expectedCost]
      have hsum_z : ∑ i ∈ N, zeroStrategyCost μ i ≤ (n : ℝ) * (64 * L) := by
        calc
          ∑ i ∈ N, zeroStrategyCost μ i ≤ ∑ _i ∈ N, (64 * L) := by
            refine Finset.sum_le_sum fun i hiN ↦ ?_
            by_contra hgt
            push Not at hgt
            exact (hA i).2 hgt hiN
          _ = (N.card : ℝ) * (64 * L) := by simp
          _ ≤ (n : ℝ) * (64 * L) := by
            gcongr
            exact_mod_cast (Finset.card_le_univ N).trans (by simp)
      have hclog := clog_two_add_one_le hn
      have hmul := mul_le_mul hclog hsum_z
        (Finset.sum_nonneg fun i _ ↦ zeroStrategyCost_nonneg μ i)
        (by
          have hlog0 : 0 ≤ Real.logb 2 n :=
            Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
          positivity)
      linarith
  -- Step 3: overall joint error `≤ Pr[¬ E] + Pr[E] * δ ≤ 2 * δ`.
  refine ⟨hgood_prob, hgood_props, ?_⟩
  have hcompl := toOuterMeasure_toReal_add_compl μ.toPMF (GoodSingleSample μ δ)
  have hbad_le : (μ.toPMF.toOuterMeasure (GoodSingleSample μ δ)ᶜ).toReal ≤ δ := by linarith
  calc
    ∑ A : Input n k, (μ.toPMF A).toReal *
        (μ.toPMF.toOuterMeasure
          {X | (largeKProtocol (sampleNonNegligible δ A)).eval X ≠ intersection X}).toReal
        ≤ ∑ A : Input n k,
            ((if A ∈ GoodSingleSample μ δ then (μ.toPMF A).toReal * δ else 0) +
             (if A ∈ (GoodSingleSample μ δ)ᶜ then (μ.toPMF A).toReal else 0)) := by
          refine Finset.sum_le_sum fun A _ ↦ ?_
          by_cases hA : A ∈ GoodSingleSample μ δ
          · have hnot : A ∉ (GoodSingleSample μ δ)ᶜ := fun hc ↦ hc hA
            rw [ite_eq_left hA, ite_eq_right hnot, add_zero]
            exact mul_le_mul_of_nonneg_left (hgood_props A hA).2.1 ENNReal.toReal_nonneg
          · have hc : A ∈ (GoodSingleSample μ δ)ᶜ := hA
            rw [ite_eq_right hA, ite_eq_left hc, zero_add]
            have hle1 :
                (μ.toPMF.toOuterMeasure
                  {X | (largeKProtocol (sampleNonNegligible δ A)).eval X ≠
                    intersection X}).toReal ≤ 1 :=
              ENNReal.toReal_le_of_le_ofReal zero_le_one
                (by simpa only [ENNReal.ofReal_one] using toOuterMeasure_le_one μ.toPMF _)
            nlinarith [ENNReal.toReal_nonneg (a := μ.toPMF A)]
    _ = (μ.toPMF.toOuterMeasure (GoodSingleSample μ δ)).toReal * δ +
          (μ.toPMF.toOuterMeasure (GoodSingleSample μ δ)ᶜ).toReal := by
          rw [Finset.sum_add_distrib, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
            Finset.sum_mul]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun A _ ↦ ?_
            by_cases hA : A ∈ GoodSingleSample μ δ <;> simp [hA]
          · refine Finset.sum_congr rfl fun A _ ↦ ?_
            by_cases hA : A ∈ (GoodSingleSample μ δ)ᶜ <;> simp [hA]
    _ ≤ 1 * δ + δ := by
          have hle1 : (μ.toPMF.toOuterMeasure (GoodSingleSample μ δ)).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one
              (by simpa only [ENNReal.ofReal_one] using toOuterMeasure_le_one μ.toPMF _)
          nlinarith
    _ = 2 * δ := by ring

end Papers.lipics_icalp_2023_95
