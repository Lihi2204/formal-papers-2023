module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eran Malach, "Auto-Regressive Next-Token
   Predictors are Universal Learners", arXiv:2309.06979, https://arxiv.org/abs/2309.06979.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06979.LengthComplexity
import CslibFrontier.Tactic.PolyTime

/-!
# Non-Vacuity Witnesses and Boundary Counterexamples

This module provides unconditional, non-degenerate intended-domain witnesses (`n ≥ 2`, `T ≥ 2`,
non-constant targets, genuine probability measures) for all main theorems of `arXiv:2309.06979`,
together with explicit boundary counterexamples documenting two hypotheses made explicit in the
formalization:

1. **Embedding non-degeneracy (`counterexample_degenerate_embedding_bias_free`)**: for bias-free
   linear predictors `h_W(x, z) = arg max_a ⟨W_a, ψ([x, z])⟩` (`main.tex:778-780`), an injective
   embedding with `ψ(false) = 0` cannot realize the 1-gate constant-`false` linear threshold
   circuit in `T = 1` step, motivating the `LinearIndependent ℝ ψ` hypothesis in
   `theorem_boolean_circuit`.
2. **Degree lower bound `k ≥ 2` (`counterexample_parity_lc2_k_eq_one`)**: for `n = 2` and `k = 1`,
   `BoundedParityARClass 2 1` cannot compute `ParityClass 2` in any finite number of steps,
   documenting the `k ≥ 2` condition implicit in `main.tex:873, 1084`.

## Main results

* `Papers.arxiv_2309_06979.nonvacuity_ar_learnability_and_app_learning`: joint non-vacuity for
  Theorems 3.3 and 3.6 on 2-bit XOR with `LinearARClass oneHotEmbedding 2`.
* `Papers.arxiv_2309_06979.nonvacuity_boolean_circuit_and_parity_lc`: joint non-vacuity for
  Theorems 3.8 and 3.11 on 4-bit parity (`size = 3`).
* `Papers.arxiv_2309_06979.nonvacuity_turing_universality`: joint non-vacuity for both
  variants of Corollary 3.9 on the non-constant polynomial-time Boolean OR function.
* `Papers.arxiv_2309_06979.nonvacuity_parity_lc2`: exact length and approximation complexity
  witnesses for Theorem 3.12 at `(n, k) = (4, 2)` and `(5, 3)`.
* `Papers.arxiv_2309_06979.counterexample_degenerate_embedding_bias_free`,
  `Papers.arxiv_2309_06979.counterexample_parity_lc2_k_eq_one`: boundary counterexamples.
-/

open MeasureTheory
open scoped ENNReal NNReal
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MachineLearning.PACLearning
open Cslib.Probability Turing.MultiTapeTM

public section

namespace Papers.arxiv_2309_06979

/-- Joint non-degenerate witness for **Theorem 3.3 (`thm:ar_learnability`)** and
**Theorem 3.6 (`thm:app_learning`)** on `n = 2`, `T = 2`, non-constant target `Cslib.parity 2`
(2-bit XOR), uniform input distribution, and `ε = δ = 1/4`. -/
theorem nonvacuity_ar_learnability_and_app_learning :
    let ε : Set.Ioo (0 : ℝ≥0) 1 := ⟨(1 / 4 : ℝ≥0), by norm_num, by norm_num⟩
    let δ : Set.Ioo (0 : ℝ≥0) 1 := ⟨(1 / 4 : ℝ≥0), by norm_num, by norm_num⟩
    let μX : Measure (Fin 2 → Bool) := (PMF.uniformOfFintype (Fin 2 → Bool)).toMeasure
    ∃ (h : ARFunction Bool 2) (m : ℕ) (A : ARLearner Bool 2 2 m),
      h ∈ LinearARClass oneHotEmbedding 2 ∧
      ARComputes h 2 (Cslib.parity 2) ∧
      IsProbabilityMeasure (arRealizableMeasure h 2 μX) ∧
      IsARRealizableBy 2 (arRealizableMeasure h 2 μX) (LinearARClass oneHotEmbedding 2) ∧
      (∀ S, A S ∈ LinearARClass oneHotEmbedding 2) ∧
      Measure.pi (fun _ : Fin m ↦ arRealizableMeasure h 2 μX)
        {S : ARSample Bool 2 2 m |
          ¬ AREpsApproximates μX (ε.val : ℝ≥0∞) (A S) 2 (Cslib.parity 2)} ≤
        (δ.val : ℝ≥0∞) := by
  intro ε δ μX
  have h2 : 1 ≤ 2 := by omega
  have hlog : (kautzParityCircuit 2 Finset.univ).size ≤ 2 := by
    rw [kautzParityCircuit_size]
    decide
  obtain ⟨h, hh, hcomp⟩ := theorem_boolean_circuit_oneHot h2 h2
    (kautzParityCircuit 2 Finset.univ) hlog (kautzParityCircuit_computes 2 Finset.univ)
  have hprobX : IsProbabilityMeasure μX := PMF.toMeasure.isProbabilityMeasure _
  have hprob : IsProbabilityMeasure (arRealizableMeasure h 2 μX) :=
    isProbabilityMeasure_arRealizableMeasure h 2 μX
  have hrealFun : IsARRealizableByFun 2 (arRealizableMeasure h 2 μX) h :=
    isARRealizableByFun_arRealizableMeasure h 2 μX
  have hreal : IsARRealizableBy 2 (arRealizableMeasure h 2 μX)
      (LinearARClass oneHotEmbedding 2) :=
    isARRealizableBy_iff.mpr ⟨h, hh, hrealFun⟩
  let mFn : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ :=
    fun ε' δ' ↦ ⌈vcSampleSize (2 * (2 + 2)) (divIoo ε' h2).val (divIoo δ' h2).val⌉₊
  have hlearn : IsProperARLearnableWith 2 (LinearARClass oneHotEmbedding 2) mFn :=
    isProperARLearnableWith_iff.mpr fun ε' δ' ↦
      isProperARLearnerFor_linearARClass_bool h2 oneHotEmbedding (Nat.le_ceil _)
  obtain ⟨A, hAprop, hAapprox⟩ := theorem_app_learning_proper h2 hlearn ε δ
  have hA := hAapprox (arRealizableMeasure h 2 μX) h hh hrealFun
  have hmarg : (arRealizableMeasure h 2 μX).map Prod.fst = μX :=
    map_fst_arRealizableMeasure h 2 μX
  have hout : arOutput h 2 = Cslib.parity 2 := funext (arComputes_iff.mp hcomp)
  rw [hmarg, hout] at hA
  exact ⟨h, mFn ε δ, A, hh, hcomp, hprob, hreal, hAprop, hA⟩

/-- Joint non-degenerate witness for **Theorem 3.8 (`thm:boolean_circuit`)** and
**Theorem 3.11 (`thm:parity_lc`)** on 4-bit parity (`n = 4`, `size = 3`). -/
theorem nonvacuity_boolean_circuit_and_parity_lc :
    Cslib.parity 4 (fun _ ↦ false) ≠ Cslib.parity 4 (fun i ↦ decide (i.val = 0)) ∧
    (kautzParityCircuit 4 Finset.univ).size = 3 ∧
    (∃ h ∈ LinearARClass oneHotEmbedding 4, ARComputes h 3 (Cslib.parity 4)) ∧
    (∃ T ≤ 3, HasLengthComplexity (LinearARClass oneHotEmbedding 4) (ParityClass 4) T) := by
  refine ⟨by decide, by rw [kautzParityCircuit_size]; decide, ?_, ?_⟩
  · have hsize : (kautzParityCircuit 4 Finset.univ).size ≤ 3 := by
      rw [kautzParityCircuit_size]; decide
    exact theorem_boolean_circuit_oneHot (by omega) (by omega)
      (kautzParityCircuit 4 Finset.univ) hsize (kautzParityCircuit_computes 4 Finset.univ)
  · obtain ⟨T, hTle, hlc⟩ := theorem_parity_lc_oneHot (n := 4) (by omega)
    have hlog : Nat.log 2 4 + 1 = 3 := by decide
    exact ⟨T, hlog ▸ hTle, hlc⟩

/-- The injective 1D indicator embedding `false ↦ ![0]`, `true ↦ ![1]`, which is NOT linearly
independent because `degenerateIndicatorEmbedding false = 0`. -/
def degenerateIndicatorEmbedding : Bool → Fin 1 → ℝ
  | false => ![0]
  | true => ![1]

/-- **Boundary counterexample for bias-free linear predictors (`main.tex:778-780, 820-823`)**:
with the injective 1D embedding `false ↦ ![0], true ↦ ![1]` (lacking a bias coordinate / linear
independence), every `h ∈ LinearARClass degenerateIndicatorEmbedding n` outputs `true` on the
all-`false` input at `T = 1`, so no `h` in that class computes the constant-`false` function in
`1` step (even though constant-`false` has a 1-gate linear threshold circuit). -/
theorem counterexample_degenerate_embedding_bias_free {n : ℕ} :
    (∀ h ∈ LinearARClass degenerateIndicatorEmbedding n,
      arOutput h 1 (fun _ ↦ false) = true) ∧
    (¬ ∃ h ∈ LinearARClass degenerateIndicatorEmbedding n,
      ARComputes h 1 (fun _ : Fin n → Bool ↦ false)) := by
  have hall : ∀ h ∈ LinearARClass degenerateIndicatorEmbedding n,
      arOutput h 1 (fun _ ↦ false) = true := by
    intro h hh
    obtain ⟨W, hW⟩ := mem_linearPredictorClass.mp (mem_linearARClass.mp hh 0)
    have heq : arOutput h 1 (fun _ ↦ false) =
        arRestrict h 0 (fun _ ↦ false, Fin.elim0) := by
      rw [arOutput_eq, Nat.sub_self, arRollout_zero, arRestrict_apply]
      rfl
    rw [heq, ← hW, linearPredictor_apply, argmaxToken_bool_eq_true_iff]
    have hzero : ∀ a : Bool,
        linearScore degenerateIndicatorEmbedding W a (fun _ ↦ false) Fin.elim0 = 0 := by
      intro a
      rw [linearScore_eq]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      have hbit : Fin.append (fun _ : Fin n ↦ false) Fin.elim0 i = false := by
        cases i using Fin.addCases with
        | left k => simp
        | right k => exact Fin.elim0 k
      rw [hbit]
      fin_cases j
      simp [degenerateIndicatorEmbedding]
    rw [hzero false, hzero true]
  refine ⟨hall, ?_⟩
  rintro ⟨h, hh, hcomp⟩
  have h1 := hall h hh
  have h2 := arComputes_iff.mp hcomp (fun _ ↦ false)
  rw [h1] at h2
  exact Bool.noConfusion h2

private theorem computableInPolyTime_listAnyId :
    ComputableInPolyTime (fun w : List Bool ↦ w.any id) encBits encBool := by
  have hlist : ComputableInPolyTime (fun w : List Bool ↦ w) encBits encBits :=
    ComputableInPolyTime.id'
  have htest : ComputableInPolyTime (fun p : List Bool × Bool ↦ p.2)
      (encPair encBits encBool) encBool := by
    polytime
  exact ComputableInPolyTime.bitsAnyWithInput hlist htest

/-- Joint non-degenerate witness for both **Corollary 3.9a**
(`corollary_turing_computable_linear_ar_learnable`) and **Corollary 3.9b**
(`corollary_turing_computable_perceptron_ar_learnable`) on the non-constant polynomial-time
Boolean OR function `fun w : List Bool ↦ w.any id` (`n = 2`, `ε = δ = 1/4`, uniform input
distribution). -/
theorem nonvacuity_turing_universality :
    let f : List Bool → Bool := fun w ↦ w.any id
    let ε : Set.Ioo (0 : ℝ≥0) 1 := ⟨(1 / 4 : ℝ≥0), by norm_num, by norm_num⟩
    let δ : Set.Ioo (0 : ℝ≥0) 1 := ⟨(1 / 4 : ℝ≥0), by norm_num, by norm_num⟩
    let μX : Measure (Fin 2 → Bool) := (PMF.uniformOfFintype (Fin 2 → Bool)).toMeasure
    f [false, false] ≠ f [true, false] ∧
    (∃ (S : ℕ) (h : ARFunction Bool 2) (m : ℕ) (A : ARLearner Bool 2 S m),
      1 ≤ S ∧
      h ∈ LinearARClass oneHotEmbedding 2 ∧
      ARComputes h S (fun x : BitString 2 ↦ f (List.ofFn x)) ∧
      (∀ samp, A samp ∈ LinearARClass oneHotEmbedding 2) ∧
      Measure.pi (fun _ : Fin m ↦ arRealizableMeasure h S μX)
        {samp : ARSample Bool 2 S m |
          ¬ AREpsApproximates μX (ε.val : ℝ≥0∞) (A samp) S
            (fun x : BitString 2 ↦ f (List.ofFn x))} ≤ (δ.val : ℝ≥0∞)) ∧
    (∃ (S : ℕ) (h : ARFunction Bool 2) (m : ℕ) (A : ARLearner Bool 2 S m),
      1 ≤ S ∧
      ARComputes h S (fun x : BitString 2 ↦ f (List.ofFn x)) ∧
      Measure.pi (fun _ : Fin m ↦ arRealizableMeasure h S μX)
        {samp : ARSample Bool 2 S m |
          ¬ AREpsApproximates μX (ε.val : ℝ≥0∞) (A samp) S
            (fun x : BitString 2 ↦ f (List.ofFn x))} ≤ (δ.val : ℝ≥0∞)) := by
  intro f ε δ μX
  have hprobX : IsProbabilityMeasure μX := PMF.toMeasure.isProbabilityMeasure _
  obtain ⟨t, s, _, _, htm⟩ := computableInPolyTime_listAnyId
  refine ⟨by decide, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := corollary_turing_computable_linear_ar_learnable htm
    obtain ⟨h, hh, hcomp, hlearn⟩ := hC 2 (by omega)
    let S := max 1 (C * (2 + t 2 + 1) ^ 2)
    obtain ⟨A, hAprop, hAapprox⟩ := hlearn ε δ
    exact ⟨S, h, _, A, le_max_left 1 _, hh, hcomp, hAprop, hAapprox μX⟩
  · obtain ⟨C, hC⟩ := corollary_turing_computable_perceptron_ar_learnable htm
    obtain ⟨h, _, hcomp, hlearn⟩ := hC 2 (by omega)
    let S := max 1 (C * (2 + t 2 + 1) ^ 2)
    have hS : 1 ≤ S := le_max_left 1 _
    let ε' := divIoo ε hS
    let δ' := divIoo δ hS
    let m : ℕ := ⌈((50 * (2 + S + 1) : ℝ≥0) / (ε'.val * δ'.val) : ℝ≥0)⌉₊
    have hpos : (0 : ℝ≥0) < ε'.val * δ'.val := mul_pos ε'.prop.1 δ'.prop.1
    have hm : (50 * (2 + S + 1) : ℝ≥0) ≤ ε'.val * δ'.val * (m + 1) := by
      have hceil : (50 * (2 + S + 1) : ℝ≥0) / (ε'.val * δ'.val) ≤ (m : ℝ≥0) := Nat.le_ceil _
      have h1 : (50 * (2 + S + 1) : ℝ≥0) ≤ ε'.val * δ'.val * (m : ℝ≥0) := by
        rw [mul_comm (ε'.val * δ'.val)]
        exact (div_le_iff₀ hpos).mp hceil
      exact le_trans h1 (mul_le_mul_of_nonneg_left (by simp) (le_of_lt hpos))
    exact ⟨S, h, m, perceptronARLearner 2 S m, hS, hcomp, hlearn ε δ m hm μX⟩

/-- Concrete non-degenerate witnesses for **Theorem 3.12 (`thm:parity_lc2`)**:
* `(n, k) = (4, 2)` has exact length complexity `3` (`4 ≤ 3 * 2 ≤ 8`).
* `(n, k) = (5, 3)` has exact length complexity `2` and exact uniform `(1/4)`-approximation
  length complexity `2` (`5 ≤ 2 * 3 ≤ 10`). -/
theorem nonvacuity_parity_lc2 :
    HasLengthComplexity (BoundedParityARClass 4 2) (ParityClass 4) 3 ∧
    HasLengthComplexity (BoundedParityARClass 5 3) (ParityClass 5) 2 ∧
    HasApproxLengthComplexity (PMF.uniformOfFintype (Fin 5 → Bool)).toMeasure (4 : ℝ≥0∞)⁻¹
      (BoundedParityARClass 5 3) (ParityClass 5) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show max 1 ((4 + 2 - 3) / (2 - 1)) = 3 by decide] using
      theorem_parity_lc2_exact (n := 4) (k := 2) (by omega) (by omega)
  · simpa only [show max 1 ((5 + 3 - 3) / (3 - 1)) = 2 by decide] using
      theorem_parity_lc2_exact (n := 5) (k := 3) (by omega) (by omega)
  · have hε : (4 : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_lt_inv.mpr (by norm_num)
    simpa only [show max 1 ((5 + 3 - 3) / (3 - 1)) = 2 by decide] using
      theorem_parity_approx_lc2_exact (n := 5) (k := 3) (by omega) (by omega) hε

/-- **Concrete boundary counterexample for Theorem 3.12 at `k = 1`, `n = 2` (`main.tex:873`)**:
`BoundedParityARClass 2 1` cannot compute `ParityClass 2` in any finite number of steps `T`. -/
theorem counterexample_parity_lc2_k_eq_one :
    ∀ T : ℕ, ¬ ComputesInSteps (BoundedParityARClass 2 1) (ParityClass 2) T :=
  fun _ ↦ not_computesInSteps_boundedParityAR_one (by omega)

end Papers.arxiv_2309_06979
