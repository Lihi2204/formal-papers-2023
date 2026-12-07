module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Bagging Provides Assumption-free Stability", arXiv:2301.12600 (v3),
   https://arxiv.org/abs/2301.12600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_12600.BoundedStability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Extensions of Bagging Stability to Unbounded-Output Base Algorithms

Formalizes Section 5.1 and Appendix B of Jake A. Soloff, Rina Foygel Barber, and Rebecca Willett,
*"Bagging Provides Assumption-free Stability"*, `arXiv:2301.12600v3`.

## Main declarations

- `Papers.arxiv_2301_12600.unitUniform_ae_mem_Icc`,
  `Papers.arxiv_2301_12600.unboundedStdScale`, `Papers.arxiv_2301_12600.empRange`,
  `Papers.arxiv_2301_12600.unboundedStdScale_le_empRange`,
  `Papers.arxiv_2301_12600.unboundedStdScale_le_empRange_of_support_finite`,
  `Papers.arxiv_2301_12600.empRange_le_one`, `Papers.arxiv_2301_12600.unboundedStdScale_le_one`.
- `Papers.arxiv_2301_12600.derandBagging_eq_prod_integral`,
  `Papers.arxiv_2301_12600.derandBagging_l2_sum_le_unbounded`,
  `Papers.arxiv_2301_12600.derandBagging_isDerandBaggingScaleAverageCaseStable`,
  `Papers.arxiv_2301_12600.derandBagging_isDerandBaggingScaleAverageCaseStable_of_support_finite`,
  `Papers.arxiv_2301_12600.derandBagging_bounded_of_unbounded`.
- `Papers.arxiv_2301_12600.clipInterval`, `Papers.arxiv_2301_12600.clippedGenericBagging`,
  `Papers.arxiv_2301_12600.clippedDerandBagging`,
  `Papers.arxiv_2301_12600.clippedDerandBagging_eq_normalized`,
  `Papers.arxiv_2301_12600.clippedGenericBagging_eq_normalized`,
  `Papers.arxiv_2301_12600.IsClippedDerandBaggingScaleAverageCaseStable`,
  `Papers.arxiv_2301_12600.clippedDerandBagging_isScaleAverageCaseStable`.
- `Papers.arxiv_2301_12600.supInfRange`,
  `Papers.arxiv_2301_12600.unboundedStdScale_le_supInfRange`,
  `Papers.arxiv_2301_12600.genericBagging_isBaggingScaleAverageCaseStable`,
  `Papers.arxiv_2301_12600.IsClippedBaggingScaleAverageCaseStable`,
  `Papers.arxiv_2301_12600.clippedGenericBagging_isScaleAverageCaseStable`.
- `Papers.arxiv_2301_12600.observedResponseInterval`,
  `Papers.arxiv_2301_12600.observedResponseInterval_fst_le_snd`,
  `Papers.arxiv_2301_12600.observedResponseInterval_loo_disagreement_le`,
  `Papers.arxiv_2301_12600.clippedDerandBagging_observedResponseInterval_stable`,
  `Papers.arxiv_2301_12600.clippedGenericBagging_observedResponseInterval_stable`.

## Source correspondence

- `src/body.tex` (`\label{sec-unbounded}`, `\label{eq:radius}`,
  `\label{thm:unbounded-general}`, finite-support range specialization,
  `\label{alg:bagging-clipped}`, `\label{eq:interval-stability}`, `\label{thm:unbounded}`,
  observed-response-range interval `I(D) = [\min_i Y_i, \max_i Y_i]`).
- `src/appendix.tex` (`\label{thm:unbounded-general}`,
  `\label{thm:unbounded}`, `\label{sec-finite-B-unbdd}`, `\label{thm:finite-B-unbdd}`,
  finite-`B` adaptively clipped bagging theorem).
-/

public section

namespace Papers.arxiv_2301_12600

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

attribute [local instance] listDiscreteMeasurableSpace

local instance instMeasurableSingletonClassListUnbounded {α : Type*} :
    MeasurableSingletonClass (List α) := ⟨fun _ ↦ trivial⟩

section SeedConcentrationAndScales

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Under `unitUniform`, almost every seed `ξ` lies in `Set.Icc 0 1`. -/
theorem unitUniform_ae_mem_Icc : ∀ᵐ ξ ∂unitUniform, ξ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff, unitUniform_def, TauCeti.Probability.uniformMeasure_apply,
    show {ξ : ℝ | ξ ∉ Set.Icc (0 : ℝ) 1} ∩ Set.Ioc (0 : ℝ) 1 = ∅ by
      ext ξ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and]; exact fun hnot h0 h1 ↦ hnot h0.le h1,
    measure_empty, mul_zero]

/-- Variance-based data-dependent scale `R^*(D, x) = 2 * √(Var_{r ~ Q}[E_ξ[A(D_r; ξ)(x)]])`. -/
noncomputable def unboundedStdScale (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) : ℝ :=
  2 * Real.sqrt (Var[fun r ↦ derandCondExp (A := A) (bagDataset D r) x; Q.toMeasure])

/-- Definitional equality for `unboundedStdScale`. -/
theorem unboundedStdScale_def (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    unboundedStdScale A Q D x =
      2 * Real.sqrt (Var[fun r ↦ derandCondExp (A := A) (bagDataset D r) x; Q.toMeasure]) := by
  unfold unboundedStdScale; rfl

/-- Nonnegativity of `unboundedStdScale`. -/
theorem unboundedStdScale_nonneg (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    0 ≤ unboundedStdScale A Q D x := by rw [unboundedStdScale_def]; positivity

/-- Empirical range `Range(D, x) = sup_{r ∈ supp Q} ŷ^{(r)} - inf_{r ∈ supp Q} ŷ^{(r)}`. -/
noncomputable def empRange (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) : ℝ :=
  sSup ((fun r : List (Fin n) ↦ derandCondExp (A := A) (bagDataset D r) x) '' Q.support) -
    sInf ((fun r : List (Fin n) ↦ derandCondExp (A := A) (bagDataset D r) x) '' Q.support)

/-- Definitional equality for `empRange`. -/
theorem empRange_def (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    empRange A Q D x =
      sSup ((fun r : List (Fin n) ↦ derandCondExp (A := A) (bagDataset D r) x) '' Q.support) -
        sInf ((fun r : List (Fin n) ↦ derandCondExp (A := A) (bagDataset D r) x) '' Q.support) := by
  unfold empRange; rfl

private lemma ae_mem_support_toMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q : PMF α) : ∀ᵐ r ∂Q.toMeasure, r ∈ Q.support := by
  rw [ae_iff, show {r : α | r ∉ Q.support} = Q.supportᶜ from rfl,
    Q.toMeasure_apply_eq_zero_iff Q.support_countable.measurableSet.compl]
  exact disjoint_compl_right

/-- Popoviciu bound `unboundedStdScale ≤ empRange` when bag expectations are bounded on
`Q.support`. -/
theorem unboundedStdScale_le_empRange (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (hBelow : BddBelow
      ((fun r : List (Fin n) ↦ derandCondExp (A := A) (bagDataset D r) x) '' Q.support))
    (hAbove : BddAbove
      ((fun r : List (Fin n) ↦ derandCondExp (A := A) (bagDataset D r) x) '' Q.support)) :
    unboundedStdScale A Q D x ≤ empRange A Q D x := by
  set y : List (Fin n) → ℝ := fun r ↦ derandCondExp (A := A) (bagDataset D r) x
  set S : Set ℝ := y '' Q.support
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := Q.support_nonempty.image y
  have hle := (csInf_le hBelow hs₀).trans (le_csSup hAbove hs₀)
  have hvar := variance_le_sq_of_bounded
    ((ae_mem_support_toMeasure Q).mono fun r hr ↦
      ⟨csInf_le hBelow ⟨r, hr, rfl⟩, le_csSup hAbove ⟨r, hr, rfl⟩⟩)
    (measurable_of_countable _).aemeasurable
  rw [unboundedStdScale_def, empRange_def]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar) zero_le_two).trans_eq
    (by rw [Real.sqrt_sq (by linarith)]; ring)

/-- Popoviciu bound `unboundedStdScale ≤ empRange` when `Q` has finite support: for any base
algorithm `A`, `empRange A Q D x` is finite without boundedness assumptions on `A`. -/
theorem unboundedStdScale_le_empRange_of_support_finite (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    {Q : PMF (List (Fin n))} (hfin : Q.support.Finite) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    unboundedStdScale A Q D x ≤ empRange A Q D x :=
  unboundedStdScale_le_empRange A Q D x (hfin.image _).bddBelow (hfin.image _).bddAbove

/-- For `[0, 1]`-bounded seed-measurable base algorithms, `empRange` is at most `1`. -/
theorem empRange_le_one {A : LearningAlg 𝒳 𝒴} (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) : empRange A Q D x ≤ 1 := by
  set S : Set ℝ := (fun r : List (Fin n) ↦ derandCondExp (A := A) (bagDataset D r) x) '' Q.support
  have hne : S.Nonempty := Q.support_nonempty.image _
  have : sSup S ≤ 1 := csSup_le hne
    (by rintro _ ⟨r, _, rfl⟩; exact (derandCondExp_mem_Icc hAb hAm (bagDataset D r) x).2)
  have : 0 ≤ sInf S := le_csInf hne
    (by rintro _ ⟨r, _, rfl⟩; exact (derandCondExp_mem_Icc hAb hAm (bagDataset D r) x).1)
  rw [empRange_def]; linarith

/-- For `[0, 1]`-bounded seed-measurable base algorithms, `unboundedStdScale ≤ 1`. -/
theorem unboundedStdScale_le_one {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    unboundedStdScale A Q D x ≤ 1 :=
  (unboundedStdScale_le_empRange A Q D x
    ⟨0, by rintro _ ⟨r, _, rfl⟩; exact (derandCondExp_mem_Icc hAb hAm (bagDataset D r) x).1⟩
    ⟨1, by rintro _ ⟨r, _, rfl⟩; exact (derandCondExp_mem_Icc hAb hAm (bagDataset D r) x).2⟩).trans
    (empRange_le_one hAb hAm Q D x)

end SeedConcentrationAndScales

section UnboundedDerandStability

variable {𝒳 : Type*} {𝒴 : Type*}

private lemma delta_nonneg_of_eps_delta {n : ℕ} {Q : PMF (List (Fin n))}
    (hQnd : IsNondegenerateResampling Q) {ε δ : ℝ}
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) : 0 ≤ δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hQnd.nat_pos
  have := div_pos hQnd.inclusionProb_pos (sub_pos.mpr hQnd.inclusionProb_lt_one)
  have := div_nonneg hQnd.negInclusionCov_nonneg (sq_nonneg (1 - inclusionProb Q))
  by_contra hlt
  linarith [mul_nonpos_of_nonpos_of_nonneg (not_le.mp hlt).le (sq_nonneg ε),
    show 0 < (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) by positivity]

/-- Fubini representation expressing `derandBagging` as the joint expectation
`E_{(r, ξ) ~ Q × Unif([0, 1])}[A(D_r; ξ)(x)]` when `(r, ξ) ↦ A(D_r; ξ)(x)` is integrable. -/
theorem derandBagging_eq_prod_integral {A : LearningAlg 𝒳 𝒴} {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (hInt : Integrable (fun p : List (Fin n) × ℝ ↦ A (bagDataset D p.1) p.2 x)
      (Q.toMeasure.prod unitUniform)) :
    derandBagging (A := A) Q D x =
      ∫ p : List (Fin n) × ℝ, A (bagDataset D p.1) p.2 x ∂(Q.toMeasure.prod unitUniform) := by
  have hInt_r : Integrable (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) Q.toMeasure := by
    simpa only [derandCondExp_def] using hInt.integral_prod_left
  rw [derandBagging_eq_integral A Q D x hInt_r, integral_prod _ hInt]; simp_rw [derandCondExp_def]

/-- Sum-of-squares `L^2` leave-one-out perturbation bound for derandomized bagging on
unbounded-output base algorithms with square-integrable bag predictions. -/
theorem derandBagging_l2_sum_le_unbounded {A : LearningAlg 𝒳 𝒴}
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) (hq : 0 ≤ negInclusionCov Q)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (hMemLp : MemLp (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) 2 Q.toMeasure) :
    ∑ i : Fin n, (derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x) ^ 2 ≤
      (unboundedStdScale A Q D x ^ 2 / 4) *
        (inclusionProb Q / (1 - inclusionProb Q) +
          negInclusionCov Q / (1 - inclusionProb Q) ^ 2) := by
  classical
  set p := inclusionProb Q; set q := negInclusionCov Q
  set y : List (Fin n) → ℝ := fun r ↦ derandCondExp (A := A) (bagDataset D r) x
  set ybar := derandBagging (A := A) Q D x
  set yloo : Fin n → ℝ := fun i ↦
    derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x
  set L : Fin n → ℝ := fun i ↦ |ybar - yloo i|
  set s : Fin n → ℝ := fun i ↦ if yloo i ≤ ybar then L i else -L i
  have hs_mul : ∀ i : Fin n, s i * (ybar - yloo i) = L i ^ 2 := fun i ↦ by
    dsimp only [s, L]; split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), sq]
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  have hs_sq : ∀ i : Fin n, s i ^ 2 = L i ^ 2 := fun i ↦ by dsimp only [s]; split_ifs <;> simp
  have hS_nn : 0 ≤ ∑ i : Fin n, L i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp_nn : 0 ≤ p := (inclusionProb_mem_Icc Q).1; have h1p : 0 < 1 - p := sub_pos.mpr hp
  have hvar_nn : 0 ≤ Var[y; Q.toMeasure] := variance_nonneg _ _
  have hR_sq : unboundedStdScale A Q D x ^ 2 / 4 = Var[y; Q.toMeasure] := by
    rw [unboundedStdScale_def, mul_pow, Real.sq_sqrt hvar_nn]; ring
  have hdrop_q :
      Var[y; Q.toMeasure] * ((p * (1 - p) + q) * ∑ i, s i ^ 2 - q * (∑ i, s i) ^ 2) ≤
        Var[y; Q.toMeasure] * ((p * (1 - p) + q) * ∑ i, s i ^ 2) :=
    mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg hq (sq_nonneg (∑ i : Fin n, s i))]) hvar_nn
  have hbound' : ∑ i : Fin n, L i ^ 2 ≤
      (1 - p)⁻¹ * Real.sqrt (Var[y; Q.toMeasure] * ((p * (1 - p) + q) * ∑ i, L i ^ 2)) := by
    refine ((Finset.sum_congr rfl fun i _ ↦ hs_mul i).symm.trans_le
      ((derandBagging_weighted_sum_le hQ hn hp D x hMemLp s).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdrop_q) (inv_nonneg.mpr h1p.le)))).trans_eq
      ?_
    dsimp only [p]; simp_rw [hs_sq]
  rw [Finset.sum_congr rfl fun i _ ↦ (sq_abs (ybar - yloo i)).symm, hR_sq]
  by_cases hS0 : ∑ i : Fin n, L i ^ 2 = 0
  · rw [hS0]
    exact mul_nonneg hvar_nn (add_nonneg (div_nonneg hp_nn h1p.le) (div_nonneg hq (sq_nonneg _)))
  · have hS_pos : 0 < ∑ i : Fin n, L i ^ 2 := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hsq := pow_le_pow_left₀ hS_nn hbound' 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hvar_nn
      (mul_nonneg (add_nonneg (mul_nonneg hp_nn h1p.le) hq) hS_nn)), sq] at hsq
    exact le_of_mul_le_mul_right (hsq.trans_eq (by field_simp [h1p.ne'])) hS_pos

/-- Data-dependent `(ε, δ, R^*)`-stability of derandomized bagging for unbounded-output base
algorithms with square-integrable bag expectations. -/
theorem derandBagging_isDerandBaggingScaleAverageCaseStable {A : LearningAlg 𝒳 𝒴}
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q)
    (hMemLp : ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      MemLp (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) 2 Q.toMeasure)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsDerandBaggingScaleAverageCaseStable A Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
      (unboundedStdScale A Q) ε δ := by
  have hn := hQnd.nat_pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have := div_pos hQnd.inclusionProb_pos (sub_pos.mpr hQnd.inclusionProb_lt_one)
  have := div_nonneg hQnd.negInclusionCov_nonneg (sq_nonneg (1 - inclusionProb Q))
  have hlhs_pos : 0 < (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) := by positivity
  have hδ_nn := delta_nonneg_of_eps_delta hQnd hcond
  have hε_pos : 0 < ε := lt_of_le_of_ne hε fun h0 ↦ by
    have hlt : 0 < δ * ε ^ 2 := lt_of_lt_of_le hlhs_pos hcond; simp [← h0] at hlt
  rw [isDerandBaggingScaleAverageCaseStable_iff]; intro D x
  set Q_prev := condResampling Q hQ hn hQnd.inclusionProb_lt_one
  set R := unboundedStdScale A Q D x
  have hR_nn : 0 ≤ R := unboundedStdScale_nonneg A Q D x
  by_cases hR0 : R = 0
  · have hdiff0 : ∀ i : Fin n, derandBagging (A := A) Q D x -
        derandBagging (A := A) Q_prev (looDataset D i) x = 0 := fun i ↦ by
      have hl2 := derandBagging_l2_sum_le_unbounded hQ hn hQnd.inclusionProb_lt_one
        hQnd.negInclusionCov_nonneg D x (hMemLp D x)
      rw [show unboundedStdScale A Q D x = 0 from hR0] at hl2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        zero_mul] at hl2
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        (le_antisymm hl2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) i (Finset.mem_univ i))
    simp_rw [hR0, mul_zero, hdiff0, abs_zero, lt_irrefl, ite_false, Finset.sum_const_zero,
      mul_zero]; exact hδ_nn
  · have hεR2_pos : 0 < (ε * R) ^ 2 := sq_pos_of_pos (mul_pos hε_pos (lt_of_le_of_ne hR_nn
      (Ne.symm hR0)))
    set K : ℝ := ∑ i : Fin n, (if ε * R < |derandBagging (A := A) Q D x -
      derandBagging (A := A) Q_prev (looDataset D i) x| then (1 : ℝ) else 0)
    have hmarkov : (ε * R) ^ 2 * K ≤ ∑ i : Fin n, (derandBagging (A := A) Q D x -
        derandBagging (A := A) Q_prev (looDataset D i) x) ^ 2 := by
      rw [show (ε * R) ^ 2 * K = ∑ i : Fin n, (if ε * R < |derandBagging (A := A) Q D x -
          derandBagging (A := A) Q_prev (looDataset D i) x| then (ε * R) ^ 2 else 0) by
        dsimp only [K]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
      exact Finset.sum_le_sum fun i _ ↦ by
        split_ifs with h
        exacts [(pow_le_pow_left₀ (mul_nonneg hε hR_nn) h.le 2).trans_eq (sq_abs _), sq_nonneg _]
    have hsum := hmarkov.trans (derandBagging_l2_sum_le_unbounded hQ hn
      hQnd.inclusionProb_lt_one hQnd.negInclusionCov_nonneg D x (hMemLp D x))
    refine le_of_mul_le_mul_right ?_ hεR2_pos
    exact (show ((n : ℝ)⁻¹ * K) * (ε * R) ^ 2 = (n : ℝ)⁻¹ * ((ε * R) ^ 2 * K) by ring).trans_le
      (((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hcond (sq_nonneg R)).trans_eq (by ring)))

/-- When `Q` has finite support, derandomized bagging is `(ε, δ, R^*)`-stable for every base
algorithm `A` without any integrability or boundedness assumption on `A`. -/
theorem derandBagging_isDerandBaggingScaleAverageCaseStable_of_support_finite
    {A : LearningAlg 𝒳 𝒴} {n : ℕ} {Q : PMF (List (Fin n))} (hfin : Q.support.Finite)
    (hQ : IsSymmetricResampling Q) (hQnd : IsNondegenerateResampling Q) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsDerandBaggingScaleAverageCaseStable A Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
      (unboundedStdScale A Q) ε δ := by
  refine derandBagging_isDerandBaggingScaleAverageCaseStable hQ hQnd (fun D x ↦ ?_) hε hcond
  obtain ⟨C, hC⟩ := (hfin.image fun r : List (Fin n) ↦
    ‖derandCondExp (A := A) (bagDataset D r) x‖).bddAbove
  exact MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable C
    ((ae_mem_support_toMeasure Q).mono fun r hr ↦ hC ⟨r, hr, rfl⟩)

/-- Monotonicity of `IsDerandBaggingScaleAverageCaseStable` in the scale function `R` when
`0 ≤ ε`. -/
theorem IsDerandBaggingScaleAverageCaseStable.mono_scale {A : LearningAlg 𝒳 𝒴}
    {n : ℕ} {Q_n : PMF (List (Fin n))} {Q_prev : PMF (List (Fin (n - 1)))}
    {R₁ R₂ : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ} {ε δ : ℝ} (hε : 0 ≤ ε)
    (h : IsDerandBaggingScaleAverageCaseStable A Q_n Q_prev R₁ ε δ)
    (hR : ∀ D x, R₁ D x ≤ R₂ D x) :
    IsDerandBaggingScaleAverageCaseStable A Q_n Q_prev R₂ ε δ := by
  rw [isDerandBaggingScaleAverageCaseStable_iff] at h ⊢; intro D x
  refine le_trans ?_ (h D x); gcongr with i _; split_ifs with h2 h1
  exacts [le_rfl, absurd ((mul_le_mul_of_nonneg_left (hR D x) hε).trans_lt h2) h1,
    zero_le_one, le_rfl]

/-- Recovery of `[0, 1]`-bounded derandomized bagging `(ε, δ)`-stability directly from the
unbounded `(ε, δ, R^*)` theorem via `unboundedStdScale ≤ empRange ≤ 1`. -/
theorem derandBagging_bounded_of_unbounded {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsDerandBaggingAverageCaseStable A Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) ε δ := by
  have hMemLp : ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      MemLp (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) 2 Q.toMeasure := fun D x ↦
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun r ↦ by
      have hr := derandCondExp_mem_Icc hAb hAm (bagDataset D r) x
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hr.1], hr.2⟩)
  have hOne := (derandBagging_isDerandBaggingScaleAverageCaseStable hQ hQnd hMemLp hε
    hcond).mono_scale (R₂ := fun _ _ ↦ (1 : ℝ)) hε (unboundedStdScale_le_one hAb hAm Q)
  rw [isDerandBaggingScaleAverageCaseStable_iff] at hOne
  rw [isDerandBaggingAverageCaseStable_iff]; intro D x; simpa only [mul_one] using hOne D x

end UnboundedDerandStability

section AdaptiveClipping

variable {𝒳 : Type*} {𝒴 : Type*}

private lemma lt_abs_affine_sub_iff {l c t y₁ y₂ : ℝ} (hc : 0 < c) :
    t * c < |l + c * y₁ - (l + c * y₂)| ↔ t < |y₁ - y₂| := by
  rw [show l + c * y₁ - (l + c * y₂) = c * (y₁ - y₂) by ring, abs_mul, abs_of_pos hc,
    mul_comm t c]
  exact mul_lt_mul_iff_right₀ hc

/-- Projection `Clip_I(y) = max I.1 (min y I.2)` of a real prediction `y` onto `[I.1, I.2]`. -/
def clipInterval (I : ℝ × ℝ) (y : ℝ) : ℝ := max I.1 (min y I.2)

/-- Definitional equality for `clipInterval`. -/
theorem clipInterval_def (I : ℝ × ℝ) (y : ℝ) : clipInterval I y = max I.1 (min y I.2) := by
  unfold clipInterval; rfl

/-- `clipInterval I y` lies in `Set.Icc I.1 I.2` whenever `I.1 ≤ I.2`. -/
theorem clipInterval_mem_Icc {I : ℝ × ℝ} (hI : I.1 ≤ I.2) (y : ℝ) :
    clipInterval I y ∈ Set.Icc I.1 I.2 := by
  rw [clipInterval_def]; exact ⟨le_max_left _ _, max_le hI (min_le_right _ _)⟩

@[simp] theorem clipInterval_eq_self {I : ℝ × ℝ} {y : ℝ} (hy : y ∈ Set.Icc I.1 I.2) :
    clipInterval I y = y := by rw [clipInterval_def, min_eq_left hy.2, max_eq_right hy.1]

@[simp] theorem clipInterval_same (c y : ℝ) : clipInterval (c, c) y = c := by
  rw [clipInterval_def, max_eq_left (min_le_right y c)]

/-- Measurability of `clipInterval I`. -/
theorem measurable_clipInterval (I : ℝ × ℝ) : Measurable (clipInterval I) := by
  rw [show clipInterval I = fun y ↦ max I.1 (min y I.2) from funext (clipInterval_def I)]
  exact measurable_const.max (measurable_id.min measurable_const)

/-- Adaptively clipped finite-`B` generic bagging `f̂_{B, I}(x)` on interval `I(D)`. -/
noncomputable def clippedGenericBagging (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q : PMF (List (Fin n))) (B : ℕ) (D : Fin n → 𝒳 × 𝒴)
    (ω : BaggingSample n B) (x : 𝒳) : ℝ :=
  let _ := Q
  (B : ℝ)⁻¹ * ∑ b : Fin B, clipInterval (I D) (A (bagDataset D (ω b).1) (ω b).2 x)

/-- Definitional equality for `clippedGenericBagging`. -/
theorem clippedGenericBagging_def (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q : PMF (List (Fin n))) (B : ℕ) (D : Fin n → 𝒳 × 𝒴) :
    clippedGenericBagging A I Q B D = fun ω x ↦
      (B : ℝ)⁻¹ * ∑ b : Fin B, clipInterval (I D) (A (bagDataset D (ω b).1) (ω b).2 x) := by
  unfold clippedGenericBagging; rfl

@[simp] theorem clippedGenericBagging_apply (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q : PMF (List (Fin n))) (B : ℕ) (D : Fin n → 𝒳 × 𝒴)
    (ω : BaggingSample n B) (x : 𝒳) :
    clippedGenericBagging A I Q B D ω x =
      (B : ℝ)⁻¹ * ∑ b : Fin B, clipInterval (I D) (A (bagDataset D (ω b).1) (ω b).2 x) := by
  unfold clippedGenericBagging; rfl

/-- Adaptively clipped derandomized bagging `f̂_{∞, I}(x)` on interval `I(D)`. -/
noncomputable def clippedDerandBagging (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) : ℝ :=
  derandBagging (A := fun D' ξ x' ↦ clipInterval (I D) (A D' ξ x')) Q D x

/-- Definitional equality for `clippedDerandBagging`. -/
theorem clippedDerandBagging_def (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    clippedDerandBagging A I Q D x =
      derandBagging (A := fun D' ξ x' ↦ clipInterval (I D) (A D' ξ x')) Q D x := by
  unfold clippedDerandBagging; rfl

@[simp] theorem clippedDerandBagging_apply (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    clippedDerandBagging A I Q D x = ∑' r : List (Fin n),
      (Q r).toReal * ∫ ξ, clipInterval (I D) (A (bagDataset D r) ξ x) ∂unitUniform := by
  rw [clippedDerandBagging_def, derandBagging_def]; simp_rw [derandCondExp_def]

/-- `[0, 1]`-normalized base algorithm `A^*` obtained by clipping to `I₀ = (l, u)` and rescaling
by `(u - l)⁻¹`. -/
noncomputable def normalizedClippedAlg (A : LearningAlg 𝒳 𝒴) (I₀ : ℝ × ℝ) : LearningAlg 𝒳 𝒴 :=
  fun D' ξ x ↦ (clipInterval I₀ (A D' ξ x) - I₀.1) / (I₀.2 - I₀.1)

/-- Definitional equality for `normalizedClippedAlg`. -/
theorem normalizedClippedAlg_def (A : LearningAlg 𝒳 𝒴) (I₀ : ℝ × ℝ)
    {k : ℕ} (D' : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳) :
    normalizedClippedAlg A I₀ D' ξ x = (clipInterval I₀ (A D' ξ x) - I₀.1) / (I₀.2 - I₀.1) := by
  unfold normalizedClippedAlg; rfl

/-- When `I₀.1 < I₀.2`, `normalizedClippedAlg A I₀` is `[0, 1]`-bounded. -/
theorem normalizedClippedAlg_isBoundedAlg (A : LearningAlg 𝒳 𝒴) {I₀ : ℝ × ℝ} (hI₀ : I₀.1 < I₀.2) :
    IsBoundedAlg (normalizedClippedAlg A I₀) := by
  rw [isBoundedAlg_iff]; intro k D' ξ x; rw [normalizedClippedAlg_def]
  have hmem := clipInterval_mem_Icc hI₀.le (A D' ξ x); have hlen := sub_pos.mpr hI₀
  exact ⟨div_nonneg (sub_nonneg.mpr hmem.1) hlen.le, (div_le_one hlen).mpr (by linarith [hmem.2])⟩

/-- Seed-measurability is preserved by `normalizedClippedAlg`. -/
theorem normalizedClippedAlg_isSeedMeasurable {A : LearningAlg 𝒳 𝒴} (hAm : IsSeedMeasurable A)
    (I₀ : ℝ × ℝ) : IsSeedMeasurable (normalizedClippedAlg A I₀) := by
  rw [isSeedMeasurable_iff] at hAm ⊢; intro k D' x; simp_rw [normalizedClippedAlg_def]
  exact (((measurable_clipInterval I₀).comp (hAm D' x)).sub measurable_const).div_const _

/-- Affine decomposition relating `clippedDerandBagging` on `I D' = I₀` (`I₀.1 < I₀.2`) to
`[0, 1]`-bounded `derandBagging` of `normalizedClippedAlg A I₀`. -/
theorem clippedDerandBagging_eq_normalized {A : LearningAlg 𝒳 𝒴} (hAm : IsSeedMeasurable A)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {I₀ : ℝ × ℝ} (hI₀ : I₀.1 < I₀.2)
    {m : ℕ} (Q' : PMF (List (Fin m))) (D' : Fin m → 𝒳 × 𝒴) (hID' : I D' = I₀) (x : 𝒳) :
    clippedDerandBagging A I Q' D' x =
      I₀.1 + (I₀.2 - I₀.1) * derandBagging (A := normalizedClippedAlg A I₀) Q' D' x := by
  have hlen : I₀.2 - I₀.1 ≠ 0 := (sub_pos.mpr hI₀).ne'
  have hAb_norm := normalizedClippedAlg_isBoundedAlg A hI₀
  have hAm_norm := normalizedClippedAlg_isSeedMeasurable hAm I₀
  have hInt_norm := integrable_derandCondExp hAb_norm hAm_norm Q' D' x
  have hSeed_eq : ∀ {k : ℕ} (D'' : Fin k → 𝒳 × 𝒴),
      derandCondExp (A := fun B ξ x' ↦ clipInterval I₀ (A B ξ x')) D'' x =
        I₀.1 + (I₀.2 - I₀.1) * derandCondExp (A := normalizedClippedAlg A I₀) D'' x := fun D'' ↦ by
    have hint := hAb_norm.integrable_seed hAm_norm D'' x
    rw [derandCondExp_def, derandCondExp_def, show (fun ξ ↦ clipInterval I₀ (A D'' ξ x)) =
        fun ξ ↦ I₀.1 + (I₀.2 - I₀.1) * normalizedClippedAlg A I₀ D'' ξ x by
      ext ξ; rw [normalizedClippedAlg_def]; field_simp [hlen]; ring]
    rw [integral_add (integrable_const I₀.1) (hint.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  have hInt_clip : Integrable
      (fun r ↦ derandCondExp (A := fun B ξ x' ↦ clipInterval I₀ (A B ξ x')) (bagDataset D' r) x)
      Q'.toMeasure := by
    simp_rw [hSeed_eq]; exact (integrable_const I₀.1).add (hInt_norm.const_mul _)
  rw [clippedDerandBagging_def, hID',
    derandBagging_eq_integral _ Q' D' x hInt_clip, derandBagging_eq_integral _ Q' D' x hInt_norm]
  simp_rw [hSeed_eq]
  rw [integral_add (integrable_const I₀.1) (hInt_norm.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul]

/-- Affine decomposition relating `clippedGenericBagging` on `I D' = I₀` (`I₀.1 < I₀.2`, `B ≥ 1`)
to `genericBagging` of `normalizedClippedAlg A I₀`. -/
theorem clippedGenericBagging_eq_normalized (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {I₀ : ℝ × ℝ} (hI₀ : I₀.1 < I₀.2)
    {m B : ℕ} (hB : 1 ≤ B) (Q' : PMF (List (Fin m))) (D' : Fin m → 𝒳 × 𝒴)
    (hID' : I D' = I₀) (ω : BaggingSample m B) (x : 𝒳) :
    clippedGenericBagging A I Q' B D' ω x =
      I₀.1 + (I₀.2 - I₀.1) * genericBagging (A := normalizedClippedAlg A I₀) Q' B D' ω x := by
  have hlen : I₀.2 - I₀.1 ≠ 0 := (sub_pos.mpr hI₀).ne'
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [clippedGenericBagging_apply, hID', genericBagging_apply]
  simp_rw [show ∀ b : Fin B, clipInterval I₀ (A (bagDataset D' (ω b).1) (ω b).2 x) =
      I₀.1 + (I₀.2 - I₀.1) * normalizedClippedAlg A I₀ (bagDataset D' (ω b).1) (ω b).2 x from
    fun b ↦ by rw [normalizedClippedAlg_def]; field_simp [hlen]; ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hBpos.ne']

/-- Data-dependent `(ε, δ, R)`-stability of derandomized adaptively clipped bagging. -/
def IsClippedDerandBaggingScaleAverageCaseStable (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳), (n : ℝ)⁻¹ * ∑ i : Fin n,
    (if ε * R D x < |clippedDerandBagging A I Q_n D x -
        clippedDerandBagging A I Q_prev (looDataset D i) x| then (1 : ℝ) else 0) ≤ δ

@[simp] theorem isClippedDerandBaggingScaleAverageCaseStable_iff (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) :
    IsClippedDerandBaggingScaleAverageCaseStable A I Q_n Q_prev R ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳), (n : ℝ)⁻¹ * ∑ i : Fin n,
        (if ε * R D x < |clippedDerandBagging A I Q_n D x -
            clippedDerandBagging A I Q_prev (looDataset D i) x| then (1 : ℝ) else 0) ≤ δ :=
  Iff.rfl

/-- Derandomized adaptively clipped bagging is `(ε, δ + δ_I, R)`-stable with scale
`R(D, x) = (I D).2 - (I D).1` whenever the interval rule `I` has leave-one-out disagreement
rate at most `δ_I`. -/
theorem clippedDerandBagging_isScaleAverageCaseStable {A : LearningAlg 𝒳 𝒴}
    (hAm : IsSeedMeasurable A) (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ)
    (hI_le : ∀ {k : ℕ} (D' : Fin k → 𝒳 × 𝒴), (I D').1 ≤ (I D').2)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {δ_I : ℝ}
    (hI_stab : ∀ (D : Fin n → 𝒳 × 𝒴),
      (n : ℝ)⁻¹ * ∑ i : Fin n, (if I D ≠ I (looDataset D i) then (1 : ℝ) else 0) ≤ δ_I)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsClippedDerandBaggingScaleAverageCaseStable A I Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
      (fun D _ ↦ (I D).2 - (I D).1) ε (δ + δ_I) := by
  classical
  have hδ_nn := delta_nonneg_of_eps_delta hQnd hcond
  set Q_prev := condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one
  rw [isClippedDerandBaggingScaleAverageCaseStable_iff]; intro D x; set I₀ := I D
  rcases lt_or_eq_of_le (hI_le D) with hI_lt | hI_eq
  · have hlen_pos : 0 < I₀.2 - I₀.1 := sub_pos.mpr hI_lt
    have hUpper := (isDerandBaggingAverageCaseStable_iff
      (normalizedClippedAlg A I₀) Q Q_prev ε δ).mp
      (derandBagging_isDerandBaggingAverageCaseStable
        (normalizedClippedAlg_isBoundedAlg A hI_lt)
        (normalizedClippedAlg_isSeedMeasurable hAm I₀) hQ hQnd hε hcond) D x
    have hterm : ∀ i : Fin n,
        (if ε * (I₀.2 - I₀.1) <
            |clippedDerandBagging A I Q D x - clippedDerandBagging A I Q_prev (looDataset D i) x|
          then (1 : ℝ) else 0) ≤
          (if ε < |derandBagging (A := normalizedClippedAlg A I₀) Q D x -
              derandBagging (A := normalizedClippedAlg A I₀) Q_prev (looDataset D i) x|
            then (1 : ℝ) else 0) +
          (if I D ≠ I (looDataset D i) then (1 : ℝ) else 0) := fun i ↦ by
      by_cases hEq : I D = I (looDataset D i)
      · have hiff : (ε * (I₀.2 - I₀.1) <
            |clippedDerandBagging A I Q D x - clippedDerandBagging A I Q_prev (looDataset D i) x|) ↔
            ε < |derandBagging (A := normalizedClippedAlg A I₀) Q D x -
              derandBagging (A := normalizedClippedAlg A I₀) Q_prev (looDataset D i) x| := by
          rw [clippedDerandBagging_eq_normalized hAm I hI_lt Q D rfl x,
            clippedDerandBagging_eq_normalized hAm I hI_lt Q_prev (looDataset D i) hEq.symm x]
          exact lt_abs_affine_sub_iff hlen_pos
        simp only [hEq, ne_eq, not_true_eq_false, ite_false, add_zero, hiff]; exact le_rfl
      · simp only [hEq, ne_eq, not_false_eq_true, ite_true]; split_ifs <;> linarith
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans ?_
    rw [Finset.sum_add_distrib, mul_add]; exact add_le_add hUpper (hI_stab D)
  · have hI₀_pair : I₀ = (I₀.1, I₀.1) := Prod.ext rfl hI_eq.symm
    have hconst : ∀ {m : ℕ} (Q' : PMF (List (Fin m))) (D' : Fin m → 𝒳 × 𝒴),
        I D' = I₀ → clippedDerandBagging A I Q' D' x = I₀.1 := fun Q' D' hID' ↦ by
      rw [clippedDerandBagging_apply, hID', hI₀_pair]
      simp_rw [clipInterval_same, integral_const, probReal_univ, one_smul, tsum_mul_right]
      rw [← ENNReal.tsum_toReal_eq (fun r ↦ Q'.apply_ne_top r), PMF.tsum_coe, ENNReal.toReal_one,
        one_mul]
    have hterm : ∀ i : Fin n,
        (if ε * (I₀.2 - I₀.1) <
            |clippedDerandBagging A I Q D x - clippedDerandBagging A I Q_prev (looDataset D i) x|
          then (1 : ℝ) else 0) ≤
          (if I D ≠ I (looDataset D i) then (1 : ℝ) else 0) := fun i ↦ by
      by_cases hEq : I D = I (looDataset D i)
      · rw [hconst Q D rfl, hconst Q_prev (looDataset D i) hEq.symm,
          show I₀.2 - I₀.1 = 0 by dsimp only [I₀]; linarith]; simp [hEq]
      · simp only [hEq, ne_eq, not_false_eq_true, ite_true]; split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans ((hI_stab D).trans (by linarith))

end AdaptiveClipping

section FiniteBUnbounded

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Global bag-and-seed prediction range
`R̄(D, x) = sup_{r, ξ ∈ [0, 1]} A(D_r; ξ)(x) - inf_{r, ξ ∈ [0, 1]} A(D_r; ξ)(x)`. -/
noncomputable def supInfRange (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) : ℝ :=
  sSup ((fun p : List (Fin n) × {ξ : ℝ // ξ ∈ Set.Icc (0 : ℝ) 1} ↦
      A (bagDataset D p.1) p.2.1 x) '' Set.univ) -
    sInf ((fun p : List (Fin n) × {ξ : ℝ // ξ ∈ Set.Icc (0 : ℝ) 1} ↦
      A (bagDataset D p.1) p.2.1 x) '' Set.univ)

/-- Definitional equality for `supInfRange`. -/
theorem supInfRange_def (A : LearningAlg 𝒳 𝒴) {n : ℕ} (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    supInfRange A D x =
      sSup ((fun p : List (Fin n) × {ξ : ℝ // ξ ∈ Set.Icc (0 : ℝ) 1} ↦
          A (bagDataset D p.1) p.2.1 x) '' Set.univ) -
        sInf ((fun p : List (Fin n) × {ξ : ℝ // ξ ∈ Set.Icc (0 : ℝ) 1} ↦
          A (bagDataset D p.1) p.2.1 x) '' Set.univ) := by unfold supInfRange; rfl

/-- Tight `[sInf S, sSup S]` enclosure and nonnegativity of `supInfRange` under boundedness on
`List (Fin n) × [0, 1]`. -/
theorem mem_Icc_sInf_sSup_supInfRange {A : LearningAlg 𝒳 𝒴} {n : ℕ}
    {D : Fin n → 𝒳 × 𝒴} {x : 𝒳} {a b : ℝ}
    (hBdd : ∀ (r : List (Fin n)), ∀ ξ ∈ Set.Icc (0 : ℝ) 1, A (bagDataset D r) ξ x ∈ Set.Icc a b) :
    let S := (fun p : List (Fin n) × {ξ : ℝ // ξ ∈ Set.Icc (0 : ℝ) 1} ↦
      A (bagDataset D p.1) p.2.1 x) '' Set.univ
    (∀ (r : List (Fin n)), ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      A (bagDataset D r) ξ x ∈ Set.Icc (sInf S) (sSup S)) ∧ 0 ≤ supInfRange A D x := by
  intro S
  have hBelow : BddBelow S := ⟨a, by rintro _ ⟨⟨r, ξ, hξ⟩, -, rfl⟩; exact (hBdd r ξ hξ).1⟩
  have hAbove : BddAbove S := ⟨b, by rintro _ ⟨⟨r, ξ, hξ⟩, -, rfl⟩; exact (hBdd r ξ hξ).2⟩
  have hmem : ∀ (r : List (Fin n)), ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      A (bagDataset D r) ξ x ∈ Set.Icc (sInf S) (sSup S) := fun r ξ hξ ↦
    ⟨csInf_le hBelow ⟨(r, ⟨ξ, hξ⟩), Set.mem_univ _, rfl⟩,
      le_csSup hAbove ⟨(r, ⟨ξ, hξ⟩), Set.mem_univ _, rfl⟩⟩
  have h0 := hmem [] 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨hmem, by rw [supInfRange_def]; linarith [h0.1, h0.2]⟩

private lemma derandCondExp_mem_Icc_of_ae {A : LearningAlg 𝒳 𝒴} (hAm : IsSeedMeasurable A)
    {k : ℕ} (D' : Fin k → 𝒳 × 𝒴) (x : 𝒳) {a b : ℝ}
    (hBdd : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, A D' ξ x ∈ Set.Icc a b) :
    derandCondExp (A := A) D' x ∈ Set.Icc a b := by
  have hae : ∀ᵐ ξ ∂unitUniform, A D' ξ x ∈ Set.Icc a b := unitUniform_ae_mem_Icc.mono hBdd
  have hint := Integrable.of_mem_Icc a b ((isSeedMeasurable_iff A).mp hAm D' x).aemeasurable hae
  rw [derandCondExp_def]; exact
    ⟨(by simp : a = ∫ _ξ, a ∂unitUniform).trans_le
      (integral_mono_ae (integrable_const a) hint (hae.mono fun _ h ↦ h.1)),
     (integral_mono_ae hint (integrable_const b) (hae.mono fun _ h ↦ h.2)).trans_eq (by simp)⟩

/-- Comparison `unboundedStdScale A Q D x ≤ supInfRange A D x` under boundedness on `[0, 1]`. -/
theorem unboundedStdScale_le_supInfRange {A : LearningAlg 𝒳 𝒴} (hAm : IsSeedMeasurable A)
    {n : ℕ} (Q : PMF (List (Fin n))) {D : Fin n → 𝒳 × 𝒴} {x : 𝒳} {a b : ℝ}
    (hBdd : ∀ (r : List (Fin n)), ∀ ξ ∈ Set.Icc (0 : ℝ) 1, A (bagDataset D r) ξ x ∈ Set.Icc a b) :
    unboundedStdScale A Q D x ≤ supInfRange A D x := by
  set S := (fun p : List (Fin n) × {ξ : ℝ // ξ ∈ Set.Icc (0 : ℝ) 1} ↦
    A (bagDataset D p.1) p.2.1 x) '' Set.univ
  obtain ⟨hmem, _⟩ := mem_Icc_sInf_sSup_supInfRange hBdd
  have hcond_mem : ∀ r : List (Fin n),
      derandCondExp (A := A) (bagDataset D r) x ∈ Set.Icc (sInf S) (sSup S) :=
    fun r ↦ derandCondExp_mem_Icc_of_ae hAm (bagDataset D r) x (hmem r)
  set Sq := (fun r : List (Fin n) ↦ derandCondExp (A := A) (bagDataset D r) x) '' Q.support
  have hne : Sq.Nonempty := Q.support_nonempty.image _
  have : sSup Sq ≤ sSup S := csSup_le hne (by rintro _ ⟨r, _, rfl⟩; exact (hcond_mem r).2)
  have : sInf S ≤ sInf Sq := le_csInf hne (by rintro _ ⟨r, _, rfl⟩; exact (hcond_mem r).1)
  exact (unboundedStdScale_le_empRange A Q D x
    ⟨sInf S, by rintro _ ⟨r, _, rfl⟩; exact (hcond_mem r).1⟩
    ⟨sSup S, by rintro _ ⟨r, _, rfl⟩; exact (hcond_mem r).2⟩).trans
    (by rw [empRange_def, supInfRange_def]; linarith)

private lemma bagDataset_liftLooBag_eq {n : ℕ} (A : LearningAlg 𝒳 𝒴)
    (D : Fin n → 𝒳 × 𝒴) (i : Fin n) (r' : List (Fin (n - 1))) (ξ : ℝ) (x : 𝒳) :
    A (bagDataset (looDataset D i) r') ξ x = A (bagDataset D (liftLooBag i r')) ξ x := by
  have hlen : (liftLooBag i r').length = r'.length := by rw [liftLooBag_def, List.length_map]
  have hfun : ∀ m (hm : m = r'.length) (f : Fin m → 𝒳 × 𝒴)
      (hf : ∀ j : Fin m, f j = D (looIndex i r'[j.1])),
      A (bagDataset (looDataset D i) r') ξ x = A f ξ x := by
    rintro m rfl f hf; congr 1; ext j <;> simp [hf j, bagDataset_apply, looDataset_apply]
  refine hfun (liftLooBag i r').length hlen (bagDataset D (liftLooBag i r')) fun j ↦ ?_
  rw [bagDataset_apply]; simp only [liftLooBag_def]; congr 1
  exact List.getElem_map (f := looIndex i) (l := r') (i := j.1)

private lemma baggingMeasure_ae_snd_mem_Icc {m B : ℕ} (Q' : PMF (List (Fin m))) :
    ∀ᵐ ω : BaggingSample m B ∂(baggingMeasure Q' B),
      ∀ b : Fin B, (ω b).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro b; rw [baggingMeasure_def]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin B ↦ Q'.toMeasure.prod unitUniform) b).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := Q'.toMeasure) (ν := unitUniform)).ae
      unitUniform_ae_mem_Icc)

private lemma memLp_derandCondExp_of_bdd {A : LearningAlg 𝒳 𝒴} (hAm : IsSeedMeasurable A)
    {n : ℕ} (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) {a b : ℝ}
    (hab : ∀ (r : List (Fin n)), ∀ ξ ∈ Set.Icc (0 : ℝ) 1, A (bagDataset D r) ξ x ∈ Set.Icc a b) :
    MemLp (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) 2 Q.toMeasure :=
  MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (max |a| |b|)
    (ae_of_all _ fun r ↦ by
      have hm := derandCondExp_mem_Icc_of_ae hAm (bagDataset D r) x (hab r)
      rw [Real.norm_eq_abs, abs_le]; exact
        ⟨(neg_le.mp ((abs_neg a ▸ le_abs_self (-a)).trans (le_max_left |a| |b|))).trans hm.1,
         hm.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩)

private lemma derandBagging_eq_normalized_of_bdd {A : LearningAlg 𝒳 𝒴} (hAm : IsSeedMeasurable A)
    {l u : ℝ} (hlu : l < u) {m : ℕ} (Q' : PMF (List (Fin m))) (D' : Fin m → 𝒳 × 𝒴) (x : 𝒳)
    (hInt_A : Integrable (fun r ↦ derandCondExp (A := A) (bagDataset D' r) x) Q'.toMeasure)
    (hSub : ∀ r : List (Fin m), ∀ ξ ∈ Set.Icc (0 : ℝ) 1, A (bagDataset D' r) ξ x ∈ Set.Icc l u) :
    derandBagging (A := A) Q' D' x =
      l + (u - l) * derandBagging (A := normalizedClippedAlg A (l, u)) Q' D' x := by
  have hlen : u - l ≠ 0 := (sub_pos.mpr hlu).ne'
  have hAb_n := normalizedClippedAlg_isBoundedAlg A (I₀ := (l, u)) hlu
  have hAm_n := normalizedClippedAlg_isSeedMeasurable hAm (l, u)
  have hint_n := integrable_derandCondExp hAb_n hAm_n Q' D' x
  have hcond : ∀ r : List (Fin m), derandCondExp (A := A) (bagDataset D' r) x =
      l + (u - l) * derandCondExp (A := normalizedClippedAlg A (l, u)) (bagDataset D' r) x :=
    fun r ↦ by
      have hs := hAb_n.integrable_seed hAm_n (bagDataset D' r) x
      rw [derandCondExp_def, show l + (u - l) *
          derandCondExp (A := normalizedClippedAlg A (l, u)) (bagDataset D' r) x =
          ∫ ξ, l + (u - l) * normalizedClippedAlg A (l, u) (bagDataset D' r) ξ x ∂unitUniform by
        rw [integral_add (integrable_const l) (hs.const_mul _), integral_const, probReal_univ,
          one_smul, integral_const_mul, derandCondExp_def]]
      refine integral_congr_ae (unitUniform_ae_mem_Icc.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [normalizedClippedAlg_def, clipInterval_eq_self (I := (l, u)) (hSub r ξ hξ)]
      field_simp [hlen]; ring
  rw [derandBagging_eq_integral A Q' D' x hInt_A, derandBagging_eq_integral _ Q' D' x hint_n]
  simp_rw [hcond]; rw [integral_add (integrable_const l) (hint_n.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul]

private lemma genericBagging_eq_normalized_of_bdd (A : LearningAlg 𝒳 𝒴) {l u : ℝ} (hlu : l < u)
    {m B : ℕ} (hB : 1 ≤ B) (Q' : PMF (List (Fin m))) (D' : Fin m → 𝒳 × 𝒴) (x : 𝒳)
    (hSub : ∀ r : List (Fin m), ∀ ξ ∈ Set.Icc (0 : ℝ) 1, A (bagDataset D' r) ξ x ∈ Set.Icc l u)
    (ω' : BaggingSample m B) (hω' : ∀ b' : Fin B, (ω' b').2 ∈ Set.Icc (0 : ℝ) 1) :
    genericBagging (A := A) Q' B D' ω' x =
      l + (u - l) * genericBagging (A := normalizedClippedAlg A (l, u)) Q' B D' ω' x := by
  have hlen : u - l ≠ 0 := (sub_pos.mpr hlu).ne'
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [genericBagging_apply, genericBagging_apply]
  simp_rw [show ∀ b' : Fin B, A (bagDataset D' (ω' b').1) (ω' b').2 x =
      l + (u - l) * normalizedClippedAlg A (l, u) (bagDataset D' (ω' b').1) (ω' b').2 x from
    fun b' ↦ by
      rw [normalizedClippedAlg_def, clipInterval_eq_self (I := (l, u))
        (hSub (ω' b').1 (ω' b').2 (hω' b'))]; field_simp [hlen]; ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hBpos.ne']

/-- Finite-`B` data-dependent `(ε + √(2 / B * log(4 / δ')), δ + δ', R̄)`-stability of generic
bagging on base algorithms whose predictions on `(bagDataset D r, ξ)` with `ξ ∈ [0, 1]` are
bounded for each `(D, x)`. -/
theorem genericBagging_isBaggingScaleAverageCaseStable {A : LearningAlg 𝒳 𝒴}
    (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {B : ℕ} (hB : 1 ≤ B)
    (hBdd : ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      ∃ a b : ℝ, ∀ (r : List (Fin n)), ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        A (bagDataset D r) ξ x ∈ Set.Icc a b)
    {ε δ δ' : ℝ} (hε : 0 ≤ ε) (hδ' : 0 < δ')
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsBaggingScaleAverageCaseStable A Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B (supInfRange A)
      (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) (δ + δ') := by
  have hn := hQnd.nat_pos; have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  set Q_prev := condResampling Q hQ hn hQnd.inclusionProb_lt_one
  have hMemLp : ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      MemLp (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) 2 Q.toMeasure := fun D x ↦ by
    obtain ⟨a, b, hab⟩ := hBdd D x; exact memLp_derandCondExp_of_bdd hAm Q D x hab
  have hDerandSupInf : IsDerandBaggingScaleAverageCaseStable A Q Q_prev (supInfRange A) ε δ :=
    (derandBagging_isDerandBaggingScaleAverageCaseStable hQ hQnd hMemLp hε hcond).mono_scale hε
      fun D x ↦ by obtain ⟨a, b, hab⟩ := hBdd D x; exact unboundedStdScale_le_supInfRange hAm Q hab
  rw [isBaggingScaleAverageCaseStable_iff]; intro D₀ x₀
  obtain ⟨a, b, hab⟩ := hBdd D₀ x₀
  obtain ⟨hmem_S, hRbar_nn⟩ := mem_Icc_sInf_sSup_supInfRange hab
  set S := (fun p : List (Fin n) × {ξ : ℝ // ξ ∈ Set.Icc (0 : ℝ) 1} ↦
    A (bagDataset D₀ p.1) p.2.1 x₀) '' Set.univ
  set l := sInf S; set u := sSup S; set Rbar := supInfRange A D₀ x₀
  have hRbar_eq : Rbar = u - l := supInfRange_def A D₀ x₀
  have hmem_loo : ∀ (i : Fin n) (r' : List (Fin (n - 1))), ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      A (bagDataset (looDataset D₀ i) r') ξ x₀ ∈ Set.Icc l u :=
    fun i r' ξ hξ ↦ (bagDataset_liftLooBag_eq A D₀ i r' ξ x₀).symm ▸
      hmem_S (liftLooBag i r') ξ hξ
  set μP := (baggingMeasure Q B).prod (baggingMeasure Q_prev B)
  have haeP : ∀ᵐ ω : BaggingSample n B × BaggingSample (n - 1) B ∂μP,
      (∀ b' : Fin B, (ω.1 b').2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ b' : Fin B, (ω.2 b').2 ∈ Set.Icc (0 : ℝ) 1) :=
    (Measure.quasiMeasurePreserving_fst.ae (baggingMeasure_ae_snd_mem_Icc (B := B) Q)).and
      (Measure.quasiMeasurePreserving_snd.ae (baggingMeasure_ae_snd_mem_Icc (B := B) Q_prev))
  rcases lt_or_eq_of_le hRbar_nn with hR_pos | hR_zero
  · have hlu : l < u := by linarith [hRbar_eq]
    set A_norm : LearningAlg 𝒳 𝒴 := normalizedClippedAlg A (l, u)
    have hAb_norm := normalizedClippedAlg_isBoundedAlg A (I₀ := (l, u)) hlu
    have hAm_norm := normalizedClippedAlg_isSeedMeasurable hAm (l, u)
    have hbag_D := derandBagging_eq_normalized_of_bdd hAm hlu Q D₀ x₀
      ((hMemLp D₀ x₀).integrable one_le_two) hmem_S
    have hbag_loo : ∀ i : Fin n, derandBagging (A := A) Q_prev (looDataset D₀ i) x₀ =
        l + (u - l) * derandBagging (A := A_norm) Q_prev (looDataset D₀ i) x₀ := fun i ↦
      derandBagging_eq_normalized_of_bdd hAm hlu Q_prev (looDataset D₀ i) x₀
        (integrable_condResampling_of_integrable hQ hn hQnd.inclusionProb_lt_one i
          ((hMemLp D₀ x₀).integrable one_le_two)
          (fun r' ↦ (derandCondExp_bagDataset_liftLooBag A D₀ i r' x₀).symm))
        (hmem_loo i)
    have hDerand_norm : IsDerandBaggingAverageCaseStable A_norm Q Q_prev ε δ := by
      rw [isDerandBaggingAverageCaseStable_iff]; intro D' x'
      by_cases hDx : D' = D₀ ∧ x' = x₀
      · rw [hDx.1, hDx.2]
        refine le_trans ?_ ((isDerandBaggingScaleAverageCaseStable_iff A Q Q_prev
          (supInfRange A) ε δ).mp hDerandSupInf D₀ x₀)
        gcongr with i _
        have hiff : (ε < |derandBagging (A := A_norm) Q D₀ x₀ -
            derandBagging (A := A_norm) Q_prev (looDataset D₀ i) x₀|) ↔
            (ε * Rbar < |derandBagging (A := A) Q D₀ x₀ -
              derandBagging (A := A) Q_prev (looDataset D₀ i) x₀|) := by
          rw [hbag_D, hbag_loo i, hRbar_eq]; exact (lt_abs_affine_sub_iff (sub_pos.mpr hlu)).symm
        split_ifs with hlt hlt'
        exacts [le_rfl, absurd (hiff.mp hlt) hlt', zero_le_one, le_rfl]
      · exact (isDerandBaggingAverageCaseStable_iff A_norm Q Q_prev ε δ).mp
          (derandBagging_isDerandBaggingAverageCaseStable hAb_norm hAm_norm hQ hQnd hε hcond) D' x'
    have hLift := (isBaggingAverageCaseStable_iff A_norm Q Q_prev B
      (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) (δ + δ')).mp
      (genericBagging_isBaggingAverageCaseStable_of_derand hAb_norm hAm_norm hB Q Q_prev
        hδ' hDerand_norm) D₀ x₀
    have hcongr : ∀ i : Fin n,
        μP.real {ω : BaggingSample n B × BaggingSample (n - 1) B |
          (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) * Rbar <
            |genericBagging (A := A) Q B D₀ ω.1 x₀ -
              genericBagging (A := A) Q_prev B (looDataset D₀ i) ω.2 x₀|} =
        μP.real {ω : BaggingSample n B × BaggingSample (n - 1) B |
          ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ')) <
            |genericBagging (A := A_norm) Q B D₀ ω.1 x₀ -
              genericBagging (A := A_norm) Q_prev B (looDataset D₀ i) ω.2 x₀|} := fun i ↦ by
      refine measureReal_congr ?_; filter_upwards [haeP] with ω ⟨hω₁, hω₂⟩
      rw [genericBagging_eq_normalized_of_bdd A hlu hB Q D₀ x₀ hmem_S ω.1 hω₁,
        genericBagging_eq_normalized_of_bdd A hlu hB Q_prev (looDataset D₀ i) x₀
          (hmem_loo i) ω.2 hω₂, hRbar_eq]
      exact lt_abs_affine_sub_iff (sub_pos.mpr hlu)
    simp_rw [hcongr]; exact hLift
  · have hδ_nn := delta_nonneg_of_eps_delta hQnd hcond
    have hlu_eq : l = u := by linarith [hRbar_eq]
    have hgen_l : ∀ {m : ℕ} (Q' : PMF (List (Fin m))) (D' : Fin m → 𝒳 × 𝒴)
        (hSub : ∀ r' (ξ : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 → A (bagDataset D' r') ξ x₀ ∈ Set.Icc l u)
        (ω' : BaggingSample m B), (∀ b' : Fin B, (ω' b').2 ∈ Set.Icc (0 : ℝ) 1) →
        genericBagging (A := A) Q' B D' ω' x₀ = l := fun Q' D' hSub ω' hω' ↦ by
      rw [genericBagging_apply]
      simp_rw [show ∀ b' : Fin B, A (bagDataset D' (ω' b').1) (ω' b').2 x₀ = l from fun b' ↦ by
        have hm := hSub (ω' b').1 (ω' b').2 (hω' b'); linarith [hm.1, hm.2, hlu_eq],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hBpos.ne']
    have hzero_term : ∀ i : Fin n,
        μP.real {ω : BaggingSample n B × BaggingSample (n - 1) B |
          (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) * Rbar <
            |genericBagging (A := A) Q B D₀ ω.1 x₀ -
              genericBagging (A := A) Q_prev B (looDataset D₀ i) ω.2 x₀|} = 0 := fun i ↦ by
      rw [← measureReal_empty (μ := μP)]; refine measureReal_congr ?_
      filter_upwards [haeP] with ω ⟨hω₁, hω₂⟩
      rw [Set.mem_empty_iff_false, iff_false, not_lt, ← hR_zero, mul_zero,
        hgen_l Q D₀ hmem_S ω.1 hω₁, hgen_l Q_prev (looDataset D₀ i) (hmem_loo i) ω.2 hω₂,
        sub_self, abs_zero]
    simp_rw [hzero_term, Finset.sum_const_zero, mul_zero]; linarith [hδ'.le]

/-- Data-dependent `(ε, δ, R)`-stability of finite-`B` adaptively clipped generic bagging. -/
def IsClippedBaggingScaleAverageCaseStable (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳), (n : ℝ)⁻¹ * ∑ i : Fin n,
    ((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)).real
      {ω : BaggingSample n B × BaggingSample (n - 1) B |
        ε * R D x < |clippedGenericBagging A I Q_n B D ω.1 x -
          clippedGenericBagging A I Q_prev B (looDataset D i) ω.2 x|} ≤ δ

@[simp] theorem isClippedBaggingScaleAverageCaseStable_iff (A : LearningAlg 𝒳 𝒴)
    (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (B : ℕ) (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) :
    IsClippedBaggingScaleAverageCaseStable A I Q_n Q_prev B R ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳), (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)).real
          {ω : BaggingSample n B × BaggingSample (n - 1) B |
            ε * R D x < |clippedGenericBagging A I Q_n B D ω.1 x -
              clippedGenericBagging A I Q_prev B (looDataset D i) ω.2 x|} ≤ δ :=
  Iff.rfl

/-- Finite-`B` adaptively clipped bagging is
`(ε + √(2 / B * log(4 / δ')), δ_I + δ + δ', R)`-stable with scale `R(D, x) = (I D).2 - (I D).1`
whenever `B ≥ 1` and the interval rule `I` has leave-one-out disagreement rate at most `δ_I`. -/
theorem clippedGenericBagging_isScaleAverageCaseStable {A : LearningAlg 𝒳 𝒴}
    (hAm : IsSeedMeasurable A) (I : ∀ {k : ℕ}, (Fin k → 𝒳 × 𝒴) → ℝ × ℝ)
    (hI_le : ∀ {k : ℕ} (D' : Fin k → 𝒳 × 𝒴), (I D').1 ≤ (I D').2)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {B : ℕ} (hB : 1 ≤ B) {δ_I : ℝ}
    (hI_stab : ∀ (D : Fin n → 𝒳 × 𝒴),
      (n : ℝ)⁻¹ * ∑ i : Fin n, (if I D ≠ I (looDataset D i) then (1 : ℝ) else 0) ≤ δ_I)
    {ε δ δ' : ℝ} (hε : 0 ≤ ε) (hδ' : 0 < δ')
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsClippedBaggingScaleAverageCaseStable A I Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
      (fun D _ ↦ (I D).2 - (I D).1)
      (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) (δ_I + δ + δ') := by
  classical
  have hδ_nn := delta_nonneg_of_eps_delta hQnd hcond
  set Q_prev := condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one
  set μP := (baggingMeasure Q B).prod (baggingMeasure Q_prev B)
  set ε' := ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))
  rw [isClippedBaggingScaleAverageCaseStable_iff]; intro D x; set I₀ := I D
  rcases lt_or_eq_of_le (hI_le D) with hI_lt | hI_eq
  · have hlen_pos : 0 < I₀.2 - I₀.1 := sub_pos.mpr hI_lt
    have hUpperRand := (isBaggingAverageCaseStable_iff
      (normalizedClippedAlg A I₀) Q Q_prev B ε' (δ + δ')).mp
      (genericBagging_isBaggingAverageCaseStable
        (normalizedClippedAlg_isBoundedAlg A hI_lt)
        (normalizedClippedAlg_isSeedMeasurable hAm I₀) hQ hQnd hB hε hδ' hcond) D x
    have hterm : ∀ i : Fin n,
        μP.real {ω : BaggingSample n B × BaggingSample (n - 1) B |
          ε' * (I₀.2 - I₀.1) < |clippedGenericBagging A I Q B D ω.1 x -
            clippedGenericBagging A I Q_prev B (looDataset D i) ω.2 x|} ≤
          (if I D ≠ I (looDataset D i) then (1 : ℝ) else 0) +
            μP.real {ω : BaggingSample n B × BaggingSample (n - 1) B |
              ε' < |genericBagging (A := normalizedClippedAlg A I₀) Q B D ω.1 x -
                genericBagging (A := normalizedClippedAlg A I₀) Q_prev B
                  (looDataset D i) ω.2 x|} := fun i ↦ by
      by_cases hEq : I D = I (looDataset D i)
      · have hset : {ω : BaggingSample n B × BaggingSample (n - 1) B |
            ε' * (I₀.2 - I₀.1) < |clippedGenericBagging A I Q B D ω.1 x -
              clippedGenericBagging A I Q_prev B (looDataset D i) ω.2 x|} =
            {ω : BaggingSample n B × BaggingSample (n - 1) B |
              ε' < |genericBagging (A := normalizedClippedAlg A I₀) Q B D ω.1 x -
                genericBagging (A := normalizedClippedAlg A I₀) Q_prev B
                  (looDataset D i) ω.2 x|} := by
          ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
            clippedGenericBagging_eq_normalized A I hI_lt hB Q D rfl ω.1 x,
            clippedGenericBagging_eq_normalized A I hI_lt hB Q_prev (looDataset D i)
              hEq.symm ω.2 x]
          exact lt_abs_affine_sub_iff hlen_pos
        simp only [hEq, ne_eq, not_true_eq_false, ite_false, zero_add, hset, le_rfl]
      · simp only [hEq, ne_eq, not_false_eq_true, ite_true]
        linarith [measureReal_le_one (μ := μP) (s := {ω | ε' * (I₀.2 - I₀.1) <
            |clippedGenericBagging A I Q B D ω.1 x -
              clippedGenericBagging A I Q_prev B (looDataset D i) ω.2 x|}),
          measureReal_nonneg (μ := μP) (s := {ω | ε' <
            |genericBagging (A := normalizedClippedAlg A I₀) Q B D ω.1 x -
              genericBagging (A := normalizedClippedAlg A I₀) Q_prev B (looDataset D i) ω.2 x|})]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans ?_
    rw [Finset.sum_add_distrib, mul_add]
    exact (add_le_add (hI_stab D) hUpperRand).trans_eq (by ring)
  · have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    have hI₀_pair : I₀ = (I₀.1, I₀.1) := Prod.ext rfl hI_eq.symm
    have hconst : ∀ {m : ℕ} (Q' : PMF (List (Fin m))) (D' : Fin m → 𝒳 × 𝒴)
        (ω' : BaggingSample m B), I D' = I₀ →
        clippedGenericBagging A I Q' B D' ω' x = I₀.1 := fun Q' D' ω' hID' ↦ by
      rw [clippedGenericBagging_apply, hID', hI₀_pair]
      simp_rw [clipInterval_same, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hBpos.ne']
    have hterm : ∀ i : Fin n,
        μP.real {ω : BaggingSample n B × BaggingSample (n - 1) B |
          ε' * (I₀.2 - I₀.1) < |clippedGenericBagging A I Q B D ω.1 x -
            clippedGenericBagging A I Q_prev B (looDataset D i) ω.2 x|} ≤
          (if I D ≠ I (looDataset D i) then (1 : ℝ) else 0) := fun i ↦ by
      by_cases hEq : I D = I (looDataset D i)
      · have hempty : {ω : BaggingSample n B × BaggingSample (n - 1) B |
            ε' * (I₀.2 - I₀.1) < |clippedGenericBagging A I Q B D ω.1 x -
              clippedGenericBagging A I Q_prev B (looDataset D i) ω.2 x|} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          rw [hconst Q D ω.1 rfl, hconst Q_prev (looDataset D i) ω.2 hEq.symm,
            show I₀.2 - I₀.1 = 0 by dsimp only [I₀]; linarith]; simp
        rw [hempty, measureReal_empty]; simp [hEq]
      · simp only [hEq, ne_eq, not_false_eq_true, ite_true]; exact measureReal_le_one
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
      ((hI_stab D).trans (by linarith [hδ'.le]))

end FiniteBUnbounded

section ObservedResponseRange

variable {𝒳 : Type*}

/-- Observed-response-range interval rule `I(D) = [min_i Y_i, max_i Y_i]` on real-valued responses
(`(0, 0)` on the empty dataset `k = 0`). -/
noncomputable def observedResponseInterval {k : ℕ} (D' : Fin k → 𝒳 × ℝ) : ℝ × ℝ :=
  if hk : 0 < k then
    (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ (D' j).2),
     Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ (D' j).2))
  else (0, 0)

/-- Definitional equality for `observedResponseInterval`. -/
theorem observedResponseInterval_def {k : ℕ} (D' : Fin k → 𝒳 × ℝ) :
    observedResponseInterval D' =
      if hk : 0 < k then
        (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ (D' j).2),
         Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ (D' j).2))
      else (0, 0) := by
  unfold observedResponseInterval; rfl

/-- The endpoints of `observedResponseInterval D'` satisfy `(I D').1 ≤ (I D').2`. -/
theorem observedResponseInterval_fst_le_snd {k : ℕ} (D' : Fin k → 𝒳 × ℝ) :
    (observedResponseInterval D').1 ≤ (observedResponseInterval D').2 := by
  rw [observedResponseInterval_def]
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte]
    exact (Finset.inf'_le (fun j ↦ (D' j).2) (Finset.mem_univ (⟨0, hk⟩ : Fin k))).trans
      (Finset.le_sup' (fun j ↦ (D' j).2) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  · simp only [hk, ↓reduceDIte, le_rfl]

/-- For `2 ≤ n`, the leave-one-out disagreement rate of `observedResponseInterval` is at most
`2 / n`: only indices achieving `min_i Y_i` or `max_i Y_i` can alter `[min_i Y_i, max_i Y_i]`. -/
theorem observedResponseInterval_loo_disagreement_le {n : ℕ} (hn : 2 ≤ n) (D : Fin n → 𝒳 × ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      (if observedResponseInterval D ≠ observedResponseInterval (looDataset D i)
        then (1 : ℝ) else 0) ≤ 2 / (n : ℝ) := by
  classical
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n - 1 := by omega
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  let hne1 : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
  obtain ⟨i_min, -, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin n ↦ (D j).2)
  obtain ⟨i_max, -, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ (D j).2)
  have heq_of_not_mem : ∀ i : Fin n, i ∉ ({i_min, i_max} : Finset (Fin n)) →
      observedResponseInterval D = observedResponseInterval (looDataset D i) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [observedResponseInterval_def, observedResponseInterval_def]
    simp only [hn0, hn1, ↓reduceDIte, Prod.mk.injEq, looDataset_apply]
    refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · exact Finset.le_inf' hne1 _ fun j _ ↦
        Finset.inf'_le (fun k ↦ (D k).2) (Finset.mem_univ (looIndex i j))
    · have hj := Finset.inf'_le (fun j ↦ (D (looIndex i j)).2)
        (Finset.mem_univ (looIndexInv i i_min (Ne.symm hi.1)))
      rw [looIndex_looIndexInv, ← hmin] at hj
      exact hj
    · have hj := Finset.le_sup' (fun j ↦ (D (looIndex i j)).2)
        (Finset.mem_univ (looIndexInv i i_max (Ne.symm hi.2)))
      rw [looIndex_looIndexInv, ← hmax] at hj
      exact hj
    · exact Finset.sup'_le hne1 _ fun j _ ↦
        Finset.le_sup' (fun k ↦ (D k).2) (Finset.mem_univ (looIndex i j))
  have hsub : (Finset.univ.filter fun i : Fin n ↦
      observedResponseInterval D ≠ observedResponseInterval (looDataset D i)) ⊆
      ({i_min, i_max} : Finset (Fin n)) := fun i hi ↦ by
    by_contra hnot
    exact (Finset.mem_filter.mp hi).2 (heq_of_not_mem i hnot)
  have hcard : ((Finset.univ.filter fun i : Fin n ↦
      observedResponseInterval D ≠ observedResponseInterval (looDataset D i)).card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Derandomized adaptively clipped bagging with `observedResponseInterval`
(`I(D) = [min_i Y_i, max_i Y_i]`) is `(ε, δ + 2 / n, R)`-stable for `2 ≤ n`. -/
theorem clippedDerandBagging_observedResponseInterval_stable {A : LearningAlg 𝒳 ℝ}
    (hAm : IsSeedMeasurable A) {n : ℕ} (hn : 2 ≤ n) {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (hQnd : IsNondegenerateResampling Q)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsClippedDerandBaggingScaleAverageCaseStable A observedResponseInterval Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
      (fun D _ ↦ (observedResponseInterval D).2 - (observedResponseInterval D).1)
      ε (δ + 2 / (n : ℝ)) :=
  clippedDerandBagging_isScaleAverageCaseStable hAm observedResponseInterval
    observedResponseInterval_fst_le_snd hQ hQnd (observedResponseInterval_loo_disagreement_le hn)
    hε hcond

/-- Finite-`B` adaptively clipped bagging with `observedResponseInterval`
(`I(D) = [min_i Y_i, max_i Y_i]`) is `(ε + √(2 / B * log(4 / δ')), 2 / n + δ + δ', R)`-stable for
`2 ≤ n` and `1 ≤ B`. -/
theorem clippedGenericBagging_observedResponseInterval_stable {A : LearningAlg 𝒳 ℝ}
    (hAm : IsSeedMeasurable A) {n : ℕ} (hn : 2 ≤ n) {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (hQnd : IsNondegenerateResampling Q) {B : ℕ} (hB : 1 ≤ B)
    {ε δ δ' : ℝ} (hε : 0 ≤ ε) (hδ' : 0 < δ')
    (hcond : (1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsClippedBaggingScaleAverageCaseStable A observedResponseInterval Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
      (fun D _ ↦ (observedResponseInterval D).2 - (observedResponseInterval D).1)
      (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) (2 / (n : ℝ) + δ + δ') :=
  clippedGenericBagging_isScaleAverageCaseStable hAm observedResponseInterval
    observedResponseInterval_fst_le_snd hQ hQnd hB
    (observedResponseInterval_loo_disagreement_le hn) hε hδ' hcond

end ObservedResponseRange

end Papers.arxiv_2301_12600
