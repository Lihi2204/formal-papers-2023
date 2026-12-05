module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v1), https://arxiv.org/abs/2301.12685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2301_12685.MatrixMatrix
public import Papers.arxiv_2301_12685.MatrixVector

import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2301_12685.RandomCoefficients

/-!
# Sparsity Preservation and Per-Worker Computational Complexity Ratios

This module formalizes Section V-A,
Remark 4, and the analytical Section VI-B sparsity and communication-volume
comparisons of Anindya Bijoy Das, Aditya Ramamoorthy, David J.
Love, and Christopher G. Brinton, *"Distributed Matrix Computations with Low-weight Encodings"*
(`arXiv:2301.12685v1`), proved under standard Lean axioms.

## Main declarations

* `encodedEntryNonzeroProb`, `linearNonzeroProbApprox`, `encodedEntryNonzeroProb_eq_one_sub_prod`,
  `encodedEntryNonzeroProb_le_linearNonzeroProbApprox`,
  `prob_exists_ne_zero_eq_encodedEntryNonzeroProb`, `prob_linearComb_ne_zero_le`,
  `prob_randomLinearComb_ne_zero_eq_encodedEntryNonzeroProb`: exact non-zero entry probability
  `1 - (1 - η)^ω` and Bernoulli linear bound `ω * η`.
* `prob_encodedSubmatrixA_entry_ne_zero`, `prob_matMatEncodedA_entry_ne_zero`,
  `prob_matMatEncodedB_entry_ne_zero`, `sparsity_bernoulli_unitInterval_witness`: exact
  non-zero entry probabilities directly for `encodedSubmatrixA`, `matMatEncodedA`, and
  `matMatEncodedB`, together with a joint Bernoulli(`η`) × Uniform(`[0, 1]`) non-vacuity witness.
* `proposedWorkerComplexityFactor`, `denseToProposedComplexityRatio`, `classBasedParamC`,
  `classBasedMinWeightZeta`, `classBasedComplexityFactor`, `classBasedToProposedComplexityRatio`,
  `classBasedParamC_eq_one_add_natCeil`, `classBasedMinWeightZeta_eq_sub_natCeil`,
  `remark3_ratio_unbounded_fixed_s`, `example5_complexity_ratio`, `example6_complexity_ratios`,
  `example6_ratio_strictMono_even`, `remark4_matvec_kB_one_specialization`: Equations (4)--(5),
  Examples 5--6, Remarks 3--4, and Section VI-B expected transmitted non-zeros
  and `> 20%` communication reduction (`classBasedExpectedTransmittedNonzeros`,
  `section6_expected_transmitted_nonzeros_comparison`).

## Source correspondence

* `\label{sec:compcomplexity}`, `\label{eq:prob}` -> `encodedEntryNonzeroProb`,
  `linearNonzeroProbApprox`, `encodedEntryNonzeroProb_eq_one_sub_prod`,
  `encodedEntryNonzeroProb_nonneg`, `encodedEntryNonzeroProb_le_one`,
  `encodedEntryNonzeroProb_mono_weight`, `encodedEntryNonzeroProb_le_linearNonzeroProbApprox`,
  `prob_exists_ne_zero_eq_encodedEntryNonzeroProb`, `prob_linearComb_ne_zero_le`,
  `prob_randomLinearComb_ne_zero_eq_encodedEntryNonzeroProb`,
  `prob_encodedSubmatrixA_entry_ne_zero`, `prob_matMatEncodedA_entry_ne_zero`,
  `prob_matMatEncodedB_entry_ne_zero`, `sparsity_bernoulli_unitInterval_witness`,
  `example_prob_eta001_w6`, `example_prob_eta002_w4`.
* `\label{eq:ratio}`, Example 5, Remark 3, Example 6 -> `proposedWorkerComplexityFactor`,
  `denseToProposedComplexityRatio`, `one_lt_denseToProposedComplexityRatio`, `classBasedParamC`,
  `classBasedParamC_eq_one_add_natCeil`, `classBasedMinWeightZeta`,
  `classBasedMinWeightZeta_eq_sub_natCeil`, `classBasedComplexityFactor`,
  `classBasedToProposedComplexityRatio`, `classBasedComplexityFactor_div_proposed_eq`,
  `classBasedToProposedComplexityRatio_mono_zeta`, `example5_complexity_ratio`,
  `classBasedParamC_eq_two_of_le`, `classBasedMinWeightZeta_eq_div_add_one`,
  `classBasedMinWeightZeta_mono`, `exists_le_classBasedMinWeightZeta`,
  `remark3_ratio_unbounded_fixed_s`, `remark3_valid_scheme_ratio_unbounded`,
  `example6_complexity_ratios`, `example6_zeta_even`,
  `one_lt_example6_ratio_even`, `example6_ratio_strictMono_even`.
* `\label{rem:mv}` (Remark 4) -> `proposedMatVecComplexityFactor`,
  `classBasedMatVecComplexityFactor`,
  `classBasedMatVecComplexityFactor_lt_proposedMatVecComplexityFactor`,
  `proposedMatVecComplexityFactor_lt_one`, `remark4_matvec_kB_one_specialization`.
* `\label{sec:numexp_matmat}` (Section VI-B) -> `section6_matmat_complexity_ratio`,
  `proposedExpectedTransmittedNonzeros`, `classBasedExpectedTransmittedNonzeros`,
  `section6_expected_transmitted_nonzeros_comparison`.

## Formalization Notes

None. In Example 6, `1.25`, `1.43`, and `1.60` for
`k_A = k_B ∈ {8, 10, 12}` (`s = 5, ω_A = 3, ω_B = 2`) are rounded values of `260 / 207`, `10 / 7`,
and `238 / 149`.
-/

public section

namespace Papers.arxiv_2301_12685

open MeasureTheory
open scoped BigOperators ENNReal

/-! ### Section V-A: Sparsity Preservation and Equation (4) -/

/-- Exact probability `1 - (1 - η) ^ ω` that at least one of `ω` independent entries is non-zero. -/
def encodedEntryNonzeroProb (ω : ℕ) (η : ℝ) : ℝ := 1 - (1 - η) ^ ω

/-- Definitional expansion of `encodedEntryNonzeroProb`. -/
theorem encodedEntryNonzeroProb_def (ω : ℕ) (η : ℝ) :
    encodedEntryNonzeroProb ω η = 1 - (1 - η) ^ ω := by rfl

/-- First-order linear approximation `ω * η` to the weight-`ω` non-zero entry probability. -/
def linearNonzeroProbApprox (ω : ℕ) (η : ℝ) : ℝ := (ω : ℝ) * η

/-- Definitional expansion of `linearNonzeroProbApprox`. -/
theorem linearNonzeroProbApprox_def (ω : ℕ) (η : ℝ) : linearNonzeroProbApprox ω η = (ω : ℝ) * η :=
  by rfl

/-- At weight `0`, `encodedEntryNonzeroProb 0 η = 0`. -/
@[simp, grind =] theorem encodedEntryNonzeroProb_zero (η : ℝ) : encodedEntryNonzeroProb 0 η = 0 :=
  by simp [encodedEntryNonzeroProb]

/-- At weight `1`, `encodedEntryNonzeroProb 1 η = η`. -/
@[simp, grind =] theorem encodedEntryNonzeroProb_one (η : ℝ) : encodedEntryNonzeroProb 1 η = η :=
  by simp [encodedEntryNonzeroProb]

/-- At weight `0`, `linearNonzeroProbApprox 0 η = 0`. -/
@[simp, grind =] theorem linearNonzeroProbApprox_zero (η : ℝ) : linearNonzeroProbApprox 0 η = 0 :=
  by simp [linearNonzeroProbApprox]

/-- At weight `1`, `linearNonzeroProbApprox 1 η = η`. -/
@[simp, grind =] theorem linearNonzeroProbApprox_one (η : ℝ) : linearNonzeroProbApprox 1 η = η :=
  by simp [linearNonzeroProbApprox]

/-- Product representation `1 - ∏_{i=0}^{ω-1} (1 - η) = encodedEntryNonzeroProb ω η`. -/
theorem encodedEntryNonzeroProb_eq_one_sub_prod (ω : ℕ) (η : ℝ) :
    1 - ∏ _i ∈ Finset.range ω, (1 - η) = encodedEntryNonzeroProb ω η := by
  simp [encodedEntryNonzeroProb]

/-- For `0 ≤ η ≤ 1`, `encodedEntryNonzeroProb ω η` is non-negative. -/
theorem encodedEntryNonzeroProb_nonneg {ω : ℕ} {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    0 ≤ encodedEntryNonzeroProb ω η := by
  rw [encodedEntryNonzeroProb_def, sub_nonneg]; exact pow_le_one₀ (by linarith) (by linarith)

/-- For `η ≤ 1`, `encodedEntryNonzeroProb ω η` is at most `1`. -/
theorem encodedEntryNonzeroProb_le_one {ω : ℕ} {η : ℝ} (hη₁ : η ≤ 1) :
    encodedEntryNonzeroProb ω η ≤ 1 := by
  linarith [pow_nonneg (a := 1 - η) (by linarith) ω, encodedEntryNonzeroProb_def ω η]

/-- Monotonicity of `encodedEntryNonzeroProb ω η` in the encoding weight `ω` for `0 ≤ η ≤ 1`. -/
theorem encodedEntryNonzeroProb_mono_weight {ω₁ ω₂ : ℕ} {η : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (hω : ω₁ ≤ ω₂) :
    encodedEntryNonzeroProb ω₁ η ≤ encodedEntryNonzeroProb ω₂ η := by
  rw [encodedEntryNonzeroProb_def, encodedEntryNonzeroProb_def]
  linarith [pow_le_pow_of_le_one (a := 1 - η) (by linarith) (by linarith) hω]

private lemma one_sub_mul_le_one_sub_pow (ω : ℕ) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    1 - (ω : ℝ) * η ≤ (1 - η) ^ ω := by
  induction ω with
  | zero => simp
  | succ k ih =>
    push_cast; rw [pow_succ]
    have h1 := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - η by linarith)
    have h2 : 0 ≤ (k : ℝ) * η * η := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hη₀) hη₀
    linarith

/-- Bernoulli upper bound: for `0 ≤ η ≤ 1`, `1 - (1 - η) ^ ω` never exceeds `ω * η`. -/
theorem encodedEntryNonzeroProb_le_linearNonzeroProbApprox {ω : ℕ} {η : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    encodedEntryNonzeroProb ω η ≤ linearNonzeroProbApprox ω η := by
  rw [encodedEntryNonzeroProb_def, linearNonzeroProbApprox_def]
  linarith [one_sub_mul_le_one_sub_pow ω hη₀ hη₁]

/-- For `ω` mutually independent real random variables `A_entry : Fin ω → Ω → ℝ` on `(Ω, ℙ)` each
having non-zero probability `η`, the probability that at least one `A_entry i` is non-zero equals
`encodedEntryNonzeroProb ω η = 1 - (1 - η) ^ ω`. -/
theorem prob_exists_ne_zero_eq_encodedEntryNonzeroProb {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ] {ω : ℕ}
    {A_entry : Fin ω → Ω → ℝ} (hmeas : ∀ i : Fin ω, Measurable (A_entry i))
    (hindep : ProbabilityTheory.iIndepFun A_entry ℙ) {η : ℝ}
    (hη : ∀ i : Fin ω, (ℙ {x : Ω | A_entry i x ≠ 0}).toReal = η) :
    (ℙ {x : Ω | ∃ i : Fin ω, A_entry i x ≠ 0}).toReal = encodedEntryNonzeroProb ω η := by
  let Z : Fin ω → Set Ω := fun i ↦ A_entry i ⁻¹' ({0} : Set ℝ)
  have hZ_meas : ∀ i : Fin ω, MeasurableSet (Z i) :=
    fun i ↦ hmeas i (measurableSet_singleton (0 : ℝ))
  have hZ_prob : ∀ i : Fin ω, (ℙ (Z i)).toReal = 1 - η := fun i ↦ by
    have hne := hη i
    have hc : {x : Ω | A_entry i x ≠ 0} = (Z i)ᶜ := by ext x; simp [Z]
    rw [hc, prob_compl_eq_one_sub (hZ_meas i),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hne
    linarith
  have hset : {x : Ω | ∃ i : Fin ω, A_entry i x ≠ 0} = (⋂ i : Fin ω, Z i)ᶜ := by ext x; simp [Z]
  have hinter : ℙ (⋂ i : Fin ω, Z i) = ∏ i : Fin ω, ℙ (Z i) :=
    hindep.meas_iInter fun i ↦ ⟨{0}, measurableSet_singleton (0 : ℝ), rfl⟩
  rw [hset, prob_compl_eq_one_sub (MeasurableSet.iInter hZ_meas),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hinter,
    ENNReal.toReal_prod]
  simp_rw [hZ_prob]; simp [encodedEntryNonzeroProb]

/-- For deterministic scalar coefficients `r : Fin ω → ℝ` and mutually independent real random
variables `A_entry : Fin ω → Ω → ℝ` with non-zero probability `η`, the probability that
`∑ i, r i * A_entry i x ≠ 0` is at most `encodedEntryNonzeroProb ω η`. -/
theorem prob_linearComb_ne_zero_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ] {ω : ℕ}
    {A_entry : Fin ω → Ω → ℝ} (hmeas : ∀ i : Fin ω, Measurable (A_entry i))
    (hindep : ProbabilityTheory.iIndepFun A_entry ℙ) {η : ℝ}
    (hη : ∀ i : Fin ω, (ℙ {x : Ω | A_entry i x ≠ 0}).toReal = η) (r : Fin ω → ℝ) :
    (ℙ {x : Ω | ∑ i : Fin ω, r i * A_entry i x ≠ 0}).toReal ≤ encodedEntryNonzeroProb ω η := by
  rw [← prob_exists_ne_zero_eq_encodedEntryNonzeroProb ℙ hmeas hindep hη]
  refine ENNReal.toReal_mono (measure_ne_top ℙ _) (measure_mono fun x hx ↦ ?_)
  by_contra hall
  have hall' : ∀ i : Fin ω, A_entry i x = 0 := by simpa using hall
  exact hx (Finset.sum_eq_zero fun i _ ↦ by simp [hall' i])

private lemma prob_prod_slice_sum_mul_ne_zero {Ω σ ι : Type*} [MeasurableSpace Ω] [Fintype σ]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {ω : ℕ} (S : Finset ι) (hS : S.card = ω) (f : ι → Ω → ℝ)
    (hmeas : ∀ j : ι, Measurable (f j))
    (hindep : ProbabilityTheory.iIndepFun f ℙ) {η : ℝ}
    (hη : ∀ j : ι, (ℙ {x : Ω | f j x ≠ 0}).toReal = η)
    (idx : ι → σ) (hidx : Function.Injective idx) (μ : σ → MeasureTheory.Measure ℝ)
    [∀ s, MeasureTheory.IsProbabilityMeasure (μ s)]
    [∀ s, MeasureTheory.NullSingletonClass (μ s)] :
    (((MeasureTheory.Measure.pi μ).prod ℙ)
      {p : (σ → ℝ) × Ω | ∑ j ∈ S, p.1 (idx j) * f j p.2 ≠ 0}).toReal =
      encodedEntryNonzeroProb ω η := by
  classical
  let SetS : Set ((σ → ℝ) × Ω) := {p | ∑ j ∈ S, p.1 (idx j) * f j p.2 ≠ 0}
  let E : Set Ω := {x : Ω | ∃ j ∈ S, f j x ≠ 0}
  have hφ_meas : Measurable (fun p : (σ → ℝ) × Ω ↦ ∑ j ∈ S, p.1 (idx j) * f j p.2) :=
    Finset.measurable_sum S fun j _ ↦
      ((measurable_pi_apply (idx j)).comp measurable_fst).mul ((hmeas j).comp measurable_snd)
  have hS_meas : MeasurableSet SetS := by
    have hc : SetS = ((fun p : (σ → ℝ) × Ω ↦ ∑ j ∈ S, p.1 (idx j) * f j p.2) ⁻¹'
        ({0} : Set ℝ))ᶜ := by ext p; simp [SetS]
    exact hc ▸ (hφ_meas (measurableSet_singleton (0 : ℝ))).compl
  have hE_meas : MeasurableSet E := by
    have hc : E = (⋂ j ∈ S, f j ⁻¹' ({0} : Set ℝ))ᶜ := by ext x; simp [E]
    exact hc ▸ (MeasurableSet.biInter S.countable_toSet fun j _ ↦
      hmeas j (measurableSet_singleton (0 : ℝ))).compl
  have hsum_eq : ∀ (r : σ → ℝ) (x : Ω), (∑ j ∈ S, r (idx j) * f j x) =
      ∑ s : σ, r s * (if hs : ∃ j ∈ S, idx j = s then f hs.choose x else 0) := by
    intro r x
    rw [← Finset.sum_subset (Finset.subset_univ (S.image idx))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hidx h)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs with hs
      · rw [hidx hs.choose_spec.2]
      · exact absurd ⟨j, hj, rfl⟩ hs
    · intro s _ hs_not
      split_ifs with hs
      · exact absurd (Finset.mem_image.mpr hs) hs_not
      · simp
  have hslice : ∀ x : Ω, (Measure.pi μ) ((fun r : σ → ℝ ↦ (r, x)) ⁻¹' SetS) =
      E.indicator (1 : Ω → ℝ≥0∞) x := fun x ↦ by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      obtain ⟨j₀, hj₀, hfj₀⟩ := hx
      let a : σ → ℝ := fun s ↦ if hs : ∃ j ∈ S, idx j = s then f hs.choose x else 0
      have ha : ∃ s : σ, a s ≠ 0 := by
        refine ⟨idx j₀, ?_⟩
        dsimp only [a]; split_ifs with hs
        · rw [hidx hs.choose_spec.2]; exact hfj₀
        · exact absurd ⟨j₀, hj₀, rfl⟩ hs
      have hpre : (fun r : σ → ℝ ↦ (r, x)) ⁻¹' SetS = {r : σ → ℝ | ∑ s : σ, r s * a s ≠ 0} := by
        ext r; simp only [SetS, Set.mem_preimage, Set.mem_ofPred_eq, a]; rw [hsum_eq]
      rw [hpre]
      exact measure_pi_sum_mul_ne_zero_of_exists_ne_zero ha μ
    · rw [Set.indicator_of_notMem hx]
      have hempty : (fun r : σ → ℝ ↦ (r, x)) ⁻¹' SetS = ∅ := by
        ext r; simp only [SetS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_not]
        have hall : ∀ j ∈ S, f j x = 0 := by simpa [E] using hx
        exact Finset.sum_eq_zero fun j hj ↦ by simp [hall j hj]
      rw [hempty, measure_empty]
  have hprod : ((Measure.pi μ).prod ℙ) SetS = ℙ E := by
    rw [Measure.prod_apply_symm hS_meas]; simp_rw [hslice]; exact lintegral_indicator_one hE_meas
  change (((Measure.pi μ).prod ℙ) SetS).toReal = encodedEntryNonzeroProb ω η
  rw [hprod]
  let eqS : Fin ω ≃ S := (S.equivFin.trans (finCongr hS)).symm
  let g : Fin ω → ι := fun k ↦ (eqS k).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp eqS.injective
  have hE_eq : E = {x : Ω | ∃ k : Fin ω, f (g k) x ≠ 0} := by
    ext x; simp only [E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, hfj⟩; refine ⟨eqS.symm ⟨j, hj⟩, ?_⟩; simp [g, hfj]
    · rintro ⟨k, hfk⟩; exact ⟨(eqS k).1, (eqS k).2, hfk⟩
  rw [hE_eq]
  exact prob_exists_ne_zero_eq_encodedEntryNonzeroProb ℙ (fun k ↦ hmeas (g k))
    (hindep.precomp hg_inj) (fun k ↦ hη (g k))

/-- When linear-combination coefficients `r : Fin ω → ℝ` are drawn independently from atomless
probability distributions `μ i` on `ℝ` and `A_entry : Fin ω → Ω → ℝ` are mutually independent on
`(Ω, ℙ)` with individual non-zero probability `η`, the joint probability that
`∑ i, r i * A_entry i x ≠ 0` equals `encodedEntryNonzeroProb ω η = 1 - (1 - η) ^ ω` exactly. -/
theorem prob_randomLinearComb_ne_zero_eq_encodedEntryNonzeroProb {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ] {ω : ℕ}
    {A_entry : Fin ω → Ω → ℝ} (hmeas : ∀ i : Fin ω, Measurable (A_entry i))
    (hindep : ProbabilityTheory.iIndepFun A_entry ℙ) {η : ℝ}
    (hη : ∀ i : Fin ω, (ℙ {x : Ω | A_entry i x ≠ 0}).toReal = η)
    (μ : Fin ω → MeasureTheory.Measure ℝ) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)] :
    (((MeasureTheory.Measure.pi μ).prod ℙ)
      {p : (Fin ω → ℝ) × Ω | ∑ i : Fin ω, p.1 i * A_entry i p.2 ≠ 0}).toReal =
      encodedEntryNonzeroProb ω η := by
  simpa using prob_prod_slice_sum_mul_ne_zero ℙ (Finset.univ : Finset (Fin ω))
    (Fintype.card_fin ω) A_entry hmeas hindep hη id Function.injective_id μ

/-- Direct Equation (4) law for `encodedSubmatrixA` in Algorithm 1: when
block matrices `A : Fin k_A → Ω → Matrix (Fin t) (Fin r_A) ℝ` have mutually independent entries at
`(row, col)` with non-zero probability `η` and encoding matrix entries `r : Fin (k_A + s) × Fin k_A
→ ℝ` are drawn independently from atomless distributions `μ`, entry `(row, col)` of worker `i`'s
encoded submatrix is non-zero with exact probability `encodedEntryNonzeroProb (matVecWeight s k_A)
η`. -/
theorem prob_encodedSubmatrixA_entry_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {k_A s t r_A : ℕ} [NeZero k_A] (A : Fin k_A → Ω → Matrix (Fin t) (Fin r_A) ℝ)
    (i : Fin (k_A + s)) (row : Fin t) (col : Fin r_A)
    (hmeas : ∀ q : Fin k_A, Measurable (fun x : Ω ↦ A q x row col))
    (hindep : ProbabilityTheory.iIndepFun (fun q : Fin k_A ↦ fun x : Ω ↦ A q x row col) ℙ)
    {η : ℝ} (hη : ∀ q : Fin k_A, (ℙ {x : Ω | A q x row col ≠ 0}).toReal = η)
    (μ : Fin (k_A + s) × Fin k_A → MeasureTheory.Measure ℝ)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
    [∀ p, MeasureTheory.NullSingletonClass (μ p)] :
    (((MeasureTheory.Measure.pi μ).prod ℙ)
      {p : (Fin (k_A + s) × Fin k_A → ℝ) × Ω |
        encodedSubmatrixA (fun q ↦ A q p.2)
          (Matrix.of fun w q ↦ p.1 (w, q)) i row col ≠ 0}).toReal =
      encodedEntryNonzeroProb (matVecWeight s k_A) η := by
  have hset :
      {p : (Fin (k_A + s) × Fin k_A → ℝ) × Ω |
        encodedSubmatrixA (fun q ↦ A q p.2) (Matrix.of fun w q ↦ p.1 (w, q)) i row col ≠ 0} =
      {p : (Fin (k_A + s) × Fin k_A → ℝ) × Ω |
        ∑ q ∈ matVecWorkerSupport k_A s i, p.1 (i, q) * A q p.2 row col ≠ 0} := by
    ext p; simp [encodedSubmatrixA_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hset]
  exact prob_prod_slice_sum_mul_ne_zero ℙ (matVecWorkerSupport k_A s i)
    (card_matVecWorkerSupport k_A s i) (fun q x ↦ A q x row col) hmeas hindep hη (fun q ↦ (i, q))
    (fun q₁ q₂ h ↦ (Prod.ext_iff.mp h).2) μ

/-- Direct Equation (4) law for `matMatEncodedA` in Algorithm 2: when
`ω_A ≤ k_A`, entry `(row, col)` of worker `w`'s encoded `A`-submatrix is non-zero with exact
probability `encodedEntryNonzeroProb ω_A η`. -/
theorem prob_matMatEncodedA_entry_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {k_A k_B s ω_A t r_A : ℕ} [NeZero k_A] (hωA : ω_A ≤ k_A)
    (A : Fin k_A → Ω → Matrix (Fin t) (Fin r_A) ℝ)
    (w : Fin (k_A * k_B + s)) (row : Fin t) (col : Fin r_A)
    (hmeas : ∀ u : Fin k_A, Measurable (fun x : Ω ↦ A u x row col))
    (hindep : ProbabilityTheory.iIndepFun (fun u : Fin k_A ↦ fun x : Ω ↦ A u x row col) ℙ)
    {η : ℝ} (hη : ∀ u : Fin k_A, (ℙ {x : Ω | A u x row col ≠ 0}).toReal = η)
    (μA : Fin (k_A * k_B + s) × Fin k_A → MeasureTheory.Measure ℝ)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μA p)]
    [∀ p, MeasureTheory.NullSingletonClass (μA p)] :
    (((MeasureTheory.Measure.pi μA).prod ℙ)
      {p : (Fin (k_A * k_B + s) × Fin k_A → ℝ) × Ω |
        matMatEncodedA k_A k_B s ω_A (fun u ↦ A u p.2)
          (Matrix.of fun w' u ↦ p.1 (w', u)) w row col ≠ 0}).toReal =
      encodedEntryNonzeroProb ω_A η := by
  have hset :
      {p : (Fin (k_A * k_B + s) × Fin k_A → ℝ) × Ω |
        matMatEncodedA k_A k_B s ω_A (fun u ↦ A u p.2)
          (Matrix.of fun w' u ↦ p.1 (w', u)) w row col ≠ 0} =
      {p : (Fin (k_A * k_B + s) × Fin k_A → ℝ) × Ω |
        ∑ u ∈ matMatSupportA k_A k_B s ω_A w, p.1 (w, u) * A u p.2 row col ≠ 0} := by
    ext p; simp [matMatEncodedA_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hset]
  exact prob_prod_slice_sum_mul_ne_zero ℙ (matMatSupportA k_A k_B s ω_A w)
    (by rw [card_matMatSupportA, Nat.min_eq_left hωA]) (fun u x ↦ A u x row col) hmeas hindep hη
    (fun u ↦ (w, u)) (fun u₁ u₂ h ↦ (Prod.ext_iff.mp h).2) μA

/-- Direct Equation (4) law for `matMatEncodedB` in Algorithm 2: when
`ω_B ≤ k_B`, entry `(row, col)` of worker `w`'s encoded `B`-submatrix is non-zero with exact
probability `encodedEntryNonzeroProb ω_B η`. -/
theorem prob_matMatEncodedB_entry_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ℙ]
    {k_A k_B s ω_B t w_B : ℕ} [NeZero k_B] (hωB : ω_B ≤ k_B)
    (B : Fin k_B → Ω → Matrix (Fin t) (Fin w_B) ℝ)
    (w : Fin (k_A * k_B + s)) (row : Fin t) (col : Fin w_B)
    (hmeas : ∀ v : Fin k_B, Measurable (fun x : Ω ↦ B v x row col))
    (hindep : ProbabilityTheory.iIndepFun (fun v : Fin k_B ↦ fun x : Ω ↦ B v x row col) ℙ)
    {η : ℝ} (hη : ∀ v : Fin k_B, (ℙ {x : Ω | B v x row col ≠ 0}).toReal = η)
    (μB : Fin (k_A * k_B + s) × Fin k_B → MeasureTheory.Measure ℝ)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μB p)]
    [∀ p, MeasureTheory.NullSingletonClass (μB p)] :
    (((MeasureTheory.Measure.pi μB).prod ℙ)
      {p : (Fin (k_A * k_B + s) × Fin k_B → ℝ) × Ω |
        matMatEncodedB k_A k_B s ω_B (fun v ↦ B v p.2)
          (Matrix.of fun w' v ↦ p.1 (w', v)) w row col ≠ 0}).toReal =
      encodedEntryNonzeroProb ω_B η := by
  have hset :
      {p : (Fin (k_A * k_B + s) × Fin k_B → ℝ) × Ω |
        matMatEncodedB k_A k_B s ω_B (fun v ↦ B v p.2)
          (Matrix.of fun w' v ↦ p.1 (w', v)) w row col ≠ 0} =
      {p : (Fin (k_A * k_B + s) × Fin k_B → ℝ) × Ω |
        ∑ v ∈ matMatSupportB k_A k_B s ω_B w, p.1 (w, v) * B v p.2 row col ≠ 0} := by
    ext p; simp [matMatEncodedB_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hset]
  exact prob_prod_slice_sum_mul_ne_zero ℙ (matMatSupportB k_A k_B s ω_B w)
    (by rw [card_matMatSupportB, Nat.min_eq_left hωB]) (fun v x ↦ B v x row col) hmeas hindep hη
    (fun v ↦ (w, v)) (fun v₁ v₂ h ↦ (Prod.ext_iff.mp h).2) μB

/-- Joint non-vacuity witness for Section V-A: on an i.i.d. Bernoulli(`η`)
block product paired with independent uniform `[0, 1]` encoding coefficients, all measurability,
mutual independence, and non-zero probability hypotheses hold simultaneously, and an encoded
`matMatEncodedA` entry is non-zero with exact probability `encodedEntryNonzeroProb ω_A η` (and
`encodedSubmatrixA` with `encodedEntryNonzeroProb (matVecWeight s k_A) η`). -/
theorem sparsity_bernoulli_unitInterval_witness {k_A k_B s ω_A t r_A : ℕ} [NeZero k_A]
    (hωA : ω_A ≤ k_A) (w : Fin (k_A * k_B + s)) (i : Fin (k_A + s))
    (row : Fin t) (col : Fin r_A) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    let ν := ProbabilityTheory.realBernoulliMeasure η
    let ℙ : MeasureTheory.Measure (Fin k_A → ℝ) := MeasureTheory.Measure.pi fun _ ↦ ν
    let A : Fin k_A → (Fin k_A → ℝ) → Matrix (Fin t) (Fin r_A) ℝ :=
      fun u x ↦ Matrix.of fun _ _ ↦ x u
    MeasureTheory.IsProbabilityMeasure ℙ ∧
      (∀ u : Fin k_A, Measurable (fun x : Fin k_A → ℝ ↦ A u x row col)) ∧
      ProbabilityTheory.iIndepFun (fun u : Fin k_A ↦ fun x : Fin k_A → ℝ ↦ A u x row col) ℙ ∧
      (∀ u : Fin k_A, (ℙ {x : Fin k_A → ℝ | A u x row col ≠ 0}).toReal = η) ∧
      (((Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_A ↦
          ProbabilityTheory.unitUniformMeasure).prod ℙ)
        {p | matMatEncodedA k_A k_B s ω_A (fun u ↦ A u p.2)
          (Matrix.of fun w' u ↦ p.1 (w', u)) w row col ≠ 0}).toReal =
        encodedEntryNonzeroProb ω_A η ∧
      (((Measure.pi fun _ : Fin (k_A + s) × Fin k_A ↦
          ProbabilityTheory.unitUniformMeasure).prod ℙ)
        {p | encodedSubmatrixA (fun u ↦ A u p.2)
          (Matrix.of fun w' u ↦ p.1 (w', u)) i row col ≠ 0}).toReal =
        encodedEntryNonzeroProb (matVecWeight s k_A) η := by
  dsimp only
  let ν := ProbabilityTheory.realBernoulliMeasure η
  let _ : MeasureTheory.IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_realBernoulliMeasure hη₀ hη₁
  let ℙ : MeasureTheory.Measure (Fin k_A → ℝ) := MeasureTheory.Measure.pi fun _ ↦ ν
  let A : Fin k_A → (Fin k_A → ℝ) → Matrix (Fin t) (Fin r_A) ℝ :=
    fun u x ↦ Matrix.of fun _ _ ↦ x u
  have hmeas : ∀ u : Fin k_A, Measurable (fun x : Fin k_A → ℝ ↦ A u x row col) :=
    fun u ↦ measurable_pi_apply u
  have hindep : ProbabilityTheory.iIndepFun
      (fun u : Fin k_A ↦ fun x : Fin k_A → ℝ ↦ A u x row col) ℙ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ ↦ ν)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hη_eq : ∀ u : Fin k_A, (ℙ {x : Fin k_A → ℝ | A u x row col ≠ 0}).toReal = η := by
    intro u
    have hpre : {x : Fin k_A → ℝ | A u x row col ≠ 0} =
        Function.eval u ⁻¹' ({0} : Set ℝ)ᶜ := by ext x; simp [A]
    rw [hpre, (MeasureTheory.measurePreserving_eval (fun _ : Fin k_A ↦ ν) u).measure_preimage
      (measurableSet_singleton (0 : ℝ)).compl.nullMeasurableSet,
      MeasureTheory.measure_compl (measurableSet_singleton (0 : ℝ))
        (MeasureTheory.measure_ne_top ν {0}),
      MeasureTheory.measure_univ, ProbabilityTheory.realBernoulliMeasure_singleton_zero η,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (by linarith)) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (sub_nonneg.mpr hη₁), sub_sub_cancel]
  refine ⟨inferInstance, hmeas, hindep, hη_eq, ?_, ?_⟩
  · exact prob_matMatEncodedA_entry_ne_zero ℙ hωA A w row col hmeas hindep hη_eq
      (fun _ ↦ ProbabilityTheory.unitUniformMeasure)
  · exact prob_encodedSubmatrixA_entry_ne_zero ℙ A i row col hmeas hindep hη_eq
      (fun _ ↦ ProbabilityTheory.unitUniformMeasure)

/-- For `η = 0.01` and `ω = 6`, `encodedEntryNonzeroProb 6 (1 / 100)` lies within `10⁻⁴` of
`0.0585` and `linearNonzeroProbApprox 6 (1 / 100) = 6 / 100`. -/
theorem example_prob_eta001_w6 :
    |encodedEntryNonzeroProb 6 (1 / 100) - 585 / 10000| < 1 / 10000 ∧
      linearNonzeroProbApprox 6 (1 / 100) = 6 / 100 := by
  rw [encodedEntryNonzeroProb_def, linearNonzeroProbApprox_def]; norm_num

/-- For `η = 0.02` and `ω = 4`, `encodedEntryNonzeroProb 4 (2 / 100)` lies within `10⁻³` of
`0.077` and `linearNonzeroProbApprox 4 (2 / 100) = 8 / 100`. -/
theorem example_prob_eta002_w4 :
    |encodedEntryNonzeroProb 4 (2 / 100) - 77 / 1000| < 1 / 1000 ∧
      linearNonzeroProbApprox 4 (2 / 100) = 8 / 100 := by
  rw [encodedEntryNonzeroProb_def, linearNonzeroProbApprox_def]; norm_num

/-! ### Section V-A & Section VI-B: Per-Worker Computational Complexity Ratios (`\label{eq:ratio}`,
Examples 5 & 6, Remarks 3 & 4 `\label{rem:mv}`) -/

/-- Per-worker complexity factor `(ω_A * ω_B) / (k_A * k_B)` of the low-weight scheme. -/
def proposedWorkerComplexityFactor (ω_A ω_B k_A k_B : ℕ) : ℚ :=
  ((ω_A * ω_B : ℕ) : ℚ) / ((k_A * k_B : ℕ) : ℚ)

/-- Definitional expansion of `proposedWorkerComplexityFactor`. -/
theorem proposedWorkerComplexityFactor_def (ω_A ω_B k_A k_B : ℕ) :
    proposedWorkerComplexityFactor ω_A ω_B k_A k_B =
      ((ω_A * ω_B : ℕ) : ℚ) / ((k_A * k_B : ℕ) : ℚ) := by rfl

/-- Ratio `(k_A * k_B) / (ω_A * ω_B)` of dense coded to low-weight per-worker complexity. -/
def denseToProposedComplexityRatio (k_A k_B ω_A ω_B : ℕ) : ℚ :=
  ((k_A * k_B : ℕ) : ℚ) / ((ω_A * ω_B : ℕ) : ℚ)

/-- Definitional expansion of `denseToProposedComplexityRatio`. -/
theorem denseToProposedComplexityRatio_def (k_A k_B ω_A ω_B : ℕ) :
    denseToProposedComplexityRatio k_A k_B ω_A ω_B =
      ((k_A * k_B : ℕ) : ℚ) / ((ω_A * ω_B : ℕ) : ℚ) := by rfl

/-- When `0 < ω_A < k_A` and `0 < ω_B < k_B`, `denseToProposedComplexityRatio` exceeds `1`. -/
theorem one_lt_denseToProposedComplexityRatio {k_A k_B ω_A ω_B : ℕ}
    (hωA : 0 < ω_A) (hkA : ω_A < k_A) (hωB : 0 < ω_B) (hkB : ω_B < k_B) :
    1 < denseToProposedComplexityRatio k_A k_B ω_A ω_B := by
  rw [denseToProposedComplexityRatio_def, one_lt_div]
  · exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt hkA hkB
  · exact_mod_cast Nat.mul_pos hωA hωB

/-- Auxiliary parameter `c = 1 + ⌈s / k_B⌉` (`1 + (s + k_B - 1) / k_B`) in class-based coding. -/
def classBasedParamC (s k_B : ℕ) : ℕ := 1 + (s + k_B - 1) / k_B

/-- Definitional expansion of `classBasedParamC`. -/
theorem classBasedParamC_def (s k_B : ℕ) : classBasedParamC s k_B = 1 + (s + k_B - 1) / k_B :=
  by rfl

private lemma natCeil_rat_div_eq (a b : ℕ) (hb : 0 < b) :
    Nat.ceil ((a : ℚ) / (b : ℚ)) = (a + b - 1) / b := by
  have hb_q : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hb_q]
    norm_cast
    have hdiv := Nat.div_add_mod' (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    omega
  · by_contra hlt
    have hlt' : Nat.ceil ((a : ℚ) / (b : ℚ)) < (a + b - 1) / b := Nat.lt_of_not_ge hlt
    have hm : (Nat.ceil ((a : ℚ) / (b : ℚ)) + 1) * b ≤ a + b - 1 := by
      exact (Nat.le_div_iff_mul_le hb).mp hlt'
    have hlt_a : Nat.ceil ((a : ℚ) / (b : ℚ)) * b < a := by
      rw [Nat.add_one_mul] at hm; omega
    have hlt_q : (Nat.ceil ((a : ℚ) / (b : ℚ)) : ℚ) < (a : ℚ) / (b : ℚ) := by
      rw [lt_div_iff₀ hb_q]; exact_mod_cast hlt_a
    exact (Nat.lt_ceil.mpr hlt_q).false

/-- Ceiling equivalence `classBasedParamC s k_B = 1 + Nat.ceil ((s : ℚ) / k_B)` for `0 < k_B`. -/
theorem classBasedParamC_eq_one_add_natCeil {s k_B : ℕ} (hkB : 0 < k_B) :
    classBasedParamC s k_B = 1 + Nat.ceil ((s : ℚ) / (k_B : ℚ)) := by
  rw [classBasedParamC_def, natCeil_rat_div_eq s k_B hkB]

/-- Minimum submatrix weight `ζ = 1 + k_B - ⌈k_B / c⌉` of matrix `B` in the class-based scheme. -/
def classBasedMinWeightZeta (s k_B : ℕ) : ℕ :=
  1 + k_B - (k_B + classBasedParamC s k_B - 1) / classBasedParamC s k_B

/-- Definitional expansion of `classBasedMinWeightZeta`. -/
theorem classBasedMinWeightZeta_def (s k_B : ℕ) :
    classBasedMinWeightZeta s k_B =
      1 + k_B - (k_B + classBasedParamC s k_B - 1) / classBasedParamC s k_B := by rfl

/-- Ceiling equivalence `classBasedMinWeightZeta s k_B = 1 + k_B - Nat.ceil (k_B / c)`. -/
theorem classBasedMinWeightZeta_eq_sub_natCeil (s k_B : ℕ) :
    classBasedMinWeightZeta s k_B =
      1 + k_B - Nat.ceil ((k_B : ℚ) / (classBasedParamC s k_B : ℚ)) := by
  rw [classBasedMinWeightZeta_def, natCeil_rat_div_eq k_B (classBasedParamC s k_B)
    (by simp [classBasedParamC_def])]

/-- Per-worker complexity factor `ζ / n + (ζ * s) / (n * k_B)` of the class-based scheme. -/
def classBasedComplexityFactor (ζ n s k_B : ℕ) : ℚ :=
  (ζ : ℚ) / (n : ℚ) + ((ζ * s : ℕ) : ℚ) / ((n * k_B : ℕ) : ℚ)

/-- Definitional expansion of `classBasedComplexityFactor`. -/
theorem classBasedComplexityFactor_def (ζ n s k_B : ℕ) :
    classBasedComplexityFactor ζ n s k_B =
      (ζ : ℚ) / (n : ℚ) + ((ζ * s : ℕ) : ℚ) / ((n * k_B : ℕ) : ℚ) := by rfl

/-- Closed-form complexity ratio `(k_A * (k_B + s)) / n * (ζ / (ω_A * ω_B))`. -/
def classBasedToProposedComplexityRatio (k_A k_B n s ζ ω_A ω_B : ℕ) : ℚ :=
  ((k_A * (k_B + s) : ℕ) : ℚ) / (n : ℚ) * ((ζ : ℚ) / ((ω_A * ω_B : ℕ) : ℚ))

/-- Definitional expansion of `classBasedToProposedComplexityRatio`. -/
theorem classBasedToProposedComplexityRatio_def (k_A k_B n s ζ ω_A ω_B : ℕ) :
    classBasedToProposedComplexityRatio k_A k_B n s ζ ω_A ω_B =
      ((k_A * (k_B + s) : ℕ) : ℚ) / (n : ℚ) * ((ζ : ℚ) / ((ω_A * ω_B : ℕ) : ℚ)) := by rfl

/-- Monotonicity of `classBasedToProposedComplexityRatio` in `ζ`: a larger actual class-based
weight `ζ₁ ≤ ζ₂` only increases the complexity advantage over the low-weight scheme. -/
theorem classBasedToProposedComplexityRatio_mono_zeta (k_A k_B n s ω_A ω_B : ℕ) {ζ₁ ζ₂ : ℕ}
    (hζ : ζ₁ ≤ ζ₂) :
    classBasedToProposedComplexityRatio k_A k_B n s ζ₁ ω_A ω_B ≤
      classBasedToProposedComplexityRatio k_A k_B n s ζ₂ ω_A ω_B := by
  rw [classBasedToProposedComplexityRatio_def, classBasedToProposedComplexityRatio_def]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hζ) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- For positive `k_A, k_B, n, ω_A, ω_B`, dividing `classBasedComplexityFactor ζ n s k_B` by
`proposedWorkerComplexityFactor ω_A ω_B k_A k_B` yields `classBasedToProposedComplexityRatio`. -/
theorem classBasedComplexityFactor_div_proposed_eq {k_A k_B n s ζ ω_A ω_B : ℕ}
    (hkA : 0 < k_A) (hkB : 0 < k_B) (hn : 0 < n) (hωA : 0 < ω_A) (hωB : 0 < ω_B) :
    classBasedComplexityFactor ζ n s k_B / proposedWorkerComplexityFactor ω_A ω_B k_A k_B =
      classBasedToProposedComplexityRatio k_A k_B n s ζ ω_A ω_B := by
  rw [classBasedComplexityFactor_def, proposedWorkerComplexityFactor_def,
    classBasedToProposedComplexityRatio_def]
  have hkA' : (k_A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkA.ne'
  have hkB' : (k_B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkB.ne'
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hωA' : (ω_A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hωA.ne'
  have hωB' : (ω_B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hωB.ne'
  push_cast; field_simp [hkA', hkB', hn', hωA', hωB']

/-- At `k_A = 8, k_B = 6, s = 3, n = 51, ω_A = ω_B = 2`, `c = 2, ζ = 4`, ratio `72 / 51 > 1`. -/
theorem example5_complexity_ratio :
    classBasedParamC 3 6 = 2 ∧ classBasedMinWeightZeta 3 6 = 4 ∧
      classBasedToProposedComplexityRatio 8 6 51 3 4 2 2 = 72 / 51 ∧
      1 < classBasedToProposedComplexityRatio 8 6 51 3 4 2 2 := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;>
    (rw [classBasedToProposedComplexityRatio_def]; norm_num)

/-- Whenever `0 < s ≤ k_B`, `classBasedParamC s k_B = 2`. -/
theorem classBasedParamC_eq_two_of_le {s k_B : ℕ} (hs : 0 < s) (hsk : s ≤ k_B) :
    classBasedParamC s k_B = 2 := by
  rw [classBasedParamC_def]
  have hdiv : (s + k_B - 1) / k_B = 1 := Nat.div_eq_of_lt_le (by omega) (by omega); omega

/-- Whenever `0 < s ≤ k_B`, `classBasedMinWeightZeta s k_B = k_B / 2 + 1`. -/
theorem classBasedMinWeightZeta_eq_div_add_one {s k_B : ℕ} (hs : 0 < s) (hsk : s ≤ k_B) :
    classBasedMinWeightZeta s k_B = k_B / 2 + 1 := by
  rw [classBasedMinWeightZeta_def, classBasedParamC_eq_two_of_le hs hsk]; omega

/-- For fixed `0 < s`, `classBasedMinWeightZeta s k_B` is monotone on `s ≤ k_B₁ ≤ k_B₂`. -/
theorem classBasedMinWeightZeta_mono {s k_B₁ k_B₂ : ℕ}
    (hs : 0 < s) (hsk₁ : s ≤ k_B₁) (hk : k_B₁ ≤ k_B₂) :
    classBasedMinWeightZeta s k_B₁ ≤ classBasedMinWeightZeta s k_B₂ := by
  rw [classBasedMinWeightZeta_eq_div_add_one hs hsk₁,
    classBasedMinWeightZeta_eq_div_add_one hs (hsk₁.trans hk)]; omega

/-- For any fixed straggler count `s > 0`, `classBasedMinWeightZeta s k_B` is unbounded in `k_B`. -/
theorem exists_le_classBasedMinWeightZeta {s : ℕ} (hs : 0 < s) (B : ℕ) :
    ∃ k_B ≥ s, B ≤ classBasedMinWeightZeta s k_B := by
  refine ⟨max s (2 * B), le_max_left s (2 * B), ?_⟩
  rw [classBasedMinWeightZeta_eq_div_add_one hs (le_max_left s (2 * B))]
  have hmax : 2 * B ≤ max s (2 * B) := le_max_right s (2 * B); omega

/-- Remark 3 asymptotic complexity advantage: for fixed straggler count `s > 0` and fixed low
weights `ω_A, ω_B > 0`, choosing `k_A = k_B` sufficiently large keeps `ω_A < k_A`, `ω_B < k_B`, and
`s ≤ k_A` while driving `classBasedToProposedComplexityRatio` above any bound `B`. -/
theorem remark3_ratio_unbounded_fixed_s {s ω_A ω_B : ℕ} (hs : 0 < s) (hωA : 0 < ω_A)
    (hωB : 0 < ω_B) (B : ℚ) :
    ∃ k : ℕ, s ≤ k ∧ ω_A < k ∧ ω_B < k ∧
      let ζ := classBasedMinWeightZeta s k
      B ≤ classBasedToProposedComplexityRatio k k (k * k + s) s ζ ω_A ω_B := by
  obtain ⟨M, hM⟩ := exists_nat_ge B
  let k : ℕ := max (max s (max ω_A ω_B + 1)) (2 * (ω_A * ω_B) * M)
  have hsk : s ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hωAk : ω_A < k := by
    have : ω_A + 1 ≤ k := le_trans (Nat.add_le_add_right (le_max_left _ _) 1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
    omega
  have hωBk : ω_B < k := by
    have : ω_B + 1 ≤ k := le_trans (Nat.add_le_add_right (le_max_right _ _) 1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
    omega
  refine ⟨k, hsk, hωAk, hωBk, ?_⟩
  dsimp only
  rw [classBasedMinWeightZeta_eq_div_add_one hs hsk, classBasedToProposedComplexityRatio_def]
  have hk_pos : 0 < k := lt_of_lt_of_le hs hsk
  have hM_le_div : M * (ω_A * ω_B) ≤ k / 2 := by
    have hmul : 2 * (M * (ω_A * ω_B)) ≤ k := by
      have hmax : 2 * (ω_A * ω_B) * M ≤ k := le_max_right _ _
      linarith
    omega
  have hζ_ge : (M : ℚ) ≤ ((k / 2 + 1 : ℕ) : ℚ) / ((ω_A * ω_B : ℕ) : ℚ) := by
    have hω_pos : (0 : ℚ) < ((ω_A * ω_B : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hωA hωB
    rw [le_div_iff₀ hω_pos]
    exact_mod_cast le_trans hM_le_div (Nat.le_succ _)
  have hfac_ge : (1 : ℚ) ≤ ((k * (k + s) : ℕ) : ℚ) / ((k * k + s : ℕ) : ℚ) := by
    have hden_pos : (0 : ℚ) < ((k * k + s : ℕ) : ℚ) :=
      by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [one_le_div hden_pos]
    norm_cast
    nlinarith [hk_pos, Nat.one_le_iff_ne_zero.mpr hk_pos.ne']
  have hpos_rhs : (0 : ℚ) ≤ ((k / 2 + 1 : ℕ) : ℚ) / ((ω_A * ω_B : ℕ) : ℚ) := by positivity
  calc B ≤ (M : ℚ) := hM
    _ ≤ ((k / 2 + 1 : ℕ) : ℚ) / ((ω_A * ω_B : ℕ) : ℚ) := hζ_ge
    _ = 1 * (((k / 2 + 1 : ℕ) : ℚ) / ((ω_A * ω_B : ℕ) : ℚ)) := (one_mul _).symm
    _ ≤ ((k * (k + s) : ℕ) : ℚ) / ((k * k + s : ℕ) : ℚ) *
          (((k / 2 + 1 : ℕ) : ℚ) / ((ω_A * ω_B : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_right hfac_ge hpos_rhs

/-- Remark 3 with full Algorithm 2 realizability: for fixed `s > 0` and fixed weights `1 < ω_B ≤
ω_A` with `s < ω_A * ω_B`, there exists `k` sufficiently large realizing universal straggler
resilience (`thm_matmat_exists_universal_encoding`) while driving the class-based to proposed
complexity ratio above `B`. -/
theorem remark3_valid_scheme_ratio_unbounded {s ω_A ω_B : ℕ} (hs : 0 < s) (hωA : 1 < ω_A)
    (hωB : 1 < ω_B) (hωAB : ω_B ≤ ω_A) (hsω : s < ω_A * ω_B) (K : Type*) [Field K] [Infinite K]
    (B : ℚ) :
    ∃ k : ℕ, s ≤ k ∧ ω_A < k ∧ ω_B < k ∧
      B ≤ classBasedToProposedComplexityRatio k k (k * k + s) s
        (classBasedMinWeightZeta s k) ω_A ω_B ∧
      ∀ [NeZero k],
        ∃ (R_A : Matrix (Fin (k * k + s)) (Fin k) K)
          (R_B : Matrix (Fin (k * k + s)) (Fin k) K),
          let M := matMatSystemMatrix k k s ω_A ω_B R_A R_B
          (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k k s ω_A w) ∧
          (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k k s ω_B w) ∧
          IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k * k) := by
  obtain ⟨k, hsk, hωAk, hωBk, hratio⟩ := remark3_ratio_unbounded_fixed_s hs
    (lt_trans Nat.zero_lt_one hωA) (lt_trans Nat.zero_lt_one hωB) B
  refine ⟨k, hsk, hωAk, hωBk, hratio, ?_⟩
  intro _
  obtain ⟨R_A, R_B, hA, hB, -, -, hleast⟩ := thm_matmat_exists_universal_encoding K
    (le_refl k) hsk hωA hωAk hωB hωBk hωAB hsω
  exact ⟨R_A, R_B, hA, hB, hleast⟩

/-- For `s = 5, ω_A = 3, ω_B = 2` and `k_A = k_B ∈ {8, 10, 12}` with `n = k_A ^ 2 + 5`, `ζ = 5, 6,
7` and the complexity ratios `260 / 207 < 10 / 7 < 238 / 149` all strictly exceed `1`. -/
theorem example6_complexity_ratios :
    classBasedMinWeightZeta 5 8 = 5 ∧ classBasedMinWeightZeta 5 10 = 6 ∧
      classBasedMinWeightZeta 5 12 = 7 ∧
      classBasedToProposedComplexityRatio 8 8 69 5 5 3 2 = 260 / 207 ∧
      classBasedToProposedComplexityRatio 10 10 105 5 6 3 2 = 10 / 7 ∧
      classBasedToProposedComplexityRatio 12 12 149 5 7 3 2 = 238 / 149 ∧
      1 < classBasedToProposedComplexityRatio 8 8 69 5 5 3 2 ∧
      classBasedToProposedComplexityRatio 8 8 69 5 5 3 2 <
        classBasedToProposedComplexityRatio 10 10 105 5 6 3 2 ∧
      classBasedToProposedComplexityRatio 10 10 105 5 6 3 2 <
        classBasedToProposedComplexityRatio 12 12 149 5 7 3 2 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals repeat rw [classBasedToProposedComplexityRatio_def]; norm_num

/-- For even `k_B = 2 * m` (`3 ≤ m`) and `s = 5`, `classBasedMinWeightZeta 5 (2 * m) = m + 1`. -/
theorem example6_zeta_even {m : ℕ} (hm : 3 ≤ m) : classBasedMinWeightZeta 5 (2 * m) = m + 1 := by
  rw [classBasedMinWeightZeta_eq_div_add_one (by omega) (by omega)]; omega

/-- For even `k_A = k_B = 2 * m` (`3 ≤ m`), `s = 5`, `n = k_A ^ 2 + 5`, `ω_A = 3`, and `ω_B = 2`,
the class-based to proposed complexity ratio strictly exceeds `1`. -/
theorem one_lt_example6_ratio_even {m : ℕ} (hm : 3 ≤ m) :
    1 < classBasedToProposedComplexityRatio (2 * m) (2 * m) ((2 * m) ^ 2 + 5) 5
      (classBasedMinWeightZeta 5 (2 * m)) 3 2 := by
  rw [example6_zeta_even hm, classBasedToProposedComplexityRatio_def]
  have hm_q : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  push_cast; rw [div_mul_div_comm, one_lt_div (by positivity)]; nlinarith

/-- Strict monotonicity of the class-based to proposed complexity ratio across all even partition
counts `k_A = k_B = 2 * m ≥ 6` (`3 ≤ m₁ < m₂`) with `s = 5, n = k_A ^ 2 + 5, ω_A = 3, ω_B = 2`. -/
theorem example6_ratio_strictMono_even {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hlt : m₁ < m₂) :
    classBasedToProposedComplexityRatio (2 * m₁) (2 * m₁) ((2 * m₁) ^ 2 + 5) 5
        (classBasedMinWeightZeta 5 (2 * m₁)) 3 2 <
      classBasedToProposedComplexityRatio (2 * m₂) (2 * m₂) ((2 * m₂) ^ 2 + 5) 5
        (classBasedMinWeightZeta 5 (2 * m₂)) 3 2 := by
  rw [example6_zeta_even hm₁, example6_zeta_even (hm₁.trans hlt.le),
    classBasedToProposedComplexityRatio_def, classBasedToProposedComplexityRatio_def]
  have hx : (3 : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hm₁
  have hxy : (m₁ : ℚ) < (m₂ : ℚ) := by exact_mod_cast hlt
  push_cast
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff :
      2 * (m₂ : ℚ) * (2 * (m₂ : ℚ) + 5) * ((m₂ : ℚ) + 1) * (((2 * (m₁ : ℚ)) ^ 2 + 5) * 6) -
        2 * (m₁ : ℚ) * (2 * (m₁ : ℚ) + 5) * ((m₁ : ℚ) + 1) * (((2 * (m₂ : ℚ)) ^ 2 + 5) * 6) =
      12 * ((m₂ : ℚ) - (m₁ : ℚ)) *
        (8 * (m₁ : ℚ) ^ 2 * (m₂ : ℚ) ^ 2 + 5 * ((m₂ : ℚ) - (m₁ : ℚ)) ^ 2 + 5 * (m₁ : ℚ) ^ 2 +
          5 * (m₂ : ℚ) ^ 2 + 35 * (m₁ : ℚ) + 35 * (m₂ : ℚ) + 25) := by ring
  have hpoly : 0 < 8 * (m₁ : ℚ) ^ 2 * (m₂ : ℚ) ^ 2 + 5 * ((m₂ : ℚ) - (m₁ : ℚ)) ^ 2 +
      5 * (m₁ : ℚ) ^ 2 + 5 * (m₂ : ℚ) ^ 2 + 35 * (m₁ : ℚ) + 35 * (m₂ : ℚ) + 25 := by nlinarith
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℚ) < 12) (sub_pos.mpr hxy)) hpoly]

/-- Per-worker complexity factor `(s + 1) / k_A` of the cyclic low-weight matrix-vector scheme. -/
def proposedMatVecComplexityFactor (s k_A : ℕ) : ℚ := ((s + 1 : ℕ) : ℚ) / (k_A : ℚ)

/-- Definitional expansion of `proposedMatVecComplexityFactor`. -/
theorem proposedMatVecComplexityFactor_def (s k_A : ℕ) :
    proposedMatVecComplexityFactor s k_A = ((s + 1 : ℕ) : ℚ) / (k_A : ℚ) := by rfl

/-- Per-worker complexity factor `(s + 1) / n` of the class-based matrix-vector scheme. -/
def classBasedMatVecComplexityFactor (s n : ℕ) : ℚ := ((s + 1 : ℕ) : ℚ) / (n : ℚ)

/-- Definitional expansion of `classBasedMatVecComplexityFactor`. -/
theorem classBasedMatVecComplexityFactor_def (s n : ℕ) :
    classBasedMatVecComplexityFactor s n = ((s + 1 : ℕ) : ℚ) / (n : ℚ) := by rfl

/-- For `n = k_A + s` with `0 < k_A` and `0 < s`, `(s + 1) / (k_A + s) < (s + 1) / k_A`. -/
theorem classBasedMatVecComplexityFactor_lt_proposedMatVecComplexityFactor {k_A s : ℕ}
    (hkA : 0 < k_A) (hs : 0 < s) :
    classBasedMatVecComplexityFactor s (k_A + s) < proposedMatVecComplexityFactor s k_A := by
  rw [classBasedMatVecComplexityFactor_def, proposedMatVecComplexityFactor_def]
  exact div_lt_div_of_pos_left (by positivity) (by exact_mod_cast hkA)
    (by exact_mod_cast Nat.lt_add_of_pos_right hs)

/-- Whenever `s + 1 < k_A`, `(s + 1) / k_A` is strictly smaller than the dense coded factor `1`. -/
theorem proposedMatVecComplexityFactor_lt_one {k_A s : ℕ} (h : s + 1 < k_A) :
    proposedMatVecComplexityFactor s k_A < 1 := by
  rw [proposedMatVecComplexityFactor_def, div_lt_one]
  · exact_mod_cast h
  · exact_mod_cast Nat.lt_trans (Nat.succ_pos s) h

/-- Remark 4 `k_B = 1` specialization: setting `k_B = 1` with `ω_A = matVecWeight
s k_A = s + 1` (for `s < k_A`), `ω_B = 1`, and `n = k_A + s` specializes
`proposedWorkerComplexityFactor` to `proposedMatVecComplexityFactor s k_A`, sets
`classBasedMinWeightZeta s 1 = 1`, and specializes `classBasedComplexityFactor` to
`classBasedMatVecComplexityFactor s (k_A + s)`. -/
theorem remark4_matvec_kB_one_specialization {k_A s : ℕ} (hs : s < k_A) :
    matVecWeight s k_A = s + 1 ∧
      proposedWorkerComplexityFactor (matVecWeight s k_A) 1 k_A 1 =
        proposedMatVecComplexityFactor s k_A ∧
      classBasedMinWeightZeta s 1 = 1 ∧
      classBasedComplexityFactor (classBasedMinWeightZeta s 1) (k_A + s) s 1 =
        classBasedMatVecComplexityFactor s (k_A + s) := by
  have hw : matVecWeight s k_A = s + 1 := matVecWeight_eq_add_one hs
  have hc : classBasedParamC s 1 = 1 + s := by rw [classBasedParamC_def]; omega
  have hzeta : classBasedMinWeightZeta s 1 = 1 := by
    rw [classBasedMinWeightZeta_def, hc, show 1 + (1 + s) - 1 = 1 + s by omega,
      Nat.div_self (Nat.add_pos_left Nat.one_pos s)]
  refine ⟨hw, ?_, hzeta, ?_⟩
  · rw [hw, proposedWorkerComplexityFactor_def, proposedMatVecComplexityFactor_def,
      mul_one, mul_one]
  · rw [hzeta, classBasedComplexityFactor_def, classBasedMatVecComplexityFactor_def,
      one_mul, mul_one]
    push_cast; ring

/-- For `n = 39, k_A = k_B = 6, s = 3, ω_A = ω_B = 2`, `ζ = 4` and the complexity ratio equals
`18 / 13 > 1`, within `10⁻²` of `1.38`. -/
theorem section6_matmat_complexity_ratio :
    classBasedMinWeightZeta 3 6 = 4 ∧
      classBasedToProposedComplexityRatio 6 6 39 3 4 2 2 = 18 / 13 ∧
      1 < classBasedToProposedComplexityRatio 6 6 39 3 4 2 2 ∧
      |classBasedToProposedComplexityRatio 6 6 39 3 4 2 2 - 138 / 100| < 1 / 100 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> (rw [classBasedToProposedComplexityRatio_def]; norm_num)

/-- Approximate expected non-zero entries `((t * r) / k_A) * η * ω_A + ((t * w) / k_B) * η * ω_B`
transmitted per worker node in the low-weight matrix-matrix scheme. -/
def proposedExpectedTransmittedNonzeros (t r w k_A k_B ω_A ω_B : ℕ) (η : ℚ) : ℚ :=
  ((t * r : ℕ) : ℚ) / (k_A : ℚ) * η * (ω_A : ℚ) +
    ((t * w : ℕ) : ℚ) / (k_B : ℚ) * η * (ω_B : ℚ)

/-- Definitional expansion of `proposedExpectedTransmittedNonzeros`. -/
theorem proposedExpectedTransmittedNonzeros_def (t r w k_A k_B ω_A ω_B : ℕ) (η : ℚ) :
    proposedExpectedTransmittedNonzeros t r w k_A k_B ω_A ω_B η =
      ((t * r : ℕ) : ℚ) / (k_A : ℚ) * η * (ω_A : ℚ) +
        ((t * w : ℕ) : ℚ) / (k_B : ℚ) * η * (ω_B : ℚ) := by rfl

/-- Approximate expected non-zero entries `((t * r) / k_A) * (1 / g) * ((g - 1) * η + k_A * η)
+ ((t * w) / k_B) * η * ζ` transmitted per worker node in the class-based matrix-matrix scheme
with `g` workers per group. -/
def classBasedExpectedTransmittedNonzeros (t r w k_A k_B g ζ : ℕ) (η : ℚ) : ℚ :=
  ((t * r : ℕ) : ℚ) / (k_A : ℚ) * ((1 : ℚ) / (g : ℚ)) *
      (((g - 1 : ℕ) : ℚ) * η + (k_A : ℚ) * η) +
    ((t * w : ℕ) : ℚ) / (k_B : ℚ) * η * (ζ : ℚ)

/-- Definitional expansion of `classBasedExpectedTransmittedNonzeros`. -/
theorem classBasedExpectedTransmittedNonzeros_def (t r w k_A k_B g ζ : ℕ) (η : ℚ) :
    classBasedExpectedTransmittedNonzeros t r w k_A k_B g ζ η =
      ((t * r : ℕ) : ℚ) / (k_A : ℚ) * ((1 : ℚ) / (g : ℚ)) *
          (((g - 1 : ℕ) : ℚ) * η + (k_A : ℚ) * η) +
        ((t * w : ℕ) : ℚ) / (k_B : ℚ) * η * (ζ : ℚ) := by rfl

/-- For `20000 × 15000` and `20000 × 12000` matrices at `99%` sparsity (`η = 1 / 100`) with
`k_A = k_B = 6`, `ω_A = ω_B = 2`, group size `g = 13`, and `ζ = 4`, the low-weight scheme transmits
`1.8 × 10 ^ 6` expected non-zero entries per worker against `29800000 / 13 ≈ 2.29 × 10 ^ 6`,
achieving strictly more than a `20%` communication reduction (`< 4 / 5` factor). -/
theorem section6_expected_transmitted_nonzeros_comparison :
    proposedExpectedTransmittedNonzeros 20000 15000 12000 6 6 2 2 (1 / 100) = 1800000 ∧
      classBasedExpectedTransmittedNonzeros 20000 15000 12000 6 6 13 4 (1 / 100) =
        29800000 / 13 ∧
      proposedExpectedTransmittedNonzeros 20000 15000 12000 6 6 2 2 (1 / 100) <
        (4 / 5 : ℚ) *
          classBasedExpectedTransmittedNonzeros 20000 15000 12000 6 6 13 4 (1 / 100) := by
  rw [proposedExpectedTransmittedNonzeros_def, classBasedExpectedTransmittedNonzeros_def]
  norm_num

end Papers.arxiv_2301_12685
