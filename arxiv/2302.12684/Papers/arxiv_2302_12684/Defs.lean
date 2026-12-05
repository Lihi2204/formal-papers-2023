module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On Stein's lemma in
   hypotheses testing in general non-asymptotic case", arXiv:2302.12684 (v1),
   https://arxiv.org/abs/2302.12684v1, DOI: https://doi.org/10.1007/s11203-022-09278-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Core Definitions for Non-Asymptotic Hypothesis Testing Bounds

Foundational definitions for testing a simple null hypothesis `H₀ : x ~ P` against a simple
alternative `H₁ : x ~ Q` on a general measurable space `(X, B)` in the non-asymptotic regime.

## Main declarations

* `Papers.arxiv_2302_12684.typeIError`: Type-I error probability `α(D) = P(Dᶜ)`.
* `Papers.arxiv_2302_12684.typeIIError`: Type-II error probability `β(D) = Q(D)`.
* `Papers.arxiv_2302_12684.minTypeIIError`: Minimal type-II error probability `β(α)` over
  measurable acceptance regions `D` with `α(D) ≤ α`.
* `Papers.arxiv_2302_12684.klDivergence`: Real-valued Kullback--Leibler divergence `D(P ‖ Q)`
  wrapping `InformationTheory.klDiv`.
* `Papers.arxiv_2302_12684.binEntropy_le_one`: Upper bound `Real.binEntropy α ≤ 1` on `(0, 1)`.
* `Papers.arxiv_2302_12684.EquivMeasures`: Standing equivalence and integrability assumption **I**
  for probability measures `P` and `Q`.
* `Papers.arxiv_2302_12684.acceptanceRegion`: Likelihood-ratio acceptance region `A_μ`.
* `Papers.arxiv_2302_12684.thresholdQuantile`: Minimal threshold `μ₀(α)` controlling tail error.
* `Papers.arxiv_2302_12684.llrStdDev`: Standard deviation `r₁(P, Q)` of `ln(dP/dQ)` under `P`.

## Source correspondence

* Equations `(3)`–`(5)`: error
  probabilities `α(D)`, `β(D)`, and minimal type-II error `β(α)` (`arXiv:2302.12684v1`).
* Definition 1: Kullback--Leibler divergence `D(P ‖ Q)`.
* Section 1.1 (`Assumption I`): equivalence and Radon--Nikodym regularity of `P` and `Q`.
* Equations `(9)`–`(14)`: binary entropy
  `Real.binEntropy α`, threshold quantile `μ₀(α)`, and `r₁(P, Q)`.
* Equation `(20)`: likelihood-ratio acceptance region `A_μ`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Real

namespace Papers.arxiv_2302_12684

section ErrorProbabilities

variable {X : Type*} [MeasurableSpace X]

/-- Type-I error probability `α(D) = P(Dᶜ)` of an acceptance region `D ⊆ X` under `P`. -/
noncomputable def typeIError (P : Measure X) (D : Set X) : ℝ :=
  P.real Dᶜ

/-- Unfolding lemma for `typeIError`. -/
theorem typeIError_def (P : Measure X) (D : Set X) :
    typeIError P D = P.real Dᶜ := rfl

/-- Type-II error probability `β(D) = Q(D)` of an acceptance region `D ⊆ X` under `Q`. -/
noncomputable def typeIIError (Q : Measure X) (D : Set X) : ℝ :=
  Q.real D

/-- Unfolding lemma for `typeIIError`. -/
theorem typeIIError_def (Q : Measure X) (D : Set X) :
    typeIIError Q D = Q.real D := rfl

/-- Type-I error probability is non-negative. -/
theorem typeIError_nonneg (P : Measure X) (D : Set X) :
    0 ≤ typeIError P D :=
  measureReal_nonneg

/-- Type-II error probability is non-negative. -/
theorem typeIIError_nonneg (Q : Measure X) (D : Set X) :
    0 ≤ typeIIError Q D :=
  measureReal_nonneg

/-- Type-I error probability is at most `1` for a probability measure. -/
theorem typeIError_le_one (P : Measure X) [IsProbabilityMeasure P] (D : Set X) :
    typeIError P D ≤ 1 := by
  rw [typeIError_def]
  exact (measureReal_mono (Set.subset_univ Dᶜ)).trans_eq (by simp)

/-- Type-II error probability is at most `1` for a probability measure. -/
theorem typeIIError_le_one (Q : Measure X) [IsProbabilityMeasure Q] (D : Set X) :
    typeIIError Q D ≤ 1 := by
  rw [typeIIError_def]
  exact (measureReal_mono (Set.subset_univ D)).trans_eq (by simp)

/-- Minimal achievable type-II error probability `β(α) = inf { β(D) | D measurable, α(D) ≤ α }`. -/
noncomputable def minTypeIIError (P Q : Measure X) (α : ℝ) : ℝ :=
  sInf { typeIIError Q D | (D : Set X) (_ : MeasurableSet D) (_ : typeIError P D ≤ α) }

/-- Unfolding lemma for `minTypeIIError`. -/
theorem minTypeIIError_def (P Q : Measure X) (α : ℝ) :
    minTypeIIError P Q α =
      sInf { typeIIError Q D | (D : Set X) (_ : MeasurableSet D) (_ : typeIError P D ≤ α) } :=
  rfl

/-- The feasible set of type-II errors at level `α ≥ 0` is non-empty
(witnessed by `D = Set.univ`). -/
theorem feasibleTypeIIErrors_nonempty (P Q : Measure X) {α : ℝ} (hα : 0 ≤ α) :
    { typeIIError Q D | (D : Set X) (_ : MeasurableSet D) (_ : typeIError P D ≤ α) }.Nonempty := by
  refine ⟨typeIIError Q Set.univ, Set.univ, MeasurableSet.univ, ?_, rfl⟩
  simpa [typeIError_def] using hα

/-- The feasible set of type-II errors is bounded below by `0`. -/
theorem feasibleTypeIIErrors_bddBelow (P Q : Measure X) (α : ℝ) :
    BddBelow { typeIIError Q D | (D : Set X) (_ : MeasurableSet D) (_ : typeIError P D ≤ α) } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨D, _, _, rfl⟩
  exact typeIIError_nonneg Q D

/-- Any measurable acceptance region `D` with `typeIError P D ≤ α` upper-bounds `minTypeIIError`. -/
theorem minTypeIIError_le_of_measurableSet (P Q : Measure X) {α : ℝ} {D : Set X}
    (hD : MeasurableSet D) (hα : typeIError P D ≤ α) :
    minTypeIIError P Q α ≤ typeIIError Q D :=
  csInf_le (feasibleTypeIIErrors_bddBelow P Q α) ⟨D, hD, hα, rfl⟩

/-- If every measurable acceptance region `D` with `typeIError P D ≤ α` satisfies
`c ≤ typeIIError Q D`, then `c ≤ minTypeIIError P Q α` for `0 ≤ α`. -/
theorem le_minTypeIIError (P Q : Measure X) {α c : ℝ} (hα : 0 ≤ α)
    (hc : ∀ D : Set X, MeasurableSet D → typeIError P D ≤ α → c ≤ typeIIError Q D) :
    c ≤ minTypeIIError P Q α := by
  refine le_csInf (feasibleTypeIIErrors_nonempty P Q hα) ?_
  rintro _ ⟨D, hD, hDα, rfl⟩
  exact hc D hD hDα

/-- Minimal type-II error probability is non-negative. -/
theorem minTypeIIError_nonneg (P Q : Measure X) (α : ℝ) :
    0 ≤ minTypeIIError P Q α := by
  by_cases hα : 0 ≤ α
  · exact le_minTypeIIError P Q hα fun D _ _ ↦ typeIIError_nonneg Q D
  · have hemp :
        { typeIIError Q D | (D : Set X) (_ : MeasurableSet D) (_ : typeIError P D ≤ α) } = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro D _ hle _
      linarith [typeIError_nonneg P D]
    rw [minTypeIIError_def, hemp, Real.sInf_empty]

/-- Minimal type-II error probability is at most `1` for a probability measure `Q` and `0 ≤ α`. -/
theorem minTypeIIError_le_one (P Q : Measure X) [IsProbabilityMeasure Q] {α : ℝ} (hα : 0 ≤ α) :
    minTypeIIError P Q α ≤ 1 := by
  calc
    minTypeIIError P Q α ≤ typeIIError Q Set.univ :=
      minTypeIIError_le_of_measurableSet P Q MeasurableSet.univ (by simpa [typeIError_def] using hα)
    _ ≤ 1 := typeIIError_le_one Q Set.univ

end ErrorProbabilities

section DivergenceAndAssumptions

variable {X : Type*} [MeasurableSpace X]

/-- Real-valued Kullback--Leibler divergence `D(P ‖ Q)` (Definition 1). -/
noncomputable def klDivergence (P Q : Measure X) : ℝ :=
  (InformationTheory.klDiv P Q).toReal

/-- Unfolding lemma for `klDivergence`. -/
theorem klDivergence_def (P Q : Measure X) :
    klDivergence P Q = (InformationTheory.klDiv P Q).toReal := rfl

/-- Kullback--Leibler divergence is non-negative. -/
theorem klDivergence_nonneg (P Q : Measure X) :
    0 ≤ klDivergence P Q :=
  ENNReal.toReal_nonneg

/-- For equivalent probability measures, `klDivergence P Q` equals `∫ x, llr P Q x ∂P`. -/
theorem klDivergence_eq_integral_llr (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    klDivergence P Q = ∫ x, llr P Q x ∂P := by
  rw [klDivergence_def, InformationTheory.toReal_klDiv_of_measure_eq hPQ]
  simp

/-- Binary Shannon entropy `Real.binEntropy α` (in nats) is at most `1` on `ℝ`. -/
theorem binEntropy_le_one (α : ℝ) :
    Real.binEntropy α ≤ 1 := by
  calc
    Real.binEntropy α ≤ Real.log 2 := Real.binEntropy_le_log_two
    _ ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Standing assumption **I** (Section 1.1): `P` and `Q` are mutually absolutely continuous
probability measures on `(X, B)` with `P`-integrable log-likelihood ratio `ln(dP/dQ)`. -/
structure EquivMeasures (P Q : Measure X) : Prop where
  /-- `P` is a probability measure. -/
  isProbP : IsProbabilityMeasure P
  /-- `Q` is a probability measure. -/
  isProbQ : IsProbabilityMeasure Q
  /-- `P` is absolutely continuous with respect to `Q`. -/
  acPQ : P ≪ Q
  /-- `Q` is absolutely continuous with respect to `P`. -/
  acQP : Q ≪ P
  /-- The log-likelihood ratio `ln(dP/dQ)` is integrable with respect to `P`. -/
  integrableLLR : Integrable (llr P Q) P

/-- Likelihood-ratio acceptance region `A_μ = { x | D(P ‖ Q) - μ ≤ ln(dP/dQ)(x) }`. -/
noncomputable def acceptanceRegion (P Q : Measure X) (μ : ℝ) : Set X :=
  { x | klDivergence P Q - μ ≤ llr P Q x }

/-- Unfolding lemma for `acceptanceRegion`. -/
theorem acceptanceRegion_def (P Q : Measure X) (μ : ℝ) :
    acceptanceRegion P Q μ = { x | klDivergence P Q - μ ≤ llr P Q x } := rfl

/-- Membership characterization for `acceptanceRegion`. -/
@[simp]
theorem mem_acceptanceRegion_iff {P Q : Measure X} {μ : ℝ} {x : X} :
    x ∈ acceptanceRegion P Q μ ↔ klDivergence P Q - μ ≤ llr P Q x :=
  Iff.rfl

/-- The acceptance region `A_μ` is measurable. -/
theorem acceptanceRegion_measurableSet (P Q : Measure X) (μ : ℝ) :
    MeasurableSet (acceptanceRegion P Q μ) :=
  measurableSet_le measurable_const (measurable_llr P Q)

/-- Minimal threshold `μ₀(α)` such that `P { x | ln(dP/dQ)(x) ≤ D(P ‖ Q) - μ₀ } ≤ α`. -/
noncomputable def thresholdQuantile (P Q : Measure X) (α : ℝ) : ℝ :=
  sInf { μ : ℝ | P.real { x | llr P Q x ≤ klDivergence P Q - μ } ≤ α }

/-- Unfolding lemma for `thresholdQuantile`. -/
theorem thresholdQuantile_def (P Q : Measure X) (α : ℝ) :
    thresholdQuantile P Q α =
      sInf { μ : ℝ | P.real { x | llr P Q x ≤ klDivergence P Q - μ } ≤ α } :=
  rfl

/-- Standard deviation `r₁(P, Q) = (E_P[(ln(dP/dQ))²] - D(P ‖ Q)²)^{1/2}` of the
log-likelihood ratio under `P`. -/
noncomputable def llrStdDev (P Q : Measure X) : ℝ :=
  Real.sqrt (∫ x, (llr P Q x) ^ 2 ∂P - (klDivergence P Q) ^ 2)

/-- Unfolding lemma for `llrStdDev`. -/
theorem llrStdDev_def (P Q : Measure X) :
    llrStdDev P Q = Real.sqrt (∫ x, (llr P Q x) ^ 2 ∂P - (klDivergence P Q) ^ 2) := rfl

/-- `llrStdDev P Q` is non-negative. -/
theorem llrStdDev_nonneg (P Q : Measure X) :
    0 ≤ llrStdDev P Q :=
  Real.sqrt_nonneg _

/-- Under `EquivMeasures P Q` and square-integrability of `llr P Q`, the centered second moment
`∫ x, (D(P ‖ Q) - ln(dP/dQ)(x))^2 ∂P` equals `∫ x, (ln(dP/dQ)(x))^2 ∂P - D(P ‖ Q)^2`. -/
theorem integral_centered_llr_sq (P Q : Measure X) (h : EquivMeasures P Q)
    (hsq_int : Integrable (fun x ↦ (llr P Q x) ^ 2) P) :
    ∫ x, (klDivergence P Q - llr P Q x) ^ 2 ∂P =
      ∫ x, (llr P Q x) ^ 2 ∂P - (klDivergence P Q) ^ 2 := by
  have := h.isProbP
  have := h.isProbQ
  have hlin_int : Integrable (fun x ↦ 2 * klDivergence P Q * llr P Q x) P :=
    h.integrableLLR.const_mul (2 * klDivergence P Q)
  have hconst_int : Integrable (fun _ : X ↦ (klDivergence P Q) ^ 2) P := integrable_const _
  have hexp :
      (fun x ↦ (klDivergence P Q - llr P Q x) ^ 2) =
        fun x ↦ ((klDivergence P Q) ^ 2 - 2 * klDivergence P Q * llr P Q x) + (llr P Q x) ^ 2 := by
    ext x
    ring
  rw [hexp,
    integral_add (f := fun x ↦ (klDivergence P Q) ^ 2 - 2 * klDivergence P Q * llr P Q x)
      (hconst_int.sub hlin_int) hsq_int,
    integral_sub (f := fun _ : X ↦ (klDivergence P Q) ^ 2) hconst_int hlin_int,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    ← klDivergence_eq_integral_llr P Q h.acPQ]
  ring

/-- Under `EquivMeasures P Q` and square-integrability of `llr P Q`, `r₁(P, Q)^2` equals the
centered second moment `E_P[(D(P ‖ Q) - ln(dP/dQ))^2]`. -/
theorem llrStdDev_sq (P Q : Measure X) (h : EquivMeasures P Q)
    (hsq_int : Integrable (fun x ↦ (llr P Q x) ^ 2) P) :
    (llrStdDev P Q) ^ 2 = ∫ x, (klDivergence P Q - llr P Q x) ^ 2 ∂P := by
  rw [llrStdDev_def, ← integral_centered_llr_sq P Q h hsq_int, Real.sq_sqrt]
  exact integral_nonneg fun x ↦ sq_nonneg _

end DivergenceAndAssumptions

end Papers.arxiv_2302_12684
