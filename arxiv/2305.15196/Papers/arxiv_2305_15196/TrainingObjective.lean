module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v1),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15196.EvaluationMetrics
public import Papers.arxiv_2305_15196.SinkhornAlignment
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Composite Training Objective, Empirical Mini-Batches, and Alternating Optimality

Formalization of Section 3.3 and Appendix E of Joonhun Lee, Myeongho Jeon, Myungjoo Kang, and
Kyunghyun Park, *Feature-aligned N-BEATS with Sinkhorn divergence* (`arXiv:2305.15196v1`):
* `totalTrainingObjective`, `totalTrainingObjective_le_of_memLp_two`,
  `parameterizedTotalTrainingObjective`, `parameterizedTotalTrainingObjective_softmax_le`,
  `parameterizedTotalTrainingObjective_tanh_le`: composite objective `𝐋_λ`.
* `klAlignmentRegularizer`, `klAlignmentRegularizer_nonneg`, `mmdAlignmentRegularizer`,
  `mmdAlignmentRegularizer_nonneg_of_zero_mem`: KL and MMD regularizers and nonnegativity.
* `empiricalInputMeasure`, `empiricalJointMeasure`, `empiricalFeatureMeasure`,
  `memLp_two_id_dirac`, `memLp_two_empiricalInputMeasure`, `forecastingRisk_empiricalJointMeasure`,
  `empiricalAlignmentLoss`, `empiricalAlignmentLoss_eq_sinkhornAlignmentLoss`,
  `empiricalAlignmentLoss_le`, `empirical_sinkhornAlignmentLoss_le`: mini-batch measures,
  finite second moments, risk identity, and bounds.
* `IsAlternatingOptimal`, `IsAlternatingOptimalParam`, `isAlternatingOptimal_of_param`,
  `exists_isAlternatingOptimalParam_witness`: alternating optimality
  and an unconditional non-degenerate witness with strict separation.

## Formalization notes

* `klAlignmentRegularizer` aggregates real-valued `klDiscrepancy`
  (`(InformationTheory.klDiv μ ν).toReal`), whereas `mmdAlignmentRegularizer_nonneg_of_zero_mem`
  guards nonnegativity with finite IPM distance (`MeasureTheory.ipmEDist ≠ ⊤`).
* `empiricalAlignmentLoss` is evaluated on `TauCeti.Probability.empiricalFiniteMeasure` and its
  bound `empirical_sinkhornAlignmentLoss_le` holds unconditionally without moment hypotheses.
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory TauCeti BigOperators
open scoped ENNReal NNReal

/-! ### Composite training objective and baseline divergence regularizers -/

/-- Total training objective `𝐋_λ(Ψ, Ξ_↓, Ξ_↑) := ℒ(𝔉(Ψ, Ξ_↓, Ξ_↑)) + λ ℒ_align(Ψ, Ξ_↑)`. -/
@[nolint defsWithUnderscore]
noncomputable def totalTrainingObjective {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (lam : ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξDown : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)) : ℝ :=
  forecastingRisk P l (nbeatsForecast L ψ ξDown ξUp) +
    lam * sinkhornAlignmentLoss hK L ε σ ψ ξUp P

theorem totalTrainingObjective_def {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (lam : ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξDown : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)) :
    totalTrainingObjective hK L ε lam P l σ ψ ξDown ξUp =
      forecastingRisk P l (nbeatsForecast L ψ ξDown ξUp) +
        lam * sinkhornAlignmentLoss hK L ε σ ψ ξUp P := by rfl

/-- Upper bound on `totalTrainingObjective` for `λ ≥ 0` and finite-second-moment marginals. -/
theorem totalTrainingObjective_le_of_memLp_two {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    {lam : ℝ} (hlam : 0 ≤ lam) {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    (ξDown : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (hσ : LipschitzWith Cσ σ) (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m)) (hmom : ∀ k : Fin K, MemLp id 2 (P k).fst) :
    totalTrainingObjective hK L ε lam P l σ ψ ξDown ξUp ≤
      forecastingRisk P l (nbeatsForecast L ψ ξDown ξUp) +
        lam * (stackAlignmentBoundConst L Cσ Cm CmUp *
          (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
            quadEntropicWasserstein ε (P p.1).fst (P p.2).fst) := by
  rw [totalTrainingObjective_def]
  have halign := sinkhornAlignmentLoss_le_of_memLp_two hK L ε P hσ hψ hξ hmom
  linarith [mul_le_mul_of_nonneg_left halign hlam]

/-- Parameterized composite training objective
`𝐋_λ(Φ, Θ_↓, Θ_↑) := ℒ(𝔉(Φ, Θ_↓, Θ_↑)) + λ ℒ_align(Φ, Θ_↑)`. -/
@[nolint defsWithUnderscore]
noncomputable def parameterizedTotalTrainingObjective {α β γ M K : ℕ} {γDown γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (lam : ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde) (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ) : ℝ :=
  forecastingRisk P l (parameterizedNbeatsForecast L net VDown WDown VUp WUp) +
    lam * parameterizedSinkhornAlignmentLoss hK L ε σ net VUp WUp P

theorem parameterizedTotalTrainingObjective_def {α β γ M K : ℕ} {γDown γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (lam : ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde) (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ) :
    parameterizedTotalTrainingObjective hK L ε lam P l σ net VDown WDown VUp WUp =
      forecastingRisk P l (parameterizedNbeatsForecast L net VDown WDown VUp WUp) +
        lam * parameterizedSinkhornAlignmentLoss hK L ε σ net VUp WUp P := by rfl

/-- Composite training objective bound for `softmax`-normalized (`2 ≤ γ`) N-BEATS networks. -/
theorem parameterizedTotalTrainingObjective_softmax_le {α β γ M K : ℕ}
    {γDown γUp : Fin M → ℕ} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (hγ : 2 ≤ γ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (hmom : ∀ k : Fin K, MemLp id 2 (P k).fst) :
    parameterizedTotalTrainingObjective hK L ε lam P l (softmaxNormalizer hγ)
        net VDown WDown VUp WUp ≤
      forecastingRisk P l (parameterizedNbeatsForecast L net VDown WDown VUp WUp) +
        lam * (stackAlignmentBoundConst L 1 (fun m ↦ annChainLipBound (net m))
            (fun m ↦ matrixEuclideanOpNorm (VUp m * WUp m)) *
          (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
            quadEntropicWasserstein ε (P p.1).fst (P p.2).fst) := by
  rw [parameterizedTotalTrainingObjective_def]
  have halign := parameterizedSinkhornAlignmentLoss_softmax_le hK L ε hγ net VUp WUp P hmom
  linarith [mul_le_mul_of_nonneg_left halign hlam]

/-- Composite training objective bound for `tanh`-normalized N-BEATS networks. -/
theorem parameterizedTotalTrainingObjective_tanh_le {α β γ M K : ℕ}
    {γDown γUp : Fin M → ℕ} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)]
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (hmom : ∀ k : Fin K, MemLp id 2 (P k).fst) :
    parameterizedTotalTrainingObjective hK L ε lam P l tanhNormalizer
        net VDown WDown VUp WUp ≤
      forecastingRisk P l (parameterizedNbeatsForecast L net VDown WDown VUp WUp) +
        lam * (stackAlignmentBoundConst L 1 (fun m ↦ annChainLipBound (net m))
            (fun m ↦ matrixEuclideanOpNorm (VUp m * WUp m)) *
          (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
            quadEntropicWasserstein ε (P p.1).fst (P p.2).fst) := by
  rw [parameterizedTotalTrainingObjective_def]
  have halign := parameterizedSinkhornAlignmentLoss_tanh_le hK L ε net VUp WUp P hmom
  linarith [mul_le_mul_of_nonneg_left halign hlam]

/-- Stack-wise Kullback–Leibler alignment regularizer (Appendix E). -/
@[nolint defsWithUnderscore]
noncomputable def klAlignmentRegularizer {α β γ M K : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}
    (hK : 2 ≤ K) (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) : ℝ :=
  stackwiseDivergenceRegularizer hK L klDiscrepancy σ ψ ξUp P

theorem klAlignmentRegularizer_def {α β γ M K : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}
    (hK : 2 ≤ K) (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) :
    klAlignmentRegularizer hK L σ ψ ξUp P =
      stackwiseDivergenceRegularizer hK L klDiscrepancy σ ψ ξUp P := by rfl

/-- Nonnegativity of `klAlignmentRegularizer` across `K ≥ 2` source domains. -/
theorem klAlignmentRegularizer_nonneg {α β γ M K : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}
    (hK : 2 ≤ K) (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) :
    0 ≤ klAlignmentRegularizer hK L σ ψ ξUp P := by
  rw [klAlignmentRegularizer_def, stackwiseDivergenceRegularizer_def]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  obtain ⟨p, hp⟩ := distinctDomainPairs_nonempty hK
  exact (klDiscrepancy_nonneg _ _).trans (Finset.le_sup' (fun q : Fin K × Fin K ↦
    klDiscrepancy (marginalFeatureMeasure L σ ψ ξUp P m q.1)
      (marginalFeatureMeasure L σ ψ ξUp P m q.2)) hp)

/-- Stack-wise Maximum Mean Discrepancy alignment regularizer over `Fclass` (Appendix E). -/
@[nolint defsWithUnderscore]
noncomputable def mmdAlignmentRegularizer {α β γ M K : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}
    (hK : 2 ≤ K) (L : ℕ) (Fclass : Set (Ztilde → ℝ)) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) : ℝ :=
  stackwiseDivergenceRegularizer hK L (mmdDiscrepancy Fclass) σ ψ ξUp P

theorem mmdAlignmentRegularizer_def {α β γ M K : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}
    (hK : 2 ≤ K) (L : ℕ) (Fclass : Set (Ztilde → ℝ)) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) :
    mmdAlignmentRegularizer hK L Fclass σ ψ ξUp P =
      stackwiseDivergenceRegularizer hK L (mmdDiscrepancy Fclass) σ ψ ξUp P := by rfl

/-- Nonnegativity of `mmdAlignmentRegularizer` when `0 ∈ Fclass` and every distinct-domain
feature pair has finite IPM distance (`ipmEDist ≠ ⊤`). -/
theorem mmdAlignmentRegularizer_nonneg_of_zero_mem {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ)
    {Fclass : Set (Ztilde → ℝ)} (hzero : (0 : Ztilde → ℝ) ∈ Fclass)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (hfin : ∀ m : Fin M, ∀ p ∈ distinctDomainPairs K,
      MeasureTheory.ipmEDist Fclass (marginalFeatureMeasure L σ ψ ξUp P m p.1)
        (marginalFeatureMeasure L σ ψ ξUp P m p.2) ≠ ⊤) :
    0 ≤ mmdAlignmentRegularizer hK L Fclass σ ψ ξUp P := by
  rw [mmdAlignmentRegularizer_def, stackwiseDivergenceRegularizer_def]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  obtain ⟨p, hp⟩ := distinctDomainPairs_nonempty hK
  have hmmd : 0 ≤ mmdDiscrepancy Fclass (marginalFeatureMeasure L σ ψ ξUp P m p.1)
      (marginalFeatureMeasure L σ ψ ξUp P m p.2) := by
    rw [mmdDiscrepancy_def]
    set μ := marginalFeatureMeasure L σ ψ ξUp P m p.1
    set ν := marginalFeatureMeasure L σ ψ ξUp P m p.2
    set S : Set ℝ := (fun f : Ztilde → ℝ ↦ ∫ x, f x ∂μ - ∫ y, f y ∂ν) '' Fclass
    have h0_mem : (0 : ℝ) ∈ S := ⟨0, hzero, by simp⟩
    have hS_bdd : BddAbove S := ⟨MeasureTheory.ipmDist Fclass μ ν, by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨hμf, hνf⟩ := MeasureTheory.integrable_of_ipmEDist_ne_top (hfin m p hp) hf
      exact le_trans (le_abs_self _)
        (MeasureTheory.abs_integral_sub_le_ipmDist hf hμf hνf (hfin m p hp))⟩
    exact le_csSup hS_bdd h0_mem
  exact hmmd.trans (Finset.le_sup' (fun q : Fin K × Fin K ↦
    mmdDiscrepancy Fclass (marginalFeatureMeasure L σ ψ ξUp P m q.1)
      (marginalFeatureMeasure L σ ψ ξUp P m q.2)) hp)

/-! ### Empirical mini-batch measures, forecasting risk, and alignment -/

/-- Empirical mini-batch input distribution `(1 / B) ∑_{b=1}^B δ_{x_b}` on `ℝ^α`, realized via
`TauCeti.Probability.empiricalFiniteMeasure`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalInputMeasure {α B : ℕ}
    (xBatch : Fin B → EuclideanSpace ℝ (Fin α)) : Measure (EuclideanSpace ℝ (Fin α)) :=
  (TauCeti.Probability.empiricalFiniteMeasure xBatch : Measure _)

theorem empiricalInputMeasure_def {α B : ℕ} (xBatch : Fin B → EuclideanSpace ℝ (Fin α)) :
    empiricalInputMeasure xBatch = (B : ℝ≥0∞)⁻¹ • ∑ b : Fin B, Measure.dirac (xBatch b) := by
  rw [empiricalInputMeasure, TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Finset.smul_sum]
  simp

/-- Empirical mini-batch joint distribution `(1 / B) ∑_{b=1}^B δ_{(x_b, y_b)}` on `ℝ^α × ℝ^β`,
realized via `TauCeti.Probability.empiricalFiniteMeasure`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalJointMeasure {α β B : ℕ}
    (batch : Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) :
    Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) :=
  (TauCeti.Probability.empiricalFiniteMeasure batch : Measure _)

theorem empiricalJointMeasure_def {α β B : ℕ}
    (batch : Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) :
    empiricalJointMeasure batch = (B : ℝ≥0∞)⁻¹ • ∑ b : Fin B, Measure.dirac (batch b) := by
  rw [empiricalJointMeasure, TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Finset.smul_sum]
  simp

/-- Empirical mini-batch feature measure
`μ^{m,(k)} := (1 / B) ∑_{b=1}^B δ_{(σ ∘ g^m)(x_b^{(k)})}`, realized via
`TauCeti.Probability.empiricalFiniteMeasure`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalFeatureMeasure {α γ M B : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}
    (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (xBatch : Fin B → EuclideanSpace ℝ (Fin α)) (m : Fin M) : Measure Ztilde :=
  (TauCeti.Probability.empiricalFiniteMeasure
    (fun b ↦ normalizedStackFeature L σ ψ ξUp m (xBatch b)) : Measure Ztilde)

theorem empiricalFeatureMeasure_def {α γ M B : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))}
    (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (xBatch : Fin B → EuclideanSpace ℝ (Fin α)) (m : Fin M) :
    empiricalFeatureMeasure L σ ψ ξUp xBatch m =
      (B : ℝ≥0∞)⁻¹ •
        ∑ b : Fin B, Measure.dirac (normalizedStackFeature L σ ψ ξUp m (xBatch b)) := by
  rw [empiricalFeatureMeasure, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Finset.smul_sum]
  simp

/-- For `B ≥ 1`, every empirical mini-batch joint measure is a probability measure. -/
theorem isProbabilityMeasure_empiricalJointMeasure {α β B : ℕ} (hB : 1 ≤ B)
    (batch : Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) :
    IsProbabilityMeasure (empiricalJointMeasure batch) := by
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  exact TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure batch

/-- First marginal of `empiricalJointMeasure batch` equals
`empiricalInputMeasure (Prod.fst ∘ batch)`. -/
theorem fst_empiricalJointMeasure {α β B : ℕ}
    (batch : Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) :
    (empiricalJointMeasure batch).fst = empiricalInputMeasure (fun b ↦ (batch b).1) := by
  have h := congrArg FiniteMeasure.toMeasure
    (TauCeti.Probability.map_empiricalFiniteMeasure measurable_fst batch)
  simpa [empiricalJointMeasure, empiricalInputMeasure, Measure.fst] using h

/-- Multi-source forecasting risk on mini-batch empirical joint measures equals the uniform
mini-batch average `(1 / (K · B)) ∑_{k,b} l(𝔉(x_b^{(k)}), y_b^{(k)})`. -/
theorem forecastingRisk_empiricalJointMeasure {α β K B : ℕ} (hK : 1 ≤ K) (hB : 1 ≤ B)
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (F : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin β)) :
    forecastingRisk (fun k ↦ empiricalJointMeasure (batches k)) l F =
      ((K : ℝ) * (B : ℝ))⁻¹ *
        ∑ k : Fin K, ∑ b : Fin B, l (F (batches k b).1) (batches k b).2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [forecastingRisk_def]
  have hint : ∀ k : Fin K, ∫ z, l (F z.1) z.2 ∂(empiricalJointMeasure (batches k)) =
      (B : ℝ)⁻¹ * ∑ b : Fin B, l (F (batches k b).1) (batches k b).2 := fun k ↦ by
    rw [empiricalJointMeasure,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    simp
  simp_rw [hint, ← Finset.mul_sum]
  set S : ℝ := ∑ k : Fin K, ∑ b : Fin B, l (F (batches k b).1) (batches k b).2
  apply mul_left_cancel₀ (mul_pos hK_pos hB_pos).ne'
  have hL : (K : ℝ) * (B : ℝ) * ((K : ℝ)⁻¹ * ((B : ℝ)⁻¹ * S)) = S := by
    rw [mul_assoc (K : ℝ), mul_left_comm (B : ℝ), mul_inv_cancel_left₀ hK_pos.ne',
      mul_inv_cancel_left₀ hB_pos.ne']
  exact hL.trans (mul_inv_cancel_left₀ (mul_pos hK_pos hB_pos).ne' S).symm

/-- Under a measurable normalized stack feature map `σ ∘ g^m`, `empiricalFeatureMeasure` equals the
pushforward marginal feature measure of `empiricalJointMeasure`. -/
theorem empiricalFeatureMeasure_eq_marginalFeatureMeasure {α β γ M K B : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (m : Fin M) (k : Fin K) (hmeas : Measurable (normalizedStackFeature L σ ψ ξUp m)) :
    empiricalFeatureMeasure L σ ψ ξUp (fun b ↦ (batches k b).1) m =
      marginalFeatureMeasure L σ ψ ξUp (fun k' ↦ empiricalJointMeasure (batches k')) m k := by
  have h := congrArg FiniteMeasure.toMeasure
    (TauCeti.Probability.map_empiricalFiniteMeasure hmeas (fun b ↦ (batches k b).1))
  simpa [empiricalFeatureMeasure, marginalFeatureMeasure_def, fst_empiricalJointMeasure,
    empiricalInputMeasure, Function.comp_def] using h.symm

/-- Every Dirac measure on `ℝ^α` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_dirac {α : ℕ} (x : EuclideanSpace ℝ (Fin α)) :
    MemLp (id : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α)) 2 (Measure.dirac x) :=
  memLp_dirac eNorm_lt_top

/-- Every finite empirical input measure on `ℝ^α` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_empiricalInputMeasure {α B : ℕ}
    (xBatch : Fin B → EuclideanSpace ℝ (Fin α)) :
    MemLp id 2 (empiricalInputMeasure xBatch) := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    aestronglyMeasurable_id, empiricalInputMeasure_def, lintegral_smul_measure, smul_eq_mul]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  by_cases hB0 : B = 0
  · subst hB0; simp
  · have hsum_lt : ∀ s : Finset (Fin B),
        (∫⁻ a, ‖a‖ₑ ^ (2 : ℝ≥0∞).toReal ∂∑ b ∈ s, Measure.dirac (xBatch b)) < ∞ := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, lintegral_add_measure,
            lintegral_dirac' _ ((continuous_eNorm.measurable).pow_const _)]
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) eNorm_ne_top,
            ih⟩
    exact (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hB0)).lt_top
      (hsum_lt Finset.univ)).ne

/-- Empirical mini-batch Sinkhorn alignment loss
`∑_{m=1}^M max_{i ≠ j} Ŵ_{ε,Z̃}(μ^{m,(i)}, μ^{m,(j)})`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalAlignmentLoss {α β γ M K B : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) : ℝ :=
  ∑ m : Fin M,
    (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
      quadSinkhornDivergence ε
        (empiricalFeatureMeasure L σ ψ ξUp (fun b ↦ (batches p.1 b).1) m)
        (empiricalFeatureMeasure L σ ψ ξUp (fun b ↦ (batches p.2 b).1) m)

theorem empiricalAlignmentLoss_def {α β γ M K B : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) :
    empiricalAlignmentLoss hK L ε σ ψ ξUp batches =
      ∑ m : Fin M,
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadSinkhornDivergence ε
            (empiricalFeatureMeasure L σ ψ ξUp (fun b ↦ (batches p.1 b).1) m)
            (empiricalFeatureMeasure L σ ψ ξUp (fun b ↦ (batches p.2 b).1) m) := by rfl

/-- Under measurable normalized stack feature maps, `empiricalAlignmentLoss` equals
`sinkhornAlignmentLoss` evaluated on the empirical mini-batch joint measures. -/
theorem empiricalAlignmentLoss_eq_sinkhornAlignmentLoss {α β γ M K B : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (hmeas : ∀ m : Fin M, Measurable (normalizedStackFeature L σ ψ ξUp m)) :
    empiricalAlignmentLoss hK L ε σ ψ ξUp batches =
      sinkhornAlignmentLoss hK L ε σ ψ ξUp (fun k ↦ empiricalJointMeasure (batches k)) := by
  rw [empiricalAlignmentLoss_def, sinkhornAlignmentLoss_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sup'_congr (distinctDomainPairs_nonempty hK) rfl fun p _ ↦ ?_
  rw [empiricalFeatureMeasure_eq_marginalFeatureMeasure L σ ψ ξUp batches m p.1 (hmeas m),
    empiricalFeatureMeasure_eq_marginalFeatureMeasure L σ ψ ξUp batches m p.2 (hmeas m)]

/-- Unconditional mini-batch upper bound on `empiricalAlignmentLoss`. -/
theorem empiricalAlignmentLoss_le {α β γ M K B : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (hB : 1 ≤ B) (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0} {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (hσ : LipschitzWith Cσ σ) (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m)) :
    empiricalAlignmentLoss hK L ε σ ψ ξUp batches ≤
      stackAlignmentBoundConst L Cσ Cm CmUp *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε
            (empiricalInputMeasure (fun b ↦ (batches p.1 b).1))
            (empiricalInputMeasure (fun b ↦ (batches p.2 b).1)) := by
  rw [empiricalAlignmentLoss_eq_sinkhornAlignmentLoss hK L ε σ ψ ξUp batches
    (fun m ↦ measurable_normalizedStackFeature L hσ hψ hξ m)]
  have hprob : ∀ k, IsProbabilityMeasure (empiricalJointMeasure (batches k)) :=
    fun k ↦ isProbabilityMeasure_empiricalJointMeasure hB (batches k)
  simpa only [fst_empiricalJointMeasure] using sinkhornAlignmentLoss_le_of_memLp_two hK L ε
    (fun k ↦ empiricalJointMeasure (batches k)) hσ hψ hξ
    (fun k ↦ by rw [fst_empiricalJointMeasure]; exact memLp_two_empiricalInputMeasure _)

/-- **Mini-batch empirical Sinkhorn alignment bound**: expanded form of `empiricalAlignmentLoss_le`
across `K ≥ 2` source domains and `B ≥ 1` mini-batch samples. -/
theorem empirical_sinkhornAlignmentLoss_le {α β γ M K B : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (hB : 1 ≤ B) (L : ℕ) (ε : ℝ≥0)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0} {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (batches : Fin K → Fin B → EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))
    (hσ : LipschitzWith Cσ σ) (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m)) :
    (∑ m : Fin M,
      (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
        quadSinkhornDivergence ε
          (empiricalFeatureMeasure L σ ψ ξUp (fun b ↦ (batches p.1 b).1) m)
          (empiricalFeatureMeasure L σ ψ ξUp (fun b ↦ (batches p.2 b).1) m)) ≤
      stackAlignmentBoundConst L Cσ Cm CmUp *
        (distinctDomainPairs K).sup' (distinctDomainPairs_nonempty hK) fun p ↦
          quadEntropicWasserstein ε
            (empiricalInputMeasure (fun b ↦ (batches p.1 b).1))
            (empiricalInputMeasure (fun b ↦ (batches p.2 b).1)) :=
  empiricalAlignmentLoss_le hK hB L ε batches hσ hψ hξ

/-! ### Alternating optimality -/

/-- Alternating optimality condition: `(ξDownStar, ξUpStar)` minimizes forecasting risk for fixed
`ψStar`, while `ψStar` minimizes `totalTrainingObjective` for fixed `(ξDownStar, ξUpStar)`. -/
@[nolint defsWithUnderscore]
def IsAlternatingOptimal {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (lam : ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψClass : Set (Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)))
    (ξDownClass : Set (Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β)))
    (ξUpClass : Set (Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)))
    (ψStar : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξDownStar : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξUpStar : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)) : Prop :=
  ψStar ∈ ψClass ∧ ξDownStar ∈ ξDownClass ∧ ξUpStar ∈ ξUpClass ∧
    (∀ ξDown ∈ ξDownClass, ∀ ξUp ∈ ξUpClass,
      forecastingRisk P l (nbeatsForecast L ψStar ξDownStar ξUpStar) ≤
        forecastingRisk P l (nbeatsForecast L ψStar ξDown ξUp)) ∧
    (∀ ψ ∈ ψClass,
      totalTrainingObjective hK L ε lam P l σ ψStar ξDownStar ξUpStar ≤
        totalTrainingObjective hK L ε lam P l σ ψ ξDownStar ξUpStar)

@[simp]
theorem isAlternatingOptimal_iff {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (lam : ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψClass : Set (Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)))
    (ξDownClass : Set (Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β)))
    (ξUpClass : Set (Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)))
    (ψStar : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξDownStar : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξUpStar : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)) :
    IsAlternatingOptimal hK L ε lam P l σ ψClass ξDownClass ξUpClass ψStar ξDownStar ξUpStar ↔
      ψStar ∈ ψClass ∧ ξDownStar ∈ ξDownClass ∧ ξUpStar ∈ ξUpClass ∧
        (∀ ξDown ∈ ξDownClass, ∀ ξUp ∈ ξUpClass,
          forecastingRisk P l (nbeatsForecast L ψStar ξDownStar ξUpStar) ≤
            forecastingRisk P l (nbeatsForecast L ψStar ξDown ξUp)) ∧
        (∀ ψ ∈ ψClass,
          totalTrainingObjective hK L ε lam P l σ ψStar ξDownStar ξUpStar ≤
            totalTrainingObjective hK L ε lam P l σ ψ ξDownStar ξUpStar) := by rfl

/-- Parameterized alternating optimality condition over `(net, WDown, WUp)` with fixed basis
matrices `VDown`, `VUp`. -/
@[nolint defsWithUnderscore]
def IsAlternatingOptimalParam {α β γ M K : ℕ} {γDown γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (lam : ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (netClass : Set (Fin M → NeuralNetwork.ANNChain α γ))
    (WDownClass : Set (∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ))
    (WUpClass : Set (∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ))
    (netStar : Fin M → NeuralNetwork.ANNChain α γ)
    (WDownStar : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (WUpStar : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ) : Prop :=
  netStar ∈ netClass ∧ WDownStar ∈ WDownClass ∧ WUpStar ∈ WUpClass ∧
    (∀ WDown ∈ WDownClass, ∀ WUp ∈ WUpClass,
      forecastingRisk P l (parameterizedNbeatsForecast L netStar VDown WDownStar VUp WUpStar) ≤
        forecastingRisk P l (parameterizedNbeatsForecast L netStar VDown WDown VUp WUp)) ∧
    (∀ net ∈ netClass,
      parameterizedTotalTrainingObjective hK L ε lam P l σ
          netStar VDown WDownStar VUp WUpStar ≤
        parameterizedTotalTrainingObjective hK L ε lam P l σ
          net VDown WDownStar VUp WUpStar)

@[simp]
theorem isAlternatingOptimalParam_iff {α β γ M K : ℕ} {γDown γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (hK : 2 ≤ K) (L : ℕ) (ε : ℝ≥0) (lam : ℝ)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (netClass : Set (Fin M → NeuralNetwork.ANNChain α γ))
    (WDownClass : Set (∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ))
    (WUpClass : Set (∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ))
    (netStar : Fin M → NeuralNetwork.ANNChain α γ)
    (WDownStar : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (WUpStar : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ) :
    IsAlternatingOptimalParam hK L ε lam P l σ VDown VUp
        netClass WDownClass WUpClass netStar WDownStar WUpStar ↔
      netStar ∈ netClass ∧ WDownStar ∈ WDownClass ∧ WUpStar ∈ WUpClass ∧
        (∀ WDown ∈ WDownClass, ∀ WUp ∈ WUpClass,
          forecastingRisk P l (parameterizedNbeatsForecast L netStar VDown WDownStar VUp WUpStar) ≤
            forecastingRisk P l (parameterizedNbeatsForecast L netStar VDown WDown VUp WUp)) ∧
        (∀ net ∈ netClass,
          parameterizedTotalTrainingObjective hK L ε lam P l σ
              netStar VDown WDownStar VUp WUpStar ≤
            parameterizedTotalTrainingObjective hK L ε lam P l σ
              net VDown WDownStar VUp WUpStar) := by rfl

/-- Parameterized alternating optimality induces operator-level `IsAlternatingOptimal` on the
corresponding image classes of ReLU extractors and basis-expansion branches. -/
theorem isAlternatingOptimal_of_param {α β γ M K : ℕ} {γDown γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} {hK : 2 ≤ K} {L : ℕ} {ε : ℝ≥0} {lam : ℝ}
    {P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))}
    {l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ}
    {VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ}
    {netClass : Set (Fin M → NeuralNetwork.ANNChain α γ)}
    {WDownClass : Set (∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)}
    {WUpClass : Set (∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)}
    {netStar : Fin M → NeuralNetwork.ANNChain α γ}
    {WDownStar : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ}
    {WUpStar : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ}
    (hopt : IsAlternatingOptimalParam hK L ε lam P l σ VDown VUp
      netClass WDownClass WUpClass netStar WDownStar WUpStar) :
    IsAlternatingOptimal hK L ε lam P l σ
      ((fun net m ↦ annChainReluEval (net m)) '' netClass)
      ((fun WDown m ↦ basisLinearOp (VDown m) (WDown m)) '' WDownClass)
      ((fun WUp m ↦ basisLinearOp (VUp m) (WUp m)) '' WUpClass)
      (fun m ↦ annChainReluEval (netStar m))
      (fun m ↦ basisLinearOp (VDown m) (WDownStar m))
      (fun m ↦ basisLinearOp (VUp m) (WUpStar m)) := by
  rcases hopt with ⟨hnet, hWDown, hWUp, hforecast, htotal⟩
  have hfn : ∀ (net : Fin M → NeuralNetwork.ANNChain α γ)
      (WD : ∀ m, Matrix (Fin (γDown m)) (Fin γ) ℝ)
      (WU : ∀ m, Matrix (Fin (γUp m)) (Fin γ) ℝ),
      parameterizedNbeatsForecast L net VDown WD VUp WU =
        nbeatsForecast L (fun m ↦ annChainReluEval (net m))
          (fun m ↦ basisLinearOp (VDown m) (WD m)) (fun m ↦ basisLinearOp (VUp m) (WU m)) :=
    fun _ _ _ ↦ funext fun _ ↦ parameterizedNbeatsForecast_def _ _ _ _ _ _ _
  refine ⟨⟨netStar, hnet, rfl⟩, ⟨WDownStar, hWDown, rfl⟩, ⟨WUpStar, hWUp, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨WD, hWD, rfl⟩ _ ⟨WU, hWU, rfl⟩; dsimp only; rw [← hfn, ← hfn]
    exact hforecast WD hWD WU hWU
  · rintro _ ⟨net, hn, rfl⟩; dsimp only; have h := htotal net hn
    simp_rw [parameterizedTotalTrainingObjective_def, hfn, parameterizedSinkhornAlignmentLoss_def,
      ← totalTrainingObjective_def] at h; exact h

/-- Unconditional non-degenerate witness certifying `IsAlternatingOptimalParam` and
`IsAlternatingOptimal` with non-singleton parameter classes, distinct source marginals, and
strict separation (`<`) in both subproblems. -/
theorem exists_isAlternatingOptimalParam_witness :
    ∃ (P : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (VDown : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (VUp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (netClass : Set (Fin 2 → NeuralNetwork.ANNChain 2 2))
      (WDownClass : Set (Fin 2 → Matrix (Fin 1) (Fin 2) ℝ))
      (WUpClass : Set (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ))
      (netStar netAlt : Fin 2 → NeuralNetwork.ANNChain 2 2)
      (WDownStar WDownAlt : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ)
      (WUpStar WUpAlt : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let l : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun yhat y ↦ ‖yhat - y‖ ^ 2
      let σ := softmaxNormalizer (by decide : 2 ≤ 2)
      (∀ k, IsProbabilityMeasure (P k)) ∧
      (P 0).fst ≠ (P 1).fst ∧
      netStar ≠ netAlt ∧ WDownStar ≠ WDownAlt ∧ WUpStar ≠ WUpAlt ∧
      netClass = {netStar, netAlt} ∧
      WDownClass = {WDownStar, WDownAlt} ∧
      WUpClass = {WUpStar, WUpAlt} ∧
      0 < forecastingRisk P l (parameterizedNbeatsForecast 2 netStar VDown WDownAlt VUp WUpStar) ∧
      forecastingRisk P l (parameterizedNbeatsForecast 2 netStar VDown WDownStar VUp WUpStar) <
        forecastingRisk P l (parameterizedNbeatsForecast 2 netStar VDown WDownAlt VUp WUpStar) ∧
      0 < parameterizedSinkhornAlignmentLoss (by decide : 2 ≤ 2) 2 1 σ netAlt VUp WUpStar P ∧
      parameterizedTotalTrainingObjective (by decide : 2 ≤ 2) 2 1 1 P l σ
          netStar VDown WDownStar VUp WUpStar <
        parameterizedTotalTrainingObjective (by decide : 2 ≤ 2) 2 1 1 P l σ
          netAlt VDown WDownStar VUp WUpStar ∧
      IsAlternatingOptimalParam (by decide : 2 ≤ 2) 2 1 1 P l σ VDown VUp
        netClass WDownClass WUpClass netStar WDownStar WUpStar ∧
      IsAlternatingOptimal (by decide : 2 ≤ 2) 2 1 1 P l σ
        ((fun net m ↦ annChainReluEval (net m)) '' netClass)
        ((fun WDown m ↦ basisLinearOp (VDown m) (WDown m)) '' WDownClass)
        ((fun WUp m ↦ basisLinearOp (VUp m) (WUp m)) '' WUpClass)
        (fun m ↦ annChainReluEval (netStar m))
        (fun m ↦ basisLinearOp (VDown m) (WDownStar m))
        (fun m ↦ basisLinearOp (VUp m) (WUpStar m)) := by
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let x1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let P : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    fun k ↦ if k = 0 then Measure.dirac (x0, 0) else Measure.dirac (x1, 0)
  let VDown : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let VUp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let netStar : Fin 2 → NeuralNetwork.ANNChain 2 2 :=
    fun _ ↦ NeuralNetwork.ANNChain.single ⟨0, fun _ ↦ 1⟩
  let netAlt : Fin 2 → NeuralNetwork.ANNChain 2 2 :=
    fun _ ↦ NeuralNetwork.ANNChain.single ⟨1, 0⟩
  let WDownStar : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ 0
  let WDownAlt : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0
  let WUpStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let WUpAlt : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let netClass : Set (Fin 2 → NeuralNetwork.ANNChain 2 2) := {netStar, netAlt}
  let WDownClass : Set (Fin 2 → Matrix (Fin 1) (Fin 2) ℝ) := {WDownStar, WDownAlt}
  let WUpClass : Set (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) := {WUpStar, WUpAlt}
  let l : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun yhat y ↦ ‖yhat - y‖ ^ 2
  let σ := softmaxNormalizer (by decide : 2 ≤ 2)
  let c0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hprob : ∀ k : Fin 2, IsProbabilityMeasure (P k) := fun k ↦ by
    by_cases hk : k = 0 <;> simp only [P, hk, ↓reduceIte] <;> infer_instance
  have hfst : ∀ k : Fin 2, (P k).fst = if k = 0 then Measure.dirac x0 else Measure.dirac x1 :=
    fun k ↦ by
      ext s hs
      fin_cases k <;>
        simp [P, Measure.fst_apply hs, Measure.dirac_apply' _ (hs.preimage measurable_fst),
          Measure.dirac_apply' _ hs] <;> rfl
  have hx_ne : x0 ≠ x1 := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x0, x1] at hc
  have hfst_ne : (P 0).fst ≠ (P 1).fst := by
    intro h
    have hm := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m {x0}) h
    simp [hfst, hx_ne] at hm
  have hnetStar_eval : ∀ m x, annChainReluEval (netStar m) x = c0 := fun m x ↦ by
    ext i
    simp [netStar, c0, NeuralNetwork.relu_def]
  have hnetAlt_0 : ∀ m, annChainReluEval (netAlt m) 0 = 0 := fun m ↦ by
    ext i
    simp [netAlt, NeuralNetwork.relu_def]
  have hnetAlt_x1 : ∀ m, annChainReluEval (netAlt m) x1 = x1 := fun m ↦ by
    ext i
    fin_cases i <;> simp [netAlt, x1, NeuralNetwork.relu_def]
  have hnet_ne : netStar ≠ netAlt := by
    intro h
    have h0 := congrArg (fun net ↦ (annChainReluEval (net 0) 0) 0) h
    rw [hnetStar_eval 0 0, hnetAlt_0 0] at h0
    simp [c0] at h0
  have hWD_ne : WDownStar ≠ WDownAlt := by
    intro h
    have h0 := congrArg (fun W ↦ W 0 0 0) h
    simp [WDownStar, WDownAlt] at h0
  have hWU_ne : WUpStar ≠ WUpAlt := by
    intro h
    have h0 := congrArg (fun W ↦ W 0 0 0) h
    simp [WUpStar, WUpAlt] at h0
  have hrisk_zero : ∀ net WUp,
      forecastingRisk P l (parameterizedNbeatsForecast 2 net VDown WDownStar VUp WUp) = 0 := by
    intro net WUp
    have hpred : ∀ x, parameterizedNbeatsForecast 2 net VDown WDownStar VUp WUp x = 0 := fun x ↦ by
      rw [parameterizedNbeatsForecast_def, nbeatsForecast_def]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [stackForecast_def]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [basisLinearOp_apply, WDownStar]
    rw [forecastingRisk_def]
    have h0 : ∀ k : Fin 2, ∫ z, l (parameterizedNbeatsForecast 2 net VDown WDownStar VUp WUp z.1)
        z.2 ∂(P k) = 0 := fun k ↦ by
      fin_cases k <;> simp [P, hpred, l]
    simp [h0]
  have hrisk_alt_pos :
      0 < forecastingRisk P l (parameterizedNbeatsForecast 2 netStar VDown WDownAlt VUp WUpStar)
        := by
    have hpred : ∀ x, parameterizedNbeatsForecast 2 netStar VDown WDownAlt VUp WUpStar x =
        WithLp.toLp 2 (fun _ ↦ (4 : ℝ)) := fun x ↦ by
      rw [parameterizedNbeatsForecast_def, nbeatsForecast_def, Fin.sum_univ_two]
      ext i
      fin_cases i
      simp [stackForecast_def, hnetStar_eval, basisLinearOp_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, VDown, WDownAlt, c0, Matrix.mulVec, dotProduct]
      norm_num
    have hl_val : ∀ x, l (parameterizedNbeatsForecast 2 netStar VDown WDownAlt VUp WUpStar x) 0 =
        16 := fun x ↦ by
      rw [hpred x]
      simp only [l, sub_zero]
      rw [PiLp.norm_sq_eq_of_L2]
      simp
      norm_num
    have hr :
        forecastingRisk P l (parameterizedNbeatsForecast 2 netStar VDown WDownAlt VUp WUpStar) =
          16 := by
      rw [forecastingRisk_def, Fin.sum_univ_two]
      simp [P, hl_val]
      norm_num
    linarith
  have hrisk_lt :
      forecastingRisk P l (parameterizedNbeatsForecast 2 netStar VDown WDownStar VUp WUpStar) <
        forecastingRisk P l (parameterizedNbeatsForecast 2 netStar VDown WDownAlt VUp WUpStar) := by
    rw [hrisk_zero]
    exact hrisk_alt_pos
  have halign_star :
      parameterizedSinkhornAlignmentLoss (by decide : 2 ≤ 2) 2 1 σ netStar VUp WUpStar P = 0 := by
    rw [parameterizedSinkhornAlignmentLoss_def, sinkhornAlignmentLoss_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm : ∀ k : Fin 2, marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netStar n))
        (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m k = Measure.dirac (σ c0) := fun k ↦ by
      rw [marginalFeatureMeasure_def]
      have hconst : normalizedStackFeature 2 σ (fun n ↦ annChainReluEval (netStar n))
          (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) m = fun _ ↦ σ c0 := by
        ext1 x; simp [normalizedStackFeature_apply, stackFeatureMap_apply, hnetStar_eval]
      rw [hconst, hfst k]
      split_ifs <;> exact Measure.map_dirac _
    have hall : ∀ p ∈ distinctDomainPairs 2,
        quadSinkhornDivergence 1
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netStar n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m p.1)
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netStar n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m p.2) = 0 := fun p _ ↦ by
      rw [hm p.1, hm p.2, quadSinkhornDivergence_self]
    exact le_antisymm (Finset.sup'_le _ _ fun p hp ↦ (hall p hp).le)
      (by obtain ⟨p, hp⟩ := distinctDomainPairs_nonempty (by decide : 2 ≤ 2)
          exact (hall p hp).symm.le.trans (Finset.le_sup' (f := fun q : Fin 2 × Fin 2 ↦
            quadSinkhornDivergence 1
              (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netStar n))
                (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m q.1)
              (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netStar n))
                (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m q.2)) hp))
  have hσ_ne : σ 0 ≠ σ x1 := by
    intro h
    have hc := congrArg (fun z : openUnitBox 2 ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
    simp only [σ, coe_softmaxNormalizer, softmaxVec_apply, PiLp.zero_apply, Real.exp_zero,
      Fin.sum_univ_two, Fin.isValue] at hc
    have h1 : (x1 0 : ℝ) = 1 := by simp [x1]
    have h2 : (x1 1 : ℝ) = 0 := by simp [x1]
    rw [h1, h2, Real.exp_zero] at hc
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hpos : 0 < Real.exp 1 + 1 := by linarith
    have hmul := congrArg (fun t ↦ 2 * (Real.exp 1 + 1) * t) hc
    field_simp [hpos.ne'] at hmul
    linarith
  have halign_alt_pos :
      0 < parameterizedSinkhornAlignmentLoss (by decide : 2 ≤ 2) 2 1 σ netAlt VUp WUpStar P := by
    have hres_id : ∀ n, residualOp (annChainReluEval (netAlt n))
        (basisLinearOp (VUp n) (WUpStar n)) = id := fun n ↦ by
      ext1 x
      simp [residualOp_apply, basisLinearOp_apply, WUpStar]
    have hfeat : ∀ m x, normalizedStackFeature 2 σ (fun n ↦ annChainReluEval (netAlt n))
        (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) m x = σ (annChainReluEval (netAlt m) x) :=
      fun m x ↦ by
        simp only [normalizedStackFeature_apply, stackFeatureMap_apply]
        have hstk : stackInput 2 (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) m x = x := by
          fin_cases m <;> dsimp only
          · exact stackInput_zero 2 _ _ (by decide) x
          · rw [show (⟨1, by decide⟩ : Fin 2) = ⟨0 + 1, by decide⟩ from rfl, stackInput_succ,
              stackInput_zero 2 _ _ (by decide) x, hres_id 0]
            simp
        rw [hstk, hres_id m]
        simp
    have hm : ∀ m k, marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
        (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m k =
        if k = 0 then Measure.dirac (σ 0) else Measure.dirac (σ x1) := fun m k ↦ by
      rw [marginalFeatureMeasure_def, hfst k]
      split_ifs
      · rw [Measure.map_dirac, hfeat m x0, show x0 = 0 from rfl, hnetAlt_0 m]
      · rw [Measure.map_dirac, hfeat m x1, hnetAlt_x1 m]
    have hm0 : ∀ m, marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
        (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m 0 = Measure.dirac (σ 0) := fun m ↦ by
      simp [hm]
    have hm1 : ∀ m, marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
        (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m 1 = Measure.dirac (σ x1) := fun m ↦ by
      simp [hm]
    have hdd_nonneg : ∀ u v : openUnitBox 2,
        0 ≤ quadSinkhornDivergence 1 (Measure.dirac u) (Measure.dirac v) := fun u v ↦ by
      rw [quadSinkhornDivergence_def,
        MeasureTheory.sinkhornDivergence_dirac_dirac measurable_quadTransportCost]
      simp [quadTransportCost_apply]
    have hdir_nonneg : ∀ p : Fin 2 × Fin 2, ∀ m : Fin 2,
        0 ≤ quadSinkhornDivergence 1
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m p.1)
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P m p.2) := fun p m ↦ by
      rw [hm m p.1, hm m p.2]
      split_ifs <;> exact hdd_nonneg _ _
    have h01_pos : 0 < quadSinkhornDivergence 1 (Measure.dirac (σ 0)) (Measure.dirac (σ x1)) := by
      rw [quadSinkhornDivergence_def,
        MeasureTheory.sinkhornDivergence_dirac_dirac measurable_quadTransportCost]
      simp only [quadTransportCost_apply, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_div, sub_zero,
        ENNReal.toReal_ofReal (sq_nonneg _)]
      exact sq_pos_of_pos (dist_pos.mpr hσ_ne)
    rw [parameterizedSinkhornAlignmentLoss_def, sinkhornAlignmentLoss_def, Fin.sum_univ_two]
    have hterm0 : 0 < (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
        fun p ↦ quadSinkhornDivergence 1
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P 0 p.1)
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P 0 p.2) := by
      refine lt_of_lt_of_le ?_ (Finset.le_sup' (f := fun p : Fin 2 × Fin 2 ↦
          quadSinkhornDivergence 1
            (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
              (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P 0 p.1)
            (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
              (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P 0 p.2))
        (mem_distinctDomainPairs_iff (p := (0, 1)).mpr (by decide)))
      simpa only [hm0, hm1] using h01_pos
    have hterm1 : 0 ≤ (distinctDomainPairs 2).sup' (distinctDomainPairs_nonempty (by decide))
        fun p ↦ quadSinkhornDivergence 1
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P 1 p.1)
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P 1 p.2) := by
      obtain ⟨p, hp⟩ := distinctDomainPairs_nonempty (by decide : 2 ≤ 2)
      exact (hdir_nonneg p 1).trans (Finset.le_sup' (f := fun q : Fin 2 × Fin 2 ↦
        quadSinkhornDivergence 1
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P 1 q.1)
          (marginalFeatureMeasure 2 σ (fun n ↦ annChainReluEval (netAlt n))
            (fun n ↦ basisLinearOp (VUp n) (WUpStar n)) P 1 q.2)) hp)
    linarith
  have hobj_lt :
      parameterizedTotalTrainingObjective (by decide : 2 ≤ 2) 2 1 1 P l σ
          netStar VDown WDownStar VUp WUpStar <
        parameterizedTotalTrainingObjective (by decide : 2 ≤ 2) 2 1 1 P l σ
          netAlt VDown WDownStar VUp WUpStar := by
    rw [parameterizedTotalTrainingObjective_def, parameterizedTotalTrainingObjective_def,
      hrisk_zero, hrisk_zero, halign_star]
    linarith
  have hoptParam : IsAlternatingOptimalParam (by decide : 2 ≤ 2) 2 1 1 P l σ VDown VUp
      netClass WDownClass WUpClass netStar WDownStar WUpStar := by
    refine ⟨Set.mem_insert _ _, Set.mem_insert _ _, Set.mem_insert _ _, ?_, ?_⟩
    · intro WDown _ WUp _
      rw [hrisk_zero]
      exact forecastingRisk_nonneg P (fun yhat y ↦ sq_nonneg _) _
    · intro net hn
      rcases hn with rfl | rfl
      · exact le_rfl
      · exact hobj_lt.le
  exact ⟨P, VDown, VUp, netClass, WDownClass, WUpClass, netStar, netAlt,
    WDownStar, WDownAlt, WUpStar, WUpAlt, hprob, hfst_ne, hnet_ne, hWD_ne, hWU_ne,
    rfl, rfl, rfl, hrisk_alt_pos, hrisk_lt, halign_alt_pos, hobj_lt,
    hoptParam, isAlternatingOptimal_of_param hoptParam⟩

end Papers.arxiv_2305_15196
