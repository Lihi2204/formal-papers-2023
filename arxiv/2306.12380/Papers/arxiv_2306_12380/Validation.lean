module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir M. Perlaza, Iñaki Esnaola, Gaetan
   Bisson, H. Vincent Poor, "On the Validation of Gibbs Algorithms: Training Datasets, Test
   Datasets and their Aggregation", arXiv:2306.12380 (v1), https://arxiv.org/abs/2306.12380v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12380.Sensitivity

/-!
# Validation of Gibbs Algorithms: Training Datasets, Test Datasets, and Aggregation

This module formalizes Sections IV-A through IV-C of *On the Validation of Gibbs Algorithms:
Training Datasets, Test Datasets and their Aggregation* (`arXiv:2306.12380v1`) by Samir M.
Perlaza, Iñaki Esnaola, Gaetan Bisson, and H. Vincent Poor on the canonical
`TauCeti.boltzmannEntropy` carrier (Section IV-D on homogeneous priors and Jeffreys divergence is
formalized in `Papers.arxiv_2306_12380.SpecialCases`):

1. **Dataset aggregation and empirical risk decomposition**:
   - Constituent datasets $z_1 \in (X \times Y)^{n_1}$ and $z_2 \in (X \times Y)^{n_2}$ aggregate
     into $z_0 = (z_1, z_2) = z_1 \mathbin{++} z_2 \in (X \times Y)^{n_0}$ with $n_0 = n_1 + n_2$.
   - Exact convex combination decompositions in $[0, +\infty]$ for the empirical risk
     (`Papers.arxiv_2306_12380.empiricalRisk_append`) and the expected empirical risk
     (`Papers.arxiv_2306_12380.expectedEmpiricalRisk_append`, requiring no integrability
     hypotheses).
2. **Gibbs algorithms trained on constituent datasets**:
   - Training error (`Papers.arxiv_2306_12380.trainingError`) and test error
     (`Papers.arxiv_2306_12380.testError`).
   - Closed-form expression for the difference between test error and training error of two Gibbs
     algorithms trained on constituent datasets (,
     `Papers.arxiv_2306_12380.expectedEmpiricalRisk_gibbsMeasure_sub_self`,
     `Papers.arxiv_2306_12380.expectedEmpiricalRisk_gibbsMeasure_sub_self_indexed`), holding in
     `EReal` even when the test error is $+\infty$.
   - Closed-form expression for the expected empirical risk difference of two constituent Gibbs
     algorithms evaluated on the aggregated dataset $z_0$ (,
     `Papers.arxiv_2306_12380.expectedEmpiricalRisk_append_gibbsMeasure_sub`).
3. **Averaging Gibbs measures**:
   - Closed-form expression for the expected empirical risk gap on $z_0$ between a convex mixture
     $\alpha P^{(Q_1, \lambda_1)}_{\Theta \mid Z = z_1} +
     (1 - \alpha) P^{(Q_2, \lambda_2)}_{\Theta \mid Z = z_2}$ and the aggregated Gibbs algorithm
     $P^{(Q_0, \lambda_0)}_{\Theta \mid Z = z_0}$ (,
     `Papers.arxiv_2306_12380.expectedEmpiricalRisk_append_convex_comb_sub_gibbsMeasure`),
     holding even when constituent risks on $z_0$ are $+\infty$.
   - Alternative characterization of $\mathsf{R}_{z_0}(P_2) - \mathsf{R}_{z_0}(P_1)$ via the
     aggregated Gibbs algorithm $\mathsf{GA}_0$ (,
     `Papers.arxiv_2306_12380.expectedEmpiricalRisk_append_gibbsMeasure_sub_via_aggregated`).
4. **Gibbs algorithms trained on aggregated datasets**:
   - Closed-form expression for the excess empirical risk $\mathsf{R}_{z_i}(P_0) -
     \mathsf{R}_{z_i}(P_i)$ of the aggregated Gibbs algorithm on dataset $z_i$ for
     $i \in \{0, 1, 2\}$ (,
     `Papers.arxiv_2306_12380.expectedEmpiricalRisk_gibbsMeasure_aggregated_sub`,
     `Papers.arxiv_2306_12380.expectedEmpiricalRisk_gibbsMeasure_aggregated_sub_indexed`).

## Main declarations

- `Papers.arxiv_2306_12380.empiricalRisk_append`,
  `Papers.arxiv_2306_12380.expectedEmpiricalRisk_append`: Lemma 4.
- `Papers.arxiv_2306_12380.trainingError`, `Papers.arxiv_2306_12380.testError`: training and
  test expected empirical risks.
- `Papers.arxiv_2306_12380.expectedEmpiricalRisk_gibbsMeasure_sub_self`,
  `Papers.arxiv_2306_12380.expectedEmpiricalRisk_gibbsMeasure_sub_self_indexed`: Theorem 2.
- `Papers.arxiv_2306_12380.expectedEmpiricalRisk_append_gibbsMeasure_sub`: Theorem 3.
- `Papers.arxiv_2306_12380.expectedEmpiricalRisk_append_convex_comb_sub_gibbsMeasure`: Theorem 4.
- `Papers.arxiv_2306_12380.expectedEmpiricalRisk_append_gibbsMeasure_sub_via_aggregated`:
  Corollary 1.
- `Papers.arxiv_2306_12380.expectedEmpiricalRisk_gibbsMeasure_aggregated_sub`,
  `Papers.arxiv_2306_12380.expectedEmpiricalRisk_gibbsMeasure_aggregated_sub_indexed`: Theorem 5.

## Source correspondence

- `CameraReady-ISIT2023.tex` (`arXiv:2306.12380v1`):
  - Lemma :
    `empiricalRisk_append`, `expectedEmpiricalRisk_append`.
  - Theorem : `trainingError`, `testError`,
    `expectedEmpiricalRisk_gibbsMeasure_sub_self`,
    `expectedEmpiricalRisk_gibbsMeasure_sub_self_indexed`.
  - Theorem :
    `expectedEmpiricalRisk_append_gibbsMeasure_sub`.
  - Theorem :
    `expectedEmpiricalRisk_append_convex_comb_sub_gibbsMeasure`.
  - Corollary :
    `expectedEmpiricalRisk_append_gibbsMeasure_sub_via_aggregated`.
  - Theorem :
    `expectedEmpiricalRisk_gibbsMeasure_aggregated_sub`,
    `expectedEmpiricalRisk_gibbsMeasure_aggregated_sub_indexed`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_12380

/-! ### Section IV: Dataset Aggregation and Empirical Risk Decomposition -/

section DatasetAggregation

variable {M X Y : Type*}

/-- **Decomposition of empirical risk under dataset aggregation**: for the aggregated dataset
$z_0 = z_1 \mathbin{++} z_2$ with sizes
$n_1 = |z_1|$, $n_2 = |z_2|$, and $n_0 = |z_1 \mathbin{++} z_2| = n_1 + n_2$, the empirical risk
satisfies for all $\theta \in M$:
$$\mathsf{L}_{z_1 \mathbin{++} z_2}(\theta) =
\frac{n_1}{n_0} \mathsf{L}_{z_1}(\theta) + \frac{n_2}{n_0} \mathsf{L}_{z_2}(\theta)$$
in $[0, +\infty]$. -/
theorem empiricalRisk_append (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z₁ z₂ : List (X × Y)) (θ : M) :
    empiricalRisk f ℓ (z₁ ++ z₂) θ =
      (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) * empiricalRisk f ℓ z₁ θ +
        (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) * empiricalRisk f ℓ z₂ θ := by
  calc empiricalRisk f ℓ (z₁ ++ z₂) θ
      = ((z₁ ++ z₂).length : ℝ≥0∞)⁻¹ * (totalLoss f ℓ z₁ θ + totalLoss f ℓ z₂ θ) := by
        rw [empiricalRisk_eq_inv_length_mul_totalLoss, totalLoss_append]
    _ = ((z₁ ++ z₂).length : ℝ≥0∞)⁻¹ *
          ((z₁.length : ℝ≥0∞) * empiricalRisk f ℓ z₁ θ +
            (z₂.length : ℝ≥0∞) * empiricalRisk f ℓ z₂ θ) := by
        rw [length_mul_empiricalRisk, length_mul_empiricalRisk]
    _ = (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) * empiricalRisk f ℓ z₁ θ +
          (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) * empiricalRisk f ℓ z₂ θ := by
        rw [mul_add, div_eq_mul_inv, div_eq_mul_inv]
        ring

variable [MeasurableSpace M]

/-- **Decomposition of expected empirical risk under dataset aggregation**: for any measure $P$
on $M$ under which $\mathsf{L}_{z_1}$ is $P$-a.e.
measurable,
$$\mathsf{R}_{z_1 \mathbin{++} z_2}(P) =
\frac{n_1}{n_0} \mathsf{R}_{z_1}(P) + \frac{n_2}{n_0} \mathsf{R}_{z_2}(P)$$
in $[0, +\infty]$, requiring no integrability hypotheses. -/
theorem expectedEmpiricalRisk_append (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z₁ z₂ : List (X × Y))
    (P : Measure M) (hm₁ : AEMeasurable (empiricalRisk f ℓ z₁) P) :
    expectedEmpiricalRisk f ℓ (z₁ ++ z₂) P =
      (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) * expectedEmpiricalRisk f ℓ z₁ P +
        (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) * expectedEmpiricalRisk f ℓ z₂ P := by
  by_cases h0 : z₁ ++ z₂ = []
  · rcases List.append_eq_nil_iff.1 h0 with ⟨rfl, rfl⟩
    simp
  · have hn₀ : ((z₁ ++ z₂).length : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_iff.2 h0).ne'
    have hc₁ : (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn₀
    have hc₂ : (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn₀
    rw [expectedEmpiricalRisk_def, expectedEmpiricalRisk_def, expectedEmpiricalRisk_def]
    simp_rw [empiricalRisk_append f ℓ z₁ z₂]
    rw [lintegral_add_left' (hm₁.const_mul _), lintegral_const_mul' _ _ hc₁,
      lintegral_const_mul' _ _ hc₂]

end DatasetAggregation

/-! ### Section IV-A: Gibbs Algorithms Trained on Constituent Datasets -/

section ConstituentDatasets

variable {M X Y : Type*} [MeasurableSpace M]

/-- The **training expected empirical risk** (training error)
$\mathsf{R}_z\bigl(P^{(Q, \lambda)}_{\Theta \mid Z = z}\bigr) \in [0, +\infty]$ induced by the
Gibbs algorithm trained on dataset $z$ with parameters $(Q, \lambda)$. -/
noncomputable def trainingError (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M)
    (z : List (X × Y)) (lam : ℝ) : ℝ≥0∞ :=
  expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam)

/-- Definitional unfolding of `trainingError`. -/
lemma trainingError_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M) (z : List (X × Y))
    (lam : ℝ) :
    trainingError f ℓ Q z lam = expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) :=
  rfl

/-- The **test expected empirical risk** (test error)
$\mathsf{R}_{z_{\mathrm{test}}}\bigl(P^{(Q, \lambda)}_{\Theta \mid Z = z_{\mathrm{train}}}\bigr)
\in [0, +\infty]$ induced on a test dataset $z_{\mathrm{test}}$ by the Gibbs algorithm trained on
$z_{\mathrm{train}}$ with parameters $(Q, \lambda)$. -/
noncomputable def testError (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M)
    (z_train : List (X × Y)) (lam : ℝ) (z_test : List (X × Y)) : ℝ≥0∞ :=
  expectedEmpiricalRisk f ℓ z_test (gibbsMeasure f ℓ Q z_train lam)

/-- Definitional unfolding of `testError`. -/
lemma testError_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M) (z_train : List (X × Y))
    (lam : ℝ) (z_test : List (X × Y)) :
    testError f ℓ Q z_train lam z_test =
      expectedEmpiricalRisk f ℓ z_test (gibbsMeasure f ℓ Q z_train lam) :=
  rfl

/-- Evaluating `testError` on the training dataset itself recovers `trainingError`. -/
@[simp]
lemma testError_self (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M) (z : List (X × Y))
    (lam : ℝ) :
    testError f ℓ Q z lam z = trainingError f ℓ Q z lam :=
  rfl

/-- When $\lambda_i \in \mathcal{K}_{Q_i, z_i}$, the difference between the test error of
$\mathsf{GA}_j$ on dataset $z_i$ and the training error of $\mathsf{GA}_i$ on dataset $z_i$ equals
the sensitivity $\mathsf{S}_{Q_i, \lambda_i}\bigl(z_i, P^{(Q_j, \lambda_j)}_{\Theta \mid Z = z_j}
\bigr)$. -/
lemma testError_sub_trainingError_eq_sensitivity {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Qᵢ Qⱼ : Measure M} {zᵢ zⱼ : List (X × Y)} {lamᵢ lamⱼ : ℝ}
    (hlamᵢ : lamᵢ ∈ admissibleRegSet f ℓ Qᵢ zᵢ) :
    (testError f ℓ Qⱼ zⱼ lamⱼ zᵢ : EReal) - (trainingError f ℓ Qᵢ zᵢ lamᵢ : EReal) =
      sensitivity f ℓ Qᵢ lamᵢ zᵢ (gibbsMeasure f ℓ Qⱼ zⱼ lamⱼ) :=
  (sensitivity_of_mem hlamᵢ _).symm

/-- **Training and test error relation for Gibbs algorithms on constituent datasets**: if $Q_j
\ll Q_i$, $\lambda_i \in
\mathcal{K}_{Q_i, z_i}$, $\lambda_j \in \mathcal{K}_{Q_j, z_j}$, $\mathsf{R}_{z_i}(P_i) \ne
+\infty$, and $D(P_j \Vert Q_i) \ne +\infty$, then
$$\mathsf{R}_{z_i}(P_j) - \mathsf{R}_{z_i}(P_i) =
\lambda_i \Bigl( D(P_i \Vert Q_i) + D(P_j \Vert P_i) - D(P_j \Vert Q_i) \Bigr)$$
in `EReal`, holding even when the test error $\mathsf{R}_{z_i}(P_j)$ is $+\infty$ or
$D(P_j \Vert Q_i) = -\infty$. -/
theorem expectedEmpiricalRisk_gibbsMeasure_sub_self {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Qᵢ Qⱼ : Measure M} [NeZero Qᵢ] [NeZero Qⱼ] (hQ : Qⱼ ≪ Qᵢ) {zᵢ zⱼ : List (X × Y)}
    (hQᵢfin : Qᵢ {θ | empiricalRisk f ℓ zᵢ θ = ⊤} = 0)
    (hQⱼfin : Qⱼ {θ | empiricalRisk f ℓ zⱼ θ = ⊤} = 0)
    (hmeasᵢ : AEMeasurable (empiricalRisk f ℓ zᵢ) Qᵢ)
    (hmeasⱼ : AEMeasurable (empiricalRisk f ℓ zⱼ) Qⱼ) {lamᵢ lamⱼ : ℝ}
    (hlamᵢ : lamᵢ ∈ admissibleRegSet f ℓ Qᵢ zᵢ)
    (hlamⱼ : lamⱼ ∈ admissibleRegSet f ℓ Qⱼ zⱼ)
    (hRᵢᵢ : expectedEmpiricalRisk f ℓ zᵢ (gibbsMeasure f ℓ Qᵢ zᵢ lamᵢ) ≠ ⊤)
    (hEnt_top : TauCeti.boltzmannEntropy Qᵢ (gibbsMeasure f ℓ Qⱼ zⱼ lamⱼ) ≠ ⊤) :
    (expectedEmpiricalRisk f ℓ zᵢ (gibbsMeasure f ℓ Qⱼ zⱼ lamⱼ) : EReal) -
      (expectedEmpiricalRisk f ℓ zᵢ (gibbsMeasure f ℓ Qᵢ zᵢ lamᵢ) : EReal) =
        (lamᵢ : EReal) * (TauCeti.boltzmannEntropy Qᵢ (gibbsMeasure f ℓ Qᵢ zᵢ lamᵢ) +
          TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Qᵢ zᵢ lamᵢ)
            (gibbsMeasure f ℓ Qⱼ zⱼ lamⱼ) -
          TauCeti.boltzmannEntropy Qᵢ (gibbsMeasure f ℓ Qⱼ zⱼ lamⱼ)) := by
  have : IsProbabilityMeasure (gibbsMeasure f ℓ Qⱼ zⱼ lamⱼ) :=
    isProbabilityMeasure_gibbsMeasure hQⱼfin hmeasⱼ hlamⱼ
  have hPⱼQᵢ : gibbsMeasure f ℓ Qⱼ zⱼ lamⱼ ≪ Qᵢ :=
    (gibbsMeasure_absolutelyContinuous f ℓ Qⱼ zⱼ lamⱼ).trans hQ
  simpa [sensitivity_of_mem hlamᵢ] using
    sensitivity_eq_mul_boltzmannEntropy hPⱼQᵢ hQᵢfin hmeasᵢ hlamᵢ hRᵢᵢ hEnt_top

/-- Indexed formulation of Theorem 2: if $Q_1$
and $Q_2$ are mutually absolutely continuous nonzero measures with $D(P_j \Vert Q_i) \ne +\infty$,
then for all $i \in \{1, 2\}$ and $j \in \{1, 2\} \setminus \{i\}$, equation `\eqref{EqPizza018}`
holds in `EReal`, even when $\mathsf{R}_{z_i}(P_j) = +\infty$ or $D(P_j \Vert Q_i) = -\infty$. -/
theorem expectedEmpiricalRisk_gibbsMeasure_sub_self_indexed {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : ℕ → Measure M} [NeZero (Q 1)] [NeZero (Q 2)] (hQ₁₂ : Q 1 ≪ Q 2) (hQ₂₁ : Q 2 ≪ Q 1)
    {z : ℕ → List (X × Y)} {lam : ℕ → ℝ}
    (hQfin : ∀ i ∈ ({1, 2} : Set ℕ), Q i {θ | empiricalRisk f ℓ (z i) θ = ⊤} = 0)
    (hmeas : ∀ i ∈ ({1, 2} : Set ℕ), AEMeasurable (empiricalRisk f ℓ (z i)) (Q i))
    (hlam : ∀ i ∈ ({1, 2} : Set ℕ), lam i ∈ admissibleRegSet f ℓ (Q i) (z i))
    (hR : ∀ i ∈ ({1, 2} : Set ℕ),
      expectedEmpiricalRisk f ℓ (z i) (gibbsMeasure f ℓ (Q i) (z i) (lam i)) ≠ ⊤)
    (hEnt_top : ∀ i ∈ ({1, 2} : Set ℕ), ∀ j ∈ ({1, 2} : Set ℕ) \ {i},
      TauCeti.boltzmannEntropy (Q i) (gibbsMeasure f ℓ (Q j) (z j) (lam j)) ≠ ⊤)
    {i j : ℕ} (hi : i ∈ ({1, 2} : Set ℕ)) (hj : j ∈ ({1, 2} : Set ℕ) \ {i}) :
    (expectedEmpiricalRisk f ℓ (z i) (gibbsMeasure f ℓ (Q j) (z j) (lam j)) : EReal) -
      (expectedEmpiricalRisk f ℓ (z i) (gibbsMeasure f ℓ (Q i) (z i) (lam i)) : EReal) =
        (lam i : EReal) * (TauCeti.boltzmannEntropy (Q i) (gibbsMeasure f ℓ (Q i) (z i) (lam i)) +
          TauCeti.boltzmannEntropy (gibbsMeasure f ℓ (Q i) (z i) (lam i))
            (gibbsMeasure f ℓ (Q j) (z j) (lam j)) -
          TauCeti.boltzmannEntropy (Q i) (gibbsMeasure f ℓ (Q j) (z j) (lam j))) := by
  rcases hi with rfl | rfl <;> rcases hj.1 with rfl | rfl
  · exact absurd rfl hj.2
  · exact expectedEmpiricalRisk_gibbsMeasure_sub_self hQ₂₁ (hQfin 1 (by simp))
      (hQfin 2 (by simp)) (hmeas 1 (by simp)) (hmeas 2 (by simp)) (hlam 1 (by simp))
      (hlam 2 (by simp)) (hR 1 (by simp)) (hEnt_top 1 (by simp) 2 hj)
  · exact expectedEmpiricalRisk_gibbsMeasure_sub_self hQ₁₂ (hQfin 2 (by simp))
      (hQfin 1 (by simp)) (hmeas 2 (by simp)) (hmeas 1 (by simp)) (hlam 2 (by simp))
      (hlam 1 (by simp)) (hR 2 (by simp)) (hEnt_top 2 (by simp) 1 hj)
  · exact absurd rfl hj.2

/-- **Comparison of two constituent Gibbs algorithms on the aggregated dataset**: if $Q_1$ and
$Q_2$ are
mutually absolutely continuous nonzero measures and not both cross-risks $\mathsf{R}_{z_1}(P_2)$
and $\mathsf{R}_{z_2}(P_1)$ are $+\infty$, then for $z_0 = z_1 \mathbin{++} z_2$,
$$\mathsf{R}_{z_0}(P_2) - \mathsf{R}_{z_0}(P_1) =
\frac{n_1}{n_0}\lambda_1 \bigl(D(P_1 \Vert Q_1) + D(P_2 \Vert P_1) - D(P_2 \Vert Q_1)\bigr) -
\frac{n_2}{n_0}\lambda_2 \bigl(D(P_2 \Vert Q_2) + D(P_1 \Vert P_2) - D(P_1 \Vert Q_2)\bigr)$$
in `EReal`. -/
theorem expectedEmpiricalRisk_append_gibbsMeasure_sub {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q₁ Q₂ : Measure M} [NeZero Q₁] [NeZero Q₂] (hQ₁₂ : Q₁ ≪ Q₂) (hQ₂₁ : Q₂ ≪ Q₁)
    {z₁ z₂ : List (X × Y)}
    (hQ₁fin : Q₁ {θ | empiricalRisk f ℓ z₁ θ = ⊤} = 0)
    (hQ₂fin : Q₂ {θ | empiricalRisk f ℓ z₂ θ = ⊤} = 0)
    (hmeas₁ : AEMeasurable (empiricalRisk f ℓ z₁) Q₁)
    (hmeas₂ : AEMeasurable (empiricalRisk f ℓ z₂) Q₂) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ ∈ admissibleRegSet f ℓ Q₁ z₁)
    (hlam₂ : lam₂ ∈ admissibleRegSet f ℓ Q₂ z₂)
    (hR₁₁ : expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤)
    (hR₂₂ : expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊤)
    (hNotBoth : expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊤ ∨
      expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤)
    (hEnt₂₁_top : TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊤)
    (hEnt₁₂_top : TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤) :
    (expectedEmpiricalRisk f ℓ (z₁ ++ z₂) (gibbsMeasure f ℓ Q₂ z₂ lam₂) : EReal) -
      (expectedEmpiricalRisk f ℓ (z₁ ++ z₂) (gibbsMeasure f ℓ Q₁ z₁ lam₁) : EReal) =
        (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₁ : ℝ) : EReal) *
          (TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁) +
            TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₁ z₁ lam₁)
              (gibbsMeasure f ℓ Q₂ z₂ lam₂) -
            TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂)) -
        (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₂ : ℝ) : EReal) *
          (TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂) +
            TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₂ z₂ lam₂)
              (gibbsMeasure f ℓ Q₁ z₁ lam₁) -
            TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁)) := by
  by_cases h0 : z₁ ++ z₂ = []
  · rcases List.append_eq_nil_iff.1 h0 with ⟨rfl, rfl⟩
    simp
  · have hn₀ : ((z₁ ++ z₂).length : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_iff.2 h0).ne'
    have hc₁_ne_top : (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn₀
    have hc₂_ne_top : (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn₀
    have hP₁Q₁ := gibbsMeasure_absolutelyContinuous f ℓ Q₁ z₁ lam₁
    have hP₂Q₂ := gibbsMeasure_absolutelyContinuous f ℓ Q₂ z₂ lam₂
    have hR₂ := expectedEmpiricalRisk_append f ℓ z₁ z₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂)
      (hmeas₁.mono_ac (hP₂Q₂.trans hQ₂₁))
    have hR₁ := expectedEmpiricalRisk_append f ℓ z₁ z₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁)
      (hmeas₁.mono_ac hP₁Q₁)
    have hS₁ := expectedEmpiricalRisk_gibbsMeasure_sub_self hQ₂₁ hQ₁fin hQ₂fin hmeas₁ hmeas₂
      hlam₁ hlam₂ hR₁₁ hEnt₂₁_top
    have hS₂ := expectedEmpiricalRisk_gibbsMeasure_sub_self hQ₁₂ hQ₂fin hQ₁fin hmeas₂ hmeas₁
      hlam₂ hlam₁ hR₂₂ hEnt₁₂_top
    by_cases hR₁₂ : expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂) = ⊤
    · have hR₂₁ : expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤ :=
        hNotBoth.resolve_left (not_not.2 hR₁₂)
      have hz₁ : z₁ ≠ [] := by
        rintro rfl
        simp at hR₁₂
      have hc₁_pos : 0 < (z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) :=
        div_pos (Nat.cast_pos.2 (List.length_pos_iff.2 hz₁))
          (Nat.cast_pos.2 (List.length_pos_iff.2 h0))
      have hc₁_ne : (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) ≠ 0 :=
        ENNReal.div_ne_zero.2
          ⟨Nat.cast_ne_zero.2 (List.length_pos_iff.2 hz₁).ne', ENNReal.natCast_ne_top _⟩
      have hR₀₂_top : expectedEmpiricalRisk f ℓ (z₁ ++ z₂) (gibbsMeasure f ℓ Q₂ z₂ lam₂) = ⊤ := by
        rw [hR₂, hR₁₂, ENNReal.mul_top hc₁_ne, top_add]
      have hR₀₁_ne : expectedEmpiricalRisk f ℓ (z₁ ++ z₂) (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤ := by
        rw [hR₁]
        exact ENNReal.add_ne_top.2
          ⟨ENNReal.mul_ne_top hc₁_ne_top hR₁₁, ENNReal.mul_ne_top hc₂_ne_top hR₂₁⟩
      have hmul₁ : (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₁ : ℝ) : EReal) *
          (TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁) +
            TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₁ z₁ lam₁)
              (gibbsMeasure f ℓ Q₂ z₂ lam₂) -
            TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂)) = ⊤ := by
        rw [EReal.coe_mul, mul_assoc, ← hS₁, hR₁₂, EReal.coe_ennreal_top,
          ← EReal.coe_ennreal_toReal hR₁₁, EReal.top_sub_coe, EReal.coe_mul_top_of_pos hc₁_pos]
      have hmul₂ : (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₂ : ℝ) : EReal) *
          (TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂) +
            TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₂ z₂ lam₂)
              (gibbsMeasure f ℓ Q₁ z₁ lam₁) -
            TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁)) =
          (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) *
            ((expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal -
              (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal) : ℝ) :
            EReal) := by
        rw [EReal.coe_mul, mul_assoc, ← hS₂, ← EReal.coe_ennreal_toReal hR₂₁,
          ← EReal.coe_ennreal_toReal hR₂₂, ← EReal.coe_sub, ← EReal.coe_mul]
      rw [hR₀₂_top, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hR₀₁_ne, EReal.top_sub_coe,
        hmul₁, hmul₂, EReal.top_sub_coe]
    · by_cases hR₂₁ : expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁) = ⊤
      · have hz₂ : z₂ ≠ [] := by
          rintro rfl
          simp at hR₂₁
        have hc₂_pos : 0 < (z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) :=
          div_pos (Nat.cast_pos.2 (List.length_pos_iff.2 hz₂))
            (Nat.cast_pos.2 (List.length_pos_iff.2 h0))
        have hc₂_ne : (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) ≠ 0 :=
          ENNReal.div_ne_zero.2
            ⟨Nat.cast_ne_zero.2 (List.length_pos_iff.2 hz₂).ne', ENNReal.natCast_ne_top _⟩
        have hR₀₁_top :
            expectedEmpiricalRisk f ℓ (z₁ ++ z₂) (gibbsMeasure f ℓ Q₁ z₁ lam₁) = ⊤ := by
          rw [hR₁, hR₂₁, ENNReal.mul_top hc₂_ne, add_top]
        have hR₀₂_ne :
            expectedEmpiricalRisk f ℓ (z₁ ++ z₂) (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊤ := by
          rw [hR₂]
          exact ENNReal.add_ne_top.2
            ⟨ENNReal.mul_ne_top hc₁_ne_top hR₁₂, ENNReal.mul_ne_top hc₂_ne_top hR₂₂⟩
        have hmul₁ : (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₁ : ℝ) : EReal) *
            (TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁) +
              TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₁ z₁ lam₁)
                (gibbsMeasure f ℓ Q₂ z₂ lam₂) -
              TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂)) =
            (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) *
              ((expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal -
                (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal) : ℝ) :
              EReal) := by
          rw [EReal.coe_mul, mul_assoc, ← hS₁, ← EReal.coe_ennreal_toReal hR₁₂,
            ← EReal.coe_ennreal_toReal hR₁₁, ← EReal.coe_sub, ← EReal.coe_mul]
        have hmul₂ : (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₂ : ℝ) : EReal) *
            (TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂) +
              TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₂ z₂ lam₂)
                (gibbsMeasure f ℓ Q₁ z₁ lam₁) -
              TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁)) = ⊤ := by
          rw [EReal.coe_mul, mul_assoc, ← hS₂, hR₂₁, EReal.coe_ennreal_top,
            ← EReal.coe_ennreal_toReal hR₂₂, EReal.top_sub_coe, EReal.coe_mul_top_of_pos hc₂_pos]
        rw [hR₀₁_top, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hR₀₂_ne, EReal.sub_top,
          hmul₁, hmul₂, EReal.sub_top]
      · have hS₁_fin :
            (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂) : EReal) -
              (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁) : EReal) =
            (((expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal -
              (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal : ℝ) :
              EReal) := by
          rw [← EReal.coe_ennreal_toReal hR₁₂, ← EReal.coe_ennreal_toReal hR₁₁, EReal.coe_sub]
        have hS₂_fin :
            (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁) : EReal) -
              (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂) : EReal) =
            (((expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal -
              (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal : ℝ) :
              EReal) := by
          rw [← EReal.coe_ennreal_toReal hR₂₁, ← EReal.coe_ennreal_toReal hR₂₂, EReal.coe_sub]
        have hmul₁ : (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₁ : ℝ) : EReal) *
            (TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁) +
              TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₁ z₁ lam₁)
                (gibbsMeasure f ℓ Q₂ z₂ lam₂) -
              TauCeti.boltzmannEntropy Q₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂)) =
            (((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ) *
              ((expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal -
                (expectedEmpiricalRisk f ℓ z₁ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal) : ℝ) :
              EReal) := by
          rw [EReal.coe_mul, mul_assoc, ← hS₁, hS₁_fin, ← EReal.coe_mul]
        have hmul₂ : (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) * lam₂ : ℝ) : EReal) *
            (TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂) +
              TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₂ z₂ lam₂)
                (gibbsMeasure f ℓ Q₁ z₁ lam₁) -
              TauCeti.boltzmannEntropy Q₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁)) =
            (((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ) *
              ((expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal -
                (expectedEmpiricalRisk f ℓ z₂ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal) : ℝ) :
              EReal) := by
          rw [EReal.coe_mul, mul_assoc, ← hS₂, hS₂_fin, ← EReal.coe_mul]
        have hc₁ : (z₁.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) =
            ENNReal.ofReal ((z₁.length : ℝ) / ((z₁ ++ z₂).length : ℝ)) := by
          rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (List.length_pos_iff.2 h0)),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        have hc₂ : (z₂.length : ℝ≥0∞) / ((z₁ ++ z₂).length : ℝ≥0∞) =
            ENNReal.ofReal ((z₂.length : ℝ) / ((z₁ ++ z₂).length : ℝ)) := by
          rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (List.length_pos_iff.2 h0)),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        rw [hR₂, hR₁, hmul₁, hmul₂, hc₁, hc₂, EReal.coe_ennreal_add, EReal.coe_ennreal_add,
          EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul,
          EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left (by positivity),
          EReal.coe_ennreal_ofReal, max_eq_left (by positivity),
          ← EReal.coe_ennreal_toReal hR₁₂, ← EReal.coe_ennreal_toReal hR₂₂,
          ← EReal.coe_ennreal_toReal hR₁₁, ← EReal.coe_ennreal_toReal hR₂₁]
        norm_cast
        ring

end ConstituentDatasets

/-! ### Section IV-B: Averaging Gibbs Measures -/

section AveragingGibbsMeasures

variable {M X Y : Type*} [MeasurableSpace M]

private lemma boltzmannEntropy_sub_ne_bot {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q₀ P : Measure M} [NeZero Q₀] [IsProbabilityMeasure P] {z₀ : List (X × Y)}
    (hQ₀fin : Q₀ {θ | empiricalRisk f ℓ z₀ θ = ⊤} = 0)
    (hmeas₀ : AEMeasurable (empiricalRisk f ℓ z₀) Q₀) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ admissibleRegSet f ℓ Q₀ z₀)
    (hEnt_top : TauCeti.boltzmannEntropy Q₀ P ≠ ⊤) :
    TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀) P -
      TauCeti.boltzmannEntropy Q₀ P ≠ ⊥ := by
  have : IsProbabilityMeasure (gibbsMeasure f ℓ Q₀ z₀ lam₀) :=
    isProbabilityMeasure_gibbsMeasure hQ₀fin hmeas₀ hlam₀
  by_cases hbot : TauCeti.boltzmannEntropy Q₀ P = ⊥
  · rw [hbot, EReal.sub_bot TauCeti.boltzmannEntropy_ne_bot]
    exact top_ne_bot
  · rw [boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure P (gibbsMeasure f ℓ Q₀ z₀ lam₀),
      ← EReal.coe_toReal hEnt_top hbot]
    by_cases hkl : InformationTheory.klDiv P (gibbsMeasure f ℓ Q₀ z₀ lam₀) = ⊤
    · rw [hkl, EReal.coe_ennreal_top, EReal.top_sub_coe]
      exact top_ne_bot
    · rw [← EReal.coe_ennreal_toReal hkl, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _

private lemma boltzmannEntropy_sub_eq_top_of_expectedEmpiricalRisk_eq_top {f : M → X → Y}
    {ℓ : Y → Y → ℝ≥0∞} {Q₀ P : Measure M} [NeZero Q₀] [IsProbabilityMeasure P] (hPQ₀ : P ≪ Q₀)
    {z₀ : List (X × Y)} (hQ₀fin : Q₀ {θ | empiricalRisk f ℓ z₀ θ = ⊤} = 0)
    (hmeas₀ : AEMeasurable (empiricalRisk f ℓ z₀) Q₀) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ admissibleRegSet f ℓ Q₀ z₀)
    (hEnt_top : TauCeti.boltzmannEntropy Q₀ P ≠ ⊤)
    (hRP : expectedEmpiricalRisk f ℓ z₀ P = ⊤) :
    TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀) P -
      TauCeti.boltzmannEntropy Q₀ P = ⊤ := by
  have : IsProbabilityMeasure (gibbsMeasure f ℓ Q₀ z₀ lam₀) :=
    isProbabilityMeasure_gibbsMeasure hQ₀fin hmeas₀ hlam₀
  by_cases hbot : TauCeti.boltzmannEntropy Q₀ P = ⊥
  · rw [hbot, EReal.sub_bot TauCeti.boltzmannEntropy_ne_bot]
  · have h := boltzmannEntropy_gibbsMeasure_right hPQ₀ hQ₀fin hmeas₀ hlam₀ hEnt_top hbot
    rw [hRP, EReal.coe_ennreal_top, logPartitionFun_eq_logPartition hQ₀fin hmeas₀ hlam₀,
      EReal.coe_mul_top_of_pos (one_div_pos.2 hlam₀.1), EReal.coe_add_top,
      EReal.top_add_of_ne_bot hbot] at h
    rw [h, ← EReal.coe_toReal hEnt_top hbot, EReal.top_sub_coe]

private lemma boltzmannEntropy_gibbsMeasure_right_fin {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q₀ P : Measure M} [NeZero Q₀] [IsProbabilityMeasure P] (hPQ₀ : P ≪ Q₀) {z₀ : List (X × Y)}
    (hQ₀fin : Q₀ {θ | empiricalRisk f ℓ z₀ θ = ⊤} = 0)
    (hmeas₀ : AEMeasurable (empiricalRisk f ℓ z₀) Q₀) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ admissibleRegSet f ℓ Q₀ z₀)
    (hEnt_top : TauCeti.boltzmannEntropy Q₀ P ≠ ⊤)
    (hRP : expectedEmpiricalRisk f ℓ z₀ P ≠ ⊤) :
    TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀) P ≠ ⊤ ∧
      TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀) P ≠ ⊥ := by
  have hbot : TauCeti.boltzmannEntropy Q₀ P ≠ ⊥ :=
    boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hPQ₀ hQ₀fin hmeas₀ hlam₀ hRP
  have h := boltzmannEntropy_gibbsMeasure_right hPQ₀ hQ₀fin hmeas₀ hlam₀ hEnt_top hbot
  rw [logPartitionFun_eq_logPartition hQ₀fin hmeas₀ hlam₀, ← EReal.coe_ennreal_toReal hRP,
    ← EReal.coe_toReal hEnt_top hbot, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at h
  rw [h]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- **Expected empirical risk of a convex combination of constituent Gibbs measures on the
aggregated dataset**: assume
$Q_1 \ll Q_0$ and $Q_2 \ll Q_0$, $\lambda_i \in \mathcal{K}_{Q_i, z_i}$, $\mathsf{R}_{z_0}(P_0)
\ne +\infty$, and $D(P_1 \Vert Q_0) \ne +\infty$, $D(P_2 \Vert Q_0) \ne +\infty$. Then for all
$\alpha \in [0, 1]$,
$$\mathsf{R}_{z_0}\bigl(\alpha P_1 + (1 - \alpha) P_2\bigr) - \mathsf{R}_{z_0}(P_0) =
\lambda_0 \Bigl( D(P_0 \Vert Q_0) + \alpha \bigl(D(P_1 \Vert P_0) - D(P_1 \Vert Q_0)\bigr) +
(1 - \alpha) \bigl(D(P_2 \Vert P_0) - D(P_2 \Vert Q_0)\bigr) \Bigr)$$
in `EReal`, holding even when $\mathsf{R}_{z_0}(P_1)$ or $\mathsf{R}_{z_0}(P_2)$ is $+\infty$, or
$D(P_1 \Vert Q_0)$ or $D(P_2 \Vert Q_0)$ is $-\infty$. -/
theorem expectedEmpiricalRisk_append_convex_comb_sub_gibbsMeasure {f : M → X → Y}
    {ℓ : Y → Y → ℝ≥0∞} {Q₀ Q₁ Q₂ : Measure M} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (hQ₁₀ : Q₁ ≪ Q₀) (hQ₂₀ : Q₂ ≪ Q₀) {z₀ z₁ z₂ : List (X × Y)}
    (hQ₀fin : Q₀ {θ | empiricalRisk f ℓ z₀ θ = ⊤} = 0)
    (hQ₁fin : Q₁ {θ | empiricalRisk f ℓ z₁ θ = ⊤} = 0)
    (hQ₂fin : Q₂ {θ | empiricalRisk f ℓ z₂ θ = ⊤} = 0)
    (hmeas₀ : AEMeasurable (empiricalRisk f ℓ z₀) Q₀)
    (hmeas₁ : AEMeasurable (empiricalRisk f ℓ z₁) Q₁)
    (hmeas₂ : AEMeasurable (empiricalRisk f ℓ z₂) Q₂) {lam₀ lam₁ lam₂ : ℝ}
    (hlam₀ : lam₀ ∈ admissibleRegSet f ℓ Q₀ z₀)
    (hlam₁ : lam₁ ∈ admissibleRegSet f ℓ Q₁ z₁)
    (hlam₂ : lam₂ ∈ admissibleRegSet f ℓ Q₂ z₂)
    (hR₀₀ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀) ≠ ⊤)
    (hEnt₁₀_top : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤)
    (hEnt₂₀_top : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊤)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (expectedEmpiricalRisk f ℓ z₀
        (convexCombMeasure α (gibbsMeasure f ℓ Q₁ z₁ lam₁) (gibbsMeasure f ℓ Q₂ z₂ lam₂)) : EReal) -
      (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀) : EReal) =
        (lam₀ : EReal) * (TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀) +
          (α : EReal) * (TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
              (gibbsMeasure f ℓ Q₁ z₁ lam₁) -
            TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁)) +
          ((1 - α : ℝ) : EReal) * (TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
              (gibbsMeasure f ℓ Q₂ z₂ lam₂) -
            TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂))) := by
  have hP₀prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q₀ z₀ lam₀) :=
    isProbabilityMeasure_gibbsMeasure hQ₀fin hmeas₀ hlam₀
  have hP₁prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q₁ z₁ lam₁) :=
    isProbabilityMeasure_gibbsMeasure hQ₁fin hmeas₁ hlam₁
  have hP₂prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q₂ z₂ lam₂) :=
    isProbabilityMeasure_gibbsMeasure hQ₂fin hmeas₂ hlam₂
  have hP₁Q₀ : gibbsMeasure f ℓ Q₁ z₁ lam₁ ≪ Q₀ :=
    (gibbsMeasure_absolutelyContinuous f ℓ Q₁ z₁ lam₁).trans hQ₁₀
  have hP₂Q₀ : gibbsMeasure f ℓ Q₂ z₂ lam₂ ≪ Q₀ :=
    (gibbsMeasure_absolutelyContinuous f ℓ Q₂ z₂ lam₂).trans hQ₂₀
  have ⟨hE₀_top, hE₀_bot⟩ :=
    boltzmannEntropy_gibbsMeasure_ne_top_and_ne_bot hQ₀fin hmeas₀ hlam₀ hR₀₀
  have hS₁ := expectedEmpiricalRisk_gibbsMeasure_sub_self hQ₁₀ hQ₀fin hQ₁fin hmeas₀ hmeas₁
    hlam₀ hlam₁ hR₀₀ hEnt₁₀_top
  have hS₂ := expectedEmpiricalRisk_gibbsMeasure_sub_self hQ₂₀ hQ₀fin hQ₂fin hmeas₀ hmeas₂
    hlam₀ hlam₂ hR₀₀ hEnt₂₀_top
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · simp only [convexCombMeasure_zero, EReal.coe_zero, zero_mul, add_zero, sub_zero,
      EReal.coe_one, one_mul]
    by_cases hEnt₂₀_bot : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) = ⊥
    · have hR₀₂ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) = ⊤ := by
        by_contra hne
        exact boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hP₂Q₀ hQ₀fin hmeas₀ hlam₀
          hne hEnt₂₀_bot
      rw [hR₀₂, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hR₀₀, EReal.top_sub_coe,
        hEnt₂₀_bot, EReal.sub_bot TauCeti.boltzmannEntropy_ne_bot,
        ← EReal.coe_toReal hE₀_top hE₀_bot, EReal.coe_add_top, EReal.coe_mul_top_of_pos hlam₀.1]
    · rw [hS₂, ← EReal.coe_toReal hE₀_top hE₀_bot, ← EReal.coe_toReal hEnt₂₀_top hEnt₂₀_bot,
        boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (gibbsMeasure f ℓ Q₂ z₂ lam₂)
          (gibbsMeasure f ℓ Q₀ z₀ lam₀)]
      by_cases hkl : InformationTheory.klDiv (gibbsMeasure f ℓ Q₂ z₂ lam₂)
          (gibbsMeasure f ℓ Q₀ z₀ lam₀) = ⊤
      · simp [hkl]
      · rw [← EReal.coe_ennreal_toReal hkl]
        norm_cast
        ring
  · rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
    · simp only [convexCombMeasure_one, EReal.coe_one, one_mul, sub_self, EReal.coe_zero, zero_mul,
        add_zero]
      by_cases hEnt₁₀_bot : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) = ⊥
      · have hR₀₁ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) = ⊤ := by
          by_contra hne
          exact boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hP₁Q₀ hQ₀fin hmeas₀ hlam₀
            hne hEnt₁₀_bot
        rw [hR₀₁, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hR₀₀, EReal.top_sub_coe,
          hEnt₁₀_bot, EReal.sub_bot TauCeti.boltzmannEntropy_ne_bot,
          ← EReal.coe_toReal hE₀_top hE₀_bot, EReal.coe_add_top, EReal.coe_mul_top_of_pos hlam₀.1]
      · rw [hS₁, ← EReal.coe_toReal hE₀_top hE₀_bot, ← EReal.coe_toReal hEnt₁₀_top hEnt₁₀_bot,
          boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (gibbsMeasure f ℓ Q₁ z₁ lam₁)
            (gibbsMeasure f ℓ Q₀ z₀ lam₀)]
        by_cases hkl : InformationTheory.klDiv (gibbsMeasure f ℓ Q₁ z₁ lam₁)
            (gibbsMeasure f ℓ Q₀ z₀ lam₀) = ⊤
        · simp [hkl]
        · rw [← EReal.coe_ennreal_toReal hkl]
          norm_cast
          ring
    · have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt
      rw [expectedEmpiricalRisk_convex_comb, EReal.coe_ennreal_add, EReal.coe_ennreal_mul,
        EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hα.1,
        EReal.coe_ennreal_ofReal, max_eq_left h1α_pos.le]
      have hD₁_ne_bot := boltzmannEntropy_sub_ne_bot hQ₀fin hmeas₀ hlam₀ hEnt₁₀_top
      have hD₂_ne_bot := boltzmannEntropy_sub_ne_bot hQ₀fin hmeas₀ hlam₀ hEnt₂₀_top
      by_cases hR₀₁ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) = ⊤
      · have hD₁_top := boltzmannEntropy_sub_eq_top_of_expectedEmpiricalRisk_eq_top hP₁Q₀ hQ₀fin
          hmeas₀ hlam₀ hEnt₁₀_top hR₀₁
        have hLHS_top : ((α : EReal) * (expectedEmpiricalRisk f ℓ z₀
              (gibbsMeasure f ℓ Q₁ z₁ lam₁) : EReal) +
            ((1 - α : ℝ) : EReal) * (expectedEmpiricalRisk f ℓ z₀
              (gibbsMeasure f ℓ Q₂ z₂ lam₂) : EReal)) -
            (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀) : EReal) = ⊤ := by
          have h2ne : ((1 - α : ℝ) : EReal) * (expectedEmpiricalRisk f ℓ z₀
              (gibbsMeasure f ℓ Q₂ z₂ lam₂) : EReal) ≠ ⊥ := by
            have h0le : (0 : EReal) ≤ ((1 - α : ℝ) : EReal) * (expectedEmpiricalRisk f ℓ z₀
                (gibbsMeasure f ℓ Q₂ z₂ lam₂) : EReal) :=
              mul_nonneg (EReal.coe_nonneg.2 h1α_pos.le) (EReal.coe_ennreal_nonneg _)
            exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0le)
          rw [hR₀₁, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hα_pos,
            EReal.top_add_of_ne_bot h2ne, ← EReal.coe_ennreal_toReal hR₀₀, EReal.top_sub_coe]
        have h2mul_ne : ((1 - α : ℝ) : EReal) * (TauCeti.boltzmannEntropy
            (gibbsMeasure f ℓ Q₀ z₀ lam₀) (gibbsMeasure f ℓ Q₂ z₂ lam₂) -
            TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂)) ≠ ⊥ := by
          intro hbot
          rcases (EReal.mul_eq_bot _ _).1 hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact EReal.coe_ne_bot _ h1
          · exact hD₂_ne_bot h2
          · exact EReal.coe_ne_top _ h1
          · exact not_lt_of_gt (EReal.coe_pos.2 h1α_pos) h1
        rw [hLHS_top, hD₁_top, EReal.coe_mul_top_of_pos hα_pos,
          ← EReal.coe_toReal hE₀_top hE₀_bot, EReal.coe_add_top,
          EReal.top_add_of_ne_bot h2mul_ne, EReal.coe_mul_top_of_pos hlam₀.1]
      · by_cases hR₀₂ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) = ⊤
        · have hD₂_top := boltzmannEntropy_sub_eq_top_of_expectedEmpiricalRisk_eq_top hP₂Q₀ hQ₀fin
            hmeas₀ hlam₀ hEnt₂₀_top hR₀₂
          have h1ne : (α : EReal) * (expectedEmpiricalRisk f ℓ z₀
              (gibbsMeasure f ℓ Q₁ z₁ lam₁) : EReal) ≠ ⊥ := by
            rw [← EReal.coe_ennreal_toReal hR₀₁, ← EReal.coe_mul]
            exact EReal.coe_ne_bot _
          have hLHS_top : ((α : EReal) * (expectedEmpiricalRisk f ℓ z₀
                (gibbsMeasure f ℓ Q₁ z₁ lam₁) : EReal) +
              ((1 - α : ℝ) : EReal) * (expectedEmpiricalRisk f ℓ z₀
                (gibbsMeasure f ℓ Q₂ z₂ lam₂) : EReal)) -
              (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀) : EReal) = ⊤ := by
            rw [hR₀₂, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos h1α_pos,
              EReal.add_top_of_ne_bot h1ne, ← EReal.coe_ennreal_toReal hR₀₀, EReal.top_sub_coe]
          have h1mul_ne : (α : EReal) * (TauCeti.boltzmannEntropy
              (gibbsMeasure f ℓ Q₀ z₀ lam₀) (gibbsMeasure f ℓ Q₁ z₁ lam₁) -
              TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁)) ≠ ⊥ := by
            intro hbot
            rcases (EReal.mul_eq_bot _ _).1 hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact EReal.coe_ne_bot _ h1
            · exact hD₁_ne_bot h2
            · exact EReal.coe_ne_top _ h1
            · exact not_lt_of_gt (EReal.coe_pos.2 hα_pos) h1
          have hsum_ne : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀) +
              (α : EReal) * (TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
                (gibbsMeasure f ℓ Q₁ z₁ lam₁) -
                TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁)) ≠ ⊥ := by
            rw [← EReal.coe_toReal hE₀_top hE₀_bot]
            intro hbot
            exact h1mul_ne ((EReal.add_eq_bot_iff.1 hbot).resolve_left (EReal.coe_ne_bot _))
          rw [hLHS_top, hD₂_top, EReal.coe_mul_top_of_pos h1α_pos,
            EReal.add_top_of_ne_bot hsum_ne, EReal.coe_mul_top_of_pos hlam₀.1]
        · have hEnt₁₀_bot : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊥ :=
            boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hP₁Q₀ hQ₀fin hmeas₀ hlam₀ hR₀₁
          have hEnt₂₀_bot : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊥ :=
            boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hP₂Q₀ hQ₀fin hmeas₀ hlam₀ hR₀₂
          have hE₁_fin := boltzmannEntropy_gibbsMeasure_right_fin hP₁Q₀ hQ₀fin hmeas₀ hlam₀
            hEnt₁₀_top hR₀₁
          have hE₂_fin := boltzmannEntropy_gibbsMeasure_right_fin hP₂Q₀ hQ₀fin hmeas₀ hlam₀
            hEnt₂₀_top hR₀₂
          rw [← EReal.coe_ennreal_toReal hR₀₁, ← EReal.coe_ennreal_toReal hR₀₀,
            ← EReal.coe_toReal hE₀_top hE₀_bot, ← EReal.coe_toReal hE₁_fin.1 hE₁_fin.2,
            ← EReal.coe_toReal hEnt₁₀_top hEnt₁₀_bot] at hS₁
          rw [← EReal.coe_ennreal_toReal hR₀₂, ← EReal.coe_ennreal_toReal hR₀₀,
            ← EReal.coe_toReal hE₀_top hE₀_bot, ← EReal.coe_toReal hE₂_fin.1 hE₂_fin.2,
            ← EReal.coe_toReal hEnt₂₀_top hEnt₂₀_bot] at hS₂
          have hS₁' : (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal -
              (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀)).toReal =
              lam₀ * ((TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀)).toReal +
                (TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
                  (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal -
                (TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal) := by
            exact_mod_cast hS₁
          have hS₂' : (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal -
              (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀)).toReal =
              lam₀ * ((TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀)).toReal +
                (TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
                  (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal -
                (TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal) := by
            exact_mod_cast hS₂
          rw [← EReal.coe_ennreal_toReal hR₀₁, ← EReal.coe_ennreal_toReal hR₀₂,
            ← EReal.coe_ennreal_toReal hR₀₀, ← EReal.coe_toReal hE₀_top hE₀_bot,
            ← EReal.coe_toReal hE₁_fin.1 hE₁_fin.2, ← EReal.coe_toReal hEnt₁₀_top hEnt₁₀_bot,
            ← EReal.coe_toReal hE₂_fin.1 hE₂_fin.2, ← EReal.coe_toReal hEnt₂₀_top hEnt₂₀_bot]
          norm_cast
          linear_combination α * hS₁' + (1 - α) * hS₂'

/-- **Alternative comparison of two constituent Gibbs algorithms via the aggregated Gibbs
algorithm**: obtained by subtracting
`\eqref{EqSheldonIsAmazing}` at $\alpha = 1$ from `\eqref{EqSheldonIsAmazing}` at $\alpha = 0$
whenever not both $\mathsf{R}_{z_0}(P_1)$ and $\mathsf{R}_{z_0}(P_2)$ are $+\infty$,
$$\mathsf{R}_{z_0}(P_2) - \mathsf{R}_{z_0}(P_1) =
\lambda_0 \bigl(D(P_2 \Vert P_0) - D(P_2 \Vert Q_0)\bigr) -
\lambda_0 \bigl(D(P_1 \Vert P_0) - D(P_1 \Vert Q_0)\bigr)$$
in `EReal`. -/
theorem expectedEmpiricalRisk_append_gibbsMeasure_sub_via_aggregated {f : M → X → Y}
    {ℓ : Y → Y → ℝ≥0∞} {Q₀ Q₁ Q₂ : Measure M} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (hQ₁₀ : Q₁ ≪ Q₀) (hQ₂₀ : Q₂ ≪ Q₀) {z₀ z₁ z₂ : List (X × Y)}
    (hQ₀fin : Q₀ {θ | empiricalRisk f ℓ z₀ θ = ⊤} = 0)
    (hQ₁fin : Q₁ {θ | empiricalRisk f ℓ z₁ θ = ⊤} = 0)
    (hQ₂fin : Q₂ {θ | empiricalRisk f ℓ z₂ θ = ⊤} = 0)
    (hmeas₀ : AEMeasurable (empiricalRisk f ℓ z₀) Q₀)
    (hmeas₁ : AEMeasurable (empiricalRisk f ℓ z₁) Q₁)
    (hmeas₂ : AEMeasurable (empiricalRisk f ℓ z₂) Q₂) {lam₀ lam₁ lam₂ : ℝ}
    (hlam₀ : lam₀ ∈ admissibleRegSet f ℓ Q₀ z₀)
    (hlam₁ : lam₁ ∈ admissibleRegSet f ℓ Q₁ z₁)
    (hlam₂ : lam₂ ∈ admissibleRegSet f ℓ Q₂ z₂)
    (hR₀₀ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀) ≠ ⊤)
    (hNotBoth : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤ ∨
      expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊤)
    (hEnt₁₀_top : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤)
    (hEnt₂₀_top : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊤) :
    (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) : EReal) -
      (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) : EReal) =
        (lam₀ : EReal) * (TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
            (gibbsMeasure f ℓ Q₂ z₂ lam₂) -
          TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂)) -
        (lam₀ : EReal) * (TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
            (gibbsMeasure f ℓ Q₁ z₁ lam₁) -
          TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁)) := by
  have hP₁prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q₁ z₁ lam₁) :=
    isProbabilityMeasure_gibbsMeasure hQ₁fin hmeas₁ hlam₁
  have hP₂prob : IsProbabilityMeasure (gibbsMeasure f ℓ Q₂ z₂ lam₂) :=
    isProbabilityMeasure_gibbsMeasure hQ₂fin hmeas₂ hlam₂
  have hP₁Q₀ : gibbsMeasure f ℓ Q₁ z₁ lam₁ ≪ Q₀ :=
    (gibbsMeasure_absolutelyContinuous f ℓ Q₁ z₁ lam₁).trans hQ₁₀
  have hP₂Q₀ : gibbsMeasure f ℓ Q₂ z₂ lam₂ ≪ Q₀ :=
    (gibbsMeasure_absolutelyContinuous f ℓ Q₂ z₂ lam₂).trans hQ₂₀
  by_cases hR₀₂ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) = ⊤
  · have hR₀₁ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊤ :=
      hNotBoth.resolve_right (not_not.2 hR₀₂)
    have hEnt₁₀_bot : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊥ :=
      boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hP₁Q₀ hQ₀fin hmeas₀ hlam₀ hR₀₁
    have hE₁_fin :=
      boltzmannEntropy_gibbsMeasure_right_fin hP₁Q₀ hQ₀fin hmeas₀ hlam₀ hEnt₁₀_top hR₀₁
    have hD₂_top := boltzmannEntropy_sub_eq_top_of_expectedEmpiricalRisk_eq_top hP₂Q₀ hQ₀fin hmeas₀
      hlam₀ hEnt₂₀_top hR₀₂
    rw [hR₀₂, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hR₀₁, EReal.top_sub_coe,
      hD₂_top, EReal.coe_mul_top_of_pos hlam₀.1, ← EReal.coe_toReal hE₁_fin.1 hE₁_fin.2,
      ← EReal.coe_toReal hEnt₁₀_top hEnt₁₀_bot, ← EReal.coe_sub, ← EReal.coe_mul, EReal.top_sub_coe]
  · by_cases hR₀₁ : expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) = ⊤
    · have hEnt₂₀_bot : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊥ :=
        boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hP₂Q₀ hQ₀fin hmeas₀ hlam₀ hR₀₂
      have hE₂_fin := boltzmannEntropy_gibbsMeasure_right_fin hP₂Q₀ hQ₀fin hmeas₀ hlam₀ hEnt₂₀_top
        hR₀₂
      have hD₁_top := boltzmannEntropy_sub_eq_top_of_expectedEmpiricalRisk_eq_top hP₁Q₀ hQ₀fin
        hmeas₀ hlam₀ hEnt₁₀_top hR₀₁
      rw [hR₀₁, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hR₀₂, EReal.sub_top,
        hD₁_top, EReal.coe_mul_top_of_pos hlam₀.1, ← EReal.coe_toReal hE₂_fin.1 hE₂_fin.2,
        ← EReal.coe_toReal hEnt₂₀_top hEnt₂₀_bot, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.sub_top]
    · have hEnt₁₀_bot : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁) ≠ ⊥ :=
        boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hP₁Q₀ hQ₀fin hmeas₀ hlam₀ hR₀₁
      have hEnt₂₀_bot : TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂) ≠ ⊥ :=
        boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hP₂Q₀ hQ₀fin hmeas₀ hlam₀ hR₀₂
      have h0 := expectedEmpiricalRisk_append_convex_comb_sub_gibbsMeasure hQ₁₀ hQ₂₀ hQ₀fin hQ₁fin
        hQ₂fin hmeas₀ hmeas₁ hmeas₂ hlam₀ hlam₁ hlam₂ hR₀₀ hEnt₁₀_top hEnt₂₀_top
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      have h1 := expectedEmpiricalRisk_append_convex_comb_sub_gibbsMeasure hQ₁₀ hQ₂₀ hQ₀fin hQ₁fin
        hQ₂fin hmeas₀ hmeas₁ hmeas₂ hlam₀ hlam₁ hlam₂ hR₀₀ hEnt₁₀_top hEnt₂₀_top
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      simp only [convexCombMeasure_zero, convexCombMeasure_one, EReal.coe_zero, zero_mul, add_zero,
        sub_zero, sub_self, EReal.coe_one, one_mul] at h0 h1
      have ⟨hE₀_top, hE₀_bot⟩ :=
        boltzmannEntropy_gibbsMeasure_ne_top_and_ne_bot hQ₀fin hmeas₀ hlam₀ hR₀₀
      have hE₁_fin := boltzmannEntropy_gibbsMeasure_right_fin hP₁Q₀ hQ₀fin hmeas₀ hlam₀ hEnt₁₀_top
        hR₀₁
      have hE₂_fin := boltzmannEntropy_gibbsMeasure_right_fin hP₂Q₀ hQ₀fin hmeas₀ hlam₀ hEnt₂₀_top
        hR₀₂
      rw [← EReal.coe_ennreal_toReal hR₀₂, ← EReal.coe_ennreal_toReal hR₀₀,
        ← EReal.coe_toReal hE₀_top hE₀_bot, ← EReal.coe_toReal hE₂_fin.1 hE₂_fin.2,
        ← EReal.coe_toReal hEnt₂₀_top hEnt₂₀_bot] at h0
      rw [← EReal.coe_ennreal_toReal hR₀₁, ← EReal.coe_ennreal_toReal hR₀₀,
        ← EReal.coe_toReal hE₀_top hE₀_bot, ← EReal.coe_toReal hE₁_fin.1 hE₁_fin.2,
        ← EReal.coe_toReal hEnt₁₀_top hEnt₁₀_bot] at h1
      have h0' : (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal -
          (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀)).toReal =
          lam₀ * ((TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀)).toReal +
            ((TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
              (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal -
            (TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₂ z₂ lam₂)).toReal)) := by
        exact_mod_cast h0
      have h1' : (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal -
          (expectedEmpiricalRisk f ℓ z₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀)).toReal =
          lam₀ * ((TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₀ z₀ lam₀)).toReal +
            ((TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q₀ z₀ lam₀)
              (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal -
            (TauCeti.boltzmannEntropy Q₀ (gibbsMeasure f ℓ Q₁ z₁ lam₁)).toReal)) := by
        exact_mod_cast h1
      rw [← EReal.coe_ennreal_toReal hR₀₂, ← EReal.coe_ennreal_toReal hR₀₁,
        ← EReal.coe_toReal hE₂_fin.1 hE₂_fin.2, ← EReal.coe_toReal hEnt₂₀_top hEnt₂₀_bot,
        ← EReal.coe_toReal hE₁_fin.1 hE₁_fin.2, ← EReal.coe_toReal hEnt₁₀_top hEnt₁₀_bot]
      norm_cast
      linarith

end AveragingGibbsMeasures

/-! ### Section IV-C: Gibbs Algorithms Trained on Aggregated Datasets -/

section AggregatedDatasets

variable {M X Y : Type*} [MeasurableSpace M]

/-- **Validation of the aggregated Gibbs algorithm on constituent or aggregated datasets**: if
$Q_0 \ll Q_i$ and
$D(P_0 \Vert Q_i) \ne +\infty$, then
$$\mathsf{R}_{z_i}(P_0) - \mathsf{R}_{z_i}(P_i) =
\lambda_i \bigl(D(P_i \Vert Q_i) + D(P_0 \Vert P_i) - D(P_0 \Vert Q_i)\bigr)$$
in `EReal`, holding even when $\mathsf{R}_{z_i}(P_0) = +\infty$ or
$D(P_0 \Vert Q_i) = -\infty$. -/
theorem expectedEmpiricalRisk_gibbsMeasure_aggregated_sub {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q₀ Qᵢ : Measure M} [NeZero Q₀] [NeZero Qᵢ] (hQ₀ᵢ : Q₀ ≪ Qᵢ) {z₀ zᵢ : List (X × Y)}
    (hQ₀fin : Q₀ {θ | empiricalRisk f ℓ z₀ θ = ⊤} = 0)
    (hQᵢfin : Qᵢ {θ | empiricalRisk f ℓ zᵢ θ = ⊤} = 0)
    (hmeas₀ : AEMeasurable (empiricalRisk f ℓ z₀) Q₀)
    (hmeasᵢ : AEMeasurable (empiricalRisk f ℓ zᵢ) Qᵢ) {lam₀ lamᵢ : ℝ}
    (hlam₀ : lam₀ ∈ admissibleRegSet f ℓ Q₀ z₀)
    (hlamᵢ : lamᵢ ∈ admissibleRegSet f ℓ Qᵢ zᵢ)
    (hRᵢᵢ : expectedEmpiricalRisk f ℓ zᵢ (gibbsMeasure f ℓ Qᵢ zᵢ lamᵢ) ≠ ⊤)
    (hEnt₀ᵢ_top : TauCeti.boltzmannEntropy Qᵢ (gibbsMeasure f ℓ Q₀ z₀ lam₀) ≠ ⊤) :
    (expectedEmpiricalRisk f ℓ zᵢ (gibbsMeasure f ℓ Q₀ z₀ lam₀) : EReal) -
      (expectedEmpiricalRisk f ℓ zᵢ (gibbsMeasure f ℓ Qᵢ zᵢ lamᵢ) : EReal) =
        (lamᵢ : EReal) * (TauCeti.boltzmannEntropy Qᵢ (gibbsMeasure f ℓ Qᵢ zᵢ lamᵢ) +
          TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Qᵢ zᵢ lamᵢ)
            (gibbsMeasure f ℓ Q₀ z₀ lam₀) -
          TauCeti.boltzmannEntropy Qᵢ (gibbsMeasure f ℓ Q₀ z₀ lam₀)) :=
  expectedEmpiricalRisk_gibbsMeasure_sub_self hQ₀ᵢ hQᵢfin hQ₀fin hmeasᵢ hmeas₀ hlamᵢ hlam₀ hRᵢᵢ
    hEnt₀ᵢ_top

/-- Indexed formulation of Theorem 5: for
all $i \in \{0, 1, 2\}$ with $D(P_0 \Vert Q_i) \ne +\infty$, equation `\eqref{EqNapoli0876}` holds
in `EReal`, even when $\mathsf{R}_{z_i}(P_0) = +\infty$ or $D(P_0 \Vert Q_i) = -\infty$. -/
theorem expectedEmpiricalRisk_gibbsMeasure_aggregated_sub_indexed {f : M → X → Y}
    {ℓ : Y → Y → ℝ≥0∞} {Q : ℕ → Measure M} [NeZero (Q 0)] [NeZero (Q 1)] [NeZero (Q 2)]
    (hQ : ∀ i ∈ ({0, 1, 2} : Set ℕ), Q 0 ≪ Q i) {z : ℕ → List (X × Y)} {lam : ℕ → ℝ}
    (hQfin : ∀ i ∈ ({0, 1, 2} : Set ℕ), Q i {θ | empiricalRisk f ℓ (z i) θ = ⊤} = 0)
    (hmeas : ∀ i ∈ ({0, 1, 2} : Set ℕ), AEMeasurable (empiricalRisk f ℓ (z i)) (Q i))
    (hlam : ∀ i ∈ ({0, 1, 2} : Set ℕ), lam i ∈ admissibleRegSet f ℓ (Q i) (z i))
    (hR : ∀ i ∈ ({0, 1, 2} : Set ℕ),
      expectedEmpiricalRisk f ℓ (z i) (gibbsMeasure f ℓ (Q i) (z i) (lam i)) ≠ ⊤)
    (hEnt_top : ∀ i ∈ ({0, 1, 2} : Set ℕ),
      TauCeti.boltzmannEntropy (Q i) (gibbsMeasure f ℓ (Q 0) (z 0) (lam 0)) ≠ ⊤)
    {i : ℕ} (hi : i ∈ ({0, 1, 2} : Set ℕ)) :
    (expectedEmpiricalRisk f ℓ (z i) (gibbsMeasure f ℓ (Q 0) (z 0) (lam 0)) : EReal) -
      (expectedEmpiricalRisk f ℓ (z i) (gibbsMeasure f ℓ (Q i) (z i) (lam i)) : EReal) =
        (lam i : EReal) * (TauCeti.boltzmannEntropy (Q i) (gibbsMeasure f ℓ (Q i) (z i) (lam i)) +
          TauCeti.boltzmannEntropy (gibbsMeasure f ℓ (Q i) (z i) (lam i))
            (gibbsMeasure f ℓ (Q 0) (z 0) (lam 0)) -
          TauCeti.boltzmannEntropy (Q i) (gibbsMeasure f ℓ (Q 0) (z 0) (lam 0))) := by
  rcases hi with rfl | rfl | rfl
  · exact expectedEmpiricalRisk_gibbsMeasure_aggregated_sub (hQ 0 (by simp)) (hQfin 0 (by simp))
      (hQfin 0 (by simp)) (hmeas 0 (by simp)) (hmeas 0 (by simp)) (hlam 0 (by simp))
      (hlam 0 (by simp)) (hR 0 (by simp)) (hEnt_top 0 (by simp))
  · exact expectedEmpiricalRisk_gibbsMeasure_aggregated_sub (hQ 1 (by simp)) (hQfin 0 (by simp))
      (hQfin 1 (by simp)) (hmeas 0 (by simp)) (hmeas 1 (by simp)) (hlam 0 (by simp))
      (hlam 1 (by simp)) (hR 1 (by simp)) (hEnt_top 1 (by simp))
  · exact expectedEmpiricalRisk_gibbsMeasure_aggregated_sub (hQ 2 (by simp)) (hQfin 0 (by simp))
      (hQfin 2 (by simp)) (hmeas 0 (by simp)) (hmeas 2 (by simp)) (hlam 0 (by simp))
      (hlam 2 (by simp)) (hR 2 (by simp)) (hEnt_top 2 (by simp))

end AggregatedDatasets

end Papers.arxiv_2306_12380
