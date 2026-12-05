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

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Empirical Risk, Generalized Relative Entropy, and Gibbs Measures

This module formalizes the foundational definitions and Section II-A/B/C setup of
*On the Validation of Gibbs Algorithms: Training Datasets, Test Datasets and their Aggregation*
(`arXiv:2306.12380v1`) by Samir M. Perlaza, Iñaki Esnaola, Gaetan Bisson, and H. Vincent Poor:

1. **Empirical risk and the ERM problem**:
   - Extended nonnegative loss $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, +\infty]$ modeled
     directly on `ℝ≥0∞`, labeled datasets $z \in (\mathcal{X} \times \mathcal{Y})^n$ modeled as
     `List (X × Y)` (with tuple specialization via `List.ofFn`), empirical risk
     $\mathsf{L}_z(\theta) = \frac{1}{n} \sum_{i=1}^n \ell(f(\theta, x_i), y_i)$
     (`Papers.arxiv_2306_12380.empiricalRisk`), and the ERM solution set $\mathcal{T}(z)$
     (`Papers.arxiv_2306_12380.ermSolutionSet`,
     `Papers.arxiv_2306_12380.ermSolutionSet_nonempty_of_finite`).
2. **Generalized relative entropy for $\sigma$-finite measures**:
   - Backed directly by the canonical `TauCeti.boltzmannEntropy` carrier (with argument order
     `TauCeti.boltzmannEntropy P Q` for $D(Q \Vert P)$), together with its integral formula
     $\int \frac{\mathrm{d}Q}{\mathrm{d}P} \log \frac{\mathrm{d}Q}{\mathrm{d}P}\,\mathrm{d}P$
     (`Papers.arxiv_2306_12380.boltzmannEntropy_eq_integral_rnDeriv_mul_log`) and coincidence
     with `InformationTheory.klDiv` on probability measures
     (`Papers.arxiv_2306_12380.boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure`).
3. **Expected empirical risk, convex linearity, and the ERM-RER objective**:
   - Expected empirical risk $\mathsf{R}_z(P) = \int^- \mathsf{L}_z(\theta)\,\mathrm{d}P(\theta)$
     valued in `ℝ≥0∞` (`Papers.arxiv_2306_12380.expectedEmpiricalRisk`), unconditional convex
     linearity (`Papers.arxiv_2306_12380.expectedEmpiricalRisk_convex_comb`), and the
     extended-real ERM-RER objective `Papers.arxiv_2306_12380.ermRerObjective` bridged to
     `MeasureTheory.variationalFreeEnergy`.
4. **Log-partition function, admissible regularization set, and Gibbs probability measure**:
   - Extended-real log-partition function `Papers.arxiv_2306_12380.logPartitionFun`, admissible
     regularization parameter set
     $\mathcal{K}_{Q, z} = \{s > 0 : K_{Q, z}(-1/s) < +\infty\}$
     (`Papers.arxiv_2306_12380.admissibleRegSet`), and Gibbs probability measure
     `Papers.arxiv_2306_12380.gibbsMeasure`, bridged under $Q(\{\mathsf{L}_z = +\infty\}) = 0$ to
     `MeasureTheory.logPartition`, `ProbabilityTheory.cgf`, and `MeasureTheory.gibbsMeasure`.

## Main declarations

- `Papers.arxiv_2306_12380.empiricalRisk`: empirical risk $\mathsf{L}_z : M \to [0, +\infty]$.
- `Papers.arxiv_2306_12380.ermSolutionSet`: ERM minimizer set $\mathcal{T}(z)$.
- `Papers.arxiv_2306_12380.expectedEmpiricalRisk`: expected empirical risk
  $\mathsf{R}_z(P) \in [0, +\infty]$.
- `Papers.arxiv_2306_12380.expectedEmpiricalRisk_convex_comb`: unconditional convex linearity
  of $\mathsf{R}_z$.
- `Papers.arxiv_2306_12380.ermRerObjective`: extended-real ERM-RER objective
  $\mathsf{R}_z(P) + \lambda D(P \Vert Q)$.
- `Papers.arxiv_2306_12380.logPartitionFun`: extended-real log-partition function
  $K_{Q, z}(t)$.
- `Papers.arxiv_2306_12380.admissibleRegSet`: admissible regularization set
  $\mathcal{K}_{Q, z}$.
- `Papers.arxiv_2306_12380.gibbsMeasure`: Gibbs measure $P^{(Q, \lambda)}_{\Theta \mid Z = z}$.
- `Papers.arxiv_2306_12380.gibbsMeasure_eq_paperLib_gibbsMeasure`: exact identity with
  `MeasureTheory.gibbsMeasure` under $Q(\{\mathsf{L}_z = +\infty\}) = 0$.

## Source correspondence

- `CameraReady-ISIT2023.tex` (`arXiv:2306.12380v1`):
  - Equations , , , ,
    : `empiricalRisk`, `ermSolutionSet`,
    `ermSolutionSet_nonempty_of_finite`.
  - Definition : `TauCeti.boltzmannEntropy`,
    `boltzmannEntropy_eq_integral_rnDeriv_mul_log`,
    `boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure`.
  - Definition : `expectedEmpiricalRisk`.
  - Lemma : `expectedEmpiricalRisk_convex_comb`.
  - Equations , , , ,
    : `ermRerObjective`, `logPartitionFun`, `admissibleRegSet`, `gibbsMeasure`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2306_12380/Sensitivity.lean` for the
boundary-admissibility note on infinite $\sigma$-finite priors.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_12380

/-! ### Section II: Empirical Risk and the ERM Problem -/

section EmpiricalRisk

variable {M X Y : Type*}

/-- The total unnormalized loss $\sum_{i=1}^n \ell(f(\theta, x_i), y_i) \in [0, +\infty]$ of a
model $\theta \in M$ over a dataset $z \in (X \times Y)^n$. -/
def totalLoss (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) (θ : M) : ℝ≥0∞ :=
  (z.map fun p ↦ ℓ (f θ p.1) p.2).sum

/-- Definitional unfolding of `totalLoss`. -/
lemma totalLoss_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) (θ : M) :
    totalLoss f ℓ z θ = (z.map fun p ↦ ℓ (f θ p.1) p.2).sum :=
  rfl

@[simp]
lemma totalLoss_nil (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (θ : M) :
    totalLoss f ℓ [] θ = 0 :=
  rfl

@[simp]
lemma totalLoss_cons (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (p : X × Y) (z : List (X × Y)) (θ : M) :
    totalLoss f ℓ (p :: z) θ = ℓ (f θ p.1) p.2 + totalLoss f ℓ z θ := by
  simp [totalLoss]

lemma totalLoss_singleton (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (p : X × Y) (θ : M) :
    totalLoss f ℓ [p] θ = ℓ (f θ p.1) p.2 := by
  simp [totalLoss]

@[simp]
lemma totalLoss_append (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z₁ z₂ : List (X × Y)) (θ : M) :
    totalLoss f ℓ (z₁ ++ z₂) θ = totalLoss f ℓ z₁ θ + totalLoss f ℓ z₂ θ := by
  simp [totalLoss]

/-- The **empirical risk** $\mathsf{L}_z(\theta) = \frac{1}{n} \sum_{i=1}^n \ell(f(\theta, x_i),
y_i) \in [0, +\infty]$ induced by a model $\theta \in M$ with respect to a
dataset $z \in (X \times Y)^n$ under prediction map $f : M \to X \to Y$ and loss function
$\ell : Y \to Y \to [0, +\infty]$. -/
noncomputable def empiricalRisk (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y))
    (θ : M) : ℝ≥0∞ :=
  (z.length : ℝ≥0∞)⁻¹ * totalLoss f ℓ z θ

/-- Definitional unfolding of `empiricalRisk`. -/
lemma empiricalRisk_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) (θ : M) :
    empiricalRisk f ℓ z θ = (z.length : ℝ≥0∞)⁻¹ * (z.map fun p ↦ ℓ (f θ p.1) p.2).sum :=
  rfl

/-- Representation of `empiricalRisk` as `(|z| : ℝ≥0∞)⁻¹ * totalLoss f ℓ z θ`. -/
lemma empiricalRisk_eq_inv_length_mul_totalLoss (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞)
    (z : List (X × Y)) (θ : M) :
    empiricalRisk f ℓ z θ = (z.length : ℝ≥0∞)⁻¹ * totalLoss f ℓ z θ :=
  rfl

/-- The real part `θ ↦ (empiricalRisk f ℓ z θ).toReal` of the empirical risk, matching
`empiricalRisk f ℓ z` almost everywhere whenever $Q(\{\mathsf{L}_z = +\infty\}) = 0$. -/
noncomputable def empiricalRiskReal (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y))
    (θ : M) : ℝ :=
  (empiricalRisk f ℓ z θ).toReal

/-- Definitional unfolding of `empiricalRiskReal`. -/
lemma empiricalRiskReal_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) (θ : M) :
    empiricalRiskReal f ℓ z θ = (empiricalRisk f ℓ z θ).toReal :=
  rfl

lemma empiricalRiskReal_nonneg (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) (θ : M) :
    0 ≤ empiricalRiskReal f ℓ z θ :=
  ENNReal.toReal_nonneg

@[simp]
lemma empiricalRisk_nil (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (θ : M) :
    empiricalRisk f ℓ [] θ = 0 := by
  simp [empiricalRisk]

@[simp]
lemma empiricalRisk_singleton (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (p : X × Y) (θ : M) :
    empiricalRisk f ℓ [p] θ = ℓ (f θ p.1) p.2 := by
  simp [empiricalRisk]

/-- For an indexed tuple dataset $d : \mathrm{Fin}\,n \to X \times Y$, the empirical risk on
`List.ofFn d` equals $\frac{1}{n} \sum_{i=1}^n \ell(f(\theta, x_i), y_i)$. -/
@[simp]
lemma empiricalRisk_ofFn {n : ℕ} (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (d : Fin n → X × Y) (θ : M) :
    empiricalRisk f ℓ (List.ofFn d) θ =
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ℓ (f θ (d i).1) (d i).2 := by
  simp [empiricalRisk, totalLoss, List.sum_ofFn]

/-- Multiplying the empirical risk $\mathsf{L}_z(\theta)$ by the dataset size $|z|$ recovers the
total unnormalized loss $\sum_{(x, y) \in z} \ell(f(\theta, x), y)$ for every dataset $z$. -/
@[simp]
lemma length_mul_empiricalRisk (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) (θ : M) :
    (z.length : ℝ≥0∞) * empiricalRisk f ℓ z θ = totalLoss f ℓ z θ := by
  rcases z with _ | ⟨p, z⟩
  · simp [empiricalRisk]
  · unfold empiricalRisk
    have h0 : ((p :: z).length : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by simp)
    have ht : ((p :: z).length : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- If $\ell(y, y) = 0$ for all $y \in Y$ and a model $\theta \in M$ interpolates every data point
$(x, y) \in z$ ($f(\theta, x) = y$), then its empirical risk $\mathsf{L}_z(\theta)$ is zero. -/
lemma empiricalRisk_eq_zero_of_interpolates {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    (hℓ₀ : ∀ y, ℓ y y = 0) {z : List (X × Y)} {θ : M} (hθ : ∀ p ∈ z, f θ p.1 = p.2) :
    empiricalRisk f ℓ z θ = 0 := by
  unfold empiricalRisk totalLoss
  suffices (z.map fun p ↦ ℓ (f θ p.1) p.2).sum = 0 by rw [this, mul_zero]
  induction z with
  | nil => rfl
  | cons p z ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hθ p List.mem_cons_self, hℓ₀, zero_add]
    exact ih fun q hq ↦ hθ q (List.mem_cons_of_mem p hq)

/-- If each data-point loss $\theta \mapsto \ell(f(\theta, x), y)$ is measurable for $(x, y) \in z$,
then the empirical risk $\mathsf{L}_z : M \to [0, +\infty]$ is measurable. -/
lemma measurable_empiricalRisk [MeasurableSpace M] {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {z : List (X × Y)} (hm : ∀ p ∈ z, Measurable fun θ ↦ ℓ (f θ p.1) p.2) :
    Measurable (empiricalRisk f ℓ z) := by
  unfold empiricalRisk totalLoss
  refine Measurable.const_mul ?_ _
  induction z with
  | nil => exact measurable_const
  | cons p z ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hm p List.mem_cons_self).add (ih fun q hq ↦ hm q (List.mem_cons_of_mem p hq))

/-- The **ERM solution set** $\mathcal{T}(z) = \arg\min_{\theta \in M} \mathsf{L}_z(\theta)$
consisting of all models minimizing the empirical risk on $z$. -/
def ermSolutionSet (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) : Set M :=
  {θ : M | ∀ θ' : M, empiricalRisk f ℓ z θ ≤ empiricalRisk f ℓ z θ'}

/-- Membership characterization for `ermSolutionSet`. -/
@[simp]
lemma mem_ermSolutionSet_iff {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {z : List (X × Y)} {θ : M} :
    θ ∈ ermSolutionSet f ℓ z ↔ ∀ θ' : M, empiricalRisk f ℓ z θ ≤ empiricalRisk f ℓ z θ' :=
  Iff.rfl

/-- If the model space $M$ is finite and nonempty, the ERM problem always possesses at least one
solution, so $\mathcal{T}(z)$ is nonempty. -/
theorem ermSolutionSet_nonempty_of_finite [Finite M] [Nonempty M]
    (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) :
    (ermSolutionSet f ℓ z).Nonempty := by
  cases nonempty_fintype M
  obtain ⟨θ, -, hθ⟩ := Finset.exists_min_image Finset.univ (empiricalRisk f ℓ z)
    Finset.univ_nonempty
  exact ⟨θ, fun θ' ↦ hθ θ' (Finset.mem_univ θ')⟩

end EmpiricalRisk

/-! ### Section II-A: Generalized Relative Entropy (`TauCeti.boltzmannEntropy`) -/

section RelativeEntropy

variable {M : Type*} [MeasurableSpace M]

/-- **Generalized relative entropy integral formula**: for measures
$Q \ll P$ whose Radon–Nikodym entropy density
$\theta \mapsto \frac{\mathrm{d}Q}{\mathrm{d}P}(\theta)
\log\left(\frac{\mathrm{d}Q}{\mathrm{d}P}(\theta)\right)$ is $P$-integrable, the generalized
relative entropy `TauCeti.boltzmannEntropy P Q` (representing $D(Q \Vert P)$) equals the Bochner
integral $\int \frac{\mathrm{d}Q}{\mathrm{d}P}(\theta)
\log\left(\frac{\mathrm{d}Q}{\mathrm{d}P}(\theta)\right) \mathrm{d}P(\theta)$. -/
theorem boltzmannEntropy_eq_integral_rnDeriv_mul_log {Q P : Measure M} (hQP : Q ≪ P)
    (hi : Integrable (fun θ ↦ (Q.rnDeriv P θ).toReal * Real.log (Q.rnDeriv P θ).toReal) P) :
    TauCeti.boltzmannEntropy P Q =
      ((∫ θ, (Q.rnDeriv P θ).toReal * Real.log (Q.rnDeriv P θ).toReal ∂P : ℝ) : EReal) :=
  TauCeti.boltzmannEntropy_of_integrable hQP hi

/-- For probability measures $Q$ and $P$, the generalized relative entropy
`TauCeti.boltzmannEntropy P Q` ($D(Q \Vert P)$) coincides unconditionally in `EReal` with
`InformationTheory.klDiv Q P` (including the value $+\infty$). -/
theorem boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure (Q P : Measure M)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    TauCeti.boltzmannEntropy P Q = (InformationTheory.klDiv Q P : EReal) :=
  (TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)).symm

/-- For probability measures $Q$ and $P$, the generalized relative entropy $D(Q \Vert P)$ is
nonnegative in `EReal`. -/
theorem boltzmannEntropy_nonneg_of_isProbabilityMeasure (Q P : Measure M)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    (0 : EReal) ≤ TauCeti.boltzmannEntropy P Q := by
  rw [boltzmannEntropy_eq_klDiv_of_isProbabilityMeasure]
  exact EReal.coe_ennreal_nonneg _

end RelativeEntropy

/-! ### Section II-B: Expected Empirical Risk, Convexity, and the ERM-RER Objective -/

section ExpectedEmpiricalRisk

variable {M X Y : Type*} [MeasurableSpace M]

/-- The **expected empirical risk** $\mathsf{R}_z(P) = \int^- \mathsf{L}_z(\theta) \,
\mathrm{d}P(\theta) \in [0, +\infty]$ with respect
to a dataset $z \in (X \times Y)^n$ induced by a measure $P$ on $M$. -/
noncomputable def expectedEmpiricalRisk (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y))
    (P : Measure M) : ℝ≥0∞ :=
  ∫⁻ θ, empiricalRisk f ℓ z θ ∂P

/-- Definitional unfolding of `expectedEmpiricalRisk`. -/
lemma expectedEmpiricalRisk_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y))
    (P : Measure M) :
    expectedEmpiricalRisk f ℓ z P = ∫⁻ θ, empiricalRisk f ℓ z θ ∂P :=
  rfl

@[simp]
lemma expectedEmpiricalRisk_nil (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (P : Measure M) :
    expectedEmpiricalRisk f ℓ [] P = 0 := by
  simp [expectedEmpiricalRisk]

@[simp]
lemma expectedEmpiricalRisk_zero_measure (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞)
    (z : List (X × Y)) :
    expectedEmpiricalRisk f ℓ z (0 : Measure M) = 0 := by
  simp [expectedEmpiricalRisk]

/-- Under $P(\{\theta : \mathsf{L}_z(\theta) = +\infty\}) = 0$, the real part
`empiricalRiskReal f ℓ z` recovers `empiricalRisk f ℓ z` $P$-almost everywhere. -/
lemma ae_ofReal_empiricalRiskReal {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {z : List (X × Y)}
    {P : Measure M} (hPfin : P {θ | empiricalRisk f ℓ z θ = ⊤} = 0) :
    ∀ᵐ θ ∂P, ENNReal.ofReal (empiricalRiskReal f ℓ z θ) = empiricalRisk f ℓ z θ := by
  have hae : ∀ᵐ θ ∂P, empiricalRisk f ℓ z θ ≠ ⊤ := by
    rw [ae_iff]
    simpa [not_not] using hPfin
  filter_upwards [hae] with θ hθ
  exact ENNReal.ofReal_toReal hθ

/-- Under $P(\{\mathsf{L}_z = +\infty\}) = 0$, the expected empirical risk coincides with
`TauCeti.potentialEnergy (empiricalRiskReal f ℓ z) P` in `EReal`. -/
theorem expectedEmpiricalRisk_eq_potentialEnergy {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {z : List (X × Y)} {P : Measure M} (hPfin : P {θ | empiricalRisk f ℓ z θ = ⊤} = 0) :
    (expectedEmpiricalRisk f ℓ z P : EReal) =
      TauCeti.potentialEnergy (empiricalRiskReal f ℓ z) P := by
  rw [TauCeti.potentialEnergy_of_nonneg_ae (ae_of_all _ fun θ ↦ empiricalRiskReal_nonneg f ℓ z θ),
    expectedEmpiricalRisk_def]
  congr 1
  exact (lintegral_congr_ae (ae_ofReal_empiricalRiskReal hPfin)).symm

/-- Under $P(\{\mathsf{L}_z = +\infty\}) = 0$ and $P$-a.e. measurability of $\mathsf{L}_z$,
finiteness of the expected empirical risk $\mathsf{R}_z(P) \ne +\infty$ is equivalent to
Bochner integrability of `empiricalRiskReal f ℓ z` against $P$. -/
theorem integrable_empiricalRiskReal_iff {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {z : List (X × Y)}
    {P : Measure M} (hPfin : P {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) P) :
    Integrable (empiricalRiskReal f ℓ z) P ↔ expectedEmpiricalRisk f ℓ z P ≠ ⊤ := by
  have hL : ∫⁻ θ, ENNReal.ofReal (empiricalRiskReal f ℓ z θ) ∂P =
      expectedEmpiricalRisk f ℓ z P :=
    lintegral_congr_ae (ae_ofReal_empiricalRiskReal hPfin)
  have hmeas' : AEStronglyMeasurable (empiricalRiskReal f ℓ z) P :=
    hmeas.ennreal_toReal.aestronglyMeasurable
  rw [← hL, lintegral_ofReal_ne_top_iff_integrable hmeas'
    (ae_of_all _ fun θ ↦ empiricalRiskReal_nonneg f ℓ z θ)]

/-- Under $P(\{\mathsf{L}_z = +\infty\}) = 0$ and $P$-a.e. measurability of $\mathsf{L}_z$, the
Bochner integral of `empiricalRiskReal f ℓ z` equals `(expectedEmpiricalRisk f ℓ z P).toReal`. -/
theorem integral_empiricalRiskReal_eq_toReal {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {z : List (X × Y)}
    {P : Measure M} (hPfin : P {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) P) :
    ∫ θ, empiricalRiskReal f ℓ z θ ∂P = (expectedEmpiricalRisk f ℓ z P).toReal := by
  rw [expectedEmpiricalRisk_def, ← lintegral_congr_ae (ae_ofReal_empiricalRiskReal hPfin),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun θ ↦ empiricalRiskReal_nonneg f ℓ z θ)
      hmeas.ennreal_toReal.aestronglyMeasurable]

/-- The convex combination $\alpha P_1 + (1 - \alpha) P_2$ of two measures $P_1, P_2$ on $M$ with
weight $\alpha \in \mathbb{R}$. -/
noncomputable def convexCombMeasure (α : ℝ) (P₁ P₂ : Measure M) : Measure M :=
  ENNReal.ofReal α • P₁ + ENNReal.ofReal (1 - α) • P₂

/-- Definitional unfolding of `convexCombMeasure`. -/
lemma convexCombMeasure_def (α : ℝ) (P₁ P₂ : Measure M) :
    convexCombMeasure α P₁ P₂ = ENNReal.ofReal α • P₁ + ENNReal.ofReal (1 - α) • P₂ :=
  rfl

@[simp]
lemma convexCombMeasure_zero (P₁ P₂ : Measure M) :
    convexCombMeasure 0 P₁ P₂ = P₂ := by
  simp [convexCombMeasure]

@[simp]
lemma convexCombMeasure_one (P₁ P₂ : Measure M) :
    convexCombMeasure 1 P₁ P₂ = P₁ := by
  simp [convexCombMeasure]

/-- A convex combination of two probability measures with $\alpha \in [0, 1]$ is a probability
measure. -/
theorem isProbabilityMeasure_convexCombMeasure {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (P₁ P₂ : Measure M) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IsProbabilityMeasure (convexCombMeasure α P₁ P₂) := by
  constructor
  simp only [convexCombMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hα.1 (sub_nonneg.2 hα.2), add_sub_cancel, ENNReal.ofReal_one]

/-- **Unconditional linearity of expected empirical risk under convex combinations**: given a
dataset $z \in (X \times Y)^n$ and any two measures $P_1, P_2$
on $M$, for all $\alpha \in \mathbb{R}$,
$$\mathsf{R}_z(\alpha P_1 + (1 - \alpha) P_2) =
\alpha \mathsf{R}_z(P_1) + (1 - \alpha) \mathsf{R}_z(P_2)$$
in $[0, +\infty]$, requiring no integrability or measurability hypotheses. -/
theorem expectedEmpiricalRisk_convex_comb (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y))
    (P₁ P₂ : Measure M) (α : ℝ) :
    expectedEmpiricalRisk f ℓ z (convexCombMeasure α P₁ P₂) =
      ENNReal.ofReal α * expectedEmpiricalRisk f ℓ z P₁ +
        ENNReal.ofReal (1 - α) * expectedEmpiricalRisk f ℓ z P₂ := by
  simp only [expectedEmpiricalRisk, convexCombMeasure, lintegral_add_measure,
    lintegral_smul_measure, smul_eq_mul]

/-- The **ERM-RER objective function** $\mathsf{R}_z(P) + \lambda D(P \Vert Q) \in [-\infty,
+\infty]$ with reference measure $Q$, regularization factor $\lambda$, and
dataset $z$, backed directly by `expectedEmpiricalRisk` and `TauCeti.boltzmannEntropy`. -/
noncomputable def ermRerObjective (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M) (lam : ℝ)
    (z : List (X × Y)) (P : Measure M) : EReal :=
  (expectedEmpiricalRisk f ℓ z P : EReal) + (lam : EReal) * TauCeti.boltzmannEntropy Q P

/-- Definitional unfolding of `ermRerObjective`. -/
lemma ermRerObjective_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M) (lam : ℝ)
    (z : List (X × Y)) (P : Measure M) :
    ermRerObjective f ℓ Q lam z P =
      (expectedEmpiricalRisk f ℓ z P : EReal) + (lam : EReal) * TauCeti.boltzmannEntropy Q P :=
  rfl

/-- Under $P(\{\mathsf{L}_z = +\infty\}) = 0$, the ERM-RER objective coincides with the canonical
`MeasureTheory.variationalFreeEnergy` at inverse temperature $\beta = 1 / \lambda$. -/
theorem ermRerObjective_eq_variationalFreeEnergy {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    (Q : Measure M) {lam : ℝ} {z : List (X × Y)} {P : Measure M}
    (hPfin : P {θ | empiricalRisk f ℓ z θ = ⊤} = 0) :
    ermRerObjective f ℓ Q lam z P =
      MeasureTheory.variationalFreeEnergy Q (1 / lam) (empiricalRiskReal f ℓ z) P := by
  rw [ermRerObjective_def, MeasureTheory.variationalFreeEnergy_def,
    expectedEmpiricalRisk_eq_potentialEnergy hPfin, one_div, inv_inv]

end ExpectedEmpiricalRisk

/-! ### Section II-C: Log-Partition Function, Admissible Set, and Gibbs Measure -/

section GibbsMeasure

variable {M X Y : Type*}

/-- The extended Boltzmann weight $\exp(t\,\mathsf{L}_z(\theta)) \in [0, +\infty]$, assigning $0$
when $\mathsf{L}_z(\theta) = +\infty$ and $t < 0$, $1$ when $t = 0$, and $+\infty$ when
$\mathsf{L}_z(\theta) = +\infty$ and $t > 0$. -/
noncomputable def expRisk (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) (t : ℝ)
    (θ : M) : ℝ≥0∞ :=
  if empiricalRisk f ℓ z θ = ⊤ then
    if t < 0 then 0 else if t = 0 then 1 else ⊤
  else
    ENNReal.ofReal (Real.exp (t * empiricalRiskReal f ℓ z θ))

/-- Definitional unfolding of `expRisk`. -/
lemma expRisk_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (z : List (X × Y)) (t : ℝ) (θ : M) :
    expRisk f ℓ z t θ =
      if empiricalRisk f ℓ z θ = ⊤ then
        if t < 0 then 0 else if t = 0 then 1 else ⊤
      else
        ENNReal.ofReal (Real.exp (t * empiricalRiskReal f ℓ z θ)) :=
  rfl

lemma expRisk_eq_ofReal_exp_of_ne_top {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {z : List (X × Y)}
    {t : ℝ} {θ : M} (hθ : empiricalRisk f ℓ z θ ≠ ⊤) :
    expRisk f ℓ z t θ = ENNReal.ofReal (Real.exp (t * empiricalRiskReal f ℓ z θ)) := by
  simp [expRisk, hθ]

variable [MeasurableSpace M]

/-- Under $Q(\{\mathsf{L}_z = +\infty\}) = 0$, `expRisk f ℓ z t` agrees $Q$-almost everywhere
with `θ ↦ ENNReal.ofReal (Real.exp (t * empiricalRiskReal f ℓ z θ))`. -/
lemma ae_expRisk_eq_ofReal_exp {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0) (t : ℝ) :
    expRisk f ℓ z t =ᵐ[Q] fun θ ↦ ENNReal.ofReal (Real.exp (t * empiricalRiskReal f ℓ z θ)) := by
  have hae : ∀ᵐ θ ∂Q, empiricalRisk f ℓ z θ ≠ ⊤ := by
    rw [ae_iff]
    simpa [not_not] using hQfin
  filter_upwards [hae] with θ hθ
  exact expRisk_eq_ofReal_exp_of_ne_top hθ

/-- The **log-partition function** $K_{Q, z} : \mathbb{R} \to [-\infty, +\infty]$,
defined for $t \in \mathbb{R}$ by
$$K_{Q, z}(t) = \log\left(\int^- \exp\bigl(t \, \mathsf{L}_z(\theta)\bigr) \,
\mathrm{d}Q(\theta)\right),$$
returning $+\infty$ when the partition integral diverges and $-\infty$ when it vanishes. -/
noncomputable def logPartitionFun (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M)
    (z : List (X × Y)) (t : ℝ) : EReal :=
  let Z := ∫⁻ θ, expRisk f ℓ z t θ ∂Q
  if Z = ⊤ then ⊤ else if Z = 0 then ⊥ else (Real.log Z.toReal : EReal)

/-- Definitional unfolding of `logPartitionFun`. -/
lemma logPartitionFun_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M)
    (z : List (X × Y)) (t : ℝ) :
    logPartitionFun f ℓ Q z t =
      if (∫⁻ θ, expRisk f ℓ z t θ ∂Q) = ⊤ then ⊤
      else if (∫⁻ θ, expRisk f ℓ z t θ ∂Q) = 0 then ⊥
      else (Real.log (∫⁻ θ, expRisk f ℓ z t θ ∂Q).toReal : EReal) :=
  rfl

/-- `logPartitionFun f ℓ Q z t < ⊤` holds if and only if the partition integral
$\int^- \exp(t\,\mathsf{L}_z(\theta))\,\mathrm{d}Q(\theta)$ is finite. -/
theorem logPartitionFun_lt_top_iff {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    {z : List (X × Y)} {t : ℝ} :
    logPartitionFun f ℓ Q z t < ⊤ ↔ (∫⁻ θ, expRisk f ℓ z t θ ∂Q) < ⊤ := by
  rw [logPartitionFun_def]
  split_ifs with h1 h2
  · simp [h1]
  · simp [lt_top_iff_ne_top, h1]
  · simp [lt_top_iff_ne_top, h1]

/-- The **set of admissible regularization factors** $\mathcal{K}_{Q, z} \subset (0, +\infty)$,
defined directly by
$$\mathcal{K}_{Q, z} \triangleq \left\{ s > 0 : K_{Q, z}\left(-\frac{1}{s}\right) < +\infty
\right\}.$$ -/
def admissibleRegSet (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M)
    (z : List (X × Y)) : Set ℝ :=
  {s : ℝ | 0 < s ∧ logPartitionFun f ℓ Q z (-(1 / s)) < ⊤}

/-- Membership characterization for `admissibleRegSet`. -/
@[simp]
lemma mem_admissibleRegSet_iff {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    {z : List (X × Y)} {s : ℝ} :
    s ∈ admissibleRegSet f ℓ Q z ↔ 0 < s ∧ logPartitionFun f ℓ Q z (-(1 / s)) < ⊤ :=
  Iff.rfl

/-- Every admissible regularization factor $\lambda \in \mathcal{K}_{Q, z}$ is strictly positive. -/
lemma pos_of_mem_admissibleRegSet {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    {z : List (X × Y)} {lam : ℝ} (hlam : lam ∈ admissibleRegSet f ℓ Q z) :
    0 < lam :=
  hlam.1

/-- Under $Q(\{\mathsf{L}_z = +\infty\}) = 0$ and $Q$-a.e. measurability of $\mathsf{L}_z$,
membership $s \in \mathcal{K}_{Q, z}$ is equivalent to $s > 0$ and Bochner integrability of
$\theta \mapsto \exp\bigl(-\frac{1}{s} \mathsf{L}_z(\theta)\bigr)$ against $Q$. -/
theorem mem_admissibleRegSet_iff_integrable {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {s : ℝ} :
    s ∈ admissibleRegSet f ℓ Q z ↔
      0 < s ∧ Integrable (fun θ ↦ Real.exp (-((1 / s) * empiricalRiskReal f ℓ z θ))) Q := by
  rw [mem_admissibleRegSet_iff, logPartitionFun_lt_top_iff, lt_top_iff_ne_top]
  have hcongr : ∫⁻ θ, expRisk f ℓ z (-(1 / s)) θ ∂Q =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (-((1 / s) * empiricalRiskReal f ℓ z θ))) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_expRisk_eq_ofReal_exp hQfin (-(1 / s))] with θ hθ
    rw [hθ, neg_mul]
  have hmeas' :
      AEStronglyMeasurable (fun θ ↦ Real.exp (-((1 / s) * empiricalRiskReal f ℓ z θ))) Q :=
    ((hmeas.ennreal_toReal.const_mul (1 / s)).neg.exp).aestronglyMeasurable
  rw [hcongr, lintegral_ofReal_ne_top_iff_integrable hmeas'
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

/-- Under $Q(\{\mathsf{L}_z = +\infty\}) = 0$, $Q$-a.e. measurability of $\mathsf{L}_z$, and
`NeZero Q`, for every $\lambda \in \mathcal{K}_{Q, z}$, the log-partition value
$K_{Q, z}(-1/\lambda)$ is finite and agrees with `MeasureTheory.logPartition` and
`ProbabilityTheory.cgf`. -/
theorem logPartitionFun_eq_logPartition {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    [NeZero Q] {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) :
    logPartitionFun f ℓ Q z (-(1 / lam)) =
      (MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z) : EReal) := by
  have hint : Integrable (fun θ ↦ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) Q :=
    ((mem_admissibleRegSet_iff_integrable hQfin hmeas).1 hlam).2
  have hZeq : ∫⁻ θ, expRisk f ℓ z (-(1 / lam)) θ ∂Q =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_expRisk_eq_ofReal_exp hQfin (-(1 / lam))] with θ hθ
    rw [hθ, neg_mul]
  have hZne_top : (∫⁻ θ, expRisk f ℓ z (-(1 / lam)) θ ∂Q) ≠ ⊤ :=
    (logPartitionFun_lt_top_iff.1 hlam.2).ne
  have hZpos : 0 < ∫ θ, Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) ∂Q :=
    integral_exp_pos hint
  have hZtoReal : (∫⁻ θ, expRisk f ℓ z (-(1 / lam)) θ ∂Q).toReal =
      ∫ θ, Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) ∂Q := by
    rw [hZeq, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hint.aestronglyMeasurable]
  have hZne_zero : (∫⁻ θ, expRisk f ℓ z (-(1 / lam)) θ ∂Q) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hZtoReal
    linarith
  rw [logPartitionFun_def, ite_eq_right hZne_top, ite_eq_right hZne_zero, hZtoReal,
    MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def]

/-- Under the hypotheses of `logPartitionFun_eq_logPartition`, `logPartitionFun` agrees with
`ProbabilityTheory.cgf (empiricalRiskReal f ℓ z) Q (-(1 / lam))`. -/
theorem logPartitionFun_eq_cgf {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} [NeZero Q]
    {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) :
    logPartitionFun f ℓ Q z (-(1 / lam)) =
      (ProbabilityTheory.cgf (empiricalRiskReal f ℓ z) Q (-(1 / lam)) : EReal) := by
  rw [logPartitionFun_eq_logPartition hQfin hmeas hlam, MeasureTheory.logPartition_eq_cgf_neg,
    ProbabilityTheory.cgf_neg]

/-- The **Gibbs probability measure** $P^{(Q, \lambda)}_{\Theta \mid Z = z}$, defined via the
Boltzmann density `expRisk f ℓ z (-(1 / lam))`
normalized by the partition integral against $Q$ (assigning density $0$ where
$\mathsf{L}_z(\theta) = +\infty$). -/
noncomputable def gibbsMeasure (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M)
    (z : List (X × Y)) (lam : ℝ) : Measure M :=
  Q.withDensity fun θ ↦
    (∫⁻ θ', expRisk f ℓ z (-(1 / lam)) θ' ∂Q)⁻¹ * expRisk f ℓ z (-(1 / lam)) θ

/-- Definitional unfolding of `gibbsMeasure`. -/
lemma gibbsMeasure_def (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M) (z : List (X × Y))
    (lam : ℝ) :
    gibbsMeasure f ℓ Q z lam =
      Q.withDensity fun θ ↦
        (∫⁻ θ', expRisk f ℓ z (-(1 / lam)) θ' ∂Q)⁻¹ * expRisk f ℓ z (-(1 / lam)) θ :=
  rfl

/-- **Exact bridge to canonical `MeasureTheory.gibbsMeasure`**: under
$Q(\{\mathsf{L}_z = +\infty\}) = 0$, $Q$-a.e. measurability of $\mathsf{L}_z$, and
$\lambda \in \mathcal{K}_{Q, z}$, the paper's Gibbs measure `gibbsMeasure f ℓ Q z lam` equals
`MeasureTheory.gibbsMeasure Q (1 / lam) (empiricalRiskReal f ℓ z)`. -/
theorem gibbsMeasure_eq_paperLib_gibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} [NeZero Q] {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) :
    gibbsMeasure f ℓ Q z lam =
      MeasureTheory.gibbsMeasure Q (1 / lam) (empiricalRiskReal f ℓ z) := by
  have hint : Integrable (fun θ ↦ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) Q :=
    ((mem_admissibleRegSet_iff_integrable hQfin hmeas).1 hlam).2
  have hZeq : ∫⁻ θ, expRisk f ℓ z (-(1 / lam)) θ ∂Q =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_expRisk_eq_ofReal_exp hQfin (-(1 / lam))] with θ hθ
    rw [hθ, neg_mul]
  have hZpos : 0 < ∫ θ, Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) ∂Q :=
    integral_exp_pos hint
  have hZofReal : ∫⁻ θ, expRisk f ℓ z (-(1 / lam)) θ ∂Q =
      ENNReal.ofReal (∫ θ, Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) ∂Q) := by
    rw [hZeq, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  rw [gibbsMeasure_def, MeasureTheory.gibbsMeasure_def, Measure.tilted]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_expRisk_eq_ofReal_exp hQfin (-(1 / lam))] with θ hθ
  rw [hθ, neg_mul, hZofReal, ← ENNReal.ofReal_inv_of_pos hZpos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hZpos.le), inv_mul_eq_div]

/-- For $\lambda \in \mathcal{K}_{Q, z}$ and a nonzero reference measure $Q$ with
$Q(\{\mathsf{L}_z = +\infty\}) = 0$, the Gibbs measure $P^{(Q, \lambda)}_{\Theta \mid Z = z}$ is
a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    [NeZero Q] {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) :
    IsProbabilityMeasure (gibbsMeasure f ℓ Q z lam) := by
  rw [gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas hlam]
  exact MeasureTheory.isProbabilityMeasure_gibbsMeasure
    ((mem_admissibleRegSet_iff_integrable hQfin hmeas).1 hlam).2

/-- The Gibbs measure $P^{(Q, \lambda)}_{\Theta \mid Z = z}$ is always absolutely continuous with
respect to the reference measure $Q$. -/
theorem gibbsMeasure_absolutelyContinuous (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M)
    (z : List (X × Y)) (lam : ℝ) :
    gibbsMeasure f ℓ Q z lam ≪ Q :=
  withDensity_absolutelyContinuous Q _

/-- Under $Q(\{\mathsf{L}_z = +\infty\}) = 0$, $Q$-a.e. measurability of $\mathsf{L}_z$, and
$\lambda \in \mathcal{K}_{Q, z}$, the reference measure $Q$ is absolutely continuous with respect
to $P^{(Q, \lambda)}_{\Theta \mid Z = z}$, so $P^{(Q, \lambda)}_{\Theta \mid Z = z}$ and $Q$ are
mutually absolutely continuous. -/
theorem absolutelyContinuous_gibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    [NeZero Q] {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) :
    Q ≪ gibbsMeasure f ℓ Q z lam := by
  rw [gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas hlam]
  exact MeasureTheory.absolutelyContinuous_gibbsMeasure
    ((mem_admissibleRegSet_iff_integrable hQfin hmeas).1 hlam).2

end GibbsMeasure

end Papers.arxiv_2306_12380
