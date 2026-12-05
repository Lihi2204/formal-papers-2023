module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Analysis of the Relative Entropy Asymmetry in the Regularization
   of Empirical Risk Minimization", arXiv:2306.07123 (v1), https://arxiv.org/abs/2306.07123v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# Empirical Risk Minimization and the Type-I ERM-RER Problem

This module formalizes Section II (*Empirical Risk Minimization Problem*) and Section III (*The
Type-I ERM-RER Problem*) of Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent Poor,
*Analysis of the Relative Entropy Asymmetry in the Regularization of Empirical Risk Minimization*
(`arXiv:2306.07123v1`).

## Main declarations

* `Papers.arxiv_2306_07123.IsLossFunction`: loss function axioms $\ell(y_1, y_2) \ge 0$ and
  $\ell(y, y) = 0$.
* `Papers.arxiv_2306_07123.empiricalRisk`: empirical risk $\mathsf{L}_{\boldsymbol{z}}(\theta)$
  induced by a model $\theta$ on a dataset $\boldsymbol{z}$.
* `Papers.arxiv_2306_07123.ermSolutions`: empirical risk minimizer set
  $\mathcal{T}(\boldsymbol{z}) = \arg\min_{\theta \in \mathcal{M}}
  \mathsf{L}_{\boldsymbol{z}}(\theta)$, with finite-domain existence
  (`ermSolutions_nonempty_of_finite`) and an explicit infinite-domain emptiness witness
  (`exists_ermSolutions_eq_empty`).
* `Papers.arxiv_2306_07123.expectedEmpiricalRisk`: expected empirical risk
  $\mathsf{R}_{\boldsymbol{z}}(Q) = \int \mathsf{L}_{\boldsymbol{z}}(\theta)\,\mathrm{d}Q(\theta)$
  (Definition 1).
* `Papers.arxiv_2306_07123.typeIDomain`, `Papers.arxiv_2306_07123.typeIObjective`: the Type-I
  optimization domain $\triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ and objective
  $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(P \| Q)$.
* `Papers.arxiv_2306_07123.typeIKFunction`, `Papers.arxiv_2306_07123.typeIKSet`: log-partition
  function $K_{Q,\boldsymbol{z}}(t)$ and admissible parameter set $\mathcal{K}_{Q,\boldsymbol{z}}$.
* `Papers.arxiv_2306_07123.typeIGibbsDensity`, `Papers.arxiv_2306_07123.typeIGibbsMeasure`:
  the Type-I Gibbs probability measure $P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$
  and its unique optimality for the Type-I ERM-RER problem (Lemma 1,
  `rnDeriv_typeIGibbsMeasure_ae_eq`, `typeIObjective_typeIGibbsMeasure_le`,
  `typeIObjective_eq_iff_eq_typeIGibbsMeasure`).

## Source correspondence

* `\label{sec:ERMproblem}`, `\label{EqHatTheta}`: `IsLossFunction`, `empiricalRisk`, `ermSolutions`,
  `ermSolutions_nonempty_of_finite`, `exists_ermSolutions_eq_empty`.
* `\label{DefEmpiricalRisk}`, `\label{EqRxy}`: `expectedEmpiricalRisk`.
* `\label{sec:Type1ERM_RER}`, `\label{DefSetTriangUp}`:
  `typeIDomain`, `typeIObjective`.
* `\label{LemmOptimalModelType1}`,
  `\label{EqGenpdfType1}`: `typeIKFunction`, `typeIKSet`, `typeIKSet_eq_Ioi`,
  `typeIGibbsDensity`, `typeIGibbsMeasure`, `rnDeriv_typeIGibbsMeasure_ae_eq`,
  `typeIObjective_eq_add_klDiv`, `typeIObjective_typeIGibbsMeasure_le`,
  `typeIObjective_eq_iff_eq_typeIGibbsMeasure`,
  `lintegral_add_klDiv_eq_klDiv_typeIGibbsMeasure_add`,
  `lintegral_add_klDiv_typeIGibbsMeasure_le`, `lintegral_add_klDiv_eq_iff_eq_typeIGibbsMeasure`.

## Formalization Notes

None in Sections II and III.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_07123

/-! ### Section II: Empirical Risk Minimization Problem -/

section EmpiricalRisk

variable {M X Y : Type*}

/-- A loss (or risk) function $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, +\infty)$ is
nonnegative and satisfies $\ell(y, y) = 0$ for all $y \in \mathcal{Y}$. -/
def IsLossFunction (ℓ : Y → Y → ℝ) : Prop :=
  (∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) ∧ ∀ y : Y, ℓ y y = 0

@[simp, grind =]
lemma isLossFunction_iff {ℓ : Y → Y → ℝ} :
    IsLossFunction ℓ ↔ (∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) ∧ ∀ y : Y, ℓ y y = 0 :=
  Iff.rfl

lemma IsLossFunction.nonneg {ℓ : Y → Y → ℝ} (hℓ : IsLossFunction ℓ) (y₁ y₂ : Y) :
    0 ≤ ℓ y₁ y₂ :=
  hℓ.1 y₁ y₂

lemma IsLossFunction.self_eq_zero {ℓ : Y → Y → ℝ} (hℓ : IsLossFunction ℓ) (y : Y) :
    ℓ y y = 0 :=
  hℓ.2 y

/-- The empirical risk $\mathsf{L}_{\boldsymbol{z}}(\theta) =
\frac{1}{n} \sum_{i=1}^n \ell(f(\theta, x_i), y_i)$ induced by a model $\theta \in \mathcal{M}$
with respect to a dataset $\boldsymbol{z} = ((x_1, y_1), \dots, (x_n, y_n))$. -/
noncomputable def empiricalRisk (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (θ : M) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f θ (z i).1) (z i).2

lemma empiricalRisk_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (θ : M) :
    empiricalRisk f ℓ z θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f θ (z i).1) (z i).2 :=
  rfl

/-- If the loss function is nonnegative, then the empirical risk is nonnegative everywhere. -/
lemma empiricalRisk_nonneg {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) (z : Fin n → X × Y) (θ : M) :
    0 ≤ empiricalRisk f ℓ z θ := by
  rw [empiricalRisk_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hℓ (f θ (z i).1) (z i).2)

/-- Under `IsLossFunction ℓ`, the empirical risk is nonnegative everywhere. -/
lemma IsLossFunction.empiricalRisk_nonneg {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    (hℓ : IsLossFunction ℓ) (z : Fin n → X × Y) (θ : M) :
    0 ≤ empiricalRisk f ℓ z θ :=
  Papers.arxiv_2306_07123.empiricalRisk_nonneg hℓ.1 z θ

/-- If a model $\theta$ reproduces every label in the dataset and $\ell(y, y) = 0$, its empirical
risk vanishes. -/
lemma empiricalRisk_eq_zero_of_forall_eq {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    (hℓ : IsLossFunction ℓ) {z : Fin n → X × Y} {θ : M}
    (hθ : ∀ i : Fin n, f θ (z i).1 = (z i).2) :
    empiricalRisk f ℓ z θ = 0 := by
  rw [empiricalRisk_def]
  have hsum : (∑ i : Fin n, ℓ (f θ (z i).1) (z i).2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hθ i, hℓ.self_eq_zero]
  rw [hsum, mul_zero]

/-- For a nonempty dataset ($n > 0$) and nonnegative loss $\ell$, the empirical risk vanishes at
$\theta$ if and only if the pointwise loss vanishes at every sample in the dataset. -/
lemma empiricalRisk_eq_zero_iff {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    (hn : 0 < n) (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) (z : Fin n → X × Y) (θ : M) :
    empiricalRisk f ℓ z θ = 0 ↔ ∀ i : Fin n, ℓ (f θ (z i).1) (z i).2 = 0 := by
  rw [empiricalRisk_def, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
  simp only [hn.ne', false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hℓ (f θ (z i).1) (z i).2]
  simp

/-- Measurability of the empirical risk when each sample loss is measurable in $\theta$. -/
lemma Measurable.empiricalRisk [MeasurableSpace M] {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} (h : ∀ i : Fin n, Measurable fun θ ↦ ℓ (f θ (z i).1) (z i).2) :
    Measurable (empiricalRisk f ℓ z) := by
  unfold Papers.arxiv_2306_07123.empiricalRisk
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ h i)

/-- The set of empirical risk minimization solutions
$\mathcal{T}(\boldsymbol{z}) = \arg\min_{\theta \in \mathcal{M}}
\mathsf{L}_{\boldsymbol{z}}(\theta)$. -/
def ermSolutions (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ} (z : Fin n → X × Y) : Set M :=
  {θ : M | ∀ θ' : M, empiricalRisk f ℓ z θ ≤ empiricalRisk f ℓ z θ'}

lemma ermSolutions_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ} (z : Fin n → X × Y) :
    ermSolutions f ℓ z =
      {θ : M | ∀ θ' : M, empiricalRisk f ℓ z θ ≤ empiricalRisk f ℓ z θ'} :=
  rfl

@[simp, grind =]
lemma mem_ermSolutions_iff {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {θ : M} :
    θ ∈ ermSolutions f ℓ z ↔ ∀ θ' : M, empiricalRisk f ℓ z θ ≤ empiricalRisk f ℓ z θ' :=
  Iff.rfl

/-- If the model space $\mathcal{M}$ is finite and nonempty, the ERM solution set
$\mathcal{T}(\boldsymbol{z})$ is nonempty. -/
theorem ermSolutions_nonempty_of_finite [Finite M] [Nonempty M]
    (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ} (z : Fin n → X × Y) :
    (ermSolutions f ℓ z).Nonempty := by
  obtain ⟨θ, -, hθ⟩ := Set.Finite.exists_minimalFor (empiricalRisk f ℓ z) Set.univ
    Set.finite_univ Set.univ_nonempty
  refine ⟨θ, fun θ' ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact not_lt.2 (hθ trivial hlt.le) hlt

/-- In general, on an infinite model space $\mathcal{M}$, there exist a genuine loss function $\ell$
satisfying `IsLossFunction ℓ`, a prediction map $f$, and a dataset $\boldsymbol{z}$ for which the
ERM solution set $\mathcal{T}(\boldsymbol{z})$ is empty. -/
theorem exists_ermSolutions_eq_empty :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (z : Fin 1 → ℝ × ℝ),
      IsLossFunction ℓ ∧ ermSolutions f ℓ z = ∅ := by
  refine ⟨fun θ _ ↦ Real.exp θ, fun y₁ y₂ ↦ |y₁ - y₂|, fun _ ↦ (0, 0), ?_, ?_⟩
  · refine ⟨fun y₁ y₂ ↦ abs_nonneg _, fun y ↦ by simp⟩
  · ext θ
    simp only [mem_ermSolutions_iff, mem_empty_iff_false, iff_false]
    push Not
    refine ⟨θ - 1, ?_⟩
    simp [empiricalRisk, abs_of_pos (Real.exp_pos _)]

/-- **Expected Empirical Risk** (Definition 1): for a measure $Q$ on $(\mathcal{M},
\mathcal{F}(\mathcal{M}))$, $\mathsf{R}_{\boldsymbol{z}}(Q) =
\int \mathsf{L}_{\boldsymbol{z}}(\theta)\,\mathrm{d}Q(\theta)$. -/
noncomputable def expectedEmpiricalRisk [MeasurableSpace M] (f : M → X → Y)
    (ℓ : Y → Y → ℝ) {n : ℕ} (z : Fin n → X × Y) (Q : Measure M) : ℝ :=
  ∫ θ, empiricalRisk f ℓ z θ ∂Q

lemma expectedEmpiricalRisk_def [MeasurableSpace M] (f : M → X → Y)
    (ℓ : Y → Y → ℝ) {n : ℕ} (z : Fin n → X × Y) (Q : Measure M) :
    expectedEmpiricalRisk f ℓ z Q = ∫ θ, empiricalRisk f ℓ z θ ∂Q :=
  rfl

/-- Expected empirical risk is nonnegative whenever the loss function is nonnegative. -/
lemma expectedEmpiricalRisk_nonneg [MeasurableSpace M] {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) (z : Fin n → X × Y) (Q : Measure M) :
    0 ≤ expectedEmpiricalRisk f ℓ z Q :=
  integral_nonneg fun θ ↦ empiricalRisk_nonneg hℓ z θ

/-- If $\theta^\star \in \mathcal{T}(\boldsymbol{z})$ is an ERM minimizer, then its empirical risk
lower-bounds the expected empirical risk of every probability measure $Q$ with integrable empirical
risk. -/
lemma empiricalRisk_le_expectedEmpiricalRisk_of_mem_ermSolutions [MeasurableSpace M]
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y} {θ : M}
    (hθ : θ ∈ ermSolutions f ℓ z) (Q : Measure M) [IsProbabilityMeasure Q]
    (hint : Integrable (empiricalRisk f ℓ z) Q) :
    empiricalRisk f ℓ z θ ≤ expectedEmpiricalRisk f ℓ z Q := by
  have hconst : empiricalRisk f ℓ z θ = ∫ _, empiricalRisk f ℓ z θ ∂Q := by simp
  rw [hconst, expectedEmpiricalRisk_def]
  exact integral_mono (integrable_const _) hint hθ

end EmpiricalRisk

/-! ### Section III: The Type-I ERM-RER Problem -/

section TypeI

variable {M X Y : Type*} [MeasurableSpace M]

/-- The optimization domain $\triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) =
\{P \in \triangle(\mathcal{M}, \mathcal{F}(\mathcal{M})) : P \ll Q\}$ for the Type-I ERM-RER
problem. -/
def typeIDomain (Q : Measure M) : Set (Measure M) :=
  {P : Measure M | IsProbabilityMeasure P ∧ P ≪ Q}

lemma typeIDomain_def (Q : Measure M) :
    typeIDomain Q = {P : Measure M | IsProbabilityMeasure P ∧ P ≪ Q} :=
  rfl

@[simp, grind =]
lemma mem_typeIDomain_iff {Q P : Measure M} :
    P ∈ typeIDomain Q ↔ IsProbabilityMeasure P ∧ P ≪ Q :=
  Iff.rfl

lemma self_mem_typeIDomain (Q : Measure M) [IsProbabilityMeasure Q] :
    Q ∈ typeIDomain Q :=
  ⟨‹_›, Measure.AbsolutelyContinuous.rfl⟩

/-- The Type-I ERM-RER objective $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(P \| Q)$. -/
noncomputable def typeIObjective (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (P : Measure M) : ℝ :=
  expectedEmpiricalRisk f ℓ z P + lam * (klDiv P Q).toReal

lemma typeIObjective_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (P : Measure M) :
    typeIObjective f ℓ z Q lam P =
      expectedEmpiricalRisk f ℓ z P + lam * (klDiv P Q).toReal :=
  rfl

/-- The log-partition (cumulant generating) function
$K_{Q,\boldsymbol{z}}(t) = \log\left(\int \exp(t \mathsf{L}_{\boldsymbol{z}}(\theta))
\,\mathrm{d}Q(\theta)\right)$ of Lemma 1. -/
noncomputable def typeIKFunction (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (t : ℝ) : ℝ :=
  Real.log (∫ θ, Real.exp (t * empiricalRisk f ℓ z θ) ∂Q)

lemma typeIKFunction_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (t : ℝ) :
    typeIKFunction f ℓ z Q t =
      Real.log (∫ θ, Real.exp (t * empiricalRisk f ℓ z θ) ∂Q) :=
  rfl

/-- The set $\mathcal{K}_{Q,\boldsymbol{z}} = \{s > 0 : K_{Q,\boldsymbol{z}}(-1/s) < +\infty\}$ of
admissible Type-I regularization factors, characterized by $Q$-integrability of the tilted
exponential $\theta \mapsto \exp(-(1/s)\mathsf{L}_{\boldsymbol{z}}(\theta))$. -/
def typeIKSet (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) : Set ℝ :=
  {s : ℝ | 0 < s ∧ Integrable (fun θ ↦ Real.exp (-(1 / s) * empiricalRisk f ℓ z θ)) Q}

lemma typeIKSet_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) :
    typeIKSet f ℓ z Q =
      {s : ℝ | 0 < s ∧ Integrable (fun θ ↦ Real.exp (-(1 / s) * empiricalRisk f ℓ z θ)) Q} :=
  rfl

@[simp, grind =]
lemma mem_typeIKSet_iff {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} {s : ℝ} :
    s ∈ typeIKSet f ℓ z Q ↔
      0 < s ∧ Integrable (fun θ ↦ Real.exp (-(1 / s) * empiricalRisk f ℓ z θ)) Q :=
  Iff.rfl

/-- For any finite measure $Q$, measurable empirical risk, and nonnegative loss function,
$\theta \mapsto \exp(-(1/s)\mathsf{L}_{\boldsymbol{z}}(\theta))$ is bounded in $(0, 1]$ and
therefore $Q$-integrable for every $s > 0$. -/
lemma integrable_exp_neg_inv_mul_empiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {s : ℝ} (hs : 0 < s) :
    Integrable (fun θ ↦ Real.exp (-(1 / s) * empiricalRisk f ℓ z θ)) Q := by
  refine (integrable_const (1 : ℝ)).mono'
    (Real.measurable_exp.comp_aemeasurable (hmeas.const_mul _)).aestronglyMeasurable ?_
  refine ae_of_all Q fun θ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hL : 0 ≤ empiricalRisk f ℓ z θ := empiricalRisk_nonneg hℓ z θ
  have hs' : -(1 / s) ≤ 0 := neg_nonpos.2 (one_div_nonneg.2 hs.le)
  exact mul_nonpos_of_nonpos_of_nonneg hs' hL

/-- When $Q$ is a finite measure and the empirical risk is nonnegative and $Q$-a.e. measurable,
every positive regularization factor $s > 0$ belongs to $\mathcal{K}_{Q,\boldsymbol{z}}$, so
$\mathcal{K}_{Q,\boldsymbol{z}} = (0, \infty)$. -/
theorem typeIKSet_eq_Ioi {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    typeIKSet f ℓ z Q = Ioi 0 := by
  ext s
  simp only [mem_typeIKSet_iff, mem_Ioi, and_iff_left_iff_imp]
  exact integrable_exp_neg_inv_mul_empiricalRisk hmeas hℓ

/-- The Type-I Gibbs Radon–Nikodym density
$\exp\left(-K_{Q,\boldsymbol{z}}(-1/\lambda) - \frac{1}{\lambda}
\mathsf{L}_{\boldsymbol{z}}(\theta)\right)$ of equation (11). -/
noncomputable def typeIGibbsDensity (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (θ : M) : ℝ :=
  Real.exp (-typeIKFunction f ℓ z Q (-(1 / lam)) - (1 / lam) * empiricalRisk f ℓ z θ)

lemma typeIGibbsDensity_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (θ : M) :
    typeIGibbsDensity f ℓ z Q lam θ =
      Real.exp (-typeIKFunction f ℓ z Q (-(1 / lam)) - (1 / lam) * empiricalRisk f ℓ z θ) :=
  rfl

lemma typeIGibbsDensity_pos (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (θ : M) :
    0 < typeIGibbsDensity f ℓ z Q lam θ :=
  Real.exp_pos _

/-- For $\lambda \in \mathcal{K}_{Q,\boldsymbol{z}}$ and `[NeZero Q]`, the Type-I Gibbs density
equals the normalized exponential $\frac{\exp(-(1/\lambda)\mathsf{L}_{\boldsymbol{z}}(\theta))}{\int
\exp(-(1/\lambda)\mathsf{L}_{\boldsymbol{z}}(\nu))\,\mathrm{d}Q(\nu)}$. -/
lemma typeIGibbsDensity_eq_div {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [NeZero Q] {lam : ℝ}
    (hlam : lam ∈ typeIKSet f ℓ z Q) (θ : M) :
    typeIGibbsDensity f ℓ z Q lam θ =
      Real.exp (-(1 / lam) * empiricalRisk f ℓ z θ) /
        ∫ ν, Real.exp (-(1 / lam) * empiricalRisk f ℓ z ν) ∂Q := by
  have hZ : 0 < ∫ ν, Real.exp (-(1 / lam) * empiricalRisk f ℓ z ν) ∂Q :=
    integral_exp_pos hlam.2
  rw [typeIGibbsDensity_def, typeIKFunction_def, sub_eq_add_neg, ← neg_mul,
    Real.exp_add, Real.exp_neg, Real.exp_log hZ, mul_comm, ← div_eq_mul_inv]

/-- The Type-I Gibbs probability measure
$P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ whose Radon–Nikodym derivative with
respect to $Q$ is given by equation (11). -/
noncomputable def typeIGibbsMeasure (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) : Measure M :=
  Q.withDensity (fun θ ↦ ENNReal.ofReal (typeIGibbsDensity f ℓ z Q lam θ))

lemma typeIGibbsMeasure_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) :
    typeIGibbsMeasure f ℓ z Q lam =
      Q.withDensity (fun θ ↦ ENNReal.ofReal (typeIGibbsDensity f ℓ z Q lam θ)) :=
  rfl

/-- For $\lambda \in \mathcal{K}_{Q,\boldsymbol{z}}$ and `[NeZero Q]`, the Type-I Gibbs measure
coincides with Mathlib's exponentially tilted measure
`Q.tilted (fun θ ↦ -(1 / lam) * empiricalRisk f ℓ z θ)`. -/
lemma typeIGibbsMeasure_eq_tilted {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [NeZero Q] {lam : ℝ}
    (hlam : lam ∈ typeIKSet f ℓ z Q) :
    typeIGibbsMeasure f ℓ z Q lam =
      Q.tilted (fun θ ↦ -(1 / lam) * empiricalRisk f ℓ z θ) := by
  rw [typeIGibbsMeasure_def, Measure.tilted]
  congr with θ
  rw [typeIGibbsDensity_eq_div hlam]

/-- The Type-I Gibbs measure is a probability measure whenever $\lambda \in
\mathcal{K}_{Q,\boldsymbol{z}}$. -/
theorem isProbabilityMeasure_typeIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [NeZero Q] {lam : ℝ}
    (hlam : lam ∈ typeIKSet f ℓ z Q) :
    IsProbabilityMeasure (typeIGibbsMeasure f ℓ z Q lam) := by
  rw [typeIGibbsMeasure_eq_tilted hlam]
  exact isProbabilityMeasure_tilted hlam.2

/-- The Type-I Gibbs measure belongs to $\triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$. -/
theorem typeIGibbsMeasure_mem_typeIDomain {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [NeZero Q] {lam : ℝ}
    (hlam : lam ∈ typeIKSet f ℓ z Q) :
    typeIGibbsMeasure f ℓ z Q lam ∈ typeIDomain Q :=
  ⟨isProbabilityMeasure_typeIGibbsMeasure hlam,
    withDensity_absolutelyContinuous Q _⟩

/-- The reference measure $Q$ is also absolutely continuous with respect to the Type-I Gibbs
measure, since the Gibbs density is strictly positive everywhere. -/
theorem absolutelyContinuous_typeIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [NeZero Q] {lam : ℝ}
    (hlam : lam ∈ typeIKSet f ℓ z Q) :
    Q ≪ typeIGibbsMeasure f ℓ z Q lam := by
  rw [typeIGibbsMeasure_eq_tilted hlam]
  exact absolutelyContinuous_tilted hlam.2

/-- **Radon–Nikodym derivative of the Type-I Gibbs measure** (Lemma 1, equation (11)): for
$\lambda \in \mathcal{K}_{Q,\boldsymbol{z}}$, the Radon–Nikodym derivative of
$P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ with respect to $Q$ equals
$\exp\left(-K_{Q,\boldsymbol{z}}(-1/\lambda) -
\frac{1}{\lambda}\mathsf{L}_{\boldsymbol{z}}(\theta)\right)$ $Q$-almost everywhere. -/
theorem rnDeriv_typeIGibbsMeasure_ae_eq {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [SigmaFinite Q] {lam : ℝ}
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) :
    (typeIGibbsMeasure f ℓ z Q lam).rnDeriv Q =ᵐ[Q]
      fun θ ↦ ENNReal.ofReal (typeIGibbsDensity f ℓ z Q lam θ) := by
  rw [typeIGibbsMeasure_def]
  refine Measure.rnDeriv_withDensity₀ Q ?_
  unfold typeIGibbsDensity
  exact (Real.measurable_exp.comp_aemeasurable
    (aemeasurable_const.sub (hmeas.const_mul _))).ennreal_ofReal

/-- Real-valued Radon–Nikodym derivative form of Lemma 1, equation (11). -/
theorem toReal_rnDeriv_typeIGibbsMeasure_ae_eq {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [SigmaFinite Q] {lam : ℝ}
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) :
    (fun θ ↦ ((typeIGibbsMeasure f ℓ z Q lam).rnDeriv Q θ).toReal) =ᵐ[Q]
      typeIGibbsDensity f ℓ z Q lam := by
  filter_upwards [rnDeriv_typeIGibbsMeasure_ae_eq (lam := lam) hmeas] with θ hθ
  rw [hθ, ENNReal.toReal_ofReal (typeIGibbsDensity_pos f ℓ z Q lam θ).le]

/-- Elementary inequality $u e^{-u} \le 1$, used to show that the empirical risk is automatically
integrable under the Type-I Gibbs measure without assuming $Q$-integrability of the empirical
risk. -/
private lemma mul_exp_neg_le_one (u : ℝ) :
    u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc u * Real.exp (-u)
    _ ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- For $\lambda \in \mathcal{K}_{Q,\boldsymbol{z}}$ and nonnegative loss $\ell$, the empirical risk
is always integrable with respect to the Type-I Gibbs measure. -/
theorem integrable_empiricalRisk_typeIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIKSet f ℓ z Q) :
    Integrable (empiricalRisk f ℓ z) (typeIGibbsMeasure f ℓ z Q lam) := by
  have hlam_pos : 0 < lam := hlam.1
  have hZ : 0 < ∫ ν, Real.exp (-(1 / lam) * empiricalRisk f ℓ z ν) ∂Q :=
    integral_exp_pos hlam.2
  have hdens_meas : AEMeasurable
      (fun θ ↦ ENNReal.ofReal (typeIGibbsDensity f ℓ z Q lam θ)) Q := by
    unfold typeIGibbsDensity
    exact (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.sub (hmeas.const_mul _))).ennreal_ofReal
  rw [typeIGibbsMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hdens_meas
      (ae_of_all Q fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq : (fun θ : M ↦ (ENNReal.ofReal (typeIGibbsDensity f ℓ z Q lam θ)).toReal •
      empiricalRisk f ℓ z θ) =
      fun θ : M ↦ typeIGibbsDensity f ℓ z Q lam θ * empiricalRisk f ℓ z θ := by
    ext θ
    rw [smul_eq_mul, ENNReal.toReal_ofReal (typeIGibbsDensity_pos f ℓ z Q lam θ).le]
  rw [h_eq]
  refine (integrable_const
    (lam / ∫ ν, Real.exp (-(1 / lam) * empiricalRisk f ℓ z ν) ∂Q)).mono' ?_ ?_
  · unfold typeIGibbsDensity
    exact ((Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.sub (hmeas.const_mul _))).mul hmeas).aestronglyMeasurable
  · refine ae_of_all Q fun θ ↦ ?_
    have hL : 0 ≤ empiricalRisk f ℓ z θ := empiricalRisk_nonneg hℓ z θ
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (typeIGibbsDensity_pos f ℓ z Q lam θ).le hL),
      typeIGibbsDensity_eq_div hlam]
    have hbound := mul_exp_neg_le_one ((1 / lam) * empiricalRisk f ℓ z θ)
    rw [← neg_mul] at hbound
    calc Real.exp (-(1 / lam) * empiricalRisk f ℓ z θ) /
          (∫ ν, Real.exp (-(1 / lam) * empiricalRisk f ℓ z ν) ∂Q) * empiricalRisk f ℓ z θ
      _ = (lam / ∫ ν, Real.exp (-(1 / lam) * empiricalRisk f ℓ z ν) ∂Q) *
          ((1 / lam) * empiricalRisk f ℓ z θ * Real.exp (-(1 / lam) * empiricalRisk f ℓ z θ)) := by
        field_simp [hlam_pos.ne']
      _ ≤ (lam / ∫ ν, Real.exp (-(1 / lam) * empiricalRisk f ℓ z ν) ∂Q) * 1 :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = lam / ∫ ν, Real.exp (-(1 / lam) * empiricalRisk f ℓ z ν) ∂Q := mul_one _

/-- The log-likelihood ratio between the Type-I Gibbs measure and $Q$ is integrable under the
Type-I Gibbs measure, so $\mathsf{D}(P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}
\| Q) < \infty$. -/
theorem integrable_llr_typeIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIKSet f ℓ z Q) :
    Integrable (llr (typeIGibbsMeasure f ℓ z Q lam) Q)
      (typeIGibbsMeasure f ℓ z Q lam) := by
  have hIntL := integrable_empiricalRisk_typeIGibbsMeasure hmeas hℓ hlam
  have h_ac : typeIGibbsMeasure f ℓ z Q lam ≪ Q :=
    (typeIGibbsMeasure_mem_typeIDomain hlam).2
  have h_llr : llr (typeIGibbsMeasure f ℓ z Q lam) Q =ᵐ[typeIGibbsMeasure f ℓ z Q lam]
      fun θ ↦ -typeIKFunction f ℓ z Q (-(1 / lam)) - (1 / lam) * empiricalRisk f ℓ z θ := by
    filter_upwards [h_ac.ae_le (toReal_rnDeriv_typeIGibbsMeasure_ae_eq (lam := lam) hmeas)]
      with θ hθ
    simp only [llr_def, hθ, typeIGibbsDensity_def, Real.log_exp]
  rw [integrable_congr h_llr]
  have : IsProbabilityMeasure (typeIGibbsMeasure f ℓ z Q lam) :=
    isProbabilityMeasure_typeIGibbsMeasure hlam
  exact (integrable_const _).sub (hIntL.const_mul _)

/-- The Kullback–Leibler divergence of the Type-I Gibbs measure with respect to $Q$ is finite. -/
theorem klDiv_typeIGibbsMeasure_ne_top {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIKSet f ℓ z Q) :
    klDiv (typeIGibbsMeasure f ℓ z Q lam) Q ≠ ∞ :=
  klDiv_ne_top (typeIGibbsMeasure_mem_typeIDomain hlam).2
    (integrable_llr_typeIGibbsMeasure hmeas hℓ hlam)

/-- The optimal value of the Type-I ERM-RER objective achieved by the Gibbs measure
$P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ is
$-\lambda K_{Q,\boldsymbol{z}}(-1/\lambda)$. -/
theorem typeIObjective_typeIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIKSet f ℓ z Q) :
    typeIObjective f ℓ z Q lam (typeIGibbsMeasure f ℓ z Q lam) =
      -lam * typeIKFunction f ℓ z Q (-(1 / lam)) := by
  set Pstar := typeIGibbsMeasure f ℓ z Q lam
  have hPstar_prob : IsProbabilityMeasure Pstar := isProbabilityMeasure_typeIGibbsMeasure hlam
  have h_ac : Pstar ≪ Q := (typeIGibbsMeasure_mem_typeIDomain hlam).2
  have hIntL := integrable_empiricalRisk_typeIGibbsMeasure hmeas hℓ hlam
  have hIntLlr := integrable_llr_typeIGibbsMeasure hmeas hℓ hlam
  have h_llr : llr Pstar Q =ᵐ[Pstar]
      fun θ ↦ -typeIKFunction f ℓ z Q (-(1 / lam)) - (1 / lam) * empiricalRisk f ℓ z θ := by
    filter_upwards [h_ac.ae_le (toReal_rnDeriv_typeIGibbsMeasure_ae_eq (lam := lam) hmeas)]
      with θ hθ
    dsimp only [llr_def, Pstar]
    rw [hθ, typeIGibbsDensity_def, Real.log_exp]
  rw [typeIObjective_def, expectedEmpiricalRisk_def,
    toReal_klDiv_of_measure_eq h_ac (by simp),
    integral_congr_ae h_llr,
    integral_sub (integrable_const _) (hIntL.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have hlam_ne : lam ≠ 0 := hlam.1.ne'
  field_simp [hlam_ne]
  ring

/-- **Exact variational decomposition for the Type-I ERM-RER objective**: for every probability
measure $P \in \triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ with integrable empirical risk
and finite relative entropy with respect to $Q$,
$$\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(P \| Q) =
  \left(\mathsf{R}_{\boldsymbol{z}}(P^\star) + \lambda \mathsf{D}(P^\star \| Q)\right) +
  \lambda \mathsf{D}(P \| P^\star),$$
where $P^\star = P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ is the Type-I Gibbs
measure. -/
theorem typeIObjective_eq_add_klDiv {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ typeIDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl : klDiv P Q ≠ ∞) :
    typeIObjective f ℓ z Q lam P =
      typeIObjective f ℓ z Q lam (typeIGibbsMeasure f ℓ z Q lam) +
        lam * (klDiv P (typeIGibbsMeasure f ℓ z Q lam)).toReal := by
  have hP_prob : IsProbabilityMeasure P := hP.1
  have hPQ : P ≪ Q := hP.2
  have hIntLlr : Integrable (llr P Q) P := (klDiv_ne_top_iff.1 hkl).2
  set Pstar := typeIGibbsMeasure f ℓ z Q lam
  have hPstar_prob : IsProbabilityMeasure Pstar := isProbabilityMeasure_typeIGibbsMeasure hlam
  have hPstar_eq : Pstar = Q.tilted (fun θ ↦ -(1 / lam) * empiricalRisk f ℓ z θ) :=
    typeIGibbsMeasure_eq_tilted hlam
  have hPPstar : P ≪ Pstar := hPQ.trans (absolutelyContinuous_typeIGibbsMeasure hlam)
  have hIntLlr_star : Integrable (llr P Pstar) P := by
    rw [hPstar_eq]
    exact integrable_llr_tilted_right hPQ (hintL.const_mul _) hIntLlr hlam.2
  rw [typeIObjective_typeIGibbsMeasure hmeas hℓ hlam,
    typeIObjective_def, expectedEmpiricalRisk_def,
    toReal_klDiv_of_measure_eq hPQ (by simp),
    toReal_klDiv_of_measure_eq hPPstar (by simp),
    hPstar_eq,
    integral_llr_tilted_right hPQ (hintL.const_mul _) hlam.2 hIntLlr,
    integral_const_mul, ← typeIKFunction_def]
  have hlam_ne : lam ≠ 0 := hlam.1.ne'
  field_simp [hlam_ne]
  ring

/-- **Optimality of the Type-I Gibbs probability measure** (Lemma 1): for all
$\lambda \in \mathcal{K}_{Q,\boldsymbol{z}}$, the Type-I Gibbs measure
$P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ minimizes the Type-I ERM-RER
objective $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(P \| Q)$ over all
$P \in \triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ with integrable empirical risk and finite
relative entropy. -/
theorem typeIObjective_typeIGibbsMeasure_le {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ typeIDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl : klDiv P Q ≠ ∞) :
    typeIObjective f ℓ z Q lam (typeIGibbsMeasure f ℓ z Q lam) ≤
      typeIObjective f ℓ z Q lam P := by
  rw [typeIObjective_eq_add_klDiv hmeas hℓ hlam hP hintL hkl]
  exact le_add_of_nonneg_right (mul_nonneg hlam.1.le ENNReal.toReal_nonneg)

/-- **Uniqueness of the Type-I ERM-RER solution** (Lemma 1): a probability measure
$P \in \triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ (with integrable empirical risk and
finite relative entropy) achieves the minimum Type-I ERM-RER objective if and only if
$P = P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem typeIObjective_eq_iff_eq_typeIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ typeIDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl : klDiv P Q ≠ ∞) :
    typeIObjective f ℓ z Q lam P =
      typeIObjective f ℓ z Q lam (typeIGibbsMeasure f ℓ z Q lam) ↔
        P = typeIGibbsMeasure f ℓ z Q lam := by
  have hP_prob : IsProbabilityMeasure P := hP.1
  have hPQ : P ≪ Q := hP.2
  have hIntLlr : Integrable (llr P Q) P := (klDiv_ne_top_iff.1 hkl).2
  set Pstar := typeIGibbsMeasure f ℓ z Q lam
  have hPstar_prob : IsProbabilityMeasure Pstar := isProbabilityMeasure_typeIGibbsMeasure hlam
  have hPPstar : P ≪ Pstar := hPQ.trans (absolutelyContinuous_typeIGibbsMeasure hlam)
  have hIntLlr_star : Integrable (llr P Pstar) P := by
    dsimp only [Pstar]
    rw [typeIGibbsMeasure_eq_tilted hlam]
    exact integrable_llr_tilted_right hPQ (hintL.const_mul _) hIntLlr hlam.2
  have hkl_star : klDiv P Pstar ≠ ∞ := klDiv_ne_top hPPstar hIntLlr_star
  rw [typeIObjective_eq_add_klDiv hmeas hℓ hlam hP hintL hkl, add_eq_left,
    mul_eq_zero, or_iff_right hlam.1.ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left hkl_star, klDiv_eq_zero_iff]

/-- **Extended-real (`ℝ≥0∞`) Type-I Gibbs optimality identity** (Lemma 1, requiring no
integrability or finite-entropy hypotheses on $P$): for every probability measure $P$,
$$\int^- \mathrm{ofReal}\left(\frac{1}{\lambda}\mathsf{L}_{\boldsymbol{z}}(\theta)\right)
\,\mathrm{d}P(\theta) + \mathrm{klDiv}(P, Q) =
\mathrm{klDiv}\left(P, P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}\right) +
\mathrm{ofReal}\left(-K_{Q,\boldsymbol{z}}\left(-\frac{1}{\lambda}\right)\right).$$ -/
theorem lintegral_add_klDiv_eq_klDiv_typeIGibbsMeasure_add {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : 0 < lam)
    (P : Measure M) [IsProbabilityMeasure P] :
    (∫⁻ θ, ENNReal.ofReal ((1 / lam) * empiricalRisk f ℓ z θ) ∂P) + klDiv P Q =
      klDiv P (typeIGibbsMeasure f ℓ z Q lam) +
        ENNReal.ofReal (-typeIKFunction f ℓ z Q (-(1 / lam))) := by
  have hlam' : lam ∈ typeIKSet f ℓ z Q := by
    rw [typeIKSet_eq_Ioi hmeas hℓ]
    exact hlam
  have h_tilted := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := P) (ν := Q)
    (f := fun θ ↦ (1 / lam) * empiricalRisk f ℓ z θ)
    (hmeas.const_mul _)
    (ae_of_all Q fun θ ↦ mul_nonneg (one_div_nonneg.2 hlam.le) (empiricalRisk_nonneg hℓ z θ))
  rw [typeIGibbsMeasure_eq_tilted hlam', typeIKFunction_def]
  simpa only [neg_mul] using h_tilted.symm

/-- **Extended-real (`ℝ≥0∞`) Type-I Gibbs optimality** (Lemma 1, requiring no integrability or
finite-entropy hypotheses on $P$). -/
theorem lintegral_add_klDiv_typeIGibbsMeasure_le {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : 0 < lam)
    (P : Measure M) [IsProbabilityMeasure P] :
    (∫⁻ θ, ENNReal.ofReal ((1 / lam) * empiricalRisk f ℓ z θ) ∂typeIGibbsMeasure f ℓ z Q lam) +
        klDiv (typeIGibbsMeasure f ℓ z Q lam) Q ≤
      (∫⁻ θ, ENNReal.ofReal ((1 / lam) * empiricalRisk f ℓ z θ) ∂P) + klDiv P Q := by
  have hlam' : lam ∈ typeIKSet f ℓ z Q := by
    rw [typeIKSet_eq_Ioi hmeas hℓ]
    exact hlam
  have : IsProbabilityMeasure (typeIGibbsMeasure f ℓ z Q lam) :=
    isProbabilityMeasure_typeIGibbsMeasure hlam'
  rw [lintegral_add_klDiv_eq_klDiv_typeIGibbsMeasure_add hmeas hℓ hlam _,
    lintegral_add_klDiv_eq_klDiv_typeIGibbsMeasure_add hmeas hℓ hlam P,
    klDiv_self, zero_add]
  exact le_add_self

/-- **Extended-real (`ℝ≥0∞`) Type-I Gibbs uniqueness** (Lemma 1, requiring no integrability or
finite-entropy hypotheses on $P$). -/
theorem lintegral_add_klDiv_eq_iff_eq_typeIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : 0 < lam)
    (P : Measure M) [IsProbabilityMeasure P] :
    (∫⁻ θ, ENNReal.ofReal ((1 / lam) * empiricalRisk f ℓ z θ) ∂P) + klDiv P Q =
      (∫⁻ θ, ENNReal.ofReal ((1 / lam) * empiricalRisk f ℓ z θ) ∂typeIGibbsMeasure f ℓ z Q lam) +
        klDiv (typeIGibbsMeasure f ℓ z Q lam) Q ↔
      P = typeIGibbsMeasure f ℓ z Q lam := by
  have hlam' : lam ∈ typeIKSet f ℓ z Q := by
    rw [typeIKSet_eq_Ioi hmeas hℓ]
    exact hlam
  have : IsProbabilityMeasure (typeIGibbsMeasure f ℓ z Q lam) :=
    isProbabilityMeasure_typeIGibbsMeasure hlam'
  rw [lintegral_add_klDiv_eq_klDiv_typeIGibbsMeasure_add hmeas hℓ hlam P,
    lintegral_add_klDiv_eq_klDiv_typeIGibbsMeasure_add hmeas hℓ hlam _,
    klDiv_self, zero_add]
  constructor
  · intro h
    have h0 : klDiv P (typeIGibbsMeasure f ℓ z Q lam) +
        ENNReal.ofReal (-typeIKFunction f ℓ z Q (-(1 / lam))) =
        0 + ENNReal.ofReal (-typeIKFunction f ℓ z Q (-(1 / lam))) := by
      simpa only [zero_add] using h
    exact klDiv_eq_zero_iff.1 ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h0)
  · rintro rfl
    simp [klDiv_self]

end TypeI

end Papers.arxiv_2306_07123
