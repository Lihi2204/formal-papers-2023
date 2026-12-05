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

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Papers.arxiv_2306_07123.TypeI

/-!
# Type-II ERM-RER Domains, Essential Infimum, and Smoothness of $\bar{K}_{Q,\boldsymbol{z}}$

This module formalizes the Type-II ERM-RER optimization domains, empirical risk sublevel sets,
essential infimum $\delta^\star_{Q,\boldsymbol{z}}$, normalizing integral $\Phi(\beta)$,
admissible regularization set $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, normalizing function
$\bar{K}_{Q,\boldsymbol{z}}$, and its strict monotonicity and $C^\infty$ smoothness (Lemma 4)
from Section IV of Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent Poor,
*Analysis of the Relative Entropy Asymmetry in the Regularization of Empirical Risk Minimization*
(`arXiv:2306.07123v1`).

## Main declarations

* `Papers.arxiv_2306_07123.typeIIDomain`, `Papers.arxiv_2306_07123.mutualACDomain`,
  `Papers.arxiv_2306_07123.typeIIObjective`: the Type-II optimization domain
  $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$, the mutual absolute continuity
  domain $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$, and the Type-II ERM-RER objective
  $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P)$.
* `Papers.arxiv_2306_07123.riskSublevelSet`, `Papers.arxiv_2306_07123.deltaStar`,
  `Papers.arxiv_2306_07123.riskMinLevelSet`: the empirical risk sublevel sets
  $\mathcal{L}_{\boldsymbol{z}}(\delta)$, the essential infimum $\delta^\star_{Q,\boldsymbol{z}}$,
  and the minimum level set $\mathcal{L}^\star_{Q,\boldsymbol{z}}$.
* `Papers.arxiv_2306_07123.typeIINormIntegral`, `Papers.arxiv_2306_07123.typeIIKSet`,
  `Papers.arxiv_2306_07123.typeIIKFunction`: the normalizing integral
  $\Phi(\beta) = \int (\beta + \mathsf{L}_{\boldsymbol{z}}(\theta))^{-1}\,\mathrm{d}Q(\theta)$, the
  admissible regularization set $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, and the normalizing
  function $\bar{K}_{Q,\boldsymbol{z}}$.
* `Papers.arxiv_2306_07123.strictMonoOn_typeIIKFunction`,
  `Papers.arxiv_2306_07123.isOpen_typeIIKSet`,
  `Papers.arxiv_2306_07123.contDiffAt_typeIIKFunction`,
  `Papers.arxiv_2306_07123.contDiffOn_typeIIKFunction`,
  `Papers.arxiv_2306_07123.differentiableOn_typeIIKFunction`,
  `Papers.arxiv_2306_07123.continuousOn_typeIIKFunction`: Lemma 4 ($\bar{K}_{Q,\boldsymbol{z}}$ is
  strictly increasing, continuous, differentiable, and $C^\infty$ smooth on
  $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$).

## Source correspondence

* `\label{sec:Type2ERM_RER}`,
  `\label{Eq_ProofT2supset}`: `typeIIDomain`, `mutualACDomain`,
  `mutualACDomain_subset_typeIIDomain`, `typeIIObjective`.
* `\label{EqType2LsetLamb2zero}`, `\label{EqDefSetLStarQz}`:
  `riskSublevelSet`, `deltaStar`, `riskMinLevelSet`.
* `\label{EqType2Krescaling}`,
  `\label{Eq_Type2KConstrain}`: `typeIINormIntegral`, `typeIIKSet`, `typeIIKFunction`,
  `typeIIKFunction_mem_Ioi`, `integral_div_typeIIKFunction_add_empiricalRisk`.
* `\label{lemm_InfDevKtype2}`: `strictMonoOn_typeIIKFunction`, `continuousOn_typeIIKFunction`,
  `differentiableOn_typeIIKFunction`, `contDiffOn_typeIIKFunction`, `contDiffAt_typeIIKFunction`.

## Formalization Notes

None in the results proved in this module; see `README.md#formalization-notes` for Lemma 5 and
Theorem 1 / Lemma 3.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2306_07123

section TypeIISetup

variable {M X Y : Type*} [MeasurableSpace M]

/-- The optimization domain $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) =
\{P \in \triangle(\mathcal{M}, \mathcal{F}(\mathcal{M})) : Q \ll P\}$ for the Type-II ERM-RER
problem (equation (13)). -/
def typeIIDomain (Q : Measure M) : Set (Measure M) :=
  {P : Measure M | IsProbabilityMeasure P ∧ Q ≪ P}

lemma typeIIDomain_def (Q : Measure M) :
    typeIIDomain Q = {P : Measure M | IsProbabilityMeasure P ∧ Q ≪ P} :=
  rfl

@[simp, grind =]
lemma mem_typeIIDomain_iff {Q P : Measure M} :
    P ∈ typeIIDomain Q ↔ IsProbabilityMeasure P ∧ Q ≪ P :=
  Iff.rfl

lemma self_mem_typeIIDomain (Q : Measure M) [IsProbabilityMeasure Q] :
    Q ∈ typeIIDomain Q :=
  ⟨‹_›, Measure.AbsolutelyContinuous.rfl⟩

/-- The mutually absolutely continuous domain
$\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) =
\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) \cap
\triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ for the ancillary Type-II optimization problem
(equation (19)). -/
def mutualACDomain (Q : Measure M) : Set (Measure M) :=
  typeIIDomain Q ∩ typeIDomain Q

lemma mutualACDomain_def (Q : Measure M) :
    mutualACDomain Q = typeIIDomain Q ∩ typeIDomain Q :=
  rfl

@[simp, grind =]
lemma mem_mutualACDomain_iff {Q P : Measure M} :
    P ∈ mutualACDomain Q ↔ IsProbabilityMeasure P ∧ Q ≪ P ∧ P ≪ Q := by
  simp only [mutualACDomain, mem_inter_iff, mem_typeIIDomain_iff, mem_typeIDomain_iff]
  tauto

/-- Inclusion $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) \subseteq
\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ (equation (28)). -/
lemma mutualACDomain_subset_typeIIDomain (Q : Measure M) :
    mutualACDomain Q ⊆ typeIIDomain Q :=
  inter_subset_left

lemma mutualACDomain_subset_typeIDomain (Q : Measure M) :
    mutualACDomain Q ⊆ typeIDomain Q :=
  inter_subset_right

lemma self_mem_mutualACDomain (Q : Measure M) [IsProbabilityMeasure Q] :
    Q ∈ mutualACDomain Q :=
  ⟨self_mem_typeIIDomain Q, self_mem_typeIDomain Q⟩

/-- The Type-II ERM-RER objective $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P)$
(equations (12) and (18)). -/
noncomputable def typeIIObjective (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (P : Measure M) : ℝ :=
  expectedEmpiricalRisk f ℓ z P + lam * (klDiv Q P).toReal

lemma typeIIObjective_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (P : Measure M) :
    typeIIObjective f ℓ z Q lam P =
      expectedEmpiricalRisk f ℓ z P + lam * (klDiv Q P).toReal :=
  rfl

end TypeIISetup

/-! ### Empirical Risk Sublevel Sets and Essential Infimum $\delta^\star_{Q,\boldsymbol{z}}$ -/

section SublevelSets

variable {M X Y : Type*}

/-- The empirical risk sublevel set
$\mathcal{L}_{\boldsymbol{z}}(\delta) = \{\theta \in \mathcal{M} :
\mathsf{L}_{\boldsymbol{z}}(\theta) \le \delta\}$ (equation (31)). -/
def riskSublevelSet (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (δ : ℝ) : Set M :=
  {θ : M | empiricalRisk f ℓ z θ ≤ δ}

lemma riskSublevelSet_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (δ : ℝ) :
    riskSublevelSet f ℓ z δ = {θ : M | empiricalRisk f ℓ z θ ≤ δ} :=
  rfl

@[simp, grind =]
lemma mem_riskSublevelSet_iff {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {δ : ℝ} {θ : M} :
    θ ∈ riskSublevelSet f ℓ z δ ↔ empiricalRisk f ℓ z θ ≤ δ :=
  Iff.rfl

lemma riskSublevelSet_mono {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    riskSublevelSet f ℓ z δ₁ ⊆ riskSublevelSet f ℓ z δ₂ :=
  fun _ hθ ↦ hθ.trans hδ

lemma MeasurableSet.riskSublevelSet [MeasurableSpace M] {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} (hmeas : Measurable (empiricalRisk f ℓ z)) (δ : ℝ) :
    MeasurableSet (riskSublevelSet f ℓ z δ) :=
  hmeas measurableSet_Iic

variable [MeasurableSpace M]

/-- The essential infimum of the empirical risk with respect to $Q$,
$\delta^\star_{Q,\boldsymbol{z}} = \inf\{\delta \in [0, \infty) :
Q(\mathcal{L}_{\boldsymbol{z}}(\delta)) > 0\}$ (equation (32)). -/
noncomputable def deltaStar (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) : ℝ :=
  sInf {δ : ℝ | 0 ≤ δ ∧ 0 < Q (riskSublevelSet f ℓ z δ)}

lemma deltaStar_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) :
    deltaStar f ℓ z Q = sInf {δ : ℝ | 0 ≤ δ ∧ 0 < Q (riskSublevelSet f ℓ z δ)} :=
  rfl

lemma bddBelow_deltaStar_set (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) :
    BddBelow {δ : ℝ | 0 ≤ δ ∧ 0 < Q (riskSublevelSet f ℓ z δ)} :=
  ⟨0, fun _ hδ ↦ hδ.1⟩

/-- For any nonzero measure $Q$, the set of thresholds $\delta \ge 0$ with
$Q(\mathcal{L}_{\boldsymbol{z}}(\delta)) > 0$ is nonempty, since
$\mathcal{M} = \bigcup_{k \in \mathbb{N}} \mathcal{L}_{\boldsymbol{z}}(k)$. -/
lemma nonempty_deltaStar_set (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) [NeZero Q] :
    {δ : ℝ | 0 ≤ δ ∧ 0 < Q (riskSublevelSet f ℓ z δ)}.Nonempty := by
  have huniv : (⋃ k : ℕ, riskSublevelSet f ℓ z (k : ℝ)) = univ := by
    ext θ
    simp only [mem_iUnion, mem_riskSublevelSet_iff, mem_univ, iff_true]
    exact exists_nat_ge (empiricalRisk f ℓ z θ)
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ k : ℕ, Q (riskSublevelSet f ℓ z (k : ℝ)) = 0 := by
    intro k
    by_contra hk
    have hmem : (k : ℝ) ∈ {δ : ℝ | 0 ≤ δ ∧ 0 < Q (riskSublevelSet f ℓ z δ)} :=
      ⟨Nat.cast_nonneg k, pos_iff_ne_zero.2 hk⟩
    rw [hne] at hmem
    exact hmem
  have hQuniv : Q univ = 0 := by
    rw [← huniv]
    exact measure_iUnion_null hzero
  exact (Measure.measure_univ_ne_zero.2 (NeZero.ne Q)) hQuniv

/-- $\delta^\star_{Q,\boldsymbol{z}}$ is always nonnegative. -/
lemma deltaStar_nonneg (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) :
    0 ≤ deltaStar f ℓ z Q :=
  Real.sInf_nonneg fun _ hδ ↦ hδ.1

/-- If $\delta \ge 0$ satisfies $Q(\mathcal{L}_{\boldsymbol{z}}(\delta)) > 0$, then
$\delta^\star_{Q,\boldsymbol{z}} \le \delta$. -/
lemma deltaStar_le_of_measure_pos {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : 0 < Q (riskSublevelSet f ℓ z δ)) :
    deltaStar f ℓ z Q ≤ δ :=
  csInf_le (bddBelow_deltaStar_set f ℓ z Q) ⟨hδ0, hδ⟩

/-- For every $\delta < \delta^\star_{Q,\boldsymbol{z}}$ and nonnegative loss $\ell$,
$Q(\mathcal{L}_{\boldsymbol{z}}(\delta)) = 0$. -/
lemma measure_riskSublevelSet_eq_zero_of_lt_deltaStar {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M}
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {δ : ℝ} (hδ : δ < deltaStar f ℓ z Q) :
    Q (riskSublevelSet f ℓ z δ) = 0 := by
  by_cases hδ0 : 0 ≤ δ
  · by_contra hne
    exact not_le_of_gt hδ (deltaStar_le_of_measure_pos hδ0 (pos_iff_ne_zero.2 hne))
  · push Not at hδ0
    have hempty : riskSublevelSet f ℓ z δ = ∅ := by
      ext θ
      simp only [mem_riskSublevelSet_iff, mem_empty_iff_false, iff_false]
      linarith [empiricalRisk_nonneg (f := f) hℓ z θ]
    simp [hempty]

/-- For every $\delta > \delta^\star_{Q,\boldsymbol{z}}$ and nonzero measure $Q$,
$Q(\mathcal{L}_{\boldsymbol{z}}(\delta)) > 0$. -/
lemma measure_riskSublevelSet_pos_of_deltaStar_lt {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [NeZero Q]
    {δ : ℝ} (hδ : deltaStar f ℓ z Q < δ) :
    0 < Q (riskSublevelSet f ℓ z δ) := by
  obtain ⟨δ', hδ'_mem, hδ'_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_deltaStar_set f ℓ z Q) hδ
  exact hδ'_mem.2.trans_le (measure_mono (riskSublevelSet_mono hδ'_lt.le))

/-- The empirical risk is at least $\delta^\star_{Q,\boldsymbol{z}}$ $Q$-almost everywhere. -/
theorem ae_deltaStar_le_empiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    ∀ᵐ θ ∂Q, deltaStar f ℓ z Q ≤ empiricalRisk f ℓ z θ := by
  rw [ae_iff]
  have h_eq : {θ : M | ¬ deltaStar f ℓ z Q ≤ empiricalRisk f ℓ z θ} =
      ⋃ m : ℕ, riskSublevelSet f ℓ z (deltaStar f ℓ z Q - 1 / ((m : ℝ) + 1)) := by
    ext θ
    simp only [mem_ofPred_eq, not_le, mem_iUnion, mem_riskSublevelSet_iff]
    constructor
    · intro hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  rw [h_eq]
  refine measure_iUnion_null fun m ↦ ?_
  apply measure_riskSublevelSet_eq_zero_of_lt_deltaStar hℓ
  have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
  linarith

/-- The minimum empirical risk level set
$\mathcal{L}^\star_{Q,\boldsymbol{z}} = \{\theta \in \mathcal{M} :
\mathsf{L}_{\boldsymbol{z}}(\theta) = \delta^\star_{Q,\boldsymbol{z}}\}$ (equation (33)). -/
noncomputable def riskMinLevelSet (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) : Set M :=
  {θ : M | empiricalRisk f ℓ z θ = deltaStar f ℓ z Q}

lemma riskMinLevelSet_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) :
    riskMinLevelSet f ℓ z Q = {θ : M | empiricalRisk f ℓ z θ = deltaStar f ℓ z Q} :=
  rfl

@[simp, grind =]
lemma mem_riskMinLevelSet_iff {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} {θ : M} :
    θ ∈ riskMinLevelSet f ℓ z Q ↔ empiricalRisk f ℓ z θ = deltaStar f ℓ z Q :=
  Iff.rfl

lemma riskMinLevelSet_subset_riskSublevelSet (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) :
    riskMinLevelSet f ℓ z Q ⊆ riskSublevelSet f ℓ z (deltaStar f ℓ z Q) :=
  fun _ hθ ↦ le_of_eq hθ

end SublevelSets

/-! ### The Normalizing Integral $\Phi(\beta)$ and Smoothness of $\bar{K}_{Q,\boldsymbol{z}}$
(Lemma 4) -/

section TypeIINormalization

variable {M X Y : Type*} [MeasurableSpace M]

/-- The normalizing integral
$\Phi(\beta) = \int \frac{1}{\beta + \mathsf{L}_{\boldsymbol{z}}(\theta)}\,\mathrm{d}Q(\theta)$
associated with equation (15). -/
noncomputable def typeIINormIntegral (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (β : ℝ) : ℝ :=
  ∫ θ, (β + empiricalRisk f ℓ z θ)⁻¹ ∂Q

lemma typeIINormIntegral_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (β : ℝ) :
    typeIINormIntegral f ℓ z Q β = ∫ θ, (β + empiricalRisk f ℓ z θ)⁻¹ ∂Q :=
  rfl

/-- Higher-order moment integrals
$\Phi_k(\beta) = \int (\beta + \mathsf{L}_{\boldsymbol{z}}(\theta))^{-(k+1)}\,\mathrm{d}Q(\theta)$
used to establish $C^\infty$ smoothness of $\Phi$ on
$(-\delta^\star_{Q,\boldsymbol{z}}, \infty)$. -/
private noncomputable def typeIIMomentIntegral (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (k : ℕ) (β : ℝ) : ℝ :=
  ∫ θ, ((β + empiricalRisk f ℓ z θ) ^ (k + 1))⁻¹ ∂Q

private lemma typeIIMomentIntegral_zero (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (β : ℝ) :
    typeIIMomentIntegral f ℓ z Q 0 β = typeIINormIntegral f ℓ z Q β := by
  simp [typeIIMomentIntegral, typeIINormIntegral]

/-- For $\beta > -\delta^\star_{Q,\boldsymbol{z}}$, $\beta + \mathsf{L}_{\boldsymbol{z}}(\theta)
\ge \beta + \delta^\star_{Q,\boldsymbol{z}} > 0$ $Q$-almost everywhere. -/
lemma ae_add_empiricalRisk_ge {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) (β : ℝ) :
    ∀ᵐ θ ∂Q, β + deltaStar f ℓ z Q ≤ β + empiricalRisk f ℓ z θ := by
  filter_upwards [ae_deltaStar_le_empiricalRisk (z := z) (Q := Q) hℓ] with θ hθ
  linarith

lemma ae_add_empiricalRisk_pos {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂)
    {β : ℝ} (hβ : -deltaStar f ℓ z Q < β) :
    ∀ᵐ θ ∂Q, 0 < β + empiricalRisk f ℓ z θ := by
  filter_upwards [ae_add_empiricalRisk_ge (z := z) (Q := Q) hℓ β] with θ hθ
  linarith

/-- For $\beta > -\delta^\star_{Q,\boldsymbol{z}}$ and any $k \in \mathbb{N}$, the integrand
$\theta \mapsto (\beta + \mathsf{L}_{\boldsymbol{z}}(\theta))^{-(k+1)}$ is bounded and
$Q$-integrable. -/
private lemma integrable_pow_inv_add_empiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) (k : ℕ) {β : ℝ} (hβ : -deltaStar f ℓ z Q < β) :
    Integrable (fun θ ↦ ((β + empiricalRisk f ℓ z θ) ^ (k + 1))⁻¹) Q := by
  have hc : 0 < β + deltaStar f ℓ z Q := by linarith
  refine (integrable_const (((β + deltaStar f ℓ z Q) ^ (k + 1))⁻¹)).mono'
    (((hmeas.const_add β).pow_const (k + 1)).inv).aestronglyMeasurable ?_
  filter_upwards [ae_add_empiricalRisk_ge (z := z) (Q := Q) hℓ β] with θ hθ
  have hpos : 0 < (β + empiricalRisk f ℓ z θ) ^ (k + 1) :=
    pow_pos (by linarith) (k + 1)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  exact inv_anti₀ (pow_pos hc (k + 1)) (pow_le_pow_left₀ hc.le hθ (k + 1))

/-- For $\beta > -\delta^\star_{Q,\boldsymbol{z}}$, the normalizing integrand
$\theta \mapsto (\beta + \mathsf{L}_{\boldsymbol{z}}(\theta))^{-1}$ is $Q$-integrable. -/
lemma integrable_inv_add_empiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {β : ℝ} (hβ : -deltaStar f ℓ z Q < β) :
    Integrable (fun θ ↦ (β + empiricalRisk f ℓ z θ)⁻¹) Q := by
  simpa using integrable_pow_inv_add_empiricalRisk hmeas hℓ 0 hβ

private lemma typeIIMomentIntegral_pos {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) (k : ℕ) {β : ℝ} (hβ : -deltaStar f ℓ z Q < β) :
    0 < typeIIMomentIntegral f ℓ z Q k β := by
  rw [typeIIMomentIntegral, integral_pos_iff_support_of_nonneg_ae]
  · have h_ae : ∀ᵐ θ ∂Q, θ ∈ Function.support
        (fun θ ↦ ((β + empiricalRisk f ℓ z θ) ^ (k + 1))⁻¹) := by
      filter_upwards [ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hβ] with θ hθ
      simp only [Function.mem_support, ne_eq, inv_eq_zero, pow_eq_zero_iff', not_and]
      intro h0
      linarith
    have h_univ : Q (Function.support
        (fun θ ↦ ((β + empiricalRisk f ℓ z θ) ^ (k + 1))⁻¹)) = Q univ :=
      measure_congr (ae_eq_univ.2 h_ae)
    rw [h_univ]
    exact pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 (NeZero.ne Q))
  · filter_upwards [ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hβ] with θ hθ
    exact inv_nonneg.2 (pow_nonneg hθ.le (k + 1))
  · exact integrable_pow_inv_add_empiricalRisk hmeas hℓ k hβ

/-- For $\beta > -\delta^\star_{Q,\boldsymbol{z}}$, the normalizing integral $\Phi(\beta)$ is
strictly positive. -/
lemma typeIINormIntegral_pos {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {β : ℝ} (hβ : -deltaStar f ℓ z Q < β) :
    0 < typeIINormIntegral f ℓ z Q β := by
  rw [← typeIIMomentIntegral_zero]
  exact typeIIMomentIntegral_pos hmeas hℓ 0 hβ

/-- Upper bound $\Phi(\beta) \le (\beta + \delta^\star_{Q,\boldsymbol{z}})^{-1}$ for a probability
measure $Q$ and $\beta > -\delta^\star_{Q,\boldsymbol{z}}$. -/
lemma typeIINormIntegral_le_inv {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {β : ℝ} (hβ : -deltaStar f ℓ z Q < β) :
    typeIINormIntegral f ℓ z Q β ≤ (β + deltaStar f ℓ z Q)⁻¹ := by
  have hc : 0 < β + deltaStar f ℓ z Q := by linarith
  have hconst : (β + deltaStar f ℓ z Q)⁻¹ = ∫ _, (β + deltaStar f ℓ z Q)⁻¹ ∂Q := by simp
  rw [typeIINormIntegral_def, hconst]
  refine integral_mono_ae (integrable_inv_add_empiricalRisk hmeas hℓ hβ)
    (integrable_const _) ?_
  filter_upwards [ae_add_empiricalRisk_ge (z := z) (Q := Q) hℓ β] with θ hθ
  exact inv_anti₀ hc hθ

/-- The normalizing integral $\Phi(\beta)$ is strictly decreasing on
$(-\delta^\star_{Q,\boldsymbol{z}}, \infty)$. -/
theorem strictAntiOn_typeIINormIntegral {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    StrictAntiOn (typeIINormIntegral f ℓ z Q) (Ioi (-deltaStar f ℓ z Q)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  rw [mem_Ioi] at hβ₁ hβ₂
  have hint₁ := integrable_inv_add_empiricalRisk hmeas hℓ hβ₁
  have hint₂ := integrable_inv_add_empiricalRisk hmeas hℓ hβ₂
  rw [typeIINormIntegral_def, typeIINormIntegral_def, ← sub_pos, ← integral_sub hint₁ hint₂,
    integral_pos_iff_support_of_nonneg_ae]
  · have h_ae : ∀ᵐ θ ∂Q, θ ∈ Function.support (fun a ↦
        (β₁ + empiricalRisk f ℓ z a)⁻¹ - (β₂ + empiricalRisk f ℓ z a)⁻¹) := by
      filter_upwards [ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hβ₁] with θ hθ₁
      have hθ₂ : β₁ + empiricalRisk f ℓ z θ < β₂ + empiricalRisk f ℓ z θ := by linarith
      simp only [Function.mem_support, ne_eq, sub_eq_zero]
      exact (inv_strictAnti₀ hθ₁ hθ₂).ne'
    have h_univ : Q (Function.support (fun a ↦
        (β₁ + empiricalRisk f ℓ z a)⁻¹ - (β₂ + empiricalRisk f ℓ z a)⁻¹)) = Q univ :=
      measure_congr (ae_eq_univ.2 h_ae)
    rw [h_univ]
    exact pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 (NeZero.ne Q))
  · filter_upwards [ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hβ₁] with θ hθ₁
    have hθ₂ : β₁ + empiricalRisk f ℓ z θ ≤ β₂ + empiricalRisk f ℓ z θ := by linarith
    exact sub_nonneg.2 (inv_anti₀ hθ₁ hθ₂)
  · exact hint₁.sub hint₂

/-- Pointwise derivative of $x \mapsto ((x + c)^{k+1})^{-1}$ for $x + c \ne 0$. -/
private lemma hasDerivAt_pow_inv_add (c : ℝ) (k : ℕ) {x : ℝ} (hx : x + c ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ ((y + c) ^ (k + 1))⁻¹)
      (-(k + 1 : ℝ) * ((x + c) ^ (k + 2))⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y + c) 1 x := (hasDerivAt_id x).add_const c
  have h2 : HasDerivAt (fun y : ℝ ↦ (y + c) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (x + c) ^ (k + 1 - 1) * 1) x :=
    HasDerivAt.pow h1 (k + 1)
  have h3 := h2.inv (pow_ne_zero (k + 1) hx)
  convert h3 using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
  have hpow : ((x + c) ^ (k + 1)) ^ 2 = (x + c) ^ (k + 2) * (x + c) ^ k := by
    rw [← pow_mul, ← pow_add]
    ring_nf
  rw [hpow]
  have hxk : (x + c) ^ k ≠ 0 := pow_ne_zero k hx
  have hxk2 : (x + c) ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hx
  field_simp [hxk, hxk2]

/-- Differentiation under the integral sign for all moment integrals $\Phi_k$ on
$(-\delta^\star_{Q,\boldsymbol{z}}, \infty)$:
$\Phi_k'(\beta_0) = -(k + 1)\Phi_{k+1}(\beta_0)$. -/
private lemma hasDerivAt_typeIIMomentIntegral {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) (k : ℕ) {β₀ : ℝ} (hβ₀ : -deltaStar f ℓ z Q < β₀) :
    HasDerivAt (typeIIMomentIntegral f ℓ z Q k)
      (-(k + 1 : ℝ) * typeIIMomentIntegral f ℓ z Q (k + 1) β₀) β₀ := by
  set m := (β₀ - deltaStar f ℓ z Q) / 2
  have hm_lt : m < β₀ := by
    dsimp [m]
    linarith
  have hm_gt : -deltaStar f ℓ z Q < m := by
    dsimp [m]
    linarith
  have hmc : 0 < m + deltaStar f ℓ z Q := by linarith
  let bound : M → ℝ := fun _ ↦ (k + 1 : ℝ) * ((m + deltaStar f ℓ z Q) ^ (k + 2))⁻¹
  have h_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun β θ ↦ ((β + empiricalRisk f ℓ z θ) ^ (k + 1))⁻¹)
    (F' := fun β θ ↦ -(k + 1 : ℝ) * ((β + empiricalRisk f ℓ z θ) ^ (k + 2))⁻¹)
    (bound := bound) (s := Ioi m)
    (Ioi_mem_nhds hm_lt)
    (Eventually.of_forall fun β ↦
      (((hmeas.const_add β).pow_const (k + 1)).inv).aestronglyMeasurable)
    (integrable_pow_inv_add_empiricalRisk hmeas hℓ k hβ₀)
    ((((hmeas.const_add β₀).pow_const (k + 2)).inv).const_mul _).aestronglyMeasurable
    ?_ (integrable_const _) ?_).2
  · rw [integral_const_mul] at h_deriv
    exact h_deriv
  · filter_upwards [ae_deltaStar_le_empiricalRisk (z := z) (Q := Q) hℓ] with θ hθ β hβ
    rw [mem_Ioi] at hβ
    have hβθ : m + deltaStar f ℓ z Q ≤ β + empiricalRisk f ℓ z θ := by linarith
    have hpos : 0 < (β + empiricalRisk f ℓ z θ) ^ (k + 2) :=
      pow_pos (by linarith) (k + 2)
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)),
      abs_of_pos (inv_pos.2 hpos)]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hmc (k + 2)) (pow_le_pow_left₀ hmc.le hβθ (k + 2)))
      (by positivity)
  · filter_upwards [ae_deltaStar_le_empiricalRisk (z := z) (Q := Q) hℓ] with θ hθ β hβ
    rw [mem_Ioi] at hβ
    have hne : β + empiricalRisk f ℓ z θ ≠ 0 := by linarith
    exact hasDerivAt_pow_inv_add (empiricalRisk f ℓ z θ) k hne

/-- Derivative of the normalizing integral $\Phi(\beta)$ at any
$\beta_0 > -\delta^\star_{Q,\boldsymbol{z}}$. -/
theorem hasDerivAt_typeIINormIntegral {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {β₀ : ℝ} (hβ₀ : -deltaStar f ℓ z Q < β₀) :
    HasDerivAt (typeIINormIntegral f ℓ z Q)
      (-∫ θ, ((β₀ + empiricalRisk f ℓ z θ) ^ 2)⁻¹ ∂Q) β₀ := by
  have h := hasDerivAt_typeIIMomentIntegral hmeas hℓ 0 hβ₀
  have hfun : typeIIMomentIntegral f ℓ z Q 0 = typeIINormIntegral f ℓ z Q :=
    funext (typeIIMomentIntegral_zero f ℓ z Q)
  rw [hfun] at h
  simpa [typeIIMomentIntegral] using h

/-- All moment integrals $\Phi_k$ are $C^m$ on $(-\delta^\star_{Q,\boldsymbol{z}}, \infty)$ for
every $m \in \mathbb{N}$. -/
private lemma contDiffOn_nat_typeIIMomentIntegral {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    ∀ (m k : ℕ), ContDiffOn ℝ m (typeIIMomentIntegral f ℓ z Q k)
      (Ioi (-deltaStar f ℓ z Q))
  | 0, k => by
    change ContDiffOn ℝ (0 : ℕ∞ω) _ _
    rw [contDiffOn_zero]
    intro β hβ
    exact (hasDerivAt_typeIIMomentIntegral hmeas hℓ k hβ).continuousAt.continuousWithinAt
  | m + 1, k => by
    change ContDiffOn ℝ ((m : ℕ∞ω) + 1) _ _
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun β hβ ↦
      (hasDerivAt_typeIIMomentIntegral hmeas hℓ k hβ).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ((contDiffOn_const (c := -(k + 1 : ℝ))).mul
      (contDiffOn_nat_typeIIMomentIntegral hmeas hℓ m (k + 1))).congr fun β hβ ↦ ?_
    exact (hasDerivAt_typeIIMomentIntegral hmeas hℓ k hβ).deriv

/-- The normalizing integral $\Phi(\beta)$ is $C^\infty$ smooth on
$(-\delta^\star_{Q,\boldsymbol{z}}, \infty)$. -/
theorem contDiffOn_typeIINormIntegral {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    ContDiffOn ℝ ∞ (typeIINormIntegral f ℓ z Q) (Ioi (-deltaStar f ℓ z Q)) := by
  have hfun : typeIINormIntegral f ℓ z Q = typeIIMomentIntegral f ℓ z Q 0 :=
    funext fun β ↦ (typeIIMomentIntegral_zero f ℓ z Q β).symm
  rw [hfun, contDiffOn_infty]
  intro m
  exact contDiffOn_nat_typeIIMomentIntegral hmeas hℓ m 0

/-- The normalizing integral $\Phi(\beta)$ is continuous on
$(-\delta^\star_{Q,\boldsymbol{z}}, \infty)$. -/
theorem continuousOn_typeIINormIntegral {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    ContinuousOn (typeIINormIntegral f ℓ z Q) (Ioi (-deltaStar f ℓ z Q)) :=
  (contDiffOn_typeIINormIntegral hmeas hℓ).continuousOn

/-- The set $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ of admissible Type-II regularization factors
$t \in (0, \infty)$ for which there exists $\beta \in (-\delta^\star_{Q,\boldsymbol{z}}, \infty)$
satisfying $\int \frac{t}{\beta + \mathsf{L}_{\boldsymbol{z}}(\theta)}\,\mathrm{d}Q(\theta) = 1$
(equations (14)–(16) and (34b)). -/
def typeIIKSet (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∃ β > -deltaStar f ℓ z Q,
    ∫ θ, t / (β + empiricalRisk f ℓ z θ) ∂Q = 1}

lemma typeIIKSet_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) :
    typeIIKSet f ℓ z Q =
      {t : ℝ | 0 < t ∧ ∃ β > -deltaStar f ℓ z Q,
        ∫ θ, t / (β + empiricalRisk f ℓ z θ) ∂Q = 1} :=
  rfl

@[simp, grind =]
lemma mem_typeIIKSet_iff {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} {t : ℝ} :
    t ∈ typeIIKSet f ℓ z Q ↔
      0 < t ∧ ∃ β > -deltaStar f ℓ z Q,
        ∫ θ, t / (β + empiricalRisk f ℓ z θ) ∂Q = 1 :=
  Iff.rfl

lemma typeIIKSet_subset_Ioi (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) :
    typeIIKSet f ℓ z Q ⊆ Ioi 0 :=
  fun _ ht ↦ ht.1

/-- The normalizing function $\bar{K}_{Q,\boldsymbol{z}} : \mathbb{R} \to \mathbb{R}$ defined for
$t \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ as the unique $\beta >
-\delta^\star_{Q,\boldsymbol{z}}$ satisfying
$\int \frac{t}{\beta + \mathsf{L}_{\boldsymbol{z}}(\theta)}\,\mathrm{d}Q(\theta) = 1$ (equations
(14)–(15)). -/
noncomputable def typeIIKFunction (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ β > -deltaStar f ℓ z Q, ∫ θ, t / (β + empiricalRisk f ℓ z θ) ∂Q = 1
    then Classical.choose h
    else 0

lemma typeIIKFunction_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (t : ℝ)
    [Decidable (∃ β > -deltaStar f ℓ z Q, ∫ θ, t / (β + empiricalRisk f ℓ z θ) ∂Q = 1)] :
    typeIIKFunction f ℓ z Q t =
      if h : ∃ β > -deltaStar f ℓ z Q, ∫ θ, t / (β + empiricalRisk f ℓ z θ) ∂Q = 1
      then Classical.choose h
      else 0 := by
  unfold typeIIKFunction
  congr

/-- **Range constraint on $\bar{K}_{Q,\boldsymbol{z}}$** (Lemma 5, equation (34b)): for all
$\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$\bar{K}_{Q,\boldsymbol{z}}(\lambda) \in (-\delta^\star_{Q,\boldsymbol{z}}, \infty)$. -/
theorem typeIIKFunction_mem_Ioi {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} {lam : ℝ}
    (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    typeIIKFunction f ℓ z Q lam ∈ Ioi (-deltaStar f ℓ z Q) := by
  classical
  rw [typeIIKFunction_def, dite_eq_left hlam.2]
  exact (Classical.choose_spec hlam.2).1

/-- **Normalizing constraint of $\bar{K}_{Q,\boldsymbol{z}}$** (Theorem 1, equations (15)–(16)):
for all $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$\int \frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\mathsf{L}_{\boldsymbol{z}}(\theta)}\,\mathrm{d}Q(\theta) = 1$. -/
theorem integral_div_typeIIKFunction_add_empiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} {lam : ℝ}
    (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    ∫ θ, lam / (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ) ∂Q = 1 := by
  classical
  rw [typeIIKFunction_def, dite_eq_left hlam.2]
  exact (Classical.choose_spec hlam.2).2

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$\Phi(\bar{K}_{Q,\boldsymbol{z}}(\lambda)) = \lambda^{-1}$. -/
lemma typeIINormIntegral_typeIIKFunction {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} {lam : ℝ}
    (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    typeIINormIntegral f ℓ z Q (typeIIKFunction f ℓ z Q lam) = lam⁻¹ := by
  have h1 := integral_div_typeIIKFunction_add_empiricalRisk hlam
  simp_rw [div_eq_mul_inv] at h1
  rw [integral_const_mul, ← typeIINormIntegral_def] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- Uniqueness of the solution $\beta \in (-\delta^\star_{Q,\boldsymbol{z}}, \infty)$ to the
normalizing equation
$\int \frac{t}{\beta + \mathsf{L}_{\boldsymbol{z}}(\theta)}\,\mathrm{d}Q(\theta) = 1$. -/
theorem typeIIKFunction_eq_of_integral_eq_one {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {t β : ℝ} (ht : 0 < t)
    (hβ : -deltaStar f ℓ z Q < β)
    (h_int : ∫ θ, t / (β + empiricalRisk f ℓ z θ) ∂Q = 1) :
    typeIIKFunction f ℓ z Q t = β := by
  have ht_mem : t ∈ typeIIKSet f ℓ z Q := ⟨ht, β, hβ, h_int⟩
  have hK_gt : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q t :=
    typeIIKFunction_mem_Ioi ht_mem
  have hPhi_β : typeIINormIntegral f ℓ z Q β = t⁻¹ := by
    have h1 := h_int
    simp_rw [div_eq_mul_inv] at h1
    rw [integral_const_mul, ← typeIINormIntegral_def] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hPhi_eq : typeIINormIntegral f ℓ z Q (typeIIKFunction f ℓ z Q t) =
      typeIINormIntegral f ℓ z Q β := by
    rw [typeIINormIntegral_typeIIKFunction ht_mem, hPhi_β]
  exact (strictAntiOn_typeIINormIntegral hmeas hℓ).injOn hK_gt hβ hPhi_eq

/-- For every $\beta > -\delta^\star_{Q,\boldsymbol{z}}$, $t = \Phi(\beta)^{-1}$ belongs to
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ and satisfies $\bar{K}_{Q,\boldsymbol{z}}(t) = \beta$. -/
theorem inv_typeIINormIntegral_mem_typeIIKSet {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {β : ℝ} (hβ : -deltaStar f ℓ z Q < β) :
    (typeIINormIntegral f ℓ z Q β)⁻¹ ∈ typeIIKSet f ℓ z Q := by
  have hpos := typeIINormIntegral_pos hmeas hℓ hβ
  refine ⟨inv_pos.2 hpos, β, hβ, ?_⟩
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul, ← typeIINormIntegral_def, inv_mul_cancel₀ hpos.ne']

theorem typeIIKFunction_inv_typeIINormIntegral {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {β : ℝ} (hβ : -deltaStar f ℓ z Q < β) :
    typeIIKFunction f ℓ z Q (typeIINormIntegral f ℓ z Q β)⁻¹ = β := by
  have hpos := typeIINormIntegral_pos hmeas hℓ hβ
  refine typeIIKFunction_eq_of_integral_eq_one hmeas hℓ (inv_pos.2 hpos) hβ ?_
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul, ← typeIINormIntegral_def, inv_mul_cancel₀ hpos.ne']

/-- Exact characterization of membership in $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ in terms of the
normalizing integral $\Phi(\beta)$. -/
lemma mem_typeIIKSet_iff_exists_typeIINormIntegral {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} {t : ℝ} :
    t ∈ typeIIKSet f ℓ z Q ↔
      0 < t ∧ ∃ β > -deltaStar f ℓ z Q, typeIINormIntegral f ℓ z Q β = t⁻¹ := by
  rw [mem_typeIIKSet_iff]
  refine and_congr_right fun ht ↦ ⟨?_, ?_⟩
  · rintro ⟨β, hβ, hint⟩
    refine ⟨β, hβ, ?_⟩
    simp_rw [div_eq_mul_inv] at hint
    rw [integral_const_mul, ← typeIINormIntegral_def] at hint
    exact eq_inv_of_mul_eq_one_right hint
  · rintro ⟨β, hβ, hPhi⟩
    refine ⟨β, hβ, ?_⟩
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, ← typeIINormIntegral_def, hPhi, mul_inv_cancel₀ ht.ne']

/-- **Strict monotonicity of $\bar{K}_{Q,\boldsymbol{z}}$** (Lemma 4, part 1):
$\bar{K}_{Q,\boldsymbol{z}}$ is strictly increasing on $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$. -/
theorem strictMonoOn_typeIIKFunction {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    StrictMonoOn (typeIIKFunction f ℓ z Q) (typeIIKSet f ℓ z Q) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hK₁ : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q t₁ := typeIIKFunction_mem_Ioi ht₁
  have hK₂ : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q t₂ := typeIIKFunction_mem_Ioi ht₂
  by_contra hnot
  push Not at hnot
  have hPhi : typeIINormIntegral f ℓ z Q (typeIIKFunction f ℓ z Q t₁) ≤
      typeIINormIntegral f ℓ z Q (typeIIKFunction f ℓ z Q t₂) :=
    (strictAntiOn_typeIINormIntegral hmeas hℓ).antitoneOn hK₂ hK₁ hnot
  rw [typeIINormIntegral_typeIIKFunction ht₁, typeIINormIntegral_typeIIKFunction ht₂] at hPhi
  exact not_lt_of_ge hPhi (inv_strictAnti₀ ht₁.1 hlt)

/-- Any open interval $(\Phi(\beta_1)^{-1}, \Phi(\beta_2)^{-1})$ with
$-\delta^\star_{Q,\boldsymbol{z}} < \beta_1 < \beta_2$ is contained in
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$. -/
private lemma Ioo_inv_typeIINormIntegral_subset_typeIIKSet {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {β₁ β₂ : ℝ}
    (hβ₁ : -deltaStar f ℓ z Q < β₁) (hβ₁₂ : β₁ < β₂) :
    Ioo (typeIINormIntegral f ℓ z Q β₁)⁻¹ (typeIINormIntegral f ℓ z Q β₂)⁻¹ ⊆
      typeIIKSet f ℓ z Q := by
  intro t' ht'
  have h_pos_Ψ₁ : 0 < typeIINormIntegral f ℓ z Q β₁ := typeIINormIntegral_pos hmeas hℓ hβ₁
  have h_pos_t' : 0 < t' := (inv_pos.2 h_pos_Ψ₁).trans ht'.1
  have hPhi_β₂ : typeIINormIntegral f ℓ z Q β₂ ≤ t'⁻¹ := by
    simpa using inv_anti₀ h_pos_t' ht'.2.le
  have hPhi_β₁ : t'⁻¹ ≤ typeIINormIntegral f ℓ z Q β₁ := by
    simpa using inv_anti₀ (inv_pos.2 h_pos_Ψ₁) ht'.1.le
  have hcont : ContinuousOn (typeIINormIntegral f ℓ z Q) (Icc β₁ β₂) :=
    (continuousOn_typeIINormIntegral hmeas hℓ).mono fun x hx ↦
      mem_Ioi.2 (hβ₁.trans_le hx.1)
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    intermediate_value_Icc' hβ₁₂.le hcont ⟨hPhi_β₂, hPhi_β₁⟩
  rw [mem_typeIIKSet_iff_exists_typeIINormIntegral]
  exact ⟨h_pos_t', x, hβ₁.trans_le hx_mem.1, hx_eq⟩

/-- The admissible regularization set $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is open in
$\mathbb{R}$. -/
theorem isOpen_typeIIKSet {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    IsOpen (typeIIKSet f ℓ z Q) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  set β := typeIIKFunction f ℓ z Q t
  have hβ : -deltaStar f ℓ z Q < β := typeIIKFunction_mem_Ioi ht
  set β₁ := (β - deltaStar f ℓ z Q) / 2
  set β₂ := β + 1
  have hβ₁ : -deltaStar f ℓ z Q < β₁ := by dsimp [β₁]; linarith
  have hβ₁_lt : β₁ < β := by dsimp [β₁]; linarith
  have hβ_lt : β < β₂ := by dsimp [β₂]; linarith
  have hβ₂ : -deltaStar f ℓ z Q < β₂ := hβ.trans hβ_lt
  have hΨ_β : (typeIINormIntegral f ℓ z Q β)⁻¹ = t := by
    rw [typeIINormIntegral_typeIIKFunction ht, inv_inv]
  have h1 : (typeIINormIntegral f ℓ z Q β₁)⁻¹ < t := by
    rw [← hΨ_β]
    exact inv_strictAnti₀ (typeIINormIntegral_pos hmeas hℓ hβ)
      ((strictAntiOn_typeIINormIntegral hmeas hℓ) hβ₁ hβ hβ₁_lt)
  have h2 : t < (typeIINormIntegral f ℓ z Q β₂)⁻¹ := by
    rw [← hΨ_β]
    exact inv_strictAnti₀ (typeIINormIntegral_pos hmeas hℓ hβ₂)
      ((strictAntiOn_typeIINormIntegral hmeas hℓ) hβ hβ₂ hβ_lt)
  exact Filter.mem_of_superset (Ioo_mem_nhds h1 h2)
    (Ioo_inv_typeIINormIntegral_subset_typeIIKSet hmeas hℓ hβ₁ (hβ₁_lt.trans hβ_lt))

/-- **Infinite differentiability ($C^\infty$), differentiability, and continuity of
$\bar{K}_{Q,\boldsymbol{z}}$** (Lemma 4): at every $t \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$\bar{K}_{Q,\boldsymbol{z}}$ is $C^\infty$ smooth (`ContDiffAt ℝ ∞`). -/
theorem contDiffAt_typeIIKFunction {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {t : ℝ} (ht : t ∈ typeIIKSet f ℓ z Q) :
    ContDiffAt ℝ ∞ (typeIIKFunction f ℓ z Q) t := by
  set β := typeIIKFunction f ℓ z Q t
  have hβ : -deltaStar f ℓ z Q < β := typeIIKFunction_mem_Ioi ht
  let Ψ : ℝ → ℝ := fun x ↦ (typeIINormIntegral f ℓ z Q x)⁻¹
  have hΨ_β : Ψ β = t := by
    dsimp [Ψ]
    rw [typeIINormIntegral_typeIIKFunction ht, inv_inv]
  have hPhi_pos : 0 < typeIINormIntegral f ℓ z Q β := typeIINormIntegral_pos hmeas hℓ hβ
  have hPhi_contDiff : ContDiffAt ℝ ∞ (typeIINormIntegral f ℓ z Q) β :=
    (contDiffOn_typeIINormIntegral hmeas hℓ).contDiffAt (Ioi_mem_nhds hβ)
  have hΨ_contDiff : ContDiffAt ℝ ∞ Ψ β := hPhi_contDiff.inv hPhi_pos.ne'
  set dPhi := -typeIIMomentIntegral f ℓ z Q 1 β
  have hdPhi_neg : dPhi < 0 :=
    neg_neg_of_pos (typeIIMomentIntegral_pos hmeas hℓ 1 hβ)
  have hPhi_deriv : HasDerivAt (typeIINormIntegral f ℓ z Q) dPhi β := by
    have h := hasDerivAt_typeIIMomentIntegral hmeas hℓ 0 hβ
    have hfun : typeIIMomentIntegral f ℓ z Q 0 = typeIINormIntegral f ℓ z Q :=
      funext (typeIIMomentIntegral_zero f ℓ z Q)
    rw [hfun] at h
    simpa [dPhi] using h
  set dΨ := -dPhi / (typeIINormIntegral f ℓ z Q β) ^ 2
  have hdΨ_pos : 0 < dΨ := div_pos (neg_pos.2 hdPhi_neg) (sq_pos_of_pos hPhi_pos)
  have hΨ_deriv : HasDerivAt Ψ dΨ β := hPhi_deriv.inv hPhi_pos.ne'
  have hΨ_fderiv := hΨ_deriv.hasFDerivAt_equiv hdΨ_pos.ne'
  have h_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h_loc_contDiff :
      ContDiffAt ℝ ∞ (hΨ_contDiff.localInverse hΨ_fderiv h_ne_zero) (Ψ β) :=
    hΨ_contDiff.to_localInverse hΨ_fderiv h_ne_zero
  rw [hΨ_β] at h_loc_contDiff
  refine h_loc_contDiff.congr_of_eventuallyEq ?_
  have h_strict := hΨ_contDiff.hasStrictFDerivAt hΨ_fderiv h_ne_zero
  have h_left_inv : ∀ᶠ x in 𝓝 β,
      hΨ_contDiff.localInverse hΨ_fderiv h_ne_zero (Ψ x) = x :=
    h_strict.eventually_left_inverse
  have h_in_U : Ioi (-deltaStar f ℓ z Q) ∈ 𝓝 β := Ioi_mem_nhds hβ
  rcases Metric.eventually_nhds_iff.1 (h_left_inv.and h_in_U) with ⟨ε, hε_pos, hε⟩
  set β₁ := β - ε / 2
  set β₂ := β + ε / 2
  have hβ₁_dist : dist β₁ β < ε := by
    rw [Real.dist_eq, abs_lt]
    dsimp [β₁]
    constructor <;> linarith
  have hβ₂_dist : dist β₂ β < ε := by
    rw [Real.dist_eq, abs_lt]
    dsimp [β₂]
    constructor <;> linarith
  have hβ₁_U : -deltaStar f ℓ z Q < β₁ := (hε hβ₁_dist).2
  have hβ₂_U : -deltaStar f ℓ z Q < β₂ := (hε hβ₂_dist).2
  have hβ₁_lt : β₁ < β := by dsimp [β₁]; linarith
  have hβ₂_gt : β < β₂ := by dsimp [β₂]; linarith
  have hΨ_strictMono : StrictMonoOn Ψ (Ioi (-deltaStar f ℓ z Q)) := by
    intro x₁ hx₁ x₂ hx₂ hxlt
    exact inv_strictAnti₀ (typeIINormIntegral_pos hmeas hℓ hx₂)
      ((strictAntiOn_typeIINormIntegral hmeas hℓ) hx₁ hx₂ hxlt)
  have hΨ₁_lt : Ψ β₁ < t := by rw [← hΨ_β]; exact hΨ_strictMono hβ₁_U hβ hβ₁_lt
  have hΨ₂_gt : t < Ψ β₂ := by rw [← hΨ_β]; exact hΨ_strictMono hβ hβ₂_U hβ₂_gt
  filter_upwards [Ioo_mem_nhds hΨ₁_lt hΨ₂_gt] with t' ht'
  have ht'_mem : t' ∈ typeIIKSet f ℓ z Q :=
    Ioo_inv_typeIINormIntegral_subset_typeIIKSet hmeas hℓ hβ₁_U (hβ₁_lt.trans hβ₂_gt) ht'
  set β' := typeIIKFunction f ℓ z Q t'
  have hΨ_β' : Ψ β' = t' := by
    dsimp [Ψ, β']
    rw [typeIINormIntegral_typeIIKFunction ht'_mem, inv_inv]
  have hβ₁_eq : typeIIKFunction f ℓ z Q (Ψ β₁) = β₁ :=
    typeIIKFunction_inv_typeIINormIntegral hmeas hℓ hβ₁_U
  have hβ₂_eq : typeIIKFunction f ℓ z Q (Ψ β₂) = β₂ :=
    typeIIKFunction_inv_typeIINormIntegral hmeas hℓ hβ₂_U
  have hΨ₁_mem : Ψ β₁ ∈ typeIIKSet f ℓ z Q :=
    inv_typeIINormIntegral_mem_typeIIKSet hmeas hℓ hβ₁_U
  have hΨ₂_mem : Ψ β₂ ∈ typeIIKSet f ℓ z Q :=
    inv_typeIINormIntegral_mem_typeIIKSet hmeas hℓ hβ₂_U
  have hβ₁_lt_β' : β₁ < β' := by
    rw [← hβ₁_eq]
    exact strictMonoOn_typeIIKFunction hmeas hℓ hΨ₁_mem ht'_mem ht'.1
  have hβ'_lt_β₂ : β' < β₂ := by
    rw [← hβ₂_eq]
    exact strictMonoOn_typeIIKFunction hmeas hℓ ht'_mem hΨ₂_mem ht'.2
  have hβ'_dist : dist β' β < ε := by
    rw [Real.dist_eq, abs_lt]
    dsimp [β₁, β₂] at hβ₁_lt_β' hβ'_lt_β₂
    constructor <;> linarith
  have h_inv := (hε hβ'_dist).1
  rw [hΨ_β'] at h_inv
  exact h_inv.symm

/-- **Infinite differentiability ($C^\infty$) of $\bar{K}_{Q,\boldsymbol{z}}$ on
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$** (Lemma 4). -/
theorem contDiffOn_typeIIKFunction {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    ContDiffOn ℝ ∞ (typeIIKFunction f ℓ z Q) (typeIIKSet f ℓ z Q) :=
  fun _ ht ↦ (contDiffAt_typeIIKFunction hmeas hℓ ht).contDiffWithinAt

/-- **Differentiability of $\bar{K}_{Q,\boldsymbol{z}}$ on
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$** (Lemma 4). -/
theorem differentiableOn_typeIIKFunction {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    DifferentiableOn ℝ (typeIIKFunction f ℓ z Q) (typeIIKSet f ℓ z Q) :=
  (contDiffOn_typeIIKFunction hmeas hℓ).differentiableOn (by simp)

/-- **Continuity of $\bar{K}_{Q,\boldsymbol{z}}$ on $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$**
(Lemma 4). -/
theorem continuousOn_typeIIKFunction {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    ContinuousOn (typeIIKFunction f ℓ z Q) (typeIIKSet f ℓ z Q) :=
  (contDiffOn_typeIIKFunction hmeas hℓ).continuousOn

end TypeIINormalization

end Papers.arxiv_2306_07123
