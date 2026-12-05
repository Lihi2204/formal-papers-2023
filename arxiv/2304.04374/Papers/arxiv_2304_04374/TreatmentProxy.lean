module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirEmad Ghassami, Yunshu Zhang, Ilya
   Shpitser, Eric Tchetgen Tchetgen, "Partial Identification of Causal Effects Using Proxy
   Variables", arXiv:2304.04374 (v1), https://arxiv.org/abs/2304.04374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04374.Defs

/-!
# Partial Identification Using a Treatment Confounding Proxy (`arXiv:2304.04374v1`)

This module formalizes Subsection 2.2 (, lines 241--335) and
the corresponding Appendix proof (lines 890--929) of *Partial Identification of Causal Effects
Using Proxy Variables* (`arXiv:2304.04374v1`) by AmirEmad Ghassami, Yunshu Zhang, Ilya Shpitser,
and Eric Tchetgen Tchetgen under standard Lean axioms.

## Main declarations

- Positivity and proxy/bridge definitions: `posU_of_latentExchangeableModel`,
  `IsTreatmentConfoundingProxy`, `IsTreatmentBridgeFunction`, `HasTreatmentBridgeFunction`,
  `IsControlTreatmentBridgeFunction`, `condExpEvent_treatmentBridge_eq_one`,
  `condPotentialOutcomeMean_eq_sum_treatmentBridge`.
- Conditional and marginal bounds:
  `treatmentProxyMinOutcome`, `treatmentProxyMaxOutcome`, `treatmentProxyCondLowerBound`,
  `treatmentProxyCondUpperBound`, `treatmentProxyCondLowerBound_le_condPotentialOutcomeMean`,
  `condPotentialOutcomeMean_le_treatmentProxyCondUpperBound`,
  `treatmentProxy_condPotentialOutcomeMean_bounds`, `treatmentProxyMarginalLowerBound`,
  `treatmentProxyMarginalUpperBound`, `treatmentProxy_marginalPotentialOutcomeMean_bounds`.
- ETT/ATE corollaries and Remarks 5--8: `treatmentProxy_effectOnTreated_bounds`,
  `controlTreatmentProxy_effectOnTreated_bounds`, `treatmentProxy_averageTreatmentEffect_bounds`,
  `treatmentProxyCondBounds_within_support`, `treatmentProxyOutcome_eq_of_condIndepGiven`,
  `treatmentProxyCondBounds_eq_of_condIndepGiven`,
  `treatmentProxyMarginalBounds_eq_gFormula_and_ipw_of_condIndepGiven`,
  `controlTreatmentProxy_condPotentialOutcomeMean_bounds`,
  `multiTreatmentProxy_condPotentialOutcomeMean_bounds`.

## Source correspondence

- Subsection 2.2 (, lines 241--335) and Appendix lines 890--929:
  Assumptions --, Theorem ,
  Corollary , and Remarks 5--8.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2304_04374

public section

section SharedHelpers

variable {Ω α β 𝒳 𝒰 : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private theorem set_pair_eq_inter (V₁ : Ω → α) (V₂ : Ω → β) (a : α) (b : β) :
    {ω | (V₁ ω, V₂ ω) = (a, b)} = {ω | V₁ ω = a ∧ V₂ ω = b} := by ext ω; simp

/-- Under latent conditional exchangeability and positivity (`IsLatentExchangeableModel`), any
latent confounder value `u` with positive conditional probability in arm `b` at stratum `x` also
has positive conditional probability in arm `b'` at stratum `x`. -/
theorem posU_of_latentExchangeableModel {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (b b' : Bool) (x : 𝒳) (u : 𝒰)
    (hA : Measurable A) (hX : ∀ x', MeasurableSet {ω | X ω = x'})
    (hU : ∀ u', MeasurableSet {ω | U ω = u'})
    (hb : condProbEvent μ {ω | U ω = u} {ω | A ω = b ∧ X ω = x} ≠ 0) :
    condProbEvent μ {ω | U ω = u} {ω | A ω = b' ∧ X ω = x} ≠ 0 := by
  have hs_bx : MeasurableSet {ω | A ω = b ∧ X ω = x} :=
    (hA (measurableSet_singleton b)).inter (hX x)
  have hs_b'x : MeasurableSet {ω | A ω = b' ∧ X ω = x} :=
    (hA (measurableSet_singleton b')).inter (hX x)
  have hμ_bxu : μ ({ω | A ω = b ∧ X ω = x} ∩ {ω | U ω = u}) ≠ 0 := fun hz ↦ hb (by
    rw [condProbEvent_eq_div μ hs_bx, measureReal_def, hz, ENNReal.toReal_zero, zero_div])
  have hμ_xu : μ {ω | X ω = x ∧ U ω = u} ≠ 0 := fun hz ↦ hμ_bxu (measure_mono_null
    (show {ω | A ω = b ∧ X ω = x} ∩ {ω | U ω = u} ⊆ {ω | X ω = x ∧ U ω = u} from
      fun _ hω ↦ ⟨hω.1.2, hω.2⟩) hz)
  have hmul_xu := condProbEvent_mul_measureReal μ {ω | A ω = b'}
    (show MeasurableSet {ω | X ω = x ∧ U ω = u} from (hX x).inter (hU u))
  have hmul_b'x := condProbEvent_mul_measureReal μ {ω | U ω = u} hs_b'x
  have hpos_inter : 0 < μ.real ({ω | A ω = b' ∧ X ω = x} ∩ {ω | U ω = u}) := by
    rw [show {ω | A ω = b' ∧ X ω = x} ∩ {ω | U ω = u} = {ω | X ω = x ∧ U ω = u} ∩ {ω | A ω = b'} by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto, ← hmul_xu]
    exact mul_pos (hModel.positivity b' x u hμ_xu)
      (by rw [measureReal_def]; exact ENNReal.toReal_pos hμ_xu (measure_ne_top μ _))
  intro hz; rw [hz, zero_mul] at hmul_b'x; exact hpos_inter.ne hmul_b'x

end SharedHelpers

section TreatmentConfoundingProxy

variable {Ω 𝒵 𝒳 𝒰 : Type*} [MeasurableSpace Ω]

/-- Treatment confounding proxy condition $Z \perp\!\!\!\perp Y \mid (A, X, U)$. -/
def IsTreatmentConfoundingProxy [MeasurableSpace 𝒵] (μ : Measure Ω)
    (Z : Ω → 𝒵) (Y : Ω → ℝ) (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) : Prop :=
  CondIndepGiven μ Z Y (fun ω ↦ (A ω, X ω, U ω))

/-- Definitional unfolding of `IsTreatmentConfoundingProxy`. -/
theorem isTreatmentConfoundingProxy_def [MeasurableSpace 𝒵] (μ : Measure Ω)
    (Z : Ω → 𝒵) (Y : Ω → ℝ) (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) :
    IsTreatmentConfoundingProxy μ Z Y A X U =
      CondIndepGiven μ Z Y (fun ω ↦ (A ω, X ω, U ω)) := by rfl

/-- Characterization of `IsTreatmentConfoundingProxy` via `CondIndepGiven`. -/
@[simp, grind =] theorem isTreatmentConfoundingProxy_iff [MeasurableSpace 𝒵]
    {μ : Measure Ω} {Z : Ω → 𝒵} {Y : Ω → ℝ} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} :
    IsTreatmentConfoundingProxy μ Z Y A X U ↔
      CondIndepGiven μ Z Y (fun ω ↦ (A ω, X ω, U ω)) := Iff.rfl

/-- Non-negative treatment confounding bridge function $q(Z, A, X)$ satisfying
$\mathbb{E}[q(Z, a, X) \mid A = a, X = x, U = u] =
\frac{p(U = u \mid A = 1-a, X = x)}{p(U = u \mid A = a, X = x)}$. -/
def IsTreatmentBridgeFunction (μ : Measure Ω) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (U : Ω → 𝒰) (q : 𝒵 → Bool → 𝒳 → ℝ) : Prop :=
  (∀ z a x, 0 ≤ q z a x) ∧
    ∀ a x u, condExpEvent μ (fun ω ↦ q (Z ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
      condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} /
        condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x}

/-- Definitional unfolding of `IsTreatmentBridgeFunction`. -/
theorem isTreatmentBridgeFunction_def (μ : Measure Ω) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (U : Ω → 𝒰) (q : 𝒵 → Bool → 𝒳 → ℝ) :
    IsTreatmentBridgeFunction μ Z A X U q =
      ((∀ z a x, 0 ≤ q z a x) ∧
        ∀ a x u, condExpEvent μ (fun ω ↦ q (Z ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
          condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} /
            condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x}) := by rfl

/-- Characterization of `IsTreatmentBridgeFunction`. -/
@[simp, grind =] theorem isTreatmentBridgeFunction_iff {μ : Measure Ω}
    {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} {q : 𝒵 → Bool → 𝒳 → ℝ} :
    IsTreatmentBridgeFunction μ Z A X U q ↔
      (∀ z a x, 0 ≤ q z a x) ∧
        ∀ a x u, condExpEvent μ (fun ω ↦ q (Z ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
          condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} /
            condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} := Iff.rfl

/-- Existence of a non-negative treatment confounding bridge function. -/
def HasTreatmentBridgeFunction (μ : Measure Ω) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (U : Ω → 𝒰) : Prop :=
  ∃ q : 𝒵 → Bool → 𝒳 → ℝ, IsTreatmentBridgeFunction μ Z A X U q

/-- Definitional unfolding of `HasTreatmentBridgeFunction`. -/
theorem hasTreatmentBridgeFunction_def (μ : Measure Ω) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (U : Ω → 𝒰) :
    HasTreatmentBridgeFunction μ Z A X U =
      ∃ q : 𝒵 → Bool → 𝒳 → ℝ, IsTreatmentBridgeFunction μ Z A X U q := by rfl

/-- Characterization of `HasTreatmentBridgeFunction`. -/
@[simp, grind =] theorem hasTreatmentBridgeFunction_iff {μ : Measure Ω}
    {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} :
    HasTreatmentBridgeFunction μ Z A X U ↔
      ∃ q : 𝒵 → Bool → 𝒳 → ℝ, IsTreatmentBridgeFunction μ Z A X U q := Iff.rfl

/-- Minimum proxy-conditioned outcome expectation
$\min_{z \in \mathcal{Z}} \mathbb{E}[Y \mid Z = z, X = x, A = a]$ at covariate stratum $x$. -/
noncomputable def treatmentProxyMinOutcome [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun z ↦
    condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a}

/-- Definitional unfolding of `treatmentProxyMinOutcome`. -/
theorem treatmentProxyMinOutcome_def [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    treatmentProxyMinOutcome μ Y Z A X a x =
      Finset.univ.inf' Finset.univ_nonempty fun z ↦
        condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} := by rfl

/-- Maximum proxy-conditioned outcome expectation
$\max_{z \in \mathcal{Z}} \mathbb{E}[Y \mid Z = z, X = x, A = a]$ at covariate stratum $x$. -/
noncomputable def treatmentProxyMaxOutcome [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun z ↦
    condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a}

/-- Definitional unfolding of `treatmentProxyMaxOutcome`. -/
theorem treatmentProxyMaxOutcome_def [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    treatmentProxyMaxOutcome μ Y Z A X a x =
      Finset.univ.sup' Finset.univ_nonempty fun z ↦
        condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} := by rfl

/-- Lower bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ using a treatment confounding proxy $Z$. -/
noncomputable def treatmentProxyCondLowerBound [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) : ℝ :=
  condExpEvent μ (fun ω ↦ treatmentProxyMinOutcome μ Y Z A X a (X ω)) {ω | A ω = !a}

/-- Definitional unfolding of `treatmentProxyCondLowerBound`. -/
theorem treatmentProxyCondLowerBound_def [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) :
    treatmentProxyCondLowerBound μ Y Z A X a =
      condExpEvent μ (fun ω ↦ treatmentProxyMinOutcome μ Y Z A X a (X ω)) {ω | A ω = !a} := by rfl

/-- Upper bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ using a treatment confounding proxy $Z$. -/
noncomputable def treatmentProxyCondUpperBound [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) : ℝ :=
  condExpEvent μ (fun ω ↦ treatmentProxyMaxOutcome μ Y Z A X a (X ω)) {ω | A ω = !a}

/-- Definitional unfolding of `treatmentProxyCondUpperBound`. -/
theorem treatmentProxyCondUpperBound_def [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) :
    treatmentProxyCondUpperBound μ Y Z A X a =
      condExpEvent μ (fun ω ↦ treatmentProxyMaxOutcome μ Y Z A X a (X ω)) {ω | A ω = !a} := by rfl

/-- Lower bound on the marginal potential outcome mean $\mathbb{E}[Y^{(A=a)}]$ using a treatment
confounding proxy $Z$. -/
noncomputable def treatmentProxyMarginalLowerBound [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) : ℝ :=
  treatmentProxyCondLowerBound μ Y Z A X a * μ.real {ω | A ω = !a} +
    condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a}

/-- Definitional unfolding of `treatmentProxyMarginalLowerBound`. -/
theorem treatmentProxyMarginalLowerBound_def [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) :
    treatmentProxyMarginalLowerBound μ Y Z A X a =
      treatmentProxyCondLowerBound μ Y Z A X a * μ.real {ω | A ω = !a} +
        condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} := by rfl

/-- Upper bound on the marginal potential outcome mean $\mathbb{E}[Y^{(A=a)}]$ using a treatment
confounding proxy $Z$. -/
noncomputable def treatmentProxyMarginalUpperBound [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) : ℝ :=
  treatmentProxyCondUpperBound μ Y Z A X a * μ.real {ω | A ω = !a} +
    condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a}

/-- Definitional unfolding of `treatmentProxyMarginalUpperBound`. -/
theorem treatmentProxyMarginalUpperBound_def [Fintype 𝒵] [Nonempty 𝒵] (μ : Measure Ω)
    (Y : Ω → ℝ) (Z : Ω → 𝒵) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) :
    treatmentProxyMarginalUpperBound μ Y Z A X a =
      treatmentProxyCondUpperBound μ Y Z A X a * μ.real {ω | A ω = !a} +
        condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} := by rfl

/-- Weakened control-arm treatment bridge condition $\mathbb{E}[q(Z, X) \mid A = 0, X, U] =
\frac{p(U \mid A = 1, X)}{p(U \mid A = 0, X)}$ for partial identification of ETT. -/
def IsControlTreatmentBridgeFunction (μ : Measure Ω) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) (q : 𝒵 → 𝒳 → ℝ) : Prop :=
  (∀ z x, 0 ≤ q z x) ∧
    ∀ x u, condExpEvent μ (fun ω ↦ q (Z ω) (X ω)) {ω | A ω = false ∧ X ω = x ∧ U ω = u} =
      condProbEvent μ {ω | U ω = u} {ω | A ω = true ∧ X ω = x} /
        condProbEvent μ {ω | U ω = u} {ω | A ω = false ∧ X ω = x}

/-- Definitional unfolding of `IsControlTreatmentBridgeFunction`. -/
theorem isControlTreatmentBridgeFunction_def (μ : Measure Ω) (Z : Ω → 𝒵)
    (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) (q : 𝒵 → 𝒳 → ℝ) :
    IsControlTreatmentBridgeFunction μ Z A X U q =
      ((∀ z x, 0 ≤ q z x) ∧
        ∀ x u, condExpEvent μ (fun ω ↦ q (Z ω) (X ω)) {ω | A ω = false ∧ X ω = x ∧ U ω = u} =
          condProbEvent μ {ω | U ω = u} {ω | A ω = true ∧ X ω = x} /
            condProbEvent μ {ω | U ω = u} {ω | A ω = false ∧ X ω = x}) := by rfl

/-- Characterization of `IsControlTreatmentBridgeFunction`. -/
@[simp, grind =] theorem isControlTreatmentBridgeFunction_iff {μ : Measure Ω}
    {Z : Ω → 𝒵} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} {q : 𝒵 → 𝒳 → ℝ} :
    IsControlTreatmentBridgeFunction μ Z A X U q ↔
      (∀ z x, 0 ≤ q z x) ∧
        ∀ x u, condExpEvent μ (fun ω ↦ q (Z ω) (X ω)) {ω | A ω = false ∧ X ω = x ∧ U ω = u} =
          condProbEvent μ {ω | U ω = u} {ω | A ω = true ∧ X ω = x} /
            condProbEvent μ {ω | U ω = u} {ω | A ω = false ∧ X ω = x} := Iff.rfl

private def IsArmTreatmentBridgeFunction (μ : Measure Ω) (Z : Ω → 𝒵) (A : Ω → Bool)
    (X : Ω → 𝒳) (U : Ω → 𝒰) (a : Bool) (q : 𝒵 → 𝒳 → ℝ) : Prop :=
  (∀ z x, 0 ≤ q z x) ∧
    ∀ x u, condExpEvent μ (fun ω ↦ q (Z ω) (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
      condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} /
        condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x}

private theorem IsTreatmentBridgeFunction.toArm {μ : Measure Ω} {Z : Ω → 𝒵} {A : Ω → Bool}
    {X : Ω → 𝒳} {U : Ω → 𝒰} {q : 𝒵 → Bool → 𝒳 → ℝ}
    (hBridge : IsTreatmentBridgeFunction μ Z A X U q) (a : Bool) :
    IsArmTreatmentBridgeFunction μ Z A X U a (fun z x ↦ q z a x) :=
  ⟨fun z x ↦ hBridge.1 z a x, hBridge.2 a⟩

section Identities

variable {μ : Measure Ω} [IsFiniteMeasure μ]
  {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}

private theorem condExpEvent_armTreatmentBridge_eq_one [Finite 𝒵] [Finite 𝒳] [Finite 𝒰]
    {Z : Ω → 𝒵} {a : Bool} {q : 𝒵 → 𝒳 → ℝ}
    (hBridge : IsArmTreatmentBridgeFunction μ Z A X U a q) (x : 𝒳)
    (hA : Measurable A) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x', MeasurableSet {ω | X ω = x'}) (hU : ∀ u, MeasurableSet {ω | U ω = u})
    (hAna_x : μ {ω | A ω = !a ∧ X ω = x} ≠ 0)
    (hposU : ∀ u, condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} ≠ 0 →
      condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} ≠ 0) :
    condExpEvent μ (fun ω ↦ q (Z ω) (X ω)) {ω | A ω = a ∧ X ω = x} = 1 := by
  cases nonempty_fintype 𝒰
  have hs_a : MeasurableSet {ω | A ω = a ∧ X ω = x} :=
    (hA (measurableSet_singleton a)).inter (hX x)
  have hZX : ∀ p : 𝒵 × 𝒳, MeasurableSet {ω | (Z ω, X ω) = p} := fun ⟨z, x'⟩ ↦ by
    rw [set_pair_eq_inter]; exact (hZ z).inter (hX x')
  rw [condExpEvent_eq_sum_fibers U hU hs_a
    (integrable_comp_of_finite (fun ω ↦ (Z ω, X ω)) hZX (fun p ↦ q p.1 p.2))]
  have hsum_na : ∑ u : 𝒰, condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} = 1 := by
    have : IsProbabilityMeasure (μ[|{ω | A ω = !a ∧ X ω = x}]) := cond_isProbabilityMeasure hAna_x
    have h1 := measureReal_eq_sum_fibers (μ := μ[|{ω | A ω = !a ∧ X ω = x}]) U hU MeasurableSet.univ
    rw [probReal_univ] at h1; simpa only [Set.univ_inter, condProbEvent_def] using h1.symm
  rw [← hsum_na]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinter : {ω | A ω = a ∧ X ω = x} ∩ {ω | U ω = u} =
      {ω | A ω = a ∧ X ω = x ∧ U ω = u} := by ext ω; simp [and_assoc]
  rw [hinter, hBridge.2 x u]
  by_cases hna : condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} = 0
  · simp [hna]
  · exact div_mul_cancel₀ _ (hposU u hna)

/-- Normalization identity $\mathbb{E}[q(Z, a, X) \mid A = a, X = x] = 1$ for a treatment
confounding bridge function. -/
theorem condExpEvent_treatmentBridge_eq_one [Finite 𝒵] [Finite 𝒳] [Finite 𝒰]
    {Z : Ω → 𝒵} {q : 𝒵 → Bool → 𝒳 → ℝ} (hBridge : IsTreatmentBridgeFunction μ Z A X U q)
    (a : Bool) (x : 𝒳) (hA : Measurable A) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x', MeasurableSet {ω | X ω = x'}) (hU : ∀ u, MeasurableSet {ω | U ω = u})
    (hAna_x : μ {ω | A ω = !a ∧ X ω = x} ≠ 0)
    (hposU : ∀ u, condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} ≠ 0 →
      condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} ≠ 0) :
    condExpEvent μ (fun ω ↦ q (Z ω) a (X ω)) {ω | A ω = a ∧ X ω = x} = 1 :=
  condExpEvent_armTreatmentBridge_eq_one (hBridge.toArm a) x hA hZ hX hU hAna_x hposU

private theorem condPotentialOutcomeMean_eq_sum_armTreatmentBridge
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] [Fintype 𝒵] [Fintype 𝒳] [Finite 𝒰]
    {Z : Ω → 𝒵} {a : Bool} {q : 𝒵 → 𝒳 → ℝ}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hBridge : IsArmTreatmentBridgeFunction μ Z A X U a q)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U)
    (hA : Measurable A) (hY_meas : Measurable Y) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condPotentialOutcomeMean μ Ypot A a (!a) =
      ∑ x : 𝒳, (∑ z : 𝒵, condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} *
        q z x * condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) *
        condProbEvent μ {ω | X ω = x} {ω | A ω = !a} := by
  cases nonempty_fintype 𝒰
  have hA_a : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have hA_na : MeasurableSet {ω | A ω = !a} := hA (measurableSet_singleton (!a))
  rw [condPotentialOutcomeMean_eq_sum_latent hModel a hA hYa_meas hYa_int hX hU]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hs_ax : MeasurableSet {ω | A ω = a ∧ X ω = x} := hA_a.inter (hX x)
  have hchain_xu : ∀ u : 𝒰, condProbEvent μ {ω | X ω = x ∧ U ω = u} {ω | A ω = !a} =
      condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} *
        condProbEvent μ {ω | X ω = x} {ω | A ω = !a} := fun u ↦ by
    have h := condProbEvent_inter_mul (μ := μ) {ω | U ω = u} hA_na (hX x)
    rw [show {ω | A ω = !a} ∩ {ω | X ω = x} = {ω | A ω = !a ∧ X ω = x} by ext ω; simp,
      show {ω | X ω = x} ∩ {ω | U ω = u} = {ω | X ω = x ∧ U ω = u} by ext ω; simp] at h
    exact h.symm
  simp_rw [hchain_xu, ← mul_assoc, ← Finset.sum_mul]; congr 1
  have hchain_z : ∀ z u, condProbEvent μ {ω | U ω = u} {ω | Z ω = z ∧ X ω = x ∧ A ω = a} *
        condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x} =
      condProbEvent μ {ω | Z ω = z ∧ U ω = u} {ω | A ω = a ∧ X ω = x} := fun z u ↦ by
    have h := condProbEvent_inter_mul (μ := μ) {ω | U ω = u} hs_ax (hZ z)
    rwa [show {ω | A ω = a ∧ X ω = x} ∩ {ω | Z ω = z} = {ω | Z ω = z ∧ X ω = x ∧ A ω = a} by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto,
      show {ω | Z ω = z} ∩ {ω | U ω = u} = {ω | Z ω = z ∧ U ω = u} by ext ω; simp] at h
  have hstep1 :
      ∑ u : 𝒰, condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
          condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} =
        ∑ u : 𝒰, ∑ z : 𝒵,
          condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a ∧ U ω = u} *
            condProbEvent μ {ω | U ω = u} {ω | Z ω = z ∧ X ω = x ∧ A ω = a} *
            q z x * condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x} := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hs_axu : MeasurableSet {ω | A ω = a ∧ X ω = x ∧ U ω = u} :=
      hA_a.inter ((hX x).inter (hU u))
    by_cases hpu_na : condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} = 0
    · rw [hpu_na, mul_zero]
      have hpu_a : condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} = 0 :=
        by_contra fun hne ↦ posU_of_latentExchangeableModel hModel a (!a) x u hA hX hU hne hpu_na
      refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
      have hle : condProbEvent μ {ω | Z ω = z ∧ U ω = u} {ω | A ω = a ∧ X ω = x} ≤
          condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} := by
        rw [condProbEvent_def, condProbEvent_def]
        exact measureReal_mono (fun _ hω ↦ hω.2) (measure_ne_top _ _)
      have hprod_z : condProbEvent μ {ω | U ω = u} {ω | Z ω = z ∧ X ω = x ∧ A ω = a} *
          condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x} = 0 :=
        (hchain_z z u).trans (le_antisymm (hle.trans hpu_a.le) (condProbEvent_nonneg μ _ _))
      linear_combination condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a ∧ U ω = u} *
        q z x * hprod_z
    · have hpu_a := posU_of_latentExchangeableModel hModel (!a) a x u hA hX hU hpu_na
      have hq_u : condProbEvent μ {ω | U ω = u} {ω | A ω = !a ∧ X ω = x} =
          condExpEvent μ (fun ω ↦ q (Z ω) (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
            condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} := by
        rw [hBridge.2 x u, div_mul_cancel₀ _ hpu_a]
      have hq_sum : condExpEvent μ (fun ω ↦ q (Z ω) (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
          ∑ z : 𝒵, q z x * condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} := by
        rw [condExpEvent_congr_on hs_axu (g := fun ω ↦ q (Z ω) x) (fun _ hω ↦ by rw [hω.2.1]),
          condExpEvent_comp_eq_sum μ Z hZ (fun z ↦ q z x)]
      rw [hq_u, ← mul_assoc, hq_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hchain1 : condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
          condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x} =
          condProbEvent μ {ω | Z ω = z ∧ U ω = u} {ω | A ω = a ∧ X ω = x} := by
        have h := condProbEvent_inter_mul (μ := μ) {ω | Z ω = z} hs_ax (hU u)
        rwa [show {ω | A ω = a ∧ X ω = x} ∩ {ω | U ω = u} =
            {ω | A ω = a ∧ X ω = x ∧ U ω = u} by ext ω; simp [and_assoc],
          show {ω | U ω = u} ∩ {ω | Z ω = z} = {ω | Z ω = z ∧ U ω = u} by
            ext ω; simp [and_comm]] at h
      have hprob_eq := hchain1.trans (hchain_z z u).symm
      by_cases hpz : condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x ∧ U ω = u} = 0
      · have hprod0 : condProbEvent μ {ω | U ω = u} {ω | Z ω = z ∧ X ω = x ∧ A ω = a} *
            condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x} = 0 := by
          rw [← hprob_eq, hpz, zero_mul]
        linear_combination (condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} * q z x *
          condProbEvent μ {ω | U ω = u} {ω | A ω = a ∧ X ω = x}) * hpz -
          (condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a ∧ U ω = u} * q z x) * hprod0
      · have heq_r : {ω | (A ω, X ω, U ω) = (a, x, u)} = {ω | A ω = a ∧ X ω = x ∧ U ω = u} := by
          ext ω; simp
        have hY_eq := condExpEvent_eq_of_condIndepGiven
          (isTreatmentConfoundingProxy_iff.mp hProxy).symm hY_meas hZ_meas
          (a, x, u) (heq_r ▸ hs_axu) (measurableSet_singleton z) (by rwa [heq_r])
        rw [show {ω | (A ω, X ω, U ω) = (a, x, u)} ∩ Z ⁻¹' {z} =
            {ω | Z ω = z ∧ X ω = x ∧ A ω = a ∧ U ω = u} by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq,
            Set.mem_preimage, Set.mem_singleton_iff]; tauto, heq_r] at hY_eq
        rw [← hY_eq]; linear_combination
          condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a ∧ U ω = u} * q z x * hprob_eq
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hs_zxa : MeasurableSet {ω | Z ω = z ∧ X ω = x ∧ A ω = a} :=
    (hZ z).inter ((hX x).inter hA_a)
  rw [condExpEvent_eq_sum_fibers U hU hs_zxa (hY_int z x), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show {ω | Z ω = z ∧ X ω = x ∧ A ω = a} ∩ {ω | U ω = u} =
    {ω | Z ω = z ∧ X ω = x ∧ A ω = a ∧ U ω = u} by ext ω; simp [and_assoc]]

/-- Treatment bridge identification of the counterfactual conditional potential outcome mean
$\mathbb{E}[Y^{(A=a)} \mid A = 1-a] = \sum_{x \in \mathcal{X}} (\sum_{z \in \mathcal{Z}}
\mathbb{E}[Y \mid Z = z, X = x, A = a] q(z, a, x) p(Z = z \mid A = a, X = x))
p(X = x \mid A = 1-a)$. -/
theorem condPotentialOutcomeMean_eq_sum_treatmentBridge
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] [Fintype 𝒵] [Fintype 𝒳] [Finite 𝒰]
    {Z : Ω → 𝒵} {q : 𝒵 → Bool → 𝒳 → ℝ} (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hBridge : IsTreatmentBridgeFunction μ Z A X U q)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hY_meas : Measurable Y) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condPotentialOutcomeMean μ Ypot A a (!a) =
      ∑ x : 𝒳, (∑ z : 𝒵, condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} *
        q z a x * condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) *
        condProbEvent μ {ω | X ω = x} {ω | A ω = !a} :=
  condPotentialOutcomeMean_eq_sum_armTreatmentBridge hProxy (hBridge.toArm a) hModel hA hY_meas
    hYa_meas hYa_int hY_int hZ_meas hZ hX hU

section BridgeBounds

variable [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] [Fintype 𝒵] [Nonempty 𝒵]
  [Finite 𝒳] [Finite 𝒰]

private theorem treatmentProxyCondBounds_of_armBridge {Z : Ω → 𝒵} {a : Bool} {q : 𝒵 → 𝒳 → ℝ}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hBridge : IsArmTreatmentBridgeFunction μ Z A X U a q)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (hA : Measurable A)
    (hY_meas : Measurable Y) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    treatmentProxyCondLowerBound μ Y Z A X a ≤ condPotentialOutcomeMean μ Ypot A a (!a) ∧
      condPotentialOutcomeMean μ Ypot A a (!a) ≤ treatmentProxyCondUpperBound μ Y Z A X a := by
  cases nonempty_fintype 𝒳
  have hrep := condPotentialOutcomeMean_eq_sum_armTreatmentBridge hProxy hBridge hModel hA hY_meas
    hYa_meas hYa_int hY_int hZ_meas hZ hX hU
  have hsum_q : ∀ x, condProbEvent μ {ω | X ω = x} {ω | A ω = !a} ≠ 0 →
      ∑ z : 𝒵, q z x * condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x} = 1 := fun x hpx ↦ by
    have hA_na : MeasurableSet {ω | A ω = !a} := hA (measurableSet_singleton (!a))
    have hAna_x : μ {ω | A ω = !a ∧ X ω = x} ≠ 0 := fun hz ↦ hpx (by
      have heq : {ω | A ω = !a} ∩ {ω | X ω = x} = {ω | A ω = !a ∧ X ω = x} := by ext ω; simp
      rw [condProbEvent_eq_div μ hA_na, heq, measureReal_def, hz, ENNReal.toReal_zero, zero_div])
    have hq1 := condExpEvent_armTreatmentBridge_eq_one hBridge x hA hZ hX hU hAna_x
      (fun u ↦ posU_of_latentExchangeableModel hModel (!a) a x u hA hX hU)
    have hs_ax : MeasurableSet {ω | A ω = a ∧ X ω = x} :=
      (hA (measurableSet_singleton a)).inter (hX x)
    rwa [condExpEvent_congr_on hs_ax (g := fun ω ↦ q (Z ω) x) (fun _ hω ↦ by rw [hω.2]),
      condExpEvent_comp_eq_sum μ Z hZ (fun z ↦ q z x)] at hq1
  constructor
  · rw [treatmentProxyCondLowerBound_def,
      condExpEvent_comp_eq_sum μ X hX (fun x ↦ treatmentProxyMinOutcome μ Y Z A X a x), hrep]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hpx : condProbEvent μ {ω | X ω = x} {ω | A ω = !a} = 0
    · simp [hpx]
    · refine mul_le_mul_of_nonneg_right ?_ (condProbEvent_nonneg μ _ _)
      rw [← mul_one (treatmentProxyMinOutcome μ Y Z A X a x), ← hsum_q x hpx, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [← mul_assoc]
      have hle : treatmentProxyMinOutcome μ Y Z A X a x ≤
          condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} := by
        rw [treatmentProxyMinOutcome_def]; exact Finset.inf'_le _ (Finset.mem_univ z)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (hBridge.1 z x)) (condProbEvent_nonneg μ _ _)
  · rw [treatmentProxyCondUpperBound_def,
      condExpEvent_comp_eq_sum μ X hX (fun x ↦ treatmentProxyMaxOutcome μ Y Z A X a x), hrep]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hpx : condProbEvent μ {ω | X ω = x} {ω | A ω = !a} = 0
    · simp [hpx]
    · refine mul_le_mul_of_nonneg_right ?_ (condProbEvent_nonneg μ _ _)
      rw [← mul_one (treatmentProxyMaxOutcome μ Y Z A X a x), ← hsum_q x hpx, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [← mul_assoc]
      have hle : condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} ≤
          treatmentProxyMaxOutcome μ Y Z A X a x := by
        rw [treatmentProxyMaxOutcome_def]
        exact Finset.le_sup' (fun z' ↦ condExpEvent μ Y {ω | Z ω = z' ∧ X ω = x ∧ A ω = a})
          (Finset.mem_univ z)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (hBridge.1 z x)) (condProbEvent_nonneg μ _ _)

/-- Lower bound for $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ using a treatment confounding proxy $Z$. -/
theorem treatmentProxyCondLowerBound_le_condPotentialOutcomeMean {Z : Ω → 𝒵}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hY_meas : Measurable Y) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    treatmentProxyCondLowerBound μ Y Z A X a ≤ condPotentialOutcomeMean μ Ypot A a (!a) := by
  rcases hHasBridge with ⟨q, hBridge⟩
  exact (treatmentProxyCondBounds_of_armBridge hProxy (hBridge.toArm a) hModel hA hY_meas
    hYa_meas hYa_int hY_int hZ_meas hZ hX hU).1

/-- Upper bound for $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ using a treatment confounding proxy $Z$. -/
theorem condPotentialOutcomeMean_le_treatmentProxyCondUpperBound {Z : Ω → 𝒵}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hY_meas : Measurable Y) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condPotentialOutcomeMean μ Ypot A a (!a) ≤ treatmentProxyCondUpperBound μ Y Z A X a := by
  rcases hHasBridge with ⟨q, hBridge⟩
  exact (treatmentProxyCondBounds_of_armBridge hProxy (hBridge.toArm a) hModel hA hY_meas
    hYa_meas hYa_int hY_int hZ_meas hZ hX hU).2

/-- Two-sided partial identification bounds for $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ using a
treatment confounding proxy $Z$. -/
theorem treatmentProxy_condPotentialOutcomeMean_bounds {Z : Ω → 𝒵}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hY_meas : Measurable Y) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    treatmentProxyCondLowerBound μ Y Z A X a ≤ condPotentialOutcomeMean μ Ypot A a (!a) ∧
      condPotentialOutcomeMean μ Ypot A a (!a) ≤ treatmentProxyCondUpperBound μ Y Z A X a := by
  rcases hHasBridge with ⟨q, hB⟩
  exact treatmentProxyCondBounds_of_armBridge hProxy (hB.toArm a) hModel hA hY_meas hYa_meas
    hYa_int hY_int hZ_meas hZ hX hU

/-- Two-sided partial identification bounds for the marginal potential outcome mean
$\mathbb{E}[Y^{(A=a)}]$ using a treatment confounding proxy $Z$. -/
theorem treatmentProxy_marginalPotentialOutcomeMean_bounds {Z : Ω → 𝒵}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hY_meas : Measurable Y) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) μ) (hY_int : Integrable Y μ)
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    treatmentProxyMarginalLowerBound μ Y Z A X a ≤ marginalPotentialOutcomeMean μ Ypot a ∧
      marginalPotentialOutcomeMean μ Ypot a ≤ treatmentProxyMarginalUpperBound μ Y Z A X a := by
  have hbd := treatmentProxy_condPotentialOutcomeMean_bounds hProxy hHasBridge hModel a hA
    hY_meas hYa_meas (integrable_cond hYa_int _) (fun _ _ ↦ integrable_cond hY_int _)
    hZ_meas hZ hX hU
  rw [marginalPotentialOutcomeMean_eq_add_obs hModel a hA hYa_int,
    treatmentProxyMarginalLowerBound_def, treatmentProxyMarginalUpperBound_def]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right hbd.1 measureReal_nonneg) le_rfl,
    add_le_add (mul_le_mul_of_nonneg_right hbd.2 measureReal_nonneg) le_rfl⟩

/-- Two-sided partial identification bounds for the effect of the treatment on the treated
$\theta_{\mathrm{ETT}} = \mathbb{E}[Y^{(A=1)} \mid A = 1] - \mathbb{E}[Y^{(A=0)} \mid A = 1]$
using a treatment confounding proxy $Z$. -/
theorem treatmentProxy_effectOnTreated_bounds {Z : Ω → 𝒵}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (hA : Measurable A)
    (hY_meas : Measurable Y) (hY0_meas : Measurable (Ypot false))
    (hY0_int : Integrable (Ypot false) (μ[|{ω | A ω = true}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = false}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condExpEvent μ Y {ω | A ω = true} - treatmentProxyCondUpperBound μ Y Z A X false ≤
        effectOnTreated μ Ypot A ∧
      effectOnTreated μ Ypot A ≤
        condExpEvent μ Y {ω | A ω = true} - treatmentProxyCondLowerBound μ Y Z A X false := by
  have hbd := treatmentProxy_condPotentialOutcomeMean_bounds hProxy hHasBridge hModel false hA
    hY_meas hY0_meas hY0_int hY_int hZ_meas hZ hX hU
  rw [effectOnTreated_def, condPotentialOutcomeMean_self_eq hModel true hA]
  exact ⟨sub_le_sub_left hbd.2 _, sub_le_sub_left hbd.1 _⟩

/-- Two-sided partial identification bounds for the average treatment effect
$\theta_{\mathrm{ATE}} = \mathbb{E}[Y^{(A=1)}] - \mathbb{E}[Y^{(A=0)}]$ using a treatment
confounding proxy $Z$. -/
theorem treatmentProxy_averageTreatmentEffect_bounds {Z : Ω → 𝒵}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hHasBridge : HasTreatmentBridgeFunction μ Z A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (hA : Measurable A)
    (hY_meas : Measurable Y) (hY0_meas : Measurable (Ypot false))
    (hY1_meas : Measurable (Ypot true)) (hY0_int : Integrable (Ypot false) μ)
    (hY1_int : Integrable (Ypot true) μ) (hY_int : Integrable Y μ)
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    treatmentProxyMarginalLowerBound μ Y Z A X true -
          treatmentProxyMarginalUpperBound μ Y Z A X false ≤
        averageTreatmentEffect μ Ypot ∧
      averageTreatmentEffect μ Ypot ≤
        treatmentProxyMarginalUpperBound μ Y Z A X true -
          treatmentProxyMarginalLowerBound μ Y Z A X false := by
  have h1 := treatmentProxy_marginalPotentialOutcomeMean_bounds hProxy hHasBridge hModel true hA
    hY_meas hY1_meas hY1_int hY_int hZ_meas hZ hX hU
  have h0 := treatmentProxy_marginalPotentialOutcomeMean_bounds hProxy hHasBridge hModel false hA
    hY_meas hY0_meas hY0_int hY_int hZ_meas hZ hX hU
  rw [averageTreatmentEffect_def]
  exact ⟨sub_le_sub h1.1 h0.2, sub_le_sub h1.2 h0.1⟩

/-- Two-sided partial identification bounds for the control potential outcome mean on the treated
$\mathbb{E}[Y^{(A=0)} \mid A = 1]$ under the weakened control-arm treatment bridge condition
`IsControlTreatmentBridgeFunction`. -/
theorem controlTreatmentProxy_condPotentialOutcomeMean_bounds {Z : Ω → 𝒵} {q : 𝒵 → 𝒳 → ℝ}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hControl : IsControlTreatmentBridgeFunction μ Z A X U q)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (hA : Measurable A)
    (hY_meas : Measurable Y) (hY0_meas : Measurable (Ypot false))
    (hY0_int : Integrable (Ypot false) (μ[|{ω | A ω = true}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = false}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    treatmentProxyCondLowerBound μ Y Z A X false ≤ condPotentialOutcomeMean μ Ypot A false true ∧
      condPotentialOutcomeMean μ Ypot A false true ≤
        treatmentProxyCondUpperBound μ Y Z A X false :=
  treatmentProxyCondBounds_of_armBridge hProxy hControl hModel hA hY_meas hY0_meas hY0_int
    hY_int hZ_meas hZ hX hU

/-- Two-sided partial identification bounds for the effect of the treatment on the treated
$\theta_{\mathrm{ETT}}$ under the weakened control-arm treatment bridge condition
`IsControlTreatmentBridgeFunction`. -/
theorem controlTreatmentProxy_effectOnTreated_bounds {Z : Ω → 𝒵} {q : 𝒵 → 𝒳 → ℝ}
    (hProxy : IsTreatmentConfoundingProxy μ Z Y A X U)
    (hControl : IsControlTreatmentBridgeFunction μ Z A X U q)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (hA : Measurable A)
    (hY_meas : Measurable Y) (hY0_meas : Measurable (Ypot false))
    (hY0_int : Integrable (Ypot false) (μ[|{ω | A ω = true}]))
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = false}]))
    (hZ_meas : Measurable Z) (hZ : ∀ z, MeasurableSet {ω | Z ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condExpEvent μ Y {ω | A ω = true} - treatmentProxyCondUpperBound μ Y Z A X false ≤
        effectOnTreated μ Ypot A ∧
      effectOnTreated μ Ypot A ≤
        condExpEvent μ Y {ω | A ω = true} - treatmentProxyCondLowerBound μ Y Z A X false := by
  have hbd := controlTreatmentProxy_condPotentialOutcomeMean_bounds hProxy hControl hModel hA
    hY_meas hY0_meas hY0_int hY_int hZ_meas hZ hX hU
  rw [effectOnTreated_def, condPotentialOutcomeMean_self_eq hModel true hA]
  exact ⟨sub_le_sub_left hbd.2 _, sub_le_sub_left hbd.1 _⟩

/-- Multi-proxy intersection bounds over a finite family of treatment confounding proxies
$Z_k$ ($k \in \mathcal{K}$). -/
theorem multiTreatmentProxy_condPotentialOutcomeMean_bounds {𝒦 : Type*} [Fintype 𝒦] [Nonempty 𝒦]
    {Z : 𝒦 → Ω → 𝒵} (hProxy : ∀ k, IsTreatmentConfoundingProxy μ (Z k) Y A X U)
    (hHasBridge : ∀ k, HasTreatmentBridgeFunction μ (Z k) A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hY_meas : Measurable Y) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ k z x, Integrable Y (μ[|{ω | Z k ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ : ∀ k z, MeasurableSet {ω | Z k ω = z})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        treatmentProxyCondLowerBound μ Y (Z k) A X a) ≤
      condPotentialOutcomeMean μ Ypot A a (!a) ∧
    condPotentialOutcomeMean μ Ypot A a (!a) ≤
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦
        treatmentProxyCondUpperBound μ Y (Z k) A X a) :=
  ⟨(Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦
      (treatmentProxy_condPotentialOutcomeMean_bounds (hProxy k) (hHasBridge k) hModel a hA
        hY_meas hYa_meas hYa_int (hY_int k) (hZ_meas k) (hZ k) hX hU).1,
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦
      (treatmentProxy_condPotentialOutcomeMean_bounds (hProxy k) (hHasBridge k) hModel a hA
        hY_meas hYa_meas hYa_int (hY_int k) (hZ_meas k) (hZ k) hX hU).2⟩

end BridgeBounds

/-- Natural outcome range containment $y_{\min} \le \mathrm{treatmentProxyCondLowerBound}$ and
$\mathrm{treatmentProxyCondUpperBound} \le y_{\max}$ when $Y \in [y_{\min}, y_{\max}]$. -/
theorem treatmentProxyCondBounds_within_support [Fintype 𝒵] [Nonempty 𝒵] [Finite 𝒳]
    {Z : Ω → 𝒵} {yMin yMax : ℝ} (a : Bool) (hA : Measurable A)
    (hY_int : ∀ z x, Integrable Y (μ[|{ω | Z ω = z ∧ X ω = x ∧ A ω = a}]))
    (hZ : ∀ z, MeasurableSet {ω | Z ω = z}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hAna : μ {ω | A ω = !a} ≠ 0) (hZXA : ∀ z x, μ {ω | Z ω = z ∧ X ω = x ∧ A ω = a} ≠ 0)
    (hbd : ∀ ω, Y ω ∈ Set.Icc yMin yMax) :
    yMin ≤ treatmentProxyCondLowerBound μ Y Z A X a ∧
      treatmentProxyCondUpperBound μ Y Z A X a ≤ yMax := by
  have : IsProbabilityMeasure (μ[|{ω | A ω = !a}]) := cond_isProbabilityMeasure hAna
  have hA_a : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have hA_na : MeasurableSet {ω | A ω = !a} := hA (measurableSet_singleton (!a))
  have hz_bd : ∀ z x, yMin ≤ condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} ∧
      condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} ≤ yMax := fun z x ↦
    condExpEvent_bounds_of_mem_Icc ((hZ z).inter ((hX x).inter hA_a)) (hZXA z x) (hY_int z x)
      fun ω _ ↦ hbd ω
  refine ⟨?_, ?_⟩
  · rw [treatmentProxyCondLowerBound_def, ← condExpEvent_const (μ := μ) yMin hAna]
    refine condExpEvent_mono hA_na (integrable_const yMin) (integrable_comp_of_finite X hX _)
      fun ω _ ↦ by rw [treatmentProxyMinOutcome_def]; exact (Finset.le_inf'_iff
        Finset.univ_nonempty _).mpr fun z _ ↦ (hz_bd z (X ω)).1
  · rw [treatmentProxyCondUpperBound_def, ← condExpEvent_const (μ := μ) yMax hAna]
    refine condExpEvent_mono hA_na (integrable_comp_of_finite X hX _) (integrable_const yMax)
      fun ω _ ↦ by rw [treatmentProxyMaxOutcome_def]; exact (Finset.sup'_le_iff
        Finset.univ_nonempty _).mpr fun z _ ↦ (hz_bd z (X ω)).2

section UnconfoundedCollapse

variable [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] [Fintype 𝒵] [Nonempty 𝒵]

/-- Unconfounded collapse of `treatmentProxyMinOutcome` and `treatmentProxyMaxOutcome` to
$\mathbb{E}[Y \mid A = a, X = x]$ when $Y \perp\!\!\!\perp Z \mid (A, X)$. -/
theorem treatmentProxyOutcome_eq_of_condIndepGiven {Z : Ω → 𝒵}
    (hCI : CondIndepGiven μ Y Z (fun ω ↦ (A ω, X ω))) (a : Bool) (x : 𝒳)
    (hY_meas : Measurable Y) (hZ_meas : Measurable Z)
    (hA : Measurable A) (hX : MeasurableSet {ω | X ω = x})
    (hposZ : ∀ z, condProbEvent μ (Z ⁻¹' {z}) {ω | (A ω, X ω) = (a, x)} ≠ 0) :
    treatmentProxyMinOutcome μ Y Z A X a x = condExpEvent μ Y {ω | A ω = a ∧ X ω = x} ∧
      treatmentProxyMaxOutcome μ Y Z A X a x = condExpEvent μ Y {ω | A ω = a ∧ X ω = x} := by
  have hc : MeasurableSet {ω | (A ω, X ω) = (a, x)} := by
    rw [set_pair_eq_inter]; exact (hA (measurableSet_singleton a)).inter hX
  have h_eq : ∀ z : 𝒵, condExpEvent μ Y {ω | Z ω = z ∧ X ω = x ∧ A ω = a} =
      condExpEvent μ Y {ω | A ω = a ∧ X ω = x} := fun z ↦ by
    have h := condExpEvent_eq_of_condIndepGiven hCI hY_meas hZ_meas (a, x) hc
      (measurableSet_singleton z) (hposZ z)
    rw [show {ω | (A ω, X ω) = (a, x)} ∩ Z ⁻¹' {z} = {ω | Z ω = z ∧ X ω = x ∧ A ω = a} by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_preimage,
        Set.mem_singleton_iff]; tauto, set_pair_eq_inter] at h
    exact h
  exact ⟨by simp [treatmentProxyMinOutcome_def, h_eq],
    by simp [treatmentProxyMaxOutcome_def, h_eq]⟩

/-- Unconfounded collapse of `treatmentProxyCondLowerBound` and `treatmentProxyCondUpperBound` to
$\mathbb{E}[\mathbb{E}[Y \mid A = a, X] \mid A = 1 - a]$ when $Y \perp\!\!\!\perp Z \mid (A, X)$. -/
theorem treatmentProxyCondBounds_eq_of_condIndepGiven {Z : Ω → 𝒵}
    (hCI : CondIndepGiven μ Y Z (fun ω ↦ (A ω, X ω))) (a : Bool)
    (hY_meas : Measurable Y) (hZ_meas : Measurable Z)
    (hA : Measurable A) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hposZ : ∀ z x, condProbEvent μ (Z ⁻¹' {z}) {ω | (A ω, X ω) = (a, x)} ≠ 0) :
    treatmentProxyCondLowerBound μ Y Z A X a =
        condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} ∧
      treatmentProxyCondUpperBound μ Y Z A X a =
        condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} := by
  have h := fun ω ↦ treatmentProxyOutcome_eq_of_condIndepGiven hCI a (X ω) hY_meas hZ_meas hA
    (hX (X ω)) (fun z ↦ hposZ z (X ω))
  rw [treatmentProxyCondLowerBound_def, treatmentProxyCondUpperBound_def,
    show (fun ω ↦ treatmentProxyMinOutcome μ Y Z A X a (X ω)) = _ from funext fun ω ↦ (h ω).1,
    show (fun ω ↦ treatmentProxyMaxOutcome μ Y Z A X a (X ω)) = _ from funext fun ω ↦ (h ω).2]
  exact ⟨rfl, rfl⟩

/-- Unconfounded collapse of `treatmentProxyMarginalLowerBound` and
`treatmentProxyMarginalUpperBound` to both the $g$-formula
$\mathbb{E}[\mathbb{E}[Y \mid A = a, X]]$ and the IPW formula
$\mathbb{E}[\frac{\mathbf{1}_{\{A = a\}}}{p(A = a \mid X)} Y]$ when
$Y \perp\!\!\!\perp Z \mid (A, X)$. -/
theorem treatmentProxyMarginalBounds_eq_gFormula_and_ipw_of_condIndepGiven [Finite 𝒳] {Z : Ω → 𝒵}
    (hCI : CondIndepGiven μ Y Z (fun ω ↦ (A ω, X ω))) (a : Bool)
    (hY_meas : Measurable Y) (hY_int : Integrable Y μ) (hZ_meas : Measurable Z)
    (hA : Measurable A) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hposZ : ∀ z x, condProbEvent μ (Z ⁻¹' {z}) {ω | (A ω, X ω) = (a, x)} ≠ 0) :
    treatmentProxyMarginalLowerBound μ Y Z A X a =
        ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ ∧
      treatmentProxyMarginalUpperBound μ Y Z A X a =
        ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ ∧
      treatmentProxyMarginalLowerBound μ Y Z A X a =
        ∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
          condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ ∧
      treatmentProxyMarginalUpperBound μ Y Z A X a =
        ∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
          condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ := by
  classical
  cases nonempty_fintype 𝒳
  have hA_a : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have hA_na : MeasurableSet {ω | A ω = !a} := hA (measurableSet_singleton (!a))
  have hCond := treatmentProxyCondBounds_eq_of_condIndepGiven hCI a hY_meas hZ_meas hA hX hposZ
  have hgFormula :
      condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} *
          μ.real {ω | A ω = !a} + condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ := by
    rw [condExpEvent_comp_eq_sum μ X hX (fun x ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}),
      condExpEvent_eq_sum_fibers X hX hA_a (integrable_cond hY_int _),
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      integral_comp_eq_sum X hX (fun x ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x})]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have ha : {ω | A ω = a} ∩ {ω | X ω = x} = {ω | A ω = a ∧ X ω = x} := by ext ω; simp
    have hma := ha ▸ condProbEvent_mul_measureReal μ {ω | X ω = x} hA_a
    have hmna := (show {ω | A ω = !a} ∩ {ω | X ω = x} = {ω | A ω = !a ∧ X ω = x} by ext ω; simp) ▸
      condProbEvent_mul_measureReal μ {ω | X ω = x} hA_na
    have hpart : μ.real {ω | A ω = !a ∧ X ω = x} + μ.real {ω | A ω = a ∧ X ω = x} =
        μ.real {ω | X ω = x} := by
      have h1 := measureReal_eq_sum_fibers (μ := μ) A (fun b ↦ hA (measurableSet_singleton b))
        (hX x)
      simp_rw [show ∀ b, {ω | X ω = x} ∩ {ω | A ω = b} = {ω | A ω = b ∧ X ω = x} from
        fun b ↦ by ext ω; simp [and_comm]] at h1
      rw [h1]; cases a <;> simp [add_comm]
    rw [ha, mul_assoc, hmna, mul_assoc, hma, ← mul_add, hpart]
  have hipw :
      ∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
        condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ := by
    let p : 𝒳 → ℝ := fun x ↦ condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = x}
    have hs : ∀ x, MeasurableSet {ω | A ω = a ∧ X ω = x} := fun x ↦ hA_a.inter (hX x)
    have hsum : (fun ω ↦ ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω / p (X ω)) * Y ω) =
        fun ω ↦ ∑ x : 𝒳, {ω' | A ω' = a ∧ X ω' = x}.indicator (fun ω' ↦ (1 / p x) * Y ω') ω := by
      ext ω; by_cases ha : A ω = a <;> simp [ha, Set.indicator_apply, div_eq_mul_inv, mul_comm]
    rw [hsum, integral_finsetSum Finset.univ (fun x _ ↦ (hY_int.const_mul (1 / p x)).indicator
        (hs x)), integral_comp_eq_sum X hX (fun x ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x})]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_indicator (hs x), integral_const_mul,
      ← condExpEvent_mul_measureReal Y {ω | A ω = a ∧ X ω = x}]
    have hprob : p x * μ.real {ω | X ω = x} = μ.real {ω | A ω = a ∧ X ω = x} :=
      (show {ω | X ω = x} ∩ {ω | A ω = a} = {ω | A ω = a ∧ X ω = x} by ext ω; simp [and_comm]) ▸
        condProbEvent_mul_measureReal μ {ω | A ω = a} (hX x)
    by_cases hp : p x = 0
    · have hμ0 : μ {ω | A ω = a ∧ X ω = x} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by rw [← hprob, hp, zero_mul])
      simp [condExpEvent_def, cond_eq_zero_of_meas_eq_zero hμ0]
    · rw [← hprob]; field_simp [hp]
  rw [treatmentProxyMarginalLowerBound_def, treatmentProxyMarginalUpperBound_def,
    hCond.1, hCond.2, hgFormula, hipw]
  exact ⟨rfl, rfl, rfl, rfl⟩

end UnconfoundedCollapse

end Identities

end TreatmentConfoundingProxy

end
end Papers.arxiv_2304_04374
