module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansoor Davoodi, Ana Batista,
   Abhishek Senapati, and Justin M. Calabrese, "Personnel Scheduling and Testing Strategy
   during Pandemics: The case of COVID-19", arXiv:2301.03382 (v1),
   https://arxiv.org/abs/2301.03382v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical models, statements, and proofs formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2301_03382.SchedulingModels

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Taylor-Linearized Contact Relaxation and Multi-Day Approximation Error Bounds

This module formalizes the first-order Taylor linearization of daily workplace contact updates,
the Equation (12) remote-presence discrepancy counterexample, two-sided Weierstrass/Bonferroni
bounds, linearized multi-day scheduling models, and multi-day quadratic approximation error
bounds (specialized to the Section 5.1 base case) for Mansoor Davoodi, Ana Batista, Abhishek
Senapati, and Justin M. Calabrese, *Personnel Scheduling and Testing Strategy during Pandemics:
The case of COVID-19* (`arXiv:2301.03382v1`). The combinatorial CNF-SAT feasibility reduction
from Subsection 3.2 is formalized in `Papers.arxiv_2301_03382.FeasibilityComplexity`.

## Main declarations

- **Taylor-linearized workplace contact graph update**:
  - `Papers.arxiv_2301_03382.linearContactGraphUpdate`,
    `Papers.arxiv_2301_03382.literalLinearContactUpdate`,
    `Papers.arxiv_2301_03382.linearContactGraphUpdate_eq_literal_of_onsite`,
    `Papers.arxiv_2301_03382.linearContactGraphUpdate_of_remote`,
    `Papers.arxiv_2301_03382.linearContactGraphUpdate_eq_add_mul_sum`.
  - `Papers.arxiv_2301_03382.IsSubunitExposure`, `Papers.arxiv_2301_03382.IsRowSubunit`,
    `Papers.arxiv_2301_03382.IsRowSubunit.isSubunitExposure`,
    `Papers.arxiv_2301_03382.isUnitVec_linearContactGraphUpdate`,
    `Papers.arxiv_2301_03382.linearContactGraphUpdate_mono_prob`,
    `Papers.arxiv_2301_03382.linearOverflowGraph`,
    `Papers.arxiv_2301_03382.one_lt_linearContactGraphUpdate_linearOverflowGraph`,
    `Papers.arxiv_2301_03382.erratum1_literal_linear_contact_infects_remote`.
- **Two-sided Bonferroni bounds, linearized MINLP models, and Base Case precision**:
  - `Papers.arxiv_2301_03382.contactGraphUpdate_le_linearContactGraphUpdate`,
    `Papers.arxiv_2301_03382.linearContactGraphUpdate_sub_contactGraphUpdate_le`.
  - `Papers.arxiv_2301_03382.linearScheduledUpdateStep`,
    `Papers.arxiv_2301_03382.linearRandomUpdateStep`,
    `Papers.arxiv_2301_03382.linearScheduledTrajectory`,
    `Papers.arxiv_2301_03382.linearRandomTrajectory`,
    `Papers.arxiv_2301_03382.linearScheduledObjective`,
    `Papers.arxiv_2301_03382.linearRandomObjective`,
    `Papers.arxiv_2301_03382.linearModel1Objective`,
    `Papers.arxiv_2301_03382.linearModel2Objective`,
    `Papers.arxiv_2301_03382.linearModel1OptVal`,
    `Papers.arxiv_2301_03382.linearModel2OptVal`.
  - `Papers.arxiv_2301_03382.scheduledTrajectory_le_linearScheduledTrajectory`,
    `Papers.arxiv_2301_03382.scheduledObjective_le_linearScheduledObjective`,
    `Papers.arxiv_2301_03382.randomObjective_le_linearRandomObjective`,
    `Papers.arxiv_2301_03382.model1OptVal_le_linearModel1OptVal`,
    `Papers.arxiv_2301_03382.model2OptVal_le_linearModel2OptVal`.
  - `Papers.arxiv_2301_03382.linearScheduledTrajectory_sub_scheduledTrajectory_le`,
    `Papers.arxiv_2301_03382.linearScheduledObjective_sub_scheduledObjective_le`,
    `Papers.arxiv_2301_03382.linearModel1OptVal_sub_model1OptVal_le`,
    `Papers.arxiv_2301_03382.linearModel2OptVal_sub_model2OptVal_le`,
    `Papers.arxiv_2301_03382.linearRandomObjective_sub_randomObjective_le_of_damped`,
    `Papers.arxiv_2301_03382.linearScheduledObjective_sub_scheduledObjective_lt_baseCase`,
    `Papers.arxiv_2301_03382.linearRandomObjective_sub_randomObjective_lt_baseCase`,
    `Papers.arxiv_2301_03382.erratum1Graph_rowExposure_le`,
    `Papers.arxiv_2301_03382.erratum1Graph_isRowSubunit`,
    `Papers.arxiv_2301_03382.erratum1Graph_linearRelaxation_witness`.

## Source correspondence

- `template.tex`:
  - Subsection 3.2, Relaxation paragraph &  (Eq. 12,
    lines 417–426): `linearContactGraphUpdate`, `literalLinearContactUpdate`,
    `linearContactGraphUpdate_eq_literal_of_onsite`, `linearContactGraphUpdate_of_remote`,
    `erratum1_literal_linear_contact_infects_remote`, `IsSubunitExposure`, `IsRowSubunit`,
    `contactGraphUpdate_le_linearContactGraphUpdate`,
    `linearContactGraphUpdate_sub_contactGraphUpdate_le`,
    `linearScheduledTrajectory_sub_scheduledTrajectory_le`,
    `linearScheduledObjective_sub_scheduledObjective_le`.
  - Section 4 (, line 438): `linearScheduledUpdateStep`,
    `linearRandomUpdateStep`, `linearScheduledTrajectory`, `linearRandomTrajectory`,
    `linearScheduledObjective`, `linearRandomObjective`, `linearModel1Objective`,
    `linearModel2Objective`, `linearModel1OptVal`, `linearModel2OptVal`,
    `model1OptVal_le_linearModel1OptVal`, `model2OptVal_le_linearModel2OptVal`.
  - Subsection 5.1 (, line 473): `baseCaseInitBound`,
    `linearScheduledObjective_sub_scheduledObjective_lt_baseCase`,
    `linearRandomObjective_sub_randomObjective_lt_baseCase`, `erratum1Graph_isRowSubunit`,
    `erratum1Graph_linearRelaxation_witness`.

## Formalization Notes

- **Remote-presence gating in Equation (12) (,
  `template.tex:421`)**: The displayed linearized infection update in Equation (12) of
  `arXiv:2301.03382v1` sums $p_{ij} \beta_i x_j^d PI_j^{\prime d}$ over $j \ne i$ without the
  focal employee presence factor $x_i^d$. Evaluated literally
  (`Papers.arxiv_2301_03382.literalLinearContactUpdate`), a remote employee ($x_i^d = 0$)
  still incurs positive workplace transmission risk from an infected on-site colleague
  ($x_j^d = 1$), as proved on the admissible two-employee network `erratum1Graph` by
  `Papers.arxiv_2301_03382.erratum1_literal_linear_contact_infects_remote`. The presence-gated
  formulation `Papers.arxiv_2301_03382.linearContactGraphUpdate` multiplies each contact term
  by $x_i^d x_j^d$, agreeing identically with Equation (12) when $x_i^d = 1$
  (`Papers.arxiv_2301_03382.linearContactGraphUpdate_eq_literal_of_onsite`) and preserving
  post-test infection probability when $x_i^d = 0$
  (`Papers.arxiv_2301_03382.linearContactGraphUpdate_of_remote`).
-/

@[expose] public section

namespace Papers.arxiv_2301_03382

private lemma unit_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

/-! ### 1. Taylor-linearized workplace contact graph update -/

section LinearContactUpdate
variable {n : ℕ}

/-- Presence-gated first-order Taylor relaxation of `contactGraphUpdate` (Equation 12), replacing
the contact product `∏_{j ≠ i} (1 - p_{ij} β_i x_i x_j q_j)` by its linear approximation
`1 - ∑_{j ≠ i} p_{ij} β_i x_i x_j q_j`. -/
def linearContactGraphUpdate (G : WorkplaceGraph n) (x q : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 1 - (1 - q i) *
    (1 - ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * q j)
/-- Definitional expansion of `linearContactGraphUpdate`. -/
theorem linearContactGraphUpdate_def (G : WorkplaceGraph n) (x q : Fin n → ℝ) :
    linearContactGraphUpdate G x q = fun i ↦ 1 - (1 - q i) *
      (1 - ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * q j) := rfl
@[simp, grind =] theorem linearContactGraphUpdate_apply (G : WorkplaceGraph n) (x q : Fin n → ℝ)
    (i : Fin n) : linearContactGraphUpdate G x q i = 1 - (1 - q i) *
      (1 - ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * q j) := rfl

/-- Ungated linear approximation literally displayed in Equation (12) of `arXiv:2301.03382v1`,
omitting the focal employee presence indicator `x i` inside the contact sum. -/
def literalLinearContactUpdate (G : WorkplaceGraph n) (x q : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 1 - (1 - q i) *
    (1 - ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x j * q j)
/-- Definitional expansion of `literalLinearContactUpdate`. -/
theorem literalLinearContactUpdate_def (G : WorkplaceGraph n) (x q : Fin n → ℝ) :
    literalLinearContactUpdate G x q = fun i ↦ 1 - (1 - q i) *
      (1 - ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x j * q j) := rfl
@[simp, grind =] theorem literalLinearContactUpdate_apply (G : WorkplaceGraph n) (x q : Fin n → ℝ)
    (i : Fin n) : literalLinearContactUpdate G x q i = 1 - (1 - q i) *
      (1 - ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x j * q j) := rfl

/-- When employee `i` attends the workplace (`x i = 1`), `linearContactGraphUpdate` agrees with
`literalLinearContactUpdate`. -/
theorem linearContactGraphUpdate_eq_literal_of_onsite (G : WorkplaceGraph n) (x q : Fin n → ℝ)
    {i : Fin n} (hx : x i = 1) :
    linearContactGraphUpdate G x q i = literalLinearContactUpdate G x q i := by simp [hx]

/-- When employee `i` works remotely (`x i = 0`), `linearContactGraphUpdate` leaves employee `i`'s
post-test probability unchanged. -/
theorem linearContactGraphUpdate_of_remote (G : WorkplaceGraph n) (x q : Fin n → ℝ)
    {i : Fin n} (hx : x i = 0) : linearContactGraphUpdate G x q i = q i := by simp [hx]

/-- If all post-test infection probabilities are zero, `linearContactGraphUpdate` returns zero. -/
theorem linearContactGraphUpdate_zero_prob (G : WorkplaceGraph n) (x : Fin n → ℝ) :
    linearContactGraphUpdate G x 0 = 0 := by ext i; simp

/-- Bilinear expansion `q i + (1 - q i) * ∑_{j ≠ i} p_{ij} β_i x_i x_j q_j` of
`linearContactGraphUpdate`. -/
theorem linearContactGraphUpdate_eq_add_mul_sum (G : WorkplaceGraph n) (x q : Fin n → ℝ)
    (i : Fin n) : linearContactGraphUpdate G x q i = q i + (1 - q i) *
      ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * q j := by
  rw [linearContactGraphUpdate_apply]; ring

private lemma contactTerm_mem_Icc {G : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) (i j : Fin n) :
    0 ≤ G.contactProb i j * G.transProb i * x i * x j * q j ∧
      G.contactProb i j * G.transProb i * x i * x j * q j ≤ 1 := by
  have hw0 := mul_nonneg (mul_nonneg (mul_nonneg (hG.contactProb_nonneg i j)
    (hG.transProb_nonneg i)) (hx.nonneg i)) (hx.nonneg j)
  have hw1 := unit_mul_le_one (unit_mul_le_one (unit_mul_le_one (hG.contactProb_le_one i j)
    (hG.transProb_nonneg i) (hG.transProb_le_one i)) (hx.nonneg i) (hx.le_one i))
    (hx.nonneg j) (hx.le_one j)
  exact ⟨mul_nonneg hw0 (hq.nonneg j), unit_mul_le_one hw1 (hq.nonneg j) (hq.le_one j)⟩

/-- `linearContactGraphUpdate` never decreases post-test infection probabilities in `[0, 1]^n`. -/
theorem le_linearContactGraphUpdate {G : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) (i : Fin n) :
    q i ≤ linearContactGraphUpdate G x q i := by
  rw [linearContactGraphUpdate_eq_add_mul_sum]
  have hsum0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦
    (contactTerm_mem_Icc hG hx hq i j).1
  linarith [mul_nonneg (sub_nonneg.mpr (hq.le_one i)) hsum0]

/-- State-dependent subunit exposure condition ensuring that the linearized contact sum at every
employee `i` stays bounded by `1`. -/
def IsSubunitExposure (G : WorkplaceGraph n) (x q : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * q j ≤ 1
/-- Definitional expansion of `IsSubunitExposure`. -/
theorem isSubunitExposure_def (G : WorkplaceGraph n) (x q : Fin n → ℝ) :
    IsSubunitExposure G x q = ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * q j ≤ 1 := rfl
@[simp, grind =] theorem isSubunitExposure_iff {G : WorkplaceGraph n} {x q : Fin n → ℝ} :
    IsSubunitExposure G x q ↔ ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * q j ≤ 1 :=
  Iff.rfl

/-- Uniform network row-exposure condition `∀ i, ∑_{j ≠ i} p_{ij} β_i ≤ 1`, guaranteeing
`IsSubunitExposure G x q` across all unit-hypercube presence and probability vectors. -/
def IsRowSubunit (G : WorkplaceGraph n) : Prop :=
  ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ 1
/-- Definitional expansion of `IsRowSubunit`. -/
theorem isRowSubunit_def (G : WorkplaceGraph n) : IsRowSubunit G =
    ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ 1 := rfl
@[simp, grind =] theorem isRowSubunit_iff {G : WorkplaceGraph n} : IsRowSubunit G ↔
    ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ 1 := Iff.rfl

/-- Every probability-bounded workplace graph obeying `IsRowSubunit` satisfies `IsSubunitExposure`
for all `x, q ∈ [0, 1]^n`. -/
theorem IsRowSubunit.isSubunitExposure {G : WorkplaceGraph n} (hsub : IsRowSubunit G)
    (hG : G.IsProbBounded) {x q : Fin n → ℝ} (hx : IsUnitVec x) (hq : IsUnitVec q) :
    IsSubunitExposure G x q := fun i ↦ (Finset.sum_le_sum fun j _ ↦ by
  have hpt0 := mul_nonneg (hG.contactProb_nonneg i j) (hG.transProb_nonneg i)
  have hxxq1 := unit_mul_le_one (unit_mul_le_one (hx.le_one i) (hx.nonneg j) (hx.le_one j))
    (hq.nonneg j) (hq.le_one j)
  calc G.contactProb i j * G.transProb i * x i * x j * q j
      = (G.contactProb i j * G.transProb i) * (x i * x j * q j) := by ring
    _ ≤ (G.contactProb i j * G.transProb i) * 1 := mul_le_mul_of_nonneg_left hxxq1 hpt0
    _ = G.contactProb i j * G.transProb i := mul_one _).trans (hsub i)

/-- Under `IsSubunitExposure G x q`, `linearContactGraphUpdate G x q` remains in `[0, 1]^n`. -/
theorem isUnitVec_linearContactGraphUpdate {G : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q)
    (hsub : IsSubunitExposure G x q) : IsUnitVec (linearContactGraphUpdate G x q) :=
  isUnitVec_iff.mpr fun i ↦ ⟨(hq.nonneg i).trans (le_linearContactGraphUpdate hG hx hq i), by
    rw [linearContactGraphUpdate_apply]
    linarith [mul_nonneg (sub_nonneg.mpr (hq.le_one i)) (sub_nonneg.mpr (hsub i))]⟩

/-- Joint coordinatewise monotonicity of `linearContactGraphUpdate` in `(G, x, q)` whenever the
upper argument satisfies `IsSubunitExposure G₂ x₂ q₂`. -/
theorem linearContactGraphUpdate_mono {G₁ G₂ : WorkplaceGraph n} {x₁ x₂ q₁ q₂ : Fin n → ℝ}
    (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded)
    (hx₁ : IsUnitVec x₁) (hx₂ : IsUnitVec x₂) (hq₁ : IsUnitVec q₁)
    (hsub₂ : IsSubunitExposure G₂ x₂ q₂)
    (hc : G₁.contactProb ≤ G₂.contactProb) (ht : G₁.transProb ≤ G₂.transProb)
    (hx : x₁ ≤ x₂) (hq : q₁ ≤ q₂) :
    linearContactGraphUpdate G₁ x₁ q₁ ≤ linearContactGraphUpdate G₂ x₂ q₂ := fun i ↦ by
  rw [linearContactGraphUpdate_apply, linearContactGraphUpdate_apply]
  have hsum_le :
      (∑ j ∈ Finset.univ.erase i, G₁.contactProb i j * G₁.transProb i * x₁ i * x₁ j * q₁ j) ≤
      ∑ j ∈ Finset.univ.erase i, G₂.contactProb i j * G₂.transProb i * x₂ i * x₂ j * q₂ j :=
    Finset.sum_le_sum fun j _ ↦ by
      have h1 := mul_le_mul (hc i j) (ht i) (hG₁.transProb_nonneg i) (hG₂.contactProb_nonneg i j)
      have h2 := mul_le_mul h1 (hx i) (hx₁.nonneg i)
        (mul_nonneg (hG₂.contactProb_nonneg i j) (hG₂.transProb_nonneg i))
      have h3 := mul_le_mul h2 (hx j) (hx₁.nonneg j)
        (mul_nonneg (mul_nonneg (hG₂.contactProb_nonneg i j) (hG₂.transProb_nonneg i))
          (hx₂.nonneg i))
      exact mul_le_mul h3 (hq j) (hq₁.nonneg j) (mul_nonneg (mul_nonneg
        (mul_nonneg (hG₂.contactProb_nonneg i j) (hG₂.transProb_nonneg i))
        (hx₂.nonneg i)) (hx₂.nonneg j))
  linarith [mul_le_mul (sub_le_sub_left (hq i) 1) (sub_le_sub_left hsum_le 1)
    (sub_nonneg.mpr (hsub₂ i)) (sub_nonneg.mpr (hq₁.le_one i))]

/-- Coordinatewise monotonicity of `linearContactGraphUpdate G x q` in `q` under
`IsSubunitExposure G x q₂`. -/
theorem linearContactGraphUpdate_mono_prob {G : WorkplaceGraph n} {x q₁ q₂ : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq₁ : IsUnitVec q₁)
    (hsub₂ : IsSubunitExposure G x q₂) (hq : q₁ ≤ q₂) :
    linearContactGraphUpdate G x q₁ ≤ linearContactGraphUpdate G x q₂ :=
  linearContactGraphUpdate_mono hG hG hx hx hq₁ hsub₂ le_rfl le_rfl le_rfl hq

/-- Coordinatewise monotonicity of `linearContactGraphUpdate G x q` in `x` under
`IsSubunitExposure G x₂ q`. -/
theorem linearContactGraphUpdate_mono_presence {G : WorkplaceGraph n} {x₁ x₂ q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx₁ : IsUnitVec x₁) (hx₂ : IsUnitVec x₂) (hq : IsUnitVec q)
    (hsub₂ : IsSubunitExposure G x₂ q) (hx : x₁ ≤ x₂) :
    linearContactGraphUpdate G x₁ q ≤ linearContactGraphUpdate G x₂ q :=
  linearContactGraphUpdate_mono hG hG hx₁ hx₂ hq hsub₂ le_rfl le_rfl hx le_rfl

end LinearContactUpdate

/-- Admissible three-employee complete contact network (`p_{ij} = 1` for `i ≠ j`, `β_i = 1`,
`FN = 1/5`, `br = 1/1000`) witnessing `1 < linearContactGraphUpdate` when `IsSubunitExposure`
fails. -/
noncomputable def linearOverflowGraph : WorkplaceGraph 3 :=
  ⟨fun i j ↦ if i = j then 0 else 1, fun _ ↦ 1, 1 / 5, 1 / 1000⟩
theorem linearOverflowGraph_contactProb (i j : Fin 3) :
    linearOverflowGraph.contactProb i j = if i = j then 0 else 1 := rfl
@[simp, grind =] theorem linearOverflowGraph_transProb (i : Fin 3) :
    linearOverflowGraph.transProb i = 1 := rfl
@[simp, grind =] theorem linearOverflowGraph_falseNeg : linearOverflowGraph.falseNeg = 1 / 5 := rfl
@[simp, grind =] theorem linearOverflowGraph_bgRisk : linearOverflowGraph.bgRisk = 1 / 1000 := rfl

/-- `linearOverflowGraph` satisfies all admissibility axioms of `WorkplaceGraph`. -/
theorem linearOverflowGraph_isAdmissible : linearOverflowGraph.IsAdmissible := by
  rw [WorkplaceGraph.isAdmissible_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp [linearOverflowGraph_contactProb],
    fun i j ↦ by simp only [linearOverflowGraph_contactProb, eq_comm],
    fun _ ↦ by norm_num, by norm_num, by norm_num⟩
  rw [linearOverflowGraph_contactProb]; split_ifs <;> norm_num

/-- On `linearOverflowGraph` with `x = 1` and `q = ![0, 3/4, 3/4] ∈ [0, 1]^3`, `IsSubunitExposure`
fails and `linearContactGraphUpdate linearOverflowGraph 1 ![0, 3/4, 3/4] 0 = 3/2 > 1`. -/
theorem one_lt_linearContactGraphUpdate_linearOverflowGraph :
    ¬ IsSubunitExposure linearOverflowGraph 1 ![0, 3 / 4, 3 / 4] ∧
      1 < linearContactGraphUpdate linearOverflowGraph 1 ![0, 3 / 4, 3 / 4] 0 := by
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have hval : linearContactGraphUpdate linearOverflowGraph 1 ![0, 3 / 4, 3 / 4] 0 = 3 / 2 := by
    rw [linearContactGraphUpdate_apply, herase, Finset.sum_pair (by decide)]
    norm_num [linearOverflowGraph_contactProb]
  refine ⟨fun hsub ↦ ?_, by linarith⟩
  have h0 := hsub 0; rw [herase, Finset.sum_pair (by decide)] at h0
  norm_num [linearOverflowGraph_contactProb] at h0

/-- For remote employee `0` (`x = ![0, 1]`, `t = ![0, 0]`, `q0 = scaledInitRisk erratum1Graph`),
the ungated displayed Equation (12) formula `literalLinearContactUpdate` strictly increases
employee `0`'s infection probability above `q0 0`, whereas `linearContactGraphUpdate` preserves
`q0 0`. -/
theorem erratum1_literal_linear_contact_infects_remote :
    scaledInitRisk erratum1Graph 0 <
      literalLinearContactUpdate erratum1Graph ![0, 1]
        (applyScheduledTest erratum1Graph.falseNeg ![0, 0] (scaledInitRisk erratum1Graph)) 0 ∧
    linearContactGraphUpdate erratum1Graph ![0, 1]
      (applyScheduledTest erratum1Graph.falseNeg ![0, 0] (scaledInitRisk erratum1Graph)) 0 =
      scaledInitRisk erratum1Graph 0 := by
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  refine ⟨?_, ?_⟩
  · rw [literalLinearContactUpdate_apply, herase, Finset.sum_singleton]
    norm_num [erratum1Graph_contactProb]
  · rw [linearContactGraphUpdate_of_remote _ _ _ (by simp)]; norm_num

/-! ### 2. Two-sided Weierstrass/Bonferroni bounds and one-step approximation accuracy -/

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw0 : ∀ j ∈ s, 0 ≤ w j) (hw1 : ∀ j ∈ s, w j ≤ 1) :
    1 - ∑ j ∈ s, w j ≤ ∏ j ∈ s, (1 - w j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hwa0 := hw0 a (Finset.mem_insert_self a s)
    have hwa1 := hw1 a (Finset.mem_insert_self a s)
    have hws0 : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦ hw0 j (Finset.mem_insert_of_mem hj)
    have hws1 : ∀ j ∈ s, w j ≤ 1 := fun j hj ↦ hw1 j (Finset.mem_insert_of_mem hj)
    have hS0 := Finset.sum_nonneg hws0
    nlinarith [mul_le_mul_of_nonneg_left (ih hws0 hws1) (sub_nonneg.mpr hwa1)]

private lemma prod_one_sub_le_one_sub_sum_add_half_sq {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw0 : ∀ j ∈ s, 0 ≤ w j) (hw1 : ∀ j ∈ s, w j ≤ 1) :
    (∏ j ∈ s, (1 - w j)) ≤ 1 - (∑ j ∈ s, w j) + (∑ j ∈ s, w j) ^ 2 / 2 := by
  classical
  induction s using Finset.induction with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hwa0 := hw0 a (Finset.mem_insert_self a s)
    have hwa1 := hw1 a (Finset.mem_insert_self a s)
    have hws0 : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦ hw0 j (Finset.mem_insert_of_mem hj)
    have hws1 : ∀ j ∈ s, w j ≤ 1 := fun j hj ↦ hw1 j (Finset.mem_insert_of_mem hj)
    set S := ∑ j ∈ s, w j
    have hmul := mul_le_mul_of_nonneg_left (ih hws0 hws1) (sub_nonneg.mpr hwa1)
    have hid : (1 - (w a + S) + (w a + S) ^ 2 / 2) - (1 - w a) * (1 - S + S ^ 2 / 2) =
        (w a ^ 2 + w a * S ^ 2) / 2 := by ring
    have hrem0 : 0 ≤ (w a ^ 2 + w a * S ^ 2) / 2 := by positivity
    linarith

section OneStepBounds
variable {n : ℕ}

/-- **Upper-envelope inequality for linearized contact updates**: for every probability-bounded
graph `G` and `x, q ∈ [0, 1]^n`, `contactGraphUpdate G x q ≤ linearContactGraphUpdate G x q`
coordinatewise (without requiring `IsSubunitExposure`). -/
theorem contactGraphUpdate_le_linearContactGraphUpdate {G : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) :
    contactGraphUpdate G x q ≤ linearContactGraphUpdate G x q := fun i ↦ by
  rw [contactGraphUpdate_apply, linearContactGraphUpdate_apply]
  have hbonf := one_sub_sum_le_prod_one_sub (Finset.univ.erase i)
    (fun j _ ↦ (contactTerm_mem_Icc hG hx hq i j).1)
    (fun j _ ↦ (contactTerm_mem_Icc hG hx hq i j).2)
  linarith [mul_le_mul_of_nonneg_left hbonf (sub_nonneg.mpr (hq.le_one i))]

/-- **Quadratic one-step Taylor error bound**: for every probability-bounded graph `G`, vectors
`x, q ∈ [0, 1]^n`, and employee `i`, the overestimation of `linearContactGraphUpdate` relative to
`contactGraphUpdate` is at most `((1 - q i) / 2) * (∑_{j ≠ i} p_{ij} β_i x_i x_j q_j)^2`. -/
theorem linearContactGraphUpdate_sub_contactGraphUpdate_le {G : WorkplaceGraph n}
    {x q : Fin n → ℝ} (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) (i : Fin n) :
    linearContactGraphUpdate G x q i - contactGraphUpdate G x q i ≤
      ((1 - q i) / 2) *
        (∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * q j) ^ 2 := by
  rw [linearContactGraphUpdate_apply, contactGraphUpdate_apply]
  have hbonf := prod_one_sub_le_one_sub_sum_add_half_sq (Finset.univ.erase i)
    (fun j _ ↦ (contactTerm_mem_Icc hG hx hq i j).1)
    (fun j _ ↦ (contactTerm_mem_Icc hG hx hq i j).2)
  linarith [mul_le_mul_of_nonneg_left hbonf (sub_nonneg.mpr (hq.le_one i))]

end OneStepBounds

/-! ### 3. Multi-day linearized dynamics, optimization models, and upper-envelope dominance -/

section LinearModels
variable {D n : ℕ}

/-- One-day linearized infection update under presence vector `x` and scheduled test vector `t`:
morning testing followed by `linearContactGraphUpdate`. -/
def linearScheduledUpdateStep (G : WorkplaceGraph n) (x t q : Fin n → ℝ) : Fin n → ℝ :=
  linearContactGraphUpdate G x (applyScheduledTest G.falseNeg t q)
/-- Definitional expansion of `linearScheduledUpdateStep`. -/
theorem linearScheduledUpdateStep_def (G : WorkplaceGraph n) (x t q : Fin n → ℝ) :
    linearScheduledUpdateStep G x t q =
      linearContactGraphUpdate G x (applyScheduledTest G.falseNeg t q) := rfl
@[simp, grind =] theorem linearScheduledUpdateStep_apply (G : WorkplaceGraph n) (x t q : Fin n → ℝ)
    (i : Fin n) : linearScheduledUpdateStep G x t q i =
      linearContactGraphUpdate G x (applyScheduledTest G.falseNeg t q) i := rfl

/-- One-day linearized infection update under presence vector `x` and uniform daily random testing
probability `prTest`. -/
def linearRandomUpdateStep (G : WorkplaceGraph n) (x : Fin n → ℝ) (prTest : ℝ) (q : Fin n → ℝ) :
    Fin n → ℝ := linearContactGraphUpdate G x (applyRandomTest G.falseNeg prTest q)
/-- Definitional expansion of `linearRandomUpdateStep`. -/
theorem linearRandomUpdateStep_def (G : WorkplaceGraph n) (x : Fin n → ℝ) (prTest : ℝ)
    (q : Fin n → ℝ) : linearRandomUpdateStep G x prTest q =
      linearContactGraphUpdate G x (applyRandomTest G.falseNeg prTest q) := rfl
@[simp, grind =] theorem linearRandomUpdateStep_apply (G : WorkplaceGraph n) (x : Fin n → ℝ)
    (prTest : ℝ) (q : Fin n → ℝ) (i : Fin n) : linearRandomUpdateStep G x prTest q i =
      linearContactGraphUpdate G x (applyRandomTest G.falseNeg prTest q) i := rfl

/-- `linearRandomUpdateStep` at rate `prTest` equals `linearScheduledUpdateStep` with constant test
indicator `fun _ ↦ prTest`. -/
theorem linearRandomUpdateStep_eq_linearScheduledUpdateStep (G : WorkplaceGraph n) (x : Fin n → ℝ)
    (prTest : ℝ) (q : Fin n → ℝ) :
    linearRandomUpdateStep G x prTest q = linearScheduledUpdateStep G x (fun _ ↦ prTest) q := by
  rw [linearRandomUpdateStep_def, linearScheduledUpdateStep_def,
    applyRandomTest_eq_applyScheduledTest]

/-- `linearScheduledUpdateStep` preserves `[0, 1]^n` for probability-bounded graphs obeying
`IsRowSubunit`. -/
theorem isUnitVec_linearScheduledUpdateStep {G : WorkplaceGraph n} {x t q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hsub : IsRowSubunit G)
    (hx : IsUnitVec x) (ht : IsUnitVec t) (hq : IsUnitVec q) :
    IsUnitVec (linearScheduledUpdateStep G x t q) := by
  have hp := isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one ht hq
  exact isUnitVec_linearContactGraphUpdate hG hx hp (hsub.isSubunitExposure hG hx hp)

/-- Monotonicity of `linearScheduledUpdateStep G x t q` in `q` under `IsRowSubunit G`. -/
theorem linearScheduledUpdateStep_mono_prob {G : WorkplaceGraph n} {x t q₁ q₂ : Fin n → ℝ}
    (hG : G.IsProbBounded) (hsub : IsRowSubunit G) (hx : IsUnitVec x) (ht : IsUnitVec t)
    (hq₁ : IsUnitVec q₁) (hq₂ : IsUnitVec q₂) (hq : q₁ ≤ q₂) :
    linearScheduledUpdateStep G x t q₁ ≤ linearScheduledUpdateStep G x t q₂ := by
  have hp₁ := isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one ht hq₁
  have hp₂ := isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one ht hq₂
  exact linearContactGraphUpdate_mono_prob hG hx hp₁ (hsub.isSubunitExposure hG hx hp₂)
    (applyScheduledTest_mono hG.falseNeg_nonneg hG.falseNeg_le_one ht ht hq₁ le_rfl le_rfl hq)

/-- Multi-day linearized infection trajectory under schedules `x` and `t`. -/
def linearScheduledTrajectory (G : WorkplaceGraph n) (q0 : Fin n → ℝ) (x t : Fin D → Fin n → ℝ)
    (d : Fin (D + 1)) : Fin n → ℝ :=
  Nat.rec (motive := fun k ↦ k ≤ D → Fin n → ℝ) (fun _ ↦ q0)
    (fun k ih hk ↦ linearScheduledUpdateStep G (x ⟨k, hk⟩) (t ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk)))
    d.1 (Nat.le_of_lt_succ d.2)
@[simp, grind =] theorem linearScheduledTrajectory_zero (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin D → Fin n → ℝ) : linearScheduledTrajectory G q0 x t 0 = q0 := rfl
@[simp, grind =] theorem linearScheduledTrajectory_succ (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin D → Fin n → ℝ) (d : Fin D) : linearScheduledTrajectory G q0 x t d.succ =
      linearScheduledUpdateStep G (x d) (t d) (linearScheduledTrajectory G q0 x t d.castSucc) := rfl

/-- Multi-day linearized infection trajectory under presence schedule `x` and daily random testing
probability `prTest`. -/
def linearRandomTrajectory (G : WorkplaceGraph n) (q0 : Fin n → ℝ) (x : Fin D → Fin n → ℝ)
    (prTest : ℝ) (d : Fin (D + 1)) : Fin n → ℝ :=
  Nat.rec (motive := fun k ↦ k ≤ D → Fin n → ℝ) (fun _ ↦ q0)
    (fun k ih hk ↦ linearRandomUpdateStep G (x ⟨k, hk⟩) prTest (ih (Nat.le_of_succ_le hk)))
    d.1 (Nat.le_of_lt_succ d.2)
@[simp, grind =] theorem linearRandomTrajectory_zero (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) : linearRandomTrajectory G q0 x prTest 0 = q0 := rfl
@[simp, grind =] theorem linearRandomTrajectory_succ (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) (d : Fin D) :
    linearRandomTrajectory G q0 x prTest d.succ =
      linearRandomUpdateStep G (x d) prTest (linearRandomTrajectory G q0 x prTest d.castSucc) := rfl

/-- `linearRandomTrajectory` at rate `prTest` coincides with `linearScheduledTrajectory` under the
constant testing schedule `fun _ _ ↦ prTest`. -/
theorem linearRandomTrajectory_eq_linearScheduledTrajectory (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) :
    linearRandomTrajectory G q0 x prTest = linearScheduledTrajectory G q0 x (fun _ _ ↦ prTest) := by
  ext d : 1; induction d using Fin.induction with
  | zero => rfl
  | succ k ih => rw [linearRandomTrajectory_succ, linearScheduledTrajectory_succ, ih,
      linearRandomUpdateStep_eq_linearScheduledUpdateStep]

/-- Every state along `linearScheduledTrajectory` lies in `[0, 1]^n` under `IsRowSubunit G`. -/
theorem isUnitVec_linearScheduledTrajectory {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hsub : IsRowSubunit G) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) (d : Fin (D + 1)) :
    IsUnitVec (linearScheduledTrajectory G q0 x t d) := by
  induction d using Fin.induction with
  | zero => exact hq0
  | succ k ih =>
    rw [linearScheduledTrajectory_succ]
    exact isUnitVec_linearScheduledUpdateStep hG hsub (hx k) (ht k) ih

/-- Every state along `linearRandomTrajectory` lies in `[0, 1]^n` under `IsRowSubunit G` and
`prTest ∈ [0, 1]`. -/
theorem isUnitVec_linearRandomTrajectory {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x : Fin D → Fin n → ℝ} {prTest : ℝ} (hG : G.IsProbBounded) (hsub : IsRowSubunit G)
    (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d)) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1)
    (d : Fin (D + 1)) : IsUnitVec (linearRandomTrajectory G q0 x prTest d) := by
  rw [linearRandomTrajectory_eq_linearScheduledTrajectory]
  exact isUnitVec_linearScheduledTrajectory hG hsub hq0 hx (fun _ _ ↦ ⟨hp0, hp1⟩) d

/-- Expected average infection objective of the linearized scheduled trajectory (Section 4). -/
noncomputable def linearScheduledObjective (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin D → Fin n → ℝ) : ℝ :=
  expectedInfectionObjective (linearScheduledTrajectory G q0 x t)
/-- Definitional expansion of `linearScheduledObjective`. -/
theorem linearScheduledObjective_def (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin D → Fin n → ℝ) : linearScheduledObjective G q0 x t =
      expectedInfectionObjective (linearScheduledTrajectory G q0 x t) := rfl

/-- Expected average infection objective of the linearized random-testing trajectory (Section 4). -/
noncomputable def linearRandomObjective (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) : ℝ :=
  expectedInfectionObjective (linearRandomTrajectory G q0 x prTest)
/-- Definitional expansion of `linearRandomObjective`. -/
theorem linearRandomObjective_def (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) : linearRandomObjective G q0 x prTest =
      expectedInfectionObjective (linearRandomTrajectory G q0 x prTest) := rfl

/-- `linearRandomObjective` at rate `prTest` coincides with `linearScheduledObjective` under the
constant testing schedule `fun _ _ ↦ prTest`. -/
theorem linearRandomObjective_eq_linearScheduledObjective (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) :
    linearRandomObjective G q0 x prTest = linearScheduledObjective G q0 x (fun _ _ ↦ prTest) := by
  rw [linearRandomObjective_def, linearScheduledObjective_def,
    linearRandomTrajectory_eq_linearScheduledTrajectory]

/-- `linearScheduledObjective` lies in `[0, 1]` for `0 < D`, `0 < n`, probability-bounded `G`
satisfying `IsRowSubunit`, and unit-hypercube inputs. -/
theorem linearScheduledObjective_mem_Icc {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hD : 0 < D) (hn : 0 < n) (hG : G.IsProbBounded)
    (hsub : IsRowSubunit G) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) :
    linearScheduledObjective G q0 x t ∈ Set.Icc 0 1 :=
  expectedInfectionObjective_mem_Icc hD hn
    (fun d ↦ isUnitVec_linearScheduledTrajectory hG hsub hq0 hx ht d.succ)

/-- Linearized objective function of Model 1 solved by commercial solvers in Section 4. -/
noncomputable def linearModel1Objective (P : SchedulingProblem D n)
    (xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) : ℝ :=
  linearScheduledObjective P.graph P.initRisk xt.1 xt.2
/-- Definitional expansion of `linearModel1Objective`. -/
theorem linearModel1Objective_def (P : SchedulingProblem D n)
    (xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) :
    linearModel1Objective P xt = linearScheduledObjective P.graph P.initRisk xt.1 xt.2 := rfl
@[simp, grind =] theorem linearModel1Objective_apply (P : SchedulingProblem D n)
    (xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) :
    linearModel1Objective P xt = linearScheduledObjective P.graph P.initRisk xt.1 xt.2 := rfl

/-- Optimal objective value of linearized Model 1 over `model1FeasibleSet P testCap`. -/
noncomputable def linearModel1OptVal (P : SchedulingProblem D n) (testCap : Fin n → ℕ) : ℝ :=
  sInf (linearModel1Objective P '' model1FeasibleSet P testCap)
/-- Definitional expansion of `linearModel1OptVal`. -/
theorem linearModel1OptVal_def (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    linearModel1OptVal P testCap =
      sInf (linearModel1Objective P '' model1FeasibleSet P testCap) := rfl

/-- Linearized objective function of Model 2 solved by Gurobi in Section 4. -/
noncomputable def linearModel2Objective (P : SchedulingProblem D n) (prTest : ℝ)
    (x : Fin D → Fin n → ℝ) : ℝ := linearRandomObjective P.graph P.initRisk x prTest
/-- Definitional expansion of `linearModel2Objective`. -/
theorem linearModel2Objective_def (P : SchedulingProblem D n) (prTest : ℝ)
    (x : Fin D → Fin n → ℝ) :
    linearModel2Objective P prTest x = linearRandomObjective P.graph P.initRisk x prTest := rfl
@[simp, grind =] theorem linearModel2Objective_apply (P : SchedulingProblem D n) (prTest : ℝ)
    (x : Fin D → Fin n → ℝ) :
    linearModel2Objective P prTest x = linearRandomObjective P.graph P.initRisk x prTest := rfl

/-- Optimal objective value of linearized Model 2 over `model2FeasibleSet P`. -/
noncomputable def linearModel2OptVal (P : SchedulingProblem D n) (prTest : ℝ) : ℝ :=
  sInf (linearModel2Objective P prTest '' model2FeasibleSet P)
/-- Definitional expansion of `linearModel2OptVal`. -/
theorem linearModel2OptVal_def (P : SchedulingProblem D n) (prTest : ℝ) :
    linearModel2OptVal P prTest = sInf (linearModel2Objective P prTest '' model2FeasibleSet P) :=
  rfl

private lemma exists_min_on_finite {α : Type*} {s : Set α} (hfin : s.Finite) (hne : s.Nonempty)
    (f : α → ℝ) :
    ∃ a ∈ s, (∀ b ∈ s, f a ≤ f b) ∧ f a = sInf (f '' s) ∧ IsLeast (f '' s) (f a) := by
  classical
  obtain ⟨a, ha_mem, ha_min⟩ :=
    Finset.exists_min_image hfin.toFinset f (hfin.toFinset_nonempty.mpr hne)
  have ha : a ∈ s := hfin.mem_toFinset.mp ha_mem
  have hle : ∀ b ∈ s, f a ≤ f b := fun b hb ↦ ha_min b (hfin.mem_toFinset.mpr hb)
  have hisLeast : IsLeast (f '' s) (f a) :=
    ⟨Set.mem_image_of_mem f ha, by rintro _ ⟨b, hb, rfl⟩; exact hle b hb⟩
  exact ⟨a, ha, hle, hisLeast.csInf_eq.symm, hisLeast⟩

/-- Whenever `model2FeasibleSet P` is nonempty, linearized Model 1 attains a global minimum on
`model1FeasibleSet P testCap`. -/
theorem exists_isLeast_linearModel1 (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    ∃ xt ∈ model1FeasibleSet P testCap,
      IsLeast (linearModel1Objective P '' model1FeasibleSet P testCap)
        (linearModel1Objective P xt) := by
  obtain ⟨xt, hxt, _, _, hleast⟩ := exists_min_on_finite (model1FeasibleSet_finite P testCap)
    ((model1FeasibleSet_nonempty_iff P testCap).mpr hfeas) (linearModel1Objective P)
  exact ⟨xt, hxt, hleast⟩

/-- Attainment and lower-bound specification of `linearModel1OptVal` when `model2FeasibleSet P` is
nonempty. -/
theorem linearModel1OptVal_mem_and_le (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    (∃ xt ∈ model1FeasibleSet P testCap,
      linearModel1Objective P xt = linearModel1OptVal P testCap) ∧
    ∀ xt ∈ model1FeasibleSet P testCap,
      linearModel1OptVal P testCap ≤ linearModel1Objective P xt := by
  obtain ⟨xt, hxt, hle, heq, _⟩ := exists_min_on_finite (model1FeasibleSet_finite P testCap)
    ((model1FeasibleSet_nonempty_iff P testCap).mpr hfeas) (linearModel1Objective P)
  rw [← linearModel1OptVal_def] at heq; exact ⟨⟨xt, hxt, heq⟩, fun xt' hxt' ↦ heq ▸ hle xt' hxt'⟩

/-- Whenever `model2FeasibleSet P` is nonempty, linearized Model 2 attains a global minimum on
`model2FeasibleSet P`. -/
theorem exists_isLeast_linearModel2 (P : SchedulingProblem D n) (prTest : ℝ)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    ∃ x ∈ model2FeasibleSet P,
      IsLeast (linearModel2Objective P prTest '' model2FeasibleSet P)
        (linearModel2Objective P prTest x) := by
  obtain ⟨x, hx, _, _, hleast⟩ := exists_min_on_finite
    (model2FeasibleSet_finite P) hfeas (linearModel2Objective P prTest)
  exact ⟨x, hx, hleast⟩

/-- Attainment and lower-bound specification of `linearModel2OptVal` when `model2FeasibleSet P` is
nonempty. -/
theorem linearModel2OptVal_mem_and_le (P : SchedulingProblem D n) (prTest : ℝ)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    (∃ x ∈ model2FeasibleSet P,
      linearModel2Objective P prTest x = linearModel2OptVal P prTest) ∧
    ∀ x ∈ model2FeasibleSet P,
      linearModel2OptVal P prTest ≤ linearModel2Objective P prTest x := by
  obtain ⟨x, hx, hle, heq, _⟩ := exists_min_on_finite
    (model2FeasibleSet_finite P) hfeas (linearModel2Objective P prTest)
  rw [← linearModel2OptVal_def] at heq; exact ⟨⟨x, hx, heq⟩, fun x' hx' ↦ heq ▸ hle x' hx'⟩

/-- **Multi-day upper-envelope inequality**: under `IsRowSubunit G`, the linearized trajectory
coordinatewise dominates the exact nonlinear trajectory on every day `d`. -/
theorem scheduledTrajectory_le_linearScheduledTrajectory {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hsub : IsRowSubunit G) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) (d : Fin (D + 1)) :
    scheduledTrajectory G q0 x t d ≤ linearScheduledTrajectory G q0 x t d := by
  induction d using Fin.induction with
  | zero => exact le_rfl
  | succ k ih =>
    rw [scheduledTrajectory_succ, linearScheduledTrajectory_succ]
    have hq_ex := isUnitVec_scheduledTrajectory hG hq0 hx ht k.castSucc
    have hq_lin := isUnitVec_linearScheduledTrajectory hG hsub hq0 hx ht k.castSucc
    have hp_ex := isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one (ht k) hq_ex
    exact (contactGraphUpdate_le_linearContactGraphUpdate hG (hx k) hp_ex).trans
      (linearScheduledUpdateStep_mono_prob hG hsub (hx k) (ht k) hq_ex hq_lin ih)

/-- Under `IsRowSubunit G`, `linearRandomTrajectory` coordinatewise dominates `randomTrajectory`. -/
theorem randomTrajectory_le_linearRandomTrajectory {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x : Fin D → Fin n → ℝ} {prTest : ℝ} (hG : G.IsProbBounded) (hsub : IsRowSubunit G)
    (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d)) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1)
    (d : Fin (D + 1)) :
    randomTrajectory G q0 x prTest d ≤ linearRandomTrajectory G q0 x prTest d := by
  rw [randomTrajectory_eq_scheduledTrajectory, linearRandomTrajectory_eq_linearScheduledTrajectory]
  exact scheduledTrajectory_le_linearScheduledTrajectory hG hsub hq0 hx (fun _ _ ↦ ⟨hp0, hp1⟩) d

/-- Under `IsRowSubunit G`, `linearScheduledObjective` is a conservative upper bound on
`scheduledObjective`. -/
theorem scheduledObjective_le_linearScheduledObjective {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hsub : IsRowSubunit G) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) :
    scheduledObjective G q0 x t ≤ linearScheduledObjective G q0 x t :=
  expectedInfectionObjective_mono fun d ↦
    scheduledTrajectory_le_linearScheduledTrajectory hG hsub hq0 hx ht d.succ

/-- Under `IsRowSubunit G`, `linearRandomObjective` is a conservative upper bound on
`randomObjective`. -/
theorem randomObjective_le_linearRandomObjective {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x : Fin D → Fin n → ℝ} {prTest : ℝ} (hG : G.IsProbBounded) (hsub : IsRowSubunit G)
    (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d)) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) :
    randomObjective G q0 x prTest ≤ linearRandomObjective G q0 x prTest := by
  rw [randomObjective_eq_scheduledObjective, linearRandomObjective_eq_linearScheduledObjective]
  exact scheduledObjective_le_linearScheduledObjective hG hsub hq0 hx (fun _ _ ↦ ⟨hp0, hp1⟩)

/-- Upper-envelope dominance `model1OptVal P testCap ≤ linearModel1OptVal P testCap` on optimal
values under `IsRowSubunit P.graph`. -/
theorem model1OptVal_le_linearModel1OptVal (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (hG : P.graph.IsProbBounded) (hsub : IsRowSubunit P.graph) (hq0 : IsUnitVec P.initRisk)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    model1OptVal P testCap ≤ linearModel1OptVal P testCap := by
  obtain ⟨⟨xt, hxt, heq⟩, _⟩ := linearModel1OptVal_mem_and_le P testCap hfeas
  have hle : model1Objective P xt ≤ linearModel1Objective P xt :=
    scheduledObjective_le_linearScheduledObjective hG hsub hq0 hxt.1.isUnitVec hxt.2.1.isUnitVec
  exact ((model1OptVal_mem_and_le P testCap hfeas).2 xt hxt).trans (hle.trans_eq heq)

/-- Upper-envelope dominance `model2OptVal P prTest ≤ linearModel2OptVal P prTest` on optimal
values under `IsRowSubunit P.graph` and `prTest ∈ [0, 1]`. -/
theorem model2OptVal_le_linearModel2OptVal (P : SchedulingProblem D n) {prTest : ℝ}
    (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (hG : P.graph.IsProbBounded)
    (hsub : IsRowSubunit P.graph) (hq0 : IsUnitVec P.initRisk)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    model2OptVal P prTest ≤ linearModel2OptVal P prTest := by
  obtain ⟨⟨x, hx, heq⟩, _⟩ := linearModel2OptVal_mem_and_le P prTest hfeas
  have hle : model2Objective P prTest x ≤ linearModel2Objective P prTest x :=
    randomObjective_le_linearRandomObjective hG hsub hq0 hx.isUnitVec hp0 hp1
  exact ((model2OptVal_mem_and_le P prTest hfeas).2 x hx).trans (hle.trans_eq heq)

end LinearModels

/-! ### 4. Multi-day quadratic error propagation and Section 5.1 Base Case precision -/

private def geomQuadSum (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => γ * geomQuadSum γ d + γ ^ (2 * d)

private lemma geomQuadSum_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (d : ℕ) : 0 ≤ geomQuadSum γ d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact add_nonneg (mul_nonneg hγ ih) (pow_nonneg hγ (2 * d))

private lemma mul_geomQuadSum_le {ρ : ℝ} (hρ : 0 ≤ ρ) (d : ℕ) :
    ρ * geomQuadSum (1 + ρ) d ≤ (1 + ρ) ^ d * ((1 + ρ) ^ d - 1) := by
  induction d with
  | zero => simp [geomQuadSum]
  | succ d ih =>
    dsimp only [geomQuadSum]
    have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + ρ)
    have hrem : 0 ≤ ρ ^ 2 * (1 + ρ) ^ (2 * d) := by positivity
    have hid : (1 + ρ) ^ (d + 1) * ((1 + ρ) ^ (d + 1) - 1) -
        ((1 + ρ) * ((1 + ρ) ^ d * ((1 + ρ) ^ d - 1)) + ρ * (1 + ρ) ^ (2 * d)) =
        ρ ^ 2 * (1 + ρ) ^ (2 * d) := by ring
    linarith

private lemma geomQuadSum_le_inv_one_sub {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (d : ℕ) :
    geomQuadSum γ d ≤ 1 / (1 - γ) := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ1
  induction d with
  | zero => simp only [geomQuadSum]; exact div_nonneg zero_le_one hden.le
  | succ d ih =>
    dsimp only [geomQuadSum]
    calc γ * geomQuadSum γ d + γ ^ (2 * d)
        ≤ γ * (1 / (1 - γ)) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ih hγ0) (pow_le_one₀ hγ0 hγ1.le)
      _ = 1 / (1 - γ) := by field_simp [hden.ne']; ring

section ErrorPropagation
variable {D n : ℕ}

private lemma retention_nonneg {fn τ : ℝ} (hfn0 : 0 ≤ fn) (hfn1 : fn ≤ 1) (hτ1 : τ ≤ 1) :
    0 ≤ 1 - τ * (1 - fn) := by
  linarith [unit_mul_le_one hτ1 (sub_nonneg.mpr hfn1) (sub_le_self 1 hfn0)]

private lemma exposure_sum_le_mul {G : WorkplaceGraph n} {x p : Fin n → ℝ} {ρ M : ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hp0 : ∀ j, 0 ≤ p j) (hpM : ∀ j, p j ≤ M)
    (hM0 : 0 ≤ M)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ ρ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * p j ≤ ρ * M := by
  calc ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i * x i * x j * p j
      ≤ ∑ j ∈ Finset.univ.erase i, (G.contactProb i j * G.transProb i) * M :=
        Finset.sum_le_sum fun j _ ↦ by
          have hpt0 := mul_nonneg (hG.contactProb_nonneg i j) (hG.transProb_nonneg i)
          have hxxp := (mul_le_of_le_one_left (hp0 j)
            (unit_mul_le_one (hx.le_one i) (hx.nonneg j) (hx.le_one j))).trans (hpM j)
          calc G.contactProb i j * G.transProb i * x i * x j * p j
              = (G.contactProb i j * G.transProb i) * (x i * x j * p j) := by ring
            _ ≤ (G.contactProb i j * G.transProb i) * M := mul_le_mul_of_nonneg_left hxxp hpt0
    _ = (∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i) * M :=
        (Finset.sum_mul _ _ M).symm
    _ ≤ ρ * M := mul_le_mul_of_nonneg_right (hρ i) hM0

private lemma linearScheduledTrajectory_le_damped_pow {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} {ρ u ε : ℝ} (hG : G.IsProbBounded)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ ρ)
    (hu0 : 0 ≤ u) (hu : ∀ d i, 1 - t d i * (1 - G.falseNeg) ≤ u)
    (hq0 : IsUnitVec q0) (hε0 : 0 ≤ ε) (hε : ∀ i, q0 i ≤ ε)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) (d : Fin (D + 1)) (i : Fin n) :
    linearScheduledTrajectory G q0 x t d i ≤ (u * (1 + ρ)) ^ d.1 * ε := by
  have hsub : IsRowSubunit G := isRowSubunit_iff.mpr fun j ↦ (hρ j).trans hρ1
  induction d using Fin.induction generalizing i with
  | zero => simpa using hε i
  | succ k ih =>
    rw [linearScheduledTrajectory_succ, linearScheduledUpdateStep_apply,
      linearContactGraphUpdate_eq_add_mul_sum]
    set B := (u * (1 + ρ)) ^ k.1 * ε
    have hB0 : 0 ≤ B := mul_nonneg (pow_nonneg (mul_nonneg hu0 (by linarith)) k.1) hε0
    have hq_k := isUnitVec_linearScheduledTrajectory hG hsub hq0 hx ht k.castSucc
    let p_k := applyScheduledTest G.falseNeg (t k) (linearScheduledTrajectory G q0 x t k.castSucc)
    have hp_k := isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one (ht k) hq_k
    have hp_le : ∀ j, p_k j ≤ u * B := fun j ↦ by
      dsimp only [p_k]; rw [applyScheduledTest_eq_applyTestScalar, applyTestScalar_eq_mul_one_sub]
      exact (mul_le_mul (ih j) (hu k j)
        (retention_nonneg hG.falseNeg_nonneg hG.falseNeg_le_one ((ht k).le_one j)) hB0).trans_eq
        (mul_comm B u)
    have hS_le := exposure_sum_le_mul hG (hx k) hp_k.nonneg hp_le (mul_nonneg hu0 hB0) hρ i
    have hS0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦
      (contactTerm_mem_Icc hG (hx k) hp_k i j).1
    have h1p := (mul_le_of_le_one_left hS0 (sub_le_self 1 (hp_k.nonneg i))).trans hS_le
    have hpow_step : u * B + ρ * (u * B) = (u * (1 + ρ)) ^ k.succ.1 * ε := by
      rw [Fin.val_succ, pow_succ']; ring
    linarith [hp_le i]

private lemma linearScheduledTrajectory_sub_scheduledTrajectory_le_geomQuadSum
    {G : WorkplaceGraph n} {q0 : Fin n → ℝ} {x t : Fin D → Fin n → ℝ} {ρ u ε : ℝ}
    (hG : G.IsProbBounded) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ ρ)
    (hu0 : 0 ≤ u) (hu : ∀ d i, 1 - t d i * (1 - G.falseNeg) ≤ u)
    (hq0 : IsUnitVec q0) (hε0 : 0 ≤ ε) (hε : ∀ i, q0 i ≤ ε)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) (d : Fin (D + 1)) (i : Fin n) :
    linearScheduledTrajectory G q0 x t d i - scheduledTrajectory G q0 x t d i ≤
      (1 / 2) * (ρ * u * ε) ^ 2 * geomQuadSum (u * (1 + ρ)) d.1 := by
  have hsub : IsRowSubunit G := isRowSubunit_iff.mpr fun j ↦ (hρ j).trans hρ1
  have hγ0 : 0 ≤ u * (1 + ρ) := mul_nonneg hu0 (by linarith)
  induction d using Fin.induction generalizing i with
  | zero => simp [geomQuadSum]
  | succ k ih =>
    rw [linearScheduledTrajectory_succ, scheduledTrajectory_succ,
      linearScheduledUpdateStep_apply, scheduledUpdateStep_apply]
    let q_ex := scheduledTrajectory G q0 x t k.castSucc
    let q_lin := linearScheduledTrajectory G q0 x t k.castSucc
    let p_ex := applyScheduledTest G.falseNeg (t k) q_ex
    let p_lin := applyScheduledTest G.falseNeg (t k) q_lin
    set E := (1 / 2) * (ρ * u * ε) ^ 2 * geomQuadSum (u * (1 + ρ)) k.1
    set B := (u * (1 + ρ)) ^ k.1 * ε
    have hE0 : 0 ≤ E := mul_nonneg (by positivity) (geomQuadSum_nonneg hγ0 k.1)
    have hB0 : 0 ≤ B := mul_nonneg (pow_nonneg hγ0 k.1) hε0
    have hq_ex := isUnitVec_scheduledTrajectory hG hq0 hx ht k.castSucc
    have hq_lin := isUnitVec_linearScheduledTrajectory hG hsub hq0 hx ht k.castSucc
    have hp_ex := isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one (ht k) hq_ex
    have hp_lin := isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one (ht k) hq_lin
    have hq_le := scheduledTrajectory_le_linearScheduledTrajectory hG hsub hq0 hx ht k.castSucc
    have hp_le := applyScheduledTest_mono
      hG.falseNeg_nonneg hG.falseNeg_le_one (ht k) (ht k) hq_ex le_rfl le_rfl hq_le
    have hp_diff : ∀ j, p_lin j - p_ex j ≤ u * E := fun j ↦ by
      dsimp only [p_lin, p_ex]
      rw [applyScheduledTest_eq_applyTestScalar, applyScheduledTest_eq_applyTestScalar,
        applyTestScalar_eq_mul_one_sub, applyTestScalar_eq_mul_one_sub, ← sub_mul]
      exact (mul_le_mul (ih j) (hu k j)
        (retention_nonneg hG.falseNeg_nonneg hG.falseNeg_le_one ((ht k).le_one j)) hE0).trans_eq
        (mul_comm E u)
    have hp_ex_le : ∀ j, p_ex j ≤ u * B := fun j ↦ by
      dsimp only [p_ex]; rw [applyScheduledTest_eq_applyTestScalar, applyTestScalar_eq_mul_one_sub]
      have hq_ex_B := (hq_le j).trans (linearScheduledTrajectory_le_damped_pow
        hG hρ0 hρ1 hρ hu0 hu hq0 hε0 hε hx ht k.castSucc j)
      exact (mul_le_mul hq_ex_B (hu k j)
        (retention_nonneg hG.falseNeg_nonneg hG.falseNeg_le_one ((ht k).le_one j)) hB0).trans_eq
        (mul_comm B u)
    set S_ex := ∑ j ∈ Finset.univ.erase i,
      G.contactProb i j * G.transProb i * x k i * x k j * p_ex j
    set S_lin := ∑ j ∈ Finset.univ.erase i,
      G.contactProb i j * G.transProb i * x k i * x k j * p_lin j
    have hS_ex0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦
      (contactTerm_mem_Icc hG (hx k) hp_ex i j).1
    have hS_diff : S_lin - S_ex ≤ ρ * (u * E) := by
      have hsub_sum : S_lin - S_ex = ∑ j ∈ Finset.univ.erase i,
          G.contactProb i j * G.transProb i * x k i * x k j * (p_lin j - p_ex j) := by
        dsimp only [S_lin, S_ex]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub_sum]
      exact exposure_sum_le_mul hG (hx k) (fun j ↦ sub_nonneg.mpr (hp_le j)) hp_diff
        (mul_nonneg hu0 hE0) hρ i
    have hpiece1 : linearContactGraphUpdate G (x k) p_lin i -
        linearContactGraphUpdate G (x k) p_ex i ≤ u * (1 + ρ) * E := by
      rw [linearContactGraphUpdate_apply, linearContactGraphUpdate_apply]
      have hid : (1 - (1 - p_lin i) * (1 - S_lin)) - (1 - (1 - p_ex i) * (1 - S_ex)) =
          (p_lin i - p_ex i) * (1 - S_ex) + (1 - p_lin i) * (S_lin - S_ex) := by ring
      rw [hid]
      have ht1 := (mul_le_of_le_one_right (sub_nonneg.mpr (hp_le i))
        (sub_le_self 1 hS_ex0)).trans (hp_diff i)
      have hS_diff0 : 0 ≤ S_lin - S_ex := sub_nonneg.mpr <| Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hp_le j) <| mul_nonneg (mul_nonneg
          (mul_nonneg (hG.contactProb_nonneg i j) (hG.transProb_nonneg i))
          ((hx k).nonneg i)) ((hx k).nonneg j)
      linarith [(mul_le_of_le_one_left hS_diff0 (sub_le_self 1 (hp_lin.nonneg i))).trans hS_diff]
    have hS_ex_B := exposure_sum_le_mul hG (hx k) hp_ex.nonneg hp_ex_le (mul_nonneg hu0 hB0) hρ i
    have hpiece2 : linearContactGraphUpdate G (x k) p_ex i - contactGraphUpdate G (x k) p_ex i ≤
        (1 / 2) * (ρ * u * ε) ^ 2 * (u * (1 + ρ)) ^ (2 * k.1) := by
      have h1step := linearContactGraphUpdate_sub_contactGraphUpdate_le hG (hx k) hp_ex i
      have h1p : (1 - p_ex i) / 2 ≤ 1 / 2 := by linarith [hp_ex.nonneg i]
      calc linearContactGraphUpdate G (x k) p_ex i - contactGraphUpdate G (x k) p_ex i
          ≤ ((1 - p_ex i) / 2) * S_ex ^ 2 := h1step
        _ ≤ (1 / 2) * (ρ * (u * B)) ^ 2 :=
            mul_le_mul h1p (pow_le_pow_left₀ hS_ex0 hS_ex_B 2) (sq_nonneg S_ex) (by norm_num)
        _ = (1 / 2) * (ρ * u * ε) ^ 2 * (u * (1 + ρ)) ^ (2 * k.1) := by
            dsimp only [B]; rw [mul_comm 2 k.1, pow_mul]; ring
    have hstep_eq : u * (1 + ρ) * E + (1 / 2) * (ρ * u * ε) ^ 2 * (u * (1 + ρ)) ^ (2 * k.1) =
        (1 / 2) * (ρ * u * ε) ^ 2 * geomQuadSum (u * (1 + ρ)) k.succ.1 := by
      rw [Fin.val_succ]; dsimp only [geomQuadSum, E]; ring
    linarith

/-- Exponential growth envelope `linearScheduledTrajectory G q0 x t d i ≤ (1 + ρ)^d * ε` under row
exposure bound `∑_{j ≠ i} p_{ij} β_i ≤ ρ ≤ 1` and initial risk bound `q0 i ≤ ε`. -/
theorem linearScheduledTrajectory_le_pow_mul {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} {ρ ε : ℝ} (hG : G.IsProbBounded)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ ρ)
    (hq0 : IsUnitVec q0) (hε0 : 0 ≤ ε) (hε : ∀ i, q0 i ≤ ε)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) (d : Fin (D + 1)) (i : Fin n) :
    linearScheduledTrajectory G q0 x t d i ≤ (1 + ρ) ^ d.1 * ε := by
  simpa only [one_mul] using linearScheduledTrajectory_le_damped_pow (u := 1) hG hρ0 hρ1 hρ
    zero_le_one
    (fun d j ↦ sub_le_self 1 (mul_nonneg ((ht d).nonneg j) (sub_nonneg.mpr hG.falseNeg_le_one)))
    hq0 hε0 hε hx ht d i

/-- **Multi-day quadratic trajectory error bound**: under `∑_{j ≠ i} p_{ij} β_i ≤ ρ ∈ [0, 1]` and
`q0 i ≤ ε`, the accumulated linearization error at day `d` is bounded by
`(1 / 2) * ρ * ε^2 * (1 + ρ)^d * ((1 + ρ)^d - 1)`. -/
theorem linearScheduledTrajectory_sub_scheduledTrajectory_le {G : WorkplaceGraph n}
    {q0 : Fin n → ℝ} {x t : Fin D → Fin n → ℝ} {ρ ε : ℝ} (hG : G.IsProbBounded)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ ρ)
    (hq0 : IsUnitVec q0) (hε0 : 0 ≤ ε) (hε : ∀ i, q0 i ≤ ε)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) (d : Fin (D + 1)) (i : Fin n) :
    linearScheduledTrajectory G q0 x t d i - scheduledTrajectory G q0 x t d i ≤
      (1 / 2) * ρ * ε ^ 2 * (1 + ρ) ^ d.1 * ((1 + ρ) ^ d.1 - 1) := by
  have h1 := linearScheduledTrajectory_sub_scheduledTrajectory_le_geomQuadSum (u := 1)
    hG hρ0 hρ1 hρ zero_le_one
    (fun d j ↦ sub_le_self 1 (mul_nonneg ((ht d).nonneg j) (sub_nonneg.mpr hG.falseNeg_le_one)))
    hq0 hε0 hε hx ht d i
  simp only [mul_one, one_mul] at h1
  have h2 := mul_geomQuadSum_le hρ0 d.1
  have h3 : (1 / 2) * (ρ * ε) ^ 2 * geomQuadSum (1 + ρ) d.1 =
      ((1 / 2) * ρ * ε ^ 2) * (ρ * geomQuadSum (1 + ρ) d.1) := by ring
  have h4 : ((1 / 2) * ρ * ε ^ 2) * ((1 + ρ) ^ d.1 * ((1 + ρ) ^ d.1 - 1)) =
      (1 / 2) * ρ * ε ^ 2 * (1 + ρ) ^ d.1 * ((1 + ρ) ^ d.1 - 1) := by ring
  exact h1.trans (h3.le.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq h4))

private lemma objective_diff_le_of_traj_diff_le {traj₁ traj₂ : Fin (D + 1) → Fin n → ℝ} {B : ℝ}
    (hD : 0 < D) (hn : 0 < n)
    (h : ∀ (d : Fin D) (i : Fin n), traj₁ d.succ i - traj₂ d.succ i ≤ B) :
    expectedInfectionObjective traj₁ - expectedInfectionObjective traj₂ ≤ B := by
  rw [expectedInfectionObjective_def, expectedInfectionObjective_def, ← mul_sub]
  have hDn_pos : (0 : ℝ) < (D : ℝ) * (n : ℝ) := mul_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hn)
  rw [one_div, inv_mul_le_iff₀ hDn_pos]
  have hsum : (∑ d : Fin D, ∑ i : Fin n, traj₁ d.succ i) -
      (∑ d : Fin D, ∑ i : Fin n, traj₂ d.succ i) =
      ∑ d : Fin D, ∑ i : Fin n, (traj₁ d.succ i - traj₂ d.succ i) := by
    simp only [Finset.sum_sub_distrib]
  rw [hsum]
  exact (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun i _ ↦ h d i).trans_eq
    (by simp [mul_assoc])

/-- **Multi-day quadratic objective error bound**: for `0 < D`, `0 < n`, row exposure
`≤ ρ ∈ [0, 1]`, and initial risk `q0 i ≤ ε`, `linearScheduledObjective - scheduledObjective` is at
most `(1 / 2) * ρ * ε^2 * (1 + ρ)^D * ((1 + ρ)^D - 1)`. -/
theorem linearScheduledObjective_sub_scheduledObjective_le {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} {ρ ε : ℝ} (hD : 0 < D) (hn : 0 < n) (hG : G.IsProbBounded)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ ρ)
    (hq0 : IsUnitVec q0) (hε0 : 0 ≤ ε) (hε : ∀ i, q0 i ≤ ε)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) :
    linearScheduledObjective G q0 x t - scheduledObjective G q0 x t ≤
      (1 / 2) * ρ * ε ^ 2 * (1 + ρ) ^ D * ((1 + ρ) ^ D - 1) := by
  rw [linearScheduledObjective_def, scheduledObjective_def]
  refine objective_diff_le_of_traj_diff_le hD hn fun d i ↦ ?_
  have hpow_le : (1 + ρ) ^ d.succ.1 ≤ (1 + ρ) ^ D := pow_le_pow_right₀ (by linarith) d.2
  have hprod_le := mul_le_mul hpow_le (sub_le_sub_right hpow_le 1)
    (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by positivity)
  exact (linearScheduledTrajectory_sub_scheduledTrajectory_le
    hG hρ0 hρ1 hρ hq0 hε0 hε hx ht d.succ i).trans <| by
      calc (1 / 2) * ρ * ε ^ 2 * (1 + ρ) ^ d.succ.1 * ((1 + ρ) ^ d.succ.1 - 1)
          = ((1 / 2) * ρ * ε ^ 2) * ((1 + ρ) ^ d.succ.1 * ((1 + ρ) ^ d.succ.1 - 1)) := by ring
        _ ≤ ((1 / 2) * ρ * ε ^ 2) * ((1 + ρ) ^ D * ((1 + ρ) ^ D - 1)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (1 / 2) * ρ * ε ^ 2 * (1 + ρ) ^ D * ((1 + ρ) ^ D - 1) := by ring

/-- **Model 1 optimal-value quadratic error bound**: under `∑_{j ≠ i} p_{ij} β_i ≤ ρ ∈ [0, 1]` and
`P.initRisk i ≤ ε`, `linearModel1OptVal - model1OptVal` is at most
`(1 / 2) * ρ * ε^2 * (1 + ρ)^D * ((1 + ρ)^D - 1)`. -/
theorem linearModel1OptVal_sub_model1OptVal_le (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    {ρ ε : ℝ} (hD : 0 < D) (hn : 0 < n) (hG : P.graph.IsProbBounded)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, P.graph.contactProb i j * P.graph.transProb i ≤ ρ)
    (hq0 : IsUnitVec P.initRisk) (hε0 : 0 ≤ ε) (hε : ∀ i, P.initRisk i ≤ ε)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    linearModel1OptVal P testCap - model1OptVal P testCap ≤
      (1 / 2) * ρ * ε ^ 2 * (1 + ρ) ^ D * ((1 + ρ) ^ D - 1) := by
  obtain ⟨⟨xt, hxt, heq⟩, _⟩ := model1OptVal_mem_and_le P testCap hfeas
  have hlin_le := (linearModel1OptVal_mem_and_le P testCap hfeas).2 xt hxt
  have herr := linearScheduledObjective_sub_scheduledObjective_le hD hn hG hρ0 hρ1 hρ hq0 hε0 hε
    hxt.1.isUnitVec hxt.2.1.isUnitVec
  rw [← linearModel1Objective_apply, ← model1Objective_apply, heq] at herr; linarith

/-- **Model 2 optimal-value quadratic error bound**: under `∑_{j ≠ i} p_{ij} β_i ≤ ρ ∈ [0, 1]`,
`prTest ∈ [0, 1]`, and `P.initRisk i ≤ ε`, `linearModel2OptVal - model2OptVal` is at most
`(1 / 2) * ρ * ε^2 * (1 + ρ)^D * ((1 + ρ)^D - 1)`. -/
theorem linearModel2OptVal_sub_model2OptVal_le (P : SchedulingProblem D n) {prTest ρ ε : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (hG : P.graph.IsProbBounded)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, P.graph.contactProb i j * P.graph.transProb i ≤ ρ)
    (hq0 : IsUnitVec P.initRisk) (hε0 : 0 ≤ ε) (hε : ∀ i, P.initRisk i ≤ ε)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    linearModel2OptVal P prTest - model2OptVal P prTest ≤
      (1 / 2) * ρ * ε ^ 2 * (1 + ρ) ^ D * ((1 + ρ) ^ D - 1) := by
  obtain ⟨⟨x, hx, heq⟩, _⟩ := model2OptVal_mem_and_le P prTest hfeas
  have hlin_le := (linearModel2OptVal_mem_and_le P prTest hfeas).2 x hx
  have herr : linearScheduledObjective P.graph P.initRisk x (fun _ _ ↦ prTest) -
      scheduledObjective P.graph P.initRisk x (fun _ _ ↦ prTest) ≤
      (1 / 2) * ρ * ε ^ 2 * (1 + ρ) ^ D * ((1 + ρ) ^ D - 1) :=
    linearScheduledObjective_sub_scheduledObjective_le hD hn hG hρ0 hρ1 hρ hq0 hε0 hε
      hx.isUnitVec (fun _ _ ↦ ⟨hp0, hp1⟩)
  rw [← linearRandomObjective_eq_linearScheduledObjective, ← randomObjective_eq_scheduledObjective,
    ← linearModel2Objective_apply, ← model2Objective_apply, heq] at herr
  linarith

/-- **Horizon-uniform quadratic objective error bound under random-testing damping**: when
`u = 1 - prTest * (1 - G.falseNeg)` satisfies `u * (1 + ρ) < 1`, the linearization error of
`linearRandomObjective` is uniformly bounded across all horizons `D > 0` by
`(ρ * u * ε)^2 / (2 * (1 - u * (1 + ρ)))`. -/
theorem linearRandomObjective_sub_randomObjective_le_of_damped {G : WorkplaceGraph n}
    {q0 : Fin n → ℝ} {x : Fin D → Fin n → ℝ} {prTest ρ ε : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (hG : G.IsProbBounded)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ ρ)
    (hdamp : (1 - prTest * (1 - G.falseNeg)) * (1 + ρ) < 1)
    (hq0 : IsUnitVec q0) (hε0 : 0 ≤ ε) (hε : ∀ i, q0 i ≤ ε) (hx : ∀ d, IsUnitVec (x d)) :
    let u := 1 - prTest * (1 - G.falseNeg)
    linearRandomObjective G q0 x prTest - randomObjective G q0 x prTest ≤
      (ρ * u * ε) ^ 2 / (2 * (1 - u * (1 + ρ))) := by
  dsimp only; set u := 1 - prTest * (1 - G.falseNeg)
  have hu0 : 0 ≤ u := retention_nonneg hG.falseNeg_nonneg hG.falseNeg_le_one hp1
  have hγ0 : 0 ≤ u * (1 + ρ) := mul_nonneg hu0 (by linarith)
  have hden : 0 < 1 - u * (1 + ρ) := sub_pos.mpr hdamp
  rw [linearRandomObjective_eq_linearScheduledObjective, randomObjective_eq_scheduledObjective,
    linearScheduledObjective_def, scheduledObjective_def]
  refine objective_diff_le_of_traj_diff_le hD hn fun d i ↦ ?_
  have hstep := linearScheduledTrajectory_sub_scheduledTrajectory_le_geomQuadSum (u := u)
    hG hρ0 hρ1 hρ hu0 (fun _ _ ↦ le_rfl) hq0 hε0 hε hx (fun _ _ ↦ ⟨hp0, hp1⟩) d.succ i
  have hgeom := geomQuadSum_le_inv_one_sub hγ0 hdamp d.succ.1
  calc linearScheduledTrajectory G q0 x (fun _ _ ↦ prTest) d.succ i -
        scheduledTrajectory G q0 x (fun _ _ ↦ prTest) d.succ i
      ≤ (1 / 2) * (ρ * u * ε) ^ 2 * geomQuadSum (u * (1 + ρ)) d.succ.1 := hstep
    _ ≤ (1 / 2) * (ρ * u * ε) ^ 2 * (1 / (1 - u * (1 + ρ))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (ρ * u * ε) ^ 2 / (2 * (1 - u * (1 + ρ))) := by field_simp [hden.ne']

end ErrorPropagation

/-- Initial Monday infection risk `weekendRisk ((1 / 7) * (300 / 100000))` from Section 5.1
(`7`-day incidence `300 / 100000` over a `2`-day weekend). -/
noncomputable def baseCaseInitBound : ℝ := weekendRisk ((1 / 7) * (300 / 100000))
/-- Definitional expansion of `baseCaseInitBound`. -/
theorem baseCaseInitBound_def :
    baseCaseInitBound = weekendRisk ((1 / 7) * (300 / 100000)) := rfl

/-- Exact rational evaluation `baseCaseInitBound = 41991 / 49000000`. -/
theorem baseCaseInitBound_eq_rat : baseCaseInitBound = 41991 / 49000000 := by
  rw [baseCaseInitBound_def, weekendRisk_def]; norm_num

/-- **Section 5.1 five-day Base Case precision (schedule-independent)**: on any `5`-day horizon
(`D = 5`) and `n > 0` employees (including `n = 20`) with `q0 i ≤ baseCaseInitBound`, for arbitrary
presence and testing schedules `x, t`, the linearization error is `< 7 * 10^(-9)` whenever row
exposure satisfies `ρ ≤ 1 / 20`, and `< 3 * 10^(-7)` whenever `ρ ≤ 1 / 5`. -/
theorem linearScheduledObjective_sub_scheduledObjective_lt_baseCase {n : ℕ} {G : WorkplaceGraph n}
    {q0 : Fin n → ℝ} {x t : Fin 5 → Fin n → ℝ} (hn : 0 < n) (hG : G.IsProbBounded)
    (hq0 : IsUnitVec q0) (hq0_le : ∀ i, q0 i ≤ baseCaseInitBound)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) :
    ((∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ 1 / 20) →
      linearScheduledObjective G q0 x t - scheduledObjective G q0 x t < 7 * 10 ^ (-9 : ℤ)) ∧
    ((∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ 1 / 5) →
      linearScheduledObjective G q0 x t - scheduledObjective G q0 x t < 3 * 10 ^ (-7 : ℤ)) := by
  have hε0 : 0 ≤ baseCaseInitBound := by rw [baseCaseInitBound_eq_rat]; norm_num
  refine ⟨fun hρ20 ↦ ?_, fun hρ5 ↦ ?_⟩
  · refine (linearScheduledObjective_sub_scheduledObjective_le (by decide) hn hG
      (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num) hρ20 hq0 hε0 hq0_le hx ht).trans_lt ?_
    rw [baseCaseInitBound_eq_rat]; norm_num
  · refine (linearScheduledObjective_sub_scheduledObjective_le (by decide) hn hG
      (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num) hρ5 hq0 hε0 hq0_le hx ht).trans_lt ?_
    rw [baseCaseInitBound_eq_rat]; norm_num

/-- **Section 5.1 Base Case precision under random testing (`FN = 1/5`, `prTest = 2/5`)**: across
every positive horizon `D > 0` and organization size `n > 0` (including `D = 5, n = 20`) with
`q0 i ≤ baseCaseInitBound` and row exposure `∑_{j ≠ i} p_{ij} β_i ≤ 1 / 10`, the linearization
error `linearRandomObjective - randomObjective` is strictly below `7 * 10^(-9)`. -/
theorem linearRandomObjective_sub_randomObjective_lt_baseCase {D n : ℕ} {G : WorkplaceGraph n}
    {q0 : Fin n → ℝ} {x : Fin D → Fin n → ℝ} (hD : 0 < D) (hn : 0 < n) (hG : G.IsProbBounded)
    (hfn : G.falseNeg = 1 / 5)
    (hρ : ∀ i, ∑ j ∈ Finset.univ.erase i, G.contactProb i j * G.transProb i ≤ 1 / 10)
    (hq0 : IsUnitVec q0) (hq0_le : ∀ i, q0 i ≤ baseCaseInitBound) (hx : ∀ d, IsUnitVec (x d)) :
    linearRandomObjective G q0 x (2 / 5) - randomObjective G q0 x (2 / 5) <
      7 * 10 ^ (-9 : ℤ) := by
  have hε0 : 0 ≤ baseCaseInitBound := by rw [baseCaseInitBound_eq_rat]; norm_num
  have hdamp : (1 - (2 / 5 : ℝ) * (1 - G.falseNeg)) * (1 + 1 / 10) < 1 := by rw [hfn]; norm_num
  have hbound := linearRandomObjective_sub_randomObjective_le_of_damped hD hn
    (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) hG (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num) hρ hdamp hq0 hε0 hq0_le hx
  dsimp only at hbound; refine hbound.trans_lt ?_; rw [hfn, baseCaseInitBound_eq_rat]; norm_num

/-- Every row of `erratum1Graph` has total contact-transmission exposure at most `1 / 20`. -/
theorem erratum1Graph_rowExposure_le :
    ∀ i, ∑ j ∈ Finset.univ.erase i, erratum1Graph.contactProb i j * erratum1Graph.transProb i ≤
      1 / 20 := by
  intro i
  match i with
  | 0 =>
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
    norm_num [erratum1Graph_contactProb]
  | 1 =>
    rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
    norm_num [erratum1Graph_contactProb]

/-- `erratum1Graph` satisfies the uniform row-subunit exposure condition `IsRowSubunit`. -/
theorem erratum1Graph_isRowSubunit : IsRowSubunit erratum1Graph :=
  isRowSubunit_iff.mpr fun i ↦ (erratum1Graph_rowExposure_le i).trans (by norm_num)

/-- Unconditional non-degenerate joint-hypothesis witness verifying that `erratum1Graph` and
`twoDayProblem` jointly satisfy `WorkplaceGraph.IsAdmissible`, `IsRowSubunit`, the Section 5.1
initial-risk bound `baseCaseInitBound`, the `< 7 * 10^(-9)` Base Case linearization error
bounds under both scheduled and random testing, and the Model 1 / Model 2 optimal-value
upper-envelope dominance inequalities. -/
theorem erratum1Graph_linearRelaxation_witness :
    erratum1Graph.IsAdmissible ∧
    IsRowSubunit erratum1Graph ∧
    (∀ i, scaledInitRisk erratum1Graph i ≤ baseCaseInitBound) ∧
    (linearScheduledObjective erratum1Graph (scaledInitRisk erratum1Graph)
        (1 : Fin 5 → Fin 2 → ℝ) (0 : Fin 5 → Fin 2 → ℝ) -
      scheduledObjective erratum1Graph (scaledInitRisk erratum1Graph)
        (1 : Fin 5 → Fin 2 → ℝ) (0 : Fin 5 → Fin 2 → ℝ) < 7 * 10 ^ (-9 : ℤ)) ∧
    (linearRandomObjective erratum1Graph (scaledInitRisk erratum1Graph)
        (1 : Fin 5 → Fin 2 → ℝ) (2 / 5) -
      randomObjective erratum1Graph (scaledInitRisk erratum1Graph)
        (1 : Fin 5 → Fin 2 → ℝ) (2 / 5) < 7 * 10 ^ (-9 : ℤ)) ∧
    (model1OptVal twoDayProblem (fun _ ↦ 1) ≤ linearModel1OptVal twoDayProblem (fun _ ↦ 1) ∧
      model2OptVal twoDayProblem (1 / 2) ≤ linearModel2OptVal twoDayProblem (1 / 2)) := by
  have hG : erratum1Graph.IsProbBounded := erratum1Graph_isAdmissible.isProbBounded
  have hq0 : IsUnitVec (scaledInitRisk erratum1Graph) := isUnitVec_scaledInitRisk hG
  have hq0_le : ∀ i, scaledInitRisk erratum1Graph i ≤ baseCaseInitBound := fun i ↦ by
    rw [scaledInitRisk_apply, baseCaseInitBound_eq_rat]; norm_num
  have h1_mem : (1 : Fin 2 → Fin 2 → ℝ) ∈ model2FeasibleSet twoDayProblem := by
    rw [mem_model2FeasibleSet, isModel2Feasible_iff, twoDayProblem_def,
      SchedulingProblem.isFeasiblePresence_iff]
    refine ⟨isBinarySchedule_one 2 2, ?_, ?_, fun _ ↦ by norm_num [Fin.sum_univ_two]⟩
    · intro r hr; simp only [SchedulingProblem.ofScaledInit_tasks, List.mem_singleton] at hr
      subst hr; intro d; norm_num [Fin.sum_univ_two]
    · intro l hl; simp only [SchedulingProblem.ofScaledInit_rooms, List.mem_singleton] at hl
      subst hl; intro d; norm_num [Fin.sum_univ_two]
  have hfeas : (model2FeasibleSet twoDayProblem).Nonempty := ⟨1, h1_mem⟩
  refine ⟨erratum1Graph_isAdmissible, erratum1Graph_isRowSubunit, hq0_le,
    (linearScheduledObjective_sub_scheduledObjective_lt_baseCase (by decide) hG hq0 hq0_le
      (fun _ ↦ isUnitVec_one 2) (fun _ ↦ isUnitVec_zero 2)).1 erratum1Graph_rowExposure_le,
    linearRandomObjective_sub_randomObjective_lt_baseCase (by decide) (by decide) hG
      erratum1Graph_falseNeg (fun i ↦ (erratum1Graph_rowExposure_le i).trans (by norm_num))
      hq0 hq0_le (fun _ ↦ isUnitVec_one 2),
    ⟨model1OptVal_le_linearModel1OptVal twoDayProblem (fun _ ↦ 1) hG
        erratum1Graph_isRowSubunit hq0 hfeas,
      model2OptVal_le_linearModel2OptVal twoDayProblem (by norm_num) (by norm_num) hG
        erratum1Graph_isRowSubunit hq0 hfeas⟩⟩

end Papers.arxiv_2301_03382
