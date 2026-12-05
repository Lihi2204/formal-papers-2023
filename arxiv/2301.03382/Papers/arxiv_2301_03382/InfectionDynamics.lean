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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infection Probability Dynamics and Multi-Day Trajectories

This module formalizes the graph-based workplace infection probability dynamics, multi-day
trajectories, expected infection objective, and statement discrepancy analysis for remote-work
contact updates for Mansoor Davoodi, Ana Batista, Abhishek Senapati, and Justin M. Calabrese,
*Personnel Scheduling and Testing Strategy during Pandemics: The case of COVID-19*
(`arXiv:2301.03382v1`). The order-concave operator theory on `[0, 1]^n` and arbitrary-weight
T-transform inequality were moved to `Papers.arxiv_2301_03382.OrderConcave`.

## Main declarations

- **Workplace contact network carrier and probability bounds**:
  - `Papers.arxiv_2301_03382.WorkplaceGraph`,
    `Papers.arxiv_2301_03382.WorkplaceGraph.IsAdmissible`,
    `Papers.arxiv_2301_03382.WorkplaceGraph.IsProbBounded`,
    `Papers.arxiv_2301_03382.IsUnitVec`.
- **Initial infection probability formulations**:
  - `Papers.arxiv_2301_03382.uniformInitRisk`, `Papers.arxiv_2301_03382.scaledInitRisk`,
    `Papers.arxiv_2301_03382.weekendRisk`, `Papers.arxiv_2301_03382.vaccinatedRate`,
    together with `[0, 1]` invariance and strict `< 1` bounds.
- **Morning testing updates**:
  - `Papers.arxiv_2301_03382.applyTestScalar`, `Papers.arxiv_2301_03382.applyScheduledTest`,
    `Papers.arxiv_2301_03382.applyRandomTest`,
    `Papers.arxiv_2301_03382.applyRandomTest_eq_applyScheduledTest`, monotonicity in infection
    probability and false-negative rate, and antitonicity in testing rate.
- **Pairwise and workplace contact updates and remote-presence discrepancy**:
  - `Papers.arxiv_2301_03382.pairwiseContactRisk`,
    `Papers.arxiv_2301_03382.contactGraphUpdate`,
    `Papers.arxiv_2301_03382.literalDisplayedContactUpdate`,
    `Papers.arxiv_2301_03382.erratum1Graph`,
    `Papers.arxiv_2301_03382.erratum1Graph_isAdmissible`,
    `Papers.arxiv_2301_03382.erratum1_literal_contact_infects_remote`,
    `Papers.arxiv_2301_03382.erratum1_home_test_strict_reduction`.
- **Multi-day trajectories and expected infection objective**:
  - `Papers.arxiv_2301_03382.scheduledUpdateStep`,
    `Papers.arxiv_2301_03382.randomUpdateStep`,
    `Papers.arxiv_2301_03382.scheduledTrajectory`,
    `Papers.arxiv_2301_03382.randomTrajectory`,
    `Papers.arxiv_2301_03382.expectedInfectionObjective`,
    `Papers.arxiv_2301_03382.scheduledObjective`,
    `Papers.arxiv_2301_03382.randomObjective`, `[0, 1]` and strict `< 1` bounds, and parameter
    monotonicity and antitonicity theorems.

See `Papers.arxiv_2301_03382.OrderConcave` for `IsOrderConcaveMap`,
`IsOrderConcaveMap.tTransform_le`, and order-concavity of the contact, step, and trajectory
operators.

## Source correspondence

- `template.tex`:
  - Section 3 (, lines 248–292): `WorkplaceGraph`, `WorkplaceGraph.IsAdmissible`,
    `uniformInitRisk`.
  - Subsection 3.1:
    -  (Eq. 1): `expectedInfectionObjective`, `scheduledObjective`,
      `randomObjective`.
    -  (Eq. 2): `applyTestScalar`, `applyScheduledTest`.
    -  (Eq. 3): `applyRandomTest`,
      `applyRandomTest_eq_applyScheduledTest`.
    - Line 324 (Eq. 4) &  (Eq. 5): `pairwiseContactRisk`,
      `contactGraphUpdate`, `literalDisplayedContactUpdate`.
    -  (Eq. 6) &  (Eq. 7): `scheduledUpdateStep`,
      `randomUpdateStep`, `scheduledTrajectory`, `randomTrajectory`.
  - Subsection 3.2 (, , lines 378 & 403): `scaledInitRisk`.
  - Section 5 (, ,
    , lines 494–496 & 564): `weekendRisk`, `vaccinatedRate`,
    `erratum1_home_test_strict_reduction`.

## Formalization Notes

- **Presence gating in  and home testing in Section 3.1**:
  In `arXiv:2301.03382v1`, the prose preceding Eq. (4) conditions workplace contact transmission on
  employee $i$ attending the workplace ($x_i^d = 1$), and line 334 states that working from home is
  free of workplace contact risk. However, the displayed product in
  (line 330) writes $1 - p_{ij} \beta_i x_j^d PI_j^{\prime d}$ without the factor $x_i^d$, which
  strictly increases a remote employee's infection probability whenever an on-site colleague has
  nonzero contact and infection risk (`erratum1_literal_contact_infects_remote`). Conversely, the
  informal shorthand $PI_i^d = PI_i^{d-1}$ when $x_i^d = 0$ on line 334 omits morning testing prior
  to staying home, whereas Table 2 (, line 564) explicitly uses
  home testing (`x_i^d = 0, t_i^d = 1`) to reduce Monday risk
  (`erratum1_home_test_strict_reduction`). Gating contacts by $x_i^d x_j^d$ in
  `contactGraphUpdate` after morning testing reconciles both.
-/

@[expose] public section

namespace Papers.arxiv_2301_03382

private lemma unit_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

/-! ### 1. Workplace contact network carrier and admissibility -/

/-- Weighted workplace contact network on `n` employees with pairwise contact probabilities
`contactProb`, per-contact susceptibility rates `transProb`, test false-negative probability
`falseNeg`, and neighborhood background infection risk `bgRisk`. -/
@[ext]
structure WorkplaceGraph (n : ℕ) where
  /-- Probability `p_{ij}` of contact between employees `i` and `j` when both work on-site. -/
  contactProb : Fin n → Fin n → ℝ
  /-- Per-contact infection susceptibility `β_i` of employee `i`. -/
  transProb : Fin n → ℝ
  /-- False-negative probability `FN` of a diagnostic test. -/
  falseNeg : ℝ
  /-- Background neighborhood infection risk `br`. -/
  bgRisk : ℝ

section GraphProps

variable {n : ℕ}

/-- Full admissibility of a workplace contact network: all probabilities lie in `[0, 1]`, self-loops
have zero contact probability, and pairwise contact probabilities are symmetric. -/
def WorkplaceGraph.IsAdmissible (G : WorkplaceGraph n) : Prop :=
  (∀ i j, 0 ≤ G.contactProb i j ∧ G.contactProb i j ≤ 1) ∧
  (∀ i, G.contactProb i i = 0) ∧
  (∀ i j, G.contactProb i j = G.contactProb j i) ∧
  (∀ i, 0 ≤ G.transProb i ∧ G.transProb i ≤ 1) ∧
  (0 ≤ G.falseNeg ∧ G.falseNeg ≤ 1) ∧
  (0 ≤ G.bgRisk ∧ G.bgRisk ≤ 1)

/-- Definitional expansion of `WorkplaceGraph.IsAdmissible`. -/
theorem WorkplaceGraph.isAdmissible_def (G : WorkplaceGraph n) :
    G.IsAdmissible =
      ((∀ i j, 0 ≤ G.contactProb i j ∧ G.contactProb i j ≤ 1) ∧
        (∀ i, G.contactProb i i = 0) ∧ (∀ i j, G.contactProb i j = G.contactProb j i) ∧
        (∀ i, 0 ≤ G.transProb i ∧ G.transProb i ≤ 1) ∧
        (0 ≤ G.falseNeg ∧ G.falseNeg ≤ 1) ∧ (0 ≤ G.bgRisk ∧ G.bgRisk ≤ 1)) := rfl

@[simp, grind =]
theorem WorkplaceGraph.isAdmissible_iff {G : WorkplaceGraph n} :
    G.IsAdmissible ↔
      (∀ i j, 0 ≤ G.contactProb i j ∧ G.contactProb i j ≤ 1) ∧
        (∀ i, G.contactProb i i = 0) ∧ (∀ i j, G.contactProb i j = G.contactProb j i) ∧
        (∀ i, 0 ≤ G.transProb i ∧ G.transProb i ≤ 1) ∧
        (0 ≤ G.falseNeg ∧ G.falseNeg ≤ 1) ∧ (0 ≤ G.bgRisk ∧ G.bgRisk ≤ 1) := Iff.rfl

/-- Probability-range admissibility of a workplace graph: all contact, transmission, false-negative,
and background probabilities lie in `[0, 1]` (without requiring symmetry or zero diagonal). -/
def WorkplaceGraph.IsProbBounded (G : WorkplaceGraph n) : Prop :=
  (∀ i j, 0 ≤ G.contactProb i j ∧ G.contactProb i j ≤ 1) ∧
  (∀ i, 0 ≤ G.transProb i ∧ G.transProb i ≤ 1) ∧
  (0 ≤ G.falseNeg ∧ G.falseNeg ≤ 1) ∧
  (0 ≤ G.bgRisk ∧ G.bgRisk ≤ 1)

/-- Definitional expansion of `WorkplaceGraph.IsProbBounded`. -/
theorem WorkplaceGraph.isProbBounded_def (G : WorkplaceGraph n) :
    G.IsProbBounded =
      ((∀ i j, 0 ≤ G.contactProb i j ∧ G.contactProb i j ≤ 1) ∧
        (∀ i, 0 ≤ G.transProb i ∧ G.transProb i ≤ 1) ∧
        (0 ≤ G.falseNeg ∧ G.falseNeg ≤ 1) ∧ (0 ≤ G.bgRisk ∧ G.bgRisk ≤ 1)) := rfl

@[simp, grind =]
theorem WorkplaceGraph.isProbBounded_iff {G : WorkplaceGraph n} :
    G.IsProbBounded ↔
      (∀ i j, 0 ≤ G.contactProb i j ∧ G.contactProb i j ≤ 1) ∧
        (∀ i, 0 ≤ G.transProb i ∧ G.transProb i ≤ 1) ∧
        (0 ≤ G.falseNeg ∧ G.falseNeg ≤ 1) ∧ (0 ≤ G.bgRisk ∧ G.bgRisk ≤ 1) := Iff.rfl

/-- Every admissible workplace contact network has all parameters bounded in `[0, 1]`. -/
theorem WorkplaceGraph.IsAdmissible.isProbBounded {G : WorkplaceGraph n} (hG : G.IsAdmissible) :
    G.IsProbBounded := ⟨hG.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2⟩

/-- Nonnegativity of pairwise contact probabilities in a probability-bounded workplace graph. -/
theorem WorkplaceGraph.IsProbBounded.contactProb_nonneg {G : WorkplaceGraph n}
    (hG : G.IsProbBounded) (i j : Fin n) : 0 ≤ G.contactProb i j := (hG.1 i j).1
/-- Upper bound `≤ 1` on pairwise contact probabilities in a probability-bounded workplace graph. -/
theorem WorkplaceGraph.IsProbBounded.contactProb_le_one {G : WorkplaceGraph n}
    (hG : G.IsProbBounded) (i j : Fin n) : G.contactProb i j ≤ 1 := (hG.1 i j).2
/-- Nonnegativity of per-contact transmission probabilities in a probability-bounded graph. -/
theorem WorkplaceGraph.IsProbBounded.transProb_nonneg {G : WorkplaceGraph n}
    (hG : G.IsProbBounded) (i : Fin n) : 0 ≤ G.transProb i := (hG.2.1 i).1
/-- Upper bound `≤ 1` on per-contact transmission probabilities in a probability-bounded graph. -/
theorem WorkplaceGraph.IsProbBounded.transProb_le_one {G : WorkplaceGraph n}
    (hG : G.IsProbBounded) (i : Fin n) : G.transProb i ≤ 1 := (hG.2.1 i).2
/-- Nonnegativity of the test false-negative rate in a probability-bounded workplace graph. -/
theorem WorkplaceGraph.IsProbBounded.falseNeg_nonneg {G : WorkplaceGraph n}
    (hG : G.IsProbBounded) : 0 ≤ G.falseNeg := hG.2.2.1.1
/-- Upper bound `≤ 1` on the test false-negative rate in a probability-bounded workplace graph. -/
theorem WorkplaceGraph.IsProbBounded.falseNeg_le_one {G : WorkplaceGraph n}
    (hG : G.IsProbBounded) : G.falseNeg ≤ 1 := hG.2.2.1.2
/-- Nonnegativity of the background infection risk in a probability-bounded workplace graph. -/
theorem WorkplaceGraph.IsProbBounded.bgRisk_nonneg {G : WorkplaceGraph n}
    (hG : G.IsProbBounded) : 0 ≤ G.bgRisk := hG.2.2.2.1
/-- Upper bound `≤ 1` on the background infection risk in a probability-bounded workplace graph. -/
theorem WorkplaceGraph.IsProbBounded.bgRisk_le_one {G : WorkplaceGraph n}
    (hG : G.IsProbBounded) : G.bgRisk ≤ 1 := hG.2.2.2.2
/-- Zero self-contact probability for every employee in an admissible workplace graph. -/
theorem WorkplaceGraph.IsAdmissible.contactProb_diag {G : WorkplaceGraph n}
    (hG : G.IsAdmissible) (i : Fin n) : G.contactProb i i = 0 := hG.2.1 i
/-- Symmetry of pairwise contact probabilities in an admissible workplace graph. -/
theorem WorkplaceGraph.IsAdmissible.contactProb_symm {G : WorkplaceGraph n}
    (hG : G.IsAdmissible) (i j : Fin n) : G.contactProb i j = G.contactProb j i := hG.2.2.1 i j

/-- Membership of an `n`-vector `q : Fin n → ℝ` in the unit hypercube `[0, 1]^n`. -/
def IsUnitVec (q : Fin n → ℝ) : Prop := ∀ i, 0 ≤ q i ∧ q i ≤ 1
/-- Definitional expansion of `IsUnitVec`. -/
theorem isUnitVec_def (q : Fin n → ℝ) : IsUnitVec q = ∀ i, 0 ≤ q i ∧ q i ≤ 1 := rfl
@[simp, grind =] theorem isUnitVec_iff {q : Fin n → ℝ} :
    IsUnitVec q ↔ ∀ i, 0 ≤ q i ∧ q i ≤ 1 := Iff.rfl
/-- Coordinatewise nonnegativity of a unit-hypercube vector. -/
theorem IsUnitVec.nonneg {q : Fin n → ℝ} (hq : IsUnitVec q) (i : Fin n) : 0 ≤ q i := (hq i).1
/-- Coordinatewise upper bound `≤ 1` of a unit-hypercube vector. -/
theorem IsUnitVec.le_one {q : Fin n → ℝ} (hq : IsUnitVec q) (i : Fin n) : q i ≤ 1 := (hq i).2

/-- Scaling a vector in `[0, 1]^n` by `c ∈ [0, 1]` preserves `[0, 1]^n` membership. -/
theorem IsUnitVec.smul {q : Fin n → ℝ} {c : ℝ} (hq : IsUnitVec q) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsUnitVec (c • q) :=
  fun i ↦ ⟨mul_nonneg hc0 (hq.nonneg i), unit_mul_le_one hc1 (hq.nonneg i) (hq.le_one i)⟩

/-- Convex combinations of vectors in `[0, 1]^n` remain in `[0, 1]^n`. -/
theorem IsUnitVec.convex_comb {q₁ q₂ : Fin n → ℝ} {θ : ℝ} (hq₁ : IsUnitVec q₁) (hq₂ : IsUnitVec q₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : IsUnitVec ((1 - θ) • q₁ + θ • q₂) := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [hq₁.nonneg i, hq₂.nonneg i], by nlinarith [hq₁.le_one i, hq₂.le_one i]⟩

end GraphProps

/-- The zero vector in `Fin n → ℝ` lies in `[0, 1]^n`. -/
theorem isUnitVec_zero (n : ℕ) : IsUnitVec (0 : Fin n → ℝ) := fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The all-ones vector in `Fin n → ℝ` lies in `[0, 1]^n`. -/
theorem isUnitVec_one (n : ℕ) : IsUnitVec (1 : Fin n → ℝ) := fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-! ### 2. Initial infection probability formulations -/

/-- Uniform initial infection probability vector assigning background risk `br` to all employees. -/
def uniformInitRisk (n : ℕ) (br : ℝ) : Fin n → ℝ := fun _ ↦ br

/-- Definitional expansion of `uniformInitRisk`. -/
theorem uniformInitRisk_def (n : ℕ) (br : ℝ) : uniformInitRisk n br = fun _ ↦ br := rfl

@[simp, grind =]
theorem uniformInitRisk_apply (n : ℕ) (br : ℝ) (i : Fin n) : uniformInitRisk n br i = br := rfl

/-- `uniformInitRisk n br` lies in `[0, 1]^n` whenever `br ∈ [0, 1]`. -/
theorem isUnitVec_uniformInitRisk (n : ℕ) {br : ℝ} (h0 : 0 ≤ br) (h1 : br ≤ 1) :
    IsUnitVec (uniformInitRisk n br) := fun _ ↦ ⟨h0, h1⟩

/-- Every coordinate of `uniformInitRisk n br` is strictly below `1` when `br < 1`. -/
theorem uniformInitRisk_lt_one {n : ℕ} {br : ℝ} (h1 : br < 1) (i : Fin n) :
    uniformInitRisk n br i < 1 := h1

/-- Susceptibility-scaled initial infection probability vector `i ↦ β_i * br`. -/
def scaledInitRisk {n : ℕ} (G : WorkplaceGraph n) : Fin n → ℝ := fun i ↦ G.transProb i * G.bgRisk

/-- Definitional expansion of `scaledInitRisk`. -/
theorem scaledInitRisk_def {n : ℕ} (G : WorkplaceGraph n) :
    scaledInitRisk G = fun i ↦ G.transProb i * G.bgRisk := rfl

@[simp, grind =]
theorem scaledInitRisk_apply {n : ℕ} (G : WorkplaceGraph n) (i : Fin n) :
    scaledInitRisk G i = G.transProb i * G.bgRisk := rfl

/-- `scaledInitRisk G` lies in `[0, 1]^n` for every probability-bounded workplace graph `G`. -/
theorem isUnitVec_scaledInitRisk {n : ℕ} {G : WorkplaceGraph n} (hG : G.IsProbBounded) :
    IsUnitVec (scaledInitRisk G) :=
  fun i ↦ ⟨mul_nonneg (hG.transProb_nonneg i) hG.bgRisk_nonneg,
    unit_mul_le_one (hG.transProb_le_one i) hG.bgRisk_nonneg hG.bgRisk_le_one⟩

/-- Coordinate `i` of `scaledInitRisk G` is strictly less than `1` whenever `G` is probability-
bounded and either `G.transProb i < 1` or `G.bgRisk < 1`. -/
theorem scaledInitRisk_lt_one {n : ℕ} {G : WorkplaceGraph n} {i : Fin n} (hG : G.IsProbBounded)
    (h : G.transProb i < 1 ∨ G.bgRisk < 1) : scaledInitRisk G i < 1 := by
  simp only [scaledInitRisk_apply]
  rcases h with hti | hbr
  · exact (mul_le_of_le_one_right (hG.transProb_nonneg i) hG.bgRisk_le_one).trans_lt hti
  · exact (mul_le_of_le_one_left hG.bgRisk_nonneg (hG.transProb_le_one i)).trans_lt hbr

/-- Two-day cumulative weekend background risk `1 - (1 - br)^2`. -/
def weekendRisk (br : ℝ) : ℝ := 1 - (1 - br) ^ 2

/-- Definitional expansion of `weekendRisk`. -/
theorem weekendRisk_def (br : ℝ) : weekendRisk br = 1 - (1 - br) ^ 2 := rfl

/-- Factored algebraic form `weekendRisk br = br * (2 - br)`. -/
theorem weekendRisk_eq_mul_two_sub (br : ℝ) : weekendRisk br = br * (2 - br) := by
  rw [weekendRisk_def]; ring

@[simp, grind =] theorem weekendRisk_zero : weekendRisk 0 = 0 := by norm_num [weekendRisk_def]
@[simp, grind =] theorem weekendRisk_one : weekendRisk 1 = 1 := by norm_num [weekendRisk_def]

/-- For `br ∈ [0, 1]`, the two-day weekend risk `weekendRisk br` lies in `[0, 1]`. -/
theorem weekendRisk_mem_Icc {br : ℝ} (h0 : 0 ≤ br) (h1 : br ≤ 1) :
    weekendRisk br ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, weekendRisk_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- For `br ∈ [0, 1]`, the two-day weekend risk is at least the single-day risk `br`. -/
theorem le_weekendRisk {br : ℝ} (h0 : 0 ≤ br) (h1 : br ≤ 1) : br ≤ weekendRisk br := by
  rw [weekendRisk_def]; nlinarith

/-- Whenever `br < 1`, the two-day weekend risk satisfies `weekendRisk br < 1`. -/
theorem weekendRisk_lt_one {br : ℝ} (h1 : br < 1) : weekendRisk br < 1 := by
  rw [weekendRisk_def]; linarith [sq_pos_of_pos (sub_pos.mpr h1)]

/-- `weekendRisk` is monotone on `(-∞, 1]`. -/
theorem weekendRisk_mono {br₁ br₂ : ℝ} (h₁ : br₁ ≤ 1) (h₂ : br₂ ≤ 1) (hle : br₁ ≤ br₂) :
    weekendRisk br₁ ≤ weekendRisk br₂ := by
  rw [weekendRisk_def, weekendRisk_def]; nlinarith

/-- Effective per-contact transmission rate `(1 - imm) * β` for an employee with vaccine immunity
fraction `imm`. -/
def vaccinatedRate (β imm : ℝ) : ℝ := (1 - imm) * β

/-- Definitional expansion of `vaccinatedRate`. -/
theorem vaccinatedRate_def (β imm : ℝ) : vaccinatedRate β imm = (1 - imm) * β := rfl
@[simp, grind =] theorem vaccinatedRate_zero_imm (β : ℝ) : vaccinatedRate β 0 = β := by
  simp [vaccinatedRate_def]
@[simp, grind =] theorem vaccinatedRate_one_imm (β : ℝ) : vaccinatedRate β 1 = 0 := by
  simp [vaccinatedRate_def]

/-- `vaccinatedRate β imm` lies in `[0, 1]` whenever `β, imm ∈ [0, 1]`. -/
theorem vaccinatedRate_mem_Icc {β imm : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hi0 : 0 ≤ imm) (hi1 : imm ≤ 1) : vaccinatedRate β imm ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, vaccinatedRate_def]
  exact ⟨mul_nonneg (sub_nonneg.mpr hi1) hβ0, unit_mul_le_one (by linarith) hβ0 hβ1⟩

/-- Vaccine immunity `imm ≥ 0` does not increase a nonnegative transmission rate `β`. -/
theorem vaccinatedRate_le {β imm : ℝ} (hβ0 : 0 ≤ β) (hi0 : 0 ≤ imm) :
    vaccinatedRate β imm ≤ β := by rw [vaccinatedRate_def]; nlinarith

/-! ### 3. Step 1 — Morning testing update -/

/-- Scalar morning testing update mapping prior infection probability `p` under testing rate `τ`
and false-negative probability `fn` to `p * (1 - τ) + p * τ * fn`. -/
def applyTestScalar (fn τ p : ℝ) : ℝ := p * (1 - τ) + p * τ * fn

/-- Definitional expansion of `applyTestScalar`. -/
theorem applyTestScalar_def (fn τ p : ℝ) :
    applyTestScalar fn τ p = p * (1 - τ) + p * τ * fn := rfl

/-- Multiplicative damping factorization `applyTestScalar fn τ p = p * (1 - τ * (1 - fn))`. -/
theorem applyTestScalar_eq_mul_one_sub (fn τ p : ℝ) :
    applyTestScalar fn τ p = p * (1 - τ * (1 - fn)) := by rw [applyTestScalar_def]; ring

@[simp, grind =] theorem applyTestScalar_tau_zero (fn p : ℝ) : applyTestScalar fn 0 p = p := by
  rw [applyTestScalar_def]; ring
@[simp, grind =] theorem applyTestScalar_tau_one (fn p : ℝ) : applyTestScalar fn 1 p = p * fn := by
  rw [applyTestScalar_def]; ring
@[simp, grind =] theorem applyTestScalar_prob_zero (fn τ : ℝ) : applyTestScalar fn τ 0 = 0 := by
  rw [applyTestScalar_def]; ring
@[simp, grind =] theorem applyTestScalar_falseNeg_one (τ p : ℝ) : applyTestScalar 1 τ p = p := by
  rw [applyTestScalar_def]; ring

/-- `applyTestScalar fn τ p` is nonnegative for `fn ≥ 0`, `τ ∈ [0, 1]`, and `p ≥ 0`. -/
theorem applyTestScalar_nonneg {fn τ p : ℝ} (hfn0 : 0 ≤ fn) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hp0 : 0 ≤ p) : 0 ≤ applyTestScalar fn τ p := by
  rw [applyTestScalar_def]
  exact add_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hτ1)) (mul_nonneg (mul_nonneg hp0 hτ0) hfn0)

/-- Morning testing never increases infection probability when `fn ≤ 1`, `τ ≥ 0`, and `p ≥ 0`. -/
theorem applyTestScalar_le_self {fn τ p : ℝ} (hfn1 : fn ≤ 1) (hτ0 : 0 ≤ τ) (hp0 : 0 ≤ p) :
    applyTestScalar fn τ p ≤ p := by
  rw [applyTestScalar_eq_mul_one_sub]
  linarith [mul_nonneg hp0 (mul_nonneg hτ0 (sub_nonneg.mpr hfn1))]

/-- `applyTestScalar` maps `[0, 1]^3` into `[0, 1]`. -/
theorem applyTestScalar_mem_Icc {fn τ p : ℝ} (hfn : fn ∈ Set.Icc 0 1) (hτ : τ ∈ Set.Icc 0 1)
    (hp : p ∈ Set.Icc 0 1) : applyTestScalar fn τ p ∈ Set.Icc 0 1 :=
  ⟨applyTestScalar_nonneg hfn.1 hτ.1 hτ.2 hp.1,
    (applyTestScalar_le_self hfn.2 hτ.1 hp.1).trans hp.2⟩

/-- `applyTestScalar` preserves strict `< 1` bounds when `fn ≤ 1`, `τ ≥ 0`, and `0 ≤ p < 1`. -/
theorem applyTestScalar_lt_one {fn τ p : ℝ} (hfn1 : fn ≤ 1) (hτ0 : 0 ≤ τ) (hp0 : 0 ≤ p)
    (hp1 : p < 1) : applyTestScalar fn τ p < 1 :=
  (applyTestScalar_le_self hfn1 hτ0 hp0).trans_lt hp1

/-- Monotonicity of `applyTestScalar fn τ p` in the prior probability `p`. -/
theorem applyTestScalar_mono_prob {fn τ p₁ p₂ : ℝ} (hfn0 : 0 ≤ fn) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hp : p₁ ≤ p₂) : applyTestScalar fn τ p₁ ≤ applyTestScalar fn τ p₂ := by
  rw [applyTestScalar_eq_mul_one_sub, applyTestScalar_eq_mul_one_sub]
  exact mul_le_mul_of_nonneg_right hp (by linarith [mul_nonneg hτ0 hfn0])

/-- Monotonicity of `applyTestScalar fn τ p` in the false-negative probability `fn`. -/
theorem applyTestScalar_mono_falseNeg {fn₁ fn₂ τ p : ℝ} (hτ0 : 0 ≤ τ) (hp0 : 0 ≤ p)
    (hfn : fn₁ ≤ fn₂) : applyTestScalar fn₁ τ p ≤ applyTestScalar fn₂ τ p := by
  rw [applyTestScalar_def, applyTestScalar_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hfn (mul_nonneg hp0 hτ0)) _

/-- Antitonicity of `applyTestScalar fn τ p` in the testing rate `τ` for `fn ≤ 1` and `p ≥ 0`. -/
theorem applyTestScalar_anti_tau {fn τ₁ τ₂ p : ℝ} (hfn1 : fn ≤ 1) (hp0 : 0 ≤ p)
    (hτ : τ₁ ≤ τ₂) : applyTestScalar fn τ₂ p ≤ applyTestScalar fn τ₁ p := by
  rw [applyTestScalar_eq_mul_one_sub, applyTestScalar_eq_mul_one_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hτ (sub_nonneg.mpr hfn1)) 1) hp0

section TestVec

variable {n : ℕ}

/-- Vector morning testing update under employee-specific testing indicators `t : Fin n → ℝ`. -/
def applyScheduledTest (fn : ℝ) (t q : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ q i * (1 - t i) + q i * t i * fn
/-- Definitional expansion of `applyScheduledTest`. -/
theorem applyScheduledTest_def (fn : ℝ) (t q : Fin n → ℝ) :
    applyScheduledTest fn t q = fun i ↦ q i * (1 - t i) + q i * t i * fn := rfl
@[simp, grind =] theorem applyScheduledTest_apply (fn : ℝ) (t q : Fin n → ℝ) (i : Fin n) :
    applyScheduledTest fn t q i = q i * (1 - t i) + q i * t i * fn := rfl

/-- Coordinatewise bridge between `applyScheduledTest` and `applyTestScalar`. -/
theorem applyScheduledTest_eq_applyTestScalar (fn : ℝ) (t q : Fin n → ℝ) (i : Fin n) :
    applyScheduledTest fn t q i = applyTestScalar fn (t i) (q i) := rfl

/-- Uniform testing indicators act as scalar multiplication by `1 - τ * (1 - fn)`. -/
theorem applyScheduledTest_const_eq_smul (fn τ : ℝ) (q : Fin n → ℝ) :
    applyScheduledTest fn (fun _ ↦ τ) q = (1 - τ * (1 - fn)) • q := by
  ext i; simp only [applyScheduledTest_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Vector morning testing update under a uniform daily random testing probability `prTest`. -/
def applyRandomTest (fn prTest : ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (1 - prTest) * q i + prTest * q i * fn
/-- Definitional expansion of `applyRandomTest`. -/
theorem applyRandomTest_def (fn prTest : ℝ) (q : Fin n → ℝ) :
    applyRandomTest fn prTest q = fun i ↦ (1 - prTest) * q i + prTest * q i * fn := rfl
@[simp, grind =] theorem applyRandomTest_apply (fn prTest : ℝ) (q : Fin n → ℝ) (i : Fin n) :
    applyRandomTest fn prTest q i = (1 - prTest) * q i + prTest * q i * fn := rfl

/-- Coordinatewise bridge between `applyRandomTest` and `applyTestScalar`. -/
theorem applyRandomTest_eq_applyTestScalar (fn prTest : ℝ) (q : Fin n → ℝ) (i : Fin n) :
    applyRandomTest fn prTest q i = applyTestScalar fn prTest (q i) := by
  rw [applyRandomTest_apply, applyTestScalar_def]; ring

/-- Random testing with probability `prTest` coincides with scheduled testing at constant indicator
`fun _ ↦ prTest`. -/
theorem applyRandomTest_eq_applyScheduledTest (fn prTest : ℝ) (q : Fin n → ℝ) :
    applyRandomTest fn prTest q = applyScheduledTest fn (fun _ ↦ prTest) q := by
  ext i; simp only [applyRandomTest_apply, applyScheduledTest_apply]; ring

/-- Random testing acts on `q` by scalar multiplication by `1 - prTest * (1 - fn)`. -/
theorem applyRandomTest_eq_smul (fn prTest : ℝ) (q : Fin n → ℝ) :
    applyRandomTest fn prTest q = (1 - prTest * (1 - fn)) • q := by
  rw [applyRandomTest_eq_applyScheduledTest, applyScheduledTest_const_eq_smul]

/-- `applyScheduledTest` preserves `[0, 1]^n` when `fn ∈ [0, 1]` and `t, q ∈ [0, 1]^n`. -/
theorem isUnitVec_applyScheduledTest {fn : ℝ} {t q : Fin n → ℝ}
    (hfn0 : 0 ≤ fn) (hfn1 : fn ≤ 1) (ht : IsUnitVec t) (hq : IsUnitVec q) :
    IsUnitVec (applyScheduledTest fn t q) :=
  fun i ↦ applyTestScalar_mem_Icc ⟨hfn0, hfn1⟩ (ht i) (hq i)

/-- `applyRandomTest` preserves `[0, 1]^n` when `fn, prTest ∈ [0, 1]` and `q ∈ [0, 1]^n`. -/
theorem isUnitVec_applyRandomTest {fn prTest : ℝ} {q : Fin n → ℝ}
    (hfn0 : 0 ≤ fn) (hfn1 : fn ≤ 1) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (hq : IsUnitVec q) :
    IsUnitVec (applyRandomTest fn prTest q) := by
  rw [applyRandomTest_eq_applyScheduledTest]
  exact isUnitVec_applyScheduledTest hfn0 hfn1 (isUnitVec_uniformInitRisk n hp0 hp1) hq

/-- Joint monotonicity and antitonicity of `applyScheduledTest` in `(fn, t, q)`. -/
theorem applyScheduledTest_mono {fn₁ fn₂ : ℝ} {t₁ t₂ q₁ q₂ : Fin n → ℝ}
    (hfn₁0 : 0 ≤ fn₁) (hfn₂1 : fn₂ ≤ 1) (ht₁ : IsUnitVec t₁) (ht₂ : IsUnitVec t₂)
    (hq₁ : IsUnitVec q₁) (hfn : fn₁ ≤ fn₂) (ht : t₂ ≤ t₁) (hq : q₁ ≤ q₂) :
    applyScheduledTest fn₁ t₁ q₁ ≤ applyScheduledTest fn₂ t₂ q₂ := fun i ↦
  ((applyTestScalar_mono_falseNeg (ht₁.nonneg i) (hq₁.nonneg i) hfn).trans
    (applyTestScalar_anti_tau hfn₂1 (hq₁.nonneg i) (ht i))).trans
    (applyTestScalar_mono_prob (hfn₁0.trans hfn) (ht₂.nonneg i) (ht₂.le_one i) (hq i))

end TestVec

/-! ### 4. Step 2 — Pairwise and workplace contact graph updates and Erratum 1 -/

/-- Updated infection probability `1 - (1 - pi) * (1 - pij * βi * pj)` of on-site employee `i`
after a single potential workplace contact with on-site employee `j`. -/
def pairwiseContactRisk (pi pj pij βi : ℝ) : ℝ := 1 - (1 - pi) * (1 - pij * βi * pj)
/-- Definitional expansion of `pairwiseContactRisk`. -/
theorem pairwiseContactRisk_def (pi pj pij βi : ℝ) :
    pairwiseContactRisk pi pj pij βi = 1 - (1 - pi) * (1 - pij * βi * pj) := rfl
@[simp, grind =] theorem pairwiseContactRisk_zero_contact (pi pj βi : ℝ) :
    pairwiseContactRisk pi pj 0 βi = pi := by rw [pairwiseContactRisk_def]; ring
@[simp, grind =] theorem pairwiseContactRisk_zero_other (pi pij βi : ℝ) :
    pairwiseContactRisk pi 0 pij βi = pi := by rw [pairwiseContactRisk_def]; ring

/-- `pairwiseContactRisk` maps `[0, 1]^4` into `[0, 1]`. -/
theorem pairwiseContactRisk_mem_Icc {pi pj pij βi : ℝ}
    (hpi : pi ∈ Set.Icc 0 1) (hpj : pj ∈ Set.Icc 0 1)
    (hpij : pij ∈ Set.Icc 0 1) (hβi : βi ∈ Set.Icc 0 1) :
    pairwiseContactRisk pi pj pij βi ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, pairwiseContactRisk_def]
  have hw0 : 0 ≤ pij * βi * pj := mul_nonneg (mul_nonneg hpij.1 hβi.1) hpj.1
  have hw1 : pij * βi * pj ≤ 1 :=
    unit_mul_le_one (unit_mul_le_one hpij.2 hβi.1 hβi.2) hpj.1 hpj.2
  have hp0 : 0 ≤ (1 - pi) * (1 - pij * βi * pj) :=
    mul_nonneg (sub_nonneg.mpr hpi.2) (sub_nonneg.mpr hw1)
  have hp1 : (1 - pi) * (1 - pij * βi * pj) ≤ 1 - pi :=
    mul_le_of_le_one_right (sub_nonneg.mpr hpi.2) (sub_le_self 1 hw0)
  exact ⟨by linarith [hpi.1], by linarith⟩

/-- `pairwiseContactRisk pi pj pij βi` is at least `pi` when `pi ≤ 1` and `pij, βi, pj ≥ 0`. -/
theorem le_pairwiseContactRisk {pi pj pij βi : ℝ} (hpi1 : pi ≤ 1)
    (hpj0 : 0 ≤ pj) (hpij0 : 0 ≤ pij) (hβi0 : 0 ≤ βi) :
    pi ≤ pairwiseContactRisk pi pj pij βi := by
  rw [pairwiseContactRisk_def]
  have hw0 : 0 ≤ (1 - pi) * (pij * βi * pj) :=
    mul_nonneg (sub_nonneg.mpr hpi1) (mul_nonneg (mul_nonneg hpij0 hβi0) hpj0)
  linarith

section ContactUpdate

variable {n : ℕ}

/-- Presence-gated workplace contact update mapping post-test infection probabilities `q` and
on-site presence indicators `x` to end-of-day infection probabilities, gating each contact `(i, j)`
by the joint presence product `x i * x j`. -/
def contactGraphUpdate (G : WorkplaceGraph n) (x q : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 1 - (1 - q i) *
    ∏ j ∈ Finset.univ.erase i, (1 - G.contactProb i j * G.transProb i * x i * x j * q j)

/-- Definitional expansion of `contactGraphUpdate`. -/
theorem contactGraphUpdate_def (G : WorkplaceGraph n) (x q : Fin n → ℝ) :
    contactGraphUpdate G x q = fun i ↦ 1 - (1 - q i) *
      ∏ j ∈ Finset.univ.erase i, (1 - G.contactProb i j * G.transProb i * x i * x j * q j) := rfl

@[simp, grind =]
theorem contactGraphUpdate_apply (G : WorkplaceGraph n) (x q : Fin n → ℝ) (i : Fin n) :
    contactGraphUpdate G x q i = 1 - (1 - q i) *
      ∏ j ∈ Finset.univ.erase i, (1 - G.contactProb i j * G.transProb i * x i * x j * q j) := rfl

/-- Ungated formula literally displayed in Equation (5) of `arXiv:2301.03382v1`, omitting `x i`
inside the contact product. -/
def literalDisplayedContactUpdate (G : WorkplaceGraph n) (x q : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 1 - (1 - q i) *
    ∏ j ∈ Finset.univ.erase i, (1 - G.contactProb i j * G.transProb i * x j * q j)

/-- Definitional expansion of `literalDisplayedContactUpdate`. -/
theorem literalDisplayedContactUpdate_def (G : WorkplaceGraph n) (x q : Fin n → ℝ) :
    literalDisplayedContactUpdate G x q = fun i ↦ 1 - (1 - q i) *
      ∏ j ∈ Finset.univ.erase i, (1 - G.contactProb i j * G.transProb i * x j * q j) := rfl

@[simp, grind =]
theorem literalDisplayedContactUpdate_apply (G : WorkplaceGraph n) (x q : Fin n → ℝ) (i : Fin n) :
    literalDisplayedContactUpdate G x q i = 1 - (1 - q i) *
      ∏ j ∈ Finset.univ.erase i, (1 - G.contactProb i j * G.transProb i * x j * q j) := rfl

/-- When employee `i` is present on-site (`x i = 1`), `contactGraphUpdate` agrees with
`literalDisplayedContactUpdate`. -/
theorem contactGraphUpdate_eq_literal_of_onsite (G : WorkplaceGraph n) (x q : Fin n → ℝ)
    {i : Fin n} (hx : x i = 1) :
    contactGraphUpdate G x q i = literalDisplayedContactUpdate G x q i := by simp [hx]

/-- When employee `i` works remotely (`x i = 0`), `contactGraphUpdate` leaves employee `i`'s
post-test probability unchanged. -/
theorem contactGraphUpdate_of_remote (G : WorkplaceGraph n) (x q : Fin n → ℝ)
    {i : Fin n} (hx : x i = 0) : contactGraphUpdate G x q i = q i := by simp [hx]

/-- If all post-test infection probabilities are zero, `contactGraphUpdate` returns zero. -/
theorem contactGraphUpdate_zero_prob (G : WorkplaceGraph n) (x : Fin n → ℝ) :
    contactGraphUpdate G x 0 = 0 := by ext i; simp

private lemma contactWeight_mem_Icc {G : WorkplaceGraph n} {x : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (i j : Fin n) :
    0 ≤ G.contactProb i j * G.transProb i * x i * x j ∧
      G.contactProb i j * G.transProb i * x i * x j ≤ 1 :=
  ⟨mul_nonneg (mul_nonneg (mul_nonneg (hG.contactProb_nonneg i j) (hG.transProb_nonneg i))
      (hx.nonneg i)) (hx.nonneg j),
    unit_mul_le_one (unit_mul_le_one (unit_mul_le_one (hG.contactProb_le_one i j)
      (hG.transProb_nonneg i) (hG.transProb_le_one i)) (hx.nonneg i) (hx.le_one i))
      (hx.nonneg j) (hx.le_one j)⟩

private lemma contactFactor_mem_Icc {G : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) (i j : Fin n) :
    0 ≤ 1 - G.contactProb i j * G.transProb i * x i * x j * q j ∧
      1 - G.contactProb i j * G.transProb i * x i * x j * q j ≤ 1 := by
  obtain ⟨hw0, hw1⟩ := contactWeight_mem_Icc hG hx i j
  exact ⟨sub_nonneg.mpr (unit_mul_le_one hw1 (hq.nonneg j) (hq.le_one j)),
    sub_le_self 1 (mul_nonneg hw0 (hq.nonneg j))⟩

/-- Workplace contacts never decrease post-test infection probabilities in `[0, 1]`. -/
theorem le_contactGraphUpdate {G : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) (i : Fin n) :
    q i ≤ contactGraphUpdate G x q i := by
  rw [contactGraphUpdate_apply]
  have hprod1 : (∏ j ∈ Finset.univ.erase i,
      (1 - G.contactProb i j * G.transProb i * x i * x j * q j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ (contactFactor_mem_Icc hG hx hq i j).1)
      (fun j _ ↦ (contactFactor_mem_Icc hG hx hq i j).2)
  have hmul : (1 - q i) * (∏ j ∈ Finset.univ.erase i,
      (1 - G.contactProb i j * G.transProb i * x i * x j * q j)) ≤ 1 - q i :=
    mul_le_of_le_one_right (sub_nonneg.mpr (hq.le_one i)) hprod1
  linarith

/-- `contactGraphUpdate G x` maps `[0, 1]^n` into `[0, 1]^n` when `G` is probability-bounded and
`x ∈ [0, 1]^n`. -/
theorem isUnitVec_contactGraphUpdate {G : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) :
    IsUnitVec (contactGraphUpdate G x q) := fun i ↦ by
  refine ⟨(hq.nonneg i).trans (le_contactGraphUpdate hG hx hq i), ?_⟩
  rw [contactGraphUpdate_apply]
  have hprod0 := Finset.prod_nonneg (s := Finset.univ.erase i)
    (fun j _ ↦ (contactFactor_mem_Icc hG hx hq i j).1)
  linarith [mul_nonneg (sub_nonneg.mpr (hq.le_one i)) hprod0]

/-- Strict `< 1` bound for coordinate `i` of `contactGraphUpdate G x q` when `q i < 1` and every
off-diagonal pairwise transmission product satisfies `G.contactProb i j * G.transProb i < 1`. -/
theorem contactGraphUpdate_lt_one {G : WorkplaceGraph n} {x q : Fin n → ℝ} {i : Fin n}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) (hqi : q i < 1)
    (hprod : ∀ j, j ≠ i → G.contactProb i j * G.transProb i < 1) :
    contactGraphUpdate G x q i < 1 := by
  rw [contactGraphUpdate_apply]
  have hpos_prod : 0 < ∏ j ∈ Finset.univ.erase i,
      (1 - G.contactProb i j * G.transProb i * x i * x j * q j) := by
    refine Finset.prod_pos (fun j hj ↦ sub_pos.mpr ?_)
    have hpt0 : 0 ≤ G.contactProb i j * G.transProb i :=
      mul_nonneg (hG.contactProb_nonneg i j) (hG.transProb_nonneg i)
    have hxxq1 : x i * x j * q j ≤ 1 :=
      unit_mul_le_one (unit_mul_le_one (hx.le_one i) (hx.nonneg j) (hx.le_one j))
        (hq.nonneg j) (hq.le_one j)
    calc G.contactProb i j * G.transProb i * x i * x j * q j
        = (G.contactProb i j * G.transProb i) * (x i * x j * q j) := by ring
      _ ≤ (G.contactProb i j * G.transProb i) * 1 := mul_le_mul_of_nonneg_left hxxq1 hpt0
      _ < 1 := by linarith [hprod j (Finset.mem_erase.mp hj).1]
  linarith [mul_pos (sub_pos.mpr hqi) hpos_prod]

/-- If every employee has post-test infection probability strictly below `1`, then every coordinate
of `contactGraphUpdate G x q` remains strictly below `1` without extra graph hypotheses. -/
theorem contactGraphUpdate_lt_one_of_forall_lt_one {G : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q) (hq_lt : ∀ j, q j < 1)
    (i : Fin n) : contactGraphUpdate G x q i < 1 := by
  rw [contactGraphUpdate_apply]
  have hpos_prod : 0 < ∏ j ∈ Finset.univ.erase i,
      (1 - G.contactProb i j * G.transProb i * x i * x j * q j) := by
    refine Finset.prod_pos (fun j _ ↦ sub_pos.mpr ?_)
    exact (mul_le_of_le_one_left (hq.nonneg j) (contactWeight_mem_Icc hG hx i j).2).trans_lt
      (hq_lt j)
  linarith [mul_pos (sub_pos.mpr (hq_lt i)) hpos_prod]

/-- Joint coordinatewise monotonicity of `contactGraphUpdate` in `(contactProb, transProb, x, q)`
over probability-bounded graphs and unit-hypercube vectors. -/
theorem contactGraphUpdate_mono {G₁ G₂ : WorkplaceGraph n} {x₁ x₂ q₁ q₂ : Fin n → ℝ}
    (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded)
    (hx₁ : IsUnitVec x₁) (hx₂ : IsUnitVec x₂) (hq₁ : IsUnitVec q₁) (hq₂ : IsUnitVec q₂)
    (hc : G₁.contactProb ≤ G₂.contactProb) (ht : G₁.transProb ≤ G₂.transProb)
    (hx : x₁ ≤ x₂) (hq : q₁ ≤ q₂) :
    contactGraphUpdate G₁ x₁ q₁ ≤ contactGraphUpdate G₂ x₂ q₂ := by
  intro i
  rw [contactGraphUpdate_apply, contactGraphUpdate_apply]
  have hprod_le :
      (∏ j ∈ Finset.univ.erase i, (1 - G₂.contactProb i j * G₂.transProb i * x₂ i * x₂ j * q₂ j)) ≤
      (∏ j ∈ Finset.univ.erase i,
        (1 - G₁.contactProb i j * G₁.transProb i * x₁ i * x₁ j * q₁ j)) := by
    refine Finset.prod_le_prod₀
      (fun j _ ↦ (contactFactor_mem_Icc hG₂ hx₂ hq₂ i j).1) (fun j _ ↦ sub_le_sub_left ?_ 1)
    have h1 := mul_le_mul (hc i j) (ht i) (hG₁.transProb_nonneg i) (hG₂.contactProb_nonneg i j)
    have h2 := mul_le_mul h1 (hx i) (hx₁.nonneg i)
      (mul_nonneg (hG₂.contactProb_nonneg i j) (hG₂.transProb_nonneg i))
    have h3 := mul_le_mul h2 (hx j) (hx₁.nonneg j)
      (mul_nonneg (mul_nonneg (hG₂.contactProb_nonneg i j) (hG₂.transProb_nonneg i)) (hx₂.nonneg i))
    exact mul_le_mul h3 (hq j) (hq₁.nonneg j) (contactWeight_mem_Icc hG₂ hx₂ i j).1
  have hprod2_0 := Finset.prod_nonneg (s := Finset.univ.erase i)
    (fun j _ ↦ (contactFactor_mem_Icc hG₂ hx₂ hq₂ i j).1)
  have hmul := mul_le_mul (sub_le_sub_left (hq i) 1) hprod_le hprod2_0
    (sub_nonneg.mpr (hq₁.le_one i))
  linarith

/-- Coordinatewise monotonicity of `contactGraphUpdate G x q` in `q`. -/
theorem contactGraphUpdate_mono_prob {G : WorkplaceGraph n} {x q₁ q₂ : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (hq₁ : IsUnitVec q₁) (hq₂ : IsUnitVec q₂)
    (hq : q₁ ≤ q₂) : contactGraphUpdate G x q₁ ≤ contactGraphUpdate G x q₂ :=
  contactGraphUpdate_mono hG hG hx hx hq₁ hq₂ le_rfl le_rfl le_rfl hq

/-- Coordinatewise monotonicity of `contactGraphUpdate G x q` in the presence vector `x`. -/
theorem contactGraphUpdate_mono_presence {G : WorkplaceGraph n} {x₁ x₂ q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx₁ : IsUnitVec x₁) (hx₂ : IsUnitVec x₂) (hq : IsUnitVec q)
    (hx : x₁ ≤ x₂) : contactGraphUpdate G x₁ q ≤ contactGraphUpdate G x₂ q :=
  contactGraphUpdate_mono hG hG hx₁ hx₂ hq hq le_rfl le_rfl hx le_rfl

/-- Coordinatewise monotonicity of `contactGraphUpdate G x q` in `G.contactProb`. -/
theorem contactGraphUpdate_mono_contactProb {G₁ G₂ : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q)
    (hc : G₁.contactProb ≤ G₂.contactProb) (ht : G₁.transProb = G₂.transProb) :
    contactGraphUpdate G₁ x q ≤ contactGraphUpdate G₂ x q :=
  contactGraphUpdate_mono hG₁ hG₂ hx hx hq hq hc ht.le le_rfl le_rfl

/-- Coordinatewise monotonicity of `contactGraphUpdate G x q` in `G.transProb`. -/
theorem contactGraphUpdate_mono_transProb {G₁ G₂ : WorkplaceGraph n} {x q : Fin n → ℝ}
    (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded) (hx : IsUnitVec x) (hq : IsUnitVec q)
    (hc : G₁.contactProb = G₂.contactProb) (ht : G₁.transProb ≤ G₂.transProb) :
    contactGraphUpdate G₁ x q ≤ contactGraphUpdate G₂ x q :=
  contactGraphUpdate_mono hG₁ hG₂ hx hx hq hq hc.le ht le_rfl le_rfl

end ContactUpdate

/-- Admissible two-employee workplace graph with `p_{01} = p_{10} = 1/2`, `β = 1/10`, `FN = 1/5`,
and `br = 1/1000` witnessing the remote-presence contact discrepancy. -/
noncomputable def erratum1Graph : WorkplaceGraph 2 where
  contactProb := fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
  transProb := fun _ ↦ (1 / 10 : ℝ)
  falseNeg := (1 / 5 : ℝ)
  bgRisk := (1 / 1000 : ℝ)

/-- Definitional expansion of `erratum1Graph.contactProb`. -/
theorem erratum1Graph_contactProb (i j : Fin 2) :
    erratum1Graph.contactProb i j = if i = j then 0 else (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem erratum1Graph_transProb (i : Fin 2) : erratum1Graph.transProb i = 1 / 10 := rfl

@[simp, grind =]
theorem erratum1Graph_falseNeg : erratum1Graph.falseNeg = 1 / 5 := rfl

@[simp, grind =]
theorem erratum1Graph_bgRisk : erratum1Graph.bgRisk = 1 / 1000 := rfl

/-- `erratum1Graph` satisfies every standing admissibility condition of `WorkplaceGraph`. -/
theorem erratum1Graph_isAdmissible : erratum1Graph.IsAdmissible := by
  rw [WorkplaceGraph.isAdmissible_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp [erratum1Graph_contactProb],
    fun i j ↦ by simp only [erratum1Graph_contactProb, eq_comm],
    fun _ ↦ by norm_num, by norm_num, by norm_num⟩
  rw [erratum1Graph_contactProb]; split_ifs <;> norm_num

/-- For remote employee `0` (`x = ![0, 1]`, `t = ![0, 0]`, `q0 = scaledInitRisk erratum1Graph`),
the ungated displayed formula `literalDisplayedContactUpdate` strictly increases employee `0`'s
infection probability above `q0 0`, whereas `contactGraphUpdate` preserves `q0 0`. -/
theorem erratum1_literal_contact_infects_remote :
    scaledInitRisk erratum1Graph 0 <
      literalDisplayedContactUpdate erratum1Graph ![0, 1]
        (applyScheduledTest erratum1Graph.falseNeg ![0, 0] (scaledInitRisk erratum1Graph)) 0 ∧
    contactGraphUpdate erratum1Graph ![0, 1]
      (applyScheduledTest erratum1Graph.falseNeg ![0, 0] (scaledInitRisk erratum1Graph)) 0 =
      scaledInitRisk erratum1Graph 0 := by
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  refine ⟨?_, ?_⟩
  · rw [literalDisplayedContactUpdate_apply, herase, Finset.prod_singleton]
    norm_num [erratum1Graph_contactProb]
  · rw [contactGraphUpdate_of_remote _ _ _ (by simp)]; norm_num

/-- When remote employee `0` performs a morning test at home (`x = ![0, 1]`, `t = ![1, 0]`),
`contactGraphUpdate` after `applyScheduledTest` reduces employee `0`'s infection probability to
`falseNeg * q0 0 < q0 0`. -/
theorem erratum1_home_test_strict_reduction :
    contactGraphUpdate erratum1Graph ![0, 1]
      (applyScheduledTest erratum1Graph.falseNeg ![1, 0] (scaledInitRisk erratum1Graph)) 0 =
      erratum1Graph.falseNeg * scaledInitRisk erratum1Graph 0 ∧
    contactGraphUpdate erratum1Graph ![0, 1]
      (applyScheduledTest erratum1Graph.falseNeg ![1, 0] (scaledInitRisk erratum1Graph)) 0 <
      scaledInitRisk erratum1Graph 0 := by
  rw [contactGraphUpdate_of_remote _ _ _ (by simp)]; constructor <;> norm_num

/-! ### 5. Multi-day trajectories and expected infection objective -/

section Trajectories

variable {D n : ℕ}

/-- One-day two-step infection probability update under presence schedule `x` and scheduled test
vector `t`: morning testing followed by presence-gated workplace contacts. -/
def scheduledUpdateStep (G : WorkplaceGraph n) (x t q : Fin n → ℝ) : Fin n → ℝ :=
  contactGraphUpdate G x (applyScheduledTest G.falseNeg t q)

/-- Definitional expansion of `scheduledUpdateStep`. -/
theorem scheduledUpdateStep_def (G : WorkplaceGraph n) (x t q : Fin n → ℝ) :
    scheduledUpdateStep G x t q = contactGraphUpdate G x (applyScheduledTest G.falseNeg t q) := rfl

@[simp, grind =]
theorem scheduledUpdateStep_apply (G : WorkplaceGraph n) (x t q : Fin n → ℝ) (i : Fin n) :
    scheduledUpdateStep G x t q i =
      contactGraphUpdate G x (applyScheduledTest G.falseNeg t q) i := rfl

/-- One-day two-step infection probability update under presence schedule `x` and uniform daily
random testing probability `prTest`. -/
def randomUpdateStep (G : WorkplaceGraph n) (x : Fin n → ℝ) (prTest : ℝ) (q : Fin n → ℝ) :
    Fin n → ℝ :=
  contactGraphUpdate G x (applyRandomTest G.falseNeg prTest q)

/-- Definitional expansion of `randomUpdateStep`. -/
theorem randomUpdateStep_def (G : WorkplaceGraph n) (x : Fin n → ℝ) (prTest : ℝ) (q : Fin n → ℝ) :
    randomUpdateStep G x prTest q = contactGraphUpdate G x (applyRandomTest G.falseNeg prTest q) :=
  rfl

@[simp, grind =]
theorem randomUpdateStep_apply (G : WorkplaceGraph n) (x : Fin n → ℝ) (prTest : ℝ)
    (q : Fin n → ℝ) (i : Fin n) :
    randomUpdateStep G x prTest q i =
      contactGraphUpdate G x (applyRandomTest G.falseNeg prTest q) i := rfl

/-- `randomUpdateStep` at rate `prTest` equals `scheduledUpdateStep` with constant test indicator
`fun _ ↦ prTest`. -/
theorem randomUpdateStep_eq_scheduledUpdateStep (G : WorkplaceGraph n) (x : Fin n → ℝ)
    (prTest : ℝ) (q : Fin n → ℝ) :
    randomUpdateStep G x prTest q = scheduledUpdateStep G x (fun _ ↦ prTest) q := by
  rw [randomUpdateStep_def, scheduledUpdateStep_def, applyRandomTest_eq_applyScheduledTest]

/-- Representation of `randomUpdateStep` as `contactGraphUpdate` applied to scalar-damped `q`. -/
theorem randomUpdateStep_eq_contactGraphUpdate_smul (G : WorkplaceGraph n) (x : Fin n → ℝ)
    (prTest : ℝ) (q : Fin n → ℝ) :
    randomUpdateStep G x prTest q =
      contactGraphUpdate G x ((1 - prTest * (1 - G.falseNeg)) • q) := by
  rw [randomUpdateStep_def, applyRandomTest_eq_smul]

/-- `scheduledUpdateStep` preserves `[0, 1]^n` when `G` is probability-bounded and `x, t, q` lie in
`[0, 1]^n`. -/
theorem isUnitVec_scheduledUpdateStep {G : WorkplaceGraph n} {x t q : Fin n → ℝ}
    (hG : G.IsProbBounded) (hx : IsUnitVec x) (ht : IsUnitVec t) (hq : IsUnitVec q) :
    IsUnitVec (scheduledUpdateStep G x t q) :=
  isUnitVec_contactGraphUpdate hG hx
    (isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one ht hq)

/-- Joint monotonicity and antitonicity of `scheduledUpdateStep` in `(G, x, t, q)`. -/
theorem scheduledUpdateStep_mono {G₁ G₂ : WorkplaceGraph n} {x₁ x₂ t₁ t₂ q₁ q₂ : Fin n → ℝ}
    (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded)
    (hx₁ : IsUnitVec x₁) (hx₂ : IsUnitVec x₂) (ht₁ : IsUnitVec t₁) (ht₂ : IsUnitVec t₂)
    (hq₁ : IsUnitVec q₁) (hq₂ : IsUnitVec q₂)
    (hc : G₁.contactProb ≤ G₂.contactProb) (htr : G₁.transProb ≤ G₂.transProb)
    (hfn : G₁.falseNeg ≤ G₂.falseNeg) (hx : x₁ ≤ x₂) (ht : t₂ ≤ t₁) (hq : q₁ ≤ q₂) :
    scheduledUpdateStep G₁ x₁ t₁ q₁ ≤ scheduledUpdateStep G₂ x₂ t₂ q₂ :=
  contactGraphUpdate_mono hG₁ hG₂ hx₁ hx₂
    (isUnitVec_applyScheduledTest hG₁.falseNeg_nonneg hG₁.falseNeg_le_one ht₁ hq₁)
    (isUnitVec_applyScheduledTest hG₂.falseNeg_nonneg hG₂.falseNeg_le_one ht₂ hq₂)
    hc htr hx
    (applyScheduledTest_mono hG₁.falseNeg_nonneg hG₂.falseNeg_le_one ht₁ ht₂ hq₁ hfn ht hq)

/-- Multi-day infection probability trajectory `PI^0, PI^1, ..., PI^D` under presence schedule `x`
and testing schedule `t`, starting from initial risk vector `q0`. -/
def scheduledTrajectory (G : WorkplaceGraph n) (q0 : Fin n → ℝ) (x t : Fin D → Fin n → ℝ)
    (d : Fin (D + 1)) : Fin n → ℝ :=
  Nat.rec (motive := fun k ↦ k ≤ D → Fin n → ℝ) (fun _ ↦ q0)
    (fun k ih hk ↦ scheduledUpdateStep G (x ⟨k, hk⟩) (t ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk)))
    d.1 (Nat.le_of_lt_succ d.2)

@[simp, grind =]
theorem scheduledTrajectory_zero (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin D → Fin n → ℝ) : scheduledTrajectory G q0 x t 0 = q0 := rfl

@[simp, grind =]
theorem scheduledTrajectory_succ (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin D → Fin n → ℝ) (d : Fin D) :
    scheduledTrajectory G q0 x t d.succ =
      scheduledUpdateStep G (x d) (t d) (scheduledTrajectory G q0 x t d.castSucc) := rfl

/-- Peeling off day `0` of a `(D + 1)`-day scheduled trajectory shifts the remaining trajectory to
`Fin.tail x` and `Fin.tail t` starting from `scheduledUpdateStep G (x 0) (t 0) q0`. -/
theorem scheduledTrajectory_succ_eq_tail (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin (D + 1) → Fin n → ℝ) (d : Fin (D + 1)) :
    scheduledTrajectory G q0 x t d.succ =
      scheduledTrajectory G (scheduledUpdateStep G (x 0) (t 0) q0) (Fin.tail x) (Fin.tail t) d := by
  induction d using Fin.induction with
  | zero =>
    rw [scheduledTrajectory_succ, Fin.castSucc_zero, scheduledTrajectory_zero,
      scheduledTrajectory_zero]
  | succ k ih =>
    rw [scheduledTrajectory_succ, scheduledTrajectory_succ, ← ih]; rfl

/-- Multi-day infection probability trajectory `PI^0, PI^1, ..., PI^D` under presence schedule `x`
and uniform daily random testing probability `prTest`. -/
def randomTrajectory (G : WorkplaceGraph n) (q0 : Fin n → ℝ) (x : Fin D → Fin n → ℝ)
    (prTest : ℝ) (d : Fin (D + 1)) : Fin n → ℝ :=
  Nat.rec (motive := fun k ↦ k ≤ D → Fin n → ℝ) (fun _ ↦ q0)
    (fun k ih hk ↦ randomUpdateStep G (x ⟨k, hk⟩) prTest (ih (Nat.le_of_succ_le hk)))
    d.1 (Nat.le_of_lt_succ d.2)

@[simp, grind =]
theorem randomTrajectory_zero (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) : randomTrajectory G q0 x prTest 0 = q0 := rfl

@[simp, grind =]
theorem randomTrajectory_succ (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) (d : Fin D) :
    randomTrajectory G q0 x prTest d.succ =
      randomUpdateStep G (x d) prTest (randomTrajectory G q0 x prTest d.castSucc) := rfl

/-- `randomTrajectory` at rate `prTest` coincides with `scheduledTrajectory` under the constant
testing schedule `fun _ _ ↦ prTest`. -/
theorem randomTrajectory_eq_scheduledTrajectory (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) :
    randomTrajectory G q0 x prTest = scheduledTrajectory G q0 x (fun _ _ ↦ prTest) := by
  ext d : 1
  induction d using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [randomTrajectory_succ, scheduledTrajectory_succ, ih,
      randomUpdateStep_eq_scheduledUpdateStep]

/-- Every state along `scheduledTrajectory G q0 x t` lies in `[0, 1]^n` when `G` is probability-
bounded and `q0, x d, t d ∈ [0, 1]^n`. -/
theorem isUnitVec_scheduledTrajectory {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) (d : Fin (D + 1)) :
    IsUnitVec (scheduledTrajectory G q0 x t d) := by
  induction d using Fin.induction with
  | zero => exact hq0
  | succ k ih =>
    rw [scheduledTrajectory_succ]; exact isUnitVec_scheduledUpdateStep hG (hx k) (ht k) ih

/-- Every state along `randomTrajectory G q0 x prTest` lies in `[0, 1]^n` when `G` is probability-
bounded, `prTest ∈ [0, 1]`, and `q0, x d ∈ [0, 1]^n`. -/
theorem isUnitVec_randomTrajectory {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x : Fin D → Fin n → ℝ} {prTest : ℝ} (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) (d : Fin (D + 1)) :
    IsUnitVec (randomTrajectory G q0 x prTest d) := by
  rw [randomTrajectory_eq_scheduledTrajectory]
  exact isUnitVec_scheduledTrajectory hG hq0 hx (fun _ ↦ isUnitVec_uniformInitRisk n hp0 hp1) d

/-- If every initial infection probability satisfies `q0 i < 1`, then every state along
`scheduledTrajectory G q0 x t` satisfies `scheduledTrajectory G q0 x t d i < 1`. -/
theorem scheduledTrajectory_lt_one {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hq0_lt : ∀ i, q0 i < 1) (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d))
    (d : Fin (D + 1)) (i : Fin n) : scheduledTrajectory G q0 x t d i < 1 := by
  induction d using Fin.induction generalizing i with
  | zero => exact hq0_lt i
  | succ k ih =>
    rw [scheduledTrajectory_succ, scheduledUpdateStep_def]
    have hq_prev := isUnitVec_scheduledTrajectory hG hq0 hx ht k.castSucc
    exact contactGraphUpdate_lt_one_of_forall_lt_one hG (hx k)
      (isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one (ht k) hq_prev)
      (fun j ↦ applyTestScalar_lt_one hG.falseNeg_le_one ((ht k).nonneg j)
        (hq_prev.nonneg j) (ih j)) i

/-- Expected average infection probability objective
`Z = (1 / (D * n)) * ∑_{d=1}^D ∑_{i=1}^n PI_i^d` over working days `1, ..., D`. -/
noncomputable def expectedInfectionObjective (traj : Fin (D + 1) → Fin n → ℝ) : ℝ :=
  (1 / ((D : ℝ) * (n : ℝ))) * ∑ d : Fin D, ∑ i : Fin n, traj d.succ i

/-- Definitional expansion of `expectedInfectionObjective`. -/
theorem expectedInfectionObjective_def (traj : Fin (D + 1) → Fin n → ℝ) :
    expectedInfectionObjective traj =
      (1 / ((D : ℝ) * (n : ℝ))) * ∑ d : Fin D, ∑ i : Fin n, traj d.succ i := rfl

/-- Expected average infection objective for Model 1 under presence schedule `x` and testing
schedule `t`. -/
noncomputable def scheduledObjective (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin D → Fin n → ℝ) : ℝ :=
  expectedInfectionObjective (scheduledTrajectory G q0 x t)

/-- Definitional expansion of `scheduledObjective`. -/
theorem scheduledObjective_def (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin D → Fin n → ℝ) :
    scheduledObjective G q0 x t = expectedInfectionObjective (scheduledTrajectory G q0 x t) := rfl

/-- Expected average infection objective for Model 2 under presence schedule `x` and uniform daily
random testing probability `prTest`. -/
noncomputable def randomObjective (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) : ℝ :=
  expectedInfectionObjective (randomTrajectory G q0 x prTest)

/-- Definitional expansion of `randomObjective`. -/
theorem randomObjective_def (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) :
    randomObjective G q0 x prTest = expectedInfectionObjective (randomTrajectory G q0 x prTest) :=
  rfl

/-- `randomObjective` at rate `prTest` equals `scheduledObjective` with constant test schedule
`fun _ _ ↦ prTest`. -/
theorem randomObjective_eq_scheduledObjective (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (prTest : ℝ) :
    randomObjective G q0 x prTest = scheduledObjective G q0 x (fun _ _ ↦ prTest) := by
  rw [randomObjective_def, scheduledObjective_def, randomTrajectory_eq_scheduledTrajectory]

/-- Additivity of `expectedInfectionObjective` in the trajectory. -/
theorem expectedInfectionObjective_add (traj₁ traj₂ : Fin (D + 1) → Fin n → ℝ) :
    expectedInfectionObjective (traj₁ + traj₂) =
      expectedInfectionObjective traj₁ + expectedInfectionObjective traj₂ := by
  simp only [expectedInfectionObjective_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `expectedInfectionObjective`. -/
theorem expectedInfectionObjective_smul (c : ℝ) (traj : Fin (D + 1) → Fin n → ℝ) :
    expectedInfectionObjective (c • traj) = c * expectedInfectionObjective traj := by
  simp only [expectedInfectionObjective_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Monotonicity of `expectedInfectionObjective` under coordinatewise domination on days
`1, ..., D`. -/
theorem expectedInfectionObjective_mono {traj₁ traj₂ : Fin (D + 1) → Fin n → ℝ}
    (h : ∀ d : Fin D, traj₁ d.succ ≤ traj₂ d.succ) :
    expectedInfectionObjective traj₁ ≤ expectedInfectionObjective traj₂ := by
  rw [expectedInfectionObjective_def, expectedInfectionObjective_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun i _ ↦ h d i) (by positivity)

/-- When `0 < D`, `0 < n`, and every working-day vector `traj d.succ` lies in `[0, 1]^n`,
`expectedInfectionObjective traj` lies in `[0, 1]`. -/
theorem expectedInfectionObjective_mem_Icc {traj : Fin (D + 1) → Fin n → ℝ}
    (hD : 0 < D) (hn : 0 < n) (htraj : ∀ d : Fin D, IsUnitVec (traj d.succ)) :
    expectedInfectionObjective traj ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, expectedInfectionObjective_def]
  have hDn_pos : (0 : ℝ) < (D : ℝ) * (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hn)
  have hsum0 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin D))) fun d _ ↦
    Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ (htraj d).nonneg i
  refine ⟨mul_nonneg (by positivity) hsum0, ?_⟩
  rw [one_div, inv_mul_le_iff₀ hDn_pos, mul_one]
  calc ∑ d : Fin D, ∑ i : Fin n, traj d.succ i
      ≤ ∑ _d : Fin D, ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun i _ ↦ (htraj d).le_one i
    _ = (D : ℝ) * (n : ℝ) := by simp

/-- `scheduledObjective G q0 x t` lies in `[0, 1]` for `0 < D`, `0 < n`, probability-bounded `G`,
and unit-hypercube inputs `q0, x d, t d`. -/
theorem scheduledObjective_mem_Icc {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hD : 0 < D) (hn : 0 < n) (hG : G.IsProbBounded)
    (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) :
    scheduledObjective G q0 x t ∈ Set.Icc 0 1 :=
  expectedInfectionObjective_mem_Icc hD hn
    (fun d ↦ isUnitVec_scheduledTrajectory hG hq0 hx ht d.succ)

/-- `randomObjective G q0 x prTest` lies in `[0, 1]` for `0 < D`, `0 < n`, probability-bounded `G`,
`prTest ∈ [0, 1]`, and unit-hypercube inputs `q0, x d`. -/
theorem randomObjective_mem_Icc {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x : Fin D → Fin n → ℝ} {prTest : ℝ} (hD : 0 < D) (hn : 0 < n) (hG : G.IsProbBounded)
    (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d)) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) :
    randomObjective G q0 x prTest ∈ Set.Icc 0 1 := by
  rw [randomObjective_eq_scheduledObjective]
  exact scheduledObjective_mem_Icc hD hn hG hq0 hx (fun _ ↦ isUnitVec_uniformInitRisk n hp0 hp1)

/-- Strict `< 1` bound for `scheduledObjective G q0 x t` whenever `0 < D`, `0 < n`, `G` is
probability-bounded, `q0, x d, t d ∈ [0, 1]^n`, and every initial infection probability satisfies
`q0 i < 1`. -/
theorem scheduledObjective_lt_one {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hD : 0 < D) (hn : 0 < n) (hG : G.IsProbBounded)
    (hq0 : IsUnitVec q0) (hq0_lt : ∀ i, q0 i < 1)
    (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d)) :
    0 ≤ scheduledObjective G q0 x t ∧ scheduledObjective G q0 x t < 1 := by
  refine ⟨(scheduledObjective_mem_Icc hD hn hG hq0 hx ht).1, ?_⟩
  rw [scheduledObjective_def, expectedInfectionObjective_def]
  have hDn_pos : (0 : ℝ) < (D : ℝ) * (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hn)
  have hD_ne : (Finset.univ : Finset (Fin D)).Nonempty :=
    have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD; Finset.univ_nonempty
  have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; Finset.univ_nonempty
  rw [one_div, inv_mul_lt_iff₀ hDn_pos, mul_one]
  calc ∑ d : Fin D, ∑ i : Fin n, scheduledTrajectory G q0 x t d.succ i
      < ∑ _d : Fin D, ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hD_ne fun d _ ↦
          Finset.sum_lt_sum_of_nonempty hn_ne fun i _ ↦
            scheduledTrajectory_lt_one hG hq0 hq0_lt hx ht d.succ i
    _ = (D : ℝ) * (n : ℝ) := by simp

/-- Strict `< 1` bound for `randomObjective G q0 x prTest` whenever `0 < D`, `0 < n`, `G` is
probability-bounded, `prTest ∈ [0, 1]`, `q0, x d ∈ [0, 1]^n`, and `∀ i, q0 i < 1`. -/
theorem randomObjective_lt_one {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x : Fin D → Fin n → ℝ} {prTest : ℝ} (hD : 0 < D) (hn : 0 < n) (hG : G.IsProbBounded)
    (hq0 : IsUnitVec q0) (hq0_lt : ∀ i, q0 i < 1)
    (hx : ∀ d, IsUnitVec (x d)) (hp0 : 0 ≤ prTest) (hp1 : prTest ≤ 1) :
    0 ≤ randomObjective G q0 x prTest ∧ randomObjective G q0 x prTest < 1 := by
  rw [randomObjective_eq_scheduledObjective]
  exact scheduledObjective_lt_one hD hn hG hq0 hq0_lt hx
    (fun _ ↦ isUnitVec_uniformInitRisk n hp0 hp1)

/-- Joint monotonicity and antitonicity of `scheduledTrajectory` in `(G, q0, x, t)`. -/
theorem scheduledTrajectory_mono {G₁ G₂ : WorkplaceGraph n} {q0₁ q0₂ : Fin n → ℝ}
    {x₁ x₂ t₁ t₂ : Fin D → Fin n → ℝ} (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded)
    (hq0₁ : IsUnitVec q0₁) (hq0₂ : IsUnitVec q0₂)
    (hx₁ : ∀ d, IsUnitVec (x₁ d)) (hx₂ : ∀ d, IsUnitVec (x₂ d))
    (ht₁ : ∀ d, IsUnitVec (t₁ d)) (ht₂ : ∀ d, IsUnitVec (t₂ d))
    (hc : G₁.contactProb ≤ G₂.contactProb) (htr : G₁.transProb ≤ G₂.transProb)
    (hfn : G₁.falseNeg ≤ G₂.falseNeg) (hq0 : q0₁ ≤ q0₂) (hx : x₁ ≤ x₂) (ht : t₂ ≤ t₁)
    (d : Fin (D + 1)) :
    scheduledTrajectory G₁ q0₁ x₁ t₁ d ≤ scheduledTrajectory G₂ q0₂ x₂ t₂ d := by
  induction d using Fin.induction with
  | zero => exact hq0
  | succ k ih =>
    rw [scheduledTrajectory_succ, scheduledTrajectory_succ]
    exact scheduledUpdateStep_mono hG₁ hG₂ (hx₁ k) (hx₂ k) (ht₁ k) (ht₂ k)
      (isUnitVec_scheduledTrajectory hG₁ hq0₁ hx₁ ht₁ k.castSucc)
      (isUnitVec_scheduledTrajectory hG₂ hq0₂ hx₂ ht₂ k.castSucc)
      hc htr hfn (hx k) (ht k) ih

/-- Joint monotonicity and antitonicity of `scheduledObjective` in `(G, q0, x, t)`. -/
theorem scheduledObjective_mono {G₁ G₂ : WorkplaceGraph n} {q0₁ q0₂ : Fin n → ℝ}
    {x₁ x₂ t₁ t₂ : Fin D → Fin n → ℝ} (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded)
    (hq0₁ : IsUnitVec q0₁) (hq0₂ : IsUnitVec q0₂)
    (hx₁ : ∀ d, IsUnitVec (x₁ d)) (hx₂ : ∀ d, IsUnitVec (x₂ d))
    (ht₁ : ∀ d, IsUnitVec (t₁ d)) (ht₂ : ∀ d, IsUnitVec (t₂ d))
    (hc : G₁.contactProb ≤ G₂.contactProb) (htr : G₁.transProb ≤ G₂.transProb)
    (hfn : G₁.falseNeg ≤ G₂.falseNeg) (hq0 : q0₁ ≤ q0₂) (hx : x₁ ≤ x₂) (ht : t₂ ≤ t₁) :
    scheduledObjective G₁ q0₁ x₁ t₁ ≤ scheduledObjective G₂ q0₂ x₂ t₂ :=
  expectedInfectionObjective_mono fun d ↦
    scheduledTrajectory_mono hG₁ hG₂ hq0₁ hq0₂ hx₁ hx₂ ht₁ ht₂ hc htr hfn hq0 hx ht d.succ

/-- Monotonicity of `scheduledTrajectory` in the initial infection vector `q0`. -/
theorem scheduledTrajectory_mono_init {G : WorkplaceGraph n} {q0₁ q0₂ : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded)
    (hq0₁ : IsUnitVec q0₁) (hq0₂ : IsUnitVec q0₂) (hx : ∀ d, IsUnitVec (x d))
    (ht : ∀ d, IsUnitVec (t d)) (hq0 : q0₁ ≤ q0₂) (d : Fin (D + 1)) :
    scheduledTrajectory G q0₁ x t d ≤ scheduledTrajectory G q0₂ x t d :=
  scheduledTrajectory_mono hG hG hq0₁ hq0₂ hx hx ht ht le_rfl le_rfl le_rfl hq0 le_rfl le_rfl d

/-- Monotonicity of `scheduledObjective` in the initial infection vector `q0`. -/
theorem scheduledObjective_mono_init {G : WorkplaceGraph n} {q0₁ q0₂ : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded)
    (hq0₁ : IsUnitVec q0₁) (hq0₂ : IsUnitVec q0₂) (hx : ∀ d, IsUnitVec (x d))
    (ht : ∀ d, IsUnitVec (t d)) (hq0 : q0₁ ≤ q0₂) :
    scheduledObjective G q0₁ x t ≤ scheduledObjective G q0₂ x t :=
  scheduledObjective_mono hG hG hq0₁ hq0₂ hx hx ht ht le_rfl le_rfl le_rfl hq0 le_rfl le_rfl

/-- Monotonicity of `scheduledTrajectory` in the presence schedule `x`. -/
theorem scheduledTrajectory_mono_presence {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x₁ x₂ t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hx₁ : ∀ d, IsUnitVec (x₁ d)) (hx₂ : ∀ d, IsUnitVec (x₂ d))
    (ht : ∀ d, IsUnitVec (t d)) (hx : x₁ ≤ x₂) (d : Fin (D + 1)) :
    scheduledTrajectory G q0 x₁ t d ≤ scheduledTrajectory G q0 x₂ t d :=
  scheduledTrajectory_mono hG hG hq0 hq0 hx₁ hx₂ ht ht le_rfl le_rfl le_rfl le_rfl hx le_rfl d

/-- Monotonicity of `scheduledObjective` in the presence schedule `x`. -/
theorem scheduledObjective_mono_presence {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x₁ x₂ t : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hx₁ : ∀ d, IsUnitVec (x₁ d)) (hx₂ : ∀ d, IsUnitVec (x₂ d))
    (ht : ∀ d, IsUnitVec (t d)) (hx : x₁ ≤ x₂) :
    scheduledObjective G q0 x₁ t ≤ scheduledObjective G q0 x₂ t :=
  scheduledObjective_mono hG hG hq0 hq0 hx₁ hx₂ ht ht le_rfl le_rfl le_rfl le_rfl hx le_rfl

/-- Monotonicity of `scheduledObjective` in `G.contactProb`. -/
theorem scheduledObjective_mono_contactProb {G₁ G₂ : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded)
    (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d))
    (hc : G₁.contactProb ≤ G₂.contactProb) (htr : G₁.transProb = G₂.transProb)
    (hfn : G₁.falseNeg = G₂.falseNeg) :
    scheduledObjective G₁ q0 x t ≤ scheduledObjective G₂ q0 x t :=
  scheduledObjective_mono hG₁ hG₂ hq0 hq0 hx hx ht ht hc htr.le hfn.le le_rfl le_rfl le_rfl

/-- Monotonicity of `scheduledObjective` in `G.transProb`. -/
theorem scheduledObjective_mono_transProb {G₁ G₂ : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded)
    (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d))
    (hc : G₁.contactProb = G₂.contactProb) (htr : G₁.transProb ≤ G₂.transProb)
    (hfn : G₁.falseNeg = G₂.falseNeg) :
    scheduledObjective G₁ q0 x t ≤ scheduledObjective G₂ q0 x t :=
  scheduledObjective_mono hG₁ hG₂ hq0 hq0 hx hx ht ht hc.le htr hfn.le le_rfl le_rfl le_rfl

/-- Monotonicity of `scheduledObjective` in `G.falseNeg`. -/
theorem scheduledObjective_mono_falseNeg {G₁ G₂ : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t : Fin D → Fin n → ℝ} (hG₁ : G₁.IsProbBounded) (hG₂ : G₂.IsProbBounded)
    (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d)) (ht : ∀ d, IsUnitVec (t d))
    (hc : G₁.contactProb = G₂.contactProb) (htr : G₁.transProb = G₂.transProb)
    (hfn : G₁.falseNeg ≤ G₂.falseNeg) :
    scheduledObjective G₁ q0 x t ≤ scheduledObjective G₂ q0 x t :=
  scheduledObjective_mono hG₁ hG₂ hq0 hq0 hx hx ht ht hc.le htr.le hfn le_rfl le_rfl le_rfl

/-- Antitonicity of `scheduledTrajectory` in the testing schedule `t`. -/
theorem scheduledTrajectory_anti_test {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t₁ t₂ : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (ht₁ : ∀ d, IsUnitVec (t₁ d)) (ht₂ : ∀ d, IsUnitVec (t₂ d))
    (ht : t₁ ≤ t₂) (d : Fin (D + 1)) :
    scheduledTrajectory G q0 x t₂ d ≤ scheduledTrajectory G q0 x t₁ d :=
  scheduledTrajectory_mono hG hG hq0 hq0 hx hx ht₂ ht₁ le_rfl le_rfl le_rfl le_rfl le_rfl ht d

/-- Antitonicity of `scheduledObjective` in the testing schedule `t`. -/
theorem scheduledObjective_anti_test {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x t₁ t₂ : Fin D → Fin n → ℝ} (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (ht₁ : ∀ d, IsUnitVec (t₁ d)) (ht₂ : ∀ d, IsUnitVec (t₂ d))
    (ht : t₁ ≤ t₂) : scheduledObjective G q0 x t₂ ≤ scheduledObjective G q0 x t₁ :=
  scheduledObjective_mono hG hG hq0 hq0 hx hx ht₂ ht₁ le_rfl le_rfl le_rfl le_rfl le_rfl ht

/-- Antitonicity of `randomObjective` in the daily random testing probability `prTest`. -/
theorem randomObjective_anti_prTest {G : WorkplaceGraph n} {q0 : Fin n → ℝ}
    {x : Fin D → Fin n → ℝ} {pr₁ pr₂ : ℝ} (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) (hp₁0 : 0 ≤ pr₁) (hp₁1 : pr₁ ≤ 1)
    (hp₂0 : 0 ≤ pr₂) (hp₂1 : pr₂ ≤ 1) (hpr : pr₁ ≤ pr₂) :
    randomObjective G q0 x pr₂ ≤ randomObjective G q0 x pr₁ := by
  rw [randomObjective_eq_scheduledObjective, randomObjective_eq_scheduledObjective]
  exact scheduledObjective_anti_test hG hq0 hx
    (fun _ ↦ isUnitVec_uniformInitRisk n hp₁0 hp₁1)
    (fun _ ↦ isUnitVec_uniformInitRisk n hp₂0 hp₂1) (fun _ _ ↦ hpr)

end Trajectories

end Papers.arxiv_2301_03382
