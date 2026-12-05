module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaila Baldé, "The oracle property of the
   generalized outcome adaptive lasso", arXiv:2310.00250, https://arxiv.org/abs/2310.00250v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import TauCeti.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Generalized Outcome-Adaptive Lasso: Covariate Taxonomy and Logistic Cumulant

Foundational definitions and analytic lemmas for Ismaila Baldé, *"The oracle property of the
generalized outcome adaptive lasso"*, `arXiv:2310.00250v1` (Sections 1 and 2):

1. **Causal covariate taxonomy** ($\mathcal{C}, \mathcal{P}, \mathcal{I}, \mathcal{S}$ and active
   outcome set $\mathcal{A} = \mathcal{C} \cup \mathcal{P}$ vs. inactive set
   $\mathcal{A}^c = \mathcal{I} \cup \mathcal{S}$) and exact four-way partition identities.
2. **Active/inactive Euclidean subspace projections** (`goalActiveProj`, `goalActiveEmbed`,
   continuous linear maps `goalActiveProjCLM`, `goalActiveEmbedCLM`, norm and orthogonality lemmas).
3. **Logistic cumulant and logit link** ($\phi(t) = \log(1 + e^t)$, $\mathrm{logit}(q)$, linear
   propensity score $\pi(x, \alpha) = \sigma(x^{\mathsf{T}} \alpha)$, first/second/third derivative
   bounds, and the sharp two-sided quadratic Taylor remainder bound
   $|\phi(t + \delta) - \phi(t) - \sigma(t)\delta - \frac{1}{2}\sigma(t)(1-\sigma(t))\delta^2|
   \le \min(\frac{1}{8}\delta^2, \frac{1}{24}|\delta|^3)$).

## Main declarations

- `Papers.arxiv_2310_00250.goalConfounderSet`, `Papers.arxiv_2310_00250.goalPureOutcomeSet`,
  `Papers.arxiv_2310_00250.goalPureTreatmentSet`, `Papers.arxiv_2310_00250.goalSpuriousSet`,
  `Papers.arxiv_2310_00250.goalActiveOutcomeSet`,
  `Papers.arxiv_2310_00250.goalInactiveOutcomeSet`,
  `Papers.arxiv_2310_00250.goalCovariateSets_union_eq_univ`.
- `Papers.arxiv_2310_00250.goalActiveProj`, `Papers.arxiv_2310_00250.goalActiveEmbed`,
  `Papers.arxiv_2310_00250.goalActiveProjCLM`, `Papers.arxiv_2310_00250.goalActiveEmbedCLM`,
  `Papers.arxiv_2310_00250.goalActiveProj_goalActiveEmbed`,
  `Papers.arxiv_2310_00250.norm_goalActiveEmbed`,
  `Papers.arxiv_2310_00250.norm_goalActiveProj_le`,
  `Papers.arxiv_2310_00250.goalActiveEmbed_goalActiveProj_eq_iff`.
- `Papers.arxiv_2310_00250.logisticCumulant`, `Papers.arxiv_2310_00250.logit`,
  `Papers.arxiv_2310_00250.propensityScoreLinear`,
  `Papers.arxiv_2310_00250.abs_deriv_sigmoid_mul_one_sub_le`,
  `Papers.arxiv_2310_00250.abs_logisticCumulant_taylor_quad_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.00250v1`):
- Section 1 (, lines 115–128): propensity model and covariate classification
  ($\mathcal{C}, \mathcal{P}$).
- Section 2 (, lines 130–142 and 197–228): active/inactive partition
  $\mathcal{A} = \mathcal{C} \cup \mathcal{P} = \{1, \dots, p_0\}$,
  $\mathcal{A}^c = \mathcal{I} \cup \mathcal{S} = \{p_0+1, \dots, p\}$, and logistic cumulant
  derivatives $\phi', \phi'', \phi'''$ used in the Taylor expansion of $\mathcal{L}_n(b)$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2310_00250

/-! ### 1. Causal Covariate Taxonomy and Active/Inactive Subspace Projections -/

section CovariateTaxonomy

variable {p : ℕ}

/-- Confounder index set $\mathcal{C} = \{j : \alpha_j \ne 0 \land \beta_j \ne 0\}$. -/
noncomputable def goalConfounderSet (α_true β_true : Fin p → ℝ) : Finset (Fin p) := by
  classical exact Finset.univ.filter fun j ↦ α_true j ≠ 0 ∧ β_true j ≠ 0

theorem goalConfounderSet_def (α_true β_true : Fin p → ℝ) :
    goalConfounderSet α_true β_true =
      (by classical exact Finset.univ.filter fun j ↦ α_true j ≠ 0 ∧ β_true j ≠ 0) := rfl

@[simp, grind =]
theorem mem_goalConfounderSet_iff {α_true β_true : Fin p → ℝ} {j : Fin p} :
    j ∈ goalConfounderSet α_true β_true ↔ α_true j ≠ 0 ∧ β_true j ≠ 0 := by
  classical simp [goalConfounderSet_def]

/-- Pure outcome predictor index set $\mathcal{P} = \{j : \alpha_j = 0 \land \beta_j \ne 0\}$. -/
noncomputable def goalPureOutcomeSet (α_true β_true : Fin p → ℝ) : Finset (Fin p) := by
  classical exact Finset.univ.filter fun j ↦ α_true j = 0 ∧ β_true j ≠ 0

theorem goalPureOutcomeSet_def (α_true β_true : Fin p → ℝ) :
    goalPureOutcomeSet α_true β_true =
      (by classical exact Finset.univ.filter fun j ↦ α_true j = 0 ∧ β_true j ≠ 0) := rfl

@[simp, grind =]
theorem mem_goalPureOutcomeSet_iff {α_true β_true : Fin p → ℝ} {j : Fin p} :
    j ∈ goalPureOutcomeSet α_true β_true ↔ α_true j = 0 ∧ β_true j ≠ 0 := by
  classical simp [goalPureOutcomeSet_def]

/-- Pure treatment predictor index set $\mathcal{I} = \{j : \alpha_j \ne 0 \land \beta_j = 0\}$. -/
noncomputable def goalPureTreatmentSet (α_true β_true : Fin p → ℝ) : Finset (Fin p) := by
  classical exact Finset.univ.filter fun j ↦ α_true j ≠ 0 ∧ β_true j = 0

theorem goalPureTreatmentSet_def (α_true β_true : Fin p → ℝ) :
    goalPureTreatmentSet α_true β_true =
      (by classical exact Finset.univ.filter fun j ↦ α_true j ≠ 0 ∧ β_true j = 0) := rfl

@[simp, grind =]
theorem mem_goalPureTreatmentSet_iff {α_true β_true : Fin p → ℝ} {j : Fin p} :
    j ∈ goalPureTreatmentSet α_true β_true ↔ α_true j ≠ 0 ∧ β_true j = 0 := by
  classical simp [goalPureTreatmentSet_def]

/-- Spurious covariate index set $\mathcal{S} = \{j : \alpha_j = 0 \land \beta_j = 0\}$. -/
noncomputable def goalSpuriousSet (α_true β_true : Fin p → ℝ) : Finset (Fin p) := by
  classical exact Finset.univ.filter fun j ↦ α_true j = 0 ∧ β_true j = 0

theorem goalSpuriousSet_def (α_true β_true : Fin p → ℝ) :
    goalSpuriousSet α_true β_true =
      (by classical exact Finset.univ.filter fun j ↦ α_true j = 0 ∧ β_true j = 0) := rfl

@[simp, grind =]
theorem mem_goalSpuriousSet_iff {α_true β_true : Fin p → ℝ} {j : Fin p} :
    j ∈ goalSpuriousSet α_true β_true ↔ α_true j = 0 ∧ β_true j = 0 := by
  classical simp [goalSpuriousSet_def]

/-- Active outcome covariate set $\mathcal{A} = \{j : \beta_j \ne 0\}$. -/
noncomputable def goalActiveOutcomeSet (β_true : Fin p → ℝ) : Finset (Fin p) := by
  classical exact Finset.univ.filter fun j ↦ β_true j ≠ 0

theorem goalActiveOutcomeSet_def (β_true : Fin p → ℝ) :
    goalActiveOutcomeSet β_true = (by classical exact Finset.univ.filter fun j ↦ β_true j ≠ 0) :=
  rfl

@[simp, grind =]
theorem mem_goalActiveOutcomeSet_iff {β_true : Fin p → ℝ} {j : Fin p} :
    j ∈ goalActiveOutcomeSet β_true ↔ β_true j ≠ 0 := by classical simp [goalActiveOutcomeSet_def]

/-- Inactive outcome covariate set $\mathcal{A}^c = \{j : \beta_j = 0\}$. -/
noncomputable def goalInactiveOutcomeSet (β_true : Fin p → ℝ) : Finset (Fin p) := by
  classical exact Finset.univ.filter fun j ↦ β_true j = 0

theorem goalInactiveOutcomeSet_def (β_true : Fin p → ℝ) :
    goalInactiveOutcomeSet β_true = (by classical exact Finset.univ.filter fun j ↦ β_true j = 0) :=
  rfl

@[simp, grind =]
theorem mem_goalInactiveOutcomeSet_iff {β_true : Fin p → ℝ} {j : Fin p} :
    j ∈ goalInactiveOutcomeSet β_true ↔ β_true j = 0 := by
  classical simp [goalInactiveOutcomeSet_def]

/-- Confounders $\mathcal{C}$ and pure outcome predictors $\mathcal{P}$ are disjoint. -/
theorem disjoint_goalConfounderSet_goalPureOutcomeSet (α_true β_true : Fin p → ℝ) :
    Disjoint (goalConfounderSet α_true β_true) (goalPureOutcomeSet α_true β_true) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_goalConfounderSet_iff.mp h₁).1 (mem_goalPureOutcomeSet_iff.mp h₂).1

/-- Confounders $\mathcal{C}$ and pure treatment predictors $\mathcal{I}$ are disjoint. -/
theorem disjoint_goalConfounderSet_goalPureTreatmentSet (α_true β_true : Fin p → ℝ) :
    Disjoint (goalConfounderSet α_true β_true) (goalPureTreatmentSet α_true β_true) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_goalConfounderSet_iff.mp h₁).2 (mem_goalPureTreatmentSet_iff.mp h₂).2

/-- Confounders $\mathcal{C}$ and spurious covariates $\mathcal{S}$ are disjoint. -/
theorem disjoint_goalConfounderSet_goalSpuriousSet (α_true β_true : Fin p → ℝ) :
    Disjoint (goalConfounderSet α_true β_true) (goalSpuriousSet α_true β_true) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_goalConfounderSet_iff.mp h₁).1 (mem_goalSpuriousSet_iff.mp h₂).1

/-- Pure outcome predictors $\mathcal{P}$ and pure treatment predictors $\mathcal{I}$ are
disjoint. -/
theorem disjoint_goalPureOutcomeSet_goalPureTreatmentSet (α_true β_true : Fin p → ℝ) :
    Disjoint (goalPureOutcomeSet α_true β_true) (goalPureTreatmentSet α_true β_true) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_goalPureOutcomeSet_iff.mp h₁).2 (mem_goalPureTreatmentSet_iff.mp h₂).2

/-- Pure outcome predictors $\mathcal{P}$ and spurious covariates $\mathcal{S}$ are disjoint. -/
theorem disjoint_goalPureOutcomeSet_goalSpuriousSet (α_true β_true : Fin p → ℝ) :
    Disjoint (goalPureOutcomeSet α_true β_true) (goalSpuriousSet α_true β_true) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_goalPureOutcomeSet_iff.mp h₁).2 (mem_goalSpuriousSet_iff.mp h₂).2

/-- Pure treatment predictors $\mathcal{I}$ and spurious covariates $\mathcal{S}$ are disjoint. -/
theorem disjoint_goalPureTreatmentSet_goalSpuriousSet (α_true β_true : Fin p → ℝ) :
    Disjoint (goalPureTreatmentSet α_true β_true) (goalSpuriousSet α_true β_true) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_goalPureTreatmentSet_iff.mp h₁).1 (mem_goalSpuriousSet_iff.mp h₂).1

/-- Active outcome covariates $\mathcal{A}$ and inactive covariates $\mathcal{A}^c$ are disjoint. -/
theorem disjoint_goalActiveOutcomeSet_goalInactiveOutcomeSet (β_true : Fin p → ℝ) :
    Disjoint (goalActiveOutcomeSet β_true) (goalInactiveOutcomeSet β_true) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_goalActiveOutcomeSet_iff.mp h₁) (mem_goalInactiveOutcomeSet_iff.mp h₂)

/-- The active outcome set decomposes as $\mathcal{C} \cup \mathcal{P} = \mathcal{A}$. -/
@[simp, grind =]
theorem goalConfounderSet_union_goalPureOutcomeSet (α_true β_true : Fin p → ℝ) :
    goalConfounderSet α_true β_true ∪ goalPureOutcomeSet α_true β_true =
      goalActiveOutcomeSet β_true := by classical ext j; by_cases hα : α_true j = 0 <;> simp [hα]

/-- The inactive outcome set decomposes as $\mathcal{I} \cup \mathcal{S} = \mathcal{A}^c$. -/
@[simp, grind =]
theorem goalPureTreatmentSet_union_goalSpuriousSet (α_true β_true : Fin p → ℝ) :
    goalPureTreatmentSet α_true β_true ∪ goalSpuriousSet α_true β_true =
      goalInactiveOutcomeSet β_true := by classical ext j; by_cases hα : α_true j = 0 <;> simp [hα]

/-- Active and inactive outcome sets partition `Fin p`: $\mathcal{A} \cup \mathcal{A}^c =
\mathrm{univ}$. -/
@[simp, grind =]
theorem goalActiveOutcomeSet_union_goalInactiveOutcomeSet (β_true : Fin p → ℝ) :
    goalActiveOutcomeSet β_true ∪ goalInactiveOutcomeSet β_true = Finset.univ := by
  classical ext j; simp [ne_or_eq (β_true j) 0]

/-- Four-way covariate partition identity $\mathcal{C} \cup \mathcal{P} \cup \mathcal{I} \cup
\mathcal{S} = \mathrm{univ}$. -/
theorem goalCovariateSets_union_eq_univ (α_true β_true : Fin p → ℝ) :
    goalConfounderSet α_true β_true ∪ goalPureOutcomeSet α_true β_true ∪
        goalPureTreatmentSet α_true β_true ∪ goalSpuriousSet α_true β_true = Finset.univ := by
  classical
  rw [Finset.union_assoc (goalConfounderSet α_true β_true ∪ goalPureOutcomeSet α_true β_true),
    goalConfounderSet_union_goalPureOutcomeSet, goalPureTreatmentSet_union_goalSpuriousSet,
    goalActiveOutcomeSet_union_goalInactiveOutcomeSet]

end CovariateTaxonomy

section ActiveSubspaceProjections

variable {p₀ p : ℕ}

/-- Prefix index embedding `Fin p₀ ↪ Fin p` when `p₀ ≤ p`. -/
def prefixFinEmb (hp₀ : p₀ ≤ p) : Fin p₀ ↪ Fin p :=
  ⟨fun j ↦ ⟨j.1, j.2.trans_le hp₀⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem map_prefixFinEmb_eq_filter (hp₀ : p₀ ≤ p) :
    Finset.univ.map (prefixFinEmb hp₀) = Finset.univ.filter (fun j : Fin p ↦ j.1 < p₀) := by
  ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, prefixFinEmb]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩⟩

/-- Coordinate restriction from `EuclideanSpace ℝ (Fin p)` onto `EuclideanSpace ℝ (Fin p₀)`. -/
def goalActiveProj (hp₀ : p₀ ≤ p) (α : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p₀) :=
  WithLp.toLp 2 fun j : Fin p₀ ↦ α.ofLp ⟨j.1, j.2.trans_le hp₀⟩

theorem goalActiveProj_def (hp₀ : p₀ ≤ p) (α : EuclideanSpace ℝ (Fin p)) :
    goalActiveProj hp₀ α = WithLp.toLp 2 fun j : Fin p₀ ↦ α.ofLp ⟨j.1, j.2.trans_le hp₀⟩ := rfl

@[simp, grind =]
theorem goalActiveProj_apply (hp₀ : p₀ ≤ p) (α : EuclideanSpace ℝ (Fin p)) (j : Fin p₀) :
    (goalActiveProj hp₀ α).ofLp j = α.ofLp ⟨j.1, j.2.trans_le hp₀⟩ := rfl

/-- Zero-extension isometric embedding of `EuclideanSpace ℝ (Fin p₀)` into
`EuclideanSpace ℝ (Fin p)`. -/
def goalActiveEmbed (hp₀ : p₀ ≤ p) (α_A : EuclideanSpace ℝ (Fin p₀)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j : Fin p ↦ if h : j.1 < p₀ then α_A.ofLp ⟨j.1, (And.intro h hp₀).1⟩ else 0

theorem goalActiveEmbed_def (hp₀ : p₀ ≤ p) (α_A : EuclideanSpace ℝ (Fin p₀)) :
    goalActiveEmbed hp₀ α_A =
      WithLp.toLp 2 fun j : Fin p ↦ if h : j.1 < p₀ then α_A.ofLp ⟨j.1, h⟩ else 0 := rfl

@[simp, grind =]
theorem goalActiveEmbed_apply (hp₀ : p₀ ≤ p) (α_A : EuclideanSpace ℝ (Fin p₀)) (j : Fin p) :
    (goalActiveEmbed hp₀ α_A).ofLp j = if h : j.1 < p₀ then α_A.ofLp ⟨j.1, h⟩ else 0 := rfl

/-- Projecting an embedded active vector recovers the original vector. -/
@[simp, grind =]
theorem goalActiveProj_goalActiveEmbed (hp₀ : p₀ ≤ p) (α_A : EuclideanSpace ℝ (Fin p₀)) :
    goalActiveProj hp₀ (goalActiveEmbed hp₀ α_A) = α_A := by ext j; simp [j.2]

/-- Zero-extension `goalActiveEmbed hp₀` preserves Euclidean norms. -/
@[simp, grind =]
theorem norm_goalActiveEmbed (hp₀ : p₀ ≤ p) (α_A : EuclideanSpace ℝ (Fin p₀)) :
    ‖goalActiveEmbed hp₀ α_A‖ = ‖α_A‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
    (fun j : Fin p ↦ j.1 < p₀)]
  have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ j.1 < p₀),
      ‖(goalActiveEmbed hp₀ α_A).ofLp j‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [htail, add_zero, ← map_prefixFinEmb_eq_filter hp₀, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : prefixFinEmb hp₀ j = ⟨j.1, j.2.trans_le hp₀⟩ := rfl
  rw [hj_eq, goalActiveEmbed_apply, dite_eq_left j.2]

/-- Coordinate restriction `goalActiveProj hp₀` is norm-nonexpansive. -/
theorem norm_goalActiveProj_le (hp₀ : p₀ ≤ p) (α : EuclideanSpace ℝ (Fin p)) :
    ‖goalActiveProj hp₀ α‖ ≤ ‖α‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; refine Real.sqrt_le_sqrt ?_
  have hsum : (∑ j : Fin p₀, ‖(goalActiveProj hp₀ α).ofLp j‖ ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < p₀), ‖α.ofLp j‖ ^ 2 := by
    rw [← map_prefixFinEmb_eq_filter hp₀, Finset.sum_map]; rfl
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg (fun j : Fin p ↦ sq_nonneg ‖α.ofLp j‖)

/-- Continuous linear map packaging of `goalActiveProj hp₀`. -/
noncomputable def goalActiveProjCLM (hp₀ : p₀ ≤ p) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p₀) :=
  LinearMap.mkContinuous
    { toFun := goalActiveProj hp₀, map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
    1 (fun α ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_goalActiveProj_le hp₀ α)

theorem goalActiveProjCLM_def (hp₀ : p₀ ≤ p) : ⇑(goalActiveProjCLM hp₀) = goalActiveProj hp₀ := rfl

@[simp, grind =]
theorem goalActiveProjCLM_apply (hp₀ : p₀ ≤ p) (α : EuclideanSpace ℝ (Fin p)) :
    goalActiveProjCLM hp₀ α = goalActiveProj hp₀ α := rfl

/-- Continuous linear map packaging of `goalActiveEmbed hp₀`. -/
noncomputable def goalActiveEmbedCLM (hp₀ : p₀ ≤ p) :
    EuclideanSpace ℝ (Fin p₀) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := goalActiveEmbed hp₀
      map_add' := fun _ _ ↦ by ext j; by_cases hj : j.1 < p₀ <;> simp [hj]
      map_smul' := fun _ _ ↦ by ext j; by_cases hj : j.1 < p₀ <;> simp [hj] }
    1 (fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_goalActiveEmbed, le_rfl])

theorem goalActiveEmbedCLM_def (hp₀ : p₀ ≤ p) :
    ⇑(goalActiveEmbedCLM hp₀) = goalActiveEmbed hp₀ := rfl

@[simp, grind =]
theorem goalActiveEmbedCLM_apply (hp₀ : p₀ ≤ p) (α_A : EuclideanSpace ℝ (Fin p₀)) :
    goalActiveEmbedCLM hp₀ α_A = goalActiveEmbed hp₀ α_A := rfl

/-- `goalActiveEmbed hp₀ (goalActiveProj hp₀ α) = α` holds iff all inactive coordinates vanish. -/
theorem goalActiveEmbed_goalActiveProj_eq_iff (hp₀ : p₀ ≤ p) (α : EuclideanSpace ℝ (Fin p)) :
    goalActiveEmbed hp₀ (goalActiveProj hp₀ α) = α ↔
      ∀ j : Fin p, p₀ ≤ j.1 → α.ofLp j = 0 := by
  refine ⟨fun heq j hj ↦ ?_, fun hzero ↦ ?_⟩
  · simpa [not_lt.mpr hj] using (congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp j) heq).symm
  · ext j; by_cases hj : j.1 < p₀
    · simp [hj]
    · simp [hj, hzero j (not_lt.mp hj)]

end ActiveSubspaceProjections

/-! ### 2. Logistic Cumulant, Logit Link, and Sharp Taylor Remainder Bounds -/

section LogisticCumulantAndLogit

/-- The logistic cumulant (log-partition) function $\phi(t) = \log(1 + e^t)$. -/
noncomputable def logisticCumulant (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

theorem logisticCumulant_def (t : ℝ) : logisticCumulant t = Real.log (1 + Real.exp t) := rfl

@[simp, grind =]
theorem logisticCumulant_zero : logisticCumulant 0 = Real.log 2 := by
  rw [logisticCumulant_def, Real.exp_zero]; norm_num

/-- Strict positivity $\phi(t) > 0$ for every $t \in \mathbb{R}$. -/
theorem logisticCumulant_pos (t : ℝ) : 0 < logisticCumulant t :=
  Real.log_pos (by linarith [Real.exp_pos t])

/-- The binary logit link function $\mathrm{logit}(q) = \log(q / (1 - q))$. -/
noncomputable def logit (q : ℝ) : ℝ := Real.log (q / (1 - q))

theorem logit_def (q : ℝ) : logit q = Real.log (q / (1 - q)) := rfl

/-- Left-inverse identity $\mathrm{logit}(\sigma(\eta)) = \eta$. -/
@[simp, grind =]
theorem logit_sigmoid (η : ℝ) : logit (Real.sigmoid η) = η :=
  Real.log_sigmoid_div_one_sub η

/-- Right-inverse identity $\sigma(\mathrm{logit}(q)) = q$ for $q \in (0, 1)$. -/
@[simp, grind =]
theorem sigmoid_logit {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sigmoid (logit q) = q := Real.sigmoid_log_div_one_sub hq.1 hq.2

/-- Linear-predictor logistic propensity score $\pi(x, \alpha) = \sigma(x^{\mathsf{T}} \alpha)$. -/
noncomputable def propensityScoreLinear {p : ℕ} (x α : Fin p → ℝ) : ℝ := Real.sigmoid (x ⬝ᵥ α)

theorem propensityScoreLinear_def {p : ℕ} (x α : Fin p → ℝ) :
    propensityScoreLinear x α = Real.sigmoid (x ⬝ᵥ α) := rfl

@[simp, grind =]
theorem logit_propensityScoreLinear {p : ℕ} (x α : Fin p → ℝ) :
    logit (propensityScoreLinear x α) = x ⬝ᵥ α := logit_sigmoid (x ⬝ᵥ α)

/-- Every linear logistic propensity score lies strictly in `(0, 1)`. -/
theorem propensityScoreLinear_mem_Ioo {p : ℕ} (x α : Fin p → ℝ) :
    propensityScoreLinear x α ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- First derivative of the logistic cumulant: $\phi'(t) = \sigma(t)$. -/
theorem hasDerivAt_logisticCumulant (t : ℝ) : HasDerivAt logisticCumulant (Real.sigmoid t) t :=
  Real.hasDerivAt_log_one_add_exp t

/-- Closed-form first derivative `deriv logisticCumulant = Real.sigmoid`. -/
theorem deriv_logisticCumulant : deriv logisticCumulant = Real.sigmoid :=
  funext fun t ↦ (hasDerivAt_logisticCumulant t).deriv

/-- The logistic variance weight $\phi''(t) = \sigma(t)(1 - \sigma(t))$ lies in $(0, 1/4]$. -/
theorem sigmoid_mul_one_sub_mem_Ioc (t : ℝ) :
    Real.sigmoid t * (1 - Real.sigmoid t) ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
  ⟨mul_pos (Real.sigmoid_pos t) (sub_pos.mpr (Real.sigmoid_lt_one t)),
    by nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]⟩

/-- Exact third derivative of the logistic cumulant:
$\frac{d}{dt}[\sigma(t)(1 - \sigma(t))] = \sigma(t)(1 - \sigma(t))(1 - 2\sigma(t))$. -/
theorem hasDerivAt_sigmoid_mul_one_sub (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sigmoid s * (1 - Real.sigmoid s))
      (Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)) t := by
  have h1 := Real.hasDerivAt_sigmoid t
  have h2 : HasDerivAt (fun s ↦ 1 - Real.sigmoid s)
      (-(Real.sigmoid t * (1 - Real.sigmoid t))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

/-- Pointwise evaluation of `deriv (fun s ↦ Real.sigmoid s * (1 - Real.sigmoid s))`. -/
theorem deriv_sigmoid_mul_one_sub (t : ℝ) :
    deriv (fun s ↦ Real.sigmoid s * (1 - Real.sigmoid s)) t =
      Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t) :=
  (hasDerivAt_sigmoid_mul_one_sub t).deriv

/-- Uniform third-derivative bound $|\phi'''(t)| \le 1/4$ for all $t \in \mathbb{R}$. -/
theorem abs_deriv_sigmoid_mul_one_sub_le (t : ℝ) :
    |deriv (fun s ↦ Real.sigmoid s * (1 - Real.sigmoid s)) t| ≤ 1 / 4 := by
  rw [deriv_sigmoid_mul_one_sub, abs_mul, abs_of_pos (sigmoid_mul_one_sub_mem_Ioc t).1]
  have h2 : |1 - 2 * Real.sigmoid t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.sigmoid_le_one t], by linarith [Real.sigmoid_nonneg t]⟩
  nlinarith [(sigmoid_mul_one_sub_mem_Ioc t).2, abs_nonneg (1 - 2 * Real.sigmoid t)]

private lemma nonneg_of_deriv_nonneg_on_Ici {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hderiv : ∀ u : ℝ, HasDerivAt g (g' u) u) (hnonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ g' u)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ g u := by
  have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hderiv x).differentiableAt.continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hderiv x).deriv.symm ▸ hnonneg x (interior_subset hx))
  simpa only [hg0] using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu

private lemma abs_le_of_deriv_abs_le_on_Ici {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hdf : ∀ x : ℝ, HasDerivAt f (f' x) x) {C : ℝ} (k : ℕ)
    (hbd : ∀ x : ℝ, 0 ≤ x → |f' x| ≤ C * x ^ k) {u : ℝ} (hu : 0 ≤ u) :
    |f u| ≤ (C / (k + 1 : ℝ)) * u ^ (k + 1) := by
  have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  have hpow : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (C / (k + 1 : ℝ)) * y ^ (k + 1)) (C * x ^ k) x :=
    fun x ↦ ((hasDerivAt_pow (k + 1) x).const_mul (C / (k + 1 : ℝ))).congr_deriv
      (by push_cast; field_simp [hk_ne])
  have hup := nonneg_of_deriv_nonneg_on_Ici
    (g := fun x ↦ (C / (k + 1 : ℝ)) * x ^ (k + 1) - f x) (by simp [hf0])
    (fun x ↦ (hpow x).sub (hdf x)) (fun x hx ↦ by linarith [(abs_le.mp (hbd x hx)).2]) hu
  have hlo := nonneg_of_deriv_nonneg_on_Ici
    (g := fun x ↦ (C / (k + 1 : ℝ)) * x ^ (k + 1) + f x) (by simp [hf0])
    (fun x ↦ (hpow x).add (hdf x)) (fun x hx ↦ by linarith [(abs_le.mp (hbd x hx)).1]) hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma logisticCumulant_ray_bounds (t σ u : ℝ) (hσ : σ = 1 ∨ σ = -1) (hu : 0 ≤ u) :
    logisticCumulant (t + σ * u) - logisticCumulant t - Real.sigmoid t * (σ * u) ∈
        Set.Icc (0 : ℝ) ((1 / 8 : ℝ) * u ^ 2) ∧
      |logisticCumulant (t + σ * u) - logisticCumulant t - Real.sigmoid t * (σ * u) -
          (1 / 2 : ℝ) * (Real.sigmoid t * (1 - Real.sigmoid t)) * u ^ 2| ≤
        (1 / 24 : ℝ) * u ^ 3 := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlin : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ t + σ * x) σ s := fun s ↦
    (((hasDerivAt_id' s).const_mul σ).const_add t).congr_deriv (by ring)
  let g₀ : ℝ → ℝ := fun s ↦ logisticCumulant (t + σ * s)
  let g₁ : ℝ → ℝ := fun s ↦ σ * Real.sigmoid (t + σ * s)
  let g₂ : ℝ → ℝ := fun s ↦ Real.sigmoid (t + σ * s) * (1 - Real.sigmoid (t + σ * s))
  let g₃ : ℝ → ℝ := fun s ↦ σ * (g₂ s * (1 - 2 * Real.sigmoid (t + σ * s)))
  have hd0 : ∀ s, HasDerivAt g₀ (g₁ s) s := fun s ↦ by
    convert (hasDerivAt_logisticCumulant (t + σ * s)).comp s (hlin s) using 1
    · rfl
    · dsimp only [g₁]; ring
  have hd1 : ∀ s, HasDerivAt g₁ (g₂ s) s := fun s ↦ by
    convert ((Real.hasDerivAt_sigmoid (t + σ * s)).comp s (hlin s)).const_mul σ using 1
    · rfl
    · dsimp only [g₂]
      calc Real.sigmoid (t + σ * s) * (1 - Real.sigmoid (t + σ * s))
          = Real.sigmoid (t + σ * s) * (1 - Real.sigmoid (t + σ * s)) * σ ^ 2 := by
              rw [hσ_sq, mul_one]
        _ = _ := by ring
  have hd2 : ∀ s, HasDerivAt g₂ (g₃ s) s := fun s ↦ by
    convert (hasDerivAt_sigmoid_mul_one_sub (t + σ * s)).comp s (hlin s) using 1
    · rfl
    · dsimp only [g₂, g₃]; ring
  let R₁ : ℝ → ℝ := fun s ↦ g₁ s - g₁ 0
  let R₀ : ℝ → ℝ := fun s ↦ g₀ s - g₀ 0 - g₁ 0 * s
  have hdR₁ : ∀ s, HasDerivAt R₁ (g₂ s) s := fun s ↦ (hd1 s).sub_const (g₁ 0)
  have hdR₀ : ∀ s, HasDerivAt R₀ (R₁ s) s := fun s ↦
    ((hd0 s).sub_const (g₀ 0)).sub (((hasDerivAt_id' s).const_mul (g₁ 0)).congr_deriv (by ring))
  have hR₀_nn : 0 ≤ R₀ u := nonneg_of_deriv_nonneg_on_Ici (by simp [R₀]) hdR₀
    (fun s hs ↦ nonneg_of_deriv_nonneg_on_Ici (by simp [R₁]) hdR₁
      (fun _ _ ↦ (sigmoid_mul_one_sub_mem_Ioc _).1.le) hs) hu
  have hR₁_bd : ∀ s, 0 ≤ s → |R₁ s| ≤ (1 / 4 : ℝ) * s ^ 1 := fun s hs ↦ by
    simpa using abs_le_of_deriv_abs_le_on_Ici (f := R₁) (by simp [R₁]) hdR₁ (C := 1 / 4) 0
      (fun _ _ ↦ by rw [pow_zero, mul_one, abs_of_pos (sigmoid_mul_one_sub_mem_Ioc _).1]; exact
        (sigmoid_mul_one_sub_mem_Ioc _).2) hs
  have hR₀_bd : |R₀ u| ≤ (1 / 8 : ℝ) * u ^ 2 := by
    simpa only [Nat.cast_one, show (1 / 4 : ℝ) / (1 + 1) = 1 / 8 by norm_num] using
      abs_le_of_deriv_abs_le_on_Ici (f := R₀) (by simp [R₀]) hdR₀ (C := 1 / 4) 1 hR₁_bd hu
  let Q₂ : ℝ → ℝ := fun s ↦ g₂ s - g₂ 0
  let Q₁ : ℝ → ℝ := fun s ↦ g₁ s - g₁ 0 - g₂ 0 * s
  let Q₀ : ℝ → ℝ := fun s ↦ g₀ s - g₀ 0 - g₁ 0 * s - (1 / 2 : ℝ) * g₂ 0 * s ^ 2
  have hdQ₂ : ∀ s, HasDerivAt Q₂ (g₃ s) s := fun s ↦ (hd2 s).sub_const (g₂ 0)
  have hdQ₁ : ∀ s, HasDerivAt Q₁ (Q₂ s) s := fun s ↦
    ((hd1 s).sub_const (g₁ 0)).sub (((hasDerivAt_id' s).const_mul (g₂ 0)).congr_deriv (by ring))
  have hdQ₀ : ∀ s, HasDerivAt Q₀ (Q₁ s) s := fun s ↦
    (((hd0 s).sub_const (g₀ 0)).sub
      (((hasDerivAt_id' s).const_mul (g₁ 0)).congr_deriv (by ring))).sub
      (((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * g₂ 0)).congr_deriv (by ring))
  have hg₃_bd : ∀ s, 0 ≤ s → |g₃ s| ≤ (1 / 4 : ℝ) * s ^ 0 := fun s _ ↦ by
    rw [pow_zero, mul_one, abs_mul, hσ_abs, one_mul]
    simpa only [g₂, deriv_sigmoid_mul_one_sub] using abs_deriv_sigmoid_mul_one_sub_le (t + σ * s)
  have hQ₂_bd : ∀ s, 0 ≤ s → |Q₂ s| ≤ (1 / 4 : ℝ) * s ^ 1 := fun s hs ↦ by
    simpa using abs_le_of_deriv_abs_le_on_Ici (f := Q₂) (by simp [Q₂]) hdQ₂ 0 hg₃_bd hs
  have hQ₁_bd : ∀ s, 0 ≤ s → |Q₁ s| ≤ (1 / 8 : ℝ) * s ^ 2 := fun s hs ↦ by
    simpa only [Nat.cast_one, show (1 / 4 : ℝ) / (1 + 1) = 1 / 8 by norm_num] using
      abs_le_of_deriv_abs_le_on_Ici (f := Q₁) (by simp [Q₁]) hdQ₁ 1 hQ₂_bd hs
  have hQ₀_bd : |Q₀ u| ≤ (1 / 24 : ℝ) * u ^ 3 := by
    simpa only [Nat.cast_ofNat, show (1 / 8 : ℝ) / (2 + 1) = 1 / 24 by norm_num] using
      abs_le_of_deriv_abs_le_on_Ici (f := Q₀) (by simp [Q₀]) hdQ₀ 2 hQ₁_bd hu
  have hR₀_eq : R₀ u =
      logisticCumulant (t + σ * u) - logisticCumulant t - Real.sigmoid t * (σ * u) := by
    simp only [R₀, g₀, g₁, mul_zero, add_zero]; ring
  have hQ₀_eq : Q₀ u = logisticCumulant (t + σ * u) - logisticCumulant t -
      Real.sigmoid t * (σ * u) - (1 / 2 : ℝ) * (Real.sigmoid t * (1 - Real.sigmoid t)) * u ^ 2 := by
    simp only [Q₀, g₀, g₁, g₂, mul_zero, add_zero]; ring
  exact ⟨⟨hR₀_eq ▸ hR₀_nn, hR₀_eq ▸ (le_abs_self _).trans hR₀_bd⟩, hQ₀_eq ▸ hQ₀_bd⟩

/-- **Sharp two-sided quadratic Taylor remainder bound for `logisticCumulant`**:
for all $t, \delta \in \mathbb{R}$,
$\left|\phi(t + \delta) - \phi(t) - \sigma(t)\delta - \frac{1}{2}\sigma(t)(1 - \sigma(t))\delta^2
\right| \le \min\left(\frac{1}{8}\delta^2, \frac{1}{24}|\delta|^3\right)$. -/
theorem abs_logisticCumulant_taylor_quad_le (t δ : ℝ) :
    |logisticCumulant (t + δ) - logisticCumulant t - Real.sigmoid t * δ -
        (1 / 2 : ℝ) * (Real.sigmoid t * (1 - Real.sigmoid t)) * δ ^ 2| ≤
      min ((1 / 8 : ℝ) * δ ^ 2) ((1 / 24 : ℝ) * |δ| ^ 3) := by
  obtain ⟨⟨hlo, hhi⟩, hcub⟩ :
      logisticCumulant (t + δ) - logisticCumulant t - Real.sigmoid t * δ ∈
          Set.Icc (0 : ℝ) ((1 / 8 : ℝ) * δ ^ 2) ∧
        |logisticCumulant (t + δ) - logisticCumulant t - Real.sigmoid t * δ -
            (1 / 2 : ℝ) * (Real.sigmoid t * (1 - Real.sigmoid t)) * δ ^ 2| ≤
          (1 / 24 : ℝ) * |δ| ^ 3 := by
    by_cases hδ : 0 ≤ δ
    · simpa [abs_of_nonneg hδ] using logisticCumulant_ray_bounds t 1 δ (Or.inl rfl) hδ
    · have h := logisticCumulant_ray_bounds t (-1) (-δ) (Or.inr rfl) (by linarith)
      rw [show (-1 : ℝ) * (-δ) = δ by ring, neg_sq δ, ← abs_of_neg (not_le.mp hδ)] at h; exact h
  refine le_min ?_ hcub
  have hq0 : 0 ≤ (1 / 2 : ℝ) * (Real.sigmoid t * (1 - Real.sigmoid t)) * δ ^ 2 := by
    have hp := (sigmoid_mul_one_sub_mem_Ioc t).1; positivity
  have hq1 : (1 / 2 : ℝ) * (Real.sigmoid t * (1 - Real.sigmoid t)) * δ ^ 2 ≤
      (1 / 8 : ℝ) * δ ^ 2 := by nlinarith [(sigmoid_mul_one_sub_mem_Ioc t).2, sq_nonneg δ]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LogisticCumulantAndLogit

end Papers.arxiv_2310_00250
