module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Root and Mark Kon, "The Topology of Negatively Associated Distributions",
arXiv:2304.09737 (Probab. Math. Statist. Vol. 44, 2024, pp. 157-178),
https://arxiv.org/abs/2304.09737. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Independence.NegativeAssociation

import PaperLib.MeasureTheory.Measure.TotalVariationTopology

/-!
# Foundational Definitions, Layer-Cake Reduction, and Strictly Negatively Associated Laws

Foundational definitions and uniform strict negative association witnesses for Root and Kon,
*The Topology of Negatively Associated Distributions* (`arXiv:2304.09737v1`): negative and strict
negative correlation/association, canonical distribution sets on `ℝ^n`, subspaces `X ⊆ ℝ^n`, and
`{0, 1}^n`, the upper-set layer-cake reduction for monotone functions on finite Boolean cubes, the
full-support strictly negatively associated distribution `ProbabilityTheory.strictlyNAMeasureBool`,
and uniform strict negative association pushforwards on bounding-box cornered subsets.

## Main declarations

* `ProbabilityTheory.IsNegCorrelated`, `ProbabilityTheory.IsStrictlyNegCorrelated`,
  `ProbabilityTheory.IsStrictlyNegAssociated`.
* `ProbabilityTheory.negCorrelatedSetReal`, `ProbabilityTheory.negAssociatedSetReal`,
  `ProbabilityTheory.strictlyNegAssociatedSetReal`, `ProbabilityTheory.negCorrelatedSet`,
  `ProbabilityTheory.strictlyNegCorrelatedSet`, `ProbabilityTheory.negAssociatedSet`,
  `ProbabilityTheory.strictlyNegAssociatedSet`.
* `ProbabilityTheory.booleanCubeVal`, `ProbabilityTheory.booleanCubeSet`,
  `ProbabilityTheory.negCorrelatedSetBool`, `ProbabilityTheory.strictlyNegCorrelatedSetBool`,
  `ProbabilityTheory.negAssociatedSetBool`, `ProbabilityTheory.strictlyNegAssociatedSetBool`.
* `ProbabilityTheory.monotone_eq_const_add_sum_upperSet_indicator`,
  `ProbabilityTheory.covariance_eq_sum_upperSet_of_monotone`,
  `ProbabilityTheory.isNegAssociated_bool_iff_upperSet`,
  `ProbabilityTheory.covariance_le_neg_of_forall_upperSet_le_neg`.
* `ProbabilityTheory.hammingWeight`, `ProbabilityTheory.strictlyNAWeight`,
  `ProbabilityTheory.strictlyNAMeasureBool`, `ProbabilityTheory.strictlyNAMeasureBool_pos`,
  `ProbabilityTheory.strictlyNAMeasureBool_upperSet_cov_le`,
  `ProbabilityTheory.exists_strictlyNegAssociated_bool_uniform`,
  `ProbabilityTheory.exists_strictlyNegAssociated_real_uniform`,
  `ProbabilityTheory.exists_strictlyNegAssociated_real_uniform_essSup`.
* `ProbabilityTheory.IsBoundingBoxCornered`,
  `ProbabilityTheory.exists_uniform_negAssociated_on_boundingBoxCornered`.

## Source correspondence

* Section 1 and Section 2.1–2.2 in `arXiv:2304.09737v1`: `IsNegCorrelated`,
  `IsStrictlyNegCorrelated`,
  `IsStrictlyNegAssociated`, and canonical distribution classes on `ℝ^n`, `X ⊆ ℝ^n`, and `{0, 1}^n`.
* Section 2.1, `\label{strictNAexist}` in `arXiv:2304.09737v1`: `strictlyNAMeasureBool`,
  `exists_strictlyNegAssociated_bool_uniform`, `exists_strictlyNegAssociated_real_uniform`,
  `exists_strictlyNegAssociated_real_uniform_essSup`.

## Formalization Notes

* Formalization note on `\label{strictNAexist}` (`arXiv:2304.09737v1`, Section 2.1): for `n ≥ 3`,
  a distribution supported solely on `{x ∈ {0, 1}^n | ∑ i, x_i = 1}` assigns zero expectation to
  multi-coordinate monotone products such as `f(x_1, x_2) = x_1 x_2` (which have range variation `1`
  on `{0, 1}^2` while vanishing almost surely). Constructing the witness via the full-support law
  `strictlyNAMeasureBool` establishes the statement simultaneously for cube-range variation and for
  `μ`-essential variation across all disjoint index subsets.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_09737

open ProbabilityTheory

/-! ### 1. Negative correlation and strict negative correlation / association -/

section CorrelationAndStrictAssociation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An indexed real-valued random family `X : ι → Ω → ℝ` is **negatively correlated** under `P`
if every coordinate is integrable and every distinct pair has integrable product with
`∫ X i * X j ∂P ≤ (∫ X i ∂P) * (∫ X j ∂P)`. -/
def IsNegCorrelated {ι : Type*} (X : ι → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  (∀ i, Integrable (X i) P) ∧ ∀ ⦃i j : ι⦄, i ≠ j →
    Integrable (fun ω ↦ X i ω * X j ω) P ∧ ∫ ω, X i ω * X j ω ∂P ≤ (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P)

theorem isNegCorrelated_def {ι : Type*} (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsNegCorrelated X P = ((∀ i, Integrable (X i) P) ∧ ∀ ⦃i j : ι⦄, i ≠ j →
      Integrable (fun ω ↦ X i ω * X j ω) P ∧
        ∫ ω, X i ω * X j ω ∂P ≤ (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P)) := by rfl

@[grind =]
theorem isNegCorrelated_iff {ι : Type*} {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsNegCorrelated X P ↔ (∀ i, Integrable (X i) P) ∧ ∀ ⦃i j : ι⦄, i ≠ j →
      Integrable (fun ω ↦ X i ω * X j ω) P ∧
        ∫ ω, X i ω * X j ω ∂P ≤ (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P) := by rfl

/-- An indexed real-valued random family `X : ι → Ω → ℝ` is **strictly negatively correlated**
under `P` if every coordinate is integrable and every distinct pair has integrable product with
`∫ X i * X j ∂P < (∫ X i ∂P) * (∫ X j ∂P)`. -/
def IsStrictlyNegCorrelated {ι : Type*} (X : ι → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  (∀ i, Integrable (X i) P) ∧ ∀ ⦃i j : ι⦄, i ≠ j →
    Integrable (fun ω ↦ X i ω * X j ω) P ∧ ∫ ω, X i ω * X j ω ∂P < (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P)

theorem isStrictlyNegCorrelated_def {ι : Type*} (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsStrictlyNegCorrelated X P = ((∀ i, Integrable (X i) P) ∧ ∀ ⦃i j : ι⦄, i ≠ j →
      Integrable (fun ω ↦ X i ω * X j ω) P ∧
        ∫ ω, X i ω * X j ω ∂P < (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P)) := by rfl

@[grind =]
theorem isStrictlyNegCorrelated_iff {ι : Type*} {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsStrictlyNegCorrelated X P ↔ (∀ i, Integrable (X i) P) ∧ ∀ ⦃i j : ι⦄, i ≠ j →
      Integrable (fun ω ↦ X i ω * X j ω) P ∧
        ∫ ω, X i ω * X j ω ∂P < (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P) := by rfl

/-- Strict negative correlation implies negative correlation. -/
theorem IsStrictlyNegCorrelated.isNegCorrelated {ι : Type*} {X : ι → Ω → ℝ} {P : Measure Ω}
    (h : IsStrictlyNegCorrelated X P) : IsNegCorrelated X P :=
  ⟨h.1, fun _ _ hij ↦ ⟨(h.2 hij).1, (h.2 hij).2.le⟩⟩

/-- An indexed family `X : ∀ i, Ω → α i` of preordered random elements is **strictly negatively
associated** under `P` if all disjoint-block monotone measurable square-integrable compositions
that are not `P`-almost everywhere constant have strictly negative covariance. -/
def IsStrictlyNegAssociated {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ ⦃A B : Finset ι⦄, Disjoint A B →
    ∀ ⦃f : ((i : A) → α i.1) → ℝ⦄ ⦃g : ((i : B) → α i.1) → ℝ⦄,
      Monotone f → Monotone g → Measurable f → Measurable g →
      MemLp (fun ω ↦ f (fun i ↦ X i.1 ω)) 2 P → MemLp (fun ω ↦ g (fun i ↦ X i.1 ω)) 2 P →
      (¬ ∃ c, (fun ω ↦ f (fun i ↦ X i.1 ω)) =ᵐ[P] fun _ ↦ c) →
      (¬ ∃ c, (fun ω ↦ g (fun i ↦ X i.1 ω)) =ᵐ[P] fun _ ↦ c) →
      cov[fun ω ↦ f (fun i ↦ X i.1 ω), fun ω ↦ g (fun i ↦ X i.1 ω); P] < 0

theorem isStrictlyNegAssociated_def {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, MeasurableSpace (α i)] (X : ∀ i, Ω → α i) (P : Measure Ω) :
    IsStrictlyNegAssociated X P = ∀ ⦃A B : Finset ι⦄, Disjoint A B →
      ∀ ⦃f : ((i : A) → α i.1) → ℝ⦄ ⦃g : ((i : B) → α i.1) → ℝ⦄,
        Monotone f → Monotone g → Measurable f → Measurable g →
        MemLp (fun ω ↦ f (fun i ↦ X i.1 ω)) 2 P → MemLp (fun ω ↦ g (fun i ↦ X i.1 ω)) 2 P →
        (¬ ∃ c, (fun ω ↦ f (fun i ↦ X i.1 ω)) =ᵐ[P] fun _ ↦ c) →
        (¬ ∃ c, (fun ω ↦ g (fun i ↦ X i.1 ω)) =ᵐ[P] fun _ ↦ c) →
        cov[fun ω ↦ f (fun i ↦ X i.1 ω), fun ω ↦ g (fun i ↦ X i.1 ω); P] < 0 := by rfl

@[grind =]
theorem isStrictlyNegAssociated_iff {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} {P : Measure Ω} :
    IsStrictlyNegAssociated X P ↔ ∀ ⦃A B : Finset ι⦄, Disjoint A B →
      ∀ ⦃f : ((i : A) → α i.1) → ℝ⦄ ⦃g : ((i : B) → α i.1) → ℝ⦄,
        Monotone f → Monotone g → Measurable f → Measurable g →
        MemLp (fun ω ↦ f (fun i ↦ X i.1 ω)) 2 P → MemLp (fun ω ↦ g (fun i ↦ X i.1 ω)) 2 P →
        (¬ ∃ c, (fun ω ↦ f (fun i ↦ X i.1 ω)) =ᵐ[P] fun _ ↦ c) →
        (¬ ∃ c, (fun ω ↦ g (fun i ↦ X i.1 ω)) =ᵐ[P] fun _ ↦ c) →
        cov[fun ω ↦ f (fun i ↦ X i.1 ω), fun ω ↦ g (fun i ↦ X i.1 ω); P] < 0 := by rfl

private lemma covariance_eq_zero_of_ae_const_left {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P) {c : ℝ} (hc : F =ᵐ[P] fun _ ↦ c) :
    cov[F, G; P] = 0 := by
  rw [covariance_eq_sub hF hG]; simp only [Pi.mul_apply]
  have h1 : ∫ ω, F ω ∂P = c := by rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
  have h2 : ∫ ω, F ω * G ω ∂P = c * ∫ ω, G ω ∂P := by
    rw [integral_congr_ae (hc.mono fun _ hω ↦ by rw [hω]), integral_const_mul]
  rw [h1, h2, sub_self]

/-- On a probability space, strict negative association implies negative association. -/
theorem IsStrictlyNegAssociated.isNegAssociated {ι : Type*} {α : ι → Type*}
    [∀ i, Preorder (α i)] [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsStrictlyNegAssociated X P) : IsNegAssociated X P := by
  rw [isNegAssociated_iff]; intro A B hAB f g hf hg hfm hgm hf2 hg2
  by_cases hfc : ∃ c, (fun ω ↦ f (fun i ↦ X i.1 ω)) =ᵐ[P] fun _ ↦ c
  · rcases hfc with ⟨c, hc⟩; exact (covariance_eq_zero_of_ae_const_left hf2 hg2 hc).le
  · by_cases hgc : ∃ c, (fun ω ↦ g (fun i ↦ X i.1 ω)) =ᵐ[P] fun _ ↦ c
    · rcases hgc with ⟨c, hc⟩; rw [covariance_comm]
      exact (covariance_eq_zero_of_ae_const_left hg2 hf2 hc).le
    · exact (h hAB hf hg hfm hgm hf2 hg2 hfc hgc).le

/-- On a probability space, square-integrable real random variables are negatively correlated if
and only if all distinct coordinate pairs have nonpositive covariance. -/
theorem isNegCorrelated_iff_cov_nonpos_of_memLp {ι : Type*} {X : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h2 : ∀ i, MemLp (X i) 2 P) :
    IsNegCorrelated X P ↔ ∀ ⦃i j : ι⦄, i ≠ j → cov[X i, X j; P] ≤ 0 := by
  rw [isNegCorrelated_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ⟨fun i ↦ (h2 i).integrable one_le_two, fun i j hij ↦ ?_⟩⟩
  · rw [covariance_eq_sub (h2 i) (h2 j)]; exact sub_nonpos.mpr (h.2 hij).2
  · refine ⟨(h2 i).integrable_mul (h2 j), ?_⟩
    have hcov := h hij; rw [covariance_eq_sub (h2 i) (h2 j)] at hcov; exact sub_nonpos.mp hcov

/-- On a probability space, square-integrable real random variables are strictly negatively
correlated if and only if all distinct coordinate pairs have strictly negative covariance. -/
theorem isStrictlyNegCorrelated_iff_cov_neg_of_memLp {ι : Type*} {X : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h2 : ∀ i, MemLp (X i) 2 P) :
    IsStrictlyNegCorrelated X P ↔ ∀ ⦃i j : ι⦄, i ≠ j → cov[X i, X j; P] < 0 := by
  rw [isStrictlyNegCorrelated_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ⟨fun i ↦ (h2 i).integrable one_le_two, fun i j hij ↦ ?_⟩⟩
  · rw [covariance_eq_sub (h2 i) (h2 j)]; exact sub_neg.mpr (h.2 hij).2
  · refine ⟨(h2 i).integrable_mul (h2 j), ?_⟩
    have hcov := h hij; rw [covariance_eq_sub (h2 i) (h2 j)] at hcov; exact sub_neg.mp hcov

/-- On a probability space, a negatively associated family of square-integrable real random
variables is negatively correlated. -/
theorem IsNegAssociated.isNegCorrelated_of_memLp {ι : Type*} {X : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsNegAssociated X P) (h2 : ∀ i, MemLp (X i) 2 P) :
    IsNegCorrelated X P :=
  (isNegCorrelated_iff_cov_nonpos_of_memLp h2).mpr fun _ _ hij ↦
    hX.covariance_nonpos hij (h2 _) (h2 _)

/-- On a probability space, a strictly negatively associated family of square-integrable,
non-almost-everywhere-constant real random variables is strictly negatively correlated. -/
theorem IsStrictlyNegAssociated.isStrictlyNegCorrelated_of_memLp {ι : Type*} {X : ι → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsStrictlyNegAssociated X P)
    (h2 : ∀ i, MemLp (X i) 2 P) (hnc : ∀ i, ¬ ∃ c, X i =ᵐ[P] fun _ ↦ c) :
    IsStrictlyNegCorrelated X P := by
  classical
  rw [isStrictlyNegCorrelated_iff_cov_neg_of_memLp h2]; intro i j hij
  let ui : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self i⟩
  let vj : ({j} : Finset ι) := ⟨j, Finset.mem_singleton_self j⟩
  exact hX (Finset.disjoint_singleton.mpr hij) (f := fun x ↦ x ui) (g := fun y ↦ y vj)
    (fun _ _ hxy ↦ hxy ui) (fun _ _ hxy ↦ hxy vj)
    (measurable_pi_apply ui) (measurable_pi_apply vj) (h2 i) (h2 j) (hnc i) (hnc j)

/-- Every deterministic real family `fun i _ ↦ c i` on a probability space is negatively
correlated. -/
theorem isNegCorrelated_const {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P] (c : ι → ℝ) :
    IsNegCorrelated (fun i (_ : Ω) ↦ c i) P :=
  ⟨fun i ↦ integrable_const (c i), fun i j _ ↦ ⟨integrable_const (c i * c j), by simp⟩⟩

end CorrelationAndStrictAssociation

/-! ### 2. Canonical sets of distributions on `ℝ^n`, subspaces `X ⊆ ℝ^n`, and `{0, 1}^n` -/

section CanonicalDistributionSets

/-- The set of negatively correlated Borel probability measures on `Fin n → ℝ`. -/
def negCorrelatedSetReal (n : ℕ) : Set (ProbabilityMeasure (Fin n → ℝ)) :=
  {μ | IsNegCorrelated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ))}

theorem negCorrelatedSetReal_def (n : ℕ) : negCorrelatedSetReal n =
    {μ : ProbabilityMeasure (Fin n → ℝ) |
      IsNegCorrelated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ))} := by rfl

@[simp, grind =] theorem mem_negCorrelatedSetReal_iff {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} :
    μ ∈ negCorrelatedSetReal n ↔ IsNegCorrelated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ)) := by rfl

/-- The set of negatively associated Borel probability measures on `Fin n → ℝ`. -/
def negAssociatedSetReal (n : ℕ) : Set (ProbabilityMeasure (Fin n → ℝ)) :=
  {μ | IsNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ))}

theorem negAssociatedSetReal_def (n : ℕ) : negAssociatedSetReal n =
    {μ : ProbabilityMeasure (Fin n → ℝ) |
      IsNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ))} := by rfl

@[simp, grind =] theorem mem_negAssociatedSetReal_iff {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} :
    μ ∈ negAssociatedSetReal n ↔ IsNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ)) := by rfl

/-- The set of strictly negatively associated Borel probability measures on `Fin n → ℝ`. -/
def strictlyNegAssociatedSetReal (n : ℕ) : Set (ProbabilityMeasure (Fin n → ℝ)) :=
  {μ | IsStrictlyNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ))}

theorem strictlyNegAssociatedSetReal_def (n : ℕ) : strictlyNegAssociatedSetReal n =
    {μ : ProbabilityMeasure (Fin n → ℝ) |
      IsStrictlyNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ))} := by rfl

@[simp, grind =] theorem mem_strictlyNegAssociatedSetReal_iff {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} :
    μ ∈ strictlyNegAssociatedSetReal n ↔
      IsStrictlyNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → ℝ)) := by rfl

/-- The set of negatively correlated probability measures on `X : Set (Fin n → ℝ)`. -/
def negCorrelatedSet {n : ℕ} (X : Set (Fin n → ℝ)) : Set (ProbabilityMeasure ↥X) :=
  {μ | IsNegCorrelated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X)}

theorem negCorrelatedSet_def {n : ℕ} (X : Set (Fin n → ℝ)) : negCorrelatedSet X =
    {μ : ProbabilityMeasure ↥X | IsNegCorrelated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X)} := by
  rfl

@[simp, grind =] theorem mem_negCorrelatedSet_iff {n : ℕ} {X : Set (Fin n → ℝ)}
    {μ : ProbabilityMeasure ↥X} :
    μ ∈ negCorrelatedSet X ↔ IsNegCorrelated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X) := by rfl

/-- The set of strictly negatively correlated probability measures on `X : Set (Fin n → ℝ)`. -/
def strictlyNegCorrelatedSet {n : ℕ} (X : Set (Fin n → ℝ)) : Set (ProbabilityMeasure ↥X) :=
  {μ | IsStrictlyNegCorrelated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X)}

theorem strictlyNegCorrelatedSet_def {n : ℕ} (X : Set (Fin n → ℝ)) : strictlyNegCorrelatedSet X =
    {μ : ProbabilityMeasure ↥X |
      IsStrictlyNegCorrelated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X)} := by rfl

@[simp, grind =] theorem mem_strictlyNegCorrelatedSet_iff {n : ℕ} {X : Set (Fin n → ℝ)}
    {μ : ProbabilityMeasure ↥X} :
    μ ∈ strictlyNegCorrelatedSet X ↔
      IsStrictlyNegCorrelated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X) := by rfl

/-- The set of negatively associated probability measures on `X : Set (Fin n → ℝ)`. -/
def negAssociatedSet {n : ℕ} (X : Set (Fin n → ℝ)) : Set (ProbabilityMeasure ↥X) :=
  {μ | IsNegAssociated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X)}

theorem negAssociatedSet_def {n : ℕ} (X : Set (Fin n → ℝ)) : negAssociatedSet X =
    {μ : ProbabilityMeasure ↥X | IsNegAssociated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X)} := by
  rfl

@[simp, grind =] theorem mem_negAssociatedSet_iff {n : ℕ} {X : Set (Fin n → ℝ)}
    {μ : ProbabilityMeasure ↥X} :
    μ ∈ negAssociatedSet X ↔ IsNegAssociated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X) := by rfl

/-- The set of strictly negatively associated probability measures on `X : Set (Fin n → ℝ)`. -/
def strictlyNegAssociatedSet {n : ℕ} (X : Set (Fin n → ℝ)) : Set (ProbabilityMeasure ↥X) :=
  {μ | IsStrictlyNegAssociated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X)}

theorem strictlyNegAssociatedSet_def {n : ℕ} (X : Set (Fin n → ℝ)) : strictlyNegAssociatedSet X =
    {μ : ProbabilityMeasure ↥X |
      IsStrictlyNegAssociated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X)} := by rfl

@[simp, grind =] theorem mem_strictlyNegAssociatedSet_iff {n : ℕ} {X : Set (Fin n → ℝ)}
    {μ : ProbabilityMeasure ↥X} :
    μ ∈ strictlyNegAssociatedSet X ↔
      IsStrictlyNegAssociated (fun i (x : ↥X) ↦ x.1 i) (μ : Measure ↥X) := by rfl

private lemma monotone_bool_ite {a b : ℝ} (hab : a ≤ b) :
    Monotone (fun u : Bool ↦ if u then b else a) := by
  rintro (_ | _) (_ | _) h
  · exact le_rfl
  · exact hab
  · exact absurd h (by decide)
  · exact le_rfl

private lemma monotone_comp_bool_ite {ι : Type*} {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {f : (ι → ℝ) → ℝ} (hf : Monotone f) :
    Monotone (fun u : ι → Bool ↦ f (fun i ↦ if u i then b i else a i)) :=
  fun _ _ hu ↦ hf fun i ↦ monotone_bool_ite (hab i) (hu i)

/-- Coordinatewise `{0, 1}`-embedding of the Boolean cube `Fin n → Bool` into `Fin n → ℝ`. -/
def booleanCubeVal {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ := fun i ↦ if x i then 1 else 0

theorem booleanCubeVal_def {n : ℕ} (x : Fin n → Bool) :
    booleanCubeVal x = fun i ↦ if x i then 1 else 0 := by rfl

@[simp, grind =] theorem booleanCubeVal_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    booleanCubeVal x i = if x i then 1 else 0 := by rfl

/-- The Euclidean Boolean cube `{0, 1}^n` inside `Fin n → ℝ`. -/
def booleanCubeSet (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i = 0 ∨ x i = 1}

theorem booleanCubeSet_def (n : ℕ) : booleanCubeSet n = {x | ∀ i, x i = 0 ∨ x i = 1} := by rfl

@[simp, grind =] theorem mem_booleanCubeSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ booleanCubeSet n ↔ ∀ i, x i = 0 ∨ x i = 1 := by rfl

/-- The range of `booleanCubeVal` is `booleanCubeSet n`. -/
@[simp]
theorem range_booleanCubeVal (n : ℕ) : Set.range (booleanCubeVal (n := n)) = booleanCubeSet n := by
  ext y; simp only [Set.mem_range, mem_booleanCubeSet_iff]
  refine ⟨fun ⟨x, hx⟩ i ↦ hx ▸ by cases x i <;> simp [booleanCubeVal_apply], fun hy ↦ ?_⟩
  refine ⟨fun i ↦ decide (y i = 1), funext fun i ↦ ?_⟩
  rcases hy i with h | h <;> simp [booleanCubeVal_apply, h]

/-- The embedding `booleanCubeVal` is injective. -/
theorem injective_booleanCubeVal {n : ℕ} : Function.Injective (booleanCubeVal (n := n)) := by
  intro x y h; ext i; have hi := congr_fun h i
  cases hx : x i <;> cases hy : y i <;> simp [booleanCubeVal_apply, hx, hy] at hi ⊢

/-- The embedding `booleanCubeVal` is coordinatewise monotone. -/
theorem monotone_booleanCubeVal {n : ℕ} : Monotone (booleanCubeVal (n := n)) :=
  fun _ _ hxy i ↦ monotone_bool_ite zero_le_one (hxy i)

/-- The embedding `booleanCubeVal` is strictly monotone for the product order. -/
theorem strictMono_booleanCubeVal {n : ℕ} : StrictMono (booleanCubeVal (n := n)) :=
  fun _ _ hxy ↦ lt_of_le_of_ne (monotone_booleanCubeVal hxy.le) (injective_booleanCubeVal.ne hxy.ne)

/-- The embedding `booleanCubeVal` is continuous. -/
theorem continuous_booleanCubeVal {n : ℕ} : Continuous (booleanCubeVal (n := n)) :=
  continuous_of_discreteTopology

/-- The embedding `booleanCubeVal` is measurable. -/
theorem measurable_booleanCubeVal {n : ℕ} : Measurable (booleanCubeVal (n := n)) :=
  continuous_booleanCubeVal.measurable

/-- The Boolean cube `booleanCubeSet n` is compact in `Fin n → ℝ`. -/
theorem isCompact_booleanCubeSet (n : ℕ) : IsCompact (booleanCubeSet n) := by
  rw [← range_booleanCubeVal]; exact isCompact_range continuous_booleanCubeVal

/-- The set of negatively correlated probability measures on `Fin n → Bool`. -/
def negCorrelatedSetBool (n : ℕ) : Set (ProbabilityMeasure (Fin n → Bool)) :=
  {μ | IsNegCorrelated (fun i x ↦ if x i then (1 : ℝ) else 0) (μ : Measure (Fin n → Bool))}

theorem negCorrelatedSetBool_def (n : ℕ) : negCorrelatedSetBool n =
    {μ : ProbabilityMeasure (Fin n → Bool) |
      IsNegCorrelated (fun i x ↦ if x i then (1 : ℝ) else 0) (μ : Measure (Fin n → Bool))} := by rfl

@[simp, grind =] theorem mem_negCorrelatedSetBool_iff {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ negCorrelatedSetBool n ↔
      IsNegCorrelated (fun i x ↦ if x i then (1 : ℝ) else 0) (μ : Measure (Fin n → Bool)) := by rfl

/-- The set of strictly negatively correlated probability measures on `Fin n → Bool`. -/
def strictlyNegCorrelatedSetBool (n : ℕ) : Set (ProbabilityMeasure (Fin n → Bool)) :=
  {μ | IsStrictlyNegCorrelated (fun i x ↦ if x i then (1 : ℝ) else 0) (μ : Measure (Fin n → Bool))}

theorem strictlyNegCorrelatedSetBool_def (n : ℕ) : strictlyNegCorrelatedSetBool n =
    {μ : ProbabilityMeasure (Fin n → Bool) |
      IsStrictlyNegCorrelated (fun i x ↦ if x i then (1 : ℝ) else 0)
        (μ : Measure (Fin n → Bool))} := by rfl

@[simp, grind =] theorem mem_strictlyNegCorrelatedSetBool_iff {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ strictlyNegCorrelatedSetBool n ↔
      IsStrictlyNegCorrelated (fun i x ↦ if x i then (1 : ℝ) else 0)
        (μ : Measure (Fin n → Bool)) := by rfl

/-- The set of negatively associated probability measures on `Fin n → Bool`. -/
def negAssociatedSetBool (n : ℕ) : Set (ProbabilityMeasure (Fin n → Bool)) :=
  {μ | IsNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → Bool))}

theorem negAssociatedSetBool_def (n : ℕ) : negAssociatedSetBool n =
    {μ : ProbabilityMeasure (Fin n → Bool) |
      IsNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → Bool))} := by rfl

@[simp, grind =] theorem mem_negAssociatedSetBool_iff {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ negAssociatedSetBool n ↔ IsNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → Bool)) := by
  rfl

/-- The set of strictly negatively associated probability measures on `Fin n → Bool`. -/
def strictlyNegAssociatedSetBool (n : ℕ) : Set (ProbabilityMeasure (Fin n → Bool)) :=
  {μ | IsStrictlyNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → Bool))}

theorem strictlyNegAssociatedSetBool_def (n : ℕ) : strictlyNegAssociatedSetBool n =
    {μ : ProbabilityMeasure (Fin n → Bool) |
      IsStrictlyNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → Bool))} := by rfl

@[simp, grind =] theorem mem_strictlyNegAssociatedSetBool_iff {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ strictlyNegAssociatedSetBool n ↔
      IsStrictlyNegAssociated (fun i x ↦ x i) (μ : Measure (Fin n → Bool)) := by rfl

private lemma memLp_two_of_finite_domain {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) : MemLp f 2 μ := by
  classical
  let _ := Fintype.ofFinite Ω
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ y : Ω, |f y|)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x)

private lemma integrable_of_finite_domain {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) :
    Integrable f μ := (memLp_two_of_finite_domain f).integrable one_le_two

/-- Every negatively associated probability measure on `Fin n → Bool` is negatively correlated. -/
theorem negAssociatedSetBool_subset_negCorrelatedSetBool (n : ℕ) :
    negAssociatedSetBool n ⊆ negCorrelatedSetBool n := fun _ hμ ↦
  IsNegAssociated.isNegCorrelated_of_memLp
    ((mem_negAssociatedSetBool_iff.mp hμ).comp_monotone_coord (fun _ b ↦ if b then (1 : ℝ) else 0)
      (fun _ ↦ monotone_bool_ite zero_le_one) (fun _ ↦ Measurable.of_discrete))
    fun _ ↦ memLp_two_of_finite_domain _

/-- On any compact subset `X ⊆ Fin n → ℝ`, every negatively associated probability measure is
negatively correlated. -/
theorem negAssociatedSet_subset_negCorrelatedSet_of_isCompact {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) : negAssociatedSet X ⊆ negCorrelatedSet X := by
  intro μ hμ; obtain ⟨C, hC⟩ := hX.isBounded.subset_closedBall 0
  refine IsNegAssociated.isNegCorrelated_of_memLp (mem_negAssociatedSet_iff.mp hμ) fun i ↦
    MemLp.of_bound ((continuous_apply i).comp continuous_subtype_val).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ (norm_le_pi_norm x.1 i).trans ?_)
  simpa [Metric.mem_closedBall, dist_zero_right] using hC x.2

private def realToBool (t : ℝ) : Bool := decide (1 ≤ t)

private lemma monotone_realToBool : Monotone realToBool := fun s t hst ↦ by
  dsimp [realToBool]; by_cases hs : 1 ≤ s
  · simp [hs, hs.trans hst]
  · simp [hs]

private lemma measurable_realToBool : Measurable realToBool := by
  refine measurable_to_countable' fun b ↦ ?_; cases b
  · rw [show realToBool ⁻¹' {false} = Set.Iio (1 : ℝ) by ext; simp [realToBool]]
    exact measurableSet_Iio
  · rw [show realToBool ⁻¹' {true} = Set.Ici (1 : ℝ) by ext; simp [realToBool]]
    exact measurableSet_Ici

private lemma realToBool_booleanCubeVal {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    realToBool (booleanCubeVal x i) = x i := by
  cases hx : x i <;> simp [realToBool, booleanCubeVal_apply, hx]

private def liftBoolFunc {ι : Type*} (f : (ι → Bool) → ℝ) (z : ι → ℝ) : ℝ :=
  f (fun i ↦ realToBool (z i))

private lemma monotone_liftBoolFunc {ι : Type*} {f : (ι → Bool) → ℝ} (hf : Monotone f) :
    Monotone (liftBoolFunc f) := fun _ _ hz ↦ hf fun i ↦ monotone_realToBool (hz i)

private lemma measurable_liftBoolFunc {ι : Type*} [Finite ι] (f : (ι → Bool) → ℝ) :
    Measurable (liftBoolFunc f) :=
  Measurable.of_discrete.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_realToBool.comp (measurable_pi_apply i))

private lemma measurable_block_real {n : ℕ} {A : Finset (Fin n)} {f : ((i : A) → ℝ) → ℝ}
    (hfm : Measurable f) : Measurable fun y : Fin n → ℝ ↦ f (fun i ↦ y i.1) :=
  hfm.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

private lemma memLp_liftBoolFunc {n : ℕ} {A : Finset (Fin n)}
    (μ : ProbabilityMeasure (Fin n → Bool)) (f : ((i : A) → Bool) → ℝ) :
    MemLp (fun y : Fin n → ℝ ↦ liftBoolFunc f (fun i ↦ y i.1)) 2
      (μ.map booleanCubeVal : Measure (Fin n → ℝ)) := by
  rw [ProbabilityMeasure.toMeasure_map]
  have hae : AEStronglyMeasurable (fun y : Fin n → ℝ ↦ liftBoolFunc f (fun i ↦ y i.1))
      ((μ : Measure (Fin n → Bool)).map booleanCubeVal) :=
    (measurable_block_real (measurable_liftBoolFunc f)).aestronglyMeasurable
  exact (memLp_map_measure_iff hae measurable_booleanCubeVal.aemeasurable).mpr
    (memLp_two_of_finite_domain _)

private lemma ae_const_map_booleanCubeVal_iff {n : ℕ} {μ : ProbabilityMeasure (Fin n → Bool)}
    {H : (Fin n → ℝ) → ℝ} (hHm : Measurable H) :
    (∃ c, H =ᵐ[(μ.map booleanCubeVal : Measure (Fin n → ℝ))] fun _ ↦ c) ↔
      ∃ c, (fun x ↦ H (booleanCubeVal x)) =ᵐ[(μ : Measure (Fin n → Bool))] fun _ ↦ c := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact exists_congr fun c ↦ ae_map_iff measurable_booleanCubeVal.aemeasurable
    (p := fun y ↦ H y = c) (hHm (measurableSet_singleton c))

private lemma cov_map_booleanCubeVal_eq {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    {A B : Finset (Fin n)} {f : ((i : A) → ℝ) → ℝ} {g : ((j : B) → ℝ) → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) :
    cov[fun y ↦ f (fun i ↦ y i.1), fun y ↦ g (fun j ↦ y j.1);
        (μ.map booleanCubeVal : Measure (Fin n → ℝ))] =
      cov[fun x ↦ f (fun i ↦ if x i.1 then 1 else 0), fun x ↦ g (fun j ↦ if x j.1 then 1 else 0);
        (μ : Measure (Fin n → Bool))] := by
  rw [ProbabilityMeasure.toMeasure_map,
    covariance_map_fun (measurable_block_real hfm).aestronglyMeasurable
      (measurable_block_real hgm).aestronglyMeasurable measurable_booleanCubeVal.aemeasurable]
  rfl

/-- A probability measure `μ` on `{0, 1}^n` is negatively associated if and only if its pushforward
`μ.map booleanCubeVal` onto `ℝ^n` is negatively associated. -/
theorem mem_negAssociatedSetBool_iff_map_booleanCubeVal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ negAssociatedSetBool n ↔ μ.map booleanCubeVal ∈ negAssociatedSetReal n := by
  rw [mem_negAssociatedSetBool_iff, mem_negAssociatedSetReal_iff, isNegAssociated_iff,
    isNegAssociated_iff]
  refine ⟨fun hμ A B hAB f g hf hg hfm hgm _ _ ↦ ?_, fun hν A B hAB f g hf hg _ _ _ _ ↦ ?_⟩
  · rw [cov_map_booleanCubeVal_eq μ hfm hgm]
    exact hμ hAB (monotone_comp_bool_ite (fun _ ↦ zero_le_one) hf)
      (monotone_comp_bool_ite (fun _ ↦ zero_le_one) hg)
      Measurable.of_discrete Measurable.of_discrete
      (memLp_two_of_finite_domain _) (memLp_two_of_finite_domain _)
  · have hcov := hν hAB (monotone_liftBoolFunc hf) (monotone_liftBoolFunc hg)
      (measurable_liftBoolFunc f) (measurable_liftBoolFunc g)
      (memLp_liftBoolFunc μ f) (memLp_liftBoolFunc μ g)
    rw [cov_map_booleanCubeVal_eq μ (measurable_liftBoolFunc f) (measurable_liftBoolFunc g)] at hcov
    simpa only [liftBoolFunc, ← booleanCubeVal_apply, realToBool_booleanCubeVal] using hcov

/-- A probability measure `μ` on `{0, 1}^n` is strictly negatively associated if and only if its
pushforward `μ.map booleanCubeVal` onto `ℝ^n` is strictly negatively associated. -/
theorem mem_strictlyNegAssociatedSetBool_iff_map_booleanCubeVal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ strictlyNegAssociatedSetBool n ↔
      μ.map booleanCubeVal ∈ strictlyNegAssociatedSetReal n := by
  rw [mem_strictlyNegAssociatedSetBool_iff, mem_strictlyNegAssociatedSetReal_iff,
    isStrictlyNegAssociated_iff, isStrictlyNegAssociated_iff]
  refine ⟨fun hμ A B hAB f g hf hg hfm hgm _ _ hfc hgc ↦ ?_,
    fun hν A B hAB f g hf hg _ _ _ _ hfc hgc ↦ ?_⟩
  · rw [cov_map_booleanCubeVal_eq μ hfm hgm]
    exact hμ hAB (monotone_comp_bool_ite (fun _ ↦ zero_le_one) hf)
      (monotone_comp_bool_ite (fun _ ↦ zero_le_one) hg)
      Measurable.of_discrete Measurable.of_discrete
      (memLp_two_of_finite_domain _) (memLp_two_of_finite_domain _)
      (fun hc ↦ hfc ((ae_const_map_booleanCubeVal_iff (measurable_block_real hfm)).mpr hc))
      (fun hc ↦ hgc ((ae_const_map_booleanCubeVal_iff (measurable_block_real hgm)).mpr hc))
  · have hcov := hν hAB (monotone_liftBoolFunc hf) (monotone_liftBoolFunc hg)
      (measurable_liftBoolFunc f) (measurable_liftBoolFunc g)
      (memLp_liftBoolFunc μ f) (memLp_liftBoolFunc μ g)
      (fun hc ↦ hfc (by
        have h' := (ae_const_map_booleanCubeVal_iff
          (measurable_block_real (measurable_liftBoolFunc f))).mp hc
        simpa only [liftBoolFunc, realToBool_booleanCubeVal] using h'))
      (fun hc ↦ hgc (by
        have h' := (ae_const_map_booleanCubeVal_iff
          (measurable_block_real (measurable_liftBoolFunc g))).mp hc
        simpa only [liftBoolFunc, realToBool_booleanCubeVal] using h'))
    rw [cov_map_booleanCubeVal_eq μ (measurable_liftBoolFunc f) (measurable_liftBoolFunc g)] at hcov
    simpa only [liftBoolFunc, ← booleanCubeVal_apply, realToBool_booleanCubeVal] using hcov

end CanonicalDistributionSets

/-! ### 3. Upper-set layer-cake decomposition on finite Boolean cubes -/

section UpperSetLayerCake

private lemma telescope_fin_prefix : ∀ (m : ℕ) (v : Fin (m + 1) → ℝ) (r : Fin (m + 1)),
    v 0 + ∑ k : Fin m, (v k.succ - v k.castSucc) * (if k.1 < r.1 then (1 : ℝ) else 0) = v r
  | 0, v, r => by rw [Fin.eq_zero r]; simp
  | m + 1, v, r => by
      refine Fin.cases (by simp) (fun r' ↦ ?_) r
      rw [Fin.sum_univ_succ]
      have h0 : (0 : Fin (m + 1)).1 < r'.succ.1 := Nat.zero_lt_succ r'.1
      have hrec := telescope_fin_prefix m (fun i ↦ v i.succ) r'
      have hsum : ∑ j : Fin m,
            (v j.succ.succ - v j.succ.castSucc) * (if j.succ.1 < r'.succ.1 then (1 : ℝ) else 0) =
          ∑ j : Fin m,
            (v j.succ.succ - v j.castSucc.succ) * (if j.1 < r'.1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hlt : (j.succ.1 < r'.succ.1) ↔ (j.1 < r'.1) := by simp [Fin.val_succ]
          rw [Fin.succ_castSucc, if_congr hlt rfl rfl]
      simp only [h0, ↓reduceIte, mul_one, Fin.castSucc_zero, hsum]; linarith

/-- **Upper-set layer-cake decomposition on a finite Boolean cube**: every monotone function
`f : (ι → Bool) → ℝ` on a finite index type `ι` decomposes as `f (fun _ ↦ false)` plus a positive
linear combination of indicators of nonempty proper upper sets, with weights summing to
`f (fun _ ↦ true) - f (fun _ ↦ false)`. -/
theorem monotone_eq_const_add_sum_upperSet_indicator {ι : Type*} [Finite ι]
    {f : (ι → Bool) → ℝ} (hf : Monotone f) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (U : Fin m → Set (ι → Bool)),
      (∀ k, 0 < w k) ∧ (∑ k, w k = f (fun _ ↦ true) - f (fun _ ↦ false)) ∧
      (∀ k, IsUpperSet (U k) ∧ (U k).Nonempty ∧ U k ≠ Set.univ) ∧
      f = (fun _ ↦ f (fun _ ↦ false)) + ∑ k : Fin m, w k • (U k).indicator (fun _ ↦ (1 : ℝ)) := by
  classical
  let _ := Fintype.ofFinite ι
  let V : Finset ℝ := Finset.univ.image f
  have hV_ne : V.Nonempty := ⟨f (fun _ ↦ false), Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  let m : ℕ := V.card - 1
  let e : Fin (m + 1) ≃o V := V.orderIsoOfFin (Nat.succ_pred_eq_of_pos hV_ne.card_pos).symm
  have he0 : (e 0 : ℝ) = f (fun _ ↦ false) := by
    have hmem : f (fun _ ↦ false) ∈ V := Finset.mem_image_of_mem f (Finset.mem_univ _)
    obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (e 0).2
    refine le_antisymm ?_ (hx₀ ▸ hf fun _ ↦ Bool.false_le _)
    have hle : (e 0 : ℝ) ≤ (e (e.symm ⟨f (fun _ ↦ false), hmem⟩) : ℝ) :=
      Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le _))
    rwa [OrderIso.apply_symm_apply] at hle
  have helast : (e (Fin.last m) : ℝ) = f (fun _ ↦ true) := by
    have hmem : f (fun _ ↦ true) ∈ V := Finset.mem_image_of_mem f (Finset.mem_univ _)
    obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp (e (Fin.last m)).2
    refine le_antisymm (hx₁ ▸ hf fun _ ↦ Bool.le_true _) ?_
    have hle : (e (e.symm ⟨f (fun _ ↦ true), hmem⟩) : ℝ) ≤ (e (Fin.last m) : ℝ) :=
      Subtype.coe_le_coe.mpr (e.monotone (Fin.le_last _))
    rwa [OrderIso.apply_symm_apply] at hle
  let w : Fin m → ℝ := fun k ↦ (e k.succ : ℝ) - (e k.castSucc : ℝ)
  let U : Fin m → Set (ι → Bool) := fun k ↦ {x | (e k.succ : ℝ) ≤ f x}
  refine ⟨m, w, U, fun _ ↦ sub_pos.mpr (Subtype.coe_lt_coe.mpr (e.strictMono Fin.castSucc_lt_succ)),
    ?_, ?_, ?_⟩
  · have htel := telescope_fin_prefix m (fun i ↦ (e i : ℝ)) (Fin.last m)
    have hones : ∑ k : Fin m, w k * (if k.1 < (Fin.last m).1 then (1 : ℝ) else 0) = ∑ k, w k :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Fin.val_last, k.isLt]
    rw [hones, he0, helast] at htel; linarith
  · refine fun k ↦ ⟨fun x y hxy hx ↦ le_trans hx (hf hxy), ?_, fun huniv ↦ ?_⟩
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (e k.succ).2; exact ⟨x, hx.ge⟩
    · have hmem0 : (fun _ : ι ↦ false) ∈ U k := by rw [huniv]; trivial
      have hle : (e k.succ : ℝ) ≤ (e 0 : ℝ) := he0 ▸ hmem0
      linarith [Subtype.coe_lt_coe.mpr (e.strictMono (Fin.succ_pos k))]
  · ext x; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let r : Fin (m + 1) := e.symm ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
    have hr : (e r : ℝ) = f x := by simp [r]
    have hsum : ∑ k : Fin m, w k * (U k).indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ k : Fin m, w k * (if k.1 < r.1 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (w k * ·) ?_
      have hmem : x ∈ U k ↔ k.1 < r.1 := by
        change (e k.succ : ℝ) ≤ f x ↔ k.1 < r.1
        rw [← hr, Subtype.coe_le_coe, e.le_iff_le, Fin.le_iff_val_le_val, Fin.val_succ]; omega
      by_cases hk : k.1 < r.1
      · simp [hk, Set.indicator_of_mem (hmem.mpr hk)]
      · simp [hk, Set.indicator_of_notMem (mt hmem.mp hk)]
    rw [hsum, ← he0, telescope_fin_prefix m (fun i ↦ (e i : ℝ)) r, hr]

/-- **Upper-set covariance expansion for monotone Boolean functions**: for any probability measure
`μ` on `Fin n → Bool` and monotone functions `f, g` on coordinate blocks `I, J`, the covariance of
`f(x_I)` and `g(x_J)` is a positive linear combination of covariances of nonempty proper upper-set
indicators with weights summing to `(f ⊤ - f ⊥) * (g ⊤ - g ⊥)`. -/
theorem covariance_eq_sum_upperSet_of_monotone {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (I J : Finset (Fin n)) {f : ((i : I) → Bool) → ℝ} {g : ((j : J) → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    ∃ (m : ℕ) (w : Fin m → ℝ)
      (A : Fin m → Set ((i : I) → Bool)) (B : Fin m → Set ((j : J) → Bool)),
      (∀ p, 0 < w p) ∧
      (∑ p, w p = (f (fun _ ↦ true) - f (fun _ ↦ false)) * (g (fun _ ↦ true) - g (fun _ ↦ false))) ∧
      (∀ p, IsUpperSet (A p) ∧ (A p).Nonempty ∧ A p ≠ Set.univ) ∧
      (∀ p, IsUpperSet (B p) ∧ (B p).Nonempty ∧ B p ≠ Set.univ) ∧
      cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1); (μ : Measure (Fin n → Bool))] =
        ∑ p : Fin m, w p *
          cov[fun x ↦ (A p).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
              fun x ↦ (B p).indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
              (μ : Measure (Fin n → Bool))] := by
  obtain ⟨m₁, w₁, U, hw₁_pos, hw₁_sum, hU, hf_eq⟩ := monotone_eq_const_add_sum_upperSet_indicator hf
  obtain ⟨m₂, w₂, V, hw₂_pos, hw₂_sum, hV, hg_eq⟩ := monotone_eq_const_add_sum_upperSet_indicator hg
  let eqv : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
  refine ⟨m₁ * m₂, fun p ↦ w₁ (eqv p).1 * w₂ (eqv p).2, fun p ↦ U (eqv p).1, fun p ↦ V (eqv p).2,
    fun _ ↦ mul_pos (hw₁_pos _) (hw₂_pos _), ?_, fun _ ↦ hU _, fun _ ↦ hV _, ?_⟩
  · rw [Equiv.sum_comp eqv (fun q ↦ w₁ q.1 * w₂ q.2), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hw₁_sum, hw₂_sum]
  · have hcomp {S : Finset (Fin n)} {m : ℕ} {h : ((s : S) → Bool) → ℝ} {w : Fin m → ℝ}
        {W : Fin m → Set ((s : S) → Bool)}
        (heq : h = (fun _ ↦ h (fun _ ↦ false)) + ∑ k, w k • (W k).indicator (fun _ ↦ (1 : ℝ))) :
        (fun x : Fin n → Bool ↦ h (fun s ↦ x s.1)) = fun x ↦ h (fun _ ↦ false) +
          ∑ k, w k * (W k).indicator (fun _ ↦ (1 : ℝ)) (fun s ↦ x s.1) := by
      ext x; simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congr_fun heq (fun s ↦ x s.1)
    rw [hcomp hf_eq, hcomp hg_eq, covariance_const_add_left (integrable_of_finite_domain _) _,
      covariance_const_add_right (integrable_of_finite_domain _) _,
      covariance_fun_sum_fun_sum (fun _ ↦ memLp_two_of_finite_domain _)
        (fun _ ↦ memLp_two_of_finite_domain _)]
    symm
    rw [Equiv.sum_comp eqv (fun q ↦ w₁ q.1 * w₂ q.2 *
      cov[fun x ↦ (U q.1).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
          fun x ↦ (V q.2).indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
          (μ : Measure (Fin n → Bool))]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

private lemma monotone_indicator_one_of_isUpperSet {α : Type*} [Preorder α] {U : Set α}
    (hU : IsUpperSet U) : Monotone (U.indicator (fun _ : α ↦ (1 : ℝ))) := fun x y hxy ↦ by
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hU hxy hx)]
  · by_cases hy : y ∈ U <;> simp [hx, hy]

/-- Negative association on `Fin n → Bool` is equivalent to nonpositivity of covariances of
indicators of nonempty proper upper sets on disjoint coordinate blocks. -/
theorem isNegAssociated_bool_iff_upperSet {n : ℕ} {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ negAssociatedSetBool n ↔ ∀ I J : Finset (Fin n), Disjoint I J →
      ∀ (A : Set ((i : I) → Bool)) (B : Set ((j : J) → Bool)),
        IsUpperSet A → A.Nonempty → A ≠ Set.univ → IsUpperSet B → B.Nonempty → B ≠ Set.univ →
        cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
            fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
            (μ : Measure (Fin n → Bool))] ≤ 0 := by
  rw [mem_negAssociatedSetBool_iff, isNegAssociated_iff]
  refine ⟨fun hμ I J hIJ A B hA _ _ hB _ _ ↦ hμ hIJ (monotone_indicator_one_of_isUpperSet hA)
    (monotone_indicator_one_of_isUpperSet hB) Measurable.of_discrete Measurable.of_discrete
    (memLp_two_of_finite_domain _) (memLp_two_of_finite_domain _),
    fun h I J hIJ f g hf hg _ _ _ _ ↦ ?_⟩
  obtain ⟨m, w, A, B, hw_pos, _, hA, hB, hcov⟩ := covariance_eq_sum_upperSet_of_monotone μ I J hf hg
  rw [hcov]
  exact Finset.sum_nonpos fun p _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_pos p).le
    (h I J hIJ (A p) (B p) (hA p).1 (hA p).2.1 (hA p).2.2 (hB p).1 (hB p).2.1 (hB p).2.2)

/-- If every pair of nonempty proper upper sets on disjoint blocks `(I, J)` has covariance at most
`-ε` under `μ`, then every pair of monotone functions `f, g` on `(I, J)` satisfies
`cov[f(x_I), g(x_J); μ] ≤ -ε * (f ⊤ - f ⊥) * (g ⊤ - g ⊥)`. -/
theorem covariance_le_neg_of_forall_upperSet_le_neg {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} {ε : ℝ}
    (hupper : ∀ ⦃I J : Finset (Fin n)⦄, Disjoint I J →
      ∀ ⦃A : Set ((i : I) → Bool)⦄ ⦃B : Set ((j : J) → Bool)⦄,
        IsUpperSet A → A.Nonempty → A ≠ Set.univ → IsUpperSet B → B.Nonempty → B ≠ Set.univ →
        cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
            fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
            (μ : Measure (Fin n → Bool))] ≤ -ε)
    {I J : Finset (Fin n)} (hIJ : Disjoint I J)
    {f : ((i : I) → Bool) → ℝ} {g : ((j : J) → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1); (μ : Measure (Fin n → Bool))] ≤
      -ε * (f (fun _ ↦ true) - f (fun _ ↦ false)) * (g (fun _ ↦ true) - g (fun _ ↦ false)) := by
  obtain ⟨m, w, A, B, hw_pos, hw_sum, hA, hB, hcov⟩ :=
    covariance_eq_sum_upperSet_of_monotone μ I J hf hg
  rw [hcov]
  calc ∑ p : Fin m, w p * cov[fun x ↦ (A p).indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
          fun x ↦ (B p).indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
          (μ : Measure (Fin n → Bool))]
      ≤ ∑ p : Fin m, w p * (-ε) := Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (hupper hIJ (hA p).1 (hA p).2.1 (hA p).2.2 (hB p).1 (hB p).2.1 (hB p).2.2) (hw_pos p).le
    _ = (∑ p : Fin m, w p) * (-ε) := (Finset.sum_mul _ _ _).symm
    _ = -ε * (f (fun _ ↦ true) - f (fun _ ↦ false)) *
          (g (fun _ ↦ true) - g (fun _ ↦ false)) := by rw [hw_sum]; ring

end UpperSetLayerCake

/-! ### 4. Full-support strictly negatively associated distribution on `{0, 1}^n` -/

section StrictlyNAMeasureBool

/-- Number of `true` coordinates (Hamming weight) of `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

theorem hammingWeight_def {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i ↦ x i = true).card := by rfl

/-- Unnormalized super-quadratic Hamming weight on `Fin n → Bool`. -/
def strictlyNAWeight (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (1 / (2 * (4 : ℝ) ^ n)) ^ (hammingWeight x * (hammingWeight x - 1) / 2)

theorem strictlyNAWeight_def (n : ℕ) (x : Fin n → Bool) :
    strictlyNAWeight n x =
      (1 / (2 * (4 : ℝ) ^ n)) ^ (hammingWeight x * (hammingWeight x - 1) / 2) := by rfl

/-- Every unnormalized weight `strictlyNAWeight n x` is strictly positive. -/
theorem strictlyNAWeight_pos {n : ℕ} (x : Fin n → Bool) : 0 < strictlyNAWeight n x := by
  rw [strictlyNAWeight_def]; positivity

private lemma strictlyNAWeight_le_one {n : ℕ} (x : Fin n → Bool) : strictlyNAWeight n x ≤ 1 := by
  rw [strictlyNAWeight_def]
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))

private lemma sum_strictlyNAWeight_pos (n : ℕ) : 0 < ∑ y : Fin n → Bool, strictlyNAWeight n y :=
  Finset.sum_pos (fun y _ ↦ strictlyNAWeight_pos y) Finset.univ_nonempty

private lemma sum_strictlyNAWeight_le_two_pow (n : ℕ) :
    ∑ y : Fin n → Bool, strictlyNAWeight n y ≤ (2 : ℝ) ^ n :=
  (Finset.sum_le_sum fun y _ ↦ strictlyNAWeight_le_one y).trans (by simp)

/-- Full-support strictly negatively associated probability measure on `Fin n → Bool` whose point
masses are proportional to `strictlyNAWeight n`. -/
def strictlyNAMeasureBool (n : ℕ) : ProbabilityMeasure (Fin n → Bool) :=
  ProbabilityMeasure.homeomorphSimplex.symm
    ⟨fun x ↦ strictlyNAWeight n x / ∑ y : Fin n → Bool, strictlyNAWeight n y,
      fun x ↦ div_nonneg (strictlyNAWeight_pos x).le (sum_strictlyNAWeight_pos n).le,
      by rw [← Finset.sum_div, div_self (sum_strictlyNAWeight_pos n).ne']⟩

/-- Explicit singleton probability formula for `strictlyNAMeasureBool n`. -/
theorem strictlyNAMeasureBool_real_singleton {n : ℕ} (x : Fin n → Bool) :
    (strictlyNAMeasureBool n : Measure (Fin n → Bool)).real {x} =
      strictlyNAWeight n x / ∑ y : Fin n → Bool, strictlyNAWeight n y := by
  rw [← ProbabilityMeasure.toMassVector_apply, strictlyNAMeasureBool,
    ProbabilityMeasure.homeomorphSimplex_symm_apply]

/-- Every point of `{0, 1}^n` has strictly positive probability under `strictlyNAMeasureBool n`. -/
theorem strictlyNAMeasureBool_pos {n : ℕ} (x : Fin n → Bool) :
    0 < (strictlyNAMeasureBool n : Measure (Fin n → Bool)).real {x} := by
  rw [strictlyNAMeasureBool_real_singleton]
  exact div_pos (strictlyNAWeight_pos x) (sum_strictlyNAWeight_pos n)

private lemma two_dvd_mul_pred : ∀ k : ℕ, 2 ∣ k * (k - 1)
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨0, rfl⟩
  | k + 2 => by
      rcases two_dvd_mul_pred (k + 1) with ⟨d, hd⟩
      refine ⟨d + (k + 1), ?_⟩
      change (k + 2) * (k + 1) = 2 * (d + (k + 1))
      have h1 : (k + 1) * k = 2 * d := hd
      calc (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        _ = 2 * d + 2 * (k + 1) := by rw [h1]
        _ = 2 * (d + (k + 1)) := by ring

private lemma choose_two_add_eq {a b : ℕ} :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  rcases a with _ | a; · simp
  rcases b with _ | b; · simp
  obtain ⟨u, hu⟩ := two_dvd_mul_pred (a + 1); obtain ⟨v, hv⟩ := two_dvd_mul_pred (b + 1)
  have hring : (a + 1 + (b + 1)) * (a + 1 + (b + 1) - 1) =
      (a + 1) * a + (b + 1) * b + 2 * ((a + 1) * (b + 1)) := by
    rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega]; ring
  rw [show (a + 1) * (a + 1 - 1) = 2 * u from hu, show (b + 1) * (b + 1 - 1) = 2 * v from hv]
  rw [show (a + 1) * a = 2 * u from hu, show (b + 1) * b = 2 * v from hv] at hring; omega

private lemma integral_strictlyNAMeasureBool_filter {n : ℕ}
    (P : (Fin n → Bool) → Prop) [DecidablePred P] (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x, f x = if P x then 1 else 0) :
    ∫ x, f x ∂(strictlyNAMeasureBool n : Measure (Fin n → Bool)) =
      (∑ x ∈ Finset.univ.filter P, strictlyNAWeight n x) / ∑ u, strictlyNAWeight n u := by
  rw [integral_fintype (integrable_of_finite_domain f), Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hf x, smul_eq_mul, strictlyNAMeasureBool_real_singleton]; split_ifs <;> ring

private lemma hammingWeight_pos_of_mem_proper_upperSet {n : ℕ} {S : Finset (Fin n)}
    {A : Set ((i : S) → Bool)} (hA : IsUpperSet A) (hAuniv : A ≠ Set.univ)
    {y : Fin n → Bool} (hy : (fun i : S ↦ y i.1) ∈ A) : 1 ≤ hammingWeight y := by
  by_contra h0
  have hbot : (fun _ : S ↦ false) ∉ A := fun hmem ↦
    hAuniv (Set.eq_univ_of_forall fun u ↦ hA (fun _ ↦ Bool.false_le _) hmem)
  have hyS : (fun i : S ↦ y i.1) = fun _ ↦ false := by
    ext i; by_contra htrue
    have hi : y i.1 = true := by revert htrue; cases y i.1 <;> simp
    have hp : 0 < hammingWeight y :=
      Finset.card_pos.mpr ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    omega
  exact hbot (hyS ▸ hy)

private lemma sum_strictlyNAWeight_inter_upperSet_le {n : ℕ} {I J : Finset (Fin n)}
    (hIJ : Disjoint I J) {A : Set ((i : I) → Bool)} {B : Set ((j : J) → Bool)}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hA : IsUpperSet A) (hAuniv : A ≠ Set.univ) (hB : IsUpperSet B) (hBuniv : B ≠ Set.univ) :
    let SA := Finset.univ.filter fun x : Fin n → Bool ↦ (fun i : I ↦ x i.1) ∈ A
    let SB := Finset.univ.filter fun x : Fin n → Bool ↦ (fun j : J ↦ x j.1) ∈ B
    ∑ x ∈ SA ∩ SB, strictlyNAWeight n x ≤
      (1 / (2 * (4 : ℝ) ^ n)) *
        ((∑ y ∈ SA, strictlyNAWeight n y) * (∑ z ∈ SB, strictlyNAWeight n z)) := by
  classical
  intro SA SB; let q : ℝ := 1 / (2 * (4 : ℝ) ^ n)
  have hq_pos : 0 < q := by positivity
  have hq_le_one : q ≤ 1 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  let splitI : (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
    fun x ↦ (fun k ↦ if k ∈ I then x k else false, fun k ↦ if k ∈ I then false else x k)
  have hsplit_inj : Function.Injective splitI := fun x₁ x₂ h ↦ funext fun k ↦ by
    by_cases hk : k ∈ I
    · simpa [splitI, hk] using congr_fun (congrArg Prod.fst h) k
    · simpa [splitI, hk] using congr_fun (congrArg Prod.snd h) k
  have hsplit_A : ∀ x, (fun i : I ↦ (splitI x).1 i.1) = fun i : I ↦ x i.1 :=
    fun x ↦ funext fun i ↦ by simp [splitI, i.2]
  have hsplit_B : ∀ x, (fun j : J ↦ (splitI x).2 j.1) = fun j : J ↦ x j.1 :=
    fun x ↦ funext fun j ↦ by simp [splitI, Finset.disjoint_right.mp hIJ j.2]
  have hsplit_wt : ∀ x ∈ SA ∩ SB, strictlyNAWeight n x ≤
      q * (strictlyNAWeight n (splitI x).1 * strictlyNAWeight n (splitI x).2) := by
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
    have h_card : hammingWeight x = hammingWeight (splitI x).1 + hammingWeight (splitI x).2 := by
      dsimp [hammingWeight]; rw [← Finset.card_union_of_disjoint]
      · congr 1; ext k; by_cases hk : k ∈ I <;> simp [splitI, hk]
      · refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
        have h₁ := (Finset.mem_filter.mp hk₁).2; have h₂ := (Finset.mem_filter.mp hk₂).2
        by_cases hk : k ∈ I <;> simp [splitI, hk] at h₁ h₂
    have ha_pos := hammingWeight_pos_of_mem_proper_upperSet hA hAuniv
      ((hsplit_A x).symm ▸ (Finset.mem_filter.mp hxA).2)
    have hb_pos := hammingWeight_pos_of_mem_proper_upperSet hB hBuniv
      ((hsplit_B x).symm ▸ (Finset.mem_filter.mp hxB).2)
    rw [strictlyNAWeight_def, strictlyNAWeight_def, strictlyNAWeight_def, h_card,
      choose_two_add_eq, pow_add, pow_add]
    have hq_ab : q ^ (hammingWeight (splitI x).1 * hammingWeight (splitI x).2) ≤ q := by
      simpa using pow_le_pow_of_le_one hq_pos.le hq_le_one (Nat.mul_le_mul ha_pos hb_pos)
    have hp_nn : 0 ≤ q ^ (hammingWeight (splitI x).1 * (hammingWeight (splitI x).1 - 1) / 2) *
        q ^ (hammingWeight (splitI x).2 * (hammingWeight (splitI x).2 - 1) / 2) := by positivity
    linarith [mul_le_mul_of_nonneg_left hq_ab hp_nn]
  calc ∑ x ∈ SA ∩ SB, strictlyNAWeight n x
      ≤ ∑ x ∈ SA ∩ SB, q * (strictlyNAWeight n (splitI x).1 * strictlyNAWeight n (splitI x).2) :=
        Finset.sum_le_sum hsplit_wt
    _ = q * ∑ p ∈ (SA ∩ SB).image splitI, strictlyNAWeight n p.1 * strictlyNAWeight n p.2 := by
        rw [← Finset.mul_sum, Finset.sum_image fun _ _ _ _ h ↦ hsplit_inj h]
    _ ≤ q * ∑ p ∈ SA ×ˢ SB, strictlyNAWeight n p.1 * strictlyNAWeight n p.2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun p _ _ ↦ mul_nonneg (strictlyNAWeight_pos p.1).le (strictlyNAWeight_pos p.2).le)
          hq_pos.le
        intro p hp; rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rw [hsplit_A]; exact (Finset.mem_filter.mp hxA).2
        · rw [hsplit_B]; exact (Finset.mem_filter.mp hxB).2
    _ = q * ((∑ y ∈ SA, strictlyNAWeight n y) * (∑ z ∈ SB, strictlyNAWeight n z)) := by
        rw [Finset.sum_product, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ by dsimp only; exact (Finset.mul_sum _ _ _).symm

private lemma prob_upperSet_ge_strictlyNAMeasureBool {n : ℕ} {S : Finset (Fin n)}
    {A : Set ((i : S) → Bool)} [DecidablePred (· ∈ A)] (hA : IsUpperSet A) (hAne : A.Nonempty) :
    ((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1) / 2)) / (2 : ℝ) ^ n ≤
      (∑ y ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ (fun i : S ↦ x i.1) ∈ A),
        strictlyNAWeight n y) / ∑ u, strictlyNAWeight n u := by
  rcases hAne with ⟨u₀, hu₀⟩
  have htop : (fun _ : Fin n ↦ true) ∈
      Finset.univ.filter (fun x : Fin n → Bool ↦ (fun i : S ↦ x i.1) ∈ A) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA (fun _ ↦ Bool.le_true _) hu₀⟩
  have hwt : strictlyNAWeight n (fun _ ↦ true) =
      (1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1) / 2) := by
    have hhw : hammingWeight (fun _ : Fin n ↦ true) = n := by simp [hammingWeight]
    rw [strictlyNAWeight_def, hhw]
  exact (div_le_div_of_nonneg_left (by positivity) (sum_strictlyNAWeight_pos n)
    (sum_strictlyNAWeight_le_two_pow n)).trans
    (div_le_div_of_nonneg_right (hwt ▸ Finset.single_le_sum
      (fun y _ ↦ (strictlyNAWeight_pos y).le) htop) (sum_strictlyNAWeight_pos n).le)

private lemma strictlyNAMeasureBool_cov_algebra {n : ℕ} {Z WA WB WAB : ℝ}
    (hZ_pos : 0 < Z) (hZ_le : Z ≤ (2 : ℝ) ^ n)
    (hWA_nn : 0 ≤ WA) (hWB_nn : 0 ≤ WB)
    (hsum : WAB ≤ (1 / (2 * (4 : ℝ) ^ n)) * (WA * WB))
    (hWA_lb : ((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1) / 2)) / (2 : ℝ) ^ n ≤ WA / Z)
    (hWB_lb : ((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1) / 2)) / (2 : ℝ) ^ n ≤ WB / Z) :
    WAB / Z - (WA / Z) * (WB / Z) ≤
      -(((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) := by
  let q : ℝ := 1 / (2 * (4 : ℝ) ^ n)
  have hq_pos : 0 < q := by positivity
  have hZq : Z * q ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    calc Z * q ≤ (2 : ℝ) ^ n * (1 / (2 * (4 : ℝ) ^ n)) :=
          mul_le_mul_of_nonneg_right hZ_le hq_pos.le
      _ = 1 / (2 * (2 : ℝ) ^ n) := by rw [h4]; field_simp
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hnum : Z * WAB ≤ (1 / 2) * (WA * WB) :=
    calc Z * WAB ≤ Z * (q * (WA * WB)) := mul_le_mul_of_nonneg_left hsum hZ_pos.le
      _ = (Z * q) * (WA * WB) := by ring
      _ ≤ (1 / 2) * (WA * WB) := mul_le_mul_of_nonneg_right hZq (mul_nonneg hWA_nn hWB_nn)
  have hdiv : (Z * WAB) / Z ^ 2 ≤ ((1 / 2) * (WA * WB)) / Z ^ 2 :=
    div_le_div_of_nonneg_right hnum (sq_nonneg Z)
  have h1 : (Z * WAB) / Z ^ 2 = WAB / Z := by field_simp
  have h2 : ((1 / 2) * (WA * WB)) / Z ^ 2 = (1 / 2) * ((WA / Z) * (WB / Z)) := by field_simp
  have hcov_half : WAB / Z - (WA / Z) * (WB / Z) ≤ -(1 / 2) * ((WA / Z) * (WB / Z)) := by
    rw [h1, h2] at hdiv; linarith
  obtain ⟨d, hd⟩ := two_dvd_mul_pred n
  have h2d : n * (n - 1) / 2 + n * (n - 1) / 2 = n * (n - 1) := by omega
  have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hmul := mul_le_mul hWA_lb hWB_lb (by positivity) (div_nonneg hWA_nn hZ_pos.le)
  rw [div_mul_div_comm, ← pow_add, h2d, h4] at hmul
  have hprod_lb : q ^ (n * (n - 1)) / (2 * (4 : ℝ) ^ n) ≤ (1 / 2) * ((WA / Z) * (WB / Z)) := by
    calc q ^ (n * (n - 1)) / (2 * (4 : ℝ) ^ n)
        = (1 / 2) * (q ^ (n * (n - 1)) / (4 : ℝ) ^ n) := by ring
      _ ≤ (1 / 2) * ((WA / Z) * (WB / Z)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
  linarith

/-- **Uniform upper-set covariance gap for `strictlyNAMeasureBool`**: for every pair of nonempty
proper upper sets `A` and `B` on disjoint index blocks `I, J : Finset (Fin n)`, their indicator
covariance under `strictlyNAMeasureBool n` is bounded above by
`-(((1 / (2 * 4^n)) ^ (n * (n - 1))) / (2 * 4^n))`. -/
theorem strictlyNAMeasureBool_upperSet_cov_le {n : ℕ} {I J : Finset (Fin n)}
    (hIJ : Disjoint I J) {A : Set ((i : I) → Bool)} {B : Set ((j : J) → Bool)}
    (hA : IsUpperSet A) (hAne : A.Nonempty) (hAuniv : A ≠ Set.univ)
    (hB : IsUpperSet B) (hBne : B.Nonempty) (hBuniv : B ≠ Set.univ) :
    cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
        fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
        (strictlyNAMeasureBool n : Measure (Fin n → Bool))] ≤
      -(((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) := by
  classical
  let Z : ℝ := ∑ u, strictlyNAWeight n u
  let SA : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ (fun i : I ↦ x i.1) ∈ A
  let SB : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ (fun j : J ↦ x j.1) ∈ B
  rw [covariance_eq_sub (memLp_two_of_finite_domain _) (memLp_two_of_finite_domain _)]
  simp only [Pi.mul_apply]
  have hint_AB : ∫ x : Fin n → Bool, A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1) *
      B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1)
      ∂(strictlyNAMeasureBool n : Measure (Fin n → Bool)) =
      (∑ x ∈ SA ∩ SB, strictlyNAWeight n x) / Z := by
    rw [integral_strictlyNAMeasureBool_filter (fun x ↦ (fun i : I ↦ x i.1) ∈ A ∧
      (fun j : J ↦ x j.1) ∈ B)]
    · congr 2; ext x; simp [SA, SB]
    · intro x; by_cases hxA : (fun i : I ↦ x i.1) ∈ A <;>
        by_cases hxB : (fun j : J ↦ x j.1) ∈ B <;> simp [hxA, hxB]
  rw [hint_AB,
    integral_strictlyNAMeasureBool_filter (fun x ↦ (fun i : I ↦ x i.1) ∈ A) _
      (fun x ↦ by by_cases hx : (fun i : I ↦ x i.1) ∈ A <;> simp [hx]),
    integral_strictlyNAMeasureBool_filter (fun x ↦ (fun j : J ↦ x j.1) ∈ B) _
      (fun x ↦ by by_cases hx : (fun j : J ↦ x j.1) ∈ B <;> simp [hx])]
  have hsum_ab := sum_strictlyNAWeight_inter_upperSet_le hIJ hA hAuniv hB hBuniv
  have hwa := prob_upperSet_ge_strictlyNAMeasureBool hA hAne
  have hwb := prob_upperSet_ge_strictlyNAMeasureBool hB hBne
  exact strictlyNAMeasureBool_cov_algebra (sum_strictlyNAWeight_pos n)
    (sum_strictlyNAWeight_le_two_pow n)
    (Finset.sum_nonneg fun y _ ↦ (strictlyNAWeight_pos y).le)
    (Finset.sum_nonneg fun z _ ↦ (strictlyNAWeight_pos z).le)
    hsum_ab hwa hwb

private lemma strictlyNAMeasureBool_cov_monotone_le {n : ℕ} {I J : Finset (Fin n)}
    (hIJ : Disjoint I J) {f : ((i : I) → Bool) → ℝ} {g : ((j : J) → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
        (strictlyNAMeasureBool n : Measure (Fin n → Bool))] ≤
      -(((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) *
        (f (fun _ ↦ true) - f (fun _ ↦ false)) * (g (fun _ ↦ true) - g (fun _ ↦ false)) :=
  covariance_le_neg_of_forall_upperSet_le_neg
    (fun _ _ hAB _ _ hA hAne hAu hB hBne hBu ↦
      strictlyNAMeasureBool_upperSet_cov_le hAB hA hAne hAu hB hBne hBu) hIJ hf hg

private lemma strictlyNAMeasureBool_integral_mul_le_of_unit_var {n : ℕ} {I J : Finset (Fin n)}
    (hIJ : Disjoint I J) {f : ((i : I) → Bool) → ℝ} {g : ((j : J) → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (htv_f : f (fun _ ↦ true) - f (fun _ ↦ false) = 1)
    (htv_g : g (fun _ ↦ true) - g (fun _ ↦ false) = 1) :
    ∫ x : Fin n → Bool, f (fun i ↦ x i.1) * g (fun j ↦ x j.1)
        ∂(strictlyNAMeasureBool n : Measure (Fin n → Bool)) ≤
      (∫ x : Fin n → Bool, f (fun i ↦ x i.1) ∂(strictlyNAMeasureBool n : Measure (Fin n → Bool))) *
        (∫ x : Fin n → Bool, g (fun j ↦ x j.1)
          ∂(strictlyNAMeasureBool n : Measure (Fin n → Bool))) -
        (((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) := by
  have hcov := strictlyNAMeasureBool_cov_monotone_le hIJ hf hg
  rw [htv_f, htv_g, mul_one, mul_one,
    covariance_eq_sub (memLp_two_of_finite_domain _) (memLp_two_of_finite_domain _)] at hcov
  simp only [Pi.mul_apply] at hcov; linarith

private lemma sSup_sub_sInf_range_monotone_bool {ι : Type*} {f : (ι → Bool) → ℝ} (hf : Monotone f) :
    sSup (Set.range f) - sInf (Set.range f) = f (fun _ ↦ true) - f (fun _ ↦ false) := by
  have hmax : IsGreatest (Set.range f) (f (fun _ ↦ true)) :=
    ⟨⟨fun _ ↦ true, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hf fun _ ↦ Bool.le_true _⟩
  have hmin : IsLeast (Set.range f) (f (fun _ ↦ false)) :=
    ⟨⟨fun _ ↦ false, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hf fun _ ↦ Bool.false_le _⟩
  rw [hmax.csSup_eq, hmin.csInf_eq]

/-- The probability measure `strictlyNAMeasureBool n` is strictly negatively associated on
`Fin n → Bool`. -/
theorem strictlyNAMeasureBool_mem_strictlyNegAssociatedSetBool (n : ℕ) :
    strictlyNAMeasureBool n ∈ strictlyNegAssociatedSetBool n := by
  rw [mem_strictlyNegAssociatedSetBool_iff, isStrictlyNegAssociated_iff]
  intro I J hIJ f g hf hg _ _ _ _ hfc hgc
  have hpos {S : Finset (Fin n)} {h : ((s : S) → Bool) → ℝ} (hh : Monotone h)
      (hnc : ¬ ∃ c, (fun x : Fin n → Bool ↦ h (fun s ↦ x s.1)) =ᵐ[(strictlyNAMeasureBool n :
        Measure _)] fun _ ↦ c) : 0 < h (fun _ ↦ true) - h (fun _ ↦ false) :=
    sub_pos.mpr (lt_of_le_of_ne (hh fun _ ↦ Bool.false_le _) fun heq ↦
      hnc ⟨h (fun _ ↦ false), Eventually.of_forall fun _ ↦ le_antisymm
        ((hh fun _ ↦ Bool.le_true _).trans heq.symm.le) (hh fun _ ↦ Bool.false_le _)⟩)
  have hcov := strictlyNAMeasureBool_cov_monotone_le hIJ hf hg
  have hp : 0 < (((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) *
      (f (fun _ ↦ true) - f (fun _ ↦ false)) * (g (fun _ ↦ true) - g (fun _ ↦ false)) :=
    mul_pos (mul_pos (by positivity) (hpos hf hfc)) (hpos hg hgc)
  linarith

/-- **Uniform strictly negatively associated distribution on `{0, 1}^n`**: there exist a strictly
negatively associated probability measure `μ` on `Fin n → Bool` and `ε > 0` such that every pair
of monotone functions `f, g` of range variation `1` on disjoint index blocks `(I, J)` satisfies
`∫ f(x_I) g(x_J) ∂μ ≤ (∫ f(x_I) ∂μ) * (∫ g(x_J) ∂μ) - ε`. -/
theorem exists_strictlyNegAssociated_bool_uniform (n : ℕ) :
    ∃ μ : ProbabilityMeasure (Fin n → Bool), μ ∈ strictlyNegAssociatedSetBool n ∧
      ∃ ε > 0, ∀ ⦃I J : Finset (Fin n)⦄, Disjoint I J →
        ∀ ⦃f : ((i : I) → Bool) → ℝ⦄ ⦃g : ((j : J) → Bool) → ℝ⦄,
          Monotone f → Monotone g → (sSup (Set.range f) - sInf (Set.range f) = 1) →
          (sSup (Set.range g) - sInf (Set.range g) = 1) →
          ∫ x, f (fun i ↦ x i.1) * g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → Bool)) ≤
            (∫ x, f (fun i ↦ x i.1) ∂(μ : Measure (Fin n → Bool))) *
              (∫ x, g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → Bool))) - ε := by
  refine ⟨strictlyNAMeasureBool n, strictlyNAMeasureBool_mem_strictlyNegAssociatedSetBool n,
    ((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n), by positivity,
    fun I J hIJ f g hf hg htv_f htv_g ↦ ?_⟩
  rw [sSup_sub_sInf_range_monotone_bool hf] at htv_f
  rw [sSup_sub_sInf_range_monotone_bool hg] at htv_g
  exact strictlyNAMeasureBool_integral_mul_le_of_unit_var hIJ hf hg htv_f htv_g

private lemma singleton_ne_zero_strictlyNAMeasureBool {n : ℕ} (y : Fin n → Bool) :
    (strictlyNAMeasureBool n : Measure (Fin n → Bool)) {y} ≠ 0 := fun h0 ↦
  (strictlyNAMeasureBool_pos y).ne' (by simp [measureReal_def, h0])

private lemma range_comp_booleanCubeVal_eq_image {n : ℕ} {I : Finset (Fin n)}
    (f : ((i : I) → ℝ) → ℝ) :
    Set.range (fun x : Fin n → Bool ↦ f (fun i ↦ booleanCubeVal x i.1)) =
      (fun y : (i : I) → Bool ↦ f (fun i ↦ if y i then 1 else 0)) '' Set.univ := by
  classical
  ext r; simp only [Set.mem_range, Set.image_univ, booleanCubeVal_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨fun i ↦ x i.1, hx⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  exact ⟨fun k ↦ if hk : k ∈ I then y ⟨k, hk⟩ else false, hy ▸ congrArg f (by ext i; simp [i.2])⟩

/-- Under `(strictlyNAMeasureBool n).map booleanCubeVal`, the essential supremum of a measurable
block observable `x ↦ f (fun i : I ↦ x i.1)` equals its supremum over `{0, 1}^I`. -/
theorem essSup_comp_map_strictlyNAMeasureBool {n : ℕ} {I : Finset (Fin n)}
    {f : ((i : I) → ℝ) → ℝ} (hfm : Measurable f) :
    essSup (fun x : Fin n → ℝ ↦ f (fun i ↦ x i.1))
        ((strictlyNAMeasureBool n).map booleanCubeVal : Measure (Fin n → ℝ)) =
      sSup ((fun y : (i : I) → Bool ↦ f (fun i ↦ if y i then 1 else 0)) '' Set.univ) := by
  let F : (Fin n → ℝ) → ℝ := fun x ↦ f (fun i ↦ x i.1)
  have hFm := measurable_block_real hfm
  let T : Finset ℝ := Finset.univ.image fun y : Fin n → Bool ↦ F (booleanCubeVal y)
  obtain ⟨y_max, _, hy_eq⟩ := Finset.mem_image.mp (T.max'_mem (Finset.univ_nonempty.image _))
  have hy_max : ∀ y : Fin n → Bool, F (booleanCubeVal y) ≤ F (booleanCubeVal y_max) := fun y ↦
    hy_eq.symm ▸ T.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  have hsup : sSup (Set.range fun y : Fin n → Bool ↦ F (booleanCubeVal y)) =
      F (booleanCubeVal y_max) :=
    IsGreatest.csSup_eq ⟨⟨y_max, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hy_max y⟩
  rw [← range_comp_booleanCubeVal_eq_image, hsup, essSup_eq_sInf]
  refine IsLeast.csInf_eq ⟨?_, fun a ha ↦ ?_⟩
  · change ((strictlyNAMeasureBool n : Measure _).map booleanCubeVal)
      {x | F (booleanCubeVal y_max) < F x} = 0
    rw [Measure.map_apply measurable_booleanCubeVal (measurableSet_lt measurable_const hFm)]
    suffices booleanCubeVal ⁻¹' {x | F (booleanCubeVal y_max) < F x} = ∅ by rw [this, measure_empty]
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_lt]; exact hy_max y
  · by_contra hlt; push Not at hlt
    change ((strictlyNAMeasureBool n : Measure _).map booleanCubeVal) {x | a < F x} = 0 at ha
    rw [Measure.map_apply measurable_booleanCubeVal (measurableSet_lt measurable_const hFm)] at ha
    exact singleton_ne_zero_strictlyNAMeasureBool y_max (measure_mono_null
      (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hlt) ha)

/-- Under `(strictlyNAMeasureBool n).map booleanCubeVal`, the essential infimum of a measurable
block observable `x ↦ f (fun i : I ↦ x i.1)` equals its infimum over `{0, 1}^I`. -/
theorem essInf_comp_map_strictlyNAMeasureBool {n : ℕ} {I : Finset (Fin n)}
    {f : ((i : I) → ℝ) → ℝ} (hfm : Measurable f) :
    essInf (fun x : Fin n → ℝ ↦ f (fun i ↦ x i.1))
        ((strictlyNAMeasureBool n).map booleanCubeVal : Measure (Fin n → ℝ)) =
      sInf ((fun y : (i : I) → Bool ↦ f (fun i ↦ if y i then 1 else 0)) '' Set.univ) := by
  let F : (Fin n → ℝ) → ℝ := fun x ↦ f (fun i ↦ x i.1)
  have hFm := measurable_block_real hfm
  let T : Finset ℝ := Finset.univ.image fun y : Fin n → Bool ↦ F (booleanCubeVal y)
  obtain ⟨y_min, _, hy_eq⟩ := Finset.mem_image.mp (T.min'_mem (Finset.univ_nonempty.image _))
  have hy_min : ∀ y : Fin n → Bool, F (booleanCubeVal y_min) ≤ F (booleanCubeVal y) := fun y ↦
    hy_eq ▸ T.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  have hinf : sInf (Set.range fun y : Fin n → Bool ↦ F (booleanCubeVal y)) =
      F (booleanCubeVal y_min) :=
    IsLeast.csInf_eq ⟨⟨y_min, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hy_min y⟩
  rw [← range_comp_booleanCubeVal_eq_image, hinf, essInf_eq_sSup]
  refine IsGreatest.csSup_eq ⟨?_, fun a ha ↦ ?_⟩
  · change ((strictlyNAMeasureBool n : Measure _).map booleanCubeVal)
      {x | F x < F (booleanCubeVal y_min)} = 0
    rw [Measure.map_apply measurable_booleanCubeVal (measurableSet_lt hFm measurable_const)]
    suffices booleanCubeVal ⁻¹' {x | F x < F (booleanCubeVal y_min)} = ∅ by rw [this, measure_empty]
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_lt]; exact hy_min y
  · by_contra hlt; push Not at hlt
    change ((strictlyNAMeasureBool n : Measure _).map booleanCubeVal) {x | F x < a} = 0 at ha
    rw [Measure.map_apply measurable_booleanCubeVal (measurableSet_lt hFm measurable_const)] at ha
    exact singleton_ne_zero_strictlyNAMeasureBool y_min (measure_mono_null
      (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hlt) ha)

private lemma map_booleanCubeVal_compl_null {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) :
    (μ.map booleanCubeVal : Measure (Fin n → ℝ)) (booleanCubeSet n)ᶜ = 0 := by
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_booleanCubeVal
      (isCompact_booleanCubeSet n).isClosed.measurableSet.compl,
    ← range_booleanCubeVal, show booleanCubeVal ⁻¹' (Set.range booleanCubeVal)ᶜ = ∅ by ext; simp,
    measure_empty]

private lemma map_strictlyNAMeasureBool_integral_mul_le {n : ℕ} {I J : Finset (Fin n)}
    (hIJ : Disjoint I J) {f : ((i : I) → ℝ) → ℝ} {g : ((j : J) → ℝ) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (htv_f : sSup ((fun y : (i : I) → Bool ↦ f (fun i ↦ if y i then 1 else 0)) '' Set.univ) -
      sInf ((fun y : (i : I) → Bool ↦ f (fun i ↦ if y i then 1 else 0)) '' Set.univ) = 1)
    (htv_g : sSup ((fun y : (j : J) → Bool ↦ g (fun j ↦ if y j then 1 else 0)) '' Set.univ) -
      sInf ((fun y : (j : J) → Bool ↦ g (fun j ↦ if y j then 1 else 0)) '' Set.univ) = 1) :
    let μ := (strictlyNAMeasureBool n).map booleanCubeVal
    ∫ x, f (fun i ↦ x i.1) * g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → ℝ)) ≤
      (∫ x, f (fun i ↦ x i.1) ∂(μ : Measure (Fin n → ℝ))) *
        (∫ x, g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → ℝ))) -
        (((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) := by
  intro μ
  have hf₀ := monotone_comp_bool_ite (fun _ ↦ zero_le_one) hf
  have hg₀ := monotone_comp_bool_ite (fun _ ↦ zero_le_one) hg
  rw [Set.image_univ, sSup_sub_sInf_range_monotone_bool hf₀] at htv_f
  rw [Set.image_univ, sSup_sub_sInf_range_monotone_bool hg₀] at htv_g
  have hFm := measurable_block_real hfm; have hGm := measurable_block_real hgm
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_booleanCubeVal.aemeasurable
      (f := fun x : Fin n → ℝ ↦ f (fun i ↦ x i.1) * g (fun j ↦ x j.1))
      (hFm.mul hGm).aestronglyMeasurable,
    integral_map measurable_booleanCubeVal.aemeasurable hFm.aestronglyMeasurable,
    integral_map measurable_booleanCubeVal.aemeasurable hGm.aestronglyMeasurable]
  simpa only [booleanCubeVal_apply] using
    strictlyNAMeasureBool_integral_mul_le_of_unit_var hIJ hf₀ hg₀ htv_f htv_g

/-- **Uniform strictly negatively associated distribution on `ℝ^n` supported on `{0, 1}^n`**:
there exist a strictly negatively associated Borel probability measure `μ` on `Fin n → ℝ`
concentrated on `booleanCubeSet n` and `ε > 0` such that every pair of monotone measurable
functions `f, g` on disjoint index blocks `(I, J)` with unit variation on `{0, 1}^I` and `{0, 1}^J`
satisfies `∫ f(x_I) g(x_J) ∂μ ≤ (∫ f(x_I) ∂μ) * (∫ g(x_J) ∂μ) - ε`. -/
theorem exists_strictlyNegAssociated_real_uniform (n : ℕ) :
    ∃ μ : ProbabilityMeasure (Fin n → ℝ),
      (μ : Measure (Fin n → ℝ)) (booleanCubeSet n)ᶜ = 0 ∧ μ ∈ strictlyNegAssociatedSetReal n ∧
      ∃ ε > 0, ∀ ⦃I J : Finset (Fin n)⦄, Disjoint I J →
        ∀ ⦃f : ((i : I) → ℝ) → ℝ⦄ ⦃g : ((j : J) → ℝ) → ℝ⦄,
          Monotone f → Monotone g → Measurable f → Measurable g →
          (sSup ((fun y : (i : I) → Bool ↦ f (fun i ↦ if y i then 1 else 0)) '' Set.univ) -
            sInf ((fun y : (i : I) → Bool ↦ f (fun i ↦ if y i then 1 else 0)) '' Set.univ) = 1) →
          (sSup ((fun y : (j : J) → Bool ↦ g (fun j ↦ if y j then 1 else 0)) '' Set.univ) -
            sInf ((fun y : (j : J) → Bool ↦ g (fun j ↦ if y j then 1 else 0)) '' Set.univ) = 1) →
          ∫ x, f (fun i ↦ x i.1) * g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → ℝ)) ≤
            (∫ x, f (fun i ↦ x i.1) ∂(μ : Measure (Fin n → ℝ))) *
              (∫ x, g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → ℝ))) - ε :=
  ⟨(strictlyNAMeasureBool n).map booleanCubeVal, map_booleanCubeVal_compl_null _,
    mem_strictlyNegAssociatedSetBool_iff_map_booleanCubeVal.mp
      (strictlyNAMeasureBool_mem_strictlyNegAssociatedSetBool n),
    ((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n), by positivity,
    fun _ _ hIJ _ _ hf hg hfm hgm htv_f htv_g ↦
      map_strictlyNAMeasureBool_integral_mul_le hIJ hf hg hfm hgm htv_f htv_g⟩

/-- Essential-variation formulation of `exists_strictlyNegAssociated_real_uniform` using `essSup`
and `essInf` with respect to `μ`. -/
theorem exists_strictlyNegAssociated_real_uniform_essSup (n : ℕ) :
    ∃ μ : ProbabilityMeasure (Fin n → ℝ),
      (μ : Measure (Fin n → ℝ)) (booleanCubeSet n)ᶜ = 0 ∧ μ ∈ strictlyNegAssociatedSetReal n ∧
      ∃ ε > 0, ∀ ⦃I J : Finset (Fin n)⦄, Disjoint I J →
        ∀ ⦃f : ((i : I) → ℝ) → ℝ⦄ ⦃g : ((j : J) → ℝ) → ℝ⦄,
          Monotone f → Monotone g → Measurable f → Measurable g →
          (essSup (fun x : Fin n → ℝ ↦ f (fun i ↦ x i.1)) (μ : Measure (Fin n → ℝ)) -
            essInf (fun x : Fin n → ℝ ↦ f (fun i ↦ x i.1)) (μ : Measure (Fin n → ℝ)) = 1) →
          (essSup (fun x : Fin n → ℝ ↦ g (fun j ↦ x j.1)) (μ : Measure (Fin n → ℝ)) -
            essInf (fun x : Fin n → ℝ ↦ g (fun j ↦ x j.1)) (μ : Measure (Fin n → ℝ)) = 1) →
          ∫ x, f (fun i ↦ x i.1) * g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → ℝ)) ≤
            (∫ x, f (fun i ↦ x i.1) ∂(μ : Measure (Fin n → ℝ))) *
              (∫ x, g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → ℝ))) - ε := by
  refine ⟨(strictlyNAMeasureBool n).map booleanCubeVal, map_booleanCubeVal_compl_null _,
    mem_strictlyNegAssociatedSetBool_iff_map_booleanCubeVal.mp
      (strictlyNAMeasureBool_mem_strictlyNegAssociatedSetBool n),
    ((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n), by positivity,
    fun I J hIJ f g hf hg hfm hgm htv_f htv_g ↦ ?_⟩
  rw [essSup_comp_map_strictlyNAMeasureBool hfm, essInf_comp_map_strictlyNAMeasureBool hfm] at htv_f
  rw [essSup_comp_map_strictlyNAMeasureBool hgm, essInf_comp_map_strictlyNAMeasureBool hgm] at htv_g
  exact map_strictlyNAMeasureBool_integral_mul_le hIJ hf hg hfm hgm htv_f htv_g

end StrictlyNAMeasureBool

/-! ### 5. Bounding-box cornered subsets and uniform strict negative association pushforward -/

section BoundingBoxCornered

/-- A subset `X : Set (Fin n → ℝ)` is **bounding-box cornered** if it lies inside an axis-aligned
box `[a, b]` and contains all `2^n` corners `fun i ↦ if y i then b i else a i` of that box. -/
def IsBoundingBoxCornered {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  ∃ a b : Fin n → ℝ, (∀ x ∈ X, ∀ i, a i ≤ x i ∧ x i ≤ b i) ∧
    ∀ y : Fin n → Bool, (fun i ↦ if y i then b i else a i) ∈ X

theorem isBoundingBoxCornered_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    IsBoundingBoxCornered X = ∃ a b : Fin n → ℝ, (∀ x ∈ X, ∀ i, a i ≤ x i ∧ x i ≤ b i) ∧
      ∀ y : Fin n → Bool, (fun i ↦ if y i then b i else a i) ∈ X := by rfl

@[grind =]
theorem isBoundingBoxCornered_iff {n : ℕ} {X : Set (Fin n → ℝ)} :
    IsBoundingBoxCornered X ↔ ∃ a b : Fin n → ℝ, (∀ x ∈ X, ∀ i, a i ≤ x i ∧ x i ≤ b i) ∧
      ∀ y : Fin n → Bool, (fun i ↦ if y i then b i else a i) ∈ X := by rfl

/-- Every nonempty closed box `Set.Icc a b` (`a ≤ b`) in `Fin n → ℝ` is bounding-box cornered. -/
theorem isBoundingBoxCornered_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    IsBoundingBoxCornered (Set.Icc a b) := by
  refine ⟨a, b, fun x hx i ↦ ⟨hx.1 i, hx.2 i⟩, fun y ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · by_cases hy : y i <;> simp [hy, hab i]
  · by_cases hy : y i <;> simp [hy, hab i]

/-- Every Cartesian product `Set.univ.pi K` of nonempty compact subsets `K i ⊆ ℝ` is bounding-box
cornered. -/
theorem isBoundingBoxCornered_pi_of_isCompact {n : ℕ} {K : Fin n → Set ℝ}
    (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty) :
    IsBoundingBoxCornered (Set.univ.pi K) := by
  refine ⟨fun i ↦ sInf (K i), fun i ↦ sSup (K i), fun x hx i ↦
    ⟨csInf_le (hK i).bddBelow (hx i (Set.mem_univ i)),
      le_csSup (hK i).bddAbove (hx i (Set.mem_univ i))⟩, fun y i _ ↦ ?_⟩
  by_cases hy : y i <;> simp [hy, (hK i).sInf_mem (hne i), (hK i).sSup_mem (hne i)]

/-- The Euclidean Boolean cube `booleanCubeSet n` is bounding-box cornered. -/
theorem isBoundingBoxCornered_booleanCubeSet (n : ℕ) :
    IsBoundingBoxCornered (booleanCubeSet n) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun x hx i ↦ ?_, fun y ↦ ?_⟩
  · rcases hx i with h | h <;> simp [h]
  · rw [mem_booleanCubeSet_iff]; intro i; by_cases hy : y i <;> simp [hy]

/-- **Uniform strict negative association on bounding-box cornered sets**: for every bounding-box
cornered subset `X : Set (Fin n → ℝ)`, there exist a probability measure `μ` on `↥X` and `ε > 0`
such that for all disjoint index blocks `I, J : Finset (Fin n)` and all monotone measurable
functions `f : ((i : I) → ℝ) → ℝ` and `g : ((j : J) → ℝ) → ℝ`, the covariance of `f(x_I)` and
`g(x_J)` on `↥X` is at most `-ε` times the product of their range oscillations on `↥X`. -/
theorem exists_uniform_negAssociated_on_boundingBoxCornered {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsBoundingBoxCornered X) :
    ∃ μ : ProbabilityMeasure ↥X, ∃ ε > 0, ∀ ⦃I J : Finset (Fin n)⦄, Disjoint I J →
      ∀ ⦃f : ((i : I) → ℝ) → ℝ⦄ ⦃g : ((j : J) → ℝ) → ℝ⦄,
        Monotone f → Monotone g → Measurable f → Measurable g →
        cov[fun x : ↥X ↦ f (fun i ↦ x.1 i.1), fun x : ↥X ↦ g (fun j ↦ x.1 j.1); (μ : Measure ↥X)] ≤
          -ε * (sSup (Set.range fun x : ↥X ↦ f (fun i ↦ x.1 i.1)) -
              sInf (Set.range fun x : ↥X ↦ f (fun i ↦ x.1 i.1))) *
            (sSup (Set.range fun x : ↥X ↦ g (fun j ↦ x.1 j.1)) -
              sInf (Set.range fun x : ↥X ↦ g (fun j ↦ x.1 j.1))) := by
  rcases hX with ⟨a, b, hab_box, hcorners⟩
  have ha_mem : a ∈ X := by simpa using hcorners (fun _ ↦ false)
  have hb_mem : b ∈ X := by simpa using hcorners (fun _ ↦ true)
  have hab : ∀ i, a i ≤ b i := fun i ↦ (hab_box a ha_mem i).2
  let φ : (Fin n → Bool) → ↥X := fun y ↦ ⟨fun i ↦ if y i then b i else a i, hcorners y⟩
  refine ⟨(strictlyNAMeasureBool n).map φ,
    ((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n), by positivity,
    fun I J hIJ f g hf hg hfm hgm ↦ ?_⟩
  have hmeas {S : Finset (Fin n)} {h : ((s : S) → ℝ) → ℝ} (hh : Measurable h) :
      Measurable fun x : ↥X ↦ h (fun s ↦ x.1 s.1) := hh.comp
    (measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply s.1).comp continuous_subtype_val.measurable)
  have hosc {S : Finset (Fin n)} {h : ((s : S) → ℝ) → ℝ} (hh : Monotone h) :
      sSup (Set.range fun x : ↥X ↦ h (fun s ↦ x.1 s.1)) -
        sInf (Set.range fun x : ↥X ↦ h (fun s ↦ x.1 s.1)) =
        h (fun s ↦ b s.1) - h (fun s ↦ a s.1) := by
    have hmax : IsGreatest (Set.range fun x : ↥X ↦ h (fun s ↦ x.1 s.1)) (h (fun s ↦ b s.1)) :=
      ⟨⟨⟨b, hb_mem⟩, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hh fun s ↦ (hab_box x.1 x.2 s.1).2⟩
    have hmin : IsLeast (Set.range fun x : ↥X ↦ h (fun s ↦ x.1 s.1)) (h (fun s ↦ a s.1)) :=
      ⟨⟨⟨a, ha_mem⟩, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hh fun s ↦ (hab_box x.1 x.2 s.1).1⟩
    rw [hmax.csSup_eq, hmin.csInf_eq]
  rw [ProbabilityMeasure.toMeasure_map, covariance_map_fun (hmeas hfm).aestronglyMeasurable
    (hmeas hgm).aestronglyMeasurable continuous_of_discreteTopology.measurable.aemeasurable,
    hosc hf, hosc hg]
  simpa only [↓reduceIte, Bool.false_eq_true] using
    strictlyNAMeasureBool_cov_monotone_le hIJ
      (monotone_comp_bool_ite (fun i : I ↦ hab i.1) hf)
      (monotone_comp_bool_ite (fun j : J ↦ hab j.1) hg)

end BoundingBoxCornered

end Papers.arxiv_2304_09737
