module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Root and Mark Kon, "The Topology of Negatively Associated Distributions",
arXiv:2304.09737 (Probab. Math. Statist. Vol. 44, 2024, pp. 157-178),
https://arxiv.org/abs/2304.09737. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_09737.Basic
public import Papers.arxiv_2304_09737.BooleanCube
public import PaperLib.MeasureTheory.Measure.TotalVariationTopology

/-!
# Convexity and Non-Convexity of Negatively Associated and Negatively Correlated Distributions

Formalization of Sections 2.3.1–2.3.3 of Root and Kon, *The Topology of Negatively Associated
Distributions* (`arXiv:2304.09737v1`): the quadratic mixture covariance criterion, translation
invariance on `ℝ^n`, non-convexity of the spaces of negatively associated and negatively correlated
distributions on `ℝ^n` and `{0, 1}^n`, convexity of fixed-mean and fixed-marginal slices, and
prescribed one-dimensional marginals on `{0, 1}^n` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_09737.covariance_convexComb_nonpos_iff`,
  `Papers.arxiv_2304_09737.covariance_convexComb_half_nonpos_iff`.
* `Papers.arxiv_2304_09737.integral_coordReal_map_add_const`,
  `Papers.arxiv_2304_09737.covariance_coordReal_map_add_const`,
  `Papers.arxiv_2304_09737.map_add_const_mem_negCorrelatedSetReal_iff`,
  `Papers.arxiv_2304_09737.map_add_const_mem_negAssociatedSetReal_iff`,
  `Papers.arxiv_2304_09737.map_add_const_mem_strictlyNegAssociatedSetReal_iff`.
* `Papers.arxiv_2304_09737.not_convex_negAssociatedSetReal`,
  `Papers.arxiv_2304_09737.not_convex_strictlyNegAssociatedSetReal`.
* `Papers.arxiv_2304_09737.not_convex_negCorrelatedSetReal`,
  `Papers.arxiv_2304_09737.fixedMeanSliceReal`,
  `Papers.arxiv_2304_09737.convex_fixedMeanSliceReal`.
* `Papers.arxiv_2304_09737.exists_mem_negCorrelatedSetBool_marginalOneBool_eq` and
  `exists_mem_strictlyNegCorrelatedSetBool_marginalOneBool_eq_of_sum_eq_one`.
* `Papers.arxiv_2304_09737.not_convex_negCorrelatedSetBool`,
  `Papers.arxiv_2304_09737.not_convex_image_toMassVector_negCorrelatedSetBool`,
  `Papers.arxiv_2304_09737.fixedMarginalSliceBool`,
  `Papers.arxiv_2304_09737.convex_fixedMarginalSliceBool`,
  `Papers.arxiv_2304_09737.convex_image_toMassVector_fixedMarginalSliceBool`.
* `Papers.arxiv_2304_09737.exists_mem_negAssociatedSetBool_marginalOneBool_eq`,
  `Papers.arxiv_2304_09737.not_convex_negAssociatedSetBool`,
  `Papers.arxiv_2304_09737.not_convex_image_toMassVector_negAssociatedSetBool`.

## Source correspondence

* Section 2.3.1 (`\label{convexNA}`, Theorem 2) in `arXiv:2304.09737v1`:
  `covariance_convexComb_nonpos_iff`, `covariance_convexComb_half_nonpos_iff`,
  `map_add_const_mem_negAssociatedSetReal_iff`, `not_convex_negAssociatedSetReal`.
* Section 2.3.2 (`\label{convexset}`, Corollary 2) in
  `arXiv:2304.09737v1`: `map_add_const_mem_negCorrelatedSetReal_iff`,
  `not_convex_negCorrelatedSetReal`, `fixedMeanSliceReal`, `convex_fixedMeanSliceReal`.
* Section 2.3.3 (`\label{NCmarginal}`, Lemma 2, Corollary 3, Lemma 3, Corollary 4) in
  `arXiv:2304.09737v1`: `exists_mem_negCorrelatedSetBool_marginalOneBool_eq`,
  `exists_mem_strictlyNegCorrelatedSetBool_marginalOneBool_eq_of_sum_eq_one`,
  `not_convex_negCorrelatedSetBool`, `fixedMarginalSliceBool`, `convex_fixedMarginalSliceBool`,
  `exists_mem_negAssociatedSetBool_marginalOneBool_eq`, `not_convex_negAssociatedSetBool`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_09737

open ProbabilityTheory

/-! ### 1. Quadratic mixture covariance criterion -/

section MixtureCriterion

private lemma covariance_convexComb_real {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : ProbabilityMeasure Ω) {F G : Ω → ℝ}
    (hFμ : MemLp F 2 (μ : Measure Ω)) (hGμ : MemLp G 2 (μ : Measure Ω))
    (hFν : MemLp F 2 (ν : Measure Ω)) (hGν : MemLp G 2 (ν : Measure Ω))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cov[F, G; (ProbabilityMeasure.convexComb
        (ProbabilityMeasure.ofReal_add_ofReal_one_sub ht0 ht1) μ ν : Measure Ω)] =
      t * cov[F, G; (μ : Measure Ω)] + (1 - t) * cov[F, G; (ν : Measure Ω)] +
        t * (1 - t) *
          ((∫ x, F x ∂(μ : Measure Ω)) - (∫ x, F x ∂(ν : Measure Ω))) *
          ((∫ x, G x ∂(μ : Measure Ω)) - (∫ x, G x ∂(ν : Measure Ω))) := by
  rw [covariance_convexComb (ProbabilityMeasure.ofReal_add_ofReal_one_sub ht0 ht1)
      μ ν hFμ hGμ hFν hGν,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

/-- **Quadratic mixture covariance criterion**: for `t ∈ [0, 1]`, the covariance of `F` and `G`
under `t • μ + (1 - t) • ν` is nonpositive if and only if
`(A - B) * (C - D) * (t ^ 2 - t) ≥ -(t * ε₁ + (1 - t) * ε₂)` where `A = μ[F]`, `B = ν[F]`,
`C = μ[G]`, `D = ν[G]`, `ε₁ = -cov[F, G; μ]`, and `ε₂ = -cov[F, G; ν]`. -/
theorem covariance_convexComb_nonpos_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : ProbabilityMeasure Ω) {F G : Ω → ℝ}
    (hFμ : MemLp F 2 (μ : Measure Ω)) (hGμ : MemLp G 2 (μ : Measure Ω))
    (hFν : MemLp F 2 (ν : Measure Ω)) (hGν : MemLp G 2 (ν : Measure Ω))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cov[F, G; (ProbabilityMeasure.convexComb
        (ProbabilityMeasure.ofReal_add_ofReal_one_sub ht0 ht1) μ ν : Measure Ω)] ≤ 0 ↔
      ((∫ x, F x ∂(μ : Measure Ω)) - (∫ x, F x ∂(ν : Measure Ω))) *
          ((∫ x, G x ∂(μ : Measure Ω)) - (∫ x, G x ∂(ν : Measure Ω))) * (t ^ 2 - t) ≥
        -(t * (-cov[F, G; (μ : Measure Ω)]) + (1 - t) * (-cov[F, G; (ν : Measure Ω)])) := by
  rw [covariance_convexComb_real μ ν hFμ hGμ hFν hGν ht0 ht1]
  have hid :
      t * (1 - t) *
        ((∫ x, F x ∂(μ : Measure Ω)) - (∫ x, F x ∂(ν : Measure Ω))) *
        ((∫ x, G x ∂(μ : Measure Ω)) - (∫ x, G x ∂(ν : Measure Ω))) =
      -(((∫ x, F x ∂(μ : Measure Ω)) - (∫ x, F x ∂(ν : Measure Ω))) *
        ((∫ x, G x ∂(μ : Measure Ω)) - (∫ x, G x ∂(ν : Measure Ω))) * (t ^ 2 - t)) := by ring
  constructor <;> intro h <;> linarith

/-- Midpoint (`t = 1 / 2`) specialization of `covariance_convexComb_nonpos_iff`:
`cov[F, G; (1 / 2) • μ + (1 / 2) • ν] ≤ 0` if and only if
`(A - B) * (C - D) / 4 ≤ (ε₁ + ε₂) / 2`. -/
theorem covariance_convexComb_half_nonpos_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : ProbabilityMeasure Ω) {F G : Ω → ℝ}
    (hFμ : MemLp F 2 (μ : Measure Ω)) (hGμ : MemLp G 2 (μ : Measure Ω))
    (hFν : MemLp F 2 (ν : Measure Ω)) (hGν : MemLp G 2 (ν : Measure Ω)) :
    cov[F, G; (ProbabilityMeasure.convexComb
        (ProbabilityMeasure.ofReal_add_ofReal_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)) μ ν : Measure Ω)] ≤ 0 ↔
      ((∫ x, F x ∂(μ : Measure Ω)) - (∫ x, F x ∂(ν : Measure Ω))) *
          ((∫ x, G x ∂(μ : Measure Ω)) - (∫ x, G x ∂(ν : Measure Ω))) / 4 ≤
        ((-cov[F, G; (μ : Measure Ω)]) + (-cov[F, G; (ν : Measure Ω)])) / 2 := by
  rw [covariance_convexComb_nonpos_iff μ ν hFμ hGμ hFν hGν
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  constructor <;> intro h <;> linarith

end MixtureCriterion

/-! ### 2. Translation invariance on `ℝ^n` -/

section TranslationInvariance

private lemma measurable_add_const_vec {n : ℕ} (p : Fin n → ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ fun i ↦ x i + p i) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const

private lemma map_add_const_neg {n : ℕ} (μ : ProbabilityMeasure (Fin n → ℝ)) (p : Fin n → ℝ) :
    (μ.map (fun x i ↦ x i + p i)).map (fun x i ↦ x i + (-p) i) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_add_const_vec (-p)) (measurable_add_const_vec p)]
  have hcomp : (fun x : Fin n → ℝ ↦ fun i ↦ x i + (-p) i) ∘ (fun x i ↦ x i + p i) = id := by
    ext x i; simp
  rw [hcomp, Measure.map_id]

/-- Pushing forward a probability measure `μ` on `Fin n → ℝ` by translation `x ↦ x + p` shifts
the `i`-th coordinate expectation by `+ p i`. -/
theorem integral_coordReal_map_add_const {n : ℕ} (μ : ProbabilityMeasure (Fin n → ℝ))
    (p : Fin n → ℝ) (i : Fin n)
    (hi : Integrable (fun x : Fin n → ℝ ↦ x i) (μ : Measure (Fin n → ℝ))) :
    ∫ x, x i ∂(μ.map (fun x i ↦ x i + p i) : Measure (Fin n → ℝ)) =
      (∫ x, x i ∂(μ : Measure (Fin n → ℝ))) + p i := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_add_const_vec p).aemeasurable
      (measurable_pi_apply i).aestronglyMeasurable]
  rw [integral_add hi (integrable_const (p i)), integral_const, probReal_univ, one_smul]

/-- Pushing forward a probability measure `μ` on `Fin n → ℝ` by translation `x ↦ x + p` preserves
all pairwise coordinate covariances. -/
theorem covariance_coordReal_map_add_const {n : ℕ} (μ : ProbabilityMeasure (Fin n → ℝ))
    (p : Fin n → ℝ) (i j : Fin n)
    (hi : MemLp (fun x : Fin n → ℝ ↦ x i) 2 (μ : Measure (Fin n → ℝ)))
    (hj : MemLp (fun x : Fin n → ℝ ↦ x j) 2 (μ : Measure (Fin n → ℝ))) :
    cov[fun x : Fin n → ℝ ↦ x i, fun x : Fin n → ℝ ↦ x j;
        (μ.map (fun x i ↦ x i + p i) : Measure (Fin n → ℝ))] =
      cov[fun x : Fin n → ℝ ↦ x i, fun x : Fin n → ℝ ↦ x j; (μ : Measure (Fin n → ℝ))] := by
  rw [ProbabilityMeasure.toMeasure_map,
    covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable (measurable_add_const_vec p).aemeasurable]
  dsimp only [Function.comp_def]
  rw [covariance_add_const_left (hi.integrable one_le_two),
    covariance_add_const_right (hj.integrable one_le_two)]

private lemma integrable_coordReal_map_add_const_iff {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → ℝ)) (p : Fin n → ℝ) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ x i)
        (μ.map (fun x i ↦ x i + p i) : Measure (Fin n → ℝ)) ↔
      Integrable (fun x : Fin n → ℝ ↦ x i) (μ : Measure (Fin n → ℝ)) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable
      (measurable_add_const_vec p).aemeasurable]
  dsimp only [Function.comp_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.add (integrable_const (p i))⟩
  have hsub : (fun x : Fin n → ℝ ↦ x i) = (fun x ↦ x i + p i) - (fun _ ↦ p i) := by ext x; simp
  exact hsub ▸ h.sub (integrable_const (p i))

private lemma map_add_const_mem_negCorrelatedSetReal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ negCorrelatedSetReal n) (p : Fin n → ℝ) :
    μ.map (fun x i ↦ x i + p i) ∈ negCorrelatedSetReal n := by
  rw [mem_negCorrelatedSetReal_iff, isNegCorrelated_iff] at hμ ⊢
  refine ⟨fun i ↦ (integrable_coordReal_map_add_const_iff μ p i).mpr (hμ.1 i), fun i j hij ↦ ?_⟩
  have hmeas_mul : Measurable (fun x : Fin n → ℝ ↦ x i * x j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hmap : Integrable (fun x : Fin n → ℝ ↦ x i * x j)
      (μ.map (fun x i ↦ x i + p i) : Measure (Fin n → ℝ)) ↔
      Integrable (fun x : Fin n → ℝ ↦ (x i + p i) * (x j + p j)) (μ : Measure (Fin n → ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integrable_map_measure hmeas_mul.aestronglyMeasurable
        (measurable_add_const_vec p).aemeasurable]
    rfl
  have hexpand : (fun x : Fin n → ℝ ↦ (x i + p i) * (x j + p j)) =
      fun x ↦ x i * x j + p j * x i + p i * x j + p i * p j := by
    ext x; ring
  have hint_prod : Integrable (fun x : Fin n → ℝ ↦ (x i + p i) * (x j + p j))
      (μ : Measure (Fin n → ℝ)) := by
    rw [hexpand]
    exact ((((hμ.2 hij).1.add ((hμ.1 i).const_mul (p j))).add
      ((hμ.1 j).const_mul (p i))).add (integrable_const (p i * p j)))
  refine ⟨hmap.mpr hint_prod, ?_⟩
  rw [integral_coordReal_map_add_const μ p i (hμ.1 i),
    integral_coordReal_map_add_const μ p j (hμ.1 j),
    ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_add_const_vec p).aemeasurable hmeas_mul.aestronglyMeasurable]
  dsimp only [Function.comp_def]
  rw [hexpand,
    integral_add (f := fun x : Fin n → ℝ ↦ x i * x j + p j * x i + p i * x j)
      (g := fun _ : Fin n → ℝ ↦ p i * p j)
      (((hμ.2 hij).1.add ((hμ.1 i).const_mul (p j))).add ((hμ.1 j).const_mul (p i)))
      (integrable_const (p i * p j)),
    integral_add (f := fun x : Fin n → ℝ ↦ x i * x j + p j * x i)
      (g := fun x : Fin n → ℝ ↦ p i * x j)
      ((hμ.2 hij).1.add ((hμ.1 i).const_mul (p j))) ((hμ.1 j).const_mul (p i)),
    integral_add (f := fun x : Fin n → ℝ ↦ x i * x j) (g := fun x : Fin n → ℝ ↦ p j * x i)
      (hμ.2 hij).1 ((hμ.1 i).const_mul (p j)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hle := (hμ.2 hij).2
  nlinarith

/-- Translation `x ↦ x + p` on `Fin n → ℝ` preserves negative correlation. -/
theorem map_add_const_mem_negCorrelatedSetReal_iff {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → ℝ)) (p : Fin n → ℝ) :
    μ.map (fun x i ↦ x i + p i) ∈ negCorrelatedSetReal n ↔ μ ∈ negCorrelatedSetReal n :=
  ⟨fun h ↦ map_add_const_neg μ p ▸ map_add_const_mem_negCorrelatedSetReal h (-p),
    fun h ↦ map_add_const_mem_negCorrelatedSetReal h p⟩

private lemma map_add_const_mem_negAssociatedSetReal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ negAssociatedSetReal n) (p : Fin n → ℝ) :
    μ.map (fun x i ↦ x i + p i) ∈ negAssociatedSetReal n := by
  rw [mem_negAssociatedSetReal_iff] at hμ ⊢
  refine (hμ.add_const p).of_map_eq
    (fun i ↦ ((measurable_pi_apply i).add measurable_const).aemeasurable)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) fun S ↦ ?_
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (f := fun x : Fin n → ℝ ↦ fun i ↦ x i + p i)
      (g := fun x : Fin n → ℝ ↦ fun i : S ↦ x i.1)
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurable_add_const_vec p)]
  rfl

/-- Translation `x ↦ x + p` on `Fin n → ℝ` preserves negative association. -/
theorem map_add_const_mem_negAssociatedSetReal_iff {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → ℝ)) (p : Fin n → ℝ) :
    μ.map (fun x i ↦ x i + p i) ∈ negAssociatedSetReal n ↔ μ ∈ negAssociatedSetReal n :=
  ⟨fun h ↦ map_add_const_neg μ p ▸ map_add_const_mem_negAssociatedSetReal h (-p),
    fun h ↦ map_add_const_mem_negAssociatedSetReal h p⟩

private lemma map_add_const_mem_strictlyNegAssociatedSetReal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ strictlyNegAssociatedSetReal n)
    (p : Fin n → ℝ) :
    μ.map (fun x i ↦ x i + p i) ∈ strictlyNegAssociatedSetReal n := by
  rw [mem_strictlyNegAssociatedSetReal_iff, isStrictlyNegAssociated_iff] at hμ ⊢
  intro A B hAB f g hf hg hfm hgm hf2 hg2 hfc hgc
  let f' : ((i : A) → ℝ) → ℝ := fun u ↦ f (fun i ↦ u i + p i.1)
  let g' : ((j : B) → ℝ) → ℝ := fun v ↦ g (fun j ↦ v j + p j.1)
  have hf'_mono : Monotone f' := fun _ _ hu ↦ hf fun i ↦ add_le_add_left (hu i) (p i.1)
  have hg'_mono : Monotone g' := fun _ _ hv ↦ hg fun j ↦ add_le_add_left (hv j) (p j.1)
  have hf'_meas : Measurable f' :=
    hfm.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const)
  have hg'_meas : Measurable g' :=
    hgm.comp (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).add measurable_const)
  have hf_block : Measurable fun x : Fin n → ℝ ↦ f (fun i ↦ x i.1) :=
    hfm.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hg_block : Measurable fun x : Fin n → ℝ ↦ g (fun j ↦ x j.1) :=
    hgm.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  have hf'2 : MemLp (fun x ↦ f' (fun i ↦ x i.1)) 2 (μ : Measure (Fin n → ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map] at hf2
    exact (memLp_map_measure_iff hf_block.aestronglyMeasurable
      (measurable_add_const_vec p).aemeasurable).mp hf2
  have hg'2 : MemLp (fun x ↦ g' (fun j ↦ x j.1)) 2 (μ : Measure (Fin n → ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map] at hg2
    exact (memLp_map_measure_iff hg_block.aestronglyMeasurable
      (measurable_add_const_vec p).aemeasurable).mp hg2
  have hf'c : ¬ ∃ c, (fun x ↦ f' (fun i ↦ x i.1)) =ᵐ[(μ : Measure (Fin n → ℝ))] fun _ ↦ c := by
    rintro ⟨c, hc⟩; refine hfc ⟨c, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map]
    change ∀ᵐ y : Fin n → ℝ ∂(μ : Measure (Fin n → ℝ)).map (fun x i ↦ x i + p i),
      f (fun i ↦ y i.1) = c
    rw [ae_map_iff (p := fun y : Fin n → ℝ ↦ f (fun i ↦ y i.1) = c)
      (measurable_add_const_vec p).aemeasurable (hf_block (measurableSet_singleton c))]
    exact hc
  have hg'c : ¬ ∃ c, (fun x ↦ g' (fun j ↦ x j.1)) =ᵐ[(μ : Measure (Fin n → ℝ))] fun _ ↦ c := by
    rintro ⟨c, hc⟩; refine hgc ⟨c, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map]
    change ∀ᵐ y : Fin n → ℝ ∂(μ : Measure (Fin n → ℝ)).map (fun x i ↦ x i + p i),
      g (fun j ↦ y j.1) = c
    rw [ae_map_iff (p := fun y : Fin n → ℝ ↦ g (fun j ↦ y j.1) = c)
      (measurable_add_const_vec p).aemeasurable (hg_block (measurableSet_singleton c))]
    exact hc
  rw [ProbabilityMeasure.toMeasure_map,
    covariance_map_fun hf_block.aestronglyMeasurable hg_block.aestronglyMeasurable
      (measurable_add_const_vec p).aemeasurable]
  exact hμ hAB hf'_mono hg'_mono hf'_meas hg'_meas hf'2 hg'2 hf'c hg'c

/-- Translation `x ↦ x + p` on `Fin n → ℝ` preserves strict negative association. -/
theorem map_add_const_mem_strictlyNegAssociatedSetReal_iff {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → ℝ)) (p : Fin n → ℝ) :
    μ.map (fun x i ↦ x i + p i) ∈ strictlyNegAssociatedSetReal n ↔
      μ ∈ strictlyNegAssociatedSetReal n :=
  ⟨fun h ↦ map_add_const_neg μ p ▸ map_add_const_mem_strictlyNegAssociatedSetReal h (-p),
    fun h ↦ map_add_const_mem_strictlyNegAssociatedSetReal h p⟩

end TranslationInvariance

/-! ### 3. Theorem 2 & Corollary 2: Non-convexity on `ℝ^n` and convexity of fixed-mean slices -/

section RealConvexity

private lemma memLp_coordReal_map_booleanCubeVal {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → Bool)) (i : Fin n) :
    MemLp (fun x : Fin n → ℝ ↦ x i) 2 (μ.map booleanCubeVal : Measure (Fin n → ℝ)) := by
  rw [ProbabilityMeasure.toMeasure_map]
  refine (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
    measurable_booleanCubeVal.aemeasurable).mpr ?_
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]; cases hyi : y i <;> simp [booleanCubeVal_apply, hyi]

private lemma memLp_coordReal_map_add_const {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → ℝ)) (p : Fin n → ℝ) (i : Fin n)
    (hi : MemLp (fun x : Fin n → ℝ ↦ x i) 2 (μ : Measure (Fin n → ℝ))) :
    MemLp (fun x : Fin n → ℝ ↦ x i) 2
      (μ.map (fun x i ↦ x i + p i) : Measure (Fin n → ℝ)) := by
  rw [ProbabilityMeasure.toMeasure_map]
  refine (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
    (measurable_add_const_vec p).aemeasurable).mpr ?_
  exact hi.add (memLp_const (p i))

private lemma not_ae_const_coordReal_strictlyNAMeasureBool {n : ℕ} (i : Fin n) :
    ¬ ∃ c : ℝ, (fun x : Fin n → ℝ ↦ x i) =ᵐ[((strictlyNAMeasureBool n).map booleanCubeVal :
      Measure (Fin n → ℝ))] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  rw [ProbabilityMeasure.toMeasure_map] at hc
  change ∀ᵐ y : Fin n → ℝ ∂(strictlyNAMeasureBool n : Measure (Fin n → Bool)).map booleanCubeVal,
    y i = c at hc
  have hmeas_i : Measurable (fun y : Fin n → ℝ ↦ y i) := measurable_pi_apply i
  rw [ae_map_iff (p := fun y : Fin n → ℝ ↦ y i = c) measurable_booleanCubeVal.aemeasurable
    (hmeas_i (measurableSet_singleton c))] at hc
  have h0 : booleanCubeVal (fun _ : Fin n ↦ false) i = c := by
    by_contra hne
    have hnull : (strictlyNAMeasureBool n : Measure (Fin n → Bool)) {fun _ : Fin n ↦ false} = 0 :=
      measure_mono_null (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hne) hc
    exact (strictlyNAMeasureBool_pos (fun _ : Fin n ↦ false)).ne'
      (by simp only [measureReal_def, hnull, ENNReal.toReal_zero])
  have h1 : booleanCubeVal (fun _ : Fin n ↦ true) i = c := by
    by_contra hne
    have hnull : (strictlyNAMeasureBool n : Measure (Fin n → Bool)) {fun _ : Fin n ↦ true} = 0 :=
      measure_mono_null (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hne) hc
    exact (strictlyNAMeasureBool_pos (fun _ : Fin n ↦ true)).ne'
      (by simp only [measureReal_def, hnull, ENNReal.toReal_zero])
  simp [booleanCubeVal_apply] at h0 h1
  linarith

private lemma exists_pair_strictlyNegAssociated_midpoint_pos_cov {n : ℕ} (hn : 2 ≤ n) :
    ∃ μ ν : ProbabilityMeasure (Fin n → ℝ),
      μ ∈ strictlyNegAssociatedSetReal n ∧ ν ∈ strictlyNegAssociatedSetReal n ∧
      (∀ i, MemLp (fun x : Fin n → ℝ ↦ x i) 2 (μ : Measure (Fin n → ℝ))) ∧
      (∀ i, MemLp (fun x : Fin n → ℝ ↦ x i) 2 (ν : Measure (Fin n → ℝ))) ∧
      ∃ i j : Fin n, i ≠ j ∧
        0 < cov[fun x : Fin n → ℝ ↦ x i, fun x : Fin n → ℝ ↦ x j;
          (ProbabilityMeasure.convexComb
            (ProbabilityMeasure.ofReal_add_ofReal_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1)) μ ν : Measure (Fin n → ℝ))] := by
  classical
  let ν : ProbabilityMeasure (Fin n → ℝ) := (strictlyNAMeasureBool n).map booleanCubeVal
  have hν_strict : ν ∈ strictlyNegAssociatedSetReal n :=
    mem_strictlyNegAssociatedSetBool_iff_map_booleanCubeVal.mp
      (strictlyNAMeasureBool_mem_strictlyNegAssociatedSetBool n)
  have hν_lp : ∀ i, MemLp (fun x : Fin n → ℝ ↦ x i) 2 (ν : Measure (Fin n → ℝ)) :=
    memLp_coordReal_map_booleanCubeVal (strictlyNAMeasureBool n)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let ε₂ : ℝ := -cov[fun x : Fin n → ℝ ↦ x i₀, fun x : Fin n → ℝ ↦ x i₁; (ν : Measure (Fin n → ℝ))]
  have hε₂_pos : 0 < ε₂ := by
    dsimp [ε₂]; rw [neg_pos]
    let ui : ({i₀} : Finset (Fin n)) := ⟨i₀, Finset.mem_singleton_self i₀⟩
    let vj : ({i₁} : Finset (Fin n)) := ⟨i₁, Finset.mem_singleton_self i₁⟩
    exact (isStrictlyNegAssociated_iff.mp (mem_strictlyNegAssociatedSetReal_iff.mp hν_strict))
      (Finset.disjoint_singleton.mpr hi01)
      (fun _ _ h ↦ h ui) (fun _ _ h ↦ h vj)
      (measurable_pi_apply ui) (measurable_pi_apply vj) (hν_lp i₀) (hν_lp i₁)
      (not_ae_const_coordReal_strictlyNAMeasureBool i₀)
      (not_ae_const_coordReal_strictlyNAMeasureBool i₁)
  let c : ℝ := 2 * ε₂ + 2
  let μ : ProbabilityMeasure (Fin n → ℝ) := ν.map (fun x i ↦ x i + c)
  have hμ_strict : μ ∈ strictlyNegAssociatedSetReal n :=
    (map_add_const_mem_strictlyNegAssociatedSetReal_iff ν (fun _ ↦ c)).mpr hν_strict
  have hμ_lp : ∀ i, MemLp (fun x : Fin n → ℝ ↦ x i) 2 (μ : Measure (Fin n → ℝ)) := fun i ↦
    memLp_coordReal_map_add_const ν (fun _ ↦ c) i (hν_lp i)
  refine ⟨μ, ν, hμ_strict, hν_strict, hμ_lp, hν_lp, i₀, i₁, hi01, ?_⟩
  by_contra hle; push Not at hle
  rw [covariance_convexComb_half_nonpos_iff μ ν (hμ_lp i₀) (hμ_lp i₁) (hν_lp i₀) (hν_lp i₁)] at hle
  have hA : (∫ x, x i₀ ∂(μ : Measure (Fin n → ℝ))) -
      (∫ x, x i₀ ∂(ν : Measure (Fin n → ℝ))) = c := by
    rw [integral_coordReal_map_add_const ν (fun _ ↦ c) i₀ ((hν_lp i₀).integrable one_le_two)]
    ring
  have hC : (∫ x, x i₁ ∂(μ : Measure (Fin n → ℝ))) -
      (∫ x, x i₁ ∂(ν : Measure (Fin n → ℝ))) = c := by
    rw [integral_coordReal_map_add_const ν (fun _ ↦ c) i₁ ((hν_lp i₁).integrable one_le_two)]
    ring
  have hε₁ : -cov[fun x : Fin n → ℝ ↦ x i₀, fun x : Fin n → ℝ ↦ x i₁;
      (μ : Measure (Fin n → ℝ))] = ε₂ := by
    rw [covariance_coordReal_map_add_const ν (fun _ ↦ c) i₀ i₁ (hν_lp i₀) (hν_lp i₁)]
  rw [hA, hC, hε₁] at hle
  dsimp [c] at hle
  nlinarith

private lemma not_convex_real_of_strictlyNA_subset {n : ℕ} (hn : 2 ≤ n)
    {S : Set (ProbabilityMeasure (Fin n → ℝ))}
    (hsub : ∀ {η}, η ∈ strictlyNegAssociatedSetReal n →
      (∀ k, MemLp (fun x : Fin n → ℝ ↦ x k) 2 (η : Measure (Fin n → ℝ))) → η ∈ S)
    (hcov : ∀ {ρ}, ρ ∈ S →
      (∀ k, MemLp (fun x : Fin n → ℝ ↦ x k) 2 (ρ : Measure (Fin n → ℝ))) →
      ∀ (i j : Fin n), i ≠ j →
        cov[fun x : Fin n → ℝ ↦ x i, fun x : Fin n → ℝ ↦ x j; (ρ : Measure (Fin n → ℝ))] ≤ 0) :
    ¬ Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S) := by
  intro hconv
  obtain ⟨μ, ν, hμ_s, hν_s, hμ_lp, hν_lp, i, j, hij, hpos⟩ :=
    exists_pair_strictlyNegAssociated_midpoint_pos_cov hn
  let ρ := ProbabilityMeasure.convexComb
    (ProbabilityMeasure.ofReal_add_ofReal_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)) μ ν
  have hρ_mem : ρ ∈ S :=
    (ProbabilityMeasure.convex_toMeasure_iff_real _).mp hconv (hsub hμ_s hμ_lp) (hsub hν_s hν_lp)
      (by norm_num) (by norm_num)
  have hρ_lp : ∀ k, MemLp (fun x : Fin n → ℝ ↦ x k) 2 (ρ : Measure (Fin n → ℝ)) := fun k ↦ by
    rw [ProbabilityMeasure.toMeasure_convexComb]
    exact ((hμ_lp k).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hν_lp k).smul_measure ENNReal.ofReal_ne_top)
  have hcov_le := hcov hρ_mem hρ_lp i j hij
  dsimp only [ρ] at hcov_le
  linarith

/-- **Theorem 2 (`\label{convexNA}` in `arXiv:2304.09737v1`)**: for `2 ≤ n`, the space of
negatively associated probability measures on `Fin n → ℝ` is not convex. -/
theorem not_convex_negAssociatedSetReal {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' negAssociatedSetReal n) :=
  not_convex_real_of_strictlyNA_subset hn
    (fun h _ ↦ mem_negAssociatedSetReal_iff.mpr
      (mem_strictlyNegAssociatedSetReal_iff.mp h).isNegAssociated)
    (fun hρ hlp _ _ hij ↦
      (mem_negAssociatedSetReal_iff.mp hρ).covariance_nonpos hij (hlp _) (hlp _))

/-- For `2 ≤ n`, the space of strictly negatively associated probability measures on `Fin n → ℝ` is
not convex. -/
theorem not_convex_strictlyNegAssociatedSetReal {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' strictlyNegAssociatedSetReal n) :=
  not_convex_real_of_strictlyNA_subset hn (fun h _ ↦ h)
    (fun hρ hlp _ _ hij ↦
      (mem_strictlyNegAssociatedSetReal_iff.mp hρ).isNegAssociated.covariance_nonpos
        hij (hlp _) (hlp _))

/-- **Corollary 2 (first part, `\label{NCCONVEX}` in `arXiv:2304.09737v1`)**: for `2 ≤ n`, the
space of negatively correlated probability measures on `Fin n → ℝ` is not convex. -/
theorem not_convex_negCorrelatedSetReal {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' negCorrelatedSetReal n) :=
  not_convex_real_of_strictlyNA_subset hn
    (fun h hlp ↦ mem_negCorrelatedSetReal_iff.mpr
      (IsNegAssociated.isNegCorrelated_of_memLp
        (mem_strictlyNegAssociatedSetReal_iff.mp h).isNegAssociated hlp))
    (fun hρ hlp _ _ hij ↦
      (isNegCorrelated_iff_cov_nonpos_of_memLp hlp).mp (mem_negCorrelatedSetReal_iff.mp hρ) hij)

/-- Fixed-mean slice `E_{p_1,...,p_n} = {μ ∈ negCorrelatedSetReal n | ∀ i, ∫ x, x i ∂μ = p i}`
of negatively correlated probability measures on `Fin n → ℝ`. -/
def fixedMeanSliceReal (n : ℕ) (p : Fin n → ℝ) : Set (ProbabilityMeasure (Fin n → ℝ)) :=
  {μ ∈ negCorrelatedSetReal n | ∀ i, ∫ x, x i ∂(μ : Measure (Fin n → ℝ)) = p i}

theorem fixedMeanSliceReal_def (n : ℕ) (p : Fin n → ℝ) :
    fixedMeanSliceReal n p =
      {μ ∈ negCorrelatedSetReal n | ∀ i, ∫ x, x i ∂(μ : Measure (Fin n → ℝ)) = p i} := by rfl

@[simp, grind =]
theorem mem_fixedMeanSliceReal_iff {n : ℕ} {p : Fin n → ℝ} {μ : ProbabilityMeasure (Fin n → ℝ)} :
    μ ∈ fixedMeanSliceReal n p ↔
      μ ∈ negCorrelatedSetReal n ∧ ∀ i, ∫ x, x i ∂(μ : Measure (Fin n → ℝ)) = p i := by rfl

/-- **Corollary 2 (second part, `\label{NCCONVEX}` in `arXiv:2304.09737v1`)**: for every
prescribed mean vector `p : Fin n → ℝ`, the fixed-mean slice `fixedMeanSliceReal n p` is convex. -/
theorem convex_fixedMeanSliceReal (n : ℕ) (p : Fin n → ℝ) :
    Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' fixedMeanSliceReal n p) := by
  rw [ProbabilityMeasure.convex_toMeasure_iff_real]
  intro μ ν hμ hν t ht0 ht1
  rcases mem_fixedMeanSliceReal_iff.mp hμ with ⟨hμ_nc, hμ_mean⟩
  rcases mem_fixedMeanSliceReal_iff.mp hν with ⟨hν_nc, hν_mean⟩
  rw [mem_negCorrelatedSetReal_iff, isNegCorrelated_iff] at hμ_nc hν_nc
  let hab := ProbabilityMeasure.ofReal_add_ofReal_one_sub ht0 ht1
  let ρ := ProbabilityMeasure.convexComb hab μ ν
  have ha_ne : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
  have hb_ne : ENNReal.ofReal (1 - t) ≠ ∞ := ENNReal.ofReal_ne_top
  have hρ_mean : ∀ i, ∫ x, x i ∂(ρ : Measure (Fin n → ℝ)) = p i := fun i ↦ by
    rw [integral_convexComb hab μ ν (hμ_nc.1 i) (hν_nc.1 i),
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
      hμ_mean i, hν_mean i]
    ring
  rw [mem_fixedMeanSliceReal_iff, mem_negCorrelatedSetReal_iff, isNegCorrelated_iff]
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ⟨?_, ?_⟩⟩, hρ_mean⟩
  · rw [ProbabilityMeasure.toMeasure_convexComb]
    exact ((hμ_nc.1 i).smul_measure ha_ne).add_measure ((hν_nc.1 i).smul_measure hb_ne)
  · rw [ProbabilityMeasure.toMeasure_convexComb]
    exact ((hμ_nc.2 hij).1.smul_measure ha_ne).add_measure ((hν_nc.2 hij).1.smul_measure hb_ne)
  · have hsub := integral_mul_sub_mul_integral_convexComb hab μ ν
      (hμ_nc.1 i) (hμ_nc.1 j) (hμ_nc.2 hij).1 (hν_nc.1 i) (hν_nc.1 j) (hν_nc.2 hij).1
    dsimp only [ρ] at hsub hρ_mean
    rw [ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
      hμ_mean i, hμ_mean j, hν_mean i, hν_mean j, hρ_mean i, hρ_mean j] at hsub
    have hμ_le := (hμ_nc.2 hij).2
    have hν_le := (hν_nc.2 hij).2
    rw [hμ_mean i, hμ_mean j] at hμ_le
    rw [hν_mean i, hν_mean j] at hν_le
    have h1 : t * ((∫ x, x i * x j ∂(μ : Measure (Fin n → ℝ))) - p i * p j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr hμ_le)
    have h2 : (1 - t) * ((∫ x, x i * x j ∂(ν : Measure (Fin n → ℝ))) - p i * p j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (sub_nonpos.mpr hν_le)
    rw [hρ_mean i, hρ_mean j]
    linarith

end RealConvexity

/-! ### 4. Lemma 2, Corollary 3, Lemma 3, Corollary 4: Convexity and marginals on `{0, 1}^n` -/

section BooleanConvexity

private def basisBool {n : ℕ} (i : Fin n) : Fin n → Bool := fun k ↦ decide (k = i)

private def diracBool {n : ℕ} (x : Fin n → Bool) : ProbabilityMeasure (Fin n → Bool) :=
  ⟨Measure.dirac x, inferInstance⟩

private lemma integral_diracBool {n : ℕ} (x : Fin n → Bool) (f : (Fin n → Bool) → ℝ) :
    ∫ y, f y ∂(diracBool x : Measure (Fin n → Bool)) = f x :=
  integral_dirac f x

private lemma memLp_bool_finite {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (f : (Fin n → Bool) → ℝ) : MemLp f 2 (μ : Measure (Fin n → Bool)) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ y : Fin n → Bool, |f y|) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x)

private lemma integrable_bool_finite {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (f : (Fin n → Bool) → ℝ) : Integrable f (μ : Measure (Fin n → Bool)) :=
  (memLp_bool_finite μ f).integrable one_le_two

private lemma convexComb_diracBool_marginalOne {n : ℕ} (x y : Fin n → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : Fin n) :
    marginalOneBool
        (ProbabilityMeasure.convexComb
          (ProbabilityMeasure.ofReal_add_ofReal_one_sub hε0 hε1)
          (diracBool x) (diracBool y)) k =
      ε * (if x k then (1 : ℝ) else 0) + (1 - ε) * (if y k then (1 : ℝ) else 0) := by
  rw [← integral_coordBool_eq_marginalOneBool,
    integral_convexComb (ProbabilityMeasure.ofReal_add_ofReal_one_sub hε0 hε1)
      (diracBool x) (diracBool y) (integrable_bool_finite _ _) (integrable_bool_finite _ _),
    integral_diracBool, integral_diracBool,
    ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)]

private lemma convexComb_diracBool_marginalTwo {n : ℕ} (x y : Fin n → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k l : Fin n) :
    marginalTwoBool
        (ProbabilityMeasure.convexComb
          (ProbabilityMeasure.ofReal_add_ofReal_one_sub hε0 hε1)
          (diracBool x) (diracBool y)) k l =
      ε * ((if x k then (1 : ℝ) else 0) * (if x l then (1 : ℝ) else 0)) +
        (1 - ε) * ((if y k then (1 : ℝ) else 0) * (if y l then (1 : ℝ) else 0)) := by
  rw [← integral_coordBool_mul_eq_marginalTwoBool,
    integral_convexComb (ProbabilityMeasure.ofReal_add_ofReal_one_sub hε0 hε1)
      (diracBool x) (diracBool y) (integrable_bool_finite _ _) (integrable_bool_finite _ _),
    integral_diracBool, integral_diracBool,
    ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)]

private lemma diracBool_mem_negAssociatedSetBool {n : ℕ} (x : Fin n → Bool) :
    diracBool x ∈ negAssociatedSetBool n := by
  rw [mem_negAssociatedSetBool_iff]
  have hy : ∀ᵐ y : Fin n → Bool ∂(diracBool x : Measure (Fin n → Bool)), y = x :=
    (ae_dirac_iff (measurableSet_singleton x)).mpr rfl
  exact (isNegAssociated_const (P := (diracBool x : Measure (Fin n → Bool))) x).congr
    fun i ↦ hy.mono fun _ h ↦ (congrFun h i).symm

/-- **Lemma 2 (first part, `\label{NCmarginal}` in `arXiv:2304.09737v1`)**: for any `i : Fin n`
and `0 < ε < 1`, there exists a negatively correlated distribution `μ` on `Fin n → Bool` with
one-dimensional marginal `marginalOneBool μ i = ε`. -/
theorem exists_mem_negCorrelatedSetBool_marginalOneBool_eq {n : ℕ} (i : Fin n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ μ ∈ negCorrelatedSetBool n, marginalOneBool μ i = ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · by_cases hn1 : n = 1
    · subst hn1
      let μ := ProbabilityMeasure.convexComb
        (ProbabilityMeasure.ofReal_add_ofReal_one_sub hε0.le hε1.le)
        (diracBool (n := 1) fun _ ↦ true) (diracBool (n := 1) fun _ ↦ false)
      refine ⟨μ, ?_, ?_⟩
      · rw [mem_negCorrelatedSetBool_iff_marginal]
        intro k l hkl; exact (hkl (Subsingleton.elim k l)).elim
      · rw [convexComb_diracBool_marginalOne _ _ hε0.le hε1.le]; simp
    · have hn2 : 2 ≤ n := by omega
      let j : Fin n := if i.1 = 0 then ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn2⟩ else ⟨0, hn⟩
      have hij : i ≠ j := by
        intro h; dsimp [j] at h
        split_ifs at h with hi0 <;> (have := congrArg Fin.val h; simp at this; omega)
      let μ := ProbabilityMeasure.convexComb
        (ProbabilityMeasure.ofReal_add_ofReal_one_sub hε0.le hε1.le)
        (diracBool (basisBool i)) (diracBool (basisBool j))
      refine ⟨μ, ?_, ?_⟩
      · rw [mem_negCorrelatedSetBool_iff_marginal]
        intro k l hkl
        have htwo : marginalTwoBool μ k l = 0 := by
          rw [convexComb_diracBool_marginalTwo _ _ hε0.le hε1.le]
          simp only [basisBool, decide_eq_true_eq]
          by_cases hki : k = i <;> by_cases hli : l = i <;>
            by_cases hkj : k = j <;> by_cases hlj : l = j <;> simp_all
        have hone_k : 0 ≤ marginalOneBool μ k := by
          rw [convexComb_diracBool_marginalOne _ _ hε0.le hε1.le]; split_ifs <;> linarith
        have hone_l : 0 ≤ marginalOneBool μ l := by
          rw [convexComb_diracBool_marginalOne _ _ hε0.le hε1.le]; split_ifs <;> linarith
        rw [htwo]
        exact mul_nonneg hone_k hone_l
      · rw [convexComb_diracBool_marginalOne _ _ hε0.le hε1.le]; simp [basisBool, hij]

/-- **Lemma 2 (second part, `\label{NCmarginal}` in `arXiv:2304.09737v1`)**: given strictly
positive probabilities `ε : Fin n → ℝ` summing to `1`, the convex combination
`∑ i, ε i • δ_{e_i}` on the standard basis vectors of `Fin n → Bool` is strictly negatively
correlated (hence negatively correlated) and satisfies `marginalOneBool μ i = ε i` for all `i`. -/
theorem exists_mem_strictlyNegCorrelatedSetBool_marginalOneBool_eq_of_sum_eq_one {n : ℕ}
    {ε : Fin n → ℝ} (hpos : ∀ i, 0 < ε i) (hsum : ∑ i, ε i = 1) :
    ∃ μ ∈ strictlyNegCorrelatedSetBool n,
      μ ∈ negCorrelatedSetBool n ∧ ∀ i, marginalOneBool μ i = ε i := by
  let pVec : (Fin n → Bool) → ℝ := fun x ↦ ∑ i : Fin n, if x = basisBool i then ε i else 0
  have hp_nonneg : ∀ x, 0 ≤ pVec x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> linarith [hpos i]
  have hp_sum : ∑ x : Fin n → Bool, pVec x = 1 := by
    dsimp [pVec]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        ∑ x : Fin n → Bool, (if x = basisBool i then ε i else 0) = ε i := fun i ↦ by
      rw [Finset.sum_eq_single (basisBool i)]
      · simp
      · intro x _ hx; simp [hx]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hinner]
    exact hsum
  let μ : ProbabilityMeasure (Fin n → Bool) :=
    ProbabilityMeasure.homeomorphSimplex.symm ⟨pVec, hp_nonneg, hp_sum⟩
  have hmass : ∀ x : Fin n → Bool, μ.toMassVector x = pVec x := fun x ↦
    ProbabilityMeasure.homeomorphSimplex_symm_apply _ x
  have hbasis_inj : Function.Injective (basisBool (n := n)) := fun a b hab ↦ by
    have h := congrFun hab a
    simpa [basisBool] using h
  have hmass_basis : ∀ i : Fin n, μ.toMassVector (basisBool i) = ε i := fun i ↦ by
    rw [hmass]
    dsimp [pVec]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hbasis_inj.ne hki.symm]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hmass_other : ∀ x : Fin n → Bool, (∀ i, x ≠ basisBool i) → μ.toMassVector x = 0 := by
    intro x hx
    rw [hmass]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ absurd h (hx i)
  have hmarg1 : ∀ j : Fin n, marginalOneBool μ j = ε j := fun j ↦ by
    rw [marginalOneBool_eq_sum_toMassVector, Finset.sum_eq_single (basisBool j)]
    · exact hmass_basis j
    · intro x hx hne
      have hxj : x j = true := (Finset.mem_filter.mp hx).2
      refine hmass_other x fun i hxi ↦ ?_
      have hji : j = i := by
        have h := congrFun hxi j
        simpa [basisBool, hxj] using h
      exact hne (hxi.trans (congrArg basisBool hji.symm))
    · intro hmem
      refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) hmem
      simp [basisBool]
  have hmarg2 : ∀ k l : Fin n, k ≠ l → marginalTwoBool μ k l = 0 := fun k l hkl ↦ by
    rw [marginalTwoBool_eq_sum_toMassVector]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨_, hxk, hxl⟩ := Finset.mem_filter.mp hx
    refine hmass_other x fun i hxi ↦ hkl ?_
    have hki : k = i := by have h := congrFun hxi k; simpa [basisBool, hxk] using h
    have hli : l = i := by have h := congrFun hxi l; simpa [basisBool, hxl] using h
    exact hki.trans hli.symm
  have hstrict : μ ∈ strictlyNegCorrelatedSetBool n := by
    rw [mem_strictlyNegCorrelatedSetBool_iff_marginal]
    intro k l hkl
    rw [hmarg2 k l hkl, hmarg1 k, hmarg1 l]
    exact mul_pos (hpos k) (hpos l)
  exact ⟨μ, hstrict, mem_negCorrelatedSetBool_iff.mpr
    (mem_strictlyNegCorrelatedSetBool_iff.mp hstrict).isNegCorrelated, hmarg1⟩

private lemma not_convex_bool_of_dirac_subset {n : ℕ} (hn : 2 ≤ n)
    {S : Set (ProbabilityMeasure (Fin n → Bool))}
    (hdirac : ∀ x : Fin n → Bool, diracBool x ∈ S)
    (hsub : S ⊆ negCorrelatedSetBool n) :
    ¬ Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S) := by
  intro hconv
  let x₁ : Fin n → Bool := fun k ↦ decide (k.1 = 0 ∨ k.1 = 1)
  let x₀ : Fin n → Bool := fun _ ↦ false
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let ρ := ProbabilityMeasure.convexComb
    (ProbabilityMeasure.ofReal_add_ofReal_one_sub h0 h1) (diracBool x₁) (diracBool x₀)
  have hρ_nc : ρ ∈ negCorrelatedSetBool n :=
    hsub ((ProbabilityMeasure.convex_toMeasure_iff_real _).mp hconv (hdirac x₁) (hdirac x₀) h0 h1)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hle := (mem_negCorrelatedSetBool_iff_marginal.mp hρ_nc) i₀ i₁ hi01
  have hm0 : marginalOneBool ρ i₀ = 1 / 2 := by
    rw [convexComb_diracBool_marginalOne _ _ h0 h1]; simp [x₁, x₀, i₀]
  have hm1 : marginalOneBool ρ i₁ = 1 / 2 := by
    rw [convexComb_diracBool_marginalOne _ _ h0 h1]; simp [x₁, x₀, i₁]
  have hm01 : marginalTwoBool ρ i₀ i₁ = 1 / 2 := by
    rw [convexComb_diracBool_marginalTwo _ _ h0 h1]; simp [x₁, x₀, i₀, i₁]
  rw [hm0, hm1, hm01] at hle
  linarith

/-- **Corollary 3 (first part) in `arXiv:2304.09737v1`**: for `2 ≤ n`, the space of negatively
correlated probability measures on `Fin n → Bool` is not convex. -/
theorem not_convex_negCorrelatedSetBool {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' negCorrelatedSetBool n) :=
  not_convex_bool_of_dirac_subset hn
    (fun x ↦ negAssociatedSetBool_subset_negCorrelatedSetBool n
      (diracBool_mem_negAssociatedSetBool x))
    (Set.Subset.rfl)

/-- Simplex-coordinate (`toMassVector`) formulation of `not_convex_negCorrelatedSetBool`. -/
theorem not_convex_image_toMassVector_negCorrelatedSetBool {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ (ProbabilityMeasure.toMassVector '' negCorrelatedSetBool n) :=
  (ProbabilityMeasure.convex_image_toMassVector_iff _).not.mpr (not_convex_negCorrelatedSetBool hn)

/-- Fixed-marginal slice
`E_{p_1,...,p_n} = {μ ∈ negCorrelatedSetBool n | ∀ i, marginalOneBool μ i = p i}`
of negatively correlated probability measures on `Fin n → Bool`. -/
def fixedMarginalSliceBool (n : ℕ) (p : Fin n → ℝ) : Set (ProbabilityMeasure (Fin n → Bool)) :=
  {μ ∈ negCorrelatedSetBool n | ∀ i, marginalOneBool μ i = p i}

theorem fixedMarginalSliceBool_def (n : ℕ) (p : Fin n → ℝ) :
    fixedMarginalSliceBool n p =
      {μ ∈ negCorrelatedSetBool n | ∀ i, marginalOneBool μ i = p i} := by rfl

@[simp, grind =]
theorem mem_fixedMarginalSliceBool_iff {n : ℕ} {p : Fin n → ℝ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ fixedMarginalSliceBool n p ↔
      μ ∈ negCorrelatedSetBool n ∧ ∀ i, marginalOneBool μ i = p i := by rfl

/-- **Corollary 3 (second part) in `arXiv:2304.09737v1`**: for every prescribed one-dimensional
marginal vector `p : Fin n → ℝ`, the fixed-marginal slice `fixedMarginalSliceBool n p` is
convex. -/
theorem convex_fixedMarginalSliceBool (n : ℕ) (p : Fin n → ℝ) :
    Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' fixedMarginalSliceBool n p) := by
  rw [ProbabilityMeasure.convex_toMeasure_iff_real]
  intro μ ν hμ hν t ht0 ht1
  rcases mem_fixedMarginalSliceBool_iff.mp hμ with ⟨hμ_nc, hμ_marg⟩
  rcases mem_fixedMarginalSliceBool_iff.mp hν with ⟨hν_nc, hν_marg⟩
  rw [mem_negCorrelatedSetBool_iff_marginal] at hμ_nc hν_nc
  let hab := ProbabilityMeasure.ofReal_add_ofReal_one_sub ht0 ht1
  let ρ := ProbabilityMeasure.convexComb hab μ ν
  have hρ_marg : ∀ i, marginalOneBool ρ i = p i := fun i ↦ by
    rw [← integral_coordBool_eq_marginalOneBool,
      integral_convexComb hab μ ν (integrable_bool_finite _ _) (integrable_bool_finite _ _),
      integral_coordBool_eq_marginalOneBool, integral_coordBool_eq_marginalOneBool,
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
      hμ_marg i, hν_marg i]
    ring
  rw [mem_fixedMarginalSliceBool_iff, mem_negCorrelatedSetBool_iff_marginal]
  refine ⟨fun i j hij ↦ ?_, hρ_marg⟩
  have hsub := integral_mul_sub_mul_integral_convexComb hab μ ν
    (f := fun x : Fin n → Bool ↦ if x i then (1 : ℝ) else 0)
    (g := fun x : Fin n → Bool ↦ if x j then (1 : ℝ) else 0)
    (integrable_bool_finite _ _) (integrable_bool_finite _ _) (integrable_bool_finite _ _)
    (integrable_bool_finite _ _) (integrable_bool_finite _ _) (integrable_bool_finite _ _)
  dsimp only [ρ] at hsub hρ_marg
  simp only [integral_coordBool_mul_eq_marginalTwoBool,
    integral_coordBool_eq_marginalOneBool] at hsub
  rw [ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
    hμ_marg i, hμ_marg j, hν_marg i, hν_marg j, hρ_marg i, hρ_marg j] at hsub
  have hμ_le := hμ_nc i j hij
  have hν_le := hν_nc i j hij
  rw [hμ_marg i, hμ_marg j] at hμ_le
  rw [hν_marg i, hν_marg j] at hν_le
  have h1 : t * (marginalTwoBool μ i j - p i * p j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr hμ_le)
  have h2 : (1 - t) * (marginalTwoBool ν i j - p i * p j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (sub_nonpos.mpr hν_le)
  rw [hρ_marg i, hρ_marg j]
  linarith

/-- Simplex-coordinate (`toMassVector`) formulation of `convex_fixedMarginalSliceBool`. -/
theorem convex_image_toMassVector_fixedMarginalSliceBool (n : ℕ) (p : Fin n → ℝ) :
    Convex ℝ (ProbabilityMeasure.toMassVector '' fixedMarginalSliceBool n p) :=
  (ProbabilityMeasure.convex_image_toMassVector_iff _).mpr (convex_fixedMarginalSliceBool n p)

/-- **Lemma 3 in `arXiv:2304.09737v1`**: for any `i : Fin n` and `0 < ε < 1`, there exists a
negatively associated distribution `μ` on `Fin n → Bool` with one-dimensional marginal
`marginalOneBool μ i = ε`. -/
theorem exists_mem_negAssociatedSetBool_marginalOneBool_eq {n : ℕ} (i : Fin n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ μ ∈ negAssociatedSetBool n, marginalOneBool μ i = ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · by_cases hn1 : n = 1
    · subst hn1
      let μ := ProbabilityMeasure.convexComb
        (ProbabilityMeasure.ofReal_add_ofReal_one_sub hε0.le hε1.le)
        (diracBool (n := 1) fun _ ↦ true) (diracBool (n := 1) fun _ ↦ false)
      refine ⟨μ, ?_, ?_⟩
      · rw [mem_negAssociatedSetBool_iff]
        exact ProbabilityTheory.isNegAssociated_of_subsingleton _
      · rw [convexComb_diracBool_marginalOne _ _ hε0.le hε1.le]; simp
    · have hn2 : 2 ≤ n := by omega
      let j : Fin n := if i.1 = 0 then ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn2⟩ else ⟨0, hn⟩
      have hij : i ≠ j := by
        intro h; dsimp [j] at h
        split_ifs at h with hi0 <;> (have := congrArg Fin.val h; simp at this; omega)
      let hab := ProbabilityMeasure.ofReal_add_ofReal_one_sub hε0.le hε1.le
      let μ := ProbabilityMeasure.convexComb hab (diracBool (basisBool i)) (diracBool (basisBool j))
      refine ⟨μ, ?_, ?_⟩
      · rw [isNegAssociated_bool_iff_upperSet]
        intro I J hIJ A B hA _ hAuniv hB _ hBuniv
        have hdisj_supp : ∀ r : Fin n,
            A.indicator (fun _ ↦ (1 : ℝ)) (fun k : I ↦ basisBool r k.1) *
              B.indicator (fun _ ↦ (1 : ℝ)) (fun l : J ↦ basisBool r l.1) = 0 := by
          intro r
          by_cases hA_mem : (fun k : I ↦ basisBool r k.1) ∈ A
          · by_cases hB_mem : (fun l : J ↦ basisBool r l.1) ∈ B
            · exfalso
              have hbotA : (fun _ : I ↦ false) ∉ A := fun hmem ↦
                hAuniv (Set.eq_univ_of_forall fun u ↦ hA (fun _ ↦ Bool.false_le _) hmem)
              have hbotB : (fun _ : J ↦ false) ∉ B := fun hmem ↦
                hBuniv (Set.eq_univ_of_forall fun v ↦ hB (fun _ ↦ Bool.false_le _) hmem)
              have exA : ∃ k : I, basisBool r k.1 = true := by
                by_contra hno; push Not at hno
                exact hbotA ((funext fun k ↦ Bool.eq_false_iff.mpr (hno k) :
                  (fun k : I ↦ basisBool r k.1) = fun _ ↦ false) ▸ hA_mem)
              have exB : ∃ l : J, basisBool r l.1 = true := by
                by_contra hno; push Not at hno
                exact hbotB ((funext fun l ↦ Bool.eq_false_iff.mpr (hno l) :
                  (fun l : J ↦ basisBool r l.1) = fun _ ↦ false) ▸ hB_mem)
              rcases exA with ⟨k, hk⟩
              rcases exB with ⟨l, hl⟩
              simp only [basisBool, decide_eq_true_eq] at hk hl
              exact Finset.disjoint_left.mp hIJ k.2 (hk.trans hl.symm ▸ l.2)
            · simp [Set.indicator_of_notMem hB_mem]
          · simp [Set.indicator_of_notMem hA_mem]
        rw [covariance_eq_sub (memLp_bool_finite _ _) (memLp_bool_finite _ _)]
        simp only [Pi.mul_apply]
        have hint_prod :
            ∫ x : Fin n → Bool,
              A.indicator (fun _ ↦ (1 : ℝ)) (fun k : I ↦ x k.1) *
                B.indicator (fun _ ↦ (1 : ℝ)) (fun l : J ↦ x l.1)
              ∂(μ : Measure (Fin n → Bool)) = 0 := by
          rw [integral_convexComb hab (diracBool (basisBool i)) (diracBool (basisBool j))
            (integrable_bool_finite _ _) (integrable_bool_finite _ _),
            integral_diracBool, integral_diracBool, hdisj_supp i, hdisj_supp j]
          ring
        have hint_A : 0 ≤ ∫ x : Fin n → Bool,
            A.indicator (fun _ ↦ (1 : ℝ)) (fun k : I ↦ x k.1) ∂(μ : Measure (Fin n → Bool)) :=
          integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hint_B : 0 ≤ ∫ x : Fin n → Bool,
            B.indicator (fun _ ↦ (1 : ℝ)) (fun l : J ↦ x l.1) ∂(μ : Measure (Fin n → Bool)) :=
          integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        rw [hint_prod]
        nlinarith
      · rw [convexComb_diracBool_marginalOne _ _ hε0.le hε1.le]; simp [basisBool, hij]

/-- **Corollary 4 in `arXiv:2304.09737v1`**: for `2 ≤ n`, the space of negatively associated
probability measures on `Fin n → Bool` is not convex. -/
theorem not_convex_negAssociatedSetBool {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' negAssociatedSetBool n) :=
  not_convex_bool_of_dirac_subset hn diracBool_mem_negAssociatedSetBool
    (negAssociatedSetBool_subset_negCorrelatedSetBool n)

/-- Simplex-coordinate (`toMassVector`) formulation of `not_convex_negAssociatedSetBool`. -/
theorem not_convex_image_toMassVector_negAssociatedSetBool {n : ℕ} (hn : 2 ≤ n) :
    ¬ Convex ℝ (ProbabilityMeasure.toMassVector '' negAssociatedSetBool n) :=
  (ProbabilityMeasure.convex_image_toMassVector_iff _).not.mpr (not_convex_negAssociatedSetBool hn)

end BooleanConvexity

end Papers.arxiv_2304_09737
