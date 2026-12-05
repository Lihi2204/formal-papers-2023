module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2310_19807.FisherConcentration

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Independent Product Probability Spaces and Measure-Valued Measurability

Independent finite product probability measures `iidProdMeasure = Measure.pi (fun _ : κ ↦ q)` on
`κ → S₀`, Fubini-type marginal and isolated-coordinate vanishing identities for bounded measurable
vector and matrix estimators, and Borel/Giry measurability of `θ ↦ iidProdMeasure (ν θ)`.

## Main declarations

- **Independent product probability measures**: `iidProdMeasure`, `iidProdMeasure_def`,
  `isProbabilityMeasure_iidProdMeasure`, `measurable_iidProdMeasure`.
- **Marginal and isolated-coordinate integral identities**: `iidProdMeasure_integral_single`,
  `iidProdMeasure_integral_isolated_zero`, `iidProdMeasure_unbiased_vec`,
  `iidProdMeasure_unbiased_mat`, `iidProdMeasure_orth_vec`,
  `iidProdMeasure_fourth_moment_isolated_zero`.

## Source correspondence

Supports `main.tex` (`arXiv:2310.19807v1`, Appendix A
`\label{lemma:sample_complexity}` and Section 4 `\label{fednpg_admm_converge_rate}`) for
federated i.i.d. mini-batch product spaces and Markov rollout parameter transitions.
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Independent product probability spaces -/

section IndependentProductSpaces

variable {d : ℕ}

/-- Independent product probability measure `Measure.pi (fun _ : κ ↦ q)` on `κ → S₀`. -/
noncomputable def iidProdMeasure {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀]
    (q : Measure S₀) : Measure (κ → S₀) :=
  Measure.pi (fun _ : κ ↦ q)

/-- Definitional unfolding of `iidProdMeasure`. -/
theorem iidProdMeasure_def {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀] (q : Measure S₀) :
    iidProdMeasure (κ := κ) q = Measure.pi (fun _ : κ ↦ q) := by rfl

/-- `iidProdMeasure q` is a probability measure whenever `q` is a probability measure. -/
theorem isProbabilityMeasure_iidProdMeasure {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀]
    (q : Measure S₀) [IsProbabilityMeasure q] :
    IsProbabilityMeasure (iidProdMeasure (κ := κ) q) := by
  rw [iidProdMeasure_def]; infer_instance

/-- Borel/Giry measurability of the i.i.d. product probability measure map
`θ ↦ iidProdMeasure (ν θ)` on `κ → S₀` when each `ν θ` is a probability measure and `ν` is
measurable. -/
theorem measurable_iidProdMeasure {Θ κ S₀ : Type*} [MeasurableSpace Θ] [Fintype κ]
    [MeasurableSpace S₀] {ν : Θ → Measure S₀} (hν_prob : ∀ θ, IsProbabilityMeasure (ν θ))
    (hν_meas : Measurable ν) : Measurable (fun θ ↦ iidProdMeasure (κ := κ) (ν θ)) := by
  have : ∀ θ, IsProbabilityMeasure (iidProdMeasure (κ := κ) (ν θ)) := fun θ ↦ by
    have := hν_prob θ
    exact isProbabilityMeasure_iidProdMeasure (ν θ)
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_pi (α := fun _ : κ ↦ S₀)).symm (isPiSystem_pi (α := fun _ : κ ↦ S₀)) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [Set.mem_univ_pi] at ht
  have hpi : (fun θ ↦ iidProdMeasure (κ := κ) (ν θ) (Set.pi Set.univ t)) =
      fun θ ↦ ∏ i : κ, ν θ (t i) := by
    funext θ
    have := hν_prob θ
    rw [iidProdMeasure_def, Measure.pi_pi]
  rw [hpi]
  exact Finset.measurable_fun_prod Finset.univ fun i _ ↦
    (Measure.measurable_coe (ht i).out).comp hν_meas

private noncomputable def piSplitEquiv {κ S₀ : Type*} [DecidableEq κ] [MeasurableSpace S₀]
    (m : κ) : (κ → S₀) ≃ᵐ S₀ × ({j : κ // j ≠ m} → S₀) :=
  let _inst : Unique {j : κ // j = m} := ⟨⟨⟨m, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ S₀) (fun j ↦ j = m)).trans
    ((MeasurableEquiv.funUnique {j : κ // j = m} S₀).prodCongr (MeasurableEquiv.refl _))

private theorem piSplitEquiv_symm_apply {κ S₀ : Type*} [DecidableEq κ] [MeasurableSpace S₀]
    (m : κ) (s : S₀) (x : {j : κ // j ≠ m} → S₀) (j : κ) :
    (piSplitEquiv (S₀ := S₀) m).symm (s, x) j = if h : j = m then s else x ⟨j, h⟩ := by
  let _inst : Unique {j : κ // j = m} := ⟨⟨⟨m, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ S₀) (fun j ↦ j = m)).symm
    (fun _ : {j : κ // j = m} ↦ s, x) j = if h : j = m then s else x ⟨j, h⟩
  by_cases h : j = m <;> simp [h]

private theorem measurePreserving_piSplitEquiv {κ S₀ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace S₀] (q : Measure S₀) [IsProbabilityMeasure q] (m : κ) :
    MeasurePreserving (piSplitEquiv (S₀ := S₀) m) (iidProdMeasure (κ := κ) q)
      (q.prod (Measure.pi fun _ : {j : κ // j ≠ m} ↦ q)) := by
  let _inst : Unique {j : κ // j = m} := ⟨⟨⟨m, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  rw [iidProdMeasure_def]
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique {j : κ // j = m} S₀)
      (@Measure.pi _ (fun _ ↦ S₀) (Subtype.fintype _) _ fun _ ↦ q) q := by
    convert measurePreserving_funUnique q {j : κ // j = m}
  exact (h2.prod (MeasurePreserving.id _)).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : κ ↦ q) (fun j ↦ j = m))

/-- Marginal expectation of a bounded measurable single-coordinate real function on an i.i.d.
product measure space. -/
theorem iidProdMeasure_integral_single {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀]
    (q : Measure S₀) [IsProbabilityMeasure q] (m : κ)
    {f : S₀ → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bound : ∀ s, |f s| ≤ C) :
    ∫ ω : κ → S₀, f (ω m) ∂iidProdMeasure q = ∫ s : S₀, f s ∂q := by
  classical
  let μRest : Measure ({j : κ // j ≠ m} → S₀) := Measure.pi fun _ ↦ q
  have hf_int : Integrable (fun p : S₀ × ({j : κ // j ≠ m} → S₀) ↦ f p.1) (q.prod μRest) :=
    Integrable.of_bound (hf_meas.comp measurable_fst).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hf_bound p.1)
  have hcomp : ∫ ω : κ → S₀, f (ω m) ∂iidProdMeasure q =
      ∫ p : S₀ × ({j : κ // j ≠ m} → S₀), f p.1 ∂(q.prod μRest) := by
    rw [show (fun ω : κ → S₀ ↦ f (ω m)) =
        (fun p : S₀ × ({j : κ // j ≠ m} → S₀) ↦ f p.1) ∘ piSplitEquiv m from rfl]
    exact (measurePreserving_piSplitEquiv q m).integral_comp' (fun p ↦ f p.1)
  rw [hcomp, integral_prod _ hf_int]; simp

/-- Expectation of a bounded measurable product factoring out one independent coordinate `m`
vanishes whenever the marginal expectation of `f` at `m` is `0`. -/
theorem iidProdMeasure_integral_isolated_zero {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀]
    [DecidableEq κ] (q : Measure S₀) [IsProbabilityMeasure q] {m : κ}
    {f : S₀ → ℝ} (hf_meas : Measurable f) {Cf : ℝ} (hf_bound : ∀ s, |f s| ≤ Cf)
    (hf : ∫ s : S₀, f s ∂q = 0)
    {g : (κ → S₀) → ℝ} (hg_meas : Measurable g) {Cg : ℝ} (hg_bound : ∀ ω, |g ω| ≤ Cg)
    (hg_indep : ∀ ω : κ → S₀, ∀ s : S₀, g (Function.update ω m s) = g ω) :
    ∫ ω : κ → S₀, f (ω m) * g ω ∂iidProdMeasure q = 0 := by
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero q
  let e := piSplitEquiv (S₀ := S₀) m
  let μRest : Measure ({j : κ // j ≠ m} → S₀) := Measure.pi fun _ ↦ q
  have h_int : Integrable
      (fun p : S₀ × ({j : κ // j ≠ m} → S₀) ↦ f (e.symm p m) * g (e.symm p)) (q.prod μRest) :=
    Integrable.of_bound ((hf_meas.comp ((measurable_pi_apply m).comp e.symm.measurable)).mul
      (hg_meas.comp e.symm.measurable)).aestronglyMeasurable (Cf * Cg)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bound _) (hg_bound _) (abs_nonneg _)
          ((abs_nonneg _).trans (hf_bound s₀)))
  rw [((measurePreserving_piSplitEquiv q m).symm.integral_comp'
    (fun ω ↦ f (ω m) * g ω)).symm, integral_prod_symm _ h_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  have heq_inner : (fun s : S₀ ↦ f (e.symm (s, x) m) * g (e.symm (s, x))) =
      fun s : S₀ ↦ f s * g (e.symm (s₀, x)) := funext fun s ↦ by
    have hupd : e.symm (s, x) = Function.update (e.symm (s₀, x)) m s := by
      ext j; by_cases hjm : j = m <;> simp [e, piSplitEquiv_symm_apply, hjm]
    rw [show e.symm (s, x) m = s from by simp [e, piSplitEquiv_symm_apply], hupd, hg_indep]
  rw [heq_inner, integral_mul_const, hf, zero_mul]; rfl

private theorem integrable_piLp_coord {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ)
    {C : ℝ} (hbd : ∀ a, ‖φ a‖ ≤ C) (j : Fin d) :
    Integrable (fun a ↦ WithLp.ofLp (φ a) j) ν :=
  Integrable.of_bound
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hφ).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun a ↦ by
      rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le (φ a) j).trans (hbd a))

/-- Unbiasedness of a single-coordinate bounded measurable vector estimator on an i.i.d. product
measure space. -/
theorem iidProdMeasure_unbiased_vec {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀]
    (q : Measure S₀) [IsProbabilityMeasure q]
    {φ : S₀ → EuclideanSpace ℝ (Fin d)} (hφ_meas : Measurable φ)
    {C : ℝ} (hφ_bound : ∀ s, ‖φ s‖ ≤ C)
    {μ : EuclideanSpace ℝ (Fin d)} (hmean : ∫ s : S₀, φ s ∂q = μ) (m : κ) :
    ∫ ω : κ → S₀, φ (ω m) ∂iidProdMeasure q = μ := by
  have : IsProbabilityMeasure (iidProdMeasure (κ := κ) q) := isProbabilityMeasure_iidProdMeasure q
  ext j
  rw [← hmean, eval_integral_piLp (integrable_piLp_coord (iidProdMeasure q)
      (φ := fun ω ↦ φ (ω m)) (hφ_meas.comp (measurable_pi_apply m)) (fun ω ↦ hφ_bound (ω m))) j,
    eval_integral_piLp (integrable_piLp_coord q hφ_meas hφ_bound) j]
  exact iidProdMeasure_integral_single q m
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hφ_meas)
    (fun s ↦ (PiLp.norm_apply_le (φ s) j).trans (hφ_bound s))

/-- Unbiasedness of a single-coordinate bounded measurable matrix estimator on an i.i.d. product
measure space. -/
theorem iidProdMeasure_unbiased_mat {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀]
    (q : Measure S₀) [IsProbabilityMeasure q]
    {Φ : S₀ → Matrix (Fin d) (Fin d) ℝ} (hΦ_meas : Measurable Φ)
    {C : ℝ} (hΦ_bound : ∀ s r c, |Φ s r c| ≤ C)
    {M : Matrix (Fin d) (Fin d) ℝ} (hmean : ∀ r c, ∫ s : S₀, Φ s r c ∂q = M r c) (m : κ) :
    ∀ r c, ∫ ω : κ → S₀, Φ (ω m) r c ∂iidProdMeasure q = M r c := fun r c ↦ by
  rw [← hmean r c]
  exact iidProdMeasure_integral_single q m
    ((Matrix.measurable_apply (i := r) (j := c)).comp hΦ_meas) (fun s ↦ hΦ_bound s r c)

/-- Pairwise centered orthogonality of bounded measurable coordinate vector estimators on an i.i.d.
product measure space. -/
theorem iidProdMeasure_orth_vec {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀]
    (q : Measure S₀) [IsProbabilityMeasure q]
    {φ : S₀ → EuclideanSpace ℝ (Fin d)} (hφ_meas : Measurable φ)
    {C : ℝ} (hφ_bound : ∀ s, ‖φ s‖ ≤ C)
    {μ : EuclideanSpace ℝ (Fin d)} (hmean : ∫ s : S₀, φ s ∂q = μ)
    {m₁ m₂ : κ} (hne : m₁ ≠ m₂) :
    ∫ ω : κ → S₀, ⟪φ (ω m₁) - μ, φ (ω m₂) - μ⟫ ∂iidProdMeasure q = 0 := by
  classical
  have : IsProbabilityMeasure (iidProdMeasure (κ := κ) q) := isProbabilityMeasure_iidProdMeasure q
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero q
  have hcoord_meas : ∀ j : Fin d, Measurable (fun s : S₀ ↦ WithLp.ofLp (φ s - μ) j) := fun j ↦ by
    simp_rw [PiLp.sub_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hφ_meas).sub
      measurable_const
  have hcoord_bd : ∀ (j : Fin d) (s : S₀), |WithLp.ofLp (φ s - μ) j| ≤ C + ‖μ‖ := fun j s ↦
    (PiLp.norm_apply_le (φ s - μ) j).trans
      ((norm_sub_le _ _).trans (add_le_add (hφ_bound s) le_rfl))
  have h_int : ∀ j : Fin d, Integrable (fun ω : κ → S₀ ↦
      WithLp.ofLp (φ (ω m₁) - μ) j * WithLp.ofLp (φ (ω m₂) - μ) j) (iidProdMeasure q) := fun j ↦
    Integrable.of_bound (((hcoord_meas j).comp (measurable_pi_apply m₁)).mul
      ((hcoord_meas j).comp (measurable_pi_apply m₂))).aestronglyMeasurable ((C + ‖μ‖) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hcoord_bd j (ω m₁)) (hcoord_bd j (ω m₂)) (abs_nonneg _)
          (add_nonneg ((norm_nonneg _).trans (hφ_bound s₀)) (norm_nonneg _)))
  simp_rw [show ∀ ω : κ → S₀, ⟪φ (ω m₁) - μ, φ (ω m₂) - μ⟫ =
      ∑ j : Fin d, WithLp.ofLp (φ (ω m₁) - μ) j * WithLp.ofLp (φ (ω m₂) - μ) j from fun ω ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]]
  rw [integral_finsetSum Finset.univ fun j _ ↦ h_int j]
  refine Finset.sum_eq_zero fun j _ ↦ iidProdMeasure_integral_isolated_zero q (m := m₁)
    (hcoord_meas j) (hcoord_bd j) (by
      have hq := integrable_piLp_coord q hφ_meas hφ_bound
      rw [show (fun s : S₀ ↦ WithLp.ofLp (φ s - μ) j) =
          fun s : S₀ ↦ WithLp.ofLp (φ s) j - WithLp.ofLp μ j from funext fun _ ↦ by simp,
        integral_sub (hq j) (integrable_const _), ← eval_integral_piLp hq j, hmean,
        show (∫ _ : S₀, WithLp.ofLp μ j ∂q) = WithLp.ofLp μ j by simp, sub_self])
    ((hcoord_meas j).comp (measurable_pi_apply m₂)) (fun ω ↦ hcoord_bd j (ω m₂))
    fun ω s ↦ by rw [Function.update_of_ne hne.symm]

private theorem iidProdMeasure_fourth_moment_first_isolated {κ S₀ : Type*} [Fintype κ]
    [MeasurableSpace S₀] (q : Measure S₀) [IsProbabilityMeasure q]
    {Φ : S₀ → Matrix (Fin d) (Fin d) ℝ} (hΦ_meas : Measurable Φ)
    {C : ℝ} (hΦ_bound : ∀ s r c, |Φ s r c| ≤ C)
    {M : Matrix (Fin d) (Fin d) ℝ} (hmean : ∀ r c, ∫ s : S₀, Φ s r c ∂q = M r c)
    {a b c e : κ} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) :
    ∫ ω : κ → S₀, frobInner (Φ (ω a) - M) (Φ (ω b) - M) *
      frobInner (Φ (ω c) - M) (Φ (ω e) - M) ∂iidProdMeasure q = 0 := by
  classical
  have : IsProbabilityMeasure (iidProdMeasure (κ := κ) q) := isProbabilityMeasure_iidProdMeasure q
  let B_entry : ℝ := max C 0 + ∑ r : Fin d, ∑ c : Fin d, |M r c|
  have hB0 : 0 ≤ B_entry := add_nonneg (le_max_right C 0)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hcent_meas : ∀ r c : Fin d, Measurable (fun s : S₀ ↦ (Φ s - M) r c) := fun r c ↦ by
    simp_rw [Matrix.sub_apply]
    exact ((Matrix.measurable_apply (i := r) (j := c)).comp hΦ_meas).sub measurable_const
  have hcent_bd : ∀ (r c : Fin d) (s : S₀), |(Φ s - M) r c| ≤ B_entry := fun r c s ↦ by
    rw [Matrix.sub_apply]
    exact (abs_sub _ _).trans (add_le_add ((hΦ_bound s r c).trans (le_max_left _ _))
      ((Finset.single_le_sum (fun c' _ ↦ abs_nonneg (M r c')) (Finset.mem_univ c)).trans
        (Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun c' _ ↦ abs_nonneg (M r' c'))
          (Finset.mem_univ r))))
  have hcenter : ∀ r c : Fin d, ∫ s : S₀, (Φ s - M) r c ∂q = 0 := fun r c ↦ by
    have hΦ_int : Integrable (fun s : S₀ ↦ Φ s r c) q := Integrable.of_bound
      ((Matrix.measurable_apply (i := r) (j := c)).comp hΦ_meas).aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact (hΦ_bound s r c).trans (le_max_left _ _))
    rw [show (fun s : S₀ ↦ (Φ s - M) r c) = fun s : S₀ ↦ Φ s r c - M r c from rfl,
      integral_sub hΦ_int (integrable_const _), hmean r c,
      show (∫ _ : S₀, M r c ∂q) = M r c by simp, sub_self]
  have hfrob_meas : Measurable (fun ω : κ → S₀ ↦ frobInner (Φ (ω c) - M) (Φ (ω e) - M)) := by
    simp_rw [frobInner_def]
    exact Finset.measurable_fun_sum Finset.univ fun r _ ↦ Finset.measurable_fun_sum Finset.univ
      fun c' _ ↦ ((hcent_meas r c').comp (measurable_pi_apply c)).mul
        ((hcent_meas r c').comp (measurable_pi_apply e))
  have hfrob_bd : ∀ ω : κ → S₀,
      |frobInner (Φ (ω c) - M) (Φ (ω e) - M)| ≤ (d : ℝ) ^ 2 * B_entry ^ 2 := fun ω ↦ by
    rw [frobInner_def]
    have hpt : ∀ r c' : Fin d,
        |(Φ (ω c) - M) r c' * (Φ (ω e) - M) r c'| ≤ B_entry ^ 2 := fun r c' ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (hcent_bd r c' _) (hcent_bd r c' _) (abs_nonneg _) hB0
    calc |∑ r : Fin d, ∑ c' : Fin d, (Φ (ω c) - M) r c' * (Φ (ω e) - M) r c'|
        ≤ ∑ r : Fin d, |∑ c' : Fin d, (Φ (ω c) - M) r c' * (Φ (ω e) - M) r c'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin d, ∑ c' : Fin d, |(Φ (ω c) - M) r c' * (Φ (ω e) - M) r c'| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin d, ∑ _c' : Fin d, B_entry ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c' _ ↦ hpt r c'
      _ = (d : ℝ) ^ 2 * B_entry ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h_term_int : ∀ i j : Fin d, Integrable (fun ω : κ → S₀ ↦
      (Φ (ω a) - M) i j * ((Φ (ω b) - M) i j * frobInner (Φ (ω c) - M) (Φ (ω e) - M)))
      (iidProdMeasure q) := fun i j ↦ Integrable.of_bound
    ((((hcent_meas i j).comp (measurable_pi_apply a)).mul
      (((hcent_meas i j).comp (measurable_pi_apply b)).mul hfrob_meas))).aestronglyMeasurable
    (B_entry * (B_entry * ((d : ℝ) ^ 2 * B_entry ^ 2))) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hcent_bd i j (ω a)) (mul_le_mul (hcent_bd i j (ω b)) (hfrob_bd ω)
        (abs_nonneg _) hB0) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB0)
  simp_rw [show ∀ ω : κ → S₀, frobInner (Φ (ω a) - M) (Φ (ω b) - M) *
      frobInner (Φ (ω c) - M) (Φ (ω e) - M) = ∑ i : Fin d, ∑ j : Fin d, (Φ (ω a) - M) i j *
        ((Φ (ω b) - M) i j * frobInner (Φ (ω c) - M) (Φ (ω e) - M)) from fun ω ↦ by
    rw [frobInner_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ h_term_int i j]
  refine Finset.sum_eq_zero fun i _ ↦
    (integral_finsetSum Finset.univ fun j _ ↦ h_term_int i j).trans
    (Finset.sum_eq_zero fun j _ ↦ iidProdMeasure_integral_isolated_zero q (m := a)
      (hcent_meas i j) (hcent_bd i j) (hcenter i j)
      (((hcent_meas i j).comp (measurable_pi_apply b)).mul hfrob_meas)
      (fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hcent_bd i j (ω b)) (hfrob_bd ω) (abs_nonneg _) hB0)
      fun ω s ↦ by rw [Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
        Function.update_of_ne hae.symm])

/-- Vanishing of isolated-index 4th-moment Frobenius products of bounded measurable matrix
estimators on an i.i.d. product measure space. -/
theorem iidProdMeasure_fourth_moment_isolated_zero {κ S₀ : Type*} [Fintype κ] [MeasurableSpace S₀]
    (q : Measure S₀) [IsProbabilityMeasure q]
    {Φ : S₀ → Matrix (Fin d) (Fin d) ℝ} (hΦ_meas : Measurable Φ)
    {C : ℝ} (hΦ_bound : ∀ s r c, |Φ s r c| ≤ C)
    {M : Matrix (Fin d) (Fin d) ℝ} (hmean : ∀ r c, ∫ s : S₀, Φ s r c ∂q = M r c)
    {m₁ m₂ m₃ m₄ : κ} (hiso : HasIsolatedIndex m₁ m₂ m₃ m₄) :
    ∫ ω : κ → S₀, frobInner (Φ (ω m₁) - M) (Φ (ω m₂) - M) *
      frobInner (Φ (ω m₃) - M) (Φ (ω m₄) - M) ∂iidProdMeasure q = 0 := by
  classical
  rw [HasIsolatedIndex_iff] at hiso
  rcases hiso with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact iidProdMeasure_fourth_moment_first_isolated q hΦ_meas hΦ_bound hmean h1 h2 h3
  · rw [← iidProdMeasure_fourth_moment_first_isolated q hΦ_meas hΦ_bound hmean h1 h2 h3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [frobInner_comm])
  · rw [← iidProdMeasure_fourth_moment_first_isolated q hΦ_meas hΦ_bound hmean h3 h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_comm])
  · rw [← iidProdMeasure_fourth_moment_first_isolated q hΦ_meas hΦ_bound hmean h3 h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [mul_comm, frobInner_comm (Φ (ω m₄) - M)])

end IndependentProductSpaces

end Papers.arxiv_2310_19807
