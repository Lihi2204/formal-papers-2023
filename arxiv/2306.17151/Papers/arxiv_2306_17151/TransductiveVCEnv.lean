module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.TransductiveVCTail

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Sample-Projection Log-Partition Envelopes and Donsker–Varadhan Bounds

This module develops the projection log-partition envelopes `projEnvA` and `projEnvB`, the
`MeasurableSpace 𝒳`-free Donsker–Varadhan bound `projBoolPrior_variance_dv_excess_risk_le`,
and the joint envelope tail `compl_projEnvAB_le` on `projBoolPrior` for Proposition 4 of *"Local
Risk Bounds for Statistical Aggregation"*
(`arXiv:2306.17151v1`) without requiring $\mathcal{F}$ to be countable:

- `projEnvA`, `projEnvB`: `transductiveEnvA` and `transductiveEnvB` instantiated at
  `projBoolPrior` and `projPredictor`.
- `projBoolPrior_variance_dv_excess_risk_le`: deterministic variance-form DV excess-risk bound
  using local discrete measurable structure on $\mathcal{X}$.
- `compl_projEnvAB_le`: high-probability envelope tail $\le 2\delta / 3$ at $\beta = n / 576$
  via finite-projection measurability of $\mathcal{F}$ and index-space reduction to
  `measurable_twoSamplePacBayesSup_family` and `measurable_transductiveNormSup_family`.

## Main declarations

- `Papers.arxiv_2306_17151.projEnvA`,
  `Papers.arxiv_2306_17151.projEnvB`,
  `Papers.arxiv_2306_17151.projBoolPrior_variance_dv_excess_risk_le`,
  `Papers.arxiv_2306_17151.compl_projEnvAB_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.4 (`\label{sec:transductive}`, lines 1050–1067) and Appendix A.7 (lines 2902–2952).

## Formalization Notes

None for the projection envelope measurability, equivariance, or tail bounds in this module.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

section ProjEnvTail

/-- First transductive log-partition envelope `transductiveEnvA` instantiated at `projBoolPrior`
and `projPredictor`. -/
noncomputable def projEnvA {𝒳 : Type*} {n : ℕ} (β : ℝ) (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : ℝ :=
  transductiveEnvA β (fun _ ↦ projBoolPrior ℱ (splitCovariates p))
    (projPredictor (splitCovariates p)) p

/-- Defining formula for `projEnvA`. -/
theorem projEnvA_def {𝒳 : Type*} {n : ℕ} (β : ℝ) (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    projEnvA β ℱ p =
      Real.log (∫ v', Real.exp
        (transductiveTermA β (projLocalizedPrior β ℱ p)
          (projPredictor (splitCovariates p)) p v')
        ∂(projLocalizedPrior β ℱ p)) := by
  rw [projEnvA, transductiveEnvA_def, ← projLocalizedPrior_def]

/-- Second transductive log-partition envelope `transductiveEnvB` instantiated at `projBoolPrior`
and `projPredictor`. -/
noncomputable def projEnvB {𝒳 : Type*} {n : ℕ} (β : ℝ) (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : ℝ :=
  transductiveEnvB β (fun _ ↦ projBoolPrior ℱ (splitCovariates p))
    (projPredictor (splitCovariates p)) p

/-- Defining formula for `projEnvB`. -/
theorem projEnvB_def {𝒳 : Type*} {n : ℕ} (β : ℝ) (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    projEnvB β ℱ p =
      Real.log (∫ v', Real.exp
        (transductiveTermB β (projLocalizedPrior β ℱ p)
          (projPredictor (splitCovariates p)) p v')
        ∂(projLocalizedPrior β ℱ p)) := by
  rw [projEnvB, transductiveEnvB_def, ← projLocalizedPrior_def]

/-- Variance-form deterministic Donsker–Varadhan bound on `projBoolPrior` with `projPredictor`,
requiring no measurability assumption on `𝒳`. -/
theorem projBoolPrior_variance_dv_excess_risk_le {𝒳 : Type*} {n : ℕ} (hn : 0 < n)
    {β : ℝ} (hβ : 0 < β) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    {γ : Measure (Fin (2 * n) → Bool)} [IsProbabilityMeasure γ]
    (hkl_γ : klDiv γ (projLocalizedPrior β ℱ p) ≠ ⊤) :
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let f_bool := projPredictor (splitCovariates p)
    let ν := projLocalizedPrior β ℱ p
    empiricalRisk X₂ Y₂ (qAggEstimator β (projBoolPrior ℱ (splitCovariates p)) X₁ Y₁ f_bool) ≤
      empiricalRisk X₂ Y₂ (mixturePredictor f_bool γ) +
        (3 / 4 : ℝ) * empiricalVariance X₂ f_bool γ +
        (3 / β) * (klDiv γ ν).toReal +
        (3 / (4 * β)) * (projEnvA β ℱ p + projEnvB β ℱ p) := by
  let _ : MeasurableSpace 𝒳 := ⊤
  have := isProbabilityMeasure_projBoolPrior hℱ hℱ_ne (splitCovariates p)
  have hf_meas : @Measurable ((Fin (2 * n) → Bool) × 𝒳) ℝ
      (@Prod.instMeasurableSpace (Fin (2 * n) → Bool) 𝒳 _ ⊤) _
      (Function.uncurry (projPredictor (splitCovariates p))) := by
    intro s _
    have h_pre : Function.uncurry (projPredictor (splitCovariates p)) ⁻¹' s =
        ⋃ v : Fin (2 * n) → Bool,
          ({v} : Set (Fin (2 * n) → Bool)) ×ˢ (projPredictor (splitCovariates p) v ⁻¹' s) := by
      ext ⟨v, x⟩; simp
    rw [h_pre]
    exact MeasurableSet.iUnion fun v ↦
      (measurableSet_singleton v).prod (by trivial : MeasurableSet (_ ⁻¹' s))
  rw [projLocalizedPrior_def] at hkl_γ
  have hdv := transductive_variance_dv_excess_risk_le hn hβ one_pos.le
    (fun _ ↦ projBoolPrior ℱ (splitCovariates p)) p hf_meas
    (fun v x ↦ abs_projPredictor_le_one (splitCovariates p) v x) hkl_γ
  dsimp only at hdv ⊢
  simp_rw [← projLocalizedPrior_def] at hdv
  rwa [← projEnvA_def, ← projEnvB_def] at hdv

private lemma map_tilted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {e : α → β} (he : Measurable e)
    {g : β → ℝ} (hg_meas : Measurable g) :
    (μ.map e).tilted g = (μ.tilted (g ∘ e)).map e := by
  have hZ_eq : ∫ b, Real.exp (g b) ∂(μ.map e) = ∫ a, Real.exp ((g ∘ e) a) ∂μ :=
    integral_map he.aemeasurable hg_meas.exp.aestronglyMeasurable
  ext s hs
  rw [tilted_apply' _ _ hs, Measure.map_apply he hs, tilted_apply' _ _ (he hs)]
  simp only [Function.comp_apply]
  have heq :
      (∫⁻ a in e ⁻¹' s,
          ENNReal.ofReal (Real.exp (g (e a)) / ∫ x, Real.exp (g x) ∂(μ.map e)) ∂μ) =
        ∫⁻ a in e ⁻¹' s,
          ENNReal.ofReal (Real.exp (g (e a)) / ∫ x, Real.exp (g (e x)) ∂μ) ∂μ := by
    congr 1; ext a; simp only [Function.comp_apply] at hZ_eq; rw [hZ_eq]
  rw [← heq]
  exact setLIntegral_map hs
    (ENNReal.measurable_ofReal.comp
      (hg_meas.exp.div (measurable_const (a := ∫ x, Real.exp (g x) ∂(μ.map e)))))
    he

private lemma projLocalizedPrior_coordSwap {𝒳 : Type*} {n : ℕ} {β : ℝ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty) (ε : Fin n → Bool)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    projLocalizedPrior β ℱ (coordSwap ε p) =
      (projLocalizedPrior β ℱ p).map (swapVec ε) := by
  have := isProbabilityMeasure_projBoolPrior hℱ hℱ_ne (splitCovariates p)
  have hmeas : Measurable (swapVec ε) := measurable_swapVec ε
  let pot_ε : (Fin (2 * n) → Bool) → ℝ := fun u ↦ -(β / 6) *
    (empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2)
        (projPredictor (splitCovariates (coordSwap ε p)) u) +
      empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2)
        (projPredictor (splitCovariates (coordSwap ε p)) u))
  let pot_p : (Fin (2 * n) → Bool) → ℝ := fun v ↦ -(β / 6) *
    (empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (projPredictor (splitCovariates p) v) +
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (projPredictor (splitCovariates p) v))
  have h_eq : pot_ε ∘ swapVec ε =ᵐ[projBoolPrior ℱ (splitCovariates p)] pot_p := by
    filter_upwards [ae_mem_projBoolPrior ℱ (splitCovariates p)] with v hv
    dsimp only [Function.comp_apply, pot_ε, pot_p]
    rw [projPredictor_coordSwap ε hv]
    congr 1
    simp_rw [empiricalRisk_def, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hc : ε i <;> simp [coordSwap_def, hc]; ring
  rw [projLocalizedPrior_def, transductiveLocalizedPrior_def, projLocalizedPrior_def,
    transductiveLocalizedPrior_def, projBoolPrior_coordSwap hℱ ε p]
  change ((projBoolPrior ℱ (splitCovariates p)).map (swapVec ε)).tilted pot_ε =
    ((projBoolPrior ℱ (splitCovariates p)).tilted pot_p).map (swapVec ε)
  rw [map_tilted _ hmeas (measurable_of_countable pot_ε)]
  exact congrArg (Measure.map (swapVec ε)) (tilted_congr h_eq)

private lemma projLocalizedPrior_eq_tilted_bool {𝒳 : Type*} {n : ℕ} (β : ℝ) (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    projLocalizedPrior β ℱ p = (projBoolPrior ℱ (splitCovariates p)).tilted
      (fun v ↦ -(β / 6) * (boolRisk₁ v (fun i ↦ (p.1 i).2) + boolRisk₂ v (fun i ↦ (p.2 i).2))) := by
  rw [projLocalizedPrior_def, transductiveLocalizedPrior_def]
  refine tilted_congr ?_
  filter_upwards [ae_mem_projBoolPrior ℱ (splitCovariates p)] with v hv
  rw [empiricalRisk_projPredictor_fst_eq hv, empiricalRisk_projPredictor_snd_eq hv]

private lemma measurable_boolRisk₁ {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (v : Fin (2 * n) → Bool) :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      boolRisk₁ v (fun i ↦ (p.1 i).2)) := by
  simp only [boolRisk₁_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.sub
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).pow_const 2).div
    measurable_const

private lemma measurable_boolRisk₂ {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (v : Fin (2 * n) → Bool) :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      boolRisk₂ v (fun i ↦ (p.2 i).2)) := by
  simp only [boolRisk₂_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.sub
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))).pow_const 2).div
    measurable_const

private lemma lintegral_projBoolPrior_eq {𝒳 : Type*} {n : ℕ} (ℱ : Set (𝒳 → ℝ))
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (g : (Fin (2 * n) → Bool) → ℝ≥0∞) :
    ∫⁻ v, g v ∂(projBoolPrior ℱ (splitCovariates p)) =
      ((∑ v : Fin (2 * n) → Bool,
          if v ∈ projBin ℱ (splitCovariates p) then (1 : ℝ≥0∞) else 0)⁻¹) *
        ∑ v : Fin (2 * n) → Bool,
          if v ∈ projBin ℱ (splitCovariates p) then g v else 0 := by
  have h_sum_ite (s : Finset (Fin (2 * n) → Bool)) (h : (Fin (2 * n) → Bool) → ℝ≥0∞) :
      (∑ v ∈ s, h v) = ∑ v : Fin (2 * n) → Bool, if v ∈ s then h v else 0 := by
    classical
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  rw [projBoolPrior_def, lintegral_smul_measure,
    show ∫⁻ v, g v ∂(∑ u ∈ projBin ℱ (splitCovariates p), Measure.dirac u) =
        ∑ u ∈ projBin ℱ (splitCovariates p), g u by
      classical
      induction (projBin ℱ (splitCovariates p)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, lintegral_dirac, ih]]
  simp only [smul_eq_mul]
  congr 1
  · congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simpa only [Nat.cast_one] using h_sum_ite (projBin ℱ (splitCovariates p)) fun _ ↦ (1 : ℝ≥0∞)
  · exact h_sum_ite (projBin ℱ (splitCovariates p)) g

private lemma measurable_lintegral_projBoolPrior {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {ℱ : Set (𝒳 → ℝ)}
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → (Fin (2 * n) → Bool) → ℝ≥0∞)
    (hG : ∀ v, Measurable (fun p ↦ G p v)) :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      ∫⁻ v, G p v ∂(projBoolPrior ℱ (splitCovariates p))) := by
  simp_rw [lintegral_projBoolPrior_eq]
  have hcard_meas : Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      ∑ v : Fin (2 * n) → Bool,
        if v ∈ projBin ℱ (splitCovariates p) then (1 : ℝ≥0∞) else 0) :=
    Finset.measurable_sum Finset.univ fun v _ ↦
      Measurable.ite (measurableSet_mem_projBin hf_proj_meas v) measurable_const measurable_const
  have hsum_meas : Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      ∑ v : Fin (2 * n) → Bool,
        if v ∈ projBin ℱ (splitCovariates p) then G p v else 0) :=
    Finset.measurable_sum Finset.univ fun v _ ↦
      Measurable.ite (measurableSet_mem_projBin hf_proj_meas v) (hG v) measurable_const
  exact hcard_meas.inv.mul hsum_meas

private lemma measurable_lintegral_projLocalizedPrior {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {β : ℝ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (G : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → (Fin (2 * n) → Bool) → ℝ≥0∞)
    (hG : ∀ v, Measurable (fun p ↦ G p v)) :
    Measurable (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
      ∫⁻ v, G p v ∂(projLocalizedPrior β ℱ p)) := by
  let w : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → (Fin (2 * n) → Bool) → ℝ := fun p v ↦
    -(β / 6) * (boolRisk₁ v (fun i ↦ (p.1 i).2) + boolRisk₂ v (fun i ↦ (p.2 i).2))
  have hw_meas (v : Fin (2 * n) → Bool) : Measurable (fun p ↦ w p v) :=
    ((measurable_boolRisk₁ v).add (measurable_boolRisk₂ v)).const_mul _
  let Z : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ := fun p ↦
    (∫⁻ v, ENNReal.ofReal (Real.exp (w p v)) ∂(projBoolPrior ℱ (splitCovariates p))).toReal
  have hZ_meas : Measurable Z :=
    ENNReal.measurable_toReal.comp (measurable_lintegral_projBoolPrior hf_proj_meas _ fun v ↦
      ENNReal.measurable_ofReal.comp (hw_meas v).exp)
  have hZ_eq (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      ∫ v, Real.exp (w p v) ∂(projBoolPrior ℱ (splitCovariates p)) = Z p := by
    have := isProbabilityMeasure_projBoolPrior hℱ hℱ_ne (splitCovariates p)
    dsimp only [Z]
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  have h_eq : (fun p ↦ ∫⁻ v, G p v ∂(projLocalizedPrior β ℱ p)) =
      fun p ↦ ∫⁻ v, ENNReal.ofReal (Real.exp (w p v) / Z p) * G p v
        ∂(projBoolPrior ℱ (splitCovariates p)) := by
    ext p
    rw [projLocalizedPrior_eq_tilted_bool, lintegral_tilted]
    exact lintegral_congr fun v ↦ by simp only [w, hZ_eq p]
  rw [h_eq]
  exact measurable_lintegral_projBoolPrior hf_proj_meas _ fun v ↦
    (ENNReal.measurable_ofReal.comp ((hw_meas v).exp.div hZ_meas)).mul (hG v)

private noncomputable def idxBoolPredictor {n : ℕ} (v : Fin (2 * n) → Bool)
    (j : Fin (2 * n)) : ℝ :=
  boolVecToReal v j

private def splitIdxPair {𝒳 : Type*} {n : ℕ} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    (Fin n → Fin (2 * n) × ℝ) × (Fin n → Fin (2 * n) × ℝ) :=
  (fun i ↦ (⟨i.1, by omega⟩, (p.1 i).2), fun i ↦ (⟨n + i.1, by omega⟩, (p.2 i).2))

private lemma measurable_splitIdxPair {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ} :
    Measurable (splitIdxPair (𝒳 := 𝒳) (n := n)) := by
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]
    intro i
    exact Measurable.prodMk measurable_const
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  · rw [measurable_pi_iff]
    intro i
    exact Measurable.prodMk measurable_const
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))

private lemma twoSamplePacBayesSup_proj_eq_idx {𝒳 : Type*} {n : ℕ} (κ₁ κ₂ β : ℝ)
    {ℱ : Set (𝒳 → ℝ)} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) {v' : Fin (2 * n) → Bool}
    (hv' : v' ∈ projBin ℱ (splitCovariates p)) :
    twoSamplePacBayesSup κ₁ κ₂ (projLocalizedPrior β ℱ p)
        (projPredictor (splitCovariates p)) (projPredictor (splitCovariates p) v') p =
      twoSamplePacBayesSup κ₁ κ₂ (projLocalizedPrior β ℱ p) idxBoolPredictor
        (idxBoolPredictor v') (splitIdxPair p) := by
  rw [twoSamplePacBayesSup_def, twoSamplePacBayesSup_def]
  refine iSup_congr fun ρ ↦ ?_
  have hρ_ac : ρ.1 ≪ projLocalizedPrior β ℱ p := (klDiv_ne_top_iff.mp ρ.2.2).1
  have hρ_mem : ∀ᵐ u ∂ρ.1, u ∈ projBin ℱ (splitCovariates p) :=
    hρ_ac.ae_le (ae_mem_projLocalizedPrior β ℱ p)
  have hmix1 (i : Fin n) :
      mixturePredictor (projPredictor (splitCovariates p)) ρ.1 (p.1 i).1 =
        mixturePredictor idxBoolPredictor ρ.1 ⟨i.1, by omega⟩ := by
    rw [mixturePredictor_apply, mixturePredictor_apply]
    refine integral_congr_ae ?_
    filter_upwards [hρ_mem] with u hu
    exact projPredictor_fst_apply hu i
  have hmix2 (i : Fin n) :
      mixturePredictor (projPredictor (splitCovariates p)) ρ.1 (p.2 i).1 =
        mixturePredictor idxBoolPredictor ρ.1 ⟨n + i.1, by omega⟩ := by
    rw [mixturePredictor_apply, mixturePredictor_apply]
    refine integral_congr_ae ?_
    filter_upwards [hρ_mem] with u hu
    exact projPredictor_snd_apply hu i
  have hR1_mix :
      empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)
          (mixturePredictor (projPredictor (splitCovariates p)) ρ.1) =
        empiricalRisk (fun i ↦ ((splitIdxPair p).1 i).1) (fun i ↦ ((splitIdxPair p).1 i).2)
          (mixturePredictor idxBoolPredictor ρ.1) := by
    simp only [empiricalRisk_def, splitIdxPair]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hmix1 i]
  have hR2_mix :
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
          (mixturePredictor (projPredictor (splitCovariates p)) ρ.1) =
        empiricalRisk (fun i ↦ ((splitIdxPair p).2 i).1) (fun i ↦ ((splitIdxPair p).2 i).2)
          (mixturePredictor idxBoolPredictor ρ.1) := by
    simp only [empiricalRisk_def, splitIdxPair]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hmix2 i]
  have hR1_v' :
      empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (projPredictor (splitCovariates p) v') =
        empiricalRisk (fun i ↦ ((splitIdxPair p).1 i).1) (fun i ↦ ((splitIdxPair p).1 i).2)
          (idxBoolPredictor v') := by
    simp only [empiricalRisk_def, splitIdxPair, idxBoolPredictor]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [projPredictor_fst_apply hv' i]
  have hR2_v' :
      empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (projPredictor (splitCovariates p) v') =
        empiricalRisk (fun i ↦ ((splitIdxPair p).2 i).1) (fun i ↦ ((splitIdxPair p).2 i).2)
          (idxBoolPredictor v') := by
    simp only [empiricalRisk_def, splitIdxPair, idxBoolPredictor]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [projPredictor_snd_apply hv' i]
  have h_int_norm :
      ∫ u, (empiricalNormSq (fun i ↦ (p.1 i).1)
          (fun x ↦ projPredictor (splitCovariates p) u x - projPredictor (splitCovariates p) v' x) +
          empiricalNormSq (fun i ↦ (p.2 i).1)
            (fun x ↦ projPredictor (splitCovariates p) u x -
              projPredictor (splitCovariates p) v' x)) ∂ρ.1 =
        ∫ u, (empiricalNormSq (fun i ↦ ((splitIdxPair p).1 i).1)
            (fun j ↦ idxBoolPredictor u j - idxBoolPredictor v' j) +
            empiricalNormSq (fun i ↦ ((splitIdxPair p).2 i).1)
              (fun j ↦ idxBoolPredictor u j - idxBoolPredictor v' j)) ∂ρ.1 := by
    refine integral_congr_ae ?_
    filter_upwards [hρ_mem] with u hu
    simp only [empiricalNormSq_def, splitIdxPair, idxBoolPredictor]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [projPredictor_fst_apply hu i, projPredictor_fst_apply hv' i]
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [projPredictor_snd_apply hu i, projPredictor_snd_apply hv' i]
  rw [hR1_mix, hR2_mix, hR1_v', hR2_v', h_int_norm]

private lemma measurable_projEnvA {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n)
    {β : ℝ} (hβ : 0 ≤ β) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ}) :
    Measurable (projEnvA (𝒳 := 𝒳) (n := n) β ℱ) := by
  let GA : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → (Fin (2 * n) → Bool) → ℝ≥0∞ :=
    fun p v' ↦ if v' ∈ projBin ℱ (splitCovariates p) then
      ENNReal.ofReal (Real.exp (twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12)
        (projLocalizedPrior β ℱ p) idxBoolPredictor (idxBoolPredictor v') (splitIdxPair p)))
    else 0
  have hGA_meas (v' : Fin (2 * n) → Bool) : Measurable (fun p ↦ GA p v') := by
    refine Measurable.ite (measurableSet_mem_projBin hf_proj_meas v') ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp (Measurable.exp ?_)
    exact measurable_twoSamplePacBayesSup_family hn (by positivity) (by positivity) one_pos.le
      (fun p ↦ isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne p)
      (fun G hG ↦ measurable_lintegral_projLocalizedPrior hℱ hℱ_ne hf_proj_meas G
        fun v ↦ hG.comp (measurable_id.prodMk measurable_const))
      (measurable_of_countable _)
      (fun v j ↦ by
        simp only [idxBoolPredictor, boolVecToReal_apply]
        split_ifs <;> norm_num)
      (fun _ j ↦ by
        simp only [idxBoolPredictor, boolVecToReal_apply]
        split_ifs <;> norm_num)
      measurable_splitIdxPair
      (fun i ↦ show Measurable (fun _ : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
          idxBoolPredictor v' ⟨i.1, by omega⟩) from measurable_const)
      (fun i ↦ show Measurable (fun _ : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦
          idxBoolPredictor v' ⟨n + i.1, by omega⟩) from measurable_const)
  have h_eq : projEnvA (𝒳 := 𝒳) (n := n) β ℱ =
      fun p ↦ Real.log (∫⁻ v', GA p v' ∂(projLocalizedPrior β ℱ p)).toReal := by
    ext p
    have hν_prob : IsProbabilityMeasure (projLocalizedPrior β ℱ p) :=
      isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne p
    have h_ae_eq : (fun v' ↦ ENNReal.ofReal (Real.exp (transductiveTermA β
          (projLocalizedPrior β ℱ p) (projPredictor (splitCovariates p)) p v'))) =ᵐ[
        projLocalizedPrior β ℱ p] GA p := by
      filter_upwards [ae_mem_projLocalizedPrior β ℱ p] with v' hv'
      dsimp only [GA]
      simp only [hv', ↓reduceIte, transductiveTermA_def]
      rw [twoSamplePacBayesSup_proj_eq_idx _ _ _ p hv']
    rw [projEnvA_def]
    congr 1
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
      lintegral_congr_ae h_ae_eq]
  rw [h_eq]
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (measurable_lintegral_projLocalizedPrior hℱ hℱ_ne hf_proj_meas GA hGA_meas))

private noncomputable def safeNormPot {n : ℕ} (β : ℝ) (v' v : Fin (2 * n) → Bool) : ℝ :=
  (β / 2 : ℝ) * (boolNormSq₂ v v' - boolNormSq₁ v v') -
    (β / 12 : ℝ) * (boolNormSq₁ v v' + boolNormSq₂ v v')

private lemma measurable_projEnvB {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n)
    {β : ℝ} (hβ : 0 ≤ β) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ}) :
    Measurable (projEnvB (𝒳 := 𝒳) (n := n) β ℱ) := by
  let GB : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → (Fin (2 * n) → Bool) → ℝ≥0∞ :=
    fun p v' ↦ if v' ∈ projBin ℱ (splitCovariates p) then ENNReal.ofReal (Real.exp (Real.log
      (∫⁻ v, ENNReal.ofReal (Real.exp (safeNormPot β v' v)) ∂(projLocalizedPrior β ℱ p)).toReal))
    else 0
  have hGB_meas (v' : Fin (2 * n) → Bool) : Measurable (fun p ↦ GB p v') := by
    refine Measurable.ite (measurableSet_mem_projBin hf_proj_meas v') ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp ?_).exp)
    exact ENNReal.measurable_toReal.comp
      (measurable_lintegral_projLocalizedPrior hℱ hℱ_ne hf_proj_meas _ fun _ ↦ measurable_const)
  have h_eq : projEnvB (𝒳 := 𝒳) (n := n) β ℱ =
      fun p ↦ Real.log (∫⁻ v', GB p v' ∂(projLocalizedPrior β ℱ p)).toReal := by
    ext p
    have hν_prob : IsProbabilityMeasure (projLocalizedPrior β ℱ p) :=
      isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne p
    have h_ae_eq : (fun v' ↦ ENNReal.ofReal (Real.exp (transductiveTermB β
          (projLocalizedPrior β ℱ p) (projPredictor (splitCovariates p)) p v'))) =ᵐ[
        projLocalizedPrior β ℱ p] GB p := by
      filter_upwards [ae_mem_projLocalizedPrior β ℱ p] with v' hv'
      dsimp only [GB]
      simp only [hv', ↓reduceIte]
      congr 2
      rw [transductiveTermB_def, transductiveNormSup_eq_log_integral_exp hn
        (projLocalizedPrior β ℱ p) (fun _ ↦ measurable_of_countable _)
        (abs_projPredictor_le_one _) (abs_projPredictor_le_one _ v') p]
      congr 1
      have h_int_eq :
          ∫ v, Real.exp ((β / 2 : ℝ) * (empiricalNormSq (fun i ↦ (p.2 i).1)
              (fun x ↦ projPredictor (splitCovariates p) v x -
                projPredictor (splitCovariates p) v' x) -
              empiricalNormSq (fun i ↦ (p.1 i).1)
                (fun x ↦ projPredictor (splitCovariates p) v x -
                  projPredictor (splitCovariates p) v' x)) -
            (β / 12 : ℝ) * (empiricalNormSq (fun i ↦ (p.1 i).1)
                (fun x ↦ projPredictor (splitCovariates p) v x -
                  projPredictor (splitCovariates p) v' x) +
              empiricalNormSq (fun i ↦ (p.2 i).1)
                (fun x ↦ projPredictor (splitCovariates p) v x -
                  projPredictor (splitCovariates p) v' x))) ∂(projLocalizedPrior β ℱ p) =
            ∫ v, Real.exp (safeNormPot β v' v) ∂(projLocalizedPrior β ℱ p) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_projLocalizedPrior β ℱ p] with v hv
        rw [empiricalNormSq_projPredictor_fst_eq hv hv',
          empiricalNormSq_projPredictor_snd_eq hv hv']
        rfl
      rw [h_int_eq, ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
        ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
          (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    rw [projEnvB_def]
    congr 1
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
      lintegral_congr_ae h_ae_eq]
  rw [h_eq]
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (measurable_lintegral_projLocalizedPrior hℱ hℱ_ne hf_proj_meas GB hGB_meas))

private lemma isProb_map_swapVec {n : ℕ} (ε : Fin n → Bool) (ρ : Measure (Fin (2 * n) → Bool))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (ρ.map (swapVec ε)) :=
  ⟨by rw [Measure.map_apply (measurable_swapVec ε) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma twoSamplePacBayesSup_projCoordSwap_term_eq {𝒳 : Type*} {n : ℕ}
    {κ₁ κ₂ β : ℝ} (hβ : 0 ≤ β) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (ε : Fin n → Bool) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    {v' : Fin (2 * n) → Bool} (hv' : v' ∈ projBin ℱ (splitCovariates p))
    (ρ : Measure (Fin (2 * n) → Bool)) [IsProbabilityMeasure ρ]
    (hkl : klDiv ρ (projLocalizedPrior β ℱ (coordSwap ε p)) ≠ ⊤) :
    let ν := projLocalizedPrior β ℱ p
    let ν_ε := projLocalizedPrior β ℱ (coordSwap ε p)
    let f_p := projPredictor (splitCovariates p)
    let f_ε := projPredictor (splitCovariates (coordSwap ε p))
    let ρ' := ρ.map (swapVec ε)
    IsProbabilityMeasure ρ' ∧ klDiv ρ' ν ≠ ⊤ ∧
      (κ₁ * ((empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2)
            (mixturePredictor f_ε ρ) -
          empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2)
            (mixturePredictor f_ε ρ)) -
        (empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2)
            (f_ε (swapVec ε v')) -
          empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2)
            (f_ε (swapVec ε v')))) -
        κ₂ * ∫ u, (empiricalNormSq (fun i ↦ ((coordSwap ε p).1 i).1)
              (fun x ↦ f_ε u x - f_ε (swapVec ε v') x) +
            empiricalNormSq (fun i ↦ ((coordSwap ε p).2 i).1)
              (fun x ↦ f_ε u x - f_ε (swapVec ε v') x)) ∂ρ - (klDiv ρ ν_ε).toReal) =
      (κ₁ * ((empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2)
            (mixturePredictor f_p ρ') -
          empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2)
            (mixturePredictor f_p ρ')) -
        (empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2)
            (f_p v') -
          empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2)
            (f_p v'))) -
        κ₂ * ∫ u', (empiricalNormSq (fun i ↦ ((coordSwap ε p).1 i).1)
              (fun x ↦ f_p u' x - f_p v' x) +
            empiricalNormSq (fun i ↦ ((coordSwap ε p).2 i).1)
              (fun x ↦ f_p u' x - f_p v' x)) ∂ρ' - (klDiv ρ' ν).toReal) := by
  intro ν ν_ε f_p f_ε ρ'
  have hmeas : Measurable (swapVec ε) := measurable_swapVec ε
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne p
  have hν_ε_prob : IsProbabilityMeasure ν_ε :=
    isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne (coordSwap ε p)
  have hν_eq : ν_ε = ν.map (swapVec ε) := projLocalizedPrior_coordSwap hℱ hℱ_ne ε p
  have hν_back : ν = ν_ε.map (swapVec ε) := by
    rw [hν_eq, Measure.map_map hmeas hmeas,
      show (swapVec ε ∘ swapVec ε) = id from funext (swapVec_involutive ε), Measure.map_id]
  have hρ'_prob : IsProbabilityMeasure ρ' := isProb_map_swapVec ε ρ
  have hkl_le1 : klDiv ρ' ν ≤ klDiv ρ ν_ε := by
    rw [hν_back]; exact klDiv_map_le ρ ν_ε hmeas
  have hρ_back : ρ = ρ'.map (swapVec ε) := by
    dsimp only [ρ']
    rw [Measure.map_map hmeas hmeas,
      show (swapVec ε ∘ swapVec ε) = id from funext (swapVec_involutive ε), Measure.map_id]
  have hkl_le2 : klDiv ρ ν_ε ≤ klDiv ρ' ν := by
    rw [hρ_back, hν_eq]; exact klDiv_map_le ρ' ν hmeas
  have hkl_eq : klDiv ρ' ν = klDiv ρ ν_ε := le_antisymm hkl_le1 hkl_le2
  have hkl' : klDiv ρ' ν ≠ ⊤ := hkl_eq ▸ hkl
  have hρ'_mem : ∀ᵐ u' ∂ρ', u' ∈ projBin ℱ (splitCovariates p) :=
    (klDiv_ne_top_iff.mp hkl').1.ae_le (ae_mem_projLocalizedPrior β ℱ p)
  have hmix (x : 𝒳) : mixturePredictor f_ε ρ x = mixturePredictor f_p ρ' x := by
    rw [mixturePredictor_apply, mixturePredictor_apply, hρ_back,
      integral_map hmeas.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hρ'_mem] with u' hu'
    exact congrFun (projPredictor_coordSwap ε hu') x
  have hR1 : empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2)
        (mixturePredictor f_ε ρ) =
      empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2)
        (mixturePredictor f_p ρ') := by
    simp only [empiricalRisk_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hmix _]
  have hR2 : empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2)
        (mixturePredictor f_ε ρ) =
      empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2)
        (mixturePredictor f_p ρ') := by
    simp only [empiricalRisk_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hmix _]
  have hnorm :
      ∫ u, (empiricalNormSq (fun i ↦ ((coordSwap ε p).1 i).1)
            (fun x ↦ f_ε u x - f_ε (swapVec ε v') x) +
          empiricalNormSq (fun i ↦ ((coordSwap ε p).2 i).1)
            (fun x ↦ f_ε u x - f_ε (swapVec ε v') x)) ∂ρ =
        ∫ u', (empiricalNormSq (fun i ↦ ((coordSwap ε p).1 i).1) (fun x ↦ f_p u' x - f_p v' x) +
          empiricalNormSq (fun i ↦ ((coordSwap ε p).2 i).1) (fun x ↦ f_p u' x - f_p v' x)) ∂ρ' := by
    rw [hρ_back, integral_map hmeas.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hρ'_mem] with u' hu'
    dsimp only [f_ε, f_p, empiricalNormSq_def]
    simp_rw [projPredictor_coordSwap ε hu', projPredictor_coordSwap ε hv']
  have hf_eq : f_ε (swapVec ε v') = f_p v' := projPredictor_coordSwap ε hv'
  refine ⟨hρ'_prob, hkl', ?_⟩
  rw [hnorm, hf_eq, hR1, hR2, ← hkl_eq]

private lemma twoSamplePacBayesSup_projCoordSwap_eq {𝒳 : Type*} {n : ℕ}
    {κ₁ κ₂ β : ℝ} (hβ : 0 ≤ β) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (ε : Fin n → Bool) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    {v' : Fin (2 * n) → Bool} (hv' : v' ∈ projBin ℱ (splitCovariates p)) :
    twoSamplePacBayesSup κ₁ κ₂ (projLocalizedPrior β ℱ (coordSwap ε p))
        (projPredictor (splitCovariates (coordSwap ε p)))
        (projPredictor (splitCovariates (coordSwap ε p)) (swapVec ε v'))
        (coordSwap ε p) =
      twoSamplePacBayesSup κ₁ κ₂ (projLocalizedPrior β ℱ p)
        (projPredictor (splitCovariates p))
        (projPredictor (splitCovariates p) v')
        (coordSwap ε p) := by
  have hmeas : Measurable (swapVec ε) := measurable_swapVec ε
  have hν_prob : IsProbabilityMeasure (projLocalizedPrior β ℱ p) :=
    isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne p
  have hν_ε_prob : IsProbabilityMeasure (projLocalizedPrior β ℱ (coordSwap ε p)) :=
    isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne (coordSwap ε p)
  have hν_eq : projLocalizedPrior β ℱ (coordSwap ε p) =
      (projLocalizedPrior β ℱ p).map (swapVec ε) :=
    projLocalizedPrior_coordSwap hℱ hℱ_ne ε p
  rw [twoSamplePacBayesSup_def, twoSamplePacBayesSup_def, iSup, iSup]
  congr 1; ext y
  simp only [Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨ρ, ⟨hρ_prob, hρ_kl⟩, rfl⟩
    obtain ⟨hρ'_prob, hkl', hval⟩ :=
      twoSamplePacBayesSup_projCoordSwap_term_eq hβ hℱ hℱ_ne ε p hv' ρ hρ_kl
    exact ⟨ρ.map (swapVec ε), ⟨hρ'_prob, hkl'⟩, hval.symm⟩
  · rintro ⟨ρ', ⟨hρ'_prob, hkl'⟩, rfl⟩
    let ρ := ρ'.map (swapVec ε)
    have hρ_prob : IsProbabilityMeasure ρ := isProb_map_swapVec ε ρ'
    have hρ_kl : klDiv ρ (projLocalizedPrior β ℱ (coordSwap ε p)) ≠ ⊤ := by
      have hkl_le : klDiv ρ (projLocalizedPrior β ℱ (coordSwap ε p)) ≤
          klDiv ρ' (projLocalizedPrior β ℱ p) := by
        rw [hν_eq]; exact klDiv_map_le ρ' (projLocalizedPrior β ℱ p) hmeas
      exact ne_top_of_le_ne_top hkl' hkl_le
    obtain ⟨_, _, hval⟩ :=
      twoSamplePacBayesSup_projCoordSwap_term_eq hβ hℱ hℱ_ne ε p hv' ρ hρ_kl
    have hρ'_back : ρ.map (swapVec ε) = ρ' := by
      dsimp only [ρ]
      rw [Measure.map_map hmeas hmeas,
        show (swapVec ε ∘ swapVec ε) = id from funext (swapVec_involutive ε), Measure.map_id]
    rw [hρ'_back] at hval
    exact ⟨ρ, ⟨hρ_prob, hρ_kl⟩, hval⟩

private lemma transductiveNormSup_projCoordSwap_eq {𝒳 : Type*} {n : ℕ} (hn : 0 < n)
    {β : ℝ} (hβ : 0 ≤ β) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (ε : Fin n → Bool) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    {v' : Fin (2 * n) → Bool} (hv' : v' ∈ projBin ℱ (splitCovariates p)) :
    transductiveNormSup β (projLocalizedPrior β ℱ (coordSwap ε p))
        (projPredictor (splitCovariates (coordSwap ε p)))
        (projPredictor (splitCovariates (coordSwap ε p)) (swapVec ε v'))
        (coordSwap ε p) =
      transductiveNormSup β (projLocalizedPrior β ℱ p)
        (projPredictor (splitCovariates p))
        (projPredictor (splitCovariates p) v')
        (coordSwap ε p) := by
  have hν_prob : IsProbabilityMeasure (projLocalizedPrior β ℱ p) :=
    isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne p
  have hν_ε_prob : IsProbabilityMeasure (projLocalizedPrior β ℱ (coordSwap ε p)) :=
    isProbabilityMeasure_projLocalizedPrior hβ hℱ hℱ_ne (coordSwap ε p)
  rw [transductiveNormSup_eq_log_integral_exp hn _ (fun _ ↦ measurable_of_countable _)
      (abs_projPredictor_le_one _) (abs_projPredictor_le_one _ _) (coordSwap ε p),
    transductiveNormSup_eq_log_integral_exp hn _ (fun _ ↦ measurable_of_countable _)
      (abs_projPredictor_le_one _) (abs_projPredictor_le_one _ _) (coordSwap ε p)]
  congr 1
  rw [projLocalizedPrior_coordSwap hℱ hℱ_ne ε p, integral_map (measurable_swapVec ε).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_projLocalizedPrior β ℱ p] with u hu
  dsimp only [empiricalNormSq_def]
  simp_rw [projPredictor_coordSwap ε hu, projPredictor_coordSwap ε hv']

private lemma compl_projEnvA_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {n : ℕ}
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (hℱ_ne : ℱ.Nonempty)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ 1)
    {μ : Measure Ω} {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (h_cond : 16 * (1 : ℝ) ^ 2 * ((5 / 3 : ℝ) * β) ^ 2 ≤ (n : ℝ) * (β / 12))
    {δ : ℝ} (hδ0 : 0 < δ) :
    μ {ω | projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ≤ ENNReal.ofReal (δ / 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hsplit := hasLaw_splitSampleZ hZ_indep hZ_law
  let E : Set ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :=
    {p | (∀ i, |(p.1 i).2| ≤ 1) ∧ (∀ i, |(p.2 i).2| ≤ 1)}
  have hE_eq : E = (⋂ i, {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | |(p.1 i).2| ≤ 1}) ∩
      ⋂ i, {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | |(p.2 i).2| ≤ 1} := by
    ext p; simp [E]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))
      measurable_const).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_le
        (continuous_abs.measurable.comp
          (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))
        measurable_const)
  have hE_ae : ∀ᵐ ω ∂μ, splitSampleZ Z ω ∈ E := by
    filter_upwards [ae_forall_abs_snd_le_Z hP_Y hZ_law] with ω hω
    exact ⟨fun i ↦ by simpa using hω ⟨i.1, by omega⟩,
      fun i ↦ by simpa using hω ⟨n + i.1, by omega⟩⟩
  have hW_meas := measurable_projEnvA hn hβ.le hℱ hℱ_ne hf_proj_meas
  let C : ℝ := ((5 / 3 : ℝ) * β) * (2 * (4 * (1 : ℝ) ^ 2) + 2 * (4 * (1 : ℝ) ^ 2)) +
    (β / 12) * (8 * (1 : ℝ) ^ 2)
  have hW_bdd (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (hp : p ∈ E) :
      |projEnvA β ℱ p| ≤ C := by
    have hν : IsProbabilityMeasure (projLocalizedPrior β ℱ p) :=
      isProbabilityMeasure_projLocalizedPrior hβ.le hℱ hℱ_ne p
    rw [projEnvA_def]
    have h_pt (v' : Fin (2 * n) → Bool) :
        |transductiveTermA β (projLocalizedPrior β ℱ p)
          (projPredictor (splitCovariates p)) p v'| ≤ C := by
      have h1 := abs_transductiveTermA_le (f := projPredictor (splitCovariates p))
        hn hβ.le one_pos.le (projLocalizedPrior β ℱ p)
        (fun _ ↦ measurable_of_countable _) (abs_projPredictor_le_one _) p v'
      have hM_le (s : Fin n → 𝒳 × ℝ) (hs : ∀ i, |(s i).2| ≤ 1) :
          (∑ i : Fin n, (1 + |(s i).2|) ^ 2) / (n : ℝ) ≤ 4 * (1 : ℝ) ^ 2 := by
        rw [div_le_iff₀ hn_pos]
        calc ∑ i : Fin n, (1 + |(s i).2|) ^ 2 ≤ ∑ _i : Fin n, (4 * (1 : ℝ) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ by
                have h2 : 1 + |(s i).2| ≤ 2 := by linarith [hs i]
                have := pow_le_pow_left₀ (by positivity) h2 2
                linarith
          _ = 4 * (1 : ℝ) ^ 2 * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h_le1 := hM_le p.1 hp.1; have h_le2 := hM_le p.2 hp.2
      dsimp only [C]; nlinarith
    exact abs_log_integral_exp_le Integrable.of_finite h_pt
  let F : ((Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) → ℝ :=
    E.indicator fun p ↦ Real.exp (projEnvA β ℱ p)
  have hF_meas : Measurable F := hW_meas.exp.indicator hE_meas
  have hF_int : Integrable F (μn.prod μn) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (Real.exp C) (.of_forall fun p ↦ by
      dsimp only [F]
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hW_bdd p hp))
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact (Real.exp_pos _).le)
  have h_mgf_pi : ∫ p, F p ∂(μn.prod μn) ≤ 1 := by
    rw [integral_eq_avg_coordSwap P hF_int]
    refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦
      (measurePreserving_coordSwap P ε).hasLaw.integrable_comp hF_int).const_mul _)
      (integrable_const 1) fun p ↦ ?_).trans_eq (by simp)
    dsimp only [Function.comp_apply]
    by_cases hp : p ∈ E
    · have hp_swap (ε : Fin n → Bool) : coordSwap ε p ∈ E := by
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> cases hc : ε i
        · rw [coordSwap_fst, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hp.2 i
        · rw [coordSwap_fst, hc]; simp only [↓reduceIte]; exact hp.1 i
        · rw [coordSwap_snd, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hp.1 i
        · rw [coordSwap_snd, hc]; simp only [↓reduceIte]; exact hp.2 i
      have hF_eq (ε : Fin n →
        Bool) : F (coordSwap ε p) = Real.exp (projEnvA β ℱ (coordSwap ε p)) := by
        dsimp only [F]; rw [Set.indicator_of_mem (hp_swap ε)]
      rw [Finset.sum_congr rfl fun ε _ ↦ hF_eq ε]
      let ν := projLocalizedPrior β ℱ p
      have hν_prob : IsProbabilityMeasure ν :=
        isProbabilityMeasure_projLocalizedPrior hβ.le hℱ hℱ_ne p
      let f_p := projPredictor (splitCovariates p)
      have h_eval (ε : Fin n → Bool) :
          Real.exp (projEnvA β ℱ (coordSwap ε p)) =
            ∫ v', Real.exp (twoSamplePacBayesSup ((5 / 3 : ℝ) * β) (β / 12) ν f_p (f_p v')
              (coordSwap ε p)) ∂ν := by
        have hν_ε_prob : IsProbabilityMeasure (projLocalizedPrior β ℱ (coordSwap ε p)) :=
          isProbabilityMeasure_projLocalizedPrior hβ.le hℱ hℱ_ne (coordSwap ε p)
        rw [projEnvA_def, Real.exp_log (integral_exp_pos Integrable.of_finite),
          projLocalizedPrior_coordSwap hℱ hℱ_ne ε p,
          integral_map (measurable_swapVec ε).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable]
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_projLocalizedPrior β ℱ p] with v' hv'
        rw [transductiveTermA_def, ← projLocalizedPrior_coordSwap hℱ hℱ_ne ε p,
          twoSamplePacBayesSup_projCoordSwap_eq hβ.le hℱ hℱ_ne ε p hv']
      rw [Finset.sum_congr rfl fun ε _ ↦ h_eval ε, ← integral_finsetSum Finset.univ fun _ _ ↦
        Integrable.of_finite, ← integral_const_mul]
      refine (integral_mono Integrable.of_finite (integrable_const 1) fun v' ↦ ?_).trans_eq
        (by simp)
      exact twoSamplePacBayesSup_swap_mgf_le_one hn (κ₁ := (5 / 3 : ℝ) * β) (κ₂ := β / 12)
        (by positivity) (by positivity) one_pos.le h_cond ν (fun _ ↦ measurable_of_countable _)
        (abs_projPredictor_le_one _) (abs_projPredictor_le_one _ v') p hp.1 hp.2
    · have hF_zero (ε : Fin n → Bool) : F (coordSwap ε p) = 0 := by
        refine Set.indicator_of_notMem (fun hmem ↦ hp ?_) _
        have hq : coordSwap ε (coordSwap ε p) ∈ E := by
          refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> cases hc : ε i
          · rw [coordSwap_fst, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hmem.2 i
          · rw [coordSwap_fst, hc]; simp only [↓reduceIte]; exact hmem.1 i
          · rw [coordSwap_snd, hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hmem.1 i
          · rw [coordSwap_snd, hc]; simp only [↓reduceIte]; exact hmem.2 i
        rwa [coordSwap_involutive] at hq
      simp [hF_zero]
  have hF_lint : ∫⁻ p, ENNReal.ofReal (F p) ∂(μn.prod μn) ≤ 1 := by
    have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ by
      dsimp only [F]; by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]; exact (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hp]
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)]
    exact ENNReal.ofReal_le_one.mpr h_mgf_pi
  have hF_markov : (μn.prod μn) {p ∈ E | Real.log (3 / δ) < projEnvA β ℱ p} ≤
      ENNReal.ofReal (δ / 3) := by
    let η : ℝ := δ / 3
    have hη0 : 0 < η := by positivity
    have hsub : {p ∈ E | Real.log (3 / δ) < projEnvA β ℱ p} ⊆
        {p | ENNReal.ofReal η⁻¹ ≤ ENNReal.ofReal (F p)} := by
      rintro p ⟨hpE, hp⟩
      rw [Set.mem_ofPred]; dsimp only [F]; rw [Set.indicator_of_mem hpE]
      have hexp := Real.exp_lt_exp.mpr hp
      rw [show (3 / δ : ℝ) = η⁻¹ by dsimp only [η]; ring, Real.exp_log (inv_pos.mpr hη0)] at hexp
      exact ENNReal.ofReal_le_ofReal hexp.le
    have hm := (mul_le_mul_of_nonneg_left (measure_mono hsub)
      (zero_le (a := ENNReal.ofReal η⁻¹))).trans
      ((mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable
        (ENNReal.ofReal η⁻¹) (μ := μn.prod μn)).trans hF_lint)
    have hm2 := mul_le_mul_of_nonneg_left hm (zero_le (a := ENNReal.ofReal η))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hη0.le, mul_inv_cancel₀ hη0.ne', ENNReal.ofReal_one,
      one_mul, mul_one] at hm2
  have hsub_ω : {ω | projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ⊆
      {ω | splitSampleZ Z ω ∈ {p ∈ E | Real.log (3 / δ) < projEnvA β ℱ p}} ∪
        {ω | splitSampleZ Z ω ∉ E} := by
    intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω
    by_cases hE : splitSampleZ Z ω ∈ E
    · exact Or.inl ⟨hE, hω⟩
    · exact Or.inr hE
  have hS_meas : MeasurableSet {p ∈ E | Real.log (3 / δ) < projEnvA β ℱ p} :=
    hE_meas.inter (measurableSet_lt measurable_const hW_meas)
  refine (measure_mono hsub_ω).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.mp hE_ae, add_zero]
  change μ (splitSampleZ Z ⁻¹' {p ∈ E | Real.log (3 / δ) < projEnvA β ℱ p}) ≤ _
  rw [← Measure.map_apply_of_aemeasurable hsplit.aemeasurable hS_meas, hsplit.map_eq]
  exact hF_markov

private lemma compl_projEnvB_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {n : ℕ}
    (hn : 0 < n) {β : ℝ} (hβ : 0 < β) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (hℱ_ne : ℱ.Nonempty)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (h_cond : 6 * (1 : ℝ) ^ 2 * β ≤ (n : ℝ)) {δ : ℝ} (hδ0 : 0 < δ) :
    μ {ω | projEnvB β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ≤ ENNReal.ofReal (δ / 3) := by
  let μn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hsplit := hasLaw_splitSampleZ hZ_indep hZ_law
  have hW_meas := measurable_projEnvB hn hβ.le hℱ hℱ_ne hf_proj_meas
  have hW_bdd (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
      |projEnvB β ℱ p| ≤ (8 / 3 : ℝ) * β * (1 : ℝ) ^ 2 := by
    have hν : IsProbabilityMeasure (projLocalizedPrior β ℱ p) :=
      isProbabilityMeasure_projLocalizedPrior hβ.le hℱ hℱ_ne p
    rw [projEnvB_def]
    exact abs_log_integral_exp_le Integrable.of_finite fun v' ↦
      abs_transductiveTermB_le hn hβ.le (projLocalizedPrior β ℱ p)
        (fun _ ↦ measurable_of_countable _) (abs_projPredictor_le_one _) p v'
  have hW_int : Integrable (fun p ↦ Real.exp (projEnvB β ℱ p)) (μn.prod μn) :=
    integrable_exp_of_abs_le hW_meas.aemeasurable hW_bdd
  have h_mgf : ∫ ω, Real.exp (projEnvB β ℱ (splitSampleZ Z ω)) ∂μ ≤ 1 := by
    rw [show (fun ω ↦ Real.exp (projEnvB β ℱ (splitSampleZ Z ω))) =
        (fun p ↦ Real.exp (projEnvB β ℱ p)) ∘ splitSampleZ Z from rfl,
      hsplit.integral_comp hW_meas.exp.aestronglyMeasurable, integral_eq_avg_coordSwap P hW_int]
    refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦
      (measurePreserving_coordSwap P ε).hasLaw.integrable_comp hW_int).const_mul _)
      (integrable_const 1) fun p ↦ ?_).trans_eq (by simp)
    dsimp only [Function.comp_apply]
    let ν := projLocalizedPrior β ℱ p
    have hν_prob : IsProbabilityMeasure ν :=
      isProbabilityMeasure_projLocalizedPrior hβ.le hℱ hℱ_ne p
    let f_p := projPredictor (splitCovariates p)
    have h_eval (ε : Fin n → Bool) :
        Real.exp (projEnvB β ℱ (coordSwap ε p)) =
          ∫ v', Real.exp (transductiveNormSup β ν f_p (f_p v') (coordSwap ε p)) ∂ν := by
      have hν_ε_prob : IsProbabilityMeasure (projLocalizedPrior β ℱ (coordSwap ε p)) :=
        isProbabilityMeasure_projLocalizedPrior hβ.le hℱ hℱ_ne (coordSwap ε p)
      rw [projEnvB_def, Real.exp_log (integral_exp_pos Integrable.of_finite),
        projLocalizedPrior_coordSwap hℱ hℱ_ne ε p,
        integral_map (measurable_swapVec ε).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_projLocalizedPrior β ℱ p] with v' hv'
      rw [transductiveTermB_def, ← projLocalizedPrior_coordSwap hℱ hℱ_ne ε p,
        transductiveNormSup_projCoordSwap_eq hn hβ.le hℱ hℱ_ne ε p hv']
    rw [Finset.sum_congr rfl fun ε _ ↦ h_eval ε, ← integral_finsetSum Finset.univ fun _ _ ↦
      Integrable.of_finite, ← integral_const_mul]
    refine (integral_mono Integrable.of_finite (integrable_const 1) fun v' ↦ ?_).trans_eq
      (by simp)
    exact transductiveNormSup_swap_mgf_le_one hn hβ.le h_cond ν
      (fun _ ↦ measurable_of_countable _) (abs_projPredictor_le_one _)
      (abs_projPredictor_le_one _ v') p
  have hWω_aem : AEMeasurable (fun ω ↦ projEnvB β ℱ (splitSampleZ Z ω)) μ :=
    hW_meas.comp_aemeasurable hsplit.aemeasurable
  have hmarkov := prob_le_of_mgf_le_one hWω_aem (integrable_exp_of_abs_le hWω_aem fun _ ↦ hW_bdd _)
    h_mgf (η := δ / 3) (by positivity)
  rw [show 1 / (δ / 3) = 3 / δ by ring] at hmarkov
  refine (measure_mono fun ω hω ↦ ?_).trans hmarkov
  rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω; exact hω

/-- Joint complement tail bound for the projection log-partition envelopes `projEnvA` and
`projEnvB` at $\beta = n / 576$ without assuming $\mathcal{F}$ is countable. -/
theorem compl_projEnvAB_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {n : ℕ}
    (hn : 0 < n) {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty)
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin (2 * n) → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {δ : ℝ} (hδ0 : 0 < δ) :
    let β : ℝ := (n : ℝ) / 576
    μ {ω | projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ) ∧
      projEnvB β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ≤
      ENNReal.ofReal (2 * δ / 3) := by
  dsimp only
  set β : ℝ := (n : ℝ) / 576
  have hβ : 0 < β := by positivity
  have h_condA : 16 * (1 : ℝ) ^ 2 * ((5 / 3 : ℝ) * β) ^ 2 ≤ (n : ℝ) * (β / 12) := by
    have hmul : β * 576 = (n : ℝ) := div_mul_cancel₀ _ (by positivity)
    have : 16 * (1 : ℝ) ^ 2 * ((5 / 3 : ℝ) * β) ^ 2 =
        (β / 12) * ((1600 / 3 : ℝ) * β) := by ring
    rw [this, mul_comm (n : ℝ) (β / 12)]
    exact mul_le_mul_of_nonneg_left (by linarith [hmul]) (by positivity)
  have h_condB : 6 * (1 : ℝ) ^ 2 * β ≤ (n : ℝ) := by
    have hmul : β * 576 = (n : ℝ) := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hsub : {ω | projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ) ∧
      projEnvB β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ⊆
      {ω | projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ∪
      {ω | projEnvB β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ := by
    intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred, not_and_or] at hω; exact hω
  calc μ {ω | projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ) ∧
        projEnvB β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ
      ≤ μ ({ω | projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ ∪
          {ω | projEnvB β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ) :=
        measure_mono hsub
    _ ≤ μ {ω | projEnvA β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ +
          μ {ω | projEnvB β ℱ (splitSampleZ Z ω) ≤ Real.log (3 / δ)}ᶜ :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) :=
        add_le_add
          (compl_projEnvA_le hn hβ hℱ hℱ_ne hf_proj_meas hP_Y hZ_indep hZ_law h_condA hδ0)
          (compl_projEnvB_le hn hβ hℱ hℱ_ne hf_proj_meas hZ_indep hZ_law h_condB hδ0)
    _ = ENNReal.ofReal (2 * δ / 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end ProjEnvTail

end Papers.arxiv_2306_17151
