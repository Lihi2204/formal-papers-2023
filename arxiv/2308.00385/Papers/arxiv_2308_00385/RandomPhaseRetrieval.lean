module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
public import Papers.arxiv_2308_00385.DeterministicPhaseRetrieval
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2308_00385.RandomAngleBounds

/-!
# Random Perturbations of Fock Liouville Sets

This module formalizes the random phase-retrieval uniqueness theorem and its countable-summable
per-disk independence generalization for Philipp Grohs, Lukas Liehr, and Martin Rathmair's
*"Phase retrieval in Fock space and perturbation of Liouville sets"* (`arXiv:2308.00385`,
DOI `10.4171/rmi/1517`), proved under standard Lean axioms.

## Main declarations

- Almost-sure support, `f`-closeness, noncollinearity, and angle condition:
  `ae_mem_closedBall_of_countable_isUniform`, `ae_isFClose_of_countable_isUniform`,
  `ae_areNoncollinear_of_countable`, `ae_isAngleCondition_of_countable_three_uniform`.
- General countable-summable random perturbation with per-disk independence:
  `ae_isFockPhaseRetrievalSet_of_countable_summable`,
  `ae_isFockPhaseRetrievalSet_of_countable_summable_prod`.
- Finite-density and uniformly distributed Liouville set perturbations:
  `ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts`,
  `ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts_prod`,
  `ae_isFockPhaseRetrievalSet_of_isUniformlyDistributed`,
  `ae_isFockPhaseRetrievalSet_of_isUniformlyDistributed_prod`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 2.4 (`main.tex:316-323`, `\label{thm:Main4}`):
  `ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts`,
  `ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts_prod`,
  `ae_isFockPhaseRetrievalSet_of_isUniformlyDistributed`,
  `ae_isFockPhaseRetrievalSet_of_isUniformlyDistributed_prod`.
- Section 6.2 (`main.tex:1255-1292`, proof of `\ref{thm:Main4}` and concluding remark):
  `ae_areNoncollinear_of_countable`, `ae_isAngleCondition_of_countable_three_uniform`,
  `ae_isFockPhaseRetrievalSet_of_countable_summable`,
  `ae_isFockPhaseRetrievalSet_of_countable_summable_prod`.

## Formalization notes

None.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Almost-Sure Closeness, Noncollinearity, and Angle Decay -/

private lemma union_three_ranges_eq {ι : Type*} (X : ι → Fin 3 → ℂ) :
    Set.range (fun i ↦ X i 0) ∪ Set.range (fun i ↦ X i 1) ∪ Set.range (fun i ↦ X i 2) =
      {X i ℓ | (i : ι) (ℓ : Fin 3)} := by
  ext u
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨i, 0, rfl⟩
    · exact ⟨i, 1, rfl⟩
    · exact ⟨i, 2, rfl⟩
  · rintro ⟨i, ℓ, rfl⟩
    fin_cases ℓ
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩

private lemma iIndepFun_vec3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin 3 → Ω → ℂ} (hf : ProbabilityTheory.iIndepFun f P) :
    ProbabilityTheory.iIndepFun ![f 0, f 1, f 2] P := by
  have hvec : ![f 0, f 1, f 2] = f := by
    ext i ω
    fin_cases i <;> rfl
  rwa [hvec]

private lemma ae_mem_of_isUniform_measurableSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set ℂ} (hs : MeasurableSet s) {X : Ω → ℂ} (hX : pdf.IsUniform X s P) :
    ∀ᵐ ω ∂P, X ω ∈ s := by
  rw [ae_iff]
  have hpre : {ω : Ω | ¬ X ω ∈ s} = X ⁻¹' sᶜ := rfl
  rw [hpre, hX.measure_preimage hs.compl, Set.inter_compl_self, measure_empty, ENNReal.zero_div]

/-- Countably many complex random variables uniformly distributed on closed disks almost surely
take values inside their respective closed disks. -/
theorem ae_mem_closedBall_of_countable_isUniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Set ℂ} (hΛ : Λ.Countable) {r : Λ → ℝ} {X : Λ → Ω → ℂ}
    (hUnif : ∀ z : Λ, pdf.IsUniform (X z) (Metric.closedBall (z : ℂ) (r z)) P) :
    ∀ᵐ ω ∂P, ∀ z : Λ, X z ω ∈ Metric.closedBall (z : ℂ) (r z) := by
  have : Countable Λ := hΛ.to_subtype
  exact ae_all_iff.mpr fun z ↦
    ae_mem_of_isUniform_measurableSet isClosed_closedBall.measurableSet (hUnif z)

/-- Countably many complex random variables uniformly distributed on
`Metric.closedBall z (exp (-γ ‖z‖²))` form an `exp (-γ ‖z‖²)`-close perturbation of `Λ` almost
surely. -/
theorem ae_isFClose_of_countable_isUniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} {Λ : Set ℂ} (hΛ : Λ.Countable) {X : Λ → Ω → ℂ}
    (hUnif : ∀ z : Λ,
      pdf.IsUniform (X z) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsFClose (fun z : Λ ↦ X z ω) Subtype.val (fun w ↦ Real.exp (-γ * ‖w‖ ^ 2)) := by
  filter_upwards [ae_mem_closedBall_of_countable_isUniform hΛ hUnif] with ω hmem
  refine isFClose_iff.mpr ⟨1, zero_lt_one, fun z ↦ ?_⟩
  rw [one_mul]
  simpa [Metric.mem_closedBall, dist_eq_norm] using hmem z

/-- For a countable set `Λ ⊆ ℂ` and per-point independent uniform triples `Z z : Fin 3 → Ω → ℂ`
on `Metric.closedBall z (exp (-γ ‖z‖²))`, the three perturbation sequences are noncollinear almost
surely. -/
theorem ae_areNoncollinear_of_countable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} {Λ : Set ℂ} (hΛ : Λ.Countable) {Z : Λ → Fin 3 → Ω → ℂ}
    (hIndep : ∀ z : Λ, ProbabilityTheory.iIndepFun (Z z) P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      pdf.IsUniform (Z z ℓ) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, AreNoncollinear (fun z : Λ ↦ Z z 0 ω) (fun z : Λ ↦ Z z 1 ω)
      (fun z : Λ ↦ Z z 2 ω) := by
  have : Countable Λ := hΛ.to_subtype
  suffices hall : ∀ z : Λ, ∀ᵐ ω ∂P, ¬ Collinear ℝ ({Z z 0 ω, Z z 1 ω, Z z 2 ω} : Set ℂ) by
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    exact areNoncollinear_iff.mpr hω
  intro z
  rw [ae_iff]
  have hle_n : ∀ n : ℕ,
      P {ω : Ω | ¬ ¬ Collinear ℝ ({Z z 0 ω, Z z 1 ω, Z z 2 ω} : Set ℂ)} ≤
        ENNReal.ofReal (4 * (1 / ((n : ℝ) + 1))) := fun n ↦ by
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hsub : {ω : Ω | ¬ ¬ Collinear ℝ ({Z z 0 ω, Z z 1 ω, Z z 2 ω} : Set ℂ)} ⊆
        {ω : Ω | triMiddleAngle (Z z 0 ω) (Z z 1 ω) (Z z 2 ω) < 1 / ((n : ℝ) + 1)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Classical.not_not] at hω
      have hnot_pos : ¬ 0 < triMiddleAngle (Z z 0 ω) (Z z 1 ω) (Z z 2 ω) :=
        fun hp ↦ (triMiddleAngle_pos_iff _ _ _).mp hp hω
      exact (not_lt.mp hnot_pos).trans_lt hε
    exact (measure_mono hsub).trans
      (prob_triMiddleAngle_lt_three_uniform (Real.exp_pos _) (iIndepFun_vec3 (hIndep z))
        (hUnif z 0) (hUnif z 1) (hUnif z 2) (1 / ((n : ℝ) + 1)) hε)
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (4 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have heq : (fun n : ℕ ↦ ENNReal.ofReal (4 * (1 / ((n : ℝ) + 1)))) =
        fun n : ℕ ↦ ENNReal.ofReal ((4 : ℝ) / ((n : ℝ) + 1)) := by
      ext n
      ring_nf
    rw [heq]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_n) zero_le

/-- For a countable set `Λ ⊆ ℂ` satisfying `∑_{z ∈ Λ} ‖z‖ exp (-β ‖z‖²) < ∞` for some
`β ∈ (0, γ - 2α)`, per-point independent uniform triples `Z z : Fin 3 → Ω → ℂ` on
`Metric.closedBall z (exp (-γ ‖z‖²))` satisfy `IsAngleCondition α γ Λ` almost surely. -/
theorem ae_isAngleCondition_of_countable_three_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α γ : ℝ} {Λ : Set ℂ} (hΛ : Λ.Countable)
    (hβ_sum : ∃ β ∈ Set.Ioo 0 (γ - 2 * α),
      Summable (fun z : Λ ↦ ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2)))
    {Z : Λ → Fin 3 → Ω → ℂ}
    (hIndep : ∀ z : Λ, ProbabilityTheory.iIndepFun (Z z) P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      pdf.IsUniform (Z z ℓ) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsAngleCondition α γ Λ (fun z : Λ ↦ Z z 0 ω) (fun z : Λ ↦ Z z 1 ω)
      (fun z : Λ ↦ Z z 2 ω) := by
  obtain ⟨β, hβ, hsum⟩ := hβ_sum
  refine ae_isAngleCondition_of_countable_mem hΛ hβ hsum fun z ε hε ↦ ?_
  exact prob_triMiddleAngle_lt_three_uniform (Real.exp_pos _) (iIndepFun_vec3 (hIndep z))
    (hUnif z 0) (hUnif z 1) (hUnif z 2) ε hε

/-! ### 2. General Countable-Summable Random Perturbation Theorem -/

/-- General random perturbation theorem for countable Fock Liouville sets: if `0 < α`,
`2 * α < γ`, `Λ ⊆ ℂ` is a countable Liouville set for `BargmannFockSpace (4 * α)` such that
`∑_{z ∈ Λ} ‖z‖ exp (-β ‖z‖²) < ∞` for some `β ∈ (0, γ - 2 * α)`, and for each `z ∈ Λ` the three
random variables `Z z 0, Z z 1, Z z 2` are independent and uniformly distributed on
`Metric.closedBall z (exp (-γ ‖z‖²))`, then `{Z z ℓ ω | (z : Λ) (ℓ : Fin 3)}` is a uniqueness
set for phase retrieval in `BargmannFockSpace α` almost surely. -/
theorem ae_isFockPhaseRetrievalSet_of_countable_summable
    {α γ : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {Λ : Set ℂ} (hΛ_count : Λ.Countable) (hΛ_liouv : IsFockLiouvilleSet (4 * α) Λ)
    (hβ_sum : ∃ β ∈ Set.Ioo 0 (γ - 2 * α),
      Summable (fun z : Λ ↦ ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ → Fin 3 → Ω → ℂ}
    (hIndep : ∀ z : Λ, ProbabilityTheory.iIndepFun (Z z) P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      pdf.IsUniform (Z z ℓ) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsFockPhaseRetrievalSet α {Z z ℓ ω | (z : Λ) (ℓ : Fin 3)} := by
  have ha := ae_isFClose_of_countable_isUniform hΛ_count fun z ↦ hUnif z 0
  have hb := ae_isFClose_of_countable_isUniform hΛ_count fun z ↦ hUnif z 1
  have hc := ae_isFClose_of_countable_isUniform hΛ_count fun z ↦ hUnif z 2
  have hang := ae_isAngleCondition_of_countable_three_uniform hΛ_count hβ_sum hIndep hUnif
  filter_upwards [ha, hb, hc, hang] with ω haω hbω hcω hangω
  rw [← union_three_ranges_eq (fun z ℓ ↦ Z z ℓ ω)]
  exact isFockPhaseRetrievalSet_of_isAngleCondition hγ hΛ_liouv haω hbω hcω hangω

/-- Product-indexed form of `ae_isFockPhaseRetrievalSet_of_countable_summable` taking
`Z : Λ × Fin 3 → Ω → ℂ` directly. -/
theorem ae_isFockPhaseRetrievalSet_of_countable_summable_prod
    {α γ : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {Λ : Set ℂ} (hΛ_count : Λ.Countable) (hΛ_liouv : IsFockLiouvilleSet (4 * α) Λ)
    (hβ_sum : ∃ β ∈ Set.Ioo 0 (γ - 2 * α),
      Summable (fun z : Λ ↦ ‖(z : ℂ)‖ * Real.exp (-β * ‖(z : ℂ)‖ ^ 2)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 3 → Ω → ℂ}
    (hIndep : ∀ z : Λ, ProbabilityTheory.iIndepFun (fun ℓ : Fin 3 ↦ Z (z, ℓ)) P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      pdf.IsUniform (Z (z, ℓ)) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsFockPhaseRetrievalSet α {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 3)} :=
  ae_isFockPhaseRetrievalSet_of_countable_summable hγ hΛ_count hΛ_liouv hβ_sum hIndep hUnif

/-! ### 3. Random Perturbations of Finite-Density and Uniformly Distributed Liouville Sets -/

/-- Random perturbations of a finite-density Liouville set: if `0 < α`, `2 * α < γ`, `Λ ⊆ ℂ` is a
Liouville set for `BargmannFockSpace (4 * α)` with bounded closed-disk counts, and
`(Z z ℓ)_{(z, ℓ) ∈ Λ × Fin 3}` are independent complex random variables with each `Z z ℓ`
uniformly distributed on `Metric.closedBall z (exp (-γ ‖z‖²))`, then
`{Z z ℓ ω | (z : Λ) (ℓ : Fin 3)}` is a uniqueness set for phase retrieval in
`BargmannFockSpace α` almost surely. -/
theorem ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts
    {α γ : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {Λ : Set ℂ} (hΛ_liouv : IsFockLiouvilleSet (4 * α) Λ)
    (hΛ_fin : Complex.HasBoundedDiskCounts Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ → Fin 3 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun (fun p : Λ × Fin 3 ↦ Z p.1 p.2) P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      pdf.IsUniform (Z z ℓ) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsFockPhaseRetrievalSet α {Z z ℓ ω | (z : Λ) (ℓ : Fin 3)} := by
  let β : ℝ := (γ - 2 * α) / 2
  have hβ_mem : β ∈ Set.Ioo 0 (γ - 2 * α) := ⟨by dsimp only [β]; linarith,
    by dsimp only [β]; linarith⟩
  obtain ⟨hΛ_count, hsum⟩ :=
    summable_norm_mul_exp_neg_sq_of_hasBoundedDiskCounts hΛ_fin hβ_mem.1
  have hIndep_z : ∀ z : Λ, ProbabilityTheory.iIndepFun (Z z) P := fun z ↦ by
    have h := hIndep.precomp (Prod.mk_right_injective z)
    exact h
  exact ae_isFockPhaseRetrievalSet_of_countable_summable hγ hΛ_count hΛ_liouv ⟨β, hβ_mem, hsum⟩
    hIndep_z hUnif

/-- Product-indexed form of `ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts` taking
`Z : Λ × Fin 3 → Ω → ℂ` directly. -/
theorem ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts_prod
    {α γ : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {Λ : Set ℂ} (hΛ_liouv : IsFockLiouvilleSet (4 * α) Λ)
    (hΛ_fin : Complex.HasBoundedDiskCounts Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 3 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      pdf.IsUniform (Z (z, ℓ)) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsFockPhaseRetrievalSet α {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 3)} :=
  ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts hγ hΛ_liouv hΛ_fin hIndep hUnif

/-- Specialization of `ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts` to uniformly
distributed Fock Liouville sets `IsUniformlyDistributed Λ d`. -/
theorem ae_isFockPhaseRetrievalSet_of_isUniformlyDistributed
    {α γ d : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {Λ : Set ℂ} (hΛ_liouv : IsFockLiouvilleSet (4 * α) Λ)
    (hΛ_unif : IsUniformlyDistributed Λ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ → Fin 3 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun (fun p : Λ × Fin 3 ↦ Z p.1 p.2) P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      pdf.IsUniform (Z z ℓ) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsFockPhaseRetrievalSet α {Z z ℓ ω | (z : Λ) (ℓ : Fin 3)} :=
  ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts hγ hΛ_liouv
    (isUniformlyDistributed_iff.mp hΛ_unif).2.1 hIndep hUnif

/-- Product-indexed specialization of `ae_isFockPhaseRetrievalSet_of_isUniformlyDistributed`
taking `Z : Λ × Fin 3 → Ω → ℂ` directly. -/
theorem ae_isFockPhaseRetrievalSet_of_isUniformlyDistributed_prod
    {α γ d : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {Λ : Set ℂ} (hΛ_liouv : IsFockLiouvilleSet (4 * α) Λ)
    (hΛ_unif : IsUniformlyDistributed Λ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 3 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      pdf.IsUniform (Z (z, ℓ)) (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsFockPhaseRetrievalSet α {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 3)} :=
  ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts_prod hγ hΛ_liouv
    (isUniformlyDistributed_iff.mp hΛ_unif).2.1 hIndep hUnif

end Papers.arxiv_2308_00385
