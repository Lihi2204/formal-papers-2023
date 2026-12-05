module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius-Constantin Dinu, Markus Holzleitner,
   Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, Hamid Eghbal-zadeh, Bernhard A. Moser, Sergei
   Pereverzyev, Sepp Hochreiter, Werner Zellinger, "Addressing Parameter Choice Issues in
   Unsupervised Domain Adaptation by Aggregation", arXiv:2305.01281 (v1),
   https://arxiv.org/abs/2305.01281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.PinelisHoeffding
public import Papers.arxiv_2305_01281.Basic
import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert-Space Concentration Inequalities for Importance-Weighted Aggregation

Formalizes the joint sample measure and the Hilbert-space concentration inequalities in Appendix A
(`\label{sec:method}`) of `arXiv:2305.01281v1`:
- `sampleMeasure`: joint product distribution of `n` i.i.d. labeled source samples from `p` and
  `m` i.i.d. unlabeled target inputs from `q.fst`.
- `pinelis_hilbert_concentration`: Lemma 3 (`\label{lem:concentration}`, Pinelis 1992; Rosasco
  et al. 2010).
- `huang_importance_weighted_concentration`: Lemma 2 (`\label{lem:huang}`, Huang et al. 2006
  Lemma 4).

## Source correspondence
- Appendix A (`\label{sec:method}`): Lemma 2 (`\label{lem:huang}`) and Lemma 3
  (`\label{lem:concentration}`).
-/

namespace Papers.arxiv_2305_01281

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped InnerProductSpace ENNReal

public section

section SampleMeasureAndPinelis

/-- Joint product distribution `(p^⊗n) ⊗ (q_X^⊗m)` of `n` labeled source examples drawn i.i.d.
from `p` and `m` unlabeled target inputs drawn i.i.d. from `q.fst` (Section 2 & Appendix A). -/
noncomputable def sampleMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p q : Measure (X × Y)) (n m : ℕ) : Measure ((Fin n → X × Y) × (Fin m → X)) :=
  (Measure.pi fun _ : Fin n ↦ p).prod (Measure.pi fun _ : Fin m ↦ q.fst)

theorem sampleMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p q : Measure (X × Y)) (n m : ℕ) :
    sampleMeasure p q n m =
      (Measure.pi fun _ : Fin n ↦ p).prod (Measure.pi fun _ : Fin m ↦ q.fst) := by
  rw [sampleMeasure]

/-- `sampleMeasure p q n m` is a probability measure whenever `p` and `q` are probability
measures. -/
instance instIsProbabilityMeasureSampleMeasure {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {p q : Measure (X × Y)} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (n m : ℕ) :
    IsProbabilityMeasure (sampleMeasure p q n m) := by
  rw [sampleMeasure_def]
  infer_instance

/-- **Lemma 3 (`\label{lem:concentration}`, Pinelis 1992; Rosasco et al. 2010)**:
for `n ≥ 1` mutually independent centered integrable random vectors `ξ : Fin n → Ω → U` in a real
Hilbert space `U` with `‖ξ i ω‖ ≤ D` a.s. (`0 < D`) and `δ ∈ (0, 1]`, the empirical average
satisfies `‖n⁻¹ • ∑ i, ξ i ω‖ ≤ D * √(2 * log(2 / δ)) / √n` with probability at least `1 - δ`. -/
theorem pinelis_hilbert_concentration {Ω U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U]
    {n : ℕ} (hn : 1 ≤ n) {ξ : Fin n → Ω → U}
    (h_indep : iIndepFun ξ P) (h_int : ∀ i, Integrable (ξ i) P)
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {D : ℝ} (hD : 0 < D) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖ ≤
      D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n} :=
  h_indep.one_sub_le_measureReal_norm_average_le_sqrt_log hn h_int h_mean hD h_bound hδ₀ hδ₁

end SampleMeasureAndPinelis

section HuangConcentration

private lemma integral_inner_coord_eq_zero {ι α U : Type*} [Fintype ι] [MeasurableSpace α]
    (ν : ι → Measure α) [∀ k, IsProbabilityMeasure (ν k)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {k₁ k₂ : ι} (hne : k₁ ≠ k₂)
    {g₁ g₂ : α → U}
    (hg₁_meas : StronglyMeasurable g₁) (hg₂_meas : StronglyMeasurable g₂)
    {M₁ M₂ : ℝ} (hg₁_bdd : ∀ a, ‖g₁ a‖ ≤ M₁) (hg₂_bdd : ∀ b, ‖g₂ b‖ ≤ M₂)
    (hg₂_zero : ∫ b, g₂ b ∂(ν k₂) = 0) :
    ∫ w, ⟪g₁ (w k₁), g₂ (w k₂)⟫_ℝ ∂(Measure.pi ν) = 0 := by
  have ha₁ : Nonempty α := nonempty_of_isProbabilityMeasure (ν k₁)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hg₁_bdd ha₁.some)
  let P_pi := Measure.pi ν
  have h_indep : IndepFun (fun w : ι → α ↦ w k₁) (fun w : ι → α ↦ w k₂) P_pi :=
    (iIndepFun_pi (μ := ν) (X := fun _ a ↦ a) fun _ ↦ measurable_id.aemeasurable).indepFun hne
  have hm₁ : Measurable (fun w : ι → α ↦ w k₁) := measurable_pi_apply k₁
  have hm₂ : Measurable (fun w : ι → α ↦ w k₂) := measurable_pi_apply k₂
  have hmap₁ : P_pi.map (fun w ↦ w k₁) = ν k₁ := (measurePreserving_eval ν k₁).map_eq
  have hmap₂ : P_pi.map (fun w ↦ w k₂) = ν k₂ := (measurePreserving_eval ν k₂).map_eq
  have hmap_prod : P_pi.map (fun w ↦ (w k₁, w k₂)) = (ν k₁).prod (ν k₂) := by
    rw [h_indep.map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable, hmap₁, hmap₂]
  let h : α × α → ℝ := fun z ↦ ⟪g₁ z.1, g₂ z.2⟫_ℝ
  have hh_meas : StronglyMeasurable h :=
    (hg₁_meas.comp_measurable measurable_fst).inner (hg₂_meas.comp_measurable measurable_snd)
  have hh_int : Integrable h ((ν k₁).prod (ν k₂)) := by
    refine Integrable.of_bound hh_meas.aestronglyMeasurable (M₁ * M₂) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hg₁_bdd z.1) (hg₂_bdd z.2) (norm_nonneg _) hM₁)
  have hg₂_int : Integrable g₂ (ν k₂) :=
    Integrable.of_bound hg₂_meas.aestronglyMeasurable M₂ (ae_of_all _ hg₂_bdd)
  calc
    ∫ w, ⟪g₁ (w k₁), g₂ (w k₂)⟫_ℝ ∂P_pi
        = ∫ z, h z ∂(P_pi.map (fun w ↦ (w k₁, w k₂))) :=
      (integral_map (hm₁.prodMk hm₂).aemeasurable hh_meas.aestronglyMeasurable).symm
    _ = ∫ z, h z ∂((ν k₁).prod (ν k₂)) := by rw [hmap_prod]
    _ = ∫ a, (∫ b, ⟪g₁ a, g₂ b⟫_ℝ ∂(ν k₂)) ∂(ν k₁) := integral_prod h hh_int
    _ = ∫ _ : α, (0 : ℝ) ∂(ν k₁) := by
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      have hcomm := (innerSL ℝ (g₁ a)).integral_comp_comm hg₂_int
      dsimp only [innerSL_apply_apply] at hcomm ⊢
      rw [hcomm, hg₂_zero, inner_zero_right]
    _ = 0 := integral_zero _ _

private lemma integral_norm_sum_coord_sq_eq {ι α U : Type*} [Fintype ι] [MeasurableSpace α]
    (ν : ι → Measure α) [∀ k, IsProbabilityMeasure (ν k)]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {g : ι → α → U} (hg_meas : ∀ k, StronglyMeasurable (g k))
    {M : ι → ℝ} (hg_bdd : ∀ k a, ‖g k a‖ ≤ M k)
    (hg_zero : ∀ k, ∫ a, g k a ∂(ν k) = 0) :
    ∫ w, ‖∑ k : ι, g k (w k)‖ ^ 2 ∂(Measure.pi ν) =
      ∑ k : ι, ∫ a, ‖g k a‖ ^ 2 ∂(ν k) := by
  classical
  let P_pi := Measure.pi ν
  have hM_nn (k : ι) : 0 ≤ M k :=
    (norm_nonneg _).trans (hg_bdd k (nonempty_of_isProbabilityMeasure (ν k)).some)
  have h_pt (w : ι → α) :
      ‖∑ k : ι, g k (w k)‖ ^ 2 = ∑ k₁ : ι, ∑ k₂ : ι, ⟪g k₁ (w k₁), g k₂ (w k₂)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [inner_sum]
  have h_int_pair (k₁ k₂ : ι) :
      Integrable (fun w : ι → α ↦ ⟪g k₁ (w k₁), g k₂ (w k₂)⟫_ℝ) P_pi := by
    have hm : StronglyMeasurable (fun w : ι → α ↦ ⟪g k₁ (w k₁), g k₂ (w k₂)⟫_ℝ) :=
      ((hg_meas k₁).comp_measurable (measurable_pi_apply k₁)).inner
        ((hg_meas k₂).comp_measurable (measurable_pi_apply k₂))
    refine Integrable.of_bound hm.aestronglyMeasurable (M k₁ * M k₂) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hg_bdd k₁ _) (hg_bdd k₂ _) (norm_nonneg _) (hM_nn k₁))
  simp_rw [h_pt]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun k₁ _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun k₂ _ ↦ h_int_pair k₁ k₂]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun k₂ _ ↦ h_int_pair k₁ k₂,
    Finset.sum_eq_single k₁]
  · have h_sq : (fun w : ι → α ↦ ⟪g k₁ (w k₁), g k₁ (w k₁)⟫_ℝ) =
        fun w ↦ ‖g k₁ (w k₁)‖ ^ 2 :=
      funext fun w ↦ real_inner_self_eq_norm_sq _
    rw [h_sq]
    have hmp := measurePreserving_eval ν k₁
    have hm_sq : StronglyMeasurable (fun a : α ↦ ‖g k₁ a‖ ^ 2) := (hg_meas k₁).norm.pow 2
    calc
      ∫ w, ‖g k₁ (w k₁)‖ ^ 2 ∂P_pi
          = ∫ a, ‖g k₁ a‖ ^ 2 ∂(P_pi.map (Function.eval k₁)) :=
        (integral_map hmp.aemeasurable hm_sq.aestronglyMeasurable).symm
      _ = ∫ a, ‖g k₁ a‖ ^ 2 ∂(ν k₁) := by rw [hmp.map_eq]
  · intro k₂ _ hne
    exact integral_inner_coord_eq_zero ν hne.symm (hg_meas k₁) (hg_meas k₂)
      (hg_bdd k₁) (hg_bdd k₂) (hg_zero k₂)
  · intro hk₁
    exact False.elim (hk₁ (Finset.mem_univ k₁))

private lemma integral_norm_sub_mean_sq_le {α U : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {u : α → U} (hu_meas : StronglyMeasurable u) {M : ℝ} (hu_bdd : ∀ a, ‖u a‖ ≤ M) :
    ∫ a, ‖u a - ∫ a', u a' ∂μ‖ ^ 2 ∂μ ≤ M ^ 2 := by
  set m := ∫ a', u a' ∂μ
  have hu_int : Integrable u μ :=
    Integrable.of_bound hu_meas.aestronglyMeasurable M (ae_of_all _ hu_bdd)
  have hu_sq_int : Integrable (fun a ↦ ‖u a‖ ^ 2) μ := by
    refine Integrable.of_bound (hu_meas.norm.pow 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu_bdd a) 2
  have h_in_int : Integrable (fun a ↦ 2 * ⟪u a, m⟫_ℝ) μ := by
    have h1 : Integrable (fun a ↦ ⟪m, u a⟫_ℝ) μ := (innerSL ℝ m).integrable_comp hu_int
    exact (h1.congr (ae_of_all _ fun a ↦ real_inner_comm m (u a) ▸ rfl)).const_mul 2
  have h_sub_int : Integrable (fun a ↦ ‖u a‖ ^ 2 - 2 * ⟪u a, m⟫_ℝ) μ :=
    hu_sq_int.sub h_in_int
  have h_eq_int :
      ∫ a, ‖u a - m‖ ^ 2 ∂μ = (∫ a, ‖u a‖ ^ 2 ∂μ) - 2 * (∫ a, ⟪u a, m⟫_ℝ ∂μ) + ‖m‖ ^ 2 := by
    calc
      ∫ a, ‖u a - m‖ ^ 2 ∂μ
          = ∫ a, ((‖u a‖ ^ 2 - 2 * ⟪u a, m⟫_ℝ) + ‖m‖ ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ fun a ↦ norm_sub_sq_real (u a) m)
      _ = (∫ a, (‖u a‖ ^ 2 - 2 * ⟪u a, m⟫_ℝ) ∂μ) + ∫ _ : α, ‖m‖ ^ 2 ∂μ :=
        integral_add h_sub_int (integrable_const _)
      _ = (∫ a, ‖u a‖ ^ 2 ∂μ) - (∫ a, 2 * ⟪u a, m⟫_ℝ ∂μ) + ‖m‖ ^ 2 := by
        rw [integral_sub hu_sq_int h_in_int, integral_const, probReal_univ, one_smul]
      _ = (∫ a, ‖u a‖ ^ 2 ∂μ) - 2 * (∫ a, ⟪u a, m⟫_ℝ ∂μ) + ‖m‖ ^ 2 := by
        rw [integral_const_mul]
  have h_inner_m : ∫ a, ⟪u a, m⟫_ℝ ∂μ = ‖m‖ ^ 2 := by
    have hcomm := (innerSL ℝ m).integral_comp_comm hu_int
    dsimp only [innerSL_apply_apply] at hcomm
    have h_eq : ∫ a, ⟪u a, m⟫_ℝ ∂μ = ∫ a, ⟪m, u a⟫_ℝ ∂μ :=
      integral_congr_ae (ae_of_all _ fun a ↦ real_inner_comm m (u a))
    rw [h_eq, hcomm, real_inner_self_eq_norm_sq]
  have h_int_le : ∫ a, ‖u a‖ ^ 2 ∂μ ≤ M ^ 2 := by
    calc
      ∫ a, ‖u a‖ ^ 2 ∂μ ≤ ∫ _ : α, M ^ 2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
          (ae_of_all _ fun a ↦ pow_le_pow_left₀ (norm_nonneg _) (hu_bdd a) 2)
      _ = M ^ 2 := by simp
  nlinarith [sq_nonneg ‖m‖]

/-- **Lemma 2 (`\label{lem:huang}`, Huang et al. 2006 Lemma 4)**:
for any bounded strongly measurable feature map `φ : X → U` into a real Hilbert space `U` with
`‖φ x‖ ≤ R`, bounded density ratio `HasBoundedDensityRatio p q β B`, sample sizes `n, m ≥ 1`,
and `δ ∈ (0, 1]`, with probability at least `1 - δ` under `sampleMeasure p q n m`,
`‖m⁻¹ • ∑ j, φ(x'_j) - n⁻¹ • ∑ i, β(x_i) • φ(x_i)‖ ≤`
`(1 + √(2 log(2 / δ))) * R * √(B² / n + 1 / m)`.
-/
theorem huang_importance_weighted_concentration {X Y U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {φ : X → U} (hφ_meas : StronglyMeasurable φ)
    {R : ℝ} (hR : ∀ x, ‖φ x‖ ≤ R)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure p q n m).real {ω |
      ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ (ω.2 j) -
          (n : ℝ)⁻¹ • ∑ i : Fin n, β (ω.1 i).1 • φ (ω.1 i).1‖ ≤
        (1 + Real.sqrt (2 * Real.log (2 / δ))) * R * Real.sqrt (B ^ 2 / n + 1 / m)} := by
  have hneX : Nonempty X := nonempty_of_isProbabilityMeasure p.fst
  have hB_nn : 0 ≤ B := hbdr.nonneg_B
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans (hR hneX.some)
  rcases (hasBoundedDensityRatio_iff p q β B).mp hbdr with ⟨hβ_meas, hβ_nn, hβ_le, _⟩
  by_cases hR0 : R = 0
  · subst hR0
    have hφ0 : ∀ x, φ x = 0 := fun x ↦ norm_le_zero_iff.mp (hR x)
    have h_univ : {ω : (Fin n → X × Y) × (Fin m → X) |
        ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ (ω.2 j) -
            (n : ℝ)⁻¹ • ∑ i : Fin n, β (ω.1 i).1 • φ (ω.1 i).1‖ ≤
          (1 + Real.sqrt (2 * Real.log (2 / δ))) * 0 * Real.sqrt (B ^ 2 / n + 1 / m)} =
        Set.univ := by
      ext ω
      simp [hφ0]
    rw [h_univ, probReal_univ]
    linarith
  have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ν : Fin n ⊕ Fin m → Measure (X × Y) := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := by
    rintro (i | j) <;> dsimp only [ν, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let Z₀ : (Fin n → X × Y) × (Fin m → X) → U := fun ω ↦
    (m : ℝ)⁻¹ • ∑ j : Fin m, φ (ω.2 j) -
      (n : ℝ)⁻¹ • ∑ i : Fin n, β (ω.1 i).1 • φ (ω.1 i).1
  have hZ₀_meas : StronglyMeasurable Z₀ := by
    refine StronglyMeasurable.sub ?_ ?_
    · exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        hφ_meas.comp_measurable ((measurable_pi_apply j).comp measurable_snd)).const_smul
          (m : ℝ)⁻¹
    · refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
      have h_fst : Measurable (fun ω : (Fin n → X × Y) × (Fin m → X) ↦ (ω.1 i).1) :=
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
      exact (hβ_meas.comp h_fst).stronglyMeasurable.smul (hφ_meas.comp_measurable h_fst)
  let π : (Fin n ⊕ Fin m → X × Y) → (Fin n → X × Y) × (Fin m → X) :=
    fun w ↦ (fun i ↦ w (Sum.inl i), fun j ↦ (w (Sum.inr j)).1)
  have hmp_π : MeasurePreserving π (Measure.pi ν) (sampleMeasure p q n m) := by
    rw [sampleMeasure_def]
    have hmp₁ := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin n ⊕ Fin m ↦ X × Y) ν
    have hmp_q : MeasurePreserving
        (fun (a : Fin m → X × Y) (j : Fin m) ↦ (a j).1)
        (Measure.pi fun _ : Fin m ↦ q) (Measure.pi fun _ : Fin m ↦ q.fst) :=
      measurePreserving_pi (fun _ : Fin m ↦ q) (fun _ : Fin m ↦ q.fst)
        (fun _ ↦ ⟨measurable_fst, rfl⟩)
    have hmp₂ := (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ p)).prod hmp_q
    exact hmp₂.comp hmp₁
  let Z : (Fin n ⊕ Fin m → X × Y) → U := fun w ↦ Z₀ (π w)
  let F : (Fin n ⊕ Fin m → X × Y) → ℝ := fun w ↦ ‖Z w‖
  have hZ_meas : StronglyMeasurable Z := hZ₀_meas.comp_measurable hmp_π.measurable
  have hF_meas : Measurable F := hZ_meas.norm.measurable
  let c : Fin n ⊕ Fin m → ℝ :=
    Sum.elim (fun _ : Fin n ↦ 2 * B * R / n) (fun _ : Fin m ↦ 2 * R / m)
  have hβφ_norm (z : X × Y) : ‖β z.1 • φ z.1‖ ≤ B * R := by
    rw [norm_smul, Real.norm_of_nonneg (hβ_nn z.1)]
    exact mul_le_mul (hβ_le z.1) (hR z.1) (norm_nonneg _) hB_nn
  have hbd : HasBoundedDifferences F c := by
    rw [hasBoundedDifferences_iff]
    intro k w w' hww'
    have h_abs : |F w - F w'| ≤ ‖Z w - Z w'‖ := abs_norm_sub_norm_le (Z w) (Z w')
    refine h_abs.trans ?_
    cases k with
    | inl i₀ =>
      have h_inr :
          ∑ j : Fin m, φ (w (Sum.inr j)).1 = ∑ j : Fin m, φ (w' (Sum.inr j)).1 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hww' (Sum.inr j) (by simp)]
      have h_diff : Z w - Z w' =
          -(n : ℝ)⁻¹ • (β (w (Sum.inl i₀)).1 • φ (w (Sum.inl i₀)).1 -
            β (w' (Sum.inl i₀)).1 • φ (w' (Sum.inl i₀)).1) := by
        dsimp only [Z, Z₀, π]
        rw [h_inr, sub_sub_sub_cancel_left, ← smul_sub, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single i₀]
        · rw [← neg_sub, smul_neg, neg_smul]
        · intro i _ hne
          rw [hww' (Sum.inl i) (fun h ↦ hne (Sum.inl.inj h)), sub_self]
        · intro hi₀
          exact False.elim (hi₀ (Finset.mem_univ i₀))
      rw [h_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hn_pos]
      have h2 : ‖β (w (Sum.inl i₀)).1 • φ (w (Sum.inl i₀)).1 -
          β (w' (Sum.inl i₀)).1 • φ (w' (Sum.inl i₀)).1‖ ≤ 2 * B * R := by
        calc
          ‖β (w (Sum.inl i₀)).1 • φ (w (Sum.inl i₀)).1 -
              β (w' (Sum.inl i₀)).1 • φ (w' (Sum.inl i₀)).1‖
              ≤ ‖β (w (Sum.inl i₀)).1 • φ (w (Sum.inl i₀)).1‖ +
                ‖β (w' (Sum.inl i₀)).1 • φ (w' (Sum.inl i₀)).1‖ := norm_sub_le _ _
          _ ≤ B * R + B * R := add_le_add (hβφ_norm _) (hβφ_norm _)
          _ = 2 * B * R := by ring
      calc
        (n : ℝ)⁻¹ * ‖β (w (Sum.inl i₀)).1 • φ (w (Sum.inl i₀)).1 -
            β (w' (Sum.inl i₀)).1 • φ (w' (Sum.inl i₀)).1‖
            ≤ (n : ℝ)⁻¹ * (2 * B * R) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hn_pos.le)
        _ = 2 * B * R / n := by ring
    | inr j₀ =>
      have h_inl :
          ∑ i : Fin n, β (w (Sum.inl i)).1 • φ (w (Sum.inl i)).1 =
            ∑ i : Fin n, β (w' (Sum.inl i)).1 • φ (w' (Sum.inl i)).1 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hww' (Sum.inl i) (by simp)]
      have h_diff :
          Z w - Z w' = (m : ℝ)⁻¹ • (φ (w (Sum.inr j₀)).1 - φ (w' (Sum.inr j₀)).1) := by
        dsimp only [Z, Z₀, π]
        rw [h_inl, sub_sub_sub_cancel_right, ← smul_sub, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single j₀]
        · intro j _ hne
          rw [hww' (Sum.inr j) (fun h ↦ hne (Sum.inr.inj h)), sub_self]
        · intro hj₀
          exact False.elim (hj₀ (Finset.mem_univ j₀))
      rw [h_diff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm_pos]
      have h2 : ‖φ (w (Sum.inr j₀)).1 - φ (w' (Sum.inr j₀)).1‖ ≤ 2 * R := by
        calc
          ‖φ (w (Sum.inr j₀)).1 - φ (w' (Sum.inr j₀)).1‖
              ≤ ‖φ (w (Sum.inr j₀)).1‖ + ‖φ (w' (Sum.inr j₀)).1‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hR _) (hR _)
          _ = 2 * R := by ring
      calc
        (m : ℝ)⁻¹ * ‖φ (w (Sum.inr j₀)).1 - φ (w' (Sum.inr j₀)).1‖
            ≤ (m : ℝ)⁻¹ * (2 * R) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hm_pos.le)
        _ = 2 * R / m := by ring
  let μ_φ : U := ∫ x, φ x ∂q.fst
  have h_src_mean : ∫ z : X × Y, β z.1 • φ z.1 ∂p = μ_φ := by
    have hm_βφ : StronglyMeasurable (fun x : X ↦ β x • φ x) :=
      hβ_meas.stronglyMeasurable.smul hφ_meas
    calc
      ∫ z : X × Y, β z.1 • φ z.1 ∂p
          = ∫ x : X, β x • φ x ∂(p.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable hm_βφ.aestronglyMeasurable).symm
      _ = ∫ x : X, β x • φ x ∂p.fst := rfl
      _ = μ_φ := (hbdr.integral_eq φ).symm
  have h_tgt_mean : ∫ z : X × Y, φ z.1 ∂q = μ_φ :=
    (integral_map measurable_fst.aemeasurable hφ_meas.aestronglyMeasurable).symm
  have hμ_norm : ‖μ_φ‖ ≤ R := by
    calc
      ‖μ_φ‖ ≤ ∫ x, ‖φ x‖ ∂q.fst := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, R ∂q.fst :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const R)
          (ae_of_all _ hR)
      _ = R := by simp
  let g : Fin n ⊕ Fin m → X × Y → U :=
    Sum.elim
      (fun _ : Fin n ↦ fun z : X × Y ↦ -(n : ℝ)⁻¹ • (β z.1 • φ z.1 - μ_φ))
      (fun _ : Fin m ↦ fun z : X × Y ↦ (m : ℝ)⁻¹ • (φ z.1 - μ_φ))
  let M : Fin n ⊕ Fin m → ℝ :=
    Sum.elim (fun _ : Fin n ↦ (n : ℝ)⁻¹ * (B * R + R)) (fun _ : Fin m ↦ (m : ℝ)⁻¹ * (2 * R))
  have hg_meas : ∀ k, StronglyMeasurable (g k) := by
    rintro (i | j)
    · exact (((hβ_meas.comp measurable_fst).stronglyMeasurable.smul
        (hφ_meas.comp_measurable measurable_fst)).sub stronglyMeasurable_const).const_smul
          (-(n : ℝ)⁻¹)
    · exact ((hφ_meas.comp_measurable measurable_fst).sub stronglyMeasurable_const).const_smul
        (m : ℝ)⁻¹
  have hg_bdd : ∀ k a, ‖g k a‖ ≤ M k := by
    rintro (i | j) a
    · dsimp only [g, M, Sum.elim_inl]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hn_pos]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      exact (norm_sub_le _ _).trans (add_le_add (hβφ_norm a) hμ_norm)
    · dsimp only [g, M, Sum.elim_inr]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm_pos]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
      exact (norm_sub_le _ _).trans ((add_le_add (hR a.1) hμ_norm).trans_eq (by ring))
  have hg_zero : ∀ k, ∫ a, g k a ∂(ν k) = 0 := by
    rintro (i | j)
    · dsimp only [g, ν, Sum.elim_inl]
      have h_int : Integrable (fun z : X × Y ↦ β z.1 • φ z.1) p :=
        Integrable.of_bound
          ((hβ_meas.comp measurable_fst).stronglyMeasurable.smul
            (hφ_meas.comp_measurable measurable_fst)).aestronglyMeasurable
          (B * R) (ae_of_all _ hβφ_norm)
      rw [integral_smul, integral_sub h_int (integrable_const _), h_src_mean,
        integral_const, probReal_univ, one_smul, sub_self, smul_zero]
    · dsimp only [g, ν, Sum.elim_inr]
      have h_int : Integrable (fun z : X × Y ↦ φ z.1) q :=
        Integrable.of_bound (hφ_meas.comp_measurable measurable_fst).aestronglyMeasurable R
          (ae_of_all _ fun z ↦ hR z.1)
      rw [integral_smul, integral_sub h_int (integrable_const _), h_tgt_mean,
        integral_const, probReal_univ, one_smul, sub_self, smul_zero]
  have hZ_eq_sum (w : Fin n ⊕ Fin m → X × Y) : Z w = ∑ k : Fin n ⊕ Fin m, g k (w k) := by
    rw [Fintype.sum_sum_type]
    dsimp only [g, Z, Z₀, π, Sum.elim_inl, Sum.elim_inr]
    simp only [neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hn_cancel : (n : ℝ)⁻¹ • (n • μ_φ) = μ_φ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    have hm_cancel : (m : ℝ)⁻¹ • (m • μ_φ) = μ_φ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    rw [smul_sub, smul_sub, hn_cancel, hm_cancel]
    abel
  have h_l2 : ∫ w, F w ^ 2 ∂(Measure.pi ν) ≤ R ^ 2 * (B ^ 2 / n + 1 / m) := by
    have hF_sq : (fun w ↦ F w ^ 2) = fun w ↦ ‖∑ k : Fin n ⊕ Fin m, g k (w k)‖ ^ 2 :=
      funext fun w ↦ by dsimp only [F]; rw [hZ_eq_sum w]
    rw [hF_sq, integral_norm_sum_coord_sq_eq ν hg_meas hg_bdd hg_zero, Fintype.sum_sum_type]
    have h_inl_le (i : Fin n) :
        ∫ z, ‖g (Sum.inl i) z‖ ^ 2 ∂(ν (Sum.inl i)) ≤ (n : ℝ)⁻¹ ^ 2 * (B * R) ^ 2 := by
      dsimp only [g, ν, Sum.elim_inl]
      have h_pt : (fun z : X × Y ↦ ‖-(n : ℝ)⁻¹ • (β z.1 • φ z.1 - μ_φ)‖ ^ 2) =
          fun z ↦ (n : ℝ)⁻¹ ^ 2 * ‖β z.1 • φ z.1 - μ_φ‖ ^ 2 :=
        funext fun z ↦ by rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
      rw [h_pt, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h_mean_eq : ∫ a', β a'.1 • φ a'.1 ∂p = μ_φ := h_src_mean
      rw [← h_mean_eq]
      exact integral_norm_sub_mean_sq_le
        ((hβ_meas.comp measurable_fst).stronglyMeasurable.smul
          (hφ_meas.comp_measurable measurable_fst)) hβφ_norm
    have h_inr_le (j : Fin m) :
        ∫ z, ‖g (Sum.inr j) z‖ ^ 2 ∂(ν (Sum.inr j)) ≤ (m : ℝ)⁻¹ ^ 2 * R ^ 2 := by
      dsimp only [g, ν, Sum.elim_inr]
      have h_pt : (fun z : X × Y ↦ ‖(m : ℝ)⁻¹ • (φ z.1 - μ_φ)‖ ^ 2) =
          fun z ↦ (m : ℝ)⁻¹ ^ 2 * ‖φ z.1 - μ_φ‖ ^ 2 :=
        funext fun z ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [h_pt, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← h_tgt_mean]
      exact integral_norm_sub_mean_sq_le (hφ_meas.comp_measurable measurable_fst)
        (fun z ↦ hR z.1)
    calc
      (∑ i : Fin n, ∫ z, ‖g (Sum.inl i) z‖ ^ 2 ∂(ν (Sum.inl i))) +
          ∑ j : Fin m, ∫ z, ‖g (Sum.inr j) z‖ ^ 2 ∂(ν (Sum.inr j))
          ≤ (∑ _ : Fin n, (n : ℝ)⁻¹ ^ 2 * (B * R) ^ 2) +
              ∑ _ : Fin m, (m : ℝ)⁻¹ ^ 2 * R ^ 2 :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ h_inl_le i)
          (Finset.sum_le_sum fun j _ ↦ h_inr_le j)
      _ = R ^ 2 * (B ^ 2 / n + 1 / m) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
  have hF_bdd (w : Fin n ⊕ Fin m → X × Y) : F w ≤ R + B * R := by
    dsimp only [F, Z, Z₀, π]
    have h1 : ‖(m : ℝ)⁻¹ • ∑ j : Fin m, φ (w (Sum.inr j)).1‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      calc
        (m : ℝ)⁻¹ * ‖∑ j : Fin m, φ (w (Sum.inr j)).1‖
            ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, R :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hR _))
            (inv_nonneg.mpr hm_pos.le)
        _ = R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact inv_mul_cancel_left₀ hm_pos.ne' R
    have h2 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, β (w (Sum.inl i)).1 • φ (w (Sum.inl i)).1‖ ≤ B * R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc
        (n : ℝ)⁻¹ * ‖∑ i : Fin n, β (w (Sum.inl i)).1 • φ (w (Sum.inl i)).1‖
            ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (B * R) :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hβφ_norm _))
            (inv_nonneg.mpr hn_pos.le)
        _ = B * R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact inv_mul_cancel_left₀ hn_pos.ne' (B * R)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have h_mean_le : ∫ w, F w ∂(Measure.pi ν) ≤ R * Real.sqrt (B ^ 2 / n + 1 / m) := by
    have hF_int : Integrable F (Measure.pi ν) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable (R + B * R) (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hF_bdd w)
    have hF2_int : Integrable (fun w ↦ F w ^ 2) (Measure.pi ν) :=
      Integrable.of_bound (hF_meas.pow_const 2).aestronglyMeasurable ((R + B * R) ^ 2)
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hF_bdd w) 2)
    set μF := ∫ w, F w ∂(Measure.pi ν)
    have h_var_nn : 0 ≤ (∫ w, F w ^ 2 ∂(Measure.pi ν)) - μF ^ 2 := by
      have h_nonneg : 0 ≤ ∫ w, (F w - μF) ^ 2 ∂(Measure.pi ν) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h_lin_int : Integrable (fun w ↦ 2 * μF * F w) (Measure.pi ν) :=
        (hF_int.const_mul (2 * μF)).congr (ae_of_all _ fun _ ↦ by ring)
      have h_sub_int : Integrable (fun w ↦ F w ^ 2 - 2 * μF * F w) (Measure.pi ν) :=
        hF2_int.sub h_lin_int
      have h_eq_v :
          ∫ w, (F w - μF) ^ 2 ∂(Measure.pi ν) =
            (∫ w, F w ^ 2 ∂(Measure.pi ν)) - μF ^ 2 := by
        calc
          ∫ w, (F w - μF) ^ 2 ∂(Measure.pi ν)
              = ∫ w, ((F w ^ 2 - 2 * μF * F w) + μF ^ 2) ∂(Measure.pi ν) :=
            integral_congr_ae (ae_of_all _ fun w ↦ by ring)
          _ = (∫ w, (F w ^ 2 - 2 * μF * F w) ∂(Measure.pi ν)) +
                ∫ _ : Fin n ⊕ Fin m → X × Y, μF ^ 2 ∂(Measure.pi ν) :=
            integral_add h_sub_int (integrable_const _)
          _ = (∫ w, F w ^ 2 ∂(Measure.pi ν)) - (∫ w, (2 * μF) * F w ∂(Measure.pi ν)) + μF ^ 2 := by
            rw [integral_sub hF2_int h_lin_int, integral_const, probReal_univ, one_smul]
          _ = (∫ w, F w ^ 2 ∂(Measure.pi ν)) - μF ^ 2 := by
            rw [integral_const_mul]
            ring
      linarith
    have h_sq_le : μF ^ 2 ≤ (R * Real.sqrt (B ^ 2 / n + 1 / m)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have h_rhs_nn : 0 ≤ R * Real.sqrt (B ^ 2 / n + 1 / m) := by positivity
    have hμF_nn : 0 ≤ μF := integral_nonneg fun w ↦ norm_nonneg (Z w)
    nlinarith
  have h_sum_c : ∑ k : Fin n ⊕ Fin m, c k ^ 2 = 4 * R ^ 2 * (B ^ 2 / n + 1 / m) := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
    ring
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
  set σ := Real.sqrt (B ^ 2 / n + 1 / m)
  set ε := R * Real.sqrt (2 * Real.log (2 / δ)) * σ
  have hε_nn : 0 ≤ ε := by positivity
  have h_mcd := hbd.measureReal_sub_integral_ge_le ν hF_meas hε_nn
  have h_exp_eq : Real.exp (-2 * ε ^ 2 / ∑ k, c k ^ 2) = δ / 2 := by
    have h_arg : -2 * ε ^ 2 / ∑ k, c k ^ 2 = Real.log (δ / 2) := by
      rw [h_sum_c]
      have hsq1 : Real.sqrt (2 * Real.log (2 / δ)) ^ 2 = 2 * Real.log (2 / δ) :=
        Real.sq_sqrt (by positivity)
      have hsq2 : σ ^ 2 = B ^ 2 / n + 1 / m := Real.sq_sqrt (by positivity)
      have hbm_pos : 0 < B ^ 2 / n + 1 / m := by positivity
      have hR_ne : R ≠ 0 := hR_pos.ne'
      have hbm_ne : B ^ 2 / n + 1 / m ≠ 0 := hbm_pos.ne'
      calc
        -2 * ε ^ 2 / (4 * R ^ 2 * (B ^ 2 / n + 1 / m))
            = -2 * (R ^ 2 * Real.sqrt (2 * Real.log (2 / δ)) ^ 2 * σ ^ 2) /
                (4 * R ^ 2 * (B ^ 2 / n + 1 / m)) := by dsimp only [ε]; ring
        _ = -2 * (R ^ 2 * (2 * Real.log (2 / δ)) * (B ^ 2 / n + 1 / m)) /
              (4 * R ^ 2 * (B ^ 2 / n + 1 / m)) := by rw [hsq1, hsq2]
        _ = -Real.log (2 / δ) := by field_simp; ring
        _ = Real.log (δ / 2) := by rw [← Real.log_inv, inv_div]
    rw [h_arg, Real.exp_log (by positivity)]
  rw [h_exp_eq] at h_mcd
  set thr := (1 + Real.sqrt (2 * Real.log (2 / δ))) * R * σ
  have h_sub_tail :
      {w : Fin n ⊕ Fin m → X × Y | thr < F w} ⊆
        {w : Fin n ⊕ Fin m → X × Y | ε ≤ F w - ∫ w', F w' ∂(Measure.pi ν)} := by
    intro w hw
    rw [Set.mem_ofPred_eq] at hw ⊢
    have h_thr : R * σ + ε = thr := by
      dsimp only [thr, ε]
      ring
    linarith [h_mean_le]
  have h_gt_le : (Measure.pi ν).real {w | thr < F w} ≤ δ / 2 :=
    (measureReal_mono h_sub_tail).trans h_mcd
  have h_good_pi : 1 - δ ≤ (Measure.pi ν).real {w | F w ≤ thr} := by
    have h_meas_good : MeasurableSet {w : Fin n ⊕ Fin m → X × Y | F w ≤ thr} :=
      measurableSet_le hF_meas measurable_const
    have h_compl_eq :
        {w : Fin n ⊕ Fin m → X × Y | F w ≤ thr}ᶜ = {w : Fin n ⊕ Fin m → X × Y | thr < F w} := by
      ext w
      simp [not_le]
    have h_compl : (Measure.pi ν).real {w | thr < F w} =
        1 - (Measure.pi ν).real {w | F w ≤ thr} := by
      rw [← h_compl_eq, measureReal_compl₀ h_meas_good.nullMeasurableSet, probReal_univ]
    linarith
  let S : Set ((Fin n → X × Y) × (Fin m → X)) := {ω | ‖Z₀ ω‖ ≤ thr}
  have hS_meas : MeasurableSet S := measurableSet_le hZ₀_meas.norm.measurable measurable_const
  have h_pre : π ⁻¹' S = {w | F w ≤ thr} := rfl
  have h_eq_real : (Measure.pi ν).real (π ⁻¹' S) = (sampleMeasure p q n m).real S := by
    simp only [Measure.real, hmp_π.measure_preimage hS_meas.nullMeasurableSet]
  rwa [← h_pre, h_eq_real] at h_good_pi

end HuangConcentration

end

end Papers.arxiv_2305_01281
