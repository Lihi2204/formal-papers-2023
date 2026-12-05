module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2306_00847.Basic
public import Papers.arxiv_2306_00847.UbiquityAndMain

import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Full Divergence-Series BDV06 Local Ubiquity Theorem for `arXiv:2306.00847v2`

This module upgrades the `lim sup > 0` criterion of `Papers.arxiv_2306_00847.UbiquityAndMain` to
the full divergence-series Beresnevich–Dickinson–Velani (2006) local ubiquity criterion
(`\label{UbThm1}` in Subsection 3.1 of Taehyeong Kim, *On a Kurzweil type theorem via ubiquity*,
`arXiv:2306.00847v2`):

- **Chung–Erdős second-moment inequality (`chung_erdos_finset_lower_bound`)**: proves
  `(∑ i ∈ I, μ.real (A i)) ^ 2 ≤ μ.real (⋃ i ∈ I, A i) * ∑ i ∈ I, ∑ j ∈ I, μ.real (A i ∩ A j)`
  for any finite family of measurable events in a probability space.
- **Full torus measure under series divergence
  (`torusMeasure_torusPsiApproximableSet_eq_one_of_not_summable`)**: proves that when `(A, l, u)` is
  locally ubiquitous on `(ℝ ⧸ ℤ)ᵐ` relative to `u`-regular `ρ` and
  `∑_{i=0}^∞ (ψ(u_i) / ρ(u_i))^m = ∞`, `torusPsiApproximableSet A ψ` has full torus Haar
  measure `1`.
- **Full `s`-dimensional Hausdorff measure
  (`bdv_local_ubiquity_full_measure_of_not_summable`)**: establishes `μH[s] (psiApproximableSet
  A ψ) = μH[s] ([0, 1]^m)` for all
  `0 ≤ s ≤ m` whenever `∑_{i=0}^∞ ψ(u_i)^s / ρ(u_i)^m = ∞`.

## Main declarations

- `torusMeasure_torusPsiApproximableSet_eq_one_of_not_summable`
- `bdv_local_ubiquity_full_measure_of_not_summable`
- `bdv_local_ubiquity_torus_full_measure_of_not_summable`

## Source correspondence

- `main.tex` (`\label{UbThm1}`, lines 616–623):
  `bdv_local_ubiquity_full_measure_of_not_summable`,
  `bdv_local_ubiquity_torus_full_measure_of_not_summable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Pointwise Topology
open Filter Function MeasureTheory Set

noncomputable section

section DivergenceHelpers

private lemma chung_erdos_finset_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (I : Finset ℕ) (A : ℕ → Set α)
    (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    (∑ i ∈ I, μ.real (A i)) ^ 2 ≤
      μ.real (⋃ i ∈ I, A i) * ∑ i ∈ I, ∑ j ∈ I, μ.real (A i ∩ A j) := by
  let U : Set α := ⋃ i ∈ I, A i
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion I hA
  let S₁ : ℝ := ∑ i ∈ I, μ.real (A i)
  let S₂ : ℝ := ∑ i ∈ I, ∑ j ∈ I, μ.real (A i ∩ A j)
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := U)) with hU0 | hU_pos
  · have hS₁0 : S₁ = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm
        ((measureReal_mono (subset_biUnion_of_mem hi) (measure_ne_top μ _)).trans_eq hU0.symm)
        measureReal_nonneg
    dsimp only [S₁, S₂, U] at hS₁0 hU0 ⊢; rw [hS₁0, ← hU0]; norm_num
  · let t : ℝ := S₁ / μ.real U
    let f : ℕ → α → ℝ := fun i ↦ (A i).indicator (1 : α → ℝ)
    let g : α → ℝ := U.indicator (1 : α → ℝ)
    have hf_int : ∀ i ∈ I, Integrable (f i) μ := fun i hi ↦
      (integrable_const (1 : ℝ)).indicator (hA i hi)
    have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hU_meas
    have hfg_int : ∀ i ∈ I, ∀ j ∈ I, Integrable (fun x ↦ f i x * f j x) μ := fun i hi j hj ↦ by
      have hmul : (fun x ↦ f i x * f j x) = (A i ∩ A j).indicator (1 : α → ℝ) := by
        ext x; by_cases h1 : x ∈ A i <;> by_cases h2 : x ∈ A j <;> simp [f, h1, h2]
      rw [hmul]; exact (integrable_const (1 : ℝ)).indicator ((hA i hi).inter (hA j hj))
    have hsum_int : ∀ (S : Finset ℕ) (φ : ℕ → α → ℝ), (∀ k ∈ S, Integrable (φ k) μ) →
        Integrable (fun x ↦ ∑ k ∈ S, φ k x) μ := by
      intro S φ hφ
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have h1 : (fun x ↦ ∑ k ∈ insert a S, φ k x) = fun x ↦ φ a x + ∑ k ∈ S, φ k x := by
          ext x; exact Finset.sum_insert ha
        rw [h1]
        exact (hφ a (Finset.mem_insert_self a S)).add
          (ih fun k hk ↦ hφ k (Finset.mem_insert_of_mem hk))
    have hint_sum : ∀ (S : Finset ℕ) (φ : ℕ → α → ℝ),
        (∀ k ∈ S, Integrable (φ k) μ) →
        integral μ (fun x ↦ ∑ k ∈ S, φ k x) = ∑ k ∈ S, integral μ (φ k) := by
      intro S φ hφ
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have h1 : (fun x ↦ ∑ k ∈ insert a S, φ k x) = φ a + fun x ↦ ∑ k ∈ S, φ k x := by
          ext x; exact Finset.sum_insert ha
        have hadd_int : integral μ (φ a + fun x ↦ ∑ k ∈ S, φ k x) =
            integral μ (φ a) + integral μ (fun x ↦ ∑ k ∈ S, φ k x) :=
          integral_add (hφ a (Finset.mem_insert_self a S))
            (hsum_int S φ fun k hk ↦ hφ k (Finset.mem_insert_of_mem hk))
        rw [h1, hadd_int, Finset.sum_insert ha, ih fun k hk ↦ hφ k (Finset.mem_insert_of_mem hk)]
    let φ₁ : α → ℝ := fun x ↦ ∑ i ∈ I, ∑ j ∈ I, f i x * f j x
    let φ₂ : α → ℝ := fun x ↦ 2 * t * ∑ i ∈ I, f i x * g x
    let φ₃ : α → ℝ := fun x ↦ t ^ 2 * g x ^ 2
    have h1_int : Integrable φ₁ μ :=
      hsum_int I _ fun i hi ↦ hsum_int I _ fun j hj ↦ hfg_int i hi j hj
    have h2_int : Integrable φ₂ μ := by
      refine (hsum_int I _ fun i hi ↦ ?_).const_mul (2 * t)
      have hmul : (fun x ↦ f i x * g x) = (A i).indicator (1 : α → ℝ) := by
        ext x
        by_cases h1 : x ∈ A i
        · have h2 : x ∈ U := subset_biUnion_of_mem hi h1
          simp [f, g, h1, h2]
        · simp [f, h1]
      rw [hmul]; exact hf_int i hi
    have h3_int : Integrable φ₃ μ := by
      have hsq : φ₃ = fun x ↦ t ^ 2 * g x := by
        ext x; by_cases hx : x ∈ U <;> simp [φ₃, g, hx]
      rw [hsq]; exact hg_int.const_mul (t ^ 2)
    have hnonneg : (0 : ℝ) ≤ integral μ ((φ₁ - φ₂) + φ₃) := by
      refine integral_nonneg fun x ↦ ?_
      have hexp : (∑ i ∈ I, f i x - t * g x) ^ 2 = (φ₁ x - φ₂ x) + φ₃ x := by
        dsimp only [φ₁, φ₂, φ₃]
        rw [sub_sq, sq (∑ i ∈ I, f i x), Finset.sum_mul_sum]
        have hmid : 2 * (∑ i ∈ I, f i x) * (t * g x) = 2 * t * ∑ i ∈ I, f i x * g x := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hmid]; ring
      dsimp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply]
      rw [← hexp]; exact sq_nonneg _
    have hlin1 : integral μ ((φ₁ - φ₂) + φ₃) = integral μ (φ₁ - φ₂) + integral μ φ₃ :=
      integral_add (h1_int.sub h2_int) h3_int
    have hlin2 : integral μ (φ₁ - φ₂) = integral μ φ₁ - integral μ φ₂ :=
      integral_sub h1_int h2_int
    rw [hlin1, hlin2] at hnonneg
    have hI1 : integral μ φ₁ = S₂ := by
      rw [hint_sum I _ fun i hi ↦ hsum_int I _ fun j hj ↦ hfg_int i hi j hj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hint_sum I _ fun j hj ↦ hfg_int i hi j hj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hmul : (fun x ↦ f i x * f j x) = (A i ∩ A j).indicator (1 : α → ℝ) := by
        ext x; by_cases h1 : x ∈ A i <;> by_cases h2 : x ∈ A j <;> simp [f, h1, h2]
      rw [hmul, integral_indicator_one ((hA i hi).inter (hA j hj))]
    have hI2 : integral μ φ₂ = 2 * t * S₁ := by
      rw [integral_const_mul, hint_sum I _ fun i hi ↦ ?_]
      · refine congr_arg (2 * t * ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
        have hmul : (fun x ↦ f i x * g x) = (A i).indicator (1 : α → ℝ) := by
          ext x
          by_cases h1 : x ∈ A i
          · have h2 : x ∈ U := subset_biUnion_of_mem hi h1
            simp [f, g, h1, h2]
          · simp [f, h1]
        rw [hmul, integral_indicator_one (hA i hi)]
      · have hmul : (fun x ↦ f i x * g x) = (A i).indicator (1 : α → ℝ) := by
          ext x
          by_cases h1 : x ∈ A i
          · have h2 : x ∈ U := subset_biUnion_of_mem hi h1
            simp [f, g, h1, h2]
          · simp [f, h1]
        rw [hmul]; exact hf_int i hi
    have hI3 : integral μ φ₃ = t ^ 2 * μ.real U := by
      have hsq : φ₃ = fun x ↦ t ^ 2 * g x := by
        ext x; by_cases hx : x ∈ U <;> simp [φ₃, g, hx]
      rw [hsq, integral_const_mul, integral_indicator_one hU_meas]
    rw [hI1, hI2, hI3] at hnonneg
    have hsq_eq : 2 * t * S₁ - t ^ 2 * μ.real U = S₁ ^ 2 / μ.real U := by
      dsimp only [t]; field_simp [hU_pos.ne']; ring
    have hmain : S₁ ^ 2 ≤ S₂ * μ.real U := (div_le_iff₀ hU_pos).mp (by linarith)
    dsimp only [S₁, S₂, U] at hmain
    linarith

private lemma exists_disjoint_ball_family_in_ball {m n : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsNonnegDecreasingWeight ψ) {l u : ℕ → ℕ}
    {κ : ℝ} (_hκ : 0 < κ)
    {x₀ : UnitAddTorus (Fin m)} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_lt : r₀ < 1 / 4)
    {i : ℕ} (hψ_pos : 0 < ψ (u i)) (hψ_lt_ρ : ψ (u i) < ρ (u i))
    (hρ_small : ρ (u i) < r₀ / 32)
    (hub_r4 :
      κ * (torusMeasure m).real (Metric.ball x₀ (r₀ / 4)) ≤
        (torusMeasure m).real
          (Metric.ball x₀ (r₀ / 4) ∩ dyadicAnnulusUbiquityUnion A ρ l u i)) :
    ∃ F : Finset (Fin n → ℤ),
      (∀ q ∈ F, (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ)) ∧
      ((F : Set (Fin n → ℤ)).PairwiseDisjoint
        (fun q ↦ Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ρ (u i)))) ∧
      (∀ q ∈ F,
        Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ψ (u i)) ⊆
          Metric.ball x₀ r₀ ∩ dyadicAnnulusBallUnion A ψ l u i) ∧
      κ * (5 : ℝ)⁻¹ ^ m * (r₀ / 2) ^ m ≤ (F.card : ℝ) * (2 * ρ (u i)) ^ m ∧
      (F.card : ℝ) * (2 * ρ (u i)) ^ m ≤ (2 * r₀) ^ m := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hρ_pos : 0 < ρ (u i) := hψ_pos.trans hψ_lt_ρ
  have hρ_lt1 : ρ (u i) ≤ 1 := by linarith
  let xq : (Fin n → ℤ) → UnitAddTorus (Fin m) := fun q ↦
    torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))
  let annAll : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-((u i : ℕ) : ℤ)) ((u i : ℕ) : ℤ)).filter
      (fun q ↦ (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ) ∧ xq q ∈ Metric.ball x₀ (r₀ / 2))
  obtain ⟨F_vit, hF_sub, hF_disj, hF_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      annAll xq (fun _ ↦ ρ (u i)) 1 (fun _ _ ↦ hρ_lt1) 5 (by norm_num)
  let F : Finset (Fin n → ℤ) := annAll.filter (· ∈ F_vit)
  have hF_coe : (F : Set (Fin n → ℤ)) = F_vit := by
    ext q; simp only [F, Finset.coe_filter, mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hq ↦ hF_sub hq
  have hF_ann : ∀ q ∈ F, (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (u i : ℝ) ∧ xq q ∈ Metric.ball x₀ (r₀ / 2) := by
    intro q hq
    have h := (Finset.mem_filter.mp ((Finset.mem_filter.mp hq).1)).2
    exact ⟨h.1, h.2.1, h.2.2⟩
  have h5ρ_lt : 5 * ρ (u i) < 1 / 2 := by linarith
  have hsub_half : Metric.ball x₀ (r₀ / 4) ∩ dyadicAnnulusUbiquityUnion A ρ l u i ⊆
      ⋃ q ∈ F, Metric.ball (xq q) (5 * ρ (u i)) := by
    intro y ⟨hy_b, hy_ub⟩
    rw [mem_dyadicAnnulusUbiquityUnion_iff] at hy_ub
    obtain ⟨q, ⟨hql, hqu⟩, hdist⟩ := hy_ub
    have hq_ann : q ∈ annAll := by
      simp only [annAll, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun j ↦ ?_, hql, hqu, ?_⟩
      · rw [← abs_le]
        have hj : ‖q j‖ ≤ (u i : ℝ) := (norm_le_pi_norm q j).trans hqu
        rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast] at hj
        exact_mod_cast hj
      · rw [Metric.mem_ball] at hy_b ⊢
        linarith [dist_triangle (xq q) y x₀]
    obtain ⟨q', hq'_vit, hq'_cov⟩ := hF_cov q hq_ann
    have hq'_F : q' ∈ F := by rw [← Finset.mem_coe, hF_coe]; exact hq'_vit
    refine mem_iUnion₂.mpr ⟨q', hq'_F, hq'_cov ?_⟩
    rwa [Metric.mem_ball, dist_comm]
  have hF_lb : κ * (5 : ℝ)⁻¹ ^ m * (r₀ / 2) ^ m ≤ (F.card : ℝ) * (2 * ρ (u i)) ^ m := by
    have hm1 : (torusMeasure m) (Metric.ball x₀ (r₀ / 4) ∩ dyadicAnnulusUbiquityUnion A ρ l u i) ≤
        ∑ q ∈ F, (torusMeasure m) (Metric.ball (xq q) (5 * ρ (u i))) :=
      (measure_mono hsub_half).trans (measure_biUnion_finset_le F _)
    have hm1_real : (torusMeasure m).real
        (Metric.ball x₀ (r₀ / 4) ∩ dyadicAnnulusUbiquityUnion A ρ l u i) ≤
        ∑ q ∈ F, (torusMeasure m).real (Metric.ball (xq q) (5 * ρ (u i))) := by
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm1
    have hterm5 : ∀ q ∈ F,
        (torusMeasure m).real (Metric.ball (xq q) (5 * ρ (u i))) =
          (5 : ℝ) ^ m * (2 * ρ (u i)) ^ m := fun q _ ↦ by
      rw [measureReal_def, torusMeasure_ball (xq q) (by positivity) h5ρ_lt,
        ENNReal.toReal_ofReal (by positivity), ← mul_pow]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm5, Finset.sum_const, nsmul_eq_mul] at hm1_real
    have hball_r4 : (torusMeasure m).real (Metric.ball x₀ (r₀ / 4)) = (r₀ / 2) ^ m := by
      rw [measureReal_def, torusMeasure_ball x₀ (by positivity) (by linarith),
        ENNReal.toReal_ofReal (by positivity)]
      congr 1; ring
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ m := by positivity
    calc κ * (5 : ℝ)⁻¹ ^ m * (r₀ / 2) ^ m
        = (5 : ℝ)⁻¹ ^ m * (κ * (torusMeasure m).real (Metric.ball x₀ (r₀ / 4))) := by
            rw [hball_r4]; ring
      _ ≤ (F.card : ℝ) * (2 * ρ (u i)) ^ m := by
            rw [inv_pow, inv_mul_le_iff₀ h5pos]
            linarith [hub_r4.trans hm1_real]
  refine ⟨F, fun q hq ↦ ⟨(hF_ann q hq).1, (hF_ann q hq).2.1⟩, ?_, fun q hq y hy ↦ ?_,
    hF_lb, ?_⟩
  · rw [← hF_coe] at hF_disj; exact hF_disj
  · refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball] at hy ⊢
      have hxq := Metric.mem_ball.mp (hF_ann q hq).2.2
      linarith [dist_triangle y (xq q) x₀]
    · rw [mem_dyadicAnnulusBallUnion_iff]
      refine ⟨q, ⟨(hF_ann q hq).1, (hF_ann q hq).2.1⟩, ?_⟩
      rw [Metric.mem_ball, dist_comm] at hy
      have hq_pos : (0 : ℝ) < ‖q‖ :=
        lt_of_le_of_lt (Nat.cast_nonneg (l i)) (hF_ann q hq).1
      have hu_pos : (0 : ℝ) < (u i : ℝ) := hq_pos.trans_le (hF_ann q hq).2.1
      exact hy.trans_le (hψ.1 hq_pos hu_pos (hF_ann q hq).2.1)
  · have hsub_F : (⋃ q ∈ F, Metric.ball (xq q) (ρ (u i))) ⊆ Metric.ball x₀ r₀ := by
      refine iUnion₂_subset fun q hq y hy ↦ ?_
      rw [Metric.mem_ball] at hy ⊢
      have hxq := Metric.mem_ball.mp (hF_ann q hq).2.2
      linarith [dist_triangle y (xq q) x₀]
    have hdisj_F :
        (F : Set (Fin n → ℤ)).PairwiseDisjoint (fun q ↦ Metric.ball (xq q) (ρ (u i))) := by
      rw [← hF_coe] at hF_disj; exact hF_disj
    have hm1 : ∑ q ∈ F, (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) ≤
        (torusMeasure m).real (Metric.ball x₀ r₀) := by
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      rw [← measure_biUnion_finset hdisj_F (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      exact measure_mono hsub_F
    rw [measureReal_def, torusMeasure_ball x₀ hr₀ (by linarith),
      ENNReal.toReal_ofReal (by positivity)] at hm1
    have hterm_F : ∀ q ∈ F, (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) =
        (2 * ρ (u i)) ^ m := fun q _ ↦ by
      rw [measureReal_def, torusMeasure_ball (xq q) hρ_pos (by linarith),
        ENNReal.toReal_ofReal (by positivity)]
    rwa [Finset.sum_congr rfl hterm_F, Finset.sum_const, nsmul_eq_mul] at hm1

private lemma disjoint_balls_pairwise_inter_bound {m n : ℕ} (hm : 1 ≤ m)
    {xq : (Fin n → ℤ) → UnitAddTorus (Fin m)}
    {F₁ F₂ : Finset (Fin n → ℤ)} {r₁ ρ₂ ψ₂ : ℝ}
    (hr₁ : 0 < r₁) (hρ₂ : 0 < ρ₂) (hψ₂_pos : 0 < ψ₂) (hψ₂_le : ψ₂ ≤ ρ₂)
    (hdisj₂ : (F₂ : Set (Fin n → ℤ)).PairwiseDisjoint (fun q ↦ Metric.ball (xq q) ρ₂))
    (hmax_lt : 3 * max r₁ ρ₂ < 1 / 2) :
    (torusMeasure m).real
        ((⋃ q ∈ F₁, Metric.ball (xq q) r₁) ∩ (⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂)) ≤
      (3 : ℝ) ^ m * (F₁.card : ℝ) * (2 * max r₁ ρ₂) ^ m * (ψ₂ / ρ₂) ^ m := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let R : ℝ := max r₁ ρ₂
  have hR_pos : 0 < R := lt_of_lt_of_le hr₁ (le_max_left _ _)
  have h3R_lt : 3 * R < 1 / 2 := hmax_lt
  have hρ₂_lt : ρ₂ < 1 / 2 := by
    have : ρ₂ ≤ R := le_max_right _ _
    linarith
  have hψ₂_lt : ψ₂ < 1 / 2 := hψ₂_le.trans_lt hρ₂_lt
  have hper_q : ∀ q ∈ F₁,
      (torusMeasure m).real
          (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) ≤
        (3 : ℝ) ^ m * (2 * R) ^ m * (ψ₂ / ρ₂) ^ m := by
    intro q _
    let near₂ : Finset (Fin n → ℤ) :=
      F₂.filter fun q' ↦ (Metric.ball (xq q) r₁ ∩ Metric.ball (xq q') ψ₂).Nonempty
    have hsub_near :
        Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂ ⊆
          ⋃ q' ∈ near₂, Metric.ball (xq q') ψ₂ := by
      intro y ⟨hyr, hyu⟩
      obtain ⟨q', hq'₂, hyq'⟩ := mem_iUnion₂.mp hyu
      exact mem_iUnion₂.mpr ⟨q', Finset.mem_filter.mpr ⟨hq'₂, ⟨y, hyr, hyq'⟩⟩, hyq'⟩
    have hnear_sub_3R : (⋃ q' ∈ near₂, Metric.ball (xq q') ρ₂) ⊆ Metric.ball (xq q) (3 * R) := by
      refine iUnion₂_subset fun q' hq' y hy ↦ ?_
      obtain ⟨w, hwr, hwq'⟩ := (Finset.mem_filter.mp hq').2
      rw [Metric.mem_ball] at hy hwr hwq' ⊢
      have hr₁_le : r₁ ≤ R := le_max_left _ _
      have hρ₂_le : ρ₂ ≤ R := le_max_right _ _
      linarith [dist_triangle y (xq q') (xq q), dist_triangle (xq q') w (xq q), dist_comm w (xq q')]
    have hdisj_near :
        (near₂ : Set (Fin n → ℤ)).PairwiseDisjoint (fun q' ↦ Metric.ball (xq q') ρ₂) :=
      hdisj₂.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hcard_near : (near₂.card : ℝ) * (2 * ρ₂) ^ m ≤ (2 * (3 * R)) ^ m := by
      have hm1 : (∑ q' ∈ near₂, (torusMeasure m) (Metric.ball (xq q') ρ₂)) ≤
          (torusMeasure m) (Metric.ball (xq q) (3 * R)) :=
        (measure_biUnion_finset hdisj_near
          (fun _ _ ↦ Metric.isOpen_ball.measurableSet)).symm.trans_le
          (measure_mono hnear_sub_3R)
      have hm1_real : ∑ q' ∈ near₂, (torusMeasure m).real (Metric.ball (xq q') ρ₂) ≤
          (torusMeasure m).real (Metric.ball (xq q) (3 * R)) := by
        simp_rw [measureReal_def]
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hm1
      rw [measureReal_def, torusMeasure_ball (xq q) (by positivity) h3R_lt,
        ENNReal.toReal_ofReal (by positivity)] at hm1_real
      have hterm : ∀ q' ∈ near₂,
          (torusMeasure m).real (Metric.ball (xq q') ρ₂) = (2 * ρ₂) ^ m := fun q' _ ↦ by
        rw [measureReal_def, torusMeasure_ball (xq q') hρ₂ hρ₂_lt,
          ENNReal.toReal_ofReal (by positivity)]
      rwa [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hm1_real
    have hm_q : (torusMeasure m).real
        (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) ≤
        (near₂.card : ℝ) * (2 * ψ₂) ^ m := by
      have hm1 : (torusMeasure m) (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) ≤
          ∑ q' ∈ near₂, (torusMeasure m) (Metric.ball (xq q') ψ₂) :=
        (measure_mono hsub_near).trans (measure_biUnion_finset_le near₂ _)
      have hm1_real : (torusMeasure m).real
          (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) ≤
          ∑ q' ∈ near₂, (torusMeasure m).real (Metric.ball (xq q') ψ₂) := by
        simp_rw [measureReal_def]
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm1
      have hterm : ∀ q' ∈ near₂,
          (torusMeasure m).real (Metric.ball (xq q') ψ₂) = (2 * ψ₂) ^ m := fun q' _ ↦ by
        rw [measureReal_def, torusMeasure_ball (xq q') hψ₂_pos hψ₂_lt,
          ENNReal.toReal_ofReal (pow_nonneg (by linarith) m)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hm1_real
      exact hm1_real
    have hρ₂_pow_pos : (0 : ℝ) < (2 * ρ₂) ^ m := by positivity
    have hcard_le : (near₂.card : ℝ) ≤ (2 * (3 * R)) ^ m / (2 * ρ₂) ^ m :=
      (le_div_iff₀ hρ₂_pow_pos).mpr hcard_near
    calc (torusMeasure m).real (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂)
        ≤ (near₂.card : ℝ) * (2 * ψ₂) ^ m := hm_q
      _ ≤ ((2 * (3 * R)) ^ m / (2 * ρ₂) ^ m) * (2 * ψ₂) ^ m :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (3 : ℝ) ^ m * (2 * R) ^ m * (ψ₂ / ρ₂) ^ m := by
          rw [div_mul_eq_mul_div, ← mul_pow, ← div_pow]
          have h6 : (2 * (3 * R) * (2 * ψ₂) / (2 * ρ₂)) ^ m =
              ((3 : ℝ) * (2 * R) * (ψ₂ / ρ₂)) ^ m := by
            congr 1; field_simp [hρ₂.ne']
          rw [h6, mul_pow, mul_pow]
  have hsub_all :
      (⋃ q ∈ F₁, Metric.ball (xq q) r₁) ∩ (⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) ⊆
        ⋃ q ∈ F₁, (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) := by
    intro y ⟨hy1, hy2⟩
    obtain ⟨q, hq1, hyq⟩ := mem_iUnion₂.mp hy1
    exact mem_iUnion₂.mpr ⟨q, hq1, hyq, hy2⟩
  have hm_all : (torusMeasure m)
      ((⋃ q ∈ F₁, Metric.ball (xq q) r₁) ∩ (⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂)) ≤
      ∑ q ∈ F₁, (torusMeasure m)
        (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) :=
    (measure_mono hsub_all).trans (measure_biUnion_finset_le F₁ _)
  have hm_all_real : (torusMeasure m).real
      ((⋃ q ∈ F₁, Metric.ball (xq q) r₁) ∩ (⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂)) ≤
      ∑ q ∈ F₁, (torusMeasure m).real
        (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) := by
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm_all
  calc (torusMeasure m).real
        ((⋃ q ∈ F₁, Metric.ball (xq q) r₁) ∩ (⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂))
      ≤ ∑ q ∈ F₁, (torusMeasure m).real
          (Metric.ball (xq q) r₁ ∩ ⋃ q' ∈ F₂, Metric.ball (xq q') ψ₂) := hm_all_real
    _ ≤ ∑ _q ∈ F₁, (3 : ℝ) ^ m * (2 * R) ^ m * (ψ₂ / ρ₂) ^ m := Finset.sum_le_sum hper_q
    _ = (3 : ℝ) ^ m * (F₁.card : ℝ) * (2 * R) ^ m * (ψ₂ / ρ₂) ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma measurableSet_dyadicAnnulusBallUnion_div {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ → ℝ) (l u : ℕ → ℕ) (i : ℕ) :
    MeasurableSet (dyadicAnnulusBallUnion A r l u i) := by
  rw [dyadicAnnulusBallUnion_def]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    Metric.isOpen_ball.measurableSet

private lemma isLocallyDoublingOn_torusMeasure_div (m : ℕ) :
    IsLocallyDoublingOn (torusMeasure m) Set.univ := by
  have hahl : IsAhlforsRegularUpTo (torusMeasure m) (m : ℝ) ((2 : ℝ) ^ m) ((2 : ℝ) ^ m)
      (ENNReal.ofReal (1 / 2)) Set.univ := by
    refine ⟨Nat.cast_nonneg m, by positivity, by positivity,
      ENNReal.ofReal_pos.mpr (by norm_num), fun x _ r hr hrR ↦ ?_⟩
    have hrhalf : r < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hrR
    rw [Set.univ_inter, torusMeasure_closedBall x hr hrhalf, mul_pow, Real.rpow_natCast]
    exact ⟨le_rfl, le_rfl⟩
  exact hahl.isLocallyDoublingOn (by simp)

private lemma rpow_decay_of_isURegular {ρ : ℝ → ℝ} {u : ℕ → ℕ} {lam : ℝ} {I_reg : ℕ}
    (hlam_nn : 0 ≤ lam)
    (hρ_reg : ∀ i ≥ I_reg, 0 < ρ (u i) ∧ ρ (u (i + 1)) ≤ lam * ρ (u i))
    {i j : ℕ} (hi : I_reg ≤ i) (hij : i ≤ j) :
    ρ (u j) ≤ lam ^ (j - i) * ρ (u i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (hρ_reg (i + k) (by omega)).2
    calc ρ (u (i + (k + 1)))
        = ρ (u (i + k + 1)) := by rw [Nat.add_assoc]
      _ ≤ lam * ρ (u (i + k)) := hstep
      _ ≤ lam * (lam ^ k * ρ (u i)) := mul_le_mul_of_nonneg_left (ih (by omega)) hlam_nn
      _ = lam ^ (k + 1) * ρ (u i) := by rw [pow_succ']; ring

private lemma chung_erdos_ball_density_lower_bound {m n : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsNonnegDecreasingWeight ψ) {l u : ℕ → ℕ}
    (hub : IsLocallyUbiquitous A ρ l u) (hreg : IsURegular ρ u)
    (hnot_sum : ¬Summable (fun i : ℕ ↦ (ψ (u i) / ρ (u i)) ^ m))
    (hno_lim : ¬(∃ c > 0, ∃ᶠ i in atTop, c ≤ (ψ (u i) / ρ (u i)) ^ m))
    (M : ℕ) (x₀ : UnitAddTorus (Fin m)) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀4 : r₀ < 1 / 4) :
    ((hub.2.2.2.choose * (5 : ℝ)⁻¹ ^ m) ^ 2 / (3 * (48 : ℝ) ^ m)) *
        (torusMeasure m).real (Metric.ball x₀ r₀) ≤
      (torusMeasure m).real
        ((⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i) ∩ Metric.ball x₀ r₀) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hρ_tend : Tendsto ρ atTop (𝓝 0) := hub.1
  have hlu : ∀ i, l i < u i := hub.2.1
  have hl_tend : Tendsto l atTop atTop := hub.2.2.1
  let κ : ℝ := hub.2.2.2.choose
  have hκ : 0 < κ := hub.2.2.2.choose_spec.1
  have hball_ub := hub.2.2.2.choose_spec.2
  obtain ⟨lam, hlam_pos, hlam_lt, I_reg, hρ_reg⟩ := hreg
  have hu_tend : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun i ↦ (hlu i).le) hl_tend
  have hu_pos : ∀ i, 0 < (u i : ℝ) := fun i ↦ Nat.cast_pos.mpr (by have := hlu i; omega)
  have hρu_tend : Tendsto (fun i ↦ ρ (u i)) atTop (𝓝 0) :=
    hρ_tend.comp (tendsto_natCast_atTop_atTop.comp hu_tend)
  have hψ_pos : ∀ i : ℕ, 0 < ψ (u i) := by
    intro i₀
    by_contra! hle
    have h0 : ψ (u i₀) = 0 := le_antisymm hle (hψ.2 (u i₀) (hu_pos i₀))
    obtain ⟨I₁, hI₁⟩ := eventually_atTop.mp (hu_tend.eventually (eventually_ge_atTop (u i₀)))
    have hev0 : ∀ᶠ i in atTop, (ψ (u i) / ρ (u i)) ^ m = 0 := by
      refine eventually_atTop.mpr ⟨I₁, fun i hi ↦ ?_⟩
      have hle_u : (u i₀ : ℝ) ≤ (u i : ℝ) := Nat.cast_le.mpr (hI₁ i hi)
      have hψi0 : ψ (u i) = 0 :=
        le_antisymm ((hψ.1 (hu_pos i₀) (hu_pos i) hle_u).trans_eq h0) (hψ.2 (u i) (hu_pos i))
      rw [hψi0, zero_div, zero_pow (by omega : m ≠ 0)]
    exact hnot_sum (summable_of_ne_finset_zero (s := Finset.range I₁) fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      have hle_u : (u i₀ : ℝ) ≤ (u i : ℝ) := Nat.cast_le.mpr (hI₁ i hi)
      have hψi0 : ψ (u i) = 0 :=
        le_antisymm ((hψ.1 (hu_pos i₀) (hu_pos i) hle_u).trans_eq h0) (hψ.2 (u i) (hu_pos i))
      rw [hψi0, zero_div, zero_pow (by omega : m ≠ 0)])
  have hev_lt1 : ∀ᶠ i in atTop, (ψ (u i) / ρ (u i)) ^ m < 1 := by
    have hnot_freq : ¬(∃ᶠ i in atTop, (1 : ℝ) ≤ (ψ (u i) / ρ (u i)) ^ m) :=
      fun hf ↦ hno_lim ⟨1, zero_lt_one, hf⟩
    rw [not_frequently] at hnot_freq
    exact hnot_freq.mono fun _ hi ↦ not_le.mp hi
  obtain ⟨I_lt, hI_lt⟩ := eventually_atTop.mp hev_lt1
  obtain ⟨i_ub, hi_ub⟩ := hball_ub x₀ (by positivity : (0 : ℝ) < r₀ / 4)
  obtain ⟨i_rho, hi_rho⟩ := eventually_atTop.mp
    (hρu_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r₀ / 32)))
  let I₀ : ℕ := max M (max I_reg (max i_ub (max i_rho I_lt)))
  have hI₀_M : M ≤ I₀ := le_max_left _ _
  have hI₀_reg : I_reg ≤ I₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hI₀_ub : i_ub ≤ I₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hI₀_rho : i_rho ≤ I₀ := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hI₀_lt : I_lt ≤ I₀ := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hψ_lt_ρ : ∀ i ≥ I₀, ψ (u i) < ρ (u i) := by
    intro i hi
    by_contra! hle
    have h1 : 1 ≤ ψ (u i) / ρ (u i) := (one_le_div (hρ_reg i (hI₀_reg.trans hi)).1).mpr hle
    exact not_le_of_gt (hI_lt i (hI₀_lt.trans hi)) (one_le_pow₀ h1)
  have hex_F : ∀ i ≥ I₀, ∃ F : Finset (Fin n → ℤ),
      ((F : Set (Fin n → ℤ)).PairwiseDisjoint
        (fun q ↦ Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ρ (u i)))) ∧
      (∀ q ∈ F,
        Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ψ (u i)) ⊆
          Metric.ball x₀ r₀ ∩ dyadicAnnulusBallUnion A ψ l u i) ∧
      κ * (5 : ℝ)⁻¹ ^ m * (r₀ / 2) ^ m ≤ (F.card : ℝ) * (2 * ρ (u i)) ^ m ∧
      (F.card : ℝ) * (2 * ρ (u i)) ^ m ≤ (2 * r₀) ^ m := by
    intro i hi
    obtain ⟨F, _, hF_disj, hF_sub, hF_lb, hF_ub⟩ :=
      exists_disjoint_ball_family_in_ball hm A hψ hκ hr₀ hr₀4 (hψ_pos i) (hψ_lt_ρ i hi)
        (hi_rho i (hI₀_rho.trans hi)) (hi_ub i (hI₀_ub.trans hi))
    exact ⟨F, hF_disj, hF_sub, hF_lb, hF_ub⟩
  let F : ℕ → Finset (Fin n → ℤ) := fun i ↦ if hi : I₀ ≤ i then (hex_F i hi).choose else ∅
  have hF_spec : ∀ i ≥ I₀,
      ((F i : Set (Fin n → ℤ)).PairwiseDisjoint
        (fun q ↦ Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ρ (u i)))) ∧
      (∀ q ∈ F i,
        Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ψ (u i)) ⊆
          Metric.ball x₀ r₀ ∩ dyadicAnnulusBallUnion A ψ l u i) ∧
      κ * (5 : ℝ)⁻¹ ^ m * (r₀ / 2) ^ m ≤ ((F i).card : ℝ) * (2 * ρ (u i)) ^ m ∧
      ((F i).card : ℝ) * (2 * ρ (u i)) ^ m ≤ (2 * r₀) ^ m := by
    intro i hi
    simp only [F, hi, ↓reduceDIte]
    exact (hex_F i hi).choose_spec
  let xq : (Fin n → ℤ) → UnitAddTorus (Fin m) := fun q ↦
    torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))
  let A_set : ℕ → Set (UnitAddTorus (Fin m)) := fun i ↦
    ⋃ q ∈ F i, Metric.ball (xq q) (ψ (u i))
  let w : ℕ → ℝ := fun i ↦ if I₀ ≤ i then (ψ (u i) / ρ (u i)) ^ m else 0
  have hw_eq : ∀ i ≥ I₀, w i = (ψ (u i) / ρ (u i)) ^ m := fun i hi ↦ by
    simp only [w, hi, ↓reduceIte]
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp only [w]
    split_ifs with hi
    · exact pow_nonneg (div_nonneg (hψ_pos i).le (hρ_reg i (hI₀_reg.trans hi)).1.le) m
    · exact le_rfl
  have hw_pos : ∀ i ≥ I₀, 0 < w i := fun i hi ↦ by
    rw [hw_eq i hi]
    exact pow_pos (div_pos (hψ_pos i) (hρ_reg i (hI₀_reg.trans hi)).1) m
  have hA_meas : ∀ i, MeasurableSet (A_set i) := fun i ↦
    Finset.measurableSet_biUnion (F i) fun _ _ ↦ Metric.isOpen_ball.measurableSet
  have hA_sub_tail : ∀ i ≥ I₀,
      A_set i ⊆ (⋃ k ≥ M, dyadicAnnulusBallUnion A ψ l u k) ∩ Metric.ball x₀ r₀ := by
    intro i hi y hy
    obtain ⟨q, hqF, hyq⟩ := mem_iUnion₂.mp hy
    have hsub := (hF_spec i hi).2.1 q hqF hyq
    exact ⟨mem_iUnion₂.mpr ⟨i, hI₀_M.trans hi, hsub.2⟩, hsub.1⟩
  have hA_real_eq : ∀ i ≥ I₀,
      (torusMeasure m).real (A_set i) = (((F i).card : ℝ) * (2 * ρ (u i)) ^ m) * w i := by
    intro i hi
    have hρ_pos := (hρ_reg i (hI₀_reg.trans hi)).1
    have hψ_lt := hψ_lt_ρ i hi
    have hρ_lt : ρ (u i) < r₀ / 32 := hi_rho i (hI₀_rho.trans hi)
    have hdisj_ψ :
        (F i : Set (Fin n → ℤ)).PairwiseDisjoint (fun q ↦ Metric.ball (xq q) (ψ (u i))) :=
      (hF_spec i hi).1.mono fun q a ha ↦ Metric.ball_subset_ball hψ_lt.le ha
    rw [measureReal_def,
      measure_biUnion_finset hdisj_ψ (fun _ _ ↦ Metric.isOpen_ball.measurableSet),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hterm : ∀ q ∈ F i, (torusMeasure m).real (Metric.ball (xq q) (ψ (u i))) =
        (2 * ψ (u i)) ^ m := fun q _ ↦ by
      rw [measureReal_def, torusMeasure_ball (xq q) (hψ_pos i) (by linarith),
        ENNReal.toReal_ofReal (pow_nonneg (by linarith [hψ_pos i]) m)]
    have hsum_f : ∑ q ∈ F i, ((torusMeasure m) (Metric.ball (xq q) (ψ (u i)))).toReal =
        ((F i).card : ℝ) * (2 * ψ (u i)) ^ m := by
      simp_rw [← measureReal_def]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_f, hw_eq i hi, mul_assoc ((F i).card : ℝ), ← mul_pow]
    congr 2
    field_simp [hρ_pos.ne']
  let c₁ : ℝ := κ * (5 : ℝ)⁻¹ ^ m
  have hc₁_pos : 0 < c₁ := by positivity
  have hA_lb : ∀ i ≥ I₀, c₁ * (r₀ / 2) ^ m * w i ≤ (torusMeasure m).real (A_set i) := by
    intro i hi
    rw [hA_real_eq i hi]
    exact mul_le_mul_of_nonneg_right (hF_spec i hi).2.2.1 (hw_nonneg i)
  have hA_ub : ∀ i ≥ I₀, (torusMeasure m).real (A_set i) ≤ (2 * r₀) ^ m * w i := by
    intro i hi
    rw [hA_real_eq i hi]
    exact mul_le_mul_of_nonneg_right (hF_spec i hi).2.2.2 (hw_nonneg i)
  let q_lam : ℝ := lam ^ m
  have hq_lam_nn : 0 ≤ q_lam := pow_nonneg hlam_pos.le m
  have hq_lam_lt : q_lam < 1 := pow_lt_one₀ hlam_pos.le hlam_lt (by omega)
  have hA_inter_lt : ∀ {i j : ℕ}, I₀ ≤ i → i < j →
      (torusMeasure m).real (A_set i ∩ A_set j) ≤
        (3 : ℝ) ^ m * (2 * r₀) ^ m * (w i * w j + q_lam ^ (j - i) * w j) := by
    intro i j hi hij
    have hj : I₀ ≤ j := hi.trans hij.le
    have hρi_pos := (hρ_reg i (hI₀_reg.trans hi)).1
    have hρj_pos := (hρ_reg j (hI₀_reg.trans hj)).1
    have hψi_lt := hψ_lt_ρ i hi
    have hψj_lt := hψ_lt_ρ j hj
    have hmax_lt : 3 * max (ψ (u i)) (ρ (u j)) < 1 / 2 := by
      have hi1 : ψ (u i) < r₀ / 32 := hψi_lt.trans (hi_rho i (hI₀_rho.trans hi))
      have hj1 : ρ (u j) < r₀ / 32 := hi_rho j (hI₀_rho.trans hj)
      have hm1 : max (ψ (u i)) (ρ (u j)) < r₀ / 32 := max_lt hi1 hj1
      linarith
    have hbound := disjoint_balls_pairwise_inter_bound hm (F₁ := F i) (F₂ := F j)
      (hψ_pos i) hρj_pos (hψ_pos j) hψj_lt.le (hF_spec j hj).1 hmax_lt
    rw [← hw_eq j hj] at hbound
    change (torusMeasure m).real (A_set i ∩ A_set j) ≤
      (3 : ℝ) ^ m * ((F i).card : ℝ) * (2 * max (ψ (u i)) (ρ (u j))) ^ m * w j at hbound
    refine hbound.trans ?_
    rcases le_total (ρ (u j)) (ψ (u i)) with hle | hle
    · rw [max_eq_left hle]
      have hcard_ψ : ((F i).card : ℝ) * (2 * ψ (u i)) ^ m ≤ (2 * r₀) ^ m * w i := by
        have heq1 : ((F i).card : ℝ) * (2 * ψ (u i)) ^ m = (torusMeasure m).real (A_set i) := by
          rw [hA_real_eq i hi, hw_eq i hi, mul_assoc ((F i).card : ℝ), ← mul_pow]
          congr 2; field_simp [hρi_pos.ne']
        rw [heq1]; exact hA_ub i hi
      calc (3 : ℝ) ^ m * ((F i).card : ℝ) * (2 * ψ (u i)) ^ m * w j
          = (3 : ℝ) ^ m * (((F i).card : ℝ) * (2 * ψ (u i)) ^ m) * w j := by ring
        _ ≤ (3 : ℝ) ^ m * ((2 * r₀) ^ m * w i) * w j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcard_ψ (by positivity)) (hw_nonneg j)
        _ = (3 : ℝ) ^ m * (2 * r₀) ^ m * (w i * w j) := by ring
        _ ≤ (3 : ℝ) ^ m * (2 * r₀) ^ m * (w i * w j + q_lam ^ (j - i) * w j) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [mul_nonneg (pow_nonneg hq_lam_nn (j - i)) (hw_nonneg j)]
    · rw [max_eq_right hle]
      have hdecay := rpow_decay_of_isURegular hlam_pos.le hρ_reg (hI₀_reg.trans hi) hij.le
      have hpow_decay : (2 * ρ (u j)) ^ m ≤ q_lam ^ (j - i) * (2 * ρ (u i)) ^ m := by
        calc (2 * ρ (u j)) ^ m
            ≤ (2 * (lam ^ (j - i) * ρ (u i))) ^ m := by gcongr
          _ = (lam ^ m) ^ (j - i) * (2 * ρ (u i)) ^ m := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm (j - i) m, pow_mul]; ring
          _ = q_lam ^ (j - i) * (2 * ρ (u i)) ^ m := rfl
      have hcard_ρ : ((F i).card : ℝ) * (2 * ρ (u j)) ^ m ≤
          q_lam ^ (j - i) * (2 * r₀) ^ m := by
        calc ((F i).card : ℝ) * (2 * ρ (u j)) ^ m
            ≤ ((F i).card : ℝ) * (q_lam ^ (j - i) * (2 * ρ (u i)) ^ m) :=
              mul_le_mul_of_nonneg_left hpow_decay (Nat.cast_nonneg _)
          _ = q_lam ^ (j - i) * (((F i).card : ℝ) * (2 * ρ (u i)) ^ m) := by ring
          _ ≤ q_lam ^ (j - i) * (2 * r₀) ^ m :=
              mul_le_mul_of_nonneg_left (hF_spec i hi).2.2.2 (pow_nonneg hq_lam_nn _)
      calc (3 : ℝ) ^ m * ((F i).card : ℝ) * (2 * ρ (u j)) ^ m * w j
          = (3 : ℝ) ^ m * (((F i).card : ℝ) * (2 * ρ (u j)) ^ m) * w j := by ring
        _ ≤ (3 : ℝ) ^ m * (q_lam ^ (j - i) * (2 * r₀) ^ m) * w j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcard_ρ (by positivity)) (hw_nonneg j)
        _ = (3 : ℝ) ^ m * (2 * r₀) ^ m * (q_lam ^ (j - i) * w j) := by ring
        _ ≤ (3 : ℝ) ^ m * (2 * r₀) ^ m * (w i * w j + q_lam ^ (j - i) * w j) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [mul_nonneg (hw_nonneg i) (hw_nonneg j)]
  have hsum_unbounded : ∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ i ∈ Finset.Ico I₀ (I₀ + N), w i := by
    intro B
    have hnot_part : ¬Summable (fun k : ℕ ↦ w (I₀ + k)) := by
      intro hs
      have hs' : Summable (fun k : ℕ ↦ (ψ (u (k + I₀)) / ρ (u (k + I₀))) ^ m) :=
        hs.congr fun k ↦ by rw [Nat.add_comm k I₀]; exact hw_eq (I₀ + k) (Nat.le_add_right I₀ k)
      exact hnot_sum ((summable_nat_add_iff I₀).mp hs')
    have hnot_bdd : ¬BddAbove (Set.range fun N : ℕ ↦ ∑ k ∈ Finset.range N, w (I₀ + k)) := by
      rintro ⟨B_ub, hB_ub⟩
      exact hnot_part (summable_of_sum_range_le (fun k ↦ hw_nonneg _) fun n ↦ hB_ub ⟨n, rfl⟩)
    rw [not_bddAbove_iff] at hnot_bdd
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hnot_bdd B
    refine ⟨N, ?_⟩
    have hshift : ∑ i ∈ Finset.Ico I₀ (I₀ + N), w i = ∑ k ∈ Finset.range N, w (I₀ + k) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp
    rw [hshift]; exact hN.le
  let C_geom : ℝ := 1 + 2 * (1 - q_lam)⁻¹
  have hC_geom_pos : 0 < C_geom := by
    dsimp only [C_geom]
    have : 0 < 1 - q_lam := sub_pos.mpr hq_lam_lt
    positivity
  obtain ⟨N, hN_ge⟩ := hsum_unbounded C_geom
  let I_N : Finset ℕ := Finset.Ico I₀ (I₀ + N)
  let S_N : ℝ := ∑ i ∈ I_N, w i
  have hSN_ge : C_geom ≤ S_N := hN_ge
  have hSN_pos : 0 < S_N := hC_geom_pos.trans_le hSN_ge
  have hI_N_ge : ∀ i ∈ I_N, I₀ ≤ i := fun i hi ↦ (Finset.mem_Ico.mp hi).1
  have hdouble_bound :
      ∑ i ∈ I_N, ∑ j ∈ I_N, (torusMeasure m).real (A_set i ∩ A_set j) ≤
        (3 : ℝ) ^ m * (2 * r₀) ^ m * (C_geom * S_N + 2 * S_N ^ 2) := by
    let term : ℕ → ℕ → ℝ := fun i j ↦
      (if i = j then w i else 0) +
      (if i < j then w i * w j + q_lam ^ (j - i) * w j else 0) +
      (if j < i then w j * w i + q_lam ^ (i - j) * w i else 0)
    have hpt : ∀ i ∈ I_N, ∀ j ∈ I_N,
        (torusMeasure m).real (A_set i ∩ A_set j) ≤ (3 : ℝ) ^ m * (2 * r₀) ^ m * term i j := by
      intro i hi j hj
      have h3r_nn : 0 ≤ (3 : ℝ) ^ m * (2 * r₀) ^ m :=
        mul_nonneg (pow_nonneg (by norm_num) m) (pow_nonneg (by linarith) m)
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h1 := hA_inter_lt (hI_N_ge i hi) hij
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ h3r_nn)
        simp only [term, hij.ne, ↓reduceIte, hij, lt_asymm hij]
        linarith
      · rw [inter_self]
        have h1 := hA_ub i (hI_N_ge i hi)
        have h3pow : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        calc (torusMeasure m).real (A_set i)
            ≤ (2 * r₀) ^ m * w i := h1
          _ ≤ (3 : ℝ) ^ m * ((2 * r₀) ^ m * w i) :=
              le_mul_of_one_le_left (mul_nonneg (by positivity) (hw_nonneg i)) h3pow
          _ = (3 : ℝ) ^ m * (2 * r₀) ^ m * term i i := by
              simp only [term, ↓reduceIte, lt_irrefl i]
              ring
      · rw [inter_comm]
        have h1 := hA_inter_lt (hI_N_ge j hj) hji
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ h3r_nn)
        simp only [term, ne_of_gt hji, ↓reduceIte, lt_asymm hji, hji]
        linarith
    have hsum_diag : ∑ i ∈ I_N, ∑ j ∈ I_N, (if i = j then w i else 0) = S_N := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [Finset.sum_ite_eq, hi]
    have hsum_prod_lt :
        ∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then w i * w j else 0) ≤ S_N ^ 2 := by
      calc ∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then w i * w j else 0)
          ≤ ∑ i ∈ I_N, ∑ j ∈ I_N, w i * w j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hw_nonneg i) (hw_nonneg j)
        _ = S_N ^ 2 := by rw [← Finset.sum_mul_sum, sq]
    have hsum_geom_lt :
        ∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then q_lam ^ (j - i) * w j else 0) ≤
          (1 - q_lam)⁻¹ * S_N := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ I_N, ∑ i ∈ I_N, (if i < j then q_lam ^ (j - i) * w j else 0)
          = ∑ j ∈ I_N, w j * ∑ i ∈ I_N.filter (· < j), q_lam ^ (j - i) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ ≤ ∑ j ∈ I_N, w j * (1 - q_lam)⁻¹ := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg j)
            have hinj : Set.InjOn (fun i : ℕ ↦ j - i) (I_N.filter (· < j)) := by
              intro a ha b hb hab
              dsimp only at hab
              have ha' : a < j := (Finset.mem_filter.mp ha).2
              have hb' : b < j := (Finset.mem_filter.mp hb).2
              omega
            calc ∑ i ∈ I_N.filter (· < j), q_lam ^ (j - i)
                = ∑ d ∈ (I_N.filter (· < j)).image (fun i ↦ j - i), q_lam ^ d :=
                  (Finset.sum_image hinj).symm
              _ ≤ ∑' d : ℕ, q_lam ^ d :=
                  (summable_geometric_of_lt_one hq_lam_nn hq_lam_lt).sum_le_tsum _
                    fun d _ ↦ pow_nonneg hq_lam_nn d
              _ = (1 - q_lam)⁻¹ := tsum_geometric_of_lt_one hq_lam_nn hq_lam_lt
        _ = (1 - q_lam)⁻¹ * S_N := by rw [← Finset.sum_mul, mul_comm]
    have hsum_sym_lt :
        ∑ i ∈ I_N, ∑ j ∈ I_N, (if j < i then w j * w i + q_lam ^ (i - j) * w i else 0) =
          ∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then w i * w j + q_lam ^ (j - i) * w j else 0) := by
      rw [Finset.sum_comm]
    have hsum_term : ∑ i ∈ I_N, ∑ j ∈ I_N, term i j ≤ C_geom * S_N + 2 * S_N ^ 2 := by
      have hsplit : ∑ i ∈ I_N, ∑ j ∈ I_N, term i j =
          (∑ i ∈ I_N, ∑ j ∈ I_N, (if i = j then w i else 0)) +
          2 * (∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then w i * w j else 0)) +
          2 * (∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then q_lam ^ (j - i) * w j else 0)) := by
        dsimp only [term]
        simp_rw [Finset.sum_add_distrib]
        rw [hsum_sym_lt]
        have hsplit2 :
            ∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then w i * w j + q_lam ^ (j - i) * w j else 0) =
              (∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then w i * w j else 0)) +
              (∑ i ∈ I_N, ∑ j ∈ I_N, (if i < j then q_lam ^ (j - i) * w j else 0)) := by
          simp_rw [ite_add_zero, Finset.sum_add_distrib]
        rw [hsplit2]
        ring
      rw [hsplit, hsum_diag]
      dsimp only [C_geom]
      linarith
    calc ∑ i ∈ I_N, ∑ j ∈ I_N, (torusMeasure m).real (A_set i ∩ A_set j)
        ≤ ∑ i ∈ I_N, ∑ j ∈ I_N, (3 : ℝ) ^ m * (2 * r₀) ^ m * term i j :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpt i hi j hj
      _ = (3 : ℝ) ^ m * (2 * r₀) ^ m * ∑ i ∈ I_N, ∑ j ∈ I_N, term i j := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (3 : ℝ) ^ m * (2 * r₀) ^ m * (C_geom * S_N + 2 * S_N ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_term (by positivity)
  have hce := chung_erdos_finset_lower_bound (torusMeasure m) I_N A_set (fun i _ ↦ hA_meas i)
  have hnum_lb : (c₁ * (r₀ / 2) ^ m * S_N) ^ 2 ≤
      (∑ i ∈ I_N, (torusMeasure m).real (A_set i)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc c₁ * (r₀ / 2) ^ m * S_N
        = ∑ i ∈ I_N, c₁ * (r₀ / 2) ^ m * w i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ I_N, (torusMeasure m).real (A_set i) :=
          Finset.sum_le_sum fun i hi ↦ hA_lb i (hI_N_ge i hi)
  have hunion_sub : (⋃ i ∈ I_N, A_set i) ⊆
      (⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i) ∩ Metric.ball x₀ r₀ :=
    iUnion₂_subset fun i hi ↦ hA_sub_tail i (hI_N_ge i hi)
  have hunion_le : (torusMeasure m).real (⋃ i ∈ I_N, A_set i) ≤
      (torusMeasure m).real
        ((⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i) ∩ Metric.ball x₀ r₀) :=
    measureReal_mono hunion_sub
  have hden_le : (3 : ℝ) ^ m * (2 * r₀) ^ m * (C_geom * S_N + 2 * S_N ^ 2) ≤
      (3 : ℝ) ^ m * (2 * r₀) ^ m * (3 * S_N ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hCS : C_geom * S_N ≤ S_N ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hSN_ge hSN_pos.le
    linarith
  have hcomb : (c₁ * (r₀ / 2) ^ m * S_N) ^ 2 ≤
      (torusMeasure m).real
        ((⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i) ∩ Metric.ball x₀ r₀) *
        ((3 : ℝ) ^ m * (2 * r₀) ^ m * (3 * S_N ^ 2)) := by
    calc (c₁ * (r₀ / 2) ^ m * S_N) ^ 2
        ≤ (∑ i ∈ I_N, (torusMeasure m).real (A_set i)) ^ 2 := hnum_lb
      _ ≤ (torusMeasure m).real (⋃ i ∈ I_N, A_set i) *
            ∑ i ∈ I_N, ∑ j ∈ I_N, (torusMeasure m).real (A_set i ∩ A_set j) := hce
      _ ≤ (torusMeasure m).real
            ((⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i) ∩ Metric.ball x₀ r₀) *
            ((3 : ℝ) ^ m * (2 * r₀) ^ m * (3 * S_N ^ 2)) :=
          mul_le_mul hunion_le (hdouble_bound.trans hden_le)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
            measureReal_nonneg
  have hball_vol : (torusMeasure m).real (Metric.ball x₀ r₀) = (2 * r₀) ^ m := by
    rw [measureReal_def, torusMeasure_ball x₀ hr₀ (by linarith),
      ENNReal.toReal_ofReal (by positivity)]
  have hden_pos : 0 < (3 : ℝ) ^ m * (2 * r₀) ^ m * (3 * S_N ^ 2) := by positivity
  rw [hball_vol, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (48 : ℝ) ^ m)]
  have halg : (hub.2.2.2.choose * (5 : ℝ)⁻¹ ^ m) ^ 2 * (2 * r₀) ^ m *
      ((3 : ℝ) ^ m * (2 * r₀) ^ m * (3 * S_N ^ 2)) =
      (3 * (48 : ℝ) ^ m) * (c₁ * (r₀ / 2) ^ m * S_N) ^ 2 := by
    dsimp only [c₁, κ]
    have h48m : (3 : ℝ) ^ m * (4 : ℝ) ^ m * (4 : ℝ) ^ m = (48 : ℝ) ^ m := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have h48 : (3 : ℝ) ^ m * (2 * r₀) ^ m * (2 * r₀) ^ m =
        (48 : ℝ) ^ m * ((r₀ / 2) ^ m) ^ 2 := by
      have h2r : 2 * r₀ = 4 * (r₀ / 2) := by ring
      rw [h2r, mul_pow]
      calc (3 : ℝ) ^ m * ((4 : ℝ) ^ m * (r₀ / 2) ^ m) * ((4 : ℝ) ^ m * (r₀ / 2) ^ m)
          = ((3 : ℝ) ^ m * (4 : ℝ) ^ m * (4 : ℝ) ^ m) * ((r₀ / 2) ^ m) ^ 2 := by ring
        _ = (48 : ℝ) ^ m * ((r₀ / 2) ^ m) ^ 2 := by rw [h48m]
    calc (hub.2.2.2.choose * (5 : ℝ)⁻¹ ^ m) ^ 2 * (2 * r₀) ^ m *
            ((3 : ℝ) ^ m * (2 * r₀) ^ m * (3 * S_N ^ 2))
        = 3 * (hub.2.2.2.choose * (5 : ℝ)⁻¹ ^ m) ^ 2 * S_N ^ 2 *
            ((3 : ℝ) ^ m * (2 * r₀) ^ m * (2 * r₀) ^ m) := by ring
      _ = 3 * (hub.2.2.2.choose * (5 : ℝ)⁻¹ ^ m) ^ 2 * S_N ^ 2 *
            ((48 : ℝ) ^ m * ((r₀ / 2) ^ m) ^ 2) := by rw [h48]
      _ = (3 * (48 : ℝ) ^ m) * (hub.2.2.2.choose * (5 : ℝ)⁻¹ ^ m * (r₀ / 2) ^ m * S_N) ^ 2 := by
          ring
  refine le_of_mul_le_mul_right ?_ hden_pos
  rw [halg]
  calc (3 * (48 : ℝ) ^ m) * (c₁ * (r₀ / 2) ^ m * S_N) ^ 2
      ≤ (3 * (48 : ℝ) ^ m) *
          ((torusMeasure m).real
            ((⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i) ∩ Metric.ball x₀ r₀) *
            ((3 : ℝ) ^ m * (2 * r₀) ^ m * (3 * S_N ^ 2))) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (torusMeasure m).real
          ((⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i) ∩ Metric.ball x₀ r₀) *
          (3 * (48 : ℝ) ^ m) * ((3 : ℝ) ^ m * (2 * r₀) ^ m * (3 * S_N ^ 2)) := by ring

end DivergenceHelpers

/-- **Full torus Haar measure of `ψ`-approximable points under series divergence**:
if `(A, l, u)` is locally ubiquitous on `(ℝ ⧸ ℤ)ᵐ` relative to `u`-regular `ρ`, `ψ` is a
nonnegative decreasing weight, and `∑_{i=0}^∞ (ψ(u_i) / ρ(u_i))^m = ∞`, then
`torusPsiApproximableSet A ψ` has full torus Haar measure `1`. -/
theorem torusMeasure_torusPsiApproximableSet_eq_one_of_not_summable
    {m n : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsNonnegDecreasingWeight ψ) {l u : ℕ → ℕ}
    (hub : IsLocallyUbiquitous A ρ l u) (hreg : IsURegular ρ u)
    (hnot_sum : ¬Summable (fun i : ℕ ↦ (ψ (u i) / ρ (u i)) ^ m)) :
    torusMeasure m (torusPsiApproximableSet A ψ) = 1 := by
  by_cases hlim : ∃ c > 0, ∃ᶠ i in atTop, c ≤ (ψ (u i) / ρ (u i)) ^ m
  · exact torusMeasure_torusPsiApproximableSet_eq_one_of_limSup_pos hm A hψ hub hreg hlim
  · let E_tail : ℕ → Set (UnitAddTorus (Fin m)) := fun M ↦
      ⋃ i ≥ M, dyadicAnnulusBallUnion A ψ l u i
    have hE_tail_meas : ∀ M : ℕ, MeasurableSet (E_tail M) := fun M ↦
      MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_dyadicAnnulusBallUnion_div A ψ l u i
    have hκ : 0 < hub.2.2.2.choose := hub.2.2.2.choose_spec.1
    let c_dens : ℝ := (hub.2.2.2.choose * (5 : ℝ)⁻¹ ^ m) ^ 2 / (3 * (48 : ℝ) ^ m)
    have hc_dens_pos : 0 < c_dens := by dsimp only [c_dens]; positivity
    have hE_tail_one : ∀ M : ℕ, torusMeasure m (E_tail M) = 1 := fun M ↦
      measure_eq_one_of_forall_pos_density_measureReal (by simp)
        (isLocallyDoublingOn_torusMeasure_div m) (hE_tail_meas M).nullMeasurableSet
        hc_dens_pos fun x₀ _ ↦ ⟨1 / 5, by norm_num, fun r₀ hr₀ hr₀5 ↦
          chung_erdos_ball_density_lower_bound hm A hψ hub hreg hnot_sum hlim M x₀ hr₀
            (hr₀5.trans_lt (by norm_num))⟩
    have hlimsup_one :
        torusMeasure m (Filter.limsup (dyadicAnnulusBallUnion A ψ l u) atTop) = 1 := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
      have hcompl_null : torusMeasure m (⋃ M : ℕ, (E_tail M)ᶜ) = 0 :=
        measure_iUnion_null fun M ↦ by
          rw [measure_compl (hE_tail_meas M) (measure_ne_top _ _), hE_tail_one M,
            measure_univ, tsub_self]
      have hsum := measure_add_measure_compl (MeasurableSet.iInter hE_tail_meas)
        (μ := torusMeasure m)
      rw [compl_iInter, hcompl_null, add_zero, measure_univ] at hsum
      exact hsum
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      (hlimsup_one ▸
        measure_mono (limsup_dyadicAnnulusBallUnion_subset_torusPsiApproximableSet A ψ hub.2.2.1))

/-- **BDV06 local ubiquity theorem**:
if `(A, l, u)` is locally ubiquitous on `(ℝ ⧸ ℤ)ᵐ` relative to `u`-regular `ρ` and
`ψ : ℝ → ℝ` is a decreasing positive weight with `0 ≤ s ≤ m`, then
`μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)` whenever
`∑_{i=0}^∞ ψ(u_i)^s / ρ(u_i)^m = ∞`. -/
theorem bdv_local_ubiquity_full_measure_of_not_summable {m n : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsDecreasingWeight ψ) {l u : ℕ → ℕ}
    (hub : IsLocallyUbiquitous A ρ l u) (hreg : IsURegular ρ u)
    {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hnot_sum : ¬Summable (fun i : ℕ ↦ (ψ (u i)) ^ s / (ρ (u i)) ^ m)) :
    μH[s] (psiApproximableSet A ψ) = μH[s] (Set.Icc (0 : Fin m → ℝ) 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have ⟨hρ_tend, hlu, hl_tend, κ, hκ, hball_ub⟩ := hub
  have ⟨_, _, _, I_reg, hρ_reg⟩ := hreg
  have hρu_tend : Tendsto (fun i ↦ ρ (u i)) atTop (𝓝 0) :=
    hρ_tend.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i ↦ (hlu i).le) hl_tend))
  have hu_pos : ∀ i, 0 < (u i : ℝ) := fun i ↦ Nat.cast_pos.mpr (by have := hlu i; omega)
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · exact bdv_local_ubiquity_full_measure hm A hψ hub hreg le_rfl hsm (Or.inl rfl)
  · by_cases hlim : ∃ c > 0, ∃ᶠ i in atTop, c ≤ (ψ (u i)) ^ s / (ρ (u i)) ^ m
    · exact bdv_local_ubiquity_full_measure hm A hψ hub hreg hs0 hsm (Or.inr hlim)
    · rcases eq_or_lt_of_le hsm with rfl | hs_lt_m
      · have hnot_sum_m : ¬Summable (fun i : ℕ ↦ (ψ (u i) / ρ (u i)) ^ m) := by
          refine fun hs ↦ hnot_sum (hs.congr fun i ↦ ?_)
          rw [div_pow, Real.rpow_natCast]
        have hH_one : μH[(m : ℝ)] (torusPsiApproximableSet A ψ) = 1 :=
          hausdorffMeasure_eq_one_of_torusMeasure_eq_one
            (by
              have heq : torusPsiApproximableSet A ψ =
                  ⋂ N : ℕ, ⋃ q ∈ {q : Fin n → ℤ | N ≤ ‖q‖},
                    Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) (ψ ‖q‖) := by
                ext x
                simp only [torusPsiApproximableSet_def, mem_ofPred_eq, mem_iInter, mem_iUnion,
                  exists_prop, Metric.mem_ball]
                refine ⟨fun hinf N ↦ ?_, fun hall ↦ ?_⟩
                · let box : Finset (Fin n → ℤ) :=
                    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
                  obtain ⟨q, hq_lt, hq_not_box⟩ := (hinf.sdiff (Finset.finite_toSet box)).nonempty
                  refine ⟨q, ?_, by rw [dist_comm]; exact hq_lt⟩
                  by_contra! hlt_N
                  apply hq_not_box
                  simp only [box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
                  intro j
                  rw [← abs_le]
                  have hj : ‖q j‖ ≤ (N : ℝ) := (norm_le_pi_norm q j).trans hlt_N.le
                  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast] at hj
                  exact_mod_cast hj
                · by_contra hfin
                  rw [Set.not_infinite] at hfin
                  let B : ℝ := hfin.toFinset.sup'
                    (by
                      obtain ⟨q, _, hq⟩ := hall 0
                      exact ⟨q, hfin.mem_toFinset.mpr (by rw [mem_ofPred_eq, dist_comm]; exact hq)⟩)
                    fun q ↦ ‖q‖
                  obtain ⟨N, hN⟩ := exists_nat_gt B
                  obtain ⟨q, hqN, hq_lt⟩ := hall N
                  have hle : ‖q‖ ≤ B := Finset.le_sup' (fun q : Fin n → ℤ ↦ ‖q‖)
                    (hfin.mem_toFinset.mpr (by rw [mem_ofPred_eq, dist_comm]; exact hq_lt))
                  linarith
              rw [heq]
              exact MeasurableSet.iInter fun _ ↦ MeasurableSet.biUnion (Set.to_countable _)
                fun _ _ ↦ Metric.isOpen_ball.measurableSet)
            (torusMeasure_torusPsiApproximableSet_eq_one_of_not_summable hm A
              hψ.toIsNonnegDecreasingWeight hub hreg hnot_sum_m)
        rw [hausdorffMeasure_psiApproximableSet_eq_torus_of_dim A ψ,
          hausdorffMeasure_Icc_eq_one m, hH_one]
      · have htop_of_pos : ∀ {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
            (S : Set X), (0 : ℝ≥0∞) < μH[(m : ℝ)] S → μH[s] S = ⊤ := fun S hm_pos ↦
          (MeasureTheory.Measure.hausdorffMeasure_zero_or_top hs_lt_m S).resolve_left hm_pos.ne'
        let ψ_tilde : ℝ → ℝ := fun r ↦ (ψ r) ^ (s / (m : ℝ))
        have hsm_pos : 0 < s / (m : ℝ) := div_pos hs_pos hmR
        have hψ_tilde : IsDecreasingWeight ψ_tilde := by
          refine ⟨fun a ha b hb hab ↦ ?_, fun r hr ↦ ?_⟩
          · exact Real.rpow_le_rpow (hψ.2 b hb).le (hψ.1 ha hb hab) hsm_pos.le
          · exact Real.rpow_pos_of_pos (hψ.2 r hr) _
        have hnot_sum_tilde : ¬Summable (fun i : ℕ ↦ (ψ_tilde (u i) / ρ (u i)) ^ m) := by
          refine fun hs ↦ hnot_sum (hs.congr fun i ↦ ?_)
          dsimp only [ψ_tilde]
          have hψ_nn : 0 ≤ ψ (u i) := (hψ.2 (u i) (hu_pos i)).le
          rw [div_pow, ← Real.rpow_natCast ((ψ (u i)) ^ (s / (m : ℝ))) m,
            ← Real.rpow_mul hψ_nn, div_mul_cancel₀ s hmR.ne']
        have htorus_tilde_set : torusMeasure m (torusPsiApproximableSet A ψ_tilde) = 1 :=
          torusMeasure_torusPsiApproximableSet_eq_one_of_not_summable hm A
            hψ_tilde.toIsNonnegDecreasingWeight hub hreg hnot_sum_tilde
        have hn_pos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · obtain ⟨i₀, hi₀⟩ := hball_ub (0 : UnitAddTorus (Fin m)) (by norm_num : (0 : ℝ) < 1 / 4)
            have hpos_m : 0 < κ * (torusMeasure m).real
                (Metric.ball (0 : UnitAddTorus (Fin m)) (1 / 4)) := by
              rw [measureReal_def, torusMeasure_ball 0 (by norm_num) (by norm_num),
                ENNReal.toReal_ofReal (by positivity)]; positivity
            have hemp : dyadicAnnulusUbiquityUnion A ρ l u i₀ = ∅ := by
              ext y; simp only [mem_dyadicAnnulusUbiquityUnion_iff, Set.mem_empty_iff_false,
                iff_false, not_exists, not_and]
              intro q hql _; rw [Subsingleton.eq_zero q, norm_zero] at hql
              linarith [Nat.cast_nonneg (α := ℝ) (l i₀)]
            have hle := hi₀ i₀ le_rfl; rw [hemp, inter_empty, measureReal_empty] at hle; linarith
          · exact hn_pos
        have hev_lt1 : ∀ᶠ i in atTop, (ψ (u i)) ^ s / (ρ (u i)) ^ m < 1 := by
          have hnot_freq : ¬(∃ᶠ i in atTop, (1 : ℝ) ≤ (ψ (u i)) ^ s / (ρ (u i)) ^ m) :=
            fun hf ↦ hlim ⟨1, zero_lt_one, hf⟩
          rw [not_frequently] at hnot_freq
          exact hnot_freq.mono fun _ hi ↦ not_le.mp hi
        obtain ⟨I_lt, hI_lt⟩ := eventually_atTop.mp hev_lt1
        have htend : Tendsto (fun k : ℕ ↦ ψ ((k : ℝ) + 1)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨i_rho, hi_rho⟩ := eventually_atTop.mp
            (hρu_tend.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε (s / (m : ℝ)))))
          let i₀ : ℕ := max (max I_reg I_lt) i_rho
          have hρ_i₀ : ρ (u i₀) < ε ^ (s / (m : ℝ)) := hi_rho i₀ (le_max_right _ _)
          have hρ_i₀_pos : 0 < ρ (u i₀) :=
            (hρ_reg i₀ (le_trans (le_max_left _ _) (le_max_left _ _))).1
          have hlt_i₀ : (ψ (u i₀)) ^ s / (ρ (u i₀)) ^ m < 1 :=
            hI_lt i₀ (le_trans (le_max_right _ _) (le_max_left _ _))
          have hψ_pow_lt : (ψ (u i₀)) ^ s < (ρ (u i₀)) ^ m :=
            (div_lt_one (pow_pos hρ_i₀_pos m)).mp hlt_i₀
          have hψ_i₀_lt : ψ (u i₀) < ε := by
            have h1 : ((ψ (u i₀)) ^ s) ^ s⁻¹ < ((ρ (u i₀)) ^ m) ^ s⁻¹ :=
              Real.rpow_lt_rpow (Real.rpow_nonneg (hψ.2 _ (hu_pos i₀)).le s)
                hψ_pow_lt (inv_pos.mpr hs_pos)
            rw [Real.rpow_rpow_inv (hψ.2 _ (hu_pos i₀)).le hs_pos.ne',
              ← Real.rpow_natCast (ρ (u i₀)) m, ← Real.rpow_mul hρ_i₀_pos.le,
              ← div_eq_mul_inv] at h1
            have h2 : (ρ (u i₀)) ^ ((m : ℝ) / s) < (ε ^ (s / (m : ℝ))) ^ ((m : ℝ) / s) :=
              Real.rpow_lt_rpow hρ_i₀_pos.le hρ_i₀ (div_pos hmR hs_pos)
            rw [← Real.rpow_mul hε.le, div_mul_div_cancel₀ hmR.ne',
              div_self hs_pos.ne', Real.rpow_one] at h2
            exact h1.trans h2
          refine ⟨u i₀, fun k hk ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_pos (hψ.2 _ (by positivity))]
          have hle : (u i₀ : ℝ) ≤ (k : ℝ) + 1 := by
            have : u i₀ ≤ k + 1 := by omega
            exact_mod_cast this
          exact (hψ.1 (hu_pos i₀) ((hu_pos i₀).trans_le hle) hle).trans_lt hψ_i₀_lt
        exact hausdorffMeasure_psiApproximableSet_eq_of_torusMeasure_rpow_eq_one hm hn_pos A
          hψ hs_pos hs_lt_m htend htorus_tilde_set

/-- Torus-measure form of the BDV06 local ubiquity theorem:
`μH[s] (torusPsiApproximableSet A ψ) = μH[s] (Set.univ : Set (UnitAddTorus (Fin m)))`. -/
theorem bdv_local_ubiquity_torus_full_measure_of_not_summable {m n : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {ψ ρ : ℝ → ℝ}
    (hψ : IsDecreasingWeight ψ) {l u : ℕ → ℕ}
    (hub : IsLocallyUbiquitous A ρ l u) (hreg : IsURegular ρ u)
    {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hnot_sum : ¬Summable (fun i : ℕ ↦ (ψ (u i)) ^ s / (ρ (u i)) ^ m)) :
    μH[s] (torusPsiApproximableSet A ψ) =
      μH[s] (Set.univ : Set (UnitAddTorus (Fin m))) := by
  have hfull := bdv_local_ubiquity_full_measure_of_not_summable hm A hψ hub hreg hs0 hsm hnot_sum
  rcases hsm.eq_or_lt with rfl | hlt
  · rw [← hausdorffMeasure_psiApproximableSet_eq_torus_of_dim A ψ, hfull,
      hausdorffMeasure_Icc_eq_torus le_rfl]
  · have hIcc_top : μH[s] (Set.Icc (0 : Fin m → ℝ) 1) = ⊤ :=
      (Measure.hausdorffMeasure_zero_or_top hlt _).resolve_left
        (by rw [hausdorffMeasure_Icc_eq_one]; exact one_ne_zero)
    have htor_top : μH[s] (torusPsiApproximableSet A ψ) = ⊤ := by
      by_contra hne
      have hfin : (2 : ℝ≥0∞) ^ m * μH[s] (torusPsiApproximableSet A ψ) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hne
      exact hfin (top_unique ((hfull.trans hIcc_top) ▸
        hausdorffMeasure_psiApproximableSet_le_two_pow_mul A ψ hs0))
    rw [htor_top, ← hausdorffMeasure_Icc_eq_torus hsm, hIcc_top]

end

end Papers.arxiv_2306_00847
