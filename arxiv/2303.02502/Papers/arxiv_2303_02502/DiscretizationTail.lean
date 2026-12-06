module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.DiscretizationTailKernels
public import Papers.arxiv_2303_02502.DiscretizationTailShell
public import Papers.arxiv_2303_02502.DiscretizationTailSummation

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exterior Tail Quadrature Estimates

Combines exterior shell bounds (`DiscretizationTailShell`), lattice annulus summation
(`DiscretizationTailSummation`), and cube-decomposition/kernel-difference estimates
(`DiscretizationTailKernels`) to establish sharp repaired tail quadrature bounds for both
`discreteTailSumInt` and `discreteTailSumMid` on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms, without logarithmic loss at the critical
threshold `p = 2 / (1 - s)`.

## Main declarations

* `abs_tilingTailIntegral_sub_discreteTailSumInt_le`: repaired Lemma 4.2 under global
  Lipschitz regularity (`LipschitzWith L_φ φ`) without logarithmic losses.
* `abs_discreteTailSumInt_sub_discreteTailSumMid_le`: `|I_2|` comparison between
  `discreteTailSumInt` and `discreteTailSumMid`.
* `abs_tilingTailIntegral_sub_discreteTailSumMid_le`: repaired Lemma 4.3 under global
  Lipschitz regularity (`LipschitzWith L_φ φ`) without logarithmic losses.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Lemma 4.2 (lines 1214–1257) and Lemma 4.3 (lines 1259–1294).

## Formalization notes

* Lemma 4.2 and Lemma 4.3 omit the global Lipschitz hypothesis required when
  `p ≥ 2 / (1 - s)` (`not_estT1_without_global_lipschitz`), and the `O(h r^{p - 1 - s p})` shell
  rate in Lemma 4.2 for `1 < p < 2` requires non-vanishing gradient
  (`not_tailIntegral_sub_tilingTailIntegral_without_noncrit`). Avoiding the spurious `log(1 / r)`
  loss at `p = 2 / (1 - s)` requires cube symmetrization on `gridCube h 0` when `2 ≤ p`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

section TailQuadratureBounds

variable {d : ℕ}

private theorem volume_coord_eq_const_zero_tquad (i : Fin d) (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | y i = c} = 0 := by
  let S : Set (Fin d → ℝ) := Set.pi Set.univ fun j ↦ if j = i then ({c} : Set ℝ) else Set.univ
  have hmeas : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact measurableSet_singleton c; exact MeasurableSet.univ]
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹' S = {y | y i = c} := by
    ext y; simp only [S, mem_preimage, mem_univ_pi, mem_ofPred_eq]
    exact ⟨fun h ↦ by simpa using h i, fun h j ↦ by split_ifs with hj <;> simp [hj, h]⟩
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem neg_preimage_gridCube_zero_ae_eq_tquad (h : ℝ) :
    ((fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' gridCube h 0) =ᵐ[volume] gridCube h 0 := by
  rw [ae_eq_set]; constructor
  · refine measure_mono_null (t := ⋃ i : Fin d, {y | y i = h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero_tquad i _)
    rcases hy with ⟨hA, hB⟩; simp only [mem_preimage, mem_gridCube_iff,
      Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add, PiLp.neg_apply] at hA hB
    push Not at hB; obtain ⟨i, hi⟩ := hB; have hiA := hA i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith) (hi (by linarith))⟩
  · refine measure_mono_null (t := ⋃ i : Fin d, {y | y i = -(h / 2)}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero_tquad i _)
    rcases hy with ⟨hB, hA⟩; simp only [mem_preimage, mem_gridCube_iff,
      Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add, PiLp.neg_apply] at hA hB
    push Not at hA; obtain ⟨i, hi⟩ := hA; have hiB := hB i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith [hi (by linarith)]) (by linarith [hiB.1])⟩

private theorem setIntegral_gridCube_zero_eq_symm_tquad (h : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : IntegrableOn g (gridCube h 0) volume) :
    ∫ z in gridCube h 0, g z = (1 / 2) * ∫ z in gridCube h 0, (g z + g (-z)) := by
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ -z) volume volume :=
    Measure.measurePreserving_neg volume
  have hae := neg_preimage_gridCube_zero_ae_eq_tquad (d := d) h
  have hg_neg : IntegrableOn (fun z ↦ g (-z)) (gridCube h 0) volume :=
    ((hmp.integrableOn_comp_preimage (MeasurableEquiv.neg _).measurableEmbedding).mpr
      hg).congr_set_ae hae.symm
  have heq : ∫ z in gridCube h 0, g (-z) = ∫ z in gridCube h 0, g z := by
    rw [← setIntegral_congr_set hae,
      hmp.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding]
  rw [integral_add hg hg_neg, heq]; ring

/-- Splits an exterior lattice sum over `gridPoint h α ∉ ball 0 r` into an inner annulus
`r ≤ ‖gridPoint h α‖ < R_in` and an outer tail `R_in ≤ ‖gridPoint h α‖`. -/
theorem split_exterior_tsum_le {h r R_in : ℝ} {g g_in g_out : (Fin d → ℤ) → ℝ}
    (hg_nn : ∀ α, 0 ≤ g α) (h_in : ∀ α, r ≤ ‖gridPoint h α‖ → ‖gridPoint h α‖ < R_in → g α ≤ g_in α)
    (h_out : ∀ α, r ≤ ‖gridPoint h α‖ → R_in ≤ ‖gridPoint h α‖ → g α ≤ g_out α)
    (hsum_in : Summable fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦
      g_in α.1)
    (hsum_out : Summable fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦ g_out α.1)
    (hg_in_nn : ∀ α, 0 ≤ g_in α) (hg_out_nn : ∀ α, 0 ≤ g_out α) :
    Summable (fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦ g α.1) ∧
      (∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r}, g α.1) ≤
        (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in}, g_in α.1) +
          (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, g_out α.1) := by
  let A := {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r}
  have hr_mem : ∀ α : A, r ≤ ‖gridPoint h α.1‖ := fun α ↦ by
    have := α.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
  let s₁ : Set A := {α : A | ‖gridPoint h α.1‖ < R_in}
  let s₂ : Set A := {α : A | R_in ≤ ‖gridPoint h α.1‖}
  let f₁ : A → ℝ := fun α ↦ if ‖gridPoint h α.1‖ < R_in then g_in α.1 else 0
  let f₂ : A → ℝ := fun α ↦ if R_in ≤ ‖gridPoint h α.1‖ then g_out α.1 else 0
  let emb₁ : ↑s₁ → {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} :=
    fun α ↦ ⟨α.1.1, hr_mem α.1, α.2⟩
  have hinj₁ : Function.Injective emb₁ := fun _ _ heq ↦ Subtype.ext (Subtype.ext
    (congrArg (fun z : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦ z.1) heq))
  let emb₂ : ↑s₂ → {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} := fun α ↦ ⟨α.1.1, α.2⟩
  have hinj₂ : Function.Injective emb₂ := fun _ _ heq ↦ Subtype.ext (Subtype.ext
    (congrArg (fun z : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦ z.1) heq))
  have hf₁_eq : f₁ = s₁.indicator (fun α : A ↦ g_in α.1) := by
    ext α; simp [f₁, s₁, Set.indicator_apply]
  have hf₂_eq : f₂ = s₂.indicator (fun α : A ↦ g_out α.1) := by
    ext α; simp [f₂, s₂, Set.indicator_apply]
  have hsum_f₁ : Summable f₁ := by
    rw [hf₁_eq, ← summable_subtype_iff_indicator]
    exact hsum_in.comp_injective hinj₁
  have hsum_f₂ : Summable f₂ := by
    rw [hf₂_eq, ← summable_subtype_iff_indicator]
    exact hsum_out.comp_injective hinj₂
  have hbd : ∀ α : A, g α.1 ≤ f₁ α + f₂ α := fun α ↦ by
    dsimp [f₁, f₂]
    by_cases hlt : ‖gridPoint h α.1‖ < R_in
    · have hge : ¬ R_in ≤ ‖gridPoint h α.1‖ := not_le.mpr hlt
      simp only [hlt, hge, ↓reduceIte, add_zero]
      exact h_in α.1 (hr_mem α) hlt
    · have hge : R_in ≤ ‖gridPoint h α.1‖ := not_lt.mp hlt
      simp only [hlt, hge, ↓reduceIte, zero_add]
      exact h_out α.1 (hr_mem α) hge
  have hsum_g : Summable (fun α : A ↦ g α.1) :=
    Summable.of_nonneg_of_le (fun α ↦ hg_nn α.1) hbd (hsum_f₁.add hsum_f₂)
  have htsum_f₁ : (∑' α : A, f₁ α) ≤
      ∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in}, g_in α.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := s₁)
      (by rw [hf₁_eq]; exact Set.support_indicator_subset)]
    have hcongr : (∑' α : ↑s₁, f₁ α.1) = ∑' α : ↑s₁, g_in (emb₁ α).1 :=
      tsum_congr fun α ↦ by
        have hlt : ‖gridPoint h α.1.1‖ < R_in := α.2
        simp [f₁, emb₁, hlt]
    rw [hcongr]
    exact (hsum_in.comp_injective hinj₁).tsum_le_tsum_of_inj emb₁ hinj₁
      (fun _ _ ↦ hg_in_nn _) (fun _ ↦ le_rfl) hsum_in
  have htsum_f₂ : (∑' α : A, f₂ α) ≤
      ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, g_out α.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := s₂)
      (by rw [hf₂_eq]; exact Set.support_indicator_subset)]
    have hcongr : (∑' α : ↑s₂, f₂ α.1) = ∑' α : ↑s₂, g_out (emb₂ α).1 :=
      tsum_congr fun α ↦ by
        have hge : R_in ≤ ‖gridPoint h α.1.1‖ := α.2
        simp [f₂, emb₂, hge]
    rw [hcongr]
    exact (hsum_out.comp_injective hinj₂).tsum_le_tsum_of_inj emb₂ hinj₂
      (fun _ _ ↦ hg_out_nn _) (fun _ ↦ le_rfl) hsum_out
  exact ⟨hsum_g, (hsum_g.tsum_le_tsum hbd (hsum_f₁.add hsum_f₂)).trans
    ((hsum_f₁.tsum_add hsum_f₂).le.trans (add_le_add htsum_f₁ htsum_f₂))⟩

private theorem inner_cube_bounds_tail {x₀ x : EuclideanSpace ℝ (Fin d)} {R r h : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hx : x ∈ Metric.ball x₀ (R / 2)) (hh0 : 0 < h) (hh_le : h ≤ r / 4)
    {α : Fin d → ℤ} (hα_lo : r ≤ ‖gridPoint h α‖)
    (hα_hi : ‖gridPoint h α‖ < R / (2 * (1 + Real.sqrt d / 2)))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ gridCube (d := d) h 0) :
    ‖gridPoint h α + z‖ ≤ (1 + Real.sqrt d / 2) * ‖gridPoint h α‖ ∧
      |φ (x + gridPoint h α) - φ x| ≤ (iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1) *
        ‖gridPoint h α‖ ∧
      |φ (x + gridPoint h α + z) - φ x| ≤
        (iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1) * (1 + Real.sqrt d / 2) *
          ‖gridPoint h α‖ ∧
      |φ (x + gridPoint h α + z) - φ (x + gridPoint h α)| ≤
        (iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1) * ((Real.sqrt d / 2) * h) ∧
      |φ (x + gridPoint h α - z) - φ (x + gridPoint h α)| ≤
        (iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1) * ((Real.sqrt d / 2) * h) ∧
      |(φ (x + gridPoint h α + z) - φ (x + gridPoint h α)) +
        (φ (x + gridPoint h α - z) - φ (x + gridPoint h α))| ≤
        (iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ + 1) * (((d : ℝ) / 4) * h ^ 2) := by
  let κ : ℝ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hα_pos : 0 < ‖gridPoint h α‖ := lt_of_lt_of_le (by linarith) hα_lo
  have hκ_prod : κ * ‖gridPoint h α‖ < R / 2 :=
    (mul_lt_mul_of_pos_left hα_hi hκ_pos).trans_eq (by dsimp [κ]; field_simp [hκ_pos.ne'])
  have hz_le : ‖z‖ ≤ (Real.sqrt d / 2) * h := by
    simpa using norm_sub_gridPoint_le_of_mem_gridCube (α := 0) hz
  have hz_sq : ‖z‖ ^ 2 ≤ ((d : ℝ) / 4) * h ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg z) hz_le 2).trans_eq
      (by rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
  have hz_y : ‖z‖ ≤ (Real.sqrt d / 2) * ‖gridPoint h α‖ :=
    hz_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hadd_le : ‖gridPoint h α + z‖ ≤ κ * ‖gridPoint h α‖ :=
    (norm_add_le _ _).trans (by dsimp [κ]; linarith)
  have hsub_le : ‖gridPoint h α - z‖ ≤ κ * ‖gridPoint h α‖ :=
    (norm_sub_le _ _).trans (by dsimp [κ]; linarith)
  have hx_lt : ‖x - x₀‖ < R / 2 := mem_ball_iff_norm.mp hx
  have hR2_pos : 0 < R / 2 := (norm_nonneg (x - x₀)).trans_lt hx_lt
  have hx_mem : x ∈ Metric.ball x₀ R := mem_ball_iff_norm.mpr (by linarith)
  have hw_mem : x + gridPoint h α ∈ Metric.ball x₀ R := by
    rw [mem_ball_iff_norm, show x + gridPoint h α - x₀ = (x - x₀) + gridPoint h α by abel]
    have h1κ : (1 : ℝ) ≤ κ := le_add_of_nonneg_right (by positivity)
    exact (norm_add_le _ _).trans_lt (by nlinarith [hα_pos, h1κ, hκ_prod])
  have hw_pos : x + gridPoint h α + z ∈ Metric.ball x₀ R := by
    rw [mem_ball_iff_norm, show x + gridPoint h α + z - x₀ = (x - x₀) + (gridPoint h α + z) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hw_neg : x + gridPoint h α - z ∈ Metric.ball x₀ R := by
    rw [mem_ball_iff_norm, show x + gridPoint h α - z - x₀ = (x - x₀) + (gridPoint h α - z) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hM₁_nn : 0 ≤ iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1 :=
    add_nonneg (iteratedFDerivSupNorm_nonneg _ _ _) zero_le_one
  have hM₂_nn : 0 ≤ iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ + 1 :=
    add_nonneg (iteratedFDerivSupNorm_nonneg _ _ _) zero_le_one
  have hφ1 := hφ.of_le (by norm_num : 1 ≤ 2)
  refine ⟨hadd_le, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hw_mem hx_mem
    rw [add_sub_cancel_left] at h1
    exact h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) le_rfl (norm_nonneg _) hM₁_nn)
  · have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hw_pos hx_mem
    rw [show x + gridPoint h α + z - x = gridPoint h α + z by abel] at h1
    exact (h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hadd_le (norm_nonneg _)
      hM₁_nn)).trans_eq (by dsimp [κ]; ring)
  · have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hw_pos hw_mem
    rw [add_sub_cancel_left] at h1
    exact h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz_le (norm_nonneg _) hM₁_nn)
  · have h1 := abs_sub_le_iteratedFDerivSupNorm_one hφ1 hw_neg hw_mem
    rw [sub_sub_cancel_left, norm_neg] at h1
    exact h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz_le (norm_nonneg _) hM₁_nn)
  · rw [show (φ (x + gridPoint h α + z) - φ (x + gridPoint h α)) +
        (φ (x + gridPoint h α - z) - φ (x + gridPoint h α)) =
        φ (x + gridPoint h α + z) + φ (x + gridPoint h α - z) - 2 * φ (x + gridPoint h α) by ring]
    exact (abs_symm_second_diff_le_of_mem_ball hφ hw_mem hw_pos hw_neg).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz_sq (sq_nonneg _) hM₂_nn)

private theorem sum_inner_rpow_r_div_four_one_le (hd : 1 ≤ d) {R ν : ℝ} (hR0 : 0 < R)
    (hR1 : R < 1) :
    let R_in := R / (2 * (1 + Real.sqrt d / 2))
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < 1 → 0 < h → h ≤ r / 4 →
      h ^ 2 * (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          h ^ d * ‖gridPoint h α.1‖ ^ (ν - 1 - d)) ≤
        C * (if 0 ≤ ν then h else h * r ^ ν) := by
  intro R_in
  let κ : ℝ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv1_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
      measure_ball_lt_top.ne
  let β : ℝ := ν - 1 - d
  let K_sum : ℝ := max ((2 : ℝ) ^ β) (κ ^ (-β)) *
    ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1))
  have hKsum_pos : 0 < K_sum := by
    have : 0 < max ((2 : ℝ) ^ β) (κ ^ (-β)) :=
      lt_max_of_lt_left (Real.rpow_pos_of_pos zero_lt_two _)
    dsimp [K_sum]; positivity
  obtain ⟨C_int, hCint_pos, hint_rad⟩ := integral_rpow_sub_one_r_div_four_one_le (ν - 1)
  refine ⟨K_sum * C_int, mul_pos hKsum_pos hCint_pos, fun {r h} hr0 hr1 hh0 hh_le ↦ ?_⟩
  by_cases hrRin : r < R_in
  · have hRin_r : ∀ α : Fin d → ℤ, r ≤ ‖gridPoint h α‖ → ‖gridPoint h α‖ < R_in →
        ∀ y ∈ gridCube h α, ‖y‖ < 1 := fun α hlo hhi y hy ↦ by
      rcases eq_or_ne α 0 with rfl | hα_ne
      · have : (0 : ℝ) < ‖gridPoint h 0‖ := hr0.trans_le hlo
        simp at this
      · have h1 := norm_le_mul_norm_gridPoint_of_mem_gridCube hh0.le hα_ne hy
        have h2 : κ * ‖gridPoint h α‖ < R / 2 := (mul_lt_mul_of_pos_left hhi hκ_pos).trans_eq
          (by dsimp [R_in, κ]; field_simp [hκ_pos.ne'])
        exact h1.trans_lt (h2.trans (by linarith))
    have htsum := tsum_norm_gridPoint_rpow_inner_le hd hr0 hr1 hh0 hRin_r (β := β)
    have hrad_eq : (d : ℝ) - 1 + β = (ν - 1) - 1 := by dsimp [β]; ring
    rw [hrad_eq] at htsum
    have hstep1 := mul_le_mul_of_nonneg_left htsum (sq_nonneg h)
    have hrad := hint_rad hr0 hr1 hh0 hh_le
    rw [show (ν - 1) + 1 = ν by ring] at hrad
    calc h ^ 2 * (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
            h ^ d * ‖gridPoint h α.1‖ ^ β)
        ≤ K_sum * (h ^ 2 * ∫ t in (r / 4)..1, t ^ ((ν - 1) - 1)) := by
          refine hstep1.trans_eq ?_; dsimp [K_sum, κ]; ring
      _ ≤ K_sum * (C_int * (if 0 ≤ ν then h else h * r ^ ν)) :=
          mul_le_mul_of_nonneg_left hrad hKsum_pos.le
      _ = (K_sum * C_int) * (if 0 ≤ ν then h else h * r ^ ν) := by ring
  · have : IsEmpty {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} :=
      ⟨fun α ↦ hrRin (α.2.1.trans_lt α.2.2)⟩
    rw [tsum_empty, mul_zero]; split_ifs <;> positivity

private theorem sum_inner_rpow_neg_dsp_le (hd : 1 ≤ d) {s p R : ℝ} (hs₀ : 0 < s) (hp : 0 < p)
    (hR0 : 0 < R) (hR1 : R < 1) :
    let R_in := R / (2 * (1 + Real.sqrt d / 2))
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < 1 → 0 < h →
      (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p))) ≤ C * r ^ (-s * p) := by
  intro R_in
  let κ : ℝ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv1_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
      measure_ball_lt_top.ne
  let β : ℝ := -((d : ℝ) + s * p)
  let K_sum : ℝ := max ((2 : ℝ) ^ β) (κ ^ (-β)) *
    ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1))
  have hKsum_pos : 0 < K_sum := by
    have : 0 < max ((2 : ℝ) ^ β) (κ ^ (-β)) :=
      lt_max_of_lt_left (Real.rpow_pos_of_pos zero_lt_two _)
    dsimp [K_sum]; positivity
  have hsp_pos : 0 < s * p := mul_pos hs₀ hp
  refine ⟨K_sum * (4 ^ (s * p) / (s * p)), by positivity, fun {r h} hr0 hr1 hh0 ↦ ?_⟩
  by_cases hrRin : r < R_in
  · have hRin_r : ∀ α : Fin d → ℤ, r ≤ ‖gridPoint h α‖ → ‖gridPoint h α‖ < R_in →
        ∀ y ∈ gridCube h α, ‖y‖ < 1 := fun α hlo hhi y hy ↦ by
      rcases eq_or_ne α 0 with rfl | hα_ne
      · have : (0 : ℝ) < ‖gridPoint h 0‖ := hr0.trans_le hlo
        simp at this
      · have h1 := norm_le_mul_norm_gridPoint_of_mem_gridCube hh0.le hα_ne hy
        have h2 : κ * ‖gridPoint h α‖ < R / 2 := (mul_lt_mul_of_pos_left hhi hκ_pos).trans_eq
          (by dsimp [R_in, κ]; field_simp [hκ_pos.ne'])
        exact h1.trans_lt (h2.trans (by linarith))
    have htsum := tsum_norm_gridPoint_rpow_inner_le hd hr0 hr1 hh0 hRin_r (β := β)
    have hrad_eq : (d : ℝ) - 1 + β = -s * p - 1 := by dsimp [β]; ring
    rw [hrad_eq] at htsum
    have h0_not : (0 : ℝ) ∉ Set.uIcc (r / 4) 1 := fun h0 ↦ by
      rw [Set.uIcc_of_le (by linarith : r / 4 ≤ 1)] at h0; linarith [h0.1]
    have hint_eval :
        ∫ t in (r / 4)..1, t ^ (-s * p - 1) = (1 - (r / 4) ^ (-s * p)) / (-s * p) := by
      have h1 := integral_rpow (a := r / 4) (b := 1) (r := -s * p - 1)
        (Or.inr ⟨by linarith, h0_not⟩)
      simpa [sub_add_cancel] using h1
    have hint_le :
        ∫ t in (r / 4)..1, t ^ (-s * p - 1) ≤ (4 ^ (s * p) / (s * p)) * r ^ (-s * p) := by
      rw [hint_eval, show (1 - (r / 4) ^ (-s * p)) / (-s * p) =
        ((r / 4) ^ (-s * p) - 1) / (s * p) by field_simp [hsp_pos.ne']; ring]
      refine (div_le_div_of_nonneg_right (sub_le_self ((r / 4) ^ (-s * p)) zero_le_one)
        hsp_pos.le).trans_eq ?_
      have hpow4 : (r / 4) ^ (-s * p) = 4 ^ (s * p) * r ^ (-s * p) := by
        rw [div_eq_mul_inv, Real.mul_rpow hr0.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), show -(-s * p) = s * p by ring, mul_comm]
      rw [hpow4]; ring
    calc (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
            h ^ d * ‖gridPoint h α.1‖ ^ β)
        ≤ K_sum * ∫ t in (r / 4)..1, t ^ (-s * p - 1) := htsum
      _ ≤ K_sum * ((4 ^ (s * p) / (s * p)) * r ^ (-s * p)) :=
          mul_le_mul_of_nonneg_left hint_le hKsum_pos.le
      _ = (K_sum * (4 ^ (s * p) / (s * p))) * r ^ (-s * p) := by ring
  · have : IsEmpty {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} :=
      ⟨fun α ↦ hrRin (α.2.1.trans_lt α.2.2)⟩
    rw [tsum_empty]; positivity

private theorem taylor_rem_ge2_bound {p : ℝ} (hp2 : 2 ≤ p) :
    ∃ C_tay : ℝ, 0 ≤ C_tay ∧
      (3 < p → ∀ a b : ℝ,
        |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
          ((p - 1) * (p - 2) / 2) * (|a| + |b|) ^ (p - 3) * b ^ 2) ∧
      (p ≤ 3 → ∀ a b : ℝ,
        |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
          C_tay * |b| ^ (p - 1)) := by
  by_cases hp3 : p ≤ 3
  · obtain ⟨C_t, hCt_pos, ht⟩ := abs_pLaplaceVec_firstTaylor_le_of_two_le_three hp2 hp3
    exact ⟨C_t, hCt_pos.le, fun hgt ↦ absurd hgt (not_lt.mpr hp3), fun _ ↦ ht⟩
  · have hp3' : 3 < p := not_le.mp hp3
    exact ⟨0, le_rfl, fun _ ↦ abs_pLaplaceVec_firstTaylor_le_of_three_lt hp3',
      fun hle ↦ absurd hle (not_le.mpr hp3')⟩

private theorem inner_cube_pt_ge2_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s) (hp2 : 2 ≤ p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume) :
    let R_in := R / (2 * (1 + Real.sqrt d / 2))
    ∃ K_q K_r : ℝ, 0 < K_q ∧ 0 ≤ K_r ∧
      ∀ {r h : ℝ}, 0 < r → 0 < h → h ≤ r / 4 →
        ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
          ∀ {α : Fin d → ℤ}, r ≤ ‖gridPoint h α‖ → ‖gridPoint h α‖ < R_in →
            |∫ y in gridCube h α, (pLaplaceVec p (φ (x + y) - φ x) -
                pLaplaceVec p (φ (x + gridPoint h α) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| ≤
              K_q * h ^ 2 * (h ^ d * ‖gridPoint h α‖ ^ (p - 3 - s * p - d)) +
                K_r * h ^ (p - 1) * (h ^ d * ‖gridPoint h α‖ ^ (-((d : ℝ) + s * p))) := by
  intro R_in
  let κ : ℝ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hRin_lt1 : R_in < 1 :=
    (div_le_self hR0.le (by linarith [Real.sqrt_nonneg d])).trans_lt hR1
  let M₁ : ℝ := iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1
  let M₂ : ℝ := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ + 1
  have hM₁_pos : 0 < M₁ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hM₂_pos : 0 < M₂ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let q : ℝ := (d : ℝ) + s * p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  let C_q : ℝ := q * 2 ^ (q + 1) * (Real.sqrt d / 2)
  have hCq_nn : 0 ≤ C_q := by dsimp [C_q]; positivity
  let K_B : ℝ := (p - 1) * (M₁ * κ) ^ (p - 2) * M₁ * (Real.sqrt d / 2) * C_q
  let K_L : ℝ := (1 / 2) * (p - 1) * M₁ ^ (p - 2) * M₂ * ((d : ℝ) / 4)
  have hp1 : 1 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  obtain ⟨C_tay, hCtay_nn, htay3, htay23⟩ := taylor_rem_ge2_bound hp2
  let K_A1 : ℝ := (1 / 2) * (p - 1) * (p - 2) * (M₁ * κ) ^ (p - 3) * M₁ ^ 2 * ((d : ℝ) / 4)
  let K_A2 : ℝ := C_tay * (M₁ * (Real.sqrt d / 2)) ^ (p - 1)
  have hKA1_nn : 0 ≤ K_A1 := by
    have : 0 ≤ p - 2 := by linarith
    dsimp [K_A1]; positivity
  have hKA2_nn : 0 ≤ K_A2 := by dsimp [K_A2]; positivity
  have hKB_nn : 0 ≤ K_B := by dsimp [K_B]; positivity
  have hKL_pos : 0 < K_L := by dsimp [K_L]; positivity
  refine ⟨K_L + K_A1 + K_B, if 3 < p then 0 else K_A2, by positivity,
    by split_ifs <;> positivity, fun {r h} hr0 hh0 hh_le {x} hx {α} hα_lo hα_hi ↦ ?_⟩
  set yα := gridPoint h α
  have hyα_pos : 0 < ‖yα‖ := hr0.trans_le hα_lo
  have hyα_lt1 : ‖yα‖ < 1 := hα_hi.trans hRin_lt1
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [yα, h0] at hyα_pos
  have hfin0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h 0) < ⊤ := by
    rw [volume_gridCube hh0.le]; exact ENNReal.ofReal_lt_top
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    pLaplaceVec p (φ (x + yα + z) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)
  have hg₁_meas : AEStronglyMeasurable g₁ volume := by
    have h1 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ φ ((x + yα) + z)) volume :=
      hφ_meas.comp_measurePreserving (measurePreserving_add_left volume (x + yα))
    have h1' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (x + yα + z)) volume :=
      h1.congr (ae_of_all _ fun z ↦ by simp [add_assoc])
    exact ((continuous_pLaplaceVec hp1).comp_aestronglyMeasurable
      (h1'.sub aestronglyMeasurable_const)).sub aestronglyMeasurable_const
  have hg₁_bd : ∀ z ∈ gridCube (d := d) h 0,
      |g₁ z| ≤ (p - 1) * (M₁ * κ) ^ (p - 2) * (M₁ * (Real.sqrt d / 2) * h) *
        ‖yα‖ ^ (p - 2) := fun z hz ↦ by
    obtain ⟨_, ha_le, hyz_le, hb_le, _, _⟩ :=
      inner_cube_bounds_tail hφ hx hh0 hh_le hα_lo hα_hi hz
    have h1κ : (1 : ℝ) ≤ κ := by dsimp [κ]; linarith [Real.sqrt_nonneg d]
    have ha_le' : |φ (x + yα) - φ x| ≤ M₁ * κ * ‖yα‖ := by
      calc |φ (x + yα) - φ x| ≤ M₁ * ‖yα‖ := ha_le
        _ = M₁ * 1 * ‖yα‖ := by ring
        _ ≤ M₁ * κ * ‖yα‖ := by gcongr
    have hmax : max |φ (x + yα + z) - φ x| |φ (x + yα) - φ x| ≤ M₁ * κ * ‖yα‖ :=
      max_le (hyz_le.trans_eq (by ring)) ha_le'
    have hsub : |(φ (x + yα + z) - φ x) - (φ (x + yα) - φ x)| ≤ M₁ * (Real.sqrt d / 2) * h := by
      simpa [sub_sub_sub_cancel_right, mul_assoc] using hb_le
    have hrp : (max |φ (x + yα + z) - φ x| |φ (x + yα) - φ x|) ^ (p - 2) ≤
        (M₁ * κ) ^ (p - 2) * ‖yα‖ ^ (p - 2) :=
      (Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) hmax (by linarith)).trans_eq
        (Real.mul_rpow (by positivity) hyα_pos.le)
    calc |g₁ z|
        ≤ (p - 1) * (max |φ (x + yα + z) - φ x| |φ (x + yα) - φ x|) ^ (p - 2) *
            |(φ (x + yα + z) - φ x) - (φ (x + yα) - φ x)| :=
          abs_pLaplaceVec_sub_le_of_two_le hp2 _ _
      _ ≤ (p - 1) * ((M₁ * κ) ^ (p - 2) * ‖yα‖ ^ (p - 2)) * (M₁ * (Real.sqrt d / 2) * h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp (by linarith)) hsub (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hg₁_int : IntegrableOn g₁ (gridCube h 0) volume :=
    Measure.integrableOn_of_bounded hfin0.ne hg₁_meas
      (M := (p - 1) * (M₁ * κ) ^ (p - 2) * (M₁ * (Real.sqrt d / 2) * h) * ‖yα‖ ^ (p - 2))
      (ae_restrict_of_forall_mem (measurableSet_gridCube h 0) fun z hz ↦ by
        rw [Real.norm_eq_abs]; exact hg₁_bd z hz)
  have hk_meas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖yα + z‖ ^ q)⁻¹ - (‖yα‖ ^ q)⁻¹)
      (volume.restrict (gridCube h 0)) :=
    (((measurable_norm.comp (measurable_const.add measurable_id)).pow_const q).inv.sub
      measurable_const).aestronglyMeasurable
  have hk_bd : ∀ z ∈ gridCube (d := d) h 0,
      ‖(‖yα + z‖ ^ q)⁻¹ - (‖yα‖ ^ q)⁻¹‖ ≤ C_q * h * ‖yα‖ ^ (-(q + 1)) := fun z hz ↦ by
    rw [Real.norm_eq_abs]; exact abs_inv_norm_rpow_sub_le hq0 hh0 hα_ne hz
  have hker_int : IntegrableOn
      (fun z ↦ g₁ z * ((‖yα + z‖ ^ q)⁻¹ - (‖yα‖ ^ q)⁻¹)) (gridCube h 0) volume :=
    (hg₁_int.bdd_mul hk_meas
      (ae_restrict_of_forall_mem (measurableSet_gridCube h 0) hk_bd)).congr
      (ae_of_all _ fun z ↦ mul_comm _ _)
  have hconst_int : IntegrableOn (fun z ↦ g₁ z * (‖yα‖ ^ q)⁻¹) (gridCube h 0) volume :=
    hg₁_int.mul_const _
  have htermB : |∫ z in gridCube h 0, g₁ z * ((‖yα + z‖ ^ q)⁻¹ - (‖yα‖ ^ q)⁻¹)| ≤
      K_B * h ^ 2 * (h ^ d * ‖yα‖ ^ (p - 3 - s * p - d)) := by
    have hpt : ∀ z ∈ gridCube (d := d) h 0,
        ‖g₁ z * ((‖yα + z‖ ^ q)⁻¹ - (‖yα‖ ^ q)⁻¹)‖ ≤
          K_B * h ^ 2 * ‖yα‖ ^ (p - 3 - s * p - d) := fun z hz ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      have h1 := hg₁_bd z hz
      have h2 := hk_bd z hz
      have hpow : ‖yα‖ ^ (p - 2) * ‖yα‖ ^ (-(q + 1)) = ‖yα‖ ^ (p - 3 - s * p - d) := by
        rw [← Real.rpow_add hyα_pos]; congr 1; dsimp [q]; ring
      calc |g₁ z| * ‖(‖yα + z‖ ^ q)⁻¹ - (‖yα‖ ^ q)⁻¹‖
          ≤ ((p - 1) * (M₁ * κ) ^ (p - 2) * (M₁ * (Real.sqrt d / 2) * h) * ‖yα‖ ^ (p - 2)) *
              (C_q * h * ‖yα‖ ^ (-(q + 1))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = K_B * h ^ 2 * (‖yα‖ ^ (p - 2) * ‖yα‖ ^ (-(q + 1))) := by dsimp [K_B]; ring
        _ = K_B * h ^ 2 * ‖yα‖ ^ (p - 3 - s * p - d) := by rw [hpow]
    have hnorm := norm_setIntegral_le_of_norm_le_const hfin0 hpt
    rwa [Real.norm_eq_abs, volume_real_gridCube hh0.le 0,
      show K_B * h ^ 2 * ‖yα‖ ^ (p - 3 - s * p - d) * h ^ d =
        K_B * h ^ 2 * (h ^ d * ‖yα‖ ^ (p - 3 - s * p - d)) by ring] at hnorm
  have hyα_23 : ‖yα‖ ^ (p - 2) ≤ ‖yα‖ ^ (p - 3) :=
    Real.rpow_le_rpow_of_exponent_ge hyα_pos hyα_lt1.le (by linarith)
  have hsymm_eq : ∫ z in gridCube h 0, g₁ z * (‖yα‖ ^ q)⁻¹ =
      ((1 / 2) * (‖yα‖ ^ q)⁻¹) * ∫ z in gridCube h 0, (g₁ z + g₁ (-z)) := by
    rw [integral_mul_const, setIntegral_gridCube_zero_eq_symm_tquad h g₁ hg₁_int]; ring
  have htermA : |∫ z in gridCube h 0, g₁ z * (‖yα‖ ^ q)⁻¹| ≤
      (K_L + K_A1) * h ^ 2 * (h ^ d * ‖yα‖ ^ (p - 3 - s * p - d)) +
        (if 3 < p then 0 else K_A2) * h ^ (p - 1) * (h ^ d * ‖yα‖ ^ (-q)) := by
    have hsymm_pt : ∀ z ∈ gridCube (d := d) h 0,
        |g₁ z + g₁ (-z)| ≤
          2 * (K_L + K_A1) * h ^ 2 * ‖yα‖ ^ (p - 3) +
            2 * (if 3 < p then 0 else K_A2) * h ^ (p - 1) := fun z hz ↦ by
      obtain ⟨_, ha_le, _, hb₁_le, hb₂_le, hsum_b⟩ :=
        inner_cube_bounds_tail hφ hx hh0 hh_le hα_lo hα_hi hz
      set a := φ (x + yα) - φ x
      set b₁ := φ (x + yα + z) - φ (x + yα)
      set b₂ := φ (x + yα - z) - φ (x + yα)
      have ha_pow : |a| ^ (p - 2) ≤ M₁ ^ (p - 2) * ‖yα‖ ^ (p - 3) :=
        ((Real.rpow_le_rpow (abs_nonneg a) ha_le (by linarith)).trans_eq
          (Real.mul_rpow hM₁_pos.le hyα_pos.le)).trans
          (mul_le_mul_of_nonneg_left hyα_23 (by positivity))
      have hlin_bd : |(p - 1) * |a| ^ (p - 2) * (b₁ + b₂)| ≤ 2 * K_L * h ^ 2 * ‖yα‖ ^ (p - 3) := by
        rw [abs_mul, abs_mul, abs_of_pos hp1_pos,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left ha_pow hp1_pos.le) hsum_b (abs_nonneg _)
          (by positivity)).trans_eq (by dsimp [K_L]; ring)
      have hid : g₁ z + g₁ (-z) = (p - 1) * |a| ^ (p - 2) * (b₁ + b₂) +
          ((pLaplaceVec p (a + b₁) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b₁) +
           (pLaplaceVec p (a + b₂) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b₂)) := by
        dsimp [g₁, a, b₁, b₂]
        rw [show x + yα + -z = x + yα - z by abel_nf]
        ring
      rw [hid]
      by_cases hp3 : 3 < p
      · simp only [hp3, ↓reduceIte, mul_zero]
        have hp3_nn : 0 ≤ p - 3 := by linarith
        have hrem : ∀ b : ℝ, |b| ≤ M₁ * ((Real.sqrt d / 2) * h) →
            |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
              K_A1 * h ^ 2 * ‖yα‖ ^ (p - 3) := fun b hb ↦ by
          have hh_y : h ≤ ‖yα‖ := (hh_le.trans (div_le_self hr0.le (by norm_num))).trans hα_lo
          have hab : |a| + |b| ≤ M₁ * κ * ‖yα‖ := by
            calc |a| + |b| ≤ M₁ * ‖yα‖ + M₁ * ((Real.sqrt d / 2) * h) := add_le_add ha_le hb
              _ ≤ M₁ * ‖yα‖ + M₁ * ((Real.sqrt d / 2) * ‖yα‖) := by gcongr
              _ = M₁ * κ * ‖yα‖ := by dsimp [κ]; ring
          have hMk_nn : 0 ≤ M₁ * κ := mul_nonneg hM₁_pos.le hκ_pos.le
          have hab_pow : (|a| + |b|) ^ (p - 3) ≤ (M₁ * κ) ^ (p - 3) * ‖yα‖ ^ (p - 3) :=
            (Real.rpow_le_rpow (add_nonneg (abs_nonneg a) (abs_nonneg b)) hab hp3_nn).trans_eq
              (Real.mul_rpow hMk_nn hyα_pos.le)
          have hb_sq : b ^ 2 ≤ M₁ ^ 2 * ((d : ℝ) / 4) * h ^ 2 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg b) hb 2).trans_eq
              (by rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
          have hc_nn : 0 ≤ (p - 1) * (p - 2) / 2 :=
            div_nonneg (mul_nonneg hp1_pos.le (by linarith)) zero_le_two
          have hc_prod_nn :
              0 ≤ (p - 1) * (p - 2) / 2 * ((M₁ * κ) ^ (p - 3) * ‖yα‖ ^ (p - 3)) :=
            mul_nonneg hc_nn
              (mul_nonneg (Real.rpow_nonneg hMk_nn _) (Real.rpow_nonneg hyα_pos.le _))
          exact (htay3 hp3 a b).trans
            ((mul_le_mul (mul_le_mul_of_nonneg_left hab_pow hc_nn) hb_sq
              (sq_nonneg b) hc_prod_nn).trans_eq (by dsimp [K_A1]; ring))
        exact (abs_add_le _ _).trans ((add_le_add hlin_bd ((abs_add_le _ _).trans
          (add_le_add (hrem b₁ hb₁_le) (hrem b₂ hb₂_le)))).trans_eq (by ring))
      · have hp3_le : p ≤ 3 := not_lt.mp hp3
        simp only [hp3, ↓reduceIte]
        have hrem : ∀ b : ℝ, |b| ≤ M₁ * ((Real.sqrt d / 2) * h) →
            |pLaplaceVec p (a + b) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b| ≤
              K_A2 * h ^ (p - 1) := fun b hb ↦ by
          have hb' : |b| ≤ (M₁ * (Real.sqrt d / 2)) * h := hb.trans_eq (by ring)
          have h1 := (Real.rpow_le_rpow (abs_nonneg b) hb' hp1_pos.le).trans_eq
            (Real.mul_rpow (mul_nonneg hM₁_pos.le (div_nonneg (Real.sqrt_nonneg d) zero_le_two))
              hh0.le)
          exact (htay23 hp3_le a b).trans ((mul_le_mul_of_nonneg_left h1 hCtay_nn).trans_eq
            (by dsimp [K_A2]; ring))
        have h1 : |(pLaplaceVec p (a + b₁) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b₁) +
            (pLaplaceVec p (a + b₂) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * b₂)| ≤
            2 * K_A2 * h ^ (p - 1) :=
          (abs_add_le _ _).trans ((add_le_add (hrem b₁ hb₁_le) (hrem b₂ hb₂_le)).trans_eq
            (by ring))
        have hlin_le2 : 2 * K_L * h ^ 2 * ‖yα‖ ^ (p - 3) ≤
            2 * (K_L + K_A1) * h ^ 2 * ‖yα‖ ^ (p - 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hKA1_nn) zero_le_two)
              (sq_nonneg h))
            (Real.rpow_nonneg hyα_pos.le _)
        exact (abs_add_le _ _).trans (add_le_add (hlin_bd.trans hlin_le2) h1)
    have hpt_symm : ∀ z ∈ gridCube (d := d) h 0,
        ‖g₁ z + g₁ (-z)‖ ≤
          2 * (K_L + K_A1) * h ^ 2 * ‖yα‖ ^ (p - 3) +
            2 * (if 3 < p then 0 else K_A2) * h ^ (p - 1) := fun z hz ↦ by
      rw [Real.norm_eq_abs]; exact (hsymm_pt z hz).trans_eq (by ring)
    have hnorm := norm_setIntegral_le_of_norm_le_const hfin0 hpt_symm
    rw [Real.norm_eq_abs, volume_real_gridCube hh0.le 0] at hnorm
    have hpow : (‖yα‖ ^ q)⁻¹ * ‖yα‖ ^ (p - 3) = ‖yα‖ ^ (p - 3 - s * p - d) := by
      rw [← Real.rpow_neg hyα_pos.le, ← Real.rpow_add hyα_pos]; congr 1; dsimp [q]; ring
    have hq_inv : (‖yα‖ ^ q)⁻¹ = ‖yα‖ ^ (-q) := (Real.rpow_neg hyα_pos.le q).symm
    rw [hsymm_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (‖yα‖ ^ q)⁻¹)]
    calc (1 / 2) * (‖yα‖ ^ q)⁻¹ * |∫ z in gridCube h 0, (g₁ z + g₁ (-z))|
        ≤ (1 / 2) * (‖yα‖ ^ q)⁻¹ *
            ((2 * (K_L + K_A1) * h ^ 2 * ‖yα‖ ^ (p - 3) +
              2 * (if 3 < p then 0 else K_A2) * h ^ (p - 1)) * h ^ d) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (K_L + K_A1) * h ^ 2 * (h ^ d * ((‖yα‖ ^ q)⁻¹ * ‖yα‖ ^ (p - 3))) +
            (if 3 < p then 0 else K_A2) * h ^ (p - 1) * (h ^ d * (‖yα‖ ^ q)⁻¹) := by ring
      _ = (K_L + K_A1) * h ^ 2 * (h ^ d * ‖yα‖ ^ (p - 3 - s * p - d)) +
            (if 3 < p then 0 else K_A2) * h ^ (p - 1) * (h ^ d * ‖yα‖ ^ (-q)) := by
          rw [hpow, hq_inv]
  rw [setIntegral_gridCube_eq_zero h α]
  have hsplit : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)) /
          ‖yα + z‖ ^ q) =
      fun z ↦ g₁ z * (‖yα‖ ^ q)⁻¹ + g₁ z * ((‖yα + z‖ ^ q)⁻¹ - (‖yα‖ ^ q)⁻¹) := by
    ext z; dsimp [g₁]; rw [add_assoc, div_eq_mul_inv]; ring
  rw [show (d : ℝ) + s * p = q from rfl, hsplit, integral_add hconst_int hker_int]
  exact (abs_add_le _ _).trans ((add_le_add htermA htermB).trans_eq (by dsimp [q]; ring))

private theorem inner_cube_pt_one_two_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s) (hp1 : 1 < p)
    (hp2 : p ≤ 2) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ) :
    let R_in := R / (2 * (1 + Real.sqrt d / 2))
    ∃ K : ℝ, 0 < K ∧
      ∀ {r h : ℝ}, 0 < r → 0 < h → h ≤ r / 4 →
        ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
          ∀ {α : Fin d → ℤ}, r ≤ ‖gridPoint h α‖ → ‖gridPoint h α‖ < R_in →
            |∫ y in gridCube h α, (pLaplaceVec p (φ (x + y) - φ x) -
                pLaplaceVec p (φ (x + gridPoint h α) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| ≤
              K * h ^ (p - 1) * (h ^ d * ‖gridPoint h α‖ ^ (-((d : ℝ) + s * p))) := by
  intro R_in
  let M₁ : ℝ := iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1
  have hM₁_pos : 0 < M₁ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let q : ℝ := (d : ℝ) + s * p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  let K : ℝ := 2 ^ (2 - p) * (M₁ * (Real.sqrt d / 2)) ^ (p - 1) * 2 ^ q
  refine ⟨K, by dsimp [K]; positivity, fun {r h} hr0 hh0 hh_le {x} hx {α} hα_lo hα_hi ↦ ?_⟩
  set yα := gridPoint h α
  have hyα_pos : 0 < ‖yα‖ := hr0.trans_le hα_lo
  have hfin0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h 0) < ⊤ := by
    rw [volume_gridCube hh0.le]; exact ENNReal.ofReal_lt_top
  have hpt : ∀ z ∈ gridCube (d := d) h 0,
      ‖(pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)) /
          ‖yα + z‖ ^ q‖ ≤ K * h ^ (p - 1) * ‖yα‖ ^ (-q) := fun z hz ↦ by
    obtain ⟨_, _, _, hb_le, _, _⟩ :=
      inner_cube_bounds_tail hφ hx hh0 hh_le hα_lo hα_hi hz
    have hdiff : |(φ (x + (yα + z)) - φ x) - (φ (x + yα) - φ x)| ≤
        (M₁ * (Real.sqrt d / 2)) * h := by
      simpa [add_assoc, sub_sub_sub_cancel_right, mul_assoc] using hb_le
    have hnum : |pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)| ≤
        2 ^ (2 - p) * (M₁ * (Real.sqrt d / 2)) ^ (p - 1) * h ^ (p - 1) := by
      have h1 := Real.rpow_le_rpow (abs_nonneg _) hdiff (by linarith : 0 ≤ p - 1)
      rw [Real.mul_rpow (by positivity) hh0.le] at h1
      exact ((abs_pLaplaceVec_sub_le_of_le_two hp1 hp2 _ _).trans
        (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq (by ring)
    have hmem : yα + z ∈ gridCube h α := mem_gridCube_iff.mpr fun i ↦ by
      have hzi := mem_gridCube_iff.mp hz i
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add] at hzi
      rw [PiLp.add_apply, gridPoint_apply]
      exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
    have hn_lo : ‖yα‖ / 2 ≤ ‖yα + z‖ :=
      norm_gridPoint_div_two_le_norm_of_mem_gridCube hh0.le hmem
    have hden : (‖yα + z‖ ^ q)⁻¹ ≤ 2 ^ q * ‖yα‖ ^ (-q) := by
      refine (inv_anti₀ (Real.rpow_pos_of_pos (half_pos hyα_pos) q)
        (Real.rpow_le_rpow (half_pos hyα_pos).le hn_lo hq0)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow hyα_pos.le (by norm_num), mul_inv,
        Real.inv_rpow zero_le_two, inv_inv, Real.rpow_neg hyα_pos.le, mul_comm]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      div_eq_mul_inv]
    exact (mul_le_mul hnum hden (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))
      (by positivity)).trans_eq (by dsimp [K]; ring)
  rw [setIntegral_gridCube_eq_zero h α]
  have hnorm := norm_setIntegral_le_of_norm_le_const hfin0 hpt
  rwa [Real.norm_eq_abs, volume_real_gridCube hh0.le 0,
    show K * h ^ (p - 1) * ‖yα‖ ^ (-q) * h ^ d =
      K * h ^ (p - 1) * (h ^ d * ‖yα‖ ^ (-((d : ℝ) + s * p))) by dsimp [q]; ring] at hnorm

/-- Inner-annulus cube-by-cube quadrature error bound over `r ≤ ‖gridPoint h α‖ < R_in`
requiring only `IsBoundedContDiffOn 2 (ball x₀ R) φ` (no global Lipschitz hypothesis). -/
theorem inner_cube_int_error_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s) (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume) :
    let R_in := R / (2 * (1 + Real.sqrt d / 2))
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < 1 → 0 < h → h ≤ r / 4 →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        Summable (fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦
            |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
              pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) /
              ‖y‖ ^ ((d : ℝ) + s * p)|) ∧
          (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
              |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
                pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) /
                ‖y‖ ^ ((d : ℝ) + s * p)|) ≤
            C * (if 2 ≤ p then (if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p))
                 else h ^ (p - 1) * r ^ (-s * p)) := by
  intro R_in
  have hsub_fin : ∀ {r h : ℝ}, 0 < h →
      Finite {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} := fun {r h} hh0 ↦ by
    have : Finite {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_in} :=
      (finite_gridPoint_mem_ball hh0 R_in).to_subtype
    exact Finite.of_injective
      (fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦
        (⟨α.1, mem_ball_zero_iff.mpr α.2.2⟩ :
          {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_in}))
      fun _ _ heq ↦ Subtype.ext
        (congrArg (fun z : {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_in} ↦ z.1) heq)
  by_cases hp2 : 2 ≤ p
  · obtain ⟨K_q, K_r, hKq_pos, hKr_nn, hpt⟩ :=
      inner_cube_pt_ge2_le hd hs₀ hp2 hR0 hR1 hφ hφ_meas
    obtain ⟨C₁, hC₁_pos, hsum₁⟩ :=
      sum_inner_rpow_r_div_four_one_le (ν := p - 2 - s * p) hd hR0 hR1
    obtain ⟨C₂, hC₂_pos, hsum₂⟩ :=
      sum_inner_rpow_neg_dsp_le hd hs₀ (p := p) (by linarith) hR0 hR1
    refine ⟨K_q * C₁ + K_r * C₂, by positivity, fun {r h} hr0 hr1 hh0 hh_le {x} hx ↦ ?_⟩
    simp only [hp2, ↓reduceIte]
    have : Finite {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} :=
      hsub_fin (r := r) hh0
    refine ⟨Summable.of_finite, ?_⟩
    let E_term : ℝ := if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p)
    have hE_nn : 0 ≤ E_term := by dsimp [E_term]; split_ifs <;> positivity
    have hsum_A : Summable fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦
        K_q * h ^ 2 * (h ^ d * ‖gridPoint h α.1‖ ^ (p - 3 - s * p - d)) := Summable.of_finite
    have hsum_B : Summable fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦
        K_r * h ^ (p - 1) * (h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p))) :=
      Summable.of_finite
    have hterm_le : ∀ α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
        |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
          pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| ≤
        K_q * h ^ 2 * (h ^ d * ‖gridPoint h α.1‖ ^ (p - 3 - s * p - d)) +
          K_r * h ^ (p - 1) * (h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p))) :=
      fun α ↦ hpt hr0 hh0 hh_le hx α.2.1 α.2.2
    have htsum_le := (Summable.of_finite.tsum_le_tsum hterm_le (hsum_A.add hsum_B)).trans_eq
      (hsum_A.tsum_add hsum_B)
    have hpart1 : (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          K_q * h ^ 2 * (h ^ d * ‖gridPoint h α.1‖ ^ (p - 3 - s * p - d))) ≤
        (K_q * C₁) * E_term := by
      have hpull : (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
            K_q * h ^ 2 * (h ^ d * ‖gridPoint h α.1‖ ^ (p - 3 - s * p - d))) =
          K_q * (h ^ 2 * ∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
            h ^ d * ‖gridPoint h α.1‖ ^ ((p - 2 - s * p) - 1 - d)) := by
        have hcongr : ∀ α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
            K_q * h ^ 2 * (h ^ d * ‖gridPoint h α.1‖ ^ (p - 3 - s * p - d)) =
              (K_q * h ^ 2) *
                (h ^ d * ‖gridPoint h α.1‖ ^ ((p - 2 - s * p) - 1 - d)) := fun α ↦ by
          rw [show (p - 2 - s * p) - 1 - d = p - 3 - s * p - d by ring]
        simp_rw [hcongr, tsum_mul_left]; ring
      rw [hpull]
      exact (mul_le_mul_of_nonneg_left (hsum₁ hr0 hr1 hh0 hh_le) hKq_pos.le).trans_eq (by ring)
    have hpart2 : (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          K_r * h ^ (p - 1) * (h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p)))) ≤
        (K_r * C₂) * E_term := by
      have hpull : (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
            K_r * h ^ (p - 1) * (h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p)))) =
          (K_r * h ^ (p - 1)) * ∑' α :
            {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
            h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p)) := by
        simp_rw [mul_assoc, tsum_mul_left]
      have hpow_h : h ^ (p - 1) * r ^ (-s * p) ≤ E_term := by
        have hp2_nn : 0 ≤ p - 2 := by linarith
        have hh_r : h ^ (p - 1) ≤ h * r ^ (p - 2) := by
          have h1 := (Real.rpow_le_rpow hh0.le (by linarith : h ≤ r) hp2_nn)
          have h2 : h ^ (p - 1) = h * h ^ (p - 2) := by
            conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hh0, Real.rpow_one]
          rw [h2]; exact mul_le_mul_of_nonneg_left h1 hh0.le
        have hmul : h ^ (p - 1) * r ^ (-s * p) ≤ h * r ^ (p - 2 - s * p) := by
          calc h ^ (p - 1) * r ^ (-s * p)
              ≤ (h * r ^ (p - 2)) * r ^ (-s * p) :=
                mul_le_mul_of_nonneg_right hh_r (Real.rpow_nonneg hr0.le _)
            _ = h * (r ^ (p - 2) * r ^ (-s * p)) := by ring
            _ = h * r ^ (p - 2 - s * p) := by
                rw [← Real.rpow_add hr0, show (p - 2) + -s * p = p - 2 - s * p by ring]
        dsimp [E_term]; split_ifs with h0
        · exact hmul.trans (mul_le_of_le_one_right hh0.le (Real.rpow_le_one hr0.le hr1.le h0))
        · exact hmul
      rw [hpull]
      exact (mul_le_mul_of_nonneg_left (hsum₂ hr0 hr1 hh0) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hpow_h (mul_nonneg hKr_nn hC₂_pos.le)).trans_eq' (by ring))
    exact htsum_le.trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
  · have hp_lt2 : p < 2 := not_le.mp hp2
    obtain ⟨K, hK_pos, hpt⟩ := inner_cube_pt_one_two_le hd hs₀ hp hp_lt2.le hφ
    obtain ⟨C₂, hC₂_pos, hsum₂⟩ :=
      sum_inner_rpow_neg_dsp_le hd hs₀ (p := p) (by linarith) hR0 hR1
    refine ⟨K * C₂, mul_pos hK_pos hC₂_pos, fun {r h} hr0 hr1 hh0 hh_le {x} hx ↦ ?_⟩
    simp only [hp2, ↓reduceIte]
    have : Finite {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} :=
      hsub_fin (r := r) hh0
    refine ⟨Summable.of_finite, ?_⟩
    have hsum_R : Summable fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦
        K * h ^ (p - 1) * (h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p))) := Summable.of_finite
    have htsum_le := Summable.of_finite.tsum_le_tsum
      (fun α ↦ hpt hr0 hh0 hh_le hx α.2.1 α.2.2) hsum_R
    have hpull : (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          K * h ^ (p - 1) * (h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p)))) =
        (K * h ^ (p - 1)) * ∑' α :
          {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          h ^ d * ‖gridPoint h α.1‖ ^ (-((d : ℝ) + s * p)) := by
      simp_rw [mul_assoc, tsum_mul_left]
    rw [hpull] at htsum_le
    exact htsum_le.trans ((mul_le_mul_of_nonneg_left (hsum₂ hr0 hr1 hh0)
      (by positivity)).trans_eq (by ring))

/-- Summability of the outer lattice weights `h^d ‖gridPoint h α‖^{-q}` on `R_in ≤ ‖gridPoint h α‖`
for `d < q`. -/
theorem summable_outer_rpow (hd : 1 ≤ d) {h R_in q : ℝ} (hh : 0 < h) (hR : 0 < R_in)
    (hq : (d : ℝ) < q) :
    Summable fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦
      h ^ d * ‖gridPoint h α.1‖ ^ (-q) := by
  have hsp_pos : 0 < (q - d) * 1 := by simpa using sub_pos.mpr hq
  have hsum_W := summable_tailWeightInt (d := d) hd (s := q - d) (p := 1) hsp_pos hh
  let emb : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} → {α : Fin d → ℤ // α ≠ 0} :=
    fun α ↦ ⟨α.1, fun h0 ↦ by have := α.2; simp [h0] at this; linarith⟩
  have hinj : Function.Injective emb := fun _ _ heq ↦
    Subtype.ext (congrArg (fun z : {α : Fin d → ℤ // α ≠ 0} ↦ z.1) heq)
  have hsum_sub := hsum_W.comp_injective hinj
  let κ : ℝ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hq0 : 0 ≤ q := (Nat.cast_nonneg d).trans hq.le
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun α ↦ ?_) (hsum_sub.mul_left (κ ^ q))
  have hα_ne : α.1 ≠ 0 := (emb α).2
  have hyα_pos : 0 < ‖gridPoint h α.1‖ := hR.trans_le α.2
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h α.1) ≠ ⊤ := by
    rw [volume_gridCube hh.le]; exact ENNReal.ofReal_ne_top
  dsimp only [Function.comp_def, emb]
  rw [tailWeightInt_def, show (d : ℝ) + (q - d) * 1 = q by ring,
    show h ^ d * ‖gridPoint h α.1‖ ^ (-q) =
      ∫ _ in gridCube (d := d) h α.1, ‖gridPoint h α.1‖ ^ (-q) by
      rw [setIntegral_const, smul_eq_mul, volume_real_gridCube hh.le α.1, mul_comm],
    ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_const hfin)
    ((integrableOn_inv_norm_rpow_gridCube hh hα_ne _).const_mul _)
    (measurableSet_gridCube h α.1) fun y hy ↦ ?_
  have hy_pos : 0 < ‖y‖ := (half_pos hyα_pos).trans_le
    (norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hy)
  have hle := Real.rpow_le_rpow hy_pos.le
    (norm_le_mul_norm_gridPoint_of_mem_gridCube hh.le hα_ne hy) hq0
  rw [Real.mul_rpow hκ_pos.le hyα_pos.le] at hle
  have hle2 := inv_anti₀ (Real.rpow_pos_of_pos hy_pos q) hle
  rw [mul_inv, ← Real.rpow_neg hκ_pos.le, ← Real.rpow_neg hyα_pos.le] at hle2
  have hinv : ‖gridPoint h α.1‖ ^ (-q) = κ ^ q * (κ ^ (-q) * ‖gridPoint h α.1‖ ^ (-q)) := by
    rw [← mul_assoc, ← Real.rpow_add hκ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  exact hinv ▸ mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg hκ_pos.le q)

private theorem outer_cube_int_error_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s) (hp : 1 < p)
    {R : ℝ} (hR0 : 0 < R) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) :
    let R_in := R / (2 * (1 + Real.sqrt d / 2))
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ x : EuclideanSpace ℝ (Fin d),
      Summable (fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦
          |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) /
            ‖y‖ ^ ((d : ℝ) + s * p)|) ∧
        (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
            |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
              pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) /
              ‖y‖ ^ ((d : ℝ) + s * p)|) ≤
          C * (if 2 ≤ p then h else h ^ (p - 1)) := by
  intro R_in
  have hRin_pos : 0 < R_in := div_pos hR0 (by positivity)
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM (Set.mem_image_of_mem _ (Set.mem_univ 0)))
  let q : ℝ := (d : ℝ) + s * p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq_gt : (d : ℝ) < q := by dsimp [q]; linarith [mul_pos hs₀ (zero_lt_one.trans hp)]
  let L₁ : ℝ := (L_φ : ℝ) * (Real.sqrt d / 2)
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁]; positivity
  let K_out : ℝ :=
    (if 2 ≤ p then (p - 1) * (2 * M) ^ (p - 2) * L₁ else 2 ^ (2 - p) * L₁ ^ (p - 1)) * 2 ^ q
  have hKout_nn : 0 ≤ K_out := by
    dsimp [K_out]; split_ifs
    · have : 0 ≤ p - 1 := by linarith
      positivity
    · positivity
  let C_sum : ℝ := ((1 + Real.sqrt d / 2) ^ q *
    ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) / (q - d)) *
    4 ^ (q - d)) * R_in ^ (-(q - d))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv1_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
      measure_ball_lt_top.ne
  have hCsum_pos : 0 < C_sum := by
    have : 0 < q - d := sub_pos.mpr hq_gt
    dsimp [C_sum]; positivity
  refine ⟨max (K_out * C_sum) 1, lt_max_of_lt_right zero_lt_one, fun {h} hh0 x ↦ ?_⟩
  have hsum_W := summable_outer_rpow hd hh0 hRin_pos hq_gt
  let rate_h : ℝ := if 2 ≤ p then h else h ^ (p - 1)
  have hrate_nn : 0 ≤ rate_h := by dsimp [rate_h]; split_ifs <;> positivity
  have hpt_cube : ∀ α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
      |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
          pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| ≤
        K_out * rate_h * (h ^ d * ‖gridPoint h α.1‖ ^ (-q)) := fun α ↦ by
    set yα := gridPoint h α.1
    have hyα_pos : 0 < ‖yα‖ := hRin_pos.trans_le α.2
    have hfin0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h 0) < ⊤ := by
      rw [volume_gridCube hh0.le]; exact ENNReal.ofReal_lt_top
    have hpt : ∀ z ∈ gridCube (d := d) h 0,
        ‖(pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)) /
            ‖yα + z‖ ^ q‖ ≤ K_out * rate_h * ‖yα‖ ^ (-q) := fun z hz ↦ by
      have hz_le : ‖z‖ ≤ (Real.sqrt d / 2) * h := by
        simpa using norm_sub_gridPoint_le_of_mem_gridCube (α := 0) hz
      have hdiff : |(φ (x + (yα + z)) - φ x) - (φ (x + yα) - φ x)| ≤ L₁ * h := by
        rw [sub_sub_sub_cancel_right]
        have hdist := hlip.dist_le_mul (x + (yα + z)) (x + yα)
        rw [Real.dist_eq, dist_eq_norm, show x + (yα + z) - (x + yα) = z by abel] at hdist
        exact hdist.trans ((mul_le_mul_of_nonneg_left hz_le (NNReal.coe_nonneg L_φ)).trans_eq
          (by dsimp [L₁]; ring))
      have hnum : |pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)| ≤
          (if 2 ≤ p then (p - 1) * (2 * M) ^ (p - 2) * L₁ else 2 ^ (2 - p) * L₁ ^ (p - 1)) *
            rate_h := by
        dsimp [rate_h]
        by_cases hp2 : 2 ≤ p
        · simp only [hp2, ↓reduceIte]
          have hMx : |φ x| ≤ M := hM (Set.mem_image_of_mem _ (Set.mem_univ x))
          have hMxyz : |φ (x + (yα + z))| ≤ M :=
            hM (Set.mem_image_of_mem _ (Set.mem_univ (x + (yα + z))))
          have hMxy : |φ (x + yα)| ≤ M :=
            hM (Set.mem_image_of_mem _ (Set.mem_univ (x + yα)))
          have hbd1 : |φ (x + (yα + z)) - φ x| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
          have hbd2 : |φ (x + yα) - φ x| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
          have hrp : (max |φ (x + (yα + z)) - φ x| |φ (x + yα) - φ x|) ^ (p - 2) ≤
              (2 * M) ^ (p - 2) :=
            Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) (max_le hbd1 hbd2) (by linarith)
          exact ((abs_pLaplaceVec_sub_le_of_two_le hp2 _ _).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hrp (by linarith)) hdiff (abs_nonneg _)
            (by positivity))).trans_eq (by ring)
        · have hp_lt2 : p < 2 := not_le.mp hp2
          simp only [hp2, ↓reduceIte]
          have h1 := (Real.rpow_le_rpow (abs_nonneg _) hdiff (by linarith : 0 ≤ p - 1)).trans_eq
            (Real.mul_rpow hL₁_nn hh0.le)
          exact ((abs_pLaplaceVec_sub_le_of_le_two hp hp_lt2.le _ _).trans
            (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq (by ring)
      have hmem : yα + z ∈ gridCube h α.1 := mem_gridCube_iff.mpr fun i ↦ by
        have hzi := mem_gridCube_iff.mp hz i
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add] at hzi
        rw [PiLp.add_apply, gridPoint_apply]
        exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
      have hn_lo : ‖yα‖ / 2 ≤ ‖yα + z‖ :=
        norm_gridPoint_div_two_le_norm_of_mem_gridCube hh0.le hmem
      have hden : (‖yα + z‖ ^ q)⁻¹ ≤ 2 ^ q * ‖yα‖ ^ (-q) := by
        refine (inv_anti₀ (Real.rpow_pos_of_pos (half_pos hyα_pos) q)
          (Real.rpow_le_rpow (half_pos hyα_pos).le hn_lo hq0)).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hyα_pos.le (by norm_num), mul_inv,
          Real.inv_rpow zero_le_two, inv_inv, Real.rpow_neg hyα_pos.le, mul_comm]
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        div_eq_mul_inv]
      exact (mul_le_mul hnum hden (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))
        (by positivity)).trans_eq (by dsimp [K_out]; ring)
    rw [setIntegral_gridCube_eq_zero h α.1]
    have hnorm := norm_setIntegral_le_of_norm_le_const hfin0 hpt
    rwa [Real.norm_eq_abs, volume_real_gridCube hh0.le 0,
      show K_out * rate_h * ‖yα‖ ^ (-q) * h ^ d =
        K_out * rate_h * (h ^ d * ‖yα‖ ^ (-q)) by ring] at hnorm
  have hsum_lhs : Summable (fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦
      |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
        pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt_cube (hsum_W.mul_left (K_out * rate_h))
  refine ⟨hsum_lhs, ?_⟩
  have htsum_out := tsum_norm_gridPoint_rpow_outer_le hd hh0 hRin_pos hq_gt
  calc (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)|)
      ≤ ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          (K_out * rate_h) * (h ^ d * ‖gridPoint h α.1‖ ^ (-q)) :=
        hsum_lhs.tsum_le_tsum hpt_cube (hsum_W.mul_left _)
    _ = (K_out * rate_h) * ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          h ^ d * ‖gridPoint h α.1‖ ^ (-q) := hsum_W.tsum_mul_left _
    _ ≤ (K_out * rate_h) * C_sum :=
        mul_le_mul_of_nonneg_left htsum_out (mul_nonneg hKout_nn hrate_nn)
    _ = (K_out * C_sum) * rate_h := by ring
    _ ≤ max (K_out * C_sum) 1 * rate_h := mul_le_mul_of_nonneg_right (le_max_left _ _) hrate_nn

/-- Repaired exterior quadrature estimate for `discreteTailSumInt` under global
Lipschitz regularity (`LipschitzWith L_φ φ`) without logarithmic losses at `p = 2 / (1 - s)`. -/
theorem abs_tilingTailIntegral_sub_discreteTailSumInt_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x| ≤
          C * (if 2 ≤ p then (if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p))
               else h ^ (p - 1) * r ^ (-s * p)) := by
  let R_in : ℝ := R / (2 * (1 + Real.sqrt d / 2))
  obtain ⟨C_in, hCin_pos, hin⟩ := inner_cube_int_error_le hd hs₀ hp hR0 hR1 hφ hφ_meas
  obtain ⟨C_out, hCout_pos, hout⟩ := outer_cube_int_error_le hd hs₀ hp hR0 hbdd hlip
  refine ⟨C_in + C_out, add_pos hCin_pos hCout_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  have hr1 : r < 1 := hrR.trans_le
    ((div_le_self hR0.le (by linarith [Real.sqrt_nonneg d])).trans hR1.le)
  let f_err : (Fin d → ℤ) → ℝ := fun α ↦
    ∫ y in gridCube h α, (pLaplaceVec p (φ (x + y) - φ x) -
      pLaplaceVec p (φ (x + gridPoint h α) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)
  have hsplit := split_exterior_tsum_le (h := h) (r := r) (R_in := R_in)
    (g := fun α ↦ |f_err α|) (g_in := fun α ↦ |f_err α|) (g_out := fun α ↦ |f_err α|)
    (fun _ ↦ abs_nonneg _) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (hin hr0 hr1 hh0 hh_le hx).1 (hout hh0 x).1
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have habs_tsum : |tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x| ≤
      ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r}, |f_err α.1| := by
    rw [tilingTailIntegral_sub_discreteTailSumInt_eq hd hs₀ hp hh0 hr0 hφ_meas hbdd x]
    have hnorm_sum : Summable
        (fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦ ‖f_err α.1‖) := by
      simpa [Real.norm_eq_abs] using hsplit.1
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
  let rate_tot : ℝ :=
    if 2 ≤ p then (if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p))
    else h ^ (p - 1) * r ^ (-s * p)
  have hrate_out : (if 2 ≤ p then h else h ^ (p - 1)) ≤ rate_tot := by
    dsimp [rate_tot]; by_cases hp2 : 2 ≤ p
    · simp only [hp2, ↓reduceIte]; split_ifs with h0
      · exact le_rfl
      · exact le_mul_of_one_le_right hh0.le
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by linarith))
    · simp only [hp2, ↓reduceIte]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hh0.le _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by nlinarith [hs₀, hp]))
  calc |tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x|
      ≤ (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
            |f_err α.1|) +
          (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, |f_err α.1|) :=
        habs_tsum.trans hsplit.2
    _ ≤ C_in * rate_tot + C_out * (if 2 ≤ p then h else h ^ (p - 1)) :=
        add_le_add (hin hr0 hr1 hh0 hh_le hx).2 (hout hh0 x).2
    _ ≤ C_in * rate_tot + C_out * rate_tot :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hrate_out hCout_pos.le)
    _ = (C_in + C_out) * rate_tot := by ring

/-- Tail weight comparison `|I_2| = |discreteTailSumInt - discreteTailSumMid|` for `1 < p` and
`h ≤ r / (4 √d)` without requiring global Lipschitz regularity or logarithmic loss. -/
theorem abs_discreteTailSumInt_sub_discreteTailSumMid_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / (4 * Real.sqrt d) →
        ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
          |discreteTailSumInt s p φ h r x - discreteTailSumMid s p φ h r x| ≤
            C * (if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p)) := by
  let R_in : ℝ := R / (2 * (1 + Real.sqrt d / 2))
  have hRin_pos : 0 < R_in := div_pos hR0 (by positivity)
  let κ : ℝ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  let M₁ : ℝ := iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ + 1
  have hM₁_pos : 0 < M₁ := add_pos_of_nonneg_of_pos (iteratedFDerivSupNorm_nonneg _ _ _) one_pos
  obtain ⟨M, hM⟩ := id hbdd
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM (Set.mem_image_of_mem _ (Set.mem_univ 0)))
  let q : ℝ := (d : ℝ) + s * p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  let C_w : ℝ := q * (q + 3) * (8 / 7 : ℝ) ^ (q + 2) * ((d : ℝ) / 4)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hCw_pos : 0 < C_w := by
    have hq_pos : 0 < q := by dsimp [q]; positivity
    dsimp [C_w]; positivity
  obtain ⟨C₁, hC₁_pos, hsum₁⟩ :=
    sum_inner_rpow_r_div_four_one_le (ν := p - 2 - s * p) hd hR0 hR1
  let C_out_sum : ℝ := (1 + Real.sqrt d / 2) ^ (q + 2) *
    ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) /
      (s * p + 2)) * 4 ^ (s * p + 2) * R_in ^ (-(s * p + 2))
  have hv1_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
      measure_ball_lt_top.ne
  have hCout_pos : 0 < C_out_sum := by
    have : 0 < s * p + 2 := by positivity
    dsimp [C_out_sum]; positivity
  let K_in : ℝ := C_w * M₁ ^ (p - 1) * C₁
  let K_out : ℝ := C_w * (2 * M) ^ (p - 1) * C_out_sum
  refine ⟨K_in + K_out, by dsimp [K_in, K_out]; positivity,
    fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hh_q : h ≤ r / 4 := hh_le.trans (div_le_div_of_nonneg_left hr0.le (by norm_num)
    (by linarith))
  have hr1 : r < 1 := hrR.trans_le
    ((div_le_self hR0.le (by linarith [Real.sqrt_nonneg d])).trans hR1.le)
  have hh1 : h ≤ 1 := hh_q.trans (by linarith)
  have hW_diff : ∀ {α : Fin d → ℤ}, r ≤ ‖gridPoint h α‖ →
      |tailWeightInt s p h α - tailWeightMid s p h α| ≤
        C_w * h ^ d * h ^ 2 * ‖gridPoint h α‖ ^ (-(q + 2)) := fun {α} hα_lo ↦ by
    have hh_y : h ≤ ‖gridPoint h α‖ / (4 * Real.sqrt d) :=
      hh_le.trans (div_le_div_of_nonneg_right hα_lo (by positivity))
    have hw := abs_tailWeightInt_sub_tailWeightMid_le hd hq0 hh0 hh_y
    rwa [show tailWeightInt (q - d) 1 h α = tailWeightInt s p h α by
        rw [tailWeightInt_def, tailWeightInt_def, show (d : ℝ) + (q - d) * 1 = (d : ℝ) + s * p by
          dsimp [q]; ring],
      show tailWeightMid (q - d) 1 h α = tailWeightMid s p h α by
        rw [tailWeightMid_def, tailWeightMid_def, show (d : ℝ) + (q - d) * 1 = (d : ℝ) + s * p by
          dsimp [q]; ring]] at hw
  let g_term : (Fin d → ℤ) → ℝ := fun α ↦
    |pLaplaceVec p (φ (x + gridPoint h α) - φ x) * (tailWeightInt s p h α - tailWeightMid s p h α)|
  let g_in : (Fin d → ℤ) → ℝ := fun α ↦
    (C_w * M₁ ^ (p - 1)) * h ^ 2 * (h ^ d * ‖gridPoint h α‖ ^ ((p - 2 - s * p) - 1 - d))
  let g_out : (Fin d → ℤ) → ℝ := fun α ↦
    (C_w * (2 * M) ^ (p - 1)) * h * (h ^ d * ‖gridPoint h α‖ ^ (-(q + 2)))
  have h_in_le : ∀ α : Fin d → ℤ, r ≤ ‖gridPoint h α‖ → ‖gridPoint h α‖ < R_in →
      g_term α ≤ g_in α := fun α hα_lo hα_hi ↦ by
    have hyα_pos : 0 < ‖gridPoint h α‖ := hr0.trans_le hα_lo
    have hκ_prod : κ * ‖gridPoint h α‖ < R / 2 :=
      (mul_lt_mul_of_pos_left hα_hi hκ_pos).trans_eq
        (by dsimp [R_in, κ]; field_simp [hκ_pos.ne'])
    have h1κ : (1 : ℝ) ≤ κ := le_add_of_nonneg_right (by positivity)
    have hx_lt : ‖x - x₀‖ < R / 2 := mem_ball_iff_norm.mp hx
    have hx_mem : x ∈ Metric.ball x₀ R := mem_ball_iff_norm.mpr (by linarith [norm_nonneg (x - x₀)])
    have hw_mem : x + gridPoint h α ∈ Metric.ball x₀ R := by
      rw [mem_ball_iff_norm, show x + gridPoint h α - x₀ = (x - x₀) + gridPoint h α by abel]
      exact (norm_add_le _ _).trans_lt (by nlinarith)
    have hdiff : |φ (x + gridPoint h α) - φ x| ≤ M₁ * ‖gridPoint h α‖ := by
      have h1 := abs_sub_le_iteratedFDerivSupNorm_one (hφ.of_le (by norm_num)) hw_mem hx_mem
      rw [add_sub_cancel_left] at h1
      exact h1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) le_rfl (norm_nonneg _)
        hM₁_pos.le)
    have hJ : |pLaplaceVec p (φ (x + gridPoint h α) - φ x)| ≤
        M₁ ^ (p - 1) * ‖gridPoint h α‖ ^ (p - 1) := by
      rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
      exact (Real.rpow_le_rpow (abs_nonneg _) hdiff (by linarith)).trans_eq
        (Real.mul_rpow hM₁_pos.le hyα_pos.le)
    have hpow : ‖gridPoint h α‖ ^ (p - 1) * ‖gridPoint h α‖ ^ (-(q + 2)) =
        ‖gridPoint h α‖ ^ ((p - 2 - s * p) - 1 - d) := by
      rw [← Real.rpow_add hyα_pos]; congr 1; dsimp [q]; ring
    dsimp [g_term, g_in]; rw [abs_mul]
    calc |pLaplaceVec p (φ (x + gridPoint h α) - φ x)| *
            |tailWeightInt s p h α - tailWeightMid s p h α|
        ≤ (M₁ ^ (p - 1) * ‖gridPoint h α‖ ^ (p - 1)) *
            (C_w * h ^ d * h ^ 2 * ‖gridPoint h α‖ ^ (-(q + 2))) :=
          mul_le_mul hJ (hW_diff hα_lo) (abs_nonneg _) (by positivity)
      _ = (C_w * M₁ ^ (p - 1)) * h ^ 2 *
            (h ^ d * (‖gridPoint h α‖ ^ (p - 1) * ‖gridPoint h α‖ ^ (-(q + 2)))) := by ring
      _ = _ := by rw [hpow]
  have h_out_le : ∀ α : Fin d → ℤ,
      r ≤ ‖gridPoint h α‖ → R_in ≤ ‖gridPoint h α‖ → g_term α ≤ g_out α :=
    fun α hr_lo _ ↦ by
    have hJ : |pLaplaceVec p (φ (x + gridPoint h α) - φ x)| ≤ (2 * M) ^ (p - 1) := by
      rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
      have hMx : |φ x| ≤ M := hM (Set.mem_image_of_mem _ (Set.mem_univ x))
      have hMxy : |φ (x + gridPoint h α)| ≤ M :=
        hM (Set.mem_image_of_mem _ (Set.mem_univ (x + gridPoint h α)))
      exact (abs_sub _ _).trans (by linarith)
    have hh_sq : h ^ 2 ≤ h := by nlinarith
    dsimp [g_term, g_out]; rw [abs_mul]
    calc |pLaplaceVec p (φ (x + gridPoint h α) - φ x)| *
            |tailWeightInt s p h α - tailWeightMid s p h α|
        ≤ (2 * M) ^ (p - 1) * (C_w * h ^ d * h ^ 2 * ‖gridPoint h α‖ ^ (-(q + 2))) :=
          mul_le_mul hJ (hW_diff hr_lo) (abs_nonneg _) (by positivity)
      _ ≤ (2 * M) ^ (p - 1) * (C_w * h ^ d * h * ‖gridPoint h α‖ ^ (-(q + 2))) := by
          gcongr
      _ = (C_w * (2 * M) ^ (p - 1)) * h * (h ^ d * ‖gridPoint h α‖ ^ (-(q + 2))) := by ring
  have hfin_in : Finite {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} := by
    have : Finite {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_in} :=
      (finite_gridPoint_mem_ball hh0 R_in).to_subtype
    exact Finite.of_injective
      (fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦
        (⟨α.1, mem_ball_zero_iff.mpr α.2.2⟩ :
          {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_in}))
      fun _ _ heq ↦ Subtype.ext
        (congrArg (fun z : {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_in} ↦ z.1) heq)
  have hsum_in : Summable fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} ↦
      g_in α.1 := by
    have : Finite {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in} := hfin_in
    exact Summable.of_finite
  have hq2_gt : (d : ℝ) < q + 2 := by dsimp [q]; linarith [mul_pos hs₀ (zero_lt_one.trans hp)]
  have hsum_out_base := summable_outer_rpow hd hh0 hRin_pos hq2_gt
  have hsum_out : Summable fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦ g_out α.1 :=
    hsum_out_base.mul_left ((C_w * (2 * M) ^ (p - 1)) * h)
  have hsplit := split_exterior_tsum_le (h := h) (r := r) (R_in := R_in)
    (g := g_term) (g_in := g_in) (g_out := g_out)
    (fun _ ↦ abs_nonneg _) h_in_le h_out_le hsum_in hsum_out
    (fun α ↦ by dsimp [g_in]; positivity) (fun α ↦ by dsimp [g_out]; positivity)
  have habs_tsum : |discreteTailSumInt s p φ h r x - discreteTailSumMid s p φ h r x| ≤
      ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r}, g_term α.1 := by
    rw [discreteTailSumInt_sub_discreteTailSumMid_eq hd hs₀ hp hh0 hr0 hbdd x]
    have hnorm_sum : Summable
        (fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
          ‖pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) *
            (tailWeightInt s p h α.1 - tailWeightMid s p h α.1)‖) := by
      simpa [Real.norm_eq_abs, g_term] using hsplit.1
    simpa [Real.norm_eq_abs, g_term] using norm_tsum_le_tsum_norm hnorm_sum
  let rate_I2 : ℝ := if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p)
  have hpart1 : (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
        g_in α.1) ≤ K_in * rate_I2 := by
    have hpull : (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          g_in α.1) = (C_w * M₁ ^ (p - 1)) * (h ^ 2 * ∑' α :
          {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          h ^ d * ‖gridPoint h α.1‖ ^ ((p - 2 - s * p) - 1 - d)) := by
      dsimp [g_in]; simp_rw [mul_assoc, tsum_mul_left]
    rw [hpull]
    exact (mul_le_mul_of_nonneg_left (hsum₁ hr0 hr1 hh0 hh_q) (by positivity)).trans_eq
      (by dsimp [K_in]; ring)
  have hpart2 : (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, g_out α.1) ≤
      K_out * rate_I2 := by
    have htsum_out := tsum_norm_gridPoint_rpow_outer_le hd hh0 hRin_pos hq2_gt
    have hpull : (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, g_out α.1) =
        (C_w * (2 * M) ^ (p - 1)) * h * ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          h ^ d * ‖gridPoint h α.1‖ ^ (-(q + 2)) := by
      dsimp [g_out]; simp_rw [tsum_mul_left]
    have h_rate : h ≤ rate_I2 := by
      dsimp [rate_I2]; split_ifs with h0
      · exact le_rfl
      · exact le_mul_of_one_le_right hh0.le
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by linarith))
    have hC_eq : C_out_sum = ((1 + Real.sqrt d / 2) ^ (q + 2) *
        ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) /
          ((q + 2) - d)) * 4 ^ ((q + 2) - d)) * R_in ^ (-((q + 2) - d)) := by
      dsimp [C_out_sum, q]; ring_nf
    rw [hpull]
    calc (C_w * (2 * M) ^ (p - 1)) * h * ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
            h ^ d * ‖gridPoint h α.1‖ ^ (-(q + 2))
        ≤ (C_w * (2 * M) ^ (p - 1)) * h * C_out_sum := by
          rw [hC_eq]; exact mul_le_mul_of_nonneg_left htsum_out (by positivity)
      _ = K_out * h := by dsimp [K_out]; ring
      _ ≤ K_out * rate_I2 := mul_le_mul_of_nonneg_left h_rate (by dsimp [K_out]; positivity)
  exact habs_tsum.trans (hsplit.2.trans ((add_le_add hpart1 hpart2).trans_eq (by ring)))

/-- Repaired exterior quadrature estimate for `discreteTailSumMid` under global
Lipschitz regularity (`LipschitzWith L_φ φ`) without logarithmic losses at `p = 2 / (1 - s)`. -/
theorem abs_tilingTailIntegral_sub_discreteTailSumMid_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / (4 * Real.sqrt d) →
        ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
          |tilingTailIntegral s p φ h r x - discreteTailSumMid s p φ h r x| ≤
            C * (if 2 ≤ p then (if 0 ≤ p - 2 - s * p then h else h * r ^ (p - 2 - s * p))
                 else h ^ (p - 1) * r ^ (-s * p) + h * r ^ (p - 2 - s * p)) := by
  obtain ⟨C₁, hC₁_pos, hI1⟩ :=
    abs_tilingTailIntegral_sub_discreteTailSumInt_le hd hs₀ hp hR0 hR1 hφ hφ_meas hbdd hlip
  obtain ⟨C₂, hC₂_pos, hI2⟩ :=
    abs_discreteTailSumInt_sub_discreteTailSumMid_le hd hs₀ hp hR0 hR1 hφ hbdd
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hh_q : h ≤ r / 4 := hh_le.trans (div_le_div_of_nonneg_left hr0.le (by norm_num)
    (by linarith))
  have h1 := hI1 hr0 hrR hh0 hh_q hx
  have h2 := hI2 hr0 hrR hh0 hh_le hx
  have htri : |tilingTailIntegral s p φ h r x - discreteTailSumMid s p φ h r x| ≤
      |tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x| +
        |discreteTailSumInt s p φ h r x - discreteTailSumMid s p φ h r x| := by
    rw [show tilingTailIntegral s p φ h r x - discreteTailSumMid s p φ h r x =
      (tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x) +
        (discreteTailSumInt s p φ h r x - discreteTailSumMid s p φ h r x) by ring]
    exact abs_add_le _ _
  by_cases hp2 : 2 ≤ p
  · simp only [hp2, ↓reduceIte] at h1 ⊢
    exact htri.trans ((add_le_add h1 h2).trans_eq (by ring))
  · have hneg : ¬ (0 ≤ p - 2 - s * p) := by
      linarith [not_le.mp hp2, mul_pos hs₀ (zero_lt_one.trans hp)]
    simp only [hp2, hneg, ↓reduceIte] at h1 h2 ⊢
    have h1' : |tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x| ≤
        C₁ * (h ^ (p - 1) * r ^ (-s * p) + h * r ^ (p - 2 - s * p)) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hh0.le (Real.rpow_nonneg hr0.le _))) hC₁_pos.le)
    have h2' : |discreteTailSumInt s p φ h r x - discreteTailSumMid s p φ h r x| ≤
        C₂ * (h ^ (p - 1) * r ^ (-s * p) + h * r ^ (p - 2 - s * p)) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hh0.le _)
          (Real.rpow_nonneg hr0.le _))) hC₂_pos.le)
    exact htri.trans ((add_le_add h1' h2').trans_eq (by ring))

end TailQuadratureBounds

end Papers.arxiv_2303_02502

end
