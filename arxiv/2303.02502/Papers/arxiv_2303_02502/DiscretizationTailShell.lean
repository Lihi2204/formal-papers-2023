module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_02502/README.md.
-/

public import Papers.arxiv_2303_02502.DiscretizationTiling

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exterior Shell Quadrature Estimates (`|T_r^s - \tilde{T}_r^s|`)

Unconditional `O(h r^{p - 2 - s p})` and non-critical/superquadratic `O(h r^{p - 1 - s p})` shell
estimates for `|tailIntegral s p φ r x - tilingTailIntegral s p φ h r x|` on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `abs_tailIntegral_sub_tilingTailIntegral_unif_le`: unconditional `O(h r^{p - 2 - s p})` shell
  bound valid for all `1 < p`.
* `abs_tailIntegral_sub_tilingTailIntegral_le`: sharp `O(h r^{p - 1 - s p})` shell bound valid
  whenever `2 ≤ p` or `0 < gradInfNorm (Metric.ball x₀ R) φ`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  first bound of `\label{estT1}` (lines 1214–1230).

## Formalization notes

* In `1 < p < 2`, the `O(h r^{p - 1 - s p})` shell rate in `\label{estT1}` requires non-vanishing
  gradient (`not_tailIntegral_sub_tilingTailIntegral_without_noncrit`).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

section ShellEstimates

variable {d : ℕ}

private theorem tailIntegral_eq_half_symm (hd : 1 ≤ d) {s p r : ℝ} (hs₀ : 0 < s) (hp : 1 < p)
    (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    tailIntegral s p φ r x =
      (1 / 2) * ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
        (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) /
          ‖y‖ ^ ((d : ℝ) + s * p) := by
  have hd_fin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp [hd]
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + s * p)
  have hf_ball : IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ volume := by
    simpa [f, finrank_euclideanSpace_fin] using
      integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove
        (E := EuclideanSpace ℝ (Fin d)) hd_fin hs₀ hp hr x hφ_meas hbdd
  have hpre :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' (Metric.ball 0 r)ᶜ = (Metric.ball 0 r)ᶜ := by
    ext y; simp
  have hf_neg :
      IntegrableOn (fun y ↦ f (-y)) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ volume := by
    have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg _).measurableEmbedding).mpr hf_ball
    rwa [hpre] at h1
  have heq_neg :
      ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, f (-y) =
        ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, f y := by
    have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg _).measurableEmbedding f (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ
    rwa [hpre] at h1
  rw [tailIntegral_def]
  have hcongr : ∀ y : EuclideanSpace ℝ (Fin d),
      (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) /
        ‖y‖ ^ ((d : ℝ) + s * p) = f y + f (-y) := fun y ↦ by
    dsimp [f]; rw [norm_neg, ← add_div, sub_eq_add_neg x y]
  simp_rw [hcongr]
  rw [integral_add hf_ball hf_neg, heq_neg]; dsimp [f]; ring

private theorem abs_tailIntegral_sub_tilingTailIntegral_le_half_symmDiff (hd : 1 ≤ d)
    {s p r h : ℝ} (hs₀ : 0 < s) (hp : 1 < p) (hr : 0 < r) (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x| ≤
      (1 / 2) * 2 ^ ((d : ℝ) + s * p) * r ^ (-((d : ℝ) + s * p)) *
        ∫ y in symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) (tilingBall h r),
          |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)| := by
  have hd_fin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp [hd]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) /
      ‖y‖ ^ ((d : ℝ) + s * p)
  let h_abs : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)|
  let U : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball 0 (r / 2))ᶜ
  have hf_half : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + s * p)) U volume := by
    simpa [U, finrank_euclideanSpace_fin] using
      integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove
        (E := EuclideanSpace ℝ (Fin d)) hd_fin hs₀ hp (half_pos hr) x hφ_meas hbdd
  have hpreU : (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' U = U := by ext y; simp [U]
  have hf_half_neg : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      pLaplaceVec p (φ (x - y) - φ x) / ‖y‖ ^ ((d : ℝ) + s * p)) U volume := by
    have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg _).measurableEmbedding).mpr hf_half
    rw [hpreU] at h1
    exact h1.congr_fun (fun y _ ↦ by simp [sub_eq_add_neg]) isOpen_ball.measurableSet.compl
  have hgU : IntegrableOn g U volume := (hf_half.add hf_half_neg).congr_fun
    (fun y _ ↦ (add_div _ _ _).symm) isOpen_ball.measurableSet.compl
  have hA_sub : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ ⊆ U := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hy ⊢; linarith
  have hB_sub : (tilingBall (d := d) h r)ᶜ ⊆ U := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact half_radius_le_norm_of_notMem_tilingBall hh hy
  have hsymm_eq : symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ
      (tilingBall (d := d) h r)ᶜ =
      symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) (tilingBall (d := d) h r) := by
    ext y; simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]; tauto
  have hdiff_le := abs_setIntegral_sub_le_symmDiff isOpen_ball.measurableSet.compl
    (measurableSet_tilingBall h r).compl hA_sub hB_sub hgU
  rw [hsymm_eq] at hdiff_le
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hS_sub : symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) (tilingBall (d := d) h r) ⊆
      U := by
    rintro y (⟨_, hyT⟩ | ⟨_, hyB⟩)
    · exact hB_sub hyT
    · exact hA_sub hyB
  have hpt : ∀ y ∈ symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
        (tilingBall (d := d) h r),
      |g y| ≤ 2 ^ ((d : ℝ) + s * p) * r ^ (-((d : ℝ) + s * p)) * h_abs y := fun y hy ↦ by
    have hyU : r / 2 ≤ ‖y‖ := not_lt.mp (by simpa [U, mem_ball_zero_iff] using hS_sub hy)
    have hinv : (‖y‖ ^ ((d : ℝ) + s * p))⁻¹ ≤
        2 ^ ((d : ℝ) + s * p) * r ^ (-((d : ℝ) + s * p)) := by
      rw [← Real.rpow_neg (norm_nonneg y)]
      refine (Real.rpow_le_rpow_of_nonpos hr2_pos hyU (neg_nonpos.mpr (by positivity))).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow hr.le (by norm_num),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    dsimp [g, h_abs]
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
  have h_abs_int : IntegrableOn h_abs (symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
      (tilingBall (d := d) h r)) volume := by
    obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := (abs_nonneg (φ x)).trans (hM ⟨x, mem_univ x, rfl⟩)
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (symmDiff (Metric.ball 0 r) (tilingBall (d := d) h r)) < ⊤ :=
      (measure_mono (t := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + (Real.sqrt d / 2) * h))
        fun y hy ↦ by
          rcases hy with ⟨hyB, _⟩ | ⟨hyT, _⟩
          · exact Metric.ball_subset_ball (le_add_of_nonneg_right (by positivity)) hyB
          · exact tilingBall_subset_ball hh r hyT).trans_lt measure_ball_lt_top
    have hmeas_g : AEStronglyMeasurable h_abs volume := by
      have h1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (x + y)) volume :=
        hφ_meas.comp_measurePreserving (measurePreserving_add_left volume x)
      have h2 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (x - y)) volume :=
        (h1.comp_measurePreserving (Measure.measurePreserving_neg volume)).congr
          (ae_of_all _ fun y ↦ by simp [sub_eq_add_neg])
      exact continuous_abs.comp_aestronglyMeasurable
        (((continuous_pLaplaceVec hp).comp_aestronglyMeasurable
            (h1.sub aestronglyMeasurable_const)).add
          ((continuous_pLaplaceVec hp).comp_aestronglyMeasurable
            (h2.sub aestronglyMeasurable_const)))
    refine Measure.integrableOn_of_bounded hfin.ne hmeas_g (M := 2 * (2 * M) ^ (p - 1)) ?_
    filter_upwards with y
    have hbd_diff : ∀ z : EuclideanSpace ℝ (Fin d),
        |pLaplaceVec p (φ z - φ x)| ≤ (2 * M) ^ (p - 1) := fun z ↦ by
      rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
      exact (abs_sub _ _).trans (by linarith [hM ⟨z, mem_univ z, rfl⟩, hM ⟨x, mem_univ x, rfl⟩])
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_add_le _ _).trans
      ((add_le_add (hbd_diff (x + y)) (hbd_diff (x - y))).trans_eq (by ring))
  have hint_le : ∫ y in symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
        (tilingBall (d := d) h r), |g y| ≤
      2 ^ ((d : ℝ) + s * p) * r ^ (-((d : ℝ) + s * p)) *
        ∫ y in symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) (tilingBall (d := d) h r),
          h_abs y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hgU.mono_set hS_sub).abs (h_abs_int.const_mul _)
      (isOpen_ball.measurableSet.symmDiff (measurableSet_tilingBall h r)) hpt
  rw [tailIntegral_eq_half_symm hd hs₀ hp hr hφ_meas hbdd x, tilingTailIntegral_def, ← mul_sub,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left (hdiff_le.trans hint_le) (by norm_num)).trans_eq (by ring)

/-- Unconditional `O(r^{p - 2 - s p} h)` shell estimate for `|T_r^s(x) - \tilde{T}_r^s(x)|` valid
for every `1 < p` without gradient non-vanishing hypotheses. -/
theorem abs_tailIntegral_sub_tilingTailIntegral_unif_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x| ≤
          C * r ^ (p - 2 - s * p) * h := by
  obtain ⟨C₀, hC₀_pos, hshell⟩ := integral_symmDiff_ball_tilingBall_unif_le hd hp hφ
  refine ⟨(1 / 2) * 2 ^ ((d : ℝ) + s * p) * C₀, by positivity,
    fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  have h1 := abs_tailIntegral_sub_tilingTailIntegral_le_half_symmDiff hd hs₀ hp hr0 hh0 hφ_meas
    hbdd x
  have h2 := hshell hr0 hrR hh0 hh_le hx
  have hpow : r ^ (-((d : ℝ) + s * p)) * r ^ (p + (d : ℝ) - 2) = r ^ (p - 2 - s * p) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  calc |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x|
      ≤ (1 / 2) * 2 ^ ((d : ℝ) + s * p) * r ^ (-((d : ℝ) + s * p)) *
          (C₀ * r ^ (p + (d : ℝ) - 2) * h) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = ((1 / 2) * 2 ^ ((d : ℝ) + s * p) * C₀) *
          (r ^ (-((d : ℝ) + s * p)) * r ^ (p + (d : ℝ) - 2)) * h := by ring
    _ = ((1 / 2) * 2 ^ ((d : ℝ) + s * p) * C₀) * r ^ (p - 2 - s * p) * h := by rw [hpow]

/-- Sharp `O(r^{p - 1 - s p} h)` shell estimate for
`|T_r^s(x) - \tilde{T}_r^s(x)|` valid when `2 ≤ p` or `0 < gradInfNorm (ball x₀ R) φ`. -/
theorem abs_tailIntegral_sub_tilingTailIntegral_le (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hreg : 2 ≤ p ∨ 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < R / (2 * (1 + Real.sqrt d / 8)) →
      0 < h → h ≤ r / 4 → ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x| ≤
          C * r ^ (p - 1 - s * p) * h := by
  obtain ⟨C₀, hC₀_pos, hshell⟩ := integral_symmDiff_ball_tilingBall_le hd hp hR hφ hreg
  refine ⟨(1 / 2) * 2 ^ ((d : ℝ) + s * p) * C₀, by positivity,
    fun {r h} hr0 hrR hh0 hh_le {x} hx ↦ ?_⟩
  have h1 := abs_tailIntegral_sub_tilingTailIntegral_le_half_symmDiff hd hs₀ hp hr0 hh0 hφ_meas
    hbdd x
  have h2 := hshell hr0 hrR hh0 hh_le hx
  have hpow : r ^ (-((d : ℝ) + s * p)) * r ^ (p + (d : ℝ) - 1) = r ^ (p - 1 - s * p) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  calc |tailIntegral s p φ r x - tilingTailIntegral s p φ h r x|
      ≤ (1 / 2) * 2 ^ ((d : ℝ) + s * p) * r ^ (-((d : ℝ) + s * p)) *
          (C₀ * r ^ (p + (d : ℝ) - 1) * h) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = ((1 / 2) * 2 ^ ((d : ℝ) + s * p) * C₀) *
          (r ^ (-((d : ℝ) + s * p)) * r ^ (p + (d : ℝ) - 1)) * h := by ring
    _ = ((1 / 2) * 2 ^ ((d : ℝ) + s * p) * C₀) * r ^ (p - 1 - s * p) * h := by rw [hpow]

end ShellEstimates

end Papers.arxiv_2303_02502

end
