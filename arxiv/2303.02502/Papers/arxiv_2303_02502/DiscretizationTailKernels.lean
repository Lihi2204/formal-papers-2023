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

public import Papers.arxiv_2303_02502.DiscretizationTiling

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exterior Tail Series Decompositions and Kernel Difference Bounds

Exterior cube-decomposition identities for `tilingTailIntegral - discreteTailSumInt` and
`discreteTailSumInt - discreteTailSumMid`, together with first- and second-order MVT bounds for the
fractional kernel differences `|‖y_α + z‖^{-q} - ‖y_α‖^{-q}|` and `|W_{α,1} - W_{α,2}|` on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `tilingTailIntegral_eq_integral`, `tilingTailIntegral_sub_discreteTailSumInt_eq`,
  `discreteTailSumInt_sub_discreteTailSumMid_eq`: cube-by-cube decompositions of exterior errors.
* `abs_inv_norm_rpow_sub_le`: `O(h ‖y_α‖^{-(q + 1)})` first-order kernel difference on
  `gridCube h 0`.
* `abs_tailWeightInt_sub_tailWeightMid_le`: `O(h^{d + 2} ‖y_α‖^{-(q + 2)})` weight difference
  between `tailWeightInt` and `tailWeightMid` via odd-linear cancellation on `gridCube h 0`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Lemma 4.2 (lines 1231–1256) and Lemma 4.3 (lines 1268–1293).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

section ExteriorDecompAndKernels

variable {d : ℕ}

private theorem volume_coord_eq_const_zero_tail (i : Fin d) (c : ℝ) :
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

private theorem neg_preimage_gridCube_ae_eq_tail (h : ℝ) (α : Fin d → ℤ) :
    ((fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' gridCube h (-α)) =ᵐ[volume] gridCube h α := by
  rw [ae_eq_set]; constructor
  · refine measure_mono_null (t := ⋃ i : Fin d, {y | y i = h * (α i : ℝ) + h / 2})
      (fun y hy ↦ ?_) (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero_tail i _)
    rcases hy with ⟨hA, hB⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hB; obtain ⟨i, hi⟩ := hB; have hiA := hA i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith) (hi (by linarith))⟩
  · refine measure_mono_null (t := ⋃ i : Fin d, {y | y i = h * (α i : ℝ) - h / 2})
      (fun y hy ↦ ?_) (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero_tail i _)
    rcases hy with ⟨hB, hA⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hA; obtain ⟨i, hi⟩ := hA; have hiB := hB i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith [hi (by linarith)]) hiB.1⟩

private theorem finset_biUnion_ae_eq_tail {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f g : ι → Set α} (hfg : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (⋃ i ∈ s, f i) =ᵐ[μ] (⋃ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact (hfg a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))

private theorem neg_preimage_tilingBall_ae_eq_tail (h r : ℝ) :
    ((fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' tilingBall h r) =ᵐ[volume] tilingBall h r := by
  by_cases hh : 0 < h
  · have hmem_neg (α : Fin d → ℤ) : -α ∈ gridBallFinset h r ↔ α ∈ gridBallFinset h r := by
      simp [mem_gridBallFinset_iff hh]
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' tilingBall h r =
        ⋃ α ∈ gridBallFinset (d := d) h r, (fun y ↦ -y) ⁻¹' gridCube h (-α) := by
      ext y; simp only [tilingBall_def, mem_preimage, mem_iUnion, exists_prop]
      exact ⟨fun ⟨β, hβ, hy⟩ ↦ ⟨-β, (hmem_neg _).mp (by simpa using hβ), by simpa using hy⟩,
        fun ⟨α, hα, hy⟩ ↦ ⟨-α, (hmem_neg α).mpr hα, hy⟩⟩
    rw [hpre, tilingBall_def]
    exact finset_biUnion_ae_eq_tail _ fun α _ ↦ neg_preimage_gridCube_ae_eq_tail h α
  · have hemp : gridBallFinset (d := d) h r = ∅ := by simp [gridBallFinset_def, hh]
    simp [tilingBall_def, hemp]

/-- Desymmetrized exterior integral form of `tilingTailIntegral`. -/
theorem tilingTailIntegral_eq_integral (hd : 1 ≤ d) {s p h r : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) (hh : 0 < h) (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    tilingTailIntegral s p φ h r x =
      ∫ y in (tilingBall (d := d) h r)ᶜ,
        pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + s * p) := by
  have hd_fin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp [hd]
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + s * p)
  have hf_half : IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))ᶜ volume := by
    simpa [f, finrank_euclideanSpace_fin] using
      integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove
        (E := EuclideanSpace ℝ (Fin d)) hd_fin hs₀ hp (half_pos hr) x hφ_meas hbdd
  have hf_til : IntegrableOn f (tilingBall (d := d) h r)ᶜ volume :=
    hf_half.mono_set fun y hy ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact half_radius_le_norm_of_notMem_tilingBall hh hy
  have hae : ((fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' (tilingBall (d := d) h r)ᶜ) =ᵐ[volume]
      (tilingBall (d := d) h r)ᶜ :=
    (neg_preimage_tilingBall_ae_eq_tail (d := d) h r).compl
  have hf_neg : IntegrableOn (fun y ↦ f (-y)) (tilingBall (d := d) h r)ᶜ volume :=
    (((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg _).measurableEmbedding).mpr hf_til).congr_set_ae hae.symm
  have heq_neg : ∫ y in (tilingBall (d := d) h r)ᶜ, f (-y) =
      ∫ y in (tilingBall (d := d) h r)ᶜ, f y := by
    rw [← setIntegral_congr_set hae]
    exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg _).measurableEmbedding f (tilingBall (d := d) h r)ᶜ
  rw [tilingTailIntegral_def]
  have hcongr : ∀ y : EuclideanSpace ℝ (Fin d),
      (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) /
        ‖y‖ ^ ((d : ℝ) + s * p) = f y + f (-y) := fun y ↦ by
    dsimp [f]; rw [norm_neg, ← add_div, sub_eq_add_neg x y]
  simp_rw [hcongr]
  rw [integral_add hf_til hf_neg, heq_neg]; dsimp [f]; ring

/-- Partition of `(tilingBall h r)ᶜ` into the exterior half-open grid cubes `gridCube h α`. -/
theorem compl_tilingBall_eq_iUnion_gridCube {h : ℝ} (hh : 0 < h) (r : ℝ) :
    (tilingBall (d := d) h r)ᶜ =
      ⋃ α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r}, gridCube h α.1 := by
  ext y; rw [mem_compl_iff, mem_tilingBall_iff, mem_iUnion]; constructor
  · intro hy
    obtain ⟨α, hyα⟩ := mem_iUnion.mp ((iUnion_gridCube (d := d) hh).symm ▸ mem_univ y)
    exact ⟨⟨α, fun hmem ↦ hy ⟨α, (mem_gridBallFinset_iff hh).mpr hmem, hyα⟩⟩, hyα⟩
  · rintro ⟨⟨α, hα_out⟩, hyα⟩ ⟨β, hβ_in, hyβ⟩
    have hαβ : α = β := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_gridCube hh hne) hyα hyβ
    subst hαβ; exact hα_out ((mem_gridBallFinset_iff hh).mp hβ_in)

/-- Exact cube-by-cube decomposition of `tilingTailIntegral - discreteTailSumInt`. -/
theorem tilingTailIntegral_sub_discreteTailSumInt_eq (hd : 1 ≤ d) {s p h r : ℝ}
    (hs₀ : 0 < s) (hp : 1 < p) (hh : 0 < h) (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    tilingTailIntegral s p φ h r x - discreteTailSumInt s p φ h r x =
      ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r},
        ∫ y in gridCube h α.1,
          (pLaplaceVec p (φ (x + y) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) /
            ‖y‖ ^ ((d : ℝ) + s * p) := by
  have hd_fin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp [hd]
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((d : ℝ) + s * p)
  have hf_half : IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))ᶜ volume := by
    simpa [f, finrank_euclideanSpace_fin] using
      integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove
        (E := EuclideanSpace ℝ (Fin d)) hd_fin hs₀ hp (half_pos hr) x hφ_meas hbdd
  have hf_til : IntegrableOn f (tilingBall (d := d) h r)ᶜ volume :=
    hf_half.mono_set fun y hy ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact half_radius_le_norm_of_notMem_tilingBall hh hy
  have hpart := compl_tilingBall_eq_iUnion_gridCube (d := d) hh r
  have hdisj : Pairwise (Disjoint on fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
      gridCube h α.1) := fun _ _ hne ↦ pairwise_disjoint_gridCube hh (fun h ↦ hne (Subtype.ext h))
  have hint_union : IntegrableOn f
      (⋃ α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r}, gridCube h α.1) volume :=
    hpart ▸ hf_til
  have htil_tsum : tilingTailIntegral s p φ h r x =
      ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r}, ∫ y in gridCube h α.1, f y := by
    rw [tilingTailIntegral_eq_integral hd hs₀ hp hh hr hφ_meas hbdd x, hpart]
    exact integral_iUnion (fun α ↦ measurableSet_gridCube h α.1) hdisj hint_union
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg (φ x)).trans (hM ⟨x, mem_univ x, rfl⟩)
  have hJ_bd (z : EuclideanSpace ℝ (Fin d)) : |pLaplaceVec p (φ z - φ x)| ≤ (2 * M) ^ (p - 1) := by
    rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
    exact (abs_sub _ _).trans (by linarith [hM ⟨z, mem_univ z, rfl⟩, hM ⟨x, mem_univ x, rfl⟩])
  let emb : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} → {α : Fin d → ℤ // α ≠ 0} :=
    fun α ↦ ⟨α.1, fun h0 ↦ α.2 (by simp [h0, hr])⟩
  have hinj : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : {α : Fin d → ℤ // α ≠ 0} ↦ z.1) h)
  have hsum_W : Summable fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
      tailWeightInt s p h α.1 := by
    have h' := (summable_tailWeightInt (d := d) hd (s := s) (p := p)
      (mul_pos hs₀ (zero_lt_one.trans hp)) hh).comp_injective hinj
    simpa only [Function.comp_def, emb] using h'
  have hsum_til : Summable fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
      ∫ y in gridCube h α.1, f y := by
    refine Summable.of_norm_bounded (hsum_W.mul_left ((2 * M) ^ (p - 1))) fun α ↦ ?_
    have hne : α.1 ≠ 0 := fun h0 ↦ α.2 (by simp [h0, hr])
    have hint_g :=
      (integrableOn_inv_norm_rpow_gridCube (d := d) hh hne ((d : ℝ) + s * p)).const_mul
        ((2 * M) ^ (p - 1))
    have hint_f : IntegrableOn f (gridCube h α.1) volume :=
      hf_til.mono_set (fun y hy ↦ by rw [hpart]; exact mem_iUnion.mpr ⟨α, hy⟩)
    calc ‖∫ y in gridCube h α.1, f y‖
        ≤ ∫ y in gridCube h α.1, ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in gridCube h α.1, (2 * M) ^ (p - 1) * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹ := by
          refine setIntegral_mono_on hint_f.norm hint_g (measurableSet_gridCube h α.1)
            fun y _ ↦ ?_
          dsimp only [f]
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
            div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hJ_bd (x + y))
            (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
      _ = (2 * M) ^ (p - 1) * tailWeightInt s p h α.1 := by
          rw [integral_const_mul, tailWeightInt_def]
  have hsum_disc : Summable fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightInt s p h α.1 :=
    Summable.of_norm_bounded (hsum_W.mul_left ((2 * M) ^ (p - 1))) fun α ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (tailWeightInt_nonneg s p h α.1)]
      exact mul_le_mul_of_nonneg_right (hJ_bd _) (tailWeightInt_nonneg s p h α.1)
  rw [htil_tsum, discreteTailSumInt_def, ← hsum_til.tsum_sub hsum_disc]
  refine tsum_congr fun α ↦ ?_
  have hne : α.1 ≠ 0 := fun h0 ↦ α.2 (by simp [h0, hr])
  have hint_Q : IntegrableOn f (gridCube h α.1) volume :=
    hf_til.mono_set (fun y hy ↦ by rw [hpart]; exact mem_iUnion.mpr ⟨α, hy⟩)
  have hint_W : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹)
      (gridCube h α.1) volume :=
    (integrableOn_inv_norm_rpow_gridCube (d := d) hh hne ((d : ℝ) + s * p)).const_mul
      (pLaplaceVec p (φ (x + gridPoint h α.1) - φ x))
  rw [tailWeightInt_def, ← integral_const_mul, ← integral_sub hint_Q hint_W]
  refine setIntegral_congr_fun (measurableSet_gridCube h α.1) fun y _ ↦ ?_
  dsimp only [f]; ring

/-- Joint summability of the exterior `tailWeightInt` and `tailWeightMid` series for bounded `φ`. -/
theorem summable_discreteTailSumMid_diff (hd : 1 ≤ d) {s p h r : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) (hh : 0 < h) (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
        pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightInt s p h α.1) ∧
      Summable (fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
        pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightMid s p h α.1) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg (φ x)).trans (hM ⟨x, mem_univ x, rfl⟩)
  have hJ_bd (α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r}) :
      |pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)| ≤ (2 * M) ^ (p - 1) := by
    rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
    exact (abs_sub _ _).trans
      (by linarith [hM ⟨x + gridPoint h α.1, mem_univ _, rfl⟩, hM ⟨x, mem_univ x, rfl⟩])
  let emb : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} → {α : Fin d → ℤ // α ≠ 0} :=
    fun α ↦ ⟨α.1, fun h0 ↦ α.2 (by simp [h0, hr])⟩
  have hinj : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : {α : Fin d → ℤ // α ≠ 0} ↦ z.1) h)
  have hsum_W : Summable fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
      tailWeightInt s p h α.1 := by
    have h' := (summable_tailWeightInt (d := d) hd (s := s) (p := p)
      (mul_pos hs₀ (zero_lt_one.trans hp)) hh).comp_injective hinj
    simpa only [Function.comp_def, emb] using h'
  have hsum1 : Summable fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightInt s p h α.1 :=
    Summable.of_norm_bounded (hsum_W.mul_left ((2 * M) ^ (p - 1))) fun α ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (tailWeightInt_nonneg s p h α.1)]
      exact mul_le_mul_of_nonneg_right (hJ_bd α) (tailWeightInt_nonneg s p h α.1)
  have hsum2 : Summable fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightMid s p h α.1 := by
    let κ : ℝ := (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p)
    refine Summable.of_norm_bounded (hsum_W.mul_left ((2 * M) ^ (p - 1) * κ)) fun α ↦ ?_
    have hne : α.1 ≠ 0 := fun h0 ↦ α.2 (by simp [h0, hr])
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (tailWeightMid_nonneg hh.le s p α.1)]
    have hsp : 0 ≤ (d : ℝ) + s * p :=
      add_nonneg (Nat.cast_nonneg d) (mul_nonneg hs₀.le (by linarith))
    have hw := tailWeightMid_le_mul_tailWeightInt (d := d) (s := s) (p := p) hh hsp hne
    calc |pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)| * tailWeightMid s p h α.1
        ≤ (2 * M) ^ (p - 1) * (κ * tailWeightInt s p h α.1) :=
          mul_le_mul (hJ_bd α) hw (tailWeightMid_nonneg hh.le s p α.1)
            (Real.rpow_nonneg (mul_nonneg zero_le_two hM0) _)
      _ = ((2 * M) ^ (p - 1) * κ) * tailWeightInt s p h α.1 := by ring
  exact ⟨hsum1, hsum2⟩

/-- Exact termwise decomposition of `discreteTailSumInt - discreteTailSumMid`. -/
theorem discreteTailSumInt_sub_discreteTailSumMid_eq (hd : 1 ≤ d) {s p h r : ℝ}
    (hs₀ : 0 < s) (hp : 1 < p) (hh : 0 < h) (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    discreteTailSumInt s p φ h r x - discreteTailSumMid s p φ h r x =
      ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 r},
        pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) *
          (tailWeightInt s p h α.1 - tailWeightMid s p h α.1) := by
  obtain ⟨hsum1, hsum2⟩ := summable_discreteTailSumMid_diff hd hs₀ hp hh hr hbdd x
  rw [discreteTailSumInt_def, discreteTailSumMid_def, ← hsum1.tsum_sub hsum2]
  exact tsum_congr fun α ↦ by ring

private theorem smul_mem_gridCube_zero {h : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ gridCube h 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • z ∈ gridCube h 0 := by
  rw [mem_gridCube_iff]; intro i
  have hi := mem_gridCube_iff.mp hz i
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add] at hi ⊢
  rw [PiLp.smul_apply, smul_eq_mul]
  rcases le_total 0 (z i) with hz0 | hz0
  · constructor
    · have hh : 0 ≤ h := by linarith [hi.1, hi.2]
      linarith [mul_nonneg ht0 hz0]
    · exact (mul_le_of_le_one_left hz0 ht1).trans_lt hi.2
  · constructor
    · exact hi.1.trans (by nlinarith)
    · have hh : 0 < h := by linarith [hi.1, hi.2]
      exact (mul_nonpos_of_nonneg_of_nonpos ht0 hz0).trans_lt (by linarith)

private theorem norm_add_smul_ge_half_of_mem_gridCube {h : ℝ} (hh : 0 ≤ h)
    {α : Fin d → ℤ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ gridCube h 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖gridPoint h α‖ / 2 ≤ ‖gridPoint h α + t • z‖ := by
  refine norm_gridPoint_div_two_le_norm_of_mem_gridCube hh (mem_gridCube_iff.mpr fun i ↦ ?_)
  have htz := mem_gridCube_iff.mp (smul_mem_gridCube_zero hz ht0 ht1) i
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add] at htz
  rw [PiLp.add_apply, gridPoint_apply]
  exact ⟨by linarith [htz.1], by linarith [htz.2]⟩

private theorem norm_add_smul_sq_eq (y z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖y + t • z‖ ^ 2 = ‖y‖ ^ 2 + 2 * t * ⟪y, z⟫_ℝ + t ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  ring

/-- First-order MVT bound `|(‖y_α + z‖^q)⁻¹ - (‖y_α‖^q)⁻¹| ≤ C_q h ‖y_α‖^{-(q + 1)}` on
`gridCube h 0`. -/
theorem abs_inv_norm_rpow_sub_le {q h : ℝ} (hq : 0 ≤ q) (hh : 0 < h)
    {α : Fin d → ℤ} (hα : α ≠ 0) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ gridCube h 0) :
    |(‖gridPoint h α + z‖ ^ q)⁻¹ - (‖gridPoint h α‖ ^ q)⁻¹| ≤
      (q * 2 ^ (q + 1) * (Real.sqrt d / 2)) * h * ‖gridPoint h α‖ ^ (-(q + 1)) := by
  set y := gridPoint h α
  have hy_pos : 0 < ‖y‖ := hh.trans_le (le_norm_gridPoint_of_ne_zero hh.le hα)
  let g : ℝ → ℝ := fun t ↦ ‖y‖ ^ 2 + 2 * t * ⟪y, z⟫_ℝ + t ^ 2 * ‖z‖ ^ 2
  let g' : ℝ → ℝ := fun t ↦ 2 * ⟪y, z⟫_ℝ + 2 * t * ‖z‖ ^ 2
  let ψ : ℝ → ℝ := fun t ↦ (g t) ^ (-q / 2)
  let ψ' : ℝ → ℝ := fun t ↦ (-q / 2) * (g t) ^ (-q / 2 - 1) * g' t
  have hg_val (t : ℝ) : g t = ‖y + t • z‖ ^ 2 := (norm_add_smul_sq_eq y z t).symm
  have hg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, (‖y‖ / 2) ^ 2 ≤ g t := fun t ht ↦ by
    rw [hg_val t]
    exact pow_le_pow_left₀ (by positivity)
      (norm_add_smul_ge_half_of_mem_gridCube hh.le hz ht.1 ht.2) 2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hg0 : g t ≠ 0 := (lt_of_lt_of_le (by positivity) (hg_pos t ht)).ne'
    have hdg : HasDerivAt g (g' t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ‖y‖ ^ 2 + 2 * s * ⟪y, z⟫_ℝ) (2 * ⟪y, z⟫_ℝ) t :=
        ((((hasDerivAt_id t).const_mul 2).mul_const ⟪y, z⟫_ℝ).const_add (‖y‖ ^ 2)).congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖z‖ ^ 2) (2 * t * ‖z‖ ^ 2) t :=
        (((hasDerivAt_id t).pow 2).mul_const (‖z‖ ^ 2)).congr_deriv (by simp)
      exact h1.add h2
    exact (hdg.rpow_const (Or.inl hg0)).congr_deriv (by dsimp [ψ']; ring)
  have hz_le : ‖z‖ ≤ (Real.sqrt d / 2) * h := by
    simpa using norm_sub_gridPoint_le_of_mem_gridCube (α := 0) hz
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖ψ' t‖ ≤ (q * 2 ^ (q + 1) * (Real.sqrt d / 2)) * h * ‖y‖ ^ (-(q + 1)) := fun t ht ↦ by
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hn_lo : ‖y‖ / 2 ≤ ‖y + t • z‖ :=
      norm_add_smul_ge_half_of_mem_gridCube hh.le hz ht_cc.1 ht_cc.2
    have hn_pos : 0 < ‖y + t • z‖ := (half_pos hy_pos).trans_le hn_lo
    have hg_eq : g t = ‖y + t • z‖ ^ (2 : ℝ) := by rw [hg_val t, ← Real.rpow_two]
    have hg'_eq : g' t = 2 * ⟪y + t • z, z⟫_ℝ := by
      dsimp [g']; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    have hg_pow : (g t) ^ (-q / 2 - 1) = ‖y + t • z‖ ^ (-q - 2) := by
      rw [hg_eq, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    have hg'_bd : |g' t| ≤ 2 * ‖y + t • z‖ * ‖z‖ := by
      rw [hg'_eq, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
    have hq_abs : |-q / 2| = q / 2 := by rw [neg_div, abs_neg, abs_of_nonneg (by linarith)]
    rw [Real.norm_eq_abs]; dsimp [ψ']
    rw [abs_mul, abs_mul, hq_abs,
      abs_of_nonneg (Real.rpow_nonneg ((sq_nonneg _).trans (hg_pos t ht_cc)) _)]
    have h1 : (q / 2) * (g t) ^ (-q / 2 - 1) * |g' t| ≤
        q * ‖y + t • z‖ ^ (-(q + 1)) * ‖z‖ := by
      rw [hg_pow]
      have h2 := mul_le_mul_of_nonneg_left hg'_bd
        (mul_nonneg (div_nonneg hq zero_le_two)
          (Real.rpow_nonneg (norm_nonneg (y + t • z)) (-q - 2)))
      have hpow : ‖y + t • z‖ ^ (-q - 2) * ‖y + t • z‖ = ‖y + t • z‖ ^ (-(q + 1)) := by
        conv_rhs => rw [show -(q + 1) = (-q - 2) + 1 by ring]
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      calc (q / 2) * ‖y + t • z‖ ^ (-q - 2) * |g' t|
          ≤ (q / 2) * ‖y + t • z‖ ^ (-q - 2) * (2 * ‖y + t • z‖ * ‖z‖) := h2
        _ = q * (‖y + t • z‖ ^ (-q - 2) * ‖y + t • z‖) * ‖z‖ := by ring
        _ = q * ‖y + t • z‖ ^ (-(q + 1)) * ‖z‖ := by rw [hpow]
    have hn_pow : ‖y + t • z‖ ^ (-(q + 1)) ≤ 2 ^ (q + 1) * ‖y‖ ^ (-(q + 1)) := by
      refine (Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hn_lo (by linarith)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num),
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    calc (q / 2) * (g t) ^ (-q / 2 - 1) * |g' t|
        ≤ q * ‖y + t • z‖ ^ (-(q + 1)) * ‖z‖ := h1
      _ ≤ q * (2 ^ (q + 1) * ‖y‖ ^ (-(q + 1))) * ((Real.sqrt d / 2) * h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_pow hq) hz_le (norm_nonneg z) (by positivity)
      _ = (q * 2 ^ (q + 1) * (Real.sqrt d / 2)) * h * ‖y‖ ^ (-(q + 1)) := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbd 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hψ1 : ψ 1 = (‖y + z‖ ^ q)⁻¹ := by
    dsimp [ψ]; rw [hg_val 1, one_smul, ← Real.rpow_two ‖y + z‖,
      ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (-q / 2) = -q by ring,
      Real.rpow_neg (norm_nonneg _)]
  have hψ0 : ψ 0 = (‖y‖ ^ q)⁻¹ := by
    dsimp [ψ, g]; simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    rw [← Real.rpow_two ‖y‖, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℝ) * (-q / 2) = -q by ring, Real.rpow_neg (norm_nonneg _)]
  rw [Real.norm_eq_abs, hψ1, hψ0, sub_zero, mul_one] at hmvt
  exact hmvt

/-- Second-order symmetric cancellation bound on `|tailWeightInt - tailWeightMid|` when
`h ≤ ‖y_α‖ / (4 √d)`. -/
theorem abs_tailWeightInt_sub_tailWeightMid_le (hd : 1 ≤ d) {q h : ℝ} (hq : 0 ≤ q)
    (hh : 0 < h) {α : Fin d → ℤ} (hh_le : h ≤ ‖gridPoint h α‖ / (4 * Real.sqrt d)) :
    |tailWeightInt (q - d) 1 h α - tailWeightMid (q - d) 1 h α| ≤
      (q * (q + 3) * (8 / 7 : ℝ) ^ (q + 2) * ((d : ℝ) / 4)) * h ^ d * h ^ 2 *
        ‖gridPoint h α‖ ^ (-(q + 2)) := by
  set y := gridPoint h α
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hy_pos : 0 < ‖y‖ := by
    have := mul_pos hh (by positivity : 0 < 4 * Real.sqrt d)
    nlinarith [(le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt d)).mp hh_le]
  have hα : α ≠ 0 := fun h0 ↦ by simp [y, h0] at hy_pos
  have hq_exp : (d : ℝ) + (q - d) * 1 = q := by ring
  have hW_eq : tailWeightInt (q - d) 1 h α - tailWeightMid (q - d) 1 h α =
      (1 / 2) * ∫ z in gridCube h 0,
        ((‖y + z‖ ^ q)⁻¹ + (‖y - z‖ ^ q)⁻¹ - 2 * (‖y‖ ^ q)⁻¹) := by
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h 0) ≠ ⊤ := by
      rw [volume_gridCube hh.le]; exact ENNReal.ofReal_ne_top
    have hint_pos : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖y + z‖ ^ q)⁻¹)
        (gridCube h 0) volume := by
      have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ y + z) ⁻¹' gridCube h α = gridCube h 0 := by
        ext z
        simp only [mem_preimage, mem_gridCube_iff, PiLp.add_apply, Pi.zero_apply,
          Int.cast_zero, mul_zero, zero_sub, zero_add]
        exact forall_congr' fun i ↦ by
          have hyi : y i = h * (α i : ℝ) := gridPoint_apply h α i
          rw [hyi]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have h1 := ((measurePreserving_add_left volume y).integrableOn_comp_preimage
        (MeasurableEquiv.addLeft y).measurableEmbedding).mpr
        (integrableOn_inv_norm_rpow_gridCube (d := d) hh hα q)
      rwa [hpre] at h1
    have hae0 : ((fun z : EuclideanSpace ℝ (Fin d) ↦ -z) ⁻¹' gridCube h 0) =ᵐ[volume]
        gridCube h 0 := by
      simpa using neg_preimage_gridCube_ae_eq_tail (d := d) h 0
    have hint_neg : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖y - z‖ ^ q)⁻¹)
        (gridCube h 0) volume := by
      have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg _).measurableEmbedding).mpr hint_pos
      exact (h1.congr_set_ae hae0.symm).congr_fun
        (fun z _ ↦ by simp [sub_eq_add_neg]) (measurableSet_gridCube h 0)
    have hsymm : ∫ z in gridCube h 0, (‖y + z‖ ^ q)⁻¹ =
        (1 / 2) * ∫ z in gridCube h 0, ((‖y + z‖ ^ q)⁻¹ + (‖y - z‖ ^ q)⁻¹) := by
      have heq : ∫ z in gridCube h 0, (‖y - z‖ ^ q)⁻¹ =
          ∫ z in gridCube h 0, (‖y + z‖ ^ q)⁻¹ := by
        have hcongr : ∀ z : EuclideanSpace ℝ (Fin d), (‖y - z‖ ^ q)⁻¹ = (‖y + -z‖ ^ q)⁻¹ :=
          fun z ↦ by simp [sub_eq_add_neg]
        simp_rw [hcongr]
        have hae0' :
            ((Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹' gridCube h 0)
              =ᵐ[volume] gridCube h 0 := hae0
        rw [← setIntegral_congr_set hae0']
        exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
          (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖y + z‖ ^ q)⁻¹) (gridCube h 0)
      rw [integral_add hint_pos hint_neg, heq]; ring
    have hconst : tailWeightMid (q - d) 1 h α =
        (1 / 2) * ∫ _ in gridCube (d := d) h 0, 2 * (‖y‖ ^ q)⁻¹ := by
      rw [tailWeightMid_def, hq_exp, setIntegral_const, smul_eq_mul,
        volume_real_gridCube hh.le 0, div_eq_mul_inv]; ring
    have hsub := (integral_sub (hint_pos.add hint_neg)
      (integrableOn_const (C := 2 * (‖y‖ ^ q)⁻¹) hfin)).symm
    simp only [Pi.add_apply] at hsub
    rw [tailWeightInt_def, hq_exp, setIntegral_gridCube_eq_zero h α, hsymm, hconst, ← mul_sub,
      hsub]
  have hpt : ∀ z ∈ gridCube h 0,
      |(‖y + z‖ ^ q)⁻¹ + (‖y - z‖ ^ q)⁻¹ - 2 * (‖y‖ ^ q)⁻¹| ≤
        2 * (q * (q + 3) * (8 / 7 : ℝ) ^ (q + 2) * ((d : ℝ) / 4)) * h ^ 2 * ‖y‖ ^ (-(q + 2)) := by
    intro z hz
    have hz_le : ‖z‖ ≤ (Real.sqrt d / 2) * h := by
      simpa using norm_sub_gridPoint_le_of_mem_gridCube (α := 0) hz
    have hz_y : ‖z‖ ≤ ‖y‖ / 8 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt d)).mp hh_le
      nlinarith
    have hz_sq : ‖z‖ ^ 2 ≤ ((d : ℝ) / 4) * h ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg z) hz_le 2).trans_eq
        (by rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
    let g : ℝ → ℝ := fun t ↦ ‖y‖ ^ 2 + 2 * t * ⟪y, z⟫_ℝ + t ^ 2 * ‖z‖ ^ 2
    let g' : ℝ → ℝ := fun t ↦ 2 * ⟪y, z⟫_ℝ + 2 * t * ‖z‖ ^ 2
    let ψ : ℝ → ℝ := fun t ↦ (g t) ^ (-q / 2)
    let ψ' : ℝ → ℝ := fun t ↦ (-q / 2) * (g t) ^ (-q / 2 - 1) * g' t
    let ψ'' : ℝ → ℝ := fun t ↦
      (-q / 2) * (-q / 2 - 1) * (g t) ^ (-q / 2 - 2) * g' t ^ 2 +
        (-q / 2) * (g t) ^ (-q / 2 - 1) * (2 * ‖z‖ ^ 2)
    have hg_val (t : ℝ) : g t = ‖y + t • z‖ ^ 2 := (norm_add_smul_sq_eq y z t).symm
    have hn_lo : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (7 / 8 : ℝ) * ‖y‖ ≤ ‖y + t • z‖ := fun t ht ↦ by
      have htz : ‖t • z‖ ≤ ‖y‖ / 8 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg z) (abs_le.mpr ht)).trans hz_y
      have htri := norm_sub_le (y + t • z) (t • z)
      rw [add_sub_cancel_right] at htri
      linarith
    have hg_pos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < g t := fun t ht ↦ by
      rw [hg_val t]
      exact sq_pos_of_pos ((by positivity : 0 < (7 / 8 : ℝ) * ‖y‖).trans_le (hn_lo t ht))
    have hdg_fn : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ‖y‖ ^ 2 + 2 * s * ⟪y, z⟫_ℝ) (2 * ⟪y, z⟫_ℝ) t :=
        ((((hasDerivAt_id t).const_mul 2).mul_const ⟪y, z⟫_ℝ).const_add (‖y‖ ^ 2)).congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖z‖ ^ 2) (2 * t * ‖z‖ ^ 2) t :=
        (((hasDerivAt_id t).pow 2).mul_const (‖z‖ ^ 2)).congr_deriv (by simp)
      exact h1.add h2
    have hderiv1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦
      ((hdg_fn t).rpow_const (Or.inl (hg_pos t ht).ne')).congr_deriv (by dsimp [ψ']; ring)
    have hderiv2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := fun t ht ↦ by
      have hg0 : g t ≠ 0 := (hg_pos t ht).ne'
      have hdg' : HasDerivAt g' (2 * ‖z‖ ^ 2) t :=
        ((((hasDerivAt_id t).const_mul 2).mul_const (‖z‖ ^ 2)).const_add
          (2 * ⟪y, z⟫_ℝ)).congr_deriv (by simp)
      have hpow := ((hdg_fn t).rpow_const (p := -q / 2 - 1) (Or.inl hg0)).const_mul (-q / 2)
      refine (hpow.mul hdg').congr_deriv ?_
      dsimp [ψ'']; rw [show -q / 2 - 1 - 1 = -q / 2 - 2 by ring]; ring
    let M₂ := (q * (q + 3) * (8 / 7 : ℝ) ^ (q + 2) * ((d : ℝ) / 4)) * h ^ 2 * ‖y‖ ^ (-(q + 2))
    have hbd2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ'' t| ≤ M₂ := fun t ht ↦ by
      have hn_pos : 0 < ‖y + t • z‖ :=
        (by positivity : 0 < (7 / 8 : ℝ) * ‖y‖).trans_le (hn_lo t ht)
      have hg_eq : g t = ‖y + t • z‖ ^ (2 : ℝ) := by rw [hg_val t, ← Real.rpow_two]
      have hg'_eq : g' t = 2 * ⟪y + t • z, z⟫_ℝ := by
        dsimp [g']; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
      have hg'_sq : g' t ^ 2 ≤ 4 * ‖y + t • z‖ ^ 2 * ‖z‖ ^ 2 := by
        rw [hg'_eq]
        have h1 : |2 * ⟪y + t • z, z⟫_ℝ| ≤ 2 * ‖y + t • z‖ * ‖z‖ := by
          rw [abs_mul, abs_of_pos zero_lt_two, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)
      have hp1 : (g t) ^ (-q / 2 - 1) = ‖y + t • z‖ ^ (-q - 2) := by
        rw [hg_eq, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      have hp2 : (g t) ^ (-q / 2 - 2) = ‖y + t • z‖ ^ (-q - 4) := by
        rw [hg_eq, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      have hp_comb : ‖y + t • z‖ ^ (-q - 4) * ‖y + t • z‖ ^ 2 = ‖y + t • z‖ ^ (-(q + 2)) := by
        rw [← Real.rpow_two ‖y + t • z‖, ← Real.rpow_add hn_pos]; congr 1; ring
      have hterm1 : |(-q / 2) * (-q / 2 - 1) * (g t) ^ (-q / 2 - 2) * g' t ^ 2| ≤
          q * (q + 2) * ‖y + t • z‖ ^ (-(q + 2)) * ‖z‖ ^ 2 := by
        have hc : |(-q / 2) * (-q / 2 - 1)| = q * (q + 2) / 4 := by
          rw [show (-q / 2) * (-q / 2 - 1) = q * (q + 2) / 4 by ring,
            abs_of_nonneg (by positivity)]
        rw [abs_mul, abs_mul, hc, abs_of_nonneg (Real.rpow_nonneg (hg_pos t ht).le _),
          abs_of_nonneg (sq_nonneg _)]
        calc (q * (q + 2) / 4) * (g t) ^ (-q / 2 - 2) * g' t ^ 2
            ≤ (q * (q + 2) / 4) * ‖y + t • z‖ ^ (-q - 4) * (4 * ‖y + t • z‖ ^ 2 * ‖z‖ ^ 2) := by
              rw [hp2]; exact mul_le_mul_of_nonneg_left hg'_sq (by positivity)
          _ = q * (q + 2) * (‖y + t • z‖ ^ (-q - 4) * ‖y + t • z‖ ^ 2) * ‖z‖ ^ 2 := by ring
          _ = q * (q + 2) * ‖y + t • z‖ ^ (-(q + 2)) * ‖z‖ ^ 2 := by rw [hp_comb]
      have hq_abs : |-q / 2| = q / 2 := by
        rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hq zero_le_two)]
      have hterm2 : |(-q / 2) * (g t) ^ (-q / 2 - 1) * (2 * ‖z‖ ^ 2)| =
          q * ‖y + t • z‖ ^ (-(q + 2)) * ‖z‖ ^ 2 := by
        rw [abs_mul, abs_mul, hq_abs,
          abs_of_nonneg (Real.rpow_nonneg (hg_pos t ht).le _),
          abs_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _)), hp1,
          show -q - 2 = -(q + 2) by ring]; ring
      have hn_pow : ‖y + t • z‖ ^ (-(q + 2)) ≤ (8 / 7 : ℝ) ^ (q + 2) * ‖y‖ ^ (-(q + 2)) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) (hn_lo t ht) (by linarith)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) hy_pos.le,
          show ((7 / 8 : ℝ)) ^ (-(q + 2)) = (8 / 7 : ℝ) ^ (q + 2) by
            rw [show (8 / 7 : ℝ) = (7 / 8)⁻¹ by norm_num, Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by positivity)]]
      dsimp only [ψ'', M₂]
      refine ((abs_add_le _ _).trans (add_le_add hterm1 hterm2.le)).trans ?_
      rw [show q * (q + 2) * ‖y + t • z‖ ^ (-(q + 2)) * ‖z‖ ^ 2 +
          q * ‖y + t • z‖ ^ (-(q + 2)) * ‖z‖ ^ 2 =
          q * (q + 3) * ‖y + t • z‖ ^ (-(q + 2)) * ‖z‖ ^ 2 by ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hn_pow (by positivity)) hz_sq (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    let H : ℝ → ℝ := fun t ↦ ψ t + ψ (-t) - 2 * ψ 0
    have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (ψ' t - ψ' (-t)) t := fun t ht ↦ by
      have h1 := hderiv1 t ⟨by linarith [ht.1], ht.2⟩
      have h2 := (hderiv1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
        (hasDerivAt_neg t)
      exact ((h1.add h2).sub (hasDerivAt_const t (2 * ψ 0))).congr_deriv (by ring)
    have hH_bd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖ψ' t - ψ' (-t)‖ ≤ 2 * M₂ := fun t ht ↦ by
      have ht_ge : -t ≤ t := by linarith [ht.1]
      have hmvt' := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ') (f' := ψ'')
        (a := -t) (b := t)
        (fun s hs ↦
          (hderiv2 s ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.2]⟩).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact hbd2 s ⟨by linarith [hs.1, ht.2], by linarith [hs.2.le, ht.2]⟩)
        t (Set.right_mem_Icc.mpr ht_ge)
      rw [sub_neg_eq_add] at hmvt'
      have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
      exact hmvt'.trans
        ((mul_le_mul_of_nonneg_left (by linarith [ht.2] : t + t ≤ 2) hM₂_nn).trans_eq (by ring))
    have hmvtH := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht ↦ (hH_deriv t ht).hasDerivWithinAt) hH_bd 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hH0 : H 0 = 0 := by dsimp [H]; ring
    have hψ1 : ψ 1 = (‖y + z‖ ^ q)⁻¹ := by
      dsimp [ψ]; rw [hg_val 1, one_smul, ← Real.rpow_two ‖y + z‖,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (-q / 2) = -q by ring,
        Real.rpow_neg (norm_nonneg _)]
    have hψm1 : ψ (-1) = (‖y - z‖ ^ q)⁻¹ := by
      dsimp [ψ]; rw [hg_val (-1), neg_one_smul, ← sub_eq_add_neg, ← Real.rpow_two ‖y - z‖,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (-q / 2) = -q by ring,
        Real.rpow_neg (norm_nonneg _)]
    have hψ0 : ψ 0 = (‖y‖ ^ q)⁻¹ := by
      dsimp [ψ, g]; simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      rw [← Real.rpow_two ‖y‖, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℝ) * (-q / 2) = -q by ring, Real.rpow_neg (norm_nonneg _)]
    rw [hH0, sub_zero, sub_zero, mul_one, Real.norm_eq_abs] at hmvtH
    dsimp [H, M₂] at hmvtH; rw [hψ1, hψm1, hψ0] at hmvtH
    exact hmvtH.trans_eq (by ring)
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h 0) < ⊤ := by
    rw [volume_gridCube hh.le]; exact ENNReal.ofReal_lt_top
  have hnorm := norm_setIntegral_le_of_norm_le_const
    (C := 2 * (q * (q + 3) * (8 / 7 : ℝ) ^ (q + 2) * ((d : ℝ) / 4)) * h ^ 2 * ‖y‖ ^ (-(q + 2)))
    hfin fun z hz ↦ by rw [Real.norm_eq_abs]; exact hpt z hz
  rw [Real.norm_eq_abs, volume_real_gridCube hh.le 0] at hnorm
  rw [hW_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans_eq (by ring)

end ExteriorDecompAndKernels

end Papers.arxiv_2303_02502

end
