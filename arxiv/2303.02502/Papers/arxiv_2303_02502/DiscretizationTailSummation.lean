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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exterior Lattice Annulus Summation and One-Dimensional Radial Bounds

Outer-region (`R_in ≤ ‖y_α‖`) and inner-annulus (`r ≤ ‖y_α‖ < R_in`) grid summation bounds
against radial integrals on `EuclideanSpace ℝ (Fin d)`, together with sharp `1D` radial bounds
avoiding logarithmic losses at critical exponents under standard Lean axioms.

## Main declarations

* `tsum_norm_gridPoint_rpow_outer_le`: `O(R_in^{-(q - d)})` outer lattice sum bound for `d < q`.
* `tsum_norm_gridPoint_rpow_inner_le`: inner-annulus lattice sum bound by `∫_{r/4}^1 t^{d - 1 + β}`.
* `integral_rpow_sub_one_r_div_four_one_le`, `integral_rpow_sub_one_r_div_four_one_le'`:
  `1D` radial estimates `h^2 ∫_{r/4}^1 t^{ν - 1} dt ≤ C * (if 0 ≤ ν then h else h r^ν)` for
  `0 < h ≤ r / 4` and `0 < r < 1`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  radial annulus bounds in `\label{estT1}` and `\label{estT2}` (lines 1236–1293).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

section AnnulusAndRadial

variable {d : ℕ}

private theorem integrableOn_inv_norm_rpow_compl_closedBall_tail (hd : 1 ≤ d) {q R : ℝ}
    (hq : 0 < q) (hR : 0 < R) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ ((d : ℝ) + q))⁻¹)
      (Metric.closedBall 0 R)ᶜ volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (-((d : ℝ) + q)))
      (Metric.closedBall 0 R)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR, finrank_euclideanSpace_fin]
    linarith
  exact h1.congr_fun (fun y _ ↦ Real.rpow_neg (norm_nonneg y) _)
    isClosed_closedBall.measurableSet.compl

private theorem integral_inv_norm_rpow_compl_closedBall_tail (hd : 1 ≤ d) {q R : ℝ}
    (hq : 0 < q) (hR : 0 < R) :
    ∫ y in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        (‖y‖ ^ ((d : ℝ) + q))⁻¹ =
      ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) / q) *
        R ^ (-q) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let f : ℝ → ℝ := (Set.Ioi R).indicator fun t ↦ t ^ (-((d : ℝ) + q))
  have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ ((d : ℝ) + q))⁻¹) = fun y ↦ f ‖y‖ := by
    ext y; by_cases hy : R < ‖y‖
    · rw [indicator_of_mem (by simpa using hy)]; dsimp [f]
      rw [indicator_of_mem (hy : ‖y‖ ∈ Set.Ioi R), ← Real.rpow_neg (norm_nonneg y)]
    · rw [indicator_of_notMem (by simpa using hy)]; dsimp [f]
      rw [indicator_of_notMem (hy : ‖y‖ ∉ Set.Ioi R)]
  rw [← integral_indicator isClosed_closedBall.measurableSet.compl, hind,
    MeasureTheory.integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  have hrad_eq : Set.EqOn (fun t : ℝ ↦ t ^ (d - 1) • f t)
      ((Set.Ioi R).indicator fun t ↦ t ^ (-1 - q)) (Set.Ioi 0) := fun t (_ : 0 < t) ↦ by
    simp only [f, Set.indicator_apply, smul_eq_mul]; split_ifs with hI
    · rw [← Real.rpow_natCast t (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add ‹0 < t›]
      congr 1; ring
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq, setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right hR.le,
    integral_Ioi_rpow_of_lt (by linarith : -1 - q < -1) hR]
  simp only [nsmul_eq_mul, smul_eq_mul, show -1 - q + 1 = -q by ring]; field_simp [hq.ne']

private theorem integral_norm_rpow_annulus_tail (hd : 1 ≤ d) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) (β : ℝ) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁, ‖y‖ ^ β =
      (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        ∫ t in R₁..R₂, t ^ ((d : ℝ) - 1 + β) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let f : ℝ → ℝ := (Set.Ioo R₁ R₂).indicator fun t ↦ t ^ β
  have hind : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁).indicator
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ β) = fun y ↦ f ‖y‖ := by
    ext y; by_cases hy : ‖y‖ ∈ Set.Ioo R₁ R₂
    · have hm : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁ :=
        ⟨mem_ball_zero_iff.mpr hy.2, by simpa using hy.1⟩
      rw [indicator_of_mem hm]; dsimp [f]; rw [indicator_of_mem hy]
    · have hnm : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁ :=
        fun ⟨h2, h1⟩ ↦ hy ⟨by simpa using h1, mem_ball_zero_iff.mp h2⟩
      rw [indicator_of_notMem hnm]; dsimp [f]; rw [indicator_of_notMem hy]
  rw [← integral_indicator (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet),
    hind, MeasureTheory.integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  have hrad_eq : Set.EqOn (fun t : ℝ ↦ t ^ (d - 1) • f t)
      ((Set.Ioo R₁ R₂).indicator fun t ↦ t ^ ((d : ℝ) - 1 + β)) (Set.Ioi 0) :=
    fun t (_ : 0 < t) ↦ by
      simp only [f, Set.indicator_apply, smul_eq_mul]; split_ifs with hmem
      · rw [← Real.rpow_natCast t (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add ‹0 < t›]
      · simp
  have hsub_Ioi : Set.Ioo R₁ R₂ ⊆ Set.Ioi 0 := fun _ ht ↦ hR₁.trans ht.1
  rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr hsub_Ioi, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR₁₂]
  simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem summable_and_tsum_gridCube_le_tail {ι : Type*} (emb : ι → Fin d → ℤ)
    (hinj : Function.Injective emb) {h : ℝ} (hh : 0 < h)
    {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hg_int : IntegrableOn g U volume)
    (hsub : ∀ z, gridCube h (emb z) ⊆ U) :
    Summable (fun z : ι ↦ ∫ y in gridCube h (emb z), g y) ∧
      (∑' z : ι, ∫ y in gridCube h (emb z), g y) ≤ ∫ y in U, g y := by
  let F : ι → ℝ := fun z ↦ ∫ y in gridCube h (emb z), g y
  have hF_nn : 0 ≤ F := fun z ↦ setIntegral_nonneg (measurableSet_gridCube h _) fun y _ ↦ hg_nn y
  have hfin_le : ∀ u : Finset ι, (∑ z ∈ u, F z) ≤ ∫ y in U, g y := fun u ↦ by
    have hdisj : Set.Pairwise (↑u) (Disjoint on fun z : ι ↦ gridCube h (emb z)) :=
      fun _ _ _ _ hab ↦ pairwise_disjoint_gridCube hh (hinj.ne hab)
    dsimp [F]; rw [← integral_biUnion_finset u (fun z _ ↦ measurableSet_gridCube h _) hdisj
      (fun z _ ↦ hg_int.mono_set (hsub z))]
    exact setIntegral_mono_set hg_int (ae_of_all _ hg_nn)
      (ae_of_all _ (Set.iUnion₂_subset fun z _ ↦ hsub z))
  exact ⟨summable_of_sum_le (f := F) hF_nn hfin_le, Real.tsum_le_of_sum_le (f := F) hF_nn hfin_le⟩

/-- Outer-region lattice sum bound `∑'_{R_in ≤ ‖y_α‖} h^d ‖y_α‖^{-q} ≤ C R_in^{-(q - d)}`. -/
theorem tsum_norm_gridPoint_rpow_outer_le (hd : 1 ≤ d) {h R_in q : ℝ}
    (hh : 0 < h) (hR : 0 < R_in) (hq : (d : ℝ) < q) :
    (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
        h ^ d * ‖gridPoint h α.1‖ ^ (-q)) ≤
      ((1 + Real.sqrt d / 2) ^ q *
        ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) /
          (q - d)) * 4 ^ (q - d)) * R_in ^ (-(q - d)) := by
  let κ : ℝ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hq0 : 0 ≤ q := (Nat.cast_nonneg d).trans hq.le
  have hqd : 0 < q - d := sub_pos.mpr hq
  have hint_U := integrableOn_inv_norm_rpow_compl_closedBall_tail hd hqd
    (by positivity : 0 < R_in / 4)
  have hsub : ∀ α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
      gridCube (d := d) h α.1 ⊆ (Metric.closedBall 0 (R_in / 4))ᶜ := fun α y hy ↦ by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    linarith [α.2, norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hy]
  obtain ⟨hsum_g, hle_g⟩ := summable_and_tsum_gridCube_le_tail Subtype.val Subtype.coe_injective hh
    (U := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R_in / 4))ᶜ)
    (g := fun y ↦ (‖y‖ ^ ((d : ℝ) + (q - d)))⁻¹)
    (fun y ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)) hint_U hsub
  have hterm : ∀ α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
      h ^ d * ‖gridPoint h α.1‖ ^ (-q) ≤
        κ ^ q * ∫ y in gridCube h α.1, (‖y‖ ^ ((d : ℝ) + (q - d)))⁻¹ := fun α ↦ by
    have hα_ne : α.1 ≠ 0 := fun h0 ↦ by have := α.2; simp [h0] at this; linarith
    have hyα_pos : 0 < ‖gridPoint h α.1‖ := hR.trans_le α.2
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h α.1) ≠ ⊤ := by
      rw [volume_gridCube hh.le]; exact ENNReal.ofReal_ne_top
    rw [show h ^ d * ‖gridPoint h α.1‖ ^ (-q) =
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
    rw [show (d : ℝ) + (q - d) = q by ring]
    exact hinv ▸ mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg hκ_pos.le q)
  have hsum_lhs : Summable fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦
      h ^ d * ‖gridPoint h α.1‖ ^ (-q) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm (hsum_g.mul_left _)
  have hint_eval := integral_inv_norm_rpow_compl_closedBall_tail hd hqd
    (by positivity : 0 < R_in / 4)
  rw [show (R_in / 4) ^ (-(q - d)) = 4 ^ (q - d) * R_in ^ (-(q - d)) by
    rw [div_eq_mul_inv, Real.mul_rpow hR.le (by norm_num),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]] at hint_eval
  calc (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, h ^ d * ‖gridPoint h α.1‖ ^ (-q))
      ≤ ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          κ ^ q * ∫ y in gridCube h α.1, (‖y‖ ^ ((d : ℝ) + (q - d)))⁻¹ :=
        hsum_lhs.tsum_le_tsum hterm (hsum_g.mul_left _)
    _ = κ ^ q * ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          ∫ y in gridCube h α.1, (‖y‖ ^ ((d : ℝ) + (q - d)))⁻¹ :=
        hsum_g.tsum_mul_left (κ ^ q)
    _ ≤ κ ^ q * ∫ y in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R_in / 4))ᶜ,
          (‖y‖ ^ ((d : ℝ) + (q - d)))⁻¹ := mul_le_mul_of_nonneg_left hle_g (by positivity)
    _ = ((1 + Real.sqrt d / 2) ^ q *
          ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) /
            (q - d)) * 4 ^ (q - d)) * R_in ^ (-(q - d)) := by
        rw [hint_eval]; ring

/-- Inner-annulus lattice sum bound by the `1D` radial integral `∫_{r/4}^1 t^{d - 1 + β}`. -/
theorem tsum_norm_gridPoint_rpow_inner_le (hd : 1 ≤ d) {r h R_in β : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hh : 0 < h)
    (hRin_r : ∀ α : Fin d → ℤ, r ≤ ‖gridPoint h α‖ → ‖gridPoint h α‖ < R_in →
      ∀ y ∈ gridCube h α, ‖y‖ < 1) :
    (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
        h ^ d * ‖gridPoint h α.1‖ ^ β) ≤
      max ((2 : ℝ) ^ β) ((1 + Real.sqrt d / 2) ^ (-β)) *
        ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) *
        ∫ t in (r / 4)..1, t ^ ((d : ℝ) - 1 + β) := by
  let κ : ℝ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  let K_β : ℝ := max ((2 : ℝ) ^ β) (κ ^ (-β))
  have hK_nn : 0 ≤ K_β := le_max_of_le_left (Real.rpow_nonneg zero_le_two _)
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1 \ Metric.closedBall 0 (r / 4)
  have hr4_pos : 0 < r / 4 := by positivity
  have hr4_le : r / 4 ≤ 1 := by linarith
  have hfin_U : (volume : Measure (EuclideanSpace ℝ (Fin d))) U < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have hint_U : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ β) U volume := by
    refine Measure.integrableOn_of_bounded hfin_U.ne
      (measurable_norm.pow_const β).aestronglyMeasurable (M := max ((r / 4) ^ β) 1) ?_
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.diff
      isClosed_closedBall.measurableSet)] with y hy
    have hy1 : r / 4 < ‖y‖ := by simpa using hy.2
    have hy2 : ‖y‖ < 1 := by simpa using hy.1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hr4_pos.trans hy1).le β)]
    rcases le_total 0 β with hβ | hβ
    · exact ((Real.rpow_le_rpow (hr4_pos.trans hy1).le hy2.le hβ).trans_eq
        (Real.one_rpow β)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr4_pos hy1.le hβ).trans (le_max_left _ _)
  have hsub : ∀ α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
      gridCube (d := d) h α.1 ⊆ U := fun α y hy ↦ ⟨mem_ball_zero_iff.mpr
    (hRin_r α.1 α.2.1 α.2.2 y hy), by
      rw [mem_closedBall_zero_iff, not_le]
      linarith [α.2.1, norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hy]⟩
  obtain ⟨hsum_g, hle_g⟩ := summable_and_tsum_gridCube_le_tail Subtype.val Subtype.coe_injective hh
    (U := U) (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ β)
    (fun y ↦ Real.rpow_nonneg (norm_nonneg y) _) hint_U hsub
  have hterm : ∀ α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
      h ^ d * ‖gridPoint h α.1‖ ^ β ≤ K_β * ∫ y in gridCube h α.1, ‖y‖ ^ β := fun α ↦ by
    have hα_ne : α.1 ≠ 0 := fun h0 ↦ by have := α.2.1; simp [h0] at this; linarith
    have hyα_pos : 0 < ‖gridPoint h α.1‖ := hr0.trans_le α.2.1
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h α.1) ≠ ⊤ := by
      rw [volume_gridCube hh.le]; exact ENNReal.ofReal_ne_top
    rw [show h ^ d * ‖gridPoint h α.1‖ ^ β =
        ∫ _ in gridCube (d := d) h α.1, ‖gridPoint h α.1‖ ^ β by
      rw [setIntegral_const, smul_eq_mul, volume_real_gridCube hh.le α.1, mul_comm],
      ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_const hfin)
      ((hint_U.mono_set (hsub α)).const_mul _) (measurableSet_gridCube h α.1) fun y hy ↦ ?_
    have hy_pos : 0 < ‖y‖ := (half_pos hyα_pos).trans_le
      (norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hy)
    rcases le_total 0 β with hβ | hβ
    · have hle : ‖gridPoint h α.1‖ ^ β ≤ (2 : ℝ) ^ β * ‖y‖ ^ β :=
        (Real.rpow_le_rpow hyα_pos.le
          (by linarith [norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hy]) hβ).trans_eq
          (Real.mul_rpow zero_le_two hy_pos.le)
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy_pos.le _))
    · have hle := Real.rpow_le_rpow_of_nonpos hy_pos
        (norm_le_mul_norm_gridPoint_of_mem_gridCube hh.le hα_ne hy) hβ
      rw [Real.mul_rpow hκ_pos.le hyα_pos.le] at hle
      have hle2 : ‖gridPoint h α.1‖ ^ β ≤ κ ^ (-β) * ‖y‖ ^ β := by
        calc ‖gridPoint h α.1‖ ^ β
            = κ ^ (-β) * (κ ^ β * ‖gridPoint h α.1‖ ^ β) := by
              rw [← mul_assoc, ← Real.rpow_add hκ_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          _ ≤ κ ^ (-β) * ‖y‖ ^ β :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hκ_pos.le _)
      exact hle2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy_pos.le _))
  have hsum_lhs : Summable fun α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧
      ‖gridPoint h α‖ < R_in} ↦ h ^ d * ‖gridPoint h α.1‖ ^ β :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm (hsum_g.mul_left _)
  have h_ann := integral_norm_rpow_annulus_tail hd hr4_pos hr4_le β
  calc (∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          h ^ d * ‖gridPoint h α.1‖ ^ β)
      ≤ ∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          K_β * ∫ y in gridCube h α.1, ‖y‖ ^ β :=
        hsum_lhs.tsum_le_tsum hterm (hsum_g.mul_left _)
    _ = K_β * ∑' α : {α : Fin d → ℤ // r ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
          ∫ y in gridCube h α.1, ‖y‖ ^ β :=
        hsum_g.tsum_mul_left K_β
    _ ≤ K_β * ∫ y in U, ‖y‖ ^ β := mul_le_mul_of_nonneg_left hle_g hK_nn
    _ = max ((2 : ℝ) ^ β) ((1 + Real.sqrt d / 2) ^ (-β)) *
          ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) *
          ∫ t in (r / 4)..1, t ^ ((d : ℝ) - 1 + β) := by
        rw [h_ann]; dsimp [K_β, κ]; ring

/-- Log-free bound on `h ^ 2 * ∫ t in (r / 4)..1, t ^ (ν - 1)` for `0 < h ≤ r / 4`, `0 < r < 1`. -/
theorem integral_rpow_sub_one_r_div_four_one_le (ν : ℝ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < 1 → 0 < h → h ≤ r / 4 →
      h ^ 2 * ∫ t in (r / 4)..1, t ^ (ν - 1) ≤
        C * (if 0 ≤ ν + 1 then h else h * r ^ (ν + 1)) := by
  rcases lt_trichotomy ν 0 with hν | rfl | hν
  · have hν' : 0 < -ν := neg_pos.mpr hν
    refine ⟨4 ^ (-ν) / (-ν) / 4, by positivity, fun {r h} hr0 hr1 hh0 hh_le ↦ ?_⟩
    have h0_not : (0 : ℝ) ∉ Set.uIcc (r / 4) 1 := fun h0 ↦ by
      rw [Set.uIcc_of_le (by linarith : r / 4 ≤ 1)] at h0; linarith [h0.1]
    have hint : ∫ t in (r / 4)..1, t ^ (ν - 1) = (1 ^ ν - (r / 4) ^ ν) / ν := by
      have h1 := integral_rpow (a := r / 4) (b := 1) (r := ν - 1) (Or.inr ⟨by linarith, h0_not⟩)
      simpa [sub_add_cancel] using h1
    have h_int_le : ∫ t in (r / 4)..1, t ^ (ν - 1) ≤ (4 ^ (-ν) / (-ν)) * r ^ ν := by
      rw [hint, Real.one_rpow, show (1 - (r / 4) ^ ν) / ν = ((r / 4) ^ ν - 1) / (-ν) by
        field_simp [hν.ne]; ring]
      have h1 : ((r / 4) ^ ν - 1) / (-ν) ≤ (r / 4) ^ ν / (-ν) :=
        div_le_div_of_nonneg_right (by linarith) hν'.le
      refine h1.trans_eq ?_
      conv_lhs =>
        arg 1
        rw [div_eq_mul_inv, Real.mul_rpow hr0.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      ring
    have hh_mul : h ^ 2 * ((4 ^ (-ν) / (-ν)) * r ^ ν) ≤
        (4 ^ (-ν) / (-ν) / 4) * (h * r ^ (ν + 1)) := by
      have hpow : r ^ ν * r = r ^ (ν + 1) := by rw [Real.rpow_add hr0, Real.rpow_one]
      calc h ^ 2 * ((4 ^ (-ν) / (-ν)) * r ^ ν)
          = (4 ^ (-ν) / (-ν)) * h * h * r ^ ν := by ring
        _ ≤ (4 ^ (-ν) / (-ν)) * h * (r / 4) * r ^ ν :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh_le
                (mul_nonneg (div_nonneg (by positivity) hν'.le) hh0.le))
              (Real.rpow_nonneg hr0.le _)
        _ = (4 ^ (-ν) / (-ν) / 4) * (h * (r ^ ν * r)) := by ring
        _ = (4 ^ (-ν) / (-ν) / 4) * (h * r ^ (ν + 1)) := by rw [hpow]
    have hstep := (mul_le_mul_of_nonneg_left h_int_le (sq_nonneg h)).trans hh_mul
    split_ifs with hν1
    · have hrp : r ^ (ν + 1) ≤ 1 := Real.rpow_le_one hr0.le hr1.le hν1
      calc h ^ 2 * ∫ t in (r / 4)..1, t ^ (ν - 1)
          ≤ (4 ^ (-ν) / (-ν) / 4) * (h * r ^ (ν + 1)) := hstep
        _ ≤ (4 ^ (-ν) / (-ν) / 4) * (h * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp hh0.le)
              (div_nonneg (div_nonneg (by positivity) hν'.le) (by norm_num))
        _ = (4 ^ (-ν) / (-ν) / 4) * h := by ring
    · exact hstep
  · refine ⟨1, zero_lt_one, fun {r h} hr0 hr1 hh0 hh_le ↦ ?_⟩
    have hr4_pos : 0 < r / 4 := by positivity
    have hpos_one : (0 : ℝ) + 1 ≥ 0 := by norm_num
    simp only [hpos_one, ↓reduceIte, zero_sub, one_mul]
    have hint : ∫ t in (r / 4)..1, t ^ (-1 : ℝ) = Real.log (4 / r) := by
      have h_eq : ∫ t in (r / 4)..1, t ^ (-1 : ℝ) = ∫ t in (r / 4)..1, t⁻¹ :=
        intervalIntegral.integral_congr fun t _ ↦ Real.rpow_neg_one t
      rw [h_eq, integral_inv_of_pos hr4_pos zero_lt_one, one_div, inv_div]
    have hlog : Real.log (4 / r) ≤ 4 / r :=
      (Real.log_le_sub_one_of_pos (div_pos (by norm_num) hr0)).trans (by linarith)
    rw [hint]
    calc h ^ 2 * Real.log (4 / r)
        ≤ (h * (r / 4)) * (4 / r) :=
          mul_le_mul (by nlinarith [hh0, hh_le]) hlog
            (Real.log_nonneg (by rw [le_div_iff₀ hr0]; linarith)) (by positivity)
      _ = h := by field_simp [hr0.ne']
  · refine ⟨1 / ν, div_pos one_pos hν, fun {r h} hr0 hr1 hh0 hh_le ↦ ?_⟩
    have hh1 : h < 1 := hh_le.trans_lt (by linarith)
    have hpos : 0 ≤ ν + 1 := by linarith
    simp only [hpos, ↓reduceIte]
    have h0_not : (0 : ℝ) ∉ Set.uIcc (r / 4) 1 := fun h0 ↦ by
      rw [Set.uIcc_of_le (by linarith : r / 4 ≤ 1)] at h0; linarith [h0.1]
    have hint : ∫ t in (r / 4)..1, t ^ (ν - 1) = (1 - (r / 4) ^ ν) / ν := by
      have h1 := integral_rpow (a := r / 4) (b := 1) (r := ν - 1) (Or.inr ⟨by linarith, h0_not⟩)
      simpa [sub_add_cancel] using h1
    have hint_le : ∫ t in (r / 4)..1, t ^ (ν - 1) ≤ 1 / ν := by
      rw [hint]; exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ r / 4) ν]) hν.le
    calc h ^ 2 * ∫ t in (r / 4)..1, t ^ (ν - 1)
        ≤ h ^ 2 * (1 / ν) := mul_le_mul_of_nonneg_left hint_le (sq_nonneg h)
      _ ≤ (h * 1) * (1 / ν) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (1 / ν) * h := by ring

/-- Weakened radial integral bound switching cleanly at `ν = 0` for first-order tail bounds. -/
theorem integral_rpow_sub_one_r_div_four_one_le' (ν : ℝ) :
    ∃ C > 0, ∀ {r h : ℝ}, 0 < r → r < 1 → 0 < h → h ≤ r / 4 →
      h ^ 2 * ∫ t in (r / 4)..1, t ^ (ν - 1) ≤ C * (if 0 ≤ ν then h else h * r ^ ν) := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := integral_rpow_sub_one_r_div_four_one_le ν
  refine ⟨max C₀ 1, lt_max_of_lt_right zero_lt_one, fun {r h} hr0 hr1 hh0 hh_le ↦ ?_⟩
  rcases le_or_gt 0 ν with hν | hν
  · simp only [hν, ↓reduceIte]
    have hν1 : 0 ≤ ν + 1 := by linarith
    have h1 := hbd hr0 hr1 hh0 hh_le
    simp only [hν1, ↓reduceIte] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh0.le)
  · simp only [not_le.mpr hν, ↓reduceIte]
    by_cases hν1 : 0 ≤ ν + 1
    · have h1 := hbd hr0 hr1 hh0 hh_le
      simp only [hν1, ↓reduceIte] at h1
      have h1r : 1 ≤ r ^ ν := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le hν.le
      calc h ^ 2 * ∫ t in (r / 4)..1, t ^ (ν - 1)
          ≤ C₀ * h := h1
        _ ≤ C₀ * (h * r ^ ν) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hh0.le h1r) hC₀_pos.le
        _ ≤ max C₀ 1 * (h * r ^ ν) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have h1 := hbd hr0 hr1 hh0 hh_le
      simp only [hν1, ↓reduceIte] at h1
      have hrp : r ^ (ν + 1) ≤ r ^ ν := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
      calc h ^ 2 * ∫ t in (r / 4)..1, t ^ (ν - 1)
          ≤ C₀ * (h * r ^ (ν + 1)) := h1
        _ ≤ C₀ * (h * r ^ ν) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp hh0.le) hC₀_pos.le
        _ ≤ max C₀ 1 * (h * r ^ ν) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end AnnulusAndRadial

end Papers.arxiv_2303_02502

end
