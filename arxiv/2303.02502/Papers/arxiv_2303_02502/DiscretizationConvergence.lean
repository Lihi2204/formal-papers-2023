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

public import Papers.arxiv_2303_02502.DiscretizationOrders

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniform Discretization Convergence and Quantitative Rate Corollaries

Establishes Theorem 2.6 (`TendstoUniformlyOn` as `h → 0⁺` for both
`discreteFracPLapInt` and `discreteFracPLapMid` under `r ≍ h ^ μ` with `μ = convMeshExponent p s`),
across all three asymptotic regimes (Theorems 2.1, 2.3, and 2.5), assuming only `Continuous φ`
and `BddAbove |φ|` (without global Lipschitz regularity). Also proves the necessity counterexample
`not_discretization_conv_unif_without_continuous`, promotes the quantitative `LipschitzWith` rate
bounds from `DiscretizationOrders` to `TendstoUniformlyOn` corollaries, and provides a
`[Nontrivial]` `d = 2` witness under standard Lean axioms.

## Main declarations

* `outer_cube_int_error_tendsto_zero_of_continuous`: uniform `o_h(1)` outer tail quadrature error
  using only `Continuous φ` and global boundedness.
* `convMeshExponent`: canonical scaling exponent `μ ∈ (0, 1 / 2]` ensuring uniform convergence
  across all `1 < p` and `0 < s < 1`.
* `tendstoUniformlyOn_discreteFracPLap_of_asymp`: general `TendstoUniformlyOn` transfer for
  continuous bounded profiles.
* `discretization_conv_unif`, `discretization_conv_noncrit`, `discretization_conv_one_dim`:
  full Theorem 2.6 across Theorems 2.1, 2.3, and 2.5.
* `not_discretization_conv_unif_without_continuous`: counterexample showing qualitative `o_h(1)`
  convergence in Theorem 2.6 fails without global continuity `Continuous φ`.
* `tendstoUniformlyOn_discreteFracPLap_unif_supercubic_ge_two_order_one`,
  `tendstoUniformlyOn_discreteFracPLap_noncrit_lt_two_opt`,
  `tendstoUniformlyOn_discreteFracPLap_unif_intermediate_ge_two_order_one`,
  `tendstoUniformlyOn_discreteFracPLap_noncrit_subquadratic_opt`,
  `tendstoUniformlyOn_discreteFracPLap_one_dim_subquadratic_opt`: quantitative rate corollaries.
* `witness_discretization_conv_dim2`: non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Theorem 2.6 (lines 493–497) and its proof (lines 1296–1308).

## Formalization notes

* Global `φ ∈ C_b^4(B_R(x_0)) ∩ L^∞(ℝ^d)` alone allows discontinuities outside `B_R(x_0)` where
  lattice sampling disagrees systematically with Lebesgue integrals
  (`not_discretization_conv_unif_without_continuous`); Theorem 2.6 is proved under the
  continuous-only regularity `Continuous φ` (which is strictly weaker than global `LipschitzWith`
  required for quantitative exterior rates in Lemmas 4.2 and 4.3).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Continuous-Only Outer Tail Quadrature `o_h(1)` Bound -/

section ContinuousOuterTail

variable {d : ℕ}

/-- Uniform `o_h(1)` outer tail quadrature error over `R_in ≤ ‖gridPoint h α‖` assuming only
`Continuous φ` and `BddAbove |φ|` (without global Lipschitz regularity). -/
theorem outer_cube_int_error_tendsto_zero_of_continuous (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : Continuous φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    let R_in := R / (2 * (1 + Real.sqrt d / 2))
    ∀ ε > 0, ∃ δ > 0, ∀ {h : ℝ}, 0 < h → h < δ →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
        Summable (fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦
            |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
              pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) /
              ‖y‖ ^ ((d : ℝ) + s * p)|) ∧
          (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
              |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
                pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) /
                ‖y‖ ^ ((d : ℝ) + s * p)|) < ε := by
  intro R_in ε hε
  have hRin_pos : 0 < R_in := div_pos hR0 (by positivity)
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM (Set.mem_image_of_mem _ (Set.mem_univ 0)))
  let q : ℝ := (d : ℝ) + s * p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq_gt : (d : ℝ) < q := by dsimp [q]; linarith [mul_pos hs₀ (zero_lt_one.trans hp)]
  let C_sum_const : ℝ := (1 + Real.sqrt d / 2) ^ q *
    ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) / (q - d)) *
    4 ^ (q - d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv1_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
      measure_ball_lt_top.ne
  have hCsum_pos : 0 < C_sum_const := by
    have : 0 < q - d := sub_pos.mpr hq_gt
    dsimp [C_sum_const]; positivity
  let C_bd : ℝ := max (2 * (2 * M) ^ (p - 1) * 2 ^ q) 1
  have hCbd_pos : 0 < C_bd := lt_max_of_lt_right one_pos
  have hS_in_pos : 0 < C_sum_const * R_in ^ (-(q - d)) * 2 ^ q := by
    have := Real.rpow_pos_of_pos hRin_pos (-(q - d))
    positivity
  let η : ℝ := (ε / 4) / (C_sum_const * R_in ^ (-(q - d)) * 2 ^ q)
  have hη_pos : 0 < η := div_pos (by positivity) hS_in_pos
  let K_u : Set ℝ := Metric.closedBall 0 (2 * M)
  have hKu_unif : UniformContinuousOn (pLaplaceVec p) K_u :=
    (isCompact_closedBall (0 : ℝ) (2 * M)).uniformContinuousOn_of_continuous
      (continuous_pLaplaceVec hp).continuousOn
  obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp hKu_unif η hη_pos
  let T_cut : ℝ := 4 * C_bd * C_sum_const / ε
  have hTcut_pos : 0 < T_cut := by positivity
  let R_cut : ℝ := max R_in (T_cut ^ (1 / (q - d)) + 1)
  have hRcut_ge : R_in ≤ R_cut := le_max_left _ _
  have hRcut_pos : 0 < R_cut := hRin_pos.trans_le hRcut_ge
  let R_comp : ℝ := R / 2 + R_cut + Real.sqrt d / 2
  let K_x : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x₀ R_comp
  have hKx_unif : UniformContinuousOn φ K_x :=
    (isCompact_closedBall x₀ R_comp).uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ_x, hδx_pos, hδx⟩ := Metric.uniformContinuousOn_iff.mp hKx_unif δ_u hδu_pos
  let δ : ℝ := min 1 (δ_x / (Real.sqrt d + 1))
  refine ⟨δ, lt_min one_pos (div_pos hδx_pos (by positivity)), fun {h} hh0 hh_lt {x} hx ↦ ?_⟩
  have hh1 : h < 1 := hh_lt.trans_le (min_le_left _ _)
  have hh_dx : h < δ_x / (Real.sqrt d + 1) := hh_lt.trans_le (min_le_right _ _)
  let f_err : (Fin d → ℤ) → ℝ := fun α ↦
    ∫ y in gridCube h α, (pLaplaceVec p (φ (x + y) - φ x) -
      pLaplaceVec p (φ (x + gridPoint h α) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)
  have hfin0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h 0) < ⊤ := by
    rw [volume_gridCube hh0.le]; exact ENNReal.ofReal_lt_top
  have hcube_den : ∀ {α : Fin d → ℤ} {z : EuclideanSpace ℝ (Fin d)},
      R_in ≤ ‖gridPoint h α‖ → z ∈ gridCube (d := d) h 0 →
        (‖gridPoint h α + z‖ ^ q)⁻¹ ≤ 2 ^ q * ‖gridPoint h α‖ ^ (-q) := by
    intro α z hα_lo hz
    have hyα_pos : 0 < ‖gridPoint h α‖ := hRin_pos.trans_le hα_lo
    have hmem : gridPoint h α + z ∈ gridCube h α := mem_gridCube_iff.mpr fun i ↦ by
      have hzi := mem_gridCube_iff.mp hz i
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add] at hzi
      rw [PiLp.add_apply, gridPoint_apply]
      exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
    have hn_lo : ‖gridPoint h α‖ / 2 ≤ ‖gridPoint h α + z‖ :=
      norm_gridPoint_div_two_le_norm_of_mem_gridCube hh0.le hmem
    refine (inv_anti₀ (Real.rpow_pos_of_pos (half_pos hyα_pos) q)
      (Real.rpow_le_rpow (half_pos hyα_pos).le hn_lo hq0)).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hyα_pos.le (by norm_num), mul_inv,
      Real.inv_rpow zero_le_two, inv_inv, Real.rpow_neg hyα_pos.le, mul_comm]
  have hdiff_2M : ∀ w : EuclideanSpace ℝ (Fin d), φ w - φ x ∈ K_u := fun w ↦ by
    dsimp only [K_u]
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have hMw : |φ w| ≤ M := hM (Set.mem_image_of_mem _ (Set.mem_univ w))
    have hMx : |φ x| ≤ M := hM (Set.mem_image_of_mem _ (Set.mem_univ x))
    exact (abs_sub _ _).trans (by linarith)
  have h_in_le : ∀ α : Fin d → ℤ, R_in ≤ ‖gridPoint h α‖ → ‖gridPoint h α‖ < R_cut →
      |f_err α| ≤ (η * 2 ^ q) * (h ^ d * ‖gridPoint h α‖ ^ (-q)) := fun α hα_lo hα_hi ↦ by
    set yα := gridPoint h α
    have hx_lt : ‖x - x₀‖ < R / 2 := mem_ball_iff_norm.mp hx
    have hpt : ∀ z ∈ gridCube (d := d) h 0,
        ‖(pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)) /
            ‖yα + z‖ ^ q‖ ≤ (η * 2 ^ q) * ‖yα‖ ^ (-q) := fun z hz ↦ by
      have hz_le : ‖z‖ ≤ (Real.sqrt d / 2) * h := by
        simpa using norm_sub_gridPoint_le_of_mem_gridCube (α := 0) hz
      have hmem1 : x + (yα + z) ∈ K_x := by
        dsimp only [K_x]
        rw [mem_closedBall_iff_norm,
          show x + (yα + z) - x₀ = (x - x₀) + (yα + z) by abel]
        have hz1 : ‖z‖ ≤ Real.sqrt d / 2 :=
          hz_le.trans (mul_le_of_le_one_right (by positivity) hh1.le)
        calc ‖(x - x₀) + (yα + z)‖ ≤ ‖x - x₀‖ + (‖yα‖ + ‖z‖) :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
          _ ≤ R / 2 + R_cut + Real.sqrt d / 2 := by linarith
      have hmem2 : x + yα ∈ K_x := by
        dsimp only [K_x]
        rw [mem_closedBall_iff_norm, show x + yα - x₀ = (x - x₀) + yα by abel]
        calc ‖(x - x₀) + yα‖ ≤ ‖x - x₀‖ + ‖yα‖ := norm_add_le _ _
          _ ≤ R / 2 + R_cut + Real.sqrt d / 2 := by linarith [Real.sqrt_nonneg d]
      have hdist_x : dist (x + (yα + z)) (x + yα) < δ_x := by
        rw [dist_eq_norm, show x + (yα + z) - (x + yα) = z by abel]
        have hlt_mul : (Real.sqrt d / 2) * h < (Real.sqrt d + 1) * (δ_x / (Real.sqrt d + 1)) := by
          by_cases hsd : Real.sqrt d = 0
          · rw [hsd]; simp only [zero_div, zero_mul, zero_add, one_mul, div_one]; exact hδx_pos
          · have hsd_pos : 0 < Real.sqrt d :=
              lt_of_le_of_ne (Real.sqrt_nonneg d) (Ne.symm hsd)
            exact mul_lt_mul' (by linarith) hh_dx hh0.le (by positivity)
        have hsd_ne : Real.sqrt d + 1 ≠ 0 := by positivity
        exact hz_le.trans_lt (hlt_mul.trans_eq (by field_simp [hsd_ne]))
      have hφ_close : dist (φ (x + (yα + z)) - φ x) (φ (x + yα) - φ x) < δ_u := by
        simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hδx _ hmem1 _ hmem2 hdist_x
      have hnum : |pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)| ≤
          η := (hδu _ (hdiff_2M _) _ (hdiff_2M _) hφ_close).le
      have hden := hcube_den hα_lo hz
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        div_eq_mul_inv]
      exact (mul_le_mul hnum hden (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))
        hη_pos.le).trans_eq (by ring)
    dsimp [f_err]
    rw [setIntegral_gridCube_eq_zero h α]
    have hnorm := norm_setIntegral_le_of_norm_le_const hfin0 hpt
    rwa [Real.norm_eq_abs, volume_real_gridCube hh0.le 0,
      show (η * 2 ^ q) * ‖yα‖ ^ (-q) * h ^ d =
        (η * 2 ^ q) * (h ^ d * ‖yα‖ ^ (-((d : ℝ) + s * p))) by dsimp [q]; ring] at hnorm
  have h_out_le : ∀ α : Fin d → ℤ, R_in ≤ ‖gridPoint h α‖ → R_cut ≤ ‖gridPoint h α‖ →
      |f_err α| ≤ C_bd * (h ^ d * ‖gridPoint h α‖ ^ (-q)) := fun α hα_lo _ ↦ by
    set yα := gridPoint h α
    have hpt : ∀ z ∈ gridCube (d := d) h 0,
        ‖(pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)) /
            ‖yα + z‖ ^ q‖ ≤ C_bd * ‖yα‖ ^ (-q) := fun z hz ↦ by
      have hJ : ∀ w : EuclideanSpace ℝ (Fin d),
          |pLaplaceVec p (φ w - φ x)| ≤ (2 * M) ^ (p - 1) := fun w ↦ by
        rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
        have hmem := hdiff_2M w
        dsimp only [K_u] at hmem
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
        exact Real.rpow_le_rpow (abs_nonneg _) hmem (by linarith)
      have hnum : |pLaplaceVec p (φ (x + (yα + z)) - φ x) - pLaplaceVec p (φ (x + yα) - φ x)| ≤
          2 * (2 * M) ^ (p - 1) :=
        (abs_sub _ _).trans (by linarith [hJ (x + (yα + z)), hJ (x + yα)])
      have hden := hcube_den hα_lo hz
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        div_eq_mul_inv]
      have hmul_le : 2 * (2 * M) ^ (p - 1) * (2 ^ q * ‖yα‖ ^ (-q)) ≤ C_bd * ‖yα‖ ^ (-q) := by
        calc 2 * (2 * M) ^ (p - 1) * (2 ^ q * ‖yα‖ ^ (-q))
            = (2 * (2 * M) ^ (p - 1) * 2 ^ q) * ‖yα‖ ^ (-q) := by ring
          _ ≤ C_bd * ‖yα‖ ^ (-q) :=
              mul_le_mul_of_nonneg_right (le_max_left _ 1) (Real.rpow_nonneg (norm_nonneg _) _)
      exact (mul_le_mul hnum hden (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))
        (by positivity)).trans hmul_le
    dsimp [f_err]
    rw [setIntegral_gridCube_eq_zero h α]
    have hnorm := norm_setIntegral_le_of_norm_le_const hfin0 hpt
    rwa [Real.norm_eq_abs, volume_real_gridCube hh0.le 0,
      show C_bd * ‖yα‖ ^ (-q) * h ^ d =
        C_bd * (h ^ d * ‖yα‖ ^ (-((d : ℝ) + s * p))) by dsimp [q]; ring] at hnorm
  let g_in : (Fin d → ℤ) → ℝ := fun α ↦ (η * 2 ^ q) * (h ^ d * ‖gridPoint h α‖ ^ (-q))
  let g_out : (Fin d → ℤ) → ℝ := fun α ↦ C_bd * (h ^ d * ‖gridPoint h α‖ ^ (-q))
  have hfin_in : Finite {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_cut} := by
    have : Finite {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_cut} :=
      (finite_gridPoint_mem_ball hh0 R_cut).to_subtype
    exact Finite.of_injective
      (fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_cut} ↦
        (⟨α.1, mem_ball_zero_iff.mpr α.2.2⟩ :
          {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_cut}))
      fun _ _ heq ↦ Subtype.ext
        (congrArg (fun z : {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 R_cut} ↦ z.1) heq)
  have hsum_in : Summable fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖ ∧
      ‖gridPoint h α‖ < R_cut} ↦ g_in α.1 := by
    have : Finite {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_cut} := hfin_in
    exact Summable.of_finite
  have hsum_W_in := summable_outer_rpow hd hh0 hRin_pos hq_gt
  have hsum_W_cut := summable_outer_rpow hd hh0 hRcut_pos hq_gt
  have hsum_out : Summable fun α : {α : Fin d → ℤ // R_cut ≤ ‖gridPoint h α‖} ↦ g_out α.1 :=
    hsum_W_cut.mul_left C_bd
  have hsplit := split_exterior_tsum_le (h := h) (r := R_in) (R_in := R_cut)
    (g := fun α ↦ |f_err α|) (g_in := g_in) (g_out := g_out)
    (fun _ ↦ abs_nonneg _) h_in_le h_out_le hsum_in hsum_out
    (fun _ ↦ by dsimp [g_in]; positivity) (fun _ ↦ by dsimp [g_out]; positivity)
  let eqv : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ≃
      {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 R_in} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [mem_ball_zero_iff, not_lt]
  have hsum_res : Summable (fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦ |f_err α.1|) :=
    eqv.summable_iff.mpr hsplit.1
  refine ⟨hsum_res, ?_⟩
  have hpart1 : (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_cut},
        g_in α.1) ≤ ε / 4 := by
    let emb : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_cut} →
        {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} := fun α ↦ ⟨α.1, α.2.1⟩
    have hinj : Function.Injective emb := fun _ _ heq ↦ Subtype.ext
      (congrArg (fun z : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦ z.1) heq)
    have hle1 : (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_cut},
          g_in α.1) ≤ ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, g_in α.1 :=
      hsum_in.tsum_le_tsum_of_inj emb hinj (fun _ _ ↦ by dsimp [g_in]; positivity)
        (fun _ ↦ le_rfl) (hsum_W_in.mul_left (η * 2 ^ q))
    have htsum_in := tsum_norm_gridPoint_rpow_outer_le hd hh0 hRin_pos hq_gt
    have hmul : ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, g_in α.1 =
        (η * 2 ^ q) * ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          h ^ d * ‖gridPoint h α.1‖ ^ (-q) := by
      dsimp [g_in]; exact hsum_W_in.tsum_mul_left _
    rw [hmul] at hle1
    refine hle1.trans ((mul_le_mul_of_nonneg_left htsum_in (by positivity)).trans_eq ?_)
    dsimp [η, C_sum_const]; field_simp [hS_in_pos.ne']
  have hpart2 : (∑' α : {α : Fin d → ℤ // R_cut ≤ ‖gridPoint h α‖}, g_out α.1) ≤ ε / 4 := by
    have htsum_cut := tsum_norm_gridPoint_rpow_outer_le hd hh0 hRcut_pos hq_gt
    have hmul : ∑' α : {α : Fin d → ℤ // R_cut ≤ ‖gridPoint h α‖}, g_out α.1 =
        C_bd * ∑' α : {α : Fin d → ℤ // R_cut ≤ ‖gridPoint h α‖},
          h ^ d * ‖gridPoint h α.1‖ ^ (-q) := by
      dsimp [g_out]; exact hsum_W_cut.tsum_mul_left _
    have hqd_pos : 0 < q - d := sub_pos.mpr hq_gt
    have hRcut_gt : T_cut ^ (1 / (q - d)) < R_cut :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hT_le : T_cut ≤ R_cut ^ (q - d) := by
      have h1 : (T_cut ^ (1 / (q - d))) ^ (q - d) ≤ R_cut ^ (q - d) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hTcut_pos.le _) hRcut_gt.le hqd_pos.le
      rwa [← Real.rpow_mul hTcut_pos.le, one_div_mul_cancel hqd_pos.ne', Real.rpow_one] at h1
    have hinv_le : R_cut ^ (-(q - d)) ≤ T_cut⁻¹ := by
      rw [Real.rpow_neg hRcut_pos.le]
      exact inv_anti₀ hTcut_pos hT_le
    rw [hmul]
    calc C_bd * ∑' α : {α : Fin d → ℤ // R_cut ≤ ‖gridPoint h α‖},
            h ^ d * ‖gridPoint h α.1‖ ^ (-q)
        ≤ C_bd * (C_sum_const * R_cut ^ (-(q - d))) :=
          mul_le_mul_of_nonneg_left htsum_cut hCbd_pos.le
      _ ≤ C_bd * (C_sum_const * T_cut⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hCsum_pos.le) hCbd_pos.le
      _ = ε / 4 := by
          dsimp [T_cut]; field_simp [hCbd_pos.ne', hCsum_pos.ne', hε.ne']
  calc (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, |f_err α.1|)
      = ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 R_in}, |f_err α.1| :=
        eqv.tsum_eq fun α ↦ |f_err α.1|
    _ ≤ (∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_cut},
          g_in α.1) +
        (∑' α : {α : Fin d → ℤ // R_cut ≤ ‖gridPoint h α‖}, g_out α.1) := hsplit.2
    _ ≤ ε / 4 + ε / 4 := add_le_add hpart1 hpart2
    _ < ε := by linarith

end ContinuousOuterTail

/-! ### Section 2: Canonical Scaling Exponent and Theorem 2.6 -/

section UniformConvergenceTheorem

variable {d : ℕ}

/-- Canonical mesh-coupling exponent `μ = convMeshExponent p s ∈ (0, 1 / 2]` guaranteeing
`TendstoUniformlyOn` convergence of `discreteFracPLapInt` and `discreteFracPLapMid` as `h → 0⁺`
whenever `r ≍ h ^ μ` across all `1 < p` and `0 < s < 1`. -/
def convMeshExponent (p s : ℝ) : ℝ :=
  (1 / 2) * min 1 (min ((p - 1) / (s * p))
    (if 2 ≤ p * (1 - s) then 1 else 1 / (2 - p * (1 - s))))

/-- Unfolding lemma for `convMeshExponent`. -/
theorem convMeshExponent_def (p s : ℝ) :
    convMeshExponent p s =
      (1 / 2) * min 1 (min ((p - 1) / (s * p))
        (if 2 ≤ p * (1 - s) then 1 else 1 / (2 - p * (1 - s)))) := by
  unfold convMeshExponent; rfl

/-- Positivity of `convMeshExponent p s` for `1 < p` and `0 < s < 1`. -/
theorem convMeshExponent_pos {p s : ℝ} (hp : 1 < p) (hs₀ : 0 < s) :
    0 < convMeshExponent p s := by
  rw [convMeshExponent_def]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1 : 0 < (p - 1) / (s * p) := div_pos (sub_pos.mpr hp) (mul_pos hs₀ hp_pos)
  have h2 : 0 < if 2 ≤ p * (1 - s) then 1 else 1 / (2 - p * (1 - s)) := by
    split_ifs with hge
    · exact one_pos
    · exact div_pos one_pos (sub_pos.mpr (not_le.mp hge))
  exact mul_pos (by norm_num) (lt_min one_pos (lt_min h1 h2))

/-- Upper bound `convMeshExponent p s ≤ 1 / 2`. -/
theorem convMeshExponent_le_half (p s : ℝ) : convMeshExponent p s ≤ 1 / 2 := by
  rw [convMeshExponent_def]
  exact mul_le_of_le_one_right (by norm_num) (min_le_left _ _)

/-- Strict upper bound `convMeshExponent p s < 1`. -/
theorem convMeshExponent_lt_one (p s : ℝ) : convMeshExponent p s < 1 :=
  (convMeshExponent_le_half p s).trans_lt (by norm_num)

/-- Membership `convMeshExponent p s ∈ Set.Ioc 0 1` for `1 < p` and `0 < s < 1`. -/
theorem convMeshExponent_mem_Ioc {p s : ℝ} (hp : 1 < p) (hs₀ : 0 < s) :
    convMeshExponent p s ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨convMeshExponent_pos hp hs₀, (convMeshExponent_lt_one p s).le⟩

private lemma convMeshExponent_le_half_ratio {p s : ℝ} :
    convMeshExponent p s ≤ (1 / 2) * ((p - 1) / (s * p)) := by
  rw [convMeshExponent_def]
  exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)

private lemma convMeshExponent_mul_two_sub_le_half {p s : ℝ} (hlt : p * (1 - s) < 2) :
    convMeshExponent p s * (2 - p * (1 - s)) ≤ 1 / 2 := by
  have hden : 0 < 2 - p * (1 - s) := sub_pos.mpr hlt
  have hμ_le : convMeshExponent p s ≤ (1 / 2) * (1 / (2 - p * (1 - s))) := by
    rw [convMeshExponent_def]
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)|>.trans_eq ?_)
      (by norm_num)
    simp only [not_le.mpr hlt, ↓reduceIte]
  exact (mul_le_mul_of_nonneg_right hμ_le hden.le).trans_eq (by field_simp [hden.ne'])

private lemma rpow_mul_rpow_le_of_asymp {r h μ c₁ c₂ α β θ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hh0 : 0 < h) (hh1 : h < 1)
    (hlo : c₁ * h ^ μ ≤ r) (hhi : r ≤ c₂ * h ^ μ) (hle : θ ≤ μ * α + β) :
    r ^ α * h ^ β ≤ max (c₁ ^ α) (c₂ ^ α) * h ^ θ := by
  have hrp_pos : 0 < h ^ μ := Real.rpow_pos_of_pos hh0 μ
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hc₁ hrp_pos) hlo
  have hmul : (h ^ μ) ^ α = h ^ (μ * α) := (Real.rpow_mul hh0.le μ α).symm
  have hr_bd : r ^ α ≤ max (c₁ ^ α) (c₂ ^ α) * h ^ (μ * α) := by
    rcases le_total 0 α with hα | hα
    · calc r ^ α ≤ (c₂ * h ^ μ) ^ α := Real.rpow_le_rpow hr0.le hhi hα
        _ = c₂ ^ α * h ^ (μ * α) := by rw [Real.mul_rpow (hc₁.trans_le hc₁₂).le hrp_pos.le, hmul]
        _ ≤ max (c₁ ^ α) (c₂ ^ α) * h ^ (μ * α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh0.le _)
    · calc r ^ α ≤ (c₁ * h ^ μ) ^ α :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hrp_pos) hlo hα
        _ = c₁ ^ α * h ^ (μ * α) := by rw [Real.mul_rpow hc₁.le hrp_pos.le, hmul]
        _ ≤ max (c₁ ^ α) (c₂ ^ α) * h ^ (μ * α) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh0.le _)
  have hpow : h ^ (μ * α + β) ≤ h ^ θ := Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le hle
  calc r ^ α * h ^ β ≤ (max (c₁ ^ α) (c₂ ^ α) * h ^ (μ * α)) * h ^ β :=
        mul_le_mul_of_nonneg_right hr_bd (Real.rpow_nonneg hh0.le _)
    _ = max (c₁ ^ α) (c₂ ^ α) * (h ^ (μ * α) * h ^ β) := by ring
    _ = max (c₁ ^ α) (c₂ ^ α) * h ^ (μ * α + β) := by rw [← Real.rpow_add hh0]
    _ ≤ max (c₁ ^ α) (c₂ ^ α) * h ^ θ :=
        mul_le_mul_of_nonneg_left hpow
          (lt_max_of_lt_left (Real.rpow_pos_of_pos hc₁ α)).le

/-- General continuous-only uniform convergence transfer for Theorem 2.6
(`2023-03-04-OrdersMVP.tex:493-497`): given an exterior asymptotic expansion bound of order
`O(r ^ (γ + p * (1 - s)))` (`0 < γ`), `Continuous φ`, `BddAbove |φ|`, and
`r ≍ h ^ convMeshExponent p s`, both `discreteFracPLapInt` and `discreteFracPLapMid` converge
uniformly on `ball x₀ (R / 2)` as `h → 0⁺`. -/
theorem tendstoUniformlyOn_discreteFracPLap_of_asymp (hd : 1 ≤ d) {s p γ c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R R_a : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hRa : 0 < R_a)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hcont : Continuous φ) (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hreg : 2 ≤ p ∨ 0 < gradInfNorm (Metric.ball x₀ R) φ)
    (hasymp : ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R_a → ∀ {x : EuclideanSpace ℝ (Fin d)},
      x ∈ Metric.ball x₀ (R / 2) →
        |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x| ≤ C * r ^ (γ + p * (1 - s)))
    {r : ℝ → ℝ} (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ convMeshExponent p s ≤ r h ∧ r h ≤ c₂ * h ^ convMeshExponent p s) :
    TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) := by
  let μ := convMeshExponent p s
  have hμ0 : 0 < μ := convMeshExponent_pos hp hs₀
  have hμ_half : μ ≤ 1 / 2 := convMeshExponent_le_half p s
  have hμ1 : μ ≤ 1 := (convMeshExponent_lt_one p s).le
  have hφ2 : IsBoundedContDiffOn 2 (Metric.ball x₀ R) φ := hφ.of_le (by norm_num)
  have hφ_meas : AEStronglyMeasurable φ volume := hcont.aestronglyMeasurable
  obtain ⟨C₁, hC₁_pos, hB1⟩ := abs_symmBallIntegral_sub_tilingBallIntegral_le hd hp hR0 hφ2 hreg
  obtain ⟨C₂, hC₂_pos, hB2⟩ := abs_tilingBallIntegral_sub_discreteBallSum_le hd hp hR0 hR1 hφ2
  obtain ⟨C₃, hC₃_pos, hT1⟩ :=
    abs_tailIntegral_sub_tilingTailIntegral_le hd hs₀ hp hR0 hφ2 hφ_meas hbdd hreg
  obtain ⟨C_in, hCin_pos, hin⟩ := inner_cube_int_error_le hd hs₀ hp hR0 hR1 hφ2 hφ_meas
  obtain ⟨C_mid, hCmid_pos, hmid⟩ :=
    abs_discreteTailSumInt_sub_discreteTailSumMid_le hd hs₀ hp hR0 hR1 hφ2 hbdd
  obtain ⟨C₅, hC₅_pos, hA⟩ := hasymp
  let κ_op : ℝ := (p + (d : ℝ)) / (p * (1 - s))
  have hκ_pos : 0 < κ_op := div_pos (by positivity) (mul_pos (by linarith) (sub_pos.mpr hs₁))
  let θ : ℝ := min (1 / 2 : ℝ) (min ((p - 1) / 2) (μ * (γ + p * (1 - s))))
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hθ_pos : 0 < θ := lt_min (by norm_num) (lt_min (by linarith) (mul_pos hμ0 (by nlinarith)))
  let M_exp (α : ℝ) : ℝ := max (c₁ ^ α) (c₂ ^ α)
  have hM_pos : ∀ α : ℝ, 0 < M_exp α := fun α ↦
    lt_max_of_lt_left (Real.rpow_pos_of_pos hc₁ α)
  let K_p : ℝ := (κ_op * C₁ + C₃) * M_exp (p - 1 - s * p) +
    κ_op * C₂ * (M_exp (p * (1 - s) - 3) + M_exp (p - 2 - s * p) + M_exp (-s * p)) +
    C_in * (M_exp 0 + M_exp (p - 2 - s * p) + M_exp (-s * p)) +
    C_mid * (M_exp 0 + M_exp (p - 2 - s * p)) +
    C₅ * M_exp (γ + p * (1 - s))
  have hKp_pos : 0 < K_p := by
    have hM0 := hM_pos (p - 1 - s * p); have hM1 := hM_pos (p * (1 - s) - 3)
    have hM2 := hM_pos (p - 2 - s * p); have hM3 := hM_pos (-s * p)
    have hM4 := hM_pos 0; have hM5 := hM_pos (γ + p * (1 - s))
    dsimp [K_p]; positivity
  have hexp_shell : θ ≤ μ * (p - 1 - s * p) + 1 := by
    have h1 : 1 / 2 ≤ μ * (p - 1 - s * p) + 1 := by
      have hpsp : 0 ≤ μ * (p * (1 - s)) := mul_nonneg hμ0.le (by positivity)
      have heq : μ * (p - 1 - s * p) + 1 = (1 - μ) + μ * (p * (1 - s)) := by ring
      linarith
    exact (min_le_left _ _).trans h1
  have hexp_sp : θ ≤ μ * (-s * p) + (p - 1) := by
    have hsp_pos : 0 < s * p := mul_pos hs₀ (by linarith)
    have hle : s * p * μ ≤ (p - 1) / 2 := by
      calc s * p * μ = (s * p) * μ := rfl
        _ ≤ (s * p) * ((1 / 2) * ((p - 1) / (s * p))) :=
            mul_le_mul_of_nonneg_left convMeshExponent_le_half_ratio hsp_pos.le
        _ = (p - 1) / 2 := by field_simp [hsp_pos.ne']
    have h1 : (p - 1) / 2 ≤ μ * (-s * p) + (p - 1) := by linarith
    exact (min_le_right _ _).trans ((min_le_left _ _).trans h1)
  have hexp_3 : θ ≤ μ * (p * (1 - s) - 3) + 2 := by
    have h1 : 1 / 2 ≤ μ * (p * (1 - s) - 3) + 2 := by
      have hpsp : 0 ≤ μ * (p * (1 - s)) := mul_nonneg hμ0.le (by positivity)
      have heq : μ * (p * (1 - s) - 3) + 2 = (2 - 3 * μ) + μ * (p * (1 - s)) := by ring
      linarith
    exact (min_le_left _ _).trans h1
  have hexp_2 : θ ≤ μ * (p - 2 - s * p) + 2 := by
    have h1 : 1 / 2 ≤ μ * (p - 2 - s * p) + 2 := by
      have hpsp : 0 ≤ μ * (p * (1 - s)) := mul_nonneg hμ0.le (by positivity)
      have heq : μ * (p - 2 - s * p) + 2 = (2 - 2 * μ) + μ * (p * (1 - s)) := by ring
      linarith
    exact (min_le_left _ _).trans h1
  have hexp_min0 : θ ≤ μ * 0 + 1 := by
    simp only [mul_zero, zero_add]
    have hhalf_le : θ ≤ 1 / 2 := min_le_left _ _
    linarith only [hhalf_le]
  have hexp_lt2 : p * (1 - s) < 2 → θ ≤ μ * (p - 2 - s * p) + 1 := fun hlt ↦ by
    have h1 : 1 / 2 ≤ μ * (p - 2 - s * p) + 1 := by
      have hle := convMeshExponent_mul_two_sub_le_half hlt
      have heq : μ * (p - 2 - s * p) + 1 = 1 - μ * (2 - p * (1 - s)) := by ring
      linarith only [hle, heq]
    exact (min_le_left _ _).trans h1
  have hexp_asymp : θ ≤ μ * (γ + p * (1 - s)) + 0 := by
    rw [add_zero]; exact (min_le_right _ _).trans (min_le_right _ _)
  let R_lim : ℝ := min R_a (R / (2 * (1 + Real.sqrt d / 8)))
  have hRlim_pos : 0 < R_lim := lt_min hRa (by positivity)
  let κ_h : ℝ := 4 * Real.sqrt d
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hκh_pos : 0 < κ_h := by dsimp [κ_h]; positivity
  have hev_mesh := eventually_small_mesh_of_rpow_asymp hμ0 hμ1 hc₁ hRlim_pos hκh_pos
    (fun h1 ↦ absurd h1 (convMeshExponent_lt_one p s).ne) hr_asymp
  let R_in : ℝ := R / (2 * (1 + Real.sqrt d / 2))
  have hcore : ∀ᶠ h in 𝓝[>] 0, ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Metric.ball x₀ (R / 2) →
      |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
        K_p * h ^ θ + ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| ∧
      |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
        K_p * h ^ θ + ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| := by
    have hout_ev : ∀ᶠ h in 𝓝[>] 0, 0 < h → ∀ x ∈ Metric.ball x₀ (R / 2),
        Summable (fun α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖} ↦
          |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)|) := by
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        outer_cube_int_error_tendsto_zero_of_continuous hd hs₀ hp hR0 hcont hbdd 1 zero_lt_one
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh _ x hx
      exact (hδ hh.1 hh.2 hx).1
    filter_upwards [hr_asymp, hev_mesh, hout_ev] with h ⟨hlo, hhi⟩ ⟨hr0, hr_lt, hh0, hh1, hmesh⟩
      hout_sum
    intro x hx
    have hrR_lim : r h < R_lim := hr_lt.trans_le (min_le_left _ _)
    have hr1 : r h < 1 := hr_lt.trans_le (min_le_right _ _)
    have hrRa : r h < R_a := hrR_lim.trans_le (min_le_left _ _)
    have hrR : r h < R / (2 * (1 + Real.sqrt d / 8)) := hrR_lim.trans_le (min_le_right _ _)
    have hr_half : r h < R / 2 := hrR.trans_le
      (div_le_div_of_nonneg_left hR0.le two_pos (by linarith [Real.sqrt_nonneg d]))
    have hh_mid : h ≤ r h / (4 * Real.sqrt d) := (le_div_iff₀ hκh_pos).mpr (by linarith)
    have hh_q : h ≤ r h / 4 := hh_mid.trans
      (div_le_div_of_nonneg_left hr0.le (by norm_num) (by linarith))
    have hint := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp
      (hφ2.of_le (by norm_num)) hx hr_half
    have hstep := fun {α β : ℝ} (hle : θ ≤ μ * α + β) ↦
      rpow_mul_rpow_le_of_asymp hc₁ hc₁₂ hh0 hh1 hlo hhi hle
    have hpref : (p + (d : ℝ)) / (p * (1 - s) * (r h) ^ ((d : ℝ) + s * p)) =
        κ_op * (r h) ^ (-((d : ℝ) + s * p)) := by
      rw [Real.rpow_neg hr0.le]; dsimp [κ_op]; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    have hpow_shell : (r h) ^ (p - 1 - s * p) * h ≤ M_exp (p - 1 - s * p) * h ^ θ := by
      simpa [Real.rpow_one] using hstep hexp_shell
    have hterm_shell1 : κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
        |symmBallIntegral p φ (r h) x - tilingBallIntegral p φ h (r h) x| ≤
        (κ_op * C₁ * M_exp (p - 1 - s * p)) * h ^ θ := by
      have hb := hB1 hr0 hrR hh0 hh_q hx
      calc κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
            |symmBallIntegral p φ (r h) x - tilingBallIntegral p φ h (r h) x|
          ≤ κ_op * (r h) ^ (-((d : ℝ) + s * p)) * (C₁ * (r h) ^ (p + (d : ℝ) - 1) * h) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (κ_op * C₁) * (((r h) ^ (-((d : ℝ) + s * p)) * (r h) ^ (p + (d : ℝ) - 1)) * h) := by
            ring
        _ = (κ_op * C₁) * ((r h) ^ (p - 1 - s * p) * h) := by
            rw [← Real.rpow_add hr0, show -((d : ℝ) + s * p) + (p + (d : ℝ) - 1) =
              p - 1 - s * p by ring]
        _ ≤ (κ_op * C₁) * (M_exp (p - 1 - s * p) * h ^ θ) :=
            mul_le_mul_of_nonneg_left hpow_shell (by positivity)
        _ = (κ_op * C₁ * M_exp (p - 1 - s * p)) * h ^ θ := by ring
    have hterm_shell2 : |tailIntegral s p φ (r h) x - tilingTailIntegral s p φ h (r h) x| ≤
        (C₃ * M_exp (p - 1 - s * p)) * h ^ θ := by
      have hb := hT1 hr0 hrR hh0 hh_q hx
      calc |tailIntegral s p φ (r h) x - tilingTailIntegral s p φ h (r h) x|
          ≤ C₃ * ((r h) ^ (p - 1 - s * p) * h) := hb.trans_eq (by ring)
        _ ≤ C₃ * (M_exp (p - 1 - s * p) * h ^ θ) := mul_le_mul_of_nonneg_left hpow_shell hC₃_pos.le
        _ = (C₃ * M_exp (p - 1 - s * p)) * h ^ θ := by ring
    have hterm_bquad : κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
        |tilingBallIntegral p φ h (r h) x - discreteBallSum p φ h (r h) x| ≤
        (κ_op * C₂ * (M_exp (p * (1 - s) - 3) + M_exp (p - 2 - s * p) + M_exp (-s * p))) *
          h ^ θ := by
      have hb := hB2 hr0 hrR hh0 hh_q hx
      have hcancel : ∀ α : ℝ, (r h) ^ (-((d : ℝ) + s * p)) * ((r h) ^ α * (r h) ^ (d : ℝ)) =
          (r h) ^ (α - s * p) := fun α ↦ by
        rw [show (r h) ^ (-((d : ℝ) + s * p)) * ((r h) ^ α * (r h) ^ (d : ℝ)) =
            ((r h) ^ (-((d : ℝ) + s * p)) * (r h) ^ (d : ℝ)) * (r h) ^ α by ring,
          ← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 1; ring
      let B_quad : ℝ :=
        if 3 < p then (r h) ^ (p - 3) * h ^ 2 * (r h) ^ (d : ℝ)
        else if 2 ≤ p then ((r h) ^ (p - 2) * h ^ 2 + h ^ (p - 1)) * (r h) ^ (d : ℝ)
        else h ^ (p - 1) * (r h) ^ (d : ℝ)
      have hbd : (r h) ^ (-((d : ℝ) + s * p)) * B_quad ≤
          (M_exp (p * (1 - s) - 3) + M_exp (p - 2 - s * p) + M_exp (-s * p)) * h ^ θ := by
        have hM1 := hM_pos (p * (1 - s) - 3)
        have hM2 := hM_pos (p - 2 - s * p)
        have hM3 := hM_pos (-s * p)
        have hθnn : 0 ≤ h ^ θ := Real.rpow_nonneg hh0.le θ
        dsimp only [B_quad]
        by_cases hp3 : 3 < p
        · simp only [hp3, ↓reduceIte]
          have heq : (r h) ^ (-((d : ℝ) + s * p)) * ((r h) ^ (p - 3) * h ^ 2 * (r h) ^ (d : ℝ)) =
              (r h) ^ (p * (1 - s) - 3) * h ^ 2 := by
            calc _ = ((r h) ^ (-((d : ℝ) + s * p)) * ((r h) ^ (p - 3) * (r h) ^ (d : ℝ))) *
                h ^ 2 := by ring
              _ = (r h) ^ ((p - 3) - s * p) * h ^ 2 := by rw [hcancel]
              _ = (r h) ^ (p * (1 - s) - 3) * h ^ 2 := by ring_nf
          have hs3 : (r h) ^ (p * (1 - s) - 3) * h ^ 2 ≤ M_exp (p * (1 - s) - 3) * h ^ θ := by
            simpa [Real.rpow_two] using hstep hexp_3
          rw [heq]
          exact hs3.trans (mul_le_mul_of_nonneg_right (by linarith only [hM2, hM3]) hθnn)
        · by_cases hp2 : 2 ≤ p
          · simp only [hp3, hp2, ↓reduceIte]
            have heq : (r h) ^ (-((d : ℝ) + s * p)) *
                  (((r h) ^ (p - 2) * h ^ 2 + h ^ (p - 1)) * (r h) ^ (d : ℝ)) =
                (r h) ^ (p - 2 - s * p) * h ^ 2 + (r h) ^ (-s * p) * h ^ (p - 1) := by
              calc _ = ((r h) ^ (-((d : ℝ) + s * p)) * ((r h) ^ (p - 2) * (r h) ^ (d : ℝ))) *
                    h ^ 2 + h ^ (p - 1) * ((r h) ^ (-((d : ℝ) + s * p)) *
                    ((r h) ^ (0 : ℝ) * (r h) ^ (d : ℝ))) := by rw [Real.rpow_zero]; ring
                _ = (r h) ^ (p - 2 - s * p) * h ^ 2 + (r h) ^ (-s * p) * h ^ (p - 1) := by
                    rw [hcancel, hcancel]; ring_nf
            have hs2 : (r h) ^ (p - 2 - s * p) * h ^ 2 ≤ M_exp (p - 2 - s * p) * h ^ θ := by
              simpa [Real.rpow_two] using hstep hexp_2
            have hsp : (r h) ^ (-s * p) * h ^ (p - 1) ≤ M_exp (-s * p) * h ^ θ := hstep hexp_sp
            rw [heq]
            refine (add_le_add hs2 hsp).trans ?_
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (by linarith only [hM1]) hθnn
          · simp only [hp3, hp2, ↓reduceIte]
            have heq : (r h) ^ (-((d : ℝ) + s * p)) * (h ^ (p - 1) * (r h) ^ (d : ℝ)) =
                (r h) ^ (-s * p) * h ^ (p - 1) := by
              calc _ = h ^ (p - 1) * ((r h) ^ (-((d : ℝ) + s * p)) *
                    ((r h) ^ (0 : ℝ) * (r h) ^ (d : ℝ))) := by rw [Real.rpow_zero]; ring
                _ = (r h) ^ (-s * p) * h ^ (p - 1) := by rw [hcancel]; ring_nf
            have hsp : (r h) ^ (-s * p) * h ^ (p - 1) ≤ M_exp (-s * p) * h ^ θ := hstep hexp_sp
            rw [heq]
            exact hsp.trans (mul_le_mul_of_nonneg_right (by linarith only [hM1, hM2]) hθnn)
      calc κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
            |tilingBallIntegral p φ h (r h) x - discreteBallSum p φ h (r h) x|
          ≤ κ_op * (r h) ^ (-((d : ℝ) + s * p)) * (C₂ * B_quad) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (κ_op * C₂) * ((r h) ^ (-((d : ℝ) + s * p)) * B_quad) := by ring
        _ ≤ (κ_op * C₂) * ((M_exp (p * (1 - s) - 3) + M_exp (p - 2 - s * p) +
              M_exp (-s * p)) * h ^ θ) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (κ_op * C₂ * (M_exp (p * (1 - s) - 3) + M_exp (p - 2 - s * p) +
              M_exp (-s * p))) * h ^ θ := by ring
    have hif_min : (if 0 ≤ p - 2 - s * p then h else h * (r h) ^ (p - 2 - s * p)) ≤
        (M_exp 0 + M_exp (p - 2 - s * p)) * h ^ θ := by
      have hM4 := hM_pos 0; have hM2 := hM_pos (p - 2 - s * p)
      have hθnn : 0 ≤ h ^ θ := Real.rpow_nonneg hh0.le θ
      split_ifs with h0
      · have h1 := hstep hexp_min0
        rw [Real.rpow_one, Real.rpow_zero, one_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM2.le) hθnn)
      · have hlt : p * (1 - s) < 2 := by linarith only [h0]
        have h1 : (r h) ^ (p - 2 - s * p) * h ≤ M_exp (p - 2 - s * p) * h ^ θ := by
          simpa only [Real.rpow_one] using hstep (hexp_lt2 hlt)
        rw [mul_comm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM4.le) hθnn)
    have hterm_tail_int :
        |tilingTailIntegral s p φ h (r h) x - discreteTailSumInt s p φ h (r h) x| ≤
          (C_in * (M_exp 0 + M_exp (p - 2 - s * p) + M_exp (-s * p))) * h ^ θ +
            ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
              |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
                pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| := by
      let f_err : (Fin d → ℤ) → ℝ := fun α ↦
        ∫ y in gridCube h α, (pLaplaceVec p (φ (x + y) - φ x) -
          pLaplaceVec p (φ (x + gridPoint h α) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)
      have hin_x := hin hr0 hr1 hh0 hh_q hx
      have hout_x := hout_sum hh0 x hx
      have hsplit_t := split_exterior_tsum_le (h := h) (r := r h) (R_in := R_in)
        (g := fun α ↦ |f_err α|) (g_in := fun α ↦ |f_err α|) (g_out := fun α ↦ |f_err α|)
        (fun _ ↦ abs_nonneg _) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
        hin_x.1 hout_x (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
      have habs_tsum : |tilingTailIntegral s p φ h (r h) x - discreteTailSumInt s p φ h (r h) x| ≤
          ∑' α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 (r h)}, |f_err α.1| := by
        rw [tilingTailIntegral_sub_discreteTailSumInt_eq hd hs₀ hp hh0 hr0 hφ_meas hbdd x]
        have hnorm_sum : Summable
            (fun α : {α : Fin d → ℤ // gridPoint h α ∉ Metric.ball 0 (r h)} ↦ ‖f_err α.1‖) := by
          simpa [Real.norm_eq_abs] using hsplit_t.1
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      have hbd_in : (if 2 ≤ p then (if 0 ≤ p - 2 - s * p then h else h * (r h) ^ (p - 2 - s * p))
            else h ^ (p - 1) * (r h) ^ (-s * p)) ≤
          (M_exp 0 + M_exp (p - 2 - s * p) + M_exp (-s * p)) * h ^ θ := by
        have hM4 := hM_pos 0; have hM2 := hM_pos (p - 2 - s * p); have hM3 := hM_pos (-s * p)
        have hθnn : 0 ≤ h ^ θ := Real.rpow_nonneg hh0.le θ
        by_cases hp2 : 2 ≤ p
        · simp only [hp2, ↓reduceIte]
          exact hif_min.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM3.le) hθnn)
        · simp only [hp2, ↓reduceIte]
          have h1 : (r h) ^ (-s * p) * h ^ (p - 1) ≤ M_exp (-s * p) * h ^ θ := hstep hexp_sp
          rw [mul_comm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hM4, hM2]) hθnn)
      calc |tilingTailIntegral s p φ h (r h) x - discreteTailSumInt s p φ h (r h) x|
          ≤ (∑' α : {α : Fin d → ℤ // r h ≤ ‖gridPoint h α‖ ∧ ‖gridPoint h α‖ < R_in},
                |f_err α.1|) +
              ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, |f_err α.1| :=
            habs_tsum.trans hsplit_t.2
        _ ≤ C_in * (if 2 ≤ p then (if 0 ≤ p - 2 - s * p then h else h * (r h) ^ (p - 2 - s * p))
              else h ^ (p - 1) * (r h) ^ (-s * p)) +
              ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, |f_err α.1| :=
            add_le_add hin_x.2 le_rfl
        _ ≤ (C_in * (M_exp 0 + M_exp (p - 2 - s * p) + M_exp (-s * p))) * h ^ θ +
              ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖}, |f_err α.1| := by
            refine add_le_add ?_ le_rfl
            calc C_in * _ ≤ C_in * ((M_exp 0 + M_exp (p - 2 - s * p) + M_exp (-s * p)) * h ^ θ) :=
                  mul_le_mul_of_nonneg_left hbd_in hCin_pos.le
              _ = _ := by ring
    have hterm_asymp : |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ (r h) x| ≤
        (C₅ * M_exp (γ + p * (1 - s))) * h ^ θ := by
      have ha := hA hr0 hrRa hx
      have h1 := hstep hexp_asymp
      rw [Real.rpow_zero, mul_one] at h1
      calc |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ (r h) x|
          ≤ C₅ * (r h) ^ (γ + p * (1 - s)) := ha
        _ ≤ C₅ * (M_exp (γ + p * (1 - s)) * h ^ θ) :=
            mul_le_mul_of_nonneg_left h1 hC₅_pos.le
        _ = (C₅ * M_exp (γ + p * (1 - s))) * h ^ θ := by ring
    have hM0_nn : 0 ≤ M_exp 0 := (hM_pos 0).le
    have hM2_nn : 0 ≤ M_exp (p - 2 - s * p) := (hM_pos (p - 2 - s * p)).le
    have hCmid_nn : 0 ≤ (C_mid * (M_exp 0 + M_exp (p - 2 - s * p))) * h ^ θ :=
      mul_nonneg (mul_nonneg hCmid_pos.le (add_nonneg hM0_nn hM2_nn)) (Real.rpow_nonneg hh0.le θ)
    have hKp_eq : K_p * h ^ θ =
        ((κ_op * C₁ * M_exp (p - 1 - s * p)) * h ^ θ +
          (κ_op * C₂ * (M_exp (p * (1 - s) - 3) + M_exp (p - 2 - s * p) + M_exp (-s * p))) *
            h ^ θ) +
        ((C₃ * M_exp (p - 1 - s * p)) * h ^ θ +
          (C_in * (M_exp 0 + M_exp (p - 2 - s * p) + M_exp (-s * p))) * h ^ θ) +
        (C_mid * (M_exp 0 + M_exp (p - 2 - s * p))) * h ^ θ +
        (C₅ * M_exp (γ + p * (1 - s))) * h ^ θ := by
      dsimp [K_p]; ring
    have hsplit_int :=
      abs_discreteFracPLapInt_sub_fracPLaplacianPV_le hs₁ (by linarith) hh0 hr0 hint
    rw [hpref, mul_add] at hsplit_int
    have hint_le : |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
        K_p * h ^ θ + ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| := by
      have h12 : κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
            |symmBallIntegral p φ (r h) x - tilingBallIntegral p φ h (r h) x| +
          κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
            |tilingBallIntegral p φ h (r h) x - discreteBallSum p φ h (r h) x| ≤
          (κ_op * C₁ * M_exp (p - 1 - s * p)) * h ^ θ +
            (κ_op * C₂ * (M_exp (p * (1 - s) - 3) + M_exp (p - 2 - s * p) + M_exp (-s * p))) *
              h ^ θ :=
        add_le_add hterm_shell1 hterm_bquad
      have h34 : |tailIntegral s p φ (r h) x - tilingTailIntegral s p φ h (r h) x| +
          |tilingTailIntegral s p φ h (r h) x - discreteTailSumInt s p φ h (r h) x| ≤
          (C₃ * M_exp (p - 1 - s * p)) * h ^ θ +
            (C_in * (M_exp 0 + M_exp (p - 2 - s * p) + M_exp (-s * p))) * h ^ θ +
            ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
              |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
                pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| := by
        simpa [add_assoc] using add_le_add hterm_shell2 hterm_tail_int
      have h1234 := add_le_add h12 h34
      have h12345_sum := (add_le_add h1234 hterm_asymp).trans (le_add_of_nonneg_right hCmid_nn)
      have h12345 :
          κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
              |symmBallIntegral p φ (r h) x - tilingBallIntegral p φ h (r h) x| +
            κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
              |tilingBallIntegral p φ h (r h) x - discreteBallSum p φ h (r h) x| +
            |tailIntegral s p φ (r h) x - tilingTailIntegral s p φ h (r h) x| +
            |tilingTailIntegral s p φ h (r h) x - discreteTailSumInt s p φ h (r h) x| +
            |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ (r h) x| ≤
          K_p * h ^ θ + ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
            |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
              pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) /
              ‖y‖ ^ ((d : ℝ) + s * p)| := by
        calc _ = (κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
                  |symmBallIntegral p φ (r h) x - tilingBallIntegral p φ h (r h) x| +
                κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
                  |tilingBallIntegral p φ h (r h) x - discreteBallSum p φ h (r h) x|) +
              (|tailIntegral s p φ (r h) x - tilingTailIntegral s p φ h (r h) x| +
                |tilingTailIntegral s p φ h (r h) x - discreteTailSumInt s p φ h (r h) x|) +
              |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ (r h) x| := by ring
          _ ≤ _ := h12345_sum
          _ = _ := by rw [hKp_eq]; ring
      exact hsplit_int.trans h12345
    have hsplit_mid :=
      abs_discreteFracPLapMid_sub_fracPLaplacianPV_le hs₁ (by linarith) hh0 hr0 hint
    rw [hpref, mul_add] at hsplit_mid
    have htri_tail : |tilingTailIntegral s p φ h (r h) x - discreteTailSumMid s p φ h (r h) x| ≤
        |tilingTailIntegral s p φ h (r h) x - discreteTailSumInt s p φ h (r h) x| +
          |discreteTailSumInt s p φ h (r h) x - discreteTailSumMid s p φ h (r h) x| := by
      rw [show tilingTailIntegral s p φ h (r h) x - discreteTailSumMid s p φ h (r h) x =
        (tilingTailIntegral s p φ h (r h) x - discreteTailSumInt s p φ h (r h) x) +
          (discreteTailSumInt s p φ h (r h) x - discreteTailSumMid s p φ h (r h) x) by ring]
      exact abs_add_le _ _
    have hterm_mid_diff :
        |discreteTailSumInt s p φ h (r h) x - discreteTailSumMid s p φ h (r h) x| ≤
          (C_mid * (M_exp 0 + M_exp (p - 2 - s * p))) * h ^ θ :=
      (hmid hr0 hrR hh0 hh_mid hx).trans
        ((mul_le_mul_of_nonneg_left hif_min hCmid_pos.le).trans_eq (mul_assoc _ _ _).symm)
    have hmid_le : |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x| ≤
        K_p * h ^ θ + ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
          |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| := by
      have h12 : κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
            |symmBallIntegral p φ (r h) x - tilingBallIntegral p φ h (r h) x| +
          κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
            |tilingBallIntegral p φ h (r h) x - discreteBallSum p φ h (r h) x| ≤
          (κ_op * C₁ * M_exp (p - 1 - s * p)) * h ^ θ +
            (κ_op * C₂ * (M_exp (p * (1 - s) - 3) + M_exp (p - 2 - s * p) + M_exp (-s * p))) *
              h ^ θ :=
        add_le_add hterm_shell1 hterm_bquad
      have h4_mid : |tilingTailIntegral s p φ h (r h) x - discreteTailSumMid s p φ h (r h) x| ≤
          (C_in * (M_exp 0 + M_exp (p - 2 - s * p) + M_exp (-s * p))) * h ^ θ +
            ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
              |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
                pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| +
            (C_mid * (M_exp 0 + M_exp (p - 2 - s * p))) * h ^ θ :=
        htri_tail.trans (add_le_add hterm_tail_int hterm_mid_diff)
      have h34_mid := add_le_add hterm_shell2 h4_mid
      have h12345 := add_le_add (add_le_add h12 h34_mid) hterm_asymp
      have h12345' :
          κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
              |symmBallIntegral p φ (r h) x - tilingBallIntegral p φ h (r h) x| +
            κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
              |tilingBallIntegral p φ h (r h) x - discreteBallSum p φ h (r h) x| +
            |tailIntegral s p φ (r h) x - tilingTailIntegral s p φ h (r h) x| +
            |tilingTailIntegral s p φ h (r h) x - discreteTailSumMid s p φ h (r h) x| +
            |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ (r h) x| ≤
          K_p * h ^ θ + ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
            |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
              pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| := by
        calc _ = (κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
                  |symmBallIntegral p φ (r h) x - tilingBallIntegral p φ h (r h) x| +
                κ_op * (r h) ^ (-((d : ℝ) + s * p)) *
                  |tilingBallIntegral p φ h (r h) x - discreteBallSum p φ h (r h) x|) +
              (|tailIntegral s p φ (r h) x - tilingTailIntegral s p φ h (r h) x| +
                |tilingTailIntegral s p φ h (r h) x - discreteTailSumMid s p φ h (r h) x|) +
              |negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ (r h) x| := by ring
          _ ≤ _ := h12345
          _ = _ := by rw [hKp_eq]; ring
      exact hsplit_mid.trans h12345'
    exact ⟨hint_le, hmid_le⟩
  have hpow_lim : Tendsto (fun h : ℝ ↦ K_p * h ^ θ) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun h : ℝ ↦ h ^ θ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hθ_pos.ne'] using
        ((Real.continuous_rpow_const hθ_pos.le).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hpow.const_mul K_p
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  constructor <;> intro ε hε
  · obtain ⟨δ, hδ_pos, hδ⟩ :=
      outer_cube_int_error_tendsto_zero_of_continuous hd hs₀ hp hR0 hcont hbdd
        (ε / 2) (by positivity)
    filter_upwards [hcore, hpow_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)),
      Ioo_mem_nhdsGT hδ_pos] with h hc hpow_lt hh x hx
    rw [Real.dist_eq, abs_sub_comm]
    calc |discreteFracPLapInt s p h (r h) φ x - fracPLaplacianPV s p φ x|
        ≤ K_p * h ^ θ + ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
            |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
              pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| :=
          (hc hx).1
      _ < ε / 2 + ε / 2 := add_lt_add hpow_lt (hδ hh.1 hh.2 hx).2
      _ = ε := add_halves ε
  · obtain ⟨δ, hδ_pos, hδ⟩ :=
      outer_cube_int_error_tendsto_zero_of_continuous hd hs₀ hp hR0 hcont hbdd
        (ε / 2) (by positivity)
    filter_upwards [hcore, hpow_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)),
      Ioo_mem_nhdsGT hδ_pos] with h hc hpow_lt hh x hx
    rw [Real.dist_eq, abs_sub_comm]
    calc |discreteFracPLapMid s p h (r h) φ x - fracPLaplacianPV s p φ x|
        ≤ K_p * h ^ θ + ∑' α : {α : Fin d → ℤ // R_in ≤ ‖gridPoint h α‖},
            |∫ y in gridCube h α.1, (pLaplaceVec p (φ (x + y) - φ x) -
              pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) / ‖y‖ ^ ((d : ℝ) + s * p)| :=
          (hc hx).2
      _ < ε / 2 + ε / 2 := add_lt_add hpow_lt (hδ hh.1 hh.2 hx).2
      _ = ε := add_halves ε

/-- Theorem 2.6 (`2023-03-04-OrdersMVP.tex:493-497`) under the hypotheses of Theorem 2.1
(`2 ≤ p`): for `μ = convMeshExponent p s ∈ (0, 1]` and every `r ≍ h ^ μ`, both
`discreteFracPLapInt` and `discreteFracPLapMid` converge uniformly on `ball x₀ (R / 2)` as
`h → 0⁺`. -/
theorem discretization_conv_unif (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hcont : Continuous φ) (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    ∃ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ → ∀ {r : ℝ → ℝ},
      (∀ᶠ h in 𝓝[>] 0, c₁ * h ^ μ ≤ r h ∧ r h ≤ c₂ * h ^ μ) →
        TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
            (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) ∧
          TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
            (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) := by
  have hd_eucl : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  refine ⟨convMeshExponent p s, convMeshExponent_mem_Ioc (by linarith) hs₀,
    fun {c₁ c₂} hc₁ hc₁₂ {r} hr_asymp ↦ ?_⟩
  exact tendstoUniformlyOn_discreteFracPLap_of_asymp hd hs₀ hs₁ (by linarith)
    (unifConvOrder_pos hp) hc₁ hc₁₂ hR0 hR1 (by positivity) hφ hcont hbdd (Or.inl hp)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_unif hd_eucl hs₀ hs₁ hp hR1 hφ
      hcont.aestronglyMeasurable hbdd) hr_asymp

/-- Theorem 2.6 (`2023-03-04-OrdersMVP.tex:493-497`) under the hypotheses of Theorem 2.3
(`2 ≤ d`, `1 < p`, `∇ φ ≠ 0` on `closure (ball x₀ R)`): for `μ = convMeshExponent p s ∈ (0, 1]`
and every `r ≍ h ^ μ`, both `discreteFracPLapInt` and `discreteFracPLapMid` converge uniformly on
`ball x₀ (noncritRadius x₀ R φ / 2)` as `h → 0⁺`. -/
theorem discretization_conv_noncrit (hd : 2 ≤ d) {s p γ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hγ : IsNoncritConvOrder p γ) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hcont : Continuous φ) (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hgrad_cont : ContinuousOn (∇ φ) (closure (Metric.ball x₀ R)))
    (hne : ∀ z ∈ closure (Metric.ball x₀ R), ∇ φ z ≠ 0) :
    0 < noncritRadius x₀ R φ ∧
      ∃ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ → ∀ {r : ℝ → ℝ},
        (∀ᶠ h in 𝓝[>] 0, c₁ * h ^ μ ≤ r h ∧ r h ≤ c₂ * h ^ μ) →
          TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
              (fracPLaplacianPV s p φ) (𝓝[>] 0)
              (Metric.ball x₀ (noncritRadius x₀ R φ / 2)) ∧
            TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
              (fracPLaplacianPV s p φ) (𝓝[>] 0)
              (Metric.ball x₀ (noncritRadius x₀ R φ / 2)) := by
  have hd_eucl : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ :=
    gradInfNorm_pos_of_continuousOn_closure Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hR0) hgrad_cont hne
  have hR_nc : 0 < noncritRadius x₀ R φ := noncritRadius_pos hR0 hgrad
  have hsub : Metric.ball x₀ (noncritRadius x₀ R φ / 2) ⊆ Metric.ball x₀ (R / 2) :=
    Metric.ball_subset_ball (by linarith [noncritRadius_le_half x₀ R φ])
  obtain ⟨hp1, hγ0⟩ := hγ.one_lt_and_pos
  refine ⟨hR_nc, convMeshExponent p s, convMeshExponent_mem_Ioc hp1 hs₀,
    fun {c₁ c₂} hc₁ hc₁₂ {r} hr_asymp ↦ ?_⟩
  obtain ⟨hInt, hMid⟩ := tendstoUniformlyOn_discreteFracPLap_of_asymp (Nat.one_le_of_lt hd)
    hs₀ hs₁ hp1 hγ0 hc₁ hc₁₂ hR0 hR1 hR_nc hφ hcont hbdd (Or.inr hgrad)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_noncrit hd_eucl hs₀ hs₁ hγ hR1 hφ
      hcont.aestronglyMeasurable hbdd hgrad) hr_asymp
  exact ⟨hInt.mono hsub, hMid.mono hsub⟩

/-- Theorem 2.6 (`2023-03-04-OrdersMVP.tex:493-497`) under the hypotheses of Theorem 2.5
(`d = 1`, `1 < p`, `∇ φ ≠ 0` on `closure (ball x₀ R)`): for `μ = convMeshExponent p s ∈ (0, 1]`
and every `r ≍ h ^ μ`, both `discreteFracPLapInt` and `discreteFracPLapMid` converge uniformly on
`ball x₀ (R / 2)` as `h → 0⁺`. -/
theorem discretization_conv_one_dim {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hcont : Continuous φ) (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    (hgrad_cont : ContinuousOn (∇ φ) (closure (Metric.ball x₀ R)))
    (hne : ∀ z ∈ closure (Metric.ball x₀ R), ∇ φ z ≠ 0) :
    0 < noncritRadius1D x₀ R φ ∧
      ∃ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ → ∀ {r : ℝ → ℝ},
        (∀ᶠ h in 𝓝[>] 0, c₁ * h ^ μ ≤ r h ∧ r h ≤ c₂ * h ^ μ) →
          TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
              (fracPLaplacianPV s p φ) (𝓝[>] 0)
              (Metric.ball x₀ (R / 2)) ∧
            TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
              (fracPLaplacianPV s p φ) (𝓝[>] 0)
              (Metric.ball x₀ (R / 2)) := by
  have hd1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ :=
    gradInfNorm_pos_of_continuousOn_closure Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hR0) hgrad_cont hne
  have hR_nc : 0 < noncritRadius1D x₀ R φ := noncritRadius1D_pos hR0 hgrad
  refine ⟨hR_nc, convMeshExponent p s, convMeshExponent_mem_Ioc hp hs₀,
    fun {c₁ c₂} hc₁ hc₁₂ {r} hr_asymp ↦ ?_⟩
  exact tendstoUniformlyOn_discreteFracPLap_of_asymp le_rfl hs₀ hs₁ hp two_pos
    hc₁ hc₁₂ hR0 hR1 hR_nc hφ hcont hbdd (Or.inr hgrad)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_le_of_finrank_eq_one hd1 hs₀ hs₁ hp hR1 hφ
      hcont.aestronglyMeasurable hbdd hgrad) hr_asymp

end UniformConvergenceTheorem

/-! ### Section 3: Quantitative `TendstoUniformlyOn` Corollaries and `d = 2` Witness -/

section QuantitativeCorollariesAndWitness

variable {d : ℕ}

/-- Algebraic rate `O(h ^ θ)` (`0 < θ`) implies `TendstoUniformlyOn`. -/
theorem tendstoUniformlyOn_of_eventually_le_rpow {X : Type*} {T : ℝ → X → ℝ} {f : X → ℝ}
    {S : Set X} {C θ : ℝ} (hθ : 0 < θ)
    (hbd : ∀ᶠ h in 𝓝[>] 0, ∀ x ∈ S, |T h x - f x| ≤ C * h ^ θ) :
    TendstoUniformlyOn T f (𝓝[>] 0) S := by
  have hlim : Tendsto (fun h : ℝ ↦ C * h ^ θ) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun h : ℝ ↦ h ^ θ) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hθ.ne'] using
        ((Real.continuous_rpow_const hθ.le).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hpow.const_mul C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hbd, hlim.eventually (Iio_mem_nhds hε)] with h hh hlt x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (hh x hx).trans_lt hlt

/-- Quantitative `O(h)` first-order uniform convergence corollary in Case (i.a) (`3 < p`,
`2 ≤ p * (1 - s)`, `r ≍ h`) for both `discreteFracPLapInt` and `discreteFracPLapMid`. -/
theorem tendstoUniformlyOn_discreteFracPLap_unif_supercubic_ge_two_order_one (hd : 1 ≤ d)
    {s p c₁ c₂ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 3 < p) (hge : 2 ≤ p * (1 - s))
    (hc₁ : 4 * Real.sqrt d ≤ c₁) (hc₁₂ : c₁ ≤ c₂) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) {r : ℝ → ℝ}
    (hr_asymp : ∀ᶠ h in 𝓝[>] 0, c₁ * h ≤ r h ∧ r h ≤ c₂ * h) :
    TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) := by
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  obtain ⟨C₁, _, hbd₁⟩ := discreteFracPLapInt_unif_supercubic_ge_two_order_one hd hs₀ hs₁ hp hge
    (by linarith) hc₁₂ hR0 hR1 hφ hbdd hlip hr_asymp
  obtain ⟨C₂, _, hbd₂⟩ := discreteFracPLapMid_unif_supercubic_ge_two_order_one hd hs₀ hs₁ hp hge
    hc₁ hc₁₂ hR0 hR1 hφ hbdd hlip hr_asymp
  refine ⟨tendstoUniformlyOn_of_eventually_le_rpow (C := C₁) (θ := 1) one_pos ?_,
    tendstoUniformlyOn_of_eventually_le_rpow (C := C₂) (θ := 1) one_pos ?_⟩
  · filter_upwards [hbd₁] with h hh x hx
    simpa only [Real.rpow_one] using hh hx
  · filter_upwards [hbd₂] with h hh x hx
    simpa only [Real.rpow_one] using hh hx

/-- Quantitative non-critical uniform convergence corollary in Cases (i.b)–(ii.b) (`2 ≤ p`,
`p * (1 - s) < 2`, `μ = 1 / (γ + 2)`). -/
theorem tendstoUniformlyOn_discreteFracPLap_noncrit_lt_two_opt (hd : 1 ≤ d) {s p γ c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) (hlt : p * (1 - s) < 2)
    (hγ : IsNoncritConvOrder p γ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ)
    {r : ℝ → ℝ} (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ (1 / (γ + 2)) ≤ r h ∧ r h ≤ c₂ * h ^ (1 / (γ + 2))) :
    TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) := by
  obtain ⟨h13, C, _, hbd⟩ := discreteFracPLap_noncrit_lt_two_opt hd hs₀ hs₁ hp hlt hγ hc₁ hc₁₂ hR0
    hR1 hφ hbdd hlip hgrad hr_asymp
  have hθ : 0 < (γ + p * (1 - s)) / (γ + 2) := lt_trans (by norm_num) h13
  exact ⟨tendstoUniformlyOn_of_eventually_le_rpow (C := C) hθ (hbd.mono fun _ hh _ hx ↦ (hh hx).1),
    tendstoUniformlyOn_of_eventually_le_rpow (C := C) hθ (hbd.mono fun _ hh _ hx ↦ (hh hx).2)⟩

/-- Quantitative `O(h)` first-order uniform convergence corollary in Case (ii.a) (`2 ≤ p ≤ 3`,
`2 ≤ p * (1 - s)`, `μ = 1 / (unifConvOrder p + p * (1 - s))`). -/
theorem tendstoUniformlyOn_discreteFracPLap_unif_intermediate_ge_two_order_one (hd : 1 ≤ d)
    {s p c₁ c₂ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    (hge : 2 ≤ p * (1 - s)) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ) {r : ℝ → ℝ}
    (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ (1 / (unifConvOrder p + p * (1 - s))) ≤ r h ∧
        r h ≤ c₂ * h ^ (1 / (unifConvOrder p + p * (1 - s)))) :
    TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) := by
  obtain ⟨C, _, hbd⟩ := discreteFracPLap_unif_intermediate_ge_two_order_one hd hs₀ hs₁ hp2 hp3 hge
    hc₁ hc₁₂ hR0 hR1 hφ hbdd hlip hr_asymp
  refine ⟨tendstoUniformlyOn_of_eventually_le_rpow (C := C) (θ := 1) one_pos
      (hbd.mono fun _ hh x hx ↦ by simpa only [Real.rpow_one] using (hh hx).1),
    tendstoUniformlyOn_of_eventually_le_rpow (C := C) (θ := 1) one_pos
      (hbd.mono fun _ hh x hx ↦ by simpa only [Real.rpow_one] using (hh hx).2)⟩

/-- Quantitative Case (iii) (`1 < p < 2`) uniform convergence corollary away from critical points at
`μ = (p - 1) / (γ + p)`. -/
theorem tendstoUniformlyOn_discreteFracPLap_noncrit_subquadratic_opt (hd : 1 ≤ d) {s p γ c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp1 : 1 < p) (hp2 : p < 2)
    (hγ : IsNoncritConvOrder p γ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ)
    {r : ℝ → ℝ} (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ ((p - 1) / (γ + p)) ≤ r h ∧ r h ≤ c₂ * h ^ ((p - 1) / (γ + p))) :
    TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) := by
  obtain ⟨hθ, C, _, hbd⟩ := discreteFracPLap_noncrit_subquadratic_opt hd hs₀ hs₁ hp1 hp2 hγ hc₁ hc₁₂
    hR0 hR1 hφ hbdd hlip hgrad hr_asymp
  exact ⟨tendstoUniformlyOn_of_eventually_le_rpow (C := C) hθ (hbd.mono fun _ hh _ hx ↦ (hh hx).1),
    tendstoUniformlyOn_of_eventually_le_rpow (C := C) hθ (hbd.mono fun _ hh _ hx ↦ (hh hx).2)⟩

/-- Quantitative 1D (`d = 1`) Case (iii) (`1 < p < 2`) uniform convergence corollary away from
critical points at `μ = (p - 1) / (2 + p)`. -/
theorem tendstoUniformlyOn_discreteFracPLap_one_dim_subquadratic_opt {s p c₁ c₂ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp1 : 1 < p) (hp2 : p < 2)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ))
    {L_φ : ℝ≥0} (hlip : LipschitzWith L_φ φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ)
    {r : ℝ → ℝ} (hr_asymp : ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ ((p - 1) / (2 + p)) ≤ r h ∧ r h ≤ c₂ * h ^ ((p - 1) / (2 + p))) :
    TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid s p h (r h) φ x)
        (fracPLaplacianPV s p φ) (𝓝[>] 0) (Metric.ball x₀ (R / 2)) := by
  obtain ⟨hθ, C, _, hbd⟩ := discreteFracPLap_one_dim_subquadratic_opt hs₀ hs₁ hp1 hp2 hc₁ hc₁₂
    hR0 hR1 hφ hbdd hlip hgrad hr_asymp
  exact ⟨tendstoUniformlyOn_of_eventually_le_rpow (C := C) hθ (hbd.mono fun _ hh _ hx ↦ (hh hx).1),
    tendstoUniformlyOn_of_eventually_le_rpow (C := C) hθ (hbd.mono fun _ hh _ hx ↦ (hh hx).2)⟩

/-- Concrete `[Nontrivial]` `d = 2` witness on `EuclideanSpace ℝ (Fin 2)`: for `φ(z) = sin(z_0)`,
both `discreteFracPLapInt` and `discreteFracPLapMid` converge uniformly on
`ball 0 (noncritRadius / 2)` at `p = 3 / 2, s = 1 / 2`
(`r h = h ^ convMeshExponent (3 / 2) (1 / 2)`) and at `O(h)` first-order rate on
`ball 0 (1 / 4)` at `p = 4, s = 1 / 2` (`r h = 4 * √2 * h`). -/
theorem witness_discretization_conv_dim2 :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let φ : E₂ → ℝ := fun z ↦ Real.sin (z 0)
    let μ := convMeshExponent (3 / 2) (1 / 2)
    μ ∈ Set.Ioc (0 : ℝ) 1 ∧
      0 < noncritRadius (0 : E₂) (1 / 2) φ ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt (1 / 2) (3 / 2) h (h ^ μ) φ x)
        (fracPLaplacianPV (1 / 2) (3 / 2) φ) (𝓝[>] 0)
        (Metric.ball (0 : E₂) (noncritRadius (0 : E₂) (1 / 2) φ / 2)) ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapMid (1 / 2) (3 / 2) h (h ^ μ) φ x)
        (fracPLaplacianPV (1 / 2) (3 / 2) φ) (𝓝[>] 0)
        (Metric.ball (0 : E₂) (noncritRadius (0 : E₂) (1 / 2) φ / 2)) ∧
      (∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : E₂}, x ∈ Metric.ball (0 : E₂) ((1 / 2 : ℝ) / 2) →
        |discreteFracPLapInt (1 / 2) 4 h ((4 * Real.sqrt 2) * h) φ x -
            fracPLaplacianPV (1 / 2) 4 φ x| ≤ C * h ∧
          |discreteFracPLapMid (1 / 2) 4 h ((4 * Real.sqrt 2) * h) φ x -
            fracPLaplacianPV (1 / 2) 4 φ x| ≤ C * h) ∧
      TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt (1 / 2) 4 h ((4 * Real.sqrt 2) * h) φ x)
        (fracPLaplacianPV (1 / 2) 4 φ) (𝓝[>] 0) (Metric.ball (0 : E₂) ((1 / 2 : ℝ) / 2)) := by
  intro E₂ φ μ
  let L : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hsmooth : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n φ := Real.contDiff_sin.comp L.contDiff
  have hφ4 : IsBoundedContDiffOn 4 (Metric.ball (0 : E₂) (1 / 2)) φ :=
    isBoundedContDiffOn_of_contDiff_of_isBounded Metric.isBounded_ball hsmooth
  have hcont : Continuous φ := (hsmooth (n := (0 : ℕ))).continuous
  have hbdd : BddAbove ((fun z : E₂ ↦ |φ z|) '' Set.univ) :=
    ⟨1, by rintro _ ⟨z, _, rfl⟩; exact Real.abs_sin_le_one (z 0)⟩
  have hlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    have h1 : dist (φ z₁) (φ z₂) ≤ dist (z₁ 0) (z₂ 0) := by
      simpa [φ, one_mul] using Real.lipschitzWith_sin.dist_le_mul (z₁ 0) (z₂ 0)
    have h2 : dist (z₁ 0) (z₂ 0) ≤ dist z₁ z₂ := by
      rw [Real.dist_eq, dist_eq_norm]
      change |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖
      have hsub : z₁ 0 - z₂ 0 = (z₁ - z₂) 0 := rfl
      rw [hsub, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (z₁ - z₂) 0
    simpa only [NNReal.coe_one, one_mul] using h1.trans h2
  have hgrad_cont : ContinuousOn (∇ φ) (closure (Metric.ball (0 : E₂) (1 / 2))) :=
    ((hsmooth (n := (2 : ℕ))).continuous_gradient (by norm_num)).continuousOn
  have hne : ∀ z ∈ closure (Metric.ball (0 : E₂) (1 / 2)), ∇ φ z ≠ 0 := by
    intro z hz
    have hz_cb := closure_ball_subset_closedBall hz
    have hz0 : |z 0| ≤ 1 / 2 := (PiLp.norm_apply_le z 0).trans (mem_closedBall_zero_iff.mp hz_cb)
    let e₀ : E₂ := EuclideanSpace.single 0 1
    have hfderiv : fderiv ℝ φ z e₀ = Real.cos (z 0) := by
      change fderiv ℝ (Real.sin ∘ L) z e₀ = Real.cos (z 0)
      rw [((Real.hasDerivAt_sin (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv]
      simp [L, e₀, EuclideanSpace.coe_proj ℝ]
    have hcos_pos : 0 < Real.cos (z 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi, (abs_le.mp hz0).1],
        by linarith [Real.two_le_pi, (abs_le.mp hz0).2]⟩
    intro h0
    rw [TauCeti.gradient_eq_zero_iff] at h0
    rw [h0, zero_apply] at hfderiv; linarith
  have hgrad_pos : 0 < gradInfNorm (Metric.ball (0 : E₂) (1 / 2)) φ :=
    gradInfNorm_pos_of_continuousOn_closure Metric.isBounded_ball
      (Metric.nonempty_ball.mpr (by norm_num)) hgrad_cont hne
  have hnc_pos : 0 < noncritRadius (0 : E₂) (1 / 2) φ :=
    noncritRadius_pos (by norm_num) hgrad_pos
  have hsub : Metric.ball (0 : E₂) (noncritRadius (0 : E₂) (1 / 2) φ / 2) ⊆
      Metric.ball (0 : E₂) (1 / 2 / 2) :=
    Metric.ball_subset_ball (by linarith [noncritRadius_le_half (0 : E₂) (1 / 2) φ])
  have hd_eucl : 1 ≤ Module.finrank ℝ E₂ := by simp [E₂]
  have hr_sub : ∀ᶠ h in 𝓝[>] 0, (1 : ℝ) * h ^ μ ≤ h ^ μ ∧ h ^ μ ≤ (1 : ℝ) * h ^ μ :=
    Eventually.of_forall fun h ↦ by simp only [one_mul]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hInt_sub, hMid_sub⟩ := tendstoUniformlyOn_discreteFracPLap_of_asymp (d := 2) (by decide)
    (s := 1 / 2) (p := 3 / 2) (γ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one le_rfl (by norm_num) (by norm_num) hnc_pos hφ4 hcont hbdd (Or.inr hgrad_pos)
    (exists_negFracPLaplacianPV_sub_asympExpFracPLap_noncrit hd_eucl (by norm_num) (by norm_num)
      witness_isNoncritConvOrder_subquadratic (by norm_num) hφ4 hcont.aestronglyMeasurable hbdd
      hgrad_pos) hr_sub
  have hc4_pos : 0 < 4 * Real.sqrt (2 : ℕ) := by positivity
  have hr_sup : ∀ᶠ h in 𝓝[>] 0,
      (4 * Real.sqrt (2 : ℕ)) * h ≤ (4 * Real.sqrt 2) * h ∧
        (4 * Real.sqrt 2) * h ≤ (4 * Real.sqrt (2 : ℕ)) * h :=
    Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := discreteFracPLapInt_unif_supercubic_ge_two_order_one (d := 2)
    (by decide) (s := 1 / 2) (p := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have : 1 ≤ Real.sqrt (2 : ℕ) := Real.one_le_sqrt.mpr (by norm_num); linarith) le_rfl
    (by norm_num) (by norm_num) hφ4 hbdd hlip hr_sup
  obtain ⟨C₂, _, hbd₂⟩ := discreteFracPLapMid_unif_supercubic_ge_two_order_one (d := 2)
    (by decide) (s := 1 / 2) (p := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl (by norm_num) (by norm_num) hφ4 hbdd hlip hr_sup
  have hC_ev : ∃ C > 0, ∀ᶠ h in 𝓝[>] 0, ∀ {x : E₂}, x ∈ Metric.ball (0 : E₂) ((1 / 2 : ℝ) / 2) →
      |discreteFracPLapInt (1 / 2) 4 h ((4 * Real.sqrt 2) * h) φ x -
          fracPLaplacianPV (1 / 2) 4 φ x| ≤ C * h ∧
        |discreteFracPLapMid (1 / 2) 4 h ((4 * Real.sqrt 2) * h) φ x -
          fracPLaplacianPV (1 / 2) 4 φ x| ≤ C * h := by
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, ?_⟩
    filter_upwards [hbd₁, hbd₂, Ioo_mem_nhdsGT zero_lt_one] with h h1 h2 ⟨hh0, _⟩ x hx
    exact ⟨(h1 hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh0.le),
      (h2 hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh0.le)⟩
  obtain ⟨C, _, hbd⟩ := hC_ev
  refine ⟨convMeshExponent_mem_Ioc (by norm_num) (by norm_num), hnc_pos,
    hInt_sub.mono hsub, hMid_sub.mono hsub, ⟨C, ‹0 < C›, hbd⟩,
    tendstoUniformlyOn_of_eventually_le_rpow (C := C) (θ := 1) one_pos
      (hbd.mono fun _ hh x hx ↦ by simpa only [Real.rpow_one] using (hh hx).1)⟩

end QuantitativeCorollariesAndWitness

/-! ### Section 4: Counterexample Showing Necessity of `Continuous φ` in Theorem 2.6 -/

section ContinuityCounterexample

private def dirichletIndSet1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z | 1 ≤ |z 0| ∧ z 0 ∈ Set.range ((↑) : ℚ → ℝ)}

private def dirichletInd1D : EuclideanSpace ℝ (Fin 1) → ℝ :=
  dirichletIndSet1D.indicator (fun _ ↦ 1)

private lemma dirichletInd1D_zero : dirichletInd1D 0 = 0 :=
  Set.indicator_of_notMem (s := dirichletIndSet1D) (fun h ↦ by
    have h1 : 1 ≤ |(0 : EuclideanSpace ℝ (Fin 1)) 0| := h.1
    norm_num at h1) _

private lemma dirichletInd1D_ball :
    IsBoundedContDiffOn 4 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) dirichletInd1D := by
  refine (isBoundedContDiffOn_const 4
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) 0).congr_of_isOpen
    isOpen_ball fun z hz ↦ ?_
  have hz0 : |z 0| < 1 / 2 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
  change dirichletIndSet1D.indicator (fun _ ↦ (1 : ℝ)) z = 0
  exact Set.indicator_of_notMem (fun h ↦ by linarith [h.1]) _

private lemma dirichletInd1D_meas_bdd_pv0 :
    AEStronglyMeasurable dirichletInd1D volume ∧
      BddAbove ((fun z : EuclideanSpace ℝ (Fin 1) ↦ |dirichletInd1D z|) '' Set.univ) ∧
      fracPLaplacianPV (1 / 2) 2 dirichletInd1D 0 = 0 := by
  classical
  have hcoord_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hS_meas : MeasurableSet dirichletIndSet1D :=
    (isClosed_le continuous_const hcoord_cont.abs).measurableSet.inter
      ((Set.countable_range _).measurableSet.preimage hcoord_cont.measurable)
  have hφ_meas : AEStronglyMeasurable dirichletInd1D volume :=
    aestronglyMeasurable_const.indicator hS_meas
  have hbdd : BddAbove ((fun z : EuclideanSpace ℝ (Fin 1) ↦ |dirichletInd1D z|) '' Set.univ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    by_cases hz : z ∈ dirichletIndSet1D
    · simp [dirichletInd1D, Set.indicator_of_mem hz]
    · simp [dirichletInd1D, Set.indicator_of_notMem hz]
  have hvol_coord (c : ℝ) :
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) {z | z 0 = c} = 0 := by
    let S : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ ({c} : Set ℝ)
    have hmeas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton c
    have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ)) ⁻¹' S = {z | z 0 = c} := by
      ext z; simp only [S, mem_preimage, mem_univ_pi, mem_singleton_iff]
      exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
    rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage hmeas.nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    simp
  have hφ_ae : dirichletInd1D =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ⋃ q : ℚ, {z : EuclideanSpace ℝ (Fin 1) | z 0 = (q : ℝ)})
      (fun z hz ↦ ?_) (measure_iUnion_null fun q ↦ hvol_coord (q : ℝ))
    have hz_mem : z ∈ dirichletIndSet1D := by
      by_contra hnm; exact hz (Set.indicator_of_notMem hnm _)
    rcases hz_mem.2 with ⟨q, hq⟩
    exact mem_iUnion.mpr ⟨q, hq.symm⟩
  have hpv0 : fracPLaplacianPV (1 / 2) 2 dirichletInd1D 0 = 0 := by
    have hneg0 : negFracPLaplacianPV (1 / 2) 2 dirichletInd1D 0 = 0 := by
      rw [negFracPLaplacianPV_def]
      have hint0 : ∀ ε : ℝ, ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε)ᶜ,
          pLaplaceVec 2 (dirichletInd1D (0 + y) - dirichletInd1D 0) /
            ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) + (1 / 2) * 2) = 0 := by
        intro ε
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hφ_ae] with y hy _
        simp [dirichletInd1D_zero, hy]
      simp_rw [hint0]; exact tendsto_const_nhds.limUnder_eq
    rw [fracPLaplacianPV_def, hneg0, neg_zero]
  exact ⟨hφ_meas, hbdd, hpv0⟩

private lemma dirichletInd1D_term_nonneg (h : ℝ) (α : Fin 1 → ℤ) :
    0 ≤ pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α) - dirichletInd1D 0) *
      tailWeightInt (1 / 2) 2 h α := by
  classical
  refine mul_nonneg ?_ (tailWeightInt_nonneg (1 / 2) 2 h α)
  rw [zero_add, dirichletInd1D_zero, sub_zero]
  by_cases hc : gridPoint h α ∈ dirichletIndSet1D
  · rw [show dirichletInd1D (gridPoint h α) = 1 from Set.indicator_of_mem hc _,
      pLaplaceVec_real_one]; exact zero_le_one
  · rw [show dirichletInd1D (gridPoint h α) = 0 from Set.indicator_of_notMem hc _, pLaplaceVec_zero]

private lemma dirichletInd1D_tail_summable {h r : ℝ} (hh_pos : 0 < h) (hr_pos : 0 < r) :
    Summable (fun α : {α : Fin 1 → ℤ //
        gridPoint h α ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r} ↦
      pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α.1) - dirichletInd1D 0) *
        tailWeightInt (1 / 2) 2 h α.1) := by
  classical
  have htw := summable_tailWeightInt (d := 1) le_rfl (s := 1 / 2) (p := 2) (by norm_num) hh_pos
  let emb : {α : Fin 1 → ℤ //
        gridPoint h α ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r} → {α : Fin 1 → ℤ // α ≠ 0} :=
    fun α ↦ ⟨α.1, fun h0 ↦
      α.2 (by rw [h0, gridPoint_zero, mem_ball_zero_iff, norm_zero]; exact hr_pos)⟩
  have hinj : Function.Injective emb := fun _ _ hab ↦
    Subtype.ext (congrArg (fun x : {α : Fin 1 → ℤ // α ≠ 0} ↦ x.1) hab)
  have hsub : Summable (fun α : {α : Fin 1 → ℤ //
        gridPoint h α ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r} ↦
      tailWeightInt (1 / 2) 2 h α.1) := by
    simpa only [Function.comp_def, emb] using htw.comp_injective hinj
  refine Summable.of_nonneg_of_le (fun α ↦ dirichletInd1D_term_nonneg h α.1) (fun α ↦ ?_) hsub
  have hbd_val :
      |pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α.1) - dirichletInd1D 0)| ≤ 1 := by
    rw [zero_add, dirichletInd1D_zero, sub_zero]
    by_cases hc : gridPoint h α.1 ∈ dirichletIndSet1D
    · rw [show dirichletInd1D (gridPoint h α.1) = 1 from Set.indicator_of_mem hc _,
        pLaplaceVec_real_one, abs_one]
    · rw [show dirichletInd1D (gridPoint h α.1) = 0 from Set.indicator_of_notMem hc _,
        pLaplaceVec_zero, abs_zero]; exact zero_le_one
  exact mul_le_of_le_one_left (tailWeightInt_nonneg _ _ _ _) (le_trans (le_abs_self _) hbd_val)

private lemma dirichletInd1D_tail_term_lb (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1))
    {k : ℤ} (hk_lo_z : 2 * (n : ℤ) + 2 ≤ k) (hk_hi_z : k ≤ 3 * (n : ℤ) + 2) :
    (1 / 16 : ℝ) * h ≤
      pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h (fun (_ : Fin 1) ↦ k)) - dirichletInd1D 0) *
        tailWeightInt (1 / 2) 2 h (fun (_ : Fin 1) ↦ k) := by
  subst hh
  set h : ℝ := 1 / ((n : ℝ) + 1)
  let α : Fin 1 → ℤ := fun _ ↦ k
  change (1 / 16 : ℝ) * h ≤
    pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α) - dirichletInd1D 0) *
      tailWeightInt (1 / 2) 2 h α
  have hh_pos : 0 < h := by positivity
  have hk_lo : (2 : ℝ) * ((n : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk_lo_z
  have hk_hi : (k : ℝ) ≤ (3 : ℝ) * ((n : ℝ) + 1) := by
    have hk' : (k : ℝ) ≤ 3 * (n : ℝ) + 2 := by exact_mod_cast hk_hi_z
    linarith
  have hgp : gridPoint h α 0 = (k : ℝ) / ((n : ℝ) + 1) := by
    simp [α, gridPoint_apply, h, div_eq_mul_inv, mul_comm]
  have hge1 : 1 ≤ |gridPoint h α 0| := by
    rw [hgp, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    have : (2 : ℝ) ≤ (k : ℝ) / ((n : ℝ) + 1) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hk_lo
    linarith
  have hrat : gridPoint h α 0 ∈ Set.range ((↑) : ℚ → ℝ) :=
    ⟨(k : ℚ) / ((n : ℚ) + 1), by push_cast; exact hgp.symm⟩
  have hφ1 : dirichletInd1D (0 + gridPoint h α) = 1 := by
    rw [zero_add]; exact Set.indicator_of_mem (s := dirichletIndSet1D) ⟨hge1, hrat⟩ _
  rw [hφ1, dirichletInd1D_zero, sub_zero, pLaplaceVec_real_one, one_mul, tailWeightInt_def]
  have hpt : ∀ y ∈ gridCube h α, (1 / 16 : ℝ) ≤ (‖y‖ ^ ((1 : ℕ) + (1 / 2) * 2 : ℝ))⁻¹ := by
    intro y hy
    have hy0 := mem_gridCube_iff.mp hy 0
    have hgp_le : gridPoint h α 0 ≤ 3 := by
      rw [hgp]; exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hk_hi
    have hgp_ge : 2 ≤ gridPoint h α 0 := by
      rw [hgp]; exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hk_lo
    simp only [α] at hy0
    have hmul : h * (k : ℝ) = gridPoint h α 0 := by simp [α, gridPoint_apply]
    have hh_le_one : h ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hy_lo : (3 / 2 : ℝ) ≤ y 0 := by linarith
    have hy_norm : ‖y‖ ≤ 4 := by
      rw [EuclideanSpace.norm_eq]
      have : ∑ i : Fin 1, ‖y i‖ ^ 2 = |y 0| ^ 2 := by simp [Real.norm_eq_abs]
      rw [this, Real.sqrt_sq (abs_nonneg _), abs_le]; constructor <;> linarith
    have hy_norm_pos : 0 < ‖y‖ :=
      (lt_of_lt_of_le (by norm_num) (le_trans hy_lo (le_abs_self _))).trans_le
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0)
    rw [show ((1 : ℕ) + (1 / 2) * 2 : ℝ) = 2 by norm_num]
    calc (1 / 16 : ℝ) = ((4 : ℝ) ^ (2 : ℝ))⁻¹ := by norm_num
      _ ≤ (‖y‖ ^ (2 : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hy_norm_pos 2)
          (Real.rpow_le_rpow (norm_nonneg y) hy_norm (by norm_num))
  calc (1 / 16 : ℝ) * h
      = ∫ _y in gridCube h α, (1 / 16 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, volume_real_gridCube hh_pos.le α, pow_one, mul_comm]
    _ ≤ ∫ y in gridCube h α, (‖y‖ ^ (((1 : ℕ) : ℝ) + (1 / 2) * 2))⁻¹ := by
        refine setIntegral_mono_on (integrableOn_const (hs := by
          rw [volume_gridCube hh_pos.le]; exact ENNReal.ofReal_lt_top.ne)) ?_
          (measurableSet_gridCube h α) hpt
        exact integrableOn_inv_norm_rpow_gridCube hh_pos
          (fun h0 ↦ by have := congrFun h0 0; simp [α] at this; omega) _

private lemma dirichletInd1D_ball_tsum_zero {h r : ℝ} (hr_le_one : r ≤ 1) :
    (∑' α : {α : Fin 1 → ℤ // gridPoint h α ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r},
      pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α.1) - dirichletInd1D 0)) = 0 := by
  have hfun : ∀ α : {α : Fin 1 → ℤ //
        gridPoint h α ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r},
      pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α.1) - dirichletInd1D 0) = 0 := by
    intro α
    have hnorm_lt : ‖gridPoint h α.1‖ < 1 := (mem_ball_zero_iff.mp α.2).trans_le hr_le_one
    have hle : |gridPoint h α.1 0| ≤ ‖gridPoint h α.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gridPoint h α.1) 0
    have habs_lt : |gridPoint h α.1 0| < 1 := hle.trans_lt hnorm_lt
    rw [zero_add, dirichletInd1D_zero, sub_zero,
      show dirichletInd1D (gridPoint h α.1) = 0 from
        Set.indicator_of_notMem (s := dirichletIndSet1D) (fun hc ↦ by linarith [hc.1]) _,
      pLaplaceVec_zero]
  simp_rw [hfun, tsum_zero]

private lemma dirichletInd1D_discrete_le {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ)
    {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1)) (hh_lt_one : h < 1) :
    discreteFracPLapInt (1 / 2) 2 h (h ^ μ) dirichletInd1D 0 ≤ -(1 / 16 : ℝ) := by
  have hh_pos : 0 < h := by rw [hh]; positivity
  have hr_pos : 0 < h ^ μ := Real.rpow_pos_of_pos hh_pos μ
  have hr_le_one : h ^ μ ≤ 1 := Real.rpow_le_one hh_pos.le hh_lt_one.le hμ.1.le
  let S_int : Finset ℤ := Finset.Icc (2 * (n : ℤ) + 2) (3 * (n : ℤ) + 2)
  have hS_sub : ∀ k ∈ S_int,
      gridPoint h (fun (_ : Fin 1) ↦ k) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (h ^ μ) := by
    intro k hk
    have hk_lo : (2 : ℝ) * ((n : ℝ) + 1) ≤ (k : ℝ) := by
      exact_mod_cast (by linarith [(Finset.mem_Icc.mp hk).1] : 2 * (n : ℤ) + 2 ≤ k)
    have hgp : gridPoint h (fun (_ : Fin 1) ↦ k) 0 = (k : ℝ) / ((n : ℝ) + 1) := by
      simp [gridPoint_apply, hh, div_eq_mul_inv, mul_comm]
    have h1 : 2 ≤ |gridPoint h (fun (_ : Fin 1) ↦ k) 0| := by
      rw [hgp, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hk_lo
    have hnorm : 2 ≤ ‖gridPoint h (fun (_ : Fin 1) ↦ k)‖ :=
      h1.trans (by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gridPoint h (fun (_ : Fin 1) ↦ k)) 0)
    rw [mem_ball_zero_iff, not_lt]; exact hr_le_one.trans (by linarith)
  let emb : {k // k ∈ S_int} ↪ {α : Fin 1 → ℤ //
      gridPoint h α ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (h ^ μ)} :=
    ⟨fun x ↦ ⟨fun (_ : Fin 1) ↦ x.1, hS_sub x.1 x.2⟩, fun x y hxy ↦
      Subtype.ext (congrFun (congrArg Subtype.val hxy) 0)⟩
  let S : Finset {α : Fin 1 → ℤ //
      gridPoint h α ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (h ^ μ)} :=
    S_int.attach.map emb
  have hcard : S.card = n + 1 := by
    simp only [S, Finset.card_map, Finset.card_attach, S_int, Int.card_Icc]; omega
  have hconst_eq : (1 / 16 : ℝ) = ∑ _α ∈ S, (1 / 16 : ℝ) * h := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, hh]
    push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
  have hsum_lb : ∑ _α ∈ S, (1 / 16 : ℝ) * h ≤
      ∑ α ∈ S, pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α.1) - dirichletInd1D 0) *
        tailWeightInt (1 / 2) 2 h α.1 := by
    refine Finset.sum_le_sum fun α hα ↦ ?_
    rw [Finset.mem_map] at hα; rcases hα with ⟨⟨k, hk⟩, _, rfl⟩
    rw [Finset.mem_Icc] at hk
    exact dirichletInd1D_tail_term_lb n hh hk.1 hk.2
  have hsum_tsum :
      ∑ α ∈ S, pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α.1) - dirichletInd1D 0) *
        tailWeightInt (1 / 2) 2 h α.1 ≤
      ∑' α : {α : Fin 1 → ℤ //
          gridPoint h α ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (h ^ μ)},
        pLaplaceVec 2 (dirichletInd1D (0 + gridPoint h α.1) - dirichletInd1D 0) *
          tailWeightInt (1 / 2) 2 h α.1 :=
    (dirichletInd1D_tail_summable hh_pos hr_pos).sum_le_tsum S
      (fun α _ ↦ dirichletInd1D_term_nonneg h α.1)
  have htsum_ge := hconst_eq.le.trans (hsum_lb.trans hsum_tsum)
  rw [discreteFracPLapInt_def, negDiscreteFracPLapInt_def,
    dirichletInd1D_ball_tsum_zero hr_le_one, mul_zero, zero_add]
  exact neg_le_neg htsum_ge

/-- **Counterexample for Theorem 2.6 (`2023-03-04-OrdersMVP.tex:493-497`) without global
continuity**: in `d = 1` at `s = 1 / 2`, `p = 2`, `x₀ = 0`, `R = 1 / 2`, the measurable bounded
Dirichlet indicator `φ(z) = 1` if `1 ≤ |z 0| ∧ z 0 ∈ ℚ` (and `0` otherwise) satisfies
`φ ∈ C_b^4(B_{1/2}(0)) ∩ L^∞(ℝ)` (in fact `φ = 0` on `B_{1/2}(0)` and `φ = 0` a.e. on `ℝ`, so
`fracPLaplacianPV (1 / 2) 2 φ 0 = 0`), yet for every `μ ∈ (0, 1]` and `r(h) = h ^ μ`,
`discreteFracPLapInt (1 / 2) 2 h (r h) φ 0 ≤ -1 / 16` along `h_n = 1 / (n + 1) → 0⁺`,
disproving uniform `o_h(1)` convergence without `Continuous φ`. -/
theorem not_discretization_conv_unif_without_continuous :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let S₀ : Set E₁ := {z : E₁ | 1 ≤ |z 0| ∧ z 0 ∈ Set.range ((↑) : ℚ → ℝ)}
    let φ : E₁ → ℝ := S₀.indicator (fun _ ↦ 1)
    IsBoundedContDiffOn 4 (Metric.ball (0 : E₁) (1 / 2)) φ ∧
      AEStronglyMeasurable φ volume ∧
      BddAbove ((fun z : E₁ ↦ |φ z|) '' Set.univ) ∧
      ¬ ∃ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ → ∀ {r : ℝ → ℝ},
        (∀ᶠ h in 𝓝[>] 0, c₁ * h ^ μ ≤ r h ∧ r h ≤ c₂ * h ^ μ) →
          TendstoUniformlyOn (fun h x ↦ discreteFracPLapInt (1 / 2) 2 h (r h) φ x)
            (fracPLaplacianPV (1 / 2) 2 φ) (𝓝[>] 0) (Metric.ball (0 : E₁) ((1 / 2) / 2)) := by
  intro E₁ S₀ φ
  have hφ : φ = dirichletInd1D := rfl
  rw [hφ]
  rcases dirichletInd1D_meas_bdd_pv0 with ⟨hφ_meas, hbdd, hpv0⟩
  refine ⟨dirichletInd1D_ball, hφ_meas, hbdd, ?_⟩
  rintro ⟨μ, hμ, hconv⟩
  have htend := (hconv (c₁ := 1) (c₂ := 1) zero_lt_one le_rfl (r := fun h ↦ h ^ μ)
    (Eventually.of_forall fun h ↦ by simp)).tendsto_at
    (mem_ball_self (by norm_num : (0 : ℝ) < (1 / 2) / 2))
  rw [hpv0] at htend
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (1 / 32) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ_pos one_pos)
  set h : ℝ := 1 / ((n : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hdist : dist (discreteFracPLapInt (1 / 2) 2 h (h ^ μ) dirichletInd1D 0) 0 < 1 / 32 :=
    hδ hh_pos (by simpa [Real.dist_eq, abs_of_pos hh_pos] using hn.trans_le (min_le_left _ _))
  have hval_le := dirichletInd1D_discrete_le hμ n rfl (hn.trans_le (min_le_right _ _))
  rw [Real.dist_eq, sub_zero] at hdist
  linarith [neg_abs_le (discreteFracPLapInt (1 / 2) 2 h (h ^ μ) dirichletInd1D 0)]

end ContinuityCounterexample
end Papers.arxiv_2303_02502
end
